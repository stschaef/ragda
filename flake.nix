{
  description = "A Rust port of the Agda type checker.";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-25.11";
    flake-parts.url = "github:hercules-ci/flake-parts";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    # Training input for the profile-guided build: Agda's own test suite
    # (test/Succeed) and primitive library, at the commit ragda is tested
    # against.  Never a library ragda is benchmarked on.
    agda-src = {
      url = "github:agda/agda/0140ddcb527bbf29f80c3f9970efd0ae2a37e096";
      flake = false;
    };
  };

  outputs = inputs:
    inputs.flake-parts.lib.mkFlake { inherit inputs; } {
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" "x86_64-darwin" ];

      perSystem = { system, lib, ... }:
        let
          pkgs = import inputs.nixpkgs {
            inherit system;
            overlays = [ (import inputs.rust-overlay) ];
          };

          # The single source of truth for the compiler version is
          # ./rust-toolchain.toml, so that non-Nix users get the same one.
          rustToolchain = pkgs.rust-bin.fromRustupToolchainFile ./rust-toolchain.toml;

          # The same compiler plus llvm-profdata (from its own LLVM, so the
          # profile format always matches), for the profile-guided build.
          pgoToolchain = rustToolchain.override { extensions = [ "llvm-tools" ]; };

          rustPlatform = pkgs.makeRustPlatform {
            cargo = pgoToolchain;
            rustc = pgoToolchain;
          };

          rustTarget = pkgs.stdenv.hostPlatform.rust.rustcTarget;

          # Everything cargo needs, and nothing else, so that edits to e.g.
          # the flake or the README do not invalidate the build.
          src = lib.fileset.toSource {
            root = ./.;
            fileset = lib.fileset.unions [
              ./Cargo.toml
              ./Cargo.lock
              ./crates
              ./rust-toolchain.toml
            ];
          };

          # `mkRagda { pgo = false; }` is the cheap build: cargo's `release`
          # profile (thin LTO, 4 codegen units) through the ordinary
          # cargoBuildHook, with no instrumented build and no training run.
          # It is exposed as `packages.ragda-nopgo`.
          #
          # The optimised build: fat LTO plus profile-guided optimisation,
          # trained during the build (as CPython's --enable-optimizations
          # does).  buildPhase builds an instrumented ragda through the same
          # cargoBuildHook as the final build, so its symbol names (and the
          # profile's) match the final build; runs it over Agda's test/Succeed
          # suite; and merges the profile, which the final build then reads.
          # A profile cannot be committed instead: it is keyed by mangled
          # names, which change with the target and the build configuration.
          mkRagda = { pgo ? true }: rustPlatform.buildRustPackage ({
            pname = if pgo then "ragda" else "ragda-nopgo";
            version = "0.1.0";
            inherit src;
            cargoLock.lockFile = ./Cargo.lock;
            buildType = if pgo then "fat" else "release";
            cargoBuildFlags = [ "-p" "agda-cli" ];

            nativeBuildInputs = [ pkgs.makeWrapper pkgs.findutils ];

            # The test suites need an Agda checkout (~/agda); they run in
            # scripts/gate.sh, not in the sandbox.
            doCheck = false;

            # The binary's compiled-in data directory is the build tree,
            # which is gone after the build: ship the bundled primitive
            # library and point Agda_datadir at it.
            postInstall = ''
              mkdir -p $out/share/ragda
              cp -r crates/agda-cli/data/lib $out/share/ragda/
              wrapProgram $out/bin/ragda --set-default Agda_datadir $out/share/ragda
            '';

            meta = with lib; {
              description = "A Rust port of the Agda type checker";
              license = licenses.mit;
              mainProgram = "ragda";
              platforms = platforms.unix;
            };
          } // lib.optionalAttrs pgo {
            # Both builds go through cargoBuildHook, so they get identical cargo
            # settings and hence identical mangled names: the profile matches.
            dontCargoBuild = true;
            buildPhase = ''
              runHook preBuild
              pgo=$TMPDIR/pgo
              mkdir -p $pgo/raw $pgo/work
              echo "== pgo: instrumented build"
              base_rustflags="''${RUSTFLAGS:-}"
              # The hook's own pre/post-build hooks (the install hook's copy
              # step among them) run only for the final build.
              saved_pre=("''${preBuildHooks[@]}"); saved_post=("''${postBuildHooks[@]}")
              preBuildHooks=(); postBuildHooks=()
              RUSTFLAGS="$base_rustflags -Cprofile-generate=$pgo/raw" preBuild= postBuild= cargoBuildHook
              preBuildHooks=("''${saved_pre[@]}"); postBuildHooks=("''${saved_post[@]}")
              gen=$pgo/ragda-instrumented
              cp target/${rustTarget}/fat/ragda $gen
              echo "== pgo: training on Agda's test/Succeed"
              export HOME=$TMPDIR suc=${inputs.agda-src}/test/Succeed \
                prim=${inputs.agda-src}/src/data/lib/prim gen pgo
              mkdir -p $pgo/rc
              ls $suc/*.agda | xargs -P ''${NIX_BUILD_CORES:-1} -I{} sh -c '
                f="$1"; b=$(basename "$f" .agda); fl=""
                [ -f "$suc/$b.flags" ] && fl=$(tr -s "[:space:]" " " < "$suc/$b.flags")
                d=$(mktemp -d "$pgo/work/c.XXXXXX")
                RAGDA_IFACE_DIR="$d" timeout 60 "$gen" -i "$prim" -i "$suc" "$f" --no-libraries $fl \
                  >"$d.out" 2>&1
                echo $? > "$pgo/rc/$b"
                [ -s "$pgo/first-failure" ] || { [ "$(cat "$pgo/rc/$b")" = 0 ] || cp "$d.out" "$pgo/first-failure"; }
                rm -rf "$d" "$d.out"' _ {}
              ok=$(grep -lx 0 $pgo/rc/* | wc -l); total=$(ls $pgo/rc | wc -l)
              echo "== pgo: $ok of $total training cases accepted"
              # Fail closed: a training run that mostly fails yields a profile
              # of the error path only, and a build that silently isn't optimised.
              if [ "$ok" -lt $((total / 2)) ]; then
                echo "training mostly failed; first failure:"; head -20 $pgo/first-failure; exit 1
              fi
              echo "== pgo: merge ($(ls $pgo/raw | wc -l) files, $(du -sk $pgo/raw | cut -f1) KB)"
              profdata=$(find -L ${pgoToolchain}/lib/rustlib -name llvm-profdata | head -n1)
              [ -n "$profdata" ] || { echo "llvm-profdata not found in the toolchain"; exit 1; }
              "$profdata" merge -o $pgo/ragda.profdata $pgo/raw/*.profraw
              export RUSTFLAGS="$base_rustflags -Cprofile-use=$pgo/ragda.profdata"
              echo "== pgo: optimised build"
              preBuild= postBuild= cargoBuildHook
              # Fail closed: the profile is used only if the two builds mangle
              # names alike; a mismatch would silently give an unoptimised binary.
              h() { nm "$1" | grep -o 'Cs[A-Za-z0-9]*_7agda_tc' | sort -u | head -n1; }
              hg=$(h $gen); hf=$(h target/${rustTarget}/fat/ragda)
              echo "== pgo: crate hash instrumented=$hg final=$hf"
              [ -n "$hg" ] && [ "$hg" = "$hf" ] || { echo "profile names do not match the build"; exit 1; }
              rm -rf $pgo/raw $pgo/work $gen
              runHook postBuild
            '';
          });

          ragda = mkRagda { };
          ragda-nopgo = mkRagda { pgo = false; };
        in
        {
          packages = {
            inherit ragda ragda-nopgo;
            default = ragda;
          };

          devShells.default = pkgs.mkShell {
            packages = [
              rustToolchain
              pkgs.cargo-nextest    # test runner used by the conformance suite
              pkgs.cargo-flamegraph # for the performance comparisons against Agda
              pkgs.hyperfine        # ditto
            ];

            RUST_BACKTRACE = "1";

            # Where to find the Haskell implementation we are porting and
            # differentially testing against.  Expanded at shell start rather
            # than at evaluation time, since flake evaluation is pure and
            # cannot read $HOME.
            shellHook = ''
              export AGDA_REFERENCE_REPO="''${AGDA_REFERENCE_REPO:-$HOME/agda}"
            '';
          };

          checks = {
            build = ragda;

            clippy = ragda.overrideAttrs (old: {
              pname = "ragda-clippy";
              nativeBuildInputs = (old.nativeBuildInputs or [ ]) ++ [ rustToolchain ];
              buildPhase = "cargo clippy --all-targets --all-features -- -D warnings";
              installPhase = "touch $out";
            });

            fmt = pkgs.runCommand "ragda-fmt" { nativeBuildInputs = [ rustToolchain ]; } ''
              cd ${src} && cargo fmt --all --check && touch $out
            '';
          };

          formatter = pkgs.nixpkgs-fmt;
        };
    };
}
