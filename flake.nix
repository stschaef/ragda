{
  description = "A Rust implementation of Agda and Mikan.";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-25.11";
    flake-parts.url = "github:hercules-ci/flake-parts";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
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

          rustPlatform = pkgs.makeRustPlatform {
            cargo = rustToolchain;
            rustc = rustToolchain;
          };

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

          ragda = rustPlatform.buildRustPackage {
            pname = "ragda";
            version = "0.1.0";
            inherit src;
            cargoLock.lockFile = ./Cargo.lock;

            meta = with lib; {
              description = "Agda and Mikan, implemented in Rust";
              license = licenses.mit;
              mainProgram = "ragda";
              platforms = platforms.unix;
            };
          };
        in
        {
          packages = {
            inherit ragda;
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

            # Where to find the Haskell implementations we are porting and
            # differentially testing against.  Expanded at shell start rather
            # than at evaluation time, since flake evaluation is pure and
            # cannot read $HOME.
            shellHook = ''
              export AGDA_REFERENCE_REPO="''${AGDA_REFERENCE_REPO:-$HOME/agda}"
              export MIKAN_REFERENCE_REPO="''${MIKAN_REFERENCE_REPO:-$HOME/mikan}"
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
