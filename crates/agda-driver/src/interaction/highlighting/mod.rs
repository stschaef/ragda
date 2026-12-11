//! Mirrors `Agda.Interaction.Highlighting.*`.
//!
//! Ported: the highlighting *types* ([`precise`]), the shared atom/method
//! helpers ([`common`]), range conversion ([`range`]) and the two editor
//! encodings ([`emacs`], [`json`]).
//!
//! Not ported, and why:
//!
//! * `Generate` and `FromAbstract` — the *producers*.  Both run inside the
//!   type checker (`Generate` reads `stTokens`, meta ranges, termination and
//!   positivity problems; `FromAbstract` walks `Agda.Syntax.Abstract` with a
//!   `ScopeInfo` and `DefinitionSite` lookup).  Token-based highlighting
//!   specifically — `generateTokenInfo`, which only needs the lexer — is the
//!   first piece that becomes reachable; see
//!   [`crate::interaction::interaction_top`].
//! * `LaTeX`, `Dot`, `Vim` — output backends, not part of the editor
//!   protocol.  `HTML`'s page rendering is [`html`]; the backend that writes
//!   the pages is `agda-cli`'s.

pub mod common;
pub mod emacs;
pub mod generate;
pub mod html;
pub mod json;
pub mod precise;
pub mod range;
