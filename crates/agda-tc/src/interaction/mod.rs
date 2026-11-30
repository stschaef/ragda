//! The printing half of the interaction commands: internal syntax back to
//! the text an editor shows.
//!
//! * [`reify`] — `Agda.Syntax.Translation.InternalToAbstract`.
//! * [`abs_to_con`] — `Agda.Syntax.Translation.AbstractToConcrete`.
//! * [`goals`] — `Agda.Interaction.BasicOps`' goal listing.
//!
//! The concrete pretty-printer they feed is
//! `agda_syntax::concrete::pretty`, which is already at parity.
//!
//! Every function here may refuse with `TCErr::NotImplemented`; a caller
//! that gets a refusal must report "cannot say", never a partial answer.

pub mod abs_to_con;
pub mod context;
pub mod display_form;
pub mod give;
pub mod goals;
pub mod highlighting;
pub mod intro;
pub mod make_case;
pub mod mimer;
pub mod module_contents;
pub mod reify;
pub mod top;
