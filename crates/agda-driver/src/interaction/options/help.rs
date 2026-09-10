//! Mirrors `Agda.Interaction.Options.Help`.
//!
//! `agda --help` on its own prints the general usage table (built in
//! `super::base`/`super::base::flags`); `agda --help=TOPIC` prints one of the
//! topic-specific pages assembled here instead.

use super::errors::help_errors;
use super::warnings::usage_warning;

/// `Help`: either the general usage page, or one topic's page.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Help {
    /// General usage information (`agda --help`).
    GeneralHelp,
    /// `agda --help=TOPIC`.
    HelpFor(HelpTopic),
}

/// A `--help=TOPIC` topic.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HelpTopic {
    Warning,
    Error,
    EmacsMode,
}

/// Every help topic, paired with its `--help=` spelling. NOTE (upstream):
/// every new topic must be added here too.
pub const ALL_HELP_TOPICS: [(&str, HelpTopic); 3] =
    [("warning", HelpTopic::Warning), ("error", HelpTopic::Error), ("emacs-mode", HelpTopic::EmacsMode)];

/// `string2HelpTopic`.
pub fn string_to_help_topic(s: &str) -> Option<HelpTopic> {
    ALL_HELP_TOPICS.iter().find(|(name, _)| *name == s).map(|(_, t)| *t)
}

/// `helpTopicUsage`.
pub fn help_topic_usage(topic: HelpTopic) -> String {
    match topic {
        HelpTopic::Warning => usage_warning(),
        HelpTopic::Error => help_errors(),
        HelpTopic::EmacsMode => EMACS_MODE_HELP.to_string(),
    }
}

/// `Agda.Setup.EmacsMode.help`.
///
/// # Deviation from the Haskell original
///
/// `Agda.Setup.EmacsMode` is not part of `Agda.Interaction.Options` and is
/// not ported here; this is the fixed text it contributes to
/// `--help=emacs-mode`, transcribed verbatim from the running reference
/// binary (`agda --help=emacs-mode`, 2.9.0) since the option system's only
/// use of that module is this one constant string.
pub const EMACS_MODE_HELP: &str = "\
Option --emacs-mode allows to administer the Agda Emacs mode.
It accepts three commands:

setup

  This command unpacks Agda's data files, including the Emacs mode,
  into Agda's data directory (see option --print-agda-data-dir).

  It then tries to add setup code for Agda's Emacs mode to the
  current user's .emacs file. It is assumed that the .emacs file
  uses the character encoding specified by the locale.

compile

  This command unpacks Agda's data files, including the Emacs mode,
  into Agda's data directory.

  It then tries to compile Agda's Emacs mode's source files.

  WARNING: If you reinstall the Agda mode without recompiling the Emacs
  Lisp files, then Emacs may continue using the old, compiled files.

locate

  The path to the Emacs mode's main file is printed on standard
  output (using the UTF-8 character encoding and no trailing
  newline).
";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_topic_round_trips_through_its_name() {
        for (name, topic) in ALL_HELP_TOPICS {
            assert_eq!(string_to_help_topic(name), Some(topic));
        }
    }

    #[test]
    fn unknown_topic_is_none() {
        assert_eq!(string_to_help_topic("nonsense"), None);
    }

    #[test]
    fn warning_and_error_topics_delegate_to_their_own_modules() {
        assert_eq!(help_topic_usage(HelpTopic::Warning), usage_warning());
        assert_eq!(help_topic_usage(HelpTopic::Error), help_errors());
    }
}
