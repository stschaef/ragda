//! Mirrors `Agda.Interaction.Highlighting.Common`.
//!
//! The two functions the Emacs and JSON highlighting backends share.

use super::precise::{Aspects, HighlightingInfo, OtherAspect};
use crate::interaction::base::HighlightingMethod;
use agda_syntax::common::aspect::{Aspect, Induction, NameKind};

/// `toAtoms`: convert the `aspect` and `otherAspects` fields to strings that
/// are friendly to editors.
///
/// Upstream this is `map toLower . show`, so the atoms are the constructor
/// names in lower case, with `Constructor Inductive`/`Constructor CoInductive`
/// spelled out as `inductiveconstructor`/`coinductiveconstructor`.
pub fn to_atoms(m: &Aspects) -> Vec<String> {
    let mut out: Vec<String> = m
        .other_aspects
        .iter()
        .map(|a| other_aspect_atom(*a).to_string())
        .collect();
    match &m.aspect {
        None => {}
        Some(Aspect::Name(kind, op)) => {
            if let Some(k) = kind {
                out.push(name_kind_atom(*k).to_string());
            }
            if *op {
                out.push("operator".to_string());
            }
        }
        Some(a) => out.push(aspect_atom(a)),
    }
    out
}

fn other_aspect_atom(a: OtherAspect) -> &'static str {
    match a {
        OtherAspect::Error => "error",
        OtherAspect::ErrorWarning => "errorwarning",
        OtherAspect::DottedPattern => "dottedpattern",
        OtherAspect::UnsolvedMeta => "unsolvedmeta",
        OtherAspect::UnsolvedConstraint => "unsolvedconstraint",
        OtherAspect::TerminationProblem => "terminationproblem",
        OtherAspect::PositivityProblem => "positivityproblem",
        OtherAspect::Deadcode => "deadcode",
        OtherAspect::ShadowingInTelescope => "shadowingintelescope",
        OtherAspect::CoverageProblem => "coverageproblem",
        OtherAspect::TypeChecks => "typechecks",
        OtherAspect::MissingDefinition => "missingdefinition",
        OtherAspect::InstanceProblem => "instanceproblem",
        OtherAspect::CosmeticProblem => "cosmeticproblem",
        OtherAspect::CatchallClause => "catchallclause",
        OtherAspect::ConfluenceProblem => "confluenceproblem",
        // ragda's `--rich-messages` (`docs/rich-messages.md`).
        OtherAspect::Mismatch => "mismatch",
        OtherAspect::Section => "section",
    }
}

fn name_kind_atom(k: NameKind) -> &'static str {
    match k {
        NameKind::Bound => "bound",
        NameKind::Generalizable => "generalizable",
        NameKind::Constructor(Induction::Inductive) => "inductiveconstructor",
        NameKind::Constructor(Induction::CoInductive) => "coinductiveconstructor",
        NameKind::Datatype => "datatype",
        NameKind::Field => "field",
        NameKind::Function => "function",
        NameKind::Module => "module",
        NameKind::Postulate => "postulate",
        NameKind::Primitive => "primitive",
        NameKind::Record => "record",
        NameKind::Argument => "argument",
        NameKind::Macro => "macro",
    }
}

fn aspect_atom(a: &Aspect) -> String {
    match a {
        Aspect::Comment => "comment".into(),
        Aspect::Keyword => "keyword".into(),
        Aspect::String => "string".into(),
        Aspect::Number => "number".into(),
        Aspect::Hole => "hole".into(),
        Aspect::Symbol => "symbol".into(),
        Aspect::PrimitiveType => "primitivetype".into(),
        Aspect::Pragma => "pragma".into(),
        Aspect::Background => "background".into(),
        Aspect::Markup => "markup".into(),
        // `show (URL t)` is `URL "..."`, lower-cased by `toAtom`.  Faithful,
        // if peculiar; the Emacs mode does not consume this atom.
        Aspect::URL(t) => format!("url {:?}", t).to_lowercase(),
        // Handled by the caller, which needs the operator flag too.
        Aspect::Name(..) => unreachable!("Aspect::Name is handled in to_atoms"),
    }
}

/// `chooseHighlightingMethod`: `Direct` if that is what was asked for, or if
/// the information is trivial enough that sending it inline is cheap.
pub fn choose_highlighting_method(
    info: &HighlightingInfo,
    method: HighlightingMethod,
) -> HighlightingMethod {
    if method == HighlightingMethod::Direct {
        return HighlightingMethod::Direct;
    }
    match info.to_list().first() {
        Some((_, mi))
            if mi.other_aspects.len() == 1
                && mi.other_aspects.contains(&OtherAspect::TypeChecks)
                || mi.is_null() =>
        {
            HighlightingMethod::Direct
        }
        _ => HighlightingMethod::Indirect,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_utils::range::{Range, Ranges};

    #[test]
    fn a_keyword_has_one_atom() {
        let m = Aspects::of_aspect(Aspect::Keyword);
        assert_eq!(to_atoms(&m), ["keyword"]);
    }

    #[test]
    fn a_constructor_name_names_its_induction() {
        let m = Aspects::of_aspect(Aspect::Name(
            Some(NameKind::Constructor(Induction::Inductive)),
            false,
        ));
        assert_eq!(to_atoms(&m), ["inductiveconstructor"]);
        let m = Aspects::of_aspect(Aspect::Name(
            Some(NameKind::Constructor(Induction::CoInductive)),
            false,
        ));
        assert_eq!(to_atoms(&m), ["coinductiveconstructor"]);
    }

    #[test]
    fn an_operator_part_gets_an_extra_atom() {
        let m = Aspects::of_aspect(Aspect::Name(Some(NameKind::Function), true));
        assert_eq!(to_atoms(&m), ["function", "operator"]);
        let m = Aspects::of_aspect(Aspect::Name(None, true));
        assert_eq!(to_atoms(&m), ["operator"]);
    }

    #[test]
    fn other_aspects_come_first_and_in_declaration_order() {
        let mut m = Aspects::of_aspect(Aspect::Keyword);
        m.other_aspects.insert(OtherAspect::UnsolvedMeta);
        m.other_aspects.insert(OtherAspect::Error);
        assert_eq!(to_atoms(&m), ["error", "unsolvedmeta", "keyword"]);
    }

    #[test]
    fn direct_is_never_downgraded() {
        let info = HighlightingInfo::new();
        assert_eq!(
            choose_highlighting_method(&info, HighlightingMethod::Direct),
            HighlightingMethod::Direct
        );
    }

    #[test]
    fn a_type_checks_only_map_is_sent_directly() {
        let mut m = Aspects::default();
        m.other_aspects.insert(OtherAspect::TypeChecks);
        let info = HighlightingInfo::singleton(
            &Ranges::from_vec(vec![Range { from: 1, to: 2 }]).unwrap(),
            m,
        );
        assert_eq!(
            choose_highlighting_method(&info, HighlightingMethod::Indirect),
            HighlightingMethod::Direct
        );
    }

    #[test]
    fn a_substantial_map_goes_through_a_file() {
        let info = HighlightingInfo::singleton(
            &Ranges::from_vec(vec![Range { from: 1, to: 4 }]).unwrap(),
            Aspects::of_aspect(Aspect::Keyword),
        );
        assert_eq!(
            choose_highlighting_method(&info, HighlightingMethod::Indirect),
            HighlightingMethod::Indirect
        );
    }
}
