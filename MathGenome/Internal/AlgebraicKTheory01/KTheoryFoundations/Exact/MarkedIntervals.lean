import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.MarkedIntervals

/-!
# Marked intervals and their common-summand stabilization

The comparison functors forget the quotient choice. A lift of a nesting keeps
both inclusions, and a lift after stabilization keeps the same summand and
denominator isomorphism as well.
-/

open CategoryTheory CategoryTheory.Limits

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.MarkedIntervals


abbrev MarkedData := @Specs.MarkedIntervals.MarkedData
abbrev Marked : Specs.MarkedIntervals.MarkedType := @Specs.MarkedIntervals.Marked
abbrev Fixed : Specs.MarkedIntervals.FixedType := @Specs.MarkedIntervals.Fixed
abbrev forget : Specs.MarkedIntervals.ForgetType := @Specs.MarkedIntervals.forget
abbrev bareAction : Specs.MarkedIntervals.BareActionType := @Specs.MarkedIntervals.bareAction
abbrev markedAction : Specs.MarkedIntervals.MarkedActionType := @Specs.MarkedIntervals.markedAction

namespace Fixed

abbrev Hom := @Specs.MarkedIntervals.Fixed.Hom
abbrev action : Specs.MarkedIntervals.FixedActionType := @Specs.MarkedIntervals.Fixed.action
abbrev toMarked : Specs.MarkedIntervals.ToMarkedType := @Specs.MarkedIntervals.Fixed.toMarked

end Fixed

abbrev StabilizedBare : Specs.MarkedIntervals.MarkedType := @Specs.MarkedIntervals.StabilizedBare
abbrev StabilizedMarked : Specs.MarkedIntervals.MarkedType := @Specs.MarkedIntervals.StabilizedMarked
abbrev StabilizedFixed : Specs.MarkedIntervals.FixedType := @Specs.MarkedIntervals.StabilizedFixed
abbrev stabilizedForget : Specs.MarkedIntervals.StabilizedForgetType := @Specs.MarkedIntervals.stabilizedForget
abbrev stabilizedFixedForget : Specs.MarkedIntervals.StabilizedFixedForgetType := @Specs.MarkedIntervals.stabilizedFixedForget

abbrev Representative := @Specs.MarkedIntervals.Action.Stabilized.Rep
abbrev represented := @Specs.MarkedIntervals.Action.Stabilized.represented
abbrev denominator := @Specs.MarkedIntervals.Action.Stabilized.denominatorFunctor

theorem hasMarks : Specs.MarkedIntervals.HasMarks.{u,v} := by
  intro E _ _ _ A I
  obtain ⟨C, p, w, conflation⟩ := I.arrow.property
  exact ⟨⟨ShortComplex.mk I.arrow.hom p w, conflation⟩, rfl⟩

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

instance forgetEssSurj (A : ExactStructureData E) : (forget A).EssSurj where
  mem_essImage I := by
    obtain ⟨J, h⟩ := hasMarks A I
    exact ⟨J, ⟨eqToIso h⟩⟩

theorem forget_isEquivalence : Specs.MarkedIntervals.ForgetIsEquivalence.{u,v} :=
  fun A => { }

instance stabilizedForgetFaithful (A : ExactStructureData E) : (stabilizedForget A).Faithful where
  map_injective {X Y} f g := by
    induction f, g using Quotient.inductionOn₂ with
    | _ f g =>
      exact fun h => Quotient.sound ((Specs.MarkedIntervals.forgetRep_related_iff A f g).1 (Quotient.exact h))

instance stabilizedForgetFull (A : ExactStructureData E) : (stabilizedForget A).Full where
  map_surjective {X Y} := by
    intro f
    induction f using Quotient.inductionOn with
    | _ f => exact ⟨represented ⟨f.summand, f.base, InducedCategory.homMk f.leg⟩, rfl⟩

instance stabilizedForgetEssSurj (A : ExactStructureData E) : (stabilizedForget A).EssSurj where
  mem_essImage X := by
    obtain ⟨I, h⟩ := hasMarks A X.interval
    exact ⟨⟨X.denominator, I⟩, ⟨eqToIso (Specs.MarkedIntervals.Action.Objects.ext rfl h)⟩⟩

theorem stabilizedForget_isEquivalence : Specs.MarkedIntervals.StabilizedForgetIsEquivalence.{u,v} :=
  fun A => { }

def forgetEquivalence (A : ExactStructureData E) : Marked A ≌ Specs.MarkedIntervals.Bare A :=
  letI := forget_isEquivalence A
  (forget A).asEquivalence

def stabilizedForgetEquivalence (A : ExactStructureData E) : StabilizedMarked A ≌ StabilizedBare A :=
  letI := stabilizedForget_isEquivalence A
  (stabilizedForget A).asEquivalence

end KTheoryFoundations.MarkedIntervals
