import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin

namespace JointGeometry.GEO13

open FirstOrder Set

universe u v w i

noncomputable section

abbrev orderedRingLanguage := Specs.JointGeometry.GEO13_OMin.orderedRingLanguage
abbrev orderedRingStructure := @Specs.JointGeometry.GEO13_OMin.orderedRingStructure
set_option linter.checkUnivs false in
abbrev Expansion := @Specs.JointGeometry.GEO13_OMin.Expansion
abbrev pureExpansion := @Specs.JointGeometry.GEO13_OMin.pureExpansion
abbrev Definable := @Specs.JointGeometry.GEO13_OMin.Definable
abbrev Definable₁ := @Specs.JointGeometry.GEO13_OMin.Definable₁
abbrev DefinableMap := @Specs.JointGeometry.GEO13_OMin.DefinableMap
abbrev openInterval := @Specs.JointGeometry.GEO13_OMin.openInterval
abbrev IsOMinimal := @Specs.JointGeometry.GEO13_OMin.IsOMinimal
abbrev IsPolynomiallyBounded := @Specs.JointGeometry.GEO13_OMin.IsPolynomiallyBounded
abbrev openBox := @Specs.JointGeometry.GEO13_OMin.openBox
abbrev boxAround := @Specs.JointGeometry.GEO13_OMin.boxAround
abbrev euclideanLength := @Specs.JointGeometry.GEO13_OMin.euclideanLength
abbrev IsRelClopen := @Specs.JointGeometry.GEO13_OMin.IsRelClopen
abbrev DefinablyConnected := @Specs.JointGeometry.GEO13_OMin.DefinablyConnected
abbrev IsDefinablyConnectedComponent := @Specs.JointGeometry.GEO13_OMin.IsDefinablyConnectedComponent
abbrev IsDefinablePath := @Specs.JointGeometry.GEO13_OMin.IsDefinablePath
abbrev DefinablyPathConnected := @Specs.JointGeometry.GEO13_OMin.DefinablyPathConnected

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

set_option linter.style.haveILetI false in
/-- Allowing parameters from the whole field is equivalent to using a finite parameter set. -/
theorem definable_iff_finite_parameters (E : Expansion.{u, v, w} F) {ι : Type i}
    (s : Set (ι → F)) :
    letI := E.interpretation
    Definable E s ↔ ∃ A : Finset F, (A : Set F).Definable E.language s := by
  letI := E.interpretation
  change (Set.univ : Set F).Definable E.language s ↔
    ∃ A : Finset F, (A : Set F).Definable E.language s
  rw [Set.definable_iff_finitely_definable]
  simp

/-- The field-valued Euclidean length is the nonnegative square root of the sum of squares. -/
theorem euclideanLength_spec {n : ℕ} (x : Fin n → F) :
    0 ≤ euclideanLength x ∧ euclideanLength x ^ 2 = ∑ k, x k ^ 2 :=
  Classical.choose_spec (Specs.JointGeometry.GEO13_OMin.exists_nonnegative_square_root
    (a := ∑ k, x k ^ 2) (Finset.sum_nonneg fun k _ => sq_nonneg (x k)))

end

end JointGeometry.GEO13
