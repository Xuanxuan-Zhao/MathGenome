import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_PARAM

open Filter Topology Set
namespace FourVolumes.AN05.Expected
open Sheets

/-- On any adapted representative with the density of Theorem 7.3, the fixed
pulled-back discriminant works at every point. Weak germs are given in reduced
ambient coordinates by their values on the regular part, locally restrictions
of holomorphic functions there, bounded after shrinking about the germ point.
Values of f elsewhere are immaterial. -/
def branchDenominator : Prop :=
  ∀ {n d : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d} (a : ProjectionData b)
    (c : Fin n → ℂ) {k : ℕ} (g : Fin k → Cn n → ℂ)
    (r : Trans n d → ℝ) (s : Polyradius d),
    let Z := (base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g
    let h := rep (projectionDelta a.Q) ∘ base b
    let R := {x | ∃ m, ReducedRegularAt Z x m}
    Adapted a c g r s → Z ⊆ closure {x ∈ Z | h x ≠ 0} →
    HolomorphicOn h (base b ⁻¹' polydisc 0 s) ∧
    ∀ y ∈ Z,
      (∀ S T : AnalyticSetGerm y, RepresentsGerm S Z → GermBranch S T →
        ∀ B, RepresentsGerm T B → ∃ᶠ x in 𝓝 y, x ∈ B ∧ h x ≠ 0) ∧
      ∀ (f : Cn n → ℂ) (V : Set (Cn n)), IsOpen V → y ∈ V →
        (∃ M : ℝ, ∀ x ∈ V ∩ R, ‖f x‖ ≤ M) →
        (∀ x ∈ V ∩ R, ∃ (U : Set (Cn n)) (F : Cn n → ℂ),
          IsOpen U ∧ x ∈ U ∧ HolomorphicOn F U ∧ EqOn F f (U ∩ V ∩ R)) →
        ∃ (W : Set (Cn n)) (G : Cn n → ℂ), IsOpen W ∧ y ∈ W ∧ W ⊆ V ∧
          HolomorphicOn G W ∧ EqOn G (h * f) (W ∩ R)

end FourVolumes.AN05.Expected
