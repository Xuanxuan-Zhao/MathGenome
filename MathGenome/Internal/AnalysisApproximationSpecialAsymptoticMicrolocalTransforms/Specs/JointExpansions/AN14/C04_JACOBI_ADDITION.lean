import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_JACOBI_ELLIPTIC

namespace Specs.JointExpansions.AN14.Jacobi

/-- Any meromorphic continuation in Theorem 4.6. -/
def continuation (r : ℂ → ℂ) (g : ℝ → ℝ) : Prop :=
  Meromorphic r ∧ ∀ x : ℝ, AnalyticAt ℂ r x ∧ r x = g x

/-- Theorem 4.7, with cleared identities on the whole common regular locus,
including zeros of H, and the quotients where defined. -/
def addition : Prop :=
  ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ S C D : ℂ → ℂ,
    continuation S (sn m) → continuation C (cn m) → continuation D (dn m) →
    ∀ u v : ℂ,
    let regular := fun z => AnalyticAt ℂ S z ∧ AnalyticAt ℂ C z ∧ AnalyticAt ℂ D z
    regular u → regular v → regular (u+v) →
    let H := 1 - m * S u ^ 2 * S v ^ 2
    let N := S u * C v * D v + S v * C u * D u
    let P := C u * C v - S u * S v * D u * D v
    let Q := D u * D v - m * S u * S v * C u * C v
    S (u+v) * H = N ∧ C (u+v) * H = P ∧ D (u+v) * H = Q ∧
      (H ≠ 0 → S (u+v) = N/H ∧ C (u+v) = P/H ∧ D (u+v) = Q/H)

end Specs.JointExpansions.AN14.Jacobi
