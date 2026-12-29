import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_01

noncomputable section
open scoped ContDiff
open Module
namespace JointExpansions.AN19

/-- Smooth submanifold in regular level set form. B is the differential
of the defining map, viewed in the algebraic dual (all spaces finite
dimensional). On ker B the lift differential is injective, kills the
Liouville form and has isotropic image of half dimension. -/
def Expected.phaseGeometry : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {N : ℕ} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}, NondegeneratePhase Ω φ →
    let G := fun q => (fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ Z (E N))
    ContDiffOn ℝ ∞ G Ω ∧
    criticalSet Ω φ = {q ∈ Ω | G q = 0} ∧
    ContDiffOn ℝ ∞ (phaseLift φ) Ω ∧
    ∀ q ∈ criticalSet Ω φ,
      let B : (Z × E N) →ₗ[ℝ] Dual ℝ (E N) :=
        (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ G q).toLinearMap
      let L := fderiv ℝ (phaseLift φ) q
      Function.Surjective B ∧ finrank ℝ (LinearMap.ker B) = finrank ℝ Z ∧
      (phaseLift φ q).2 ≠ 0 ∧
      (∀ r : ℝ, 0 < r → (q.1, r • q.2) ∈ criticalSet Ω φ ∧
        phaseLift φ (q.1, r • q.2) = (q.1, r • (phaseLift φ q).2)) ∧
      Set.InjOn L (LinearMap.ker B) ∧
      ∀ v ∈ LinearMap.ker B, (phaseLift φ q).2 (L v).1 = 0 ∧
        ∀ w ∈ LinearMap.ker B, (L v).2 (L w).1 = (L w).2 (L v).1

end JointExpansions.AN19
