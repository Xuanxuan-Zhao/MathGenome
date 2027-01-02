import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.NormingState
import MathGenome.FunctionalAnalysis.Topics.ExpandedFA.CStar

namespace IndexGeometry.AN10.NormingState
open ExpandedFA.CStar
open scoped ComplexOrder
universe u

theorem exists_norming_state : Spec.exists_norming_state.{u} := by
  intro A _ a ha
  have ha' : (a : Unitization ℂ A) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [Unitization.norm_inr]
    exact norm_pos_iff.mpr ha
  let := nontrivial_of_ne _ _ ha'
  obtain ⟨ψ, hψ⟩ := FaithfulGNS.norming_state (Unitization ℂ A) a ha'
  obtain ⟨_, _, _, _, _, hb⟩ :=
    PositiveFunctionals.continuity_and_norm _ ψ.val ψ.property.1
  let f := ψ.val.comp (Unitization.inrHom ℂ ℂ A)
  have bound (x : A) : ‖f x‖ ≤ 1 * ‖x‖ := by
    change ‖ψ.val (x : Unitization ℂ A)‖ ≤ 1 * ‖x‖
    simpa only [ψ.property.2, Complex.one_re, Unitization.norm_inr] using
      hb (x : Unitization ℂ A)
  let φ := f.mkContinuous 1 bound
  have square (x : A) :
      φ (star x * x) = ψ.val (star (x : Unitization ℂ A) * (x : Unitization ℂ A)) := by
    change ψ.val ((star x * x : A) : Unitization ℂ A) = _
    rw [Unitization.inr_mul, Unitization.inr_star]
  have he : φ (star a * a) = (‖a‖ : ℂ) ^ 2 := by
    rw [square, hψ, Unitization.norm_inr, Complex.ofReal_pow]
  refine ⟨φ, ⟨?_, le_antisymm (f.mkContinuous_norm_le zero_le_one bound) ?_⟩, he⟩
  · intro x
    rw [square]
    have h := (PositiveFunctionals.schwarz _ ψ.val ψ.property.1).1 (x : Unitization ℂ A)
    exact Complex.nonneg_iff.mpr ⟨h.2, h.1.symm⟩
  · have h := φ.le_opNorm (star a * a)
    rw [he, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      CStarRing.norm_star_mul_self, ← sq] at h
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (pow_pos (norm_pos_iff.mpr ha) 2)

end IndexGeometry.AN10.NormingState
