import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BQuaternion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SpinCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.AutomaticSmoothness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open scoped Quaternion ContDiff Manifold Matrix Matrix.Norms.Operator
open Specs.GeoEleven.QuaternionMatrices Specs.GeoEleven.QuaternionAction
  Specs.GeoEleven.MatrixModels

namespace JointTopology.Bundles.BQuaternion

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem halfAngle (q : ℍ) (hq : ‖q‖ = 1) :
    ∃ (v : ℍ) (θ : ℝ), v.re = 0 ∧ ‖v‖ = 1 ∧
      q = ↑(Real.cos (θ / 2)) + Real.sin (θ / 2) • v ∧ q * v * star q = v := by
  have hs : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
  have hsq : ‖q.im‖ ^ 2 = 1 - q.re ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
    have hi : Quaternion.normSq q.im + q.re ^ 2 = Quaternion.normSq q := by
      simp only [Quaternion.normSq_def', Quaternion.im, QuaternionAlgebra.im]
      ring
    exact eq_sub_of_add_eq (hi.trans hs)
  have hc : Real.cos (Real.arccos q.re) = q.re :=
    Real.cos_arccos (by nlinarith [sq_nonneg ‖q.im‖]) (by nlinarith [sq_nonneg ‖q.im‖])
  have ht : Real.sin (Real.arccos q.re) = ‖q.im‖ := by
    rw [Real.sin_arccos, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have axis : ∃ v : ℍ, v.re = 0 ∧ ‖v‖ = 1 ∧ ‖q.im‖ • v = q.im := by
    by_cases h : q.im = 0
    · let i : ℍ := ⟨0, 1, 0, 0⟩
      refine ⟨i, rfl, ?_, by simp [h]⟩
      have hi : ‖i‖ * ‖i‖ = 1 := by
        rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        norm_num [i]
      nlinarith [norm_nonneg i]
    · have hn := norm_ne_zero_iff.mpr h
      refine ⟨‖q.im‖⁻¹ • q.im, by simp, ?_, smul_inv_smul₀ hn _⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  obtain ⟨v, hv, hn, he⟩ := axis
  refine ⟨v, 2 * Real.arccos q.re, hv, hn, ?_, ?_⟩
  · rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), hc, ht, he, Quaternion.re_add_im]
  · have comm : q * v = v * q := by
      calc
        q * v = ((q.re : ℍ) + ‖q.im‖ • v) * v := by rw [he, Quaternion.re_add_im]
        _ = v * ((q.re : ℍ) + ‖q.im‖ • v) := by
          rw [add_mul, mul_add, Quaternion.coe_commutes, smul_mul_assoc, mul_smul_comm]
        _ = v * q := by rw [he, Quaternion.re_add_im]
    rw [comm, mul_assoc, Quaternion.self_mul_star, hs, Quaternion.coe_one, mul_one]

private theorem continuousEquivalence :
    ∃ e : UnitQuaternion ≃* SU₂, Continuous e ∧ Continuous e.symm ∧
      ∀ U, (e.symm U : ℍ) = matrixQuaternionValue (subgroupMatrixValValue SU₂ U) := by
  obtain ⟨_, _, e, he, hi, _, hq⟩ := GeoEleven.QuaternionMatrices.unitQuaternionSU2
  exact ⟨e, he.continuous, hi.continuous, hq⟩

/-- Automatic smoothness allows the SU(2) charts from the covering theorem
to be used with the quaternion matrix equivalence. -/
private theorem matrixEquivalence [ChartedSpace SU2Model SU₂]
    [LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂] :
    ∃ e : UnitQuaternion ≃* SU₂,
      IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, SU2Model) ∞ e ∧
      IsHomeomorph e ∧
      ∀ U, (e.symm U : ℍ) = matrixQuaternionValue (subgroupMatrixValValue SU₂ U) := by
  let : T2Space SU₂ := (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).t2Space
  let : SecondCountableTopology SU₂ :=
    (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).secondCountableTopology
  let : LieGroup (𝓡 3) ∞ UnitQuaternion := GeoEleven.QuaternionMatrices.unitQuaternionLieGroup
  obtain ⟨e, he, hi, hq⟩ := continuousEquivalence
  let D : Diffeomorph (𝓡 3) 𝓘(ℝ, SU2Model) UnitQuaternion SU₂ ∞ :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := GeoEleven.continuousHomomorphism_smooth
        (E := EuclideanSpace ℝ (Fin 3)) (F := SU2Model) e.toMonoidHom he
      contMDiff_invFun := GeoEleven.continuousHomomorphism_smooth
        (E := SU2Model) (F := EuclideanSpace ℝ (Fin 3)) e.symm.toMonoidHom hi }
  exact ⟨e, D.isLocalDiffeomorph, D.toHomeomorph.isHomeomorph, hq⟩

theorem quaternionCover : Contracts.quaternionCoverType := by
  obtain ⟨c, d, hc, hSU, hd, hSO, f, hmat, _, hlocal, ⟨⟨hcov, hsurj, _⟩, _⟩,
    ⟨z, hz, _, hk⟩, _⟩ := GeoEleven.D02.spinCover
  let : ChartedSpace SU2Model SU₂ := c
  let : ChartedSpace SO3Model SO₃ := d
  let : IsManifold 𝓘(ℝ, SU2Model) ∞ SU₂ := hc
  let : LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂ := hSU
  obtain ⟨e, hel, he, hq⟩ := matrixEquivalence
  let p := f.comp e.toMonoidHom
  have hp (q : UnitQuaternion) :
      subgroupMatrixValValue SO₃ (p q) = conjugationMatrix (q : ℍ) := by
    change subgroupMatrixValValue SO₃ (f (e q)) = _
    rw [hmat, ← hq, e.symm_apply_apply]
  have surj : Function.Surjective p := hsurj.comp e.surjective
  refine ⟨GeoEleven.QuaternionMatrices.unitQuaternionLieGroup,
    GeoEleven.SU2Sphere.unitQuaternionSimplyConnected, d, hd, hSO, p, hp, ?_,
    fun x => (hel x).comp 𝓘(ℝ, SO3Model) SO₃ (hlocal (e x)), ?_, surj, ?_, ?_⟩
  · intro q v hv
    rw [hp]
    exact (GeoEleven.QuaternionAction.quaternionConjugationIsometry q v hv).2.2
  · exact hcov.comp_homeomorph (he.homeomorph e)
  · intro q
    have hz' : (e.symm z : ℍ) = -1 := by
      rw [hq, hz]
      ext <;> simp [matrixQuaternionValue]
    change f (e q) = 1 ↔ _
    rw [hk, ← e.map_one, e.injective.eq_iff, ← e.eq_symm_apply, ← hz']
    exact or_congr Subtype.ext_iff Subtype.ext_iff
  · intro g
    obtain ⟨q, rfl⟩ := surj g
    obtain ⟨v, θ, hv, hn, ht, hfix⟩ := halfAngle q (norm_eq_of_mem_sphere q)
    exact ⟨q, v, θ, rfl, hv, hn, ht, hfix⟩

end JointTopology.Bundles.BQuaternion
