import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Quadrics
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_01
import Mathlib.LinearAlgebra.Matrix.Dual

open Matrix

namespace JointGeometry.Quadrics

open Projective

@[inherit_doc QuadricPolaritySpec.polarSubspace]
noncomputable abbrev polarSubspace := @QuadricPolaritySpec.polarSubspace

variable {K ι : Type*} [Field K] [Fintype ι]

private theorem polar_subspace_mk (H : HomogeneousQuadric K ι) (x : ι → K) (hx : x ≠ 0) :
    polarSubspace H (Projectivization.mk K x hx) =
      (dotProductBilin K K ((H : Matrix ι ι K) *ᵥ x)).ker := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  change (a : K) • x = _ at ha
  change (dotProductBilin K K ((H : Matrix ι ι K) *ᵥ
    (Projectivization.mk K x hx).rep)).ker = _
  rw [← ha, Matrix.mulVec_smul, map_smul]
  ext y
  simp only [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero,
    a.ne_zero, false_or]

private theorem polar_covector_apply (H : HomogeneousQuadric K ι) (x y : ι → K) :
    dotProductBilin K K ((H : Matrix ι ι K) *ᵥ x) y = pairing H x y := by
  change ((H : Matrix ι ι K) *ᵥ x) ⬝ᵥ y = pairing H x y
  rw [dotProduct_comm]
  exact pairing_comm H y x

variable [DecidableEq ι]

private theorem mulVec_ne_zero_of_nonsingular (H : HomogeneousQuadric K ι)
    (hH : IsNonsingular H) {x : ι → K} (hx : x ≠ 0) :
    (H : Matrix ι ι K) *ᵥ x ≠ 0 := by
  intro h
  apply hx
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hH) (by simpa using h)

private theorem dot_covector_ne_zero {u : ι → K} (hu : u ≠ 0) :
    dotProductBilin K K u ≠ 0 := by
  intro h
  apply hu
  exact (dotProductEquiv K ι).injective (h.trans (map_zero (dotProductEquiv K ι)).symm)

private theorem mulVec_inverse (H : HomogeneousQuadric K ι)
    (hH : IsNonsingular H) (u : ι → K) :
    (H : Matrix ι ι K) *ᵥ ((H : Matrix ι ι K)⁻¹ *ᵥ u) = u := by
  have hdet : IsUnit (H : Matrix ι ι K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

theorem polar_coordinates (_h2 : (2 : K) ≠ 0) (_hdim : 3 ≤ Fintype.card ι)
    (H : HomogeneousQuadric K ι) (hH : IsNonsingular H) (x : ι → K) (hx : x ≠ 0) :
    (H : Matrix ι ι K) *ᵥ x ≠ 0 ∧
      polarSubspace H (Projectivization.mk K x hx) =
        (dotProductBilin K K ((H : Matrix ι ι K) *ᵥ x)).ker :=
  ⟨mulVec_ne_zero_of_nonsingular H hH hx, polar_subspace_mk H x hx⟩

theorem polar_bijection (_h2 : (2 : K) ≠ 0) (_hdim : 3 ≤ Fintype.card ι)
    (H : HomogeneousQuadric K ι) (hH : IsNonsingular H) :
    Function.Injective (polarSubspace H) ∧
      Set.range (polarSubspace H) = {W | IsHyperplane W} := by
  have hnc (p : Projectivization K (ι → K)) :
      dotProductBilin K K ((H : Matrix ι ι K) *ᵥ p.rep) ≠ 0 :=
    dot_covector_ne_zero (mulVec_ne_zero_of_nonsingular H hH p.rep_nonzero)
  constructor
  · intro p q hpq
    obtain ⟨a, _, ha⟩ := (kernel_eq_iff _ _ (hnc p) (hnc q)).mp hpq
    have hc : (H : Matrix ι ι K) *ᵥ q.rep = a • ((H : Matrix ι ι K) *ᵥ p.rep) := by
      apply (dotProductEquiv K ι).injective
      rw [map_smul]
      exact ha
    have hv : q.rep = a • p.rep :=
      (Matrix.mulVec_injective_iff_isUnit.mpr hH) (by rw [Matrix.mulVec_smul, hc])
    symm
    calc
      q = Projectivization.mk K q.rep q.rep_nonzero := q.mk_rep.symm
      _ = Projectivization.mk K p.rep p.rep_nonzero :=
        (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a, hv.symm⟩
      _ = p := p.mk_rep
  · ext W
    change (∃ p, polarSubspace H p = W) ↔ IsHyperplane W
    constructor
    · rintro ⟨p, rfl⟩
      exact (hyperplane_iff_kernel _).mpr ⟨_, hnc p, rfl⟩
    · intro hW
      obtain ⟨ℓ, hℓ, hker⟩ := (hyperplane_iff_kernel W).mp hW
      let u := (dotProductEquiv K ι).symm ℓ
      have hu : dotProductBilin K K u = ℓ := (dotProductEquiv K ι).apply_symm_apply ℓ
      have hpre := mulVec_inverse H hH u
      have hx : (H : Matrix ι ι K)⁻¹ *ᵥ u ≠ 0 := by
        intro hz
        rw [hz, Matrix.mulVec_zero] at hpre
        exact hℓ (by rw [← hu, ← hpre, map_zero])
      refine ⟨Projectivization.mk K _ hx, ?_⟩
      rw [polar_subspace_mk, hpre, hu, hker]

theorem polar_reciprocity (_h2 : (2 : K) ≠ 0) (_hdim : 3 ≤ Fintype.card ι)
    (H : HomogeneousQuadric K ι) (_hH : IsNonsingular H)
    (p q : Projectivization K (ι → K)) :
    q ∈ pointSet (polarSubspace H p) ↔ p ∈ pointSet (polarSubspace H q) := by
  induction p using Projectivization.ind with
  | h x hx =>
    induction q using Projectivization.ind with
    | h y hy =>
      rw [polar_subspace_mk, polar_subspace_mk, incidence_iff, incidence_iff,
        polar_covector_apply, polar_covector_apply, pairing_comm H x y]

theorem polar_differential (h2 : (2 : K) ≠ 0) (_hdim : 3 ≤ Fintype.card ι)
    (H : HomogeneousQuadric K ι) (hH : IsNonsingular H) (x : ι → K) (hx : x ≠ 0) :
    linearTerm H x ≠ 0 ∧
      ∀ y, linearTerm H x y = 2 * (x ⬝ᵥ ((H : Matrix ι ι K) *ᵥ y)) := by
  refine ⟨?_, fun y => linearTerm_apply H x y⟩
  intro hz
  have hcov : dotProductBilin K K ((H : Matrix ι ι K) *ᵥ x) = 0 := by
    apply LinearMap.ext
    intro y
    have h := DFunLike.congr_fun hz y
    rw [linearTerm_apply, LinearMap.zero_apply] at h
    rw [polar_covector_apply, LinearMap.zero_apply]
    exact (mul_eq_zero.mp h).resolve_left h2
  exact dot_covector_ne_zero (mulVec_ne_zero_of_nonsingular H hH hx) hcov

theorem polar_tangent (h2 : (2 : K) ≠ 0) (_hdim : 3 ≤ Fintype.card ι)
    (H : HomogeneousQuadric K ι) (_hH : IsNonsingular H)
    (x : ι → K) (hx : x ≠ 0) (hzero : homogeneousEval H x = 0) :
    polarSubspace H (Projectivization.mk K x hx) = tangentSpace H x ∧
      Projectivization.mk K x hx ∈ pointSet (tangentSpace H x) := by
  change _ = (linearTerm H x).ker ∧ _ ∈ pointSet (linearTerm H x).ker
  constructor
  · rw [polar_subspace_mk]
    ext y
    simp only [LinearMap.mem_ker, linearTerm_apply, polar_covector_apply, mul_eq_zero, h2, false_or]
  · rw [incidence_iff, linearTerm_apply]
    change _ * homogeneousEval H x = 0
    rw [hzero, mul_zero]

theorem dual_tangent_equation (h2 : (2 : K) ≠ 0) (hdim : 3 ≤ Fintype.card ι)
    (H : HomogeneousQuadric K ι) (hH : IsNonsingular H) (u : ι → K) (hu : u ≠ 0) :
    (dotProductBilin K K u).ker ∈ polarSubspace H '' zeroLocus H ↔
      u ⬝ᵥ ((H : Matrix ι ι K)⁻¹ *ᵥ u) = 0 := by
  let x := (H : Matrix ι ι K)⁻¹ *ᵥ u
  have hpre : (H : Matrix ι ι K) *ᵥ x = u := mulVec_inverse H hH u
  have hx : x ≠ 0 := by
    intro hz
    apply hu
    simpa [hz] using hpre.symm
  let p := Projectivization.mk K x hx
  have hp : polarSubspace H p = (dotProductBilin K K u).ker := by
    rw [polar_subspace_mk, hpre]
  have hmem : p ∈ zeroLocus H ↔ u ⬝ᵥ x = 0 := by
    rw [mem_zeroLocus_mk]
    change x ⬝ᵥ ((H : Matrix ι ι K) *ᵥ x) = 0 ↔ _
    rw [hpre, dotProduct_comm]
  change _ ↔ u ⬝ᵥ x = 0
  rw [← hmem]
  constructor
  · rintro ⟨q, hq, heq⟩
    have hqp := (polar_bijection h2 hdim H hH).1 (heq.trans hp.symm)
    rwa [hqp] at hq
  · exact fun hz => ⟨p, hz, hp⟩

end JointGeometry.Quadrics
