import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_03_Inertia
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Quadrics
import MathGenome.Internal.D05.M11.Inertia
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointGeometry.Inertia

open scoped BigOperators

abbrev IsSignedNormalForm := @InertiaSpec.IsSignedNormalForm
abbrev HasIndices := @InertiaSpec.HasIndices

private theorem sum_sq_polar {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ i, (a i + b i) ^ 2) - (∑ i, a i ^ 2) - (∑ i, b i ^ 2) =
      2 * ∑ i, a i * b i := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem normal_form_pairing_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {p m z : ℕ}
    (e : V ≃ₗ[ℝ] InertiaSpec.Coordinates p m z) :
    Specs.D05.M11.Inertia.IsNormalForm Q.associated e ↔ IsSignedNormalForm Q e := by
  constructor
  · intro h x
    simpa only [QuadraticMap.associated_eq_self_apply, pow_two] using h x x
  · intro h x y
    have hB := QuadraticMap.associated_isSymm ℝ Q x y
    have hxy := h (x + y)
    simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply] at hxy
    have hp := sum_sq_polar (e x).1 (e y).1
    have hm := sum_sq_polar (e x).2.1 (e y).2.1
    have hadd : Q (x + y) - Q x - Q y = 2 * Q.associated x y := by
      rw [← QuadraticMap.associated_eq_self_apply ℝ Q (x + y),
        ← QuadraticMap.associated_eq_self_apply ℝ Q x,
        ← QuadraticMap.associated_eq_self_apply ℝ Q y]
      simp only [map_add, LinearMap.add_apply]
      rw [← hB]
      ring
    linarith [h x, h y]

theorem normal_form_exists : InertiaSpec.normalFormExists := by
  intro V _ _ _ Q
  obtain ⟨p, m, z, e, he⟩ :=
    D05.M11.Inertia.normal_form_exists Q.associated ⟨QuadraticMap.associated_isSymm ℝ Q⟩
  exact ⟨p, m, z, e, (normal_form_pairing_iff Q e).mp he⟩

theorem indices_unique : InertiaSpec.indicesUnique := by
  intro V _ _ Q p m z p' m' z' h h'
  exact ⟨h.1.unique h'.1, h.2.1.unique h'.2.1, h.2.2.symm.trans h'.2.2⟩

private theorem indices_of_normal_form {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) {p m z : ℕ}
    {e : V ≃ₗ[ℝ] InertiaSpec.Coordinates p m z} (he : IsSignedNormalForm Q e) :
    HasIndices Q p m z := by
  obtain ⟨hp, hm, hz, _, _⟩ :=
    D05.M11.Inertia.intrinsic_invariants Q.associated e ((normal_form_pairing_iff Q e).mpr he)
  refine ⟨?_, ?_, hz⟩
  · simpa only [QuadraticMap.associated_eq_self_apply] using hp
  · simpa only [QuadraticMap.associated_eq_self_apply] using hm

theorem normal_form_iff_indices : InertiaSpec.normalFormIffIndices := by
  intro V _ _ _ Q p m z
  constructor
  · rintro ⟨e, he⟩
    exact indices_of_normal_form Q he
  · intro h
    obtain ⟨p', m', z', e, he⟩ := normal_form_exists Q
    obtain ⟨rfl, rfl, rfl⟩ := indices_unique Q (indices_of_normal_form Q he) h
    exact ⟨e, he⟩

theorem congruence_iff : InertiaSpec.congruenceIff := by
  intro V W _ _ _ _ _ _ Q R p m z p' m' z' hQ hR
  obtain ⟨e, he⟩ := (normal_form_iff_indices Q p m z).mpr hQ
  obtain ⟨f, hf⟩ := (normal_form_iff_indices R p' m' z').mpr hR
  have H := D05.M11.Inertia.congruence_classification Q.associated R.associated e f
    ((normal_form_pairing_iff Q e).mpr he) ((normal_form_pairing_iff R f).mpr hf)
  rw [← H]
  constructor
  · rintro ⟨g, hg⟩
    have hcomp : Q = R.comp g.toLinearMap := QuadraticMap.ext hg
    refine ⟨g, fun x y => ?_⟩
    calc
      Q.associated x y = (R.comp g.toLinearMap).associated x y := by rw [hcomp]
      _ = R.associated (g x) (g y) := by rw [QuadraticMap.associated_comp]; rfl
  · rintro ⟨g, hg⟩
    exact ⟨g, fun x => by simpa only [QuadraticMap.associated_eq_self_apply] using hg x x⟩

private theorem radical_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {c : ℝ} (hc : c ≠ 0) :
    LinearMap.ker (c • Q).associated = LinearMap.ker Q.associated := by
  rw [map_smul]
  ext x
  simp [LinearMap.mem_ker, LinearMap.smul_apply, hc]

theorem indices_smul_pos : InertiaSpec.indicesSmulPos := by
  intro V _ _ Q c p m z hc h
  unfold InertiaSpec.HasIndices at h ⊢
  refine ⟨?_, ?_, (congrArg (fun U : Submodule ℝ V => Module.finrank ℝ U)
    (radical_smul Q hc.ne')).trans h.2.2⟩
  · simpa only [smul_apply, smul_pos_iff_of_pos_left hc] using h.1
  · simpa only [smul_apply, smul_neg_iff_of_pos_left hc] using h.2.1

theorem indices_smul_neg : InertiaSpec.indicesSmulNeg := by
  intro V _ _ Q c p m z hc h
  unfold InertiaSpec.HasIndices at h ⊢
  refine ⟨?_, ?_, (congrArg (fun U : Submodule ℝ V => Module.finrank ℝ U)
    (radical_smul Q hc.ne)).trans h.2.2⟩
  · simpa only [smul_apply, smul_pos_iff_of_neg_left hc] using h.2.1
  · simpa only [smul_apply, smul_neg_iff_of_neg_left hc] using h.1

theorem matrix_quadratic_eval : InertiaSpec.matrixQuadraticEval := by
  intro ι _ _ H x
  exact Matrix.toBilin'_apply' (H : Matrix ι ι ℝ) x x

theorem matrix_quadratic_pairing : InertiaSpec.matrixQuadraticPairing := by
  intro ι _ _ H x y
  let M : Matrix ι ι ℝ := H
  have hM : M.IsSymm := H.property
  have hB := Matrix.isSymm_toBilin'_iff_isSymm.mpr hM
  change (M.toBilin'.toQuadraticMap).associated x y = QuadricsSpec.pairing H x y
  rw [QuadraticMap.associated_left_inverse ℝ hB.eq]
  exact Matrix.toBilin'_apply' M x y

end JointGeometry.Inertia
