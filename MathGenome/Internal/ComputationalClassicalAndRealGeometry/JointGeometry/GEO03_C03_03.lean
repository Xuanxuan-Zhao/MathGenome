import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C03_03_Inertia
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace JointGeometry.QuadricClassification

open Matrix
open QuadricClassificationSpec (homogenizeType equationEquivalentType)

abbrev homogenize : homogenizeType := QuadricClassificationSpec.homogenize
abbrev EquationEquivalent : equationEquivalentType := QuadricClassificationSpec.EquationEquivalent

theorem homogenize_eval : QuadricClassificationSpec.homogenizeEval := by
  intro ι _ q x t
  change Sum.elim x (fun _ : Unit => t) ⬝ᵥ
      (fromBlocks q.A (of fun i (_ : Unit) => q.b i)
        (of fun (_ : Unit) j => q.b j) (of fun (_ _ : Unit) => q.c) *ᵥ
        Sum.elim x (fun _ : Unit => t)) =
    x ⬝ᵥ (q.A *ᵥ x) + 2 * t * (q.b ⬝ᵥ x) + q.c * t ^ 2
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  change x ⬝ᵥ (q.A *ᵥ x + (of fun i (_ : Unit) => q.b i) *ᵥ (fun _ => t)) +
    (fun _ : Unit => t) ⬝ᵥ ((of fun (_ : Unit) j => q.b j) *ᵥ x +
      (of fun (_ _ : Unit) => q.c) *ᵥ (fun _ => t)) = _
  have hcol : (of fun i (_ : Unit) => q.b i) *ᵥ (fun _ => t) = t • q.b := by
    ext i
    simp [mulVec, dotProduct, mul_comm]
  rw [hcol, dotProduct_add, dotProduct_smul, dotProduct_comm x q.b]
  simp only [smul_eq_mul]
  have hlast : (fun _ : Unit => t) ⬝ᵥ ((of fun (_ : Unit) j => q.b j) *ᵥ x +
      (of fun (_ _ : Unit) => q.c) *ᵥ (fun _ => t)) =
        t * ((q.b ⬝ᵥ x) + q.c * t) := by
    simp [dotProduct, mulVec]
  rw [hlast]
  ring

theorem affine_chart : QuadricClassificationSpec.affineChart := by
  intro ι _ q x hx
  rw [Quadrics.mem_zeroLocus_mk]
  have h := homogenize_eval q x 1
  have h' : Quadrics.homogeneousEval (homogenize q) (Sum.elim x (fun _ => 1)) =
      Quadrics.affineEval q x := by
    simpa [QuadricsSpec.affineEval] using h
  rw [h']

theorem at_infinity : QuadricClassificationSpec.atInfinity := by
  intro ι _ q x hx
  rw [Quadrics.mem_zeroLocus_mk]
  have h : Quadrics.homogeneousEval (homogenize q) (Sum.elim x (fun _ => 0)) =
      x ⬝ᵥ (q.A *ᵥ x) := by
    simpa using homogenize_eval q x 0
  rw [h]

theorem linear_classification : QuadricClassificationSpec.linearClassification := by
  intro V W _ _ _ _ _ _ Q R p m z p' m' z' hQ hR
  obtain ⟨f, hf⟩ := (Inertia.normal_form_iff_indices R p' m' z').mpr hR
  constructor
  · rintro ⟨e, he⟩
    have hnormal : Inertia.IsSignedNormalForm Q (e.trans f) := by
      intro x
      exact (he x).trans (hf (e x))
    exact Inertia.indices_unique Q hQ
      ((Inertia.normal_form_iff_indices Q p' m' z').mp ⟨e.trans f, hnormal⟩)
  · rintro ⟨rfl, rfl, rfl⟩
    obtain ⟨e, he⟩ := (Inertia.normal_form_iff_indices Q p m z).mpr hQ
    refine ⟨e.trans f.symm, fun x => ?_⟩
    rw [LinearEquiv.trans_apply, hf, f.apply_symm_apply]
    exact he x

theorem scaled_classification : QuadricClassificationSpec.scaledClassification := by
  intro V W _ _ _ _ _ _ Q R p m z p' m' z' hQ hR
  constructor
  · rintro ⟨e, a, ha, he⟩
    have he' : ∃ e : V ≃ₗ[ℝ] W, ∀ x, Q x = (a • R) (e x) := ⟨e, he⟩
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · obtain ⟨hp, hm, hz⟩ :=
        (linear_classification Q (a • R) hQ (Inertia.indices_smul_neg R hneg hR)).mp he'
      exact ⟨hz, Or.inr ⟨hp, hm⟩⟩
    · obtain ⟨hp, hm, hz⟩ :=
        (linear_classification Q (a • R) hQ (Inertia.indices_smul_pos R hpos hR)).mp he'
      exact ⟨hz, Or.inl ⟨hp, hm⟩⟩
  · rintro ⟨hz, h | h⟩
    · obtain ⟨e, he⟩ := (linear_classification Q R hQ hR).mpr ⟨h.1, h.2, hz⟩
      exact ⟨e, 1, one_ne_zero, fun x => by simpa only [one_mul] using he x⟩
    · have hneg : (-1 : ℝ) < 0 := neg_lt_zero.mpr zero_lt_one
      obtain ⟨e, he⟩ :=
        (linear_classification Q ((-1 : ℝ) • R) hQ
          (Inertia.indices_smul_neg R hneg hR)).mpr ⟨h.1, h.2, hz⟩
      exact ⟨e, -1, neg_ne_zero.mpr one_ne_zero, he⟩

theorem projective_classification : QuadricClassificationSpec.projectiveClassification := by
  intro ι κ _ _ _ _ H J hH hJ p m z p' m' z' hindicesH hindicesJ
  rw [← scaled_classification _ _ hindicesH hindicesJ]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ H hH
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ J hJ
  change (a : ℝ) • H = (Projectivization.mk ℝ H hH).rep at ha
  change (b : ℝ) • J = (Projectivization.mk ℝ J hJ).rep at hb
  change (∃ (e : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (c : ℝ), c ≠ 0 ∧
      ∀ x, Quadrics.homogeneousEval (Projectivization.mk ℝ H hH).rep x =
        c * Quadrics.homogeneousEval (Projectivization.mk ℝ J hJ).rep (e x)) ↔ _
  simp only [← ha, ← hb, Quadrics.smul_homogeneousEval]
  constructor
  · rintro ⟨e, c, hc, he⟩
    refine ⟨e, c * (b : ℝ) / (a : ℝ), div_ne_zero (mul_ne_zero hc b.ne_zero) a.ne_zero, ?_⟩
    intro x
    rw [Inertia.matrix_quadratic_eval H x, Inertia.matrix_quadratic_eval J (e x)]
    apply mul_left_cancel₀ a.ne_zero
    have hx : (a : ℝ) * QuadricsSpec.homogeneousEval H x =
        c * ((b : ℝ) * QuadricsSpec.homogeneousEval J (e x)) := he x
    rw [hx]
    field_simp [a.ne_zero]
  · rintro ⟨e, c, hc, he⟩
    refine ⟨e, (a : ℝ) * c / (b : ℝ), div_ne_zero (mul_ne_zero a.ne_zero hc) b.ne_zero, ?_⟩
    intro x
    change (a : ℝ) * QuadricsSpec.homogeneousEval H x =
      _ * ((b : ℝ) * QuadricsSpec.homogeneousEval J (e x))
    rw [← Inertia.matrix_quadratic_eval H x, ← Inertia.matrix_quadratic_eval J (e x), he x]
    field_simp [b.ne_zero]

end JointGeometry.QuadricClassification
