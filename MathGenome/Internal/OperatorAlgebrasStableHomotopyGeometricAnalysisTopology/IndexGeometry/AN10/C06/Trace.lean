import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.Trace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TraceData
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
namespace IndexGeometry.AN10.C06.Trace
open Star.Spec TraceData
open scoped ENNReal NNReal ComplexOrder
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : StarSubalgebra ℂ (Operator H)} {τ : Cone M → ℝ≥0∞}

abbrev IsFiniteTrace : Spec.IsFiniteTraceType.{u} := @Spec.IsFiniteTrace.{u}

private def unitCone (M : StarSubalgebra ℂ (Operator H)) : Cone M := ⟨1, zero_le_one⟩

private def plus (a b : Cone M) : Cone M :=
  ⟨a.val + b.val, add_nonneg a.property b.property⟩

private def upper (x : M) : Cone M :=
  ⟨(‖x‖ : ℂ) • (1 : M), smul_nonneg (Complex.zero_le_real.mpr (norm_nonneg x))
    (zero_le_one : (0 : Operator H) ≤ 1)⟩

private lemma upper_le (x : M) (hx : IsSelfAdjoint x) :
    x.val ≤ (upper x).val.val := by
  have h : IsSelfAdjoint x.val := congrArg Subtype.val hx
  change x.val ≤ (‖x.val‖ : ℂ) • (1 : Operator H)
  rw [Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
  exact h.le_algebraMap_norm_self

private lemma decomp (x : M) (hx : IsSelfAdjoint x) :
    ∃ a b : Cone M, x = a.val - b.val :=
  ⟨upper x, ⟨(upper x).val - x, sub_nonneg.mpr (upper_le x hx)⟩,
    (sub_sub_cancel _ _).symm⟩

private lemma monoTrace (ht : IsTrace M τ) (a b : Cone M) (h : a.val.val ≤ b.val.val) :
    τ a ≤ τ b := by
  let c : Cone M := ⟨b.val - a.val, sub_nonneg.mpr h⟩
  have e : plus a c = b := Subtype.ext (add_sub_cancel _ _)
  have k : τ (plus a c) = τ a + τ c := ht.2.1 a c
  rw [e] at k
  exact k.symm ▸ le_self_add

private lemma upper_value (ht : IsTrace M τ) (x : M) :
    τ (upper x) = (‖x‖₊ : ℝ≥0∞) * τ (unitCone M) :=
  ht.2.2.1 ‖x‖₊ (unitCone M)

private lemma finite (ht : IsTrace M τ) (hf : τ (unitCone M) < ⊤) (a : Cone M) :
    τ a < ⊤ := by
  have h : IsSelfAdjoint a.val := Subtype.ext a.property.star_eq
  apply lt_of_le_of_lt (monoTrace ht a (upper a.val) (upper_le _ h))
  rw [upper_value ht]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf

private lemma realExtension (ht : IsTrace M τ) (hf : τ (unitCone M) < ⊤) :
    ∃ g : M →L[ℝ] ℝ, ‖g‖ ≤ (τ (unitCone M)).toReal ∧
      ∀ (x : M) (a b : Cone M), (realPart x).val = a.val - b.val →
        g x = (τ a).toReal - (τ b).toReal := by
  have ha (a b : Cone M) : (τ (plus a b)).toReal = (τ a).toReal + (τ b).toReal := by
    rw [show τ (plus a b) = τ a + τ b from ht.2.1 a b,
      ENNReal.toReal_add (finite ht hf a).ne (finite ht hf b).ne]
  choose p q hp using fun x : M => decomp (realPart x).val (realPart x).property
  let F (x : M) := (τ (p x)).toReal - (τ (q x)).toReal
  have valF (x : M) (a b : Cone M) (h : (realPart x).val = a.val - b.val) :
      F x = (τ a).toReal - (τ b).toReal := by
    have e : plus (p x) b = plus a (q x) := by
      apply Subtype.ext
      change (p x).val + b.val = a.val + (q x).val
      exact sub_eq_sub_iff_add_eq_add.mp ((hp x).symm.trans h)
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [← ha, ← ha, e]
  let G : M →+ ℝ := {
    toFun := F
    map_zero' := by
      rw [valF 0 (unitCone M) (unitCone M) (by simp), sub_self]
    map_add' := by
      intro x y
      rw [valF (x+y) (plus (p x) (p y)) (plus (q x) (q y)) (by
        rw [map_add]
        change (realPart x).val + (realPart y).val = _ + _ - (_ + _)
        rw [hp x, hp y]
        abel), ha, ha]
      unfold F
      abel }
  let C := (τ (unitCone M)).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have bound (x : M) : G x ≤ C * ‖x‖ := by
    let y := (realPart x).val
    let b : Cone M := ⟨(upper y).val - y, sub_nonneg.mpr (upper_le y (realPart x).property)⟩
    change F x ≤ _
    rw [valF x (upper y) b (sub_sub_cancel _ _).symm, upper_value ht, ENNReal.toReal_mul,
      ENNReal.coe_toReal]
    apply (sub_le_self _ ENNReal.toReal_nonneg).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (realPart.norm_le x) hC
  have hG (x : M) : ‖G x‖ ≤ C * ‖x‖ := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨neg_le.mp (by simpa only [map_neg, norm_neg] using bound (-x)), bound x⟩
  let g := G.toRealLinearMap (AddMonoidHomClass.lipschitz_of_bound G C hG).continuous
  exact ⟨g, g.opNorm_le_bound hC hG, valF⟩

private lemma polarize (f : M →L[ℂ] ℂ)
    (h : ∀ x : M, f (star x * x) = f (x * star x)) (x y : M) :
    f (x * y) = f (y * x) := by
  have cross (a b : M) :
      f (star a * b) + f (star b * a) = f (a * star b) + f (b * star a) := by
    have e := h (a + b)
    simp only [star_add, add_mul, mul_add, map_add, h a, h b] at e
    linear_combination e
  have e := cross (star x) y
  have d := cross (star x) (Complex.I • y)
  simp only [star_star, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
    mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, map_neg, map_smul, smul_eq_mul] at e d
  apply mul_left_cancel₀ (show (2 : ℂ) * Complex.I ≠ 0 from
    mul_ne_zero two_ne_zero Complex.I_ne_zero)
  linear_combination Complex.I * e + d

theorem finiteExtension : Spec.FiniteExtension.{u} := by
  rintro H _ _ _ M τ ⟨ht, hf⟩
  obtain ⟨g, hg, hv⟩ := realExtension ht hf
  let f : M →L[ℂ] ℂ := StrongDual.extendRCLike g
  have agree (a : Cone M) : f a.val = ((τ a).toReal : ℂ) := by
    have h : IsSelfAdjoint a.val := Subtype.ext a.property.star_eq
    let z : Cone M := ⟨0, le_rfl⟩
    have hz : τ z = 0 := ht.1
    have g₁ := hv a.val a z (by rw [h.coe_realPart]; exact (sub_zero _).symm)
    have g₂ := hv (Complex.I • a.val) z z (by rw [realPart_I_smul, h.imaginaryPart]; simp)
    change (g a.val : ℂ) - Complex.I * (g (Complex.I • a.val) : ℂ) = _
    simp [g₁, g₂, hz]
  have hn : ‖f‖ = (τ (unitCone M)).toReal := by
    apply le_antisymm
    · exact (StrongDual.norm_extendRCLike (𝕜 := ℂ) g).le.trans hg
    · have h1 : ‖(unitCone M).val‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
      have h := (f.le_opNorm (unitCone M).val).trans
        (mul_le_of_le_one_right (norm_nonneg _) h1)
      rwa [agree, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at h
  refine ⟨decomp, f, fun a => ⟨finite ht hf a, agree a, ?_⟩, ?_, hn, ?_, polarize f ?_⟩
  · rw [agree]
    exact Complex.zero_le_real.mpr ENNReal.toReal_nonneg
  · intro a b
    rw [map_sub, agree, agree]
  · intro x
    exact (f.le_opNorm x).trans_eq (congrArg (· * ‖x‖) hn)
  · intro x
    exact (agree ⟨star x * x, star_mul_self_nonneg x.val⟩).trans
      ((congrArg (fun t : ℝ≥0∞ => (t.toReal : ℂ)) (ht.2.2.2 x)).trans
        (agree ⟨x * star x, mul_star_self_nonneg x.val⟩).symm)

end IndexGeometry.AN10.C06.Trace
