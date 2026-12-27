import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.HilbertCofinal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.SummingLinks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D01_12
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.HilbertGauges
import Mathlib.Analysis.RCLike.Extend

noncomputable section
open scoped ComplexConjugate BoundedContinuousFunction lp
namespace JointAnalysis.AN07.HilbertCofinal
open D01_12Spec Links

section
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
local notation "D" => Test 𝕜 X

private def realPart : (D →ᵇ 𝕜) →ₗ[ℝ] (D →ᵇ ℝ) where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun d => RCLike.re (f d)) ‖f‖
    (fun d => (RCLike.norm_re_le_norm _).trans (f.norm_coe_le_norm d))
  map_add' f g := by
    ext d
    exact map_add RCLike.re (f d) (g d)
  map_smul' c f := by
    ext d
    change RCLike.re (c • f d) = c • RCLike.re (f d)
    rw [RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, smul_eq_mul]

private def product (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (x y : X) :
    Test 𝕜 X →ᵇ 𝕜 :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun d => conj (d.φ x) * d.φ y) (‖x‖ * ‖y‖) (fun d => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (test_le d x) (test_le d y) (norm_nonneg _) (norm_nonneg _))

private lemma product_apply (x y : X) (d : D) :
    product 𝕜 x y d = conj (d.φ x) * d.φ y := rfl

private lemma form (P : (D →ᵇ ℝ) →L[ℝ] ℝ) (pos : ∀ f, (∀ d, 0 ≤ f d) → 0 ≤ P f) :
    ∃ b : PreInnerProductSpace.Core 𝕜 X,
      ∀ x, RCLike.re (b.inner x x) = P (evaluation 𝕜 x ^ 2) := by
  let F : Module.Dual ℝ (D →ᵇ 𝕜) := P.toLinearMap.comp realPart
  let G : Module.Dual 𝕜 (D →ᵇ 𝕜) := F.extendRCLike
  have diag (x : X) : RCLike.re (G (product 𝕜 x x)) = P (evaluation 𝕜 x ^ 2) := by
    rw [show G = F.extendRCLike (𝕜 := 𝕜) from rfl, Module.Dual.re_extendRCLike_apply]
    change P (realPart (product 𝕜 x x)) = _
    congr 1
    ext d
    change RCLike.re (conj (d.φ x) * d.φ x) = ‖d.φ x‖ ^ 2
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  refine ⟨{ inner := fun x y => G (product 𝕜 x y)
            conj_inner_symm := ?_
            re_inner_nonneg := ?_
            add_left := ?_
            smul_left := ?_ }, diag⟩
  · intro x y
    have he (d : D) : product 𝕜 y x d = conj (product 𝕜 x y d) := by
      simp [product_apply, mul_comm]
    apply RCLike.ext
    · rw [RCLike.conj_re]
      change RCLike.re (F.extendRCLike (product 𝕜 y x) : 𝕜) = RCLike.re (F.extendRCLike (product 𝕜 x y) : 𝕜)
      rw [Module.Dual.re_extendRCLike_apply, Module.Dual.re_extendRCLike_apply]
      change P (realPart (product 𝕜 y x)) = P (realPart (product 𝕜 x y))
      apply congrArg P
      ext d
      change RCLike.re (product 𝕜 y x d) = RCLike.re (product 𝕜 x y d)
      rw [he, RCLike.conj_re]
    · rw [RCLike.conj_im]
      simp only [G, Module.Dual.im_extendRCLike_apply, neg_neg]
      change P (realPart ((RCLike.I : 𝕜) • product 𝕜 y x)) = -P (realPart ((RCLike.I : 𝕜) • product 𝕜 x y))
      rw [← map_neg]
      congr 1
      ext d
      change RCLike.re (RCLike.I * product 𝕜 y x d) = -RCLike.re (RCLike.I * product 𝕜 x y d)
      rw [he, RCLike.I_mul_re, RCLike.I_mul_re, RCLike.conj_im, neg_neg]
  · intro x
    rw [diag]
    exact pos _ fun d => sq_nonneg (evaluation 𝕜 x d)
  · intro x y z
    rw [← map_add]
    congr 1
    ext d
    simp [product_apply, add_mul]
  · intro x y c
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext d
    simp [product_apply, mul_assoc]
end

private lemma majorant {𝕜 E X Y : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (p q : Seminorm 𝕜 E) (hq : Continuous q) (u : E →ₗ[𝕜] X) (T : X →L[𝕜] Y)
    (hu : ∀ x, ‖u x‖ = q x) (ht : ∀ x, ‖T (u x)‖ = p x)
    (C : ℝ) (hc : 0 < C)
    (est : ∀ {n : ℕ} (z : Fin n → X), ∑ i, ‖T (z i)‖ ≤
      C * sSup {a : ℝ | ∃ φ : X →L[𝕜] 𝕜, ‖φ‖ ≤ 1 ∧ (∑ i, ‖φ (z i)‖) = a}) :
    ∃ r : Seminorm 𝕜 E, HilbertGauges.Spec.HilbertianValue r ∧ p ≤ r := by
  have bound (n : ℕ) (z : Fin n → X) :
      ∑ i, ‖T (z i)‖ ≤ C * ⨆ d : Test 𝕜 X, ∑ i, ‖d.φ (z i)‖ := by
    have eq : {a : ℝ | ∃ φ : X →L[𝕜] 𝕜, ‖φ‖ ≤ 1 ∧ (∑ i, ‖φ (z i)‖) = a} =
        Set.range (fun d : Test 𝕜 X => ∑ i, ‖d.φ (z i)‖) := by
      ext a
      constructor
      · rintro ⟨φ,hφ,e⟩
        exact ⟨⟨φ,hφ⟩,e⟩
      · rintro ⟨d,e⟩
        exact ⟨d.φ,d.bound,e⟩
    exact (est z).trans_eq (congrArg (fun s : Set ℝ => C * sSup s) eq)
  obtain ⟨P,pos,_,hP⟩ := D01_12.domination 𝕜 X Y T C hc bound
  obtain ⟨b,diag⟩ := form P pos
  let a : PreInnerProductSpace.Core 𝕜 E :=
    { inner := fun x y => b.inner (u x) (u y)
      conj_inner_symm := fun x y => b.conj_inner_symm _ _
      re_inner_nonneg := fun x => b.re_inner_nonneg _
      add_left := by intros; rw [map_add, b.add_left]
      smul_left := by intros; rw [map_smul, b.smul_left] }
  obtain ⟨h,eh,_,hh⟩ := HilbertGauges.root a
  have inequalities (x : E) : p x ≤ C * h x ∧ h x ≤ q x := by
    obtain ⟨h₁,h₂,h₃⟩ := hP (u x)
    rw [eh, ← ht, ← hu]
    change _ ≤ C * Real.sqrt (RCLike.re (b.inner (u x) (u x))) ∧
      Real.sqrt (RCLike.re (b.inner (u x) (u x))) ≤ _
    rw [diag]
    exact ⟨h₁.trans h₂, le_of_mul_le_mul_left h₃ hc⟩
  have cont : Continuous h := Seminorm.continuous_of_le hq fun x => (inequalities x).2
  obtain ⟨r,hr,er⟩ := HilbertGauges.scale h (hh cont) C hc
  exact ⟨r,hr,fun x => (inequalities x).1.trans_eq (er x).symm⟩

theorem cofinal : Spec.Cofinal := by
  intro 𝕜 E _ _ _ _ _ he p hp
  obtain ⟨H,T,hT,est⟩ := SummingLinks.estimate he
  obtain ⟨q,hq,hpq,C,hC,h⟩ := est p hp
  refine majorant p q hq (j q) (T hpq) (norm_j q) ?_ C hC (h q hq le_rfl)
  intro x
  exact (congrArg norm (hT hpq x)).trans (norm_j p x)

end JointAnalysis.AN07.HilbertCofinal
