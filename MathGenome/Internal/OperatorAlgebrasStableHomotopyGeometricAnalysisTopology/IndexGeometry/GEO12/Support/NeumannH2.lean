import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Trace
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.PoincareInequality
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannH2
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.WeakDerivativeSpaces
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section
open MeasureTheory ExpandedFA.Sobolev ExpandedFA.Distributions
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open scoped ENNReal InnerProductSpace

namespace IndexGeometry.GEO12.Neumann.H2

abbrev Energy := ↥(hilbertDerivativeGraph ℝ ball 1)

def testMap : Tests ℝ ball →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := testToDomainLp
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [testToDomainLp_coe (p := 2) (φ + ψ),
      Lp.coeFn_add (testToDomainLp (p := 2) φ) (testToDomainLp ψ),
      testToDomainLp_coe (p := 2) φ, testToDomainLp_coe (p := 2) ψ] with x h k a b
    rw [h,k]
    exact congrArg₂ (· + ·) a.symm b.symm
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [testToDomainLp_coe (p := 2) (c • φ),
      Lp.coeFn_smul c (testToDomainLp (p := 2) φ),
      testToDomainLp_coe (p := 2) φ] with x h k a
    rw [h, RingHom.id_apply, k]
    exact congrArg (c • ·) a.symm

theorem represent (D : ScalarDistribution ℝ ball) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ φ, ‖D φ‖ ≤ M * ‖testMap φ‖) :
    ∃ w : Lp ℝ 2 μ, lpDistribution w = D ∧ ‖w‖ ≤ M := by
  obtain ⟨s,hs⟩ := testMap.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨_,φ,rfl⟩
      exact ⟨φ,rfl⟩))
  have he (x : LinearMap.range testMap) : testMap (s x) = x.val :=
    congrArg Subtype.val (DFunLike.congr_fun hs x)
  let f := D.toLinearMap.comp s
  have hf (x) : ‖f x‖ ≤ M * ‖x‖ := by
    have H := h (s x)
    rw [he] at H
    exact H
  obtain ⟨g,hg,hn⟩ := exists_extension_norm_eq _ (f.mkContinuous M hf)
  let w := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm g
  refine ⟨w, ?_, by
    unfold w
    rw [LinearIsometryEquiv.norm_map, hn]
    exact f.mkContinuous_norm_le hM hf⟩
  ext φ
  have hw : lpDistribution w φ = ⟪w, testMap φ⟫_ℝ := by
    rw [lpDistribution_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [testToDomainLp_coe (p := 2) φ] with x hx
    change (testMap φ) x = φ x at hx
    simp [RCLike.inner_apply,hx]
  rw [hw, show ⟪w, testMap φ⟫_ℝ = g (testMap φ) from InnerProductSpace.toDual_symm_apply]
  refine (hg (testMap.rangeRestrict φ)).trans ?_
  apply sub_eq_zero.mp
  change D (s (testMap.rangeRestrict φ)) - D φ = 0
  rw [← map_sub]
  apply norm_le_zero_iff.mp
  refine (h _).trans ?_
  rw [map_sub, he, show (testMap.rangeRestrict φ).val = testMap φ from rfl, sub_self, norm_zero, mul_zero]

abbrev base (v : Energy) := v.val (zeroIndex 4 1)

def HessianBound (v : Energy) (M : ℝ) : Prop :=
  ∀ i j : I, ∀ φ : Tests ℝ ball,
    ‖distributionDerivative ℝ 4 ball [i,j] (lpDistribution (base v)) φ‖ ≤
      M * ‖testMap φ‖

open Specs.ExpandedFA.Distributions.DistributionCalculus

theorem lift (v : Energy) {M : ℝ} (hM : 0 ≤ M) (h : HessianBound v M) :
    ∃ z : SpaceValue ℝ 4 ball 2 2, z.val (zeroIndex 4 2) =ᵐ[μ] base v ∧
      ‖z‖ ≤ (Fintype.card (DerivativeIndex 4 2) : ℝ) * (M + ‖v‖) := by
  have aux (α : DerivativeIndex 4 2) :
      ∃ w : Lp ℝ 2 μ, lpDistribution w =
        multiIndexDerivativeValue ℝ 4 ball (natIndex α) (lpDistribution (base v)) ∧
        ‖w‖ ≤ M + ‖v‖ := by
    by_cases ha : ∑ i, natIndex α i ≤ 1
    · let β := boundedIndex (natIndex α) ha
      exact ⟨v.val β, v.property β,
        (PiLp.norm_apply_le v.val β).trans (le_add_of_nonneg_left hM)⟩
    have hl : (multiIndexWord (natIndex α)).length = 2 := by
      rw [multiIndexWord_length]
      have hle : ∑ i, natIndex α i ≤ 2 := α.property
      omega
    obtain ⟨i,j,hw⟩ : ∃ i j, multiIndexWord (natIndex α) = [i,j] := by
      exact List.length_eq_two.mp hl
    change ∃ w : Lp ℝ 2 μ, lpDistribution w =
      distributionDerivative ℝ 4 ball (multiIndexWord (natIndex α)) (lpDistribution (base v)) ∧ _
    rw [hw]
    obtain ⟨w, hw', hn⟩ := represent _ hM (h i j)
    exact ⟨w, hw', hn.trans (le_add_of_nonneg_right (norm_nonneg _))⟩
  choose w hw hn using aux
  have hz : w (zeroIndex 4 2) = base v :=
    lpDistribution_injective ((hw _).trans (derivative_zero _))
  let z : SpaceValue ℝ 4 ball 2 2 := ⟨WithLp.toLp 1 w, by
    intro α
    change lpDistribution (w α) =
      multiIndexDerivativeValue ℝ 4 ball (natIndex α) (lpDistribution (w (zeroIndex 4 2)))
    rw [hz,hw]⟩
  refine ⟨z, by change (w (zeroIndex 4 2)) =ᵐ[μ] base v; rw [hz], ?_⟩
  rw [sobolev_norm_formula ℝ 4 ball 2 2 z]
  calc
    _ ≤ ∑ _ : DerivativeIndex 4 2, (M + ‖v‖) := Finset.sum_le_sum fun α _ => hn α
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open scoped ContDiff
abbrev Test := Tests ℝ ball
abbrev Coeff := SmoothCoefficient ℝ ball

def coord (i : I) : Coeff := ⟨fun x => x i, by fun_prop⟩
def weight : Coeff := ⟨fun x => 1 - ∑ k, (x k)^2, by fun_prop⟩
def H (v : Energy) (i j : I) := distributionDerivative ℝ 4 ball [i,j] (lpDistribution (base v))
abbrev mulT (a : Coeff) := multiplyTestCLM a

theorem mul_comm_test (a b : Coeff) (φ : Test) :
    mulT a (mulT b φ) = mulT b (mulT a φ) := by
  ext x
  exact mul_left_comm _ _ _

def contraction (A : I → I → Coeff) (v : Energy) (φ : Test) :=
  ∑ k, ∑ l, H v k l (mulT (A k l) φ)

def rotFirst (v : Energy) (i k l : I) (φ : Test) :=
  H v k l (mulT (coord i) φ) - H v i l (mulT (coord k) φ)

def rotSecond (v : Energy) (i j l : I) (φ : Test) :=
  H v i l (mulT (coord j) φ) - H v i j (mulT (coord l) φ)

theorem recovery (A : I → I → Coeff) (v : Energy) (i j : I) (ψ : Test) :
    H v i j (mulT weight ψ + ∑ k, ∑ l,
      mulT (coord l) (mulT (coord k) (mulT (A k l) ψ))) =
    H v i j (mulT weight ψ) + contraction A v (mulT (coord i) (mulT (coord j) ψ)) -
      ∑ k, ∑ l, (rotFirst v i k l (mulT (coord j) (mulT (A k l) ψ)) +
        rotSecond v i j l (mulT (coord k) (mulT (A k l) ψ))) := by
  simp only [map_add, map_sum, contraction]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  unfold rotFirst rotSecond
  rw [mul_comm_test (A k l) (coord i), mul_comm_test (A k l) (coord j),
    mul_comm_test (coord k) (coord j)]
  abel

variable {g : Cometric} {lam K : ℝ}

def coeff (hg : MetricBounds g lam K) (i j : I) : Coeff :=
  ⟨g i j, fun x hx => (hg.1 i j x (subset_closure hx)).contDiffWithinAt⟩

theorem ball_lt {x : X} (hx : x ∈ ball) : ∑ k, (x k)^2 < 1 := by
  simpa [ball, Specs.IndexGeometry.GEO12.Trace.ball] using hx

theorem denom_lower (hg : MetricBounds g lam K) {x : X} (hx : x ∈ ball) :
    min lam 1 ≤ weight.val x + quad g x x := by
  have h := (hg.2 x (subset_closure hx)).2.1 x
  change _ ≤ 1 - (∑ k, (x k)^2) + _
  have hn : 0 ≤ ∑ k, (x k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left lam (1 : ℝ)) hn,
    mul_le_mul_of_nonneg_right (min_le_right lam (1 : ℝ)) (sub_nonneg.mpr (ball_lt hx).le)]

def inverseWeight (hg : MetricBounds g lam K) (hl : 0 < lam) : Coeff :=
  ⟨fun x => (weight.val x + quad g x x)⁻¹, by
    apply ContDiffOn.inv _ (fun x hx => ((lt_min hl zero_lt_one).trans_le
      (denom_lower hg hx)).ne')
    apply weight.property.add
    unfold quad
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact (((coeff hg i j).property.mul (coord i).property).mul (coord j).property)⟩

theorem mul_norm (a : Coeff) {C : ℝ} (ha : ∀ x ∈ ball, ‖a.val x‖ ≤ C) (φ : Test) :
    ‖testMap (mulT a φ)‖ ≤ C * ‖testMap φ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [testToDomainLp_coe (p := 2) (mulT a φ), testToDomainLp_coe (p := 2) φ,
    ae_restrict_mem ball.isOpen.measurableSet] with x h k hx
  change ‖testToDomainLp (p := 2) (mulT a φ) x‖ ≤ C * ‖testToDomainLp (p := 2) φ x‖
  rw [h,k]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ha x hx) (norm_nonneg _))

theorem coord_norm (i : I) (φ : Test) :
    ‖testMap (mulT (coord i) φ)‖ ≤ ‖testMap φ‖ := by
  refine (mul_norm _ (C := 1) ?_ _).trans (one_mul _).le
  intro x hx
  have h : (x i)^2 ≤ ∑ k, (x k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
  change ‖x i‖ ≤ 1
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [ball_lt hx]

theorem partition (hg : MetricBounds g lam K) (hl : 0 < lam) (φ : Test) :
    let ψ := mulT (inverseWeight hg hl) φ
    mulT weight ψ + ∑ k, ∑ l, mulT (coord l) (mulT (coord k) (mulT (coeff hg k l) ψ)) = φ := by
  intro ψ
  ext x
  by_cases hx : x ∈ ball
  · let e : Test →+ ℝ := ⟨⟨fun f => f x, rfl⟩, fun _ _ => rfl⟩
    change e (_ + _) = φ x
    rw [map_add, map_sum]
    simp only [map_sum]
    have he (t : Test) : e t = t x := rfl
    simp only [he, mulT, multiplyTestCLM_apply, coord, coeff]
    have hne := ((lt_min hl zero_lt_one).trans_le (denom_lower hg hx)).ne'
    calc
      _ = (weight.val x + quad g x x) * ψ x := by
        unfold quad
        rw [add_mul]
        simp only [Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := mul_inv_cancel_left₀ hne _
  · rw [TestFunction.zero_on_compl _ hx, TestFunction.zero_on_compl φ hx]

theorem H_symm (v : Energy) (i j : I) : H v i j = H v j i := by
  ext φ
  have ht : testPartialCLM [i,j] φ = testPartialCLM [j,i] φ := by
    ext x
    rw [testPartial_formula ℝ 4 ball [i,j] φ, testPartial_formula ℝ 4 ball [j,i] φ]
    simp only [partialFunction]
    have hd := (φ.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const,
      Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    exact φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  simp only [H, distributionDerivative_apply, ht, List.length_cons, List.length_nil]

structure Bounds (hg : MetricBounds g lam K) (v : Energy) (M : ℝ) : Prop where
  interior : ∀ i j φ, ‖H v i j (mulT weight φ)‖ ≤ M * ‖testMap φ‖
  trace : ∀ φ, ‖contraction (coeff hg) v φ‖ ≤ M * ‖testMap φ‖
  first : ∀ i k l φ, ‖rotFirst v i k l φ‖ ≤ M * ‖testMap φ‖

theorem Bounds.second {hg : MetricBounds g lam K} {v : Energy} {M : ℝ}
    (h : Bounds hg v M) (i j l : I) (φ : Test) : ‖rotSecond v i j l φ‖ ≤ M * ‖testMap φ‖ := by
  unfold rotSecond
  rw [H_symm v i l, H_symm v i j]
  exact h.first j l i φ

theorem hessian {hg : MetricBounds g lam K} (hl : 0 < lam) (hK : 0 < K)
    {v : Energy} {M : ℝ} (hM : 0 ≤ M) (h : Bounds hg v M) :
    HessianBound v (((2 + 32 * K) * (min lam 1)⁻¹) * M) := by
  intro i j φ
  let ψ := mulT (inverseWeight hg hl) φ
  have hn : ‖testMap ψ‖ ≤ (min lam 1)⁻¹ * ‖testMap φ‖ := by
    apply mul_norm
    intro x hx
    have ha := denom_lower hg hx
    have hp : 0 < min lam 1 := lt_min hl zero_lt_one
    change ‖(weight.val x + quad g x x)⁻¹‖ ≤ _
    rw [norm_inv, Real.norm_of_nonneg (hp.le.trans ha)]
    simpa only [one_div] using one_div_le_one_div_of_le hp ha
  have hc (k l) : ‖testMap (mulT (coeff hg k l) ψ)‖ ≤ K * ‖testMap ψ‖ := by
    apply mul_norm
    intro x hx
    simpa only [norm_iteratedFDeriv_zero] using! (hg.2 x (subset_closure hx)).2.2 k l 0 (by decide)
  have term (k l : I) :
      ‖rotFirst v i k l (mulT (coord j) (mulT (coeff hg k l) ψ)) +
        rotSecond v i j l (mulT (coord k) (mulT (coeff hg k l) ψ))‖ ≤
          M * (K * ‖testMap ψ‖) + M * (K * ‖testMap ψ‖) :=
    (norm_add_le _ _).trans (add_le_add
      ((h.first _ _ _ _).trans (mul_le_mul_of_nonneg_left
        ((coord_norm _ _).trans (hc _ _)) hM))
      ((h.second _ _ _ _).trans (mul_le_mul_of_nonneg_left
        ((coord_norm _ _).trans (hc _ _)) hM)))
  change ‖H v i j φ‖ ≤ _
  have eq := recovery (coeff hg) v i j ψ
  rw [show mulT weight ψ + ∑ k, ∑ l, mulT (coord l)
    (mulT (coord k) (mulT (coeff hg k l) ψ)) = φ from partition hg hl φ] at eq
  rw [eq]
  have ht := (h.trace (mulT (coord i) (mulT (coord j) ψ))).trans
    (mul_le_mul_of_nonneg_left ((coord_norm _ _).trans (coord_norm _ _)) hM)
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (h.interior i j ψ) ht))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => term k l)))).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, I, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  convert mul_le_mul_of_nonneg_left hn (show 0 ≤ (2 + 32 * K) * M by positivity) using 1 <;> ring

/-- Apply the Hessian to the vector field e_i - x_i x, tangent at the sphere. -/
def tangent (v : Energy) (i j : I) (φ : Test) :=
  H v i j φ - ∑ k, H v k j (mulT (coord k) (mulT (coord i) φ))

theorem rotation_identity (v : Energy) (i k j : I) (φ : Test) :
    rotFirst v i k j φ = tangent v k j (mulT (coord i) φ) -
      tangent v i j (mulT (coord k) φ) := by
  unfold tangent rotFirst
  rw [mul_comm_test (coord i) (coord k)]
  abel

theorem weighted_identity (v : Energy) (i j : I) (φ : Test) :
    H v i j (mulT weight φ) = tangent v i j φ +
      ∑ k, rotFirst v i k j (mulT (coord k) φ) := by
  have hw : mulT weight φ = φ - ∑ k, mulT (coord k) (mulT (coord k) φ) := by
    ext x
    let e : Test →+ ℝ := ⟨⟨fun f => f x, rfl⟩, fun _ _ => rfl⟩
    change _ = e (φ - _)
    rw [map_sub, map_sum]
    have he (t : Test) : e t = t x := rfl
    simp only [he, mulT, multiplyTestCLM_apply, weight, coord, sub_mul, one_mul,
      Finset.sum_mul, sq, mul_assoc]
  simp only [hw, map_sub, map_sum, tangent, rotFirst, Finset.sum_sub_distrib]
  have hcomm (k : I) := mul_comm_test (coord i) (coord k) φ
  simp_rw [hcomm]
  abel

structure TangentBounds (hg : MetricBounds g lam K) (v : Energy) (M : ℝ) : Prop where
  along : ∀ i j φ, ‖tangent v i j φ‖ ≤ M * ‖testMap φ‖
  trace : ∀ φ, ‖contraction (coeff hg) v φ‖ ≤ M * ‖testMap φ‖

theorem TangentBounds.bounds {hg : MetricBounds g lam K} {v : Energy} {M : ℝ}
    (h : TangentBounds hg v M) (hm : 0 ≤ M) : Bounds hg v (9 * M) := by
  have rot (i k j : I) (φ : Test) : ‖rotFirst v i k j φ‖ ≤ 2 * M * ‖testMap φ‖ := by
    rw [rotation_identity]
    refine (norm_sub_le _ _).trans ?_
    rw [mul_assoc, two_mul]
    exact add_le_add ((h.along _ _ _).trans (mul_le_mul_of_nonneg_left (coord_norm _ _) hm))
      ((h.along _ _ _).trans (mul_le_mul_of_nonneg_left (coord_norm _ _) hm))
  constructor
  · intro i j φ
    rw [weighted_identity]
    refine (norm_add_le _ _).trans ((add_le_add (h.along _ _ _)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
        (rot _ _ _ _).trans (mul_le_mul_of_nonneg_left (coord_norm k φ)
          (by positivity))))).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, I, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · intro φ
    exact (h.trace φ).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · intro i k j φ
    exact (rot i k j φ).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

def WeightedEstimate : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 →
    ∀ lam K : ℝ, 0 < lam → 0 < K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : Cometric) (hg : MetricBounds g lam K),
    ∀ (v : ↥(hilbertDerivativeGraph ℝ ball 1)) (b : Lp ℝ p μ)
      (V : I → SpaceValue ℝ 4 ball 1 p) (R : ℝ),
      ‖b‖ ≤ R → (∀ i, ‖V i‖ ≤ R) →
      (∀ t : ↥(hilbertDerivativeGraph ℝ ball 1),
        (∫ x, density g x * (∑ i, ∑ j, g i j x *
          v.val (coordinateIndex j) x * t.val (coordinateIndex i) x) ∂μ) =
        (∫ x, b x * t.val (zeroIndex 4 1) x ∂μ) +
          ∑ i, ∫ x, (V i).val (zeroIndex 4 1) x * t.val (coordinateIndex i) x ∂μ) →
      TangentBounds hg v (C * (R + ‖v‖))

theorem of_weighted (hw : WeightedEstimate) : Specs.IndexGeometry.GEO12.Neumann.variationalH2 := by
  intro p hp hp2 hp4 lam K hl hK
  obtain ⟨C,hC,h⟩ := hw p hp2 hp4 lam K hl hK
  let D := ((2 + 32 * K) * (min lam 1)⁻¹) * 9
  have hd : 0 ≤ D := by unfold D; positivity
  let N := (Fintype.card (DerivativeIndex 4 2) : ℝ)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N * (D * C + 1), by positivity, ?_⟩
  intro g hg v b V R hb hV he
  have hr := (norm_nonneg b).trans hb
  have hm : 0 ≤ C * (R + ‖v‖) := by positivity
  have hh := hessian hl hK (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hm)
    ((h g hg v b V R hb hV he).bounds hm)
  rw [← mul_assoc _ 9] at hh
  obtain ⟨z,hz,hnz⟩ := lift v (mul_nonneg hd hm) hh
  refine ⟨z,hz,hnz.trans ?_⟩
  calc
    _ ≤ N * (D * (C * (R + ‖v‖)) + (R + ‖v‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_add_of_nonneg_left hr)) hn
    _ = _ := by ring


open Set
private theorem ball_geometry :
    Bornology.IsBounded (ball : Set X) ∧ ExpandedFA.PartIV.SecondTrace.IsC2Domain ball :=
  Support.Trace.geometry 4 0 1 one_pos

local instance finiteBulk : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr ball_geometry.1.measure_lt_top.ne

structure Uniform (a : X → ℝ) (D : ℝ) : Prop where
  smooth : Smooth a
  val_le : ∀ x ∈ closedBall, ‖a x‖ ≤ D
  deriv_le : ∀ k x, x ∈ closedBall → ‖partialTest a k x‖ ≤ D

namespace Density
abbrev Parameters := X × (I → I → ℝ)
private def params (g : Cometric) (x : X) : Parameters := (x,fun i j => g i j x)
private def good (lam K : ℝ) : Set Parameters :=
  closedBall ×ˢ {b | ‖b‖ ≤ K ∧ (∀ i j, b i j = b j i) ∧
    ∀ v : X, lam * (∑ i, (v i)^2) ≤ ∑ i, ∑ j, b i j * v i * v j}

private theorem compact_good (lam K : ℝ) : IsCompact (good lam K) := by
  apply ball_geometry.1.isCompact_closure.prod
  apply (isCompact_closedBall (0 : I → I → ℝ) K).of_isClosed_subset
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_le continuous_norm continuous_const).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop)
  · exact fun b hb => mem_closedBall_zero_iff.mpr hb.1

private theorem param_mem (hg : MetricBounds g lam K) (hK : 0 ≤ K) {x} (hx : x ∈ closedBall) :
    params g x ∈ good lam K := by
  refine ⟨hx,(pi_norm_le_iff_of_nonneg hK).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hK).mpr fun j => ?_,(hg.2 x hx).1,(hg.2 x hx).2.1⟩
  simpa only [norm_iteratedFDeriv_zero] using! (hg.2 x hx).2.2 i j 0 (by decide)

private theorem param_reg (hg : MetricBounds g lam K) {x} (hx : x ∈ closedBall) :
    ContDiffAt ℝ ∞ (params g) x := by
  have hc : ∀ i j, ContDiffAt ℝ ∞ (g i j) x :=
    fun i j => hg.1 i j x hx
  unfold params
  fun_prop

private theorem param_bound (hg : MetricBounds g lam K) (hK : 0 ≤ K) {x}
    (hx : x ∈ closedBall) (k : I) :
    ‖fderiv ℝ (params g) x (coordinateVector k)‖ ≤ max 1 K := by
  have hc : ∀ i j, DifferentiableAt ℝ (g i j) x :=
    fun i j => (hg.1 i j x hx).differentiableAt (by simp)
  have hd (i) : DifferentiableAt ℝ (fun y j => g i j y) x :=
    differentiableAt_pi.mpr (hc i)
  have hn : ‖coordinateVector k‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases h : i = k <;> simp [h, coordinateVector]
  unfold params
  rw [DifferentiableAt.fderiv_prodMk (show DifferentiableAt ℝ (fun y : X => y) x from differentiableAt_id)
    (differentiableAt_pi.mpr hd), fderiv_pi hd]
  simp only [ContinuousLinearMap.prod_apply, Prod.norm_def, fderiv_fun_id, ContinuousLinearMap.id_apply]
  refine max_le (hn.trans (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
  refine (pi_norm_le_iff_of_nonneg hK).mpr fun i => (pi_norm_le_iff_of_nonneg hK).mpr fun j => ?_
  change ‖(fderiv ℝ (fun y j => g i j y) x (coordinateVector k)) j‖ ≤ _
  rw [fderiv_pi (hc i)]
  have h : ‖fderiv ℝ (g i j) x‖ ≤ K := by
    simpa only [norm_iteratedFDeriv_one] using (hg.2 x hx).2.2 i j 1 (by decide)
  exact ((fderiv ℝ (g i j) x).le_of_opNorm_le h _).trans (mul_le_of_le_one_right hK hn)

private theorem uniform_template {F : Parameters → ℝ} (hK : 0 ≤ K)
    (hF : ∀ z ∈ good lam K, ContDiffAt ℝ ∞ F z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g, MetricBounds g lam K → Uniform (F ∘ params g) D := by
  obtain ⟨M,hM⟩ := (compact_good lam K).exists_bound_of_continuousOn
    (show ContinuousOn F (good lam K) from fun z hz => (hF z hz).continuousAt.continuousWithinAt)
  obtain ⟨N,hN⟩ := (compact_good lam K).exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ F) (good lam K) from fun z hz =>
      ((hF z hz).continuousAt_fderiv (by simp)).continuousWithinAt)
  refine ⟨max 0 (max M (N * max 1 K)),le_max_left _ _,fun g hg => ⟨?_,?_,?_⟩⟩
  · exact fun x hx => (hF _ (param_mem hg hK hx)).comp x (param_reg hg hx)
  · exact fun x hx => (hM _ (param_mem hg hK hx)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro k x hx
    have hm := param_mem hg hK hx
    unfold partialTest
    rw [fderiv_comp x ((hF _ hm).differentiableAt (by simp))
      ((param_reg hg hx).differentiableAt (by simp))]
    exact ((fderiv ℝ F _).le_of_opNorm_le (hN _ hm) _).trans
      ((mul_le_mul_of_nonneg_left (param_bound hg hK hx k) ((norm_nonneg _).trans (hN _ hm))).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

private def rootDet (z : Parameters) := Real.sqrt (Matrix.of z.2).det
private theorem det_positive (hl : 0 < lam) {z : Parameters} (hz : z ∈ good lam K) :
    0 < (Matrix.of z.2).det := by
  apply Matrix.PosDef.det_pos
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simpa using hz.2.2.1 j i
  intro v hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hpos : 0 < ∑ j, (v j)^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  refine lt_of_lt_of_le (mul_pos hl hpos) (le_trans (hz.2.2.2 v) ?_)
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
    Finset.mul_sum, mul_left_comm, mul_comm, le_refl]

private theorem root_reg (hl : 0 < lam) {z : Parameters} (hz : z ∈ good lam K) :
    ContDiffAt ℝ ∞ rootDet z := by
  have hd : ContDiffAt ℝ ∞ (fun y : Parameters => (Matrix.of y.2).det) z := by
    simp only [Matrix.det_apply',Matrix.of_apply]
    fun_prop
  exact hd.sqrt (det_positive hl hz).ne'


theorem bounds (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ g, MetricBounds g lam K →
      Uniform (fun x => (density g x)⁻¹) B ∧ Uniform (density g) D ∧
      ∀ x ∈ closedBall, 0 < density g x := by
  obtain ⟨D,hD,hd⟩ := uniform_template (lam := lam) (F := fun z => (rootDet z)⁻¹)
    hk (fun z hz => (root_reg hl hz).inv (Real.sqrt_pos.mpr (det_positive hl hz)).ne')
  obtain ⟨B,hB,hb⟩ := uniform_template (lam := lam) (F := rootDet) hk (fun _ => root_reg hl)
  refine ⟨B,D,hB,hD,fun g hg => ⟨?_,hd g hg,fun x hx => ?_⟩⟩
  · simp only [density, inv_inv]
    exact hb g hg
  · exact inv_pos.mpr (Real.sqrt_pos.mpr (det_positive hl (param_mem hg hk hx)))
end Density

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
omit [Fact (1 ≤ p)] in
private theorem lower_l2 (hp : 2 ≤ p) (ht : p ≠ ⊤) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f : Lp ℝ p μ, ∃ b : Lp ℝ 2 μ, b =ᵐ[μ] f ∧ ‖b‖ ≤ L * ‖f‖ := by
  let a := 1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal
  have ha : 0 ≤ a := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num)
    (ENNReal.toReal_mono ht hp))
  refine ⟨(μ univ ^ a).toReal,ENNReal.toReal_nonneg,fun f => ?_⟩
  have h := (Lp.memLp f).mono_exponent hp
  refine ⟨h.toLp _,h.coeFn_toLp,?_⟩
  rw [Lp.norm_def,eLpNorm_congr_ae h.coeFn_toLp,Lp.norm_def,mul_comm,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ne_of_lt (Lp.memLp f).eLpNorm_lt_top)
    (ENNReal.rpow_ne_top_of_nonneg ha (measure_ne_top _ _)))
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (Lp.aestronglyMeasurable f))


abbrev grad (v : Energy) (i : I) := v.val (coordinateIndex i)
abbrev Wp (p : ℝ≥0∞) [Fact (1 ≤ p)] := SpaceValue ℝ 4 ball 1 p

def Weak (g : Cometric) (v : Energy) (b : Lp ℝ p μ) (V : I → Wp p) : Prop :=
  ∀ t : Energy,
    (∫ x, density g x * (∑ i, ∑ j, g i j x * grad v j x * grad t i x) ∂μ) =
    (∫ x, b x * base t x ∂μ) +
      ∑ i, ∫ x, (V i).val (zeroIndex 4 1) x * grad t i x ∂μ

theorem first_derivative (u : Wp p) (i : I) (φ : Test) :
    lpDistribution (u.val (coordinateIndex i)) φ =
      -lpDistribution (u.val (zeroIndex 4 1)) (testPartialCLM [i] φ) := by
  have h : lpDistribution (u.val (coordinateIndex i)) =
      distributionDerivative ℝ 4 ball (multiIndexWord (natIndex (coordinateIndex i)))
        (lpDistribution (u.val (zeroIndex 4 1))) := u.property _
  rw [h,multiIndexWord_coordinateIndex,distributionDerivative_apply]
  simp

theorem H_apply (v : Energy) (i j : I) (φ : Test) :
    H v i j φ = -lpDistribution (grad v j) (testPartialCLM [i] φ) := by
  let u : Wp 2 := ⟨(derivativeTupleToL2 ℝ ball 1).symm v.val, v.property⟩
  rw [H_symm]
  change H v j i φ = -lpDistribution (u.val (coordinateIndex j)) _
  rw [first_derivative,neg_neg]
  simp only [H, distributionDerivative_apply, List.length_cons, List.length_nil]
  norm_num
  rfl

theorem test_bound {f : Lp ℝ p μ} {w : Lp ℝ 2 μ} (hw : w =ᵐ[μ] f) (φ : Test) :
    ‖lpDistribution f φ‖ ≤ ‖w‖ * ‖testMap φ‖ := by
  have e : lpDistribution f φ = ⟪w,testMap φ⟫_ℝ := by
    rw [lpDistribution_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw,testToDomainLp_coe (p := 2) φ] with x hx hφ
    change testMap φ x = φ x at hφ
    rw [Real.inner_apply,hx,hφ,mul_comm]
  rw [e]
  exact norm_inner_le_norm _ _

def energyTest (φ : Test) : Energy :=
  ⟨(derivativeTupleToL2 ℝ ball 1) (testToSobolev (p := 2) 1 φ).val, by
    change (derivativeTupleToL2 ℝ ball 1).symm ((derivativeTupleToL2 ℝ ball 1) _) ∈ derivativeGraph ℝ ball 1 2
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (testToSobolev (p := 2) 1 φ).property⟩

theorem energyTest_grad (φ : Test) (i : I) :
    grad (energyTest φ) i =ᵐ[μ] testPartialCLM [i] φ := by
  change (testToSobolev (p := 2) 1 φ).val (coordinateIndex i) =ᵐ[μ] _
  rw [testToSobolev_coordinate]
  exact testToDomainLp_coe _

variable {D B : ℝ} {v : Energy} {b : Lp ℝ p μ} {V : I → Wp p}

def flux (hg : MetricBounds g lam K) (hd : Uniform (density g) D) (i j : I) : Coeff :=
  ⟨fun x => density g x * g i j x, fun x hx =>
    ((hd.smooth x (subset_closure hx)).mul (hg.1 i j x (subset_closure hx))).contDiffWithinAt⟩

theorem Weak.test (he : Weak g v b V) (hg : MetricBounds g lam K)
    (hd : Uniform (density g) D) (φ : Test) :
    (∑ i, ∑ j, lpDistribution (grad v j) (mulT (flux hg hd i j) (testPartialCLM [i] φ))) =
      lpDistribution b φ - ∑ i, lpDistribution ((V i).val (coordinateIndex i)) φ := by
  let t := energyTest φ
  have ht : base t =ᵐ[μ] φ := by
    change (testToSobolev (p := 2) 1 φ).val (zeroIndex 4 1) =ᵐ[μ] _
    rw [testToSobolev_underlying]
    exact testToDomainLp_coe _
  have hb : (∫ x, b x * base t x ∂μ) = lpDistribution b φ := by
    rw [lpDistribution_apply]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx,mul_comm]
  have hv (i : I) : (∫ x, (V i).val (zeroIndex 4 1) x * grad t i x ∂μ) =
      -lpDistribution ((V i).val (coordinateIndex i)) φ := by
    rw [first_derivative,neg_neg,lpDistribution_apply]
    apply integral_congr_ae
    filter_upwards [energyTest_grad φ i] with x hx
    unfold t
    rw [hx,mul_comm]
  have e := he t
  simp_rw [hb,hv,Finset.sum_neg_distrib,← sub_eq_add_neg] at e
  rw [← e]
  let a (i j : I) := mulT (flux hg hd i j) (testPartialCLM [i] φ)
  have hi (i j : I) : Integrable (fun x => a i j x * grad v j x) μ :=
    (a i j).integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) (domainLp_locallyIntegrable _)
  simp only [lpDistribution_apply]
  change (∑ i, ∑ j, ∫ x, a i j x * grad v j x ∂μ) = _
  simp_rw [← integral_finsetSum _ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (energyTest_grad φ)] with x hx
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change density g x * g i j x * testPartialCLM [i] φ x * grad v j x =
    density g x * (g i j x * grad v j x * grad (energyTest φ) i x)
  rw [hx i]
  ring

theorem Weak.flux_trace (he : Weak g v b V) (hg : MetricBounds g lam K)
    (hd : Uniform (density g) D) (φ : Test) :
    contraction (flux hg hd) v φ =
      (∑ i, lpDistribution ((V i).val (coordinateIndex i)) φ) - lpDistribution b φ -
        ∑ i, ∑ j, lpDistribution (grad v j)
          (mulT (coefficientPartial i (flux hg hd i j)) φ) := by
  unfold contraction
  simp only [H_apply, mulT, partial_multiplyTest, map_add, Finset.sum_neg_distrib,
    Finset.sum_add_distrib]
  have e := he.test hg hd φ
  unfold mulT at e
  rw [e]
  ring

theorem flux_deriv (hg : MetricBounds g lam K) (hd : Uniform (density g) D)
    (hK : 0 ≤ K) (i j k : I) (x : X) (hx : x ∈ closedBall) :
    ‖(coefficientPartial k (flux hg hd i j)).val x‖ ≤ D * K + K * D := by
  have hx' : x ∈ closedBall := hx
  have h0 : ‖g i j x‖ ≤ K := by
    simpa only [norm_iteratedFDeriv_zero] using! (hg.2 x hx').2.2 i j 0 (by decide)
  have h1 : ‖fderiv ℝ (g i j) x‖ ≤ K := by
    simpa only [norm_iteratedFDeriv_one] using (hg.2 x hx').2.2 i j 1 (by decide)
  have hn : ‖coordinateVector k‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro l
    by_cases h : l = k <;> simp [h, coordinateVector]
  have h2 := ((fderiv ℝ (g i j) x).le_of_opNorm_le h1 _).trans (mul_le_of_le_one_right hK hn)
  change ‖fderiv ℝ (density g * g i j) x (coordinateVector k)‖ ≤ _
  rw [fderiv_mul ((hd.smooth x hx').differentiableAt (by simp))
    ((hg.1 i j x hx').differentiableAt (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul (hd.val_le x hx') h2 (norm_nonneg _)
      ((norm_nonneg _).trans (hd.val_le _ hx')))
  · exact (norm_mul_le _ _).trans (mul_le_mul h0 (hd.deriv_le k x hx') (norm_nonneg _) hK)

theorem divide_flux (hg : MetricBounds g lam K) (hd : Uniform (density g) D)
    (hr : Uniform (fun x => (density g x)⁻¹) B)
    (hpos : ∀ x ∈ closedBall, 0 < density g x) (φ : Test) :
    ∃ ψ : Test, ‖testMap ψ‖ ≤ B * ‖testMap φ‖ ∧
      contraction (coeff hg) v φ = contraction (flux hg hd) v ψ := by
  let r : Coeff := ⟨fun x => (density g x)⁻¹,
    fun x hx => (hr.smooth x (subset_closure hx)).contDiffWithinAt⟩
  refine ⟨mulT r φ,mul_norm r (fun x hx => hr.val_le _ (subset_closure hx)) φ,?_⟩
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply congrArg (H v i j)
  ext x
  change g i j x * φ x = density g x * g i j x * ((density g x)⁻¹ * φ x)
  by_cases hx : x ∈ ball
  · have hn := (hpos x (subset_closure hx)).ne'
    field_simp
  · have hz : φ x = 0 := φ.zero_on_compl hx
    simp only [hz,mul_zero]

theorem contraction_estimate (hp : 2 ≤ p) (ht : p ≠ ⊤) (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Cometric) (hg : MetricBounds g lam K)
      (v : Energy) (b : Lp ℝ p μ) (V : I → Wp p) (R : ℝ),
      ‖b‖ ≤ R → (∀ i, ‖V i‖ ≤ R) → Weak g v b V →
      ∀ φ : Test, ‖contraction (coeff hg) v φ‖ ≤ C * (R + ‖v‖) * ‖testMap φ‖ := by
  obtain ⟨B,D,hB,hD,hgD⟩ := Density.bounds hl hk
  obtain ⟨L,hL,hlow⟩ := lower_l2 hp ht
  let F := D * K + K * D
  have hf : 0 ≤ F := by unfold F; positivity
  refine ⟨(5 * L + 16 * F) * B,by positivity,?_⟩
  intro g hg v b V R hb hV he φ
  have hr := (norm_nonneg b).trans hb
  obtain ⟨hrho,hd,hpos⟩ := hgD g hg
  obtain ⟨ψ,hψ,eq⟩ := divide_flux (v := v) hg hd hrho hpos φ
  rw [eq,he.flux_trace hg hd]
  have data (f : Lp ℝ p μ) (h : ‖f‖ ≤ R) :
      ‖lpDistribution f ψ‖ ≤ L * R * ‖testMap ψ‖ := by
    obtain ⟨w,hw,hn⟩ := hlow f
    exact (test_bound hw ψ).trans (mul_le_mul_of_nonneg_right
      (hn.trans (mul_le_mul_of_nonneg_left h hL)) (norm_nonneg _))
  have vec (i : I) : ‖lpDistribution ((V i).val (coordinateIndex i)) ψ‖ ≤
      L * R * ‖testMap ψ‖ :=
    data _ ((PiLp.norm_apply_le (V i).val _).trans (hV i))
  have err (i j : I) : ‖lpDistribution (grad v j)
      (mulT (coefficientPartial i (flux hg hd i j)) ψ)‖ ≤ ‖v‖ * (F * ‖testMap ψ‖) :=
    (test_bound (f := grad v j) (w := grad v j) (Filter.EventuallyEq.refl _ _) _).trans
      (mul_le_mul (PiLp.norm_apply_le v.val _) (mul_norm _ (fun x hx => flux_deriv hg hd hk i j i x (subset_closure hx)) _)
        (norm_nonneg _) (norm_nonneg _))
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => vec i)) (data b hb)))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => err i j)))).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  calc
    _ = (5 * L * R + 16 * F * ‖v‖) * ‖testMap ψ‖ := by ring
    _ ≤ ((5 * L + 16 * F) * (R + ‖v‖)) * (B * ‖testMap φ‖) := by
      apply mul_le_mul _ hψ (norm_nonneg _) (by positivity)
      nlinarith [mul_nonneg hL (norm_nonneg v),mul_nonneg hf hr]
    _ = _ := by ring

def TangentialEstimate : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 →
    ∀ lam K : ℝ, 0 < lam → 0 < K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ g : Cometric, MetricBounds g lam K →
    ∀ (v : Energy) (b : Lp ℝ p μ) (V : I → Wp p) (R : ℝ),
      ‖b‖ ≤ R → (∀ i, ‖V i‖ ≤ R) → Weak g v b V →
      ∀ i j φ, ‖tangent v i j φ‖ ≤ C * (R + ‖v‖) * ‖testMap φ‖

theorem of_tangential (h : TangentialEstimate) :
    Specs.IndexGeometry.GEO12.Neumann.variationalH2 := by
  apply of_weighted
  intro p hp hp2 hp4 lam K hl hk
  obtain ⟨C,hC,hc⟩ := h p hp2 hp4 lam K hl hk
  obtain ⟨D,hD,hd⟩ := contraction_estimate hp2.le (hp4.trans_le (by norm_num : (4 : ℝ≥0∞) ≤ ⊤) |>.ne) hl hk.le
  refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
  intro g hg v b V R hb hv he
  have hr := add_nonneg ((norm_nonneg b).trans hb) (norm_nonneg v)
  constructor
  · exact fun i j φ => (hc g hg v b V R hb hv he i j φ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hr) (norm_nonneg _))
  · exact fun φ => (hd g hg v b V R hb hv he φ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hr) (norm_nonneg _))

open scoped Topology

/-- Distribution of the first derivative along eᵢ - xᵢ x. -/
def direction (v : Energy) (i : I) (φ : Test) :=
  lpDistribution (grad v i) φ -
    ∑ k, lpDistribution (grad v k) (mulT (coord k) (mulT (coord i) φ))

theorem direction_identity (v : Energy) (i j : I) (φ : Test) :
    tangent v i j φ = -direction v i (testPartialCLM [j] φ) +
      ∑ k, (lpDistribution (grad v k)
          (mulT (coefficientPartial j (coord k)) (mulT (coord i) φ)) +
        lpDistribution (grad v k)
          (mulT (coord k) (mulT (coefficientPartial j (coord i)) φ))) := by
  have he (k : I) (ψ : Test) : H v k j ψ =
      -lpDistribution (grad v k) (testPartialCLM [j] ψ) := by
    rw [H_symm,H_apply]
  simp only [tangent, direction, he, mulT, partial_multiplyTest, map_add,
    Finset.sum_neg_distrib,Finset.sum_add_distrib]
  ring

theorem coord_deriv_norm (i j : I) (φ : Test) :
    ‖testMap (mulT (coefficientPartial j (coord i)) φ)‖ ≤ ‖testMap φ‖ := by
  refine (mul_norm _ (C := 1) ?_ _).trans (one_mul _).le
  intro x _
  change ‖fderiv ℝ (fun y : X => y i) x (coordinateVector j)‖ ≤ 1
  rw [show (fun y : X => y i) = ⇑(ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : I => ℝ) i) from rfl, ContinuousLinearMap.fderiv]
  change ‖(coordinateVector j) i‖ ≤ 1
  by_cases h : i = j <;> simp [coordinateVector,h]

theorem tangent_le (v : Energy) (i j : I) (φ : Test) :
    ‖tangent v i j φ‖ ≤ ‖direction v i (testPartialCLM [j] φ)‖ + 8 * ‖v‖ * ‖testMap φ‖ := by
  have aux (k : I) (ψ : Test) (hψ : ‖testMap ψ‖ ≤ ‖testMap φ‖) :
      ‖lpDistribution (grad v k) ψ‖ ≤ ‖v‖ * ‖testMap φ‖ :=
    (test_bound (w := grad v k) (Filter.EventuallyEq.refl _ _) ψ).trans
      (mul_le_mul (PiLp.norm_apply_le v.val _) hψ (norm_nonneg _) (norm_nonneg _))
  rw [direction_identity]
  refine (norm_add_le _ _).trans (add_le_add (norm_neg _).le ?_)
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
    (norm_add_le _ _).trans (add_le_add
      (aux k _ ((coord_deriv_norm _ _ _).trans (coord_norm _ _)))
      (aux k _ ((coord_norm _ _).trans (coord_deriv_norm _ _ _)))))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem grad_pair (v : Energy) (i : I) (φ : Test) :
    lpDistribution (grad v i) φ = -lpDistribution (base v) (testPartialCLM [i] φ) :=
  first_derivative (p := 2) ⟨(derivativeTupleToL2 ℝ ball 1).symm v.val, v.property⟩ i φ

theorem tangent_of_curve (i : I) (u : ℝ → Energy) (hu : u 0 = v)
    (hder : ∀ φ : Test, HasDerivAt (fun s => lpDistribution (base (u s)) φ)
      (direction v i φ) 0)
    {M : ℝ} (hm : 0 ≤ M)
    (hlip : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, ‖grad (u s) j - grad v j‖ ≤ M * ‖s‖)
    (j : I) (φ : Test) :
    ‖tangent v i j φ‖ ≤ (M + 8 * ‖v‖) * ‖testMap φ‖ := by
  rw [add_mul]
  refine (tangent_le v i j φ).trans (add_le_add ?_ le_rfl)
  apply (hder (testPartialCLM [j] φ)).le_of_lip' (by positivity)
  filter_upwards [hlip] with s hs
  rw [hu,sub_zero,← neg_neg (lpDistribution (base (u s)) _),
    ← grad_pair,← neg_neg (lpDistribution (base v) _),← grad_pair,neg_sub_neg,
    norm_sub_rev]
  have he : lpDistribution (grad (u s) j) φ - lpDistribution (grad v j) φ =
      lpDistribution (grad (u s) j - grad v j) φ := by
    change _ = lpDistributionLM _ φ
    rw [map_sub]
    rfl
  rw [he,mul_right_comm M]
  exact (test_bound (w := grad (u s) j - grad v j) (Filter.EventuallyEq.refl _ _) φ).trans
    (mul_le_mul_of_nonneg_right (hs j) (norm_nonneg _))

def formFn (g : Cometric) (u t : Energy) (x : X) :=
  density g x * (∑ i, ∑ j, g i j x * grad u j x * grad t i x)

def form (g : Cometric) (u t : Energy) := ∫ x, formFn g u t x ∂μ

theorem form_integrable (hg : MetricBounds g lam K) (hl : 0 < lam) (hk : 0 ≤ K)
    (u t : Energy) : Integrable (formFn g u t) μ := by
  obtain ⟨_,D,_,_,h⟩ := Density.bounds hl hk
  have hd := (h g hg).2.1
  have hi (i j : I) : Integrable (fun x =>
      (density g x * g i j x) * (grad u j x * grad t i x)) μ := by
    have ha : ContinuousOn (fun x => density g x * g i j x) closedBall :=
      fun x hx => ((hd.smooth x hx).mul (hg.1 i j x hx)).continuousAt.continuousWithinAt
    obtain ⟨M,hM⟩ := ball_geometry.1.isCompact_closure.exists_bound_of_continuousOn ha
    have hp : Integrable (fun x => grad u j x * grad t i x) μ := by
      simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) (grad u j) (grad t i)
    exact hp.bdd_mul ((ha.mono subset_closure).aestronglyMeasurable ball.isOpen.measurableSet)
      ((ae_restrict_mem ball.isOpen.measurableSet).mono fun x hx => hM x (subset_closure hx))
  unfold formFn
  simpa only [formFn,Finset.mul_sum,mul_assoc] using
    (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hi i j)

theorem form_sub (hg : MetricBounds g lam K) (hl : 0 < lam) (hk : 0 ≤ K)
    (u v t : Energy) : form g (u-v) t = form g u t - form g v t := by
  unfold form
  rw [← integral_sub (form_integrable hg hl hk u t) (form_integrable hg hl hk v t)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun j => Lp.coeFn_sub (grad u j) (grad v j)] with x hx
  have h (j : I) : grad (u-v) j x = grad u j x - grad v j x := hx j
  simp only [formFn,h,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem coercive (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g, MetricBounds g lam K → ∀ u : Energy,
      δ * ‖grad u‖^2 ≤ form g u u := by
  obtain ⟨B,D,hB,_,h⟩ := Density.bounds hl hk
  refine ⟨(B+1)⁻¹ * lam,by positivity,fun g hg u => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖grad u j‖)
    Finset.univ_nonempty
  have hn : ‖grad u‖ ≤ ‖grad u i‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ _)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    (by positivity : 0 ≤ (B+1)⁻¹ * lam)).trans ?_
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) (grad u i) (grad u i)).const_mul _)
    (form_integrable hg hl hk u u)
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  have hc : x ∈ closedBall := subset_closure hx
  have hp := (h g hg).2.2 x hc
  have hb : (B+1)⁻¹ ≤ density g x := by
    rw [← inv_inv (density g x)]
    apply inv_anti₀ (inv_pos.mpr hp)
    exact ((le_abs_self _).trans ((h g hg).1.val_le x hc)).trans (by linarith)
  rw [Real.inner_apply,← sq,mul_assoc]
  have hs : (grad u i x)^2 ≤ ∑ j, (grad u j x)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (grad u j x)) (Finset.mem_univ i)
  refine (mul_le_mul hb ((mul_le_mul_of_nonneg_left hs hl.le).trans
    ((hg.2 x hc).2.1 (fun j => grad u j x))) (by positivity) hp.le).trans ?_
  apply le_of_eq
  unfold quad formFn
  congr 1
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

def loadV (V : I → Wp p) (t : Energy) :=
  ∑ i, ∫ x, (V i).val (zeroIndex 4 1) x * grad t i x ∂μ

theorem Weak.form_eq (he : Weak g v b V) {a : Lp ℝ 2 μ} (ha : a =ᵐ[μ] b)
    (t : Energy) : form g v t = ⟪a,base t⟫_ℝ + loadV V t := by
  refine (he t).trans (congrArg (· + loadV V t) ?_)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  rw [Real.inner_apply,hx]

/-- Estimates for changes of variables. No equation on the functions being
transported is used in these estimates. -/
def Transport : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 →
    ∀ lam K : ℝ, 0 < lam → 0 < K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ i : I, ∃ U : ℝ → Energy → Energy,
      (∀ u, U 0 u = u) ∧
      (∀ u φ, HasDerivAt (fun s => lpDistribution (base (U s u)) φ)
        (direction u i φ) 0) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ),
        (∀ t, ‖base (U (-s) t) - base t‖ ≤ C * ‖s‖ * ‖grad t‖) ∧
        (∀ (V : I → Wp p) (R : ℝ), (∀ k, ‖V k‖ ≤ R) → ∀ t,
          ‖loadV V (U (-s) t) - loadV V t‖ ≤ C * R * ‖s‖ * ‖grad t‖) ∧
        (∀ g, MetricBounds g lam K → ∀ u t,
          ‖form g (U s u) t - form g u (U (-s) t)‖ ≤ C * ‖u‖ * ‖s‖ * ‖grad t‖)

theorem coercive_difference {δ M : ℝ} (hδ : 0 < δ) (hm : 0 ≤ M)
    (hg : MetricBounds g lam K) (hl : 0 < lam) (hk : 0 ≤ K)
    (hc : ∀ w : Energy, δ * ‖grad w‖^2 ≤ form g w w)
    (u v : Energy) (hr : ∀ t, ‖form g u t - form g v t‖ ≤ M * ‖grad t‖) (j : I) :
    ‖grad u j - grad v j‖ ≤ M / δ := by
  let w := u-v
  have h := hc w
  rw [show form g w w = _ from form_sub hg hl hk u v w] at h
  have h' := h.trans ((le_abs_self _).trans (hr w))
  have hle : ‖grad w‖ ≤ M / δ := by
    rcases (norm_nonneg (grad w)).eq_or_lt with hz|hz
    · rw [← hz]
      exact div_nonneg hm hδ.le
    apply (le_div_iff₀ hδ).mpr
    apply le_of_mul_le_mul_right _ hz
    convert h' using 1
    ring
  exact ((pi_norm_le_iff_of_nonneg (div_nonneg hm hδ.le)).mp hle) j

theorem of_transport (h : Transport) : Specs.IndexGeometry.GEO12.Neumann.variationalH2 := by
  apply of_tangential
  intro p hp hp2 hp4 lam K hl hk
  obtain ⟨C,hC,hU⟩ := h p hp2 hp4 lam K hl hk
  obtain ⟨L,hL,hlo⟩ := lower_l2 hp2.le (hp4.trans_le le_top).ne
  obtain ⟨δ,hδ,hco⟩ := coercive hl hk.le
  let A := (L + 1) * C
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A / δ + 8,by positivity,?_⟩
  intro g hg v b V R hb hV he i j φ
  have hr := (norm_nonneg b).trans hb
  obtain ⟨a,ha,han⟩ := hlo b
  obtain ⟨U,hu,hd,ht⟩ := hU i
  have hgrad : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k, ‖grad (U s v) k - grad v k‖ ≤
      A / δ * (R + ‖v‖) * ‖s‖ := by
    filter_upwards [ht] with s hs
    intro k
    rw [show A / δ * (R + ‖v‖) * ‖s‖ = A * (R + ‖v‖) * ‖s‖ / δ by ring]
    refine coercive_difference hδ (by positivity) hg hl hk.le (hco g hg) _ _ ?_ k
    intro t
    have eq : form g (U s v) t - form g v t =
        (form g (U s v) t - form g v (U (-s) t)) +
        ⟪a,base (U (-s) t) - base t⟫_ℝ + (loadV V (U (-s) t) - loadV V t) := by
      rw [he.form_eq ha,he.form_eq ha,inner_sub_right]
      ring
    have hdata := (norm_inner_le_norm a (base (U (-s) t) - base t) (𝕜 := ℝ)).trans
      (mul_le_mul (han.trans (mul_le_mul_of_nonneg_left hb hL)) (hs.1 t)
        (norm_nonneg _) (by positivity))
    rw [eq]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add (hs.2.2 g hg v t) hdata))
      (hs.2.1 V R hV t)).trans ?_)
    unfold A
    linarith [show 0 ≤ L * C * ‖v‖ * ‖s‖ * ‖grad t‖ by positivity]
  refine (tangent_of_curve i (fun s => U s v) (hu v) (hd v)
    (by positivity) hgrad j φ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith

namespace Boost
open Real

def den (i : I) (s : ℝ) (x : X) := cosh s + sinh s * x i
def num (i : I) (s : ℝ) (x : X) (k : I) :=
  if k = i then cosh s * x k + sinh s else x k
def move (i : I) (s : ℝ) (x : X) : X := fun k => num i s x k / den i s x

theorem coord_le (i : I) {x : X} (hx : x ∈ closedBall) : |x i| ≤ 1 := by
  have hs : (∑ k, (x k)^2) ≤ 1 :=
    closure_minimal (s := (ball : Set X)) (t := {y | (∑ k, (y k)^2) ≤ 1})
      (fun _ h => (ball_lt h).le) (isClosed_le (by fun_prop) continuous_const) hx
  have hi : (x i)^2 ≤ ∑ k, (x k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
  rw [abs_le]
  constructor <;> nlinarith

theorem den_pos (i : I) (s : ℝ) {x : X} (hx : x ∈ closedBall) : 0 < den i s x := by
  have ha : |sinh s| < cosh s := by
    have h := sinh_lt_cosh (-s)
    rw [sinh_neg,cosh_neg] at h
    exact abs_lt.mpr ⟨by linarith,sinh_lt_cosh s⟩
  have hb : |sinh s * x i| < cosh s := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (coord_le i hx)) ha
  unfold den
  linarith [(abs_lt.mp hb).1]

@[simp] theorem move_zero (i : I) (x : X) : move i 0 x = x := by
  ext k
  simp [move,num,den]

theorem preserved (i : I) (s : ℝ) (x : X) :
    den i s x ^ 2 - ∑ k, num i s x k ^ 2 = 1 - ∑ k, (x k)^2 := by
  have he : ∑ k, (num i s x k ^ 2 - (x k)^2) =
      num i s x i ^ 2 - (x i)^2 := by
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ h => by simp [num,h]
  rw [Finset.sum_sub_distrib] at he
  have hi : den i s x ^ 2 - num i s x i ^ 2 = 1 - (x i)^2 := by
    simp only [den,num,ite_true]
    linear_combination (1 - (x i)^2) * Real.cosh_sq_sub_sinh_sq s
  linarith

theorem maps (i : I) (s : ℝ) : MapsTo (move i s) (ball : Set X) ball := by
  intro x hx
  have hd := den_pos i s (subset_closure hx)
  change (∑ k, (move i s x k - (0 : X) k)^2) < (1 : ℝ)^2
  simp only [Pi.zero_apply,sub_zero,move,div_pow,← Finset.sum_div,one_pow]
  rw [div_lt_iff₀ (by positivity)]
  linarith [preserved i s x,ball_lt hx]

theorem inverse (i : I) (s : ℝ) {x : X} (hx : x ∈ closedBall) :
    move i (-s) (move i s x) = x := by
  have hd := (den_pos i s hx).ne'
  have he : den i (-s) (move i s x) = (den i s x)⁻¹ := by
    simp only [den,move,num,ite_true,cosh_neg,sinh_neg] at *
    field_simp
    linear_combination Real.cosh_sq_sub_sinh_sq s
  ext k
  rw [move,he,div_inv_eq_mul]
  by_cases hk : k = i
  · subst k
    simp only [num,ite_true,move,cosh_neg,sinh_neg]
    field_simp
    unfold den
    linear_combination x i * Real.cosh_sq_sub_sinh_sq s
  · simp only [num,show (k = i) = False from eq_false hk,ite_false,move]
    exact div_mul_cancel₀ _ hd

theorem bijective (i : I) (s : ℝ) : BijOn (move i s) (ball : Set X) ball := by
  refine ⟨maps i s,fun x hx y hy he => ?_,fun y hy => ⟨move i (-s) y,maps i (-s) hy,?_⟩⟩
  · rw [← inverse i s (subset_closure hx), he, inverse i s (subset_closure hy)]
  · simpa using inverse i (-s) (subset_closure hy)

theorem smooth (i : I) {z : ℝ × X} (hx : z.2 ∈ closedBall) :
    ContDiffAt ℝ ∞ (fun w : ℝ × X => move i w.1 w.2) z := by
  apply contDiffAt_pi.mpr
  intro k
  refine ContDiffAt.div ?_ ?_ (den_pos i z.1 hx).ne'
  · unfold num
    split <;> fun_prop
  · unfold den
    fun_prop

theorem smooth_x (i : I) (s : ℝ) {x : X} (hx : x ∈ closedBall) :
    ContDiffAt ℝ ∞ (move i s) x :=
  (smooth i (z := (s,x)) hx).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem velocity (i : I) (x : X) :
    HasDerivAt (fun s => move i s x) (coordinateVector i - x i • x) 0 := by
  apply hasDerivAt_pi.mpr
  intro k
  have hd := (Real.hasDerivAt_cosh 0).add ((Real.hasDerivAt_sinh 0).mul_const (x i))
  have hn : den i 0 x ≠ 0 := by simp [den]
  by_cases hk : k = i
  · subst k
    have h := (((Real.hasDerivAt_cosh 0).mul_const (x i)).add
      (Real.hasDerivAt_sinh 0)).div hd hn
    simpa [move,num,den,coordinateVector,smul_eq_mul,mul_comm] using! h
  · have h := (hasDerivAt_const (0 : ℝ) (x k)).div hd hn
    simpa [move,num,den,coordinateVector,hk,smul_eq_mul,mul_comm] using! h

def jac (i : I) (s : ℝ) (x : X) := |(fderiv ℝ (move i s) x).det|

theorem substitution (i : I) (s : ℝ) (f : X → ℝ) :
    (∫ x, f x ∂μ) = ∫ x, jac i s x * f (move i s x) ∂μ := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    ball.isOpen.measurableSet (f := move i s) (f' := fderiv ℝ (move i s))
    (fun x hx => ((smooth_x i s (subset_closure hx)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) (bijective i s).injOn f
  rw [(bijective i s).image_eq] at h
  exact h


theorem smooth_derivative (i : I) {z : ℝ × X} (hx : z.2 ∈ closedBall) :
    ContDiffAt ℝ ∞ (fun w : ℝ × X => fderiv ℝ (move i w.1) w.2) z := by
  apply ContDiffAt.fderiv (f := fun w : ℝ × X => move i w.1)
    (g := Prod.snd) (n := ∞) _ contDiffAt_snd (by simp)
  exact (smooth i (z := z) hx).comp (z,z.2)
    (show ContDiffAt ℝ ∞ (fun w : (ℝ × X) × X => (w.1.1,w.2)) (z,z.2) from by fun_prop)

theorem smooth_det (i : I) {z : ℝ × X} (hx : z.2 ∈ closedBall) :
    ContDiffAt ℝ ∞ (fun w : ℝ × X => (fderiv ℝ (move i w.1) w.2).det) z := by
  let A (w : ℝ × X) := fderiv ℝ (move i w.1) w.2
  have ha : ContDiffAt ℝ ∞ A z := smooth_derivative i hx
  change ContDiffAt ℝ ∞ (fun w => LinearMap.det (A w).toLinearMap) z
  simp only [← LinearMap.det_toMatrix',Matrix.det_apply',LinearMap.toMatrix'_apply,
    ContinuousLinearMap.coe_coe]
  fun_prop

theorem variation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × X → E) (hf : ∀ z, z.2 ∈ closedBall → ContDiffAt ℝ ∞ f z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall,
      ‖f (s,x) - f (0,x)‖ ≤ C * ‖s‖ := by
  have hc := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod ball_geometry.1.isCompact_closure
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ f) _ from fun z hz =>
      ((hf z hz.2).continuousAt_fderiv (by simp)).continuousWithinAt)
  refine ⟨max M 0,le_max_right _ _,fun s hs x hx => ?_⟩
  have hsub : Icc (-1 : ℝ) 1 ×ˢ ({x} : Set X) ⊆ Icc (-1 : ℝ) 1 ×ˢ closedBall :=
    prod_mono Subset.rfl (singleton_subset_iff.mpr hx)
  have hv := ((convex_Icc (-1 : ℝ) 1).prod (convex_singleton x)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hf y (hsub hy).2).differentiableAt (by simp))
    (fun y hy => (hM y (hsub hy)).trans (le_max_left M 0))
    (show (0,x) ∈ _ from ⟨by norm_num,rfl⟩) (show (s,x) ∈ _ from ⟨hs,rfl⟩)
  simpa [Prod.norm_def] using hv

@[simp] theorem zero_deriv (i : I) (x : X) :
    fderiv ℝ (move i 0) x = ContinuousLinearMap.id ℝ X := by
  rw [show move i 0 = id from funext (move_zero i),fderiv_id]

@[simp] theorem zero_det (i : I) (x : X) :
    (fderiv ℝ (move i 0) x).det = 1 := by
  rw [zero_deriv]
  exact LinearMap.det_id

theorem quantitative (i : I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall,
      ‖move i s x - x‖ ≤ C * ‖s‖ ∧
      ‖fderiv ℝ (move i s) x - ContinuousLinearMap.id ℝ X‖ ≤ C * ‖s‖ ∧
      |jac i s x - 1| ≤ C * ‖s‖ := by
  obtain ⟨A,ha,h1⟩ := variation (fun z => move i z.1 z.2) (fun _ => smooth i)
  obtain ⟨B,hb,h2⟩ := variation (fun z => fderiv ℝ (move i z.1) z.2)
    (fun _ => smooth_derivative i)
  obtain ⟨D,hd,h3⟩ := variation (fun z => (fderiv ℝ (move i z.1) z.2).det)
    (fun _ => smooth_det i)
  refine ⟨A+B+D,by positivity,fun s hs x hx => ⟨?_,?_,?_⟩⟩
  · simpa only [move_zero] using (h1 s hs x hx).trans
      (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+B+D) (norm_nonneg _))
  · simpa only [zero_deriv] using (h2 s hs x hx).trans
      (mul_le_mul_of_nonneg_right (by linarith : B ≤ A+B+D) (norm_nonneg _))
  · have ht := (h3 s hs x hx).trans
      (mul_le_mul_of_nonneg_right (by linarith : D ≤ A+B+D) (norm_nonneg _))
    rw [zero_det,Real.norm_eq_abs] at ht
    simpa only [abs_one,jac] using
      (abs_abs_sub_abs_le_abs_sub (fderiv ℝ (move i s) x).det 1).trans ht

theorem pull_integral (i : I) (s : ℝ) (f : X → ℝ) :
    (∫ x, f (move i s x) ∂μ) = ∫ x, jac i (-s) x * f x ∂μ := by
  rw [substitution i (-s) (fun x => f (move i s x))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  have he := inverse i (-s) (subset_closure hx)
  rw [neg_neg] at he
  rw [he]

theorem pull_integrable (i : I) (s : ℝ) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => f (move i s x)) μ := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    ball.isOpen.measurableSet (f := move i (-s)) (f' := fderiv ℝ (move i (-s)))
    (fun x hx => ((smooth_x i (-s) (subset_closure hx)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) (bijective i (-s)).injOn (fun x => f (move i s x))
  rw [(bijective i (-s)).image_eq] at h
  apply h.mpr
  have hc : ContinuousOn (jac i (-s)) closedBall := by
    intro x hx
    exact (((smooth_det i (z := (-s,x)) hx).continuousAt.comp
      (show ContinuousAt (fun y : X => (-s,y)) x by fun_prop)).abs).continuousWithinAt
  obtain ⟨M,hM⟩ := ball_geometry.1.isCompact_closure.exists_bound_of_continuousOn hc
  apply (hf.bdd_mul ((hc.mono subset_closure).aestronglyMeasurable ball.isOpen.measurableSet)
    ((ae_restrict_mem ball.isOpen.measurableSet).mono fun x hx => hM x (subset_closure hx))).congr
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  have he := inverse i (-s) (subset_closure hx)
  rw [neg_neg] at he
  rw [he]
  rfl

theorem pull_ae (i : I) (s : ℝ) {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, P (move i s x) := by
  classical
  let f (x : X) : ℝ := if P x then 0 else 1
  have hz : f =ᵐ[μ] 0 := h.mono fun x hx => by simp [f,hx]
  have hi := pull_integrable i s ((integrable_zero X ℝ μ).congr hz.symm)
  have he : (∫ x, f (move i s x) ∂μ) = 0 := by
    rw [pull_integral]
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    rw [hx,Pi.zero_apply,mul_zero]
  have hn : (0 : X → ℝ) ≤ᵐ[μ] fun x => f (move i s x) :=
    Filter.Eventually.of_forall fun x => by simp [f]; split <;> norm_num
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp he] with x hx
  by_contra hh
  simp [f,hh] at hx

abbrev LTwo := Lp ℝ 2 μ

theorem mem_pull (i : I) (s : ℝ) (u : LTwo) : MemLp (fun x => u (move i s x)) 2 μ := by
  have hu := Lp.memLp u
  refine (memLp_two_iff_integrable_sq
    (pull_integrable i s (hu.integrable (by norm_num))).1).mpr ?_
  exact pull_integrable i s ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).mp hu)

def pull (i : I) (s : ℝ) : LTwo →ₗ[ℝ] LTwo where
  toFun u := (mem_pull i s u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (mem_pull i s (u+v)).coeFn_toLp.trans (Filter.EventuallyEq.trans ?_
      (Lp.coeFn_add _ _).symm)
    filter_upwards [pull_ae i s (Lp.coeFn_add u v), (mem_pull i s u).coeFn_toLp,
      (mem_pull i s v).coeFn_toLp] with x hx hu hv
    rw [Pi.add_apply,hu,hv]
    exact hx
  map_smul' c u := by
    apply Lp.ext
    rw [RingHom.id_apply]
    refine (mem_pull i s (c • u)).coeFn_toLp.trans (Filter.EventuallyEq.trans ?_
      (Lp.coeFn_smul c _).symm)
    filter_upwards [pull_ae i s (Lp.coeFn_smul c u), (mem_pull i s u).coeFn_toLp] with x hx hu
    rw [Pi.smul_apply,hu]
    exact hx

theorem pull_apply (i : I) (s : ℝ) (u : LTwo) :
    pull i s u =ᵐ[μ] fun x => u (move i s x) := (mem_pull i s u).coeFn_toLp

theorem pull_norm_sq (i : I) (s : ℝ) (u : LTwo) :
    ‖pull i s u‖ ^ 2 = ∫ x, jac i (-s) x * (u x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← pull_integral i s (fun x => (u x)^2)]
  apply integral_congr_ae
  filter_upwards [pull_apply i s u] with x hx
  rw [Real.inner_apply,hx,sq]

theorem pull_bound (i : I) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u : LTwo,
      ‖pull i s u‖ ≤ M * ‖u‖ := by
  obtain ⟨C,hC,h⟩ := quantitative i
  refine ⟨C+1,by positivity,fun s hs u => ?_⟩
  have hneg : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hs' : ‖-s‖ ≤ 1 := by rw [norm_neg,Real.norm_eq_abs,abs_le]; exact hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [pull_norm_sq,mul_pow,← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  apply integral_mono_of_nonneg _ ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul _)
  · filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    have hj := ((le_abs_self _).trans (h (-s) hneg x (subset_closure hx)).2.2).trans
      (mul_le_of_le_one_right hC hs')
    rw [Real.inner_apply,← sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · exact Filter.Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _)


private theorem multiplier_exists {a : X → ℝ} (ha : ContinuousOn a closedBall) :
    ∃ M : LTwo →L[ℝ] LTwo, ∀ v, M v =ᵐ[μ] fun x => a x * v x := by
  obtain ⟨C,hC⟩ := ball_geometry.1.isCompact_closure.exists_bound_of_continuousOn ha
  have hm : AEStronglyMeasurable a μ :=
    (ha.mono subset_closure).aestronglyMeasurable ball.isOpen.measurableSet
  have hb (v : LTwo) : ∀ᵐ x ∂μ, ‖a x * v x‖ ≤ C * ‖v x‖ := by
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)
  have hmem (v : LTwo) : MemLp (fun x => a x * v x) 2 μ :=
    (Lp.memLp v).of_le_mul (hm.mul (Lp.aestronglyMeasurable v)) (hb v)
  let M := fun v => (hmem v).toLp _
  have he (v : LTwo) : M v =ᵐ[μ] fun x => a x * v x := MemLp.coeFn_toLp _
  let L : LTwo →ₗ[ℝ] LTwo := {
    toFun := M
    map_add' := by
      intro u v
      apply Lp.ext
      refine (he _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add (M u) (M v)).symm)
      filter_upwards [he u, he v, Lp.coeFn_add u v] with x hu hv hx
      rw [hx, Pi.add_apply, Pi.add_apply, hu, hv, mul_add]
    map_smul' := by
      intro c u
      apply Lp.ext
      refine (he _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c (M u)).symm)
      filter_upwards [he u, Lp.coeFn_smul c u] with x hu hx
      rw [hx, Pi.smul_apply, Pi.smul_apply, hu, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  have hL (v : LTwo) : ‖L v‖ ≤ C * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he v,hb v] with x hx hy
    exact (congrArg norm hx).trans_le hy
  exact ⟨L.mkContinuous C hL, he⟩

theorem coord_eq (i : I) : HalfSpace.coordinateIndex i = coordinateIndex i := by
  apply HalfSpace.derivativeIndex_ext
  rw [HalfSpace.coordinateIndex,natIndex_boundedIndex,natIndex_coordinateIndex]

theorem linear_expand (L : X →L[ℝ] ℝ) (x : X) :
    L x = ∑ k, x k * L (coordinateVector k) := by
  have hx : ∑ k, x k • coordinateVector k = x := by
    ext j
    simp [Finset.sum_apply,coordinateVector,Pi.single_apply]
  conv_lhs => rw [← hx]
  simp [map_sum]

def entry (i : I) (s : ℝ) (j k : I) (x : X) :=
  fderiv ℝ (move i s) x (coordinateVector j) k

theorem entry_cont (i : I) (s : ℝ) (j k : I) :
    ContinuousOn (entry i s j k) closedBall := by
  intro x hx
  have h := ((smooth_x i s hx).continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := coordinateVector j))
  exact ((show Continuous (fun y : X => y k) from continuous_apply k).continuousAt.comp h).continuousWithinAt

theorem pull_weak (i : I) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1)
    (A : I → I → LTwo →L[ℝ] LTwo)
    (ha : ∀ j k (w : LTwo), A j k w =ᵐ[μ] fun x => entry i s j k x * w x)
    (u : Wp 2) :
    Lines.HasWeakCoordinateDerivatives (pull i s (u.val (zeroIndex 4 1)))
      (fun j => ∑ k, A j k (pull i s (u.val (coordinateIndex k)))) := by
  obtain ⟨hb,hc⟩ := ball_geometry
  have hd := C1Extension.smooth_density ℝ 4 ball hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    2 (by norm_num)
  obtain ⟨M,_,hm⟩ := pull_bound i
  let T := (pull i s).mkContinuous M (hm s hs)
  let F (w : Wp 2) := T (w.val (zeroIndex 4 1))
  let G (w : Wp 2) (j : I) := ∑ k, A j k (T (w.val (coordinateIndex k)))
  have hf : Continuous F := T.continuous.comp (continuous_sobolev_component _)
  have hg (j : I) : Continuous (fun w => G w j) :=
    continuous_finsetSum _ fun k _ => (A j k).continuous.comp
      (T.continuous.comp (continuous_sobolev_component _))
  change Lines.HasWeakCoordinateDerivatives (F u) (G u)
  refine hd.induction (P := fun w => Lines.HasWeakCoordinateDerivatives (F w) (G w)) ?_ ?_ u
  · rintro w ⟨f,hf',hw⟩
    have hgrad (k : I) : w.val (coordinateIndex k) =ᵐ[μ]
        fun x => fderiv ℝ f x (coordinateVector k) := by
      rw [← coord_eq]
      exact C1Extension.Classical.c1_representative_derivative w f
        (hf'.of_le (by simp)).contDiffOn hw k
    apply C1Extension.Classical.c1_classical_hasWeak (f ∘ move i s)
    · exact fun x hx => ((hf'.contDiffAt.comp x (smooth_x i s (subset_closure hx))).of_le
        (by simp)).contDiffWithinAt
    · exact (pull_apply i s _).trans (pull_ae i s hw)
    intro j
    refine (Lp.coeFn_finsetSum Finset.univ
      (fun k => A j k (pull i s (w.val (coordinateIndex k))))).trans ?_
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet,
      ae_all_iff.mpr fun k => ha j k (pull i s (w.val (coordinateIndex k))),
      ae_all_iff.mpr fun k => (pull_apply i s (w.val (coordinateIndex k))).trans
        (pull_ae i s (hgrad k))] with x hx h1 h2
    rw [fderiv_comp x (hf'.differentiable (by simp) _)
      ((smooth_x i s (subset_closure hx)).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,linear_expand,Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [h1 k,h2 k]; rfl
  · have eq : {w : Wp 2 | Lines.HasWeakCoordinateDerivatives (F w) (G w)} =
        ⋂ j : I, ⋂ φ : Test, {w | lpTestEvaluation φ (G w j) =
          -lpTestEvaluation (testPartialCLM [j] φ) (F w)} := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,lpTestEvaluation_apply]
      exact ⟨fun h j φ => DFunLike.congr_fun (h j) φ,
        fun h j => ContinuousLinearMap.ext fun φ => h j φ⟩
    rw [eq]
    exact isClosed_iInter fun j => isClosed_iInter fun φ => isClosed_eq
      ((lpTestEvaluation φ).continuous.comp (hg j))
      (((lpTestEvaluation (testPartialCLM [j] φ)).continuous.comp hf).neg)

theorem energy_pull (i : I) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) (u : Energy) :
    ∃ w : Energy, base w = pull i s (base u) ∧ ∀ j : I, grad w j =ᵐ[μ]
      fun x => ∑ k, entry i s j k x * grad u k (move i s x) := by
  choose A hA using fun j k => multiplier_exists (entry_cont i s j k)
  let G (j : I) := ∑ k, A j k (pull i s (grad u k))
  have hw : Lines.HasWeakCoordinateDerivatives (pull i s (base u)) G :=
    pull_weak i s hs A hA ⟨(derivativeTupleToL2 ℝ ball 1).symm u.val,u.property⟩
  obtain ⟨z,hz⟩ := (Lines.first_order_membership_iff (pull i s (base u))).mpr ⟨G,hw⟩
  let w : Energy := ⟨(derivativeTupleToL2 ℝ ball 1) z.val,by
    change (derivativeTupleToL2 ℝ ball 1).symm ((derivativeTupleToL2 ℝ ball 1) _) ∈
      derivativeGraph ℝ ball 1 2
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact z.property⟩
  refine ⟨w,hz,fun j => ?_⟩
  have he : grad w j = G j := by
    apply lpDistribution_injective
    ext φ
    rw [grad_pair,show base w = _ from hz,hw j]
    rfl
  rw [he]
  refine (Lp.coeFn_finsetSum Finset.univ (fun k => A j k (pull i s (grad u k)))).trans ?_
  filter_upwards [ae_all_iff.mpr fun k => hA j k (pull i s (grad u k)),
    ae_all_iff.mpr fun k => pull_apply i s (grad u k)] with x h1 h2
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [h1 k,h2 k]

def shift (i : I) (s : ℝ) (u : Energy) : Energy :=
  if h : s ∈ Icc (-1 : ℝ) 1 then (energy_pull i s h u).choose else u

theorem shift_base (i : I) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (u : Energy) :
    base (shift i s u) = pull i s (base u) := by
  simp only [shift,hs,↓reduceDIte]
  exact (energy_pull i s hs u).choose_spec.1

theorem shift_grad (i : I) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (u : Energy) (j : I) :
    grad (shift i s u) j =ᵐ[μ] fun x => ∑ k, entry i s j k x * grad u k (move i s x) := by
  simp only [shift,hs,↓reduceDIte]
  exact (energy_pull i s hs u).choose_spec.2 j

theorem shift_zero (i : I) (u : Energy) : shift i 0 u = u := by
  have h : base (shift i 0 u) = base u := by
    rw [shift_base i (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]
    apply Lp.ext
    simpa only [move_zero] using pull_apply i 0 (base u)
  let E := sobolevToHilbert ℝ 4 ball 1
  apply E.symm.injective
  exact sobolev_underlying_injective ℝ 4 ball 1 2 h

def field (i : I) (x : X) := coordinateVector i - x i • x

theorem velocity_at (i : I) {x : X} (hx : x ∈ closedBall) (s : ℝ) :
    HasDerivAt (fun t => move i t x) (field i (move i s x)) s := by
  apply hasDerivAt_pi.mpr
  intro k
  have hd := (Real.hasDerivAt_cosh s).add ((Real.hasDerivAt_sinh s).mul_const (x i))
  have hn := (den_pos i s hx).ne'
  by_cases hk : k = i
  · subst k
    have h := (((Real.hasDerivAt_cosh s).mul_const (x i)).add
      (Real.hasDerivAt_sinh s)).div hd hn
    convert h using 1
    · simp only [move,num,ite_true,den,Pi.div_def,Pi.add_def]
    · simp [field,coordinateVector,move,num,den]
      unfold den at hn
      rw [add_comm (sinh s * x i) (cosh s), add_comm (sinh s) (cosh s * x i)]
      rw [div_mul_div_comm, ← sq, ← sq, sub_div]
      simp only [div_self (pow_ne_zero 2 hn)]
  · have h := (hasDerivAt_const s (x k)).div hd hn
    convert h using 1
    · simp [move,num,den,hk,Pi.div_def,Pi.add_def]
    · simp [field,coordinateVector,move,num,den,hk]
      unfold den at hn
      field_simp
      ring

theorem generator_exists (i : I) :
    ∃ G : (I → LTwo) →L[ℝ] LTwo, ∀ w, G w =ᵐ[μ]
      fun x => ∑ k, field i x k * w k x := by
  choose A hA using fun k : I => multiplier_exists
    (a := fun x => field i x k) (by unfold field; fun_prop)
  refine ⟨∑ k, (A k).comp (ContinuousLinearMap.proj k), fun w => ?_⟩
  simp only [sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  refine (Lp.coeFn_finsetSum Finset.univ (fun k => A k (w k))).trans ?_
  filter_upwards [ae_all_iff.mpr fun k => hA k (w k)] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => hx k

def generator (i : I) := (generator_exists i).choose
theorem generator_apply (i : I) (w : I → LTwo) :
    generator i w =ᵐ[μ] fun x => ∑ k, field i x k * w k x :=
  (generator_exists i).choose_spec w

theorem generator_test (i : I) (v : Energy) (φ : Test) :
    lpDistribution (generator i (grad v)) φ = direction v i φ := by
  have hint (k : I) : Integrable (fun x =>
      mulT (coord k) (mulT (coord i) φ) x * grad v k x) μ :=
    (mulT (coord k) (mulT (coord i) φ)).integrable_bilin
      (ContinuousLinearMap.mul ℝ ℝ) (domainLp_locallyIntegrable _)
  have h0 : Integrable (fun x => φ x * grad v i x) μ :=
    φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) (domainLp_locallyIntegrable _)
  simp only [direction,lpDistribution_apply]
  rw [← integral_finsetSum _ (fun k _ => hint k),
    ← integral_sub h0 (integrable_finsetSum _ (fun k _ => hint k))]
  apply integral_congr_ae
  filter_upwards [generator_apply i (grad v)] with x hx
  rw [hx]
  simp only [field,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
    mul_sub,Finset.mul_sum,mulT,multiplyTestCLM_apply,coord]
  simp [coordinateVector,Pi.single_apply,ite_mul, mul_comm,mul_left_comm,mul_assoc]

theorem inner_pull_repr {f : X → ℝ} {a : LTwo} (ha : a =ᵐ[μ] f)
    (i : I) (w : LTwo) (s : ℝ) :
    Integrable (fun x => f (move i s x) * w x) μ ∧
    ⟪pull i s a,w⟫_ℝ = ∫ x, f (move i s x) * w x ∂μ := by
  have h : (fun x => ⟪pull i s a x,w x⟫_ℝ) =ᵐ[μ] fun x => f (move i s x) * w x := by
    filter_upwards [(pull_apply i s a).trans (pull_ae i s ha)] with x hx
    rw [Real.inner_apply,hx]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) (pull i s a) w).congr h,
    (L2.inner_def _ _).trans (integral_congr_ae h)⟩

theorem inner_pull_smooth (i : I) (w : LTwo) (v : Energy) {f : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hv : base v =ᵐ[μ] f) (s : ℝ) :
    HasDerivAt (fun t => ⟪pull i t (base v),w⟫_ℝ)
      ⟪pull i s (generator i (grad v)),w⟫_ℝ s := by
  let F (x : X) := fderiv ℝ f x (field i x)
  have hF : Continuous F :=
    (hf.continuous_fderiv (by simp)).clm_apply (by unfold field; fun_prop)
  have hgrad (k : I) : grad v k =ᵐ[μ] fun x => fderiv ℝ f x (coordinateVector k) := by
    unfold grad
    rw [← coord_eq]
    exact C1Extension.Classical.c1_representative_derivative (p := 2) (Ω := ball)
      ⟨(derivativeTupleToL2 ℝ ball 1).symm v.val,v.property⟩ f
      (hf.of_le (by simp)).contDiffOn hv k
  have hG : generator i (grad v) =ᵐ[μ] F := by
    filter_upwards [generator_apply i (grad v),ae_all_iff.mpr hgrad] with x hx hk
    rw [hx]
    unfold F
    rw [linear_expand]
    exact Finset.sum_congr rfl fun k _ => by rw [hk k]
  obtain ⟨M,hM⟩ := ball_geometry.1.isCompact_closure.exists_bound_of_continuousOn hF.continuousOn
  simp_rw [(inner_pull_repr hv i w _).2,(inner_pull_repr hG i w _).2]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => f (move i t x) * w x) (F' := fun t x => F (move i t x) * w x)
    (bound := fun x => M * ‖w x‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (inner_pull_repr hv i w t).1.1)
    (inner_pull_repr hv i w s).1 (inner_pull_repr hG i w s).1.1 ?_
    (((Lp.memLp w).integrable (by norm_num)).norm.const_mul M) ?_).2
  · filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    intro t _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _ (subset_closure (maps i t hx))) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    intro t _
    exact (((hf.differentiable (by simp) (move i t x)).hasFDerivAt.comp_hasDerivAt t
      (velocity_at i (subset_closure hx) t)).mul_const (w x))

open Filter
theorem inner_pull_deriv (i : I) (w : LTwo) (v : Energy) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => ⟪pull i t (base v),w⟫_ℝ)
      ⟪pull i s (generator i (grad v)),w⟫_ℝ s := by
  obtain ⟨hb,hc⟩ := ball_geometry
  have hd := C1Extension.smooth_density ℝ 4 ball hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    2 (by norm_num)
  let E := sobolevToHilbert ℝ 4 ball 1
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd (E.symm v))
  have hv : Tendsto (fun n => E (u n)) atTop (𝓝 v) := by
    simpa only [Function.comp_def,E.apply_symm_apply] using (E.continuous.tendsto _).comp ht
  obtain ⟨M,hM,hp⟩ := pull_bound i
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun n t => ⟪pull i t (base (E (u n))),w⟫_ℝ)
    (f' := fun n t => ⟪pull i t (generator i (grad (E (u n)))),w⟫_ℝ)
    (g' := fun t => ⟪pull i t (generator i (grad v)),w⟫_ℝ)
    (l := atTop) isOpen_Ioo ?_ ?_ ?_ hs
  · have cg : Continuous (fun a : Energy => generator i (grad a)) :=
      (generator i).continuous.comp (continuous_pi fun k =>
        (PiLp.continuous_apply 2 _ (coordinateIndex k)).comp continuous_subtype_val)
    have ht' := (cg.tendsto v).comp hv
    have hlim : Tendsto (fun n => M * ‖generator i (grad v) -
        generator i (grad (E (u n)))‖ * ‖w‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_const_nhds (x := M) |>.mul
          ((tendsto_const_nhds (x := generator i (grad v))).sub ht').norm).mul
            (tendsto_const_nhds (x := ‖w‖))
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    intro t ht
    rw [dist_eq_norm,← inner_sub_left,← map_sub]
    exact lt_of_le_of_lt ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hp t (Ioo_subset_Icc_self ht) _) (norm_nonneg _))) hn
  · apply Eventually.of_forall
    intro n t _
    obtain ⟨f,hf,he⟩ := hu n
    exact inner_pull_smooth i w (E (u n)) hf he t
  · intro t ht
    let T := (pull i t).mkContinuous M (hp t (Ioo_subset_Icc_self ht))
    have cb : Continuous (fun a : Energy => ⟪T (base a),w⟫_ℝ) :=
      (T.continuous.comp ((PiLp.continuous_apply 2 _ (zeroIndex 4 1)).comp
        continuous_subtype_val)).inner continuous_const
    exact (cb.tendsto v).comp hv

theorem pull_zero (i : I) (a : LTwo) : pull i 0 a = a := by
  apply Lp.ext
  simpa only [move_zero] using pull_apply i 0 a

theorem shift_derivative (i : I) (u : Energy) (φ : Test) :
    HasDerivAt (fun s => lpDistribution (base (shift i s u)) φ) (direction u i φ) 0 := by
  have h (a : LTwo) : lpDistribution a φ = ⟪a,testMap φ⟫_ℝ := by
    rw [lpDistribution_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [testToDomainLp_coe (p := 2) φ] with x hx
    change testMap φ x = φ x at hx
    rw [Real.inner_apply,hx,mul_comm]
  rw [← generator_test,h,← pull_zero i (generator i (grad u))]
  refine (inner_pull_deriv i (testMap φ) u (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with t ht
  rw [shift_base i ht,h]

theorem scalar_bound (i : I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ v : Energy,
      ‖pull i s (base v) - base v‖ ≤ C * ‖s‖ * ‖grad v‖ := by
  obtain ⟨M,hM,hp⟩ := pull_bound i
  refine ⟨M * ‖generator i‖,by positivity,fun s hs v => ?_⟩
  let w := pull i s (base v) - base v
  have h := (convex_Ioo (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => ⟪pull i t (base v),w⟫_ℝ)
    (f' := fun t => ⟪pull i t (generator i (grad v)),w⟫_ℝ)
    (C := M * (‖generator i‖ * ‖grad v‖) * ‖w‖)
    (fun t ht => (inner_pull_deriv i w v ht).hasDerivWithinAt)
    (fun t ht => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((hp t (Ioo_subset_Icc_self ht) _).trans (mul_le_mul_of_nonneg_left
        ((generator i).le_opNorm _) hM)) (norm_nonneg _)))
    (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1) hs
  rw [pull_zero,← inner_sub_left,sub_zero,show pull i s (base v) - base v = w from rfl,
    real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _)] at h
  change ‖w‖ ≤ _
  rcases (norm_nonneg w).eq_or_lt with hz|hz
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_right _ hz
  convert h using 1 <;> ring

abbrev small := Ioo (-1 : ℝ) 1

theorem neg_small {s : ℝ} (hs : s ∈ small) : -s ∈ small :=
  ⟨by linarith [hs.2],by linarith [hs.1]⟩

theorem grad_error (i : I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ small, ∀ (u : Energy) j,
      ‖grad (shift i s u) j - pull i s (grad u j)‖ ≤ C * ‖s‖ * ‖grad u‖ := by
  obtain ⟨M,hm,hp⟩ := pull_bound i
  obtain ⟨D,hd,hq⟩ := quantitative i
  refine ⟨4 * D * M,by positivity,fun s hs u j => ?_⟩
  have h := Ioo_subset_Icc_self hs
  have hn : ‖coordinateVector j‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases hk : k = j <;> simp [coordinateVector,hk]
  choose A hA using fun k : I => multiplier_exists
    ((entry_cont i s j k).sub (continuousOn_const (c := coordinateVector j k)))
  have eq : grad (shift i s u) j - pull i s (grad u j) =
      ∑ k, A k (pull i s (grad u k)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (grad (shift i s u) j) (pull i s (grad u j)),
      shift_grad i h u j, ae_all_iff.mpr (fun k => pull_apply i s (grad u k)),
      Lp.coeFn_finsetSum Finset.univ (fun k => A k (pull i s (grad u k))),
      ae_all_iff.mpr (fun k => hA k (pull i s (grad u k)))] with x hx hy hz hw ha
    rw [hx,Pi.sub_apply,hy,hz j,hw,Finset.sum_apply]
    simp only [ha,hz,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    simp [coordinateVector,Pi.single_apply,ite_mul]
  rw [eq]
  have hb (k : I) : ‖A k (pull i s (grad u k))‖ ≤ D * ‖s‖ * (M * ‖grad u‖) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((hp s h (grad u k)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (grad u) k) hm))
      (by positivity : 0 ≤ D * ‖s‖))
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hA k (pull i s (grad u k)),ae_restrict_mem ball.isOpen.measurableSet] with x hx hx'
    rw [hx,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    let L := fderiv ℝ (move i s) x - ContinuousLinearMap.id ℝ X
    exact (norm_le_pi_norm (L (coordinateVector j)) k).trans
      ((L.le_of_opNorm_le (hq s h x (subset_closure hx')).2.1 _).trans
        (mul_le_of_le_one_right (by positivity) hn))
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hb k)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

def pair (a : X → ℝ) (u w : LTwo) := ∫ x, a x * u x * w x ∂μ

theorem pair_int {a : X → ℝ} (ha : ContinuousOn a closedBall) (u w : LTwo) :
    Integrable (fun x => a x * u x * w x) μ := by
  obtain ⟨M,hM⟩ := multiplier_exists ha
  apply (L2.integrable_inner (𝕜 := ℝ) (M u) w).congr
  filter_upwards [hM u] with x hx
  rw [Real.inner_apply,hx]

theorem pair_bound {a : X → ℝ} (ha : ContinuousOn a closedBall)
    {D : ℝ} (hb : ∀ x ∈ ball, ‖a x‖ ≤ D) (u w : LTwo) :
    ‖pair a u w‖ ≤ D * ‖u‖ * ‖w‖ := by
  obtain ⟨M,hM⟩ := multiplier_exists ha
  have he : pair a u w = ⟪M u,w⟫_ℝ := by
    rw [pair,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hM u] with x hx
    rw [Real.inner_apply,hx]
  rw [he]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hM u,ae_restrict_mem ball.isOpen.measurableSet] with x hx hy
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x hy) (norm_nonneg _)

theorem pair_sub {a : X → ℝ} (ha : ContinuousOn a closedBall) (u v w : LTwo) :
    pair a u w - pair a v w = pair a (u-v) w := by
  rw [pair,pair,pair,← integral_sub (pair_int ha u w) (pair_int ha v w)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x hx
  rw [hx,Pi.sub_apply,mul_sub,sub_mul]

theorem pair_comm (a : X → ℝ) (u w : LTwo) : pair a u w = pair a w u := by
  simp only [pair,mul_right_comm (a _) (u _) (w _)]
private theorem ball_convex : Convex ℝ (ball : Set X) := by
  intro x hx y hy a b ha hb hab
  change ∑ i, (x i - (0:X) i)^2 < (1:ℝ)^2 at hx
  change ∑ i, (y i - (0:X) i)^2 < (1:ℝ)^2 at hy
  change ∑ i, ((a • x + b • y) i - (0:X) i)^2 < (1:ℝ)^2
  simp only [Pi.zero_apply, sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  calc
    _ ≤ ∑ i, (a * (x i)^2 + b * (y i)^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))
      linear_combination h + (a * (x i)^2 + b * (y i)^2) * hab
    _ < _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rcases ha.eq_or_lt with h|h
      · subst a
        simp at hab
        simpa [hab] using hy
      · nlinarith [mul_lt_mul_of_pos_left hx h, mul_le_mul_of_nonneg_left hy.le hb]


theorem uniform_lip {a : X → ℝ} (ha : Uniform a D) (hd : 0 ≤ D)
    {x y : X} (hx : x ∈ ball) (hy : y ∈ ball) :
    ‖a y - a x‖ ≤ 4 * D * ‖y - x‖ := by
  refine ball_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (ha.smooth z (subset_closure hz)).differentiableAt (by simp)) ?_ hx hy
  intro z hz
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [linear_expand]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
    (norm_mul_le _ _).trans (mul_le_mul (norm_le_pi_norm w k)
      (ha.deriv_le k z (subset_closure hz)) (norm_nonneg _) (norm_nonneg _)))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem maps_closed (i : I) (s : ℝ) : MapsTo (move i s) closedBall closedBall := by
  exact (maps i s).closure_of_continuousOn fun x hx => (smooth_x i s hx).continuousAt.continuousWithinAt

def moved (i : I) (s : ℝ) (a : X → ℝ) (x : X) := jac i s x * a (move i s x)

theorem moved_cont (i : I) (s : ℝ) {a : X → ℝ} (ha : ContinuousOn a closedBall) :
    ContinuousOn (moved i s a) closedBall := by
  have hj : ContinuousOn (jac i s) closedBall := by
    intro x hx
    exact (((smooth_det i (z := (s,x)) hx).continuousAt.comp
      (show ContinuousAt (fun y : X => (s,y)) x by fun_prop)).abs).continuousWithinAt
  exact hj.mul (ha.comp (fun x hx => (smooth_x i s hx).continuousAt.continuousWithinAt)
    (maps_closed i s))

theorem pair_pull (i : I) (s : ℝ) (a : X → ℝ) (u w : LTwo) :
    pair a (pull i s u) w = pair (moved i (-s) a) u (pull i (-s) w) := by
  rw [pair,pair,substitution i (-s)]
  apply integral_congr_ae
  filter_upwards [pull_ae i (-s) (pull_apply i s u),pull_apply i (-s) w,
    ae_restrict_mem ball.isOpen.measurableSet] with x hu hw hx
  have he := inverse i (-s) (subset_closure hx)
  rw [neg_neg] at he
  rw [hu,hw,he]
  unfold moved
  ring

theorem pair_change (i : I) (hd : 0 ≤ D) {E : ℝ} (he : 0 ≤ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ small, ∀ a, Uniform a D →
      ∀ (u u' : LTwo) (R : ℝ), ‖u‖ ≤ R → ‖u' - pull i s u‖ ≤ E * ‖s‖ * R →
      ∀ (t : Energy) j,
        ‖pair a u' (grad t j) - pair a u (grad (shift i (-s) t) j)‖ ≤
          C * R * ‖s‖ * ‖grad t‖ := by
  obtain ⟨M,hm,hp⟩ := pull_bound i
  obtain ⟨Q,hq,hj⟩ := quantitative i
  obtain ⟨N,hn,hg⟩ := grad_error i
  refine ⟨D * E + 5 * D * Q * M + D * N,by positivity,?_⟩
  intro s hs a ha u u' R hu hu' t j
  have hr := (norm_nonneg u).trans hu
  have hc : ContinuousOn a closedBall := fun x hx => (ha.smooth x hx).continuousAt.continuousWithinAt
  have hb (x) (hx : x ∈ ball) := ha.val_le x (subset_closure hx)
  have hs' := neg_small hs
  have hw := norm_le_pi_norm (grad t) j
  have h1 : ‖pair a u' (grad t j) - pair a (pull i s u) (grad t j)‖ ≤
      D * (E * ‖s‖ * R) * ‖grad t‖ := by
    rw [pair_sub hc]
    exact (pair_bound hc hb _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hu' hd) hw (norm_nonneg _) (by positivity))
  have h3 : ‖pair a u (pull i (-s) (grad t j)) - pair a u (grad (shift i (-s) t) j)‖ ≤
      D * (N * ‖s‖ * ‖grad t‖) * R := by
    rw [norm_sub_rev,pair_comm a u,pair_comm a u,pair_sub hc]
    have h := hg (-s) hs' t j
    rw [norm_neg] at h
    exact (pair_bound hc hb _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h hd) hu (norm_nonneg _) (by positivity))
  let m := moved i (-s) a
  have hmc := moved_cont i (-s) hc
  have hm' (x) (hx : x ∈ ball) : ‖(m - a) x‖ ≤ 5 * D * Q * ‖s‖ := by
    obtain ⟨hx',_,hj'⟩ := hj (-s) (Ioo_subset_Icc_self hs') x (subset_closure hx)
    rw [norm_neg] at hx' hj'
    have hy := maps i (-s) hx
    have e : (m-a) x = (jac i (-s) x - 1) * a (move i (-s) x) +
        (a (move i (-s) x) - a x) := by simp only [m,moved,Pi.sub_apply]; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hj' (hb _ hy) (norm_nonneg _) (by positivity)))
      ((uniform_lip ha hd hx hy).trans (mul_le_mul_of_nonneg_left hx' (by positivity)))).trans ?_)
    exact le_of_eq (by ring)
  have h2 : ‖pair a (pull i s u) (grad t j) - pair a u (pull i (-s) (grad t j))‖ ≤
      (5 * D * Q * ‖s‖) * R * (M * ‖grad t‖) := by
    rw [pair_pull]
    let w := pull i (-s) (grad t j)
    have eq : pair m u w - pair a u w = pair (m-a) u w := by
      rw [pair,pair,pair,← integral_sub (pair_int hmc u w) (pair_int hc u w)]
      simp only [m,Pi.sub_apply,sub_mul]
    rw [eq]
    exact (pair_bound (hmc.sub hc) hm' _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
        ((hp _ (Ioo_subset_Icc_self hs') _).trans (mul_le_mul_of_nonneg_left hw hm))
        (norm_nonneg _) (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pair a (pull i s u) (grad t j)) _).trans
    ((add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add h2 h3))).trans ?_)
  exact le_of_eq (by ring)

theorem form_change (i : I) (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ small, ∀ g, MetricBounds g lam K → ∀ u t,
      ‖form g (shift i s u) t - form g u (shift i (-s) t)‖ ≤ C * ‖u‖ * ‖s‖ * ‖grad t‖ := by
  obtain ⟨B,D,_,hd,hρ⟩ := Density.bounds hl hk
  obtain ⟨E,he,hg⟩ := grad_error i
  let F := D * K + K * D
  have hf : 0 ≤ F := by unfold F; positivity
  obtain ⟨C,hC,h⟩ := pair_change i hf he
  refine ⟨16 * C,by positivity,fun s hs g hmet u t => ?_⟩
  have hr := (hρ g hmet).2.1
  let a (j k : I) (x : X) := density g x * g j k x
  have hu (j k : I) : Uniform (a j k) F := by
    refine ⟨fun x hx => (hr.smooth x hx).mul (hmet.1 j k x hx),fun x hx => ?_,?_⟩
    · have h0 : ‖g j k x‖ ≤ K := by
        simpa only [norm_iteratedFDeriv_zero] using! (hmet.2 x hx).2.2 j k 0 (by decide)
      exact ((norm_mul_le _ _).trans (mul_le_mul (hr.val_le x hx) h0
        (norm_nonneg _) hd)).trans (le_add_of_nonneg_right (by positivity))
    · exact fun l x hx => flux_deriv hmet hr hk j k l x hx
  have eq (v w : Energy) : form g v w = ∑ j, ∑ k, pair (a j k) (grad v k) (grad w j) := by
    have hi (j k : I) := pair_int
      (show ContinuousOn (a j k) closedBall from fun x hx =>
        ((hu j k).smooth x hx).continuousAt.continuousWithinAt) (grad v k) (grad w j)
    unfold pair
    simp_rw [← integral_finsetSum _ (fun k _ => hi _ k)]
    rw [← integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
    simp only [form,formFn,a,Finset.mul_sum,mul_assoc]
  rw [eq,eq,← Finset.sum_sub_distrib]
  have hgrad : ‖grad u‖ ≤ ‖u‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun k => PiLp.norm_apply_le u.val _
  have aux (j k : I) := h s hs _ (hu j k) (grad u k) (grad (shift i s u) k) ‖u‖
    (PiLp.norm_apply_le u.val _) ((hg s hs u k).trans
      (mul_le_mul_of_nonneg_left hgrad (by positivity))) t j
  simp_rw [← Finset.sum_sub_distrib]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => aux j k))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem lower_energy (hp : 2 ≤ p) (ht : p ≠ ⊤) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : Wp p, ∃ w : Energy,
      base w =ᵐ[μ] u.val (zeroIndex 4 1) ∧ ‖base w‖ ≤ L * ‖u‖ ∧ ‖grad w‖ ≤ L * ‖u‖ := by
  obtain ⟨L,hL,h⟩ := lower_l2 hp ht
  refine ⟨L,hL,fun u => ?_⟩
  choose W hw hn using fun α => h (u.val α)
  have he (α) : lpDistribution (W α) = lpDistribution (u.val α) := by
    ext φ
    rw [lpDistribution_apply,lpDistribution_apply]
    exact integral_congr_ae ((hw α).mono fun x hx => congrArg (φ x * ·) hx)
  let w : Energy := ⟨WithLp.toLp 2 W,by
    intro α
    change lpDistribution (W α) =
      multiIndexDerivativeValue ℝ 4 ball (natIndex α) (lpDistribution (W (zeroIndex 4 1)))
    rw [he,he]
    exact u.property α⟩
  have hle (α) := (hn α).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u.val α) hL)
  exact ⟨w,hw _,hle _,(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ L * ‖u‖)).mpr
    fun j => hle (coordinateIndex j)⟩

theorem load_change (i : I) (hp : 2 ≤ p) (ht : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ small, ∀ (V : I → Wp p) (R : ℝ), (∀ k, ‖V k‖ ≤ R) → ∀ t,
      ‖loadV V (shift i (-s) t) - loadV V t‖ ≤ C * R * ‖s‖ * ‖grad t‖ := by
  obtain ⟨L,hL,hlo⟩ := lower_energy hp ht
  obtain ⟨E,he,hsc⟩ := scalar_bound i
  obtain ⟨C,hC,h⟩ := pair_change i (by norm_num : (0 : ℝ) ≤ 1) he
  refine ⟨4 * C * L,by positivity,fun s hs V R hV t => ?_⟩
  choose u hu hn hg using fun k => hlo (V k)
  let a : X → ℝ := fun _ => 1
  have ha : Uniform a 1 := by
    refine ⟨fun _ _ => contDiffAt_const,fun _ _ => by simp [a],?_⟩
    intro j x _
    simp [partialTest,a]
  have eq (w : Energy) : loadV V w = ∑ k, pair a (base (u k)) (grad w k) := by
    refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [hu k] with x hx
    simp only [hx,a,one_mul]
  rw [norm_sub_rev,eq,eq,← Finset.sum_sub_distrib]
  have aux (k : I) :
      ‖pair a (base (u k)) (grad t k) - pair a (base (u k)) (grad (shift i (-s) t) k)‖ ≤
        C * (L * R) * ‖s‖ * ‖grad t‖ := by
    have hv := mul_le_mul_of_nonneg_left (hV k) hL
    apply h s hs a ha _ _ _ ((hn k).trans hv) _ t k
    rw [norm_sub_rev]
    exact (hsc s hs _).trans (mul_le_mul_of_nonneg_left ((hg k).trans hv) (by positivity))
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => aux k)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem transport : Transport := by
  intro p hp hp2 hp4 lam K hl hk
  have ht : p ≠ ⊤ := (hp4.trans_le le_top).ne
  choose A ha hA using scalar_bound
  choose B hb hB using fun i => load_change i hp2.le ht
  choose D hd hD using fun i => form_change i hl hk.le
  let C := ∑ i, (A i + B i + D i)
  have hn (i : I) : 0 ≤ A i + B i + D i := add_nonneg (add_nonneg (ha _) (hb _)) (hd _)
  refine ⟨C,Finset.sum_nonneg (fun i _ => hn i),fun i =>
    ⟨shift i,shift_zero i,shift_derivative i,?_⟩⟩
  have hle : A i + B i + D i ≤ C :=
    Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with s hs
  refine ⟨fun t => ?_,fun V R hv t => ?_,fun g hg u t => ?_⟩
  · rw [shift_base i (Ioo_subset_Icc_self (neg_small hs))]
    have h := hA i _ (neg_small hs) t
    rw [norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [hb i,hd i]) (norm_nonneg _)) (norm_nonneg _))
  · have hr := (norm_nonneg _).trans (hv 0)
    exact (hB i s hs V R hv t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [ha i,hd i]) hr) (norm_nonneg _)) (norm_nonneg _))
  · exact (hD i s hs g hg u t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [ha i,hb i]) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))

end Boost
end IndexGeometry.GEO12.Neumann.H2

namespace IndexGeometry.GEO12.Neumann

theorem variationalH2 : Specs.IndexGeometry.GEO12.Neumann.variationalH2 :=
  H2.of_transport H2.Boost.transport

end IndexGeometry.GEO12.Neumann
