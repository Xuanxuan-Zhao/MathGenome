import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0305Density
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0305Trace

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter
namespace IndexGeometry.GEO12.Heat.C03_05
open Geometry Sobolev Radial Radial.C0303

variable {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
  {r : ℝ} (P : Normal A.g r)

private lemma zeroRadius (y : M) : radius A.g y 0 = 0 := by
  change Real.sqrt (A.g.g y (0 : Tangent M y) 0) = 0
  simp

private lemma inverseCenter (y : M) : (P.e y).symm y = 0 := by
  simpa only [center_eq P] using (P.e y).left_inv (zero_mem P y)

lemma centerTube (y : M) : tube A P y y := by
  simpa only [center_eq P] using normal_tube P ((zeroRadius A y).trans_lt P.pos)

lemma radialCenter (y : M) (s : Field E) : radialOp A P y s y = 0 := by
  have h := centerTube A P y
  have hv : radialVector A P h = 0 := by
    have hz := radialVector_exp P ((zeroRadius A y).trans_lt P.pos)
    have aux (x : M) (hx : tube A P x y) (e : x = y) (z : radialVector A P hx = 0) :
        radialVector A P h = 0 := by
      subst x
      exact z
    exact aux _ _ (center_eq P y) (hz.trans (map_zero _))
  simp [radialOp,h,radialFormula,hv,inverseCenter,covD]
  exact zero_add _

variable (μ : Volume A.g) {χ : ℝ → ℝ}

private lemma centerRadius (y : M) : radius A.g y ((P.e y).symm y) = 0 := by
  rw [inverseCenter,zeroRadius]

-- At the center both the radial operator and the cutoff errors vanish.
include μ in
private lemma centerTerm (hχ : cutoff r χ) {c : Coeff E} (hc : smoothCoeff A P c)
    (y : M) (w : E.fiber y) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    let s : Field E := fun z => c z y w
    let b : Field E := fun z => spatialFactor A P χ t y j z • s z
    E.SectionOn {z | tube A P z y} b ∧
      (weightSlope M.dim j 1 0 t : ℂ) • s y + L A b y =
        (((4 * Real.pi * t) ^ (-(M.dim : ℝ) / 2) : ℝ) : ℂ) •
          ((t : ℂ)^j • ((t : ℂ)⁻¹ • ((j : ℂ) • s y) + L A s y)) := by
  intro s b
  have hy := centerTube A P y
  obtain ⟨a,_,ha,_,h⟩ := cutoffBounds A μ P hχ hc
  obtain ⟨_,hs,hb⟩ := h y w
  have ⟨hL,hR⟩ := (hb y hy).2.2.2 ((centerRadius A P y).trans_lt ha)
  have hz : cutoffError A P χ y s y j t = 0 := by
    unfold cutoffError
    exact (congrArg₂ (· + ·) (congrArg (fun v => ((t^(j+1) : ℝ) : ℂ) • v) hL)
      (congrArg (fun v => ((t^j : ℝ) : ℂ) • v) hR)).trans (by simp)
  obtain ⟨hreg,heq⟩ := single_term A P χ μ y s hs y hy j ht
  refine ⟨hreg,?_⟩
  have hone : χ 0 = 1 := hχ.2.1.self_of_nhds
  simpa only [hz,smul_zero,add_zero,radialCenter,zero_add,bare,Bounds.cut,
    centerRadius,hone,Complex.ofReal_one,one_smul,Radial.weight,one_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
    neg_zero,zero_div,Real.exp_zero,mul_one,pow_zero] using heq

-- Compute the order-one residual for an arbitrary smooth pair of coefficients.
include μ in
private lemma residualAtCenter (hχ : cutoff r χ) {u : ℕ → Coeff E}
    (h₀ : smoothCoeff A P (u 0)) (h₁ : smoothCoeff A P (u 1))
    (y : M) (w : E.fiber y) {t : ℝ} (ht : 0 < t) :
    timeDerivative A P χ 1 u t y y w + L A (fun z => kernel A P χ 1 u t z y w) y =
      (((4 * Real.pi * t) ^ (-(M.dim : ℝ) / 2) : ℝ) : ℂ) •
        ((u 1 y y w + L A (fun z => u 0 z y w) y) + (t : ℂ) • L A (fun z => u 1 z y w) y) := by
  have hy := centerTube A P y
  have hone : χ 0 = 1 := hχ.2.1.self_of_nhds
  have h0 := centerTerm A P μ hχ h₀ y w 0 ht
  have h1 := centerTerm A P μ hχ h₁ y w 1 ht
  have hk : (fun z => kernel A P χ 1 u t z y w) = fun z =>
      spatialFactor A P χ t y 0 z • u 0 z y w + spatialFactor A P χ t y 1 z • u 1 z y w := by
    funext z
    rw [kernel_apply_sum,Finset.sum_range_succ,Finset.sum_range_one]
  rw [hk,L_add A (Bounds.tube_open A P y) h0.1 h1.1 hy]
  simp only [timeDerivative,ite_eq_left hy,centerRadius,hone,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,LinearMap.add_apply,LinearMap.smul_apply]
  rw [add_add_add_comm,h0.2,h1.2]
  simp only [pow_zero,pow_one,Nat.cast_zero,Nat.cast_one,zero_smul,smul_zero,zero_add,
    one_smul,smul_add,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
  abel

-- Divide the order-one residual estimate by the diagonal Gaussian.
-- The remaining expression is affine in t, so its constant term is zero.
private lemma vanishingConstant {y : M} (e f : E.fiber y) (B : ℝ)
    (h : ∀ t ∈ Ioc (0:ℝ) 1,
      size A y ((((4 * Real.pi * t) ^ (-(M.dim : ℝ) / 2) : ℝ) : ℂ) • (e + (t : ℂ) • f))
        ≤ B * t ^ (1 - (M.dim : ℝ) / 2)) :
    e = 0 := by
  let a := (4 * Real.pi) ^ (-(M.dim : ℝ) / 2)
  have ha : 0 < a := by unfold a; positivity
  have htend : Tendsto (fun t : ℝ => (B / a + size A y (-f)) * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (B / a + size A y (-f)) * t) := by fun_prop
    simpa only [mul_zero] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  by_contra he
  have hpos : 0 < size A y e := Real.sqrt_pos.mpr (A.h.positive y e he)
  apply hpos.not_ge
  apply ge_of_tendsto htend
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  have hp := ht.1
  have hb : size A y (e + (t : ℂ) • f) ≤ B / a * t := by
    have hh := h t ht
    rw [Bounds.size_scale A _ _ (by positivity),Real.mul_rpow (by positivity) hp.le] at hh
    have pow : t ^ (1 - (M.dim : ℝ) / 2) = t ^ (-(M.dim : ℝ) / 2) * t := by
      rw [sub_eq_add_neg,add_comm,← neg_div,Real.rpow_add_one hp.ne']
    apply le_of_mul_le_mul_left _ (show 0 < a * t ^ (-(M.dim : ℝ) / 2) by positivity)
    refine hh.trans_eq ?_
    rw [pow]
    field_simp
  calc
    size A y e = size A y ((e + (t : ℂ) • f) + (t : ℂ) • (-f)) := by
      rw [smul_neg,add_neg_cancel_right]
    _ ≤ _ := (size_add_le A y _ _).trans (by
      rw [Bounds.size_scale A _ _ hp.le,add_mul,mul_comm (size A y (-f))]
      exact add_le_add hb le_rfl)

include μ in
/-- Recover the first transport equation at the center from the order-one residual.
This applies to any sequence witnessing the expansion in C03.04. -/
theorem firstTransport (hχ : cutoff r χ) {u : ℕ → Coeff E}
    (h₀ : smoothCoeff A P (u 0)) (h₁ : smoothCoeff A P (u 1))
    (hr : residual A 1 (kernel A P χ 1 u)) (y : M) (w : E.fiber y) :
    u 1 y y w = -L A (fun z => u 0 z y w) y := by
  obtain ⟨C,_,h⟩ := hr
  apply eq_neg_of_add_eq_zero_left
  apply vanishingConstant A _ (L A (fun z => u 1 z y w) y) (C * size A y w)
  intro t ht
  obtain ⟨d,hd,hb⟩ := h t ht y y w
  have he : d = timeDerivative A P χ 1 u t y y w :=
    (E.coord y y).injective (funext fun i =>
      (hd i).unique (kernel_deriv A P χ 1 u ht.1 y y w i))
  rw [he,residualAtCenter A P μ hχ h₀ h₁ y w ht.1,Nat.cast_one,mul_right_comm C] at hb
  exact hb

/-- The first two diagonal coefficients as endomorphisms of each fiber. -/
theorem diagonalCoefficients : diagonalCoefficientsType := by
  intro M E A μ r P χ hχ u h₀ h₁ hl hr y
  refine ⟨hl.1 y,LinearMap.ext fun w => ?_⟩
  have htrace := traceOfJet A μ P (densityJet A μ P) (u 0) hl h₀ y w
  rw [firstTransport A P μ hχ h₀ h₁ hr y w,L,htrace,hl.1 y]
  simp [sub_eq_add_neg,add_comm]

/-- GEO-12 C03.05, for the same coefficients and all orders of C03.04. -/
theorem firstTwo : firstTwoType := by
  intro M E A μ r P χ hχ
  obtain ⟨u,hu,hl,hexp⟩ := C03_04.shortTime A μ P χ hχ
  exact ⟨u,hu,hl,diagonalCoefficients A μ P hχ (hu 0) (hu 1) hl (hexp 1).2.2.1,hexp⟩

end IndexGeometry.GEO12.Heat.C03_05
