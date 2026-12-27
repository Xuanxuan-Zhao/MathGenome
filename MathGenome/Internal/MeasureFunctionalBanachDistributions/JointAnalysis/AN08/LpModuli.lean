import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.LpModuli
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C02_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.Clarkson
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.UniformSmoothDuality
import MathGenome.Internal.RealAnalysis.D11.Ch20.LpDualArbitraryMeasure

namespace JointAnalysis.AN08.Moduli
open MeasureTheory ExpandedFA.P1
universe u
variable (𝕜 : Type) [RCLike 𝕜] {X : Type u} [MeasurableSpace X]
  (μ : Measure X) (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]

include hp in
private theorem clarkson_ball (f g : Lp 𝕜 (ENNReal.ofReal p) μ)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    let r := max p (p / (p - 1))
    ‖f + g‖ ^ r + ‖f - g‖ ^ r ≤ (2 : ℝ) ^ r := by
  dsimp only
  have hp0 : 0 < p := by linarith
  have hsum : ‖f‖ ^ p + ‖g‖ ^ p ≤ 2 := by
    linarith [Real.rpow_le_one (norm_nonneg _) hf hp0.le,
      Real.rpow_le_one (norm_nonneg _) hg hp0.le]
  rcases le_total 2 p with h | h
  · have hmax : p / (p - 1) ≤ p := (div_le_iff₀ (by linarith : 0 < p - 1)).2 (by nlinarith)
    rw [max_eq_left hmax]
    refine (Clarkson.upper_range 𝕜 μ p h f g).trans ?_
    calc
      _ ≤ (2 : ℝ) ^ (p - 1) * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0), div_mul_cancel₀ _ (by norm_num)]
  · let q := p / (p - 1)
    have hmax : p ≤ q := (le_div_iff₀ (by linarith : 0 < p - 1)).2 (by nlinarith)
    rw [max_eq_right hmax]
    refine (Clarkson.lower_range 𝕜 μ p hp h f g).trans ?_
    have he : 1 + q / p = q := by
      dsimp [q]
      have : 0 < p - 1 := by linarith
      field_simp
      ring
    calc
      _ ≤ 2 * (2 : ℝ) ^ (q / p) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hsum (div_nonneg (hp0.le.trans hmax) hp0.le)) (by norm_num)
      _ = (2 : ℝ) ^ q := by
        simpa only [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] using
          congrArg (fun a : ℝ => (2 : ℝ) ^ a) he

include hp in
private theorem lp_midpoint (ε : ℝ) (hε : 0 ≤ ε) (h₂ : ε ≤ 2)
    (f g : Lp 𝕜 (ENNReal.ofReal p) μ) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hd : ε ≤ ‖f - g‖) :
    let r := max p (p / (p - 1))
    ‖(2 : 𝕜)⁻¹ • (f + g)‖ ≤ (1 - (ε / 2) ^ r) ^ (1 / r) := by
  intro r
  have hr : 0 < r := lt_of_lt_of_le (by linarith : 0 < p) (le_max_left _ _)
  have hbase := Real.rpow_le_one (by positivity : 0 ≤ ε / 2) (by linarith) hr.le
  rw [C14UniformConvexity.norm_midpoint_eq_half, one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) (sub_nonneg.mpr hbase) hr,
    le_sub_iff_add_le, Real.div_rpow (norm_nonneg _) (by norm_num),
    Real.div_rpow hε (by norm_num), ← add_div, div_le_iff₀ (by positivity), one_mul]
  exact (add_le_add le_rfl (Real.rpow_le_rpow hε hd hr.le)).trans
    (clarkson_ball 𝕜 μ p hp f g hf hg)

include hp in
private theorem lp_convex : UniformlyConvex 𝕜 (Lp 𝕜 (ENNReal.ofReal p) μ) := by
  intro ε hε h₂
  let r := max p (p / (p - 1))
  have hr : 0 < r := lt_of_lt_of_le (by linarith : 0 < p) (le_max_left _ _)
  have hbase := Real.rpow_le_one (by positivity : 0 ≤ ε / 2) (by linarith) hr.le
  refine ⟨1 - (1 - (ε / 2) ^ r) ^ (1 / r), sub_pos.mpr
    (Real.rpow_lt_one (sub_nonneg.mpr hbase) (sub_lt_self _ (by positivity)) (by positivity)), ?_⟩
  rw [sub_sub_cancel]
  exact lp_midpoint 𝕜 μ p hp ε hε.le h₂

private theorem convex_image {E F : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)
    (hi : Isometry T) (hs : Function.Surjective T) (hc : UniformlyConvex 𝕜 E) :
    UniformlyConvex 𝕜 F := by
  have hn (x : E) : ‖T x‖ = ‖x‖ := by simpa using hi.dist_eq x 0
  intro ε he he₂
  obtain ⟨d, hd, h⟩ := hc ε he he₂
  refine ⟨d, hd, ?_⟩
  intro x y
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  rw [← map_sub, ← map_add, ← map_smul, hn, hn, hn, hn]
  exact h a b

include hp in
private theorem lp_smooth : UniformlySmooth 𝕜 (Lp 𝕜 (ENNReal.ofReal p) μ) := by
  let q := Real.conjExponent p
  have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  have hq : 1 < q := hpq.symm.lt
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  have hp' : 1 < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < p)).2 hp
  obtain ⟨hi, _, hs⟩ := D11.Ch20.LpDualArbitraryMeasure.lp_dual_arbitrary_measure
    (𝕜 := 𝕜) μ (ENNReal.ofReal p) (ENNReal.ofReal q) hp' ENNReal.ofReal_ne_top
  apply (UniformSmoothDuality.uniformlySmooth_iff_dual_uniformlyConvex 𝕜 _).mpr
  exact convex_image 𝕜 _ hi hs (lp_convex 𝕜 μ q hq)

theorem lp_moduli : Spec.lp_moduli.{u} := by
  intro K _ Y _ ν a ha
  let : Fact (1 ≤ ENNReal.ofReal a) := ⟨by simpa using ENNReal.ofReal_le_ofReal ha.le⟩
  refine ⟨lp_convex K ν a ha, lp_smooth K ν a ha, ?_⟩
  intro hne ε hε h₂ r
  change 1 - (1 - (ε / 2) ^ r) ^ (1 / r) ≤ delta K (Lp K (ENNReal.ofReal a) ν) ε
  rw [convexity_ball K _ ε hε h₂]
  refine le_csInf (RotundDefinitions.convexityDeficits_nonempty K _ h₂) ?_
  rintro d ⟨f, g, hf, hg, hd, rfl⟩
  exact sub_le_sub_left (lp_midpoint K ν a ha ε hε h₂ f g hf hg hd) _

end JointAnalysis.AN08.Moduli
