import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesselSquareEstimates
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.Resolution
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.SmoothPieces
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesselSquareNorm
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.FunctionSpaces.ScalarLpDuality
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Bessel potentials and the inhomogeneous Triebel–Lizorkin norm -/

open MeasureTheory Filter
open scoped ENNReal NNReal FourierTransform Topology BigOperators

namespace AN06.FunctionSpaces

open Specs.AN06.Multipliers.Mihlin (Exponent StrongOperator)
open Specs.AN06.FunctionSpaces (IsBesselSquareRealization)
open AN06.Fourier
open FourierTransform

noncomputable section

variable {d : ℕ}

private abbrev SpatialLp (d : ℕ) (p : ℝ≥0∞) :=
  Lp ℂ p (volume : Measure (Euclidean d))

private def weightedPiece (χ : DyadicCutoff d) (s : ℝ) (f : Tempered.Distribution d)
    (j : ℕ) (x : Euclidean d) : ℂ :=
  ((2 : ℝ) ^ ((j : ℝ) * s) : ℝ) * dyadicPieceFun χ j f x

private theorem weightedPiece_continuous (χ : DyadicCutoff d) (s : ℝ)
    (f : Tempered.Distribution d) (j : ℕ) : Continuous (weightedPiece χ s f j) :=
  continuous_const.mul (continuous_dyadicPieceFun χ j f)

private theorem besselSquare_weightedPiece (χ : DyadicCutoff d) (s : ℝ)
    (f : Tempered.Distribution d) :
    besselSquare (weightedPiece χ s f) = triebelLizorkinSquare χ s f := by
  funext x
  change (∑' j, ‖weightedPiece χ s f j x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) =
    (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (j : ℝ) * s)) *
      ‖dyadicPieceFun χ j f x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ)
  congr 1
  apply tsum_congr
  intro j
  have ha : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) := by positivity
  rw [weightedPiece, enorm_mul, ← ofReal_norm (((2 : ℝ) ^ ((j : ℝ) * s) : ℝ) : ℂ),
    Complex.norm_real, Real.norm_of_nonneg ha, mul_pow,
    ← ENNReal.ofReal_pow ha, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  congr 3
  push_cast
  ring

private theorem ae_eq_of_regularLp_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : SpatialLp d p) {a : Euclidean d → ℂ} (ha : Continuous a)
    (h : ∀ h : Schwartz d, (∫ x, h x * g x) = ∫ x, h x * a x) :
    (g : Euclidean d → ℂ) =ᵐ[volume] a := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp g).locallyIntegrable Fact.out) ha.locallyIntegrable
  intro k hk hkc
  let ψ : Schwartz d := (hkc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hk)
  exact h ψ

private theorem multiplier_weightedPiece (χ : DyadicCutoff d) (s : ℝ) (j : ℕ)
    (f : Tempered.Distribution d) :
    Tempered.multiplier (besselDyadicSymbol χ s j) (besselPotential s f) =
      (((2 : ℝ) ^ ((j : ℝ) * s) : ℝ) : ℂ) • dyadicPiece χ j f := by
  let m : Euclidean d → ℂ := fun ξ => (dyadicSymbol χ j ξ : ℂ)
  let a : ℂ := ((2 : ℝ) ^ ((j : ℝ) * s) : ℝ)
  have hm : m.HasTemperateGrowth := dyadicSymbol_temperate χ j
  have hms : (besselDyadicSymbol χ s j).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (E := Euclidean d) a |>.mul hm).mul
      (besselSymbol_hasTemperateGrowth d (-s))
  have hprod : besselSymbol s * besselDyadicSymbol χ s j = a • m := by
    funext ξ
    have hb := congrFun (besselSymbol_mul d s (-s)) ξ
    rw [add_neg_cancel, besselSymbol_zero] at hb
    change besselSymbol s ξ * besselSymbol (-s) ξ = 1 at hb
    change besselSymbol s ξ * (a * m ξ * besselSymbol (-s) ξ) = a * m ξ
    calc
      _ = (a * m ξ) * (besselSymbol s ξ * besselSymbol (-s) ξ) := by ring
      _ = _ := by rw [hb, mul_one]
  change TemperedDistribution.fourierMultiplierCLM ℂ (besselDyadicSymbol χ s j)
      (TemperedDistribution.fourierMultiplierCLM ℂ (besselSymbol s) f) = _
  rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (besselSymbol_hasTemperateGrowth d s) hms, hprod,
    TemperedDistribution.fourierMultiplierCLM_smul hm]
  rfl

private theorem norm_le_of_representative (χ : DyadicCutoff d) (s : ℝ) (p : Exponent)
    (M : ℕ → StrongOperator d p) (D : ℝ≥0)
    (hM : ∀ j, IsBesselSquareRealization p (besselDyadicSymbol χ s j) (M j))
    (hbound : ∀ g : SpatialLp d p.val,
      eLpNorm (besselSquare fun j x => M j g x) p.val volume ≤ (D : ℝ≥0∞) * ‖g‖ₑ)
    (f : Tempered.Distribution d) (g : SpatialLp d p.val)
    (hg : Tempered.regularLp g = besselPotential s f) :
    eLpNorm (triebelLizorkinSquare χ s f) p.val volume ≤ (D : ℝ≥0∞) * ‖g‖ₑ := by
  have hpiece (j : ℕ) : (M j g : Euclidean d → ℂ) =ᵐ[volume] weightedPiece χ s f j := by
    apply ae_eq_of_regularLp_eq _ (weightedPiece_continuous χ s f j)
    intro ψ
    rw [← Tempered.regularLp_apply, (hM j).2.1, hg, multiplier_weightedPiece]
    have hr := congrArg (fun u : Tempered.Distribution d => u ψ)
      (regularFunction_dyadicPieceFun χ j f (dyadicPieceFun_temperate χ j f))
    change Tempered.regularFunction (dyadicPieceFun_temperate χ j f) ψ =
      dyadicPiece χ j f ψ at hr
    change (((2 : ℝ) ^ ((j : ℝ) * s) : ℝ) : ℂ) * dyadicPiece χ j f ψ = _
    rw [← hr, Tempered.regularFunction_apply]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by unfold weightedPiece; ring
  have hsq : (besselSquare fun j x => M j g x) =ᵐ[volume] triebelLizorkinSquare χ s f := by
    rw [← besselSquare_weightedPiece χ s f]
    filter_upwards [ae_all_iff.2 hpiece] with x hx
    change (∑' j, ‖M j g x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) =
      (∑' j, ‖weightedPiece χ s f j x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ)
    simp only [hx]
  rw [← eLpNorm_congr_ae hsq]
  exact hbound g

private theorem besselSquare_measurable {u : ℕ → Euclidean d → ℂ}
    (hu : ∀ j, Measurable (u j)) : Measurable (besselSquare u) := by
  apply (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).measurable.comp
  exact Measurable.tsum fun j => (hu j).enorm.pow_const 2

private theorem finiteSquare_le (J : Finset ℕ) (u : ℕ → Euclidean d → ℂ) (x : Euclidean d) :
    ENNReal.ofReal (Real.sqrt (∑ j ∈ J, ‖u j x‖ ^ 2)) ≤ besselSquare u x := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact ENNReal.sum_le_tsum J

private theorem sum_integral_le_square (p q : Exponent) [p.val.HolderConjugate q.val]
    (J : Finset ℕ) (u v : ℕ → Euclidean d → ℂ) (hu : ∀ j, Measurable (u j))
    (hv : ∀ j, Measurable (v j)) :
    ‖∑ j ∈ J, ∫ x, u j x * v j x‖ₑ ≤
      eLpNorm (besselSquare u) p.val volume * eLpNorm (besselSquare v) q.val volume := by
  have hp := (zero_lt_one.trans p.one_lt).ne'
  have hq := (zero_lt_one.trans q.one_lt).ne'
  have hSu := besselSquare_measurable hu
  have hSv := besselSquare_measurable hv
  calc
    _ ≤ ∑ j ∈ J, ∫⁻ x, ‖u j x * v j x‖ₑ :=
      (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => enorm_integral_le_lintegral_enorm _)
    _ = ∫⁻ x, ∑ j ∈ J, ‖u j x * v j x‖ₑ :=
      (lintegral_finsetSum J (fun j _ => ((hu j).mul (hv j)).enorm)).symm
    _ ≤ ∫⁻ x, besselSquare u x * besselSquare v x := by
      apply lintegral_mono
      intro x
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt J (fun j => ‖u j x‖) (fun j => ‖v j x‖)
      have h := ENNReal.ofReal_le_ofReal hcs
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h
      simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ← enorm_mul] at h
      exact h.trans (mul_le_mul' (finiteSquare_le J u x) (finiteSquare_le J v x))
    _ ≤ _ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp p.lt_top.ne hSu.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hq q.lt_top.ne hSv.aestronglyMeasurable]
      simpa only [Pi.mul_apply, enorm_eq_self] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume
          (ENNReal.HolderConjugate.toReal_of_ne_top p.lt_top.ne q.lt_top.ne)
          hSu.aemeasurable hSv.aemeasurable

private theorem reproducingSymbol_temperate (χ : DyadicCutoff d) (s : ℝ) (j : ℕ) :
    (besselReproducingSymbol χ s j).HasTemperateGrowth := by
  obtain ⟨hs, hc, -⟩ := besselReproducingCutoff_properties χ j
  have hk : (fun x => (besselReproducingCutoff χ j x : ℂ)).HasTemperateGrowth :=
    (hc.comp_left Complex.ofReal_zero).hasTemperateGrowth (Complex.ofRealCLM.contDiff.comp hs)
  exact (Function.HasTemperateGrowth.const _ |>.mul hk).mul (besselSymbol_hasTemperateGrowth d s)

private theorem reproducingSymbol_even (χ : DyadicCutoff d) (s : ℝ) (j : ℕ) :
    Function.Even (besselReproducingSymbol χ s j) := by
  intro x
  unfold besselReproducingSymbol Specs.AN06.FunctionSpaces.besselReproducingSymbol
  rw [(besselReproducingCutoff_properties χ j).2.2.1 x]
  simp [Specs.AN06.FunctionSpaces.besselSymbol]

/-- An even symbol has the same multiplier on bilinear tests. -/
private theorem multiplier_apply_test {m : Euclidean d → ℂ}
    (hm : m.HasTemperateGrowth) (heven : Function.Even m)
    (u : Tempered.Distribution d) (h : Schwartz d) :
    Tempered.multiplier m u h = u (SchwartzMap.fourierMultiplierCLM ℂ m h) := by
  let S := SchwartzMap.smulLeftCLM ℂ m
  let k : Schwartz d := S (𝓕⁻ h)
  change u (𝓕 k) = u (𝓕⁻ (S (𝓕 h)))
  congr 1
  have hreflect (x : Euclidean d) : (S (𝓕 h)) (-x) = k x := by
    change SchwartzMap.smulLeftCLM ℂ m (𝓕 h) (-x) =
      SchwartzMap.smulLeftCLM ℂ m (𝓕⁻ h) x
    rw [Tempered.schwartzMultiply_apply hm, Tempered.schwartzMultiply_apply hm, heven]
    rfl
  apply SchwartzMap.ext
  intro x
  change ((𝓕 k : Schwartz d) : Euclidean d → ℂ) x =
    ((𝓕⁻ (S (𝓕 h)) : Schwartz d) : Euclidean d → ℂ) x
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_comp_neg]
  rw [funext hreflect]

private theorem multiplier_reproduces_piece (χ : DyadicCutoff d) (s : ℝ) (j : ℕ)
    (f : Tempered.Distribution d) :
    besselPotential s (dyadicPiece χ j f) =
      Tempered.multiplier (besselReproducingSymbol χ s j)
        ((((2 : ℝ) ^ ((j : ℝ) * s) : ℝ) : ℂ) • dyadicPiece χ j f) := by
  let m : Euclidean d → ℂ := fun ξ => (dyadicSymbol χ j ξ : ℂ)
  let a : ℂ := ((2 : ℝ) ^ ((j : ℝ) * s) : ℝ)
  let b : ℂ := ((2 : ℝ) ^ (-(j : ℝ) * s) : ℝ)
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [neg_mul, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  have hm : m.HasTemperateGrowth := dyadicSymbol_temperate χ j
  have hprod : m * besselSymbol s = a • (m * besselReproducingSymbol χ s j) := by
    funext ξ
    change m ξ * besselSymbol s ξ =
      a * (m ξ * (b * (besselReproducingCutoff χ j ξ : ℂ) * besselSymbol s ξ))
    by_cases hz : dyadicSymbol χ j ξ = 0
    · simp [m, hz]
    have hone : besselReproducingCutoff χ j ξ = 1 :=
      (besselReproducingCutoff_properties χ j).2.2.2.1 ξ (subset_tsupport _ hz)
    rw [hone, Complex.ofReal_one, mul_one]
    calc
      _ = (a * b) * (m ξ * besselSymbol s ξ) := by rw [hab, one_mul]
      _ = _ := by ring
  change TemperedDistribution.fourierMultiplierCLM ℂ (besselSymbol s)
      (TemperedDistribution.fourierMultiplierCLM ℂ m f) =
    TemperedDistribution.fourierMultiplierCLM ℂ (besselReproducingSymbol χ s j)
      (a • TemperedDistribution.fourierMultiplierCLM ℂ m f)
  rw [map_smul, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
    hm (besselSymbol_hasTemperateGrowth d s),
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      hm (reproducingSymbol_temperate χ s j), hprod,
    TemperedDistribution.fourierMultiplierCLM_smul (hm.mul (reproducingSymbol_temperate χ s j))]
  rfl

private theorem pairing_piece (χ : DyadicCutoff d) (s : ℝ) (j : ℕ)
    (f : Tempered.Distribution d) (h : Schwartz d) :
    besselPotential s (dyadicPiece χ j f) h =
      ∫ x, weightedPiece χ s f j x * SchwartzMap.fourierMultiplierCLM ℂ
        (besselReproducingSymbol χ s j) h x := by
  rw [multiplier_reproduces_piece, multiplier_apply_test
    (reproducingSymbol_temperate χ s j) (reproducingSymbol_even χ s j)]
  let ψ := SchwartzMap.fourierMultiplierCLM ℂ (besselReproducingSymbol χ s j) h
  change (((2 : ℝ) ^ ((j : ℝ) * s) : ℝ) : ℂ) * dyadicPiece χ j f ψ = _
  rw [← regularFunction_dyadicPieceFun χ j f (dyadicPieceFun_temperate χ j f),
    Tempered.regularFunction_apply, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by unfold weightedPiece; ring

private theorem bound_on_bessel_tests (χ : DyadicCutoff d) (s : ℝ) (p q : Exponent)
    [p.val.HolderConjugate q.val]
    (N : ℕ → StrongOperator d q) (D : ℝ≥0)
    (hN : ∀ j, IsBesselSquareRealization q (besselReproducingSymbol χ s j) (N j))
    (hbound : ∀ g : SpatialLp d q.val,
      eLpNorm (besselSquare fun j x => N j g x) q.val volume ≤ (D : ℝ≥0∞) * ‖g‖ₑ)
    (f : Tempered.Distribution d) (h : Schwartz d)
    (hf : eLpNorm (triebelLizorkinSquare χ s f) p.val volume < ∞) :
    ‖besselPotential s f h‖ ≤ ((D : ℝ) *
      (eLpNorm (triebelLizorkinSquare χ s f) p.val volume).toReal) * ‖h.toLp q.val volume‖ := by
  let u := weightedPiece χ s f
  let v (j : ℕ) := SchwartzMap.fourierMultiplierCLM ℂ (besselReproducingSymbol χ s j) h
  let B := eLpNorm (triebelLizorkinSquare χ s f) p.val volume
  let g := h.toLp q.val volume
  have hv (j : ℕ) : (N j g : Euclidean d → ℂ) =ᵐ[volume] (v j : Euclidean d → ℂ) := by
    change (N j (h.toLp q.val volume) : Euclidean d → ℂ) =ᵐ[volume] _
    rw [(hN j).2.2 h]
    exact (v j).coeFn_toLp q.val volume
  have hvSquare : (besselSquare fun j x => N j g x) =ᵐ[volume]
      (besselSquare fun j x => v j x) := by
    filter_upwards [ae_all_iff.2 hv] with x hx
    change (∑' j, ‖N j g x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) =
      (∑' j, ‖v j x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ)
    simp only [hx]
  have hvLp : eLpNorm (besselSquare fun j x => v j x) q.val volume ≤ (D : ℝ≥0∞) * ‖g‖ₑ :=
    (eLpNorm_congr_ae hvSquare).ge.trans (hbound g)
  have hfinite (k : ℕ) :
      ‖besselPotential s (∑ j ∈ Finset.range (k + 1), dyadicPiece χ j f) h‖ ≤
        ((D : ℝ) * B.toReal) * ‖g‖ := by
    have hsum : besselPotential s (∑ j ∈ Finset.range (k + 1), dyadicPiece χ j f) h =
        ∑ j ∈ Finset.range (k + 1), ∫ x, u j x * v j x := by
      rw [map_sum]
      simp only [_root_.sum_apply, pairing_piece, u, v]
    have hle := sum_integral_le_square p q (Finset.range (k + 1)) u
      (fun j x => v j x) (fun j => (weightedPiece_continuous χ s f j).measurable)
      (fun j => (v j).continuous.measurable)
    rw [← hsum, show besselSquare u = triebelLizorkinSquare χ s f from
      besselSquare_weightedPiece χ s f] at hle
    have hc : ‖besselPotential s (∑ j ∈ Finset.range (k + 1), dyadicPiece χ j f) h‖ₑ ≤
        B * ((D : ℝ≥0∞) * ‖g‖ₑ) := hle.trans (mul_le_mul' le_rfl hvLp)
    have htop : B * ((D : ℝ≥0∞) * ‖g‖ₑ) ≠ ∞ :=
      ENNReal.mul_ne_top hf.ne (ENNReal.mul_ne_top ENNReal.coe_ne_top (enorm_ne_top (x := g)))
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm, mul_assoc, mul_left_comm]
      using ENNReal.toReal_mono htop hc
  have hlim := Tempered.tendsto_iff.mp
    ((besselPotential (d := d) s).continuous.continuousAt.tendsto.comp
      (sum_dyadicPiece_tendsto χ f)) h
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall hfinite)

private theorem representative_of_test_bound (p q : Exponent) [q.val.HolderConjugate p.val]
    (u : Tempered.Distribution d) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ h : Schwartz d, ‖u h‖ ≤ K * ‖h.toLp q.val volume‖) :
    ∃ g : SpatialLp d p.val, Tempered.regularLp g = u ∧ ‖g‖ ≤ K := by
  let A := (SchwartzMap.toLpCLM ℂ ℂ q.val (volume : Measure (Euclidean d))).toLinearMap
  have hdense : DenseRange A :=
    SchwartzMap.denseRange_toLpCLM (E := Euclidean d) (F := ℂ) q.lt_top.ne
  have hb : ∀ h, ‖u.toLinearMap h‖ ≤ K * ‖A h‖ := hbound
  let L := u.toLinearMap.extendOfNorm A
  have hL : ‖L‖ ≤ K := LinearMap.opNorm_extendOfNorm_le hdense hK hb
  obtain ⟨g, ⟨hg, hgnorm⟩, _⟩ := ExpandedFA.FunctionSpaces.lp_duality_sigmaFinite
    (volume : Measure (Euclidean d)) q.val p.val q.lt_top.ne L
  refine ⟨g, (Tempered.regularLp_eq_iff g u).2 ?_, hgnorm.trans_le hL⟩
  intro ψ
  calc
    (∫ x, ψ x * g x) = ∫ x, A ψ x * g x := by
      apply integral_congr_ae
      exact (ψ.coeFn_toLp q.val volume).symm.mul EventuallyEq.rfl
    _ = L (A ψ) := (hg (A ψ)).2.symm
    _ = u ψ := LinearMap.extendOfNorm_eq hdense ⟨K, hb⟩ ψ

theorem besselSquareNormEquivalence :
    Specs.AN06.FunctionSpaces.besselSquareNormEquivalenceType := by
  intro d hd χ s p
  let : Fact (1 < p.val) := ⟨p.one_lt⟩
  let : Fact (p.val < ∞) := ⟨p.lt_top⟩
  let : p.val.HolderConjugate p.val.conjExponent := ENNReal.HolderConjugate.conjExponent p.one_lt.le
  let q : Exponent := ⟨p.val.conjExponent,
    (ENNReal.HolderConjugate.lt_top_iff_one_lt p.val p.val.conjExponent).mp p.lt_top,
    (ENNReal.HolderConjugate.lt_top_iff_one_lt p.val.conjExponent p.val).mpr p.one_lt⟩
  let : p.val.HolderConjugate q.val := inferInstanceAs (p.val.HolderConjugate p.val.conjExponent)
  let : q.val.HolderConjugate p.val := ENNReal.HolderConjugate.symm
  obtain ⟨C₁, M, _, _, hM, h₁⟩ := besselSquareEstimates hd χ s p
  obtain ⟨C₂, _, N, _, hN, h₂⟩ := besselSquareEstimates hd χ s q
  let C : ℝ≥0 := max 1 (max C₁ C₂)
  have hC : 1 ≤ C := le_max_left _ _
  have hC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : (C : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hC)).ne'
  refine ⟨C, hC, fun f => ?_⟩
  have forward (g : SpatialLp d p.val) (hg : Tempered.regularLp g = besselPotential s f) :
      triebelLizorkinNorm χ s p.val f ≤ (C : ℝ≥0∞) * ‖g‖ₑ :=
    (norm_le_of_representative χ s p M C₁ (fun j => (hM j).1) (fun g => (h₁ g).1) f g hg).trans
      (mul_le_mul' (by exact_mod_cast hC₁) le_rfl)
  have backward (hf : TriebelLizorkin χ s p.val f) :
      ∃ g : SpatialLp d p.val, Tempered.regularLp g = besselPotential s f ∧
        ‖g‖ₑ ≤ (C : ℝ≥0∞) * triebelLizorkinNorm χ s p.val f := by
    let B := eLpNorm (triebelLizorkinSquare χ s f) p.val volume
    have hf' : B < ∞ := hf
    obtain ⟨g, hg, hgN⟩ := representative_of_test_bound p q (besselPotential s f)
      ((C₂ : ℝ) * B.toReal) (mul_nonneg C₂.coe_nonneg ENNReal.toReal_nonneg)
      (fun h => bound_on_bessel_tests χ s p q N C₂ (fun j => (hN j).2) (fun g => (h₂ g).2) f h hf')
    refine ⟨g, hg, ?_⟩
    have hnorm := ENNReal.ofReal_le_ofReal hgN
    rw [ofReal_norm, ENNReal.ofReal_mul C₂.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal hf'.ne] at hnorm
    exact hnorm.trans (mul_le_mul' (by exact_mod_cast hC₂) le_rfl)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g, hg⟩
    exact (forward g hg).trans_lt (ENNReal.mul_ne_top ENNReal.coe_ne_top (enorm_ne_top (x := g))).lt_top
  · intro hf
    obtain ⟨g, hg, _⟩ := backward hf
    exact ⟨g, hg⟩
  · intro g hg
    have hf : TriebelLizorkin χ s p.val f :=
      (forward g hg).trans_lt (ENNReal.mul_ne_top ENNReal.coe_ne_top (enorm_ne_top (x := g))).lt_top
    obtain ⟨g', hg', hg'N⟩ := backward hf
    have heq : g' = g := Tempered.regularLp_injective (hg'.trans hg.symm)
    exact ⟨(ENNReal.inv_mul_le_iff hC0 ENNReal.coe_ne_top).2 (heq ▸ hg'N), forward g hg⟩

theorem zeroOrderSquareNormEquivalence :
    Specs.AN06.FunctionSpaces.zeroOrderSquareNormEquivalenceType := by
  intro d hd χ p
  have h := besselSquareNormEquivalence (d := d) hd χ 0 p
  simpa only [besselPotential_zero, ContinuousLinearMap.id_apply] using h

end

end AN06.FunctionSpaces
