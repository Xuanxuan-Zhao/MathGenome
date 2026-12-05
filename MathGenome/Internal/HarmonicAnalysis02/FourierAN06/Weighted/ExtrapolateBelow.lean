import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Weighted.ExtrapolateBelow
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.JonesFactorization

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace FourierAN06.Weighted

open AN06.Geometry AN06.Weighted Specs.FourierAN06.Weighted

open private exists_positive_memLp a1_of_cone_maximal_le from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.JonesFactorization
open private ae_ne_top_of_memLp from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.MaximalMajorants
open private cube_volume_ne_zero cube_volume_ne_top
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality

variable {d : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin d)

private theorem one_isAp (hd : 0 < d) {p : ℝ} (hp : 1 < p) :
    IsAp p (fun _ : X => 1) := by
  refine ⟨hp.le, ⟨hd, locallyIntegrable_const 1, ae_of_all _ (fun _ => zero_lt_one)⟩, ?_⟩
  have hAvg (Q : Cube d) : weightAverage (fun _ => 1) Q = 1 := by
    simp only [weightAverage, ENNReal.ofReal_one, lintegral_const, one_mul, Measure.restrict_apply_univ]
    exact ENNReal.div_self (cube_volume_ne_zero Q) (cube_volume_ne_top Q)
  have hDual : dualWeight p (fun _ : X => 1) = fun _ => 1 := by
    funext x
    exact Real.one_rpow _
  rw [apCharacteristic, ite_eq_right hp.ne', hDual]
  simp only [hAvg, ENNReal.one_rpow, mul_one]
  exact (iSup_le fun _ => le_rfl).trans_lt ENNReal.one_lt_top

private theorem weightedMoment_density {p : ℝ} {w : X → ℝ} {f : X → ℝ≥0∞}
    (hw : IsWeight w) :
    weightedMoment p w f = ∫⁻ x, f x ^ p * ENNReal.ofReal (w x) := by
  change (∫⁻ x, f x ^ p ∂weightMeasure w) = _
  unfold weightMeasure
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume
    hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply, mul_comm]

private theorem weightedLpNorm_eq_moment {p : ℝ} (hp : 0 < p) {w : X → ℝ}
    {f : X → ℝ≥0∞} (hf : AEMeasurable f (weightMeasure w)) :
    weightedLpNorm p w f = weightedMoment p w f ^ (1 / p) := by
  unfold weightedLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [weightedMoment, enorm_eq_self]
  rfl

private theorem moment_eq_norm_rpow {p : ℝ} (hp : 0 < p) {w : X → ℝ}
    {f : X → ℝ≥0∞} (hf : AEMeasurable f (weightMeasure w)) :
    weightedMoment p w f = weightedLpNorm p w f ^ p := by
  rw [weightedLpNorm_eq_moment hp hf, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one]

private theorem extrapolate_zero {p p₀ : ℝ} (hd : 0 < d) (hp : 1 < p) (hp₀ : 1 < p₀)
    {Φ : ℝ≥0 → ℝ≥0} {family : Set ((X → ℝ≥0∞) × (X → ℝ≥0∞))}
    (hbase : WeightedExtrapolationHypothesis p₀ Φ family)
    {w : X → ℝ} (hw : IsAp p w) {F G : X → ℝ≥0∞} (hpair : (F, G) ∈ family)
    (hzero : G =ᵐ[volume] 0) :
    MemLp F (ENNReal.ofReal p) (weightMeasure w) ∧ weightedLpNorm p w F = 0 := by
  let W : X → ℝ := fun _ => 1
  have hW : IsAp p₀ W := one_isAp hd hp₀
  have hWae := hW.2.1.ae_weightMeasure_eq
  obtain ⟨hF, _, hestimate⟩ := hbase hpair
  have hGzero : weightedMoment p₀ W G = 0 := by
    change (∫⁻ x, G x ^ p₀ ∂weightMeasure W) = 0
    rw [← lintegral_zero (μ := weightMeasure W)]
    exact lintegral_congr_ae ((hWae.symm ▸ hzero).mono fun x hx => by
      change G x = 0 at hx
      change G x ^ p₀ = 0
      rw [hx, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp₀)])
  have hestimate' := hestimate W hW (hGzero.trans_lt ENNReal.zero_lt_top)
  rw [hGzero, mul_zero, le_zero_iff] at hestimate'
  have hFm : AEMeasurable F (weightMeasure W) := hF.mono_ac (withDensity_absolutelyContinuous _ _)
  have hFn : weightedLpNorm p₀ W F = 0 := by
    rw [weightedLpNorm_eq_moment (zero_lt_one.trans hp₀) hFm, hestimate',
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr (zero_lt_one.trans hp₀))]
  have hFz := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp₀)).ne').mp hFn
  rw [hWae, ← hw.2.1.ae_weightMeasure_eq] at hFz
  have hFzero : weightedLpNorm p w F = 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne').mpr hFz
  exact ⟨memLp_iff.mpr (hFzero.trans_lt ENNReal.zero_lt_top), hFzero⟩

/-- A positive input can be added to a nonzero input with at most a doubling of its norm. -/
private theorem positive_input {p : ℝ} (hp : 1 < p) {w : X → ℝ} (hw : IsAp p w)
    {G : X → ℝ≥0∞} (hG : MemLp G (ENNReal.ofReal p) (weightMeasure w))
    (hGzero : ¬ G =ᵐ[volume] 0) :
    ∃ f : X → ℝ≥0∞, MemLp f (ENNReal.ofReal p) (weightMeasure w) ∧
      (∀ x, 0 < f x) ∧ G ≤ f ∧ weightedLpNorm p w f ≤ 2 * weightedLpNorm p w G := by
  let μ := weightMeasure w
  let q := ENNReal.ofReal p
  have hp' := zero_lt_one.trans hp
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨g, hgpos, hg⟩ := exists_positive_memLp hp' hw.2.1
  have hg₀ : eLpNorm g q μ ≠ 0 := by
    intro h
    have hh := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp').ne').mp h
    change g =ᵐ[weightMeasure w] 0 at hh
    rw [hw.2.1.ae_weightMeasure_eq] at hh
    have hfalse : ∀ᵐ x ∂(volume : Measure X), False :=
      hh.mono fun x hx => (hgpos x).ne' hx
    obtain ⟨_, h⟩ := hfalse.exists
    exact h
  have hG₀ : eLpNorm G q μ ≠ 0 := by
    intro h
    apply hGzero
    rw [← hw.2.1.ae_weightMeasure_eq]
    exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp').ne').mp h
  let c := eLpNorm G q μ / eLpNorm g q μ
  have hc : 0 < c := ENNReal.div_pos hG₀ hg.eLpNorm_lt_top.ne
  let k : X → ℝ≥0∞ := fun x => c * g x
  have hkn : eLpNorm k q μ = eLpNorm G q μ := by
    rw [show k = (fun x => c * g x) from rfl,
      eLpNorm_const_mul_ennreal hg.aestronglyMeasurable]
    exact ENNReal.div_mul_cancel hg₀ hg.eLpNorm_lt_top.ne
  have hk : MemLp k q μ := memLp_iff.mpr
    (hkn.trans_lt hG.eLpNorm_lt_top)
  refine ⟨G + k, hG.add hk, fun x => ?_, fun x => le_self_add, ?_⟩
  · exact (ENNReal.mul_pos hc.ne' (hgpos x).ne').trans_le le_add_self
  · change eLpNorm (G + k) q μ ≤ 2 * eLpNorm G q μ
    simpa only [hkn, two_mul] using
      eLpNorm_add_le (f := G) (g := k) (μ := μ) hq

private theorem positive_majorant {p : ℝ} (hp : 1 < p) {w : X → ℝ} (hw : IsAp p w)
    {C : ℝ≥0} (hC : 0 < C) (hmax : IsCubeMaximalBound p w C)
    {G : X → ℝ≥0∞} (hG : MemLp G (ENNReal.ofReal p) (weightMeasure w))
    (hGzero : ¬ G =ᵐ[volume] 0) :
    ∃ H : X → ℝ, IsAp 1 H ∧ a1Characteristic H ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) ∧
      (∀ᵐ x ∂volume, G x ≤ ENNReal.ofReal (H x)) ∧
      weightedLpNorm p w (fun x => ENNReal.ofReal (H x)) ≤ 4 * weightedLpNorm p w G := by
  obtain ⟨f, hf, hpos, hdom, hnorm⟩ := positive_input hp hw hG hGzero
  have hop : IsMajorantOperator (weightMeasure w) p C nonnegativeCubeMaximal :=
    cubeMaximalMajorantOperator hp hw hmax
  obtain ⟨hH, hdomH, hnormH, hMH⟩ := monotoneMajorant hp hC hop hf
  let H := fun x => ⨆ n, majorantIterate C nonnegativeCubeMaximal f n x
  have hae := hw.2.1.ae_weightMeasure_eq
  have hposH : ∀ᵐ x ∂volume, 0 < H x :=
    ae_of_all _ fun x => (hpos x).trans_le (hdomH x)
  have hM : ∀ᵐ x ∂volume, nonnegativeCubeMaximal H x ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) * H x := by
    rw [← hae]
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
    change ∀ᵐ x ∂weightMeasure w, nonnegativeCubeMaximal H x ≤ (2 * (C : ℝ≥0∞)) * H x at hMH
    exact hMH
  obtain ⟨hAp, hchar⟩ := a1_of_cone_maximal_le hw hH hposH hM
  have hre : (fun x => ENNReal.ofReal (H x).toReal) =ᵐ[weightMeasure w] H :=
    (ae_ne_top_of_memLp (zero_lt_one.trans hp) hH).mono fun _ hx => ENNReal.ofReal_toReal hx
  refine ⟨fun x => (H x).toReal, hAp, hchar, ?_, ?_⟩
  · rw [← hae]
    exact hre.mono fun x hx => ((hdom x).trans (hdomH x)).trans_eq hx.symm
  · unfold weightedLpNorm
    rw [eLpNorm_congr_ae hre]
    change weightedLpNorm p w H ≤ 4 * weightedLpNorm p w G
    change weightedLpNorm p w H ≤ 2 * weightedLpNorm p w f at hnormH
    refine hnormH.trans ?_
    simpa only [← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
      using mul_le_mul_right hnorm (2 : ℝ≥0∞)

/-- Multiplying by the majorant to the negative exponent preserves the appropriate
Muckenhoupt class, with controlled characteristic. -/
private theorem extrapolation_weight {p p₀ : ℝ} (hp : 1 < p) (hpp₀ : p < p₀)
    {w H u v : X → ℝ} {L : ℝ≥0} (hfac : w =ᵐ[volume] fun x => u x * v x ^ (1 - p))
    (hu : IsAp 1 u) (hv : IsAp 1 v) (hH : IsAp 1 H)
    (huL : a1Characteristic u ≤ (L : ℝ≥0∞)) (hvL : a1Characteristic v ≤ (L : ℝ≥0∞))
    (hHL : a1Characteristic H ≤ (L : ℝ≥0∞)) :
    ∃ W : X → ℝ, IsAp p₀ W ∧
      apCharacteristic p₀ W ≤ ((L * L ^ (p₀ - 1) : ℝ≥0) : ℝ≥0∞) ∧
      W =ᵐ[volume] fun x => w x * H x ^ (p - p₀) := by
  have hp₀ := hp.trans hpp₀
  have hp₀' := sub_pos.mpr hp₀
  let θ := (p₀ - p) / (p₀ - 1)
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hpp₀.le) hp₀'.le
  have hθ' : θ ≤ 1 := (div_le_one hp₀').mpr (by linarith)
  let V := fun x => v x ^ (1 - θ) * H x ^ θ
  obtain ⟨hV, hVbound⟩ := a1GeometricMean hθ hθ' hv hH
  have hV_L : a1Characteristic V ≤ (L : ℝ≥0∞) := by
    calc
      a1Characteristic V ≤ a1Characteristic v ^ (1 - θ) * a1Characteristic H ^ θ :=
        hVbound
      _ ≤ (L : ℝ≥0∞) ^ (1 - θ) * (L : ℝ≥0∞) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow hvL (sub_nonneg.mpr hθ'))
          (ENNReal.rpow_le_rpow hHL hθ)
      _ = L := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hθ') hθ,
          sub_add_cancel, ENNReal.rpow_one]
  let W := fun x => u x * V x ^ (1 - p₀)
  obtain ⟨hW, hWbound⟩ := a1FactorProduct hp₀ hu hV
  refine ⟨W, hW, ?_, ?_⟩
  · rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg L hp₀'.le]
    exact hWbound.trans (mul_le_mul' huL (ENNReal.rpow_le_rpow hV_L hp₀'.le))
  · have hv_exp : (1 - θ) * (1 - p₀) = 1 - p := by
      dsimp [θ]
      field_simp
      ring
    have hH_exp : θ * (1 - p₀) = p - p₀ := by
      dsimp [θ]
      field_simp
      ring
    filter_upwards [hfac, hv.2.1.2.2, hH.2.1.2.2] with x heq hvx hHx
    change u x * (v x ^ (1 - θ) * H x ^ θ) ^ (1 - p₀) = _
    rw [Real.mul_rpow (Real.rpow_nonneg hvx.le _) (Real.rpow_nonneg hHx.le _),
      ← Real.rpow_mul hvx.le, ← Real.rpow_mul hHx.le, hv_exp, hH_exp, heq, mul_assoc]

private theorem extrapolation_density {p p₀ : ℝ} {w H W : X → ℝ}
    (hw : IsWeight w) (hH : IsWeight H)
    (heq : W =ᵐ[volume] fun x => w x * H x ^ (p - p₀)) :
    ∀ᵐ x ∂volume, ENNReal.ofReal (W x) =
      ENNReal.ofReal (w x) * ENNReal.ofReal (H x) ^ (p - p₀) := by
  filter_upwards [heq, hw.2.2, hH.2.2] with x hx hwx hHx
  rw [hx, ENNReal.ofReal_mul hwx.le, ENNReal.ofReal_rpow_of_pos hHx]

private theorem majorized_moment_le {p p₀ : ℝ} (hp : 0 < p) (hpp₀ : p < p₀)
    {w H W : X → ℝ} (hw : IsWeight w) (hH : IsWeight H) (hW : IsWeight W)
    {G : X → ℝ≥0∞} (hdom : ∀ᵐ x ∂volume, G x ≤ ENNReal.ofReal (H x))
    (heq : W =ᵐ[volume] fun x => w x * H x ^ (p - p₀)) :
    weightedMoment p₀ W G ≤ weightedMoment p w G := by
  rw [weightedMoment_density hW, weightedMoment_density hw]
  apply lintegral_mono_ae
  filter_upwards [extrapolation_density hw hH heq, hdom, hH.2.2] with x hx hGH hHpos
  let h := ENNReal.ofReal (H x)
  let ρ := ENNReal.ofReal (w x)
  have hδ : 0 ≤ p₀ - p := sub_nonneg.mpr hpp₀.le
  have hcancel : h ^ (p₀ - p) * h ^ (p - p₀) = 1 := by
    rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hHpos).ne' ENNReal.ofReal_ne_top,
      show p₀ - p + (p - p₀) = 0 by ring, ENNReal.rpow_zero]
  change G x ^ p₀ * ENNReal.ofReal (W x) ≤ G x ^ p * ρ
  change ENNReal.ofReal (W x) = ρ * h ^ (p - p₀) at hx
  rw [hx]
  calc
    G x ^ p₀ * (ρ * h ^ (p - p₀)) =
        (G x ^ p * ρ) * (G x ^ (p₀ - p) * h ^ (p - p₀)) := by
      have hgpow : G x ^ p₀ = G x ^ p * G x ^ (p₀ - p) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hp.le hδ, show p + (p₀ - p) = p₀ by ring]
      rw [hgpow]
      ac_rfl
    _ ≤ (G x ^ p * ρ) * (h ^ (p₀ - p) * h ^ (p - p₀)) :=
      mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hGH hδ) le_rfl)
    _ = G x ^ p * ρ := by rw [hcancel, mul_one]

private theorem below_moment_holder {p p₀ : ℝ} (hp : 0 < p) (hpp₀ : p < p₀)
    {w H W : X → ℝ} (hw : IsWeight w) (hH : IsWeight H) (hW : IsWeight W)
    {F : X → ℝ≥0∞} (hF : AEMeasurable F volume)
    (heq : W =ᵐ[volume] fun x => w x * H x ^ (p - p₀)) :
    weightedMoment p w F ≤ weightedMoment p₀ W F ^ (p / p₀) *
      weightedMoment p w (fun x => ENNReal.ofReal (H x)) ^ (1 - p / p₀) := by
  let a := p / p₀
  let b := 1 - a
  have hp₀ : 0 < p₀ := hp.trans hpp₀
  have ha : 0 ≤ a := div_nonneg hp.le hp₀.le
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one hp₀).mpr hpp₀.le)
  have hab : a + b = 1 := by dsimp [b]; ring
  have hexp : p₀ * a = p := by dsimp [a]; field_simp
  have hcancel : (p - p₀) * a + p * b = 0 := by dsimp [a, b]; field_simp; ring
  let A := fun x => F x ^ p₀ * ENNReal.ofReal (W x)
  let D := fun x => ENNReal.ofReal (H x) ^ p * ENNReal.ofReal (w x)
  have hA : AEMeasurable A volume :=
    (hF.pow_const _).mul hW.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hD : AEMeasurable D volume :=
    (hH.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.pow_const _).mul
      hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [weightedMoment_density hw, weightedMoment_density hW, weightedMoment_density hw]
  change (∫⁻ x, F x ^ p * ENNReal.ofReal (w x)) ≤ (∫⁻ x, A x) ^ a * (∫⁻ x, D x) ^ b
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (ENNReal.lintegral_mul_norm_pow_le hA hD ha hb hab)
  filter_upwards [extrapolation_density hw hH heq, hw.2.2, hH.2.2] with x hx hwpos hHpos
  let ρ := ENNReal.ofReal (w x)
  let h := ENNReal.ofReal (H x)
  change F x ^ p * ρ = (F x ^ p₀ * ENNReal.ofReal (W x)) ^ a * (h ^ p * ρ) ^ b
  change ENNReal.ofReal (W x) = ρ * h ^ (p - p₀) at hx
  rw [hx, ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ ha,
    ENNReal.mul_rpow_of_nonneg _ _ hb]
  calc
    _ = (F x ^ (p₀ * a) * (ρ ^ a * ρ ^ b)) *
          (h ^ ((p - p₀) * a) * h ^ (p * b)) := by
      rw [hexp, ← ENNReal.rpow_add a b (ENNReal.ofReal_pos.mpr hwpos).ne' ENNReal.ofReal_ne_top,
        hab, ENNReal.rpow_one,
        ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hHpos).ne' ENNReal.ofReal_ne_top,
        hcancel, ENNReal.rpow_zero, mul_one]
    _ = _ := by simp only [ENNReal.rpow_mul]; ac_rfl

/-- Rubio de Francia extrapolation at exponents strictly below the starting exponent. -/
theorem extrapolateBelow : ExtrapolationBelow := by
  intro d hd p p₀ hp hpp₀ Φ hΦ B hB
  have hp₀ := hp.trans hpp₀
  have hp' := zero_lt_one.trans hp
  let a := p / p₀
  let b := 1 - a
  have ha : 0 ≤ a := div_nonneg hp'.le (zero_lt_one.trans hp₀).le
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hp₀)).mpr hpp₀.le)
  have hab : a + b = 1 := by dsimp [b]; ring
  obtain ⟨Cmax, hCmax, hmax⟩ := cubeMaximal_quantitative_bound (d := d) hd hp B hB
  obtain ⟨K, _, hJones⟩ := jonesFactorizationUniform (d := d) hd hp B hB
  let L := max K (2 * Cmax)
  let D : ℝ≥0 := L * L ^ (p₀ - 1)
  let A : ℝ≥0 := Φ D ^ a * ((4 : ℝ≥0) ^ p) ^ b
  let E := max 1 A
  let C := E ^ (1 / p)
  have hC : 1 ≤ C := NNReal.one_le_rpow (le_max_left _ _) (one_div_nonneg.mpr hp'.le)
  refine ⟨C, hC, ?_⟩
  intro family hbase w hw hwB F G hpair hG
  change IsAp p w at hw
  change MemLp G (ENNReal.ofReal p) (weightMeasure w) at hG
  change MemLp F (ENNReal.ofReal p) (weightMeasure w) ∧
    weightedLpNorm p w F ≤ (C : ℝ≥0∞) * weightedLpNorm p w G
  by_cases hzero : G =ᵐ[volume] 0
  · obtain ⟨hFmem, hFnorm⟩ := extrapolate_zero hd hp hp₀ hbase hw hpair hzero
    exact ⟨hFmem, hFnorm.trans_le zero_le⟩
  obtain ⟨hF, _, hestimate⟩ := hbase hpair
  obtain ⟨u, v, hu, hv, huK, hvK, hwfact⟩ := hJones w hw hwB
  obtain ⟨H, hH, hHchar, hdom, hHnorm⟩ :=
    positive_majorant hp hw (zero_lt_one.trans_le hCmax) (hmax w hw hwB) hG hzero
  have hKL : (K : ℝ≥0∞) ≤ (L : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have hCL : ((2 * Cmax : ℝ≥0) : ℝ≥0∞) ≤ (L : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (le_max_right _ _)
  obtain ⟨W, hW, hWchar, hWeq⟩ := extrapolation_weight hp hpp₀ hwfact hu hv hH
    (huK.trans hKL) (hvK.trans hKL) (hHchar.trans hCL)
  have hGmom : weightedMoment p w G = weightedLpNorm p w G ^ p :=
    moment_eq_norm_rpow hp' hG.aestronglyMeasurable.aemeasurable
  have hGmom_fin : weightedMoment p w G < ⊤ := by
    rw [hGmom]
    exact ENNReal.rpow_lt_top_of_nonneg hp'.le hG.eLpNorm_lt_top.ne
  have hGW : weightedMoment p₀ W G ≤ weightedMoment p w G :=
    majorized_moment_le hp' hpp₀ hw.2.1 hH.2.1 hW.2.1 hdom hWeq
  have hWD : (apCharacteristic p₀ W).toNNReal ≤ D := by
    apply ENNReal.coe_le_coe.mp
    rwa [ENNReal.coe_toNNReal hW.2.2.ne]
  have hFW : weightedMoment p₀ W F ≤ (Φ D : ℝ≥0∞) * weightedMoment p w G :=
    (hestimate W hW (hGW.trans_lt hGmom_fin)).trans
      (mul_le_mul' (ENNReal.coe_le_coe.mpr (hΦ hWD)) hGW)
  have hHmeas : AEMeasurable (fun x => ENNReal.ofReal (H x)) (weightMeasure w) :=
    hH.2.1.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hHmom : weightedMoment p w (fun x => ENNReal.ofReal (H x)) ≤
      (4 * weightedLpNorm p w G) ^ p := by
    rw [moment_eq_norm_rpow hp' hHmeas]
    exact ENNReal.rpow_le_rpow hHnorm hp'.le
  have hFour : ((4 * weightedLpNorm p w G) ^ p) ^ b =
      ((4 : ℝ≥0∞) ^ p) ^ b * weightedMoment p w G ^ b := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ← hGmom, ENNReal.mul_rpow_of_nonneg _ _ hb]
  have hFmom : weightedMoment p w F ≤ (E : ℝ≥0∞) * weightedMoment p w G := by
    calc
      weightedMoment p w F ≤ weightedMoment p₀ W F ^ a *
          weightedMoment p w (fun x => ENNReal.ofReal (H x)) ^ b :=
        below_moment_holder hp' hpp₀ hw.2.1 hH.2.1 hW.2.1 hF hWeq
      _ ≤ ((Φ D : ℝ≥0∞) * weightedMoment p w G) ^ a * ((4 * weightedLpNorm p w G) ^ p) ^ b :=
        mul_le_mul' (ENNReal.rpow_le_rpow hFW ha) (ENNReal.rpow_le_rpow hHmom hb)
      _ = (A : ℝ≥0∞) * (weightedMoment p w G ^ a * weightedMoment p w G ^ b) := by
        rw [hFour, ENNReal.mul_rpow_of_nonneg _ _ ha]
        simp only [A, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ ha,
          ENNReal.coe_rpow_of_nonneg _ hp'.le, ENNReal.coe_rpow_of_nonneg _ hb, ENNReal.coe_ofNat]
        ac_rfl
      _ ≤ (E : ℝ≥0∞) * weightedMoment p w G := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]
        exact mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_right _ _)) le_rfl
  have hFm : AEMeasurable F (weightMeasure w) := hF.mono_ac (withDensity_absolutelyContinuous _ _)
  have hFnorm : weightedLpNorm p w F ≤ (C : ℝ≥0∞) * weightedLpNorm p w G := by
    rw [weightedLpNorm_eq_moment hp' hFm, weightedLpNorm_eq_moment hp'
      hG.aestronglyMeasurable.aemeasurable]
    refine (ENNReal.rpow_le_rpow hFmom (one_div_nonneg.mpr hp'.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp'.le),
      ← ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr hp'.le)]
  exact ⟨memLp_iff.mpr (hFnorm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hG.eLpNorm_lt_top)),
    hFnorm⟩

end FourierAN06.Weighted
