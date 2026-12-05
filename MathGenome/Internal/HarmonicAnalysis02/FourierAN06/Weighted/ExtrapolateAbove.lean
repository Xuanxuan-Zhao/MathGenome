import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Weighted.ExtrapolateAbove
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.JonesFactorization
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace FourierAN06.Weighted

open AN06.Geometry AN06.Weighted Specs.FourierAN06.Weighted
local notation "Space" => EuclideanSpace ℝ

open private ae_ne_top_of_memLp memLp_toReal_and_norm eLpNorm_iSup_of_ae_monotone
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.MaximalMajorants
open private dualCone dualCone_mono dualCone_norm dual_density_coefficients
  conjugate_sub_one_mul exists_positive_memLp from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.JonesFactorization
open private weightMeasure_finiteOnCompacts
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.MaximalWeakType

private theorem norm_eq_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 0 < p) {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hp.le]

private theorem norm_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    eLpNorm (fun x => f x ^ a) (ENNReal.ofReal b) μ =
      eLpNorm f (ENNReal.ofReal (a * b)) μ ^ a := by
  rw [norm_eq_moment hb (hf.pow_const _), norm_eq_moment (mul_pos ha hb) hf]
  simp_rw [← ENNReal.rpow_mul]
  congr 1
  field_simp

private theorem memLp_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : X → ℝ≥0∞}
    (hf : MemLp f (ENNReal.ofReal (a * b)) μ) :
    MemLp (fun x => f x ^ a) (ENNReal.ofReal b) μ := by
  have hfm := hf.aestronglyMeasurable.aemeasurable
  rw [memLp_iff]
  rw [norm_rpow ha hb hfm]
  exact ENNReal.rpow_lt_top_of_nonneg ha.le hf.eLpNorm_lt_top.ne

private theorem norm_le_of_unit_pairings {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {s r : ℝ} (hc : s.HolderConjugate r)
    {f : X → ℝ≥0∞} (hf : Measurable f) {A : ℝ≥0∞}
    (hpair : ∀ h : X → ℝ≥0∞, MemLp h (ENNReal.ofReal r) μ →
      eLpNorm h (ENNReal.ofReal r) μ ≤ 1 → (∫⁻ x, f x * h x ∂μ) ≤ A) :
    eLpNorm f (ENNReal.ofReal s) μ ≤ A := by
  let u (n : ℕ) := (spanningSets μ n).indicator (fun x => min (f x) (n : ℝ≥0∞))
  have hum (n : ℕ) : Measurable (u n) :=
    (hf.min measurable_const).indicator (measurableSet_spanningSets μ n)
  have humono : ∀ x, Monotone (fun n => u n x) := by
    intro x m n hmn
    by_cases h : x ∈ spanningSets μ m
    · simp only [u, indicator_of_mem h, indicator_of_mem (spanningSets_mono hmn h)]
      exact min_le_min_left _ (Nat.cast_le.mpr hmn)
    · simp [u, indicator_of_notMem h]
  have hu_le : ∀ n x, u n x ≤ f x := by
    intro n x
    by_cases h : x ∈ spanningSets μ n
    · simp [u, h]
    · simp [u, h]
  have hsup : (fun x => ⨆ n, u n x) = f := by
    funext x
    apply le_antisymm (iSup_le fun n => hu_le n x)
    let k := spanningSetsIndex μ x
    have hbound (n : ℕ) : min (f x) (n : ℝ≥0∞) ≤ ⨆ j, u j x := by
      have hx := mem_spanningSets_of_index_le μ x (le_max_left k n)
      refine le_trans ?_ (le_iSup (fun j => u j x) (max k n))
      rw [show u (max k n) x = min (f x) ((max k n : ℕ) : ℝ≥0∞) by
        exact indicator_of_mem hx _]
      exact min_le_min_left _ (Nat.cast_le.mpr (le_max_right k n))
    simpa only [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq] using
      (iSup_le hbound : (⨆ n : ℕ, min (f x) (n : ℝ≥0∞)) ≤ _)
  rw [← hsup, eLpNorm_iSup_of_ae_monotone hc.pos
    (fun n => (hum n).aemeasurable) (Eventually.of_forall humono)]
  refine iSup_le fun n => ?_
  let I := ∫⁻ x, u n x ^ s ∂μ
  have hfin : I < ⊤ := by
    calc
      I ≤ ∫⁻ x, (spanningSets μ n).indicator (fun _ => (n : ℝ≥0∞) ^ s) x ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ spanningSets μ n
        · simpa only [u, indicator_of_mem hx] using
            ENNReal.rpow_le_rpow (min_le_right (f x) (n : ℝ≥0∞)) hc.nonneg
        · simp [u, hx, ENNReal.zero_rpow_of_pos hc.pos]
      _ < ⊤ := by
        rw [lintegral_indicator_const (measurableSet_spanningSets μ n)]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hc.nonneg (ENNReal.natCast_ne_top n))
          (measure_spanningSets_lt_top μ n)
  rw [norm_eq_moment hc.pos (hum n).aemeasurable]
  change I ^ (1 / s) ≤ A
  by_cases hI : I = 0
  · rw [hI, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hc.pos)]
    exact zero_le
  let c := I ^ (1 / r)
  have hc₀ : c ≠ 0 := (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hI)
    (one_div_nonneg.mpr hc.symm.nonneg)).ne'
  have hc_top : c ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hc.symm.nonneg) hfin.ne).ne
  let g := fun x => u n x ^ (s - 1)
  have hgm : Measurable g := (hum n).pow_const _
  let h := fun x => c⁻¹ * g x
  have hn : eLpNorm h (ENNReal.ofReal r) μ = 1 := by
    rw [eLpNorm_const_mul_ennreal hgm.aestronglyMeasurable, norm_eq_moment hc.symm.pos hgm.aemeasurable]
    change c⁻¹ * (∫⁻ x, (u n x ^ (s - 1)) ^ r ∂μ) ^ (1 / r) = 1
    simp_rw [← ENNReal.rpow_mul, hc.sub_one_mul_conj]
    exact ENNReal.inv_mul_cancel hc₀ hc_top
  have htest := hpair h (hn.trans_lt ENNReal.one_lt_top) hn.le
  calc
    I ^ (1 / s) = (∫⁻ x, u n x * h x ∂μ) := by
      have he (x : X) : u n x * h x = c⁻¹ * u n x ^ s := by
        change u n x * (c⁻¹ * u n x ^ (s - 1)) = _
        rw [mul_left_comm]
        congr 1
        nth_rw 1 [← ENNReal.rpow_one (u n x)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hc.sub_one_pos.le]
        congr 1
        ring
      simp_rw [he]
      rw [lintegral_const_mul _ ((hum n).pow_const s)]
      change I ^ (1 / s) = (I ^ (1 / r))⁻¹ * I
      rw [← ENNReal.rpow_neg]
      calc
        I ^ (1 / s) = I ^ (-(1 / r) + 1) := by
          rw [one_div, one_div, ← hc.one_sub_inv]
          ring_nf
        _ = _ := by rw [ENNReal.rpow_add _ _ hI hfin.ne, ENNReal.rpow_one]
    _ ≤ (∫⁻ x, f x * h x ∂μ) :=
      lintegral_mono fun x => mul_le_mul_left (hu_le n x) _
    _ ≤ A := htest

/-- Prepare an (A_{p₀}) density from a positive dual test. The function (T)
represents the ratio of this density to the original density. -/
private theorem dualTestWeight {d : ℕ} {p₀ p : ℝ} (hp₀ : 1 < p₀) (hpp : p₀ < p)
    {w u v : Space (Fin d) → ℝ} (hw : IsAp p w) (hu : IsAp 1 u) (hv : IsAp 1 v)
    (hfact : w =ᵐ[volume] fun x => u x * v x ^ (1 - p))
    {K D : ℝ≥0} (huK : a1Characteristic u ≤ (K : ℝ≥0∞))
    (hvK : a1Characteristic v ≤ (K : ℝ≥0∞)) (hD : 0 < D)
    (hmax : IsCubeMaximalBound (holderConjugate p) (dualWeight p w) D) :
    let δ := p - p₀
    let r := p / δ
    let θ := δ / (p - 1)
    let L : ℝ≥0 := K ^ (1 - θ) * (2 * D) ^ θ * K ^ (p₀ - 1)
    ∀ h : Space (Fin d) → ℝ≥0∞, MemLp h (ENNReal.ofReal r) (weightMeasure w) →
      (∀ᵐ x ∂weightMeasure w, 0 < h x) →
      ∃ (W : Space (Fin d) → ℝ) (T : Space (Fin d) → ℝ≥0∞),
        IsAp p₀ W ∧ apCharacteristic p₀ W ≤ (L : ℝ≥0∞) ∧
        MemLp T (ENNReal.ofReal r) (weightMeasure w) ∧
        eLpNorm T (ENNReal.ofReal r) (weightMeasure w) ≤
          (2 : ℝ≥0∞) ^ θ * eLpNorm h (ENNReal.ofReal r) (weightMeasure w) ∧
        h ≤ᵐ[weightMeasure w] T ∧
        ∀ᵐ x ∂volume, ENNReal.ofReal (W x) = ENNReal.ofReal (w x) * T x := by
  dsimp only
  intro h hh hhpos
  let δ := p - p₀
  let r := p / δ
  let θ := δ / (p - 1)
  let q := holderConjugate p
  let σ := dualWeight p w
  let μ := weightMeasure w
  let ν := weightMeasure σ
  have hp : 1 < p := hp₀.trans hpp
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hδ : 0 < δ := sub_pos.mpr hpp
  have hr : 0 < r := div_pos hc.pos hδ
  have hθ : 0 ≤ θ := div_nonneg hδ.le hc.sub_one_pos.le
  have hθ₁ : θ ≤ 1 := (div_le_one hc.sub_one_pos).mpr (by dsimp [δ]; linarith)
  have hδr : δ * r = p := by
    dsimp [r]
    field_simp
  have hq₁ : q - 1 = 1 / (p - 1) := by
    apply (eq_div_iff hc.sub_one_ne_zero).mpr
    rw [mul_comm, conjugate_sub_one_mul hc]
  have hqδ : (q - 1) * δ = θ := by
    dsimp [θ]
    rw [hq₁, one_div, div_eq_mul_inv, mul_comm]
  have hσ : IsWeight σ := (hw.duality hp).1.2.1
  have hcoeff := dual_density_coefficients hp hw.2.1
  let g : Space (Fin d) → ℝ≥0∞ := fun x => h x ^ δ⁻¹
  have hinvp : δ⁻¹ * p = r := by rw [mul_comm, ← div_eq_mul_inv]
  have hg : MemLp g (ENNReal.ofReal p) μ :=
    memLp_rpow (inv_pos.mpr hδ) hc.pos (by rw [hinvp]; exact hh)
  have hgn : eLpNorm g (ENNReal.ofReal p) μ = eLpNorm h (ENNReal.ofReal r) μ ^ δ⁻¹ := by
    rw [show g = fun x => h x ^ δ⁻¹ from rfl,
      norm_rpow (inv_pos.mpr hδ) hc.pos hh.aestronglyMeasurable.aemeasurable, hinvp]
  let J := dualCone p w g
  obtain ⟨hJ, hJn⟩ := dualCone_norm hc hw.2.1 hσ (hcoeff.mono fun _ hx => hx.1) hg
  obtain ⟨hj, hjn⟩ := memLp_toReal_and_norm hc.symm.pos hJ
  let j := fun x => (J x).toReal
  have hJfin : ∀ᵐ x ∂volume, J x ≠ ⊤ :=
    hσ.ae_weightMeasure_eq ▸ ae_ne_top_of_memLp hc.symm.pos hJ
  have hjpos : ∀ᵐ x ∂volume, 0 < j x := by
    have hhpos' : ∀ᵐ x ∂volume, 0 < h x := hw.2.1.ae_weightMeasure_eq ▸ hhpos
    filter_upwards [hhpos', hw.2.1.2.2, hJfin] with x hx hxw hfin
    apply ENNReal.toReal_pos (ne_of_gt ?_) hfin
    apply pos_iff_ne_zero.mpr
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr hxw).ne'
      (ENNReal.rpow_pos_of_nonneg
        (ENNReal.rpow_pos_of_nonneg hx (inv_nonneg.mpr hδ.le)) hc.sub_one_pos.le).ne'
  obtain ⟨H, hH, _, hH₀, hjH, hHnorm, _, hHA⟩ :=
    cubeMaximalMajorant hc.symm.lt (hw.duality hp).1 hD hmax hj
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  obtain ⟨hH1, hH1D⟩ := hHA hjpos
  let A := fun x => u x ^ (1 - θ) * H x ^ θ
  let W := fun x => A x * v x ^ (1 - p₀)
  obtain ⟨hA, hAchar⟩ := a1GeometricMean hθ hθ₁ hu hH1
  obtain ⟨hW, hWchar⟩ := a1FactorProduct hp₀ hA hv
  have hWK : apCharacteristic p₀ W ≤
      (((K ^ (1 - θ) * (2 * D) ^ θ * K ^ (p₀ - 1)) : ℝ≥0) : ℝ≥0∞) := by
    refine hWchar.trans (mul_le_mul' (hAchar.trans (mul_le_mul'
      (ENNReal.rpow_le_rpow huK (sub_nonneg.mpr hθ₁))
      (ENNReal.rpow_le_rpow hH1D hθ))) (ENNReal.rpow_le_rpow hvK (sub_nonneg.mpr hp₀.le))) |>.trans ?_
    simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hθ,
      ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr hθ₁),
      ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr hp₀.le), ENNReal.coe_ofNat, le_refl]
  let Hₑ := fun x => ENNReal.ofReal (H x)
  have hHₑm : AEStronglyMeasurable Hₑ ν :=
    hH.aestronglyMeasurable.aemeasurable.ennreal_ofReal.aestronglyMeasurable
  have hHₑ : MemLp Hₑ (ENNReal.ofReal q) ν :=
    hH.congr_enorm hHₑm (Eventually.of_forall fun x => by
      rw [Real.enorm_eq_ofReal (hH₀ x), enorm_eq_self])
  have hHₑn : eLpNorm Hₑ (ENNReal.ofReal q) ν = eLpNorm H (ENNReal.ofReal q) ν :=
    eLpNorm_congr_enorm_ae hHₑm hH.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.enorm_eq_ofReal (hH₀ x), enorm_eq_self])
  let U := dualCone q σ Hₑ
  let T := fun x => U x ^ δ
  obtain ⟨hU, hUn⟩ := dualCone_norm hc.symm hσ hw.2.1 (hcoeff.mono fun _ hx => hx.2) hHₑ
  have hT : MemLp T (ENNReal.ofReal r) μ :=
    memLp_rpow hδ hr (by rw [hδr]; exact hU)
  have hTn : eLpNorm T (ENNReal.ofReal r) μ ≤
      (2 : ℝ≥0∞) ^ θ * eLpNorm h (ENNReal.ofReal r) μ := by
    rw [show T = fun x => U x ^ δ from rfl,
      norm_rpow hδ hr hU.aestronglyMeasurable.aemeasurable, hδr, hUn,
      ← ENNReal.rpow_mul, hqδ, hHₑn]
    change eLpNorm H (ENNReal.ofReal q) ν ≤ 2 * eLpNorm j (ENNReal.ofReal q) ν at hHnorm
    refine (ENNReal.rpow_le_rpow hHnorm hθ).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ, hjn, hJn, hgn, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]
    have hex : δ⁻¹ * ((p - 1) * θ) = 1 := by
      dsimp [θ, δ]
      field_simp
    rw [hex, ENNReal.rpow_one]
  have hJT : h ≤ᵐ[μ] T := by
    rw [hw.2.1.ae_weightMeasure_eq]
    filter_upwards [hcoeff, hjH, hJfin] with x hco hx hfin
    have hle : J x ≤ Hₑ x := by
      have hle' := ENNReal.ofReal_le_ofReal (show (J x).toReal ≤ H x from hx)
      rwa [ENNReal.ofReal_toReal hfin] at hle'
    have hcancel : dualCone q σ J x = g x := by
      change ENNReal.ofReal (σ x) * (ENNReal.ofReal (w x) * g x ^ (p - 1)) ^ (q - 1) = _
      rw [ENNReal.mul_rpow_of_nonneg _ _ hc.symm.sub_one_pos.le,
        ← ENNReal.rpow_mul, conjugate_sub_one_mul hc, ENNReal.rpow_one,
        ← mul_assoc, hco.1, one_mul]
    change h x ≤ U x ^ δ
    rw [← ENNReal.rpow_inv_rpow hδ.ne' (h x)]
    change g x ^ δ ≤ _
    rw [← hcancel]
    exact ENNReal.rpow_le_rpow (dualCone_mono hc.symm.lt σ hle) hδ.le
  refine ⟨W, T, hW, hWK, hT, hTn, hJT, ?_⟩
  filter_upwards [hfact, hw.2.1.2.2, hu.2.1.2.2, hv.2.1.2.2, hH1.2.1.2.2] with x hf hxw hxu hxv hxH
  have hexp : (1 - p) * (1 - θ) = 1 - p₀ := by
    dsimp [θ, δ]
    field_simp
    ring
  have hW_eq : W x = w x ^ (1 - θ) * H x ^ θ := by
    rw [hf, Real.mul_rpow hxu.le (Real.rpow_nonneg hxv.le _), ← Real.rpow_mul hxv.le, hexp]
    dsimp only [W, A]
    ring
  have hσ_pow : ENNReal.ofReal (σ x) ^ δ = ENNReal.ofReal (w x) ^ (-θ) := by
    change ENNReal.ofReal (w x ^ (-(1 / (p - 1)))) ^ δ = _
    rw [← ENNReal.ofReal_rpow_of_pos hxw, ← ENNReal.rpow_mul, ← hq₁, neg_mul, hqδ]
  rw [hW_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hxw.le _),
    ← ENNReal.ofReal_rpow_of_pos hxw, ← ENNReal.ofReal_rpow_of_pos hxH]
  change _ = ENNReal.ofReal (w x) * (ENNReal.ofReal (σ x) * Hₑ x ^ (q - 1)) ^ δ
  rw [ENNReal.mul_rpow_of_nonneg _ _ hδ.le, ← ENNReal.rpow_mul, hqδ, hσ_pow, ← mul_assoc]
  rw [sub_eq_add_neg, ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hxw).ne'
    ENNReal.ofReal_ne_top, ENNReal.rpow_one]

private theorem lintegral_weight_eq_pairing {d : ℕ} {w W : Space (Fin d) → ℝ}
    (hw : IsWeight w) (hW : IsWeight W) {T f : Space (Fin d) → ℝ≥0∞}
    (hT : AEMeasurable T (weightMeasure w)) (hf : Measurable f)
    (hdensity : ∀ᵐ x ∂volume, ENNReal.ofReal (W x) = ENNReal.ofReal (w x) * T x) :
    (∫⁻ x, f x ∂weightMeasure W) = ∫⁻ x, f x * T x ∂weightMeasure w := by
  have hTm : AEMeasurable T volume := by
    obtain ⟨t, htm, ht⟩ := hT
    exact ⟨t, htm, hw.ae_weightMeasure_eq ▸ ht⟩
  have hWm := hW.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hwm := hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  change (∫⁻ x, f x ∂weightMeasure W) = ∫⁻ x, (f * T) x ∂weightMeasure w
  rw [weightMeasure, weightMeasure, lintegral_withDensity_eq_lintegral_mul₀ hWm hf.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hwm (hf.aemeasurable.mul hTm)]
  apply lintegral_congr_ae
  filter_upwards [hdensity] with x hx
  change ENNReal.ofReal (W x) * f x = ENNReal.ofReal (w x) * (f x * T x)
  rw [hx]
  ac_rfl

/-- Rubio de Francia extrapolation above the exponent of the initial estimate. -/
theorem extrapolateAbove : ExtrapolateAbove := by
  intro d hd p₀ p hp₀ hpp Φ hΦ B hB
  let δ := p - p₀
  let θ := δ / (p - 1)
  let s := p / p₀
  let r := p / δ
  let q := holderConjugate p
  let e := 1 / (p - 1)
  have hp : 1 < p := hp₀.trans hpp
  have hp₀pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hδ : 0 < δ := sub_pos.mpr hpp
  have hθ : 0 ≤ θ := div_nonneg hδ.le (sub_nonneg.mpr hp.le)
  have hs : 1 < s := (one_lt_div hp₀pos).mpr hpp
  have hc : s.HolderConjugate r := by
    refine Real.holderConjugate_iff.mpr ⟨hs, ?_⟩
    dsimp [s, r, δ]
    rw [inv_div, inv_div, ← add_div]
    field_simp
    ring
  have hs_mul : p₀ * s = p := by
    dsimp [s]
    field_simp
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have he : 0 ≤ e := one_div_nonneg.mpr hpq.sub_one_pos.le
  obtain ⟨D, hD, hmax⟩ := cubeMaximal_quantitative_bound (d := d) hd hpq.symm.lt
    (B ^ e) (NNReal.one_le_rpow hB he)
  obtain ⟨K, _, hK⟩ := jonesFactorizationUniform hd hp B hB
  let L : ℝ≥0 := K ^ (1 - θ) * (2 * D) ^ θ * K ^ (p₀ - 1)
  let N : ℝ≥0 := (2 : ℝ≥0) ^ θ * 2
  let C : ℝ≥0 := (Φ L * N) ^ p₀⁻¹
  refine ⟨C, ?_⟩
  intro family hfam w hw hwB F G hFG hF hG hGlp
  change IsAp p w at hw
  let μ := weightMeasure w
  let : IsFiniteMeasureOnCompacts μ := weightMeasure_finiteOnCompacts hw.2.1
  have hσ := hw.duality hp
  have hσB : apCharacteristic q (dualWeight p w) ≤ ((B ^ e : ℝ≥0) : ℝ≥0∞) := by
    rw [hσ.2, ENNReal.coe_rpow_of_nonneg _ he]
    exact ENNReal.rpow_le_rpow hwB he
  have hmaxw : IsCubeMaximalBound q (dualWeight p w) D :=
    hmax _ hσ.1 hσB
  obtain ⟨u, v, hu, hv, huK, hvK, hfact⟩ := hK w hw hwB
  obtain ⟨g, hgpos, hg⟩ := exists_positive_memLp hc.symm.pos hw.2.1
  let a := (1 + eLpNorm g (ENNReal.ofReal r) μ)⁻¹
  let b := fun x => a * g x
  have ha : 0 < a := ENNReal.inv_pos.mpr (ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top, hg.eLpNorm_lt_top⟩).ne
  have hb : eLpNorm b (ENNReal.ofReal r) μ ≤ 1 := by
    rw [show b = fun x => a * g x from rfl, eLpNorm_const_mul_ennreal hg.aestronglyMeasurable]
    refine (mul_le_mul_right (le_add_self : eLpNorm g (ENNReal.ofReal r) μ ≤
      1 + eLpNorm g (ENNReal.ofReal r) μ) _).trans_eq ?_
    exact ENNReal.inv_mul_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hg.eLpNorm_lt_top⟩).ne
  have hblp : MemLp b (ENNReal.ofReal r) μ := hb.trans_lt ENNReal.one_lt_top
  let f := fun x => F x ^ p₀
  let k := fun x => G x ^ p₀
  have hfm : Measurable f := hF.pow_const _
  have hkm : Measurable k := hG.pow_const _
  have hkn : eLpNorm k (ENNReal.ofReal s) μ = eLpNorm G (ENNReal.ofReal p) μ ^ p₀ := by
    rw [show k = fun x => G x ^ p₀ from rfl, norm_rpow hp₀pos hc.pos hG.aemeasurable, hs_mul]
  have hkt : eLpNorm k (ENNReal.ofReal s) μ < ⊤ := by
    rw [hkn]
    exact ENNReal.rpow_lt_top_of_nonneg hp₀pos.le hGlp.eLpNorm_lt_top.ne
  have hfn : eLpNorm f (ENNReal.ofReal s) μ ≤
      (Φ L : ℝ≥0∞) * ((N : ℝ≥0∞) * eLpNorm k (ENNReal.ofReal s) μ) := by
    apply norm_le_of_unit_pairings hc hfm
    intro h hh hhn
    let h' := h + b
    have h'lp : MemLp h' (ENNReal.ofReal r) μ := hh.add hblp
    have h'pos : ∀ᵐ x ∂μ, 0 < h' x :=
      Eventually.of_forall fun x =>
        (pos_iff_ne_zero.mpr (mul_ne_zero ha.ne' (hgpos x).ne')).trans_le le_add_self
    have h'n : eLpNorm h' (ENNReal.ofReal r) μ ≤ 2 := by
      refine (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hc.symm.lt.le)).trans ?_
      exact (add_le_add hhn hb).trans_eq (by norm_num)
    obtain ⟨W, T, hW, hWL, hT, hTn, hhT, hWT⟩ :=
      dualTestWeight hp₀ hpp hw hu hv hfact huK hvK (zero_lt_one.trans_le hD) hmaxw h' h'lp h'pos
    have hTle : eLpNorm T (ENNReal.ofReal r) μ ≤ (N : ℝ≥0∞) := by
      refine hTn.trans (mul_le_mul_right h'n _ |>.trans_eq ?_)
      simp only [N, θ, δ, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hθ, ENNReal.coe_ofNat]
    have hGbound : (∫⁻ x, k x ∂weightMeasure W) ≤
        (N : ℝ≥0∞) * eLpNorm k (ENNReal.ofReal s) μ := by
      rw [lintegral_weight_eq_pairing hw.2.1 hW.2.1 hT.aemeasurable hkm hWT]
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hkm.aemeasurable hT.aemeasurable
      rw [← norm_eq_moment hc.pos hkm.aemeasurable,
        ← norm_eq_moment hc.symm.pos hT.aemeasurable] at hhold
      exact hhold.trans ((mul_le_mul_right hTle _).trans_eq (mul_comm _ _))
    have hGfin : (∫⁻ x, k x ∂weightMeasure W) < ⊤ :=
      hGbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hkt)
    have hFW := hfam F G hFG hF hG W hW hGfin
    have hWL' : (apCharacteristic p₀ W).toNNReal ≤ L := by
      simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hWL
    calc
      (∫⁻ x, f x * h x ∂μ) ≤ ∫⁻ x, f x * T x ∂μ :=
        lintegral_mono_ae (hhT.mono fun x hx =>
          mul_le_mul_right (le_trans le_self_add hx) _)
      _ = ∫⁻ x, f x ∂weightMeasure W :=
        (lintegral_weight_eq_pairing hw.2.1 hW.2.1 hT.aemeasurable hfm hWT).symm
      _ ≤ _ := hFW.trans (mul_le_mul' (ENNReal.coe_le_coe.mpr (hΦ hWL')) hGbound)
  rw [show f = fun x => F x ^ p₀ from rfl, norm_rpow hp₀pos hc.pos hF.aemeasurable,
    hs_mul, hkn] at hfn
  have hf_bound : eLpNorm F (ENNReal.ofReal p) μ ≤
      (C : ℝ≥0∞) * eLpNorm G (ENNReal.ofReal p) μ := by
    have hroot := ENNReal.rpow_le_rpow hfn (inv_nonneg.mpr hp₀pos.le)
    rw [ENNReal.rpow_rpow_inv hp₀pos.ne', ← mul_assoc,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀pos.le),
      ENNReal.rpow_rpow_inv hp₀pos.ne'] at hroot
    simpa only [C, ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.mpr hp₀pos.le), ENNReal.coe_mul] using hroot
  exact ⟨hf_bound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hGlp.eLpNorm_lt_top), hf_bound⟩

end FourierAN06.Weighted
