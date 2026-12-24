import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CClosest
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section

open Filter Set Function Asymptotics Metric Topology
open scoped Topology
open Specs.YeChenExp.CAnnulus (AnnulusChartOn)
open Specs.YeChenExp.CNesting (AnnulusNestingOn)

namespace YeChenExp

open private univalent_deriv_ne from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private rectangle_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private height_cells sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulus_preimage from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
open private section_sides from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

/-- A distance minimizer on the closed disk lies on its boundary when the mark is exterior. -/
private theorem norm_le_of_boundary_min {D Γ : Set ℂ} {c w z : ℂ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hΓ : frontier D = Γ)
    (hc : c ∉ closure D) (hz : z ∈ D)
    (hmin : ∀ y ∈ Γ, ‖w - c‖ ≤ ‖y - c‖) :
    ‖w - c‖ ≤ ‖z - c‖ := by
  obtain ⟨y, hy, hminy⟩ := (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, hb.closure⟩).exists_isMinOn
      ⟨z, subset_closure hz⟩ (continuous_id.sub continuous_const).norm.continuousOn
  have hyc : y ≠ c := fun h => hc (h ▸ hy)
  have hyD : y ∉ D := by
    intro h
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp ho y h
    let t : ℝ := min (1 / 2) (r / (2 * ‖y - c‖))
    have hn : 0 < ‖y-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyc)
    have ht : 0 < t := lt_min (by norm_num) (by positivity)
    have ht₁ : t ≤ 1 / 2 := min_le_left ..
    have ht₂ := (le_div_iff₀ (show 0 < 2 * ‖y-c‖ by positivity)).mp
      (min_le_right (1 / 2 : ℝ) (r / (2 * ‖y-c‖)))
    let u := y - (t : ℂ) * (y - c)
    have hu : u ∈ ball y r := by
      rw [mem_ball, dist_eq_norm, show u-y = -((t : ℂ)*(y-c)) by dsimp [u]; ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      linarith
    have hh := hminy (subset_closure (hrD hu))
    change ‖y - c‖ ≤ ‖u - c‖ at hh
    rw [show u-c = (1 - (t : ℂ))*(y-c) by dsimp [u]; ring,
      norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1-t by linarith)] at hh
    nlinarith
  have hyΓ : y ∈ Γ := by
    rw [← hΓ, frontier, ho.interior_eq]
    exact ⟨hy, hyD⟩
  exact (hmin _ hyΓ).trans (hminy (subset_closure hz))

private theorem expanding_charts {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    (h : ReturnData l f univ chart p q a b) :
    ∀ R > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j : ℤ,
      UnivalentOn (ball 0 R) (annulusIterateChart f (chart i) (p i) (q i) j) := by
  intro R hR
  obtain ⟨hf, _, hIo, _, hIord, _, _, hpos, hcharts, hpconv, hqconv, _⟩ := h
  filter_upwards [hpos, returnIterates_univalent l f univ chart p q a b hf hIo hIord
    hcharts hpconv hqconv 1 zero_lt_one (-R) R (-R) R (fun _ _ => mem_univ _)] with i hi hu
  intro j
  obtain ⟨N, hN, huni⟩ := hu
  have ht : annulusTime (p i) (q i) j < returnTime (p i) (q i) :=
    annulusTime_lt (Nat.add_pos_left hi.1 _) _
  have ht' : (annulusTime (p i) (q i) j : ℝ) ≤ 1 * (returnTime (p i) (q i) : ℝ) := by
    rw [one_mul]
    exact_mod_cast ht.le
  have hball : ball (0 : ℂ) R ⊆ N := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    exact hN ⟨(abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)),
      (abs_le.mp ((Complex.abs_im_le_norm z).trans hz.le))⟩
  exact ⟨⟨isOpen_ball, fun z hz => (huni _ ht').1.2 z (hball hz)⟩,
    (huni _ ht').2.mono hball⟩

private theorem small_logarithmic_derivative {ι : Type} {l : Filter ι}
    {F : ι → ℂ → ℂ} {c : ι → ℂ}
    (hU : ∀ R > (0 : ℝ), ∀ᶠ i in l, UnivalentOn (ball 0 R) (F i))
    (hc : ∀ R > (0 : ℝ), ∀ᶠ i in l, c i ∉ F i '' ball 0 R) :
    Tendsto (fun i => ‖deriv (F i) 0 / (F i 0-c i)‖) l (𝓝 0) ∧
    ∀ᶠ i in l, deriv (F i) 0 ≠ 0 ∧ F i 0-c i ≠ 0 := by
  constructor
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    let R := 8 / ε
    have hR : 0 < R := by dsimp [R]; positivity
    filter_upwards [hU R hR, hc R hR] with i hi ho
    have hq := quarter (F i) 0 R hR hi
    have hd : R * ‖deriv (F i) 0‖ / 4 ≤ ‖F i 0-c i‖ := by
      by_contra! hl
      exact ho (hq (show c i ∈ ball (F i 0) (R * ‖deriv (F i) 0‖ / 4) from
        by rwa [mem_ball, dist_eq_norm, norm_sub_rev]))
    have hh : F i 0-c i ≠ 0 := by
      intro he
      exact ho ⟨0, mem_ball_self hR, (sub_eq_zero.mp he)⟩
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_div]
    apply (div_lt_iff₀ (norm_pos_iff.mpr hh)).2
    have heR : ε * R = 8 := by dsimp [R]; field_simp
    have hm := mul_le_mul_of_nonneg_left hd hε.le
    rw [← mul_div_assoc, ← mul_assoc, heR] at hm
    nlinarith [mul_pos hε (norm_pos_iff.mpr hh)]
  · filter_upwards [hU 1 zero_lt_one, hc 1 zero_lt_one] with i hi ho
    exact ⟨univalent_deriv_ne zero_lt_one hi (mem_ball_self zero_lt_one),
      fun he => ho ⟨0, mem_ball_self zero_lt_one, sub_eq_zero.mp he⟩⟩

private theorem normalized_chart_tendsto {ι : Type} {l : Filter ι}
    {F : ι → ℂ → ℂ} {Z : ι → ℂ}
    (hU : ∀ R > (0 : ℝ), ∀ᶠ i in l, UnivalentOn (ball 0 R) (F i))
    (hZ : ∃ M : ℝ, ∀ᶠ i in l, ‖Z i‖ ≤ M) :
    Tendsto (fun i => (F i (Z i)-F i 0) / deriv (F i) 0 - Z i) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hZ
  obtain ⟨C, hC, hQ⟩ := koebe_halfDiskQuotients
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let B := max M 1
  let R := 2 * B + C * B^2 / ε + 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right ..)
  have hR : 0 < R := by dsimp [R]; positivity
  have hBR : B ≤ R / 2 := by dsimp [R]; linarith [show 0 ≤ C * B^2 / ε by positivity]
  filter_upwards [hU R hR, hM] with i hi hz
  rw [dist_zero_right]
  by_cases he : Z i = 0
  · simpa [he] using hε
  have hzB := hz.trans (le_max_left M 1)
  have hzR : Z i ∈ closedBall 0 (R/2) := by simpa using hzB.trans hBR
  have h0 : (0 : ℂ) ∈ closedBall 0 (R/2) := mem_closedBall_self (by positivity)
  have h := (hQ (F i) 0 R hR hi 0 h0 (Z i) hzR).2 (Ne.symm he)
  simp only [sub_zero] at h
  calc
    ‖(F i (Z i)-F i 0) / deriv (F i) 0 - Z i‖ =
      ‖((F i (Z i)-F i 0) / Z i / deriv (F i) 0 - 1) * Z i‖ := by
        congr 1
        have hder := univalent_deriv_ne hR hi (mem_ball_self hR)
        field_simp [he, hder]
    _ ≤ C * (‖Z i‖ / R) * ‖Z i‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ ≤ C * (B / R) * B := by gcongr
    _ < ε := by
      have hh : C * B^2 < ε * R := by
        rw [mul_comm ε]
        apply (div_lt_iff₀ hε).mp
        dsimp [R]
        linarith
      calc
        C * (B / R) * B = C * B^2 / R := by ring
        _ < ε := (div_lt_iff₀ hR).2 hh

/-- The logarithmic distance increment, divided by the derivative scale,
is asymptotic to the real projection in the normalized derivative direction. -/
private theorem log_distance_expansion {ι : Type} {l : Filter ι}
    {F : ι → ℂ → ℂ} {c Z : ι → ℂ}
    (hU : ∀ R > (0 : ℝ), ∀ᶠ i in l, UnivalentOn (ball 0 R) (F i))
    (hc : ∀ R > (0 : ℝ), ∀ᶠ i in l, c i ∉ F i '' ball 0 R)
    (hZ : ∃ M : ℝ, ∀ᶠ i in l, ‖Z i‖ ≤ M) :
    let d := fun i => deriv (F i) 0 / (F i 0-c i)
    let L := fun i => ‖d i‖
    Tendsto (fun i => Real.log (‖F i (Z i)-c i‖ / ‖F i 0-c i‖) / L i -
      ((d i / (L i : ℂ)) * Z i).re) l (𝓝 0) := by
  dsimp only
  let d := fun i => deriv (F i) 0 / (F i 0-c i)
  let L := fun i => ‖d i‖
  let G := fun i => (F i (Z i)-F i 0) / deriv (F i) 0
  let w := fun i => (F i (Z i)-F i 0) / (F i 0-c i)
  let β := fun i => d i / (L i : ℂ)
  obtain ⟨hL, hne⟩ := small_logarithmic_derivative hU hc
  change Tendsto L l (𝓝 0) at hL
  have hG : Tendsto (fun i => G i - Z i) l (𝓝 0) := normalized_chart_tendsto hU hZ
  obtain ⟨M, hM⟩ := hZ
  have hGn : ∀ᶠ i in l, ‖G i‖ ≤ M + 1 := by
    filter_upwards [Metric.tendsto_nhds.1 hG 1 zero_lt_one, hM] with i hi hz
    rw [dist_zero_right] at hi
    calc
      ‖G i‖ ≤ ‖G i - Z i‖ + ‖Z i‖ := by simpa only [add_comm] using norm_le_insert' (G i) (Z i)
      _ ≤ M + 1 := by linarith
  have hw : ∀ᶠ i in l, w i = d i * G i := hne.mono fun i hi => by
    dsimp [w,d,G]
    field_simp [hi.1, hi.2]
  have hwb : w =O[l] L := isBigO_iff.mpr ⟨M+1, by
    filter_upwards [hw,hGn] with i hi hg
    rw [hi,norm_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_comm (M+1)]
    exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)⟩
  have hwzero := (isLittleO_one_iff ℂ).mp
    (hwb.trans_isLittleO ((isLittleO_one_iff ℂ).mpr hL))
  have hlog : HasDerivAt (fun z : ℂ => Complex.log (1+z)) 1 0 := by
    have hin : HasDerivAt (fun z : ℂ => 1+z) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add 1
    have hout := Complex.hasDerivAt_log (z := 1+(0 : ℂ)) (by simp)
    simpa only [Function.comp_def, add_zero, inv_one, mul_one] using hout.comp 0 hin
  have hlo : (fun z : ℂ => Complex.log (1+z) - z) =o[𝓝 0] (fun z => z) := by
    simpa using hlog.isLittleO
  have hlo' := (hlo.comp_tendsto hwzero).trans_isBigO hwb
  have hre : (fun i => (Complex.log (1+w i) - w i).re) =o[l] L := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [hlo'.bound hε] with i hi
    exact (Complex.abs_re_le_norm _).trans hi
  have hLn : ∀ᶠ i in l, L i ≠ 0 := hne.mono fun i hi =>
    norm_ne_zero_iff.mpr (div_ne_zero hi.1 hi.2)
  have hr := (isLittleO_iff_tendsto' (hLn.mono fun _ hi h => (hi h).elim)).mp hre
  have hβ : ∀ᶠ i in l, ‖β i‖ = 1 := hLn.mono fun i hi => by
    dsimp [β]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self hi
  have hbG : Tendsto (fun i => β i * (G i - Z i)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_zero_iff_norm_tendsto_zero.mp hG).congr' ?_
    filter_upwards [hβ] with i hi
    rw [norm_mul, hi, one_mul]
  have hadd := hr.add (Complex.continuous_re.continuousAt.tendsto.comp hbG)
  simp only [Complex.zero_re, add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [hw, hne,hLn] with i hi hni hli
  change (Complex.log (1+w i) - w i).re / L i + (β i * (G i - Z i)).re =
    Real.log (‖F i (Z i)-c i‖ / ‖F i 0-c i‖) / L i - (β i * Z i).re
  have hround : 1 + w i = (F i (Z i)-c i) / (F i 0-c i) := by
    dsimp [w]
    field_simp [hni.2]
    ring
  have hwre : (w i).re / L i = (β i * G i).re := by
    rw [hi, show β i * G i = (d i * G i) / (L i : ℂ) by dsimp [β]; ring,
      Complex.div_ofReal_re]
  rw [Complex.sub_re, Complex.log_re, hround, norm_div, sub_div, hwre, mul_sub, Complex.sub_re]
  ring

private theorem bounded_section_parameter {ι : Type} {l : Ultrafilter ι}
    {f : ℂ → ℂ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ X σ : ℝ}
    {Φ : (i : ι) → ℝ → AddCircle (returnHeight (p i) (q i) a b) → ℂ}
    (hData : ReturnData l f univ chart p q a b) (hX : X ∈ Ioo α γ)
    (hΦ : ∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α γ σ)
    (hChart : ∀ s t : ℝ, α < s → s ≤ t → t < γ → ∀ R > 0, ∀ ε > 0,
      ∀ᶠ i in l.toFilter, ∀ j : ℤ,
        AnnulusChartOn (Φ i) id (annulusIterateChart f (chart i) (p i) (q i) j)
          (annulusBaseHeight (p i) (q i) a b j) α γ σ X s t R ε)
    {j : ι → ℤ} {Z : ι → ℂ}
    (hbdd : ∃ M : ℝ, ∀ᶠ i in l.toFilter, ‖Z i‖ ≤ M)
    (hbdry : ∀ᶠ i in l.toFilter,
      annulusIterateChart f (chart i) (p i) (q i) (j i) (Z i) ∈
        annulusCrossSection (Φ i) X) :
    Tendsto (fun i => (Z i).re) l.toFilter (𝓝 X) := by
  have hU := expanding_charts hData
  obtain ⟨_, _, hIo, hIne, hIord, ha, hb, hpos, hcharts, hpconv, hqconv, hOverlap⟩ := hData
  obtain ⟨M, hM⟩ := hbdd
  let d := min ((X-α)/2) ((γ-X)/2)
  have hd : 0 < d := lt_min (by linarith [hX.1]) (by linarith [hX.2])
  have hl : α < X-d := by linarith [min_le_left ((X-α)/2) ((γ-X)/2), hX.1]
  have hr : X+d < γ := by linarith [min_le_right ((X-α)/2) ((γ-X)/2), hX.2]
  let R := max a b + d + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_left a b]
  let S := |X| + R + d + 1
  have hS : 0 < S := by dsimp [S]; positivity
  let K := returnRectangle (-max S M) (max S M) (-max S M) (max S M)
  obtain ⟨N, hN⟩ := hOverlap (K := K) (rectangle_compact ..) (fun _ _ => mem_univ _)
  have hH := returnHeight_tendsto l p q a b ha hb
    (returnSliceCount_tendsto l f univ chart p q a b hIo hIne hIord ha hb hpos hcharts hpconv hqconv)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let e := min (d/4) (ε/3)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have hed : 2*e < d := by linarith [min_le_left (d/4) (ε/3)]
  have heε : e ≤ ε/3 := min_le_right ..
  have hH' : ∀ᶠ i in l.toFilter, d+2*e < returnHeight (p i) (q i) a b :=
    (tendsto_atTop.1 hH (d+2*e+1)).mono (fun _ h => by linarith)
  filter_upwards [hU S hS, hN (ε/3) (by positivity), hH', hpos, hΦ,
    hChart (X-d) (X+d) hl (by linarith) hr R hR e he, hM, hbdry]
    with i huni hov hHi hp hφ hch hZi hboundary
  -- Recover a bounded representative in the slice that contains the cylinder coordinate.
  obtain ⟨y, hy⟩ := hboundary
  obtain ⟨_, hc⟩ := height_cells hp.1 hp.2 ha hb
  obtain ⟨k, v, hv, hky⟩ := hc y
  have hv₁ : 0 ≤ v := hv.1
  have hv₂ := hv.2.le.trans (sliceHeight_bounds (p i) (q i) a b k).2
  have hrect : returnRectangle (X-d) (X+d) (v-d) (v+d) ⊆
      returnRectangle (X-d) (X+d) (-R) R := by
    intro z hz
    exact ⟨hz.1, ⟨by linarith [hz.2.1, hv₁, show 0 ≤ max a b by positivity],
      by linarith [hz.2.2, hv₂]⟩⟩
  have hball : returnRectangle (X-d) (X+d) (-R) R ⊆ ball (0 : ℂ) S := by
    intro z hz
    rcases hz with ⟨⟨hz₁,hz₂⟩,⟨hz₃,hz₄⟩⟩
    rw [mem_ball_zero_iff]
    have hzr : |z.re| ≤ |X| + d := abs_le.mpr
      ⟨by linarith [neg_abs_le X], by linarith [le_abs_self X]⟩
    have hzi : |z.im| ≤ R := abs_le.mpr ⟨hz₃,hz₄⟩
    have hn := Complex.norm_le_abs_re_add_abs_im z
    dsimp [S]
    linarith
  have hK : ∀ z : ℂ, ‖z‖ ≤ max S M → z ∈ K := fun z hz =>
    ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hz),
      abs_le.mp ((Complex.abs_im_le_norm z).trans hz)⟩
  obtain ⟨w, hw, hwr, _, hEq⟩ := annulus_preimage he hed hHi hl hr hφ.1
    ⟨ball 0 S, hrect.trans hball, huni k⟩ (fun z hz => (hch k).1 z (hrect hz))
  have hwK := hK w ((mem_ball_zero_iff.mp (hball (hrect hw))).le.trans (le_max_left ..))
  have hzK := hK (Z i) (hZi.trans (le_max_right ..))
  have hT : 0 < returnTime (p i) (q i) := Nat.add_pos_left hp.1 _
  have hEq' : annulusIterateChart f (chart i) (p i) (q i) (j i) (Z i) =
      annulusIterateChart f (chart i) (p i) (q i) k w :=
    hy.symm.trans (hky ▸ hEq.symm)
  -- The overlap displacement is vertical up to the prescribed error.
  obtain ⟨m,n,_,_, hE⟩ :=
    hov _ _ _ _ (annulusTime_lt hT _) (annulusTime_lt hT _) hzK hwK hEq'
  have hRe := (Complex.abs_re_le_norm _).trans_lt hE
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero] at hRe
  rw [Real.dist_eq]
  calc
    |(Z i).re - X| = |((Z i).re - w.re) + (w.re - X)| := by ring_nf
    _ ≤ |(Z i).re - w.re| + |w.re - X| := abs_add_le ..
    _ < ε := by linarith

private theorem bounded_ultrafilter_limit {ι : Type} (l : Ultrafilter ι) {Z : ι → ℂ}
    (hb : ∃ M : ℝ, ∀ᶠ i in l.toFilter, ‖Z i‖ ≤ M) :
    ∃ z : ℂ, Tendsto Z l.toFilter (𝓝 z) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds'
    (l.map Z) (show ∀ᶠ i in l.toFilter, Z i ∈ closedBall 0 M by
      simpa only [mem_closedBall, dist_zero_right] using hM)
  exact ⟨z, hz⟩

theorem closestBoundaryPoint : Specs.YeChenExp.CClosest.closestBoundaryPoint_type := by
  intro ι l f chart p q a b α γ X σ U V hData hX hσ Φ Ξ hΦ hChart c hc j Z hZ hclosest
  let F := fun i => Ξ i (j i)
  let d := fun i => deriv (F i) 0 / (F i 0 - c i)
  let L := fun i => ‖d i‖
  let β := fun i => d i / (L i : ℂ)
  let D := fun i => annulusInnerDisk (Φ i) X
  let Γ := fun i => annulusCrossSection (Φ i) X
  let A := fun (W : ι → ℂ) i => Real.log (‖F i (W i)-c i‖ / ‖F i 0-c i‖) / L i
  have hU (R : ℝ) (hR : 0 < R) : ∀ᶠ i in l.toFilter, UnivalentOn (ball 0 R) (F i) :=
    (expanding_charts hData R hR).mono fun i hi => hi (j i)
  have hO (R : ℝ) (hR : 0 < R) : ∀ᶠ i in l.toFilter, c i ∉ F i '' ball 0 R :=
    (hc R hR).mono fun i hi => hi (j i)
  obtain ⟨hL,hne⟩ := small_logarithmic_derivative hU hO
  have hLp : ∀ᶠ i in l.toFilter, 0 < L i := hne.mono fun i hi =>
    norm_pos_iff.mpr (div_ne_zero hi.1 hi.2)
  have hβnorm : ∀ᶠ i in l.toFilter, ‖β i‖ = 1 := hLp.mono fun i hi => by
    dsimp [β]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi, div_self hi.ne']
  obtain ⟨b₀, hb₀⟩ := bounded_ultrafilter_limit l ⟨1, hβnorm.mono fun _ h => h.le⟩
  have hb₁ : ‖b₀‖ = 1 := tendsto_nhds_unique_of_eventuallyEq hb₀.norm tendsto_const_nhds hβnorm
  have hzRe := bounded_section_parameter hData hX hΦ hChart hZ
    (hclosest.mono fun _ hi => hi.2.1)
  have hGeom : ∀ᶠ i in l.toFilter,
      IsOpen (D i) ∧ Bornology.IsBounded (D i) ∧ frontier (D i) = Γ i := by
    have hpos := hData.2.2.2.2.2.2.2.1
    have ha := hData.2.2.2.2.2.1
    have hb := hData.2.2.2.2.2.2.1
    filter_upwards [hpos, hΦ] with i hp hi
    obtain ⟨g,hg⟩ := hi.2.1 X (Ioo_subset_Icc_self hX)
    simp only [id_eq] at hg
    obtain ⟨hk, _, hh⟩ := section_sides (height_cells hp.1 hp.2 ha hb).1 hg
    exact ⟨hh.open_inside, hh.bounded_inside, hh.frontier_inside.trans hk⟩
  have hExp (W : ι → ℂ) (hW : ∃ M : ℝ, ∀ᶠ i in l.toFilter, ‖W i‖ ≤ M) :
      Tendsto (fun i => A W i - (β i * W i).re) l.toFilter (𝓝 0) :=
    log_distance_expansion hU hO hW
  have hTest (v : ℂ) (hv : 0 < σ * v.re) (hvX : X+v.re ∈ Ioo α γ) :
      0 ≤ (b₀ * v).re := by
    let W := fun i => Z i + v
    obtain ⟨M, hM⟩ := hZ
    have hW : ∀ᶠ i in l.toFilter, ‖W i‖ ≤ M + ‖v‖ :=
      hM.mono fun i hi => (norm_add_le _ _).trans (add_le_add_left hi _)
    have hwRe : Tendsto (fun i => (W i).re) l.toFilter (𝓝 (X+v.re)) :=
      hzRe.add tendsto_const_nhds
    let s := (α+(X+v.re))/2
    let t := (γ+(X+v.re))/2
    let R := max 1 (M + ‖v‖)
    let ε := σ * v.re / 2
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hs : α < s := by dsimp [s]; linarith [hvX.1]
    have ht : t < γ := by dsimp [t]; linarith [hvX.2]
    have hst : s ≤ t := by dsimp [s,t]; linarith [hvX.1,hvX.2]
    have hstW : ∀ᶠ i in l.toFilter, (W i).re ∈ Ioo s t := hwRe
      (Ioo_mem_nhds (by dsimp [s]; linarith [hvX.1]) (by dsimp [t]; linarith [hvX.2]))
    have hmargin : ∀ᶠ i in l.toFilter, ε ≤ σ * ((W i).re - X) := by
      have hh := tendsto_const_nhds (x := σ) |>.mul (hwRe.sub (tendsto_const_nhds (x := X)))
      have hlim : σ * (X+v.re-X) = σ*v.re := by ring
      rw [hlim] at hh
      exact (hh.eventually_const_lt (show ε < σ*v.re by dsimp [ε]; linarith)).mono
        (fun _ hi => hi.le)
    have hin : ∀ᶠ i in l.toFilter, F i (W i) ∈ D i := by
      filter_upwards [hstW,hmargin,hW,hChart s t hs hst ht R
        (zero_lt_one.trans_le (le_max_left ..)) ε hε] with i hi hm hw hh
      have him : |(W i).im| ≤ R := (Complex.abs_im_le_norm (W i)).trans
        (hw.trans (le_max_right 1 (M + ‖v‖)))
      simpa [F,D] using (hh (j i)).2.2 (W i)
        ⟨Ioo_subset_Icc_self hi, abs_le.mp him⟩ hm
    have hmon : ∀ᶠ i in l.toFilter, A Z i ≤ A W i := by
      filter_upwards [hin,hGeom,hclosest,hne,hLp,hO (|M|+1) (by positivity),hM]
        with i hi hg hcl hni hl hom hz
      have hZpos : 0 < ‖F i (Z i)-c i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he =>
        hom ⟨Z i, mem_ball_zero_iff.mpr (by linarith [le_abs_self M]), he⟩))
      have hle := norm_le_of_boundary_min hg.1 hg.2.1 hg.2.2 hcl.1 hi hcl.2.2
      refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) hl.le
      · exact div_pos hZpos (norm_pos_iff.mpr hni.2)
      · exact div_le_div_of_nonneg_right hle (norm_nonneg _)
    have hdiff := (hExp W ⟨_,hW⟩).sub (hExp Z ⟨_, hM⟩)
    have hbv : Tendsto (fun i => (β i * v).re) l.toFilter (𝓝 (b₀*v).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hb₀.mul tendsto_const_nhds)
    have hlim : Tendsto (fun i => A W i - A Z i) l.toFilter (𝓝 (b₀*v).re) := by
      refine (by simpa only [sub_zero, zero_add] using hdiff.add hbv :
        Tendsto _ _ _).congr' (Eventually.of_forall fun i => by dsimp [W]; rw [mul_add, Complex.add_re]; ring)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (hmon.mono fun _ h => sub_nonneg.mpr h)
  let δ := min (X-α) (γ-X) / 2
  have hδ : 0 < δ := by dsimp [δ]; exact half_pos (lt_min (sub_pos.mpr hX.1) (sub_pos.mpr hX.2))
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  have hs₂ : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- One fixed inward horizontal step allows every fixed vertical displacement.
  have htest (y : ℝ) : 0 ≤ b₀.re*(σ*r)-b₀.im*y := by
    let v : ℂ := ⟨σ*r, y⟩
    change 0 ≤ (b₀*v).re
    apply hTest v
    · change 0 < σ * (σ*r)
      rwa [← mul_assoc, hs₂, one_mul]
    · have hd₁ := min_le_left (X-α) (γ-X)
      have hd₂ := min_le_right (X-α) (γ-X)
      change X+σ*r ∈ Ioo α γ
      have hr₁ : r < X-α := by dsimp [r,δ]; linarith [hX.1]
      have hr₂ : r < γ-X := by dsimp [r,δ]; linarith [hX.2]
      rcases hσ with rfl | rfl
      · simp only [one_mul, mem_Ioo]
        constructor <;> linarith [hX.1, hX.2]
      · simp only [neg_mul, one_mul, mem_Ioo]
        constructor <;> linarith [hX.1, hX.2]
  have hbim : b₀.im = 0 := by
    by_contra hn
    have hh := htest ((b₀.re*(σ*r)+1)/b₀.im)
    rw [mul_div_cancel₀ _ hn] at hh
    linarith
  have hbre : b₀.re = σ := by
    have hh := htest 0
    have hsq := Complex.sq_norm b₀
    rw [hb₁, Complex.normSq_apply, hbim] at hsq
    have habs : b₀.re = 1 ∨ b₀.re = -1 := by
      have hprod : (b₀.re-1)*(b₀.re+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with h | h <;> [left; right] <;> linarith
    rcases hσ with h | h <;> rcases habs with h' | h' <;> rw [h,h'] at hh ⊢ <;> linarith
  have hbEq : b₀ = (σ : ℂ) := Complex.ext (by simpa using hbre) (by simpa using hbim)
  have hphase : Tendsto β l.toFilter (𝓝 (σ : ℂ)) := hbEq ▸ hb₀
  refine ⟨hL,hphase,?_⟩
  obtain ⟨z,hz⟩ := bounded_ultrafilter_limit l hZ
  have hzre : z.re = X := tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp hz) hzRe
  have hprod : Tendsto (fun i => (β i * Z i).re) l.toFilter (𝓝 (σ * X)) := by
    simpa only [Function.comp_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hzre] using Complex.continuous_re.continuousAt.tendsto.comp (hphase.mul hz)
  have hA : Tendsto (A Z) l.toFilter (𝓝 (σ * X)) := by
    refine (by simpa only [zero_add] using (hExp Z hZ).add hprod :
      Tendsto _ _ _).congr' (Eventually.of_forall fun i => sub_add_cancel _ _)
  apply isLittleO_of_tendsto' (hLp.mono fun _ hi he => (hi.ne' he).elim)
  refine (by simpa only [sub_self] using hA.sub (tendsto_const_nhds (x := σ*X)) :
    Tendsto _ _ _).congr' ?_
  filter_upwards [hLp] with i hi
  change A Z i - σ * X = (Real.log (‖F i (Z i)-c i‖ / ‖F i 0-c i‖) -
    σ*X*L i) / L i
  dsimp [A]
  rw [sub_div, mul_div_cancel_right₀ _ hi.ne']

end YeChenExp
