import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LMovingDisks
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMovingCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LHeights
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L242
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDepth
noncomputable section

open Filter Set Function
open scoped ENNReal Function Topology

namespace YeChenExp

open Specs.YeChenExp.LMovingDisks
open Specs.YeChenExp.L242 (RecordInwardAnnuli RecordAnnulusOn)
open Specs.YeChenExp.LLiftData (AffineLiftData)
open Specs.YeChenExp.LCompetition
open Specs.YeChenExp.LRecordChart (recordChart)
open Specs.YeChenExp.CReturnDef (ReturnConverges ReturnOverlap)

private theorem returns_congr_times {ι : Type} {l : Ultrafilter ι}
    {f : ℂ → ℂ} {I : Set ℝ} {C : ι → ℂ → ℂ} {p q p' q' : ι → ℕ}
    {a b : ℝ} (hp : p =ᶠ[l.toFilter] p') (hq : q =ᶠ[l.toFilter] q')
    (h : ReturnData l f I C p q a b) : ReturnData l f I C p' q' a b := by
  have hconv {t t' : ι → ℕ} {d : ℝ} (ht : t =ᶠ[l.toFilter] t')
      (hc : ReturnConverges l.toFilter (returnStrip I) f C t d) :
      ReturnConverges l.toFilter (returnStrip I) f C t' d := by
    intro K hK hs
    obtain ⟨A, B, L, R, hR, hin, hmap, hdom, hlim⟩ := hc hK hs
    refine ⟨A, B, L, R, hR, hin, hmap, ?_, ?_⟩
    · filter_upwards [ht, hdom] with i hi hdi
      rwa [← hi]
    · exact hlim.congr (ht.mono fun i hi z _ => by rw [hi])
  obtain ⟨hf, hn, ho, hK, hI, ha, hb, hpos, hchart, hpc, hqc, hov⟩ := h
  refine ⟨hf, hn, ho, hK, hI, ha, hb, ?_, hchart, hconv hp hpc, hconv hq hqc, ?_⟩
  · filter_upwards [hp, hq, hpos] with i hpi hqi hi
    rwa [← hpi, ← hqi]
  · intro K hk hs
    obtain ⟨N, hN⟩ := hov hk hs
    refine ⟨N, fun ε hε => ?_⟩
    filter_upwards [hp, hq, hN ε hε] with i hpi hqi hi
    rwa [← hpi, ← hqi]

private theorem inward_congr_times {ι : Type} {l : Ultrafilter ι}
    {f : ℂ → ℂ} {C : ι → ℂ → ℂ} {p q p' q' : ι → ℕ} {a b σ : ℝ}
    (hp : p =ᶠ[l.toFilter] p') (hq : q =ᶠ[l.toFilter] q')
    (h : RecordInwardAnnuli l f C p q a b σ) :
    RecordInwardAnnuli l f C p' q' a b σ := by
  intro L R hL hR
  obtain ⟨U, V, ⟨hn, hchart⟩, hex⟩ := h L R hL hR
  refine ⟨U, V, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [hp, hq, hn] with k hpk hqk hk
    rwa [← hpk, ← hqk]
  · intro x hx u v hu huv hv M hM η hη
    filter_upwards [hp, hq, hchart x hx u v hu huv hv M hM η hη] with k hpk hqk hk
    rwa [← hpk, ← hqk]
  · filter_upwards [hp, hq, hex] with k hpk hqk hk
    rwa [← hpk, ← hqk]

theorem competitionOrientedReturns_conditional : competitionOrientedReturns_type := by
  intro c U r α E ν Γ m A V F i hA hc hrep l chart p q T
  let s := fun k : ℕ × ℕ => (F k.1).s (i k)
  let w := fun k : ℕ × ℕ => (F k.1).w (i k)
  let ξ := fun k : ℕ × ℕ => (F k.1).ξ (i k)
  let βrow := fun k : ℕ × ℕ => (F k.1).β (i k)
  let p₀ := fun k : ℕ × ℕ => (F k.1).p (i k) k.2
  let q₀ := fun k => T k - p₀ k
  obtain ⟨_, β, _, _, _, _, _, _, hβlim, _, _⟩ := competitionChart_limits V F i
  obtain ⟨hrec, hbT⟩ := competitionRecordChart V F i hA β hβlim
  obtain ⟨ε, a, b, p', q', hcse, hs, _, hdata, hann, _, _, _⟩ :=
    recordInwardDirection l c α β (fun k => r k.2) s w ξ βrow p₀ T _ hc hrep hrec
  obtain ⟨hα, _, _, _, hslim, hrow, _, _, _, hbound⟩ := hrec
  have heq : ∀ᶠ k in l.toFilter, p' k = p k ∧ q' k = q k ∧
      returnTime (p k) (q k) = T k := by
    filter_upwards [hs, hrow] with k hk hrowk
    have hw : w k / (α : ℂ) ≠ 0 :=
      div_ne_zero (norm_pos_iff.mp (hrowk.2.2.1 ▸ hα)) (Complex.ofReal_ne_zero.mpr hα.ne')
    have hdir : ξ k = (ε : ℂ) * (w k / (α : ℂ)) := hk.1
    have ht : returnTime (p' k) (q' k) = T k := hk.2
    rcases hcse with ⟨he, hpp, hqq, _, _⟩ | ⟨he, hpp, hqq, _, _⟩
    · have hrad : ξ k = w k / (α : ℂ) := by simpa [he] using hdir
      have hp : p' k = p k := by
        change p' k = (if ξ k = w k / (α : ℂ) then (p₀ k, q₀ k) else (q₀ k, p₀ k)).1
        rw [ite_eq_left hrad, hpp]
      have hq : q' k = q k := by
        change q' k = (if ξ k = w k / (α : ℂ) then (p₀ k, q₀ k) else (q₀ k, p₀ k)).2
        rw [ite_eq_left hrad, hqq]
      exact ⟨hp, hq, by rwa [← hp, ← hq]⟩
    · have hrad : ξ k ≠ w k / (α : ℂ) := by
        rw [hdir, he]
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
        intro h
        exact hw (by linear_combination -(1 / 2 : ℂ) * h)
      have hp : p' k = p k := by
        change p' k = (if ξ k = w k / (α : ℂ) then (p₀ k, q₀ k) else (q₀ k, p₀ k)).1
        rw [ite_eq_right hrad, hpp]
      have hq : q' k = q k := by
        change q' k = (if ξ k = w k / (α : ℂ) then (p₀ k, q₀ k) else (q₀ k, p₀ k)).2
        rw [ite_eq_right hrad, hqq]
      exact ⟨hp, hq, by rwa [← hp, ← hq]⟩
  have htime := heq.mono fun k hk => hk.2.2
  have hlimits :
      Tendsto (fun k => (competitionLengths (F k.1) (i k)).1) l.toFilter (𝓝 a) ∧
      Tendsto (fun k => (competitionLengths (F k.1) (i k)).2) l.toFilter (𝓝 b) := by
    have hplus : Tendsto (fun k => 1 + βrow k) l.toFilter (𝓝 (1 + β)) :=
      tendsto_const_nhds.add hβlim
    rcases hcse with ⟨he, _, _, rfl, rfl⟩ | ⟨he, _, _, rfl, rfl⟩
    · have hrad : ∀ᶠ k in l.toFilter, ξ k = w k / (α : ℂ) :=
        hs.mono fun k hk => by simpa [he] using hk.1
      exact ⟨tendsto_const_nhds.congr' (hrad.mono fun k hk => by
        change (1 : ℝ) = (if ξ k = w k / (α : ℂ) then (1, 1 + βrow k) else (1 + βrow k, 1)).1
        rw [ite_eq_left hk]),
        hplus.congr' (hrad.mono fun k hk => by
          change 1 + βrow k = (if ξ k = w k / (α : ℂ) then (1, 1 + βrow k) else (1 + βrow k, 1)).2
          rw [ite_eq_left hk])⟩
    · have hrad : ∀ᶠ k in l.toFilter, ξ k ≠ w k / (α : ℂ) := by
        filter_upwards [hs, hrow] with k hk hr
        have hw : w k / (α : ℂ) ≠ 0 :=
          div_ne_zero (norm_pos_iff.mp (hr.2.2.1 ▸ hα)) (Complex.ofReal_ne_zero.mpr hα.ne')
        have hdir : ξ k = (ε : ℂ) * (w k / (α : ℂ)) := hk.1
        rw [hdir, he]
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
        intro h
        exact hw (by linear_combination -(1 / 2 : ℂ) * h)
      exact ⟨hplus.congr' (hrad.mono fun k hk => by
        change 1 + βrow k = (if ξ k = w k / (α : ℂ) then (1, 1 + βrow k) else (1 + βrow k, 1)).1
        rw [ite_eq_right hk]),
        tendsto_const_nhds.congr' (hrad.mono fun k hk => by
          change (1 : ℝ) = (if ξ k = w k / (α : ℂ) then (1, 1 + βrow k) else (1 + βrow k, 1)).2
          rw [ite_eq_right hk])⟩
  have hpp := heq.mono fun k hk => hk.1
  have hqq := heq.mono fun k hk => hk.2.1
  have hd : ReturnData l (Specs.YeChenExp.Exp.f c) univ chart p q a b :=
    returns_congr_times hpp hqq hdata
  refine ⟨htime, ?_, a, b, hlimits.1, hlimits.2, hd,
    inward_congr_times hpp hqq hann, ?_⟩
  · unfold AffineLiftData
    refine ⟨⟨⟨α, hα, ?_⟩, ⟨1 / α, by positivity, ?_⟩⟩, hslim, ?_, hbT.congr' ?_, 0, α / 2, by positivity, ?_⟩
    · filter_upwards [hrow] with k hk
      simp [hk.2.2.1]
    · filter_upwards [hrow] with k hk
      change (1 : ℝ) ≤ (1 / α) * ‖w k‖
      rw [hk.2.2.1, div_mul_cancel₀ _ hα.ne']
    · filter_upwards [hrow] with k hk
      refine ⟨hk.2.1, ?_, fun Z => rfl⟩
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, hk.2.2.1,
        div_self hα.ne']
    · exact htime.mono fun k hk => by
        change Specs.YeChenExp.Exp.b c (T k) / ENNReal.ofReal (r k.2) =
          Specs.YeChenExp.Exp.b c (returnTime (p k) (q k)) / ENNReal.ofReal (r k.2)
        rw [hk]
    · have hsmall : ∀ᶠ k in l.toFilter, s k < α / 2 :=
        hslim.eventually_lt_const (by positivity)
      filter_upwards [hrow, hbound 1 zero_lt_one, htime, hsmall] with k hk hb ht hs'
      refine ⟨by simp, fun j hj => ?_⟩
      change j ≤ returnTime (p k) (q k) at hj
      rw [ht] at hj
      have h := (hb.2 j hj).2
      rw [Specs.YeChenExp.Scales.rescaledIterate, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hk.1] at h
      have h' := (le_div_iff₀ hk.1).mp h
      change α / 2 * r k.2 ≤ ‖(Specs.YeChenExp.Exp.f c)^[j] (recordChart (r k.2) (s k) (w k) (w k / (α : ℂ)) 0)‖
      simp only [Specs.YeChenExp.LRecordChart.recordChart, mul_zero, add_zero]
      have hmargin : α / 2 ≤ α - 1 * s k := by linarith
      exact (mul_le_mul_of_nonneg_right hmargin hk.1.le).trans h'
  · exact returnHeight_ratio_tendsto hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.1
      hd.2.2.2.2.2.2.1 hlimits.1 hlimits.2

private theorem simultaneous_eventual_choice {ι : Type*} {l : Filter ι} {B : ι → Type*}
    [∀ k, Nonempty (B k)] {level : ι → ℕ} (hlevel : Tendsto level l atTop)
    {P : (k : ι) → ℕ → B k → Prop}
    (hmono : ∀ k n m w, n ≤ m → P k m w → P k n w)
    (hex : ∀ n, ∀ᶠ k in l, ∃ w, P k n w) :
    ∃ w : (k : ι) → B k, ∀ n, ∀ᶠ k in l, P k n (w k) := by
  classical
  let N k := Nat.findGreatest (fun n => ∃ w, P k n w) (level k)
  let W k : B k := if h : ∃ w, P k (N k) w then h.choose else Classical.arbitrary _
  refine ⟨W, fun n => ?_⟩
  filter_upwards [(tendsto_atTop.1 hlevel) n, hex n] with k hkn hk
  have hN : ∃ w, P k (N k) w := Nat.findGreatest_spec (P := fun m => ∃ w, P k m w) hkn hk
  have hle : n ≤ N k := Nat.le_findGreatest (P := fun m => ∃ w, P k m w) hkn hk
  simpa only [W, dite_eq_left hN] using hmono k n _ hN.choose hle hN.choose_spec

private theorem competitionCenter_eq_of_unique {c : ℂ}
    {U : Specs.YeChenExp.Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {h m : ℕ}
    {F : CompetitionFamily c U r α E ν h Γ m} {i : Fin F.M} {n : ℕ} {W : Set ℂ}
    {z : ℂ} (hz : z ∈ competitionDisk F i n W)
    (hfixed : (Specs.YeChenExp.Exp.f c)^[ (competitionReturns F i n).1 ] z = z)
    (hunique : ∀ y ∈ competitionDisk F i n W,
      (Specs.YeChenExp.Exp.f c)^[ (competitionReturns F i n).1 ] y = y → y = z) :
    competitionCenter F i n W = z := by
  classical
  have hex : ∃ y ∈ competitionDisk F i n W,
      (Specs.YeChenExp.Exp.f c)^[ (competitionReturns F i n).1 ] y = y :=
    ⟨z, hz, hfixed⟩
  unfold competitionCenter Specs.YeChenExp.LCompetition.competitionCenter
  rw [dite_eq_left hex]
  exact hunique _ hex.choose_spec.1 hex.choose_spec.2

private theorem competitionBall_subset_chart {c : ℂ}
    {U : Specs.YeChenExp.Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {h m : ℕ}
    {F : CompetitionFamily c U r α E ν h Γ m} (i : Fin F.M) (n : ℕ) :
    (fun z : ℂ => (r n : ℂ) * z) '' competitionBall F i ⊆
      competitionChart F i n '' Metric.closedBall 0 (1 / 2) := by
  obtain ⟨_, _, _, hα, hw, hs, _⟩ := F.row i
  have hunit : ‖F.w i / (α : ℂ)‖ = 1 := by
    rw [norm_div, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, div_self hα.ne']
  have hden : (F.s i : ℂ) * (F.w i / (α : ℂ)) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') ?_
    exact norm_pos_iff.mp (by rw [hunit]; norm_num)
  rintro y ⟨z, hz, rfl⟩
  let Z := (z - F.w i) / ((F.s i : ℂ) * (F.w i / (α : ℂ)))
  have hz' : ‖z - F.w i‖ < F.s i / 2 := by
    simpa only [Specs.YeChenExp.LCompetition.competitionBall, Specs.YeChenExp.Base.disk,
      Metric.mem_ball, dist_eq_norm] using hz
  refine ⟨Z, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [Z]
    rw [norm_div, norm_mul, hunit, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact (div_lt_iff₀ hs).2 (by linarith) |>.le
  · unfold competitionChart Specs.YeChenExp.LCompetition.competitionChart
    unfold Specs.YeChenExp.LRecordChart.recordChart
    congr 1
    have hw0 : F.w i / (α : ℂ) ≠ 0 := norm_pos_iff.mp (by rw [hunit]; norm_num)
    have h := recordChart_rightInverse 1 (F.s i) (F.w i) (F.w i / (α : ℂ))
      one_ne_zero hs.ne' hw0 z
    simpa [Specs.YeChenExp.LRecordChart.recordChart, Specs.YeChenExp.LRecordChart.recordChartInv,
      Z] using h

open Specs.YeChenExp.CAnnulus (AnnulusChartOn)
open private recordChart_avoidsRectangles from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L242

private theorem orientedRecordDisk_includes_chart_ball_and_avoids_zero
    {ι : Type} {l : Ultrafilter ι} {c : ℂ} {α a b L R : ℝ}
    {r s : ι → ℝ} {w : ι → ℂ} {p q : ι → ℕ} {U V : ι → Set ℂ}
    (hc : c ≠ 0) (hα : 0 < α) (hL : L ≤ -3) (hR : 3 ≤ R)
    (hs : Tendsto s l.toFilter (𝓝 0))
    (hsize : ∀ᶠ k in l.toFilter, 0 < r k ∧ 0 < s k ∧ ‖w k‖ = α) :
    let C := fun k => recordChart (r k) (s k) (w k) (w k / (α : ℂ))
    ReturnData l (Specs.YeChenExp.Exp.f c) univ C p q a b →
    RecordAnnulusOn l (Specs.YeChenExp.Exp.f c) C p q a b L R 1 U V →
    ∀ᶠ k in l.toFilter,
      let Φ := annulusPhi (Specs.YeChenExp.Exp.f c) (C k) (U k) (V k) (p k) (q k) a b
      C k '' Metric.closedBall 0 (1 / 2) ⊆ annulusInnerDisk Φ (-1) ∧
        0 ∉ closure (annulusInnerDisk Φ (-1)) := by
  intro C hData hAnn
  have hx : (-1 : ℝ) ∈ Ioo L R := ⟨by linarith, by linarith⟩
  have hcoord : ∀ᶠ k in l.toFilter, 0 < r k ∧ 0 < s k ∧ ‖w k‖ = α ∧
      w k / (α : ℂ) = (↑(1 : ℝ) : ℂ) * (w k / (α : ℂ)) :=
    hsize.mono fun k hk => ⟨hk.1, hk.2.1, hk.2.2, by simp⟩
  have hEx := (annulus_exclusion hc hData
    ⟨by linarith, subset_univ _⟩ hx
    (recordChart_avoidsRectangles hα (Or.inl rfl) hs hcoord)
    (hAnn.1.mono fun _ hk => hk.1) (hAnn.2 _ hx)).1 rfl
  filter_upwards [hEx, hAnn.2 (-1) hx (-1 / 2) (1 / 2) (by linarith)
    (by norm_num) (by linarith) (1 / 2) (by norm_num) (1 / 2) (by norm_num)] with k hex hC
  refine ⟨?_, hex⟩
  rintro y ⟨z, hz, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have him := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  have hz' : z ∈ returnRectangle (-1 / 2) (1 / 2) (-(1 / 2)) (1 / 2) := ⟨⟨by linarith [hre.1], hre.2⟩, him⟩
  have hmem := (hC 0).2.2 z hz' (by simp only [one_mul]; linarith [hre.1])
  simpa [Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
    Specs.YeChenExp.CAnnulusDef.annulusTime] using hmem

private theorem annulusPhi_congr_transitions {f C : ℂ → ℂ}
    {U V U' V' : Set ℂ} {p q : ℕ} {a b x : ℝ}
    (h : ∀ j : ℤ, annulusTransition f C U V p q j x = annulusTransition f C U' V' p q j x)
    (y : AddCircle (returnHeight p q a b)) :
    annulusPhi f C U V p q a b x y = annulusPhi f C U' V' p q a b x y := by
  classical
  unfold annulusPhi Specs.YeChenExp.CAnnulusDef.annulusPhi
  dsimp only
  by_cases hH : 0 < returnHeight p q a b
  · simp only [dite_eq_left hH]
    split
    · simp only [Specs.YeChenExp.CAnnulusDef.annulusSliceMap,
        Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate, ← h]
    · rfl
  · simp only [dite_eq_right hH]

open private height_cells_finite baseHeight_strictMono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusBaseHeight_full from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem annulusCylinder_rescale {f C : ℂ → ℂ}
    {U V : Set ℂ} {p q : ℕ} {a b a' b' L R : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hcont : ∀ j : ℤ, ContinuousOn (fun z : ℝ × ℝ =>
      annulusSliceMap f C U V p q a b j z.1 z.2)
      (Icc L R ×ˢ Icc 0 (annulusSliceHeight p q a b j)))
    (hseam : ∀ j : ℤ, ∀ x ∈ Icc L R,
      annulusSliceMap f C U V p q a b j x (annulusSliceHeight p q a b j) =
        annulusSliceMap f C U V p q a b (j + 1) x 0)
    (hemb : Topology.IsEmbedding (annulusCylinderMap (annulusPhi f C U V p q a b) L R)) :
    Topology.IsEmbedding (annulusCylinderMap (annulusPhi f C U V p q a' b') L R) := by
  let ell := annulusSliceHeight p q a b
  let ell' := annulusSliceHeight p q a' b'
  let B := annulusBaseHeight p q a b
  let B' := annulusBaseHeight p q a' b'
  have hpos (j : ℤ) : 0 < ell j ∧ 0 < ell' j := by
    unfold ell ell' annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
    split <;> constructor <;> assumption
  have hslice (j : ℤ) (x v : ℝ) :
      annulusSliceMap f C U V p q a' b' j x v =
        annulusSliceMap f C U V p q a b j x (v / ell' j * ell j) := by
    have hr := annulusSliceMap_rescale (f := f) (chart := C) (U := U) (V := V)
      (p := p) (q := q) ha hb ha' hb' j x (v / ell' j)
    change annulusSliceMap f C U V p q a' b' j x (v / ell' j * ell' j) = _ at hr
    rwa [div_mul_cancel₀ _ (hpos j).2.ne'] at hr
  have hcont' (j : ℤ) : ContinuousOn (fun z : ℝ × ℝ =>
      annulusSliceMap f C U V p q a' b' j z.1 z.2)
      (Icc L R ×ˢ Icc 0 (ell' j)) := by
    simp only [hslice]
    have h : Continuous (fun z : ℝ × ℝ => (z.1, z.2 / ell' j * ell j)) := by fun_prop
    refine (hcont j).comp h.continuousOn ?_
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    exact ⟨hx, mul_nonneg (div_nonneg hv.1 (hpos j).2.le) (hpos j).1.le,
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ (hpos j).2).2 (by simpa using hv.2))
        (hpos j).1.le).trans_eq (one_mul _)⟩
  have hseam' (j : ℤ) (x : ℝ) (hx : x ∈ Icc L R) :
      annulusSliceMap f C U V p q a' b' j x (ell' j) =
        annulusSliceMap f C U V p q a' b' (j + 1) x 0 := by
    rw [hslice, hslice, div_self (hpos j).2.ne', one_mul, zero_div, zero_mul]
    exact hseam j x hx
  obtain ⟨hC, hΦ'⟩ := annulusGlue hp hq ha' hb' hcont' hseam'
  have hΦ := (annulusGlue hp hq ha hb hcont hseam).2
  obtain ⟨hH, hcells⟩ := height_cells_finite hp hq ha hb
  have hcells' := (height_cells_finite hp hq ha' hb').2
  let : Fact (0 < returnHeight p q a b) := ⟨hH⟩
  let : Fact (0 < returnHeight p q a' b') := ⟨(height_cells_finite hp hq ha' hb').1⟩
  refine (hC.isClosedEmbedding ?_).isEmbedding
  rintro ⟨x, y⟩ ⟨z, w⟩ he
  obtain ⟨j, v, hj, hv, rfl⟩ := hcells' y
  obtain ⟨k, u, hk, hu, rfl⟩ := hcells' w
  let v₀ := v / ell' j * ell j
  let u₀ := u / ell' k * ell k
  have hscaled (j : ℤ) (v : ℝ) (hv : v ∈ Ico 0 (ell' j)) :
      v / ell' j * ell j ∈ Ico 0 (ell j) := by
    refine ⟨mul_nonneg (div_nonneg hv.1 (hpos j).2.le) (hpos j).1.le, ?_⟩
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right ((div_lt_one (hpos j).2).2 hv.2) (hpos j).1
  have hv₀ : v₀ ∈ Ico 0 (ell j) := hscaled j v hv
  have hu₀ : u₀ ∈ Ico 0 (ell k) := hscaled k u hu
  have he₀ : annulusCylinderMap (annulusPhi f C U V p q a b) L R
      (x, ↑(B j + v₀)) = annulusCylinderMap (annulusPhi f C U V p q a b) L R
        (z, ↑(B k + u₀)) := by
    change annulusPhi f C U V p q a b x (↑(B j + v₀)) =
      annulusPhi f C U V p q a b z (↑(B k + u₀))
    change annulusPhi f C U V p q a' b' x (↑(B' j + v)) =
      annulusPhi f C U V p q a' b' z (↑(B' k + u)) at he
    exact (hΦ j _ x.2 _ (Ico_subset_Icc_self hv₀)).trans
      ((hslice _ _ _).symm.trans
        ((hΦ' j _ x.2 _ (Ico_subset_Icc_self hv)).symm.trans
          (he.trans ((hΦ' k _ z.2 _ (Ico_subset_Icc_self hu)).trans
            ((hslice _ _ _).trans (hΦ k _ z.2 _ (Ico_subset_Icc_self hu₀)).symm)))))
  have hepair := hemb.injective he₀
  have hxz : x = z := congrArg Prod.fst hepair
  have hyw : (↑(B j + v₀) : AddCircle (returnHeight p q a b)) = ↑(B k + u₀) :=
    congrArg Prod.snd hepair
  have hmono : StrictMono B := baseHeight_strictMono ha hb
  have hcell (j : ℕ) (v : ℝ) (hv : v ∈ Ico 0 (ell j)) :
      B j + v ∈ Ico (B j) (B ((j : ℤ) + 1)) := by
    refine ⟨le_add_of_nonneg_right hv.1, ?_⟩
    have hB := annulusBaseHeight_succ p q a b (j : ℤ)
    change B ((j : ℤ) + 1) - B j = ell j at hB
    linarith [hv.2]
  have hIco (j : ℕ) (hj : j < returnSliceCount p q) (v : ℝ) (hv : v ∈ Ico 0 (ell j)) :
      B j + v ∈ Ico 0 (0 + returnHeight p q a b) := by
    have hB0 : B 0 = 0 := annulusBaseHeight_zero p q a b
    have hBL : B (returnSliceCount p q : ℤ) = returnHeight p q a b :=
      annulusBaseHeight_full hp hq a b
    rw [zero_add, ← hB0, ← hBL]
    have hcellj := hcell j v hv
    exact ⟨(hmono.monotone (by exact_mod_cast (Nat.zero_le j))).trans hcellj.1,
      hcellj.2.trans_le (hmono.monotone (by exact_mod_cast (Nat.succ_le_of_lt hj)))⟩
  have hreal : B j + v₀ = B k + u₀ := by
    have hh := congrArg (AddCircle.equivIco (returnHeight p q a b) 0) hyw
    rw [AddCircle.equivIco_coe_eq (hIco j hj v₀ hv₀),
      AddCircle.equivIco_coe_eq (hIco k hk u₀ hu₀)] at hh
    exact congrArg Subtype.val hh
  have hjk : j = k := by
    have hl := hcell j v₀ hv₀
    have hr := hcell k u₀ hu₀
    rcases lt_trichotomy j k with lt | eq | gt
    · exact ((hl.2.trans_le (hmono.monotone (by exact_mod_cast (Nat.succ_le_of_lt lt)))).not_ge
        (hreal ▸ hr.1)).elim
    · exact eq
    · exact ((hr.2.trans_le (hmono.monotone (by exact_mod_cast (Nat.succ_le_of_lt gt)))).not_ge
        (hreal.symm ▸ hl.1)).elim
  subst k
  have hscaled_eq : v₀ = u₀ := add_left_cancel hreal
  have hvu : v = u := by
    have heq : v / ell' j = u / ell' j :=
      mul_right_cancel₀ (hpos j).1.ne' hscaled_eq
    exact (div_left_inj' (hpos j).2.ne').mp heq
  simp only [hxz, hvu]

open Specs.YeChenExp.CDepth (SectionDepthBounds)
open Specs.YeChenExp.CDepthDef (depth)

private theorem depthBounds_change_lengths {ι : Type} {l : Filter ι}
    {f : ℂ → ℂ} {C : ι → ℂ → ℂ} {U V : ι → Set ℂ} {p q : ι → ℕ}
    {a b X Y σ : ℝ} {a' b' : ι → ℝ} {φ : ι → ℂ → ℂ}
    (hpq : ∀ᶠ k in l, 0 < p k ∧ 0 < q k) (ha : 0 < a) (hb : 0 < b)
    (hab' : ∀ᶠ k in l, 0 < a' k ∧ 0 < b' k)
    (ha' : Tendsto a' l (𝓝 a)) (hb' : Tendsto b' l (𝓝 b))
    (h : ∀ ε > (0 : ℝ), ∀ᶠ k in l,
      SectionDepthBounds (annulusPhi f (C k) (U k) (V k) (p k) (q k) a b)
        (φ k) X Y σ ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ k in l,
      SectionDepthBounds (annulusPhi f (C k) (U k) (V k) (p k) (q k) (a' k) (b' k))
        (φ k) X Y σ ε := by
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by positivity
  let H := fun k => returnHeight (p k) (q k) a b
  let H' := fun k => returnHeight (p k) (q k) (a' k) (b' k)
  let g := fun k => H' k / H k
  have hg : Tendsto g l (𝓝 1) := returnHeight_ratio_tendsto hpq ha hb ha' hb'
  have hl : ∀ᶠ k in l, σ * (Y - X) - ε < g k * (σ * (Y - X) - δ) := by
    have ht : Tendsto (fun k => g k * (σ * (Y - X) - δ)) l (𝓝 (σ * (Y - X) - δ)) := by
      simpa only [one_mul] using hg.mul (tendsto_const_nhds (x := σ * (Y - X) - δ))
    exact ht.eventually_const_lt (by dsimp [δ]; linarith)
  have hu : ∀ᶠ k in l, g k * (σ * (Y - X) + δ) < σ * (Y - X) + ε := by
    have ht : Tendsto (fun k => g k * (σ * (Y - X) + δ)) l (𝓝 (σ * (Y - X) + δ)) := by
      simpa only [one_mul] using hg.mul (tendsto_const_nhds (x := σ * (Y - X) + δ))
    exact ht.eventually_lt_const (by dsimp [δ]; linarith)
  filter_upwards [hpq, hab', h δ hδ, hl, hu] with k hk hk' hbounds hlow hupp
  have hheight (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      0 < returnHeight (p k) (q k) u v := by
    apply div_pos
    · exact add_pos (mul_pos (Nat.cast_pos.mpr hk.2) hu) (mul_pos (Nat.cast_pos.mpr hk.1) hv)
    · exact Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hk.1)
  have hgk : 0 ≤ g k := (div_pos (hheight _ _ hk'.1 hk'.2) (hheight _ _ ha hb)).le
  let Φ := annulusPhi f (C k) (U k) (V k) (p k) (q k) a b
  let Φ' := annulusPhi f (C k) (U k) (V k) (p k) (q k) (a' k) (b' k)
  have heq (x : ℝ) := annulusCrossSection_rescale (f := f) (chart := C k)
    (U := U k) (V := V k) hk.1 hk.2 ha hb hk'.1 hk'.2 x
  change SectionDepthBounds Φ' (φ k) X Y σ ε
  unfold SectionDepthBounds at hbounds ⊢
  dsimp only at hbounds ⊢
  rw [(heq X).2, (heq Y).2, (heq Y).1]
  have hr (z : ℂ) : depth (annulusInnerDisk Φ X) (φ k) (H' k) z =
      ENNReal.ofReal (g k) * depth (annulusInnerDisk Φ X) (φ k) (H k) z :=
    depth_rescale (hheight _ _ ha hb) (hheight _ _ hk'.1 hk'.2) z
  let d := depth (annulusInnerDisk Φ X) (φ k) (H k)
  have lower {z} (hz : ENNReal.ofReal (σ * (Y - X) - δ) ≤ d z) :
      ENNReal.ofReal (σ * (Y - X) - ε) ≤ depth (annulusInnerDisk Φ X) (φ k) (H' k) z := by
    rw [hr]
    exact (ENNReal.ofReal_le_ofReal hlow.le).trans
      (by rw [ENNReal.ofReal_mul hgk]; gcongr)
  have upper {z} (hz : d z ≤ ENNReal.ofReal (σ * (Y - X) + δ)) :
      depth (annulusInnerDisk Φ X) (φ k) (H' k) z ≤ ENNReal.ofReal (σ * (Y - X) + ε) := by
    rw [hr]
    exact (show ENNReal.ofReal (g k) * d z ≤
      ENNReal.ofReal (g k) * ENNReal.ofReal (σ * (Y - X) + δ) by gcongr).trans
      (by rw [← ENNReal.ofReal_mul hgk]; exact ENNReal.ofReal_le_ofReal hupp.le)
  exact ⟨fun z hz => ⟨lower (hbounds.1 z hz).1, upper (hbounds.1 z hz).2⟩,
    fun z hz => lower (hbounds.2.1 z hz), fun z hz => upper (hbounds.2.2 z hz)⟩
open Specs.YeChenExp.CDepth (annulusDepthRotations_type)

open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open private projectedReturnData eventual_rect_transitions projected_annulus_agrees
  annulusNestingOn_congr_sections section_domain from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
open private rectangle_compact rectangle_convex from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private annulusPhi_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L242

/-- Cylinder continuity on the projected chart identifies its existential
branch choices with the local transitions on the exhausting rectangles. -/
private theorem projected_sections_agree
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {C ρ : ι → ℂ → ℂ}
    {p q : ι → ℕ} {a b L R σ : ℝ} {K U V : ι → Set ℂ}
    (hData : ReturnData l f univ C p q a b) (hLR : L ≤ R)
    (hρ : ∀ i, Convex ℝ (K i) ∧ MapsTo (ρ i) univ (K i) ∧ EqOn (ρ i) id (K i) ∧
      ∀ z w, w ∈ interior (K i) → ρ i z = w → z = w)
    (hex : ∀ S : Set ℂ, IsCompact S → S ⊆ returnStrip univ →
      ∀ᶠ i in l.toFilter, S ⊆ interior (K i))
    (hcont : ∀ᶠ i in l.toFilter, Continuous (C i ∘ ρ i) ∧
      ∀ u ≤ returnTime (p i) (q i), InjOn ((f^[u]) ∘ C i) (K i))
    (hn : ∀ᶠ i in l.toFilter, AnnulusNestingOn
      (annulusPhi f (C i ∘ ρ i) (U i) (V i) (p i) (q i) a b) id L R σ) :
    ∀ᶠ i in l.toFilter, EqOn
      (annulusPhi f (C i ∘ ρ i) (U i) (V i) (p i) (q i) a b)
      (annulusPhi f (C i) (K i) (K i) (p i) (q i) a b) (Icc L R) := by
  have ⟨hf, _, _, _, _, ha, hb, hpos, _, _, _, _⟩ := hData
  have hT := eventual_rect_transitions hData ⟨hLR, subset_univ _⟩ hex
    (hcont.mono fun _ hi => hi.2) 1 zero_lt_one
  filter_upwards [hpos, hcont, hn, hT] with i hi hc hni ht
  exact projected_annulus_agrees hi.1 hi.2 ha hb (hρ i).1 (hρ i).2.1 (hρ i).2.2.1
    (hρ i).2.2.2 hc.2 hf.continuous hc.1 hni.1.continuous
    (fun x hx j => ⟨(ht x hx j).1, (ht x hx j).2.1, (ht x hx j).2.2.1⟩)

/-- Local chart coverage and the section graph transfer through the projection
on every fixed rectangle where it is the identity. -/
private theorem annulusChartOn_congr
    {H L R σ x s t B M ε : ℝ} {Φ Φ' : ℝ → AddCircle H → ℂ}
    {Ξ Ξ' : ℂ → ℂ}
    (hΦ : EqOn Φ Φ' (Icc L R)) (hx : x ∈ Ioo L R)
    (hΞ : EqOn Ξ Ξ' (returnRectangle (min s (x - ε)) (max t (x + ε)) (-M) M))
    (h : AnnulusChartOn Φ id Ξ B L R σ x s t M ε) :
    AnnulusChartOn Φ' id Ξ' B L R σ x s t M ε := by
  have hin : returnRectangle s t (-M) M ⊆
      returnRectangle (min s (x - ε)) (max t (x + ε)) (-M) M :=
    fun _ z => ⟨⟨(min_le_left ..).trans z.1.1, z.1.2.trans (le_max_left ..)⟩, z.2⟩
  have he := hΦ (Ioo_subset_Icc_self hx)
  obtain ⟨hcov, ⟨g, hgc, hg, hsmooth, hsection⟩, hinward⟩ := h
  refine ⟨?_, ⟨g, hgc, ?_, hsmooth, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨X, Y, hX, hXz, hYz, heq⟩ := hcov z hz
    refine ⟨X, Y, hX, hXz, hYz, ?_⟩
    simpa only [id_eq, ← hΦ (Ioo_subset_Icc_self hX), ← hΞ (hin hz)] using heq
  · intro y hy
    obtain ⟨hgy, hmem⟩ := hg y hy
    have hz : (⟨g y, y⟩ : ℂ) ∈
        returnRectangle (min s (x - ε)) (max t (x + ε)) (-M) M := by
      have hh := abs_lt.mp hgy
      exact ⟨⟨(min_le_right ..).trans (by change x - ε ≤ g y; linarith [hh.1]),
        (by linarith [hh.2] : g y ≤ x + ε).trans (le_max_right ..)⟩, hy⟩
    refine ⟨hgy, ?_⟩
    simpa only [id_eq, ← hΞ hz, annulusCrossSection, Specs.YeChenExp.CAnnulusDef.annulusCrossSection,
      ← he] using hmem
  · intro z hz
    simpa only [id_eq, ← hΞ (hin hz), annulusCrossSection,
      Specs.YeChenExp.CAnnulusDef.annulusCrossSection, ← he] using hsection z hz
  · intro z hz hm
    simpa only [id_eq, image_id, ← hΞ (hin hz), annulusInnerDisk,
      Specs.YeChenExp.CAnnulusDef.annulusInnerDisk, Specs.YeChenExp.CAnnulusDef.annulusCrossSection,
      ← he] using hinward z hz hm


open private transitions_for_rect from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
open private annulusSliceHeight_pos from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

/-- On a fixed real interval the canonical rectangle and the global affine
chart give the same transitions, via the genuine local return branches. -/
private theorem rectangle_global_transitions
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {C : ι → ℂ → ℂ}
    {p q : ι → ℕ} {a b L R : ℝ} {K : ι → Set ℂ}
    (hData : ReturnData l f univ C p q a b)
    (hex : ∀ S : Set ℂ, IsCompact S → S ⊆ returnStrip univ →
      ∀ᶠ i in l.toFilter, S ⊆ interior (K i))
    (hglobal : ∀ᶠ i in l.toFilter, Injective (C i))
    (hlocal : ∀ᶠ i in l.toFilter, InjOn ((f^[q i]) ∘ C i) (K i)) :
    ∀ᶠ i in l.toFilter,
      let T := annulusTransition f (C i) univ (K i) (p i) (q i)
      (∀ j : ℤ, ContinuousOn (fun x : ℝ => T j (x : ℂ)) (Icc L R)) ∧
      ∀ x ∈ Icc L R, ∀ j : ℤ,
        T j (x : ℂ) = annulusTransition f (C i) (K i) (K i) (p i) (q i) j (x : ℂ) := by
  let J := Complex.ofReal '' Icc L R
  have hJ : IsCompact J := isCompact_Icc.image Complex.continuous_ofReal
  have hJu : J ⊆ returnStrip univ := fun _ _ => trivial
  obtain ⟨W, U, V, hWo, hJW, _, hbranch, hconv, _⟩ := annulusReturnBranches hData J hJ hJu
  let P := fun i => returnMap f (C i) (U i) (p i)
  let Q := fun i => annulusBackwardReturn f (C i) (U i) (V i) (q i)
  let S := returnRectangle (L - 1) (R + 1) (min 0 (min a b) - 1) (max 0 (max a b) + 1)
  have hS := hex S (rectangle_compact ..) (fun _ _ => trivial)
  have hp := Metric.tendstoUniformlyOn_iff.mp ((hconv 0).1 hJ hJW).2 1 zero_lt_one
  have hq := Metric.tendstoUniformlyOn_iff.mp ((hconv 0).2 hJ hJW).2 1 zero_lt_one
  filter_upwards [hS, hglobal, hlocal, hbranch, hp, hq] with i hiS hiC hiQ hib hip hiq
  have hmem (x : ℝ) (hx : x ∈ Icc L R) (d : ℝ)
      (hd₁ : min 0 (min a b) ≤ d) (hd₂ : d ≤ max 0 (max a b)) (z : ℂ)
      (hz : dist ((x : ℂ) + (d : ℂ) * Complex.I) z < 1) : z ∈ K i := by
    apply interior_subset
    apply hiS
    rw [dist_eq_norm] at hz
    have hre := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz)
    have him := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at hre him
    exact ⟨⟨by linarith [hre.2, hx.1], by linarith [hre.1, hx.2]⟩,
      ⟨by linarith [him.2], by linarith [him.1]⟩⟩
  have htrans (x : ℝ) (hx : x ∈ Icc L R) :
      returnMap f (C i) univ (p i) (x : ℂ) = P i x ∧
      annulusBackwardReturn f (C i) univ (K i) (q i) (x : ℂ) = Q i x ∧
      returnMap f (C i) (K i) (p i) (x : ℂ) = P i x ∧
      annulusBackwardReturn f (C i) (K i) (K i) (q i) (x : ℂ) = Q i x := by
    have hj : (x : ℂ) ∈ J := ⟨x, hx, rfl⟩
    have hxW := hJW hj
    have hxK := hmem x hx 0 (min_le_left ..) (le_max_left ..) x (by simp)
    have hpK := hmem x hx a ((min_le_right ..).trans (min_le_left ..))
      ((le_max_left ..).trans (le_max_right ..)) (P i x) (by simpa [P] using hip x hj)
    have hqK := hmem x hx b ((min_le_right ..).trans (min_le_right ..))
      ((le_max_right ..).trans (le_max_right ..)) (Q i x) (by simpa [Q] using hiq x hj)
    have hpEq := (returnMap_spec (hib.2.2.2.2.1 hxW)).2
    have hxQ : (x : ℂ) ∈ returnMap f (C i) (U i) (q i) ''
          (V i ∩ returnMapDomain f (C i) (U i) (q i)) := by
      obtain ⟨z, hz, he⟩ := hib.2.2.2.2.2.1 hxW
      exact ⟨z, ⟨hz, hib.2.2.1 hz⟩, he⟩
    have hqEq := (annulusBackwardReturn_spec hxQ).2
    obtain ⟨hpr, hqr, _, _⟩ := transitions_for_rect hiC.injOn hiQ hxK hpK hqK hpEq hqEq
    have hxp := returnMap_eq_of_eq hiC.injOn (mem_univ (P i x)) hpEq
    have hxq : (x : ℂ) ∈ returnMap f (C i) univ (q i) ''
        (K i ∩ returnMapDomain f (C i) univ (q i)) :=
      ⟨Q i x, ⟨hqK, mem_univ _, x, mem_univ _, hqEq.symm⟩,
        returnMap_eq_of_eq hiC.injOn (mem_univ _) hqEq.symm⟩
    obtain ⟨hm, he⟩ := annulusBackwardReturn_spec hxq
    exact ⟨hxp, hiQ hm.1 hqK (he.trans hqEq.symm), hpr, hqr⟩
  refine ⟨fun j => ?_, fun x hx j => ?_⟩
  · unfold annulusTransition Specs.YeChenExp.CAnnulusDef.annulusTransition
    split
    · refine (show ContinuousOn (fun x : ℝ => P i x) (Icc L R) from ?_).congr
          (fun x hx => (htrans x hx).1)
      exact (show ContinuousOn (P i) W from fun y hy =>
        (hib.2.2.2.2.2.2.1.2 _ hy).continuousAt.continuousWithinAt).comp
        Complex.continuous_ofReal.continuousOn (fun x hx => hJW ⟨x, hx, rfl⟩)
    · refine (show ContinuousOn (fun x : ℝ => Q i x) (Icc L R) from ?_).congr
          (fun x hx => (htrans x hx).2.1)
      exact (show ContinuousOn (Q i) W from fun y hy =>
        (hib.2.2.2.2.2.2.2.2 _ hy).continuousAt.continuousWithinAt).comp
        Complex.continuous_ofReal.continuousOn (fun x hx => hJW ⟨x, hx, rfl⟩)
  · unfold annulusTransition Specs.YeChenExp.CAnnulusDef.annulusTransition
    split
    · exact (htrans x hx).1.trans (htrans x hx).2.2.1.symm
    · exact (htrans x hx).2.1.trans (htrans x hx).2.2.2.symm


open private recordAnnulus_exists from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L242
open private section_sides from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

/-- The canonical rectangle branches carry the record annulus on each fixed
interval. Both its parametrization and its chart estimates transfer. -/
private theorem rectangle_record_annulus
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {C ρ : ι → ℂ → ℂ}
    {p q : ι → ℕ} {a b L R : ℝ} {K : ι → Set ℂ}
    (hData : ReturnData l f univ C p q a b)
    (hproject : ReturnData l f univ (fun i => C i ∘ ρ i) p q a b) (hLR : L < R)
    (hρ : ∀ i, Convex ℝ (K i) ∧ MapsTo (ρ i) univ (K i) ∧ EqOn (ρ i) id (K i) ∧
      ∀ z w, w ∈ interior (K i) → ρ i z = w → z = w)
    (hex : ∀ S : Set ℂ, IsCompact S → S ⊆ returnStrip univ →
      ∀ᶠ i in l.toFilter, S ⊆ interior (K i))
    (hcont : ∀ᶠ i in l.toFilter, Continuous (C i ∘ ρ i) ∧
      ∀ u ≤ returnTime (p i) (q i), InjOn ((f^[u]) ∘ C i) (K i)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ RecordAnnulusOn l f C p q a b L R σ K K := by
  obtain ⟨U, V, σ, hσ, hAnn⟩ := recordAnnulus_exists hproject hLR.le
  have hagree := projected_sections_agree hData hLR.le hρ hex hcont (hAnn.1.mono fun _ h => h.1)
  have ⟨_, _, _, _, _, ha, hb, htimes, _, _, _, _⟩ := hData
  refine ⟨σ, hσ, ?_, ?_⟩
  · filter_upwards [hAnn.1, hagree, htimes] with i hn he hi
    exact ⟨annulusNestingOn_congr_sections he hn.1,
      fun x _ => annulusPhi_zero hi.1 hi.2 ha hb x⟩
  · intro x hx s t hs hst ht M hM ε hε
    let S := returnRectangle (min s (x - ε)) (max t (x + ε)) (-M) M
    filter_upwards [hAnn.2 x hx s t hs hst ht M hM ε hε, hagree,
      hex S (rectangle_compact ..) (fun _ _ => trivial)] with i hn he hS j
    apply annulusChartOn_congr he hx _ (hn j)
    intro z hz
    have hz' := (hρ i).2.2.1 (interior_subset (hS hz))
    change (f^[annulusTime (p i) (q i) j]) (C i (ρ i z)) = _
    rw [hz']
    rfl

/-- The inward signs of two descriptions of the same embedded sections agree. -/
private theorem same_inward_sign {H : ℝ} {Φ : ℝ → AddCircle H → ℂ} {σ : ℝ}
    (hH : 0 < H) (hσ : σ = 1 ∨ σ = -1)
    (hplus : AnnulusNestingOn Φ id (-3) 3 1)
    (hn : AnnulusNestingOn Φ id (-3) 3 σ) : σ = 1 := by
  rcases hσ with h | rfl
  · exact h
  have h₁ : (-3 : ℝ) ∈ Icc (-3) 3 := by norm_num
  have h₂ : (3 : ℝ) ∈ Icc (-3) 3 := by norm_num
  have hp := (hplus.2.2.2 _ h₁ _ h₂ (by norm_num)).1.2 _ h₁ _ h₂ (by norm_num)
  have hm := (hn.2.2.2 _ h₁ _ h₂ (by norm_num)).1.2 _ h₂ _ h₁ (by norm_num)
  obtain ⟨κ, hκ⟩ := hn.2.1 _ h₁
  obtain ⟨_, _, hside⟩ := section_sides hH hκ
  have he : frontier (annulusInnerDisk Φ (-3)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hmem := hm (frontier_subset_closure hz)
    have : z ∈ annulusInnerDisk Φ (-3) := hp (subset_closure hmem)
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hside.open_inside) hz this
  rw [hside.frontier_inside] at he
  exact ((range_nonempty κ.curve).ne_empty he).elim


private theorem oriented_rectangle_depth
    (depthRotations : annulusDepthRotations_type)
    {ι : Type} {l : Ultrafilter ι} {c : ℂ} {α a b : ℝ}
    {r s : ι → ℝ} {w : ι → ℂ} {p q : ι → ℕ}
    (hc : c ≠ 0) (hα : 0 < α) (hs : Tendsto s l.toFilter (𝓝 0))
    (hsize : ∀ᶠ i in l.toFilter, 0 < r i ∧ 0 < s i ∧ ‖w i‖ = α)
    (hmod : ∀ δ > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ t ≤ returnTime (p i) (q i),
      r i * (α - δ * s i) ≤ ‖(Specs.YeChenExp.Exp.f c)^[t] ((r i : ℂ) * w i)‖) :
    let f := Specs.YeChenExp.Exp.f c
    let C := fun i => recordChart (r i) (s i) (w i) (w i / (α : ℂ))
    ReturnData l f univ C p q a b →
    ∃ (K : ι → Set ℂ) (z : ι → ℂ),
      let Φ := fun i => annulusPhi f (C i) univ (K i) (p i) (q i) a b
      let D := fun i => annulusInnerDisk (Φ i)
      let ψ := fun i => (Specs.YeChenExp.Geometry.normalizedRiemannPair (D i (-1)) (z i)).1
      let φ := fun i => (Specs.YeChenExp.Geometry.normalizedRiemannPair (D i (-1)) (z i)).2
      (∀ᶠ i in l.toFilter, C i '' Metric.closedBall 0 (1 / 2) ⊆ D i (-1) ∧
        0 ∉ closure (D i (-1)) ∧ IsAnnulusRiemannCoordinate (D i (-1)) (z i) (φ i) (ψ i)) ∧
      (∀ L R : ℝ, L ≤ -3 → 3 ≤ R → ∀ᶠ i in l.toFilter,
        AnnulusNestingOn (Φ i) id L R 1) ∧
      (∀ X ≥ (-1 : ℝ), ∀ᶠ i in l.toFilter,
        z i ∈ D i X ∧ (f^[p i]) (z i) = z i ∧ (f^[returnGCD (p i) (q i)]) (z i) = z i ∧
          ∀ y ∈ D i X, (f^[p i]) y = y → y = z i) ∧
      (∀ L R : ℝ, L ≤ -3 → 3 ≤ R → ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
        let T := annulusTransition f (C i) univ (K i) (p i) (q i)
        (∀ j : ℤ, ContinuousOn (fun x : ℝ => T j (x : ℂ)) (Icc L R)) ∧
        ∀ x ∈ Icc L R, ∀ j : ℤ, annulusIterateChart f (C i) (p i) (q i) j (T j x) =
          annulusIterateChart f (C i) (p i) (q i) (j + 1) x ∧
          ‖T j x - ((x : ℂ) + (annulusSliceHeight (p i) (q i) a b j : ℂ) * Complex.I)‖ < ε) ∧
      ∀ X > (-1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
        SectionDepthBounds (Φ i) (φ i) (-1) X 1 ε := by
  intro f C hData
  obtain ⟨K, ρ, hρ, hex, hcont, hproject⟩ := projectedReturnData hData
  obtain ⟨U, V, σ, z, hσ, hn, hcenter, hdepth⟩ := depthRotations hproject (mem_univ (-1))
  have ⟨hf, _, _, _, _, ha, hb, htimes, _, _, _, _⟩ := hData
  let Φ₀ i := annulusPhi f (C i ∘ ρ i) (U i) (V i) (p i) (q i) a b
  let Φ₁ i := annulusPhi f (C i) (K i) (K i) (p i) (q i) a b
  let Φ i := annulusPhi f (C i) univ (K i) (p i) (q i) a b
  let D i := annulusInnerDisk (Φ i)
  have hcoord : ∀ᶠ i in l.toFilter, 0 < r i ∧ 0 < s i ∧ ‖w i‖ = α ∧
      w i / (α : ℂ) = (↑(1 : ℝ) : ℂ) * (w i / (α : ℂ)) :=
    hsize.mono fun i hi => ⟨hi.1, hi.2.1, hi.2.2, by simp⟩
  have hRec (L R : ℝ) (hL : L ≤ -3) (hR : 3 ≤ R) :
      RecordAnnulusOn l f C p q a b L R 1 K K := by
    obtain ⟨τ, hτ, hAnn⟩ := rectangle_record_annulus (L := L) (R := R) hData hproject (by linarith) hρ hex hcont
    have he := recordAnnulusOrientation l c α 1 r s w (fun i => w i / (α : ℂ))
      p q a b L R τ K K hc hα (Or.inl rfl) (by linarith) (by linarith) hτ hs hcoord hmod hData hAnn
    rwa [he] at hAnn
  have hσeq : σ = 1 := by
    have hJ : IsAnnulusInterval (univ : Set ℝ) (-3) 3 := ⟨by norm_num, subset_univ _⟩
    have hn' := hn (-3) 3 hJ
    have he := projected_sections_agree hData hJ.1 hρ hex hcont hn'
    obtain ⟨i, hi, hN, heq, hP⟩ :=
      (htimes.and (hn'.and (he.and ((hRec (-3) 3 le_rfl le_rfl).1)))).exists
    exact same_inward_sign (height_cells_finite hi.1 hi.2 ha hb).1 hσ hP.1
      (annulusNestingOn_congr_sections heq hN)
  subst σ
  have hglobal : ∀ᶠ i in l.toFilter, Injective (C i) := by
    filter_upwards [hsize] with i hi
    have hw : w i / (α : ℂ) ≠ 0 :=
      div_ne_zero (norm_pos_iff.mp (hi.2.2 ▸ hα)) (Complex.ofReal_ne_zero.mpr hα.ne')
    exact (recordChart_leftInverse _ _ _ _ hi.1.ne' hi.2.1.ne' hw).injective
  have ht (L R : ℝ) :=
    rectangle_global_transitions (L := L) (R := R) hData hex hglobal
      (hcont.mono fun i hi => hi.2 _ (by simp [Specs.YeChenExp.CReturnDef.returnTime]))
  have hEq (L R : ℝ) : ∀ᶠ i in l.toFilter, EqOn (Φ₁ i) (Φ i) (Icc L R) :=
    (ht L R).mono fun i hi x hx => funext
      (annulusPhi_congr_transitions (fun j => (hi.2 x hx j).symm))
  have hEq₀ (X : ℝ) : ∀ᶠ i in l.toFilter, Φ₀ i X = Φ i X := by
    have hJ : IsAnnulusInterval univ X X := ⟨le_rfl, subset_univ _⟩
    filter_upwards [projected_sections_agree hData le_rfl hρ hex hcont (hn X X hJ), hEq X X]
      with i h₁ h₂
    exact (h₁ ⟨le_rfl, le_rfl⟩).trans (h₂ ⟨le_rfl, le_rfl⟩)
  have hDisk (X : ℝ) : ∀ᶠ i in l.toFilter, annulusInnerDisk (Φ₀ i) X = D i X :=
    (hEq₀ X).mono fun i hi => by
      simp only [D, annulusInnerDisk, Specs.YeChenExp.CAnnulusDef.annulusInnerDisk,
        Specs.YeChenExp.CAnnulusDef.annulusCrossSection, hi]
  have hCent (X : ℝ) (hX : -1 ≤ X) : ∀ᶠ i in l.toFilter,
      z i ∈ D i X ∧ (f^[p i]) (z i) = z i ∧ (f^[returnGCD (p i) (q i)]) (z i) = z i ∧
      ∀ y ∈ D i X, (f^[p i]) y = y → y = z i := by
    filter_upwards [hDisk X, hcenter X (mem_univ _) (by simpa using sub_nonneg.mpr hX)]
      with i hd hp
    simpa only [Φ₀, hd] using hp
  have hNest (L R : ℝ) (hL : L ≤ -3) (hR : 3 ≤ R) : ∀ᶠ i in l.toFilter,
      AnnulusNestingOn (Φ i) id L R 1 := by
    filter_upwards [(hRec L R hL hR).1, hEq L R] with i hi he
    exact annulusNestingOn_congr_sections he hi.1
  let ψ i := (Specs.YeChenExp.Geometry.normalizedRiemannPair (D i (-1)) (z i)).1
  let φ i := (Specs.YeChenExp.Geometry.normalizedRiemannPair (D i (-1)) (z i)).2
  have hz : ∀ᶠ i in l.toFilter, IsAnnulusRiemannCoordinate (D i (-1)) (z i) (φ i) (ψ i) := by
    filter_upwards [hNest (-3) 3 le_rfl le_rfl, hCent (-1) le_rfl, htimes] with i hi hz ht
    obtain ⟨κ, hk⟩ := hi.2.1 (-1) (by norm_num)
    obtain ⟨hr, hcomp, _, _, _⟩ := section_domain (height_cells_finite ht.1 ht.2 ha hb).1 hk hz.1
    obtain ⟨_, hp, hzero, _⟩ := normalized_riemann_pair hr
    rw [hcomp] at hp
    obtain ⟨hψ, hφ, hmψ, hmφ, hl, hri⟩ := hp
    refine ⟨hz.1, ⟨hφ, hψ, hmφ, hmψ, hri, hl⟩, ?_⟩
    rw [← hzero]
    exact hl (by simp [Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk])
  refine ⟨K, z, ?_, hNest, hCent, ?_, ?_⟩
  · filter_upwards [hz, hEq (-3) 3,
      orientedRecordDisk_includes_chart_ball_and_avoids_zero hc hα le_rfl le_rfl hs hsize
        hData (hRec (-3) 3 le_rfl le_rfl)] with i hz he hi
    have hd : annulusInnerDisk (Φ₁ i) (-1) = D i (-1) := by
      have heq := he (show (-1 : ℝ) ∈ Icc (-3) 3 by norm_num)
      simp only [D, annulusInnerDisk, Specs.YeChenExp.CAnnulusDef.annulusInnerDisk,
        Specs.YeChenExp.CAnnulusDef.annulusCrossSection, heq]
    change C i '' Metric.closedBall 0 (1 / 2) ⊆ D i (-1) ∧
      0 ∉ closure (D i (-1)) ∧ _
    exact ⟨by rw [← hd]; exact hi.1, by rw [← hd]; exact hi.2, hz⟩
  · intro L R hL hR ε hε
    filter_upwards [ht L R, eventual_rect_transitions (α := L) (γ := R) hData
      ⟨by linarith, subset_univ _⟩ hex (hcont.mono fun _ hi => hi.2) ε hε]
      with i ht hT
    exact ⟨ht.1, fun x hx j => by rw [ht.2 x hx j]; exact (hT x hx j).2.2⟩
  · intro X hX ε hε
    have hpair : ∀ᶠ i in l.toFilter,
        D12Complex.BiholomorphicPair Specs.YeChenExp.Base.unitDisk (annulusInnerDisk (Φ₀ i) (-1)) (ψ i) (φ i) ∧
          φ i (z i) = 0 := by
      filter_upwards [hz, hDisk (-1)] with i hi hd
      rw [hd]
      obtain ⟨_, ⟨hφ, hψ, hmφ, hmψ, hl, hr⟩, hzero⟩ := hi
      exact ⟨⟨hψ, hφ, hmψ, hmφ, hr, hl⟩, hzero⟩
    have hdepth' := (hdepth (fun _ _ => mem_univ _)).2.2.2 ψ φ hpair
    filter_upwards [hEq₀ X, hDisk X, hDisk (-1),
      hdepth'.2.1 X (mem_univ _) (by simpa using sub_pos.mpr hX) ε hε]
      with i he hdX hd₁ hi
    simpa only [SectionDepthBounds, Φ₀, hdX, hd₁, annulusCrossSection,
      Specs.YeChenExp.CAnnulusDef.annulusCrossSection, he] using hi


open private sliceInterpolation from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem rescale_record_annulus
    {f C : ℂ → ℂ} {W : Set ℂ} {p q : ℕ} {a b a' b' L R ε : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hf : Continuous f) (hC : Continuous C)
    (_hε : 0 < ε) (hA : |a' - a| < ε / 2) (hB : |b' - b| < ε / 2)
    (hcont : ∀ j : ℤ, ContinuousOn
      (fun x : ℝ => annulusTransition f C univ W p q j (x : ℂ)) (Icc L R))
    (hT : ∀ x ∈ Icc L R, ∀ j : ℤ,
      let T := annulusTransition f C univ W p q j (x : ℂ)
      annulusIterateChart f C p q j T = annulusIterateChart f C p q (j + 1) x ∧
        ‖T - ((x : ℂ) + (annulusSliceHeight p q a b j : ℂ) * Complex.I)‖ < ε / 2)
    (hemb : Topology.IsEmbedding (annulusCylinderMap (annulusPhi f C univ W p q a b) L R)) :
    let Φ := annulusPhi f C univ W p q a' b'
    Topology.IsEmbedding (annulusCylinderMap Φ L R) ∧
    ∀ j : ℤ, ∀ x ∈ Icc L R, ∀ v ∈ Icc 0 (annulusSliceHeight p q a' b' j),
      let Z := annulusSliceCoordinate f C univ W p q a' b' j x v
      ‖Z - ((x : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
        Φ x (↑(annulusBaseHeight p q a' b' j + v)) = annulusIterateChart f C p q j Z := by
  let T := annulusTransition f C univ W p q
  let Ξ := annulusIterateChart f C p q
  have hΞ (j : ℤ) : Continuous (Ξ j) := (hf.iterate _).comp hC
  have hslice {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
      (∀ j : ℤ, ContinuousOn (fun z : ℝ × ℝ => annulusSliceMap f C univ W p q u v j z.1 z.2)
        (Icc L R ×ˢ Icc 0 (annulusSliceHeight p q u v j))) ∧
      ∀ j : ℤ, ∀ x ∈ Icc L R,
        annulusSliceMap f C univ W p q u v j x (annulusSliceHeight p q u v j) =
          annulusSliceMap f C univ W p q u v (j + 1) x 0 := by
    refine ⟨fun j => ?_, fun j x hx => ?_⟩
    · change ContinuousOn (fun z : ℝ × ℝ => Ξ j (annulusSliceCoordinate f C univ W p q u v j z.1 z.2)) _
      simp only [sliceInterpolation]
      apply (hΞ j).comp_continuousOn
      have hleft : ContinuousOn (fun z : ℝ × ℝ => ((z.1 : ℝ) : ℂ)) (Icc L R ×ˢ Icc 0 (annulusSliceHeight p q u v j)) :=
        (Complex.continuous_ofReal.comp continuous_fst).continuousOn
      have hright : ContinuousOn (fun z : ℝ × ℝ => T j (z.1 : ℂ))
          (Icc L R ×ˢ Icc 0 (annulusSliceHeight p q u v j)) :=
        (hcont j).comp continuous_fst.continuousOn
        (fun _ hz => hz.1)
      exact hleft.add ((continuous_snd.div_const _).continuousOn.smul (hright.sub hleft))
    · change Ξ j (annulusSliceCoordinate f C univ W p q u v j x _) =
        Ξ (j + 1) (annulusSliceCoordinate f C univ W p q u v (j + 1) x 0)
      rw [sliceInterpolation, sliceInterpolation, div_self (annulusSliceHeight_pos hu hv j).ne',
        zero_div, zero_smul, add_zero, one_smul, add_sub_cancel]
      exact (hT x hx j).1
  obtain ⟨hcnt, hseam⟩ := hslice ha hb
  obtain ⟨hcnt', hseam'⟩ := hslice ha' hb'
  refine ⟨annulusCylinder_rescale hp hq ha hb ha' hb' hcnt hseam hemb, ?_⟩
  have hformula := (annulusGlue hp hq ha' hb' hcnt' hseam').2
  intro j x hx v hv
  refine ⟨?_, hformula j x hx v hv⟩
  let h := annulusSliceHeight p q a' b' j
  have hh : 0 < h := annulusSliceHeight_pos ha' hb' j
  have hdiff : |h - annulusSliceHeight p q a b j| < ε / 2 := by
    simp only [h, annulusSliceHeight, Specs.YeChenExp.CAnnulusDef.annulusSliceHeight]
    split <;> assumption
  have hclose : ‖T j x - ((x : ℂ) + (h : ℂ) * Complex.I)‖ < ε := by
    calc
      _ ≤ ‖T j x - ((x : ℂ) + (annulusSliceHeight p q a b j : ℂ) * Complex.I)‖ +
          ‖((annulusSliceHeight p q a b j : ℝ) - h : ℝ)‖ := by
        have he : T j x - ((x : ℂ) + (h : ℂ) * Complex.I) =
            (T j x - ((x : ℂ) + (annulusSliceHeight p q a b j : ℂ) * Complex.I)) +
              (((annulusSliceHeight p q a b j : ℝ) - h : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [he]
        simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          using norm_add_le (T j x - ((x : ℂ) + (annulusSliceHeight p q a b j : ℂ) * Complex.I))
            ((((annulusSliceHeight p q a b j : ℝ) - h : ℝ) : ℂ) * Complex.I)
      _ < ε := by rw [Real.norm_eq_abs, abs_sub_comm]; linarith [(hT x hx j).2]
  rw [sliceInterpolation]
  have he : ((x : ℂ) + (v / h) • (T j x - (x : ℂ))) - ((x : ℂ) + (v : ℂ) * Complex.I) =
      (v / h) • (T j x - ((x : ℂ) + (h : ℂ) * Complex.I)) := by
    simp only [Complex.real_smul, Complex.ofReal_div]
    have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
    ring
  change ‖((x : ℂ) + (v / h) • (T j x - (x : ℂ))) - ((x : ℂ) + (v : ℂ) * Complex.I)‖ < ε
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hv.1 hh.le)]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hh).mpr hv.2)).trans_lt hclose


private theorem selectedCompetitionDisks
    (depthRotations : annulusDepthRotations_type)
    {c : ℂ} {U : Specs.YeChenExp.Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ} {A : ℕ → ℕ}
    (V : Specs.YeChenExp.Limits.FreeUltrafilter)
    (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (i : (k : ℕ × ℕ) → Fin (F k.1).M)
    (hA : Tendsto A (Specs.YeChenExp.Limits.freeFilter V) atTop)
    (hc : c ≠ 0) (hrep : ∀ t z, Specs.YeChenExp.Exp.PeriodicPoint c t z →
      Specs.YeChenExp.Exp.Repelling c t z) :
    let l := Specs.YeChenExp.Limits.jointFilter
      (Specs.YeChenExp.Limits.freeFilter V) (Specs.YeChenExp.Limits.freeFilter U)
    let f := Specs.YeChenExp.Exp.f c
    let a' k := (competitionLengths (F k.1) (i k)).1
    let b' k := (competitionLengths (F k.1) (i k)).2
    let p k := (competitionReturns (F k.1) (i k) k.2).1
    let q k := (competitionReturns (F k.1) (i k) k.2).2
    let C k := competitionChart (F k.1) (i k) k.2
    ∃ W : (ℕ × ℕ) → Set ℂ,
      let Φ k := competitionAnnulus (F k.1) (i k) k.2 (W k)
      let D k := annulusInnerDisk (Φ k)
      let z k := competitionCenter (F k.1) (i k) k.2 (W k)
      let φ k := competitionCoordinate (F k.1) (i k) k.2 (W k)
      (∀ᶠ k in l, (fun y : ℂ => (r k.2 : ℂ) * y) '' competitionBall (F k.1) (i k) ⊆ D k (-1) ∧
        0 ∉ closure (D k (-1)) ∧
        IsAnnulusRiemannCoordinate (D k (-1)) (z k) (φ k)
          (Specs.YeChenExp.Geometry.normalizedRiemannPair (D k (-1)) (z k)).1) ∧
      (∀ L R : ℝ, L ≤ -3 → 3 ≤ R → ∀ ε > (0 : ℝ), ∀ᶠ k in l,
        Topology.IsEmbedding (annulusCylinderMap (Φ k) L R) ∧ IsAnnulusInwardSign L R (D k) 1 ∧
        (∀ X ∈ Icc L R, frontier (D k X) = annulusCrossSection (Φ k) X) ∧
        ∀ j : ℤ, ∀ X ∈ Icc L R, ∀ v ∈ Icc 0 (annulusSliceHeight (p k) (q k) (a' k) (b' k) j),
          let Z := annulusSliceCoordinate f (C k) univ (W k) (p k) (q k) (a' k) (b' k) j X v
          ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
            Φ k X (↑(annulusBaseHeight (p k) (q k) (a' k) (b' k) j + v)) =
              annulusIterateChart f (C k) (p k) (q k) j Z) ∧
      (∀ X ≥ (-1 : ℝ), ∀ᶠ k in l,
        z k ∈ D k X ∧ (f^[p k]) (z k) = z k ∧ (f^[returnGCD (p k) (q k)]) (z k) = z k ∧
          ∀ y ∈ D k X, (f^[p k]) y = y → y = z k) ∧
      ∀ X > (-1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ k in l,
        SectionDepthBounds (Φ k) (φ k) (-1) X 1 ε := by
  intro l f a' b' p q C
  let ul := Specs.YeChenExp.Limits.jointUltrafilter V.1 U.1
  have hl : ul.toFilter = l := jointUltrafilter_toFilter _ _
  obtain ⟨htime, _, a, b, ha', hb', hData, _, _⟩ :=
    competitionOrientedReturns_conditional V F i hA hc hrep
  obtain ⟨_, β, _, _, _, _, _, _, hβ, _, _⟩ := competitionChart_limits V F i
  obtain ⟨hrec, _⟩ := competitionRecordChart V F i hA β hβ
  obtain ⟨hα, _, _, _, hs, hrow, _, _, _, hbound⟩ := hrec
  have hsize : ∀ᶠ k in ul.toFilter, 0 < r k.2 ∧ 0 < (F k.1).s (i k) ∧ ‖(F k.1).w (i k)‖ = α :=
    hrow.mono fun _ hk => ⟨hk.1, hk.2.1, hk.2.2.1⟩
  have hmod (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in ul.toFilter, ∀ t ≤ returnTime (p k) (q k),
      r k.2 * (α - δ * (F k.1).s (i k)) ≤
      ‖f^[t] ((r k.2 : ℂ) * (F k.1).w (i k))‖ := by
    filter_upwards [htime, hrow, hbound δ hδ] with k ht hr hb t htim
    change returnTime (p k) (q k) = (F k.1).T (i k) k.2 at ht
    rw [ht] at htim
    have h := (hb.2 t htim).2
    rw [Specs.YeChenExp.Scales.rescaledIterate, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1] at h
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hr.1).mp h)
  obtain ⟨W, z, hdisk, hNest, hCenter, hTrans, hDepth⟩ :=
    oriented_rectangle_depth depthRotations hc hα hs hsize hmod hData
  have ⟨hf, _, _, _, _, ha, hb, htimes, _, _, _, _⟩ := hData
  have hab' := (ha'.eventually_const_lt ha).and (hb'.eventually_const_lt hb)
  let Φ k := annulusPhi f (C k) univ (W k) (p k) (q k) a b
  let D k := annulusInnerDisk (Φ k)
  let Φ' k := competitionAnnulus (F k.1) (i k) k.2 (W k)
  let D' k := annulusInnerDisk (Φ' k)
  let z' k := competitionCenter (F k.1) (i k) k.2 (W k)
  let φ k := (Specs.YeChenExp.Geometry.normalizedRiemannPair (D k (-1)) (z k)).2
  let φ' k := competitionCoordinate (F k.1) (i k) k.2 (W k)
  have hd : ∀ᶠ k in ul.toFilter, ∀ X, D' k X = D k X := by
    filter_upwards [htimes, hab'] with k hp hab X
    exact (annulusCrossSection_rescale (f := f) (chart := C k) (U := univ) (V := W k)
      hp.1 hp.2 ha hb hab.1 hab.2 X).2
  have hzc : ∀ᶠ k in ul.toFilter, z' k = z k := by
    filter_upwards [hd, hCenter (-1) le_rfl] with k he hz
    apply competitionCenter_eq_of_unique (z := z k) ?_ hz.2.1
    · intro y hy
      change y ∈ D' k (-1) at hy
      rw [he] at hy
      exact hz.2.2.2 y hy
    · change z k ∈ D' k (-1)
      rw [he]
      exact hz.1
  have hφ : ∀ᶠ k in ul.toFilter, φ' k = φ k := by
    filter_upwards [hd, hzc] with k he hz
    change (Specs.YeChenExp.Geometry.normalizedRiemannPair (D' k (-1)) (z' k)).2 = _
    rw [he, hz]
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rw [← hl]
    filter_upwards [hd, hzc, hdisk, hφ] with k he hz hi hφk
    change _ ⊆ D' k (-1) ∧ 0 ∉ closure (D' k (-1)) ∧
      IsAnnulusRiemannCoordinate (D' k (-1)) (z' k) (φ' k) _
    rw [he, hz, hφk]
    refine ⟨(competitionBall_subset_chart (i k) k.2).trans hi.1, hi.2.1, ?_⟩
    change IsAnnulusRiemannCoordinate (D k (-1)) (z k) (φ k)
      (Specs.YeChenExp.Geometry.normalizedRiemannPair (D' k (-1)) (z' k)).1
    rw [he, hz]
    exact hi.2.2
  · intro L R hL hR ε hε
    rw [← hl]
    have hhalf : 0 < ε / 2 := by positivity
    have hcloseA := Metric.tendsto_nhds.mp ha' _ hhalf
    have hcloseB := Metric.tendsto_nhds.mp hb' _ hhalf
    filter_upwards [hd, hNest L R hL hR, hTrans L R hL hR _ hhalf,
      htimes, hab', hcloseA, hcloseB] with k he hn ht hp hab hca hcb
    have hC : Continuous (C k) := by
      change Continuous (fun Z : ℂ => (r k.2 : ℂ) *
        ((F k.1).w (i k) + ((F k.1).s (i k) : ℂ) * ((F k.1).w (i k) / (α : ℂ)) * Z))
      fun_prop
    obtain ⟨hemb, hsl⟩ := rescale_record_annulus hp.1 hp.2 ha hb hab.1 hab.2 hf.continuous hC
      hε (by simpa [Real.dist_eq] using hca) (by simpa [Real.dist_eq] using hcb)
      ht.1 ht.2 hn.1
    refine ⟨hemb, ?_, ?_, hsl⟩
    have hL' : L ∈ Icc L R := ⟨le_rfl, by linarith⟩
    have hR' : R ∈ Icc L R := ⟨by linarith, le_rfl⟩
    have hs := (hn.2.2.2 L hL' R hR' (by linarith)).1
    · refine ⟨hs.1, fun x hx y hy hxy => ?_⟩
      change closure (D' k y) ⊆ D' k x
      rw [he, he]
      exact hs.2 x hx y hy hxy
    · intro X hX
      obtain ⟨κ, hk⟩ := hn.2.1 X hX
      obtain ⟨htrace, _, hside⟩ := section_sides (height_cells_finite hp.1 hp.2 ha hb).1 hk
      have hcross := (annulusCrossSection_rescale (f := f) (chart := C k) (U := univ) (V := W k)
        hp.1 hp.2 ha hb hab.1 hab.2 X).1
      change frontier (D' k X) = annulusCrossSection (Φ' k) X
      change annulusCrossSection (Φ' k) X = annulusCrossSection (Φ k) X at hcross
      rw [he, hcross]
      exact hside.frontier_inside.trans htrace
  · intro X hX
    rw [← hl]
    filter_upwards [hd, hzc, hCenter X hX] with k hd hz hi
    change z' k ∈ D' k X ∧ (f^[p k]) (z' k) = z' k ∧
      (f^[returnGCD (p k) (q k)]) (z' k) = z' k ∧
      ∀ y ∈ D' k X, (f^[p k]) y = y → y = z' k
    rw [hd, hz]
    exact hi
  · intro X hX ε hε
    rw [← hl]
    filter_upwards [hφ, depthBounds_change_lengths htimes ha hb hab' ha' hb' (hDepth X hX) ε hε]
      with k he hi
    change SectionDepthBounds (Φ' k) (φ' k) (-1) X 1 ε
    rw [he]
    exact hi


private theorem simultaneous_labeled_choice {ι B : Type*} [Nonempty B] {I : ι → Type*}
    {l : Filter ι} {level : ι → ℕ} (hlevel : Tendsto level l atTop)
    (P : (k : ι) → I k → ℕ → B → Prop)
    (hm : ∀ k i n m w, n ≤ m → P k i m w → P k i n w)
    (hex : ∀ n, ∀ᶠ k in l, ∀ i, ∃ w, P k i n w) :
    ∃ w : (k : ι) → I k → B, ∀ n, ∀ᶠ k in l, ∀ i, P k i n (w k i) := by
  have hchoice (n : ℕ) : ∀ᶠ k in l, ∃ w : I k → B, ∀ i, P k i n (w i) :=
    (hex n).mono fun k h => ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
  exact simultaneous_eventual_choice (B := fun k => I k → B) hlevel
    (P := fun k n w => ∀ i, P k i n (w i))
    (fun k n m w hnm h i => hm k i n m (w i) hnm (h i)) hchoice

private theorem competition_outer_index_tendsto
    (V U : Specs.YeChenExp.Limits.FreeUltrafilter) :
    Tendsto (Prod.fst : ℕ × ℕ → ℕ)
      (jointFilter (freeFilter V) (freeFilter U)) atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  change {k : ℕ × ℕ | n ≤ k.1} ∈ jointFilter (freeFilter V) (freeFilter U)
  rw [mem_jointFilter]
  have hn : ∀ᶠ h in freeFilter V, n ≤ h := V.2 (eventually_ge_atTop n)
  exact hn.mono fun h hh => Filter.Eventually.of_forall fun _ => hh

private theorem encoded_eventually {ι J : Type*} [Encodable J] {l : Filter ι}
    {P : J → ι → Prop} (h : ∀ j, ∀ᶠ i in l, P j i) (n : ℕ) :
    ∀ᶠ i in l, ∀ j, Encodable.encode j ≤ n → P j i := by
  have hf : {j : J | Encodable.encode j ≤ n}.Finite :=
    (Set.finite_Iic n).preimage Encodable.encode_injective.injOn
  exact hf.eventually_all.mpr (fun j _ => h j)

private theorem restrict_annulus_embedding {H A B L R : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (h : Topology.IsEmbedding (annulusCylinderMap Φ A B)) (hsub : Icc L R ⊆ Icc A B) :
    Topology.IsEmbedding (annulusCylinderMap Φ L R) :=
  h.comp ((Topology.IsEmbedding.inclusion hsub).prodMap Topology.IsEmbedding.id)

private theorem sectionDepthBounds_between {H X Y Z ε : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    {φ : ℂ → ℂ}
    (hlo : SectionDepthBounds Φ φ (-1) Y 1 (ε / 2))
    (hhi : SectionDepthBounds Φ φ (-1) Z 1 (ε / 2))
    (hY : X - ε / 2 ≤ Y) (hZ : Z ≤ X + ε / 2)
    (hYX : closure (annulusInnerDisk Φ X) ⊆ annulusInnerDisk Φ Y)
    (hXZ : closure (annulusInnerDisk Φ Z) ⊆ annulusInnerDisk Φ X)
    (hOY : closure (annulusInnerDisk Φ Y) ⊆ annulusInnerDisk Φ (-1))
    (hfront : frontier (annulusInnerDisk Φ X) = annulusCrossSection Φ X) :
    SectionDepthBounds Φ φ (-1) X 1 ε := by
  have hlow := ENNReal.ofReal_le_ofReal
    (show 1 * (X - -1) - ε ≤ 1 * (Y - -1) - ε / 2 by linarith)
  have hupp := ENNReal.ofReal_le_ofReal
    (show 1 * (Z - -1) + ε / 2 ≤ 1 * (X - -1) + ε by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hzf : z ∈ frontier (annulusInnerDisk Φ X) := by rw [hfront]; exact hz
    have hz' := frontier_subset_closure hzf
    have hout : z ∉ annulusInnerDisk Φ Z := by
      intro hm
      exact (hXZ (subset_closure hm)).1 hz
    have hYz := hYX hz'
    exact ⟨hlow.trans (hlo.2.1 z hYz),
      (hhi.2.2 z ⟨hOY (subset_closure hYz), hout⟩).trans hupp⟩
  · exact fun z hz => hlow.trans (hlo.2.1 z (hYX (subset_closure hz)))
  · exact fun z hz => (hhi.2.2 z ⟨hz.1, fun hm => hz.2 (hXZ (subset_closure hm))⟩).trans hupp

set_option maxHeartbeats 700000 in
/-- The rectangle branches may be chosen simultaneously over the finite covers.
Each fixed interval and error tolerance is eventually covered by the exhaustion. -/
theorem competitionMovingDisks_conditional (depthRotations : annulusDepthRotations_type) :
    competitionMovingDisks_type := by
  intro c U r α E ν Γ m A V F hA hc hrep l f
  let Φ (k : ℕ × ℕ) (i : Fin (F k.1).M) W := competitionAnnulus (F k.1) i k.2 W
  let D (k : ℕ × ℕ) (i : Fin (F k.1).M) W := annulusInnerDisk (Φ k i W)
  let z (k : ℕ × ℕ) (i : Fin (F k.1).M) W := competitionCenter (F k.1) i k.2 W
  let φ (k : ℕ × ℕ) (i : Fin (F k.1).M) W := competitionCoordinate (F k.1) i k.2 W
  let p (k : ℕ × ℕ) (i : Fin (F k.1).M) := (competitionReturns (F k.1) i k.2).1
  let q (k : ℕ × ℕ) (i : Fin (F k.1).M) := (competitionReturns (F k.1) i k.2).2
  let a (k : ℕ × ℕ) (i : Fin (F k.1).M) := (competitionLengths (F k.1) i).1
  let b (k : ℕ × ℕ) (i : Fin (F k.1).M) := (competitionLengths (F k.1) i).2
  let C (k : ℕ × ℕ) (i : Fin (F k.1).M) := competitionChart (F k.1) i k.2
  let B (k : ℕ × ℕ) (i : Fin (F k.1).M) W :=
    (fun y : ℂ => (r k.2 : ℂ) * y) '' competitionBall (F k.1) i ⊆ D k i W (-1) ∧
      0 ∉ closure (D k i W (-1)) ∧ IsAnnulusRiemannCoordinate (D k i W (-1)) (z k i W) (φ k i W)
        (Specs.YeChenExp.Geometry.normalizedRiemannPair (D k i W (-1)) (z k i W)).1
  let G (k : ℕ × ℕ) (i : Fin (F k.1).M) W (n : ℕ) :=
    let R : ℝ := n + 3
    Topology.IsEmbedding (annulusCylinderMap (Φ k i W) (-R) R) ∧
      IsAnnulusInwardSign (-R) R (D k i W) 1 ∧
      (∀ X ∈ Icc (-R) R, frontier (D k i W X) = annulusCrossSection (Φ k i W) X) ∧
      ∀ j : ℤ, ∀ X ∈ Icc (-R) R, ∀ v ∈ Icc 0 (annulusSliceHeight (p k i) (q k i) (a k i) (b k i) j),
        let Z := annulusSliceCoordinate f (C k i) univ W (p k i) (q k i) (a k i) (b k i) j X v
        ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < 1 / ((n : ℝ) + 1) ∧
          Φ k i W X (↑(annulusBaseHeight (p k i) (q k i) (a k i) (b k i) j + v)) =
            annulusIterateChart f (C k i) (p k i) (q k i) j Z
  let P (k : ℕ × ℕ) (i : Fin (F k.1).M) W (X : ℝ) :=
    z k i W ∈ D k i W X ∧ (f^[p k i]) (z k i W) = z k i W ∧
      (f^[returnGCD (p k i) (q k i)]) (z k i W) = z k i W ∧
      ∀ y ∈ D k i W X, (f^[p k i]) y = y → y = z k i W
  let Q (k : ℕ × ℕ) (i : Fin (F k.1).M) W (j : ℚ × ℚ) :=
    (-1 : ℝ) < (j.1 : ℝ) → 0 < (j.2 : ℝ) →
      SectionDepthBounds (Φ k i W) (φ k i W) (-1) j.1 1 j.2
  let Stage (k : ℕ × ℕ) (i : Fin (F k.1).M) (n : ℕ) W :=
    B k i W ∧ (∀ m ≤ n, G k i W m) ∧
      (∀ j : ℚ, Encodable.encode j ≤ n → (-1 : ℝ) ≤ (j : ℝ) → P k i W j) ∧
      ∀ j : ℚ × ℚ, Encodable.encode j ≤ n → Q k i W j
  have hex (n : ℕ) : ∀ᶠ k in l, ∀ i, ∃ W, Stage k i n W := by
    apply (competition_eventually_forall V F (fun k i => ∃ W, Stage k i n W)).2
    intro i
    obtain ⟨W, hB, hG, hP, hQ⟩ := selectedCompetitionDisks depthRotations V F i hA hc hrep
    have hg : ∀ᶠ k in l, ∀ m ≤ n, G k (i k) (W k) m := by
      refine (Set.finite_Iic n).eventually_all.mpr fun m _ => ?_
      exact hG (-((m : ℝ) + 3)) ((m : ℝ) + 3) (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (1 / ((m : ℝ) + 1)) (by positivity)
    have hp := encoded_eventually (J := ℚ) (l := l)
      (P := fun j k => (-1 : ℝ) ≤ (j : ℝ) → P k (i k) (W k) j)
      (fun j => by
        by_cases hj : (-1 : ℝ) ≤ (j : ℝ)
        · exact (hP j hj).mono fun _ hi _ => hi
        · exact .of_forall fun _ hi => (hj hi).elim) n
    have hq := encoded_eventually (J := ℚ × ℚ) (l := l)
      (P := fun j k => Q k (i k) (W k) j)
      (fun j => by
        by_cases h₁ : (-1 : ℝ) < (j.1 : ℝ)
        · by_cases h₂ : (0 : ℝ) < (j.2 : ℝ)
          · exact (hQ j.1 h₁ j.2 h₂).mono fun _ hi _ _ => hi
          · exact .of_forall fun _ _ h => (h₂ h).elim
        · exact .of_forall fun _ h _ => (h₁ h).elim) n
    filter_upwards [hB, hg, hp, hq] with k hB hG hP hQ
    exact ⟨W k, hB, hG, hP, hQ⟩
  have hm (k : ℕ × ℕ) (i : Fin (F k.1).M) (n m : ℕ) (w : Set ℂ)
      (hnm : n ≤ m) (h : Stage k i m w) : Stage k i n w := by
    obtain ⟨hb, hg, hp, hq⟩ := h
    exact ⟨hb, fun t ht => hg t (ht.trans hnm), fun j hj => hp j (hj.trans hnm),
      fun j hj => hq j (hj.trans hnm)⟩
  obtain ⟨W, hW⟩ := simultaneous_labeled_choice
    (competition_outer_index_tendsto V U) Stage hm hex
  have hG (n : ℕ) : ∀ᶠ k in l, ∀ i, G k i (W k i) n :=
    (hW n).mono fun k h i => (h i).2.1 n le_rfl
  have hP (j : ℚ) (hj : (-1 : ℝ) ≤ (j : ℝ)) : ∀ᶠ k in l, ∀ i, P k i (W k i) j :=
    (hW (Encodable.encode j)).mono fun k h i => (h i).2.2.1 j le_rfl hj
  have hQ (j e : ℚ) (hj : (-1 : ℝ) < (j : ℝ)) (he : (0 : ℝ) < (e : ℝ)) :
      ∀ᶠ k in l, ∀ i, SectionDepthBounds (Φ k i (W k i)) (φ k i (W k i)) (-1) j 1 e :=
    (hW (Encodable.encode (j, e))).mono fun k h i => (h i).2.2.2 (j, e) le_rfl hj he
  refine ⟨W, (hW 0).mono (fun k h i => (h i).1), ?_, ?_, ?_, ?_⟩
  · intro L R hL hR
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-L) R)
    have hsub : Icc L R ⊆ Icc (-((n : ℝ) + 3)) ((n : ℝ) + 3) :=
      Icc_subset_Icc (by linarith [(le_max_left (-L) R).trans hn])
        (by linarith [(le_max_right (-L) R).trans hn])
    filter_upwards [hG n] with k h i
    exact ⟨restrict_annulus_embedding (h i).1 hsub,
      ⟨(h i).2.1.1, fun x hx y hy hxy => (h i).2.1.2 x (hsub hx) y (hsub hy) hxy⟩⟩
  · intro X hX
    have hP₀ := hP (-1) (by norm_num)
    rcases hX.eq_or_lt with rfl | hX'
    · simpa only [Rat.cast_neg, Rat.cast_one] using hP₀
    obtain ⟨j, hj, _⟩ := exists_rat_btwn (show X < X + 1 by linarith)
    obtain ⟨n, hn⟩ := exists_nat_ge (j : ℝ)
    have hmem (y : ℝ) (hy : -1 ≤ y) (hy' : y ≤ (j : ℝ)) :
        y ∈ Icc (-((n : ℝ) + 3)) ((n : ℝ) + 3) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
    filter_upwards [hP₀, hP j (by linarith), hG n] with k h₀ hⱼ hg i
    have h₀' : P k i (W k i) (-1) := by simpa only [Rat.cast_neg, Rat.cast_one] using h₀ i
    have hDX := (hg i).2.1.2 X (hmem X hX'.le hj.le) j (hmem j (by linarith) le_rfl)
      (by simp only [one_mul]; linarith)
    have hD₀ := (hg i).2.1.2 (-1) (hmem (-1) le_rfl (by linarith)) X (hmem X hX'.le hj.le)
      (by simp only [one_mul]; linarith)
    exact ⟨hDX (subset_closure (hⱼ i).1), h₀'.2.1, h₀'.2.2.1,
      fun y hy => h₀'.2.2.2 y (hD₀ (subset_closure hy))⟩
  · intro L R hL hR ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (max (max (-L) R) (1 / ε))
    have hsub : Icc L R ⊆ Icc (-((n : ℝ) + 3)) ((n : ℝ) + 3) :=
      Icc_subset_Icc (by linarith [(le_max_left (-L) R).trans ((le_max_left _ _).trans hn.le)])
        (by linarith [(le_max_right (-L) R).trans ((le_max_left _ _).trans hn.le)])
    have he : 1 / ((n : ℝ) + 1) < ε := by
      have h := (le_max_right (max (-L) R) (1 / ε)).trans_lt hn
      rw [div_lt_iff₀ hε] at h
      apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      nlinarith
    filter_upwards [hG n] with k h i
    dsimp only
    intro j X hX v hv
    exact ⟨((h i).2.2.2 j X (hsub hX) v hv).1.trans he, ((h i).2.2.2 j X (hsub hX) v hv).2⟩
  · intro X hX ε hε
    obtain ⟨Y, hY₁, hY₂⟩ := exists_rat_btwn
      (show max (-1 : ℝ) (X - ε / 2) < X from max_lt hX (by linarith))
    obtain ⟨Z, hZ₁, hZ₂⟩ := exists_rat_btwn (show X < X + ε / 2 by linarith)
    obtain ⟨e, he₁, he₂⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
    have hY₀ := (le_max_left (-1 : ℝ) (X - ε / 2)).trans_lt hY₁
    have hYe := (le_max_right (-1 : ℝ) (X - ε / 2)).trans_lt hY₁
    obtain ⟨n, hn⟩ := exists_nat_ge (Z : ℝ)
    have hmem (y : ℝ) (hy : -1 ≤ y) (hy' : y ≤ (Z : ℝ)) :
        y ∈ Icc (-((n : ℝ) + 3)) ((n : ℝ) + 3) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
    have hm₀ := hmem (-1) le_rfl (by linarith)
    have hmY := hmem Y hY₀.le (hY₂.trans hZ₁).le
    have hmX := hmem X hX.le hZ₁.le
    have hmZ := hmem Z (by linarith) le_rfl
    filter_upwards [hQ Y e hY₀ he₁, hQ Z e (by linarith) he₁, hG n] with k hy hz hg i
    have hs := (hg i).2.1.2
    have widen {t : ℝ} (ht : SectionDepthBounds (Φ k i (W k i)) (φ k i (W k i)) (-1) t 1 e) :
        SectionDepthBounds (Φ k i (W k i)) (φ k i (W k i)) (-1) t 1 (ε / 2) := by
      have h₁ := ENNReal.ofReal_le_ofReal (show 1 * (t - -1) - ε / 2 ≤ 1 * (t - -1) - e by linarith)
      have h₂ := ENNReal.ofReal_le_ofReal (show 1 * (t - -1) + e ≤ 1 * (t - -1) + ε / 2 by linarith)
      exact ⟨fun z hz => ⟨h₁.trans (ht.1 z hz).1, (ht.1 z hz).2.trans h₂⟩,
        fun z hz => h₁.trans (ht.2.1 z hz), fun z hz => (ht.2.2 z hz).trans h₂⟩
    exact sectionDepthBounds_between (widen (hy i)) (widen (hz i)) hYe.le hZ₂.le
      (hs _ hmY _ hmX (by simp only [one_mul]; linarith))
      (hs _ hmX _ hmZ (by simp only [one_mul]; linarith))
      (hs _ hm₀ _ hmY (by simp only [one_mul]; linarith)) ((hg i).2.2.1 X hmX)

end YeChenExp

theorem _root_.«YeChenExp».«competitionMovingDisks» : _root_.«Specs».«YeChenExp».«LMovingDisks».«competitionMovingDisks_type» :=
  @_root_.«YeChenExp».«competitionMovingDisks_conditional» (@_root_.«YeChenExp».«annulusDepthRotations»)
theorem _root_.«YeChenExp».«competitionOrientedReturns» : _root_.«Specs».«YeChenExp».«LMovingDisks».«competitionOrientedReturns_type» :=
  @_root_.«YeChenExp».«competitionOrientedReturns_conditional»
