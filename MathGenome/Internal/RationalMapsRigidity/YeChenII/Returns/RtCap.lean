import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCap
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Set Metric
open scoped Topology

namespace YeChenII
open RtCapSpec

theorem slowParameter : slowParameter_type := by
  classical
  intro ι l index hi θ M₀ domains hθ hθlim _ hM m hm
  let e (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let q (k : ℕ) : ℝ := (1 / 1000) * e k
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hq (k : ℕ) : 0 < q k ∧ q k < 1 / 100 := by
    have hb : e k ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simp)
    dsimp [q]
    constructor
    · exact mul_pos (by norm_num) (he k)
    · linarith
  have hmq (k : ℕ) : 0 < m (q k) := (hm _ (hq k).1 (hq k).2).1
  let test (i : ι) (k : ℕ) :=
    θ i ≤ e k * m (q k) ∧
      ∀ z ∈ closedBall (0 : ℂ) ((k : ℝ) + 1), ‖M₀ i z - z‖ ≤ e k * q k
  have htest (k : ℕ) : ∀ᶠ i in l, test i k := by
    have h₁ := hθlim.eventually (gt_mem_nhds (mul_pos (he k) (hmq k)))
    have h₂ := hM.2 (closedBall (0 : ℂ) ((k : ℝ) + 1)) (isCompact_closedBall _ _) (subset_univ _)
      _ (mul_pos (he k) (hq k).1)
    filter_upwards [h₁, h₂] with i h₁i h₂i
    exact ⟨h₁i.le, fun z hz => by simpa [dist_eq_norm] using (h₂i z hz).le⟩
  let pool (i : ι) := (Finset.range (index i + 1)).filter fun k => k = 0 ∨ test i k
  have hp (i : ι) : (pool i).Nonempty := ⟨0, by simp [pool]⟩
  let d (i : ι) := (pool i).max' (hp i)
  have hd (i : ι) : d i = 0 ∨ test i (d i) :=
    (Finset.mem_filter.mp ((pool i).max'_mem (hp i))).2
  have hdlim : Tendsto d l atTop := tendsto_atTop.2 fun k => by
    filter_upwards [hi.eventually (eventually_ge_atTop k), htest k] with i hik hit
    exact (pool i).le_max' k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hik), Or.inr hit⟩)
  have hgood : ∀ᶠ i in l, test i (d i) := by
    filter_upwards [hdlim.eventually (eventually_ge_atTop 1)] with i hi
    exact (hd i).resolve_left (by omega)
  have hsmall (c : ℝ) (hc : 0 < c) : ∀ᶠ i in l, e (d i) ≤ c :=
    ((helim.comp hdlim).eventually (gt_mem_nhds hc)).mono fun _ h => h.le
  refine ⟨q ∘ d, fun i => hq _, ?_, ⟨Eventually.of_forall fun i => hmq _, ?_⟩, ?_⟩
  · simpa [q, Function.comp_def] using
      (helim.comp hdlim).const_mul (1 / 1000 : ℝ)
  · apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [hgood, hsmall c hc, hθ] with i ht hec hθi
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos hθi, abs_of_pos (hmq (d i))]
    exact ht.1.trans (mul_le_mul_of_nonneg_right hec (hmq _).le)
  · intro R hR
    refine ⟨Eventually.of_forall fun i => (hq _).1, Asymptotics.IsLittleO.of_bound ?_⟩
    intro c hc
    obtain ⟨k, hk⟩ := exists_nat_gt R
    filter_upwards [hgood, hsmall c hc, hdlim.eventually (eventually_ge_atTop k)] with i ht hec hik
    have hne : ((fun z : ℂ => ‖M₀ i z - z‖) '' closedBall 0 R).Nonempty :=
      ⟨_, ⟨0, mem_closedBall_self hR.le, rfl⟩⟩
    have hbound : ∀ v ∈ ((fun z : ℂ => ‖M₀ i z - z‖) '' closedBall 0 R),
        v ≤ e (d i) * q (d i) := by
      rintro _ ⟨z, hz, rfl⟩
      apply ht.2
      apply closedBall_subset_closedBall _ hz
      have hcast : (k : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hik
      linarith
    have hn : 0 ≤ diskError (M₀ i) R := by
      obtain ⟨v, hv⟩ := hne
      have hv₀ : 0 ≤ v := by obtain ⟨z, _, rfl⟩ := hv; exact norm_nonneg _
      exact hv₀.trans (le_csSup ⟨_, hbound⟩ hv)
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hn, abs_of_pos (hq (d i)).1]
    exact (csSup_le hne hbound).trans (mul_le_mul_of_nonneg_right hec (hq _).1.le)

theorem slowParameterLimits : slowParameterLimits_type := by
  refine ⟨slowParameter atTop id tendsto_id, ?_⟩
  intro outer inner
  apply slowParameter _ Prod.fst
  apply Filter.tendsto_atTop.2
  intro k
  apply Filter.eventually_curry_iff.mpr
  have hk : ∀ᶠ n in LimitSpec.freeFilter outer, k ≤ n := outer.property (eventually_ge_atTop k)
  exact hk.mono fun _ h =>
    Eventually.of_forall fun _ => h

private theorem openD (r : ℝ) : IsOpen (D r) := isOpen_ball

private local instance (r : ℝ) : LocallyCompactSpace (D r) := (openD r).locallyCompactSpace

private theorem memD {r : ℝ} {z : ℂ} : z ∈ D r ↔ ‖z‖ < r := mem_ball_zero_iff

private theorem normU {U : ℂ → ℂ} (hU : DiskSpec.HolomorphicOn (D 6) U)
    (hzero : U 0 = 0) (hb : ∀ z ∈ D 6, ‖deriv U z - 1‖ ≤ 1 / 4)
    {z : ℂ} (hz : z ∈ D 6) : ‖U z‖ ≤ (5 / 4) * ‖z‖ := by
  have hb' (w : ℂ) (hw : w ∈ D 6) : ‖deriv U w‖ ≤ 5 / 4 := by
    calc
      ‖deriv U w‖ = ‖(deriv U w - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖deriv U w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 5 / 4 := by rw [norm_one]; linarith [hb w hw]
  have h := (convex_ball (0 : ℂ) 6).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hU.2 w hw) hb'
    (show (0 : ℂ) ∈ D 6 by exact memD.mpr (by norm_num)) hz
  simpa [hzero] using h

private theorem distM {τ : ℝ} (hτ : τ < 1 / 100) {M : ℂ → ℂ}
    (hM : ∀ z ∈ closedBall (0 : ℂ) 100, ‖M z - z‖ ≤ τ) :
    (1 / 2 : ℝ) ≤ ‖M 1 - M 0‖ ∧ ‖M 1 - M 0‖ ≤ 2 ∧ ‖M 0‖ ≤ τ := by
  have h0 : ‖M 0‖ ≤ τ := by simpa using hM 0 (mem_closedBall_self (by norm_num))
  have h1 : ‖M 1 - 1‖ ≤ τ := hM 1 (by norm_num [mem_closedBall, dist_eq_norm])
  have h := norm_add_le (M 1 - 1) (-M 0)
  have he : M 1 - 1 + -M 0 = (M 1 - M 0) - 1 := by ring
  rw [he, norm_neg] at h
  have hu := norm_add_le ((M 1 - M 0) - 1) (1 : ℂ)
  have hl := norm_sub_le (M 1 - M 0) ((M 1 - M 0) - 1)
  rw [sub_add_cancel, norm_one] at hu
  rw [sub_sub_cancel, norm_one] at hl
  exact ⟨by linarith, by linarith, h0⟩

private theorem affineBounds {τ : ℝ} (hτ : τ < 1 / 100) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℂ → ℂ, DiskSpec.UnivalentOn (D 200) M →
      (∀ z ∈ closedBall (0 : ℂ) 100, ‖M z - z‖ ≤ τ) →
      1 / 2 ≤ C * ‖deriv M 0‖ ∧ ‖deriv M 0‖ ≤ 2 * C := by
  obtain ⟨C, hc, hC⟩ := koebeTwoPoint (1/2) (by norm_num) (by norm_num)
  refine ⟨C, hc, fun M hM hb => ?_⟩
  have h := hC M 0 200 (by norm_num) hM 1
    (by norm_num [mem_closedBall, dist_eq_norm])
    0 (by norm_num [mem_closedBall, dist_eq_norm])
  obtain ⟨hl, hu, _⟩ := distM hτ hb
  simp only [sub_zero, norm_one, mul_one] at h
  exact ⟨hl.trans h.2.2.2,
    (div_le_iff₀ (by linarith)).mp (h.2.2.1.trans hu)⟩

private theorem montel_subseq {r : ℝ} (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, DiskSpec.HolomorphicOn (D r) (F n))
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ D r →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n z, z ∈ K → ‖F n z‖ ≤ C) :
    ∃ s : ℕ → ℕ, ∃ f : ℂ → ℂ, StrictMono s ∧ DiskSpec.HolomorphicOn (D r) f ∧
      TendstoLocallyUniformlyOn (F ∘ s) f atTop (D r) := by
  apply (D12Complex.Ch11.Montel.locallyBounded_iff_finiteNormal (D r) (range F) (openD r)
    (by rintro _ ⟨n, rfl⟩; exact hF n)).mp _ F (fun n => mem_range_self n)
  intro K hK hKD
  obtain ⟨C, hC, hbC⟩ := hb K hK hKD
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hbC n

private theorem value_apply {r : ℝ} (f : DiskMap r) {z : ℂ} (hz : z ∈ D r) :
    value f z = f ⟨z, hz⟩ := by
  simp [value, hz]

private theorem value_coe {r : ℝ} (f : DiskMap r) (z : D r) :
    value f z = f z := value_apply f z.property

private def restrictMap {r : ℝ} (f : ℂ → ℂ) (hf : DiskSpec.HolomorphicOn (D r) f) :
    DiskMap r :=
  ⟨fun z => f z, continuousOn_iff_continuous_domRestrict.mp
    (fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt)⟩

private theorem value_restrict_eq {r : ℝ} {f : ℂ → ℂ}
    (hf : DiskSpec.HolomorphicOn (D r) f) : EqOn (value (restrictMap f hf)) f (D r) :=
  fun _ hz => value_apply _ hz

private theorem value_restrict_hol {r : ℝ} {f : ℂ → ℂ}
    (hf : DiskSpec.HolomorphicOn (D r) f) :
    DiskSpec.HolomorphicOn (D r) (value (restrictMap f hf)) := by
  refine ⟨openD r, fun z hz => (hf.2 z hz).congr_of_eventuallyEq ?_⟩
  filter_upwards [(openD r).mem_nhds hz] with w hw using value_restrict_eq hf hw

private theorem value_tendsto {ι : Type*} {l : Filter ι} {r : ℝ} {F : ι → DiskMap r}
    {f : ℂ → ℂ} (hf : DiskSpec.HolomorphicOn (D r) f)
    (h : TendstoLocallyUniformlyOn (fun i => value (F i)) f l (D r)) :
    Tendsto F l (𝓝 (restrictMap f hf)) := by
  apply ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr
  change TendstoLocallyUniformly (fun i z => F i z) (fun z : D r => f z) l
  simpa only [Function.comp_def, value_coe] using
    (tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mp h)

private theorem family_M_bound {τ : ℝ} (hτ : τ < 1 / 100)
    (F : ℕ → Triple) (hF : ∀ n, F n ∈ family τ)
    (K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ D 200) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n z, z ∈ K → ‖value (F n).1 z‖ ≤ C := by
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    let ρ := ‖x‖ / 200
    have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hρ' : ρ < 1 := by have := memD.mp (hKD hx); dsimp [ρ]; linarith
    obtain ⟨C, hC, hdist⟩ := koebeTwoPoint ρ hρ hρ'
    obtain ⟨A, hA, hder⟩ := affineBounds hτ
    refine ⟨C * (2 * A) * ‖x‖ + |τ|, by positivity, fun n z hz => ?_⟩
    let M := value (F n).1
    have hn := hF n
    have hz' : z ∈ closedBall (0 : ℂ) (ρ * 200) := by
      rw [mem_closedBall, dist_zero_right]
      simpa [ρ] using hmax hz
    have hh := (hdist M 0 200 (by norm_num) hn.1 z hz'
      0 (mem_closedBall_self (by positivity))).2.2.2
    simp only [sub_zero] at hh
    calc
      ‖M z‖ ≤ ‖M z - M 0‖ + ‖M 0‖ := norm_le_norm_sub_add _ _
      _ ≤ C * (2 * A) * ‖x‖ + |τ| := by
        apply add_le_add _ ((distM hτ hn.2.1).2.2.trans (le_abs_self τ))
        exact hh.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hder M hn.1 hn.2.1).2 (by linarith))
          (hmax hz) (norm_nonneg _) (by positivity))
  · exact ⟨0, le_rfl, fun n z hz => (hne ⟨z, hz⟩).elim⟩


private theorem injective_limit {τ : ℝ} (hτ : τ < 1 / 100)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ n, DiskSpec.UnivalentOn (D 200) (F n))
    (hb : ∀ n z, z ∈ closedBall (0 : ℂ) 100 → ‖F n z - z‖ ≤ τ)
    (hl : TendstoLocallyUniformlyOn F f atTop (D 200)) : InjOn f (D 200) := by
  obtain ⟨A, hA, hder⟩ := affineBounds hτ
  intro x hx y hy hxy
  let ρ := max ‖x‖ ‖y‖ / 200
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ' : ρ < 1 := by
    have hh := max_lt (memD.mp hx) (memD.mp hy)
    dsimp [ρ]
    linarith
  obtain ⟨C, hC, hc⟩ := koebeTwoPoint ρ hρ hρ'
  have hCp : 0 < C := by linarith
  have hx' : x ∈ closedBall (0 : ℂ) (ρ * 200) := by
    simp [ρ, mem_closedBall, dist_zero_right]
  have hy' : y ∈ closedBall (0 : ℂ) (ρ * 200) := by
    simp [ρ, mem_closedBall, dist_zero_right]
  have h0' : (0 : ℂ) ∈ closedBall 0 (ρ * 200) := mem_closedBall_self (by positivity)
  have hn (n : ℕ) : (1 / (2 * A) / C) * ‖x - y‖ / C ≤ ‖F n x - F n y‖ := by
    have ha := (hder _ (hF n) (hb n)).1
    have ha' : 1 / (2 * A) ≤ ‖deriv (F n) 0‖ := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have hd := (hc _ 0 200 (by norm_num) (hF n) y hy' 0 h0').1
    apply le_trans _ (hc _ 0 200 (by norm_num) (hF n) x hx' y hy').2.2.1
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right ha' hCp.le).trans hd)
        (norm_nonneg _)) hCp.le
  have hh := ge_of_tendsto ((hl.tendsto_at hx).sub (hl.tendsto_at hy)).norm
    (Eventually.of_forall hn)
  rw [hxy, sub_self, norm_zero] at hh
  by_contra hne
  have hnpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_lt_of_ge hh) (by positivity : 0 < (1 / (2 * A) / C) * ‖x - y‖ / C)

private theorem norm_error_max {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {τ : ℝ}
    (hf : DiskSpec.HolomorphicOn (D 200) f)
    (hl : TendstoLocallyUniformlyOn F f atTop (D 200))
    (hb : ∀ n, ∃ z ∈ closedBall (0 : ℂ) 100, ‖F n z - z‖ = τ) :
    ∃ z ∈ closedBall (0 : ℂ) 100, τ ≤ ‖f z - z‖ := by
  let K := closedBall (0 : ℂ) 100
  have hKD : K ⊆ D 200 := fun z hz =>
    memD.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hfc : ContinuousOn f K := fun z hz => (hf.2 z (hKD hz)).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - z‖) K := (hfc.sub continuousOn_id).norm
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨0, mem_closedBall_self (by norm_num)⟩ hcont
  refine ⟨x, hx, ?_⟩
  by_contra! hn
  have hε : 0 < τ - ‖f x - x‖ := sub_pos.mpr hn
  have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact (openD 200)).mp hl K hKD hK
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h _ hε).exists
  obtain ⟨z, hz, heq⟩ := hb n
  have hdiff := hn z hz
  rw [dist_comm, dist_eq_norm] at hdiff
  have htri := norm_add_le (F n z - f z) (f z - z)
  rw [sub_add_sub_cancel, heq] at htri
  have hzmax : ‖f z - z‖ ≤ ‖f x - x‖ := hmax hz
  linarith

private theorem limit_reduce {r : ℝ} {f : ℂ → ℂ}
    (hf : DiskSpec.HolomorphicOn (D r) f) {z : ℂ} (hz : z ∈ D r) :
    deriv (value (restrictMap f hf)) z = deriv f z :=
  Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [(openD r).mem_nhds hz] with w hw using value_restrict_eq hf hw

private theorem reindex {r : ℝ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {s : ℕ → ℕ}
    (h : TendstoLocallyUniformlyOn F f atTop (D r)) (hs : Tendsto s atTop atTop) :
    TendstoLocallyUniformlyOn (F ∘ s) f atTop (D r) := by
  intro u hu x hx
  obtain ⟨V, hV, h⟩ := h u hu x hx
  exact ⟨V, hV, hs.eventually h⟩

set_option maxHeartbeats 800000 in
theorem familyCompact : familyCompact_type := by
  intro τ hτ hτ'
  apply IsSeqCompact.isCompact
  intro F hF
  let M (n : ℕ) := value (F n).1
  let U (n : ℕ) := value (F n).2.1
  let B (n : ℕ) := value (F n).2.2
  obtain ⟨s, m, hs, hm, hml⟩ := montel_subseq M (fun n => (hF n).1.1)
    (family_M_bound hτ' F hF)
  obtain ⟨t, u, ht, hu, hul⟩ := montel_subseq (U ∘ s)
    (fun n => (hF (s n)).2.2.2.1)
    (fun K _ hKD => ⟨8, by norm_num, fun n z hz => by
      have hn := hF (s n)
      have hb := normU hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1 (hKD hz)
      have hzd := memD.mp (hKD hz)
      dsimp [Function.comp_def, U]
      linarith⟩)
  obtain ⟨v, b, hv, hb, hbl⟩ := montel_subseq (B ∘ s ∘ t)
    (fun n => (hF (s (t n))).2.2.2.2.2.2.1)
    (fun K _ hKD => ⟨2 * τ, by positivity, fun n z hz =>
      (hF (s (t n))).2.2.2.2.2.2.2.1 z (hKD hz)⟩)
  let seq := s ∘ t ∘ v
  have lm : TendstoLocallyUniformlyOn (M ∘ seq) m atTop (D 200) :=
    by
    simpa only [Function.comp_assoc, seq] using
      (reindex hml (ht.tendsto_atTop.comp hv.tendsto_atTop))
  have lu : TendstoLocallyUniformlyOn (U ∘ seq) u atTop (D 6) :=
    by
    simpa only [Function.comp_assoc, seq] using (reindex hul hv.tendsto_atTop)
  have lb : TendstoLocallyUniformlyOn (B ∘ seq) b atTop (D 3) := hbl
  let p : Triple := (restrictMap m hm, restrictMap u hu, restrictMap b hb)
  have hseq : Tendsto (F ∘ seq) atTop (𝓝 p) :=
    (value_tendsto hm lm).prodMk_nhds ((value_tendsto hu lu).prodMk_nhds (value_tendsto hb lb))
  refine ⟨p, ?_, seq, hs.comp (ht.comp hv), hseq⟩
  have hdisk : closedBall (0 : ℂ) 100 ⊆ D 200 := fun z hz =>
    memD.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num))
  have hmb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 100) : ‖m z - z‖ ≤ τ :=
    le_of_tendsto ((lm.tendsto_at (hdisk hz)).sub_const z).norm
      (Eventually.of_forall fun n => (hF (seq n)).2.1 z hz)
  obtain ⟨z, hz, hτz⟩ := norm_error_max hm lm (fun n => (hF (seq n)).2.2.1)
  have h0 : (0 : ℂ) ∈ D 6 := memD.mpr (by norm_num)
  have hu0 : u 0 = 0 := tendsto_nhds_unique (lu.tendsto_at h0)
    (tendsto_const_nhds.congr fun n => (hF (seq n)).2.2.2.2.1.symm)
  have hud (z : ℂ) (hz : z ∈ D 6) : ‖deriv u z - 1‖ ≤ 1 / 4 := by
    have hd := lu.deriv (Eventually.of_forall fun n z hz =>
      ((hF (seq n)).2.2.2.1.2 z hz).differentiableWithinAt) (openD 6)
    exact le_of_tendsto ((hd.tendsto_at hz).sub_const 1).norm
      (Eventually.of_forall fun n => (hF (seq n)).2.2.2.2.2.1 z hz)
  have hbb (z : ℂ) (hz : z ∈ D 3) : ‖b z‖ ≤ 2 * τ :=
    le_of_tendsto (lb.tendsto_at hz).norm
      (Eventually.of_forall fun n => (hF (seq n)).2.2.2.2.2.2.2.1 z hz)
  refine ⟨⟨value_restrict_hol hm, ?_⟩, ?_, ⟨z, hz, ?_⟩, value_restrict_hol hu,
    (value_restrict_eq hu h0).trans hu0, ?_, value_restrict_hol hb, ?_, ?_⟩
  · exact (injective_limit hτ' (fun n => (hF (seq n)).1)
      (fun n => (hF (seq n)).2.1) lm).congr (value_restrict_eq hm).symm
  · intro w hw
    rw [value_restrict_eq hm (hdisk hw)]
    exact hmb w hw
  · rw [value_restrict_eq hm (hdisk hz)]
    exact le_antisymm (hmb z hz) hτz
  · intro w hw
    rw [limit_reduce hu hw]
    exact hud w hw
  · intro w hw
    rw [value_restrict_eq hb hw]
    exact hbb w hw
  · intro w hw
    have hw' : w ∈ D 6 := memD.mpr ((memD.mp hw).trans (by norm_num))
    have hum : u w ∈ D 200 := memD.mpr (by
      linarith [normU hu hu0 hud hw', memD.mp hw])
    have hbu : w + b w ∈ D 6 := memD.mpr (by
      linarith [norm_add_le w (b w), hbb w hw, memD.mp hw])
    rw [value_restrict_eq hu hw', value_restrict_eq hm hum, value_restrict_eq hb hw,
      value_restrict_eq hu hbu]
    have hlu : Tendsto (fun n => U (seq n) w) atTop (𝓝[D 200] (u w)) := by
      rw [(openD 200).nhdsWithin_eq hum]
      exact lu.tendsto_at hw'
    have hlb : Tendsto (fun n => w + B (seq n) w) atTop (𝓝[D 6] (w + b w)) := by
      rw [(openD 6).nhdsWithin_eq hbu]
      exact tendsto_const_nhds.add (lb.tendsto_at hw)
    have left := lm.tendsto_comp ((hm.2 _ hum).continuousAt.continuousWithinAt) hum hlu
    have right := lu.tendsto_comp ((hu.2 _ hbu).continuousAt.continuousWithinAt) hbu hlb
    exact tendsto_nhds_unique left
      (right.congr fun n => ((hF (seq n)).2.2.2.2.2.2.2.2 w hw).symm)


private theorem nonzero_B {τ : ℝ} (hτ : 0 < τ) {p : Triple} (hp : p ∈ family τ) :
    ¬ EqOn (value p.2.2) 0 (D 3) := by
  intro hzero
  let U := value p.2.1
  let M := value p.1
  have hU0 : U 0 = 0 := hp.2.2.2.2.1
  have hz3 : (0 : ℂ) ∈ D 3 := memD.mpr (by norm_num)
  have hz6 : (0 : ℂ) ∈ D 6 := memD.mpr (by norm_num)
  have hz200 : (0 : ℂ) ∈ D 200 := memD.mpr (by norm_num)
  have hUa : AnalyticAt ℂ U 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [(openD 6).mem_nhds hz6] with z hz using hp.2.2.2.1.2 z hz
  have hopen := hUa.eventually_constant_or_nhds_le_map_nhds.resolve_left (fun h => by
    have hder : deriv U 0 = 0 := (Filter.EventuallyEq.deriv_eq
      (show U =ᶠ[𝓝 (0 : ℂ)] (fun _ => U 0) from h)).trans (deriv_const _ _)
    have hb := hp.2.2.2.2.2.1 0 hz6
    change ‖deriv U 0 - 1‖ ≤ 1 / 4 at hb
    norm_num [hder] at hb)
  have hMid : M =ᶠ[𝓝 (0 : ℂ)] id := by
    rw [← hU0]
    apply hopen
    apply Filter.mem_map.mpr
    filter_upwards [(openD 3).mem_nhds hz3] with z hz
    have h := hp.2.2.2.2.2.2.2.2 z hz
    have hbz : value p.2.2 z = 0 := hzero hz
    simpa [hbz] using h
  have hMa : AnalyticOnNhd ℂ M (D 200) :=
    (show DifferentiableOn ℂ M (D 200) from
      fun z hz => (hp.1.1.2 z hz).differentiableWithinAt).analyticOnNhd (openD 200)
  have heq := (hMa.sub (fun _ _ => analyticAt_id)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 200).isPreconnected hz200
    (hMid.mono fun z h => by simpa [Pi.sub_apply] using sub_eq_zero.mpr h)
  obtain ⟨z, hz, ht⟩ := hp.2.2.1
  have hz' : z ∈ D 200 := memD.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num))
  have he : M z - z = 0 := heq hz'
  change ‖M z - z‖ = τ at ht
  rw [he, norm_zero] at ht
  exact hτ.ne' ht.symm

private theorem line_mem {upper : Bool} {x t : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (1 : ℝ) 2) :
    linePoint upper x t ∈ closedBall (0 : ℂ) (5 / 2) := by
  have hs : ‖linePoint upper x t‖ ^ 2 = x ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    cases upper <;> simp [linePoint, pow_two]
  have hx' : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have ht' : t ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ t by linarith [ht.1]) (sub_nonneg.mpr ht.2), ht.2]
  rw [mem_closedBall_zero_iff]
  nlinarith [sq_nonneg (‖linePoint upper x t‖ - 5 / 2)]

private theorem line_in_D {upper : Bool} {x t : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (1 : ℝ) 2) : linePoint upper x t ∈ D 3 :=
  memD.mpr ((mem_closedBall_zero_iff.mp (line_mem hx ht)).trans_lt (by norm_num))

private local instance : CompactSpace CapHeight := isCompact_iff_compactSpace.mp isCompact_Icc
private local instance : CompactSpace CapAbscissa := isCompact_iff_compactSpace.mp isCompact_Icc
private local instance : Nonempty CapHeight := ⟨⟨1, by norm_num⟩⟩
private local instance : Nonempty CapAbscissa := ⟨⟨0, by norm_num⟩⟩

private theorem lineNorm_continuous (upper : Bool) :
    Continuous (fun p : (DiskMap 3 × CapHeight) × CapAbscissa =>
      ‖value p.1.1 (linePoint upper p.2 p.1.2)‖) := by
  let loc (p : (DiskMap 3 × CapHeight) × CapAbscissa) : D 3 :=
    ⟨linePoint upper p.2 p.1.2, line_in_D p.2.property p.1.2.property⟩
  have hloc : Continuous loc := by
    apply Continuous.subtype_mk
    cases upper <;> simp only [linePoint, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have heq (p : (DiskMap 3 × CapHeight) × CapAbscissa) :
      value p.1.1 (linePoint upper p.2 p.1.2) = p.1.1 (loc p) :=
    value_apply _ (loc p).property
  simp only [heq]
  exact (continuous_fst.fst.eval hloc).norm

private theorem minimum_continuous (upper : Bool) :
    Continuous (fun p : DiskMap 3 × CapHeight => capMinimum upper p.1 p.2) := by
  simpa only [capMinimum, iInf, image_univ] using
    (isCompact_univ (X := CapAbscissa)).continuous_sInf (lineNorm_continuous upper)

theorem capFunctionalContinuous : capFunctionalContinuous_type := by
  intro upper
  change Continuous (fun B : DiskMap 3 => ⨆ t : CapHeight, capMinimum upper B t)
  simpa only [iSup, image_univ] using
    (isCompact_univ (X := CapHeight)).continuous_sSup (minimum_continuous upper)

theorem capFunctionalBound : capFunctionalBound_type := by
  intro upper B m
  let f := capMinimum upper B
  have hpair : Continuous (fun t : CapHeight => (B, t)) :=
    continuous_const.prodMk continuous_id
  have hfc : Continuous f := by
    have hc := (minimum_continuous upper).comp hpair
    change Continuous (fun t : CapHeight => capMinimum upper B t) at hc
    exact hc
  have hfb : IsCompact (range f) := isCompact_range hfc
  have hline (t : CapHeight) : Continuous (fun x : CapAbscissa =>
      ‖value B (linePoint upper x t)‖) := by
    have hpair : Continuous (fun x : CapAbscissa => ((B, t), x)) :=
      continuous_const.prodMk continuous_id
    have hc := (lineNorm_continuous upper).comp hpair
    change Continuous (fun x : CapAbscissa => ‖value B (linePoint upper x t)‖) at hc
    exact hc
  have hval (t : CapHeight) : m ≤ f t ↔
      ∀ x : CapAbscissa, m ≤ ‖value B (linePoint upper x t)‖ := by
    change m ≤ sInf (range (fun x : CapAbscissa => ‖value B (linePoint upper x t)‖)) ↔ _
    have hb := (isCompact_range (hline t)).bddBelow
    exact ⟨fun h x => h.trans (csInf_le hb (mem_range_self x)),
      fun h => le_csInf (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)⟩
  change m ≤ sSup (range f) ↔ _
  constructor
  · intro hm
    obtain ⟨t, ht⟩ := hfb.sSup_mem (range_nonempty f)
    have ht' : m ≤ f t := ht ▸ hm
    exact ⟨t, t.property, fun x hx => (hval t).mp ht' ⟨x, hx⟩⟩
  · rintro ⟨t, ht, h⟩
    let t' : CapHeight := ⟨t, ht⟩
    have hm : m ≤ f t' := (hval t').mpr fun x => h x x.property
    have hmem : f t' ∈ range f := mem_range_self t'
    have hle : f t' ≤ sSup (range f) := le_csSup hfb.bddAbove hmem
    exact hm.trans hle

private theorem some_height {τ : ℝ} (hτ : 0 < τ) {p : Triple} (hp : p ∈ family τ)
    (upper : Bool) : ∃ a > 0, ∃ t ∈ Icc (1 : ℝ) 2,
      ∀ x ∈ Icc (0 : ℝ) 1, a ≤ ‖value p.2.2 (linePoint upper x t)‖ := by
  let B := value p.2.2
  let K := closedBall (0 : ℂ) (5 / 2)
  have hKD : K ⊆ D 3 := fun z hz =>
    memD.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num))
  have hBa : AnalyticOnNhd ℂ B (D 3) :=
    (show DifferentiableOn ℂ B (D 3) from
      fun z hz => (hp.2.2.2.2.2.2.1.2 z hz).differentiableWithinAt).analyticOnNhd (openD 3)
  have hdis := (hBa.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_ball (0 : ℂ) 3).isPreconnected).resolve_left (nonzero_B hτ hp)
  have hfin := (isCompact_closedBall (0 : ℂ) (5 / 2)).finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono hKD hdis)
  let height (z : ℂ) : ℝ := if upper then z.im else -z.im
  have hnot : ¬ Icc (1 : ℝ) 2 ⊆ height '' (K \ {z | B z ≠ 0}) :=
    fun hsub => (Icc_infinite (by norm_num : (1 : ℝ) < 2)) ((hfin.image height).subset hsub)
  obtain ⟨t, ht, havoid⟩ := not_subset.mp hnot
  have hn (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : B (linePoint upper x t) ≠ 0 := by
    intro heq
    apply havoid
    refine ⟨_, ⟨line_mem hx ht, fun h => h heq⟩, ?_⟩
    cases upper <;> simp [height, linePoint]
  have hc : ContinuousOn (fun x => ‖B (linePoint upper x t)‖) (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.norm
    have hline : Continuous (fun x => linePoint upper x t) := by
      unfold linePoint
      fun_prop
    exact (show ContinuousOn B (D 3) from
      fun z hz => (hp.2.2.2.2.2.2.1.2 z hz).continuousAt.continuousWithinAt).comp
      hline.continuousOn (fun x hx => line_in_D hx ht)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hc
  exact ⟨_, norm_pos_iff.mpr (hn x hx), t, ht, fun y hy => hmin hy⟩

private theorem uniform_height {τ : ℝ} (hτ : 0 < τ) (hc : IsCompact (family τ))
    (upper : Bool) : ∃ a > 0, ∀ p ∈ family τ, ∃ t ∈ Icc (1 : ℝ) 2,
      ∀ x ∈ Icc (0 : ℝ) 1, a ≤ ‖value p.2.2 (linePoint upper x t)‖ := by
  by_cases hne : (family τ).Nonempty
  · let f (p : Triple) := capFunctional upper p.2.2
    have hf : Continuous f := (capFunctionalContinuous upper).comp (continuous_snd.snd)
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne hf.continuousOn
    obtain ⟨a, ha, hheight⟩ := some_height hτ hp upper
    have hpos : 0 < f p := ha.trans_le ((capFunctionalBound upper p.2.2 a).mpr hheight)
    exact ⟨f p, hpos, fun q hq =>
      (capFunctionalBound upper q.2.2 (f p)).mp (hmin hq)⟩
  · exact ⟨1, zero_lt_one, fun p hp => (hne ⟨p, hp⟩).elim⟩

theorem capBounds : capBounds_type := by
  classical
  have hex (τ : ℝ) (hτ : 0 < τ ∧ τ < 1 / 100) : ∃ m, IsCapBound τ m := by
    by_cases he : family τ = ∅
    · exact ⟨1, by norm_num, fun _ => rfl, by simp [he]⟩
    obtain ⟨a, ha, hA⟩ := uniform_height hτ.1 (familyCompact τ hτ.1 hτ.2) true
    obtain ⟨b, hb, hB⟩ := uniform_height hτ.1 (familyCompact τ hτ.1 hτ.2) false
    refine ⟨min a b, lt_min ha hb, fun h => (he h).elim, ?_⟩
    intro p hp upper
    cases upper
    · obtain ⟨t, ht, ht'⟩ := hB p hp
      exact ⟨t, ht, fun x hx => (min_le_right a b).trans (ht' x hx)⟩
    · obtain ⟨t, ht, ht'⟩ := hA p hp
      exact ⟨t, ht, fun x hx => (min_le_left a b).trans (ht' x hx)⟩
  refine ⟨fun τ => if h : 0 < τ ∧ τ < 1 / 100 then (hex τ h).choose else 1, ?_⟩
  intro τ ha hb
  simpa only [dite_eq_left (And.intro ha hb)] using (hex τ ⟨ha, hb⟩).choose_spec

end YeChenII
