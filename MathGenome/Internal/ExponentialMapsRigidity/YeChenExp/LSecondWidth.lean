import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSecondWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LBranchBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Asymptotics.Lemmas

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L231
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L232
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftImage
noncomputable section

open Filter Function MeasureTheory Set
open scoped Asymptotics ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open Base (disk UnivalentOn planeArea)
open CPuzzleDef CWidthDef LEntries Limits LMarkedBranches Scales LBranchBounds

private theorem secondWidth_uniformError {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ}
    (hE : FirstEntrySource c Γ μ E) (hreg : MRegime.MRegime c μ)
    {x : ℕ → ℂ} (hx : ∀ n, x n ∈ E) : M131.UniformDiskError μ x := by
  intro ε hε
  have he := hE.2.2.2.2.2.1.1.and
    (hE.2.2.2.2.2.1.2.eventually (gt_mem_nhds hε))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  refine ⟨δ, hδ, fun n t ht htδ => ?_⟩
  have htball : t ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htδ
  obtain ⟨hb, hs⟩ := hsub htball ht
  have hmean := (le_csSup hb ⟨x n, hx n, rfl⟩).trans_lt hs
  change (∫ z in disk (x n) t, ‖μ z - μ (x n)‖ ∂planeArea) / (Real.pi * t ^ 2) < ε
    at hmean
  obtain ⟨hmeas, A, _, _, hA⟩ := hreg.1.2.2.2.1
  have hnorm : ∀ᵐ z ∂planeArea, ‖μ z‖ ≤ 1 := hA.2.mono fun z hz => by
    change ‖μ z‖ = _ at hz
    rw [hz]
    by_cases hzA : z ∈ A <;> simp [hzA]
  have hi : IntegrableOn μ (disk (x n) t) planeArea :=
    (integrableOn_const (C := (1 : ℝ)) (measure_ball_lt_top (μ := planeArea)).ne).mono'
      (hmeas.restrict.aestronglyMeasurable) (ae_restrict_of_ae hnorm)
  have hj : IntegrableOn (fun z => μ z - μ (x n)) (disk (x n) t) planeArea := hi.sub (integrableOn_const (C := μ (x n))
    (measure_ball_lt_top (μ := planeArea)).ne)
  rw [← ofReal_integral_norm_eq_lintegral_enorm hj]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    (by simpa [mul_comm] using (div_lt_iff₀ (by positivity : 0 < Real.pi * t ^ 2)).mp hmean)

open private initialOrbit_separated from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds

private theorem secondWidth_time_diverges {ι : Type} {L : Filter ι}
    {c : ℂ} {E : Set ℂ} {x : ι → ℂ} {q : ι → ℕ} (hc : c ≠ 0)
    (hb : Bornology.IsBounded E) (hz : 0 ∉ closure E) (hx : ∀ p, x p ∈ E)
    (hterm : Tendsto (fun p => (Exp.f c)^[q p] (x p)) L (𝓝 0)) :
    Tendsto q L atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  obtain ⟨d, hd, hsep⟩ := initialOrbit_separated hc hb hz N
  filter_upwards [hterm.norm.eventually (gt_mem_nhds (by simpa using hd))] with p hp
  exact (not_le.mp fun hq => (not_lt_of_ge (hsep (q p) hq (x p) (hx p))) hp).le

private def secondWidthAffine (a : ℂ) (t : ℝ) (z : ℂ) : ℂ := a + (t : ℂ) * (z - 1)

private theorem secondWidthAffine_differentiable (a : ℂ) (t : ℝ) :
    Differentiable ℂ (secondWidthAffine a t) := by
  exact (differentiable_const a).add
    ((differentiable_id.sub_const (1 : ℂ)).const_mul (t : ℂ))

private theorem secondWidthAffine_injective (a : ℂ) {t : ℝ} (ht : 0 < t) :
    Injective (secondWidthAffine a t) := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  intro z v he
  have hsub : z - 1 = v - 1 := mul_left_cancel₀ htC (add_left_cancel he)
  exact sub_left_injective hsub

private theorem secondWidth_affineLift {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m : ℕ}
    {r H c₀ C : ℝ} {ρ : ℕ → ℝ} {h : ℕ → ℂ → ℂ} (hr : 0 < r) (hq : 1 ≤ q)
    (hb : HasRescaledBranchBounds c Γ x q m r H c₀ C ρ h) :
    let a := rescaledLagPoint c x r q 0
    let t := c₀ * min 1 (relativeWidth c Γ x q m q)
    let V := disk 1 1
    0 < t ∧ ∃ J : ℂ → ℂ, J 1 = x ∧ UnivalentOn V J ∧
      EqOn (fun z => (Exp.f c)^[q] (J z) / (r : ℂ)) (secondWidthAffine a t) V := by
  let a := rescaledLagPoint c x r q 0
  let t := c₀ * min 1 (relativeWidth c Γ x q m q)
  let γ := rescaledHistoryBranch r a h q
  let A := secondWidthAffine a t
  obtain ⟨_, ht, _, hγ, hmark, hinv, _, _, _⟩ := hb.2.2 q hq le_rfl
  change 0 < t at ht
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hmap : MapsTo A (disk 1 1) (disk a t) := by
    intro z hz
    change dist z 1 < 1 at hz
    change dist (a + (t : ℂ) * (z - 1)) a < t
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, mul_lt_iff_lt_one_right ht]
    rwa [dist_eq_norm] at hz
  refine ⟨ht, fun z => (r : ℂ) * γ (A z), ?_, ⟨⟨Metric.isOpen_ball, ?_⟩, ?_⟩, ?_⟩
  · have hA : A 1 = a := by simp [A, secondWidthAffine]
    change (r : ℂ) * γ (A 1) = x
    change γ a = rescaledLagPoint c x r q q at hmark
    rw [hA, hmark]
    change (r : ℂ) * ((Exp.f c)^[q - q] x / (r : ℂ)) = x
    rw [Nat.sub_self, iterate_zero_apply, mul_div_cancel₀ _ hrC]
  · intro z hz
    exact ((hγ.1.2 _ (hmap hz)).comp z (secondWidthAffine_differentiable a t z)).const_mul _
  · intro z hz v hv he
    exact secondWidthAffine_injective a ht (hγ.2 (hmap hz) (hmap hv) (mul_left_cancel₀ hrC he))
  · intro z hz
    exact hinv (hmap hz)

private theorem secondWidth_rowLimitBound
    (hLift : LLiftImage.liftImage_regular_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    (hreg : MRegime.MRegime c μ) (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r)
    (hE : FirstEntrySource c Γ μ E) {w : ℂ}
    (hw : w ∈ MSingularSet.closedSingularSet c U r)
    {x a : ℕ → ℂ} {q : ℕ → ℕ} {t : ℕ → ℝ} {a₀ : ℂ} {t₀ : ℝ}
    (hx : ∀ n, x n ∈ E)
    (hJ : ∀ᶠ n in freeFilter U, 1 ≤ q n ∧ 0 < t n ∧
      ∃ J : ℂ → ℂ, J 1 = x n ∧ UnivalentOn (disk 1 1) J ∧
        EqOn (fun z => (Exp.f c)^[q n] (J z) / (r n : ℂ))
          (secondWidthAffine (a n) (t n)) (disk 1 1))
    (ha : Tendsto a (freeFilter U) (𝓝 a₀))
    (ht : Tendsto t (freeFilter U) (𝓝 t₀)) : t₀ ≤ ‖a₀ - w‖ := by
  by_contra! hbad
  -- A radius larger than the distance to the mark would put it in the lift image.
  have htpos : 0 < t₀ := (norm_nonneg _).trans_lt hbad
  let V : Set ℂ := disk 1 1
  let P (n : ℕ) (J : ℂ → ℂ) : Prop := J 1 = x n ∧ UnivalentOn V J ∧
    EqOn (fun z => (Exp.f c)^[q n] (J z) / (r n : ℂ)) (secondWidthAffine (a n) (t n)) V
  classical
  let J (n : ℕ) : ℂ → ℂ := if h : ∃ J, P n J then h.choose else fun _ => x n
  have hJP : ∀ᶠ n in freeFilter U, 1 ≤ q n ∧ 0 < t n ∧ P n (J n) :=
    hJ.mono fun n ⟨hq, ht, h⟩ => by
      change ∃ J, P n J at h
      exact ⟨hq, ht, by simpa only [J, dite_eq_left h] using h.choose_spec⟩
  have hcenter (n : ℕ) : J n 1 = x n := by
    by_cases h : ∃ J, P n J
    · simpa only [J, dite_eq_left h] using h.choose_spec.1
    · simp [J, h]
  let B (n : ℕ) (z : ℂ) := (Exp.f c)^[q n] (J n z) / (r n : ℂ)
  have h1 : (1 : ℂ) ∈ V := Metric.mem_ball_self zero_lt_one
  have hdomain : D12Complex.IsDomain V :=
    ⟨⟨1, h1⟩, Metric.isOpen_ball, (convex_ball (1 : ℂ) 1).isPreconnected⟩
  have hbounded : ∃ R : ℝ, ∀ᶠ n in freeFilter U, ‖J n 1‖ ≤ R := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hE.1
    exact ⟨R, Eventually.of_forall fun n => hcenter n ▸ hR _ (hx n)⟩
  have hunit (n : ℕ) : ‖μ (J n 1)‖ = 1 := by
    rw [hcenter]
    exact (hE.2.2.2.2.1 _ (hx n)).1
  have herr : M131.UniformDiskError μ (fun n => J n 1) := by
    simpa only [hcenter] using secondWidth_uniformError hE hreg hx
  have huni : ∀ᶠ n in freeFilter U, 1 ≤ q n ∧ UnivalentOn V (J n) ∧ UnivalentOn V (B n) := by
    filter_upwards [hJP] with n ⟨hq, htn, _, hJuni, heq⟩
    refine ⟨hq, hJuni, ⟨Metric.isOpen_ball, ?_⟩, ?_⟩
    · intro z hz
      exact (secondWidthAffine_differentiable (a n) (t n) z).congr_of_eventuallyEq
        (heq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz))
    · intro z hz v hv h
      exact secondWidthAffine_injective (a n) htn ((heq hz).symm.trans (h.trans (heq hv)))
  have hconv : CompactConvergesOn (freeFilter U) (fun _ => V) V B
      (secondWidthAffine a₀ t₀) := by
    intro K _ hKV
    refine ⟨Eventually.of_forall fun _ => hKV, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have ha' := (Metric.tendsto_nhds.mp ha) (ε / 2) hε2
    have ht' := (Metric.tendsto_nhds.mp ht) (ε / 2) hε2
    filter_upwards [hJP, ha', ht'] with n ⟨_, _, _, _, heq⟩ han htn z hz
    have hzV := hKV hz
    have hz1 : ‖z - 1‖ ≤ 1 := by simpa only [dist_eq_norm] using (show dist z 1 < 1 from hzV).le
    have hzEq : B n z = secondWidthAffine (a n) (t n) z := heq hzV
    rw [dist_comm, hzEq, dist_eq_norm, secondWidthAffine, secondWidthAffine]
    have he : a n + (t n : ℂ) * (z - 1) - (a₀ + (t₀ : ℂ) * (z - 1)) =
        (a n - a₀) + (((t n - t₀ : ℝ) : ℂ) * (z - 1)) := by push_cast; ring
    rw [he]
    have hmul : ‖((t n - t₀ : ℝ) : ℂ) * (z - 1)‖ ≤ |t n - t₀| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hz1
    rw [dist_eq_norm] at han
    rw [Real.dist_eq] at htn
    exact (norm_add_le _ _).trans_lt (by linarith)
  have htC : (t₀ : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
  let v : ℂ := 1 + (w - a₀) / (t₀ : ℂ)
  have hv : v ∈ V := by
    change dist (1 + (w - a₀) / (t₀ : ℂ)) 1 < 1
    rw [dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos htpos, div_lt_one htpos, norm_sub_rev]
    exact hbad
  have hvw : secondWidthAffine a₀ t₀ v = w := by
    dsimp [secondWidthAffine, v]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ htC, add_sub_cancel]
  have hB1 : secondWidthAffine a₀ t₀ 1 = a₀ := by simp [secondWidthAffine]
  have hnotconst : ∃ z ∈ V, ∃ z' ∈ V,
      secondWidthAffine a₀ t₀ z ≠ secondWidthAffine a₀ t₀ z' := by
    refine ⟨1, h1, 1 + (1 / 2 : ℂ), ?_, ?_⟩
    · change dist (1 + (1 / 2 : ℂ)) 1 < 1
      rw [dist_eq_norm, add_sub_cancel_left, norm_div]
      norm_num
    · rw [hB1, secondWidthAffine, add_sub_cancel_left]
      intro he
      exact (mul_ne_zero htC (by norm_num : (1 / 2 : ℂ) ≠ 0)) (by linear_combination -he)
  obtain ⟨himage, hdisj⟩ := hLift c μ Γ U r (fun _ => V) V J q (secondWidthAffine a₀ t₀)
    hreg hΓ hr hdomain h1 hbounded hunit herr huni hconv hnotconst
  exact (hdisj (himage ⟨v, hv, hvw⟩)) hw

private theorem secondWidth_compactLimit {X : Type} [TopologicalSpace X]
    {U : FreeUltrafilter} {f : ℕ → X} {K : Set X} (hK : IsCompact K)
    (h : ∀ᶠ n in freeFilter U, f n ∈ K) :
    ∃ z ∈ K, Tendsto f (freeFilter U) (𝓝 z) := by
  obtain ⟨z, hz, hlim⟩ := hK.ultrafilter_le_nhds' (U.1.map f) (Ultrafilter.mem_map.mpr h)
  exact ⟨z, hz, hlim⟩

theorem secondHistoryWidth_conditional
    (hSupport : L231.entrySupport_subset_closedSingularSet_type)
    (hWidths : L232.positiveWidthsZeroInfimum_type)
    (hLift : LLiftImage.liftImage_regular_type) :
    Specs.YeChenExp.LSecondWidth.secondHistoryWidth_type := by
  intro c Γ E μ U V r α ν hreg hΓ hr hE hα hν m w x hx T
    l L Q e hT he q x' d hx' hd a hnear hlow
  let W p := relativeWidth c Γ (x' p) (q p) m (q p)
  have hwB := (hSupport hreg hΓ hE hr hα hν).2.1 hx.1
  have hw0 : w ≠ 0 := fun h => hwB.2 (h ▸ mem_insert _ _)
  have ha : Tendsto a L (𝓝 w) := by
    have h := hnear.trans_tendsto he
    simpa only [zero_add, sub_add_cancel] using h.add
      (tendsto_const_nhds (x := w) (f := L))
  have hscale : Tendsto (fun p : ℕ × ℕ => r p.2) L (𝓝 0) :=
    hr.2.comp (tendsto_snd.mono_left curry_le_prod)
  have hterm : Tendsto (fun p => (Exp.f c)^[q p] (x' p)) L (𝓝 0) := by
    have hcscale := tendsto_ofReal_iff.mpr hscale
    convert hcscale.mul ha using 1
    · funext p
      have hn : (r p.2 : ℂ) ≠ 0 := by exact_mod_cast (hr.1 p.2).ne'
      change (Exp.f c)^[q p] (x' p) =
        (r p.2 : ℂ) * ((Exp.f c)^[q p - 0] (x' p) / (r p.2 : ℂ))
      rw [Nat.sub_zero, mul_div_cancel₀ _ hn]
    · simp
  have hq := secondWidth_time_diverges hreg.1.1 hE.1 hE.2.2.2.1 hx' hterm
  obtain ⟨H, c₀, C, _, hc₀, _, hbranches⟩ :=
    rescaledBranchBounds L c μ Γ m w d hreg hΓ hw0 hd
  have hb := hbranches (fun p : ℕ × ℕ => r p.2) x' q
    (Eventually.of_forall fun p => hr.1 p.2) hscale ha
    (hlow.mono fun p hp i _ hi => hp i hi)
  have hadm : ∀ᶠ p in L, PuzzleAdmissible c Γ (x' p) (q p) m :=
    hb.mono fun _ ⟨_, _, h⟩ => h.1.1
  refine ⟨hq, hadm, ?_⟩
  let t p := c₀ * min 1 (W p)
  have hlift : ∀ᶠ p in L, 1 ≤ q p ∧ 0 < t p ∧
      ∃ J : ℂ → ℂ, J 1 = x' p ∧ UnivalentOn (disk 1 1) J ∧
        EqOn (fun z => (Exp.f c)^[q p] (J z) / (r p.2 : ℂ))
          (secondWidthAffine (a p) (t p)) (disk 1 1) := by
    filter_upwards [tendsto_atTop.mp hq 1, hb] with p hqp ⟨ρ, g, hg⟩
    exact ⟨hqp, secondWidth_affineLift (hr.1 p.2) hqp hg⟩
  have hepos (h : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in l, δ ≤ e (h, n) := by
    obtain ⟨hp, hlim⟩ := (hWidths hreg hΓ hr hE hα hν m hx).2.1
      (fun n => T (h, n)) (hT h)
    obtain ⟨δ, hδ, hδlim⟩ := EReal.exists_between_coe_real hp
    refine ⟨δ, EReal.coe_pos.mp hδ, ?_⟩
    exact (hlim.eventually (lt_mem_nhds hδlim)).mono fun n hn =>
      (EReal.coe_lt_coe_iff.mp hn).le
  have hab : ∀ᶠ p in L, a p ∈ Metric.closedBall w 1 :=
    ha.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)
  have htb : ∀ᶠ p in L, t p ∈ Icc 0 c₀ :=
    hlift.mono fun p hp => ⟨hp.2.1.le,
      mul_le_of_le_one_right hc₀.le (min_le_left _ _)⟩
  have ht_small : t =o[L] e := by
    refine Asymptotics.IsLittleO.of_bound fun ε hε => eventually_curry_iff.mpr ?_
    have hclose := hnear.bound (half_pos hε)
    filter_upwards [eventually_curry_iff.mp hlift, eventually_curry_iff.mp hab,
      eventually_curry_iff.mp htb, eventually_curry_iff.mp hclose] with h hl haK htK hclose
    obtain ⟨δ, hδ, hδev⟩ := hepos h
    obtain ⟨a₀, _, ha₀⟩ := secondWidth_compactLimit (isCompact_closedBall w 1) haK
    obtain ⟨t₀, _, ht₀⟩ := secondWidth_compactLimit isCompact_Icc htK
    have hlimit := secondWidth_rowLimitBound hLift hreg hΓ hr hE hwB.1
      (fun n => hx' (h, n)) hl ha₀ ht₀
    -- Use the row's lower bound for e to turn a failed ratio bound into
    -- a strictly positive gap that persists in the inner limit.
    have hrow : ∀ᶠ n in l, t (h, n) ≤ ε * e (h, n) := by
      by_contra hcontra
      have hlarge := U.1.eventually_not.mpr hcontra
      have hgap : ∀ᶠ n in l, ε / 2 * δ ≤ t (h, n) - ‖a (h, n) - w‖ := by
        filter_upwards [hlarge, hclose, hδev] with n hn hc hd'
        rw [Real.norm_eq_abs, abs_of_pos (hδ.trans_le hd')] at hc
        have hm := mul_le_mul_of_nonneg_left hd' (half_pos hε).le
        linarith [lt_of_not_ge hn]
      have hlim : Tendsto (fun n => t (h, n) - ‖a (h, n) - w‖) l
          (𝓝 (t₀ - ‖a₀ - w‖)) := ht₀.sub ((ha₀.sub tendsto_const_nhds).norm)
      have : NeBot l := U.1.neBot
      have := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hgap
      linarith [mul_pos (half_pos hε) hδ]
    filter_upwards [hrow, htK, hδev] with n hn htn hen
    simpa only [Real.norm_eq_abs, abs_of_nonneg htn.1, abs_of_pos (hδ.trans_le hen)] using hn
  have ht0 := ht_small.trans_tendsto he
  have htW : ∀ᶠ p in L, t p = c₀ * W p := by
    filter_upwards [ht0.eventually (gt_mem_nhds hc₀)] with p hp
    have hmin : min 1 (W p) < 1 := by
      apply (lt_of_mul_lt_mul_left ?_ hc₀.le)
      simpa [t] using hp
    rw [min_lt_iff] at hmin
    rcases hmin with h | h
    · exact (lt_irrefl _ h).elim
    · simp [t, min_eq_right h.le]
  have hback : (fun p => c₀⁻¹ * t p) =ᶠ[L] W := htW.mono fun p hp => by
    change c₀⁻¹ * t p = W p
    rw [hp, ← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
  exact (ht_small.const_mul_left c₀⁻¹).congr' hback EventuallyEq.rfl

end YeChenExp

theorem _root_.«YeChenExp».«secondHistoryWidth» : _root_.«Specs».«YeChenExp».«LSecondWidth».«secondHistoryWidth_type» :=
  @_root_.«YeChenExp».«secondHistoryWidth_conditional» (@_root_.«YeChenExp».«entrySupport_subset_closedSingularSet») (@_root_.«YeChenExp».«positiveWidthsZeroInfimum») (@_root_.«YeChenExp».«liftImage_regular»)
