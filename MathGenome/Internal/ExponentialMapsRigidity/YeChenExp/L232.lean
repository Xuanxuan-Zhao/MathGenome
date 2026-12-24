import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L232
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSmallReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Analysis.Complex.LocallyUniformLimit

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInfimum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallReturns
noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.Base (disk UnivalentOn)
open Specs.YeChenExp.LEntries (FirstEntrySource IsEntryRadius orbitFirstEntryTime rescaledFirstEntry)
open Specs.YeChenExp.LMarkedBranches (rescaledLagPoint)
open Specs.YeChenExp.L232 (forwardMinimum)

local notation "F" => Specs.YeChenExp.Scales.rescaledIterate
local notation "f₀" => Specs.YeChenExp.Exp.f

private theorem rescaled_differentiable (c : ℂ) (r i n) :
    Differentiable ℂ (F c r i n) := by
  have hf : Differentiable ℂ (f₀ c) := by unfold Specs.YeChenExp.Exp.f; fun_prop
  have hi := hf.iterate (i n)
  unfold Specs.YeChenExp.Scales.rescaledIterate
  fun_prop

private theorem univalent_of_affine_limit {P : Type*} {l : Filter P}
    {G : P → ℂ → ℂ} {a : P → ℂ} {η : P → ℝ} {d : ℝ}
    (hd : 0 < d) (hη : ∀ p, 0 < η p)
    (hG : ∀ p, Differentiable ℂ (G p))
    (hlim : TendstoLocallyUniformlyOn
      (fun p z => (G p (a p + (η p : ℂ) * z) - a p) / (η p : ℂ)) id l (disk 0 d)) :
    ∀ᶠ p in l, UnivalentOn (disk (a p) ((d / 2) * η p)) (G p) := by
  let H (p : P) (z : ℂ) := (G p (a p + (η p : ℂ) * z) - a p) / (η p : ℂ)
  have hH (p : P) : Differentiable ℂ (H p) := by
    dsimp [H]
    have hp := hG p
    fun_prop
  have hder := hlim.deriv (.of_forall fun p => (hH p).differentiableOn) isOpen_ball
  have hcompact : closedBall (0 : ℂ) (d / 2) ⊆ disk 0 d :=
    fun z hz => lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith)
  have hbound := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact (s := disk 0 d) isOpen_ball).mp
      hder _ hcompact (isCompact_closedBall _ _)) (1 / 2) (by norm_num)
  filter_upwards [hbound] with p hp
  have hdiff (z : ℂ) : DifferentiableAt ℂ (fun t => H p t - t) z :=
    (hH p z).sub differentiableAt_id
  have hsmall (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (d / 2)) :
      ‖deriv (fun t => H p t - t) z‖ ≤ 1 / 2 := by
    have hh := hp z hz
    have he : deriv (fun t => H p t - t) z = deriv (H p) z - 1 :=
      ((hH p z).hasDerivAt.sub (hasDerivAt_id' z)).deriv
    rw [he]
    rw [dist_eq_norm, norm_sub_rev] at hh
    simpa [Function.comp_def, H] using hh.le
  have hinj : InjOn (H p) (closedBall (0 : ℂ) (d / 2)) := by
    intro z hz v hv heq
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hdiff z) hsmall
      (convex_closedBall _ _) hz hv
    have he : (H p v - v) - (H p z - z) = -(v - z) := by rw [heq]; ring
    rw [he, norm_neg] at hh
    have hn : ‖v - z‖ = 0 := by linarith [norm_nonneg (v - z)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  refine ⟨⟨isOpen_ball, fun z _ => hG p z⟩, ?_⟩
  have hc : (η p : ℂ) ≠ 0 := by exact_mod_cast (hη p).ne'
  let Z (z : ℂ) := (z - a p) / (η p : ℂ)
  have hcoord (z : ℂ) : a p + (η p : ℂ) * Z z = z := by
    dsimp [Z]
    field_simp
    ring
  have hmem (z : ℂ) (hz : z ∈ disk (a p) ((d / 2) * η p)) :
      Z z ∈ closedBall (0 : ℂ) (d / 2) := by
    apply mem_closedBall_zero_iff.mpr
    dsimp [Z]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hη p)]
    exact (div_lt_iff₀ (hη p)).mpr (by simpa [Specs.YeChenExp.Base.disk, dist_eq_norm] using hz) |>.le
  intro z hz v hv heq
  have hh : H p (Z z) = H p (Z v) := by simp only [H, hcoord, heq]
  have e := hinj (hmem z hz) (hmem v hv) hh
  rw [← hcoord z, ← hcoord v, e]

private theorem rescaledIterate_apply_lag {c : ℂ} {r : ℕ → ℝ} {n q D j : ℕ} {x : ℂ}
    (hr : 0 < r n) :
    F c r (fun _ => j) n (rescaledLagPoint c x (r n) q D) =
      (f₀ c)^[q - D + j] x / (r n : ℂ) := by
  have hc : (r n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  change (f₀ c)^[j] ((r n : ℂ) * ((f₀ c)^[q - D] x / (r n : ℂ))) / (r n : ℂ) =
    (f₀ c)^[q - D + j] x / (r n : ℂ)
  rw [mul_div_cancel₀ _ hc, ← Function.iterate_add_apply, Nat.add_comm j]

private theorem prefix_univalent {c : ℂ} {r : ℕ → ℝ} {n D j : ℕ} {z : ℂ} {R : ℝ}
    (hr : 0 < r n) (hj : j ≤ D)
    (h : UnivalentOn (disk z R) (F c r (fun _ => D) n)) :
    UnivalentOn (disk z R) (F c r (fun _ => j) n) := by
  refine ⟨⟨isOpen_ball, fun v _ => rescaled_differentiable c r _ n v⟩, ?_⟩
  have hc : (r n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcomp (v : ℂ) :
      F c r (fun _ => D) n v =
        F c r (fun _ => D - j) n (F c r (fun _ => j) n v) := by
    simp only [Specs.YeChenExp.Scales.rescaledIterate, mul_div_cancel₀ _ hc]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
  intro v hv u hu he
  apply h.2 hv hu
  rw [hcomp, hcomp, he]

private theorem relative_modulus_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ (G : ℂ → ℂ) {y v : ℂ} {R : ℝ}, 0 < R →
        UnivalentOn (disk y R) G → (∀ z ∈ disk y R, G z ≠ 0) →
        ‖v - y‖ ≤ R / 2 →
        ‖G y‖ * (1 - K * (‖v - y‖ / R)) ≤ ‖G v‖ := by
  obtain ⟨_, C, _, hC, htwo⟩ :=
    (koebe_twoPoint : Specs.YeChenExp.Koebe.koebe_twoPoint_type) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨4 * C, by positivity, ?_⟩
  intro G y v R hR hG hom hv
  by_cases h : y = v
  · simp [h]
  have hder : R * ‖deriv G y‖ / 4 ≤ ‖G y‖ := by
    apply le_of_not_gt
    intro he
    have hz : (0 : ℂ) ∈ disk (G y) (R * ‖deriv G y‖ / 4) := by
      simpa [Specs.YeChenExp.Base.disk, dist_eq_norm] using he
    obtain ⟨u, hu, hu0⟩ := (quarter : Specs.YeChenExp.Quarter.quarter_type) G y R hR hG hz
    exact hom u hu hu0
  have hq := (htwo G y R hR hG y (mem_closedBall_self (by positivity))
    v (mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))).2 h |>.2
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))] at hq
  have hupper : ‖G v - G y‖ ≤ ‖G y‖ * (4 * C * (‖v - y‖ / R)) := by
    have hh := mul_le_mul_of_nonneg_right hder (by positivity : 0 ≤ C * ‖v - y‖)
    calc
      ‖G v - G y‖ ≤ C * ‖deriv G y‖ * ‖v - y‖ := hq
      _ ≤ ‖G y‖ * (4 * C * (‖v - y‖ / R)) := by
        rw [show ‖G y‖ * (4 * C * (‖v - y‖ / R)) =
          (‖G y‖ * (C * ‖v - y‖)) / (R / 4) by field_simp]
        apply (le_div_iff₀ (by positivity : 0 < R / 4)).mpr
        convert hh using 1
        ring
  have ht := norm_sub_norm_le (G y) (G v)
  rw [norm_sub_rev] at ht
  linarith

private theorem eventual_entry_record_lower
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : Specs.YeChenExp.Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {x : ℕ → ℂ}
    (hc : c ≠ 0) (hs : Specs.YeChenExp.Scales.IsScale U r)
    (hE : FirstEntrySource c Γ μ E) (hα : IsEntryRadius c U r α) (hx : ∀ n, x n ∈ E)
    {b : ℝ} (hb : b < α) :
    ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U,
      ∀ k ≤ orbitFirstEntryTime c r α n (x n), b ≤ ‖(f₀ c)^[k] (x n) / (r n : ℂ)‖ := by
  have hcont : Continuous (fun ε : ℝ => α * Real.exp (-ε)) := by fun_prop
  have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ), b < α * Real.exp (-ε) :=
    hcont.continuousAt.eventually (eventually_gt_nhds (by simpa using hb))
  have hnear' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b < α * Real.exp (-ε) :=
    hnear.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hbε, hε⟩ := (hnear'.and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, hrecord⟩ :=
    (firstEntryRecordBounds : Specs.YeChenExp.LEntryBounds.firstEntryRecordBounds_spec)
      hc hE hα ε hε
  filter_upwards [hs.2.eventually (eventually_lt_nhds hδ)] with n hn k hk
  obtain ⟨hbefore, hentry, _⟩ := hrecord n (hs.1 n) hn (x n) (hx n)
  rcases lt_or_eq_of_le hk with hlt | rfl
  · apply hb.le.trans
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs.1 n), le_div_iff₀ (hs.1 n)]
    exact (hbefore k hlt).le
  · exact hbε.le.trans hentry

private theorem rescaled_nonzero {c : ℂ} {r : ℕ → ℝ} {n j : ℕ} (hc : c ≠ 0)
    (hr : 0 < r n) (hj : 0 < j) (z : ℂ) : F c r (fun _ => j) n z ≠ 0 := by
  have hr' : (r n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  apply div_ne_zero _ hr'
  rw [Function.iterate_succ_apply']
  exact mul_ne_zero hc (Complex.exp_ne_zero _)

private theorem forwardMinimum_lower {c : ℂ} {r : ℕ → ℝ} {n i : ℕ} {v : ℂ} {b : ℝ}
    (h : ∀ j ≤ i, b ≤ ‖F c r (fun _ => j) n v‖) : b ≤ forwardMinimum c r n i v :=
  Finset.le_inf' _ _ (fun j hj => h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

private theorem forwardMinimum_le_norm {c : ℂ} {r : ℕ → ℝ} {n i : ℕ} {v : ℂ}
    (hr : 0 < r n) : forwardMinimum c r n i v ≤ ‖v‖ := by
  have hc : (r n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := Finset.inf'_le (f := fun j => ‖F c r (fun _ => j) n v‖)
    (Finset.mem_range.mpr (Nat.zero_lt_succ i) : 0 ∈ Finset.range (i + 1))
  simpa [forwardMinimum, Specs.YeChenExp.Scales.rescaledIterate, mul_div_cancel_left₀ _ hc] using h

private theorem eventually_inner_of_curry {l m : Filter ℕ} [NeBot l] {P : ℕ → Prop}
    (h : ∀ᶠ p in l.curry m, P p.2) : ∀ᶠ n in m, P n :=
  let ⟨_, hn⟩ := (Filter.eventually_curry_iff.mp h).exists
  hn

private theorem liminf_forwardMinimum {U : Specs.YeChenExp.Limits.FreeUltrafilter}
    {c : ℂ} {r : ℕ → ℝ} {i : ℕ → ℕ} {v : ℕ → ℂ} {w : ℂ} {α : ℝ}
    (hr : ∀ n, 0 < r n) (hv : Tendsto v (Specs.YeChenExp.Limits.freeFilter U) (𝓝 w))
    (hl : ∀ b < α, ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U,
      b ≤ forwardMinimum c r n (i n) (v n)) :
    α ≤ (Specs.YeChenExp.Limits.freeFilter U).liminf
      (fun n => forwardMinimum c r n (i n) (v n)) := by
  let l := Specs.YeChenExp.Limits.freeFilter U
  have : NeBot l := U.1.neBot
  have huv : ∀ᶠ n in l, forwardMinimum c r n (i n) (v n) ≤ ‖w‖ + 1 := by
    filter_upwards [hv.norm.eventually (eventually_lt_nhds (lt_add_one ‖w‖))] with n hn
    exact (forwardMinimum_le_norm (hr n)).trans hn.le
  apply le_of_forall_lt
  intro b hb
  obtain ⟨t, hbt, htα⟩ := exists_between hb
  exact hbt.trans_le (le_liminf_of_le
    ((isBoundedUnder_of_eventually_le huv).isCoboundedUnder_ge) (hl t htα))

private theorem disk_subset_of_near {a y : ℂ} {R : ℝ}
    (h : ‖y - a‖ < R) : disk y R ⊆ disk a (2 * R) := by
  intro z hz
  change dist z y < R at hz
  change dist z a < 2 * R
  rw [← dist_eq_norm] at h
  linarith [dist_triangle z y a]

private theorem univalent_mono {f : ℂ → ℂ} {a b : ℂ} {R S : ℝ}
    (h : UnivalentOn (disk a R) f) (hs : disk b S ⊆ disk a R) :
    UnivalentOn (disk b S) f :=
  ⟨⟨isOpen_ball, fun z hz => h.1.2 z (hs hz)⟩, h.2.mono hs⟩

theorem positiveWidthsZeroInfimum_conditional
    (widths : Specs.YeChenExp.LInfimum.markedWidthInfimum_type)
    (returns : Specs.YeChenExp.LSmallReturns.smallReturns_type) :
    Specs.YeChenExp.L232.positiveWidthsZeroInfimum_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hx
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledFirstEntry c r α n (x n)
  let l := Specs.YeChenExp.Limits.freeFilter U
  have : NeBot l := U.1.neBot
  have hc : c ≠ 0 := hreg.1.1
  have hαpos : 0 < α := lt_trans zero_lt_one hα.1.1
  have ha : Tendsto a l (𝓝 w) := hx.2.2
  obtain ⟨hQ, hpos, hinf, hbefore⟩ := widths hreg hΓ hr hE hα hν m hx
  refine ⟨hQ, hpos, hinf, fun i hi => ⟨hbefore i hi, ?_⟩⟩
  let L := l.curry l
  let η (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hη (k : ℕ) : 0 < η k := by dsimp [η]; positivity
  have hηanti : Antitone η := by
    intro k t hkt
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (by exact_mod_cast hkt : (k : ℝ) ≤ (t : ℝ)) 1
  have hηlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hηv : Tendsto η l (𝓝 0) := hηlim.mono_left U.2
  obtain ⟨k, D, γ, d, hd, hrow, hbranch, hinv, hfwd, hpass⟩ :=
    returns hreg hΓ hr hE hα hν m hx U η hη hηanti hηlim
  let y (p : ℕ × ℕ) := rescaledLagPoint c (x p.2) (r p.2) (Q p.2) (D p.1 p.2)
  let R (p : ℕ × ℕ) := (d / 4) * η p.1
  have hR (p : ℕ × ℕ) : 0 < R p := by dsimp [R]; positivity
  have h2R (p : ℕ × ℕ) : 2 * R p = (d / 2) * η p.1 := by dsimp [R]; ring
  have hu := univalent_of_affine_limit (l := L) hd (fun p => hη p.1)
    (fun p => rescaled_differentiable c r (D p.1) p.2) hfwd
  have hprefix : ∀ᶠ p in L, ∀ j ≤ i p.2,
      UnivalentOn (disk (a p.2) (2 * R p)) (F c r (fun _ => j) p.2) := by
    filter_upwards [hu, hpass i hi] with p hp hpassp j hj
    rw [h2R]
    exact prefix_univalent (hr.1 p.2) (hj.trans hpassp.le) hp
  have hD : ∀ᶠ p in L, D p.1 p.2 ≤ Q p.2 :=
    Filter.eventually_curry_iff.mpr (.of_forall fun h =>
      ((hrow h).2.2).mono fun n hn => hn.2.1.trans hn.2.2.1)
  have haw (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in L, ‖a p.2 - w‖ < ε * η p.1 :=
    Filter.eventually_curry_iff.mpr (.of_forall fun h =>
      (Metric.tendsto_nhds.mp ha _ (mul_pos hε (hη h))).mono fun n hn => by
        simpa only [dist_eq_norm] using hn)
  have hya (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in L, ‖y p - a p.2‖ < ε * η p.1 := by
    have hh := hinv.tendsto_at (a := (0 : ℂ)) (mem_ball_self hd)
    filter_upwards [Metric.tendsto_nhds.mp hh ε hε, hbranch] with p hp hγ
    have hmark : γ p (a p.2) = y p := hγ.2.1
    change dist ((γ p (a p.2 + (η p.1 : ℂ) * 0) - a p.2) / (η p.1 : ℂ))
      (id 0) < ε at hp
    simpa [hmark, dist_eq_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hη p.1), div_lt_iff₀ (hη p.1)] using hp
  have hyw (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in L, ‖y p - w‖ < ε * η p.1 := by
    filter_upwards [hya (ε / 2) (by positivity), haw (ε / 2) (by positivity)] with p h₁ h₂
    have ht := norm_sub_le (y p - a p.2) (w - a p.2)
    rw [norm_sub_rev w, sub_sub_sub_cancel_right] at ht
    linarith
  -- Fix an outer row to retain a disk of positive radius in the inner limit.
  have huniv : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in l, ∀ j ≤ i n,
      UnivalentOn (disk w ρ) (F c r (fun _ => j) n) := by
    have hh : ∀ᶠ p in L, ∀ j ≤ i p.2,
        UnivalentOn (disk w (R p)) (F c r (fun _ => j) p.2) := by
      filter_upwards [hprefix, haw (d / 4) (by positivity)] with p hp ha' j hj
      exact univalent_mono (hp j hj) (disk_subset_of_near (by simpa [norm_sub_rev] using ha'))
    obtain ⟨h, hh⟩ := (Filter.eventually_curry_iff.mp hh).exists
    exact ⟨R (h, 0), hR (h, 0), hh⟩
  refine ⟨huniv, ?_⟩
  obtain ⟨K, hK, hmod⟩ := relative_modulus_bound
  have lower (b : ℝ) (hb : b < α) :
      ∀ᶠ n in l, b ≤ forwardMinimum c r n (i n) (a n) ∧
        b ≤ forwardMinimum c r n (i n) w := by
    obtain ⟨β, hβb, hβα⟩ := exists_between (max_lt hb hαpos)
    have hβ : 0 < β := (le_max_right b 0).trans_lt hβb
    let τ := min (1 / 2) ((1 - max b 0 / β) / K)
    have hτ : 0 < τ := lt_min (by norm_num) (div_pos (by
      have := (div_lt_one hβ).mpr hβb
      linarith) hK)
    have hτhalf : τ ≤ 1 / 2 := min_le_left _ _
    have hτK : K * τ ≤ 1 - max b 0 / β := by
      have := (le_div_iff₀ hK).mp (min_le_right (1 / 2) ((1 - max b 0 / β) / K))
      simpa [τ, mul_comm] using this
    have hentry : ∀ᶠ p in L, ∀ t ≤ Q p.2, β ≤ ‖(f₀ c)^[t] (x p.2) / (r p.2 : ℂ)‖ :=
      Filter.eventually_curry_iff.mpr (.of_forall fun _ =>
        eventual_entry_record_lower hc hr hE hα hx.2.1 hβα)
    have hRβ : ∀ᶠ p in L, R p < β := Filter.eventually_curry_iff.mpr <|
      ((tendsto_const_nhds.mul hηv : Tendsto (fun h => (d / 4) * η h) l
        (𝓝 ((d / 4) * 0))).eventually (eventually_lt_nhds (by simpa using hβ))).mono
        (fun _ h => .of_forall fun _ => h)
    -- The forward minima depend only on the inner index.
    apply eventually_inner_of_curry (l := l)
    filter_upwards [hprefix, hD, hpass i hi, hentry, hRβ,
      hya (τ * (d / 4)) (by positivity), hyw (τ * (d / 4)) (by positivity)]
      with p hp hD' hpass' hentry' hRβ' hya' hyw'
    have hay : ‖y p - a p.2‖ < τ * R p := by
      simpa only [R, mul_assoc] using hya'
    have hwy : ‖y p - w‖ < τ * R p := by
      simpa only [R, mul_assoc] using hyw'
    have hsub : disk (y p) (R p) ⊆ disk (a p.2) (2 * R p) :=
      disk_subset_of_near (hay.trans_le (by
        simpa using mul_le_mul_of_nonneg_right (hτhalf.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
          (hR p).le))
    have hyβ : β ≤ ‖y p‖ := hentry' _ (Nat.sub_le _ _)
    have hlower (z : ℂ) (hz : ‖y p - z‖ ≤ τ * R p) (j : ℕ) (hj : j ≤ i p.2) :
        b ≤ ‖F c r (fun _ => j) p.2 z‖ := by
      let G := F c r (fun _ => j) p.2
      have hjD := hj.trans hpass'.le
      have hG : UnivalentOn (disk (y p) (R p)) G := univalent_mono (hp j hj) hsub
      have hom (u : ℂ) (hu : u ∈ disk (y p) (R p)) : G u ≠ 0 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj'
        · have hr' : (r p.2 : ℂ) ≠ 0 := by exact_mod_cast (hr.1 p.2).ne'
          have hu0 : u ≠ 0 := by
            rintro rfl
            have : ‖y p‖ < R p := by simpa [Specs.YeChenExp.Base.disk, dist_eq_norm] using hu
            linarith
          simpa [G, Specs.YeChenExp.Scales.rescaledIterate, mul_div_cancel_left₀ _ hr'] using hu0
        · exact rescaled_nonzero hc (hr.1 p.2) hj' u
      have hGβ : β ≤ ‖G (y p)‖ := by
        dsimp [G, y]
        rw [rescaledIterate_apply_lag (hr.1 p.2)]
        exact hentry' _ (by omega)
      have hrel : ‖z - y p‖ / R p ≤ τ := by
        apply (div_le_iff₀ (hR p)).mpr
        simpa only [norm_sub_rev] using hz
      have hhalf : ‖z - y p‖ ≤ R p / 2 := by
        rw [norm_sub_rev]
        exact hz.trans (by simpa [div_eq_mul_inv, mul_comm] using
          mul_le_mul_of_nonneg_right hτhalf (hR p).le)
      have hfactor : max b 0 / β ≤ 1 - K * (‖z - y p‖ / R p) := by
        linarith [mul_le_mul_of_nonneg_left hrel hK.le]
      calc
        b ≤ max b 0 := le_max_left _ _
        _ = β * (max b 0 / β) := by field_simp
        _ ≤ ‖G (y p)‖ * (1 - K * (‖z - y p‖ / R p)) :=
          mul_le_mul hGβ hfactor (by positivity)
            (hβ.le.trans hGβ)
        _ ≤ ‖G z‖ := hmod G (hR p) hG hom hhalf
    exact ⟨forwardMinimum_lower (hlower _ hay.le), forwardMinimum_lower (hlower _ hwy.le)⟩
  exact ⟨liminf_forwardMinimum hr.1 ha (fun b hb => (lower b hb).mono fun _ => And.left),
    liminf_forwardMinimum hr.1 tendsto_const_nhds (fun b hb => (lower b hb).mono fun _ => And.right)⟩

end YeChenExp

theorem _root_.«YeChenExp».«positiveWidthsZeroInfimum» : _root_.«Specs».«YeChenExp».«L232».«positiveWidthsZeroInfimum_type» :=
  @_root_.«YeChenExp».«positiveWidthsZeroInfimum_conditional» (@_root_.«YeChenExp».«markedWidthInfimum») (@_root_.«YeChenExp».«smallReturns»)
