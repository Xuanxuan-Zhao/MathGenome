import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRotation
import Mathlib.Order.Interval.Set.Nat

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtIsometries
open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec (finiteChart sphereFinite)
open LimitSpec (FreeUltrafilter freeFilter TendstoLocallyUniformlyOn)
open RtTwoSpec (fixedReturnFilter normalizedReturn normalizedReturnDomain returnChart returnStep)
open RtIsometriesSpec
open RtRotationSpec

private abbrev PrefixLimit (A : NearestReturnData) (l : Filter ℕ) (a : ℕ → ℕ)
    (g : ℂ → ℂ) :=
  TendstoLocallyUniformlyOn l dist (fun n => A.prefixDomain n (a n))
    (fun n => A.prefix n (a n)) univ g

private instance (v : FreeUltrafilter) : NeBot (freeFilter v) := v.val.neBot

private theorem fixed_le_atTop (u : Option FreeUltrafilter) :
    fixedReturnFilter u ≤ atTop := by
  cases u with
  | none => exact le_rfl
  | some v => exact v.property

private instance (u : Option FreeUltrafilter) : NeBot (fixedReturnFilter u) := by
  cases u with
  | none => exact atTop_neBot
  | some v => exact v.val.neBot

private theorem eventually_of_free {u : Option FreeUltrafilter} {P : ℕ → Prop}
    (h : ∀ v : FreeUltrafilter, freeFilter v ≤ fixedReturnFilter u →
      ∀ᶠ n in freeFilter v, P n) : ∀ᶠ n in fixedReturnFilter u, P n := by
  by_contra hn
  let f := fixedReturnFilter u ⊓ 𝓟 {n | ¬ P n}
  have hf : ∃ᶠ n in fixedReturnFilter u, ¬ P n := by
    change ¬ (∀ᶠ n in fixedReturnFilter u, ¬ ¬ P n)
    simpa only [not_not] using hn
  have : NeBot f := frequently_iff_neBot.mp hf
  obtain ⟨v, hv⟩ := exists_ultrafilter_le f
  let w : FreeUltrafilter := ⟨v, hv.trans (inf_le_left.trans (fixed_le_atTop u))⟩
  have hneg : ∀ᶠ n in freeFilter w, ¬ P n :=
    (le_principal_iff.mp (hv.trans inf_le_right))
  exact ((h w (hv.trans inf_le_left)).and hneg).exists.elim fun _ hn => hn.2 hn.1

private theorem prefixLimit_mono {A : NearestReturnData} {l j : Filter ℕ}
    {a : ℕ → ℕ} {g : ℂ → ℂ} (H : PrefixLimit A l a g) (hj : j ≤ l) :
    PrefixLimit A j a g :=
  ⟨fun K hK hsub => hj (H.1 K hK hsub), fun K hK hsub e he => hj (H.2 K hK hsub e he)⟩

private theorem prefixLimit_congr {A : NearestReturnData} {l : Filter ℕ}
    {a b : ℕ → ℕ} {g : ℂ → ℂ} (H : PrefixLimit A l a g) (hab : a =ᶠ[l] b) :
    PrefixLimit A l b g := by
  exact ⟨fun K hK hsub => (hab.and (H.1 K hK hsub)).mono fun n hn => by simpa only [← hn.1] using hn.2,
    fun K hK hsub e he => (hab.and (H.2 K hK hsub e he)).mono fun n hn => by simpa only [← hn.1] using hn.2⟩

private theorem prefix_chart (A : NearestReturnData) {n a : ℕ} {z : ℂ}
    (hz : z ∈ A.prefixDomain n a) :
    returnChart (A.p n) (A.step n) (A.prefix n a z) =
      (A.f.val^[a]) (returnChart (A.p n) (A.step n) z) := by
  rcases hz with ⟨hs, hf⟩
  unfold NearestReturnData.prefix normalizedReturn
  change sphereFinite (A.p n + A.step n * ((finiteChart _ - A.p n) / A.step n)) = _
  rw [mul_div_cancel₀ _ hs, add_sub_cancel]
  exact finiteChart.left_inv hf

private theorem prefix_add (A : NearestReturnData) {n a b : ℕ} {z : ℂ}
    (hb : z ∈ A.prefixDomain n b) (ha : A.prefix n b z ∈ A.prefixDomain n a) :
    z ∈ A.prefixDomain n (a + b) ∧
      A.prefix n (a + b) z = A.prefix n a (A.prefix n b z) := by
  have hh := prefix_chart A hb
  refine ⟨⟨hb.1, ?_⟩, ?_⟩
  · rw [Function.iterate_add_apply, ← hh]
    exact ha.2
  · change (finiteChart ((A.f.val^[a+b]) _) - A.p n) / A.step n =
      (finiteChart ((A.f.val^[a]) (returnChart (A.p n) (A.step n) (A.prefix n b z))) -
        A.p n) / A.step n
    rw [Function.iterate_add_apply, ← hh]

private theorem prefix_zero (A : NearestReturnData) (n : ℕ) (hs : A.step n ≠ 0) (z : ℂ) :
    z ∈ A.prefixDomain n 0 ∧ A.prefix n 0 z = z := by
  refine ⟨⟨hs, ?_⟩, ?_⟩
  · change sphereFinite _ ∈ finiteChart.source
    exact OnePoint.coe_ne_infty _
  · change (finiteChart (sphereFinite (A.p n + A.step n * z)) - A.p n) / A.step n = z
    change (A.p n + A.step n * z - A.p n) / A.step n = z
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs]

private theorem prefix_center_norm (A : NearestReturnData) {n a : ℕ}
    (ha : (0 : ℂ) ∈ A.prefixDomain n a) :
    ‖A.prefix n a 0‖ = ‖returnStep A.f.val a (A.p n)‖ / ‖A.step n‖ := by
  have hf := ha.2
  change (A.f.val^[a]) (returnChart (A.p n) (A.step n) 0) ∈ finiteChart.source at hf
  have he : returnChart (A.p n) (A.step n) 0 = sphereFinite (A.p n) := by
    simp [returnChart]
  rw [he] at hf
  have hi := finiteChart.left_inv hf
  unfold NearestReturnData.prefix normalizedReturn returnStep
  rw [he, norm_div]
  conv_rhs => rw [← hi]
  rfl

private theorem eval_limit {A : NearestReturnData} {l : Filter ℕ} {a : ℕ → ℕ}
    {g : ℂ → ℂ} (H : PrefixLimit A l a g) (z : ℂ) :
    Tendsto (fun n => A.prefix n (a n) z) l (𝓝 (g z)) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  exact (H.2 {z} (isCompact_singleton) (subset_univ _) e he).mono
    fun n hn => hn z (mem_singleton z)

private theorem affine_dist (m b z w : ℂ) :
    dist (m*z+b) (m*w+b) = ‖m‖ * dist z w := by
  rw [dist_eq_norm, dist_eq_norm, show (m*z+b)-(m*w+b)= m*(z-w) by ring, norm_mul]

private theorem prefixLimit_add {A : NearestReturnData} {l : Filter ℕ} {a b : ℕ → ℕ}
    {m v q w : ℂ} (Fa : PrefixLimit A l a (fun z => m*z+v))
    (Fb : PrefixLimit A l b (fun z => q*z+w)) :
    PrefixLimit A l (fun n => a n + b n) (fun z => m*(q*z+w)+v) := by
  have setup : ∀ (K : Set ℂ), IsCompact K → ∃ B : ℝ,
      ∀ᶠ n in l, ∀ z ∈ K, A.prefix n (b n) z ∈ Metric.closedBall 0 B := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨‖q‖ * R + ‖w‖ + 1, ?_⟩
    filter_upwards [Fb.2 K hK (subset_univ _) 1 zero_lt_one] with n hn z hz
    have hzr := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at hzr ⊢
    have hh := dist_triangle (A.prefix n (b n) z) (q*z+w) 0
    rw [dist_zero_right, dist_zero_right] at hh
    have hh' := norm_add_le (q*z) w
    rw [norm_mul] at hh'
    have hh'' := mul_le_mul_of_nonneg_left hzr (norm_nonneg q)
    linarith [hn z hz]
  constructor
  · intro K hK _
    obtain ⟨B, hB⟩ := setup K hK
    filter_upwards [hB, Fb.1 K hK (subset_univ _),
      Fa.1 _ (isCompact_closedBall 0 B) (subset_univ _)] with n hn hb ha z hz
    exact (prefix_add A (hb hz) (ha (hn z hz))).1
  · intro K hK _ e he
    obtain ⟨B, hB⟩ := setup K hK
    have hp : 0 < ‖m‖ + 1 := by positivity
    have hd : 0 < e / (2 * (‖m‖ + 1)) := by positivity
    filter_upwards [hB, Fb.1 K hK (subset_univ _),
      Fa.1 _ (isCompact_closedBall 0 B) (subset_univ _),
      Fa.2 _ (isCompact_closedBall 0 B) (subset_univ _) (e/2) (by positivity),
      Fb.2 K hK (subset_univ _) _ hd] with n hn hb ha hfa hfb z hz
    rw [(prefix_add A (hb hz) (ha (hn z hz))).2]
    apply (dist_triangle _ (m * A.prefix n (b n) z + v) _).trans_lt
    rw [affine_dist]
    have hbound := (lt_div_iff₀ (show 0 < 2 * (‖m‖ + 1) by positivity)).mp (hfb z hz)
    have hnn := dist_nonneg (x := A.prefix n (b n) z) (y := q*z+w)
    linarith [hfa _ (hn z hz)]

private theorem affine_commutes {A : NearestReturnData} {l : Filter ℕ} [NeBot l]
    {a b : ℕ → ℕ} {m v q w : ℂ}
    (Fa : PrefixLimit A l a (fun z => m*z+v)) (Fb : PrefixLimit A l b (fun z => q*z+w)) :
    m*w+v = q*v+w := by
  have H₁ := eval_limit (prefixLimit_add Fa Fb) 0
  have H₂ := eval_limit (prefixLimit_add Fb Fa) 0
  simp only [mul_zero, zero_add] at H₁ H₂
  exact tendsto_nhds_unique H₁ (by simpa only [Nat.add_comm] using H₂)


private theorem center_domain (A : NearestReturnData) (n a : ℕ)
    (hk : 0 < ‖A.step n‖)
    (hmin : ‖A.step n‖ ≤ ‖returnStep A.f.val a (A.p n)‖) :
    (0 : ℂ) ∈ A.prefixDomain n a := by
  refine ⟨norm_pos_iff.mp hk, ?_⟩
  change (A.f.val^[a]) (returnChart (A.p n) (A.step n) 0) ≠ DiskSpec.sphereInfty
  rw [show returnChart (A.p n) (A.step n) 0 = sphereFinite (A.p n) by simp [returnChart]]
  intro he
  unfold returnStep at hmin
  rw [he] at hmin
  change ‖A.step n‖ ≤ ‖(0 : ℂ)‖ at hmin
  rw [norm_zero] at hmin
  exact (not_le_of_gt hk) hmin

private theorem zero_limit (A : NearestReturnData) {l : Filter ℕ}
    (hs : ∀ᶠ n in l, A.step n ≠ 0) :
    PrefixLimit A l (fun _ => 0) (fun z => 1*z+0) := by
  refine ⟨fun K _ _ => ?_, fun K _ _ e he => ?_⟩
  · exact hs.mono fun n hn z _ => (prefix_zero A n hn z).1
  · exact hs.mono fun n hn z _ => by simpa [(prefix_zero A n hn z).2] using he

private theorem long_limit {A : NearestReturnData} {l : Filter ℕ}
    (H : RtAffineIsolationSpec.AffineIdentityLimit l (fun _ => A.f.val) A.h A.p A.step univ) :
    PrefixLimit A l A.h (fun z => 1*z+0) := by
  have h : PrefixLimit A l A.h id := H
  simpa only [one_mul, add_zero, Function.id_def] using h

private theorem center_domains {A : NearestReturnData} {l : Filter ℕ} {r : ℝ}
    (H : NearestReturnHypotheses A l r) (F : PrefixLimit A l A.h (fun z => 1*z+0)) :
    ∀ᶠ n in l, ∀ a ≤ A.h n, (0 : ℂ) ∈ A.prefixDomain n a := by
  filter_upwards [H.minimizing_time, F.1 {0} isCompact_singleton (subset_univ _)] with n hk hh a ha
  rcases eq_or_lt_of_le ha with rfl | ha
  · exact hh (mem_singleton 0)
  by_cases hz : a = 0
  · subst a
    exact (prefix_zero A n (norm_pos_iff.mp hk.2.2.1) 0).1
  · exact center_domain A n a hk.2.2.1 (hk.2.2.2 a (Nat.pos_of_ne_zero hz) ha)

private theorem prefix_isometry {A : NearestReturnData} {u : Option FreeUltrafilter} {r : ℝ}
    (iso : rtPrefixIsometries_type) (H : NearestReturnHypotheses A (fixedReturnFilter u) r)
    (F : PrefixLimit A (fixedReturnFilter u) A.h (fun z => 1*z+0))
    (v : FreeUltrafilter) (hv : freeFilter v ≤ fixedReturnFilter u)
    (a : ℕ → ℕ) (ha : ∀ᶠ n in freeFilter v, a n ≤ A.h n)
    (B : ℝ) (hb : ∀ᶠ n in freeFilter v, ‖A.prefix n (a n) 0‖ ≤ B) :
    ∃ m w : ℂ, ‖m‖ = 1 ∧ PrefixLimit A (freeFilter v) a (fun z => m*z+w) := by
  have hs : (∀ᶠ n in freeFilter v, a n = 0 ∨ (a n = A.h n ∨ (0 < a n ∧ a n < A.h n))) :=
    ha.mono fun n hn => by omega
  change (∀ᶠ n in (v.val : Filter ℕ), _) at hs
  rcases Ultrafilter.eventually_or.mp hs with hzero | hs
  · have h := zero_limit A (hv (H.minimizing_time.mono fun n hn => norm_pos_iff.mp hn.2.2.1))
    exact ⟨1, 0, norm_one, prefixLimit_congr h (EventuallyEq.symm hzero)⟩
  rcases Ultrafilter.eventually_or.mp hs with hlong | hproper
  · exact ⟨1, 0, norm_one, prefixLimit_congr (prefixLimit_mono F hv) (EventuallyEq.symm hlong)⟩
  have hB : 0 ≤ B := hb.exists.elim fun n hn => (norm_nonneg _).trans hn
  have hdom : ∀ᶠ n in freeFilter v, ∀ a ≤ A.h n, (0 : ℂ) ∈ A.prefixDomain n a :=
    hv (center_domains H F)
  obtain ⟨m, w, hm, hlim, _⟩ := iso A u r H v hv a (fun _ => 0) hproper
    ⟨B, (ha.and (hdom.and hb)).mono
      fun n hn => ⟨hn.2.1 _ hn.1, by simpa using hB, hn.2.2⟩⟩
  exact ⟨m, w, hm, hlim⟩

private theorem commute_relation {A : NearestReturnData} {l : Filter ℕ} [NeBot l]
    {a : ℕ → ℕ} {κ m w : ℂ}
    (K : PrefixLimit A l A.k (fun z => 1+κ*z))
    (G : PrefixLimit A l a (fun z => m*z+w)) :
    (1-κ)*w = 1-m := by
  have K' : PrefixLimit A l A.k (fun z => κ*z+1) := by
    convert K using 1
    ext z
    exact add_comm _ _
  have hc := affine_commutes G K'
  linear_combination hc

private theorem bounded_admitted_free {A : NearestReturnData} {u : Option FreeUltrafilter}
    {r C : ℝ} {κ : ℂ} (iso : rtPrefixIsometries_type)
    (H : NearestReturnHypotheses A (fixedReturnFilter u) r)
    (F : PrefixLimit A (fixedReturnFilter u) A.h (fun z => 1*z+0))
    (K : PrefixLimit A (fixedReturnFilter u) A.k (fun z => 1+κ*z))
    (hκ : κ ≠ 1) (hC : 2 / ‖1 - κ‖ < C)
    (v : FreeUltrafilter) (hv : freeFilter v ≤ fixedReturnFilter u)
    (a : ℕ → ℕ) (ha : ∀ᶠ n in freeFilter v, a n ≤ A.h n)
    (B : ℝ) (hb : ∀ᶠ n in freeFilter v, ‖A.prefix n (a n) 0‖ ≤ B) :
    ∀ᶠ n in freeFilter v, a n ∈ rotationTimes A C n := by
  obtain ⟨m, w, hm, G⟩ := prefix_isometry iso H F v hv a ha B hb
  have he := congrArg norm (commute_relation (prefixLimit_mono K hv) G)
  rw [norm_mul] at he
  have hp : 0 < ‖1 - κ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hκ))
  have hw : ‖w‖ ≤ 2 / ‖1 - κ‖ := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm, he]
    have hh := norm_sub_le (1 : ℂ) m
    rw [norm_one, hm] at hh
    linarith
  have hc : ‖w‖ < C := hw.trans_lt hC
  have ht := (eval_limit G 0).norm
  simp only [mul_zero, zero_add] at ht
  exact ha.and ((ht.eventually_lt_const hc).mono fun _ hn => hn.le)

private theorem difference_input (A : NearestReturnData) {n a b : ℕ} (hab : a ≤ b)
    (ha : (0 : ℂ) ∈ A.prefixDomain n a) (hb : (0 : ℂ) ∈ A.prefixDomain n b) :
    A.prefix n a 0 ∈ A.prefixDomain n (b-a) ∧
      A.prefix n (b-a) (A.prefix n a 0) = A.prefix n b 0 := by
  have hd : A.prefix n a 0 ∈ A.prefixDomain n (b-a) := by
    refine ⟨ha.1, ?_⟩
    rw [prefix_chart A ha, ← Function.iterate_add_apply, Nat.sub_add_cancel hab]
    exact hb.2
  exact ⟨hd, by simpa only [Nat.sub_add_cancel hab] using (prefix_add A ha hd).2.symm⟩

private theorem bounded_difference {A : NearestReturnData} {u : Option FreeUltrafilter}
    {r C : ℝ} (iso : rtPrefixIsometries_type)
    (H : NearestReturnHypotheses A (fixedReturnFilter u) r)
    (F : PrefixLimit A (fixedReturnFilter u) A.h (fun z => 1*z+0))
    (v : FreeUltrafilter) (hv : freeFilter v ≤ fixedReturnFilter u)
    (a b : ℕ → ℕ)
    (ha : ∀ᶠ n in freeFilter v, a n ∈ rotationTimes A C n)
    (hb : ∀ᶠ n in freeFilter v, b n ∈ rotationTimes A C n)
    (hab : ∀ᶠ n in freeFilter v, a n < b n) :
    ∃ B : ℝ, ∀ᶠ n in freeFilter v, ‖A.prefix n (b n - a n) 0‖ ≤ B := by
  let d := fun n => b n - a n
  have hcases : (∀ᶠ n in (v.val : Filter ℕ), d n = A.h n ∨ (0 < d n ∧ d n < A.h n)) := by
    filter_upwards [hab, hb] with n hn hbn
    change b n ≤ A.h n ∧ _ at hbn
    dsimp [d]
    omega
  rcases Ultrafilter.eventually_or.mp hcases with he | hd
  · exact ⟨C, (he.and hb).mono fun n hn => by
      exact (show ‖A.prefix n (d n) 0‖ ≤ C by
        rw [hn.1, ← show b n = A.h n by
          have hbn := hn.2.1
          have heq := hn.1
          dsimp [d] at heq
          omega]
        exact hn.2.2)⟩
  have hm : ∀ᶠ n in freeFilter v, A.prefix n (a n) 0 ∈ A.prefixDomain n (d n) ∧
      ‖A.prefix n (a n) 0‖ ≤ C ∧ ‖A.prefix n (d n) (A.prefix n (a n) 0)‖ ≤ C := by
    filter_upwards [ha, hb, hab, hv (center_domains H F)] with n han hbn habn hn
    obtain ⟨he, hEq⟩ := difference_input A habn.le (hn _ han.1) (hn _ hbn.1)
    exact ⟨he, han.2, hEq ▸ hbn.2⟩
  obtain ⟨m, w, _, G, _⟩ := iso A u r H v hv d (fun n => A.prefix n (a n) 0) hd ⟨C, hm⟩
  have ht := (eval_limit G 0).norm
  simp only [mul_zero, zero_add] at ht
  exact ⟨‖w‖ + 1, (ht.eventually_lt_const (by linarith)).mono fun _ hn => hn.le⟩


private theorem eventually_pairs {u : Option FreeUltrafilter} {P Q : ℕ → ℕ → ℕ → Prop}
    (H : ∀ v : FreeUltrafilter, freeFilter v ≤ fixedReturnFilter u →
      ∀ a b : ℕ → ℕ, (∀ᶠ n in freeFilter v, P n (a n) (b n)) →
        ∀ᶠ n in freeFilter v, Q n (a n) (b n)) :
    ∀ᶠ n in fixedReturnFilter u, ∀ a b, P n a b → Q n a b := by
  classical
  apply eventually_of_free
  intro v hv
  by_contra hn
  have hbad : ∀ᶠ n in (v.val : Filter ℕ), ∃ a b, P n a b ∧ ¬ Q n a b := by
    apply Ultrafilter.eventually_not.mpr at hn
    exact hn.mono fun n h => by push Not at h; exact h
  have pick : ∀ n, ∃ a b : ℕ, (∃ x y, P n x y ∧ ¬ Q n x y) → P n a b ∧ ¬ Q n a b := by
    intro n
    by_cases h : ∃ x y, P n x y ∧ ¬ Q n x y
    · obtain ⟨a, b, hab⟩ := h
      exact ⟨a, b, fun _ => hab⟩
    · exact ⟨0, 0, fun hh => (h hh).elim⟩
  choose a b hh using pick
  have he := hbad.mono fun n h => hh n h
  exact ((H v hv a b (he.mono fun _ h => h.1)).and he).exists.elim fun _ h => h.2.2 h.1

private theorem separated_free {A : NearestReturnData} {u : Option FreeUltrafilter}
    {r C e : ℝ} (he : 0 < e) (iso : rtPrefixIsometries_type)
    (H : NearestReturnHypotheses A (fixedReturnFilter u) r)
    (F : PrefixLimit A (fixedReturnFilter u) A.h (fun z => 1*z+0))
    (v : FreeUltrafilter) (hv : freeFilter v ≤ fixedReturnFilter u)
    (a b : ℕ → ℕ)
    (ha : ∀ᶠ n in freeFilter v, a n ∈ rotationTimes A C n)
    (hb : ∀ᶠ n in freeFilter v, b n ∈ rotationTimes A C n)
    (hab : ∀ᶠ n in freeFilter v, a n < b n ∧ b n < A.h n) :
    ∀ᶠ n in freeFilter v, 1 - e ≤ dist (A.prefix n (b n) 0) (A.prefix n (a n) 0) := by
  obtain ⟨B, hB⟩ := bounded_difference iso H F v hv a b ha hb (hab.mono fun _ h => h.1)
  obtain ⟨m, w, hm, G⟩ := prefix_isometry iso H F v hv a (ha.mono fun _ h => h.1)
    C (ha.mono fun _ h => h.2)
  let K := Metric.closedBall (0 : ℂ) (max B 0)
  have h0 : (0 : ℂ) ∈ K := Metric.mem_closedBall_self (le_max_right _ _)
  filter_upwards [hB, hab, hv (center_domains H F), hv H.minimizing_time,
    G.1 K (isCompact_closedBall _ _) (subset_univ _),
    G.2 K (isCompact_closedBall _ _) (subset_univ _) (e/2) (by positivity)] with n hn hlt hdom hmin hG hErr
  let d := b n - a n
  have hd : d < A.h n := by dsimp [d]; omega
  have hdpos : 0 < d := Nat.sub_pos_of_lt hlt.1
  have hd0 := hdom d hd.le
  have hx : A.prefix n d 0 ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hn.trans (le_max_left _ _)
  have heq := (prefix_add A hd0 (hG hx)).2
  rw [Nat.add_sub_of_le hlt.1.le] at heq
  have hnorm : 1 ≤ ‖A.prefix n d 0‖ := by
    rw [prefix_center_norm A hd0, le_div_iff₀ hmin.2.2.1, one_mul]
    exact hmin.2.2.2 d hdpos hd
  have hdist := dist_triangle4 (m * A.prefix n d 0 + w) (A.prefix n (a n) (A.prefix n d 0))
    (A.prefix n (a n) 0) (m * 0 + w)
  rw [affine_dist, hm, one_mul, dist_zero_right, ← heq, dist_comm (m * _ + w)] at hdist
  have hfirst := hErr _ hx
  rw [← heq] at hfirst
  linarith [hfirst, hErr 0 h0]

private theorem packing_bound (C : ℝ) :
    ∃ B : ℕ, ∀ (T : Set ℕ) (g : ℕ → ℂ),
      (∀ a ∈ T, ‖g a‖ ≤ C) →
      (∀ a ∈ T, ∀ b ∈ T, a < b → (1/2 : ℝ) ≤ dist (g b) (g a)) → T.ncard ≤ B := by
  classical
  let U := fun z : ℂ => Metric.ball z (1/4)
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : ℂ) C).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨S.card, ?_⟩
  intro T g hg hsep
  have hf : ∀ a ∈ T, ∃ z ∈ S, g a ∈ U z := by
    intro a ha
    have hh := hS (Metric.mem_closedBall.mpr (by simpa using hg a ha))
    rcases mem_iUnion.mp hh with ⟨z, hz⟩
    rcases mem_iUnion.mp hz with ⟨hzS, hzU⟩
    exact ⟨z, hzS, hzU⟩
  let c := fun a => if h : a ∈ T then (hf a h).choose else 0
  have hc (a : ℕ) (ha : a ∈ T) : c a ∈ S ∧ g a ∈ U (c a) := by
    simpa only [c, dite_eq_left ha] using (hf a ha).choose_spec
  have hInj : InjOn c T := by
    intro a ha b hb heq
    apply le_antisymm
    · by_contra! h
      have hA := (hc a ha).2
      have hB := (hc b hb).2
      rw [← heq] at hB
      have hh := dist_triangle (g a) (c a) (g b)
      rw [dist_comm (c a) (g b)] at hh
      exact (not_lt_of_ge (hsep b hb a ha h)) (by linarith [Metric.mem_ball.mp hA, Metric.mem_ball.mp hB])
    · by_contra! h
      have hA := (hc a ha).2
      have hB := (hc b hb).2
      rw [heq] at hA
      have hh := dist_triangle (g b) (c b) (g a)
      rw [dist_comm (c b) (g a)] at hh
      exact (not_lt_of_ge (hsep a ha b hb h)) (by linarith [Metric.mem_ball.mp hA, Metric.mem_ball.mp hB])
  simpa using ncard_le_ncard_of_injOn c (fun a ha => (hc a ha).1) hInj S.finite_toSet

private theorem difference_progression {T : Set ℕ} {h k : ℕ}
    (h0 : 0 ∈ T) (hh : h ∈ T) (hk : k ∈ T) (hkpos : 0 < k) (hkh : k < h)
    (hle : ∀ a ∈ T, a ≤ h) (hsub : ∀ a ∈ T, ∀ b ∈ T, a < b → b - a ∈ T) :
    ∃ t m : ℕ, 0 < t ∧ 1 < m ∧ h = m*t ∧ T = {a | ∃ j ≤ m, a = j*t} := by
  classical
  have he : ∃ t : ℕ, 0 < t ∧ t ∈ T := ⟨k, hkpos, hk⟩
  let t := Nat.find he
  obtain ⟨ht, htm⟩ : 0 < t ∧ t ∈ T := Nat.find_spec he
  have hmin {a : ℕ} (ha : 0 < a) (haT : a ∈ T) : t ≤ a := Nat.find_min' he ⟨ha, haT⟩
  have hmul (a : ℕ) : a ∈ T → ∃ j, a = j*t := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro ha
      rcases eq_or_ne a 0 with rfl | hz
      · exact ⟨0, by simp⟩
      rcases eq_or_lt_of_le (hmin (Nat.pos_of_ne_zero hz) ha) with rfl | hlt
      · exact ⟨1, by simp⟩
      obtain ⟨j, hj⟩ := ih (a-t) (by omega) (hsub t htm a ha hlt)
      exact ⟨j+1, by rw [Nat.add_mul, one_mul, ← hj, Nat.sub_add_cancel hlt.le]⟩
  obtain ⟨m, hm⟩ := hmul h hh
  have hmt : 1 < m := by
    have hlt := (hmin hkpos hk).trans_lt hkh
    by_contra! hle
    have hmt := Nat.mul_le_mul_right t hle
    simp only [one_mul, ← hm] at hmt
    omega
  refine ⟨t, m, ht, hmt, hm, Set.ext fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨j, hj⟩ := hmul a ha
    refine ⟨j, ?_, hj⟩
    exact Nat.le_of_mul_le_mul_right (by rw [← hj, ← hm]; exact hle a ha) ht
  · rintro ⟨j, hj, rfl⟩
    have hdown (i : ℕ) (hi : i ≤ m) : (m-i)*t ∈ T := by
      induction i with
      | zero => simpa [← hm] using hh
      | succ i ih =>
        by_cases he : i+1 = m
        · simpa [he] using h0
        have hip : i+1 < m := by omega
        have hlt : t < (m-i)*t := by
          simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < m-i by omega) ht
        have hd := hsub t htm _ (ih (by omega)) hlt
        have hEq : (m - (i+1))*t = (m-i)*t-t := by
          rw [show m - (i+1) = (m-i)-1 by omega, Nat.sub_mul, one_mul]
        rwa [hEq]
    simpa only [Nat.sub_sub_self hj] using hdown (m-j) (Nat.sub_le _ _)


private theorem progression_ncard {T : Set ℕ} {m t : ℕ} (ht : 0 < t)
    (hT : T = {a | ∃ j ≤ m, a = j*t}) : T.ncard = m+1 := by
  have him : T = (fun j => j*t) '' Iic m := by
    rw [hT]
    ext a
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
  rw [him, ncard_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_right ht he), ncard_Iic_nat]

private def affineOffset (μ η : ℂ) : ℕ → ℂ
  | 0 => 0
  | j+1 => μ * affineOffset μ η j + η

private theorem power_limit {A : NearestReturnData} {l : Filter ℕ}
    {t : ℕ → ℕ} {μ η : ℂ}
    (Z : PrefixLimit A l (fun _ => 0) (fun z => 1*z+0))
    (G : PrefixLimit A l t (fun z => μ*z+η)) (j : ℕ) :
    PrefixLimit A l (fun n => j*t n) (fun z => μ^j*z+affineOffset μ η j) := by
  induction j with
  | zero =>
    simpa only [Nat.zero_mul, pow_zero, affineOffset] using Z
  | succ j ih =>
    have hh := prefixLimit_add G ih
    have hfun : (fun z => μ * (μ^j*z+affineOffset μ η j) + η) =
        (fun z => μ^(j+1)*z+affineOffset μ η (j+1)) := by
      funext z
      rw [affineOffset, pow_succ]
      ring
    rwa [hfun, ← show (fun n => (j+1)*t n) = (fun n => t n + j*t n) by
      funext n; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]] at hh

private theorem primitive_of_progression {A : NearestReturnData} {l : Filter ℕ} [NeBot l]
    {κ μ η : ℂ} {t : ℕ → ℕ} {s : ℕ} {C : ℝ}
    (hs : 0 < s) (hκ : κ ≠ 1) (K : PrefixLimit A l A.k (fun z => 1+κ*z))
    (Z : PrefixLimit A l (fun _ => 0) (fun z => 1*z+0))
    (F : PrefixLimit A l A.h (fun z => 1*z+0))
    (G : PrefixLimit A l t (fun z => μ*z+η))
    (hT : ∀ᶠ n in l, 0 < t n ∧ A.h n = s*t n ∧
      rotationTimes A C n = {a | ∃ j ≤ s, a = j*t n})
    (hsep : ∀ᶠ n in l, ∀ a ∈ rotationTimes A C n, ∀ b ∈ rotationTimes A C n,
      a < b → b < A.h n → (1/2 : ℝ) ≤ dist (A.prefix n b 0) (A.prefix n a 0)) :
    IsPrimitiveRoot μ s := by
  have P := power_limit Z G
  have Ps := prefixLimit_congr (P s) (hT.mono fun _ hn => hn.2.1.symm)
  have hv (z : ℂ) : μ^s*z+affineOffset μ η s = 1*z+0 :=
    tendsto_nhds_unique (eval_limit Ps z) (eval_limit F z)
  have hzero : affineOffset μ η s = 0 := by simpa using hv 0
  have hpow : μ^s = 1 := by simpa [hzero] using hv 1
  refine ⟨hpow, ?_⟩
  intro j hj
  have hj' : μ^(j % s) = 1 := by
    have heq : j = j % s + s * (j / s) := (Nat.mod_add_div j s).symm
    conv at hj => lhs; rw [heq, pow_add, pow_mul, hpow, one_pow, mul_one]
    exact hj
  apply Nat.dvd_of_mod_eq_zero
  by_contra hz
  let i := j % s
  have hi : 0 < i := Nat.pos_of_ne_zero hz
  have hlt : i < s := Nat.mod_lt _ hs
  have hcomm := commute_relation K (P i)
  have hβ : affineOffset μ η i = 0 := by
    rw [show μ^i = 1 from hj', sub_self] at hcomm
    exact (mul_eq_zero.mp hcomm).resolve_left (sub_ne_zero.mpr (Ne.symm hκ))
  have hP0 := eval_limit (P i) 0
  simp only [mul_zero, zero_add, hβ] at hP0
  have hZ0 := eval_limit Z 0
  simp only [mul_zero, zero_add] at hZ0
  have hdist : Tendsto (fun n => dist (A.prefix n (i*t n) 0) (A.prefix n 0 0)) l
      (𝓝 (dist (0 : ℂ) 0)) := hP0.dist hZ0
  have hbound : ∀ᶠ n in l,
      (1/2 : ℝ) ≤ dist (A.prefix n (i*t n) 0) (A.prefix n 0 0) := by
    filter_upwards [hT, hsep] with n hn hs
    refine hs 0 ?_ (i*t n) ?_ (Nat.mul_pos hi hn.1) ?_
    · rw [hn.2.2]
      exact ⟨0, Nat.zero_le _, by simp⟩
    · rw [hn.2.2]
      exact ⟨i, hlt.le, rfl⟩
    · rw [hn.2.1]
      exact Nat.mul_lt_mul_of_pos_right hlt hn.1
  have hl := ge_of_tendsto hdist hbound
  rw [dist_self] at hl
  norm_num at hl

theorem rtRotation_conditional (scale : rtDisplacementScale_type)
    (iso : rtPrefixIsometries_type) : rtRotation_type := by
  classical
  intro A u r H κ hκ K C hC
  let l := fixedReturnFilter u
  let T := rotationTimes A C
  have F := long_limit (scale A u r H).2
  have Z := zero_limit A (H.minimizing_time.mono fun n hn => norm_pos_iff.mp hn.2.2.1)
  have admission (a : ℕ → ℕ) (ha : ∀ᶠ n in l, a n ≤ A.h n)
      (hb : ∃ B : ℝ, ∀ᶠ n in l, ‖A.prefix n (a n) 0‖ ≤ B) :
      ∀ᶠ n in l, a n ∈ T n := by
    obtain ⟨B, hB⟩ := hb
    exact eventually_of_free fun v hv =>
      bounded_admitted_free iso H F K hκ hC v hv a (hv ha) B (hv hB)
  have hsub : ∀ᶠ n in l, ∀ a ∈ T n, ∀ b ∈ T n, a < b → b-a ∈ T n := by
    have hh : ∀ᶠ n in l, ∀ a b, a ∈ T n ∧ b ∈ T n ∧ a < b → b-a ∈ T n := by
      apply eventually_pairs (u := u)
      intro v hv a b hab
      have ha := hab.mono fun _ h => h.1
      have hb := hab.mono fun _ h => h.2.1
      obtain ⟨B, hB⟩ := bounded_difference iso H F v hv a b ha hb (hab.mono fun _ h => h.2.2)
      exact bounded_admitted_free iso H F K hκ hC v hv (fun n => b n - a n)
        (hb.mono fun _ h => (Nat.sub_le _ _).trans h.1) B hB
    exact hh.mono fun n hn a ha b hb hab => hn a b ⟨ha, hb, hab⟩
  have sep (e : ℝ) (he : 0 < e) : ∀ᶠ n in l, ∀ a ∈ T n, ∀ b ∈ T n,
      a < b → b < A.h n → 1-e ≤ dist (A.prefix n b 0) (A.prefix n a 0) := by
    have hh : ∀ᶠ n in l, ∀ a b, (a ∈ T n ∧ b ∈ T n ∧ a < b ∧ b < A.h n) →
        1-e ≤ dist (A.prefix n b 0) (A.prefix n a 0) := by
      apply eventually_pairs (u := u)
      intro v hv a b hab
      exact separated_free he iso H F v hv a b (hab.mono fun _ h => h.1)
        (hab.mono fun _ h => h.2.1) (hab.mono fun _ h => h.2.2)
    exact hh.mono fun n hn a ha b hb hab hh' => hn a b ⟨ha, hb, hab, hh'⟩
  have sepHalf : ∀ᶠ n in l, ∀ a ∈ T n, ∀ b ∈ T n,
      a < b → b < A.h n → (1/2 : ℝ) ≤ dist (A.prefix n b 0) (A.prefix n a 0) := by
    convert sep (1/2) (by norm_num) using 1
    norm_num
  obtain ⟨B, hB⟩ := packing_bound C
  have hcard : ∀ᶠ n in l, (T n).ncard ≤ B+1 := by
    filter_upwards [sepHalf] with n hn
    let S := T n \ {A.h n}
    have hS : S.ncard ≤ B := hB S (fun a => A.prefix n a 0) (fun a ha => ha.1.2)
      (fun a ha b hb hab => hn a ha.1 b hb.1 hab
        (lt_of_le_of_ne hb.1.1 (fun he => hb.2 (mem_singleton_iff.mpr he))))
    have hfin : (T n).Finite := (finite_Iic (A.h n)).subset fun _ h => h.1
    have hle := ncard_le_ncard (show T n ⊆ insert (A.h n) S by
      intro a ha
      by_cases he : a = A.h n
      · exact mem_insert_iff.mpr (Or.inl he)
      · exact mem_insert_iff.mpr (Or.inr ⟨ha, he⟩)) ((hfin.sdiff).insert _)
    exact hle.trans ((ncard_insert_le (A.h n) S).trans (Nat.add_le_add_right hS 1))
  have atZero : ∀ᶠ n in l, 0 ∈ T n := admission _ (Eventually.of_forall fun n => Nat.zero_le _)
    ⟨0, (H.minimizing_time).mono fun n hn => by
      rw [(prefix_zero A n (norm_pos_iff.mp hn.2.2.1) 0).2, norm_zero]⟩
  have atTime : ∀ᶠ n in l, A.h n ∈ T n := by
    apply admission _ (Eventually.of_forall fun _ => le_rfl)
    have h := (eval_limit F 0).norm
    simp only [mul_zero, add_zero, norm_zero] at h
    exact ⟨1, (h.eventually_lt_const zero_lt_one).mono fun _ hn => hn.le⟩
  have atShort : ∀ᶠ n in l, A.k n ∈ T n := by
    apply admission _ (H.minimizing_time.mono fun _ hn => hn.2.1.le)
    have h := (eval_limit K 0).norm
    simp only [mul_zero, add_zero, norm_one] at h
    exact ⟨2, (h.eventually_lt_const (by norm_num)).mono fun _ hn => hn.le⟩
  have he : ∀ᶠ n in l, ∃ t m : ℕ, 0 < t ∧ 1 < m ∧ A.h n = m*t ∧ A.k n ∈ T n ∧
      T n = {a | ∃ j ≤ m, a = j*t} := by
    filter_upwards [atZero, atTime, atShort, hsub, H.minimizing_time] with n h0 hh hk hs hm
    obtain ⟨t, m, ht, hm', he, hT⟩ := difference_progression h0 hh hk hm.1 hm.2.1
      (fun a ha => ha.1) hs
    exact ⟨t, m, ht, hm', he, hk, hT⟩
  let t := fun n => if h : ∃ t m : ℕ, 0 < t ∧ 1 < m ∧ A.h n = m*t ∧ A.k n ∈ T n ∧
      T n = {a | ∃ j ≤ m, a = j*t} then h.choose else 0
  let m := fun n => if h : ∃ t m : ℕ, 0 < t ∧ 1 < m ∧ A.h n = m*t ∧ A.k n ∈ T n ∧
      T n = {a | ∃ j ≤ m, a = j*t} then h.choose_spec.choose else 0
  have htm : ∀ᶠ n in l, 0 < t n ∧ 1 < m n ∧ A.h n = m n*t n ∧ A.k n ∈ T n ∧
      T n = {a | ∃ j ≤ m n, a = j*t n} :=
    he.mono fun n hn => by
      simpa only [t, m, dite_eq_left hn] using hn.choose_spec.choose_spec
  refine ⟨admission, hsub, sep, ⟨B+1, hcard⟩, t, m, htm, ?_⟩
  obtain ⟨v₀, hv₀⟩ := exists_ultrafilter_le l
  let v : FreeUltrafilter := ⟨v₀, hv₀.trans (fixed_le_atTop u)⟩
  have hv : freeFilter v ≤ l := hv₀
  have hmb : ∀ᶠ n in (v₀ : Filter ℕ), ∃ s ∈ Iic B, m n = s := hv (by
    filter_upwards [htm, hcard] with n hn hc
    rw [progression_ncard hn.1 hn.2.2.2.2] at hc
    exact ⟨m n, Nat.le_of_succ_le_succ hc, rfl⟩)
  obtain ⟨s, _, hs⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_Iic B)).mp hmb
  have hst : 1 < s := by
    obtain ⟨n, hn, heq⟩ := (hs.and (show ∀ᶠ n in freeFilter v, 1 < m n from
      hv (htm.mono fun _ hn => hn.2.1))).exists
    simpa only [hn] using heq
  have htmem : ∀ᶠ n in freeFilter v, t n ∈ T n := hv (htm.mono fun n hn => by
    rw [hn.2.2.2.2]
    exact ⟨1, hn.2.1.le, by rw [one_mul]⟩)
  obtain ⟨μ, η, _, G⟩ := prefix_isometry iso H F v hv t (htmem.mono fun _ h => h.1)
    C (htmem.mono fun _ h => h.2)
  refine ⟨v, hv, s, μ, η, hst, hs, ?_, G⟩
  apply primitive_of_progression (by omega) hκ (prefixLimit_mono K hv) (prefixLimit_mono Z hv)
    (prefixLimit_mono F hv) G _ (hv sepHalf)
  filter_upwards [hv htm, hs] with n hn heq
  exact ⟨hn.1, heq ▸ hn.2.2.1, heq ▸ hn.2.2.2.2⟩

end YeChenII

theorem _root_.«YeChenII».«rtRotation» : _root_.«YeChenII».«RtRotationSpec».«rtRotation_type» :=
  @_root_.«YeChenII».«rtRotation_conditional» (@_root_.«YeChenII».«rtDisplacementScale») (@_root_.«YeChenII».«rtPrefixIsometries»)
