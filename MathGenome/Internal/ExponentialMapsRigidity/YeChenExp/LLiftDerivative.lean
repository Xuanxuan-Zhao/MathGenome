import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftImage
noncomputable section

open Filter Set Metric
open scoped Topology Asymptotics
namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.Base (disk UnivalentOn)
open Specs.YeChenExp.Limits
open Specs.YeChenExp.LLiftDerivative

private theorem compact_ultralimit {X : Type*} [TopologicalSpace X] (U : FreeUltrafilter)
    {K : Set X} {f : ℕ → X} (hK : IsCompact K)
    (hf : ∀ᶠ n in freeFilter U, f n ∈ K) :
    ∃ x ∈ K, Tendsto f (freeFilter U) (𝓝 x) :=
  hK.ultrafilter_le_nhds' (U.1.map f) hf

private theorem bounded_ultralimit {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    (U : FreeUltrafilter) {f : ℕ → X}
    (hf : ∃ R : ℝ, ∀ᶠ n in freeFilter U, ‖f n‖ ≤ R) :
    ∃ x, Tendsto f (freeFilter U) (𝓝 x) := by
  obtain ⟨R, hR⟩ := hf
  obtain ⟨x, _, hx⟩ := compact_ultralimit U (isCompact_closedBall (0 : X) R)
    (by simpa only [mem_closedBall, dist_zero_right] using hR)
  exact ⟨x, hx⟩

private theorem quarter_omitted {F : ℂ → ℂ} {v : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hF : UnivalentOn (disk v ρ) F) (h₀ : ∀ z ∈ disk v ρ, F z ≠ 0) :
    ρ * ‖deriv F v‖ ≤ 4 * ‖F v‖ := by
  by_contra! h
  have hm : (0 : ℂ) ∈ disk (F v) (ρ * ‖deriv F v‖ / 4) := by
    change dist 0 (F v) < _
    rw [dist_zero_left]
    linarith
  obtain ⟨z, hz, he⟩ := quarter F v ρ hρ hF hm
  exact h₀ z hz he

private theorem univalent_restrict {D O : Set ℂ} {F : ℂ → ℂ}
    (hF : UnivalentOn O F) (hD : IsOpen D) (hDO : D ⊆ O) :
    UnivalentOn D F :=
  ⟨⟨hD, fun z hz => hF.1.2 z (hDO hz)⟩, hF.2.mono hDO⟩

/-- Local two-point control using omission of zero and the quarter theorem. -/
private theorem omitted_local_control (x : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ), UnivalentOn (disk x (2 * R)) F →
      (∀ z, F z ≠ 0) →
      ∀ y ∈ closedBall x (R / 2), ∀ z ∈ closedBall x (R / 2),
        dist (F y) (F z) ≤ C * ‖F z‖ * dist y z := by
  obtain ⟨_, C, _, hC, htwo⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  refine ⟨C * (8 / R), by positivity, fun F hF h₀ y hy z hz => ?_⟩
  have hs : disk x R ⊆ disk x (2 * R) := ball_subset_ball (by linarith)
  have hsub : disk z (R / 2) ⊆ disk x (2 * R) := by
    intro w hw
    change dist w z < R / 2 at hw
    rw [mem_closedBall] at hz
    change dist w x < 2 * R
    linarith [dist_triangle w z x]
  have hd := quarter_omitted (half_pos hR) (univalent_restrict hF isOpen_ball hsub)
    (fun w _ => h₀ w)
  by_cases he : y = z
  · simp [he]
  have hq := ((htwo F x R hR (univalent_restrict hF isOpen_ball hs) z
    (by rwa [show (1 / 2 : ℝ) * R = R / 2 by ring]) y
    (by rwa [show (1 / 2 : ℝ) * R = R / 2 by ring])).2 (Ne.symm he)).2
  rw [norm_div, ← dist_eq_norm, ← dist_eq_norm] at hq
  have hle : ‖deriv F z‖ ≤ (8 / R) * ‖F z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    nlinarith only [hd]
  calc
    _ ≤ C * ‖deriv F z‖ * dist y z := (div_le_iff₀ (dist_pos.mpr he)).mp hq
    _ ≤ _ := by
      rw [mul_assoc C (8 / R) ‖F z‖]
      gcongr

private theorem eventually_on_compact {l : Filter ℕ} {K : Set ℂ} {P : ℕ → ℂ → Prop}
    (hK : IsCompact K) (h : ∀ x ∈ K, ∃ S ∈ 𝓝 x, ∀ᶠ n in l, ∀ z ∈ S, P n z) :
    ∀ᶠ n in l, ∀ z ∈ K, P n z := by
  classical
  choose S hS hP using h
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' S hS
  have he : ∀ᶠ n in l, ∀ x ∈ t, ∀ z ∈ S x.1 x.2, P n z :=
    (eventually_all_finset t).mpr fun x _ => hP x.1 x.2
  filter_upwards [he] with n hn z hz
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht hz)
  exact hn x hx z hzx

private theorem compact_limit_omitting_zero (U : FreeUltrafilter)
    {V : Set ℂ} {O : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {v : ℂ}
    (hV : D12Complex.IsDomain V) (hv : v ∈ V)
    (hO : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ n in freeFilter U, K ⊆ O n)
    (hF : ∀ᶠ n in freeFilter U, UnivalentOn (O n) (F n))
    (hzero : ∀ᶠ n in freeFilter U, ∀ z, F n z ≠ 0)
    (hb : ∃ M : ℝ, ∀ᶠ n in freeFilter U, ‖F n v‖ ≤ M) :
    ∃ G, CompactConvergesOn (freeFilter U) O V F G := by
  classical
  let : (freeFilter U).NeBot := U.1.neBot
  let P := fun z : ℂ => ∃ M : ℝ, ∀ᶠ n in freeFilter U, ‖F n z‖ ≤ M
  have hlocal (x : ℂ) (hx : x ∈ V) :
      ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ closedBall x (R / 2) ⊆ V ∧
        ∀ᶠ n in freeFilter U, ∀ y ∈ closedBall x (R / 2), ∀ z ∈ closedBall x (R / 2),
          dist (F n y) (F n z) ≤ C * ‖F n z‖ * dist y z := by
    obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (hV.2.1.mem_nhds hx)
    let R := s / 4
    have hR : 0 < R := by dsimp [R]; positivity
    have hk : closedBall x (2 * R) ⊆ V :=
      (closedBall_subset_ball (show 2 * R < s by dsimp [R]; linarith)).trans hsub
    obtain ⟨C, hC, hcontrol⟩ := omitted_local_control x hR
    refine ⟨R, C, hR, hC, (closedBall_subset_closedBall (by linarith)).trans hk, ?_⟩
    filter_upwards [hF, hzero, hO _ (isCompact_closedBall x (2 * R)) hk] with n hn h₀ hkn
    exact hcontrol (F n) (univalent_restrict hn isOpen_ball (ball_subset_closedBall.trans hkn)) h₀
  have htransfer {x R C} (hR : 0 < R) (hC : 0 < C)
      (hh : ∀ᶠ n in freeFilter U, ∀ y ∈ closedBall x (R / 2), ∀ z ∈ closedBall x (R / 2),
        dist (F n y) (F n z) ≤ C * ‖F n z‖ * dist y z)
      {y z} (hy : y ∈ closedBall x (R / 2)) (hz : z ∈ closedBall x (R / 2))
      (hp : P z) : P y := by
    obtain ⟨M, hM⟩ := hp
    have hM₀ : 0 ≤ M := by
      obtain ⟨n, hn⟩ := hM.exists
      exact (norm_nonneg _).trans hn
    refine ⟨M + C * M * R, ?_⟩
    filter_upwards [hM, hh] with n hn hpair
    have hyz : dist y z ≤ R := by
      have hy' := mem_closedBall.mp hy
      have hz' := mem_closedBall.mp hz
      linarith [dist_triangle_right y z x]
    calc
      ‖F n y‖ ≤ dist (F n y) (F n z) + ‖F n z‖ := by
        simpa using dist_triangle (F n y) (F n z) 0
      _ ≤ M + C * M * R := by
        rw [add_comm]
        apply add_le_add hn
        exact (hpair y hy z hz).trans (by gcongr)
  let A := {x ∈ V | P x}
  have hAo : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx, hp⟩
    obtain ⟨R, C, hR, hC, hs, hh⟩ := hlocal x hx
    refine Filter.mem_of_superset (closedBall_mem_nhds x (half_pos hR)) fun y hy => ?_
    exact ⟨hs hy, htransfer hR hC hh hy (mem_closedBall_self (by positivity)) hp⟩
  have hVA : V ⊆ A := by
    apply hV.2.2.subset_of_closure_inter_subset hAo ⟨v, hv, hv, hb⟩
    rintro x ⟨hcl, hx⟩
    obtain ⟨R, C, hR, hC, _, hh⟩ := hlocal x hx
    obtain ⟨z, hz, _, hp⟩ := mem_closure_iff_nhds.mp hcl _ (closedBall_mem_nhds x (half_pos hR))
    exact ⟨hx, htransfer hR hC hh (mem_closedBall_self (by positivity)) hz hp⟩
  have hl (x : ℂ) : ∃ g : ℂ, x ∈ V → Tendsto (fun n => F n x) (freeFilter U) (𝓝 g) := by
    by_cases hx : x ∈ V
    · obtain ⟨g, hg⟩ := bounded_ultralimit U (hVA hx).2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose G hG using hl
  refine ⟨G, fun {K} hK hKV => ⟨hO K hK hKV, ?_⟩⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply eventually_on_compact hK
  intro x hx
  have hxV := hKV hx
  obtain ⟨R, C, hR, hC, hs, hh⟩ := hlocal x hxV
  obtain ⟨M, hM⟩ := (hVA hxV).2
  let S := ball x (min (R / 2) (ε / (3 * (C * max M 1))))
  have hS : S ∈ 𝓝 x := ball_mem_nhds _ (by positivity)
  have hs' : S ⊆ closedBall x (R / 2) := fun y hy =>
    mem_closedBall.mpr ((mem_ball.mp hy).le.trans (min_le_left _ _))
  have hnear : ∀ᶠ n in freeFilter U, ∀ y ∈ S, dist (F n y) (F n x) ≤ ε / 3 := by
    filter_upwards [hM, hh] with n hn hpair y hy
    have hC' : 0 < C * max M 1 := by positivity
    have hy' : dist y x ≤ ε / (3 * (C * max M 1)) :=
      (mem_ball.mp hy).le.trans (min_le_right _ _)
    calc
      _ ≤ C * ‖F n x‖ * dist y x := hpair y (hs' hy) x (mem_closedBall_self (by positivity))
      _ ≤ (C * max M 1) * (ε / (3 * (C * max M 1))) := by
        gcongr
        exact hn.trans (le_max_left _ _)
      _ = _ := by field_simp
  have hGnear (y : ℂ) (hy : y ∈ S) : dist (G y) (G x) ≤ ε / 3 :=
    le_of_tendsto ((hG y (hs (hs' hy))).dist (hG x hxV)) (hnear.mono fun _ h => h y hy)
  refine ⟨S, hS, ?_⟩
  filter_upwards [hnear, Metric.tendsto_nhds.mp (hG x hxV) (ε / 3) (by positivity)] with n hn hnx y hy
  have h₁ := dist_triangle (G y) (G x) (F n y)
  have h₂ := dist_triangle (G x) (F n x) (F n y)
  rw [dist_comm (G x) (F n x), dist_comm (F n x) (F n y)] at h₂
  linarith [hGnear y hy, hn y hy]

private theorem marked_balls (U : FreeUltrafilter) {v : ℕ → ℂ} {x : ℂ}
    {V : Set ℂ} {ρ : ℝ} (hv : Tendsto v (freeFilter U) (𝓝 x))
    (hd : ∀ᶠ n in freeFilter U, disk (v n) ρ ⊆ V) {s : ℝ} (hs : s < ρ) :
    closedBall x s ⊆ V := by
  let : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨n, hn, hnv⟩ := (hd.and (Metric.tendsto_nhds.mp hv (ρ - s) (sub_pos.mpr hs))).exists
  intro y hy
  apply hn
  change dist y (v n) < ρ
  have hy' := mem_closedBall.mp hy
  rw [dist_comm] at hnv
  linarith [dist_triangle y x (v n)]

private theorem moving_value_limit (U : FreeUltrafilter)
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {O : ℕ → Set ℂ} {V K : Set ℂ}
    (hK : IsCompact K) (hKV : K ⊆ V)
    (hF : ∀ᶠ n in freeFilter U, UnivalentOn (O n) (F n))
    (hG : CompactConvergesOn (freeFilter U) O V F G)
    {v : ℕ → ℂ} {x : ℂ} (hx : x ∈ K) (hvK : ∀ᶠ n in freeFilter U, v n ∈ K)
    (hv : Tendsto v (freeFilter U) (𝓝 x)) :
    Tendsto (fun n => F n (v n)) (freeFilter U) (𝓝 (G x)) := by
  let : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨hs, hu⟩ := hG hK hKV
  have hc : ContinuousOn G K := hu.continuousOn <| (hF.and hs).frequently.mono fun n hn =>
    (fun y hy => (hn.1.1.2 y (hn.2 hy)).continuousAt.continuousWithinAt)
  have hgv := (hc x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ hv hvK)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hvK, Metric.tendstoUniformlyOn_iff.mp hu (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hgv (ε / 2) (half_pos hε)] with n hn hnu hng
  have hclose := hnu (v n) hn
  rw [dist_comm] at hclose
  change dist (G (v n)) (G x) < ε / 2 at hng
  linarith [dist_triangle (F n (v n)) (G (v n)) (G x)]

private theorem limiting_image_ball (U : FreeUltrafilter)
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {O : ℕ → Set ℂ} {V : Set ℂ}
    (hF : ∀ᶠ n in freeFilter U, UnivalentOn (O n) (F n))
    (hG : CompactConvergesOn (freeFilter U) O V F G)
    {v : ℕ → ℂ} {x : ℂ} {ρ A : ℝ} (hA : 0 ≤ A)
    (hv : Tendsto v (freeFilter U) (𝓝 x))
    (hd : ∀ᶠ n in freeFilter U, disk (v n) ρ ⊆ V)
    (hcenter : Tendsto (fun n => F n (v n)) (freeFilter U) (𝓝 (G x)))
    (hder : Tendsto (fun n => ‖deriv (F n) (v n)‖) (freeFilter U) (𝓝 A)) :
    disk (G x) (ρ * A / 4) ⊆ G '' V := by
  classical
  let : (freeFilter U).NeBot := U.1.neBot
  intro w hw
  change dist w (G x) < ρ * A / 4 at hw
  have hAp : 0 < A := by
    by_contra! h
    have : A = 0 := le_antisymm h hA
    simp [this, not_lt_of_ge dist_nonneg] at hw
  obtain ⟨s, hsl, hsρ⟩ := exists_between (show dist w (G x) * 4 / A < ρ by
    rw [div_lt_iff₀ hAp]
    linarith)
  have hs : 0 < s := (by positivity : 0 ≤ dist w (G x) * 4 / A).trans_lt hsl
  let t := (s + ρ) / 2
  have hst : s < t := by dsimp [t]; linarith
  have htρ : t < ρ := by dsimp [t]; linarith
  let K := closedBall x t
  have hK := isCompact_closedBall x t
  have hKV : K ⊆ V := marked_balls U hv hd htρ
  have hKO := (hG hK hKV).1
  have hsubset : ∀ᶠ n in freeFilter U, disk (v n) s ⊆ K := by
    filter_upwards [Metric.tendsto_nhds.mp hv (t - s) (sub_pos.mpr hst)] with n hn z hz
    change dist z x ≤ t
    change dist z (v n) < s at hz
    linarith [dist_triangle z (v n) x]
  have hdist : Tendsto (fun n => dist w (F n (v n))) (freeFilter U) (𝓝 (dist w (G x))) :=
    tendsto_const_nhds.dist hcenter
  have he : ∀ᶠ n in freeFilter U, w ∈ F n '' K := by
    rw [div_lt_iff₀ hAp] at hsl
    have hh : dist w (G x) < s * A / 4 := by linarith
    filter_upwards [hdist.eventually_lt ((hder.const_mul s).div_const 4) hh,
      hsubset, hKO, hF] with n hn hsub hko hfn
    have hu := univalent_restrict hfn isOpen_ball (hsub.trans hko)
    exact image_mono hsub (quarter (F n) (v n) s hs hu hn)
  have hs : ∀ n, w ∈ F n '' K → ∃ z ∈ K, F n z = w := fun _ hn => hn
  choose z hz using fun n => show ∃ z, w ∈ F n '' K → z ∈ K ∧ F n z = w from by
    by_cases hn : w ∈ F n '' K
    · obtain ⟨z, hzk, hzw⟩ := hs n hn
      exact ⟨z, fun _ => ⟨hzk, hzw⟩⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  have hzK : ∀ᶠ n in freeFilter U, z n ∈ K := he.mono fun n hn => (hz n hn).1
  obtain ⟨y, hy, hyz⟩ := compact_ultralimit U hK hzK
  have hlim := moving_value_limit U hK hKV hF hG hy hzK hyz
  have hconst : Tendsto (fun n => F n (z n)) (freeFilter U) (𝓝 w) :=
    tendsto_const_nhds.congr' (he.mono fun n hn => (hz n hn).2.symm)
  exact ⟨y, hKV hy, tendsto_nhds_unique hlim hconst⟩

private theorem zero_mem_closedSingularSet (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) :
    (0 : ℂ) ∈ MSingularSet.closedSingularSet c U r :=
  subset_closure (mem_insert _ _)

theorem liftDerivative_bound_conditional
    (hregular : Specs.YeChenExp.LLiftImage.liftImage_regular_type) :
    liftDerivative_bound_type := by
  intro c μ Γ U r V O J m v ρ d
  dsimp only
  intro hL hρ hM
  let : (freeFilter U).NeBot := U.1.neBot
  let F := liftMap c r J m
  let B := MSingularSet.closedSingularSet c U r
  have hF : ∀ᶠ n in freeFilter U, UnivalentOn (O n) (F n) :=
    hL.univalent.mono fun _ h => h.2.2
  have hzero : ∀ᶠ n in freeFilter U, ∀ z, F n z ≠ 0 := by
    have hc : c ≠ 0 := hL.regime.1.1
    filter_upwards [hL.univalent] with n hn z
    have hr : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL.scale.1 n).ne'
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m n ≠ 0 by omega)
    change (Exp.f c)^[m n] (J n z) / (r n : ℂ) ≠ 0
    rw [hk, Function.iterate_succ_apply', Exp.f]
    exact div_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) hr
  obtain ⟨K, hK, hKV, hvK⟩ := hM.compact
  obtain ⟨x, hx, hv⟩ := compact_ultralimit U hK hvK
  obtain ⟨M, hMval⟩ := hM.value_bounded
  have hM₀ : 0 ≤ M := by
    obtain ⟨n, hn⟩ := hMval.exists
    exact (norm_nonneg _).trans hn
  let R := ρ / 4
  have hR : 0 < R := by dsimp [R]; positivity
  have h2R : 2 * R < ρ := by dsimp [R]; linarith
  have hVball : closedBall x (2 * R) ⊆ V := marked_balls U hv hM.disk h2R
  have hOball := hL.exhaustion _ (isCompact_closedBall x (2 * R)) hVball
  obtain ⟨C, hC, hcontrol⟩ := omitted_local_control x hR
  have hxB : ∃ N : ℝ, ∀ᶠ n in freeFilter U, ‖F n x‖ ≤ N := by
    refine ⟨C * M * (R / 2) + M, ?_⟩
    filter_upwards [hF, hzero, hOball, hMval,
      Metric.tendsto_nhds.mp hv (R / 2) (half_pos hR)] with n hn hz ho hm hvn
    have hu := univalent_restrict hn isOpen_ball (ball_subset_closedBall.trans ho :
      disk x (2 * R) ⊆ O n)
    have hdist := hcontrol (F n) hu hz x (mem_closedBall_self (by positivity)) (v n) hvn.le
    calc
      ‖F n x‖ ≤ dist (F n x) (F n (v n)) + ‖F n (v n)‖ := by
        simpa using dist_triangle (F n x) (F n (v n)) 0
      _ ≤ _ := by
        gcongr
        calc
          _ ≤ C * ‖F n (v n)‖ * dist x (v n) := hdist
          _ ≤ _ := by
            rw [dist_comm x (v n)]
            gcongr
  obtain ⟨G, hG⟩ := compact_limit_omitting_zero U hL.domain (hKV hx)
    hL.exhaustion hF hzero hxB
  have hcenter := moving_value_limit U hK hKV hF hG hx hvK hv
  have hderB : ∃ N : ℝ, ∀ᶠ n in freeFilter U, ‖‖deriv (F n) (v n)‖‖ ≤ N := by
    refine ⟨4 * M / R, ?_⟩
    filter_upwards [hF, hzero, hOball, hMval,
      Metric.tendsto_nhds.mp hv (R / 2) (half_pos hR)] with n hn hz ho hm hvn
    have hsub : disk (v n) R ⊆ O n := by
      intro z hz
      apply ho
      change dist z x ≤ 2 * R
      change dist z (v n) < R at hz
      linarith [dist_triangle z (v n) x]
    have hd := quarter_omitted hR (univalent_restrict hn isOpen_ball hsub) fun z _ => hz z
    rw [Real.norm_of_nonneg (norm_nonneg _), le_div_iff₀ hR]
    nlinarith
  obtain ⟨A, hA⟩ := bounded_ultralimit U hderB
  have hA₀ : 0 ≤ A := ge_of_tendsto hA (Eventually.of_forall fun _ => norm_nonneg _)
  have hdist : Tendsto (fun n => Metric.infDist (F n (v n)) B) (freeFilter U)
      (𝓝 (Metric.infDist (G x) B)) :=
    (Metric.continuous_infDist_pt (s := B)).continuousAt.tendsto.comp hcenter
  have hmain : ρ * A ≤ 4 * Metric.infDist (G x) B := by
    by_cases hAz : A = 0
    · simp [hAz, Metric.infDist_nonneg]
    have himage := limiting_image_ball U hF hG hA₀ hv hM.disk hcenter hA
    have hAp := lt_of_le_of_ne hA₀ (Ne.symm hAz)
    have hp : 0 < ρ * A / 4 := by positivity
    have hnc : ∃ y ∈ V, ∃ z ∈ V, G y ≠ G z := by
      let w' := G x + (((ρ * A / 4) / 2 : ℝ) : ℂ)
      have hw' : w' ∈ disk (G x) (ρ * A / 4) := by
        change dist w' (G x) < _
        rw [dist_eq_norm]
        dsimp [w']
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      obtain ⟨z, hz, he⟩ := himage hw'
      refine ⟨x, hKV hx, z, hz, ?_⟩
      rw [he]
      dsimp [w']
      intro he'
      have hzero' : ((((ρ * A / 4) / 2 : ℝ) : ℂ)) = 0 := by linear_combination -he'
      exact (Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hp))) hzero'
    have havoid := hregular c μ Γ U r O V J m G hL.regime hL.boundary hL.scale hL.domain
      hL.one_mem hL.source_bounded hL.field_norm hL.disk_error hL.univalent hG hnc
    have hB : B.Nonempty := ⟨0, zero_mem_closedSingularSet c U r⟩
    have hle : ρ * A / 4 ≤ Metric.infDist (G x) B := by
      apply (Metric.le_infDist hB).mpr
      intro w hw
      by_contra! hh
      have hw' : w ∈ disk (G x) (ρ * A / 4) := by
        change dist w (G x) < _
        rwa [dist_comm]
      exact (havoid.2 (havoid.1 (himage hw'))) hw
    linarith
  obtain ⟨δ, hδ, hd⟩ := hM.scale_lower
  have hiB : ∃ N : ℝ, ∀ᶠ n in freeFilter U, ‖(d n)⁻¹‖ ≤ N := by
    refine ⟨δ⁻¹, hd.mono fun n hn => ?_⟩
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hδ.le.trans hn))]
    exact inv_anti₀ hδ hn
  obtain ⟨t, ht⟩ := bounded_ultralimit U hiB
  have ht₀ : 0 ≤ t := ge_of_tendsto ht (hd.mono fun _ hn => inv_nonneg.mpr (hδ.le.trans hn))
  refine ⟨A * t, Metric.infDist (G x) B * t, ?_, ?_, ?_, ?_⟩
  · simpa only [div_eq_mul_inv] using hA.mul ht
  · change Tendsto (fun n => Metric.infDist (F n (v n)) B / d n) _ _
    simpa only [div_eq_mul_inv] using hdist.mul ht
  · nlinarith [mul_le_mul_of_nonneg_right hmain ht₀]
  · intro hinf
    have ht' : t = 0 := tendsto_nhds_unique ht hinf.inv_tendsto_atTop
    simp [ht']

theorem liftDerivative_product_conditional
    (hregular : Specs.YeChenExp.LLiftImage.liftImage_regular_type) :
    liftDerivative_product_type := by
  intro c μ Γ W U r V O J m v w ρ d
  dsimp only
  intro hρ hrows
  let : (freeFilter U).NeBot := U.1.neBot
  let F := fun h => liftMap c r (J h) (m h)
  let l := jointFilter (freeFilter W) (freeFilter U)
  let a := fun p : ℕ × ℕ => ‖deriv (F p.1 p.2) (v p.1 p.2)‖
  let b := fun p : ℕ × ℕ => ‖F p.1 p.2 (v p.1 p.2) - w p.1 p.2‖
  let s := fun p : ℕ × ℕ => d p.1 p.2
  change ((b =o[l] s) → a =o[l] s) ∧ ((b =O[l] s) → a =O[l] s)
  have transfer (C D : ℝ) (hCD : 4 * C < ρ * D)
      (hbound : ∀ᶠ p in l, ‖b p‖ ≤ C * ‖s p‖) :
      ∀ᶠ p in l, ‖a p‖ ≤ D * ‖s p‖ := by
    have hbRows : ∀ᶠ h in freeFilter W, ∀ᶠ n in freeFilter U,
        ‖b (h, n)‖ ≤ C * ‖s (h, n)‖ := Filter.eventually_curry_iff.mp hbound
    apply Filter.eventually_curry_iff.mpr
    filter_upwards [hrows, hbRows] with h hh hb
    obtain ⟨hL, hM, hw⟩ := hh
    obtain ⟨α, β, hα, hβ, hestimate, _⟩ :=
      liftDerivative_bound_conditional hregular c μ Γ U r (V h) (O h) (J h) (m h)
        (v h) ρ (d h) hL hρ hM
    obtain ⟨δ, hδ, hd⟩ := hM.scale_lower
    have hβle : β ≤ C := by
      apply le_of_tendsto hβ
      filter_upwards [hb, hw, hd] with n hn hwm hdn
      have hdpos : 0 < d h n := hδ.trans_le hdn
      apply (div_le_iff₀ hdpos).mpr
      have hdist := Metric.infDist_le_dist_of_mem (x := F h n (v h n)) hwm
      rw [dist_eq_norm] at hdist
      change ‖‖F h n (v h n) - w h n‖‖ ≤ C * ‖d h n‖ at hn
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hdpos.le] at hn
      exact hdist.trans hn
    have hαlt : α < D := by
      by_contra! hge
      linarith [mul_le_mul_of_nonneg_left hge hρ.le]
    filter_upwards [hα.eventually_lt tendsto_const_nhds hαlt, hd] with n hn hdn
    have hdpos : 0 < d h n := hδ.trans_le hdn
    change ‖deriv (F h n) (v h n)‖ / d h n < D at hn
    change ‖‖deriv (F h n) (v h n)‖‖ ≤ D * ‖d h n‖
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hdpos.le]
    exact ((div_lt_iff₀ hdpos).mp hn).le
  constructor
  · intro ho
    apply Asymptotics.isLittleO_iff.mpr
    intro D hD
    have hC : 0 < ρ * D / 8 := by positivity
    exact transfer (ρ * D / 8) D (by linarith [mul_pos hρ hD])
      (Asymptotics.isLittleO_iff.mp ho hC)
  · intro ho
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp ho
    refine Asymptotics.isBigO_iff.mpr ⟨(4 * C + 1) / ρ, transfer C _ ?_ hC⟩
    rw [mul_div_cancel₀ (4 * C + 1) hρ.ne']
    linarith

end YeChenExp

theorem _root_.«YeChenExp».«liftDerivative_bound» : _root_.«Specs».«YeChenExp».«LLiftDerivative».«liftDerivative_bound_type» :=
  @_root_.«YeChenExp».«liftDerivative_bound_conditional» (@_root_.«YeChenExp».«liftImage_regular»)
theorem _root_.«YeChenExp».«liftDerivative_product» : _root_.«Specs».«YeChenExp».«LLiftDerivative».«liftDerivative_product_type» :=
  @_root_.«YeChenExp».«liftDerivative_product_conditional» (@_root_.«YeChenExp».«liftImage_regular»)
