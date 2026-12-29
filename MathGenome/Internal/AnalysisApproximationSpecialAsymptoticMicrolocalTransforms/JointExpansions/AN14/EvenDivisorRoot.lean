import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Convex.Contractible
open Filter Topology Metric Set Complex MeromorphicOn Function
namespace JointExpansions.AN14

private lemma analyticLog {g l : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x)
    (hl : ContinuousAt l x) (he : ∀ᶠ y in 𝓝 x, exp (l y) = g y) :
    AnalyticAt ℂ l x := by
  have hn : g x ≠ 0 := he.self_of_nhds ▸ exp_ne_zero (l x)
  have ha : AnalyticAt ℂ (fun y => g y / g x) x :=
    hg.div analyticAt_const hn
  have hs : g x / g x ∈ slitPlane := by simp [hn]
  apply ((ha.clog hs).add (analyticAt_const (v := l x))).congr
  have hc : ContinuousAt (fun y => (l y - l x).im) x :=
    continuous_im.continuousAt.comp (hl.sub (continuousAt_const (y := l x)))
  have hm := hc.eventually (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi)
    (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [he, hm] with y hy h
  change log (g y / g x) + l x = l y
  rw [← hy, ← he.self_of_nhds, ← exp_sub, log_exp h.1 h.2.le, sub_add_cancel]

private lemma diskRoot {f : ℂ → ℂ} (hf : Meromorphic f)
    (he : ∀ z, ∃ j : ℤ, meromorphicOrderAt f z = ↑(2 * j))
    (a : ℂ) (R : ℝ) (hR : 0 < R) :
    ∃ r : ℂ → ℂ, MeromorphicNFOn r (ball a R) ∧
      ∀ x ∈ ball a R, r ^ 2 =ᶠ[𝓝[≠] x] f := by
  let U := ball a R
  have hu : MeromorphicOn f U := fun x _ => hf x
  have hc : MeromorphicOn f (closedBall a R) := fun x _ => hf x
  have ht : ∀ z : U, meromorphicOrderAt f z ≠ ⊤ := by
    intro z
    obtain ⟨j,hj⟩ := he z
    rw [hj]; exact WithTop.coe_ne_top
  obtain ⟨g,hg,hn,heq⟩ := hu.extract_zeros_poles ht hc.divisor_ball_support_finite
  let : ContractibleSpace U := (convex_ball a R).contractibleSpace
    ⟨a, mem_ball_self hR⟩
  have hs : IsSimplyConnected U := by unfold IsSimplyConnected; infer_instance
  obtain ⟨l,hl,hel⟩ := exists_continuousOn_eqOn_exp_comp hs isOpen_ball hg.continuousOn
    (by rintro ⟨x,hx,he'⟩; exact hn ⟨x,hx⟩ he')
  let q := fun z => exp (l z / 2)
  have hq : AnalyticOnNhd ℂ q U := by
    intro x hx
    have ha := analyticLog (hg x hx) (hl.continuousAt (isOpen_ball.mem_nhds hx))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hy => hel hy)
    exact (ha.div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)).cexp
  let D := divisor f U
  let d := fun z => D z / 2
  have hd : d.support.Finite := by
    apply hc.divisor_ball_support_finite.subset
    intro z
    simp only [mem_support, d, D, U]
    exact mt (fun h => by rw [h]; decide)
  have hd2 : ∀ z, D z = d z * 2 := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨j,hj⟩ := he z
      simp only [d, D, hu.divisor_apply hz, hj, WithTop.untop₀_coe]
      omega
    · have hz' : D z = 0 := by
        by_contra h
        exact hz (D.supportWithinDomain h)
      simp [d, hz']
  let P := ∏ᶠ u, (fun x : ℂ => x - u) ^ d u
  have hp : P ^ 2 = ∏ᶠ u, (fun x : ℂ => x - u) ^ D u := by
    have hfin : HasFiniteMulSupport (fun u => (fun x : ℂ => x - u) ^ d u) := by
      unfold HasFiniteMulSupport
      rw [FactorizedRational.mulSupport]
      exact hd
    unfold P
    rw [finprod_pow hfin]
    apply congrArg _root_.finprod
    funext u x
    simp only [Pi.pow_apply, hd2 u, zpow_mul, zpow_ofNat]
  refine ⟨P * q, fun x hx => (meromorphicNFAt_mul_iff_left (hq x hx)
    (exp_ne_zero _)).mpr (FactorizedRational.meromorphicNFOn d U hx), ?_⟩
  intro x hx
  rw [mul_pow, hp]
  filter_upwards [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp heq x hx,
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx)] with y hy hyU
  have hqy : q y ^ 2 = g y := by
    unfold q
    rw [sq, ← exp_add, add_halves]
    exact hel hyU
  rw [hy hyU, Pi.mul_apply, Pi.pow_apply, hqy]
  rfl

private lemma nfSquare {r : ℂ → ℂ} {x : ℂ} (hr : MeromorphicNFAt r x) :
    MeromorphicNFAt (r ^ 2) x := by
  simpa using hr.zpow (n := (2 : ℤ))

private lemma nfRegular {r : ℂ → ℂ} {x : ℂ} (hr : MeromorphicNFAt r x)
    (hn : r x ≠ 0) : AnalyticAt ℂ r x :=
  hr.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (hr.meromorphicOrderAt_eq_zero_iff.mpr hn).ge

private lemma signedRoot {f : ℂ → ℂ} (hf : Meromorphic f)
    (he : ∀ z, ∃ j : ℤ, meromorphicOrderAt f z = ↑(2 * j))
    {a b : ℂ} (ha : AnalyticAt ℂ f a) (hb : b ^ 2 = f a)
    (R : ℝ) (hR : 0 < R) :
    ∃ r : ℂ → ℂ, MeromorphicNFOn r (ball a R) ∧ r a = b ∧
      ∀ x ∈ ball a R, r ^ 2 =ᶠ[𝓝[≠] x] f := by
  obtain ⟨r,hr,hs⟩ := diskRoot hf he a R hR
  have h := mem_ball_self (x := a) hR
  have ht : r a ^ 2 = b ^ 2 := by
    rw [hb]
    exact (((nfSquare (hr h)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ha.meromorphicNFAt).mp (hs a h)).eq_of_nhds
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h'|h'
  · exact ⟨r,hr,h',hs⟩
  · refine ⟨-r, ?_, by simp [h'], ?_⟩
    · intro x hx
      simpa using (meromorphicNFAt_const_smul_iff_meromorphicNFAt
        (by norm_num : (-1 : ℂ) ≠ 0)).mpr (hr hx)
    · simpa using hs

private lemma agree {r s f : ℂ → ℂ} {U : Set ℂ} (hu : IsPreconnected U)
    (hr : MeromorphicNFOn r U) (hs : MeromorphicNFOn s U)
    {a : ℂ} (ha : a ∈ U) (hn : r a ≠ 0) (he : r a = s a)
    (hr2 : r ^ 2 =ᶠ[𝓝[≠] a] f) (hs2 : s ^ 2 =ᶠ[𝓝[≠] a] f) : EqOn r s U := by
  have hc := (nfRegular (hr ha) hn).continuousAt.add
    (nfRegular (hs ha) (he ▸ hn : s a ≠ 0)).continuousAt
  have hne : (r + s) a ≠ 0 := by
    rw [Pi.add_apply, ← he, ← two_mul]
    exact mul_ne_zero (by norm_num) hn
  have ht : meromorphicOrderAt (r - s) a = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [hr2.trans hs2.symm, (hc.eventually_ne hne).filter_mono
      nhdsWithin_le_nhds] with z hz hz'
    apply sub_eq_zero.mpr
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (show r z ^ 2 = s z ^ 2 from hz)).resolve_right
      (fun e => hz' (by simp [e]))
  intro x hx
  have hz := (hr.meromorphicOn.sub hs.meromorphicOn).meromorphicOrderAt_eq_top_of_isPreconnected
    hu ha hx ht
  apply EventuallyEq.eq_of_nhds
  apply ((hr hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hs hx)).mp
  exact (meromorphicOrderAt_eq_top_iff.mp hz).mono fun _ h => sub_eq_zero.mp h

/-- A meromorphic square root on the plane with a prescribed regular base value. -/
theorem evenDivisorRoot (f : ℂ → ℂ) (hf : Meromorphic f)
    (he : ∀ z, ∃ j : ℤ, meromorphicOrderAt f z = ↑(2 * j))
    (a b : ℂ) (ha : AnalyticAt ℂ f a) (hn : f a ≠ 0) (hb : b ^ 2 = f a) :
    ∃ r : ℂ → ℂ, Meromorphic r ∧ (∀ z, r z ^ 2 = f z) ∧
      AnalyticAt ℂ r a ∧ r a = b := by
  classical
  have hb0 : b ≠ 0 := by
    intro h
    exact hn (by simp [← hb, h])
  choose r hr hv hs using fun R : {t : ℝ // 0 < t} =>
    signedRoot hf he ha hb R.val R.property
  -- The prescribed value fixes a single germ on every intersection.
  have compat (R S : {t : ℝ // 0 < t}) :
      EqOn (r R) (r S) (ball a R.val ∩ ball a S.val) := by
    have hR := mem_ball_self (x := a) R.property
    have hS := mem_ball_self (x := a) S.property
    exact agree ((convex_ball a R.val).inter (convex_ball a S.val)).isPreconnected
      (fun _ h => hr R h.1) (fun _ h => hr S h.2) ⟨hR,hS⟩
      (by rw [hv R]; exact hb0) ((hv R).trans (hv S).symm) (hs R a hR) (hs S a hS)
  let ρ := fun z : ℂ => (⟨dist z a + 1, by positivity⟩ : {t : ℝ // 0 < t})
  have hm (z : ℂ) : z ∈ ball a (ρ z).val := mem_ball.mpr (lt_add_one _)
  let g := fun z => r (ρ z) z
  have hloc (x : ℂ) : g =ᶠ[𝓝 x] r (ρ x) := by
    filter_upwards [isOpen_ball.mem_nhds (hm x)] with y hy
    exact compat (ρ y) (ρ x) ⟨hm y,hy⟩
  have hg (x : ℂ) : MeromorphicNFAt g x :=
    (meromorphicNFAt_congr (hloc x)).mpr (hr (ρ x) (hm x))
  have hg2 (x : ℂ) : g ^ 2 =ᶠ[𝓝[≠] x] f := by
    filter_upwards [(hloc x).filter_mono nhdsWithin_le_nhds, hs (ρ x) x (hm x)]
      with y hy hy'
    simpa only [Pi.pow_apply, hy] using hy'
  -- Restore any exceptional point values of the input representative.
  let w := fun z => if g z ^ 2 = f z then g z else f z ^ (1 / 2 : ℂ)
  have hw (x : ℂ) : g =ᶠ[𝓝[≠] x] w := by
    filter_upwards [hg2 x] with y hy
    exact (ite_eq_left (show g y ^ 2 = f y from hy)).symm
  have hga : g a = b := hv (ρ a)
  have hwa : g =ᶠ[𝓝 a] w := by
    have ht := ((nfSquare (hg a)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ha.meromorphicNFAt).mp (hg2 a)
    filter_upwards [ht] with y hy
    exact (ite_eq_left (show g y ^ 2 = f y from hy)).symm
  refine ⟨w, fun x => (hg x).meromorphicAt.congr (hw x), ?_,
    (nfRegular (hg a) (by rwa [hga])).congr hwa, hwa.eq_of_nhds.symm.trans hga⟩
  intro z
  unfold w
  split
  · assumption
  · rw [← cpow_mul_nat]
    norm_num

end JointExpansions.AN14
