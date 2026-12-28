import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CharacteristicMeans
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CountingBridge
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.MeanComparison
import Mathlib.Analysis.Complex.JensenFormula

noncomputable section
open Set Metric D12Complex Filter
open scoped Topology Classical
namespace FourVolumeAnalysis.Nevanlinna
open D12Complex.LocalQuotientsArithmetic MeromorphicOn CountingBridge AN04.MeanComparison

private theorem denominator (F : Map) (h : NonconstantMap F) (S : ℝ) :
    ∃ Q : Polynomial ℂ, AnalyticOnNhd ℂ Q.eval univ ∧
      ∀ z ∈ ball (0 : ℂ) S, meromorphicOrderAt Q.eval z =
        (multiplicity F sphereInfty z : ℕ) := by
  let m := multiplicity F sphereInfty
  let t := (finiteMultiplicity F h.1 sphereInfty S).toFinset
  let Q := ∏ a ∈ t, (Polynomial.X - Polynomial.C a) ^ m a
  have e : Q.eval = fun z => ∏ a ∈ t, (z - a) ^ m a := by
    funext z
    simp [Q, Polynomial.eval_prod]
  refine ⟨Q, ?_, ?_⟩
  · rw [e]
    intro z _
    fun_prop
  intro z hz
  rw [e, meromorphicOrderAt_fun_prod (f := fun a z => (z - a) ^ m a)
    (fun a _ => (show AnalyticAt ℂ (fun w => (w - a) ^ m a) z by fun_prop).meromorphicAt)]
  rw [Finset.sum_eq_single z]
  · exact meromorphicOrderAt_pow_id_sub_const
  · intro a _ ha
    exact (show AnalyticAt ℂ (fun w => (w - a) ^ m a) z by fun_prop).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (pow_ne_zero _ (sub_ne_zero.mpr ha.symm))
  · intro hn
    have hm : m z = 0 := by
      by_contra he
      exact hn (Set.Finite.mem_toFinset _ |>.mpr ⟨by simpa [mem_ball] using
        (show dist z 0 ≤ S from (mem_ball.mp hz).le), he⟩)
    rw [hm]
    simp only [pow_zero]
    exact analyticAt_const.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr one_ne_zero

private theorem numerator (F : Map) (h : NonconstantMap F) (U : Set ℂ) (q : ℂ → ℂ)
    (hq : AnalyticOnNhd ℂ q U)
    (ho : ∀ z ∈ U, meromorphicOrderAt q z = (multiplicity F sphereInfty z : ℕ)) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P U ∧ ∀ z ∈ U,
      (q z ≠ 0 → P z = q z * scalarFinitePart F z) ∧ (q z = 0 → P z ≠ 0) := by
  let g := q * scalarFinitePart F
  have hg : MeromorphicOn g U := fun z hz =>
    (hq z hz).meromorphicAt.mul (scalar_meromorphicAt univ F h.1 z trivial)
  let P := toMeromorphicNFOn g U
  have hn := meromorphicNFOn_toMeromorphicNFOn g U
  have hp (z) (hz : z ∈ U) : meromorphicOrderAt P z =
      (multiplicity F sphereInfty z : ℕ) + meromorphicOrderAt (scalarFinitePart F) z := by
    rw [show P = toMeromorphicNFOn g U from rfl, meromorphicOrderAt_toMeromorphicNFOn hg hz,
      meromorphicOrderAt_mul (hq z hz).meromorphicAt
        (scalar_meromorphicAt univ F h.1 z trivial), ho z hz]
  have hc (z) (hz : z ∈ U) (he : F z = sphereInfty) : meromorphicOrderAt P z = 0 := by
    have hl := (pole_iff h.1 z).mp he
    rw [hp z hz, multiplicity_pole h.1]
    revert hl
    cases meromorphicOrderAt (scalarFinitePart F) z with
    | top => simp
    | coe n =>
      simp only [WithTop.untop₀_coe, ← WithTop.coe_natCast, ← WithTop.coe_add,
        ← WithTop.coe_zero, WithTop.coe_eq_coe, WithTop.coe_lt_coe]
      omega
  have he (z) (hz : z ∈ U) : q z ≠ 0 ↔ F z ≠ sphereInfty := by
    rw [← (hq z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff, ho z hz]
    by_cases a : F z = sphereInfty
    · have b := (finiteFiber F sphereInfty (.inl h)).1 z a
      simp [a, multiplicity, b.ne']
    · simp [multiplicity, Expected.multiplicity, a]
  refine ⟨P, ?_, fun z hz => ⟨fun hqz => ?_, fun hqz => ?_⟩⟩
  · intro z hz
    apply (hn hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    by_cases a : F z = sphereInfty
    · exact (hc z hz a).ge
    rw [hp z hz]
    exact add_nonneg (by rw [← WithTop.coe_natCast, ← WithTop.coe_zero, WithTop.coe_le_coe]; exact Int.natCast_nonneg _) (not_lt.mp (mt (pole_iff h.1 z).mpr a))
  · have ha : AnalyticAt ℂ g z := (hq z hz).mul
      (scalarMeromorphicOn_finite_analytic univ F h.1 z trivial ((he z hz).mp hqz))
    exact ((hn hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds ha.meromorphicNFAt |>.mp
      (hg.toMeromorphicNFOn_eq_self_on_nhdsNE hz)).eq_of_nhds
  · exact (hn hz).meromorphicOrderAt_eq_zero_iff.mp (hc z hz
      (Classical.byContradiction fun a => (he z hz).mpr a hqz))

private theorem branch {a : ℂ} {r : ℝ} {f : ℂ → ℂ} {u : ℂ → ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall a r)) (ha : f a ≠ 0)
    (hu : ContinuousOn u (sphere a r))
    (hle : ∀ z ∈ sphere a r, f z ≠ 0 → Real.log ‖f z‖ ≤ u z) :
    Real.log ‖f a‖ ≤ Real.circleAverage u a r := by
  have h : AnalyticOnNhd ℂ f (closedBall a |r|) := by rwa [abs_of_pos hr]
  have hi := (h.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  let v := fun z => min (Real.log ‖f z‖) (u z)
  have he : (fun z => Real.log ‖f z‖) =ᶠ[codiscreteWithin (sphere a |r|)] v := by
    rw [abs_of_pos hr]
    have hn := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_closedBall a r).isPreconnected).resolve_left
        (fun e => ha (e (mem_closedBall_self hr.le)))
    filter_upwards [self_mem_codiscreteWithin (sphere a r),
      (codiscreteWithin_mono (sphere_subset_closedBall (x := a) (ε := r))) hn] with z hz hz'
    exact (min_eq_left (hle z hz hz')).symm
  calc
    _ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) a r := by
      rw [h.circleAverage_log_norm hr.ne' ha]
      apply le_add_of_nonneg_left
      apply finsum_nonneg
      intro z
      by_cases hz : z ∈ closedBall a |r|
      · apply mul_nonneg (mod_cast h.divisor_nonneg z)
        by_cases heq : a = z
        · simp [heq]
        apply Real.log_nonneg
        rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr heq))]
        simpa [mem_closedBall, dist_eq_norm', abs_of_pos hr] using hz
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
    _ = Real.circleAverage v a r := Real.circleAverage_congr_codiscreteWithin he hr.ne'
    _ ≤ _ := Real.circleAverage_mono (CircleIntegrable.congr_codiscreteWithin he hi)
      (hu.circleIntegrable hr.le) (fun _ _ => min_le_right _ _)

private theorem submean {U : Set ℂ} (hU : IsOpen U) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p U) (hq : AnalyticOnNhd ℂ q U)
    (hn : ∀ z ∈ U, q z = 0 → p z ≠ 0) :
    CircleSubmeanOn U (fun z => Real.log (max ‖p z‖ ‖q z‖)) := by
  have hpos (z) (hz : z ∈ U) : 0 < max ‖p z‖ ‖q z‖ := by
    by_cases e : q z = 0
    · exact lt_max_of_lt_left (norm_pos_iff.mpr (hn z hz e))
    · exact lt_max_of_lt_right (norm_pos_iff.mpr e)
  have hc := (hp.continuousOn.norm.sup hq.continuousOn.norm).log
    (fun z hz => (hpos z hz).ne')
  refine ⟨hU, hc, ?_⟩
  intro a r hr hs
  have ha := hpos a (hs (mem_closedBall_self hr.le))
  have hu := hc.mono (sphere_subset_closedBall.trans hs)
  change Real.log (max ‖p a‖ ‖q a‖) ≤ _
  rcases le_total ‖p a‖ ‖q a‖ with he | he
  · rw [max_eq_right he] at ha ⊢
    exact branch hr (hq.mono hs) (norm_pos_iff.mp ha) hu
      (fun _ _ e => Real.log_le_log (norm_pos_iff.mpr e) (le_max_right _ _))
  · rw [max_eq_left he] at ha ⊢
    exact branch hr (hp.mono hs) (norm_pos_iff.mp ha) hu
      (fun _ _ e => Real.log_le_log (norm_pos_iff.mpr e) (le_max_left _ _))

open Function.locallyFinsuppWithin
private theorem count_eq {F : Map} (hF : NonconstantMap F) {r : ℝ} (hr : 1 ≤ r)
    {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q univ)
    (ho : ∀ z ∈ closedBall (0 : ℂ) |r|, meromorphicOrderAt q z =
      (multiplicity F sphereInfty z : ℕ)) :
    counting F sphereInfty r = Real.circleAverage (fun z => Real.log ‖q z‖) 0 r -
      Real.log ‖meromorphicTrailingCoeffAt q 0‖ := by
  have hf : MeromorphicOn (scalarFinitePart F) univ := scalar_meromorphicAt univ F hF.1
  have hm : Meromorphic q := fun z => (hq z trivial).meromorphicAt
  let D := (divisor (scalarFinitePart F) univ)⁻
  have he (z) (hz : z ∈ closedBall (0 : ℂ) |r|) : D z = divisor q univ z := by
    dsimp only [D]
    rw [negPart_apply, hf.divisor_apply (mem_univ z), hq.meromorphicOn.divisor_apply
      (mem_univ z), ho z hz, multiplicity_pole hF.1]
    simp [negPart_def]
  have ht : toClosedBall r D = toClosedBall r (divisor q univ) := by
    ext z
    by_cases hz : z ∈ closedBall (0 : ℂ) |r|
    · rw [toClosedBall_eval_within _ hz, toClosedBall_eval_within _ hz, he z hz]
    · simp [apply_eq_zero_of_notMem _ hz]
  unfold counting
  rw [(counts F hF.1 r hr).1, ValueDistribution.logCounting_top,
    ← logCounting_divisor_eq_circleAverage_sub_const hm (by linarith : r ≠ 0)]
  change D.logCounting r = _
  simp only [Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, ht, he 0 (by simp)]

private theorem mean_eq {F : Map} (hF : NonconstantMap F) {r : ℝ} (hr : 1 ≤ r)
    {p q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q univ)
    (ho : ∀ z ∈ closedBall (0 : ℂ) |r|, meromorphicOrderAt q z =
      (multiplicity F sphereInfty z : ℕ))
    (hp : ∀ z ∈ closedBall (0 : ℂ) |r|, q z ≠ 0 → p z = q z * scalarFinitePart F z) :
    characteristic F r =
      Real.circleAverage (fun z => Real.log (max ‖p z‖ ‖q z‖)) 0 r -
        Real.log ‖meromorphicTrailingCoeffAt q 0‖ := by
  have hi := (hq.mono (subset_univ (sphere (0 : ℂ) |r|))).meromorphicOn.circleIntegrable_log_norm
  change proximity F r + counting F sphereInfty r = _
  rw [count_eq hF hr hq ho, ← add_sub_assoc]
  unfold proximity Expected.proximity
  rw [← Real.circleAverage_add (integrable F hF.1 r).2 hi]
  congr 1
  apply Real.circleAverage_congr_codiscreteWithin _ (by linarith : r ≠ 0)
  have hn := (hq.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
    (fun e => by
      have hz := ho 0 (by simp)
      have ez : q = 0 := funext fun z => e (mem_univ z)
      rw [ez] at hz
      simp [← WithTop.coe_natCast] at hz)
  filter_upwards [self_mem_codiscreteWithin (sphere (0 : ℂ) |r|),
    codiscreteWithin_mono (subset_univ _) hn] with z hz hne
  simp only [Pi.add_apply, hp z (sphere_subset_closedBall hz) hne, norm_mul,
    Real.posLog_eq_log_max_one (norm_nonneg _)]
  rw [add_comm, ← Real.log_mul (norm_ne_zero_iff.mpr hne)
    (show max 1 ‖scalarFinitePart F z‖ ≠ 0 by positivity),
    mul_max_of_nonneg _ _ (norm_nonneg _), mul_one, max_comm]

theorem characteristicMeans : Expected.characteristicMeans := by
  intro F h R hR
  let U := ball (0 : ℂ) (R + 1)
  have hs : closedBall (0 : ℂ) R ⊆ U := closedBall_subset_ball (by linarith)
  obtain ⟨Q,hQ,ho⟩ := denominator F h (R + 1)
  have hq := hQ.mono (subset_univ U)
  obtain ⟨P,hP,hp⟩ := numerator F h U Q.eval hq ho
  refine ⟨U,P,Q,hs,hP,fun z hz => ⟨ho z hz, hp z hz⟩,
    submean isOpen_ball hP hq (fun z hz => (hp z hz).2), ?_⟩
  intro r hr
  have hi : closedBall (0 : ℂ) |r| ⊆ U := by
    rw [abs_of_pos (zero_lt_one.trans_le hr.1)]
    exact (closedBall_subset_closedBall hr.2).trans hs
  exact mean_eq h hr.1 hQ (fun z hz => ho z (hi hz)) (fun z hz => (hp z (hi hz)).1)

theorem characteristicRegularity : Expected.characteristicRegularity := by
  intro F h
  constructor
  · intro x hx
    change 1 ≤ x at hx
    obtain ⟨U,P,Q,hs,_,_,hu,he⟩ := characteristicMeans F h (x + 1) (by linarith)
    have hc : ContinuousOn (Expected.characteristic F) (Icc 1 (x + 1)) := by
      have hm := continuousOn_circleAverage hu.2.1 (a := 0) (s := Icc 1 (x + 1))
        (fun r hr => zero_le_one.trans hr.1)
        (fun r hr => (sphere_subset_closedBall.trans
          (closedBall_subset_closedBall hr.2)).trans hs)
      exact (hm.sub (continuousOn_const (c := Real.log ‖meromorphicTrailingCoeffAt Q.eval 0‖))).congr
        (fun r hr => he r hr)
    apply (hc x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (by linarith : x < x + 1)))
  · intro x hx y hy hxy
    change 1 ≤ y at hy
    obtain ⟨U,P,Q,hs,_,_,hu,he⟩ := characteristicMeans F h (y + 1) (by linarith)
    rw [he x ⟨hx, by linarith⟩, he y ⟨hy, by linarith⟩]
    exact sub_le_sub (circleAverage_le hu (zero_le_one.trans hx) hxy
      ((closedBall_subset_closedBall (by linarith : y ≤ y + 1)).trans hs)) le_rfl

end FourVolumeAnalysis.Nevanlinna
