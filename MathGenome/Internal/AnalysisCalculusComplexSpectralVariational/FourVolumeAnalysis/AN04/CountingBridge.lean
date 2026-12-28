import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CountingBridge
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_03
noncomputable section
open Set Filter D12Complex D12Complex.LocalQuotientsArithmetic Function
open scoped Topology Classical
namespace FourVolumeAnalysis.Nevanlinna.CountingBridge

theorem boundary : Expected.Bridge.boundary := by
  refine ⟨integrable, proximity_zero, weight_boundary, ?_⟩
  intro F hF r hr h he
  exact ⟨CircleIntegrable.congr_codiscreteWithin he (integrable F hF r).2,
    Real.circleAverage_congr_codiscreteWithin he.symm (ne_of_gt (lt_of_lt_of_le zero_lt_one hr))⟩

theorem reciprocal : Expected.Bridge.reciprocal := by
  intro F hF z
  exact finitePart_fill_germ (scalar_meromorphicAt univ F hF z trivial).inv

theorem representatives : Expected.Bridge.representatives := by
  intro F f h r hr
  have he : scalarFinitePart F =ᶠ[codiscrete ℂ] f :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mpr h
  have hn : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
  exact ⟨ValueDistribution.logCounting_congr_codiscrete he,
    ValueDistribution.proximity_congr_codiscrete (a := ⊤) he hn,
    ValueDistribution.characteristic_congr_codiscrete he hn⟩

theorem postcompose : Expected.Bridge.postcompose := by
  intro F f hF he L
  have h : F = fill f := funext fun z =>
    (scalar_eq_fill univ F hF (mem_univ z)).trans (fill_congr _ _ _ (he z))
  rw [h]
  exact ⟨rfl,rfl,rfl⟩

theorem leadingFactor : Expected.Bridge.leadingFactor := by
  intro F
  refine ⟨leading_ne_zero F, ?_⟩
  have hm := scalar_meromorphicAt univ F.val F.property.1 0 trivial
  have hn : meromorphicOrderAt (scalarFinitePart F.val) 0 ≠ ⊤ := fun ht =>
    leading_ne_zero F (MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top ht)
  obtain ⟨n,he⟩ := WithTop.ne_top_iff_exists.mp hn
  obtain ⟨u,hu,hnz,heq⟩ := (meromorphicOrderAt_eq_int_iff hm).mp he.symm
  refine ⟨n,u,he.symm,hu,(hu.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hnz heq).symm,?_⟩
  simpa [smul_eq_mul, EventuallyEq] using heq

variable {F : Map}

theorem pole_iff (hF : ScalarMeromorphicOn univ F) (z : ℂ) :
    F z = sphereInfty ↔ meromorphicOrderAt (scalarFinitePart F) z < 0 := by
  have h : F z = fill (scalarFinitePart F) z := scalar_eq_fill univ F hF (mem_univ z)
  rw [h, fill]
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (OnePoint.coe_ne_infty _) ‹_›

theorem finite_iff (hF : ScalarMeromorphicOn univ F) (a z : ℂ) :
    F z = sphereFinite a ↔ 0 < meromorphicOrderAt (fun w => scalarFinitePart F w - a) z := by
  have hm := scalar_meromorphicAt univ F hF z trivial
  have hs : MeromorphicAt (fun w => scalarFinitePart F w - a) z := hm.sub analyticAt_const.meromorphicAt
  rw [← tendsto_zero_iff_meromorphicOrderAt_pos hs]
  constructor
  · intro he
    have ha := scalarMeromorphicOn_finite_analytic univ F hF z trivial
      (he.symm ▸ (OnePoint.coe_ne_infty a : sphereFinite a ≠ sphereInfty))
    have ht : Tendsto (scalarFinitePart F) (𝓝[≠] z) (𝓝 a) := by
      simpa only [scalarFinitePart, he, finiteCoordinate_sphereFinite] using
        (ha.continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto
    simpa using ht.sub_const a
  · intro ht
    have h : Tendsto (scalarFinitePart F) (𝓝[≠] z) (𝓝 a) := by
      simpa using ht.add_const a
    have hn := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hm).mp ⟨a,h⟩
    have ha := scalarMeromorphicOn_finite_analytic univ F hF z trivial
      (mt (pole_iff hF z).mp (not_lt.mpr hn))
    exact (scalar_eq_fill univ F hF (mem_univ z)).trans ((fill_of_analyticAt ha).trans
      (congrArg sphereFinite (tendsto_nhds_unique ha.continuousAt.continuousWithinAt h)))

theorem multiplicity_pole (hF : ScalarMeromorphicOn univ F) (z : ℂ) :
    multiplicity F sphereInfty z = (-(meromorphicOrderAt (scalarFinitePart F) z).untop₀).toNat := by
  simp only [multiplicity, Expected.multiplicity, Expected.order, ite_true, pole_iff hF]
  cases meromorphicOrderAt (scalarFinitePart F) z with
  | top => simp
  | coe n => simp; omega

theorem multiplicity_finite (hF : ScalarMeromorphicOn univ F) (a z : ℂ) :
    multiplicity F (sphereFinite a) z =
      (meromorphicOrderAt (fun w => scalarFinitePart F w - a) z).untop₀.toNat := by
  simp only [multiplicity, Expected.multiplicity, finiteCoordinate_sphereFinite,
    show sphereFinite a ≠ sphereInfty from OnePoint.coe_ne_infty a, ite_false, finite_iff hF]
  cases meromorphicOrderAt (fun w => scalarFinitePart F w - a) z with
  | top => simp
  | coe n => simp; omega

theorem finiteFiber : Expected.Bridge.finiteFiber := by
  intro F a h
  have hF : ScalarMeromorphicOn univ F := h.elim (fun e => e.1) (fun e => e.1.1)
  have hp : ∀ z, F z = a → 0 < multiplicity F a z := by
    intro z hz
    rcases sphere_eq_infty_or_finite a with rfl | ⟨b,rfl⟩
    · rw [multiplicity_pole hF]
      have hn := (pole_iff hF z).mp hz
      revert hn
      cases meromorphicOrderAt (scalarFinitePart F) z <;> simp
    · rw [multiplicity_finite hF]
      have hn := (finite_iff hF b z).mp hz
      have hf : MeromorphicOn (fun w => scalarFinitePart F w - b) univ :=
        fun w _ => (scalar_meromorphicAt univ F hF w trivial).sub analyticAt_const.meromorphicAt
      have ht : meromorphicOrderAt (fun w => scalarFinitePart F w - b) z ≠ ⊤ := by
        intro he
        have hc : ∀ w, F w = sphereFinite b := fun w => (finite_iff hF b w).mpr (by
          rw [hf.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
            (mem_univ z) (mem_univ w) he]
          exact WithTop.coe_lt_top 0)
        rcases h with ⟨_,x,y,hxy⟩ | ⟨⟨_,x,hx⟩,hb⟩
        · exact hxy ((hc x).trans (hc y).symm)
        · exact hb.elim (OnePoint.coe_ne_infty b) (fun e => hx ((hc x).trans e))
      obtain ⟨n,he⟩ := WithTop.ne_top_iff_exists.mp ht
      rw [← he] at hn ⊢
      simpa using hn
  exact ⟨hp, fun r => (finiteMultiplicity F hF a r).subset fun z hz =>
    ⟨hz.1, (hp z hz.2).ne'⟩⟩

open Function.locallyFinsuppWithin
private theorem weighted (D : locallyFinsupp ℂ ℤ) (m : ℂ → ℕ)
    (he : ∀ z, (m z : ℤ) = D z) (r : ℝ) (hr : 1 ≤ r) :
    (∑ᶠ z, (m z : ℝ) * weight r z) = D.logCounting r := by
  let A := fun z : ℂ => ((toClosedBall r D z : ℤ) : ℝ) * Real.log (r * ‖z‖⁻¹)
  let B := fun z : ℂ => if z = 0 then (D 0 : ℝ) * Real.log r else 0
  have ha : HasFiniteSupport A := by
    apply ((toClosedBall r D).finiteSupport (isCompact_closedBall _ _)).subset
    intro z hz
    change A z ≠ 0 at hz
    change toClosedBall r D z ≠ 0
    intro e
    exact hz (by simp [A,e])
  have hb : HasFiniteSupport B := by
    apply (Set.finite_singleton (0 : ℂ)).subset
    intro z hz
    by_contra hn
    exact (show B z ≠ 0 from hz) (ite_eq_right (show z ≠ 0 from hn))
  have h : (fun z => (m z : ℝ) * weight r z) = fun z => A z + B z := by
    funext z
    have e : (m z : ℝ) = (D z : ℝ) := by exact_mod_cast he z
    rw [e]
    by_cases hz : z = 0
    · simp [hz, weight, Expected.weight, A, B]
    · simp only [A,B,weight,Expected.weight,hz,ite_false,add_zero,toClosedBall_apply,
        locallyFinsuppWithin.restrict_apply, Metric.mem_closedBall, dist_zero_right, abs_of_pos (lt_of_lt_of_le zero_lt_one hr)]
      split <;> simp [div_eq_mul_inv]
  rw [h, finsum_add_distrib ha hb, finsum_eq_single B 0 (fun z hz => ite_eq_right hz)]
  simp only [B, ite_true]
  rfl

theorem counts : Expected.Bridge.counts := by
  intro F hF r hr
  have hf : MeromorphicOn (scalarFinitePart F) univ := scalar_meromorphicAt univ F hF
  have hp : counting F sphereInfty r = ValueDistribution.logCounting (scalarFinitePart F) ⊤ r := by
    rw [ValueDistribution.logCounting_top]
    apply weighted _ (multiplicity F sphereInfty) _ _ hr
    intro z
    rw [multiplicity_pole hF, negPart_apply, hf.divisor_apply (mem_univ z)]
    simp [negPart_def]
  refine ⟨hp, ?_, ?_⟩
  · intro a
    have hg : MeromorphicOn (fun z => scalarFinitePart F z - a) univ :=
      fun z hz => (hf z hz).sub analyticAt_const.meromorphicAt
    rw [ValueDistribution.logCounting_coe]
    apply weighted _ (multiplicity F (sphereFinite a)) _ _ hr
    intro z
    rw [multiplicity_finite hF, posPart_apply, hg.divisor_apply (mem_univ z)]
    simp [posPart_def]
  · change proximity F r + counting F sphereInfty r = _
    rw [hp]
    rfl

theorem finiteChange (hF : ScalarMeromorphicOn univ F) {r : ℝ} (hr : 1 ≤ r)
    {s : Set ℂ} (hs : s.Finite) {h : ℂ → ℝ}
    (he : ∀ z ∉ s, Real.posLog ‖scalarFinitePart F z‖ = h z) :
    CircleIntegrable h 0 r ∧ Real.circleAverage h 0 r = proximity F r := by
  apply boundary.2.2.2 F hF r hr h
  filter_upwards [compl_finite_mem_codiscreteWithin hs] with z hz using he z hz

/-- A scalar calculation of the postcomposition may ignore exceptional point values
of the input and use the finite-coordinate formula on punctured germs. -/
theorem postcompose_germ (hF : ScalarMeromorphicOn univ F) {f : ℂ → ℂ}
    (he : ∀ z, scalarFinitePart F =ᶠ[𝓝[≠] z] f) (L : RiemannSphere → RiemannSphere)
    (z : ℂ) : scalarFinitePart (L ∘ F) =ᶠ[𝓝[≠] z]
      scalarFinitePart (L ∘ sphereFinite ∘ f) := by
  have hm := scalar_meromorphicAt univ F hF z trivial
  filter_upwards [he z, hm.eventually_analyticAt] with w hw ha
  have e : F w = sphereFinite (f w) :=
    (scalar_eq_fill univ F hF (mem_univ w)).trans
      ((fill_of_analyticAt ha).trans (congrArg sphereFinite hw))
  simp only [scalarFinitePart, comp_apply, e]

end FourVolumeAnalysis.Nevanlinna.CountingBridge
