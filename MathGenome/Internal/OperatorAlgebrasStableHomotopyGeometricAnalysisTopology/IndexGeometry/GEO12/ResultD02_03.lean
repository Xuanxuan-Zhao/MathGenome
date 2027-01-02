import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakGaugeGain
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EllipticHolder
import MathGenome.Internal.FourierSobolev.P102.U4.Truncations
import MathGenome.Internal.FourierSobolev.P102.Sobolev.CriticalMorreyEmbeddings
import MathGenome.Internal.LinearPDE.P201.Elliptic.NewtonHessian

noncomputable section
open MeasureTheory Filter Set P201Specs P201Specs.Elliptic.LocalW2p
open scoped ENNReal ContDiff Matrix.Norms.Operator Topology
namespace IndexGeometry.GEO12
open GaugeSpaces Gauge WeakGaugeGain InteriorLp
namespace InteriorSmooth
variable {V U Ω : Domain 4} {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
open private domainLoc from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
open private holder_of_real from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakGaugeGain

set_option maxHeartbeats 1200000
open P102.U4 (sobolevUnderlying)

def Ball (V : Domain 4) := ∃ x t, 0 < t ∧ (V : Set X) = Metric.ball x t

lemma shrink {x : X} (hx : x ∈ Ω) :
    ∃ V : Domain 4, x ∈ V ∧ RelativelyCompactIn V Ω ∧ Ball V := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  refine ⟨⟨Metric.ball x (r/2),Metric.isOpen_ball⟩, Metric.mem_ball_self (by linarith),
    ⟨?_,?_⟩,x,r/2,by linarith,rfl⟩
  · exact (Metric.isBounded_ball).isCompact_closure
  · exact Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hs)

lemma sub (h : RelativelyCompactIn V Ω) : V ≤ Ω := fun _ hx => h.2 (subset_closure hx)
lemma finite (h : RelativelyCompactIn V Ω) : IsFiniteMeasure (domainMeasure V) :=
  ⟨by rw [domainMeasure,Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt h.1.measure_lt_top⟩

lemma graph {u : Scalar} {g : Axis → Scalar}
    (hu : MemLp u p (domainMeasure V)) (hg : ∀ i, MemLp (g i) p (domainMeasure V))
    (he : ∀ i, distributionDerivative {i} (regularDistribution V u) = regularDistribution V (g i)) :
    ∃ w : W ℝ V 1 p, ⇑(sobolevUnderlying w) =ᵐ[domainMeasure V] u := by
  have reg {f : Scalar} (h : MemLp f p (domainMeasure V)) :
      regularDistribution V (h.toLp f) = regularDistribution V f :=
    (P102.U4.regular_injectivity 4 ℝ V _ _ (domainLoc (MeasureTheory.Lp.memLp _))
      (domainLoc h)).mpr h.coeFn_toLp
  obtain ⟨w,hw,_⟩ := P102.U4.Truncations.exists_sobolev_of_coordinates
    (Ω := V) (p := p) (hu.toLp u) (fun i => (hg i).toLp (g i)) (by
      intro i
      exact (congrArg (distributionDerivative {i}) (reg hu)).trans
        ((he i).trans (reg (hg i)).symm))
  exact ⟨w,by rw [hw]; exact hu.coeFn_toLp⟩

open P102.Sobolev in
lemma embed {a b : ℝ} (hv : Ball V) (ha : 1 ≤ a) (ha4 : a < 4) (hb : b = 4*a/(4-a))
    (hp : p = ENNReal.ofReal a) {u : Scalar} {g : Axis → Scalar}
    (hu : MemLp u p (domainMeasure V)) (hg : ∀ i, MemLp (g i) p (domainMeasure V))
    (he : ∀ i, distributionDerivative {i} (regularDistribution V u) = regularDistribution V (g i)) :
    MemLp u (ENNReal.ofReal b) (domainMeasure V) := by
  obtain ⟨w,hw⟩ := graph hu hg he
  obtain ⟨x,t,ht,heq⟩ := hv
  have hv : V = ⟨Metric.ball x t,Metric.isOpen_ball⟩ := SetLike.coe_injective heq
  subst V
  obtain ⟨e,h⟩ := GaugeBallGeometry.ballGeometry x t ht
  have ha0 : 0 ≤ a := by linarith
  have h1 : 1 ≤ a.toNNReal := by exact_mod_cast (show 1 ≤ (a.toNNReal : ℝ) by
    rw [Real.coe_toNNReal _ ha0]; exact ha)
  have h4 : a.toNNReal < ((3 + 1 : ℕ) : NNReal) := by
    norm_num
    exact ha4
  have hq : ENNReal.ofReal b = (criticalExponent 4 (Real.toNNReal a) : ℝ≥0∞) := by
    rw [hb]
    change ((4*a/(4-a)).toNNReal : ℝ≥0∞) = _
    apply congrArg (fun x : NNReal => (x : ℝ≥0∞))
    apply NNReal.coe_injective
    simp [criticalExponent, Real.coe_toNNReal _ ha0,Real.coe_toNNReal _ (show 0 ≤ 4*a/(4-a)
      by have : 0 < 4-a := by linarith
         positivity),NNReal.coe_sub (show Real.toNNReal a ≤ (4:NNReal) by
           exact_mod_cast (show (Real.toNNReal a : ℝ) ≤ 4 by rw [Real.coe_toNNReal _ ha0]; linarith))]
  subst p
  have : Fact (1 ≤ (a.toNNReal : ℝ≥0∞)) := ⟨by exact_mod_cast h1⟩
  obtain ⟨_,hJ⟩ := subcritical_lipschitz 3 (by decide) e _ h _ h1 h4
  obtain ⟨T,_,hT⟩ := (hJ ℝ).2
  rw [hq]
  exact (MeasureTheory.Lp.memLp (T w)).ae_eq ((hT w).trans hw)

variable {u : Data 4 n} {d : Axis → Data 4 n} {m : MetricField}
    {L : System Ω n} {N : Nonlinearity Ω n} {x : X}

structure Equation (L : System Ω n) (N : Nonlinearity Ω n) (m : MetricField)
    (u : Data 4 n) (d : Axis → Data 4 n) : Prop where
  metric : MetricOn Ω m
  symbol : ∀ i j x, x ∈ Ω → (L.a i j).val x = (m x)⁻¹ i j
  loc : ∀ k, LocallyIntegrableOn (u k) Ω volume
  grad : ∀ i k, LocallyIntegrableOn (d i k) Ω volume
  rhs : ∀ k, LocallyIntegrableOn (N.apply u d k) Ω volume
  first : ∀ i k, distributionDerivative {i} (regularDistribution Ω (u k)) =
    regularDistribution Ω (d i k)
  eqn : ∀ k, L.apply (fun l => regularDistribution Ω (u l)) k =
    regularDistribution Ω (N.apply u d k)

def Around (Ω : Domain 4) (x : X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Data 4 n)
    (d : Axis → Data 4 n) :=
  ∃ V : Domain 4, x ∈ V ∧ RelativelyCompactIn V Ω ∧ Ball V ∧
    ∃ H, Jets p V u d H

lemma Equation.localize (E : Equation L N m u d) (hx : x ∈ U) (hU : U ≤ Ω)
    {w : Fin n → W ℝ U 2 p} (hw : ∀ k, RepresentsOn (u k) (w k)) :
    Around Ω x p u d := by
  obtain ⟨V,hxV,hV,hb⟩ := shrink hx
  refine ⟨V,hxV,⟨hV.1,hV.2.trans hU⟩,hb,fun i j k => ⇑((w k).val (SmallDirichlet.d2 i j)),?_⟩
  intro k
  have hf (i) := restrictWeakDerivative hU (E.loc k) (E.grad i k) (E.first i k)
  have hd (i) : MemLp (d i k) p (domainMeasure U) := by
    have h := (hw k).2.2 (SmallDirichlet.d1 i)
    exact (MeasureTheory.Lp.memLp _).ae_eq ((P102.U4.regular_injectivity 4 ℝ U _ _
      (domainLoc (MeasureTheory.Lp.memLp _)) ((E.grad i k).mono_set hU)).mp
      (h.symm.trans (hf i)))
  exact (Jet.of_rep (hw k) hd hf).restrict (sub hV)


/-- One elliptic step on nested balls. The gradient embeds at b. Embedding the value again
at input e ≤ b yields exponent c. Since c/2 ≥ b, the quadratic potential and the
gradient both belong to Lᵇ, giving an Lᵗ source after multiplication by the value. -/
lemma Equation.improve (E : Equation L N m u d) (h : Around Ω x p u d)
    (a b c e t : ℝ) (hp : p = ENNReal.ofReal a)
    (ha : 1 ≤ a) (ha4 : a < 4) (hb : b = 4*a/(4-a))
    (he : 1 ≤ e) (he4 : e < 4) (heb : e ≤ b) (hc : c = 4*e/(4-e))
    (hbc : b ≤ c/2) (ht : 1 < t) (htc : t ≤ c) (htb : b⁻¹ + c⁻¹ = t⁻¹)
    [Fact (1 ≤ ENNReal.ofReal t)] : Around Ω x (ENNReal.ofReal t) u d := by
  obtain ⟨V,hx,hV,hball,H,hj⟩ := h
  have := finite hV
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd (i k) : MemLp (d i k) (ENNReal.ofReal b) (domainMeasure V) :=
    embed hball ha ha4 hb hp ((hj k).grad i) (fun j => (hj k).hess j i)
      (fun j => (hj k).second j i)
  have hu (k) : MemLp (u k) (ENNReal.ofReal c) (domainMeasure V) := by
    have h0 := embed hball ha ha4 hb hp (hj k).base (hj k).grad (hj k).first
    have : Fact (1 ≤ ENNReal.ofReal e) := ⟨ENNReal.one_le_ofReal.mpr he⟩
    exact embed hball he he4 hc rfl (h0.mono_exponent (ENNReal.ofReal_le_ofReal heb))
      (fun i => (hd i k).mono_exponent (ENNReal.ofReal_le_ofReal heb)) (hj k).first
  have hs (g : SmoothCoefficient ℝ Ω) : MemLp g.val ⊤ (domainMeasure V) := by
    obtain ⟨A,hA⟩ := hV.1.exists_bound_of_continuousOn (g.property.continuousOn.mono hV.2)
    exact MemLp.of_bound ((g.property.continuousOn.mono (sub hV)).aestronglyMeasurable
      V.isOpen.measurableSet) A ((ae_restrict_mem V.isOpen.measurableSet).mono
        fun y hy => hA y (subset_closure hy))
  have := holder_of_real hc0 hc0 (show 0 < c/2 by linarith) (by field_simp; ring)
  have := holder_of_real hb0 hc0 (by linarith : 0 < t) htb
  have hf (k) : MemLp (N.apply u d k) (ENNReal.ofReal t) (domainMeasure V) := by
    unfold Nonlinearity.apply
    apply memLp_finsetSum
    intro l _
    apply MemLp.add
    · apply memLp_finsetSum
      intro i _
      have hB : MemLp (N.B u k l i) (ENNReal.ofReal c) (domainMeasure V) :=
        memLp_finsetSum _ fun j _ => (hs (N.drift k l i j)).fun_mul (hu j)
      simp_rw [mul_comm (N.B u k l i _)]
      exact (hd i l).fun_mul hB
    · have hC : MemLp (N.C u k l) (ENNReal.ofReal (c/2)) (domainMeasure V) := by
        unfold Nonlinearity.C
        apply memLp_finsetSum
        intro j _
        apply MemLp.fun_mul (p := ENNReal.ofReal c) _ (hu j)
        exact ((hs (N.quad k l j)).mono_exponent
          (show ENNReal.ofReal c ≤ ⊤ from le_top)).add
            (memLp_finsetSum _ fun s _ => (hs (N.cubic k l j s)).fun_mul (hu s))
      exact (hC.mono_exponent (ENNReal.ofReal_le_ofReal hbc)).fun_mul (hu l)
  obtain ⟨U,hxU,hU,_⟩ := shrink hx
  obtain ⟨W,hxW,hW,_⟩ := shrink hxU
  let K := L.onDomain (sub hV)
  obtain ⟨lam,hlam,hell⟩ := ellipticity (L := K) hU
    (show MetricOn V m from ⟨fun y hy => E.metric.1 y (sub hV hy),
      fun i j => (E.metric.2 i j).mono (sub hV)⟩)
    (fun i j y hy => E.symbol i j y (sub hV hy))
  obtain ⟨M,hM,hbnd⟩ := jet_bounds K hU
  obtain ⟨_,_,est⟩ := uniformInterior 4 n (by decide) t ht V W U hW hU lam M hlam hM
  obtain ⟨w,hw,_⟩ := est K hell hbnd u (N.apply u d)
    (fun k D hD => ((hu k).mono_exponent (ENNReal.ofReal_le_ofReal htc)).mono_measure
      (Measure.restrict_mono (sub hD) le_rfl))
    (fun k D hD => (hf k).mono_measure (Measure.restrict_mono (sub hD) le_rfl))
    (restrict_system (sub hV) E.loc E.rhs E.eqn)
  exact E.localize hxW (le_trans (sub hW) (le_trans (sub hU) (sub hV))) hw

abbrev finalP := ENNReal.ofReal (24/5)
local instance finalFact : Fact (1 ≤ finalP) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

/-- The final embedding uses input 24/7 below the critical dimension, even though
the derivative is already in L⁶. The product L²⁴ · L⁶ then gives L^(24/5). -/
lemma Equation.iterate (E : Equation L N m u d)
    (h : Around Ω x SmallDirichlet.high u d) : Around Ω x finalP u d := by
  have : Fact (1 ≤ ENNReal.ofReal (12/7)) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  have : Fact (1 ≤ ENNReal.ofReal (12/5)) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  have h1 : Around Ω x (ENNReal.ofReal (12/7)) u d := by
    apply E.improve h (3/2) (12/5) 6 (12/5) (12/7) rfl <;> norm_num
  have h2 : Around Ω x (ENNReal.ofReal (12/5)) u d := by
    apply E.improve h1 (12/7) 3 12 3 (12/5) rfl <;> norm_num
  apply E.improve h2 (12/5) 6 24 (24/7) (24/5) rfl <;> norm_num


open P201Specs.Elliptic P201Specs.Elliptic.NewtonHessian
open Support.EllipticHolder P201.Elliptic.NewtonHessian

lemma continuous_prod {f g : Scalar} (hf : ContinuousOn f V)
    (hg : Continuous g) (hs : tsupport g ⊆ (V : Set X)) :
    Continuous (fun y => f y * g y) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ tsupport g
  · exact (hf.continuousAt (V.isOpen.mem_nhds (hs hy))).mul hg.continuousAt
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with t ht
    simp [ht]

lemma derivative_pair {f g : Scalar} {i : Axis}
    (hf : LocallyIntegrableOn f V volume) (hg : LocallyIntegrableOn g V volume)
    (he : distributionDerivative {i} (regularDistribution V f) = regularDistribution V g)
    (φ : Test ℝ V) : (∫ y, g y * φ y) = -∫ y, f y * firstPartial φ i y := by
  rw [← P201.Weyl.regular_apply V _ hg]
  change regularDistribution V g φ = _
  rw [← he,Frame.derivativeTest,
    P201.Weyl.regular_apply V _ hf]
  simp [P102.U4.testPartialWord_coe, P102.U4.partialWord, firstPartial,coordinate]

/-- Localize the continuous representatives with a cutoff equal to one near x,
then identify their classical derivatives by the whole-space weak derivative theorem. -/
lemma classical_first {f : Scalar} {g : Axis → Scalar}
    (hf : ContinuousOn f V) (hg : ∀ i, ContinuousOn (g i) V)
    (he : ∀ i, distributionDerivative {i} (regularDistribution V f) =
      regularDistribution V (g i)) :
    ContDiffOn ℝ 1 f V ∧ ∀ i, EqOn (firstPartial f i) (g i) V := by
  suffices h : ∀ x ∈ V, ContDiffAt ℝ 1 f x ∧ ∀ i, firstPartial f i x = g i x from
    ⟨fun x hx => (h x hx).1.contDiffWithinAt, fun i x hx => (h x hx).2 i⟩
  intro x hx
  obtain ⟨χ,_,D,hD,_,hχ⟩ := P102.U4.cutoff 4 V ⟨{x},isCompact_singleton⟩
    (singleton_subset_iff.mpr hx)
  let F := fun y => f y * χ y
  let G := fun i y => g i y * χ y + f y * firstPartial χ i y
  have hF : Continuous F := continuous_prod hf χ.contDiff.continuous χ.tsupport_subset
  have hG (i) : Continuous (G i) :=
    (continuous_prod (hg i) χ.contDiff.continuous χ.tsupport_subset).add
      (continuous_prod hf (test_partial_smooth χ.contDiff i).continuous
        ((tsupport_fderiv_apply_subset ℝ _).trans χ.tsupport_subset))
  have hw (i) : distributionDerivative {i} (regularDistribution ⊤ F) =
      regularDistribution ⊤ (G i) := by
    ext φ
    rw [Frame.derivativeTest, P201.Weyl.regular_apply _ _ (hF.continuousOn.locallyIntegrableOn
      MeasurableSet.univ), P201.Weyl.regular_apply _ _ ((hG i).continuousOn.locallyIntegrableOn
      MeasurableSet.univ)]
    let ψ : Test ℝ V := ⟨fun y => χ y * φ y, χ.contDiff.mul φ.contDiff,
      χ.hasCompactSupport.mul_right,tsupport_mul_subset_left.trans χ.tsupport_subset⟩
    have h := derivative_pair (hf.locallyIntegrableOn V.isOpen.measurableSet)
      ((hg i).locallyIntegrableOn V.isOpen.measurableSet) (he i) ψ
    have prod (y) : firstPartial ψ i y =
        χ y * firstPartial φ i y + φ y * firstPartial χ i y := by
      change fderiv ℝ (fun z => χ z * φ z) y _ = _
      rw [fderiv_fun_mul (χ.contDiff.differentiable (by simp) y)
        (φ.contDiff.differentiable (by simp) y)]
      rfl
    have hφ (a : Scalar) (ha : Continuous a) :
        Integrable (fun y => a y * φ y) (volume : Measure X) :=
      (ha.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have h1 := hφ _ (continuous_prod (hg i) χ.contDiff.continuous χ.tsupport_subset)
    have h2 := hφ _ (continuous_prod hf (test_partial_smooth χ.contDiff i).continuous
      ((tsupport_fderiv_apply_subset ℝ _).trans χ.tsupport_subset))
    have h3 := integrable_partial_test (Ω := ⊤) hF.continuousOn φ.contDiff
      φ.hasCompactSupport φ.tsupport_subset i
    have ex (y) : f y * firstPartial ψ i y =
        F y * firstPartial φ i y + f y * firstPartial χ i y * φ y := by
      rw [prod]; unfold F; ring
    simp only [ex,integral_add h3 h2] at h
    change (∫ y, g i y * (χ y * φ y)) = _ at h
    simp_rw [← mul_assoc (g i _) (χ _) (φ _)] at h
    simp only [G, add_mul,integral_add h1 h2,P102.U4.testPartialWord_coe,
      P102.U4.partialWord]
    change -(∫ y, F y * firstPartial φ i y) = _
    linarith
  have hne : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
    Filter.Eventually.mono (D.isOpen.mem_nhds (hD (mem_singleton x))) fun y hy => hχ y hy
  have hfe : f =ᶠ[𝓝 x] F := by
    filter_upwards [hne] with y hy
    simp [F,hy]
  refine ⟨(continuous_weak_contDiff_one hF hG hw).contDiffAt.congr_of_eventuallyEq hfe,?_⟩
  intro i
  have hi : firstPartial F i x = G i x := by
    simpa [multiPartial,P102.U4.multiPartial,P102.U4.partialWord,firstPartial,coordinate]
      using congrFun (continuous_weak_multiPartial_one hF hG hw i) x
  rw [firstPartial,hfe.fderiv_eq]
  change firstPartial F i x = _
  rw [hi]
  simp [G,hne.eq_of_nhds,firstPartial,hne.fderiv_eq]


lemma morrey (hv : Ball V) {f : Scalar} {g : Axis → Scalar}
    (hf : MemLp f finalP (domainMeasure V)) (hg : ∀ i, MemLp (g i) finalP (domainMeasure V))
    (he : ∀ i, distributionDerivative {i} (regularDistribution V f) = regularDistribution V (g i)) :
    ∃ v : Scalar, ContinuousOn v V ∧ v =ᵐ[domainMeasure V] f ∧
      IsHolderOn (1/6) v V := by
  obtain ⟨w,hw⟩ := graph hf hg he
  obtain ⟨x,t,ht,heq⟩ := hv
  have hv : V = ⟨Metric.ball x t,Metric.isOpen_ball⟩ := SetLike.coe_injective heq
  subst V
  obtain ⟨e,h⟩ := GaugeBallGeometry.ballGeometry x t ht
  obtain ⟨_,_,emb⟩ := P102.Sobolev.IntegerEmbeddings.finite 3 e _ h ℝ finalP
    (by norm_num [finalP,← ENNReal.ofReal_natCast,ENNReal.ofReal_lt_ofReal_iff])
    ENNReal.ofReal_ne_top
  obtain ⟨v,hv,he',⟨A,B,hA,hB,_,hb,hs⟩,_⟩ := emb w
  refine ⟨v,hv.mono subset_closure,(Filter.EventuallyEq.symm he').trans hw,A,B,hA,hB,
    fun y hy => hb y (subset_closure hy),fun y hy z hz => ?_⟩
  have eq : 1 - ((3+1 : ℕ) : ℝ) / finalP.toReal = 1/6 := by
    norm_num [finalP, ENNReal.toReal_ofReal]
  rw [dist_eq_norm,← eq]
  exact hs y (subset_closure hy) z (subset_closure hz)

lemma representatives {f : Scalar} {g : Axis → Scalar} {H : Axis → Axis → Scalar}
    (hv : Ball V) (j : Jet V finalP f g H) :
    ∃ v : Scalar, EllipticHolder.C1Holder (1/6) v V ∧ v =ᵐ[domainMeasure V] f ∧
      ∀ i, firstPartial v i =ᵐ[domainMeasure V] g i := by
  obtain ⟨v,hv',hvf,_⟩ := morrey hv j.base j.grad j.first
  have h (i) := morrey hv (j.grad i) (fun k => j.hess k i) (fun k => j.second k i)
  choose b hb he hh using h
  have hw (i) : distributionDerivative {i} (regularDistribution V v) =
      regularDistribution V (b i) := by
    have hreg : regularDistribution V v = regularDistribution V f := (P102.U4.regular_injectivity 4 ℝ V _ _
      (hv'.locallyIntegrableOn V.isOpen.measurableSet) (domainLoc j.base)).mpr hvf
    rw [hreg,j.first]
    exact ((P102.U4.regular_injectivity 4 ℝ V _ _
      ((hb i).locallyIntegrableOn V.isOpen.measurableSet) (domainLoc (j.grad i))).mpr (he i)).symm
  obtain ⟨hc,hb'⟩ := classical_first hv' hb hw
  refine ⟨v,⟨hc,?_⟩,hvf,fun i => EventuallyEq.trans
    ((ae_restrict_mem V.isOpen.measurableSet).mono fun y hy => hb' i hy) (he i)⟩
  intro i y hy
  obtain ⟨t,ht,hs⟩ := Metric.isOpen_iff.mp V.isOpen y hy
  obtain ⟨A,B,hA,hB,hm,hd⟩ := hh i
  refine ⟨t,ht,hs,A,B,hA,hB,fun z hz => ?_,fun z hz w hw => ?_⟩
  · rw [hb' i (hs hz)]
    exact hm z (hs hz)
  · rw [hb' i (hs hz),hb' i (hs hw)]
    exact hd z (hs hz) w (hs hw)

def principal (L : System Ω n) : EllipticHolder.Principal 4 :=
  fun y => Matrix.of fun i j => (L.a i j).val y

def source (L : System Ω n) (N : Nonlinearity Ω n) (k : Fin n)
    (z : EllipticHolder.Jet 4 n) : ℝ :=
  (∑ l, ((∑ i, (L.b k l i).val z.1 * z.2.2 l i) + (L.c k l).val z.1 * z.2.1 l)) -
    ∑ l, ((∑ i, (∑ j, (N.drift k l i j).val z.1 * z.2.1 j) * z.2.2 l i) +
      (∑ j, ((N.quad k l j).val z.1 + ∑ s, (N.cubic k l j s).val z.1 * z.2.1 s) *
        z.2.1 j) * z.2.1 l)

lemma source_smooth (L : System Ω n) (N : Nonlinearity Ω n) (k : Fin n)
    (z : EllipticHolder.Jet 4 n) (hz : z.1 ∈ Ω) : ContDiffAt ℝ ∞ (source L N k) z := by
  have h (g : SmoothCoefficient ℝ Ω) : ContDiffAt ℝ ∞
      (fun t : EllipticHolder.Jet 4 n => g.val t.1) z :=
    (g.property.contDiffAt (Ω.isOpen.mem_nhds hz)).comp z contDiffAt_fst
  unfold source
  apply ContDiffAt.sub
  · apply ContDiffAt.sum
    intro l _
    apply ContDiffAt.add
    · apply ContDiffAt.sum
      intro i _
      exact (h _).mul (by fun_prop)
    · exact (h _).mul (by fun_prop)
  · apply ContDiffAt.sum
    intro l _
    apply ContDiffAt.add
    · apply ContDiffAt.sum
      intro i _
      apply ContDiffAt.mul _ (by fun_prop)
      apply ContDiffAt.sum
      intro j _
      exact (h _).mul (by fun_prop)
    · apply ContDiffAt.mul _ (by fun_prop)
      apply ContDiffAt.sum
      intro j _
      apply ContDiffAt.mul _ (by fun_prop)
      apply (h _).add
      apply ContDiffAt.sum
      intro s _
      exact (h _).mul (by fun_prop)


variable {H : Axis → Axis → Data 4 n} {v : Data 4 n}

/-- Move the nonlinear right hand side to the linear lower terms and test the
remaining positive principal operator, integrating by parts once. -/
lemma Equation.weak (E : Equation L N m u d) (hV : V ≤ Ω) (j : Jets finalP V u d H)
    (hv : ∀ k, v k =ᵐ[domainMeasure V] u k)
    (hd : ∀ k i, firstPartial (v k) i =ᵐ[domainMeasure V] d i k)
    (k : Fin n) : EllipticHolder.WeakEquation V (principal L) (v k)
      (source L N k ∘ EllipticHolder.jet v) := by
  let K := L.onDomain hV
  let f : Scalar := fun y =>
    (∑ l, ((∑ i, (L.b k l i).val y * d i l y) + (L.c k l).val y * u l y)) -
      N.apply u d k y
  let A := ∑ i, ∑ t, distributionMultiply (K.a i t)
    (distributionDerivative {i} (regularDistribution V (d t k)))
  have hr : Rep V f A := by
    have he := restrict_system hV E.loc E.rhs E.eqn k
    have hlow := Rep.sum (fun l =>
      (Rep.sum (fun i => Rep.mul ((j l).grad i) ((j l).first i).symm (K.b k l i))).add
        (Rep.mul (j l).base rfl (K.c k l)))
    have ht := hlow.sub (show Rep V (N.apply u d k) _ from
      ⟨(E.rhs k).mono_set hV,he.symm⟩)
    refine ⟨ht.1,ht.2.trans ?_⟩
    change _ - K.apply _ k = A
    unfold System.apply
    rw [add_comm (-(∑ _, _)), ← sub_eq_add_neg,sub_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    exact congrArg (distributionMultiply (K.a i t))
      ((P102.U4.derivative_add 4 ℝ V {i} {t} _).trans
        (congrArg (distributionDerivative {i}) ((j k).first t)))
  intro φ hφ hk hs
  let ψ : Test ℝ V := ⟨φ,hφ,hk,hs⟩
  have pair {a b : Scalar} (e : a =ᵐ[domainMeasure V] b)
      (t : Test ℝ V) : (∫ y, a y * t y) = ∫ y, b y * t y := by
    apply integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict e] with y hy
    by_cases h : y ∈ V
    · rw [hy h]
    · have ht : t y = 0 := by
        by_contra hn
        exact h (t.tsupport_subset (subset_tsupport t hn))
      simp [ht]
  have eq : source L N k ∘ EllipticHolder.jet v =ᵐ[domainMeasure V] f := by
    filter_upwards [ae_all_iff.mpr hv,ae_all_iff.mpr (fun l => ae_all_iff.mpr (hd l))]
      with y hy hz
    simp only [Function.comp_apply,source,EllipticHolder.jet,f,Nonlinearity.apply,
      Nonlinearity.B,Nonlinearity.C,hy,hz]
  refine (pair eq ψ).trans ((P201.Weyl.regular_apply V _ hr.1 ψ).symm.trans ?_)
  change regularDistribution V f ψ = _
  rw [hr.2]
  unfold A
  simp only [sum_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  let θ := P102.U4.testMultiplier (K.a i t) ψ
  change distributionDerivative {i} (regularDistribution V (d t k)) θ = _
  rw [Frame.derivativeTest,P201.Weyl.regular_apply V _ (domainLoc ((j k).grad t))]
  refine congrArg Neg.neg ((pair (hd k t) (P102.U4.testPartialWord V [i] θ)).symm.trans ?_)
  have ht : ⇑θ = fun y => principal L y i t * φ y := by
    ext y
    unfold θ
    rw [P102.U4.testMultiplier_apply]
    rfl
  simp [P102.U4.testPartialWord_coe,P102.U4.partialWord,ht,firstPartial,coordinate]

lemma Equation.smooth (E : Equation L N m u d) (h : Around Ω x finalP u d) :
    ∃ V : Domain 4, x ∈ V ∧ V ≤ Ω ∧ ∃ v : Data 4 n,
      (∀ k, ContDiffOn ℝ ∞ (v k) V) ∧ ∀ k, v k =ᵐ[domainMeasure V] u k := by
  obtain ⟨V,hx,hV,hb,H,hj⟩ := h
  choose v hc hv hd using fun k => representatives hb (hj k)
  refine ⟨V,hx,sub hV,v,?_,hv⟩
  apply Support.EllipticHolder.bootstrap (by decide) (1/6) (by norm_num) (by norm_num)
    V (principal L) v (source L N) _ (fun i t => (L.a i t).property.mono (sub hV))
    (fun k y hy => source_smooth L N k _ (sub hV hy)) hc (E.weak (sub hV) hj hv hd)
  obtain ⟨c,hc0,hell⟩ := ellipticity hV E.metric E.symbol
  intro y hy
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp V.isOpen y hy
  refine ⟨r,hr,hs,c,hc0,?_,?_⟩
  · intro z hz i t
    have hz' := sub hV (hs hz)
    change (L.a i t).val z = (L.a t i).val z
    rw [E.symbol i t z hz',E.symbol t i z hz']
    simpa using congrArg (fun M => M t i) (E.metric.1 z hz').inv.isHermitian.eq
  · intro z hz ξ
    rw [show ‖ξ‖^2 = ∑ i, ξ i ^ 2 by simp [EuclideanSpace.norm_sq_eq]]
    exact hell z (hs hz) (fun i => ξ i)


/-- Continuity gives pointwise agreement on every overlap. A countable subcover
then suffices to obtain almost everywhere agreement with the initial data. -/
lemma Equation.global (E : Equation L N m u d) (h : LocalW2 Ω SmallDirichlet.high u) :
    ∃ v : X → Fin n → ℝ, ContDiffOn ℝ ∞ v Ω ∧
      ∀ᵐ y ∂domainMeasure Ω, ∀ k, v y k = u k y := by
  classical
  have loc (x : Ω) : ∃ V : Domain 4, x.val ∈ V ∧ V ≤ Ω ∧ ∃ v : Data 4 n,
      (∀ k, ContDiffOn ℝ ∞ (v k) V) ∧ ∀ k, v k =ᵐ[domainMeasure V] u k := by
    obtain ⟨U,hx,hU,w,hw⟩ := h x x.property
    exact E.smooth (E.iterate (E.localize hx (sub hU) hw))
  choose D hx hs w hc hw using loc
  let v : X → Fin n → ℝ := fun y k => if hy : y ∈ Ω then w ⟨y,hy⟩ k y else 0
  have agree (z : Ω) (k : Fin n) : EqOn (fun y => v y k) (w z k) (D z) := by
    intro y hy
    have hy' : y ∈ Ω := hs z hy
    let t : Ω := ⟨y,hy'⟩
    have eq : EqOn (w t k) (w z k) ((D t : Set X) ∩ (D z : Set X)) :=
      Measure.eqOn_open_of_ae_eq
        (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (hw t k))
          (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hw z k).symm))
        ((D t).isOpen.inter (D z).isOpen)
        ((hc t k).continuousOn.mono inter_subset_left)
        ((hc z k).continuousOn.mono inter_subset_right)
    simpa only [v,dite_eq_left hy'] using eq (show y ∈ _ from ⟨hx t,hy⟩)
  refine ⟨v,contDiffOn_pi.mpr ?_,?_⟩
  · intro k y hy
    let z : Ω := ⟨y,hy⟩
    have hn : (D z : Set X) ∈ 𝓝 y := (D z).isOpen.mem_nhds (hx z)
    exact ((hc z k).contDiffAt hn |>.congr_of_eventuallyEq
      (Filter.Eventually.mono hn fun _ h => agree z k h)).contDiffWithinAt
  · obtain ⟨S,hS,he⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun z => (D z : Set X)) (fun z => (D z).isOpen)
    have hsub : (Ω : Set X) ⊆ ⋃ z ∈ S, (D z : Set X) := by
      rw [he]
      exact fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩
    apply ae_restrict_of_ae_restrict_of_subset hsub
    apply (ae_restrict_biUnion_iff _ hS _).mpr
    intro z _
    filter_upwards [ae_restrict_mem (D z).isOpen.measurableSet,ae_all_iff.mpr (hw z)]
      with y hy heq
    exact fun k => (agree z k hy).trans (heq k)

end InteriorSmooth
open private domainLoc from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp

/-- A weak Yang–Mills form in distributional Coulomb gauge has a smooth
Lie-algebra-valued representative throughout the four-dimensional domain. -/
theorem weakCoulombSmooth {Ω : Domain 4} {r : ℕ} (G : StructureGroup r) (m : MetricField)
    (a : I → Coeff Ω 2 r 1) (hm : MetricOn Ω m) (hc : WeakCoulomb G m a)
    (hy : WeakYangMills G m a) :
    ∃ b : X → I → Mat r, ContDiffOn ℝ ∞ b (Ω : Set X) ∧
      (∀ x ∈ Ω, ∀ i, b x i ∈ G.lie) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ i, b x i = value (a i) x := by
  obtain ⟨n,e,⟨L,N,hs,hf,he⟩,_,hw⟩ := WeakGaugeGain.gain G m a hm hc hy
  have E : InteriorSmooth.Equation L N m (components e a) (gradients e a) :=
    ⟨hm,hs,fun k => (component_four e a k).locallyIntegrableOn (by norm_num),
      fun i k => domainLoc (gradients_mem e a i k),
      fun k => (hf k).locallyIntegrableOn (show 1 ≤ SmallDirichlet.low from Fact.out),
      fun i k => Entry.coordinate_weak e a k i,he⟩
  obtain ⟨v,hv,ha⟩ := E.global hw
  let b : X → I → Mat r := fun x => e.symm (v x)
  have hb : ContDiffOn ℝ ∞ b Ω :=
    e.symm.toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn hv
  have eq : ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ i, b x i = value (a i) x := by
    filter_upwards [ha] with x hx
    have h : v x = e (fun i => value (a i) x) := funext hx
    simp [b,h]
  refine ⟨b,hb,?_,eq⟩
  intro x hx i
  have hi : ContinuousOn (fun y => b y i) Ω := (contDiffOn_pi.mp hb i).continuousOn
  have ho := hi.isOpen_inter_preimage Ω.isOpen G.lie.closed_of_finiteDimensional.isOpen_compl
  by_contra hn
  have hz : volume ((Ω : Set X) ∩ (fun y => b y i) ⁻¹' (G.lie : Set (Mat r))ᶜ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_imp_of_ae_restrict eq,ae_imp_of_ae_restrict hc.1] with y h1 h2
    intro h
    exact h.2 (show b y i ∈ G.lie by rw [h1 h.1 i]; exact h2 h.1 i)
  exact (ho.eq_empty_of_measure_zero hz).le (show x ∈ _ from ⟨hx,hn⟩)

end IndexGeometry.GEO12
