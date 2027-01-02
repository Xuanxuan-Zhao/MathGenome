import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.StrongGradient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthFirst
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A01

noncomputable section
open scoped Manifold Topology ContDiff NNReal
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.LengthFirst
open IndexGeometry.GEO12.OrdinaryDensity
namespace IndexGeometry.GEO12.Terminal
local instance (M : Manifold) : MeasurableSpace M := borel M

theorem growth_of_ordinary (bounds : Specs.IndexGeometry.GEO12.LengthGrowth.quadraticBounds) :
    Specs.IndexGeometry.GEO12.Terminal.growth := by
  intro M g T C h hT hg hC
  obtain ⟨c,B,hc,hB,H⟩ := bounds M g T C h hT hg hC
  refine ⟨c,B,hc,hB,?_⟩
  rintro p l ⟨b,hb,_,ht,hl⟩ t ht' x hx
  have hq : Tendsto (fun i => (distance (g t) p x).toReal ^ 2 / (b i - t)) atTop
      (𝓝 ((distance (g t) p x).toReal ^ 2 / (T-t))) :=
    tendsto_const_nhds.div (ht.sub_const t) (sub_pos.mpr ht'.2).ne'
  have he := hl.tendsto_at (a := (t,x)) ⟨ht',hx⟩
  have hu := ht.eventually (lt_mem_nhds ht'.2)
  constructor
  · apply le_of_tendsto_of_tendsto (hq.const_mul c |>.sub_const B) he
    filter_upwards [hu] with i hi
    exact (H (b i) p t x ⟨ht'.1.le,hi,(hb i).2,hx⟩).1
  · apply le_of_tendsto_of_tendsto he ((hq.const_add 1).const_mul B)
    filter_upwards [hu] with i hi
    exact (H (b i) p t x ⟨ht'.1.le,hi,(hb i).2,hx⟩).2

theorem regularity_of_ordinary (lip : Specs.IndexGeometry.GEO12.LengthFirst.localUniform) :
    Specs.IndexGeometry.GEO12.Terminal.regularity := by
  rintro M g T C h hT hg hC p l ⟨b,hb,_,ht,hl⟩ a z hz
  obtain ⟨c,hc,hc'⟩ := exists_between hz.1.2
  obtain ⟨U,hU,K,hK⟩ := lip M g T C h hT hg hC p a c
    ⟨hz.1.1.trans hc,hc'⟩ z ⟨⟨hz.1.1,hc⟩,hz.2⟩
  refine ⟨K,U ∩ region p a T,inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,?_⟩
  have hp (w : ℝ × Model M) (hw : w ∈ region p a T) :
      Tendsto (fun i => pull g (b i) p a w) atTop (𝓝 (chartPull a l w)) :=
    hl.tendsto_at (a := (w.1,(extChartAt M.model a).symm w.2)) ⟨hw.1,hw.2.2⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  apply le_of_tendsto ((hp x hx.2).dist (hp y hy.2))
  filter_upwards [ht.eventually (lt_mem_nhds hc')] with i hi
  exact (hK (b i) ⟨le_of_lt hi,(hb i).2⟩).dist_le_mul x hx.1 y hy.1

/-- A diagonal argument permitting a different finite exceptional prefix
in each neighborhood. No continuity outside the strip is needed. -/
theorem extract {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (s : Set X) (F : ℕ → X → ℝ)
    (bounded : ∀ x ∈ s, ∃ a b, ∀ᶠ k in atTop, F k x ∈ Icc a b)
    (osc : ∀ x ∈ s, ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 x,
      ∀ᶠ k in atTop, ∀ y ∈ U, dist (F k y) (F k x) < ε) :
    ∃ (u : ℕ → ℕ) (f : X → ℝ), StrictMono u ∧
      TendstoLocallyUniformlyOn (fun k => F (u k)) f atTop s := by
  classical
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense s
  let := hD.toEncodable
  choose a b hab using fun x : D => bounded x.val x.val.property
  let G (k : ℕ) (x : D) := if F k x.val ∈ Icc (a x) (b x) then F k x.val else a x
  have hc : IsCompact (univ.pi (fun x : D => Icc (a x) (b x))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hm (k : ℕ) : G k ∈ univ.pi (fun x : D => Icc (a x) (b x)) := by
    intro x _
    dsimp [G]
    split
    · assumption
    · obtain ⟨i,hi⟩ := (hab x).exists
      exact ⟨le_rfl,hi.1.trans hi.2⟩
  obtain ⟨v,_,u,hu,hv⟩ := hc.tendsto_subseq hm
  have ht (x : D) : Tendsto (fun k => F (u k) x.val) atTop (𝓝 (v x)) := by
    apply (tendsto_pi_nhds.mp hv x).congr'
    filter_upwards [hu.tendsto_atTop.eventually (hab x)] with k hk
    exact ite_eq_left hk
  have hpoint (x : X) : ∃ r, x ∈ s → Tendsto (fun k => F (u k) x) atTop (𝓝 r) := by
    by_cases hx : x ∈ s
    · suffices CauchySeq (fun k => F (u k) x) by
        obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete this
        exact ⟨r,fun _ => hr⟩
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      have he : 0 < ε / 3 := by positivity
      obtain ⟨U,hU,hk⟩ := osc x hx _ he
      obtain ⟨W,hw,ho,hxw⟩ := mem_nhds_iff.mp hU
      obtain ⟨y,hy,hyw⟩ := hd.exists_mem_open (ho.preimage continuous_subtype_val)
        ⟨⟨x,hx⟩,hxw⟩
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (ht ⟨y,hy⟩).cauchySeq _ he
      obtain ⟨L,hL⟩ := eventually_atTop.1 (hu.tendsto_atTop.eventually hk)
      refine ⟨max N L,?_⟩
      intro i hi j hj
      have h1 := hL i (le_of_max_le_right hi) y (hw hyw)
      have h2 := hL j (le_of_max_le_right hj) y (hw hyw)
      have h3 : dist (F (u i) y) (F (u j) y) < ε / 3 :=
        hN i (le_of_max_le_left hi) j (le_of_max_le_left hj)
      rw [dist_comm] at h1
      exact (dist_triangle4 _ (F (u i) y) (F (u j) y) _).trans_lt (by linarith)
    · exact ⟨0,fun h => (hx h).elim⟩
  choose f hf using hpoint
  refine ⟨u,f,hu,?_⟩
  intro V hV x hx
  obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hV
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨U,hU,hk⟩ := osc x hx _ hp
  have hh := hu.tendsto_atTop.eventually hk
  refine ⟨U ∩ s,inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,?_⟩
  filter_upwards [hh,Metric.tendsto_nhds.mp (hf x hx) _ hp] with k h1 h2
  intro y hy
  have h3 : dist (f y) (f x) ≤ ε / 3 :=
    le_of_tendsto ((hf y hy.2).dist (hf x hx)) (hh.mono fun i hi => (hi y hy.1).le)
  have h4 := h1 y hy.1
  rw [dist_comm] at h2 h4
  apply he
  exact (dist_triangle4 _ (f x) (F (u k) x) _).trans_lt (by linarith)

set_option maxHeartbeats 500000 in
theorem compactness_of_ordinary (bounds : Specs.IndexGeometry.GEO12.LengthGrowth.quadraticBounds)
    (lip : Specs.IndexGeometry.GEO12.LengthFirst.localUniform) :
    Specs.IndexGeometry.GEO12.Terminal.compactness := by
  intro M g T C h hT hg hC p b hb _ ht
  let F := fun k (z : ℝ × M) => ordinary g (b k) p z.1 z.2
  suffices ∃ (u : ℕ → ℕ) (f : ℝ × M → ℝ), StrictMono u ∧
      TendstoLocallyUniformlyOn (fun k => F (u k)) f atTop (Ioo 0 T ×ˢ connectedComponent p) by
    obtain ⟨u,f,hu,hf⟩ := this
    exact ⟨u,Function.curry f,hu,hf⟩
  apply extract
  · obtain ⟨c,B,hc,hB,H⟩ := bounds M g T C h hT hg hC
    rintro ⟨t,x⟩ ⟨ht',hx⟩
    change t ∈ Ioo 0 T at ht'
    let q := (distance (g t) p x).toReal ^ 2
    have hq : Tendsto (fun i => q / (b i - t)) atTop (𝓝 (q / (T-t))) :=
      tendsto_const_nhds.div (ht.sub_const t) (sub_pos.mpr ht'.2).ne'
    refine ⟨c * (q / (T-t)) - B - 1,B * (1 + q / (T-t)) + 1,?_⟩
    filter_upwards [ht.eventually (lt_mem_nhds ht'.2),
      ((hq.const_mul c).sub_const B).eventually (lt_mem_nhds (sub_lt_self _ zero_lt_one)),
      ((hq.const_add 1).const_mul B).eventually (gt_mem_nhds (lt_add_one _))] with i hi hlo hhi
    have hi' := H (b i) p t x ⟨ht'.1.le,hi,(hb i).2,hx⟩
    exact ⟨hlo.le.trans hi'.1,hi'.2.trans hhi.le⟩
  · rintro ⟨t,x⟩ ⟨ht',hx⟩ ε hε
    change t ∈ Ioo 0 T at ht'
    obtain ⟨c,hc,hc'⟩ := exists_between ht'.2
    let e := extChartAt M.model x
    let P := fun y : ℝ × M => (y.1,e y.2)
    have he := mem_extChartAt_source (I := M.model) x
    have hz : (t,e x) ∈ region p x c :=
      ⟨⟨ht'.1,hc⟩,e.map_source he,show e.symm (e x) ∈ connectedComponent p by rwa [e.left_inv he]⟩
    obtain ⟨U,hU,K,hK⟩ := lip M g T C h hT hg hC p x c
      ⟨ht'.1.trans hc,hc'⟩ (t,e x) hz
    have hp : ContinuousAt P (t,x) :=
      continuousAt_fst.prodMk_nhds ((continuousAt_extChartAt (I := M.model) x).comp (f := Prod.snd) (x := (t,x)) continuousAt_snd)
    have hd : ContinuousAt (fun y => (K : ℝ) * dist (P y) (P (t,x))) (t,x) :=
      continuousAt_const.mul (hp.dist continuousAt_const)
    refine ⟨{y | P y ∈ U ∧ y.2 ∈ e.source ∧ (K : ℝ) * dist (P y) (P (t,x)) < ε},?_,?_⟩
    · exact inter_mem (hp.preimage_mem_nhds hU) (inter_mem
        (continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds he))
        (hd (Iio_mem_nhds (by simpa using hε))))
    filter_upwards [ht.eventually (lt_mem_nhds hc')] with i hi
    intro y hy
    have hle := (hK (b i) ⟨hi.le,(hb i).2⟩).dist_le_mul (P y) hy.1 (t,e x) (mem_of_mem_nhds hU)
    have heq (w : ℝ × M) (hw : w.2 ∈ e.source) : pull g (b i) p x (P w) = F i w := by
      change ordinary g (b i) p w.1 (e.symm (e w.2)) = _
      rw [e.left_inv hw]
    rw [heq y hy.2.1,show pull g (b i) p x (t,e x) = F i (t,x) from heq (t,x) he] at hle
    exact hle.trans_lt hy.2.2

lemma fatou_mass {X : Type} [MeasurableSpace X] (μ : Measure X)
    (F : ℕ → X → ℝ) (f : X → ℝ) (hi : ∀ i, Integrable (F i) μ)
    (hn : ∀ i x, 0 ≤ F i x) (hb : ∀ i, (∫ x, F i x ∂μ) ≤ 1)
    (ht : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 1 := by
  have hpos (x : X) := ge_of_tendsto (ht x) (Eventually.of_forall fun i => hn i x)
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (hi i).aestronglyMeasurable) (Eventually.of_forall ht)
  have hl : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ 1 := by
    calc
      _ = ∫⁻ x, liminf (fun i => ENNReal.ofReal (F i x)) atTop ∂μ :=
        lintegral_congr fun x => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht x)).liminf_eq.symm
      _ ≤ liminf (fun i => ∫⁻ x, ENNReal.ofReal (F i x) ∂μ) atTop :=
        lintegral_liminf_le' (f := fun i x => ENNReal.ofReal (F i x))
          (fun i => (hi i).aemeasurable.ennreal_ofReal)
      _ ≤ 1 := by
        refine liminf_le_of_frequently_le ?_
        apply Eventually.frequently
        filter_upwards with i
        rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hn i))]
        simpa using ENNReal.ofReal_le_ofReal (hb i)
  constructor
  · refine ⟨hm,?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_of_nonneg (hpos _)]
    exact hl.trans_lt ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hpos) hm]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hl

theorem mass_of_ordinary (bound : Specs.IndexGeometry.GEO12.OrdinaryDensity.bound)
    (finite : ∀ {M : Manifold}, Closed M → ∀ {k : RiemannianMetric M} (V : Volume k),
      IsFiniteMeasure V.measure.μ)
    (cont : ∀ {M : Manifold} {g : ℝ → RiemannianMetric M} {T C b t : ℝ},
      Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
      b ∈ Ioo 0 T → t ∈ Ioo 0 b → ∀ p, ContinuousOn (ordinary g b p t) (connectedComponent p)) :
    Specs.IndexGeometry.GEO12.Terminal.massBound := by
  rintro M g T C h hT hg hC p l ⟨b,hb,_,ht,hl⟩ V t ht'
  let : CompactSpace M := h.1
  let : BorelSpace M := ⟨rfl⟩
  let : IsFiniteMeasure (V t).measure.μ := finite h (V t)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds ht'.2))
  let u := fun i : ℕ => b (i + N)
  have hu (i) : t < u i := hN _ (Nat.le_add_left _ _)
  have hs : MeasurableSet (connectedComponent p) := isClosed_connectedComponent.measurableSet
  apply fatou_mass _ (fun i => zeroDensity (u i) p (ordinary g (u i) p) t)
  · intro i
    apply IntegrableOn.integrable_indicator _ hs
    apply ContinuousOn.integrableOn_compact isClosed_connectedComponent.isCompact
    exact continuousOn_const.mul (cont h hT hg hC (hb (i+N)) ⟨ht'.1,hu i⟩ p).neg.rexp
  · intro i x
    apply indicator_nonneg
    intro y _
    unfold density
    have := sub_pos.mpr (hu i)
    positivity
  · intro i
    rw [zeroDensity,integral_indicator hs]
    exact bound M g T C h hT hg hC (u i) p (hb (i+N)) V t ⟨ht'.1.le,hu i⟩
  · intro x
    by_cases hx : x ∈ connectedComponent p
    · simp only [zeroDensity,indicator_of_mem hx,density]
      have hlim := (hl.tendsto_at (a := (t,x)) ⟨ht',hx⟩).comp (tendsto_add_atTop_nat N)
      have hu' : Tendsto u atTop (𝓝 T) := ht.comp (tendsto_add_atTop_nat N)
      have hτ := sub_pos.mpr ht'.2
      exact (((hu'.sub_const t).const_mul (4 * Real.pi)).rpow_const
        (Or.inl (by positivity))).mul hlim.neg.rexp
    · simp only [zeroDensity,indicator_of_notMem hx]
      exact tendsto_const_nhds

section Stability
open SupportDistribution
variable {n : ℕ}

lemma quadratic_zero {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosDef)
    (v : ℕ → V n)
    (ht : Tendsto (fun i => v i ⬝ᵥ A.mulVec (v i)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  by_cases hv : ∀ i, v i = 0
  · simpa only [funext hv] using (tendsto_const_nhds (x := (0 : V n)) (f := atTop (α := ℕ)))
  push Not at hv
  obtain ⟨i,hi⟩ := hv
  let Q (x : V n) := x ⬝ᵥ A.mulVec x
  have hc : Continuous Q := by
    unfold Q dotProduct Matrix.mulVec
    unfold dotProduct
    fun_prop
  have unit (x : V n) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : V n) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  obtain ⟨x,hx,hmin⟩ := (isCompact_sphere (0 : V n) 1).exists_isMinOn
    ⟨_,unit _ hi⟩ hc.continuousOn
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hp : 0 < Q x := by simpa only [star_trivial] using h.dotProduct_mulVec_pos hx0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε * ε * Q x by positivity))] with j hj
  rw [dist_zero_right]
  by_contra! he
  have ha := hmin (unit (v j) (norm_pos_iff.mp (hε.trans_le he)))
  change Q x ≤ Q (‖v j‖⁻¹ • v j) at ha
  have eq (c : ℝ) (w : V n) : Q (c • w) = c * (c * Q w) := by
    simp [Q,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  rw [eq, ← div_eq_inv_mul, ← div_eq_inv_mul] at ha
  have hn := hε.trans_le he
  have hb := (le_div_iff₀ hn).mp ((le_div_iff₀ hn).mp ha)
  exact (not_le.mpr hj) (calc
    ε * ε * Q x ≤ ‖v j‖ * ‖v j‖ * Q x := by gcongr
    _ = Q x * ‖v j‖ * ‖v j‖ := by ring
    _ ≤ Q (v j) := hb)

lemma energy_subseq {X : Type} [MeasurableSpace X] {μ : Measure X} (E : ℕ → X → ℝ)
    (hi : ∀ i, Integrable (E i) μ) (hn : ∀ i, 0 ≤ᵐ[μ] E i)
    (ht : Tendsto (fun i => ∫ z, E i z ∂μ) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ z ∂μ, Tendsto (fun i => E (u i) z) atTop (𝓝 0) := by
  have hl : TendstoInMeasure μ E atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_zero] at h
    apply h.congr'
    filter_upwards with i
    rw [sub_zero,eLpNorm_one_eq_lintegral_enorm (hi i).aestronglyMeasurable]
    change ENNReal.ofReal (∫ z, E i z ∂μ) = _
    rw [ofReal_integral_eq_lintegral_ofReal (hi i) (hn i)]
    exact lintegral_congr_ae ((hn i).mono fun z hz => (Real.enorm_of_nonneg hz).symm)
  exact hl.exists_seq_tendsto_ae

lemma spatial_subseq {K : Set (Z n)} (hK : MeasurableSet K) (G : MetricField 1 n)
    (hg : ∀ z ∈ K, (G z).PosDef) (F : ℕ → Z n → ℝ) (f : Z n → ℝ)
    (hF : ∀ i, ∀ᵐ z ∂volume.restrict K, DifferentiableAt ℝ (slice (F i) z.1) z.2)
    (hf : ∀ᵐ z ∂volume.restrict K, DifferentiableAt ℝ (slice f z.1) z.2)
    (hi : ∀ i, IntegrableOn (fun z => SupportDistribution.pairing G (F i - f) (F i - f) z *
      SupportDistribution.density G z) K)
    (ht : Tendsto (fun i => ∫ z in K, SupportDistribution.pairing G (F i - f) (F i - f) z *
      SupportDistribution.density G z) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ z ∂volume.restrict K,
      Tendsto (fun i => dx (slice (F (u i)) z.1) z.2) atTop (𝓝 (dx (slice f z.1) z.2)) := by
  let E (i : ℕ) (z : Z n) := SupportDistribution.pairing G (F i - f) (F i - f) z *
    SupportDistribution.density G z
  let w (i : ℕ) (z : Z n) := dx (slice (F i - f) z.1) z.2
  have eq (i : ℕ) (z : Z n) :
      E i z = (w i z ⬝ᵥ (G z)⁻¹.mulVec (w i z)) * SupportDistribution.density G z := by
    simp only [E,SupportDistribution.pairing,Matrix.mulVec,dotProduct,Finset.mul_sum,
      ← mul_assoc,mul_comm (w i z _) ((G z)⁻¹ _ _),w]
  have hn (i) : 0 ≤ᵐ[volume.restrict K] E i := by
    filter_upwards [ae_restrict_mem hK] with z hz
    change 0 ≤ E i z
    rw [eq]
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    simpa only [star_trivial] using (hg z hz).inv.posSemidef.dotProduct_mulVec_nonneg (w i z)
  obtain ⟨u,hu,he⟩ := energy_subseq E hi hn ht
  refine ⟨u,hu,?_⟩
  filter_upwards [ae_restrict_mem hK,he,hf,ae_all_iff.mpr hF] with z hz hl hdf hdF
  have hd : SupportDistribution.density G z ≠ 0 :=
    (Real.sqrt_pos.mpr (hg z hz).det_pos).ne'
  have hq := hl.div_const (SupportDistribution.density G z)
  simp only [eq,mul_div_cancel_right₀ _ hd,zero_div] at hq
  have hv := quadratic_zero (hg z hz).inv (fun i => w (u i) z) hq
  rw [← tendsto_sub_nhds_zero_iff]
  apply hv.congr'
  filter_upwards with i
  funext j
  change fderiv ℝ (slice (F (u i)) z.1 - slice f z.1) z.2 (e j) = _
  rw [fderiv_sub (hdF _) hdf]
  rfl
end Stability

section Closure
open SupportDistribution
variable {n : ℕ}

/-- Closedness of a directional derivative under a.e. convergence and a common
Lipschitz bound. Apply to the difference from the limiting length, in the
time direction, after extracting a subsequence for the spatial differentials. -/
lemma closed_direction (chain : Specs.IndexGeometry.GEO12.SupportDistribution.chain)
    {U : Set (Z n)} (ho : IsOpen U) (v : Z n) (F : ℕ → Z n → ℝ)
    (d : Z n → ℝ) {L : ℝ≥0} (hL : ∀ i, LipschitzOnWith L (F i) U)
    (ht : CompactLimit U F 0)
    (hd : ∀ᵐ z ∂volume.restrict U, Tendsto (fun i => fderiv ℝ (F i) z v) atTop (𝓝 (d z))) :
    ∀ᵐ z ∂volume.restrict U, d z = 0 := by
  let D (u : Z n → ℝ) (z : Z n) := fderiv ℝ u z v
  have meas (u : Z n → ℝ) : Measurable (D u) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ u)
  have bd (i) (z) (hz : z ∈ U) : ‖D (F i) z‖ ≤ L * ‖v‖ :=
    ((fderiv ℝ (F i) z).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitzOn ℝ (ho.mem_nhds hz) (hL i)) (norm_nonneg _))
  have hi : LocallyIntegrableOn d U volume := by
    rw [locallyIntegrableOn_iff ho.isLocallyClosed]
    intro K hu hk
    have hdk := ae_restrict_of_ae_restrict_of_subset hu hd
    refine (integrableOn_const (C := (L : ℝ) * ‖v‖) hk.measure_lt_top.ne).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun i => (meas (F i)).aestronglyMeasurable) hdk) ?_
    filter_upwards [ae_restrict_mem hk.measurableSet,hdk] with z hz hz'
    exact le_of_tendsto hz'.norm (Eventually.of_forall fun i => bd i z (hu hz))
  rw [ae_restrict_iff' ho.measurableSet]
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
  intro φ hφ hs hu
  have hk : IsCompact (tsupport φ) := hs
  have hp : test U φ := ⟨hs,hu,(hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitz.locallyLipschitzOn⟩
  have hcont : Continuous (D φ) := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
    (hφ.continuous_fderiv (by simp))
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hcont.continuousOn
  let H (i : ℕ) (z : Z n) := φ z * D (F i) z + F i z * D φ z
  have he (i : ℕ) : (∫ z in tsupport φ, H i z) = 0 := by
    have hc := chain U ho (F i) (fun _ _ => ⟨L,U,self_mem_nhdsWithin,hL i⟩) φ hp id contDiff_id
    have eq := hc.2.2 v
    have hz (z) (hn : z ∉ tsupport φ) :
        fderiv ℝ (fun x => id (F i x) * φ x) z v = 0 := by
      have hm : z ∉ tsupport (fun x => id (F i x) * φ x) :=
        fun h => hn (tsupport_mul_subset_right h)
      rw [(notMem_tsupport_iff_eventuallyEq.mp hm).fderiv_eq]
      simp
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hn => hz z (mt (@hu z) hn)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz] at eq
    refine Eq.trans (integral_congr_ae ?_) eq
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hu hc.2.1] with z hz'
    rw [hz'.2.2.fderiv]
    simp [H,D,add_apply,smul_apply]
  have lim : Tendsto (fun i => ∫ z in tsupport φ, H i z) atTop
      (𝓝 (∫ z in tsupport φ, φ z • d z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B * (L * ‖v‖) + 1 * A)
    · filter_upwards with i
      exact (hφ.continuous.measurable.aestronglyMeasurable.mul
        (meas (F i)).aestronglyMeasurable).add
        (((hL i).continuousOn.mono hu |>.aestronglyMeasurable hk.measurableSet).mul
        hcont.measurable.aestronglyMeasurable)
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht _ hk hu) 1 zero_lt_one] with i hi
      filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
      have h1 : ‖F i z‖ ≤ 1 := by simpa using (hi z hz).le
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul (hB z) (bd i z (hu hz)) (norm_nonneg _) ((norm_nonneg _).trans (hB z))
      · rw [norm_mul]
        exact mul_le_mul h1 (hA z hz) (norm_nonneg _) zero_le_one
    · exact integrableOn_const hk.measure_lt_top.ne
    filter_upwards [ae_restrict_mem hk.measurableSet,ae_restrict_of_ae_restrict_of_subset hu hd]
      with z hz hdz
    simpa only [Pi.zero_apply,zero_mul,add_zero,smul_eq_mul] using
      (hdz.const_mul (φ z)).add (((ht _ hk hu).tendsto_at hz).mul_const (D φ z))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) (by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul])]
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (he i).symm))
end Closure

section Equation
open SupportDistribution
variable {n : ℕ} {z : Z n} {f : Z n → ℝ}

lemma time_fderiv (hd : DifferentiableAt ℝ f z) :
    dt f z = fderiv ℝ f z (1,0) := by
  let v : Z n := (1,0)
  let c := fun s : ℝ => (0,z.2) + s • v
  have he : c = fun s => (fun _ => s,z.2) := by
    ext s <;> simp [c,v]
  have hz : c (z.1 0) = z := by
    rw [he]
    ext i
    · exact congrArg z.1 (Subsingleton.elim _ _)
    · rfl
  have hc : HasDerivAt c v (z.1 0) := by
    simpa [c] using (((hasDerivAt_id' (z.1 0)).smul_const v).const_add
      ((0,z.2) : Z n))
  have h : HasFDerivAt f (fderiv ℝ f z) (c (z.1 0)) := hz.symm ▸ hd.hasFDerivAt
  have heq := (h.comp_hasDerivAt _ hc).deriv
  rw [he] at heq
  exact heq

lemma pair_limit {g : MetricField 1 n} {G : ℕ → MetricField 1 n}
    {F H : ℕ → Z n → ℝ} {h : Z n → ℝ}
    (hg : (g z).PosDef) (hG : Tendsto (fun k => G k z) atTop (𝓝 (g z)))
    (hF : Tendsto (fun i => dx (slice (F i) z.1) z.2) atTop (𝓝 (dx (slice f z.1) z.2)))
    (hH : Tendsto (fun i => dx (slice (H i) z.1) z.2) atTop (𝓝 (dx (slice h z.1) z.2))) :
    Tendsto (fun k => SupportDistribution.pairing (G k) (F k) (H k) z) atTop
      (𝓝 (SupportDistribution.pairing g f h z)) := by
  have hi : ContinuousAt (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) (g z) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hg.det_pos.ne'
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hi.tendsto.comp hG) i) j).mul
    (tendsto_pi_nhds.mp hF i)).mul (tendsto_pi_nhds.mp hH j)

def rhs (g : MetricField 1 n) (R τ f : Z n → ℝ) (z : Z n) :=
  (SupportDistribution.pairing g f f z - R z + f z / τ z) / 2

lemma equation_limit (chain : Specs.IndexGeometry.GEO12.SupportDistribution.chain)
    {U : Set (Z n)} (ho : IsOpen U) (g : MetricField 1 n) (G : ℕ → MetricField 1 n)
    (F R τ : ℕ → Z n → ℝ) (r t : Z n → ℝ)
    {L : ℝ≥0} (hL : ∀ i, LipschitzOnWith L (F i) U)
    (ht : CompactLimit U F f)
    (hg : ∀ z ∈ U, (g z).PosDef)
    (hG : ∀ z ∈ U, Tendsto (fun k => G k z) atTop (𝓝 (g z)))
    (hR : ∀ z ∈ U, Tendsto (fun k => R k z) atTop (𝓝 (r z)))
    (hτ : ∀ z ∈ U, Tendsto (fun k => τ k z) atTop (𝓝 (t z)) ∧ 0 < t z)
    (hd : ∀ᵐ z ∂volume.restrict U, DifferentiableAt ℝ f z)
    (he : ∀ i, ∀ᵐ z ∂volume.restrict U, DifferentiableAt ℝ (F i) z ∧
      dt (F i) z = rhs (G i) (R i) (τ i) (F i) z)
    (hx : ∀ᵐ z ∂volume.restrict U, Tendsto (fun i => dx (slice (F i) z.1) z.2)
      atTop (𝓝 (dx (slice f z.1) z.2))) :
    ∀ᵐ z ∂volume.restrict U, -2 * dt f z + SupportDistribution.pairing g f f z -
      r z + f z / t z = 0 := by
  have hp (z) (hz : z ∈ U) : Tendsto (fun i => F i z) atTop (𝓝 (f z)) :=
    (ht _ isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton _)
  have hl : LipschitzOnWith L f U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact le_of_tendsto ((hp x hx).dist (hp y hy))
      (Eventually.of_forall fun i => (hL i).dist_le_mul _ hx _ hy)
  have h0 : CompactLimit U (fun i => F i - f) 0 := by
    intro K hk hu
    have hconst : TendstoUniformlyOn (fun _ : ℕ => f) f atTop K :=
      fun _ h => Eventually.of_forall fun _ _ _ => refl_mem_uniformity h
    have hsub := (ht K hk hu).sub hconst
    rw [sub_self] at hsub
    exact hsub
  have hz : ∀ᵐ z ∂volume.restrict U, rhs g r t f z - dt f z = 0 := by
    apply closed_direction chain ho (1,0) (fun i => F i - f)
      (fun z => rhs g r t f z - dt f z) (fun i => (hL i).sub hl) h0
    filter_upwards [ae_restrict_mem ho.measurableSet,hd,hx,ae_all_iff.mpr he] with z hz hf hdx hEq
    have hpair := pair_limit (hg z hz) (hG z hz) hdx hdx
    have hlim := (((hpair.sub (hR z hz)).add
      ((hp z hz).div (hτ z hz).1 (hτ z hz).2.ne')).div_const 2).sub_const (dt f z)
    apply hlim.congr'
    filter_upwards with i
    change rhs (G i) (R i) (τ i) (F i) z - dt f z = _
    rw [← (hEq i).2,time_fderiv (hEq i).1,time_fderiv hf,fderiv_sub (hEq i).1 hf]
    rfl
  filter_upwards [hz] with z hz'
  unfold rhs at hz'
  linarith
end Equation

section TraceLimit
open SupportDistribution
variable {n : ℕ}

lemma nonneg_limit {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (F : ℕ → X → ℝ) (f : X → ℝ)
    (hi : ∀ i, Integrable (F i) μ ∧ 0 ≤ ∫ x, F i x ∂μ)
    (hb : ∃ B : ℝ, ∀ i, ∀ᵐ z ∂μ, ‖F i z‖ ≤ B)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun i => F i z) atTop (𝓝 (f z))) :
    Integrable f μ ∧ 0 ≤ ∫ x, f x ∂μ := by
  obtain ⟨B,hB⟩ := hb
  have hm := fun i => (hi i).1.aestronglyMeasurable
  constructor
  · apply (integrable_const (μ := μ) B).mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht)
    filter_upwards [ht,ae_all_iff.mpr hB] with z hz hz'
    exact le_of_tendsto hz.norm (Eventually.of_forall hz')
  · apply ge_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ => B) hm
      (integrable_const _) hB ht)
    exact Eventually.of_forall fun i => (hi i).2

def traceTerm (g : MetricField 1 n) (r t f φ : Z n → ℝ) (z : Z n) :=
  ((SupportDistribution.pairing g f f z - r z + (n - f z) / t z) * φ z +
    2 * SupportDistribution.pairing g f φ z) * SupportDistribution.density g z

lemma trace_limit {K : Set (Z n)} (hk : IsCompact K) (g : MetricField 1 n)
    (G : ℕ → MetricField 1 n) (F R τ : ℕ → Z n → ℝ) (f r t φ : Z n → ℝ)
    (hg : ∀ z ∈ K, (g z).PosDef)
    (hG : ∀ z ∈ K, Tendsto (fun k => G k z) atTop (𝓝 (g z)))
    (hR : ∀ z ∈ K, Tendsto (fun k => R k z) atTop (𝓝 (r z)))
    (hτ : ∀ z ∈ K, Tendsto (fun k => τ k z) atTop (𝓝 (t z)) ∧ 0 < t z)
    (hF : ∀ z ∈ K, Tendsto (fun k => F k z) atTop (𝓝 (f z)))
    (hx : ∀ᵐ z ∂volume.restrict K, Tendsto (fun i => dx (slice (F i) z.1) z.2)
      atTop (𝓝 (dx (slice f z.1) z.2)))
    (hi : ∀ i, IntegrableOn (traceTerm (G i) (R i) (τ i) (F i) φ) K ∧
      0 ≤ ∫ z in K, traceTerm (G i) (R i) (τ i) (F i) φ z)
    (hb : ∃ B : ℝ, ∀ i, ∀ᵐ z ∂volume.restrict K,
      ‖traceTerm (G i) (R i) (τ i) (F i) φ z‖ ≤ B) :
    IntegrableOn (traceTerm g r t f φ) K ∧ 0 ≤ ∫ z in K, traceTerm g r t f φ z := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  apply nonneg_limit _ _ hi hb
  filter_upwards [ae_restrict_mem hk.measurableSet,hx] with z hz hdx
  have hpair := pair_limit (hg z hz) (hG z hz) hdx hdx
  have htest := pair_limit (h := φ) (H := fun _ => φ) (hg z hz) (hG z hz) hdx tendsto_const_nhds
  have hd : Tendsto (fun i => SupportDistribution.density (G i) z) atTop
      (𝓝 (SupportDistribution.density g z)) :=
    (continuous_id.matrix_det.sqrt).continuousAt.tendsto.comp (hG z hz)
  exact ((((hpair.sub (hR z hz)).add (((hF z hz).const_sub (n : ℝ)).div
    (hτ z hz).1 (hτ z hz).2.ne')).mul_const (φ z)).add (htest.const_mul 2)).mul hd

lemma gradient_limit {K : Set (Z n)} (hk : MeasurableSet K)
    (g : MetricField 1 n) (G : ℕ → MetricField 1 n) (F B : ℕ → Z n → ℝ) (f b : Z n → ℝ)
    (hg : ∀ z ∈ K, (g z).PosDef)
    (hG : ∀ z ∈ K, Tendsto (fun k => G k z) atTop (𝓝 (g z)))
    (hB : ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, B i z ≤ b z + ε)
    (hx : ∀ᵐ z ∂volume.restrict K, Tendsto (fun i => dx (slice (F i) z.1) z.2)
      atTop (𝓝 (dx (slice f z.1) z.2)))
    (hi : ∀ i, ∀ᵐ z ∂volume.restrict K,
      Real.sqrt (SupportDistribution.pairing (G i) (F i) (F i) z) ≤ B i z) :
    ∀ᵐ z ∂volume.restrict K, Real.sqrt (SupportDistribution.pairing g f f z) ≤ b z := by
  filter_upwards [ae_restrict_mem hk,hx,ae_all_iff.mpr hi] with z hz hdx hbound
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (pair_limit (hg z hz) (hG z hz) hdx hdx).sqrt
  filter_upwards [hB z hz ε hε] with i hi'
  exact (hbound i).trans hi'
end TraceLimit

theorem compactness : Specs.IndexGeometry.GEO12.Terminal.compactness :=
  compactness_of_ordinary LengthGrowth.quadraticBounds LengthFirst.localUniform

theorem growth : Specs.IndexGeometry.GEO12.Terminal.growth :=
  growth_of_ordinary LengthGrowth.quadraticBounds

theorem regularity : Specs.IndexGeometry.GEO12.Terminal.regularity :=
  regularity_of_ordinary LengthFirst.localUniform

theorem exists_singular {M : Manifold} {g : ℝ → RiemannianMetric M} {T C : ℝ}
    (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (p : M) : ∃ l, Singular g T p l := by
  obtain ⟨b,hb,hb',ht⟩ := exists_seq_strictMono_tendsto' hT
  obtain ⟨u,l,hu,hl⟩ := compactness M g T C h hT hg hC p b hb' hb ht
  exact ⟨l,b ∘ u,fun i => hb' (u i),hb.comp hu,ht.comp hu.tendsto_atTop,hl⟩

section Local
open SupportDistribution StrongGradient
variable {n : ℕ} {U K : Set (Z n)} {g : MetricField 1 n}
    {G : ℕ → MetricField 1 n} {F : ℕ → Z n → ℝ} {f : Z n → ℝ}

def LapBounds (U : Set (Z n)) (G : ℕ → MetricField 1 n) (F : ℕ → Z n → ℝ) :=
  ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ k φ, test U φ → tsupport φ ⊆ K →
    (∀ z ∈ U, 0 ≤ φ z) →
    (∫ z in U, -SupportDistribution.pairing (G k) (F k) φ z * SupportDistribution.density (G k) z) ≤
      ∫ z in U, C * φ z * SupportDistribution.density (G k) z

theorem extract_spatial (hg : Regular U g) (hG : ∀ i, Regular U (G i))
    (hm : ∀ i j, CompactLimit U (fun k z => G k z i j) (fun z => g z i j))
    (hl : common U F) (ht : CompactLimit U F f) (hb : LapBounds U G F)
    (hk : IsCompact K) (hu : K ⊆ U) :
    LocallyLipschitzOn U f ∧ ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ᵐ z ∂volume.restrict K, Tendsto (fun i => dx (slice (F (u i)) z.1) z.2) atTop
        (𝓝 (dx (slice f z.1) z.2)) := by
  have hf := (shift hk hu hg.1 hl ht).1
  refine ⟨hf,?_⟩
  have he := strong U G g F f hg hG (fun S hs hsu i j => hm i j S hs hsu) ht hl hb K hk hu
  have hd (v : Z n → ℝ) (hv : LocallyLipschitzOn U v) :
      ∀ᵐ z ∂volume.restrict K, DifferentiableAt ℝ (slice v z.1) z.2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hu (ae_diff hg.1 hv)] with z hz
    exact hz.comp (f := fun w : V n => (z.1,w)) z.2
      ((differentiableAt_const z.1).prodMk differentiableAt_id)
  refine spatial_subseq hk.measurableSet g (fun z hz => hg.2.1 z (hu hz)) F f
    (fun i => hd _ (hl.localLip hg.1 i)) (hd _ hf) ?_ he
  intro i
  have h1 : LocallyLipschitzOn U (fun _ => (1 : ℝ)) := (LipschitzWith.const _).locallyLipschitz.locallyLipschitzOn
  simpa only [one_mul] using! energy_int hk hu hg ((hl.localLip hg.1 i).sub hf) h1

theorem local_first (hg : Regular U g) (hG : ∀ i, Regular U (G i))
    (hm : ∀ i j, CompactLimit U (fun k z => G k z i j) (fun z => g z i j))
    (hl : common U F) (ht : CompactLimit U F f) (hb : LapBounds U G F)
    (R τ B : ℕ → Z n → ℝ) (r t b : Z n → ℝ)
    (hR : ∀ z ∈ U, Tendsto (fun k => R k z) atTop (𝓝 (r z)))
    (hτ : ∀ z ∈ U, Tendsto (fun k => τ k z) atTop (𝓝 (t z)) ∧ 0 < t z)
    (hB : ∀ z ∈ U, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, B i z ≤ b z + ε)
    (he : ∀ i, ∀ᵐ z ∂volume.restrict U, DifferentiableAt ℝ (F i) z ∧
      dt (F i) z = rhs (G i) (R i) (τ i) (F i) z)
    (hi : ∀ i, ∀ᵐ z ∂volume.restrict U,
      Real.sqrt (SupportDistribution.pairing (G i) (F i) (F i) z) ≤ B i z)
    (hk : IsCompact K) (hu : K ⊆ U) :
    ∀ᵐ z ∂volume.restrict K, DifferentiableAt ℝ f z ∧
      Real.sqrt (SupportDistribution.pairing g f f z) ≤ b z ∧
      -2 * dt f z + SupportDistribution.pairing g f f z - r z + f z / t z = 0 := by
  obtain ⟨S,hs,hks,hsu⟩ := exists_compact_between hk hg.1 hu
  obtain ⟨hf,u,hu',hd⟩ := extract_spatial hg hG hm hl ht hb hs hsu
  obtain ⟨L,hL⟩ := hl S hs hsu
  have hsu' : interior S ⊆ U := interior_subset.trans hsu
  have hM (z) (hz : z ∈ S) : Tendsto (fun i => G (u i) z) atTop (𝓝 (g z)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      ((hm i j S hs hsu).tendsto_at hz).comp hu'.tendsto_atTop
  have hd' := ae_restrict_of_ae_restrict_of_subset interior_subset hd
  have hf' := ae_diff hg.1 hf
  have hgrad := gradient_limit hs.measurableSet g (G ∘ u) (F ∘ u) (B ∘ u) f b
    (fun z hz => hg.2.1 z (hsu hz)) hM
    (fun z hz ε hε => hu'.tendsto_atTop.eventually (hB z (hsu hz) ε hε)) hd
    (fun i => ae_restrict_of_ae_restrict_of_subset hsu (hi (u i)))
  have hEq := equation_limit (f := f) chain isOpen_interior g (G ∘ u) (F ∘ u) (R ∘ u)
    (τ ∘ u) r t (fun i => (hL (u i)).mono interior_subset)
    (fun A ha hau V hV => hu'.tendsto_atTop.eventually (ht A ha (hau.trans hsu') V hV))
    (fun z hz => hg.2.1 z (hsu' hz)) (fun z hz => hM z (interior_subset hz))
    (fun z hz => (hR z (hsu' hz)).comp hu'.tendsto_atTop)
    (fun z hz => ⟨(hτ z (hsu' hz)).1.comp hu'.tendsto_atTop,(hτ z (hsu' hz)).2⟩)
    (ae_restrict_of_ae_restrict_of_subset hsu' hf')
    (fun i => ae_restrict_of_ae_restrict_of_subset hsu' (he (u i))) hd'
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hu hf',
    ae_restrict_of_ae_restrict_of_subset (hks.trans interior_subset) hgrad,
    ae_restrict_of_ae_restrict_of_subset hks hEq] with z hz hz' hz''
  exact ⟨hz,hz',hz''⟩
end Local
section Uniform
open SupportDistribution StrongGradient
variable {n : ℕ} {U K : Set (Z n)} {g : MetricField 1 n}
    {G : ℕ → MetricField 1 n} {F : ℕ → Z n → ℝ} {f : Z n → ℝ}

lemma bsum {ι : Type} [Fintype ι] {a : ι → ℕ → Z n → ℝ}
    (h : ∀ i, B K (a i)) : B K (fun k z => ∑ i, a i k z) := by
  choose C hc using fun i => (h i).bd
  refine ⟨fun k => Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (h i).meas k),∑ i, C i,?_⟩
  exact fun k z hz => (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hc i k z hz))

lemma pair_bd (hg : Regular U g) (hG : ∀ i, Regular U (G i))
    (hm : ∀ i j, CompactLimit U (fun k z => G k z i j) (fun z => g z i j))
    (hl : common U F) (hk : IsCompact K) (hu : K ⊆ U)
    {φ : Z n → ℝ} (hp : LocallyLipschitzOn U φ) :
    let P := fun i z => SupportDistribution.pairing (G i) (F i) φ z * SupportDistribution.density (G i) z
    (∀ i, IntegrableOn (P i) K) ∧ ∃ C : ℝ, ∀ i, ∀ᵐ z ∂volume.restrict K, ‖P i z‖ ≤ C := by
  intro P
  let Q := fun k z => ∑ i, ∑ j, W (G k) i j z * D (F k) i z * D φ j z
  have hW := (varying hk hu hg hG (fun i j => hm i j K hk hu)).2
  have hQ : B K Q := bsum (fun i => bsum (fun j =>
    (((hW i j).1.mul (hl.bound hg.1 hk hu i)).mul ((single hp).bound hg.1 hk hu j))))
  have he (i) : P i =ᵐ[volume.restrict K] Q i := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hu (ae_diff hg.1 hp),
      ae_restrict_of_ae_restrict_of_subset hu (ae_diff hg.1 (hl.localLip hg.1 i))] with z hz hz'
    simp only [P,Q,SupportDistribution.pairing,Finset.sum_mul,dx_slice hz,dx_slice hz',StrongGradient.W,D]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  obtain ⟨C,hC⟩ := hQ.bd
  refine ⟨fun i => (hQ.int hk i).congr (he i).symm,C,?_⟩
  intro i
  filter_upwards [he i,ae_restrict_mem hk.measurableSet] with z heq hz
  rw [heq]
  exact hC i z hz

def traceCoeff (g : MetricField 1 n) (r t f : Z n → ℝ) (z : Z n) :=
  SupportDistribution.pairing g f f z - r z + (n - f z) / t z

def CoeffBounds (U : Set (Z n)) (G : ℕ → MetricField 1 n) (R τ F : ℕ → Z n → ℝ) :=
  ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ i, ∀ᵐ z ∂volume.restrict K,
    ‖traceCoeff (G i) (R i) (τ i) (F i) z‖ ≤ C

def ChartTrace (U : Set (Z n)) (g : MetricField 1 n) (r t f : Z n → ℝ) :=
  ∀ φ, test U φ → (∀ z ∈ U, 0 ≤ φ z) →
    IntegrableOn (traceTerm g r t f φ) (tsupport φ) ∧
    0 ≤ ∫ z in tsupport φ, traceTerm g r t f φ z

variable {R τ : ℕ → Z n → ℝ}

theorem lap_of_trace (hg : Regular U g) (hG : ∀ i, Regular U (G i))
    (hm : ∀ i j, CompactLimit U (fun k z => G k z i j) (fun z => g z i j))
    (hl : common U F) (hb : CoeffBounds U G R τ F)
    (hi : ∀ i, ChartTrace U (G i) (R i) (τ i) (F i)) : LapBounds U G F := by
  intro S hs hsu
  obtain ⟨C,hC⟩ := hb S hs hsu
  refine ⟨C/2,?_⟩
  intro i φ hφ hsub hp
  let K := tsupport φ
  have hk : IsCompact K := hφ.1
  have hu : K ⊆ U := hφ.2.1
  rw [local_pair hu (Subset.refl K),localize hu (v := fun z => C / 2 * φ z *
    SupportDistribution.density (G i) z) (by
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,zero_mul])]
  have hi' := hi i φ hφ hp
  let P := fun z => -SupportDistribution.pairing (G i) (F i) φ z * SupportDistribution.density (G i) z
  have hP : IntegrableOn P K := by
    simpa only [P,neg_mul] using! ((pair_bd hg hG hm hl hk hu hφ.2.2).1 i).neg
  have hQ : IntegrableOn (fun z => C / 2 * φ z * SupportDistribution.density (G i) z) K :=
    ContinuousOn.integrableOn_compact hk ((continuousOn_const.mul
      (hφ.2.2.continuousOn.mono hu)).mul (density_cont (hG i) hu))
  have h := integral_mono_ae (hP.add (hi'.1.div_const 2)) hQ (by
    filter_upwards [ae_restrict_mem hk.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hsub (hC i)] with z hz hz'
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hz') (hp z (hu hz)))
      (show 0 ≤ SupportDistribution.density (G i) z from Real.sqrt_nonneg _)
    simp only [Pi.add_apply,P,traceTerm]
    unfold traceCoeff at hle
    linarith)
  simp only [Pi.add_apply] at h
  rw [integral_add hP (hi'.1.div_const 2),integral_div] at h
  exact (le_add_of_nonneg_right (div_nonneg hi'.2 (by norm_num : (0:ℝ) ≤ 2))).trans h

theorem local_trace (hg : Regular U g) (hG : ∀ i, Regular U (G i))
    (hm : ∀ i j, CompactLimit U (fun k z => G k z i j) (fun z => g z i j))
    (hl : common U F) (ht : CompactLimit U F f)
    (hb : CoeffBounds U G R τ F) (hi : ∀ i, ChartTrace U (G i) (R i) (τ i) (F i))
    {r t : Z n → ℝ}
    (hR : ∀ z ∈ U, Tendsto (fun k => R k z) atTop (𝓝 (r z)))
    (hτ : ∀ z ∈ U, Tendsto (fun k => τ k z) atTop (𝓝 (t z)) ∧ 0 < t z) :
    ChartTrace U g r t f := by
  intro φ hφ hp
  let K := tsupport φ
  have hk : IsCompact K := hφ.1
  have hu : K ⊆ U := hφ.2.1
  obtain ⟨_,u,hu',hd⟩ := extract_spatial hg hG hm hl ht (lap_of_trace hg hG hm hl hb hi) hk hu
  apply trace_limit hk g (G ∘ u) (F ∘ u) (R ∘ u) (τ ∘ u) f r t φ
    (fun z hz => hg.2.1 z (hu hz))
    (fun z hz => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      ((hm i j K hk hu).tendsto_at hz).comp hu'.tendsto_atTop)
    (fun z hz => (hR z (hu hz)).comp hu'.tendsto_atTop)
    (fun z hz => ⟨(hτ z (hu hz)).1.comp hu'.tendsto_atTop,(hτ z (hu hz)).2⟩)
    (fun z hz => ((ht K hk hu).tendsto_at hz).comp hu'.tendsto_atTop)
    hd (fun i => hi (u i) φ hφ hp)
  obtain ⟨P,hP⟩ := (pair_bd hg hG hm hl hk hu hφ.2.2).2
  obtain ⟨C,hC⟩ := hb K hk hu
  obtain ⟨D,hD⟩ := ((varying hk hu hg hG (fun i j => hm i j K hk hu)).1.mul
    (fixed hk (hφ.2.2.continuousOn.mono hu))).bd
  refine ⟨C * D + ‖(2:ℝ)‖ * P,?_⟩
  intro i
  filter_upwards [ae_restrict_mem hk.measurableSet,hP (u i),hC (u i)] with z hz hp' hc
  let p := SupportDistribution.pairing (G (u i)) (F (u i)) φ z
  let d := SupportDistribution.density (G (u i)) z
  let c := traceCoeff (G (u i)) (R (u i)) (τ (u i)) (F (u i)) z
  change ‖(c * φ z + 2 * p) * d‖ ≤ _
  rw [show (c * φ z + 2 * p) * d = c * (d * φ z) + 2 * (p*d) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul hc (hD (u i) z hz) (norm_nonneg _) ((norm_nonneg _).trans hc)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hp' (norm_nonneg _)
end Uniform

theorem massBound : Specs.IndexGeometry.GEO12.Terminal.massBound :=
  mass_of_ordinary OrdinaryDensity.bound OrdinaryDensity.finite_volume OrdinaryDensity.ordinary_continuous

section Passage
open SupportDistribution StrongGradient OrdinaryChartCalculus OrdinaryChartSupports
variable {n : ℕ} {U K : Set (Z n)} {g : MetricField 1 n}
    {G : ℕ → MetricField 1 n} {F : ℕ → Z n → ℝ} {f : Z n → ℝ}

lemma common_of_local (ht : CompactLimit U F f)
    (hl : ∀ z ∈ U, ∃ W ∈ 𝓝 z, ∃ L, ∀ i, LipschitzOnWith L (F i) W) :
    common U F := by
  intro K hk hu
  have hbd (z : Z n) : ∃ C, ∀ i j : ℕ, dist (K.indicator (F i) z) (K.indicator (F j) z) ≤ C := by
    by_cases hz : z ∈ K
    · simp only [indicator_of_mem hz]
      exact Metric.isBounded_range_iff.mp
        (Metric.isBounded_range_of_tendsto _ ((ht _ hk hu).tendsto_at hz))
    · exact ⟨0,by simp [indicator_of_notMem hz]⟩
  choose C hc using hbd
  let H : Z n → BoundedContinuousFunction ℕ ℝ := fun z => BoundedContinuousFunction.mkOfBound
    ⟨fun i => K.indicator (F i) z,continuous_of_discreteTopology⟩ (C z) (hc z)
  have he (z) (hz : z ∈ K) (i) : H z i = F i z := indicator_of_mem hz _
  have h : LocallyLipschitzOn K H := by
    intro z hz
    obtain ⟨W,hw,L,hL⟩ := hl z (hu hz)
    refine ⟨L,W ∩ K,inter_mem (mem_nhdsWithin_of_mem_nhds hw) self_mem_nhdsWithin,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro i
    rw [he x hx.2,he y hy.2]
    exact (hL i).dist_le_mul _ hx.1 _ hy.1
  obtain ⟨L,hL⟩ := h.exists_lipschitzOnWith_of_compact hk
  refine ⟨L,fun i => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [← he x hx i,← he y hy i]
  exact BoundedContinuousFunction.dist_le_iff_of_nonempty.mp (hL.dist_le_mul _ hx _ hy) i

lemma coeff_bound (hg : Regular U g) (hG : ∀ i, Regular U (G i))
    (hm : ∀ i j, CompactLimit U (fun k z => G k z i j) (fun z => g z i j))
    (hl : common U F) (ht : CompactLimit U F f)
    {R τ : ℕ → Z n → ℝ} {r t : Z n → ℝ}
    (hR : CompactLimit U R r) (hτ : CompactLimit U τ t)
    (hRc : ∀ i, ContinuousOn (R i) U) (hτc : ∀ i, ContinuousOn (τ i) U)
    (hr : ContinuousOn r U) (htc : ContinuousOn t U)
    (htp : ∀ z ∈ U, t z ≠ 0) (hτp : ∀ i z, z ∈ U → τ i z ≠ 0) :
    CoeffBounds U G R τ F := by
  intro K hk hu
  have hm' (i j : Fin n) : B K (fun k z => (G k z)⁻¹ i j) := by
    have hc {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosDef) :
        ContinuousAt (fun a : Matrix (Fin n) (Fin n) ℝ => a⁻¹) A := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ha.det_pos.ne'
    apply compact_family (u := fun z => (g z)⁻¹ i j) hk (fun k => (inv_cont (hG k) i j).mono hu)
    intro z hz p w hp hw
    have h : Tendsto (fun k => G (p k) (w k)) atTop (𝓝 (g z)) := by
      refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
      have ht' : TendstoUniformlyOn (fun k y => G (p k) y a b) (fun y => g y a b) atTop K :=
        fun _ h => hp.eventually (hm a b K hk hu _ h)
      exact ht'.tendsto_comp (((hg.2.2 a b).continuousOn.mono hu) z hz) hw
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      ((hc (hg.2.1 z (hu hz))).tendsto.comp h) i) j
  let Q := fun k z => ∑ i, ∑ j, (G k z)⁻¹ i j * D (F k) i z * D (F k) j z
  have hQ : B K Q := bsum (fun i => bsum (fun j =>
    (((hm' i j).mul (hl.bound hg.1 hk hu i)).mul (hl.bound hg.1 hk hu j))))
  have hf := (shift hk hu hg.1 hl ht).1
  have hA : B K (fun i z => R i z - (n - F i z) / τ i z) := by
    apply compact_family (u := fun z => r z - (n - f z) / t z) hk
    · intro i
      exact ((hRc i).sub ((continuousOn_const.sub (hl.localLip hg.1 i).continuousOn).div
        (hτc i) (hτp i))).mono hu
    intro z hz p w hp hw
    have lim {a : ℕ → Z n → ℝ} {b : Z n → ℝ} (h : CompactLimit U a b)
        (hc : ContinuousOn b U) : Tendsto (fun i => a (p i) (w i)) atTop (𝓝 (b z)) := by
      have h' : TendstoUniformlyOn (a ∘ p) b atTop K :=
        fun _ hv => hp.eventually (h K hk hu _ hv)
      exact h'.tendsto_comp ((hc.mono hu) z hz) hw
    exact (lim hR hr).sub (((lim ht hf.continuousOn).const_sub (n : ℝ)).div
      (lim hτ htc) (htp z (hu hz)))
  obtain ⟨C,hC⟩ := (hQ.sub hA).bd
  refine ⟨C,?_⟩
  intro i
  filter_upwards [ae_restrict_mem hk.measurableSet,
    ae_restrict_of_ae_restrict_of_subset hu (ae_diff hg.1 (hl.localLip hg.1 i))] with z hz hd
  simpa only [traceCoeff,SupportDistribution.pairing,dx_slice hd,Q,D,sub_sub_eq_add_sub,
    sub_add_eq_add_sub,sub_sub,add_comm,add_left_comm,add_assoc,sub_eq_add_neg,neg_add_rev,
    neg_neg] using hC i z hz
end Passage

section Original
open SupportDistribution StrongGradient OrdinaryChartCalculus OrdinaryChartSupports
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T C b c : ℝ} {p a : M}

def curvature (g : ℝ → RiemannianMetric M) (a : M) :=
  lift a (fun t x => scalar (g t) x)
def delay (n : ℕ) (b : ℝ) (z : Z n) := b - z.1 0

lemma patch_mono (p a : M) (h : c ≤ b) : patch p a c ⊆ patch p a b :=
  fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans_le h⟩,hz.2⟩

set_option maxHeartbeats 800000 in
lemma patch_lip (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (hc : c ∈ Ioo 0 T) (p a : M) (z : Z M.dim)
    (hz : z ∈ patch p a c) :
    ∃ W ∈ 𝓝 z, ∃ L, ∀ b ∈ Ico c T, LipschitzOnWith L (lift a (ordinary g b p)) W := by
  obtain ⟨W,hw,L,hL⟩ := localUniform M g T C h hT hg hC p a c hc (unpackTime M.dim z) hz
  change ∃ W ∈ 𝓝 z, ∃ L, ∀ b ∈ Ico c T, LipschitzOnWith L (pull g b p a ∘ unpackTime M.dim) W
  exact ⟨unpackTime M.dim ⁻¹' W,(unpackTime M.dim).continuous.continuousAt hw,_,
    fun b hb => (hL b hb).comp (unpackTime M.dim).toContinuousLinearMap.lipschitzWith.lipschitzOnWith
      (fun _ h => h)⟩

lemma chart_trace_regular (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (hc : c ∈ Ioo 0 T) (p a : M) (hb : b ∈ Ico c T) :
    ChartTrace (patch p a c) (field g a) (curvature g a) (delay M.dim b)
      (lift a (ordinary g b p)) := by
  have hb' : b ∈ Ioo 0 T := ⟨hc.1.trans_le hb.1,hb.2⟩
  have hgeom : Geometric M g T b p := fun _ _ hr =>
    regular_support ActionMinimum.attainment Support.LengthTrace.support h hg hr
  have hreg := OrdinaryChartCalculus.regular M g T C h hT hg hC c p hc a
  obtain ⟨hloc,hr,hae⟩ := contacts M g T C h hT hg hC b p hb' hgeom a
  have hu : LocallyLipschitzOn (patch p a c) (lift a (ordinary g b p)) := by
    intro z hz
    obtain ⟨W,hw,L,hL⟩ := patch_lip h hT hg hC hc p a z hz
    exact ⟨L,W,mem_nhdsWithin_of_mem_nhds hw,hL b hb⟩
  have hm := patch_mono p a hb.1
  have hctrl := controlled_rhs hreg hu (hr.mono hm)
  have hs := supports_of_contact_bounds (G := field g a) hreg.1 hu
    (fun z hz => by
      obtain ⟨A,hA⟩ := hloc z (hm hz)
      exact ⟨A,hA.mono fun w hw hw' => hw (hm hw')⟩)
    (ae_restrict_of_ae_restrict_of_subset hm hae)
  intro φ hφ hp
  let H := traceTerm (field g a) (curvature g a) (delay M.dim b) (lift a (ordinary g b p)) φ
  have hv := distribution_nonneg hreg hu hctrl hs hφ hp (F := H) (by
    filter_upwards with z
    unfold H traceTerm remainder curvature delay
    dsimp only [lift]
    ring)
  refine ⟨hv.1.mono_set hφ.2.1,?_⟩
  apply hv.2.trans_eq
  apply localize hφ.2.1
  intro z hz
  simp only [H,traceTerm,image_eq_zero_of_notMem_tsupport hz,pair_zero hz,mul_zero,add_zero,zero_mul]

def envelope (g : ℝ → RiemannianMetric M) (p a : M) (A b : ℝ) (z : Z M.dim) :=
  A * ((Real.sqrt (b-z.1 0))⁻¹ +
    (distance (g (z.1 0)) p ((extChartAt M.model a).symm z.2)).toReal / (b-z.1 0))

lemma time_lift (a : M) (l : ℝ → M → ℝ) (z : Z M.dim) :
    dt (lift a l) z = deriv (fun s => l s ((extChartAt M.model a).symm z.2)) (z.1 0) := rfl

lemma chart_regular_first (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) :
    ∃ A : ℝ, 0 < A ∧ ∀ c ∈ Ioo 0 T, ∀ (p a : M) b, b ∈ Ico c T →
      let F := lift a (ordinary g b p)
      ∀ᵐ z ∂volume.restrict (patch p a c), (DifferentiableAt ℝ F z ∧
        dt F z = rhs (field g a) (curvature g a) (delay M.dim b) F z) ∧
        Real.sqrt (SupportDistribution.pairing (field g a) F F z) ≤ envelope g p a A b z := by
  obtain ⟨A,hA,hfirst⟩ := LengthFirst.firstVariation M g T C h hT hg hC
  refine ⟨A,hA,?_⟩
  intro c hc p a b hb F
  have hb' : b ∈ Ioo 0 T := ⟨hc.1.trans_le hb.1,hb.2⟩
  have ho : IsOpen (region p a b) :=
    (unpackTime M.dim).toHomeomorph.isOpen_preimage.mp (patch_open h p a b)
  have hmap := ((unpack_volume M.dim).restrict_preimage ho.measurableSet).quasiMeasurePreserving
  have ha := hmap.ae ((hfirst b p hb').2 a)
  have hl : LocallyLipschitzOn (patch p a c) F := by
    intro z hz
    obtain ⟨W,hw,L,hL⟩ := patch_lip h hT hg hC hc p a z hz
    exact ⟨L,W,mem_nhdsWithin_of_mem_nhds hw,hL b hb⟩
  have ho' := patch_open h p a c
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (patch_mono p a hb.1) ha,
    ae_diff ho' hl,ae_restrict_mem ho'.measurableSet] with z hz hd hu
  have he : SupportDistribution.pairing (field g a) F F z =
      gradSq (g (z.1 0)) (ordinary g b p (z.1 0)) ((extChartAt M.model a).symm z.2) :=
    (pairing_eq g a z h hu.2.1 _ _ hz.2.1 hz.2.1).trans (dual _ _ _ _).symm
  unfold rhs
  rw [he]
  refine ⟨⟨hd,?_⟩,hz.2.2.2.1⟩
  have eq : -2 * dt F z + gradSq (g (z.1 0)) (ordinary g b p (z.1 0))
      ((extChartAt M.model a).symm z.2) - curvature g a z + F z / delay M.dim b z = 0 :=
    hz.2.2.2.2
  linarith
lemma earlier (hT : 0 < T) {K : Set (Z M.dim)} (hk : IsCompact K) (hu : K ⊆ patch p a T) :
    ∃ c ∈ Ioo 0 T, K ⊆ patch p a c := by
  rcases K.eq_empty_or_nonempty with he|hne
  · obtain ⟨c,hc,hc'⟩ := exists_between hT
    exact ⟨c,⟨hc,hc'⟩,he ▸ empty_subset _⟩
  obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn hne
    (((continuous_apply (0 : Fin 1)).comp continuous_fst).continuousOn)
  obtain ⟨c,hc,hc'⟩ := exists_between (hu hz).1.2
  exact ⟨c,⟨(hu hz).1.1.trans hc,hc'⟩,
    fun _ hw => ⟨⟨(hu hw).1.1,(hm hw).trans_lt hc⟩,(hu hw).2⟩⟩

lemma on_compacts {n} {U : Set (Z n)} (ho : IsOpen U) {P : Z n → Prop}
    (h : ∀ K, IsCompact K → K ⊆ U → ∀ᵐ z ∂volume.restrict K, P z) :
    ∀ᵐ z ∂volume.restrict U, P z := by
  let : LocallyCompactSpace U := ho.locallyCompactSpace
  obtain ⟨K,hK,he⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance : SigmaCompactSpace U)
  rw [← he,ae_restrict_iUnion_iff]
  intro i
  exact h _ (hK i) ((subset_iUnion K i).trans_eq he)

def ChartFirst (g : ℝ → RiemannianMetric M) (T A : ℝ) (p a : M) (l : ℝ → M → ℝ)
    (z : Z M.dim) :=
  let f := lift a l
  DifferentiableAt ℝ f z ∧ Real.sqrt (SupportDistribution.pairing (field g a) f f z) ≤
    envelope g p a A T z ∧
  -2 * dt f z + SupportDistribution.pairing (field g a) f f z - curvature g a z +
    f z / delay M.dim T z = 0

set_option maxHeartbeats 450000 in
theorem singular_charts (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (p a : M) l, Singular g T p l →
      (∀ᵐ z ∂volume.restrict (patch p a T), ChartFirst g T A p a l z) ∧
      ChartTrace (patch p a T) (field g a) (curvature g a) (delay M.dim T) (lift a l) := by
  obtain ⟨A,hA,ha⟩ := chart_regular_first h hT hg hC
  refine ⟨A,hA,?_⟩
  rintro p a l ⟨b,hb,_,ht,hl⟩
  have aux (c) (hc : c ∈ Ioo 0 T) :
      (∀ K, IsCompact K → K ⊆ patch p a c →
        ∀ᵐ z ∂volume.restrict K, ChartFirst g T A p a l z) ∧
      ChartTrace (patch p a c) (field g a) (curvature g a) (delay M.dim T) (lift a l) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds hc.2))
    let u (i : ℕ) := b (i+N)
    have hu (i) : u i ∈ Ico c T := ⟨(hN _ (Nat.le_add_left N i)).le,(hb _).2⟩
    have hut : Tendsto u atTop (𝓝 T) := ht.comp (tendsto_add_atTop_nat N)
    let U := patch p a c
    let F := fun i => lift a (ordinary g (u i) p)
    let G := fun _ : ℕ => field g a
    let R := fun _ : ℕ => curvature g a
    let τ := fun i => delay M.dim (u i)
    have hreg := OrdinaryChartCalculus.regular M g T C h hT hg hC c p hc a
    have ct : ContinuousOn (fun z : Z M.dim => z.1 0) U :=
      ((continuous_apply _).comp continuous_fst).continuousOn
    have cx : ContinuousOn (fun z : Z M.dim => (extChartAt M.model a).symm z.2) U :=
      fun z hz => ((symm_smooth (y := z.2) h hz.2.1).continuousAt.comp
        continuous_snd.continuousAt).continuousWithinAt
    have hr0 := (ActionMinimum.scalar_smooth hg (convex_Ico _ _)
      ⟨0,⟨le_rfl,hT⟩,c,⟨hc.1.le,hc.2⟩,hc.1.ne⟩).continuousOn.comp
        (ct.prodMk cx) (fun z hz => ⟨⟨hz.1.1.le,hz.1.2.trans hc.2⟩,mem_univ _⟩)
    have hr : ContinuousOn (curvature g a) U := hr0
    have hF : CompactLimit U F (lift a l) := by
      let P := fun z : Z M.dim => (z.1 0,(extChartAt M.model a).symm z.2)
      have hP : MapsTo P U (Ioo 0 T ×ˢ connectedComponent p) :=
        fun z hz => ⟨⟨hz.1.1,hz.1.2.trans hc.2⟩,hz.2.2⟩
      have hlim := (tendstoLocallyUniformlyOn_iff_forall_isCompact hreg.1).mp
        (hl.comp P hP (ct.prodMk cx))
      intro K hk hku V hV
      exact (tendsto_add_atTop_nat N).eventually (hlim K hku hk V hV)
    have hcom : common U F := by
      apply common_of_local hF
      intro z hz
      obtain ⟨W,hw,L,hL⟩ := patch_lip h hT hg hC hc p a z hz
      exact ⟨W,hw,L,fun i => hL _ (hu i)⟩
    have hτ : CompactLimit U τ (delay M.dim T) := by
      intro K _ _
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hut ε hε] with i hi
      intro z _
      simpa only [τ,delay,dist_sub_right] using (dist_comm T (u i)).trans_lt hi
    have hpos (z) (hz : z ∈ U) : 0 < delay M.dim T z := sub_pos.mpr (hz.1.2.trans hc.2)
    have hconst (v : Z M.dim → ℝ) : CompactLimit U (fun _ => v) v :=
      fun _ _ _ _ hv => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hv
    have hm : ∀ i j, CompactLimit U (fun k z => G k z i j) (fun z => field g a z i j) :=
      fun _ _ => hconst _
    have hbnd := coeff_bound (G := G) (F := F) (τ := τ) (R := R) hreg (fun _ => hreg) hm hcom hF (hconst (curvature g a)) hτ
      (fun _ => hr) (fun _ => continuousOn_const.sub ct) hr (continuousOn_const.sub ct)
      (fun z hz => (hpos z hz).ne') (fun i z hz => (sub_pos.mpr (hz.1.2.trans_le (hu i).1)).ne')
    have htr := fun i => chart_trace_regular h hT hg hC hc p a (hu i)
    have htime (z) (hz : z ∈ U) :
        Tendsto (fun k => τ k z) atTop (𝓝 (delay M.dim T z)) ∧ 0 < delay M.dim T z :=
      ⟨hut.sub_const _,hpos z hz⟩
    refine ⟨?_,local_trace hreg (fun _ => hreg) hm hcom hF hbnd htr
      (fun _ _ => tendsto_const_nhds) htime⟩
    intro K hk hku
    refine local_first (F := F) (G := G) hreg (fun _ => hreg) hm hcom hF (lap_of_trace hreg (fun _ => hreg) hm hcom hbnd htr)
      R τ (fun i => envelope g p a A (u i)) (curvature g a) (delay M.dim T) (envelope g p a A T)
      (fun _ _ => tendsto_const_nhds) htime ?_
      (fun i => (ha c hc p a _ (hu i)).mono fun _ hz => hz.1)
      (fun i => (ha c hc p a _ (hu i)).mono fun _ hz => hz.2) hk hku
    intro z hz ε hε
    have H := htime z hz
    have he : Tendsto (fun i => envelope g p a A (u i) z) atTop (𝓝 (envelope g p a A T z)) :=
      (((H.1.sqrt.inv₀ (Real.sqrt_pos.mpr H.2).ne').add
        (tendsto_const_nhds.div H.1 H.2.ne')).const_mul A)
    exact (he.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).mono fun _ hh => hh.le
  constructor
  · apply on_compacts (patch_open h p a T)
    intro K hk hu
    obtain ⟨c,hc,hku⟩ := earlier hT hk hu
    exact (aux c hc).1 K hk hku
  intro φ hφ hp
  obtain ⟨c,hc,hku⟩ := earlier hT hφ.1 hφ.2.1
  have hm := patch_mono p a hc.2.le
  exact (aux c hc).2 φ ⟨hφ.1,hku,hφ.2.2.mono hm⟩ (fun z hz => hp z (hm hz))
lemma heat_test {φ l : ℝ → M → ℝ} (hp : Test T p a φ)
    (hl : LocallyLipschitzOn (region p a T) (chartPull a l)) :
    Test T p a (fun t x => density (T-t) (l t) x * φ t x) := by
  let V := chartPull a (fun t => density (T-t) (l t))
  let P := (region p a T).indicator (chartPull a φ)
  have he : (region p a T).indicator
      (chartPull a (fun t x => density (T-t) (l t) x * φ t x)) = V * P := by
    ext z
    by_cases hz : z ∈ region p a T <;> simp [V,P,hz,chartPull]
  have mul {u v : ℝ × Model M → ℝ}
      (hu : LocallyLipschitzOn (region p a T) u) (hv : LocallyLipschitzOn (region p a T) v) :
      LocallyLipschitzOn (region p a T) (u*v) :=
    locallyLipschitzOn_iff_restrict.mpr
      ((show ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) from
        contDiff_fst.mul contDiff_snd).locallyLipschitz.comp (hu.restrict.prodMk hv.restrict))
  have hV : LocallyLipschitzOn (region p a T) V := by
    let A := fun z : ℝ × Model M => (4 * Real.pi * (T-z.1)) ^ (-(M.dim : ℝ)/2)
    have hA : LocallyLipschitzOn (region p a T) A := by
      intro z hz
      have := sub_pos.mpr hz.1.2
      have hd : ContDiffAt ℝ 1 A z :=
        (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst)).rpow_const_of_ne (by positivity)
      obtain ⟨K,U,hu,hK⟩ := hd.exists_lipschitzOnWith
      exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hu,hK⟩
    have hexp : ContDiff ℝ 1 (fun r : ℝ => Real.exp (-r)) := contDiff_id.neg.exp
    exact mul hA (v := (fun r => Real.exp (-r)) ∘ chartPull a l)
      (locallyLipschitzOn_iff_restrict.mpr (hexp.locallyLipschitz.comp hl.restrict))
  unfold Test
  rw [he]
  refine ⟨hp.1.mul_left,tsupport_mul_subset_right.trans hp.2.1,mul hV hp.2.2.1,?_⟩
  intro z hz
  apply mul_nonneg _ (hp.2.2.2 z hz)
  have := sub_pos.mpr hz.1.2
  unfold RicciFlow.density
  positivity

lemma heat_from_first (h : Closed M) {l : ℝ → M → ℝ} {A : ℝ}
    (hl : ∀ a, LocallyLipschitzOn (region p a T) (chartPull a l))
    (hf : First g T A p l) (ht : Trace g T p l) :
    Subsolution g T p (zeroDensity T p l) := by
  intro a φ hp
  have ho : IsOpen (region p a T) :=
    (unpackTime M.dim).toHomeomorph.isOpen_preimage.mp (patch_open h p a T)
  apply weak_half (ht a _ (heat_test hp (hl a)))
  filter_upwards [hf a,test_ae hp ho,ae_restrict_mem ho.measurableSet] with z hy hφ hz
  let x := (extChartAt M.model a).symm z.2
  let t := z.1
  let v := fun s => density (T-s) (l s)
  have hx : x ∈ connectedComponent p := hz.2.2
  have he : zeroDensity T p l t =ᶠ[𝓝 x] v t := by
    filter_upwards [LengthFirst.Tail.component_nhds h hx] with y hy'
    exact indicator_of_mem hy' _
  have he' : (fun s => zeroDensity T p l s x) = fun s => v s x :=
    funext fun _ => indicator_of_mem hx _
  have hgrad : gradient (g t) (zeroDensity T p l t) x = gradient (g t) (v t) x := by
    unfold Geometry.gradient Geometry.d
    rw [he.mfderiv_eq]
    rfl
  have hh : d (l t) x (gradient (g t) (l t) x) = gradSq (g t) (l t) x :=
    (TensorCalculus.metricDual M (g t) x (mfderiv M.model 𝓘(ℝ, ℝ) (l t) x).toLinearMap _).symm
  obtain ⟨hs,hd⟩ := spatial_density h hy.1 hφ (T-t) (g t)
  have hsc (r : ℝ) (w : Tangent M x) : d (φ t) x (r • w) = r * d (φ t) x w :=
    map_smul (mfderiv M.model 𝓘(ℝ, ℝ) (φ t) x) r w
  change (deriv (fun s => zeroDensity T p l s x) t - scalar (g t) x * zeroDensity T p l t x) *
    φ t x - d (φ t) x (gradient (g t) (zeroDensity T p l t) x) =
    ((gradSq (g t) (l t) x - scalar (g t) x + (M.dim - l t x) / (T-t)) * (v t x * φ t x) +
      2 * d (fun y => v t y * φ t y) x (gradient (g t) (l t) x)) / 2
  rw [he',he.self_of_nhds,hgrad]
  unfold v
  rw [time_density (l := l) hz.1.2 hy.2.1,hs,hd,hh,hsc]
  have eq : -2 * deriv (fun s => l s x) t + gradSq (g t) (l t) x - scalar (g t) x +
      l t x / (T-t) = 0 := hy.2.2.2
  rw [sub_div, show (M.dim : ℝ) / (2 * (T-t)) = M.dim / (T-t) / 2 by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring]
  linear_combination density (T-t) (l t) x * φ t x / 2 * eq
lemma chart_first_to_first (h : Closed M) {l : ℝ → M → ℝ} {A : ℝ}
    (hf : ∀ a, ∀ᵐ z ∂volume.restrict (patch p a T), ChartFirst g T A p a l z) :
    First g T A p l := by
  intro a
  have ho := patch_open h p a T
  have ho' : IsOpen (region p a T) := (unpackTime M.dim).toHomeomorph.isOpen_preimage.mp ho
  rw [← ((unpack_volume M.dim).restrict_preimage ho'.measurableSet).map_eq,
    (unpack_embedding M.dim).ae_map_iff]
  filter_upwards [hf a,ae_restrict_mem ho.measurableSet] with z hz hu
  let e := extChartAt M.model a
  change z ∈ patch p a T at hu
  let x := e.symm z.2
  let t := z.1 0
  have hx := e.map_target hu.2.1
  have hd : DifferentiableAt ℝ (lift a l) z := hz.1
  have hs : DifferentiableAt ℝ (fun w => l t (e.symm w)) z.2 :=
    hd.comp (f := fun w : Model M => (z.1,w)) z.2
      ((differentiableAt_const z.1).prodMk differentiableAt_id)
  have hm : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (l t) x := by
    have he : MDifferentiableAt M.model 𝓘(ℝ, Model M) e x :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source M.model])
    have hc : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) (fun w => l t (e.symm w)) (e x) := by
      unfold x
      rw [e.right_inv hu.2.1]
      exact hs.mdifferentiableAt
    apply (hc.comp _ he).congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_source (I := M.model) a).mem_nhds hx] with w hw
    exact congrArg (l t) (e.left_inv hw).symm
  have ht : DifferentiableAt ℝ (fun s => l s x) t := by
    let J := fun s : ℝ => ((fun _ : Fin 1 => s),z.2)
    have he : J t = z := by
      ext i
      · exact congrArg z.1 (Subsingleton.elim _ _)
      · rfl
    have hd' : DifferentiableAt ℝ (lift a l) (J t) := by rw [he]; exact hd
    exact hd'.comp (f := J) t (by unfold J; fun_prop)
  have hq : SupportDistribution.pairing (field g a) (lift a l) (lift a l) z =
      gradSq (g t) (l t) x :=
    (pairing_eq g a z h hu.2.1 l l hm hm).trans (dual (g (z.1 0)) _ _ _).symm
  unfold ChartFirst at hz
  dsimp only at hz
  rw [hq] at hz
  exact ⟨hm,ht,hz.2⟩

lemma chart_trace_to_trace (h : Closed M) {l : ℝ → M → ℝ} {A : ℝ}
    (hf : First g T A p l)
    (ht : ∀ a, ChartTrace (patch p a T) (field g a) (curvature g a) (delay M.dim T) (lift a l)) :
    Trace g T p l := by
  intro a φ hφ
  have ho := patch_open h p a T
  have ho' : IsOpen (region p a T) := (unpackTime M.dim).toHomeomorph.isOpen_preimage.mp ho
  let v := (region p a T).indicator (chartPull a φ) ∘ unpackTime M.dim
  have hv : test (patch p a T) v := unpack_test ho' hφ.2.2.1 hφ.1 hφ.2.1
  have he : EqOn v (lift a φ) (patch p a T) := fun z hz =>
    indicator_of_mem (show unpackTime M.dim z ∈ region p a T from hz) _
  have hpos : ∀ z ∈ patch p a T, 0 ≤ v z := fun z hz =>
    (hφ.2.2.2 (unpackTime M.dim z) hz).trans_eq (he hz).symm
  let H := traceTerm (field g a) (curvature g a) (delay M.dim T) (lift a l) v
  have hout : ∀ z ∉ tsupport v, H z = 0 := by
    intro z hz
    simp only [H,traceTerm,image_eq_zero_of_notMem_tsupport hz,pair_zero hz,mul_zero,add_zero,zero_mul]
  have htr := ht a v hv hpos
  have hi : IntegrableOn H (patch p a T) :=
    (htr.1.integrable_of_forall_notMem_eq_zero hout).integrableOn
  have hnn : 0 ≤ ∫ z in patch p a T, H z := by
    rw [localize hv.2.1 hout]
    exact htr.2
  let J := fun t x => (gradSq (g t) (l t) x - scalar (g t) x + (M.dim - l t x) / (T-t)) *
    φ t x + 2 * d (φ t) x (gradient (g t) (l t) x)
  let Y := (fun z => chartPull a J z * weight g a z) ∘ unpackTime M.dim
  have hmap := ((unpack_volume M.dim).restrict_preimage ho'.measurableSet).quasiMeasurePreserving
  have heq : H =ᵐ[volume.restrict (patch p a T)] Y := by
    filter_upwards [hmap.ae (hf a),hmap.ae (test_ae hφ ho'),ae_restrict_mem ho.measurableSet]
      with z hz hz' hu
    have hq := (pairing_eq g a z h hu.2.1 l l hz.1 hz.1).trans (dual (g (z.1 0)) _ _ _).symm
    have hp := (pairing_restrict (G := field g a) (u := lift a l) ho he hu).trans
      (pairing_eq g a z h hu.2.1 l φ hz.1 hz')
    unfold H traceTerm
    rw [hq,hp,he hu]
    rfl
  exact unpack_nonneg ho' ⟨hi.congr heq,hnn.trans_eq (integral_congr_ae heq)⟩

theorem differential : Specs.IndexGeometry.GEO12.Terminal.differential := by
  intro M g T C h hT hg hC
  obtain ⟨A,hA,H⟩ := singular_charts h hT hg hC
  refine ⟨A,hA,?_⟩
  intro p l hl
  have hf := chart_first_to_first h (fun a => (H p a l hl).1)
  have ht := chart_trace_to_trace h hf (fun a => (H p a l hl).2)
  exact ⟨hf,ht,heat_from_first h (regularity M g T C h hT hg hC p l hl) hf ht⟩
end Original
section Negative
open SupportDistribution StrongGradient
variable {n : ℕ} {U K : Set (Z n)} {g : MetricField 1 n}
    {G : ℕ → MetricField 1 n} {F : ℕ → Z n → ℝ} {f φ : Z n → ℝ}

lemma gaussian_time {z : Z n} (ht : 0 < tau z) (hd : DifferentiableAt ℝ f z) :
    dt (gaussian f) z = gaussian f z * (n / (2 * tau z) - dt f z) := by
  let J := fun s : ℝ => ((fun _ : Fin 1 => s),z.2)
  have he : J (z.1 0) = z := by
    ext i
    · exact congrArg z.1 (Subsingleton.elim _ _)
    · rfl
  have hd' : DifferentiableAt ℝ f (J (z.1 0)) := by rw [he]; exact hd
  have h := hd'.comp (f := J) (z.1 0) (by unfold J; fun_prop)
  have hπ := Real.pi_pos
  have hn : 4 * Real.pi * (-(z.1 0)) ≠ 0 := by unfold tau at ht; positivity
  have H := ((((hasDerivAt_id' (z.1 0)).neg).const_mul (4 * Real.pi)).rpow_const
    (p := -(n : ℝ)/2) (Or.inl hn)).mul h.hasDerivAt.neg.exp
  refine H.deriv.trans ?_
  simp only [Real.rpow_sub_one hn,Pi.neg_apply,Function.comp_apply,he]
  change _ = gaussian f z * (n / (2 * tau z) - deriv (f ∘ J) (z.1 0))
  unfold gaussian tau at *
  field_simp
  ring

lemma gaussian_pair {z : Z n} (hd : DifferentiableAt ℝ f z)
    (hp : DifferentiableAt ℝ φ z) :
    SupportDistribution.pairing g (gaussian f) φ z =
      -gaussian f z * SupportDistribution.pairing g f φ z ∧
    SupportDistribution.pairing g f (gaussian f * φ) z =
      gaussian f z * (SupportDistribution.pairing g f φ z -
        φ z * SupportDistribution.pairing g f f z) := by
  have hs {u : Z n → ℝ} (h : DifferentiableAt ℝ u z) :
      DifferentiableAt ℝ (slice u z.1) z.2 :=
    h.comp (f := fun w : V n => (z.1,w)) z.2 ((differentiableAt_const z.1).prodMk differentiableAt_id)
  let c := (4 * Real.pi * tau z) ^ (-(n : ℝ) / 2)
  have hg := (hs hd).hasFDerivAt.neg.exp.const_smul c
  have eq (i) : dx (slice (gaussian f) z.1) z.2 i = -gaussian f z * dx (slice f z.1) z.2 i := by
    change fderiv ℝ (c • fun x => Real.exp ((-slice f z.1) x)) z.2 _ = _
    rw [hg.fderiv]
    simp [dx,gaussian,slice,c]
    ring
  have eq' (i) : dx (slice (gaussian f * φ) z.1) z.2 i =
      gaussian f z * (dx (slice φ z.1) z.2 i - φ z * dx (slice f z.1) z.2 i) := by
    change fderiv ℝ ((c • fun x => Real.exp ((-slice f z.1) x)) * slice φ z.1) z.2 _ = _
    rw [(hg.mul (hs hp).hasFDerivAt).fderiv]
    simp [dx,gaussian,slice,c]
    ring
  constructor <;> unfold SupportDistribution.pairing <;>
    simp only [eq,eq',Finset.mul_sum,← Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

lemma weak_trace {r t : Z n → ℝ} (ht : ChartTrace U g r t f)
    (hφ : test U φ) (hp : ∀ z ∈ U, 0 ≤ φ z) :
    Weak U g (fun z => traceCoeff g r t f z * φ z + 2 * SupportDistribution.pairing g f φ z) := by
  have hout : ∀ z ∉ tsupport φ, traceTerm g r t f φ z = 0 := by
    intro z hz
    simp only [traceTerm,image_eq_zero_of_notMem_tsupport hz,pair_zero hz,mul_zero,add_zero,zero_mul]
  have h := ht _ hφ hp
  exact ⟨(h.1.integrable_of_forall_notMem_eq_zero hout).integrableOn,
    h.2.trans_eq (localize hφ.2.1 hout).symm⟩

lemma negative_heat (ho : IsOpen U) (ht : ∀ z ∈ U, 0 < tau z)
    {r : Z n → ℝ} (hl : LocallyLipschitzOn U f)
    (he : ∀ᵐ z ∂volume.restrict U, DifferentiableAt ℝ f z ∧
      -2 * dt f z + SupportDistribution.pairing g f f z - r z + f z / tau z = 0)
    (htr : ChartTrace U g r tau f)
    (hφ : test U φ) (hp : ∀ z ∈ U, 0 ≤ φ z) :
    Weak U g (fun z => (dt (gaussian f) z - r z * gaussian f z) * φ z -
      SupportDistribution.pairing g (gaussian f) φ z) := by
  have mul {u v : Z n → ℝ} (hu : LocallyLipschitzOn U u) (hv : LocallyLipschitzOn U v) :
      LocallyLipschitzOn U (u*v) :=
    locallyLipschitzOn_iff_restrict.mpr
      ((show ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) from
        contDiff_fst.mul contDiff_snd).locallyLipschitz.comp (hu.restrict.prodMk hv.restrict))
  have hv : LocallyLipschitzOn U (gaussian f) := by
    let A := fun z : Z n => (4 * Real.pi * tau z) ^ (-(n : ℝ)/2)
    have hA : LocallyLipschitzOn U A := by
      intro z hz
      have ht' := ht z hz
      have hd : ContDiffAt ℝ 1 A z := by
        have hc : ContDiffAt ℝ 1 (fun w : Z n => 4 * Real.pi * tau w) z := by
          unfold tau
          fun_prop
        exact hc.rpow_const_of_ne (by positivity)
      obtain ⟨K,V,hV,hK⟩ := hd.exists_lipschitzOnWith
      exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,hK⟩
    have hexp : ContDiff ℝ 1 (fun r : ℝ => Real.exp (-r)) := contDiff_id.neg.exp
    exact mul hA (v := (fun r => Real.exp (-r)) ∘ f)
      (locallyLipschitzOn_iff_restrict.mpr (hexp.locallyLipschitz.comp hl.restrict))
  have htest : test U (gaussian f * φ) :=
    ⟨hφ.1.mul_left,tsupport_mul_subset_right.trans hφ.2.1,mul hv hφ.2.2⟩
  have hw := weak_trace htr htest (by
    intro z hz
    apply mul_nonneg _ (hp z hz)
    have := ht z hz
    unfold gaussian
    positivity)
  let H := fun z => ((dt (gaussian f) z - r z * gaussian f z) * φ z -
      SupportDistribution.pairing g (gaussian f) φ z) * SupportDistribution.density g z
  have hEq : H =ᵐ[volume.restrict U] fun z => traceTerm g r tau f (gaussian f * φ) z / 2 := by
    filter_upwards [he,ae_diff ho hφ.2.2,ae_restrict_mem ho.measurableSet] with z hz hdz hu
    obtain ⟨h1,h2⟩ := gaussian_pair (g := g) hz.1 hdz
    unfold H traceTerm
    rw [h1,h2,gaussian_time (ht z hu) hz.1,Pi.mul_apply,sub_div]
    rw [show (n : ℝ) / (2 * tau z) = n / tau z / 2 by
      simp only [div_eq_mul_inv,mul_inv_rev]; ring]
    linear_combination gaussian f z * φ z * SupportDistribution.density g z / 2 * hz.2
  have hi : IntegrableOn (traceTerm g r tau f (gaussian f * φ)) U := hw.1
  refine ⟨(hi.div_const 2).congr hEq.symm,?_⟩
  change 0 ≤ ∫ z in U, H z
  rw [integral_congr_ae hEq,integral_div]
  exact div_nonneg hw.2 (by norm_num)

/-- Analytic stability in comparison coordinates, including the heat inequality. -/
theorem negative_limit (hg : Regular U g) (hG : ∀ i, Regular U (G i))
    (hm : ∀ i j, CompactLimit U (fun k z => G k z i j) (fun z => g z i j))
    (hl : common U F) (ht : CompactLimit U F f)
    {R : ℕ → Z n → ℝ} {r : Z n → ℝ} (hR : CompactLimit U R r)
    (hRc : ∀ i, ContinuousOn (R i) U) (hr : ContinuousOn r U)
    (hτ : ∀ z ∈ U, 0 < tau z) (hi : ∀ i, ChartTrace U (G i) (R i) tau (F i))
    {D : Z n → ℝ} {A : ℝ} {B : ℕ → Z n → ℝ}
    (hB : ∀ z ∈ U, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      B i z ≤ A * ((Real.sqrt (tau z))⁻¹ + D z / tau z) + ε)
    (he : ∀ i, ∀ᵐ z ∂volume.restrict U, DifferentiableAt ℝ (F i) z ∧
      dt (F i) z = rhs (G i) (R i) tau (F i) z)
    (hb : ∀ i, ∀ᵐ z ∂volume.restrict U,
      Real.sqrt (SupportDistribution.pairing (G i) (F i) (F i) z) ≤ B i z) :
    Differential U g r D f A := by
  have htc : ContinuousOn (@tau n) U := by unfold tau; fun_prop
  have hlim : CompactLimit U (fun _ => tau) tau :=
    fun _ _ _ _ hv => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hv
  have hc := coeff_bound hg hG hm hl ht hR hlim hRc (fun _ => htc) hr htc
    (fun z hz => (hτ z hz).ne') (fun _ z hz => (hτ z hz).ne')
  have hp (z) (hz : z ∈ U) : Tendsto (fun k => R k z) atTop (𝓝 (r z)) :=
    (hR _ isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton _)
  have htime (z) (hz : z ∈ U) : Tendsto (fun _ : ℕ => tau z) atTop (𝓝 (tau z)) ∧ 0 < tau z :=
    ⟨tendsto_const_nhds,hτ z hz⟩
  have htr := local_trace hg hG hm hl ht hc hi hp htime
  have hf := (shift isCompact_empty (empty_subset U) hg.1 hl ht).1
  have ha := on_compacts hg.1 (P := fun z => DifferentiableAt ℝ f z ∧
      Real.sqrt (SupportDistribution.pairing g f f z) ≤ A * ((Real.sqrt (tau z))⁻¹ + D z / tau z) ∧
      -2 * dt f z + SupportDistribution.pairing g f f z - r z + f z / tau z = 0)
    (fun K hk hu => local_first hg hG hm hl ht (lap_of_trace hg hG hm hl hc hi)
      R (fun _ => tau) B r tau _ hp htime hB he hb hk hu)
  exact ⟨hf,ha,fun _ hφ hp' => ⟨weak_trace htr hφ hp',
    negative_heat hg.1 hτ hf (ha.mono fun _ hz => ⟨hz.1,hz.2.2⟩) htr hφ hp'⟩⟩
end Negative
section Rescale
open SupportDistribution OrdinaryChartCalculus
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T r : ℝ} {x : M}
    {e : Model M → M} {z : Z M.dim}

def rescale (T r : ℝ) (e : Model M → M) (l : ℝ → M → ℝ) (z : Z M.dim) :=
  l (T + z.1 0 / r) (e z.2)

lemma frame_pair (k : RiemannianMetric M) (b : Frame M x) (hr : 0 < r)
    (f h : M → ℝ) :
    (∑ i, ∑ j, (r • gram k x b)⁻¹ i j * d f x (b i) * d h x (b j)) =
      d h x (gradient k f x) / r := by
  let A := r • gram k x b
  let w := gradient k h x
  let c := fun i => b.repr w i / r
  have he : A.mulVec c = fun i => d h x (b i) := by
    funext i
    rw [← dual k h]
    change _ = k.g x (b i) w
    conv_rhs => rw [← b.sum_repr w]
    simp only [A,Matrix.mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul,gram,
      Matrix.of_apply,c,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  have hA : A.PosDef := (Transport.Native.gramPositive k x b).smul hr
  have hi := Matrix.mulVec_mulVec c A⁻¹ A
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),Matrix.one_mulVec,he] at hi
  rw [← dual k h,k.symm,dual]
  change _ = d f x w / r
  conv_rhs => rw [← b.sum_repr w]
  have hlin (v : Tangent M x) (a : ℝ) : d f x (a • v) = a * d f x v := map_smul (mfderiv M.model 𝓘(ℝ, ℝ) f x) a v
  have hsum (u : Fin M.dim → Tangent M x) : d f x (∑ i, u i) = ∑ i, d f x (u i) := map_sum (mfderiv M.model 𝓘(ℝ, ℝ) f x) u _
  rw [hsum,Finset.sum_div]
  simp_rw [hlin]
  apply Finset.sum_congr rfl
  intro i _
  have hh := congrFun hi i
  change (∑ j, A⁻¹ i j * d h x (b j)) = c i at hh
  have he' := congrArg (fun s => s * d f x (b i)) hh
  simp only [Finset.sum_mul,c,div_mul_eq_mul_div] at he'
  simpa only [A,mul_left_comm,mul_comm,mul_assoc] using he'

lemma scaled_pair (hr : 0 < r)
    (he : MDifferentiableAt 𝓘(ℝ, Model M) M.model e z.2)
    (hi : Function.Bijective (mfderiv 𝓘(ℝ, Model M) M.model e z.2))
    (f h : ℝ → M → ℝ)
    (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (f (T + z.1 0 / r)) (e z.2))
    (hh : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (h (T + z.1 0 / r)) (e z.2)) :
    let t := T + z.1 0 / r
    (scaledMetric g T r e z).PosDef ∧
    SupportDistribution.pairing (scaledMetric g T r e) (rescale T r e f) (rescale T r e h) z =
      d (h t) (e z.2) (gradient (g t) (f t) (e z.2)) / r := by
  intro t
  let L : Model M →L[ℝ] Tangent M (e z.2) := mfderiv 𝓘(ℝ, Model M) M.model e z.2
  let b : Frame M (e z.2) := (Pi.basisFun ℝ (Fin M.dim)).map
    (LinearEquiv.ofBijective L.toLinearMap hi)
  have hb (i) : b i = L (SupportDistribution.e i) := by
    unfold b
    rw [Module.Basis.map_apply,Pi.basisFun_apply]
    rfl
  have hG : scaledMetric g T r e z = r • gram (g t) (e z.2) b := by
    ext i j
    simp only [gram,Matrix.smul_apply,Matrix.of_apply,hb,smul_eq_mul]
    rfl
  have hd (l : ℝ → M → ℝ) (hl : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (l t) (e z.2)) (i) :
      dx (slice (rescale T r e l) z.1) z.2 i = d (l t) (e z.2) (b i) := by
    have hchain := mfderiv_comp z.2 hl he
    rw [mfderiv_eq_fderiv] at hchain
    rw [hb]
    exact DFunLike.congr_fun hchain (SupportDistribution.e i)
  unfold SupportDistribution.pairing
  simp_rw [hG,hd f hf,hd h hh]
  exact ⟨(Transport.Native.gramPositive _ _ _).smul hr,frame_pair _ _ hr _ _⟩

lemma scale_point (hr : 0 < r) (ht : 0 < tau z)
    (he : MDifferentiableAt 𝓘(ℝ, Model M) M.model e z.2)
    (hi : Function.Bijective (mfderiv 𝓘(ℝ, Model M) M.model e z.2))
    (l : ℝ → M → ℝ) (p : M) (A : ℝ) :
    let t := T + z.1 0 / r
    let y := e z.2
    let D := (distance (g t) p y).toReal
    let F := rescale T r e l
    let G := scaledMetric g T r e
    MDifferentiableAt M.model 𝓘(ℝ, ℝ) (l t) y →
    DifferentiableAt ℝ (fun s => l s y) t →
    Real.sqrt (gradSq (g t) (l t) y) ≤ A * ((Real.sqrt (T-t))⁻¹ + D / (T-t)) →
    -2 * deriv (fun s => l s y) t + gradSq (g t) (l t) y - scalar (g t) y +
      l t y / (T-t) = 0 →
    dt F z = (SupportDistribution.pairing G F F z - scalar (g t) y / r + F z / tau z) / 2 ∧
    Real.sqrt (SupportDistribution.pairing G F F z) ≤
      A * ((Real.sqrt (tau z))⁻¹ + Real.sqrt r * D / tau z) := by
  intro t y D F G hf hd hb heq
  have hq : SupportDistribution.pairing G F F z = gradSq (g t) (l t) y / r :=
    (scaled_pair (g := g) (T := T) hr he hi l l hf hf).2.trans
      (congrArg (· / r) (dual (g t) (l t) y _).symm)
  have htime : dt F z = deriv (fun s => l s y) t / r := by
    have h := hd.hasDerivAt.comp (z.1 0) (((hasDerivAt_id' (z.1 0)).div_const r).const_add T)
    exact h.deriv.trans (by ring)
  have hτ : T-t = tau z / r := by unfold t tau; ring
  rw [hq,htime]
  rw [hτ] at heq hb
  constructor
  · change _ = (_ - _ + l t y / tau z) / 2
    field_simp at heq ⊢
    linarith
  have hnon : 0 ≤ gradSq (g t) (l t) y := by
    unfold gradSq
    by_cases hw : Geometry.gradient (g t) (l t) y = 0
    · simp [hw]
    exact ((g t).positive _ _ hw).le
  rw [Real.sqrt_div hnon]
  refine (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg r)).trans_eq ?_
  rw [Real.sqrt_div ht.le]
  have hs := Real.sqrt_pos.mpr hr
  have hs' := Real.sqrt_pos.mpr ht
  field_simp
  linear_combination -A * Real.sqrt (tau z) * D * Real.sq_sqrt hr.le
end Rescale
section Comparison
open SupportDistribution StrongGradient
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T A : ℝ} {p : M}
    {r : ℕ → ℝ} {e : ℕ → Model M → M} {l : ℝ → M → ℝ} {U : Set (Z M.dim)}

def scaledDistance (g : ℝ → RiemannianMetric M) (p : M) (T r : ℝ) (e : Model M → M)
    (z : Z M.dim) := Real.sqrt r * (distance (g (T + z.1 0 / r)) p (e z.2)).toReal

lemma apply_comparison (hg : IsFlow g (Ico 0 T)) (hT : 0 < T) (hA : 0 < A)
    (hr : ∀ i, 0 < r i) (hτ : ∀ z ∈ U, 0 < tau z)
    (hpos : ∀ i, ∀ z ∈ U, 0 < T + z.1 0 / r i)
    (he : ∀ i, ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, Model M) M.model (e i) z.2 ∧
      Function.Bijective (mfderiv 𝓘(ℝ, Model M) M.model (e i) z.2))
    (G : MetricField 1 M.dim) (R D f : Z M.dim → ℝ)
    (hG : Regular U G) (hR : ContinuousOn R U)
    (hm : ∀ i j, CompactLimit U (fun k z => scaledMetric g T (r k) (e k) z i j)
      (fun z => G z i j))
    (hsc : CompactLimit U (fun k z => scalar (g (T + z.1 0 / r k)) (e k z.2) / r k) R)
    (hD : ∀ K, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z ∈ K,
      scaledDistance g p T (r k) (e k) z ≤ D z + ε)
    (hf : CompactLimit U (fun k => rescale T (r k) (e k) l) f)
    (hreg : ∀ k, Regular U (scaledMetric g T (r k) (e k)))
    (hl : common U (fun k => rescale T (r k) (e k) l))
    (htr : ∀ k, ChartTrace U (scaledMetric g T (r k) (e k))
      (fun z => scalar (g (T + z.1 0 / r k)) (e k z.2) / r k) tau (rescale T (r k) (e k) l))
    (hpt : ∀ k, ∀ᵐ z ∂volume.restrict U,
      let t := T + z.1 0 / r k
      let y := e k z.2
      MDifferentiableAt M.model 𝓘(ℝ, ℝ) (l t) y ∧
      DifferentiableAt ℝ (fun s => l s y) t ∧
      Real.sqrt (gradSq (g t) (l t) y) ≤
        A * ((Real.sqrt (T-t))⁻¹ + (distance (g t) p y).toReal / (T-t)) ∧
      -2 * deriv (fun s => l s y) t + gradSq (g t) (l t) y - scalar (g t) y +
        l t y / (T-t) = 0) :
    Differential U G R D f A := by
  let B := fun k z => A * ((Real.sqrt (tau z))⁻¹ + scaledDistance g p T (r k) (e k) z / tau z)
  have hB (z) (hz : z ∈ U) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, B i z ≤ A * ((Real.sqrt (tau z))⁻¹ + D z / tau z) + ε := by
    have ht := hτ z hz
    filter_upwards [hD _ isCompact_singleton (singleton_subset_iff.mpr hz)
      (ε * tau z / A) (by positivity)] with i hi
    calc
      _ ≤ A * ((Real.sqrt (tau z))⁻¹ + (D z + ε * tau z / A) / tau z) := by
        unfold B
        gcongr
        exact hi z (mem_singleton _)
      _ = _ := by field_simp; ring
  have hrc (k : ℕ) : ContinuousOn
      (fun z => scalar (g (T + z.1 0 / r k)) (e k z.2) / r k) U := by
    have hc : ContinuousOn (fun z : Z M.dim => e k z.2) U := fun z hz =>
      ((he k z hz).1.continuousAt.comp continuousAt_snd).continuousWithinAt
    have ht : ContinuousOn (fun z : Z M.dim => T + z.1 0 / r k) U := by fun_prop
    have hmaps : MapsTo (fun z => (T + z.1 0 / r k,e k z.2)) U (Ico 0 T ×ˢ univ) := by
      intro z hz
      have hs : z.1 0 < 0 := neg_pos.mp (hτ z hz)
      exact ⟨⟨(hpos k z hz).le,add_lt_of_neg_right _ (div_neg_of_neg_of_pos hs (hr k))⟩,mem_univ _⟩
    obtain ⟨b,hb,hb'⟩ := exists_between hT
    have hcont := (ActionMinimum.scalar_smooth hg (convex_Ico _ _)
      ⟨0,⟨le_rfl,hT⟩,b,⟨hb.le,hb'⟩,hb.ne⟩).continuousOn.comp (ht.prodMk hc) hmaps
    exact hcont.div_const _
  refine negative_limit hG hreg hm hl hf hsc hrc hR hτ htr hB ?_ ?_
  · intro k
    filter_upwards [ae_restrict_mem hG.1.measurableSet,hpt k,
      ae_diff hG.1 (hl.localLip hG.1 k)] with z hz hy hd
    exact ⟨hd,(scale_point (g := g) (T := T) (hr k) (hτ z hz) (he k z hz).1
      (he k z hz).2 l p A hy.1 hy.2.1 hy.2.2.1 hy.2.2.2).1⟩
  intro k
  filter_upwards [ae_restrict_mem hG.1.measurableSet,hpt k] with z hz hy
  exact (scale_point (g := g) (T := T) (hr k) (hτ z hz) (he k z hz).1
    (he k z hz).2 l p A hy.1 hy.2.1 hy.2.2.1 hy.2.2.2).2
end Comparison
end IndexGeometry.GEO12.Terminal

open MeasureTheory Set Filter Topology Metric
noncomputable section
open scoped NNReal
namespace IndexGeometry.GEO12.Terminal

/-- Integrate on almost all parallel translates of each chord. The individual
Lipschitz constant ensures absolute continuity but disappears in the bound. -/
lemma chord_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {f : E → ℝ} {K L : ℝ≥0} (hl : LipschitzOnWith K f U)
    (hb : ∀ᵐ x ∂volume.restrict U, DifferentiableAt ℝ f x ∧
      ∀ v, ‖fderiv ℝ f x v‖ ≤ L * ‖v‖) : LipschitzOnWith L f U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy x hx
  let v := y - x
  let P := fun a : E => ∀ᵐ t : ℝ, a + t • v ∈ U →
    DifferentiableAt ℝ f (a + t • v) ∧ ∀ w, ‖fderiv ℝ f (a + t • v) w‖ ≤ L * ‖w‖
  have hp : ∀ᵐ a, P a := by
    rw [ae_restrict_iff' ho.measurableSet] at hb
    obtain ⟨S,hs,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hb)
    have h : ∀ᵐ z, z ∈ Sᶜ := by simpa [ae_iff] using hn
    filter_upwards [(ae_ae_add_linearMap_mem_iff (LinearMap.toSpanSingleton ℝ E v)
      volume volume hm.compl).mpr h] with a ha
    filter_upwards [ha] with t ht
    exact of_not_not (fun h => ht (hs h))
  have hseg (a : E) (ha : a ∈ U) (ha' : a + v ∈ U) (h : P a) :
      dist (f (a+v)) (f a) ≤ L * ‖v‖ := by
    let c := fun t : ℝ => a + t • v
    have hm : MapsTo c (uIcc 0 1) U := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      simpa [c] using hc.add_smul_sub_mem ha ha' ht
    have hL : LipschitzWith (0 + ‖ContinuousLinearMap.toSpanSingleton ℝ v‖₊) c :=
      (LipschitzWith.const a).add (ContinuousLinearMap.toSpanSingleton ℝ v).lipschitzWith
    have hac := (hl.comp hL.lipschitzOnWith hm).absolutelyContinuousOnInterval
    have hd : ∀ᵐ t : ℝ, t ∈ uIoc 0 1 → ‖deriv (f ∘ c) t‖ ≤ L * ‖v‖ := by
      filter_upwards [h] with t ht ht'
      obtain ⟨hf,hb'⟩ := ht (hm (uIoc_subset_uIcc ht'))
      have he : HasDerivAt c v t := by
        simpa [c] using ((hasDerivAt_id' t).smul_const v).const_add a
      rw [(hf.hasFDerivAt.comp_hasDerivAt t he).deriv]
      exact hb' v
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae hd
    rw [hac.integral_deriv_eq_sub] at hi
    simpa [dist_eq_norm,c] using hi
  have hxy : x + v = y := by simp [v]
  have hxy' : x + v ∈ U := hxy.symm ▸ hy
  rw [dist_eq_norm y x]
  change dist (f y) (f x) ≤ L * ‖v‖
  by_contra! h
  have ht : ContinuousAt (fun a => a + v) x := continuousAt_id.add continuousAt_const
  have hd : ContinuousAt (fun a => dist (f (a+v)) (f a)) x :=
    ((hl.continuousOn.continuousAt (ho.mem_nhds hxy')).comp (f := fun a => a + v) ht).dist
      (hl.continuousOn.continuousAt (ho.mem_nhds hx))
  have hbad : {a | ¬P a} ∈ 𝓝 x := by
    have hh : L * ‖v‖ < dist (f (x+v)) (f x) := by rwa [hxy]
    filter_upwards [ho.mem_nhds hx,ht (ho.mem_nhds hxy'),hd (Ioi_mem_nhds hh)] with a ha ha' hlt
    exact fun hp' => not_le.mpr hlt (hseg a ha ha' hp')
  exact (volume.measure_pos_of_mem_nhds hbad).ne' (ae_iff.mp hp)
end IndexGeometry.GEO12.Terminal
end

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ContDiff
namespace IndexGeometry.GEO12.Terminal
open SupportDistribution
variable {n : ℕ} {U : Set (Domain 1 n)}

lemma cut {V : Set (Domain 1 n)} {x} (h : V ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, IsOpen W ∧ ∃ χ : Domain 1 n → ℝ, LocallyLipschitzOn U χ ∧
      (∀ z, χ z ∈ Icc 0 1) ∧ tsupport χ ⊆ V ∧ ∀ z ∈ W, χ z = 1 := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp h
  let χ := fun z => min 1 (max 0 ((r - dist z x) * (2/r)))
  refine ⟨ball x (r/2),ball_mem_nhds _ (half_pos hr),isOpen_ball,χ,?_,?_,?_,?_⟩
  · have hl := (ContinuousLinearMap.toSpanSingleton ℝ (2/r)).lipschitzWith.comp
      ((LipschitzWith.const r).sub (LipschitzWith.dist_left x))
    exact ((LipschitzWith.const 1).min
      ((LipschitzWith.const 0).max hl)).locallyLipschitz.locallyLipschitzOn
  · intro z
    exact ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
  · apply Subset.trans _ hsub
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    by_contra h
    have hn : (r - dist z x) * (2/r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp (mt mem_closedBall.mpr h)).le)
        (by positivity)
    exact hz (by simp [χ,max_eq_left hn])
  · intro z hz
    rw [mem_ball] at hz
    apply min_eq_left
    apply le_max_of_le_right
    field_simp
    linarith

def Good (U : Set (Domain 1 n)) (φ : Domain 1 n → ℝ) :=
  test U φ ∧ ∀ z ∈ U, 0 ≤ φ z

lemma glue_tests (P : (Domain 1 n → ℝ) → Prop) (hz : P 0)
    (ha : ∀ φ ψ, Good U φ → Good U ψ → P φ → P ψ → P (φ + ψ))
    (hl : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∀ φ, Good U φ → tsupport φ ⊆ V → P φ)
    (φ) (hφ : Good U φ) : P φ := by
  classical
  choose! V hv hp using hl
  choose! W hw ho χ hc hb hs h1 using fun x hx => cut (U := U) (hv x hx)
  obtain ⟨s,hsu,hcov⟩ := (show IsCompact (tsupport φ) from hφ.1.1).elim_nhds_subcover W
    (fun x hx => hw x (hφ.1.2.1 hx))
  have hu : ∀ x ∈ s, x ∈ U := fun x hx => hφ.1.2.1 (hsu x hx)
  clear hsu
  induction s using Finset.induction_on generalizing φ with
  | empty =>
    have he : φ = 0 := by
      ext z
      exact image_eq_zero_of_notMem_tsupport fun h => by simpa using hcov h
    rwa [he]
  | @insert x s hx ih =>
    have hxU := hu x (Finset.mem_insert_self ..)
    let ψ := fun z => χ x z * φ z
    let ξ := fun z => (1 - χ x z) * φ z
    have hg (u : Domain 1 n → ℝ) (hul : LocallyLipschitzOn U u) (hun : ∀ z, 0 ≤ u z) :
        Good U (fun z => u z * φ z) :=
      ⟨⟨hφ.1.1.mul_left,tsupport_mul_subset_right.trans hφ.1.2.1,
        locallyLipschitzOn_iff_restrict.mpr
          ((show ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) from
            contDiff_fst.mul contDiff_snd).locallyLipschitz.comp (hul.restrict.prodMk hφ.1.2.2.restrict))⟩,
        fun z hz => mul_nonneg (hun z) (hφ.2 z hz)⟩
    have hψ : Good U ψ := hg _ (hc x hxU) (fun z => (hb x hxU z).1)
    have hξ : Good U ξ := hg _
      ((LipschitzWith.const 1).locallyLipschitz.locallyLipschitzOn.sub (hc x hxU))
      (fun z => sub_nonneg.mpr (hb x hxU z).2)
    have he : φ = ψ + ξ := by ext z; simp only [ψ,ξ,Pi.add_apply]; ring
    rw [he]
    apply ha _ _ hψ hξ (hp x hxU ψ hψ (tsupport_mul_subset_left.trans (hs x hxU)))
    apply ih ξ hξ
    · intro z hz
      have hn : z ∉ W x := by
        intro h
        apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
        filter_upwards [(ho x hxU).mem_nhds h] with w hw'
        simp [ξ,h1 x hxU w hw']
      have h := hcov (tsupport_mul_subset_right hz)
      simpa [hn] using h
    · exact fun y hy => hu y (Finset.mem_insert_of_mem hy)
end IndexGeometry.GEO12.Terminal
end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff
namespace IndexGeometry.GEO12.Terminal
open SupportDistribution
variable {n : ℕ} {U V : Set (Domain 1 n)}

local instance chartHaar : (volume : Measure (Domain 1 n)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma inverse_patch {F : Domain 1 n → Domain 1 n} {x : Domain 1 n}
    (hu : U ∈ 𝓝 x) (hc : ContDiffAt ℝ 1 F x)
    (hb : Function.Bijective (fderiv ℝ F x)) :
    ∃ E : OpenPartialHomeomorph (Domain 1 n) (Domain 1 n),
      ⇑E = F ∧ x ∈ E.source ∧ E.source ⊆ U ∧ ∀ y ∈ E.target, ContDiffAt ℝ 1 E.symm y := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ F x)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasFDerivAt F (L : Domain 1 n →L[ℝ] Domain 1 n) x :=
    (hc.differentiableAt one_ne_zero).hasFDerivAt
  let H := hc.toOpenPartialHomeomorph F hd one_ne_zero
  have hi : ContDiffAt ℝ 1 H.symm (F x) := hc.to_localInverse hd one_ne_zero
  have h := hc.continuousAt.eventually (hi.eventually (by simp))
  obtain ⟨W,hw,ho,hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hu h)
  refine ⟨H.restrOpen W ho,rfl,⟨hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero,hx⟩,
    fun z hz => (hw hz.2).1,?_⟩
  intro y hy
  have h' : H.symm y ∈ W := ((H.restrOpen W ho).map_target hy).2
  have hi' : ContDiffAt ℝ 1 H.symm (H (H.symm y)) := (hw h').2
  rw [H.right_inv (show y ∈ H.target from hy.1)] at hi'
  exact hi'

variable (E : OpenPartialHomeomorph (Domain 1 n) (Domain 1 n))
lemma pull_ae (hi : ∀ y ∈ E.target, ContDiffAt ℝ 1 E.symm y)
    (hm : E.target ⊆ V) {P : Domain 1 n → Prop} (hp : ∀ᵐ z ∂volume.restrict V, P z) :
    ∀ᵐ z ∂volume.restrict E.source, P (E z) := by
  have h := ae_restrict_of_ae_restrict_of_subset hm hp
  rw [ae_iff,Measure.restrict_apply' E.open_target.measurableSet] at h
  rw [ae_iff,Measure.restrict_apply' E.open_source.measurableSet]
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (f := E.symm) (fun y hy => ((hi y hy.2).differentiableAt one_ne_zero).differentiableWithinAt) h)
  intro z hz
  exact ⟨E z,⟨hz.1,E.map_source hz.2⟩,E.left_inv hz.2⟩

lemma push_test (hi : ∀ y ∈ E.target, ContDiffAt ℝ 1 E.symm y)
    (hm : E.target ⊆ V) (hu : E.source ⊆ U)
    {φ : Domain 1 n → ℝ} (hp : Good U φ) (hs : tsupport φ ⊆ E.source) :
    ∃ ψ, Good V ψ ∧ tsupport ψ ⊆ E.target ∧ EqOn (ψ ∘ E) φ E.source := by
  let ψ := E.target.indicator (φ ∘ E.symm)
  have hk := (show IsCompact (tsupport φ) from hp.1.1).image_of_continuousOn
    (E.continuousOn.mono hs)
  have hsub : tsupport ψ ⊆ E '' tsupport φ := by
    apply closure_minimal _ hk.isClosed
    intro z hz
    by_cases h : z ∈ E.target
    · refine ⟨E.symm z,subset_tsupport φ ?_,E.right_inv h⟩
      simpa only [ψ,Function.mem_support,indicator_of_mem h,Function.comp_apply] using hz
    · exact (hz (indicator_of_notMem h _)).elim
  have htar : tsupport ψ ⊆ E.target := hsub.trans (image_subset_iff.mpr (hs.trans E.mapsTo))
  refine ⟨ψ,⟨⟨hk.of_isClosed_subset (isClosed_tsupport _) hsub,htar.trans hm,?_⟩,?_⟩,htar,?_⟩
  · intro y hy
    by_cases h : y ∈ E.target
    · obtain ⟨K,W,hW,hK⟩ := (hi y h).exists_lipschitzOnWith
      obtain ⟨L,S,hS,hL⟩ := hp.1.2.2 (hu (E.map_target h))
      have hn : U ∈ 𝓝 (E.symm y) := mem_of_superset
        (E.open_source.mem_nhds (E.map_target h)) hu
      rw [nhdsWithin_eq_nhds.mpr hn] at hS
      let R := E.target ∩ W ∩ E.symm ⁻¹' S
      have hR : R ∈ 𝓝 y := inter_mem (inter_mem (E.open_target.mem_nhds h) hW)
        ((hi y h).continuousAt hS)
      refine ⟨L * K,R,mem_nhdsWithin_of_mem_nhds hR,?_⟩
      intro x hx z hz
      dsimp only [ψ]
      rw [indicator_of_mem hx.1.1,indicator_of_mem hz.1.1]
      exact (hL.comp (hK.mono (show R ⊆ W from fun _ h => h.1.2))
        (fun _ h => h.2)) hx hz
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@htar y) h)
      refine ⟨0,{z | ψ z = 0},mem_nhdsWithin_of_mem_nhds hz,?_⟩
      intro x hx z hz'
      rw [show ψ x = 0 from hx,show ψ z = 0 from hz',edist_self]
      exact bot_le
  · intro y _
    by_cases h : y ∈ E.target
    · rw [show ψ y = φ (E.symm y) from indicator_of_mem h _]
      exact hp.2 _ (hu (E.map_target h))
    · exact le_of_eq (indicator_of_notMem h _).symm
  intro z hz
  simp only [ψ,Function.comp_apply,indicator_of_mem (E.map_source hz),E.left_inv hz]

lemma pull_integral {F H : Domain 1 n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hd : DifferentiableOn ℝ E E.source)
    (hi : IntegrableOn H E.target) (hn : 0 ≤ ∫ y in E.target, H y)
    (he : F =ᵐ[volume.restrict E.source] fun z =>
      c * (|(fderiv ℝ E z).det| * H (E z))) :
    IntegrableOn F E.source ∧ 0 ≤ ∫ z in E.source, F z := by
  have h (z) (hz : z ∈ E.source) := ((hd z hz).differentiableAt
    (E.open_source.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt (s := E.source)
  rw [← E.image_source_eq_target] at hi hn
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume E.open_source.measurableSet
    h E.injOn] at hi
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume E.open_source.measurableSet
    h E.injOn] at hn
  refine ⟨(hi.const_mul c).congr he.symm,?_⟩
  rw [integral_congr_ae he, integral_const_mul]
  exact mul_nonneg hc hn
end IndexGeometry.GEO12.Terminal
end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff Matrix Manifold
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
namespace IndexGeometry.GEO12.Terminal
open SupportDistribution OrdinaryChartCalculus
section Change
variable {n : ℕ} {T r : ℝ} {H : V n → V n} {z : Z n}

def comparison (T r : ℝ) (H : V n → V n) : Z n → Z n :=
  Prod.map (fun s => (fun _ => T) + r⁻¹ • s) H

lemma comparison_time (T r : ℝ) (H : V n → V n) (z : Z n) :
    (comparison T r H z).1 0 = T + z.1 0 / r := by
  simp [comparison,div_eq_mul_inv,mul_comm]

def jac (H : V n → V n) (x : V n) :=
  LinearMap.toMatrix' (fderiv ℝ H x).toLinearMap

lemma jac_unit (hi : Function.Bijective (fderiv ℝ H z.2)) : IsUnit (jac H z.2).det := by
  unfold jac
  rw [LinearMap.det_toMatrix']
  exact LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).mpr
    (LinearMap.ker_eq_bot.mpr hi.1))

lemma comparison_diff (hd : ContDiffAt ℝ ∞ H z.2) (T r : ℝ) :
    ContDiffAt ℝ ∞ (comparison T r H) z := by
  have h : ContDiffAt ℝ ∞ (fun s : Z n => (fun _ : Fin 1 => T) + r⁻¹ • s.1) z := by fun_prop
  exact h.prodMk (hd.comp z contDiffAt_snd)

lemma comparison_det (hd : ContDiffAt ℝ ∞ H z.2) (T r : ℝ) :
    (fderiv ℝ (comparison T r H) z).det = r⁻¹ * (jac H z.2).det := by
  have h : HasFDerivAt (fun s : V 1 => (fun _ : Fin 1 => T) + r⁻¹ • s)
      (r⁻¹ • ContinuousLinearMap.id ℝ (V 1)) z.1 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (x := z.1)).const_smul r⁻¹).const_add _
  rw [comparison,(h.prodMap z (hd.differentiableAt (by simp)).hasFDerivAt).fderiv]
  change LinearMap.det (LinearMap.prodMap (r⁻¹ • LinearMap.id : V 1 →ₗ[ℝ] V 1)
    (fderiv ℝ H z.2).toLinearMap) = _
  rw [LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_id,jac,LinearMap.det_toMatrix']
  simp [V]

lemma comparison_bijective (hr : 0 < r) (hd : ContDiffAt ℝ ∞ H z.2)
    (hi : Function.Bijective (fderiv ℝ H z.2)) (T : ℝ) :
    Function.Bijective (fderiv ℝ (comparison T r H) z) := by
  have hu : IsUnit (fderiv ℝ (comparison T r H) z).det := by
    rw [comparison_det hd]
    exact (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).mul (jac_unit hi)
  let L := (fderiv ℝ (comparison T r H) z).toLinearMap
  have hL := LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot L).mp
    ((LinearMap.isUnit_iff_isUnit_det L).mpr hu))
  exact ⟨hL,LinearMap.injective_iff_surjective.mp hL⟩

lemma density_change (hr : 0 < r) (hd : ContDiffAt ℝ ∞ H z.2)
    {G g : MetricField 1 n}
    (he : G z = r • ((jac H z.2)ᵀ * g (comparison T r H z) * jac H z.2)) :
    SupportDistribution.density G z =
      Real.sqrt (r^n) * r * |(fderiv ℝ (comparison T r H) z).det| *
        SupportDistribution.density g (comparison T r H z) := by
  unfold SupportDistribution.density
  rw [he,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    Fintype.card_fin,comparison_det hd,abs_mul,abs_inv,abs_of_pos hr]
  rw [show (jac H z.2).det * (g (comparison T r H z)).det * (jac H z.2).det =
    (jac H z.2).det ^ 2 * (g (comparison T r H z)).det by ring]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  field_simp

lemma matrix_cancel {J A : Matrix (Fin n) (Fin n) ℝ} (hr : 0 < r)
    (hj : IsUnit J.det) (ha : A.PosDef) (u v : V n) :
    (Jᵀ *ᵥ u) ⬝ᵥ ((r • (Jᵀ * A * J))⁻¹ *ᵥ (Jᵀ *ᵥ v)) =
      (u ⬝ᵥ (A⁻¹ *ᵥ v)) / r := by
  let := invertibleOfNonzero hr.ne'
  have hu : IsUnit (Jᵀ * A * J).det := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact (hj.mul (isUnit_iff_ne_zero.mpr ha.det_pos.ne')).mul hj
  rw [Matrix.inv_smul _ r hu,invOf_eq_inv,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,← div_eq_inv_mul]
  have ht : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ht,
    Matrix.mul_one,Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hj,Matrix.one_mul]

lemma chain_dx (hd : ContDiffAt ℝ ∞ H z.2) {f u : Z n → ℝ}
    (hf : DifferentiableAt ℝ f (comparison T r H z))
    (he : u =ᶠ[𝓝 z] f ∘ comparison T r H) :
    dx (slice u z.1) z.2 = (jac H z.2)ᵀ *ᵥ dx (slice f (comparison T r H z).1) (H z.2) := by
  let s := (comparison T r H z).1
  have ha : DifferentiableAt ℝ (slice f s) (H z.2) :=
    hf.comp (f := fun y => (s,y)) (H z.2) ((differentiableAt_const _).prodMk differentiableAt_id)
  have h : slice u z.1 =ᶠ[𝓝 z.2] (slice f s ∘ H) :=
    he.comp_tendsto (g := fun y => (z.1,y)) (continuous_const.prodMk continuous_id).continuousAt
  funext i
  unfold dx
  rw [h.fderiv_eq, fderiv_comp _ ha (hd.differentiableAt (by simp))]
  let v := fderiv ℝ H z.2 (e i)
  have hv : ∑ j, v j • e j = v := by
    simpa only [Pi.basisFun_apply,Pi.basisFun_repr,e] using (Pi.basisFun ℝ (Fin n)).sum_repr v
  change fderiv ℝ (slice f s) (H z.2) v = _
  conv_lhs => rw [← hv]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,jac,LinearMap.toMatrix'_apply,
    map_sum,map_smul,smul_eq_mul]
  rfl

lemma pair_dot (g : MetricField 1 n) (f h : Z n → ℝ) (z : Z n) :
    SupportDistribution.pairing g f h z =
      dx (slice f z.1) z.2 ⬝ᵥ ((g z)⁻¹ *ᵥ dx (slice h z.1) z.2) := by
  simp only [SupportDistribution.pairing,Matrix.mulVec,dotProduct,Finset.mul_sum,
    ← mul_assoc,mul_comm (dx _ _ _) ((g z)⁻¹ _ _)]

lemma comparison_pair (hr : 0 < r) (hd : ContDiffAt ℝ ∞ H z.2)
    (hi : Function.Bijective (fderiv ℝ H z.2))
    {G g : MetricField 1 n} (hp : (g (comparison T r H z)).PosDef)
    (he : G z = r • ((jac H z.2)ᵀ * g (comparison T r H z) * jac H z.2))
    {f h u v : Z n → ℝ} (hf : DifferentiableAt ℝ f (comparison T r H z))
    (hh : DifferentiableAt ℝ h (comparison T r H z))
    (hu : u =ᶠ[𝓝 z] f ∘ comparison T r H) (hv : v =ᶠ[𝓝 z] h ∘ comparison T r H) :
    SupportDistribution.pairing G u v z =
      SupportDistribution.pairing g f h (comparison T r H z) / r := by
  rw [pair_dot,pair_dot,chain_dx hd hf hu,chain_dx hd hh hv,he]
  exact matrix_cancel hr (jac_unit hi) hp _ _
end Change
end IndexGeometry.GEO12.Terminal
end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff Matrix Manifold
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
namespace IndexGeometry.GEO12.Terminal
open SupportDistribution OrdinaryChartCalculus
section TraceChange
variable {n : ℕ} {T r : ℝ} {H : V n → V n} {z : Z n}
  {U V' : Set (Z n)} {G g : MetricField 1 n} {S R t f u φ : Z n → ℝ}

def tested (G : MetricField 1 n) (R t f φ : Z n → ℝ) :=
  Integrable (traceTerm G R t f φ) ∧ 0 ≤ ∫ z, traceTerm G R t f φ z

lemma trace_off (G : MetricField 1 n) (R t f : Z n → ℝ) {z : Z n} (h : z ∉ tsupport φ) :
    traceTerm G R t f φ z = 0 := by
  have h' : slice φ z.1 =ᶠ[𝓝 z.2] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto (g := fun y => (z.1,y))
      (continuous_const.prodMk continuous_id).continuousAt
  simp [traceTerm,image_eq_zero_of_notMem_tsupport h,SupportDistribution.pairing,dx,h'.fderiv_eq]

lemma tested_iff (hs : tsupport φ ⊆ U) :
    tested G R t f φ ↔ IntegrableOn (traceTerm G R t f φ) U ∧
      0 ≤ ∫ z in U, traceTerm G R t f φ z := by
  have hout : ∀ z ∉ U, traceTerm G R t f φ z = 0 :=
    fun z hz => trace_off _ _ _ _ (mt (@hs z) hz)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  exact ⟨fun h => ⟨h.1.integrableOn,h.2⟩,
    fun h => ⟨h.1.integrable_of_forall_notMem_eq_zero hout,h.2⟩⟩

lemma chart_local (ho : IsOpen U)
    (diff : ∀ {W : Set (Z n)} {v : Z n → ℝ}, IsOpen W → LocallyLipschitzOn W v →
      ∀ᵐ z ∂volume.restrict W, DifferentiableAt ℝ v z)
    (hl : ∀ x ∈ U, ∃ W ∈ 𝓝 x, ∀ φ, Good U φ → tsupport φ ⊆ W → tested G R t f φ) :
    ChartTrace U G R t f := by
  intro φ hφ hp
  apply (tested_iff (Subset.refl (tsupport φ))).mp
  refine glue_tests (tested G R t f) ?_ ?_ hl φ ⟨hφ,hp⟩
  · have he : traceTerm G R t f 0 = 0 := by
      ext z
      exact trace_off _ _ _ _ (by simp)
    simp [tested,he]
  intro v w hv hw h1 h2
  have ha : traceTerm G R t f (v + w) =ᵐ[volume] traceTerm G R t f v + traceTerm G R t f w := by
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp (diff ho hv.1.2.2),
      (ae_restrict_iff' ho.measurableSet).mp (diff ho hw.1.2.2)] with z hz hz'
    by_cases hu : z ∈ U
    · have hslice (a : Z n → ℝ) (hd : DifferentiableAt ℝ a z) :
          DifferentiableAt ℝ (slice a z.1) z.2 :=
        hd.comp (f := fun y => (z.1,y)) z.2 ((differentiableAt_const _).prodMk differentiableAt_id)
      have eq : SupportDistribution.pairing G f (v+w) z =
          SupportDistribution.pairing G f v z + SupportDistribution.pairing G f w z := by
        have he : slice (v+w) z.1 = slice v z.1 + slice w z.1 := rfl
        simp only [SupportDistribution.pairing,dx,he,fderiv_add (hslice v (hz hu))
          (hslice w (hz' hu)),add_apply,mul_add,Finset.sum_add_distrib]
      simp only [traceTerm,eq,Pi.add_apply]
      ring
    · have hnv := mt (@hv.1.2.1 z) hu
      have hnw := mt (@hw.1.2.1 z) hu
      have hn : z ∉ tsupport (v+w) := notMem_tsupport_iff_eventuallyEq.mpr (by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnv,
          notMem_tsupport_iff_eventuallyEq.mp hnw] with y hy hy'
        simp [hy,hy'])
      rw [Pi.add_apply,trace_off _ _ _ _ hn,trace_off _ _ _ _ hnv,trace_off _ _ _ _ hnw,add_zero]
  refine ⟨(h1.1.add h2.1).congr ha.symm,?_⟩
  rw [integral_congr_ae ha,integral_add' h1.1 h2.1]
  exact add_nonneg h1.2 h2.2

lemma chart_transport (hr : 0 < r)
    (diff : ∀ {W : Set (Z n)} {v : Z n → ℝ}, IsOpen W → LocallyLipschitzOn W v →
      ∀ᵐ z ∂volume.restrict W, DifferentiableAt ℝ v z)
    (E : OpenPartialHomeomorph (Z n) (Z n)) (he : ⇑E = comparison T r H)
    (hinv : ∀ y ∈ E.target, ContDiffAt ℝ 1 E.symm y)
    (hu : E.source ⊆ U) (hv : E.target ⊆ V') (ho : IsOpen V')
    (hd : ∀ z ∈ E.source, ContDiffAt ℝ ∞ H z.2)
    (hi : ∀ z ∈ E.source, Function.Bijective (fderiv ℝ H z.2))
    (hpos : ∀ y ∈ V', (g y).PosDef)
    (hG : ∀ z ∈ E.source, G z = r • ((jac H z.2)ᵀ * g (E z) * jac H z.2))
    (htime : ∀ z ∈ E.source, 0 < tau z)
    (hR : ∀ z ∈ E.source, S z = R (E z) / r)
    (hf : LocallyLipschitzOn V' f) (hu' : EqOn u (f ∘ E) E.source)
    (htr : ChartTrace V' g R (delay n T) f)
    (hp : Good U φ) (hs : tsupport φ ⊆ E.source) : tested G S tau u φ := by
  obtain ⟨ψ,hψ,hsub,hψe⟩ := push_test E hinv hv hu hp hs
  have h0 : tested g R (delay n T) f ψ :=
    (tested_iff (Subset.refl _)).mpr (htr ψ hψ.1 hψ.2)
  obtain ⟨h1,h2⟩ := (tested_iff hsub).mp h0
  apply (tested_iff hs).mpr
  refine pull_integral E (c := Real.sqrt (r^n)) (Real.sqrt_nonneg _) ?_ h1 h2 ?_
  · intro z hz
    rw [he]
    exact ((comparison_diff (hd z hz) T r).differentiableAt (by simp)).differentiableWithinAt
  filter_upwards [ae_restrict_mem E.open_source.measurableSet,
    pull_ae E hinv hv (diff ho hf), pull_ae E hinv hv (diff ho hψ.1.2.2)] with z hz hdf hdψ
  have hu1 : u =ᶠ[𝓝 z] f ∘ E := Filter.mem_of_superset (E.open_source.mem_nhds hz) fun w hw => hu' hw
  have hφ1 : φ =ᶠ[𝓝 z] ψ ∘ E := Filter.mem_of_superset (E.open_source.mem_nhds hz) fun w hw => (hψe hw).symm
  have hτ : delay n T (E z) = tau z / r := by rw [he,delay,comparison_time,tau]; ring
  have hp' := hpos _ (hv (E.map_source hz))
  have hg' := hG z hz
  have hr' := hR z hz
  rw [he] at hdf hdψ hu1 hφ1 hτ hp' hg' hr' ⊢
  have hq := comparison_pair hr (hd z hz) (hi z hz) hp' hg' hdf hdf hu1 hu1
  have hm := comparison_pair hr (hd z hz) (hi z hz) hp' hg' hdf hdψ hu1 hφ1
  have ht := htime z hz
  unfold traceTerm
  rw [hq,hm,hr',density_change hr (hd z hz) hg',hu1.self_of_nhds,hφ1.self_of_nhds,hτ]
  simp only [Function.comp_apply]
  field_simp
end TraceChange
end IndexGeometry.GEO12.Terminal
end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff Matrix Manifold
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
namespace IndexGeometry.GEO12.Terminal
open SupportDistribution OrdinaryChartCalculus
section GeometryChange
variable {M : Manifold} {p a : M} {g : ℝ → RiemannianMetric M}
    {T r C : ℝ} {e : Model M → M} {U : Set (Z M.dim)} {z : Z M.dim}

def coordMap (a : M) (e : Model M → M) := (extChartAt M.model a) ∘ e

structure ComparisonData (p : M) (T r : ℝ) (e : Model M → M) (U : Set (Z M.dim)) : Prop where
  isOpen : IsOpen U
  scale : 0 < r
  neg : ∀ z ∈ U, 0 < tau z
  time : ∀ z ∈ U, 0 < T + z.1 0 / r
  maps : ∀ z ∈ U, e z.2 ∈ connectedComponent p
  smooth : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ e z.2
  bij : ∀ z ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, Model M) M.model e z.2)

variable (d : ComparisonData p T r e U)
include d

lemma coord_properties (hz : z ∈ U) (ha : e z.2 ∈ (extChartAt M.model a).source) :
    ContDiffAt ℝ ∞ (coordMap a e) z.2 ∧ Function.Bijective (fderiv ℝ (coordMap a e) z.2) ∧
    fderiv ℝ (coordMap a e) z.2 =
      (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) (e z.2)).comp
        (mfderiv 𝓘(ℝ, Model M) M.model e z.2) := by
  have hc : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model a) (e z.2) :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source M.model])
  have he := mfderiv_comp z.2 (hc.mdifferentiableAt (by simp))
    ((d.smooth z hz).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  refine ⟨contMDiffAt_iff_contDiffAt.mp (hc.comp _ (d.smooth z hz)),?_,he⟩
  have eq : fderiv ℝ (coordMap a e) z.2 = (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) (e z.2)).comp (mfderiv 𝓘(ℝ, Model M) M.model e z.2) := he
  rw [eq]
  exact (isInvertible_mfderiv_extChartAt ha).bijective.comp (d.bij z hz)

lemma metric_change (g : ℝ → RiemannianMetric M) (hz : z ∈ U)
    (ha : e z.2 ∈ (extChartAt M.model a).source) :
    let H := coordMap a e
    scaledMetric g T r e z =
      r • ((jac H z.2)ᵀ * field g a (comparison T r H z) * jac H z.2) := by
  intro H
  let L := mfderiv 𝓘(ℝ, Model M) M.model e z.2
  have hs (i : Fin M.dim) : ∑ j, jac H z.2 j i • coordField a j (e z.2) =
      L (SupportDistribution.e i) := by
    simp only [jac,LinearMap.toMatrix'_apply,H,(coord_properties d hz ha).2.2]
    exact TensorCalculus.coframe_span ha _
  let k := g (T + z.1 0 / r)
  have he : field g a (comparison T r H z) =
      Matrix.of (fun i j => k.g (e z.2) (coordField a i (e z.2)) (coordField a j (e z.2))) := by
    unfold field
    rw [comparison_time]
    have he : (extChartAt M.model a).symm (comparison T r H z).2 = e z.2 :=
      (extChartAt M.model a).left_inv ha
    generalize (extChartAt M.model a).symm (comparison T r H z).2 = y at he ⊢
    subst y
    rfl
  rw [he]
  ext i j
  change r * k.g (e z.2) (L (SupportDistribution.e i)) (L (SupportDistribution.e j)) = _
  rw [← hs i,← hs j]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Matrix.smul_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma comparison_patch (hz : z ∈ U) :
    ∃ (a : M) (E : OpenPartialHomeomorph (Z M.dim) (Z M.dim)),
      ⇑E = comparison T r (coordMap a e) ∧ z ∈ E.source ∧ E.source ⊆ U ∧
      (∀ w ∈ E.source, e w.2 ∈ (extChartAt M.model a).source) ∧
      (∀ y ∈ E.target, ContDiffAt ℝ 1 E.symm y) ∧ E.target ⊆ patch p a T := by
  let a := e z.2
  let S := {w : Z M.dim | e w.2 ∈ (extChartAt M.model a).source}
  have ha : e z.2 ∈ (extChartAt M.model a).source := mem_extChartAt_source a
  have hs : S ∈ 𝓝 z := ((d.smooth z hz).continuousAt.comp
    (f := Prod.snd) continuousAt_snd) ((isOpen_extChartAt_source a).mem_nhds ha)
  obtain ⟨hd,hb,_⟩ := coord_properties d hz ha
  obtain ⟨E,he,hez,hu,hi⟩ := inverse_patch (inter_mem (d.isOpen.mem_nhds hz) hs)
    ((comparison_diff hd T r).of_le (by simp)) (comparison_bijective d.scale hd hb T)
  refine ⟨a,E,he,hez,hu.trans inter_subset_left,fun _ h => (hu h).2,hi,?_⟩
  rw [← E.image_source_eq_target,he]
  rintro _ ⟨w,hw,rfl⟩
  have h := (hu hw).1
  have ht : w.1 0 < 0 := neg_pos.mp (d.neg w h)
  refine ⟨?_,(extChartAt M.model a).map_source (hu hw).2,?_⟩
  · change (comparison T r (coordMap a e) w).1 0 ∈ Ioo 0 T
    rw [comparison_time]
    exact ⟨d.time w h, add_lt_of_neg_right _ (div_neg_of_neg_of_pos ht d.scale)⟩
  change (extChartAt M.model a).symm (extChartAt M.model a (e w.2)) ∈ connectedComponent p
  rw [(extChartAt M.model a).left_inv (hu hw).2]
  exact d.maps w h
end GeometryChange
end IndexGeometry.GEO12.Terminal
end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff Matrix Manifold
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
namespace IndexGeometry.GEO12.Terminal
open SupportDistribution OrdinaryChartCalculus
section GeometryChange
variable {M : Manifold} {p a : M} {g : ℝ → RiemannianMetric M}
    {T r C : ℝ} {e : Model M → M} {U : Set (Z M.dim)} {z : Z M.dim}
variable (d : ComparisonData p T r e U)
include d
lemma lift_change (l : ℝ → M → ℝ) (hz : z ∈ U)
    (ha : e z.2 ∈ (extChartAt M.model a).source) :
    rescale T r e l z = lift a l (comparison T r (coordMap a e) z) := by
  rw [lift,comparison_time]
  exact congrArg (l _) ((extChartAt M.model a).left_inv ha).symm

lemma rescale_lip {l : ℝ → M → ℝ}
    (hl : ∀ a, LocallyLipschitzOn (patch p a T) (lift a l)) :
    LocallyLipschitzOn U (rescale T r e l) := by
  intro z hz
  obtain ⟨a,E,he,hzE,hu,ha,hi,hv⟩ := comparison_patch d hz
  have hd : ContDiffAt ℝ 1 E z := by
    rw [he]
    exact (comparison_diff (coord_properties d hz (ha z hzE)).1 T r).of_le (by simp)
  obtain ⟨K,W,hW,hK⟩ := hd.exists_lipschitzOnWith
  obtain ⟨L,S,hS,hL⟩ := hl a (hv (E.map_source hzE))
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (E.open_target.mem_nhds (E.map_source hzE)) hv)] at hS
  have hR := inter_mem (inter_mem (E.open_source.mem_nhds hzE) hW) (hd.continuousAt hS)
  refine ⟨L * K,_,mem_nhdsWithin_of_mem_nhds hR,?_⟩
  intro x hx y hy
  rw [lift_change d l (hu hx.1.1) (ha x hx.1.1),lift_change d l (hu hy.1.1) (ha y hy.1.1),← he]
  exact (hL hx.2 hy.2).trans (by rw [ENNReal.coe_mul,mul_assoc]; exact mul_le_mul_right (hK hx.1.2 hy.1.2) _)

lemma rescale_trace {l : ℝ → M → ℝ}
    (hl : ∀ a, LocallyLipschitzOn (patch p a T) (lift a l))
    (hg : ∀ a, Regular (patch p a T) (field g a))
    (ht : ∀ a, ChartTrace (patch p a T) (field g a) (curvature g a) (delay M.dim T) (lift a l)) :
    ChartTrace U (scaledMetric g T r e)
      (fun z => scalar (g (T + z.1 0 / r)) (e z.2) / r) tau (rescale T r e l) := by
  apply chart_local d.isOpen (fun ho hv => ae_diff ho hv)
  intro z hz
  obtain ⟨a,E,he,hzE,hu,ha,hi,hv⟩ := comparison_patch d hz
  refine ⟨_,E.open_source.mem_nhds hzE,fun φ hp hs =>
    chart_transport d.scale (fun ho hv => ae_diff ho hv) E he hi hu hv (hg a).1
      (fun w hw => (coord_properties d (hu hw) (ha w hw)).1)
      (fun w hw => (coord_properties d (hu hw) (ha w hw)).2.1)
      (hg a).2.1 ?_ (fun w hw => d.neg w (hu hw)) ?_ (hl a) ?_ (ht a) hp hs⟩
  · intro w hw
    rw [he]
    exact metric_change d g (hu hw) (ha w hw)
  · intro w hw
    rw [he]
    exact congrArg (· / r) (lift_change d (fun t y => scalar (g t) y) (hu hw) (ha w hw))
  intro w hw
  rw [Function.comp_apply,he]
  exact lift_change d l (hu hw) (ha w hw)

lemma rescale_regular (hg : ∀ a, Regular (patch p a T) (field g a)) :
    Regular U (scaledMetric g T r e) := by
  refine ⟨d.isOpen,?_,?_⟩
  · intro z hz
    obtain ⟨a,E,he,hzE,hu,ha,hi,hv⟩ := comparison_patch d hz
    have hp := (hg a).2.1 _ (hv (E.map_source hzE))
    rw [he] at hp
    rw [metric_change d g hz (ha z hzE)]
    have hin : Function.Injective (jac (coordMap a e) z.2).mulVec := by
      intro x y h
      apply (coord_properties d hz (ha z hzE)).2.1.1
      simpa [jac,LinearMap.toMatrix'_mulVec] using h
    simpa using (hp.conjTranspose_mul_mul_same hin).smul d.scale
  intro i j z hz
  obtain ⟨a,E,he,hzE,hu,ha,hi,hv⟩ := comparison_patch d hz
  let H := coordMap a e
  have hd : ContDiffAt ℝ ∞ H z.2 := (coord_properties d hz (ha z hzE)).1
  have hm := hv (E.map_source hzE)
  rw [he] at hm
  have hj (i j : Fin M.dim) : ContDiffAt ℝ ∞ (fun w : Z M.dim => jac H w.2 i j) z := by
    simp only [jac,LinearMap.toMatrix'_apply]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M.dim => ℝ) i).contDiff.contDiffAt.comp z
      (((hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).comp z contDiffAt_snd)
  have hc (i j : Fin M.dim) : ContDiffAt ℝ ∞
      (fun w => field g a (comparison T r H w) i j) z :=
    (( (hg a).2.2 i j).contDiffAt ((hg a).1.mem_nhds hm)).comp z (comparison_diff hd T r)
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.congr_of_eventuallyEq (f := fun w =>
      (r • ((jac H w.2)ᵀ * field g a (comparison T r H w) * jac H w.2)) i j)
  · simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
    exact contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun b _ => (hj b i).mul (hc b k)).mul (hj k j))
  filter_upwards [E.open_source.mem_nhds hzE] with w hw
  simp only [metric_change d g (hu hw) (ha w hw), H]
end GeometryChange
end IndexGeometry.GEO12.Terminal
end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff Matrix Manifold
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
namespace IndexGeometry.GEO12.Terminal
open SupportDistribution Matrix
section Bounds
variable {n : ℕ} {z : Z n} {f : Z n → ℝ}
lemma component_bound {G : Matrix (Fin n) (Fin n) ℝ} (hg : G.PosDef) (u : V n) (i : Fin n) :
    |u i| ≤ (u ⬝ᵥ (G⁻¹ *ᵥ u) + G i i) / 2 := by
  let x := G⁻¹ *ᵥ u
  have he : G *ᵥ x = u := by
    rw [show x = G⁻¹ *ᵥ u from rfl,mulVec_mulVec,mul_nonsing_inv G hg.det_pos.ne'.isUnit,one_mulVec]
  have hs : Gᵀ = G := by simpa using hg.isHermitian.eq
  have h1 : x ⬝ᵥ (G *ᵥ e i) = u i := by
    rw [dotProduct_mulVec,← mulVec_transpose,hs,he]
    simp [e]
  have h2 : e i ⬝ᵥ (G *ᵥ e i) = G i i := by simp [e]
  have h3 : e i ⬝ᵥ u = u i := by simp [e]
  have h4 := hg.posSemidef.dotProduct_mulVec_nonneg (x + e i)
  have h5 := hg.posSemidef.dotProduct_mulVec_nonneg (x - e i)
  simp only [star_trivial,mulVec_add,mulVec_sub,he,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,h1,h2,h3] at h4 h5
  change |u i| ≤ (u ⬝ᵥ x + G i i) / 2
  rw [dotProduct_comm u x,abs_le]
  constructor <;> linarith

lemma derivative_bound (hd : DifferentiableAt ℝ f z) (v : Z n) :
    ‖fderiv ℝ f z v‖ ≤ (|dt f z| + ∑ i, |dx (slice f z.1) z.2 i|) * ‖v‖ := by
  let L := fderiv ℝ f z
  have he : v = v.1 0 • ((1,0) : Z n) + ∑ i, v.2 i • ((0,e i) : Z n) := by
    ext j
    · simp [Prod.fst_sum,Subsingleton.elim j 0]
    · simp [Prod.snd_sum,Finset.sum_apply,e,Pi.single_apply]
  have hv : L v = v.1 0 • L (1,0) + ∑ i, v.2 i • L (0,e i) := by
    conv => lhs; rw [he]
    simp only [map_add,map_sum,map_smul]
  simp only [time_fderiv hd,dx_slice hd,← Real.norm_eq_abs,← show L = fderiv ℝ f z from rfl]
  rw [hv,add_mul,Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)))
  · rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans (norm_fst_le v)) (norm_nonneg _)
  · rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans (norm_snd_le v)) (norm_nonneg _)
end Bounds
end IndexGeometry.GEO12.Terminal
end
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff Matrix Manifold
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
namespace IndexGeometry.GEO12.Terminal
open SupportDistribution OrdinaryChartCalculus StrongGradient
section Uniform
variable {n : ℕ} {U K : Set (Z n)} {F R B : ℕ → Z n → ℝ} {f r b : Z n → ℝ}
    {G : ℕ → MetricField 1 n} {g : MetricField 1 n}

lemma eventual_bound (hk : IsCompact K) (hf : TendstoUniformlyOn F f atTop K)
    (hc : ContinuousOn f K) : ∃ C, ∀ᶠ i in atTop, ∀ z ∈ K, |F i z| ≤ C := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨C+1,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf 1 one_pos] with i hi z hz
  have h := hi z hz
  rw [Real.dist_eq,abs_lt] at h
  have h' := hC z hz
  rw [Real.norm_eq_abs,abs_le] at h'
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 650000 in
lemma uniform_lip (hg : Regular U g) (hG : ∀ k, Regular U (G k))
    (hm : ∀ i j, CompactLimit U (fun k z => G k z i j) (fun z => g z i j))
    (hr : CompactLimit U R r) (hrc : ContinuousOn r U)
    (ht : ∀ z ∈ U, 0 < tau z)
    (hl : ∀ i, LocallyLipschitzOn U (F i)) (hf : CompactLimit U F f)
    (hb : ContinuousOn b U)
    (hB : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ i in atTop, ∀ z ∈ K, B i z ≤ b z)
    (he : ∀ i, ∀ᵐ z ∂volume.restrict U,
      dt (F i) z = (SupportDistribution.pairing (G i) (F i) (F i) z - R i z + F i z / tau z) / 2 ∧
      Real.sqrt (SupportDistribution.pairing (G i) (F i) (F i) z) ≤ B i z) :
    common U F := by
  apply common_of_local hf
  intro x hx
  obtain ⟨δ,hδ,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hg.1.mem_nhds hx)
  let K := Metric.closedBall x δ
  let W := Metric.ball x δ
  have hk : IsCompact K := isCompact_closedBall _ _
  have hw : W ⊆ K := Metric.ball_subset_closedBall
  have hc := (hf K hk hu).continuousOn (Eventually.of_forall fun i =>
    (hl i).continuousOn.mono hu).frequently
  obtain ⟨C,hC⟩ := eventual_bound hk (hf K hk hu) hc
  obtain ⟨D,hD⟩ := eventual_bound hk (hr K hk hu) (hrc.mono hu)
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (hb.mono hu)
  have hτ : ContinuousOn (fun z => (tau z)⁻¹) U :=
    (show ContinuousOn tau U by unfold tau; fun_prop).inv₀ (fun z hz => (ht z hz).ne')
  obtain ⟨E,hE⟩ := hk.exists_bound_of_continuousOn (hτ.mono hu)
  choose H hH using fun j => eventual_bound hk (hm j j K hk hu) ((hg.2.2 j j).continuousOn.mono hu)
  let L := (A^2 + D + C*E)/2 + ∑ j, (A^2 + H j)/2
  choose J hJ using fun i => LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk ((hl i).mono hu)
  have : (volume : Measure (Z n)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hL : ∀ᶠ i in atTop, LipschitzOnWith L.toNNReal (F i) W := by
    filter_upwards [hC,hD,eventually_all.mpr hH,hB K hk hu] with i hci hdi hhi hbi
    apply chord_bound Metric.isOpen_ball (convex_ball _ _) ((hJ i).mono hw)
    filter_upwards [ae_restrict_mem (show MeasurableSet W from Metric.isOpen_ball.measurableSet),
      ae_restrict_of_ae_restrict_of_subset (hw.trans hu) (he i),
      ae_restrict_of_ae_restrict_of_subset (hw.trans hu) (ae_diff hg.1 (hl i))] with z hz heq hd
    have hzk := hw hz
    have hp := (hG i).2.1 z (hu hzk)
    let q := SupportDistribution.pairing (G i) (F i) (F i) z
    have hq : 0 ≤ q := by
      unfold q
      rw [pair_dot]
      simpa using hp.inv.posSemidef.dotProduct_mulVec_nonneg (dx (slice (F i) z.1) z.2)
    have hq' : q ≤ A^2 := by
      have h : Real.sqrt q ≤ A := heq.2.trans ((hbi z hzk).trans
        ((le_abs_self _).trans (by simpa using hA z hzk)))
      exact (Real.sq_sqrt hq).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
    refine ⟨hd,fun v => (derivative_bound hd v).trans
      (mul_le_mul_of_nonneg_right (le_trans ?_ (Real.le_coe_toNNReal L)) (norm_nonneg _))⟩
    apply add_le_add
    · rw [heq.1,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply (abs_add_le _ _).trans
      apply add_le_add
      · exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hq).le.trans hq') (hdi z hzk))
      rw [div_eq_mul_inv,abs_mul]
      exact mul_le_mul (hci z hzk) (by simpa using hE z hzk) (abs_nonneg _)
        ((abs_nonneg _).trans (hci z hzk))
    apply Finset.sum_le_sum
    intro j _
    refine (component_bound hp _ j).trans (div_le_div_of_nonneg_right (add_le_add ?_
      ((le_abs_self _).trans (hhi j z hzk))) (by norm_num))
    rw [← pair_dot]
    exact hq'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hL
  refine ⟨W,Metric.ball_mem_nhds x hδ,L.toNNReal ⊔ (Finset.range N).sup J,fun i => ?_⟩
  rcases lt_or_ge i N with hi|hi
  · exact ((hJ i).mono hw).weaken (le_sup_of_le_right (Finset.le_sup (f := J) (Finset.mem_range.mpr hi)))
  exact (hN i hi).weaken le_sup_left

end Uniform
end IndexGeometry.GEO12.Terminal
end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff Matrix Manifold
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
namespace IndexGeometry.GEO12.Terminal
open SupportDistribution OrdinaryChartCalculus StrongGradient
open LengthFirst OrdinaryDensity OrdinaryChartSupports ReducedLength
section Assembly
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {p a : M} {T C A r : ℝ}
    {e : Model M → M} {U : Set (Z M.dim)} {l : ℝ → M → ℝ}

def firstAt (g : ℝ → RiemannianMetric M) (T A : ℝ) (p : M) (l : ℝ → M → ℝ)
    (t : ℝ) (y : M) :=
  MDifferentiableAt M.model 𝓘(ℝ, ℝ) (l t) y ∧
  DifferentiableAt ℝ (fun s => l s y) t ∧
  Real.sqrt (gradSq (g t) (l t) y) ≤
    A * ((Real.sqrt (T-t))⁻¹ + (distance (g t) p y).toReal / (T-t)) ∧
  -2 * deriv (fun s => l s y) t + gradSq (g t) (l t) y - scalar (g t) y +
    l t y / (T-t) = 0

lemma rescale_first (h : Closed M) (d : ComparisonData p T r e U) (hf : First g T A p l) :
    ∀ᵐ z ∂volume.restrict U, firstAt g T A p l (T + z.1 0 / r) (e z.2) := by
  have aux : ∀ z ∈ U, ∃ W ∈ 𝓝 z, ∀ᵐ w, w ∈ W →
      firstAt g T A p l (T + w.1 0 / r) (e w.2) := by
    intro z hz
    obtain ⟨a,E,he,hzE,hu,ha,hi,hv⟩ := comparison_patch d hz
    have ho : IsOpen (region p a T) :=
      (unpackTime M.dim).toHomeomorph.isOpen_preimage.mp (patch_open h p a T)
    have hf' : ∀ᵐ w ∂volume.restrict (patch p a T),
        firstAt g T A p l (w.1 0) ((extChartAt M.model a).symm w.2) :=
      ((unpack_volume M.dim).restrict_preimage ho.measurableSet).quasiMeasurePreserving.ae (hf a)
    refine ⟨_,E.open_source.mem_nhds hzE,?_⟩
    filter_upwards [(ae_restrict_iff' E.open_source.measurableSet).mp (pull_ae E hi hv hf')] with w hw hwe
    have hy := hw hwe
    rw [he,comparison_time] at hy
    change firstAt g T A p l _ ((extChartAt M.model a).symm (extChartAt M.model a (e w.2))) at hy
    rwa [(extChartAt M.model a).left_inv (ha w hwe)] at hy
  choose! W hw hd using aux
  obtain ⟨t, ht, htu, hc⟩ := (IsLindelof.of_coe (s := U)).elim_nhds_subcover W hw
  rw [ae_restrict_iff' d.isOpen.measurableSet]
  filter_upwards [(ae_ball_iff ht).mpr (fun i hi => hd i (htu i hi))] with x hx hxu
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hc hxu)
  exact hx i hi hi'

lemma regular_terminal (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (p a : M) : Regular (patch p a T) (field g a) := by
  refine ⟨patch_open h p a T,fun z hz =>
    OrdinaryChartCalculus.positive (g (z.1 0)) ((extChartAt M.model a).map_target hz.2.1),?_⟩
  intro i j z hz
  obtain ⟨b,hb,hb'⟩ := exists_between (show z.1 0 < T from hz.1.2)
  have hr := OrdinaryChartCalculus.regular M g T C h hT hg hC b p ⟨lt_trans hz.1.1 hb,hb'⟩ a
  exact ((hr.2.2 i j).contDiffAt (hr.1.mem_nhds ⟨⟨hz.1.1,hb⟩,hz.2⟩)).contDiffWithinAt

set_option maxHeartbeats 850000 in
theorem pointed : Specs.IndexGeometry.GEO12.Terminal.pointed := by
  intro M g T C h hT hg hC
  obtain ⟨A,hA,H⟩ := differential M g T C h hT hg hC
  refine ⟨A,hA,?_⟩
  intro p l hl O I ho hi hn r e hr ht he U G R D f hG hR hD hm hsc hdist hf
  have hτ (z) (hz : z ∈ U) : 0 < tau z := neg_pos.mpr (hn hz.1)
  have hpos (k) (z) (hz : z ∈ U) : 0 < T + z.1 0 / r k := ht k _ hz.1
  have d (k) : ComparisonData p T (r k) (e k) U :=
    ⟨hG.1,hr k,hτ,hpos k,fun _ hz => (he k).1 hz.2,
      fun _ hz => (he k).2.2.1.contMDiffAt (ho.mem_nhds hz.2),
      fun _ hz => (he k).2.2.2 _ hz.2⟩
  have hp := fun k => rescale_first h (d k) (H p l hl).1
  have hreg := fun k => rescale_regular (d k) (regular_terminal h hT hg hC p)
  have hll (a) : LocallyLipschitzOn (patch p a T) (lift a l) := by
    have hw : IsOpen (region p a T) :=
      (unpackTime M.dim).toHomeomorph.isOpen_preimage.mp (patch_open h p a T)
    exact unpack_lip hw (regularity M g T C h hT hg hC p l hl a)
  obtain ⟨_,_,htr⟩ := singular_charts h hT hg hC
  refine apply_comparison (g := g) (p := p) (l := l) (e := e) hg hT hA hr hτ hpos
    (fun k z hz => ⟨((d k).smooth z hz).mdifferentiableAt (by simp),(d k).bij z hz⟩)
    G R D f hG hR hm hsc hdist hf hreg ?_
    (fun k => rescale_trace (d k) hll (regular_terminal h hT hg hC p)
      (fun a => (htr p a l hl).2)) hp
  let b := fun z => A * ((Real.sqrt (tau z))⁻¹ + (D z + 1) / tau z)
  let B := fun k z => A * ((Real.sqrt (tau z))⁻¹ + scaledDistance g p T (r k) (e k) z / tau z)
  refine uniform_lip (b := b) (B := B) hG hreg hm hsc hR hτ
    (fun k => rescale_lip (d k) hll) hf ?_ ?_ ?_
  · have hc : ContinuousOn tau U := by unfold tau; fun_prop
    exact continuousOn_const.mul ((hc.sqrt.inv₀ fun z hz => (Real.sqrt_pos.mpr (hτ z hz)).ne').add
      ((hD.add continuousOn_const).div hc (fun z hz => (hτ z hz).ne')))
  · intro K hk hu
    filter_upwards [hdist K hk hu 1 one_pos] with i hi z hz
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (hi z hz) (hτ z (hu hz)).le)) hA.le
  intro k
  filter_upwards [ae_restrict_mem hG.1.measurableSet,hp k] with z hz hy
  exact scale_point (g := g) (T := T) (hr k) (hτ z hz)
    (((d k).smooth z hz).mdifferentiableAt (by simp)) ((d k).bij z hz)
    l p A hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
end Assembly
end IndexGeometry.GEO12.Terminal
end
