import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletDataEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletTrace

open MeasureTheory Filter Set Topology
noncomputable section
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.DirichletKernels.Galerkin

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {J : H →L[ℝ] L} {a b c : ℝ}
  {F G : ℝ → H →L[ℝ] ℝ} {z w : ℝ → H} {U W : ℝ → L}

private lemma form_bound {E : Type} [NormedAddCommGroup E] {B : ℝ → E}
    (h : ContinuousOn B (Icc a b)) : ∃ R, ∀ t ∈ Icc a b, ‖B t‖ ≤ R :=
  isCompact_Icc.exists_bound_of_continuousOn h

private lemma form_meas {E : Type} [NormedAddCommGroup E] {B : ℝ → E}
    (h : ContinuousOn B (Icc a b)) : AEStronglyMeasurable B (volume.restrict (Icc a b)) :=
  h.aestronglyMeasurable measurableSet_Icc

lemma solve_form [CompleteSpace H] [CompleteSpace L]
    (P : WeakEvolutionPrinciple) (hs : Dirichlet.Expansion J c)
    (hab : a ≤ b) {β γ : ℝ} (hb : 0 < β) (hg : 0 ≤ γ)
    {B : ℝ → H →L[ℝ] H →L[ℝ] ℝ} (hc : ContinuousOn B (Icc a b))
    (hB : ∀ t ∈ Icc a b, ∀ y, β * ‖y‖^2 ≤ B t y y + γ * ‖J y‖^2) (x : L) :
    ∃ z U, Trajectory J a b z (fun t => B t (z t)) U ∧ U a = x := by
  obtain ⟨z,hz,hw⟩ := P hs hab hb hg B hc hB x
  obtain ⟨R,hR⟩ := form_bound (B := B) hc
  have hf : MemLp (fun t => B t (z t)) 2 (volume.restrict (Icc a b)) := by
    apply (hz.norm.const_mul R).mono'
    · have h : Continuous (fun p : (H →L[ℝ] H →L[ℝ] ℝ) × H => p.1 p.2) := by fun_prop
      exact h.comp_aestronglyMeasurable
        ((form_meas (B := B) hc).prodMk hz.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ((B t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hR t ht) (norm_nonneg _))
  obtain ⟨U,cu,hu,ua,te,_⟩ := energy_trace hs hab x z _ hz hf hw
  exact ⟨z,U,⟨hz,hf,cu,hu,by rw [ua]; exact te⟩,ua⟩


lemma Trajectory.integrable (h : Trajectory J a b z F U) (hab : a ≤ b) (y : H) :
    IntervalIntegrable (fun r => F r y) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((h.dual.integrable (by norm_num)).apply_continuousLinearMap y)

lemma Trajectory.energy [CompleteSpace L] (h : Trajectory J a b z F U)
    (hs : Dirichlet.Expansion J c) (hab : a ≤ b) :
    ‖U b‖^2 = ‖U a‖^2 - 2 * ∫ t in a..b, F t (z t) := by
  obtain ⟨I,hI,e,ev,ho,hL,hH,_,he,_⟩ := hs
  let d := fun i => inner ℝ (J (e i)) (U a)
  have parseval (v : L) : HasSum (fun i => inner ℝ (J (e i)) v ^ 2) (‖v‖^2) := by
    have hh := (HilbertBasis.mk ho hL.ge).hasSum_inner_mul_inner v v
    simp only [HilbertBasis.coe_mk, real_inner_self_eq_norm_sq] at hh
    convert hh using 1
    funext i
    simp [sq,real_inner_comm v]
  have wgt (i : I) (y : H) : inner ℝ (e i) y =
      (ev i + c) * inner ℝ (J (e i)) (J y) := by linarith [(he i).2 y]
  have lim := mode_limit hab ho (fun i => ev i + c) wgt hH h.state h.dual
  have hp : ∀ᵐ r ∂volume.restrict (Icc a b), ∀ i,
      inner ℝ (J (e i)) (J (z r)) = primitive a (d i) (fun u => F u (e i)) r := by
    filter_upwards [h.repr,ae_restrict_mem measurableSet_Icc] with r hr ht
    intro i
    rw [← hr]
    exact h.test _ _ ht
  have ha : Tendsto (fun s : Finset I => ∑ i ∈ s, d i ^ 2) atTop (𝓝 (‖U a‖^2)) :=
    parseval _
  apply tendsto_nhds_unique (parseval (U b))
  apply (ha.sub (lim.const_mul 2)).congr'
  refine Eventually.of_forall fun s => ?_
  change (∑ i ∈ s, d i ^ 2) - 2 * (∫ r in a..b, F r (modeSum J e s (z r))) = _
  rw [← mode_energy hab d (h.integrable hab) hp s]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h.test (e i) b (right_mem_Icc.mpr hab)).symm

lemma Trajectory.add (h : Trajectory J a b z F U) (k : Trajectory J a b w G W)
    (hab : a ≤ b) : Trajectory J a b (z+w) (F+G) (U+W) := by
  refine ⟨h.state.add k.state,h.dual.add k.dual,h.cont.add k.cont,?_,?_⟩
  · filter_upwards [h.repr,k.repr] with t ht kt
    simp [ht,kt]
  · intro y t ht
    have sub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1,uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2
    simp only [Pi.add_apply, add_apply, inner_add_right,
      h.test y t ht,k.test y t ht]
    rw [intervalIntegral.integral_add ((h.integrable hab y).mono_set sub)
      ((k.integrable hab y).mono_set sub)]
    ring

lemma Trajectory.work (h : Trajectory J a b z F U) (hab : a ≤ b) :
    IntervalIntegrable (fun t => F t (z t)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  exact (h.dual.norm.integrable_mul h.state.norm).mono'
    (applied_meas h.dual.aestronglyMeasurable h.state.aestronglyMeasurable id continuous_id)
    (Eventually.of_forall fun r => (F r).le_opNorm _)

lemma Trajectory.pair [CompleteSpace L] (h : Trajectory J a b z F U)
    (k : Trajectory J a b w G W) (hs : Dirichlet.Expansion J c) (hab : a ≤ b)
    (cancel : ∀ t, F t (w t) + G t (z t) = 0) :
    inner ℝ (U b) (W b) = inner ℝ (U a) (W a) := by
  have e := (h.add k hab).energy hs hab
  have eq : (fun t => (F+G) t ((z+w) t)) = fun t => F t (z t) + G t (w t) := by
    funext t
    simp only [Pi.add_apply,add_apply,map_add]
    linarith [cancel t]
  rw [eq,intervalIntegral.integral_add (h.work hab) (k.work hab),
    Pi.add_apply,Pi.add_apply,norm_add_sq_real,norm_add_sq_real] at e
  linarith [h.energy hs hab,k.energy hs hab]

lemma Trajectory.tail (h : Trajectory J a b z F U) {s : ℝ} (hs : s ∈ Icc a b) :
    Trajectory J s b z F U := by
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  refine ⟨h.state.mono_measure (Measure.restrict_mono sub le_rfl),
    h.dual.mono_measure (Measure.restrict_mono sub le_rfl),h.cont.mono sub,
    ae_restrict_of_ae_restrict_of_subset sub h.repr,?_⟩
  intro y t ht
  have hab := hs.1.trans hs.2
  have i := h.integrable hab y
  have i₁ : uIcc a s ⊆ uIcc a b := by
    rw [uIcc_of_le hs.1,uIcc_of_le hab]
    exact Icc_subset_Icc_right hs.2
  have i₂ : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1,uIcc_of_le hab]
    exact Icc_subset_Icc hs.1 ht.2
  rw [h.test y t (sub ht),h.test y s hs,← intervalIntegral.integral_add_adjacent_intervals
    (i.mono_set i₁) (i.mono_set i₂)]
  ring

lemma reflect_trace (hab : a ≤ b) (h : Trajectory J (-b) (-a) z F U) :
    Trajectory J a b (fun t => z (-t)) (fun t => -F (-t)) (fun t => U (-t)) := by
  have maps : MapsTo Neg.neg (Icc a b) (Icc (-b) (-a)) :=
    fun _ ht => ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩
  have mp : MeasurePreserving Neg.neg (volume.restrict (Icc a b))
      (volume.restrict (Icc (-b) (-a))) := by
    have eq : Neg.neg ⁻¹' Icc (-b) (-a) = Icc a b := by ext; simp
    rw [← eq]
    exact (Measure.measurePreserving_neg _).restrict_preimage measurableSet_Icc
  refine ⟨h.state.comp_measurePreserving mp,(h.dual.comp_measurePreserving mp).neg,
    h.cont.comp continuous_neg.continuousOn maps,
    h.repr.comp_tendsto mp.quasiMeasurePreserving.tendsto_ae,?_⟩
  intro y t ht
  have i := h.integrable (neg_le_neg hab) y
  have i₁ : uIcc (-b) (-t) ⊆ uIcc (-b) (-a) := by
    rw [uIcc_of_le (neg_le_neg ht.2),uIcc_of_le (neg_le_neg hab)]
    exact Icc_subset_Icc_right (neg_le_neg ht.1)
  have i₂ : uIcc (-t) (-a) ⊆ uIcc (-b) (-a) := by
    rw [uIcc_of_le (neg_le_neg ht.1),uIcc_of_le (neg_le_neg hab)]
    exact Icc_subset_Icc_left (neg_le_neg ht.2)
  simp only [neg_apply,intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_neg (fun t => F t y),h.test y _ (maps ht),
    h.test y _ (right_mem_Icc.mpr (neg_le_neg hab)),
    ← intervalIntegral.integral_add_adjacent_intervals (i.mono_set i₁) (i.mono_set i₂)]
  ring

/-- B is the forward heat form in the fixed reference measure. The terminal
trajectory represents the conjugate density relative to that same measure. -/
theorem solve_dual_pair [CompleteSpace H] [CompleteSpace L]
    (P : WeakEvolutionPrinciple) (hs : Dirichlet.Expansion J c)
    (hab : a ≤ b) {β γ : ℝ} (hb : 0 < β) (hg : 0 ≤ γ)
    {B : ℝ → H →L[ℝ] H →L[ℝ] ℝ} (hc : ContinuousOn B (Icc a b))
    (hB : ∀ t ∈ Icc a b, ∀ y, β * ‖y‖^2 ≤ B t y y + γ * ‖J y‖^2) (x : L) :
    ∃ z U, Trajectory J a b z (fun t => -(B t).flip (z t)) U ∧ U b = x ∧
      ∀ s ∈ Icc a b, ∀ y : L, ∃ w W, Trajectory J s b w (fun t => B t (w t)) W ∧
        W s = y ∧ inner ℝ y (U s) = inner ℝ (W b) x := by
  have maps : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := by
    intro t ht
    simp only [mem_Icc] at *
    constructor <;> linarith [ht.1,ht.2]
  have cd : ContinuousOn (fun t => (B (-t)).flip) (Icc (-b) (-a)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ H H ℝ).continuous.comp_continuousOn
      (hc.comp continuous_neg.continuousOn maps)
  obtain ⟨z,U,h,u⟩ := solve_form P hs (neg_le_neg hab) hb hg cd
    (fun t ht => hB _ (maps ht)) x
  have hr := reflect_trace hab h
  simp only [neg_neg] at hr
  refine ⟨_,_,hr,u,?_⟩
  intro s ht y
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  obtain ⟨w,W,k,v⟩ := solve_form P hs ht.2 hb hg (hc.mono sub)
    (fun t h' => hB _ (sub h')) y
  refine ⟨w,W,k,v,?_⟩
  rw [← v,← u]
  exact (k.pair (hr.tail ht) hs ht.2 (fun t => by simp)).symm

end IndexGeometry.GEO12.DirichletKernels.Galerkin

namespace IndexGeometry.GEO12.DirichletKernels.SmoothData
open RicciFlow KernelDuality Sobolev
local instance energyMeasurableSpace (M : Manifold) : MeasurableSpace M := borel M
local instance energyBorelSpace (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {G H : RiemannianMetric M}

lemma chart_lintegral (V : Volume G) (o : M) {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in (chart o).source, f x ∂V.measure.μ) =
    ∫⁻ y in (chart o).target,
      ENNReal.ofReal (rho V.density o ((chart o).symm y)) * f ((chart o).symm y) := by
  let e := chart o
  have ht := Dirichlet.chart_meas o
  have hs := (isOpen_extChartAt_source (I := M.model) o).measurableSet
  have hm := (continuousOn_extChartAt (I := M.model) o).aemeasurable (μ := V.measure.μ) hs
  have hm' : AEMeasurable (f ∘ e.symm) (volume.restrict e.target) :=
    hf.comp_aemeasurable ((continuousOn_extChartAt_symm o).aemeasurable ht)
  have hr : AEMeasurable (fun y => ENNReal.ofReal (rho V.density o (e.symm y)))
      (volume.restrict e.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((KernelInterior.rho_cont V o).comp (continuousOn_extChartAt_symm o)
        e.mapsTo_symm)).aemeasurable ht
  have hk : AEMeasurable (f ∘ e.symm) (Measure.map (chart o) (V.measure.μ.restrict e.source)) := by
    rw [V.measure.formula o]
    exact hm'.mono_ac (withDensity_absolutelyContinuous _ _)
  have eq := lintegral_map' hk hm
  rw [V.measure.formula o,lintegral_withDensity_eq_lintegral_mul₀ hr hm'] at eq
  refine Eq.trans ?_ eq.symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  exact congrArg f (e.left_inv hx).symm

theorem volume_change (V : Volume G) (W : Volume H) (hc : Continuous (ratio G H)) :
    V.measure.μ = W.measure.μ.withDensity (fun x => ENNReal.ofReal (ratio G H x)) := by
  let U := fun o : M => (chart o).source
  have ho (o) : IsOpen (U o) := isOpen_extChartAt_source o
  obtain ⟨T,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  have hall : ⋃ i ∈ T, U i = univ := by
    rw [he]
    exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩
  apply Measure.ext_of_biUnion_eq_univ ht hall
  intro o _
  rw [restrict_withDensity (ho o).measurableSet]
  ext S hS
  let f := S.indicator (fun _ : M => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  have hμ (μ : Measure M) : μ S = ∫⁻ x, f x ∂μ := by
    simp [f,lintegral_indicator hS]
  have hr : Continuous (fun x => ENNReal.ofReal (ratio G H x)) := ENNReal.continuous_ofReal.comp hc
  rw [hμ, hμ (Measure.withDensity _ _),lintegral_withDensity_eq_lintegral_mul₀
    hr.measurable.aemeasurable hf.aemeasurable,chart_lintegral V o hf,
    chart_lintegral W o (f := (fun x => ENNReal.ofReal (ratio G H x)) * f) (hr.measurable.mul hf)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (Dirichlet.chart_meas o)] with y hy
  have hx := (chart o).mapsTo_symm hy
  have hp := Sobolev.Scale.rho_pos W.density o hx
  simp only [Pi.mul_apply,Function.comp_apply,← rhoRatio V W o hx,← mul_assoc,
    ← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne']

lemma metric_density_pos (V : Volume G) (x : M) :
    0 < Geometry.volumeDensity G x (Pi.basisFun ℝ (Fin M.dim)) := by
  rw [← V.metric]
  exact V.density.positive _ _

lemma weighted_inner (V : Volume G) (W : Volume H) {D : Set M} (hd : MeasurableSet D)
    (hc : Continuous (ratio G H)) {φ u : M → ℝ}
    {y z : Lp ℝ 2 (W.measure.μ.restrict D)}
    (hy : ⇑y =ᵐ[W.measure.μ.restrict D] φ)
    (hz : ⇑z =ᵐ[W.measure.μ.restrict D] fun x => ratio G H x * u x) :
    (∫ x in D, φ x * u x ∂V.measure.μ) = inner ℝ y z := by
  rw [volume_change V W hc,restrict_withDensity hd,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun x => ENNReal.ofReal (ratio G H x)) from (ENNReal.continuous_ofReal.comp hc).measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hy,hz] with x hx h
  have hp : 0 < ratio G H x := div_pos (metric_density_pos V x) (metric_density_pos W x)
  simp [hx,h,ENNReal.toReal_ofReal hp.le,mul_comm,mul_left_comm,mul_assoc]

theorem transfer_pairing {g : ℝ → RiemannianMetric M} {a b s : ℝ}
    (hg : IsFlow g (Icc a b)) (hs : s ∈ Ico a b) (V : ∀ t, Volume (g t))
    {D : Set M} (hd : MeasurableSet D) {φ u h f : M → ℝ}
    {y z w x : Lp ℝ 2 ((V b).measure.μ.restrict D)}
    (hy : ⇑y =ᵐ[(V b).measure.μ.restrict D] φ)
    (hz : ⇑z =ᵐ[(V b).measure.μ.restrict D] fun p => ratio (g s) (g b) p * u p)
    (hw : ⇑w =ᵐ[(V b).measure.μ.restrict D] h)
    (hx : ⇑x =ᵐ[(V b).measure.μ.restrict D] f)
    (pair : inner ℝ y z = inner ℝ w x) :
    (∫ p in D, φ p * u p ∂(V s).measure.μ) = ∫ p in D, h p * f p ∂(V b).measure.μ := by
  have hc := continuousOn_univ.mp
    (slice (ratioJoint V hg.1 b) (Ico_subset_Icc_self hs)).continuousOn
  rw [weighted_inner (V s) (V b) hd hc hy hz,pair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw,hx] with p h₁ h₂
  simp [h₁,h₂,mul_comm]


open scoped ContDiff
variable {D : Set M} {q : M}

lemma locally_finite (V : Volume G) : IsLocallyFiniteMeasure V.measure.μ := by
  let := M.model.locallyCompactSpace
  let := ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) M
  constructor
  intro o
  let e := chart o
  obtain ⟨K,hK,hsub,hc⟩ := local_compact_nhds
    ((isOpen_extChartAt_source (I := M.model) o).mem_nhds (mem_extChartAt_source o))
  have hi := hc.image_of_continuousOn ((continuousOn_extChartAt o).mono hsub)
  have ht : e '' K ⊆ e.target := image_subset_iff.mpr (fun _ hx => e.map_source (hsub hx))
  have hr := (KernelInterior.rho_cont V o).comp (continuousOn_extChartAt_symm o) e.mapsTo_symm
  refine ⟨e ⁻¹' (e '' K) ∩ e.source, mem_of_superset hK
    (fun x hx => ⟨mem_image_of_mem _ hx,hsub hx⟩),?_⟩
  rw [Dirichlet.chart_measure V.measure o hi.measurableSet,
    Measure.restrict_restrict hi.measurableSet,inter_eq_left.mpr ht]
  exact lt_of_le_of_lt (lintegral_mono fun _ => Real.ofReal_le_enorm _)
    ((hr.mono ht).integrableOn_compact hi (μ := volume)).2

lemma finite_domain (V : Volume G) (d : Domain D q) :
    IsFiniteMeasure (V.measure.μ.restrict D) := by
  let := locally_finite V
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono subset_closure).trans_lt d.compact.measure_lt_top

lemma core_cont (f : core D) : Continuous f.val :=
  continuousOn_univ.mp (ContMDiffOn.continuousOn f.property.1)

lemma core_mem (V : Volume G) (f : core D) :
    MemLp f.val 2 (V.measure.μ.restrict D) := by
  let := locally_finite V
  exact (core_cont f).memLp_of_hasCompactSupport f.property.2.1

def embed (V : Volume G) (D : Set M) : core D →ₗ[ℝ] Lp ℝ 2 (V.measure.μ.restrict D) where
  toFun f := (core_mem V f).toLp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma embed_ae (V : Volume G) (f : core D) :
    ⇑(embed V D f) =ᵐ[V.measure.μ.restrict D] f.val := (core_mem V f).coeFn_toLp

lemma EnergySpace.incl {V : Volume G} (A : EnergySpace V D) (u : core D) :
    A.J (A.lift u) = embed V D u :=
  Lp.ext ((A.incl_ae u).trans (embed_ae V u).symm)

lemma weight_eq_ratio (G H : RiemannianMetric M) : weight G H = ratio G H := rfl

lemma embed_injective (V : Volume G) (hd : IsOpen D) : Function.Injective (embed V D) := by
  let := Dirichlet.volume_positive V.measure
  intro f k h
  have eq : f.val =ᵐ[V.measure.μ.restrict D] k.val :=
    (embed_ae V f).symm.trans (by rw [h]; exact embed_ae V k)
  ext x
  by_cases hx : x ∈ D
  · exact Measure.eqOn_open_of_ae_eq eq hd (core_cont f).continuousOn
      (core_cont k).continuousOn hx
  · have hz (p : core D) : p.val x = 0 :=
      Classical.byContradiction fun hp => hx (p.property.2.2 (subset_tsupport _ hp))
    exact (hz f).trans (hz k).symm

theorem embed_dense (V : Volume G) (d : Domain D q) : DenseRange (embed V D) := by
  let := finite_domain V d
  let := M.model.locallyCompactSpace
  let := ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) M
  let S := LinearMap.range (embed V D)
  have ho : S.orthogonal = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    have hi : LocallyIntegrableOn (⇑u) D (V.measure.μ.restrict D) :=
      ((Lp.memLp u).integrable (by norm_num)).integrableOn.locallyIntegrableOn
    have hz := d.opened.ae_eq_zero_of_integral_contMDiff_smul_eq_zero M.model hi
    have hzero : ∀ᵐ x ∂V.measure.μ.restrict D, x ∈ D → u x = 0 := by
      apply hz
      intro φ hs hc ht
      let p : core D := ⟨φ,hs.contMDiffOn,hc,ht⟩
      have e := hu (embed V D p) ⟨p,rfl⟩
      rw [L2.inner_def] at e
      refine Eq.trans (integral_congr_ae ?_) e
      filter_upwards [embed_ae V p] with x hx
      simp [hx,p,mul_comm]
    change u = 0
    apply Lp.ext
    filter_upwards [hzero,ae_restrict_mem d.opened.measurableSet,
      Lp.coeFn_zero ℝ 2 (V.measure.μ.restrict D)] with x hx hxD he
    exact (hx hxD).trans he.symm
  intro u
  change u ∈ S.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure,ho,Submodule.bot_orthogonal_eq_top]
  trivial


/-- Indicator data for the forward weak equation suffice for both bounds.
Only its final value needs to be in the order interval. -/
theorem bounds_from_forward (V : Volume G) (W : Volume H) (d : Domain D q)
    (hc : Continuous (ratio G H)) {f u : M → ℝ}
    (hf : DirichletKernels.Test D f) (hp : ∀ p ∈ D, 0 ≤ f p)
    (hm : (∫ p in D, f p ∂W.measure.μ) = 1)
    (hu : ContinuousOn u (closure D)) {z : Lp ℝ 2 (W.measure.μ.restrict D)}
    (hz : ⇑z =ᵐ[W.measure.μ.restrict D] fun p => ratio G H p * u p)
    (dual : ∀ y : Lp ℝ 2 (W.measure.μ.restrict D),
      (∀ᵐ p ∂W.measure.μ.restrict D, y p ∈ Icc (0 : ℝ) 1) →
      ∃ w : Lp ℝ 2 (W.measure.μ.restrict D),
        (∀ᵐ p ∂W.measure.μ.restrict D, w p ∈ Icc (0 : ℝ) 1) ∧
        inner ℝ y z = inner ℝ w (embed W D ⟨f,hf⟩)) :
    (∀ p ∈ D, 0 ≤ u p) ∧ Integrable u (V.measure.μ.restrict D) ∧
      (∫ p in D, u p ∂V.measure.μ) ≤ 1 := by
  let := locally_finite V
  let := Dirichlet.volume_positive V.measure
  let := finite_domain W d
  have iu : Integrable u (V.measure.μ.restrict D) :=
    (hu.integrableOn_compact d.compact).mono_set subset_closure
  have fi := (core_mem W (show core D from ⟨f,hf⟩)).integrable (by norm_num)
  have bound (S : Set M) (hs : MeasurableSet S) :
      (∫ p in S, u p ∂V.measure.μ.restrict D) ∈ Icc (0 : ℝ) 1 := by
    let μ := W.measure.μ.restrict D
    let χ := S.indicator (fun _ => (1 : ℝ))
    have hχ : MemLp χ 2 μ := memLp_indicator_const 2 hs.nullMeasurableSet _
      (.inr (measure_ne_top _ _))
    let y := hχ.toLp χ
    have hy : ⇑y =ᵐ[μ] χ := hχ.coeFn_toLp
    obtain ⟨w,hw,eq⟩ := dual y (by
      filter_upwards [hy] with p he
      rw [he]
      by_cases h : p ∈ S <;> simp [χ,h])
    have he : (fun p => χ p * u p) = S.indicator u := by
      ext p
      by_cases h : p ∈ S <;> simp [χ,h]
    rw [← integral_indicator hs,← he,weighted_inner V W d.opened.measurableSet hc hy hz,
      eq,L2.inner_def]
    constructor
    · apply integral_nonneg_of_ae
      filter_upwards [hw,embed_ae W (show core D from ⟨f,hf⟩),
        ae_restrict_mem d.opened.measurableSet] with p h he hd
      rw [he]
      simpa [mul_comm] using mul_nonneg (hp p hd) h.1
    · rw [← hm]
      apply integral_mono_ae (L2.integrable_inner _ _) fi
      filter_upwards [hw,embed_ae W (show core D from ⟨f,hf⟩),
        ae_restrict_mem d.opened.measurableSet] with p h he hd
      rw [he]
      simpa [mul_comm] using mul_le_of_le_one_right (hp p hd) h.2
  refine ⟨?_,iu,by simpa using (bound univ MeasurableSet.univ).2⟩
  have hn := ae_nonneg_of_forall_setIntegral_nonneg iu (fun S hs _ => (bound S hs).1)
  have eq : (fun p => max (u p) 0) =ᵐ[V.measure.μ.restrict D] u :=
    hn.mono fun _ h => max_eq_left h
  have cu := hu.mono (show D ⊆ closure D from subset_closure)
  intro p hp'
  exact max_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq eq d.opened
    (cu.sup (continuousOn_const (c := (0 : ℝ)))) cu hp')

open Geometry
set_option maxHeartbeats 900000

/-- Finite partition over a compact set with each support compact in its chart. -/
lemma compact_partition {K : Set M} (hc : IsCompact K) :
    ∃ (I : Type) (_ : Fintype I) (o : I → M) (χ : I → M → ℝ),
      (∀ i, ScalarOn M univ (χ i)) ∧ (∀ i, tsupport (χ i) ⊆ (chart (o i)).source) ∧
      (∀ i, HasCompactSupport (χ i)) ∧ ∀ x ∈ K, ∑ i, χ i x = 1 := by
  classical
  let := M.model.locallyCompactSpace
  let := ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) M
  choose C hm hs hk using fun x : M => local_compact_nhds
    ((isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x))
  let U := fun x => interior (C x)
  obtain ⟨s,h⟩ := hc.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hm x)⟩)
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model hc.isClosed
    (fun i : s => U i.val) (fun _ => isOpen_interior)
    (fun x hx => by
      obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (h hx)
      exact mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩)
  refine ⟨s,inferInstance,Subtype.val,fun i => p i,fun i => (p i).contMDiff.contMDiffOn,
    fun i => (hp i).trans (interior_subset.trans (hs i.val)),
    fun i => (hk i.val).of_isClosed_subset isClosed_closure ((hp i).trans interior_subset),?_⟩
  intro x hx
  simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one hx

-- Local Green formula adapted from the retained parent draft, for the energy core.
open KernelInterior.Coordinates Transport.Native TensorCalculus
variable {f k : M → ℝ}
lemma chart_target_open (hM : M.model.boundary M = ∅) (o : M) :
    IsOpen (chart o).target := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hi := (M.model.isInteriorPoint_iff_not_isBoundaryPoint ((chart o).symm z)).mpr
    (show (chart o).symm z ∉ M.model.boundary M by simp [hM])
  have he : chart o ((chart o).symm z) ∈ interior (chart o).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞) (by simp)
      (chart_mem_atlas _ o) (by simpa only [chart,extChartAt_source] using ((chart o).map_target hz))).mp hi
  rwa [(chart o).right_inv hz,mem_interior_iff_mem_nhds] at he

lemma integral_partial_zero {U L : Set (Model M)} (ho : IsOpen U)
    (hc : IsCompact L) (hs : L ⊆ U) {F : Model M → ℝ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ F z) (hz : ∀ z ∈ U, z ∉ L → F z = 0)
    (v : Model M) :
    IntegrableOn (fun z => fderiv ℝ F z v) U volume ∧
      (∫ z in U, fderiv ℝ F z v) = 0 := by
  classical
  let P := U.indicator F
  have he (z) (hz : z ∈ U) : P =ᶠ[𝓝 z] F :=
    (ho.eventually_mem hz).mono fun _ h => indicator_of_mem h _
  have hsub : tsupport P ⊆ L := by
    apply closure_minimal _ hc.isClosed
    intro z h
    by_contra hn
    apply h
    by_cases hu : z ∈ U
    · exact (he z hu).eq_of_nhds.trans (hz z hu hn)
    exact indicator_of_notMem hu _
  have hp : ContDiff ℝ ∞ P := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hu : z ∈ U
    · exact (hf z hu).congr_of_eventuallyEq (he z hu)
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hu (hs (hsub h))))
  have hcp : HasCompactSupport P := hc.of_isClosed_subset isClosed_closure hsub
  have hi : Integrable (fun z => fderiv ℝ P z v) volume :=
    ((hp.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcp.fderiv_apply ℝ v)
  have h0 : (∫ z, fderiv ℝ P z v) = 0 := by
    have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ => (1 : ℝ)) (g := P) (v := v)
      (by simp) (by simpa using hi)
      (by simpa using hp.continuous.integrable_of_hasCompactSupport (μ := volume) hcp)
      (fun _ _ => differentiableAt_const _) (fun z _ => hp.differentiable (by simp) z)
    simpa using eq
  have eq : (fun z => fderiv ℝ P z v) =ᵐ[volume.restrict U] fun z => fderiv ℝ F z v :=
    (ae_restrict_mem ho.measurableSet).mono fun z h => DFunLike.congr_fun (he z h).fderiv_eq v
  refine ⟨hi.restrict.congr eq,(integral_congr_ae eq.symm).trans ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero _ ,h0]
  intro z hn
  rw [fderiv_of_notMem_tsupport ℝ (show z ∉ tsupport P from fun h => hn (hs (hsub h)))]
  rfl

def greenTerm (G : RiemannianMetric M) (f k : M → ℝ) (x : M) :=
  f x * laplacian G k x + Geometry.d f x (Geometry.gradient G k x)

lemma green_cont (G : RiemannianMetric M) (hf : ScalarOn M univ f) (hk : ScalarOn M univ k) :
    Continuous (greenTerm G f k) :=
  ((KernelDuality.cont hf).mul (KernelDuality.cont (lapSmooth G hk))).add
    (KernelDuality.cont (directional_smooth isOpen_univ hf (gradient_smooth G hk)))

lemma green_support (G : RiemannianMetric M) (f k : M → ℝ) :
    Function.support (greenTerm G f k) ⊆ tsupport f := by
  apply Function.support_subset_iff'.mpr
  intro x hx
  have he : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  simp only [greenTerm,Geometry.d,he.eq_of_nhds,he.mfderiv_eq,mfderiv_const,
    ContinuousLinearMap.comp_zero,zero_mul]
  exact zero_add (0 : ℝ)

lemma green_chart (hM : M.model.boundary M = ∅) (Z : Volume G) (o : M)
    (hf : ScalarOn M univ f) (hk : ScalarOn M univ k)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (chart o).source) :
    (∫ x, greenTerm G f k x ∂Z.measure.μ) = 0 := by
  let e := chart o
  let F := e.symm.toFun
  let B := Pi.basisFun ℝ (Fin M.dim)
  let Y := Geometry.gradient G k
  let R := rho Z.density o ∘ F
  let W := framePB F Y
  let P (i : Fin M.dim) (y : Model M) := B.repr (W y) i * (R y * f (F y))
  have ho := chart_target_open hM o
  have hF (y) (hy : y ∈ e.target) : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ F y :=
    (contMDiffWithinAt_extChartAt_symm_target o hy).contMDiffAt (ho.mem_nhds hy)
  have hR (y) (hy : y ∈ e.target) : ContDiffAt ℝ ∞ R y :=
    (((WeakEmbedding.rho_smooth Z.density o).contMDiffAt
      ((isOpen_extChartAt_source o).mem_nhds (e.map_target hy))).comp y (hF y hy)).contDiffAt
  have hρ (y) (hy : y ∈ e.target) : R y = Real.sqrt (localGram G F B y).det := by
    change rho Z.density o (e.symm y) = _
    rw [KernelInterior.rho_chart Z (e.map_target hy)]
    have h (i) : mfderiv 𝓘(ℝ, Model M) M.model F y (B i) = chartFrame o (F y) i := by
      rw [show B i = Pi.single i 1 from Pi.basisFun_apply _ _ _]
      exact KernelInterior.inverse_frame (mem_interior_iff_mem_nhds.mpr (ho.mem_nhds hy)) i
    simp only [localGram,h]
    rfl
  have hi (y) (hy : y ∈ e.target) : (mfderiv 𝓘(ℝ, Model M) M.model F y).IsInvertible := by
    have h : 0 < R y := WeakEmbedding.rho_positive Z.density o _ (e.map_target hy)
    rw [hρ y hy] at h
    exact gram_invertible G B F y (Real.sqrt_pos.mp h).ne'
  have hW (y) (hy : y ∈ e.target) : ContDiffAt ℝ ∞ W y :=
    frame_smooth Y (hF y hy) (hi y hy) (gradient_smooth G hk)
  have hff (y) (hy : y ∈ e.target) : ContDiffAt ℝ ∞ (f ∘ F) y :=
    ((hf.contMDiffAt univ_mem).comp y (hF y hy)).contDiffAt
  have hP (i : Fin M.dim) :
      IntegrableOn (fun z => fderiv ℝ (P i) z (B i)) e.target volume ∧
      (∫ z in e.target, fderiv ℝ (P i) z (B i)) = 0 := by
    apply integral_partial_zero ho
      ((show IsCompact (tsupport f) from hc).image_of_continuousOn
        ((continuousOn_extChartAt o).mono hs))
      (image_subset_iff.mpr fun _ hx => e.map_source (hs hx))
    · intro z hz
      exact ((B.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp z
        (hW z hz)).mul ((hR z hz).mul (hff z hz))
    intro z hz hn
    have h : F z ∉ tsupport f := fun h => hn ⟨F z,h,e.right_inv hz⟩
    simp [P,image_eq_zero_of_notMem_tsupport h]
  rw [Dirichlet.chart_integral Z.measure o (green_cont G hf hk)
    ((green_support G f k).trans hs)]
  trans ∫ y in e.target, ∑ i, fderiv ℝ (P i) y (B i)
  · apply setIntegral_congr_fun (Dirichlet.chart_meas o)
    intro y hy
    have he : fderiv ℝ (f ∘ F) y (W y) = Geometry.d f (F y) (Y (F y)) := by
      have hm := mfderiv_comp y ((hf.contMDiffAt univ_mem).mdifferentiableAt (by simp))
        ((hF y hy).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hm
      exact (DFunLike.congr_fun hm (W y)).trans
        (congrArg (Geometry.d f (F y)) (pb_apply (Y := Y) (hi y hy)))
    have hr : (fun z => Real.log (R z)) =ᶠ[𝓝 y]
        fun z => Real.log (Real.sqrt (localGram G F B z).det) :=
      (ho.eventually_mem hy).mono fun z hz => congrArg Real.log (hρ z hz)
    have H := euclideanFlux B (hW y hy) ((hR y hy).differentiableAt (by simp))
      (WeakEmbedding.rho_positive Z.density o _ (e.map_target hy)).ne'
      ((hff y hy).differentiableAt (by simp))
    rw [he,hr.fderiv_eq,← divergence_pull G B Y (hF y hy)
      ((ho.eventually_mem hy).mono hi) (gradient_smooth G hk)] at H
    exact H.symm
  rw [integral_finsetSum _ (fun i _ => (hP i).1)]
  exact Finset.sum_eq_zero fun i _ => (hP i).2

lemma green_integrable (Z : Volume G) (hf : ScalarOn M univ f) (hk : ScalarOn M univ k)
    (hc : HasCompactSupport f) : Integrable (greenTerm G f k) Z.measure.μ := by
  let _ := locally_finite Z
  exact (green_cont G hf hk).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset isClosed_closure (closure_minimal
      (green_support G f k) (isClosed_tsupport _)))

lemma green_zero (hM : M.model.boundary M = ∅) (Z : Volume G)
    (hf : ScalarOn M univ f) (hk : ScalarOn M univ k)
    (hc : HasCompactSupport f) : (∫ x, greenTerm G f k x ∂Z.measure.μ) = 0 := by
  classical
  obtain ⟨I,inst,o,χ,hχ,hsub,_,h1⟩ := compact_partition (show IsCompact (tsupport f) from hc)
  let w (i : I) (x : M) := χ i x * f x
  have hw (i) : ScalarOn M univ (w i) := (hχ i).mul hf
  have hcw (i) : HasCompactSupport (w i) :=
    hc.of_isClosed_subset isClosed_closure (closure_mono (Function.support_mul_subset_right _ _))
  have he : f = fun y => ∑ i, w i y := by
    funext y
    simp only [w,← Finset.sum_mul]
    by_cases hy : y ∈ tsupport f
    · rw [h1 y hy,one_mul]
    simp [image_eq_zero_of_notMem_tsupport hy]
  have hp (x) : greenTerm G f k x = ∑ i, greenTerm G (w i) k x := by
    unfold greenTerm
    rw [he, d_sum _ w (fun i => ((hw i).contMDiffAt univ_mem).mdifferentiableAt (by simp)),
      Finset.sum_mul, Finset.sum_add_distrib]
  simp_rw [hp]
  rw [integral_finsetSum _ (fun i _ => green_integrable Z (hw i) hk (hcw i))]
  exact Finset.sum_eq_zero fun i _ => green_chart hM Z (o i) (hw i) hk (hcw i)
    ((closure_mono (Function.support_mul_subset_left _ _)).trans (hsub i))


def ambientTest (d : Domain D q) (u : core D) : Dirichlet.tests M :=
  ⟨u.val,u.property.1,fun x _ => (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    (show x ∉ M.model.boundary M by simp [d.ambient])⟩

lemma form_symm (V : Volume G) (u v : core D) : form V u v = form V v u := by
  apply integral_congr_ae
  filter_upwards with x
  rw [G.symm,mul_comm]

lemma mem_pivot (V : Volume G) (d : Domain D q) {p : M → ℝ} (hp : Continuous p) :
    MemLp p 2 (V.measure.μ.restrict D) := by
  let := finite_domain V d
  obtain ⟨C,hC⟩ := d.compact.exists_bound_of_continuousOn hp.continuousOn
  exact MemLp.of_bound hp.aestronglyMeasurable C
    ((ae_restrict_mem d.opened.measurableSet).mono fun x hx => hC x (subset_closure hx))

lemma form_repr (V : Volume G) (d : Domain D q) (u : core D) :
    ∃ w : Lp ℝ 2 (V.measure.μ.restrict D), ∀ v, form V u v = inner ℝ w (embed V D v) := by
  let p := fun x => u.val x - laplacian G u.val x
  have hp : Continuous p := (core_cont u).sub (cont (lapSmooth G u.property.1))
  let h := mem_pivot V d hp
  refine ⟨h.toLp p,fun v => ?_⟩
  have hi := green_integrable V v.property.1 u.property.1 v.property.2.1
  have hz : (∫ x in D, greenTerm G v.val u.val x ∂V.measure.μ) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (Function.support_subset_iff'.mp ((green_support G v.val u.val).trans v.property.2.2))]
    exact green_zero d.ambient V v.property.1 u.property.1 v.property.2.1
  rw [L2.inner_def,← zero_add (∫ x, inner ℝ _ _ ∂_),← hz,← integral_add hi.integrableOn
    (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp,embed_ae V v] with x hx hy
  rw [hx,hy,Dirichlet.gradient_pair]
  simp only [greenTerm,p,Real.inner_apply]
  ring

lemma pivot_le (V : Volume G) (d : Domain D q) (u : core D) :
    ‖embed V D u‖ ^ 2 ≤ form V u u := by
  let := locally_finite V
  have hi : IntegrableOn (fun x => G.g x (gradient G u.val x) (gradient G u.val x) +
      u.val x * u.val x) D V.measure.μ :=
    (((Dirichlet.pairing_continuous G (ambientTest d u) (ambientTest d u)).add
      ((core_cont u).mul (core_cont u))).continuousOn.integrableOn_compact d.compact).mono_set
      subset_closure
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner _ _) hi
  filter_upwards [embed_ae V u] with x hx
  rw [hx,Real.inner_apply]
  exact le_add_of_nonneg_left (Dirichlet.metric_nonneg G x _)

open UniformSpace

@[instance_reducible] def coreMetric (V : Volume G) (d : Domain D q) : InnerProductSpace.Core ℝ (core D) where
  inner := form V
  conj_inner_symm := fun u v => form_symm V v u
  re_inner_nonneg := fun u => (sq_nonneg _).trans (pivot_le V d u)
  add_left := by
    intro u v w
    obtain ⟨p,hp⟩ := form_repr V d w
    rw [form_symm V (u+v),form_symm V u w,form_symm V v w,hp,hp,hp,map_add,inner_add_right]
  smul_left := by
    intro u v r
    obtain ⟨p,hp⟩ := form_repr V d v
    rw [form_symm V (r • u),form_symm V u v,hp,hp,map_smul,inner_smul_right]
    rfl
  definite := by
    intro u hu
    apply embed_injective V d.opened
    rw [map_zero,← norm_eq_zero]
    have h := pivot_le V d u
    rw [hu] at h
    nlinarith

def completion (V : Volume G) (d : Domain D q) : EnergySpace V D := by
  let C := coreMetric V d
  let : NormedAddCommGroup (core D) := C.toNormedAddCommGroup
  let : InnerProductSpace ℝ (core D) := InnerProductSpace.ofCore C.toCore
  let : UniformSpace (core D) := PseudoMetricSpace.toUniformSpace
  let : TopologicalSpace (core D) := UniformSpace.toTopologicalSpace
  let j := (embed V D).mkContinuous 1 (by
    intro u
    rw [one_mul]
    have h := pivot_le V d u
    rw [show form V u u = ‖u‖^2 from real_inner_self_eq_norm_sq u] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h)
  refine ⟨Completion (core D),j.fromCompletion,
    (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap,Completion.denseRange_coe,
    ?_,?_,Dirichlet.injective_completion j (form_repr V d)⟩
  · intro u
    change ⇑(j.fromCompletion (u : Completion (core D))) =ᵐ[V.measure.μ.restrict D] u.val
    rw [j.fromCompletion_apply_coe]
    exact embed_ae V u
  · intro u v
    exact Completion.inner_coe u v

lemma EnergySpace.pivot_dense {V : Volume G} (A : EnergySpace V D) (d : Domain D q) :
    DenseRange A.J := by
  apply Dense.mono _ (embed_dense V d)
  rintro _ ⟨u,rfl⟩
  exact ⟨_,A.incl u⟩

lemma EnergySpace.expansion {V : Volume G} (A : EnergySpace V D) (d : Domain D q)
    (h : ∃ K : Set (Lp ℝ 2 (V.measure.μ.restrict D)), IsCompact K ∧
      ∀ u, form V u u ≤ 1 → embed V D u ∈ K) : Dirichlet.Expansion A.J 1 := by
  apply Dirichlet.expansion_of_embedding _ A.injective (A.pivot_dense d)
  obtain ⟨K,hK,hb⟩ := h
  apply (isCompactOperator_iff_image_ball_subset_compact _ zero_lt_one).mpr
  refine ⟨K,hK,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  by_contra hn
  have ho := (Metric.isOpen_ball.inter (hK.isClosed.isOpen_compl.preimage A.J.continuous)).mem_nhds
    (show u ∈ Metric.ball (0 : A.E) 1 ∩ A.J ⁻¹' Kᶜ from ⟨hu,hn⟩)
  obtain ⟨_,⟨hx,hx'⟩,v,rfl⟩ := mem_closure_iff_nhds.mp (A.dense u) _ ho
  apply hx'
  rw [A.incl]
  apply hb
  rw [← A.metric,real_inner_self_eq_norm_sq]
  rw [Metric.mem_ball,dist_zero_right] at hx
  nlinarith [norm_nonneg (A.lift v)]


section Charts
open ExpandedFA.Distributions ExpandedFA.Sobolev TopologicalSpace

structure Patch (M : Manifold) where
  o : M
  χ : M → ℝ
  smooth : ScalarOn M univ χ
  compact : HasCompactSupport χ
  sub : tsupport χ ⊆ (chart o).source

namespace Patch
variable (P : Patch M)

def region := chart P.o '' tsupport P.χ

lemma region_compact : IsCompact P.region :=
  P.compact.image_of_continuousOn ((continuousOn_extChartAt P.o).mono P.sub)

lemma target : P.region ⊆ (chart P.o).target :=
  image_subset_iff.mpr fun _ h => (chart P.o).map_source (P.sub h)

def piece (u : core D) : core D :=
  ⟨fun x => P.χ x * u.val x,P.smooth.mul u.property.1,
    P.compact.of_isClosed_subset isClosed_closure
      (closure_mono (Function.support_mul_subset_left _ _)),
    (closure_mono (Function.support_mul_subset_right _ _)).trans u.property.2.2⟩

lemma piece_support (u : core D) : tsupport (P.piece u).val ⊆ tsupport P.χ :=
  closure_mono (Function.support_mul_subset_left _ _)

lemma loc_support (u : core D) :
    tsupport (Dirichlet.localize P.o (P.piece u).val) ⊆ P.region := by
  apply closure_minimal _ P.region_compact.isClosed
  intro y hy
  have ht : y ∈ (chart P.o).target := by
    by_contra hn
    exact hy (indicator_of_notMem hn _)
  refine ⟨_,P.piece_support u (subset_tsupport _ ?_),(chart P.o).right_inv ht⟩
  exact fun h => hy ((indicator_of_mem ht _).trans h)

def test (d : Domain D q) (u : core D) : Tests ℝ (⊤ : Opens (X M)) := by
  refine ⟨Dirichlet.localize P.o (P.piece u).val,contDiff_iff_contDiffAt.mpr ?_,
    P.region_compact.of_isClosed_subset isClosed_closure (P.loc_support u),subset_univ _⟩
  intro y
  by_cases hy : y ∈ (chart P.o).target
  · have hm := (contMDiffOn_univ.mp (P.piece u).property.1).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) P.o)
    have hn := (chart_target_open d.ambient P.o).mem_nhds hy
    apply ((contMDiffOn_iff_contDiffOn.mp hm).contDiffAt hn).congr_of_eventuallyEq
    filter_upwards [hn] with z hz using indicator_of_mem hz _
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (P.target (P.loc_support u h))))

lemma test_val (d : Domain D q) (u : core D) {x : M} (hx : x ∈ (chart P.o).source) :
    P.test d u (chart P.o x) = P.χ x * u.val x := by
  change Dirichlet.localize _ _ _ = _
  rw [Dirichlet.localize,indicator_of_mem ((chart P.o).map_source hx),
    Function.comp_apply,(chart P.o).left_inv hx]
  rfl

lemma test_deriv (d : Domain D q) (u : core D) (i : Fin M.dim) {x : M}
    (hx : x ∈ (chart P.o).source) :
    fderiv ℝ (P.test d u) (chart P.o x) (Pi.basisFun ℝ (Fin M.dim) i) =
    Geometry.d (P.piece u).val x (WeakEmbedding.coordinateFrame P.o x i) := by
  have ht := (chart_target_open d.ambient P.o).mem_nhds ((chart P.o).map_source hx)
  have he : ⇑(P.test d u) =ᶠ[𝓝 (chart P.o x)] (P.piece u).val ∘ (chart P.o).symm :=
    (eventually_mem_set.mpr ht).mono fun _ h => indicator_of_mem h _
  rw [he.fderiv_eq]
  have eq := Dirichlet.chart_derivative P.o (ambientTest d (P.piece u)) i
    (mem_interior_iff_mem_nhds.mpr ht)
  rw [(chart P.o).left_inv hx] at eq
  exact eq


lemma energy_int (V : Volume G) (d : Domain D q) (u : core D) :
    Integrable (Dirichlet.densitySq G (ambientTest d u)) V.measure.μ ∧
    (∫ x, Dirichlet.densitySq G (ambientTest d u) x ∂V.measure.μ) = form V u u := by
  let := locally_finite V
  have hs : Function.support (Dirichlet.densitySq G (ambientTest d u)) ⊆ tsupport u.val := by
    apply Function.support_subset_iff'.mpr
    intro x hx
    have he : u.val =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    change G.g x (gradient G u.val x) (gradient G u.val x) + u.val x ^ 2 = 0
    rw [Dirichlet.gradient_pair]
    simp [Geometry.d,he.mfderiv_eq,he.eq_of_nhds]
    exact zero_add (0 : ℝ)
  refine ⟨(Dirichlet.densitySq_cont _ _).integrable_of_hasCompactSupport
    (u.property.2.1.of_isClosed_subset isClosed_closure (closure_minimal hs (isClosed_tsupport _))),?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (Function.support_subset_iff'.mp (hs.trans u.property.2.2))]
  simp [Dirichlet.densitySq,form,ambientTest,sq]

/-- A pointwise chart bound controls the whole-space norm uniformly over the
energy unit ball. Only the cutoff has to be supported in this chart. -/
lemma test_estimate (V : Volume G) (d : Domain D q)
    (Q : core D → Tests ℝ (⊤ : Opens (X M))) (hs : ∀ u, tsupport (Q u) ⊆ P.region)
    (A : M → ℝ) (ha : ContinuousOn A (tsupport P.χ))
    (hb : ∀ u x, x ∈ tsupport P.χ → Q u (chart P.o x) ^ 2 ≤
      A x * Dirichlet.densitySq G (ambientTest d u) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, form V u u ≤ 1 → ‖testToDomainLp (p := 2) (Q u)‖ ≤ C := by
  classical
  let e := chart P.o
  let r := rho V.density P.o
  have hr : ContinuousOn r e.source := KernelInterior.rho_cont V _
  have pos (x) (h : x ∈ e.source) : 0 < r x := WeakEmbedding.rho_positive _ _ _ h
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport P.χ) from P.compact).bddAbove_image
    (ha.div (hr.mono P.sub) fun x hx => (pos _ (P.sub hx)).ne')
  refine ⟨Real.sqrt |C|,Real.sqrt_nonneg _,?_⟩
  intro u hu
  let R := e.source.indicator (fun x => (Q u (e x))^2 / r x)
  have hR : Function.support R ⊆ tsupport P.χ := by
    intro x hx
    have he : x ∈ e.source := by by_contra h; exact hx (indicator_of_notMem h _)
    have hn : Q u (e x) ≠ 0 := by intro h; apply hx; simp [R,he,h]
    obtain ⟨z,hz,hzx⟩ := hs u (subset_tsupport _ hn)
    exact e.injOn (P.sub hz) he hzx ▸ hz
  have hc : Continuous R := by
    apply Dirichlet.continuous_of_local (isOpen_extChartAt_source P.o)
      ((closure_minimal hR (isClosed_tsupport _)).trans P.sub)
    apply ((((Q u).continuous.comp_continuousOn (continuousOn_extChartAt P.o)).pow 2).div
      hr fun x hx => (pos x hx).ne').congr
    exact fun _ h => indicator_of_mem h _
  have eq : (∫ x, R x ∂V.measure.μ) = ∫ y, (Q u y)^2 := by
    rw [Dirichlet.chart_integral V.measure _ hc (hR.trans P.sub),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target) (f := fun y => Q u y ^ 2)
        (fun y hy => by
          have h : y ∉ tsupport (Q u) := fun hh => hy (P.target (hs u hh))
          simp [image_eq_zero_of_notMem_tsupport h])]
    apply setIntegral_congr_fun (Dirichlet.chart_meas _)
    intro y hy
    change r (e.symm y) * R (e.symm y) = _
    simp only [R,indicator_of_mem (e.map_target hy),e.right_inv hy]
    exact mul_div_cancel₀ _ (pos _ (e.map_target hy)).ne'
  obtain ⟨hi,he⟩ := energy_int V d u
  let := locally_finite V
  have ir := hc.integrable_of_hasCompactSupport (μ := V.measure.μ)
    (P.compact.of_isClosed_subset isClosed_closure (closure_minimal hR (isClosed_tsupport _)))
  apply Real.le_sqrt_of_sq_le
  rw [Dirichlet.test_norm_sq,← eq]
  refine (integral_mono ir (hi.const_mul |C|) ?_).trans ?_
  · intro x
    have hn := Dirichlet.densitySq_nonneg G (ambientTest d u) x
    by_cases hx : x ∈ tsupport P.χ
    · rw [show R x = _ from indicator_of_mem (P.sub hx) _]
      have h : A x / r x ≤ |C| := (hC (mem_image_of_mem _ hx)).trans (le_abs_self C)
      rw [div_le_iff₀ (pos x (P.sub hx))] at h ⊢
      exact (hb u x hx).trans ((mul_le_mul_of_nonneg_right h hn).trans_eq (by ring))
    · rw [Function.support_subset_iff'.mp hR x hx]
      exact mul_nonneg (abs_nonneg _) hn
  · rw [integral_const_mul,he]
    exact mul_le_of_le_one_right (abs_nonneg _) hu

lemma derivative_estimate (V : Volume G) (d : Domain D q) (i : Fin M.dim) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, form V u u ≤ 1 →
      ‖testToDomainLp (p := 2) (testPartialCLM [i] (P.test d u))‖ ≤ C := by
  let b := fun x => WeakEmbedding.coordinateFrame P.o x i
  let A := fun x => 2 * P.χ x ^ 2 * G.g x (b x) (b x) + 2 * (Geometry.d P.χ x (b x))^2
  have hv := WeakEmbedding.coordinateFrame_smooth P.o i
  have ha : ContinuousOn A (tsupport P.χ) :=
    ((continuousOn_const.mul (((cont P.smooth).continuousOn).pow 2)).mul
      ((G.smooth _ (isOpen_extChartAt_source P.o) _ _ hv hv).continuousOn.mono P.sub)).add
        (continuousOn_const.mul
          (((Dirichlet.scalar_derivative_smooth P.χ P.smooth hv).continuousOn.mono P.sub).pow 2))
  let v := Pi.basisFun ℝ (Fin M.dim) i
  have eq (u : core D) : ⇑(testPartialCLM [i] (P.test d u)) =
      fun y => fderiv ℝ (P.test d u) y v :=
    funext fun y => by simpa only [v,Pi.basisFun_apply,coordinateVector] using
      testPartial_single_apply i (P.test d u) y
  apply P.test_estimate V d (fun u => testPartialCLM [i] (P.test d u)) _ A ha
  · intro u x hx
    rw [eq]
    dsimp only [v]
    rw [P.test_deriv d u i (P.sub hx)]
    exact Dirichlet.cut_derivative_bound G P.χ P.smooth (ambientTest d u) x (b x)
  · intro u
    rw [eq]
    exact (tsupport_fderiv_apply_subset ℝ v).trans (P.loc_support u)

lemma bounded (V : Volume G) (d : Domain D q) :
    Bornology.IsBounded ((fun u => testToSobolev (p := 2) 1 (P.test d u)) ''
      {u | form V u u ≤ 1}) := by
  have val := P.test_estimate V d (P.test d) P.loc_support (fun x => P.χ x ^ 2)
    ((cont P.smooth).continuousOn.pow 2) (by
      intro u x hx
      rw [P.test_val d u (P.sub hx),mul_pow]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Dirichlet.metric_nonneg G x _)) (sq_nonneg _))
  obtain ⟨C,hC,hv⟩ := val
  choose B hB hb using P.derivative_estimate V d
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨(Fintype.card (DerivativeIndex M.dim 1) : ℝ) * (C + ∑ i, B i),?_⟩
  rintro _ ⟨u,hu,rfl⟩
  apply Rellich.testToSobolev_norm_le_first_order
  · exact (hv u hu).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB i))
  · intro i
    exact (hb i u hu).trans ((Finset.single_le_sum (fun j _ => hB j)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left hC))


def sample (d : Domain D q) (u : core D) :=
  lpRestrict 2 volume P.region
    (Rellich.wholeUnderlying (testToSobolev (p := 2) 1 (P.test d u)))

lemma sample_repr (d : Domain D q) (u : core D) :
    ⇑(P.sample d u) =ᵐ[volume.restrict P.region] ⇑(P.test d u) := by
  let t := testToSobolev (p := 2) 1 (P.test d u)
  refine (lpRestrict_representative _ (Rellich.wholeUnderlying t)).trans
    (ae_restrict_of_ae ((Rellich.wholeUnderlying_coe t).trans ?_))
  simp only [t,testToSobolev_underlying]
  simpa only [Opens.coe_top,Measure.restrict_univ] using testToDomainLp_coe (p := 2) (P.test d u)

/-- On a compact patch the inverse coordinate map transfers Euclidean L²
convergence to the restricted geometric volume. -/
lemma compare_dist (V : Volume G) (d : Domain D q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : core D,
      dist (embed V D (P.piece u)) (embed V D (P.piece v)) ≤
        C * dist (P.sample d u) (P.sample d v) := by
  let e := chart P.o
  let r := rho V.density P.o ∘ e.symm
  have hr : ContinuousOn r P.region :=
    ((KernelInterior.rho_cont V P.o).comp (continuousOn_extChartAt_symm P.o)
      e.mapsTo_symm).mono P.target
  obtain ⟨B,hB⟩ := P.region_compact.bddAbove_image hr
  let C := |B| + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hc,?_⟩
  intro u v
  let F := fun x => ((P.piece u).val x - (P.piece v).val x)^2
  have cf : Continuous F := ((core_cont _).sub (core_cont _)).pow 2
  have zero (x) (hx : x ∉ tsupport P.χ) : F x = 0 := by
    simp [F,piece,image_eq_zero_of_notMem_tsupport hx]
  have hD (x) (hx : x ∉ D) : F x = 0 := by
    have hz (p : core D) : p.val x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (p.property.2.2 h))
    simp only [F,hz,sub_self,zero_pow (by decide : 2 ≠ 0)]
  let Q := fun y => (P.test d u y - P.test d v y)^2
  have hQ : Continuous Q := ((P.test d u).continuous.sub (P.test d v).continuous).pow 2
  have eq : (∫ x in D, F x ∂V.measure.μ) = ∫ y in P.region, r y * Q y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hD,
      Dirichlet.chart_integral V.measure P.o cf
        ((Function.support_subset_iff'.mpr zero).trans P.sub)]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (Dirichlet.chart_meas P.o) P.target]
    · apply setIntegral_congr_fun P.region_compact.measurableSet
      intro y hy
      have he (p : core D) : P.test d p y = (P.piece p).val (e.symm y) := by
        have h := P.test_val d p (e.map_target (P.target hy))
        rw [e.right_inv (P.target hy)] at h
        exact h
      simp only [r,Q,F,Function.comp_apply,he]
      rfl
    · rintro y ⟨hy,hn⟩
      have ht : e.symm y ∉ tsupport P.χ := fun h => hn ⟨_,h,e.right_inv hy⟩
      rw [zero _ ht,mul_zero]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
  rw [Dirichlet.dist_sq_repr _ _ (embed_ae V _) (embed_ae V _),mul_pow,Real.sq_sqrt hc.le,
    Dirichlet.dist_sq_repr _ _ (P.sample_repr d u) (P.sample_repr d v)]
  change (∫ x in D, F x ∂V.measure.μ) ≤ C * ∫ y in P.region, Q y
  rw [eq,← integral_const_mul]
  exact setIntegral_mono_on ((hr.mul hQ.continuousOn).integrableOn_compact P.region_compact)
    ((continuous_const.mul hQ).continuousOn.integrableOn_compact P.region_compact)
    P.region_compact.measurableSet fun y hy =>
      mul_le_mul_of_nonneg_right ((hB (mem_image_of_mem _ hy)).trans
        ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) (sq_nonneg _)


lemma compact_image (V : Volume G) (d : Domain D q) :
    ∃ K : Set (Lp ℝ 2 (V.measure.μ.restrict D)), IsCompact K ∧
      ∀ u, form V u u ≤ 1 → embed V D (P.piece u) ∈ K := by
  let S := {u : core D | form V u u ≤ 1}
  let T (u : core D) := embed V D (P.piece u)
  have hc : IsCompact (closure (P.sample d '' S)) := by
    have h := Rellich.local_lp_compactness ℝ M.dim 2 (by simp) _
      (P.bounded V d) _ P.region_compact.measurableSet P.region_compact.isBounded
    rw [image_image] at h
    exact h
  refine ⟨closure (T '' S),Rellich.compact_closure_of_subsequences ?_,
    fun u hu => subset_closure ⟨u,hu,rfl⟩⟩
  intro x hx
  choose u h e using hx
  obtain ⟨y,_,σ,hσ,hy⟩ := hc.tendsto_subseq (x := fun n => P.sample d (u n))
    (fun n => subset_closure ⟨u n,h n,rfl⟩)
  obtain ⟨C,hC,hd⟩ := P.compare_dist V d
  have c : CauchySeq (x ∘ σ) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / C) (div_pos hε hC)
    refine ⟨N,fun m hm n hn => ?_⟩
    simp only [Function.comp_apply,← e]
    exact (hd _ _).trans_lt ((lt_div_iff₀' hC).mp (hN m hm n hn))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨z,σ,hσ,hz⟩

end Patch
end Charts

theorem core_rellich (V : Volume G) (d : Domain D q) :
    ∃ K : Set (Lp ℝ 2 (V.measure.μ.restrict D)), IsCompact K ∧
      ∀ u, form V u u ≤ 1 → embed V D u ∈ K := by
  obtain ⟨I,hI,o,χ,hs,ht,hc,h1⟩ := compact_partition d.compact
  let P : I → Patch M := fun i => ⟨o i,χ i,hs i,hc i,ht i⟩
  choose K hK hb using fun i => (P i).compact_image V d
  let F (z : I → Lp ℝ 2 (V.measure.μ.restrict D)) := ∑ i, z i
  have cf : Continuous F := continuous_finsetSum _ fun i _ => continuous_apply i
  refine ⟨_,(isCompact_pi_infinite hK).image cf,?_⟩
  intro u hu
  refine ⟨fun i => embed V D ((P i).piece u),fun i => hb i _ hu,?_⟩
  unfold F
  rw [← map_sum]
  apply congrArg (embed V D)
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sum,Finset.sum_apply]
  change (∑ i, χ i x * u.val x) = u.val x
  rw [← Finset.sum_mul]
  by_cases hx : x ∈ closure D
  · rw [h1 x hx,one_mul]
  · have hz : u.val x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (subset_closure (u.property.2.2 h)))
    rw [hz,mul_zero]

/-- The eigenbasis here belongs to the closure of compactly supported
functions on the open domain in the shifted Dirichlet norm. -/
theorem domain_spectrum (V : Volume G) (d : Domain D q) (A : EnergySpace V D) :
    Dirichlet.Expansion A.J 1 :=
  A.expansion d (core_rellich V d)


section Forward

lemma ratio_smooth (V : Volume G) (W : Volume H) : ScalarOn M univ (ratio G H) := by
  intro x _
  have ho := (isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x)
  have h := ((WeakEmbedding.rho_smooth V.density x).div₀
    (WeakEmbedding.rho_smooth W.density x)
    (fun y hy => (WeakEmbedding.rho_positive _ x y hy).ne')).contMDiffAt ho
  exact (h.congr_of_eventuallyEq ((eventually_mem_set.mpr ho).mono
    fun _ hx => (rhoRatio V W x hx).symm)).contMDiffWithinAt

lemma ratio_positive (V : Volume G) (W : Volume H) (x : M) : 0 < ratio G H x :=
  div_pos (metric_density_pos V x) (metric_density_pos W x)

lemma integrable_domain (V : Volume G) (d : Domain D q) {p : M → ℝ} (hp : Continuous p) :
    Integrable p (V.measure.μ.restrict D) := by
  let := finite_domain V d
  exact (mem_pivot V d hp).integrable (by norm_num)

lemma volume_integral (V : Volume G) (W : Volume H) (d : Domain D q) (p : M → ℝ) :
    (∫ x in D, p x ∂V.measure.μ) = ∫ x in D, ratio G H x * p x ∂W.measure.μ := by
  have hc := cont (ratio_smooth V W)
  rw [volume_change V W hc,restrict_withDensity d.opened.measurableSet,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun x => ENNReal.ofReal (ratio G H x)) from
        (ENNReal.continuous_ofReal.comp hc).measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (ratio_positive V W x).le,smul_eq_mul]

/-- G is the evolving metric, H the fixed reference metric. -/
def heatDensity (G H : RiemannianMetric M) (u v : core D) (x : M) :=
  Geometry.d v.val x (gradient G u.val x) +
    v.val x * (Geometry.d (ratio H G) x (gradient G u.val x) / ratio H G x)

lemma heat_cont (V : Volume G) (W : Volume H) (u v : core D) :
    Continuous (heatDensity G H u v) := by
  have hu := gradient_smooth G u.property.1
  have hs := ratio_smooth W V
  exact (cont (directional_smooth isOpen_univ v.property.1 hu)).add
    ((core_cont v).mul ((cont (directional_smooth isOpen_univ hs hu)).div
      (cont hs) (fun x => (ratio_positive W V x).ne')))

lemma forward_green (V : Volume G) (W : Volume H) (d : Domain D q) (u v : core D) :
    forward G W u v = ∫ x in D, heatDensity G H u v x ∂W.measure.μ := by
  let s := ratio H G
  let w := fun x => s x * v.val x
  have hs := ratio_smooth W V
  have hw : ScalarOn M univ w := hs.mul v.property.1
  have hsub : tsupport w ⊆ tsupport v.val :=
    closure_mono (Function.support_mul_subset_right _ _)
  have hc : HasCompactSupport w :=
    v.property.2.1.of_isClosed_subset isClosed_closure hsub
  have eq : (∫ x in D, greenTerm G w u.val x ∂V.measure.μ) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (Function.support_subset_iff'.mp
        ((green_support G w u.val).trans (hsub.trans v.property.2.2)))]
    exact green_zero d.ambient V hw u.property.1 hc
  have hf := integrable_domain W d (p := fun y => -laplacian G u.val y * v.val y) ((cont (lapSmooth G u.property.1)).neg.mul (core_cont v))
  have hh := integrable_domain W d (heat_cont V W u v)
  unfold forward
  apply sub_eq_zero.mp
  rw [← integral_sub hf hh,volume_integral W V d]
  suffices h : (∫ x in D, ratio H G x * ((fun y => -laplacian G u.val y * v.val y) -
      heatDensity G H u v) x ∂V.measure.μ) = -∫ x in D, greenTerm G w u.val x ∂V.measure.μ by
    rw [eq,neg_zero] at h
    exact h
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have hp := (ratio_positive W V x).ne'
  have hd := TensorCalculus.d_mul
    ((hs.contMDiffAt (x := x) univ_mem).mdifferentiableAt (by simp))
    ((v.property.1.contMDiffAt univ_mem).mdifferentiableAt (by simp)) (gradient G u.val x)
  simp only [Pi.sub_apply,heatDensity,greenTerm,w,s,hd]
  field_simp
  ring

lemma heat_flip (G H : RiemannianMetric M) (u v : core D) (x : M) :
    heatDensity G H u v x = Geometry.d u.val x (gradient G v.val x) +
      v.val x * (Geometry.d u.val x (gradient G (ratio H G) x) / ratio H G x) := by
  unfold heatDensity
  rw [← gradPair G v.val,← gradPair G (ratio H G),Dirichlet.gradient_pair,
    Dirichlet.gradient_pair]

lemma core_diff (u : core D) (x : M) : DiffScalar x u.val :=
  (u.property.1.contMDiffAt univ_mem).mdifferentiableAt (by simp)

lemma core_d_smul (c : ℝ) (u : core D) (x : M) (v : Tangent M x) :
    Geometry.d (c • u).val x v = c * Geometry.d u.val x v := by
  change Geometry.d (fun y => c * u.val y) x v = _
  rw [TensorCalculus.d_mul (f := fun _ => c) mdifferentiableAt_const (core_diff u x)]
  simp [Geometry.d]
  exact mul_zero _

def heatForm (V : Volume G) (W : Volume H) (d : Domain D q) :
    core D →ₗ[ℝ] core D →ₗ[ℝ] ℝ where
  toFun u := {
    toFun := forward G W u
    map_add' := by
      intro v w
      have hi (p : core D) := integrable_domain W d (p := fun y => -laplacian G u.val y * p.val y)
        ((cont (lapSmooth G u.property.1)).neg.mul (core_cont p))
      unfold forward
      rw [← integral_add (hi v) (hi w)]
      apply integral_congr_ae
      filter_upwards with x
      exact mul_add _ _ _
    map_smul' := by
      intro c v
      change forward G W u (c • v) = c * forward G W u v
      unfold forward
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      exact mul_left_comm _ _ _ }
  map_add' := by
    intro u w
    apply LinearMap.ext
    intro v
    change forward G W (u+w) v = forward G W u v + forward G W w v
    simp only [forward_green V W d]
    rw [← integral_add (integrable_domain W d (heat_cont V W u v))
      (integrable_domain W d (heat_cont V W w v))]
    apply integral_congr_ae
    filter_upwards with x
    have h (Y : Tangent M x) : Geometry.d (u+w).val x Y =
        Geometry.d u.val x Y + Geometry.d w.val x Y :=
      TensorCalculus.d_add (core_diff u x) (core_diff w x) Y
    simp only [heat_flip,h]
    ring
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro v
    change forward G W (c • u) v = c * forward G W u v
    simp only [forward_green V W d]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [heat_flip,core_d_smul]
    ring

end Forward

namespace EnergySpace
variable {V : Volume G} (A : EnergySpace V D)

lemma lift_injective (d : Domain D q) : Function.Injective A.lift := by
  intro u v h
  apply embed_injective V d.opened
  rw [← A.incl,← A.incl,h]

lemma lift_norm (u : core D) : ‖A.lift u‖ ^ 2 = form V u u := by
  rw [← real_inner_self_eq_norm_sq,A.metric]

lemma extend_form {B : core D →ₗ[ℝ] core D →ₗ[ℝ] ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hb : ∀ u v, ‖B u v‖ ≤ C * ‖A.lift u‖ * ‖A.lift v‖) :
    ∃ F : A.E →L[ℝ] A.E →L[ℝ] ℝ, ∀ u v, F (A.lift u) (A.lift v) = B u v := by
  let T := fun u => (B u).extendOfNorm A.lift
  have ht (u v) : T u (A.lift v) = B u v :=
    LinearMap.extendOfNorm_eq A.dense ⟨_,hb u⟩ v
  have eq (f g : A.E →L[ℝ] ℝ) (h : ∀ v, f (A.lift v) = g (A.lift v)) : f = g := by
    apply DFunLike.coe_injective
    exact A.dense.equalizer f.continuous g.continuous (funext h)
  let L : core D →ₗ[ℝ] A.E →L[ℝ] ℝ := {
    toFun := T
    map_add' := fun u v => eq _ _ fun w => by simp [ht]
    map_smul' := fun c v => eq _ _ fun w => by simp [ht] }
  have bound (u : core D) : ‖L u‖ ≤ C * ‖A.lift u‖ :=
    LinearMap.opNorm_extendOfNorm_le A.dense (mul_nonneg hc (norm_nonneg _)) (hb u)
  refine ⟨L.extendOfNorm A.lift,fun u v => ?_⟩
  rw [LinearMap.extendOfNorm_eq A.dense ⟨C,bound⟩]
  exact ht u v

lemma norm_on_core (F : A.E →L[ℝ] A.E →L[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ u v, ‖F (A.lift u) (A.lift v)‖ ≤ C * ‖A.lift u‖ * ‖A.lift v‖) :
    ‖F‖ ≤ C := by
  apply F.opNorm_le_bound₂ hc
  exact A.dense.induction_on₂ (p := fun u v => ‖F u v‖ ≤ C * ‖u‖ * ‖v‖)
    (isClosed_le (by fun_prop) (by fun_prop)) h

lemma coercive_on_core (F : A.E →L[ℝ] A.E →L[ℝ] ℝ) {β γ : ℝ}
    (h : ∀ u, β * form V u u ≤ F (A.lift u) (A.lift u) + γ * ‖embed V D u‖^2) :
    ∀ y, β * ‖y‖^2 ≤ F y y + γ * ‖A.J y‖^2 := by
  intro y
  refine A.dense.induction_on (p := fun z => β * ‖z‖^2 ≤ F z z + γ * ‖A.J z‖^2) y ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro u
    rw [A.lift_norm,A.incl]
    exact h u

end EnergySpace

namespace Coeff
open WeakEmbedding
abbrev Jet (M : Manifold) := X M × ℝ
def jet (o x : M) (f : M → ℝ) : Jet M :=
  (fun i => Geometry.d f x (coordinateFrame o x i),f x)
def invGram (G : RiemannianMetric M) (o x : M) :=
  (gram G x (coordinateFrame o x))⁻¹
def weight (G H : RiemannianMetric M) (o x : M) (i : Fin M.dim) :=
  Geometry.d (ratio H G) x (coordinateFrame o x i) / ratio H G x
def coeff (G H : RiemannianMetric M) (o x : M) (u v : Jet M) :=
  ∑ i, ((invGram G o x).mulVec u.1 i) * (v.1 i + v.2 * weight G H o x i)
def energy (H : RiemannianMetric M) (o x : M) (u : Jet M) :=
  u.1 ⬝ᵥ (invGram H o x).mulVec u.1 + u.2 ^ 2

lemma jet_eval (o x : M) (G : RiemannianMetric M) (f k : M → ℝ) :
    Geometry.d k x (gradient G f x) =
      ∑ i, (invGram G o x).mulVec (jet o x f).1 i * (jet o x k).1 i := by
  rw [Dirichlet.gradient_solve G f x (coordinateFrame o x)]
  simp only [Dirichlet.solve,Geometry.d,map_sum,map_smul,invGram,jet]
  rfl

lemma coeff_eval (o x : M) (G H : RiemannianMetric M) (u v : core D) :
    coeff G H o x (jet o x u.val) (jet o x v.val) = heatDensity G H u v x := by
  rw [heatDensity,jet_eval o,jet_eval o]
  simp only [coeff,jet,weight,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma energy_eval (o x : M) (G : RiemannianMetric M) (u : M → ℝ) :
    energy G o x (jet o x u) = G.g x (gradient G u x) (gradient G u x) + u x ^ 2 := by
  rw [Dirichlet.gradient_pair,jet_eval o]
  simp only [energy,dotProduct,jet,mul_comm]

lemma principal_pos (o x : M) (G : RiemannianMetric M) {u : X M} (hu : u ≠ 0) :
    0 < u ⬝ᵥ (invGram G o x).mulVec u := by
  simpa only [star_trivial,invGram] using
    (Dirichlet.gram_positive G x (coordinateFrame o x)).inv.dotProduct_mulVec_pos hu

lemma energy_pos (o x : M) (G : RiemannianMetric M) {u : Jet M} (hu : u ≠ 0) :
    0 < energy G o x u := by
  by_cases h : u.1 = 0
  · have h' : u.2 ≠ 0 := fun he => hu (Prod.ext h he)
    simpa [energy,h] using sq_pos_of_ne_zero h'
  exact add_pos_of_pos_of_nonneg (principal_pos o x G h) (sq_nonneg _)

lemma coeff_diag_pos (o x : M) (G H : RiemannianMetric M) {u : Jet M}
    (hu : u ≠ 0) (hz : u.2 = 0) : 0 < coeff G H o x u u := by
  simpa only [coeff,hz,zero_mul,add_zero,dotProduct,mul_comm] using
    principal_pos o x G (show u.1 ≠ 0 from fun h => hu (Prod.ext h hz))

lemma energy_smul (o x : M) (H : RiemannianMetric M) (c : ℝ) (u : Jet M) :
    energy H o x (c • u) = c^2 * energy H o x u := by
  simp only [energy,Prod.smul_fst,Prod.smul_snd,Matrix.mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul]
  ring

lemma coeff_smul (o x : M) (G H : RiemannianMetric M) (c r : ℝ) (u v : Jet M) :
    coeff G H o x (c • u) (r • v) = c * r * coeff G H o x u v := by
  simp only [coeff,Prod.smul_fst,Prod.smul_snd,Matrix.mulVec_smul,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring


lemma uniform_event {Y Z : Type} [TopologicalSpace Y] {K : Set Y} (hk : IsCompact K)
    (l : Filter Z) (P : Z → Y → Prop)
    (h : ∀ x ∈ K, ∀ᶠ p in l ×ˢ 𝓝[K] x, P p.1 p.2) :
    ∀ᶠ z in l, ∀ x ∈ K, P z x := by
  refine hk.induction_on (p := fun s => ∀ᶠ z in l, ∀ x ∈ s, P z x)
    (by simp) (fun _ _ hsub e => e.mono fun _ hz x hx => hz x (hsub hx)) ?_ ?_
  · intro s t e f
    filter_upwards [e,f] with z hz kz x hx
    exact hx.elim (hz x) (kz x)
  · intro x hx
    obtain ⟨U,hU,W,hW,hs⟩ := mem_prod_iff.mp (h x hx)
    exact ⟨W,hW,Filter.mem_of_superset hU fun z hz y hy => hs (show (z,y) ∈ U ×ˢ W from ⟨hz,hy⟩)⟩

variable {g : ℝ → RiemannianMetric M} {a b : ℝ}

lemma gram_cont (hg : SmoothMetrics g (Icc a b)) (o : M) (i j : Fin M.dim) :
    ContinuousOn (fun p : ℝ × M => invGram (g p.1) o p.2 i j)
      (Icc a b ×ˢ (chart o).source) := by
  intro p hp
  let A := fun z : ℝ × M => gram (g z.1) z.2 (coordinateFrame o z.2)
  have ht : Tendsto A (𝓝[Icc a b ×ˢ (chart o).source] p) (𝓝 (A p)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_pi_nhds.mpr
    intro l
    exact (hg _ (isOpen_extChartAt_source o) _ _ (coordinateFrame_smooth o k)
      (coordinateFrame_smooth o l)).continuousOn p hp
  have hi : ContinuousAt Inv.inv (A p) := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (Dirichlet.gram_positive _ _ _).det_pos.ne'
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hi.tendsto.comp ht) i) j

lemma weight_cont (V : ∀ t, Volume (g t)) (hg : SmoothMetrics g (Icc a b))
    (o : M) (i : Fin M.dim) :
    ContinuousOn (fun p : ℝ × M => weight (g p.1) (g b) o p.2 i)
      (Icc a b ×ˢ (chart o).source) := by
  have hj : Joint (Icc a b) (fun t => ratio (g b) (g t)) := by
    have inv := (ratioJoint V hg b).inv₀ (fun p _ => (ratio_positive (V p.1) (V b) p.2).ne')
    apply inv.congr
    intro p _
    simp [ratio]
  have hs := hj.mono (prod_mono (Subset.refl _) (subset_univ (chart o).source))
  have hd := Support.SpatialTimeDerivative.spatialSmooth
    (F := fun t => ratio (g b) (g t)) (isOpen_extChartAt_source o)
      (convex_Icc a b) hs (coordinateFrame_smooth o i)
  exact hd.continuousOn.div hs.continuousOn fun p _ => (ratio_positive (V b) (V p.1) p.2).ne'

private lemma cont_product {Y : Type} [TopologicalSpace Y] {S : Set Y}
    {A : Y → Matrix (Fin M.dim) (Fin M.dim) ℝ} {w : Y → X M} {u v : Y → Jet M}
    (ha : ∀ i j, ContinuousOn (fun y => A y i j) S)
    (hw : ∀ i, ContinuousOn (fun y => w y i) S)
    (hu : ContinuousOn u S) (hv : ContinuousOn v S) :
    ContinuousOn (fun y => ∑ i, (A y).mulVec (u y).1 i * ((v y).1 i + (v y).2 * w y i)) S := by
  have hu' (j) : ContinuousOn (fun y => (u y).1 j) S :=
    (continuous_apply j).comp_continuousOn hu.fst
  have hv' (j) : ContinuousOn (fun y => (v y).1 j) S :=
    (continuous_apply j).comp_continuousOn hv.fst
  simp only [Matrix.mulVec,dotProduct]
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    (continuousOn_finsetSum Finset.univ fun j _ => (ha i j).mul (hu' j)).mul
      ((hv' i).add (hv.snd.mul (hw i)))

private lemma cont_energy {Y : Type} [TopologicalSpace Y] {S : Set Y}
    {A : Y → Matrix (Fin M.dim) (Fin M.dim) ℝ} {u : Y → Jet M}
    (ha : ∀ i j, ContinuousOn (fun y => A y i j) S)
    (hu : ContinuousOn u S) :
    ContinuousOn (fun y => (u y).1 ⬝ᵥ (A y).mulVec (u y).1 + (u y).2 ^ 2) S := by
  have hu' (j) : ContinuousOn (fun y => (u y).1 j) S :=
    (continuous_apply j).comp_continuousOn hu.fst
  simp only [Matrix.mulVec,dotProduct]
  exact (continuousOn_finsetSum Finset.univ fun i _ => (hu' i).mul
    (continuousOn_finsetSum Finset.univ fun j _ => (ha i j).mul (hu' j))).add (hu.snd.pow 2)

set_option maxHeartbeats 240000
private lemma comp_field {Y : Type} [TopologicalSpace Y] {S : Set Y}
    {U : Set M} {I : Set ℝ} {t : Y → ℝ} {x : Y → M}
    (ht : ContinuousOn t S) (hx : ContinuousOn x S)
    (h : MapsTo (fun y => (t y,x y)) S (I ×ˢ U)) (f : ℝ → M → ℝ)
    (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (I ×ˢ U)) :
    ContinuousOn (fun y => f (t y) (x y)) S := hf.comp' (ht.prodMk hx) h

lemma gram_field {Y : Type} [TopologicalSpace Y] {S : Set Y}
    (hg : SmoothMetrics g (Icc a b)) (o : M)
    {t : Y → ℝ} {x : Y → M} (ht : ContinuousOn t S) (hx : ContinuousOn x S)
    (hm : MapsTo (fun y => (t y,x y)) S (Icc a b ×ˢ (chart o).source)) (i j : Fin M.dim) :
    ContinuousOn (fun y => invGram (g (t y)) o (x y) i j) S :=
  comp_field ht hx hm (fun t x => invGram (g t) o x i j) (gram_cont hg o i j)

lemma coeff_cont {Y : Type} [TopologicalSpace Y] {S : Set Y}
    (V : ∀ t, Volume (g t)) (hg : SmoothMetrics g (Icc a b)) (o : M)
    {t : Y → ℝ} {x : Y → M} {u v : Y → Jet M}
    (ht : ContinuousOn t S) (hx : ContinuousOn x S)
    (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (h : ∀ y ∈ S, t y ∈ Icc a b ∧ x y ∈ (chart o).source) :
    ContinuousOn (fun y => coeff (g (t y)) (g b) o (x y) (u y) (v y)) S := by
  have hm : MapsTo (fun y => (t y,x y)) S (Icc a b ×ˢ (chart o).source) := fun y hy => h y hy
  have ha (i j) : ContinuousOn (fun y => invGram (g (t y)) o (x y) i j) S :=
    gram_field hg o ht hx hm i j
  have hw (i) : ContinuousOn (fun y => weight (g (t y)) (g b) o (x y) i) S :=
    comp_field ht hx hm (fun t x => weight (g t) (g b) o x i) (weight_cont V hg o i)
  unfold coeff
  exact cont_product (M := M) (A := fun y => invGram (g (t y)) o (x y))
    (w := fun y => weight (g (t y)) (g b) o (x y)) ha hw hu hv

lemma energy_cont {Y : Type} [TopologicalSpace Y] {S : Set Y}
    (hg : SmoothMetrics g (Icc a b)) (hab : a ≤ b) (o : M)
    {x : Y → M} {u : Y → Jet M} (hx : ContinuousOn x S) (hu : ContinuousOn u S)
    (h : ∀ y ∈ S, x y ∈ (chart o).source) :
    ContinuousOn (fun y => energy (g b) o (x y) (u y)) S := by
  have hm : MapsTo (fun y => (b,x y)) S (Icc a b ×ˢ (chart o).source) :=
    fun y hy => ⟨right_mem_Icc.mpr hab,h y hy⟩
  have ha (i j) : ContinuousOn (fun y => invGram (g b) o (x y) i j) S :=
    gram_field hg o (continuousOn_const (c := b)) hx hm i j
  unfold energy
  exact cont_energy (M := M) (A := fun y => invGram (g b) o (x y)) ha hu

lemma penalty {Y : Type} [TopologicalSpace Y] {K : Set Y} (hk : IsCompact K)
    {E F Z : Y → ℝ} (he : ContinuousOn E K) (hf : ContinuousOn F K) (hz : ContinuousOn Z K)
    (hp : ∀ x ∈ K, Z x = 0 → 0 < F x) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x ∈ K, c * E x ≤ F x + c⁻¹ * Z x ^ 2 := by
  apply uniform_event hk
  intro x hx
  let l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝[K] x
  have ht : Tendsto Prod.fst l (𝓝 (0 : ℝ)) :=
    (tendsto_fst.mono_right nhdsWithin_le_nhds)
  have h0 : ∀ᶠ p in l, 0 < p.1 := tendsto_fst.eventually self_mem_nhdsWithin
  have hE := ht.mul ((he x hx).tendsto.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ))))
  have hF := (hf x hx).tendsto.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
  have hZ := (hz x hx).tendsto.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
  by_cases h : Z x = 0
  · filter_upwards [h0,hE.eventually_lt hF (by simpa using hp x hx h)] with p ht hlt
    exact hlt.le.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _)))
  · have he' := ((hE.sub hF).mul ht).eventually_lt (hZ.pow 2)
      (by simpa using sq_pos_of_ne_zero h)
    filter_upwards [h0,he'] with p ht hlt
    rw [← sub_le_iff_le_add',← div_eq_inv_mul,le_div_iff₀ ht]
    exact hlt.le


lemma ne_of_unit {E : Type} [NormedAddCommGroup E] {u : E}
    (h : u ∈ Metric.sphere (0 : E) 1) : u ≠ 0 := by
  intro he
  simp [he] at h

lemma normalize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : u ≠ 0) : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

lemma patch_lower (V : ∀ t, Volume (g t)) (hg : SmoothMetrics g (Icc a b))
    (hab : a ≤ b) (P : Patch M) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc a b, ∀ x ∈ tsupport P.χ, ∀ u : Jet M,
      c * energy (g b) P.o x u ≤ coeff (g t) (g b) P.o x u u + c⁻¹ * u.2 ^ 2 := by
  let S := Icc a b ×ˢ (tsupport P.χ ×ˢ Metric.sphere (0 : Jet M) 1)
  have hk : IsCompact S := isCompact_Icc.prod (P.compact.prod (isCompact_sphere _ _))
  have he := energy_cont hg hab P.o (S := S) continuousOn_snd.fst continuousOn_snd.snd
    (fun _ hy => P.sub hy.2.1)
  have hf := coeff_cont V hg P.o (S := S) continuousOn_fst continuousOn_snd.fst
    continuousOn_snd.snd continuousOn_snd.snd (fun _ hy => ⟨hy.1,P.sub hy.2.1⟩)
  have h := penalty hk he hf continuousOn_snd.snd.snd
    (fun p hp hz => coeff_diag_pos _ _ _ _ (ne_of_unit hp.2.2) hz)
  filter_upwards [h] with c hc t ht x hx u
  by_cases hu : u = 0
  · simp [hu,energy,coeff]
  have H := hc (t,x,‖u‖⁻¹ • u) ⟨ht,hx,normalize hu⟩
  dsimp only at H
  rw [energy_smul,coeff_smul,Prod.smul_snd,smul_eq_mul,mul_pow] at H
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hu)))
  convert H using 1 <;> ring

abbrev Pair (M : Manifold) := Jet M × Jet M
def size (G : RiemannianMetric M) (o x : M) (p : Pair M) :=
  energy G o x p.1 + energy G o x p.2

lemma size_pos (G : RiemannianMetric M) (o x : M) {p : Pair M} (hp : p ≠ 0) :
    0 < size G o x p := by
  unfold size
  by_cases h : p.1 = 0
  · have h' : p.2 ≠ 0 := fun h' => hp (Prod.ext h h')
    have he : energy G o x 0 = 0 := by simp [energy]
    rw [h,he,zero_add]
    exact energy_pos _ _ _ h'
  by_cases k : p.2 = 0
  · have he : energy G o x 0 = 0 := by simp [energy]
    rw [k,he,add_zero]
    exact energy_pos _ _ _ h
  exact add_pos (energy_pos _ _ _ h) (energy_pos _ _ _ k)

lemma unscale {G : RiemannianMetric M} {o x : M} {C : ℝ}
    {B : Pair M → ℝ} (hs : ∀ c p, B (c • p) = c^2 * B p)
    (h : ∀ p ∈ Metric.sphere (0 : Pair M) 1, ‖B p‖ ≤ C * size G o x p)
    (p : Pair M) : ‖B p‖ ≤ C * size G o x p := by
  by_cases hp : p = 0
  · have h0 := hs 0 p
    simp at h0
    simp [hp,h0,size,energy]
  have h' := h _ (normalize hp)
  rw [hs,norm_mul,Real.norm_of_nonneg (sq_nonneg _)] at h'
  simp only [size,Prod.smul_fst,Prod.smul_snd,energy_smul,← mul_add] at h'
  rw [mul_left_comm C] at h'
  exact le_of_mul_le_mul_left h' (sq_pos_of_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hp)))

def locus (P : Patch M) := tsupport P.χ ×ˢ Metric.sphere (0 : Pair M) 1

lemma locus_compact (P : Patch M) : IsCompact (locus P) :=
  P.compact.prod (isCompact_sphere _ _)

lemma size_cont (hg : SmoothMetrics g (Icc a b)) (hab : a ≤ b) (P : Patch M) :
    ContinuousOn (fun p : ℝ × M × Pair M => size (g b) P.o p.2.1 p.2.2)
      (Icc a b ×ˢ locus P) :=
  (energy_cont hg hab P.o continuousOn_snd.fst continuousOn_snd.snd.fst
    (fun _ hp => P.sub hp.2.1)).add
  (energy_cont hg hab P.o continuousOn_snd.fst continuousOn_snd.snd.snd
    (fun _ hp => P.sub hp.2.1))

lemma patch_upper (V : ∀ t, Volume (g t)) (hg : SmoothMetrics g (Icc a b))
    (hab : a ≤ b) (P : Patch M) :
    ∀ᶠ C : ℝ in atTop, ∀ t ∈ Icc a b, ∀ x ∈ tsupport P.χ, ∀ u v : Jet M,
      ‖coeff (g t) (g b) P.o x u v‖ ≤ C * size (g b) P.o x (u,v) := by
  let S := Icc a b ×ˢ locus P
  have hc := coeff_cont V hg P.o (S := S) continuousOn_fst continuousOn_snd.fst
    continuousOn_snd.snd.fst continuousOn_snd.snd.snd (fun _ h => ⟨h.1,P.sub h.2.1⟩)
  obtain ⟨R,hR⟩ := (isCompact_Icc.prod (locus_compact P)).bddAbove_image
    (hc.norm.div (size_cont hg hab P)
      (fun p hp => (size_pos _ _ _ (ne_of_unit hp.2.2)).ne'))
  filter_upwards [eventually_ge_atTop R] with C hC t ht x hx u v
  refine unscale (B := fun p => coeff (g t) (g b) P.o x p.1 p.2)
    (fun c p => by rw [Prod.smul_fst,Prod.smul_snd,coeff_smul,sq]) ?_ (u,v)
  intro p hp
  apply (div_le_iff₀ (size_pos _ _ _ (ne_of_unit hp))).mp
  exact (hR (mem_image_of_mem _ (show (t,x,p) ∈ S from ⟨ht,hx,hp⟩))).trans hC


lemma patch_variation (V : ∀ t, Volume (g t)) (hg : SmoothMetrics g (Icc a b))
    (hab : a ≤ b) (P : Patch M) {s : ℝ} (hs : s ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[Icc a b] s, ∀ x ∈ tsupport P.χ, ∀ u v : Jet M,
      ‖coeff (g t) (g b) P.o x u v - coeff (g s) (g b) P.o x u v‖ ≤
        ε * size (g b) P.o x (u,v) := by
  let S := Icc a b ×ˢ locus P
  have hc := coeff_cont V hg P.o (S := S) continuousOn_fst continuousOn_snd.fst
    continuousOn_snd.snd.fst continuousOn_snd.snd.snd (fun _ h => ⟨h.1,P.sub h.2.1⟩)
  have hc' := coeff_cont V hg P.o (S := S) (continuousOn_const (c := s)) continuousOn_snd.fst
    continuousOn_snd.snd.fst continuousOn_snd.snd.snd (fun _ h => ⟨hs,P.sub h.2.1⟩)
  have hu : ∀ᶠ t in 𝓝[Icc a b] s, ∀ y ∈ locus P,
      ‖coeff (g t) (g b) P.o y.1 y.2.1 y.2.2 - coeff (g s) (g b) P.o y.1 y.2.1 y.2.2‖ ≤
        ε * size (g b) P.o y.1 y.2 := by
    apply uniform_event (locus_compact P)
    intro y hy
    have hmem : (s,y) ∈ S := ⟨hs,hy⟩
    have h := ((hc.sub hc').norm (s,y) hmem).tendsto.eventually_lt
      (((continuousOn_const (c := ε)).mul (size_cont hg hab P)) (s,y) hmem).tendsto
      (by simp only [Pi.sub_apply,Pi.mul_apply,sub_self,norm_zero]
          exact mul_pos hε (size_pos _ _ _ (ne_of_unit hy.2)))
    rw [← nhdsWithin_prod_eq]
    exact h.mono fun _ h => h.le
  filter_upwards [hu] with t ht x hx u v
  refine unscale (B := fun p => coeff (g t) (g b) P.o x p.1 p.2 -
      coeff (g s) (g b) P.o x p.1 p.2) ?_ (fun p hp => ht (x,p) ⟨hx,hp⟩) (u,v)
  intro c p
  rw [Prod.smul_fst,Prod.smul_snd,coeff_smul,coeff_smul,sq,mul_sub]

lemma cover {Z : Type} (d : Domain D q) (l : Filter Z) (R : Z → M → Prop)
    (h : ∀ P : Patch M, ∀ᶠ z in l, ∀ x ∈ tsupport P.χ, R z x) :
    ∀ᶠ z in l, ∀ x ∈ D, R z x := by
  obtain ⟨I,hI,o,χ,hs,ht,hc,h1⟩ := compact_partition d.compact
  let P : I → Patch M := fun i => ⟨o i,χ i,hs i,hc i,ht i⟩
  filter_upwards [eventually_all.mpr (fun i => h (P i))] with z hz x hx
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((h1 x (subset_closure hx)).trans_ne one_ne_zero)
  exact hz i x (subset_tsupport _ hi)

end Coeff

open Coeff
set_option maxHeartbeats 500000
variable {g : ℝ → RiemannianMetric M} {a b : ℝ}

def pointEnergy (G : RiemannianMetric M) (u : core D) (x : M) :=
  G.g x (gradient G u.val x) (gradient G u.val x) + u.val x ^ 2

lemma lower_bound (V : ∀ t, Volume (g t)) (d : Domain D q)
    (hg : SmoothMetrics g (Icc a b)) (hab : a ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc a b, ∀ x ∈ D, ∀ u : core D,
      c * pointEnergy (g b) u x ≤ heatDensity (g t) (g b) u u x + c⁻¹ * u.val x ^ 2 := by
  have h : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x ∈ D, ∀ t ∈ Icc a b, ∀ u : core D,
      c * pointEnergy (g b) u x ≤ heatDensity (g t) (g b) u u x + c⁻¹ * u.val x ^ 2 := by
    apply Coeff.cover d
    intro P
    filter_upwards [patch_lower V hg hab P] with c hc x hx t ht u
    have h := hc t ht x hx (jet P.o x u.val)
    rw [energy_eval,coeff_eval] at h
    exact h
  obtain ⟨c,hc,he⟩ := ((show ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c from self_mem_nhdsWithin).and h).exists
  exact ⟨c,hc,fun t ht x hx => he x hx t ht⟩

lemma upper_bound (V : ∀ t, Volume (g t)) (d : Domain D q)
    (hg : SmoothMetrics g (Icc a b)) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x ∈ D, ∀ u v : core D,
      ‖heatDensity (g t) (g b) u v x‖ ≤ C * (pointEnergy (g b) u x + pointEnergy (g b) v x) := by
  have h : ∀ᶠ C : ℝ in atTop, ∀ x ∈ D, ∀ t ∈ Icc a b, ∀ u v : core D,
      ‖heatDensity (g t) (g b) u v x‖ ≤ C * (pointEnergy (g b) u x + pointEnergy (g b) v x) := by
    apply Coeff.cover d
    intro P
    filter_upwards [patch_upper V hg hab P] with C hC x hx t ht u v
    have h := hC t ht x hx (jet P.o x u.val) (jet P.o x v.val)
    simp only [Coeff.size,energy_eval,coeff_eval] at h
    exact h
  obtain ⟨C,hC,he⟩ := ((eventually_ge_atTop 0).and h).exists
  exact ⟨C,hC,fun t ht x hx => he x hx t ht⟩

lemma variation_bound (V : ∀ t, Volume (g t)) (d : Domain D q)
    (hg : SmoothMetrics g (Icc a b)) (hab : a ≤ b)
    {s : ℝ} (hs : s ∈ Icc a b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[Icc a b] s, ∀ x ∈ D, ∀ u v : core D,
      ‖heatDensity (g t) (g b) u v x - heatDensity (g s) (g b) u v x‖ ≤
        ε * (pointEnergy (g b) u x + pointEnergy (g b) v x) := by
  apply Coeff.cover d
  intro P
  filter_upwards [patch_variation V hg hab P hs he] with t ht x hx u v
  have h := ht x hx (jet P.o x u.val) (jet P.o x v.val)
  simp only [Coeff.size,energy_eval,coeff_eval] at h
  exact h

lemma point_int (V : Volume G) (d : Domain D q) (u : core D) :
    Integrable (pointEnergy G u) (V.measure.μ.restrict D) :=
  integrable_domain V d (Dirichlet.densitySq_cont G (ambientTest d u))

lemma point_eq (V : Volume G) (u : core D) :
    (∫ x in D, pointEnergy G u x ∂V.measure.μ) = form V u u := by
  simp only [pointEnergy,form,sq]

lemma integral_control (V : Volume G) (d : Domain D q) (u v : core D)
    {p : M → ℝ} {C : ℝ}
    (hp : ∀ x ∈ D, ‖p x‖ ≤ C * (pointEnergy G u x + pointEnergy G v x)) :
    ‖∫ x in D, p x ∂V.measure.μ‖ ≤ C * (form V u u + form V v v) := by
  have i := point_int V d u
  have j := point_int V d v
  refine (norm_integral_le_of_norm_le ((i.add j).const_mul C)
    ((ae_restrict_mem d.opened.measurableSet).mono hp)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add i j,point_eq,point_eq]

lemma integrated_lower (V : ∀ t, Volume (g t)) (d : Domain D q)
    (hg : SmoothMetrics g (Icc a b)) (hab : a ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc a b, ∀ u : core D,
      c * form (V b) u u ≤ forward (g t) (V b) u u + c⁻¹ * ‖embed (V b) D u‖^2 := by
  obtain ⟨c,hc,h⟩ := lower_bound V d hg hab
  refine ⟨c,hc,?_⟩
  intro t ht u
  have i := point_int (V b) d u
  have j := integrable_domain (V b) d (heat_cont (V t) (V b) u u)
  have k := integrable_domain (V b) d (p := fun x => (u.val x)^2) ((core_cont u).pow 2)
  have eq : ‖embed (V b) D u‖^2 = ∫ x in D, u.val x ^ 2 ∂(V b).measure.μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [embed_ae (V b) u] with x hx
    rw [hx,Real.inner_apply,sq]
  rw [eq,← point_eq,forward_green (V t) (V b) d]
  refine le_trans ?_ (le_of_eq (show (∫ x in D, (heatDensity (g t) (g b) u u +
    (fun x => c⁻¹ * (u.val x)^2)) x ∂(V b).measure.μ) = _ from ?_))
  · rw [← integral_const_mul]
    exact integral_mono_ae (i.const_mul _) (j.add (k.const_mul _))
      ((ae_restrict_mem d.opened.measurableSet).mono fun x hx => h t ht x hx u)
  · simp only [Pi.add_apply]
    rw [integral_add j (k.const_mul _),integral_const_mul]

lemma EnergySpace.bilinear_control {V : Volume G} (A : EnergySpace V D) (d : Domain D q)
    (B : core D →ₗ[ℝ] core D →ₗ[ℝ] ℝ) {C : ℝ}
    (hb : ∀ u v, ‖B u v‖ ≤ C * (form V u u + form V v v)) (u v : core D) :
    ‖B u v‖ ≤ (2*C) * ‖A.lift u‖ * ‖A.lift v‖ := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have pu := norm_pos_iff.mpr ((map_ne_zero_iff _ (A.lift_injective d)).mpr hu)
  have pv := norm_pos_iff.mpr ((map_ne_zero_iff _ (A.lift_injective d)).mpr hv)
  have h := hb (‖A.lift v‖ • u) (‖A.lift u‖ • v)
  simp only [← A.lift_norm,map_smul,LinearMap.smul_apply,norm_smul,
    Real.norm_of_nonneg (norm_nonneg _)] at h
  apply le_of_mul_le_mul_left _ (mul_pos pv pu)
  convert h using 1 <;> ring

private lemma continuous_of_bound {E : Type} [NormedAddCommGroup E] {B : ℝ → E} {s : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[Icc a b] s, ‖B t - B s‖ < ε) :
    ContinuousWithinAt B (Icc a b) s := by
  exact Metric.tendsto_nhds.mpr fun ε he => by simpa only [dist_eq_norm] using h ε he

theorem continuous_form (V : ∀ t, Volume (g t)) (d : Domain D q)
    (hg : SmoothMetrics g (Icc a b)) (hab : a ≤ b) (A : EnergySpace (V b) D) :
    ∃ B : ℝ → A.E →L[ℝ] A.E →L[ℝ] ℝ, ContinuousOn B (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ u v, B t (A.lift u) (A.lift v) = forward (g t) (V b) u v) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc a b, ∀ y, c * ‖y‖^2 ≤ B t y y + c⁻¹ * ‖A.J y‖^2 := by
  obtain ⟨C,hC,hb⟩ := upper_bound V d hg hab
  have ex (t) (ht : t ∈ Icc a b) :
      ∃ F : A.E →L[ℝ] A.E →L[ℝ] ℝ, ∀ u v, F (A.lift u) (A.lift v) =
        forward (g t) (V b) u v := by
    apply A.extend_form (B := heatForm (V t) (V b) d) (C := 2*C) (by positivity)
    apply A.bilinear_control d
    intro u v
    change ‖forward (g t) (V b) u v‖ ≤ _
    rw [forward_green (V t) (V b) d]
    exact integral_control (V b) d u v fun x hx => hb t ht x hx u v
  choose! B he using ex
  obtain ⟨c,hc,hl⟩ := integrated_lower V d hg hab
  refine ⟨B,?_,he,c,hc,fun t ht => A.coercive_on_core _ (fun u => by rw [he t ht]; exact hl t ht u)⟩
  intro s hs
  apply continuous_of_bound (B := B)
  intro ε hε
  have he' : 0 < ε / 4 := by positivity
  filter_upwards [variation_bound V d hg hab hs he',self_mem_nhdsWithin] with t hv ht
  refine lt_of_le_of_lt (A.norm_on_core _ (C := 2 * (ε / 4)) (by positivity) ?_) (by linarith)
  intro u v
  simp only [ContinuousLinearMap.sub_apply,he t ht,he s hs]
  apply A.bilinear_control d (heatForm (V t) (V b) d - heatForm (V s) (V b) d)
  intro w z
  change ‖forward (g t) (V b) w z - forward (g s) (V b) w z‖ ≤ _
  rw [forward_green (V t) (V b) d,forward_green (V s) (V b) d,
    ← integral_sub (integrable_domain (V b) d (heat_cont (V t) (V b) w z))
      (integrable_domain (V b) d (heat_cont (V s) (V b) w z))]
  exact integral_control (V b) d w z fun x hx => hv x hx w z

open Galerkin

/-- Variational Dirichlet evolutions on the open domain, in the fixed L²
space of time b. The backward variable is the density relative to time b. -/
theorem weak_data (P : WeakEvolutionPrinciple) (hg : IsFlow g (Icc a b))
    (hab : a < b) (V : ∀ t, Volume (g t)) (d : Domain D q)
    (A : EnergySpace (V b) D) (f : core D) :
    ∃ B : ℝ → A.E →L[ℝ] A.E →L[ℝ] ℝ, ContinuousOn B (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ u v, B t (A.lift u) (A.lift v) = forward (g t) (V b) u v) ∧
      ∃ z U, Trajectory A.J a b z (fun t => -(B t).flip (z t)) U ∧ U b = embed (V b) D f ∧
        ∀ s ∈ Icc a b, ∀ y : Lp ℝ 2 ((V b).measure.μ.restrict D),
          ∃ w W, Trajectory A.J s b w (fun t => B t (w t)) W ∧ W s = y ∧
            inner ℝ y (U s) = inner ℝ (W b) (embed (V b) D f) := by
  obtain ⟨B,hB,he,c,hc,hl⟩ := continuous_form V d hg.1 hab.le A
  exact ⟨B,hB,he,solve_dual_pair P (domain_spectrum _ d A) hab.le hc
    (inv_nonneg.mpr hc.le) hB hl _⟩

/-- Weak Dirichlet solutions in the fixed terminal volume, paired at every start time. -/
theorem weak_data_exists :
  WeakEvolutionPrinciple →
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∀ f : core D, ∃ A : EnergySpace (V b) D, Dirichlet.Expansion A.J 1 ∧
      ∃ B, GoodForm V a b A B ∧
        ∃ z U, Trajectory A.J a b z (fun t => -(B t).flip (z t)) U ∧ U b = A.J (A.lift f) ∧
          ∀ s ∈ Icc a b, ∀ y : Lp ℝ 2 ((V b).measure.μ.restrict D),
            ∃ w W, Trajectory A.J s b w (fun t => B t (w t)) W ∧ W s = y ∧
              inner ℝ y (U s) = inner ℝ (W b) (A.J (A.lift f)) := by
  intro P M g a b hab hg V D q d f
  let A := completion (V b) d
  obtain ⟨B,hB,he,h⟩ := weak_data P hg hab V d A f
  refine ⟨A,domain_spectrum _ d A,B,⟨hB,he⟩,?_⟩
  rw [A.incl]
  exact h

section WeakTests

/-- Multiplication by the ratio dW/dV transports a fixed-volume test to
the evolving metric. The reverse transport is on its Laplacian. -/
def adjust (V : Volume G) (W : Volume H) (u : core D) : core D := by
  have hsub : tsupport (fun x => ratio H G x * u.val x) ⊆ tsupport u.val :=
    closure_mono (Function.support_mul_subset_right _ _)
  exact ⟨_,(ratio_smooth W V).mul u.property.1,
    u.property.2.1.of_isClosed_subset isClosed_closure hsub,hsub.trans u.property.2.2⟩

lemma symmetric_reference (V : Volume G) (d : Domain D q) (u v : core D) :
    forward G V u v = forward G V v u := by
  have eq : ratio G G = fun _ => 1 := funext fun x => div_self (metric_density_pos V x).ne'
  rw [forward_green V V d,forward_green V V d]
  apply integral_congr_ae
  filter_upwards with x
  rw [heat_flip G G u v x,heatDensity,eq]
  have h (p : core D) : Geometry.d (fun _ => (1 : ℝ)) x (gradient G p.val x) = 0 := by
    rw [Geometry.d,mfderiv_const]
    rfl
  -- The flipped drift contains the gradient of a constant.
  have h' : Geometry.d u.val x (gradient G (fun _ => 1) x) = 0 := by
    rw [← gradPair G u.val,Dirichlet.gradient_pair]
    exact h u
  rw [h',h]
  ring

def transposedLap (V : Volume G) (W : Volume H) (u : core D) (x : M) :=
  ratio G H x * laplacian G (adjust V W u).val x

lemma transpose_reference (V : Volume G) (W : Volume H) (d : Domain D q)
    (u v : core D) : forward G W v u =
    ∫ x in D, -transposedLap V W u x * v.val x ∂W.measure.μ := by
  have eq : forward G W v u = forward G V v (adjust V W u) := by
    unfold forward
    rw [volume_integral W V d]
    apply integral_congr_ae
    filter_upwards with x
    change ratio H G x * (-laplacian G v.val x * u.val x) =
      -laplacian G v.val x * (ratio H G x * u.val x)
    ring
  rw [eq,symmetric_reference V d]
  unfold forward
  rw [volume_integral V W d]
  apply integral_congr_ae
  filter_upwards with x
  unfold transposedLap
  ring

variable {W : Volume H} {A : EnergySpace W D}

def testValue (W : Volume H) (p : M → ℝ) (y : Lp ℝ 2 (W.measure.μ.restrict D)) :=
  ∫ x in D, p x * y x ∂W.measure.μ

lemma testValue_inner (d : Domain D q) (W : Volume H) {p : M → ℝ} (hp : Continuous p)
    (y : Lp ℝ 2 (W.measure.μ.restrict D)) :
    testValue W p y = inner ℝ ((mem_pivot W d hp).toLp p) y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(mem_pivot W d hp).coeFn_toLp] with x hx
  rw [hx,Real.inner_apply]

lemma testValue_embed (W : Volume H) (p : M → ℝ) (u : core D) :
    testValue W p (embed W D u) = ∫ x in D, p x * u.val x ∂W.measure.μ := by
  apply integral_congr_ae
  filter_upwards [embed_ae W u] with x hx
  rw [hx]

lemma testValue_lift (W : Volume H) (A : EnergySpace W D) (u : core D)
    (y : Lp ℝ 2 (W.measure.μ.restrict D)) :
    inner ℝ (A.J (A.lift u)) y = testValue W u.val y := by
  rw [A.incl,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_ae W u] with x hx
  rw [hx,Real.inner_apply]

lemma testValue_extend (d : Domain D q) {p : M → ℝ} (hp : Continuous p)
    (L : A.E →L[ℝ] ℝ)
    (h : ∀ v, L (A.lift v) = ∫ x in D, p x * v.val x ∂W.measure.μ) (z : A.E) :
    L z = testValue W p (A.J z) := by
  refine A.dense.induction_on (p := fun z => L z = testValue W p (A.J z)) z ?_ ?_
  · simp_rw [testValue_inner d W hp]
    exact isClosed_eq L.continuous (continuous_const.inner A.J.continuous)
  · intro v
    rw [A.incl,testValue_embed,h]

lemma testValue_neg (W : Volume H) (p : M → ℝ) (y : Lp ℝ 2 (W.measure.μ.restrict D)) :
    testValue W (fun x => -p x) y = -testValue W p y := by
  simp only [testValue,neg_mul,integral_neg]

lemma test_laplacian (d : Domain D q)
    {F : A.E →L[ℝ] A.E →L[ℝ] ℝ}
    (he : ∀ u v, F (A.lift u) (A.lift v) = forward G W u v) (u : core D) (z : A.E) :
    F (A.lift u) z = -testValue W (laplacian G u.val) (A.J z) := by
  rw [← testValue_neg]
  exact testValue_extend (A := A) d (cont (lapSmooth G u.property.1)).neg _ (he u) z

lemma test_transpose (V : Volume G) (d : Domain D q)
    {F : A.E →L[ℝ] A.E →L[ℝ] ℝ}
    (he : ∀ u v, F (A.lift u) (A.lift v) = forward G W u v) (u : core D) (z : A.E) :
    F z (A.lift u) = -testValue W (transposedLap V W u) (A.J z) := by
  have hp : Continuous (transposedLap V W u) := (cont (ratio_smooth V W)).mul
    (cont (lapSmooth G (adjust V W u).property.1))
  rw [← testValue_neg]
  exact testValue_extend (A := A) d hp.neg (F.flip (A.lift u))
    (fun v => (he v u).trans (transpose_reference V W d u v)) z

end WeakTests

section Testing

variable {W : Volume H} {A : EnergySpace W D}
  {z : ℝ → A.E} {U : ℝ → Lp ℝ 2 (W.measure.μ.restrict D)}
  {B : ℝ → A.E →L[ℝ] A.E →L[ℝ] ℝ}

/-- Integrated scalar weak equation at every time, including both faces. -/
lemma trace_test {F : ℝ → A.E →L[ℝ] ℝ}
    (h : Trajectory A.J a b z F U) (u : core D) (p : ℝ → M → ℝ)
    (hp : ∀ r ∈ Icc a b, F r (A.lift u) = testValue W (p r) (A.J (z r)))
    {t : ℝ} (ht : t ∈ Icc a b) :
    testValue W u.val (U t) =
      testValue W u.val (U a) - ∫ r in a..t, testValue W (p r) (U r) := by
  have e := h.test (A.lift u) t ht
  rw [testValue_lift,testValue_lift] at e
  rw [e]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  have hs : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs h.repr,
    ae_restrict_mem measurableSet_Ioc] with r hr hrt
  rw [hp r (hs hrt),hr]

lemma conjugate_test (d : Domain D q)
    (he : ∀ r ∈ Icc a b, ∀ u v, B r (A.lift u) (A.lift v) = forward (g r) W u v)
    (h : Trajectory A.J a b z (fun r => -(B r).flip (z r)) U)
    (u : core D) {t : ℝ} (ht : t ∈ Icc a b) :
    testValue W u.val (U t) = testValue W u.val (U a) -
      ∫ r in a..t, testValue W (laplacian (g r) u.val) (U r) := by
  apply trace_test (A := A) h u (fun r => laplacian (g r) u.val) _ ht
  intro r hr
  rw [neg_apply,ContinuousLinearMap.flip_apply,test_laplacian (A := A) d (he r hr),neg_neg]

lemma adjoint_test (V : ∀ t, Volume (g t)) (d : Domain D q)
    (he : ∀ r ∈ Icc a b, ∀ u v, B r (A.lift u) (A.lift v) = forward (g r) W u v)
    (h : Trajectory A.J a b z (fun r => B r (z r)) U)
    (u : core D) {t : ℝ} (ht : t ∈ Icc a b) :
    testValue W u.val (U t) = testValue W u.val (U a) +
      ∫ r in a..t, testValue W (transposedLap (V r) W u) (U r) := by
  have e := trace_test (A := A) h u (fun r x => -transposedLap (V r) W u x)
    (fun r hr => (test_transpose (A := A) (V r) d (he r hr) u (z r)).trans
      (testValue_neg _ _ _).symm) ht
  simpa only [testValue_neg,intervalIntegral.integral_neg,sub_neg_eq_add] using e

end Testing
end IndexGeometry.GEO12.DirichletKernels.SmoothData

namespace IndexGeometry.GEO12.DirichletKernels.Galerkin

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {J : H →L[ℝ] L} {a b c : ℝ}
  {F G : ℝ → H →L[ℝ] ℝ} {z w : ℝ → H} {U W : ℝ → L}

lemma Trajectory.cross (h : Trajectory J a b z F U) (k : Trajectory J a b w G W)
    (hab : a ≤ b) : IntervalIntegrable (fun t => F t (w t)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  exact (h.dual.norm.integrable_mul k.state.norm).mono'
    (applied_meas h.dual.aestronglyMeasurable k.state.aestronglyMeasurable id continuous_id)
    (Eventually.of_forall fun r => (F r).le_opNorm _)

lemma Trajectory.product (h : Trajectory J a b z F U) (k : Trajectory J a b w G W)
    (hs : Dirichlet.Expansion J c) (hab : a ≤ b) :
    inner ℝ (U b) (W b) = inner ℝ (U a) (W a) -
      ∫ t in a..b, F t (w t) + G t (z t) := by
  have e := (h.add k hab).energy hs hab
  have eq : (fun t => (F+G) t ((z+w) t)) =
      fun t => (F t (z t) + G t (w t)) + (F t (w t) + G t (z t)) := by
    funext t
    simp only [Pi.add_apply,add_apply,map_add]
    ring
  rw [eq,intervalIntegral.integral_add ((h.work hab).add (k.work hab))
    ((h.cross k hab).add (k.cross h hab)),
    intervalIntegral.integral_add (h.work hab) (k.work hab),
    Pi.add_apply,Pi.add_apply,norm_add_sq_real,norm_add_sq_real] at e
  linarith [h.energy hs hab,k.energy hs hab]

private lemma square_cont {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Icc a b)) := by
  obtain ⟨C,hC⟩ := form_bound hf
  exact MemLp.of_bound (form_meas hf) C
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hC t ht)

/-- Time-dependent test curves need only be continuous in the form space.
Their time derivative is taken in the pivot space. -/
lemma Trajectory.moving_test (h : Trajectory J a b z F U)
    (hs : Dirichlet.Expansion J c) (hab : a ≤ b)
    (hw : ContinuousOn w (Icc a b)) (hv : ContinuousOn W (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun r => J (w r)) (W t) t) :
    inner ℝ (U b) (J (w b)) = inner ℝ (U a) (J (w a)) -
      ∫ t in a..b, F t (w t) - inner ℝ (W t) (U t) := by
  let K : ℝ → H →L[ℝ] ℝ := fun t => -((innerSL ℝ (W t)).comp J)
  have ck : ContinuousOn K (Icc a b) := by
    unfold K
    fun_prop
  have k : Trajectory J a b w K (fun t => J (w t)) := by
    refine ⟨square_cont hw,square_cont ck,J.continuous.comp_continuousOn hw,
      Eventually.of_forall fun _ => rfl,?_⟩
    intro y t ht
    have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have ci : ContinuousOn (fun r => inner ℝ (J y) (W r)) (Icc a t) :=
      continuousOn_const.inner (hv.mono sub)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (show ContinuousOn (fun r => inner ℝ (J y) (J (w r))) (Icc a t) from
        continuousOn_const.inner (J.continuous.comp_continuousOn (hw.mono sub)))
      (f' := fun r => inner ℝ (J y) (W r))
      (fun r hr => by
        simpa using (hasDerivAt_const r (J y)).inner ℝ
          (hd r ⟨hr.1,hr.2.trans_le ht.2⟩))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (ci.integrableOn_Icc))
    simp only [K,neg_apply,ContinuousLinearMap.comp_apply,
      innerSL_apply_apply,real_inner_comm (J y),intervalIntegral.integral_neg] at e ⊢
    linarith
  rw [h.product k hs hab]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hab]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h.repr] with r hr
  rw [hr,sub_eq_add_neg]
  rfl

end IndexGeometry.GEO12.DirichletKernels.Galerkin
namespace IndexGeometry.GEO12.DirichletKernels.Galerkin
variable {a b : ℝ}

def backward (f : ℝ → ℝ) (h x : ℝ) := (f x - f (x-h)) / h

lemma backward_limit {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    Tendsto (fun h => backward f h x) (𝓝[>] 0) (𝓝 d) := by
  have e := hf.tendsto_slope_zero_left.comp (show Tendsto (fun t : ℝ => -t)
      (𝓝[>] 0) (𝓝[<] 0) from by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).neg,
      Filter.mem_of_superset (self_mem_nhdsWithin (s := Ioi (0:ℝ))) fun t ht => show -t < 0 from neg_neg_of_pos (show 0 < t from ht)⟩)
  refine e.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,smul_eq_mul,backward,sub_eq_add_neg,div_eq_mul_inv]
  ring

lemma backward_integral {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun h => ∫ t in a..b, backward f h t) (𝓝[>] 0) (𝓝 (f b - f a)) := by
  have d (x : ℝ) := backward_limit (intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable a x) hf.stronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuousAt)
  refine ((d b).sub (d a)).congr' (Eventually.of_forall fun h => ?_)
  simp only [backward]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    ((show Continuous (fun x => f (x-h)) by fun_prop).intervalIntegrable a b),
    intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_interval_sub_interval_comm
      (hf.intervalIntegrable a b) (hf.intervalIntegrable (a-h) (b-h)) (hf.intervalIntegrable a (a-h)),
    intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable a b) (hf.intervalIntegrable a (b-h))]
  rw [intervalIntegral.integral_same, intervalIntegral.integral_symm b (b-h)]
  ring

lemma backward_bound (hab : a ≤ b) {f R K : ℝ → ℝ}
    (hf : Continuous f) (hr : IntegrableOn R (Icc a b))
    (hk : IntegrableOn K (Icc a b))
    (bound : ∀ h > 0, ∀ᵐ x ∂volume.restrict (Icc a b), backward f h x ≤ K x)
    (lim : ∀ᵐ x ∂volume.restrict (Icc a b), ∃ p : ℝ → ℝ,
      Tendsto p (𝓝[>] 0) (𝓝 (R x)) ∧ ∀ᶠ h in 𝓝[>] 0, backward f h x ≤ p h) :
    f b - f a ≤ ∫ x in a..b, R x := by
  let m := volume.restrict (Icc a b)
  let g := fun h x => max (backward f h x) (R x)
  have cg (h : ℝ) : Continuous (backward f h) := by unfold backward; fun_prop
  have gi (h : ℝ) : Integrable (g h) m := ((cg h).integrableOn_Icc).sup hr
  have e : Tendsto (fun h => ∫ x, g h x ∂m) (𝓝[>] 0) (𝓝 (∫ x, R x ∂m)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖K x‖ + ‖R x‖)
      (Eventually.of_forall fun h => (gi h).aestronglyMeasurable) _ (hk.norm.add hr.norm)
    · filter_upwards [lim] with x hx
      obtain ⟨p,hp,he⟩ := hx
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds (x := R x)) (show Tendsto (fun h => max (p h) (R x))
          (𝓝[>] 0) (𝓝 (R x)) by simpa using hp.max (tendsto_const_nhds (x := R x)))
        (Eventually.of_forall fun _ => le_max_right _ _)
      exact he.mono fun _ hh => max_le_max hh le_rfl
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards [bound h hh] with x hx
      simp only [Real.norm_eq_abs,g]
      apply abs_le.mpr
      constructor
      · linarith [le_max_right (backward f h x) (R x), neg_le_abs (R x), abs_nonneg (K x)]
      · exact max_le (by linarith [le_abs_self (K x),abs_nonneg (R x)]) (by linarith [le_abs_self (R x),abs_nonneg (K x)])
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  apply le_of_tendsto_of_tendsto (backward_integral hf) e
  filter_upwards with h
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  exact integral_mono ((cg h).integrableOn_Icc) (gi h) fun _ => le_max_left _ _

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convex chain inequality. At each good time one may choose a different
supporting vector. No measurable selection or time regularity of these
vectors is required. -/
lemma convex_increment {E R K : ℝ → ℝ} {F : ℝ → H →L[ℝ] ℝ}
    (hab : a ≤ b) (ce : ContinuousOn E (Icc a b))
    (hr : IntegrableOn R (Icc a b)) (hk : IntegrableOn K (Icc a b))
    (hf : MemLp F 2 (volume.restrict (Icc a b)))
    (hs : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ y : H,
      ‖y‖ ^ 2 ≤ K t ∧ -F t y ≤ R t ∧ ∀ s ∈ Icc a t,
      E t - E s ≤ -(∫ r in s..t, F r y)) :
    E b - E a ≤ ∫ t in a..b, R t := by
  let Q := fun t => ‖F t‖ ^ 2
  let P := fun t => ∫ r in a..t, Q r
  let A := fun t => ∫ r in a..t, F r
  let j := fun t => min b (max a t)
  have hj (x : ℝ) : j x ∈ Icc a b := ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩
  have idj {x : ℝ} (hx : x ∈ Icc a b) : j x = x :=
    by simp [j,max_eq_right hx.1,min_eq_right hx.2]
  let G := fun t => E (j t) - P (j t)
  have iq : IntegrableOn Q (Icc a b) := by
    simp only [Q,sq]
    exact hf.norm.integrable_mul hf.norm
  have iq' := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr iq
  have iF : IntervalIntegrable F volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hf.integrable (by norm_num))
  have cp : ContinuousOn P (Icc a b) := by
    rw [← uIcc_of_le hab] at iq ⊢
    exact intervalIntegral.continuousOn_primitive_interval iq
  have cg : Continuous G := (ce.sub cp).comp_continuous (show Continuous j by
    unfold j; fun_prop) hj
  have sub {s t : ℝ} (hx : t ∈ Icc a b) (hy : s ∈ Icc a t) :
      uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hy.2,uIcc_of_le hab]
    exact Icc_subset_Icc hy.1 hx.2
  have diff {s t : ℝ} (hx : t ∈ Icc a b) (hy : s ∈ Icc a t) :
      P t - P s = ∫ r in s..t, Q r :=
    intervalIntegral.integral_interval_sub_left (iq'.mono_set (sub hx ⟨le_rfl,hx.1⟩))
      (iq'.mono_set (sub ⟨hy.1,hy.2.trans hx.2⟩ ⟨le_rfl,hy.1⟩))
  have goal : G b - G a ≤ ∫ t in a..b, R t - Q t := by
    apply backward_bound hab cg (hr.sub iq) hk
    · intro h hh
      filter_upwards [hs,ae_restrict_mem measurableSet_Icc] with t ht hx
      obtain ⟨y,hy,_,he⟩ := ht
      have hjt : j (t-h) ∈ Icc a t :=
        ⟨(hj _).1,min_le_of_right_le (max_le hx.1 (by linarith))⟩
      have ia := iF.mono_set (sub hx hjt)
      have ib := iq'.mono_set (sub hx hjt)
      have ic : IntervalIntegrable (fun _ => K t) volume (j (t-h)) t := intervalIntegrable_const
      have cmp := intervalIntegral.integral_mono_on hjt.2
        (show IntervalIntegrable (fun r => -F r y) volume (j (t-h)) t from
          (intervalIntegrable_iff_integrableOn_Icc_of_le hjt.2).mpr
            (((intervalIntegrable_iff_integrableOn_Icc_of_le hjt.2).mp ia).apply_continuousLinearMap y).neg)
        (ib.add ic) (fun r _ => by
          change -F r y ≤ ‖F r‖^2 + K t
          nlinarith [(F r).le_opNorm y,Real.norm_eq_abs (F r y),neg_le_abs (F r y),
            sq_nonneg (‖F r‖ - ‖y‖),sq_nonneg ‖y‖,sq_nonneg ‖F r‖])
      rw [intervalIntegral.integral_neg,intervalIntegral.integral_add ib ic,
        intervalIntegral.integral_const,smul_eq_mul] at cmp
      have le : t-h ≤ j (t-h) := le_min (by linarith [hx.2]) (le_max_right _ _)
      unfold backward G
      rw [idj hx,div_le_iff₀ hh]
      nlinarith [diff hx hjt,he _ hjt,mul_le_mul_of_nonneg_right le
        ((sq_nonneg ‖y‖).trans hy)]
    · have hi : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hi,hs,ae_restrict_of_ae iF.ae_hasDerivAt_integral,
        ae_restrict_of_ae iq'.ae_hasDerivAt_integral] with t ht htf da dp
      obtain ⟨y,_,hy,he⟩ := htf
      have hx := Ioo_subset_Icc_self ht
      have hu : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
      have d : HasDerivAt (fun r => A r y) (F t y) t := by
        simpa using (da hu a (by simp)).clm_apply (hasDerivAt_const t y)
      have dl := backward_limit (d.neg.sub (dp hu a (by simp)))
      refine ⟨fun h => backward (fun r => -A r y - P r) h t + (R t + F t y),?_,?_⟩
      · convert dl.add_const (R t + F t y) using 2
        simp only [Pi.sub_apply]
        ring
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr ht.1))] with h hh hl
      change 0 < h at hh
      change h < t-a at hl
      have hst : t-h ∈ Icc a t := ⟨by linarith,by linarith⟩
      have ha : A t - A (t-h) = ∫ r in t-h..t, F r :=
        intervalIntegral.integral_interval_sub_left (iF.mono_set (sub hx ⟨le_rfl,hx.1⟩))
          (iF.mono_set (sub ⟨hst.1,hst.2.trans hx.2⟩ ⟨le_rfl,hst.1⟩))
      have ha' := congrArg (fun L : H →L[ℝ] ℝ => L y) ha
      simp only [sub_apply,ContinuousLinearMap.intervalIntegral_apply
        (iF.mono_set (sub hx hst))] at ha'
      simp only [backward,G,idj hx,idj (show t-h ∈ Icc a b from ⟨hst.1,hst.2.trans hx.2⟩)]
      exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right
        (by linarith [he _ hst]) hh.le) (by linarith)
  simp only [G,idj (right_mem_Icc.mpr hab),idj (left_mem_Icc.mpr hab),P,
    intervalIntegral.integral_same,intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hr) iq'] at goal
  linarith

lemma comparison_zero {E K : ℝ → ℝ} {F : ℝ → H →L[ℝ] ℝ} {C : ℝ}
    (hab : a ≤ b) (hc : 0 ≤ C) (ce : ContinuousOn E (Icc a b)) (ha : E a = 0)
    (hk : IntegrableOn K (Icc a b)) (hf : MemLp F 2 (volume.restrict (Icc a b)))
    (hs : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ y : H,
      ‖y‖ ^ 2 ≤ K t ∧ -F t y ≤ C * E t ∧ ∀ s ∈ Icc a t,
      E t - E s ≤ -(∫ r in s..t, F r y)) : E b ≤ 0 := by
  let p := fun t => ∫ r in a..t, E r
  have est (t : ℝ) (ht : t ∈ Icc a b) : E t ≤ C * p t := by
    have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have r : ContinuousOn (fun x => C * E x) (Icc a t) :=
      continuousOn_const.mul (ce.mono sub)
    have e := convex_increment ht.1 (ce.mono sub) r.integrableOn_Icc (hk.mono_set sub)
      (hf.mono_measure (Measure.restrict_mono sub le_rfl))
      (ae_restrict_of_ae_restrict_of_subset sub hs)
    simpa [ha,intervalIntegral.integral_const_mul,p] using e
  have cp : ContinuousOn p (Icc a b) := by
    rw [← uIcc_of_le hab] at ce ⊢
    exact intervalIntegral.continuousOn_primitive_interval (ce.integrableOn_compact isCompact_uIcc)
  let w := fun t => Real.exp (-C*t)
  have cw : Continuous w := by unfold w; fun_prop
  let v := fun t => w t * -C * p t + w t * E t
  have cv : ContinuousOn v (Icc a b) :=
    ((cw.continuousOn.mul continuousOn_const).mul cp).add (cw.continuousOn.mul ce)
  have d (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun r => w r * p r) (v t) t := by
    have dp : HasDerivAt p (E t) t := intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc ht.1.le
        (ce.mono (Icc_subset_Icc_right ht.2.le)))
      ((ce.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (ce.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have dw : HasDerivAt w (w t * -C) t := by
      simpa [w] using ((hasDerivAt_id' t).const_mul (-C)).exp
    exact dw.mul dp
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (cw.continuousOn.mul cp) d (cv.intervalIntegrable_of_Icc hab)
  have n : (∫ t in a..b, v t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change v t ≤ 0
    unfold v
    nlinarith [mul_le_mul_of_nonneg_left (est t (Ioc_subset_Icc_self ht)) (show 0 ≤ w t from (Real.exp_pos _).le)]
  rw [i,Pi.mul_apply,Pi.mul_apply,show p a = 0 by simp [p],mul_zero,sub_zero] at n
  exact (est b (right_mem_Icc.mpr hab)).trans
    (mul_nonpos_of_nonneg_of_nonpos hc (nonpos_of_mul_nonpos_right n (Real.exp_pos _)))

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma positive_support (u v : Lp ℝ 2 μ) :
    ‖Lp.posPart u‖^2 - ‖Lp.posPart v‖^2 ≤
      2 * (inner ℝ (Lp.posPart u) u - inner ℝ (Lp.posPart u) v) := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    L2.inner_def,L2.inner_def,L2.inner_def,L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _),
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _),
    ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner _ _).sub (L2.integrable_inner _ _))
    (((L2.integrable_inner _ _).sub (L2.integrable_inner _ _)).const_mul _)
  filter_upwards [Lp.coeFn_posPart u,Lp.coeFn_posPart v] with x hu hv
  simp only [Pi.sub_apply,Real.inner_apply,hu,hv]
  rcases le_total 0 (u x) with hp|hp
  · rw [max_eq_left hp]
    nlinarith [sq_nonneg (u x - max (v x) 0),mul_le_mul_of_nonneg_left (le_max_left (v x) 0) hp]
  · rw [max_eq_right hp]
    nlinarith [sq_nonneg (max (v x) 0)]

lemma positive_zero (u : Lp ℝ 2 μ) :
    ‖Lp.posPart u‖^2 = 0 ↔ ∀ᵐ x ∂μ, u x ≤ 0 := by
  rw [sq_eq_zero_iff,norm_eq_zero]
  constructor
  · intro h
    have e := Lp.coeFn_posPart u
    rw [h] at e
    filter_upwards [e,Lp.coeFn_zero ℝ 2 μ] with x hx hz
    exact (le_max_left _ _).trans (hx.symm.trans hz).le
  · intro h
    apply Lp.ext
    filter_upwards [h,Lp.coeFn_posPart u,Lp.coeFn_zero ℝ 2 μ] with x hx he hz
    exact he.trans ((max_eq_right hx).trans hz.symm)

/-- Comparison for differences of weak solutions and barriers. The curve
itself need not have zero trace. Only the positive part has to lift. -/
lemma positive_comparison {J : H →L[ℝ] Lp ℝ 2 μ} {U : ℝ → Lp ℝ 2 μ}
    {F : ℝ → H →L[ℝ] ℝ} {K : ℝ → ℝ} {C : ℝ}
    (hab : a ≤ b) (hc : 0 ≤ C) (cu : ContinuousOn U (Icc a b))
    (ha : ∀ᵐ x ∂μ, U a x ≤ 0) (hk : IntegrableOn K (Icc a b))
    (hf : MemLp F 2 (volume.restrict (Icc a b)))
    (test : ∀ y, ∀ t ∈ Icc a b, inner ℝ (J y) (U t) =
      inner ℝ (J y) (U a) - ∫ r in a..t, F r y)
    (lift : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ y,
      J y = Lp.posPart (U t) ∧ ‖y‖^2 ≤ K t ∧ -F t y ≤ C * ‖Lp.posPart (U t)‖^2) :
    ∀ᵐ x ∂μ, U b x ≤ 0 := by
  let E := fun t => ‖Lp.posPart (U t)‖^2
  have ce : ContinuousOn E (Icc a b) :=
    (Lp.continuous_posPart.comp_continuousOn cu).norm.pow 2
  apply (positive_zero _).mp
  refine le_antisymm (comparison_zero (E := E) (a := a) (b := b) hab (C := 2*C) (by positivity) ce
    ((positive_zero (U a)).mpr ha) (hk.const_mul 4) hf ?_) (sq_nonneg _)
  filter_upwards [lift,ae_restrict_mem measurableSet_Icc] with t ht hx
  obtain ⟨y,hy,hk',hc'⟩ := ht
  refine ⟨(2:ℝ) • y,?_,?_,?_⟩
  · change _ ≤ 4 * K t
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith
  · unfold E
    rw [map_smul,smul_eq_mul]
    linarith
  intro s hs
  have ia : IntervalIntegrable (fun r => F r y) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hf.integrable (by norm_num)).apply_continuousLinearMap y)
  have ht' : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le hx.1,uIcc_of_le hab]
    exact Icc_subset_Icc_right hx.2
  have hs' : uIcc a s ⊆ uIcc a b := by
    rw [uIcc_of_le hs.1,uIcc_of_le hab]
    exact Icc_subset_Icc_right (hs.2.trans hx.2)
  have he := positive_support (U t) (U s)
  rw [← hy,test _ _ hx,test _ s ⟨hs.1,hs.2.trans hx.2⟩] at he
  simp only [E,← hy,map_smul,smul_eq_mul,intervalIntegral.integral_const_mul]
  linarith [intervalIntegral.integral_interval_sub_left (ia.mono_set ht') (ia.mono_set hs')]

end IndexGeometry.GEO12.DirichletKernels.Galerkin

namespace IndexGeometry.GEO12.DirichletKernels.Galerkin
open InnerProductSpace
variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

lemma limit_lift {ι : Type} {l : Filter ι} [l.NeBot] {J : H →L[ℝ] L}
    {y : ι → H} {v : L} {B : ℝ} {f : ι → H →L[ℝ] ℝ} {F : H →L[ℝ] ℝ}
    {c : ι → ℝ} {C : ℝ}
    (hy : ∀ᶠ i in l, ‖y i‖ ≤ B) (hv : Tendsto (fun i => J (y i)) l (𝓝 v))
    (hf : Tendsto f l (𝓝 F)) (hc : Tendsto c l (𝓝 C))
    (he : ∀ᶠ i in l, -f i (y i) ≤ c i) :
    ∃ z, J z = v ∧ ‖z‖ ≤ B ∧ -F z ≤ C := by
  let d := toDual ℝ H
  let u := fun i => StrongDual.toWeakDual (d (y i))
  obtain ⟨w,hw,hw'⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) B).exists_mapClusterPt
    (f := l) (u := u) (by
      rw [le_principal_iff,mem_map]
      filter_upwards [hy] with i hi
      change d (y i) ∈ Metric.closedBall (0 : StrongDual ℝ H) B
      simpa using hi)
  let z := d.symm (WeakDual.toStrongDual w)
  have wz : d z = WeakDual.toStrongDual w := d.apply_symm_apply _
  let m := comap u (𝓝 w) ⊓ l
  have : m.NeBot := by
    rw [← map_neBot_iff (f := u)]
    unfold m
    rw [Filter.push_pull']
    exact hw'
  have ml : m ≤ l := inf_le_right
  have tu : Tendsto u m (𝓝 w) := tendsto_comap.mono_left inf_le_left
  have tz (A : H →L[ℝ] ℝ) : Tendsto (fun i => A (y i)) m (𝓝 (A z)) := by
    have e := ((WeakDual.eval_continuous (𝕜 := ℝ) (d.symm A)).tendsto w).comp tu
    change Tendsto (fun i => d (y i) (d.symm A)) m
      (𝓝 (WeakDual.toStrongDual w (d.symm A))) at e
    rw [← wz] at e
    have eq (x : H) : d x (d.symm A) = A x :=
      (real_inner_comm _ _).trans toDual_symm_apply
    simp only [eq] at e
    exact e
  refine ⟨z,?_,?_,?_⟩
  · let k := innerSL ℝ (J z - v)
    have eq : k (J z) = k v := tendsto_nhds_unique (tz (k.comp J))
      ((k.continuous.tendsto v).comp (hv.mono_left ml))
    have h : k (J z - v) = 0 := by rw [map_sub,eq,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h)
  · change WeakDual.toStrongDual w ∈ Metric.closedBall (0 : StrongDual ℝ H) B at hw
    rw [← wz,Metric.mem_closedBall,dist_zero_right,d.norm_map] at hw
    exact hw
  · have er : Tendsto (fun i => (f i - F) (y i)) m (𝓝 0) := by
      apply squeeze_zero_norm' _ (show Tendsto (fun i => ‖f i - F‖ * B) m (𝓝 0) by
        simpa using ((hf.mono_left ml).sub_const F).norm.mul_const B)
      filter_upwards [hy.filter_mono ml] with i hi
      exact ((f i - F).le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
    have et : Tendsto (fun i => f i (y i)) m (𝓝 (F z)) := by
      simpa [sub_apply] using er.add (tz F)
    exact le_of_tendsto_of_tendsto et.neg (hc.mono_left ml) (he.filter_mono ml)


/-- Transfer a truncation estimate from a dense class. -/
lemma dense_lift {X : Type} [MeasurableSpace X] {μ : Measure X}
    {J : H →L[ℝ] Lp ℝ 2 μ} {ι : Type} {T : ι → H} (hd : DenseRange T)
    {B : H →L[ℝ] H →L[ℝ] ℝ} {C D : ℝ} {p : Lp ℝ 2 μ}
    (h : ∀ i, ∃ y, J y = Lp.posPart (J (T i) - p) ∧ ‖y‖ ≤ D * ‖T i‖ ∧
      -B (T i) y ≤ C * ‖Lp.posPart (J (T i) - p)‖^2) (z : H) :
    ∃ y, J y = Lp.posPart (J z - p) ∧ ‖y‖ ≤ D * ‖z‖ + 1 ∧
      -B z y ≤ C * ‖Lp.posPart (J z - p)‖^2 := by
  choose y hy hn he using h
  obtain ⟨v,hvT,ht⟩ := mem_closure_iff_seq_limit.mp (hd z)
  choose u hu using hvT
  have hu : Tendsto (fun i => T (u i)) atTop (𝓝 z) := by simp only [hu]; exact ht
  have hv : Tendsto (fun i => J (y (u i))) atTop (𝓝 (Lp.posPart (J z - p))) := by
    simp only [hy]
    exact (Lp.continuous_posPart.tendsto _).comp (((J.continuous.tendsto z).comp hu).sub_const p)
  refine limit_lift (y := fun i => y (u i)) ?_ hv ((B.continuous.tendsto z).comp hu)
    ((hv.norm.pow 2).const_mul C) ?_
  · filter_upwards [(hu.norm.const_mul D).eventually (gt_mem_nhds
      (show D * ‖z‖ < D * ‖z‖ + 1 by linarith))] with i hi
    exact (hn (u i)).trans hi.le
  · exact Eventually.of_forall fun i => by simp only [Function.comp_apply,hy]; exact he (u i)

end IndexGeometry.GEO12.DirichletKernels.Galerkin
