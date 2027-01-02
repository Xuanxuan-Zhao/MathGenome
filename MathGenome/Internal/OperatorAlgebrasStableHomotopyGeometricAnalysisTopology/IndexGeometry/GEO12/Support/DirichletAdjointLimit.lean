import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelComparison
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelInterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletAdjointLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.DirichletKernels
open RicciFlow Geometry Pointed
attribute [local instance] adjointLimitMeasurableSpace

namespace AdjointLimit
variable {M N : Manifold} {D : Set M} {q : M}

structure ChartMap (U : Set M) (F : M → N) : Prop where
  ambient : M.model.boundary M = ∅
  opened : IsOpen U
  dim : M.dim = N.dim
  smooth : ContMDiffOn M.model N.model ∞ F U
  immersion : ∀ x ∈ U, Function.Injective (mfderiv M.model N.model F x)
  embed : IsOpenEmbedding (U.domRestrict F)

variable {U : Set M} {F : M → N}

lemma ChartMap.inj (c : ChartMap U F) : InjOn F U := by
  intro x hx y hy h
  exact congrArg Subtype.val (c.embed.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)

lemma ChartMap.map_nhds (c : ChartMap U F) {x} (hx : x ∈ U) :
    map F (𝓝 x) = 𝓝 (F x) := by
  have h := c.embed.map_nhds_eq ⟨x,hx⟩
  change map (F ∘ (Subtype.val : U → M)) _ = _ at h
  rw [← map_map, map_nhds_subtype_val, nhdsWithin_eq_nhds.mpr (c.opened.mem_nhds hx)] at h
  exact h

set_option maxHeartbeats 600000 in
lemma ChartMap.descend (c : ChartMap U F) {x} (hx : x ∈ U) {ψ : N → ℝ}
    (h : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ (ψ ∘ F) x) :
    ContMDiffAt N.model 𝓘(ℝ, ℝ) ∞ ψ (F x) := by
  let e := extChartAt M.model x
  let d := extChartAt N.model (F x)
  let H := writtenInExtChartAt M.model N.model x F
  have hi := (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    (show x ∉ M.model.boundary M by simp [c.ambient])
  have hr : range M.model ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.mp hi
  have hf := c.smooth.contMDiffAt (c.opened.mem_nhds hx)
  have hd : ContDiffAt ℝ ∞ H (e x) :=
    (contMDiffAt_iff.mp hf).2.contDiffAt hr
  let L := fderiv ℝ H (e x)
  have hj : Function.Injective L := by
    have j := c.immersion x hx
    rw [mfderiv, ite_eq_left (hf.mdifferentiableAt (by simp)), fderivWithin_of_mem_nhds hr] at j
    exact j
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp [c.dim])).mp hj
  let B := (LinearEquiv.ofBijective L.toLinearMap ⟨hj,hs⟩).toContinuousLinearEquiv
  have hB : HasFDerivAt H (B : Model M →L[ℝ] Model N) (e x) :=
    (hd.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let R := hd.localInverse hB hn
  have he := e.left_inv (mem_extChartAt_source (I := M.model) x)
  have h0 : H (e x) = d (F x) := by change d (F (e.symm (e x))) = _; rw [he]
  have hR : ContDiffAt ℝ ∞ R (d (F x)) := h0 ▸ hd.to_localInverse hB hn
  have h1 : R (d (F x)) = e x := by rw [← h0]; exact hd.localInverse_apply_image hB hn
  have hm : ContMDiffAt N.model 𝓘(ℝ, Model M) ∞ (R ∘ d) (F x) :=
    hR.contMDiffAt.comp _ (contMDiffAt_extChartAt (I := N.model))
  have ht : e.target ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.mp
    (ModelWithCorners.isInteriorPoint_iff.mp hi)
  have hk : ContMDiffAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) ∞ ((ψ ∘ F) ∘ e.symm) (e x) :=
    (show ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ (ψ ∘ F) (e.symm (e x)) by rwa [he]).comp _
      ((contMDiffWithinAt_extChartAt_symm_target x (mem_of_mem_nhds ht)).contMDiffAt ht)
  rw [← h1] at hk
  apply (hk.comp (F x) hm).congr_of_eventuallyEq
  rw [← c.map_nhds hx, Filter.EventuallyEq, eventually_map]
  let E := hd.toOpenPartialHomeomorph H hB hn
  filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x),
    (continuousAt_extChartAt (I := M.model) x).preimage_mem_nhds
      (E.open_source.mem_nhds (hd.mem_toOpenPartialHomeomorph_source hB hn))] with y hy hy'
  have h2 : R (H (e y)) = e y := E.left_inv hy'
  change R (d (F (e.symm (e y)))) = _ at h2
  rw [e.left_inv hy] at h2
  simp only [Function.comp_apply,h2,e.left_inv hy]

lemma ChartMap.transport (c : ChartMap U F) (du : D ⊆ U) {φ : M → ℝ} (hφ : Test D φ)
    [Nonempty M] : ∃ ψ, Test (F '' D) ψ ∧ EqOn (ψ ∘ F) φ U := by
  classical
  let ψ := (F '' U).indicator (φ ∘ Function.invFunOn F U)
  have eq : EqOn (ψ ∘ F) φ U := by
    intro x hx
    simp only [ψ,Function.comp_apply,indicator_of_mem (mem_image_of_mem F hx),
      c.inj.leftInvOn_invFunOn hx]
  have sub : tsupport ψ ⊆ F '' tsupport φ := by
    apply closure_minimal _ (hφ.2.1.image_of_continuousOn
      (c.smooth.continuousOn.mono (hφ.2.2.trans du))).isClosed
    intro y hy
    by_cases h : y ∈ F '' U
    · obtain ⟨x,hx,rfl⟩ := h
      refine ⟨x,subset_tsupport φ ?_,rfl⟩
      rw [Function.mem_support,← eq hx]
      exact hy
    · exact (hy (indicator_of_notMem h _)).elim
  refine ⟨ψ,⟨?_,IsCompact.of_isClosed_subset
    (hφ.2.1.image_of_continuousOn (c.smooth.continuousOn.mono (hφ.2.2.trans du)))
    (isClosed_tsupport _) sub,sub.trans (image_mono hφ.2.2)⟩,eq⟩
  intro y _
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hy : y ∈ F '' U
  · obtain ⟨x,hx,rfl⟩ := hy
    exact c.descend hx ((hφ.1.contMDiffAt (univ_mem (f := 𝓝 x))).congr_of_eventuallyEq
      (eq.eventuallyEq_of_mem (c.opened.mem_nhds hx)))
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (image_mono (hφ.2.2.trans du) (sub h))))

lemma ChartMap.pull_trace (c : ChartMap U F) (du : closure D ⊆ U) (do' : IsOpen D)
    {I : Set ℝ} {k : ℝ → N → ℝ} (hk : ZeroBoundary I (F '' D) k) :
    ZeroBoundary I D (fun t x => k t (F x)) := by
  have hm : MapsTo F (closure D) (closure (F '' D)) := fun x hx =>
    ((c.smooth.continuousOn.continuousAt (c.opened.mem_nhds (du hx))).continuousWithinAt).mem_closure_image hx
  constructor
  · exact hk.1.comp (continuousOn_fst.prodMk
      ((c.smooth.continuousOn.mono du).comp continuousOn_snd (fun _ h => h.2)))
      (fun _ h => ⟨h.1,hm h.2⟩)
  intro t ht x hx
  apply hk.2 t ht
  refine ⟨hm hx.1,fun he => hx.2 ?_⟩
  obtain ⟨y,hy,hyx⟩ := interior_subset he
  rw [do'.interior_eq,← c.inj (du (subset_closure hy)) (du hx.1) hyx]
  exact hy

variable {A : ℕ → Manifold} {p : ∀ n, A n}

lemma eventual_maps (C : Comparison q p) (d : Domain D q) :
    ∀ᶠ n in atTop, ChartMap (C.domain n) (C.map n) ∧ closure D ⊆ C.domain n ∧
      C.map n q = p n := by
  filter_upwards [C.pointedEmbedding,C.openImage,C.exhausts _ d.compact] with n hn ho hc
  obtain ⟨he,_,hq,hf,hi,hemb⟩ := hn
  exact ⟨⟨d.ambient,C.opened n,he,hf,hi,⟨hemb,by rw [range_domRestrict]; exact ho⟩⟩,hc,hq⟩

open KernelInterior Sobolev
open scoped ENNReal
local instance adjointLimitBorelSpace (M : Manifold) : BorelSpace M := ⟨rfl⟩

def chartDensity (g : RiemannianMetric M) (o : M) (z : Model M) :=
  Real.sqrt (Matrix.of fun i j => coefficient g o i j z).det

def pullDensity (F : M → N) (g : RiemannianMetric N) (o : M) (z : Model M) :=
  Real.sqrt (Matrix.of fun i j => pulledCoefficient F g o i j z).det

lemma density_close (C : Comparison q p) {g : RiemannianMetric M}
    {G : ∀ n, RiemannianMetric (A n)} (ha : sliceAlong C G g)
    (o : M) {K : Set (Model M)} (hk : IsCompact K) (hs : K ⊆ (chart o).target)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K,
      |pullDensity (C.map n) (G n) o z - chartDensity g o z| < ε * chartDensity g o z := by
  by_contra! hb
  choose i hi z hz bad using frequently_atTop.mp hb
  obtain ⟨x,hx,σ,hσ,ht⟩ := hk.tendsto_subseq hz
  have hi' : Tendsto (i ∘ σ) atTop atTop :=
    tendsto_atTop_mono (fun l => hi (σ l)) hσ.tendsto_atTop
  have ht' : Tendsto (z ∘ σ) atTop (𝓝[K] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun _ => hz _⟩
  let B := fun y => Matrix.of fun j k => coefficient g o j k y
  let P := fun n y => Matrix.of fun j k => pulledCoefficient (C.map n) (G n) o j k y
  have hB : Tendsto (fun l => B (z (σ l))) atTop (𝓝 (B x)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k =>
      (((ha o j k).1.continuousOn.mono hs) x hx).tendsto.comp ht'
  have hP : Tendsto (fun l => P (i (σ l)) (z (σ l))) atTop (𝓝 (B x)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
    have hu : TendstoUniformlyOn (fun l y => P (i (σ l)) y j k)
        (coefficient g o j k) atTop K := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      exact fun δ hδ => hi'.eventually
        (Metric.tendstoUniformlyOn_iff.mp (smoothLimit_values (ha o j k) hk hs) δ hδ)
    exact hu.tendsto_comp (((ha o j k).1.continuousOn.mono hs) x hx) ht'
  have d := continuous_id.matrix_det.tendsto (B x)
  have lim := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := ε) |>.mul (d.comp hB).sqrt)
    (((d.comp hP).sqrt.sub (d.comp hB).sqrt).abs) (Eventually.of_forall fun l => bad (σ l))
  change ε * Real.sqrt (B x).det ≤ |Real.sqrt (B x).det - Real.sqrt (B x).det| at lim
  rw [sub_self,abs_zero] at lim
  exact (mul_pos he (Real.sqrt_pos.mpr (chartPositive g (hs hx)).det_pos)).not_ge lim

lemma volume_in_chart {g : RiemannianMetric N} (V : Volume g)
    {S : Set (Model N)} (hs : MeasurableSet S) {f : Model N → N} (hi : InjOn f S)
    (hd : ∀ x ∈ S, MDifferentiableAt 𝓘(ℝ, Model N) N.model f x)
    (a : N) (ht : MapsTo f S (chart a).source) :
    V.measure.μ (f '' S) = ∫⁻ x in S, ENNReal.ofReal (mapJac g f x) := by
  let L := fun x => fderiv ℝ (chart a ∘ f) x
  have dc (x) (hx : x ∈ S) : MDifferentiableAt N.model 𝓘(ℝ, Model N) (chart a) (f x) :=
    mdifferentiableAt_extChartAt (by simpa [chart] using ht hx)
  have dL (x) (hx : x ∈ S) : HasFDerivWithinAt (chart a ∘ f) (L x) S x :=
    (mdifferentiableAt_iff_differentiableAt.mp
      ((dc x hx).comp x (hd x hx))).hasFDerivAt.hasFDerivWithinAt
  have inj := (chart a).injOn.comp hi ht
  have hm := hs.image_of_continuousOn_injOn
    (show ContinuousOn (chart a ∘ f) S from fun x hx => (dL x hx).continuousWithinAt) inj
  have src : MeasurableSet (chart a).source := (isOpen_extChartAt_source a).measurableSet
  have am : AEMeasurable (chart a) (V.measure.μ.restrict (chart a).source) :=
    (continuousOn_extChartAt a).aemeasurable src
  have eq : (chart a) ⁻¹' ((chart a ∘ f) '' S) ∩ (chart a).source = f '' S := by
    ext y
    constructor
    · rintro ⟨⟨x,hx,hxy⟩,hy⟩
      exact ⟨x,hx,(chart a).injOn (ht hx) hy hxy⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,ht hx⟩
  have key := congrArg (fun μ : Measure (Model N) => μ ((chart a ∘ f) '' S))
    (V.measure.formula a)
  rw [Measure.map_apply_of_aemeasurable am hm,Measure.restrict_apply' src,eq,
    withDensity_apply _ hm,Measure.restrict_restrict_of_subset
      ((chart a).mapsTo.comp ht).image_subset,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs dL inj] at key
  refine key.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem hs] with x hx
  have he : L x = (tangentCoordChange N.model (f x) a (f x)).comp
      (mfderiv 𝓘(ℝ, Model N) N.model f x : Model N →L[ℝ] Model N) := by
    rw [← chart_linear (ht hx)]
    have hh := mfderiv_comp x (dc x hx) (hd x hx)
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  unfold mapJac
  erw [jac_rho V (ht hx),← he,ENNReal.ofReal_mul (abs_nonneg _)]
  simp only [Function.comp_apply,(chart a).left_inv (ht hx)]

lemma volume_param {g : RiemannianMetric N} (V : Volume g)
    {m : ℕ} (dim : m = N.dim)
    {K S : Set (Box m)} (hk : IsCompact K) (hs : MeasurableSet S) (sub : S ⊆ K)
    {f : Box m → N} (hi : InjOn f K)
    (hd : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, Box m) N.model f x) :
    V.measure.μ (f '' S) = ∫⁻ x in S, ENNReal.ofReal (jacN g f x) := by
  subst m
  classical
  have hc : ContinuousOn f K := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨t,ht⟩ := (hk.image_of_continuousOn hc).elim_finite_subcover
    (fun a : N => (chart a).source) (fun a => isOpen_extChartAt_source a)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  have cov : ∀ x ∈ S, ∃ a ∈ t, f x ∈ (chart a).source := by
    intro x hx
    simpa only [mem_iUnion,exists_prop] using ht (mem_image_of_mem f (sub hx))
  clear ht
  induction t using Finset.induction_on generalizing S with
  | empty =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using cov x hx
    simp [e]
  | @insert a t _ ih =>
    let B := K ∩ f ⁻¹' (chart a).source
    have hb : MeasurableSet B := by
      obtain ⟨T,hT,e⟩ := continuousOn_iff'.mp hc (chart a).source (isOpen_extChartAt_source a)
      unfold B
      rw [inter_comm,e]
      exact hT.measurableSet.inter hk.measurableSet
    have hb' := hb.inter hs
    have hsub : B ∩ S ⊆ K := inter_subset_right.trans sub
    have hdis : Disjoint (f '' (Bᶜ ∩ S)) (f '' (B ∩ S)) := by
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      exact hx.1 ((hi (hsub hy) (sub hx.2) he) ▸ hy.1)
    have split : f '' S = f '' (Bᶜ ∩ S) ∪ f '' (B ∩ S) := by
      rw [← image_union,← union_inter_distrib_right,compl_union_self,univ_inter]
    rw [split,measure_union hdis (hb'.image_of_continuousOn_injOn
      (hc.mono hsub) (hi.mono hsub)),← lintegral_add_compl _ hb,
      Measure.restrict_restrict hb,Measure.restrict_restrict hb.compl,add_comm]
    congr 1
    · exact volume_in_chart V hb' (hi.mono hsub) (fun x h => hd x (hsub h)) a
        (fun _ h => h.1.2)
    apply ih (hb.compl.inter hs) (inter_subset_right.trans sub)
    intro x hx
    obtain ⟨b,hb'',h⟩ := cov x hx.2
    rcases Finset.mem_insert.mp hb'' with rfl|hbt
    · exact (hx.1 ⟨sub hx.2,h⟩).elim
    exact ⟨b,hbt,h⟩

lemma volume_chart {g : RiemannianMetric M} (V : Volume g) (o : M)
    {K S : Set (Model M)} (hk : IsCompact K) (ht : K ⊆ interior (chart o).target)
    (hs : MeasurableSet S) (sub : S ⊆ K) :
    V.measure.μ ((chart o).symm '' S) =
      ∫⁻ z in S, ENNReal.ofReal (chartDensity g o z) := by
  rw [volume_param V rfl hk hs sub ((chart o).symm.injOn.mono (ht.trans interior_subset))
    (fun z hz => chart_deriv (ht hz))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  simp only [jacN,inverse_frame (ht (sub hz)),chartDensity,coefficient]

lemma ChartMap.volume_pull {g : RiemannianMetric N} (W : Volume g)
    (c : ChartMap U F) (o : M)
    {K S : Set (Model M)} (hk : IsCompact K) (ht : K ⊆ interior (chart o).target)
    (hu : MapsTo (chart o).symm K U) (hs : MeasurableSet S) (sub : S ⊆ K) :
    W.measure.μ (F '' ((chart o).symm '' S)) =
      ∫⁻ z in S, ENNReal.ofReal (pullDensity F g o z) := by
  have hd (z) (hz : z ∈ K) :=
    (c.smooth.contMDiffAt (c.opened.mem_nhds (hu hz))).mdifferentiableAt (by simp)
  rw [image_image]
  change W.measure.μ ((F ∘ (chart o).symm) '' S) = _
  rw [volume_param W c.dim hk hs sub
    (c.inj.comp ((chart o).symm.injOn.mono (ht.trans interior_subset)) hu)
    (fun z hz => (hd z hz).comp z (chart_deriv (ht hz)))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  have h := sub hz
  have eq (i : Fin M.dim) :
      mfderiv 𝓘(ℝ, Model M) N.model (F ∘ (chart o).symm) z (Pi.single i 1) =
      mfderiv M.model N.model F ((chart o).symm z) (chartFrame o ((chart o).symm z) i) := by
    rw [mfderiv_comp z (hd z h) (chart_deriv (ht h))]
    exact congrArg (mfderiv M.model N.model F ((chart o).symm z)) (inverse_frame (ht h) i)
  simp only [jacN,eq,pullDensity,pulledCoefficient,Function.comp_apply]

lemma paired_transport {a b s : ℝ} {G : ℝ → RiemannianMetric N}
    {W : ∀ t, Volume (G t)} {v : ℝ → N → ℝ}
    (d : Domain D q) (c : ChartMap U F) (du : closure D ⊆ U)
    (kv : Kernel W (F '' D) a b (F q) v) (hs : s ∈ Ico a b)
    {φ : M → ℝ} (hφ : Test D φ) :
    ∃ ψ k, Test (F '' D) ψ ∧ EqOn (ψ ∘ F) φ U ∧
      Adjoint G (F '' D) s b ψ k ∧
      ZeroBoundary (Icc s b) D (fun t x => k t (F x)) ∧
      EqOn (k s ∘ F) φ D ∧
      (∫ y in F '' D, ψ y * v s y ∂(W s).measure.μ) = k b (F q) := by
  let : Nonempty M := ⟨q⟩
  obtain ⟨ψ,hψ,eq⟩ := c.transport (subset_closure.trans du) hφ
  obtain ⟨k,hk⟩ := kv.adjoint s hs ψ hψ
  refine ⟨ψ,k,hψ,eq,hk,c.pull_trace du d.opened hk.1,?_,kv.pairing s hs ψ hψ k hk⟩
  exact fun x hx => (hk.2.1 (mem_image_of_mem F hx)).trans (eq (du (subset_closure hx)))

/-- Comparison on every measurable piece of one compact coordinate patch,
with a single threshold for the entire patch. -/
lemma volume_comparison (C : Comparison q p) (d : Domain D q)
    {g : RiemannianMetric M} {G : ∀ n, RiemannianMetric (A n)}
    (ha : sliceAlong C G g) (V : Volume g) (W : ∀ n, Volume (G n))
    (o : M) {K : Set (Model M)} (hk : IsCompact K) (ht : K ⊆ interior (chart o).target)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n in atTop, ∀ S ⊆ K, MeasurableSet S →
      ENNReal.ofReal (1 - ε) * V.measure.μ ((chart o).symm '' S) ≤
        (W n).measure.μ (C.map n '' ((chart o).symm '' S)) ∧
      (W n).measure.μ (C.map n '' ((chart o).symm '' S)) ≤
        ENNReal.ofReal (1 + ε) * V.measure.μ ((chart o).symm '' S) := by
  have hs := ht.trans interior_subset
  have hc := hk.image_of_continuousOn ((continuousOn_extChartAt_symm o).mono hs)
  filter_upwards [eventual_maps C d,C.exhausts _ hc,density_close C ha o hk hs he]
    with n hn hu hδ
  intro S sub hS
  rw [volume_chart V o hk ht hS sub,hn.1.volume_pull (W n) o hk ht
    (mapsTo_iff_image_subset.mpr hu) hS sub,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with z hz
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr he')]
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_lt.mp (hδ z (sub hz))).1]
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with z hz
    rw [← ENNReal.ofReal_mul (show 0 ≤ 1 + ε by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_lt.mp (hδ z (sub hz))).2]


lemma meas_pre {E Y : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : E → Y} {K : Set E} {S : Set Y} (hc : ContinuousOn f K)
    (hk : MeasurableSet K) (hs : MeasurableSet S) :
    MeasurableSet (f ⁻¹' S ∩ K) := by
  have h := (MeasurableEmbedding.subtype_coe hk).measurableSet_image.mpr
    (hc.domRestrict.measurable hs)
  change MeasurableSet (Subtype.val '' ((Subtype.val : K → E) ⁻¹' (f ⁻¹' S))) at h
  simpa only [Subtype.image_preimage_coe,inter_comm] using h

lemma patch_comparison (C : Comparison q p) (d : Domain D q)
    {g : RiemannianMetric M} {G : ∀ n, RiemannianMetric (A n)}
    (ha : sliceAlong C G g) (V : Volume g) (W : ∀ n, Volume (G n))
    (o : M) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ B ∈ 𝓝 o, MeasurableSet B ∧ ∀ᶠ n in atTop, ∀ S ⊆ B, MeasurableSet S →
      MeasurableSet (C.map n '' S) ∧
      ENNReal.ofReal (1 - ε) * V.measure.μ S ≤ (W n).measure.μ (C.map n '' S) ∧
      (W n).measure.μ (C.map n '' S) ≤ ENNReal.ofReal (1 + ε) * V.measure.μ S := by
  have hi := (M.model.isInteriorPoint_iff_not_isBoundaryPoint o).mpr
    (show o ∉ M.model.boundary M by simp [d.ambient])
  have ht : chart o o ∈ interior (chart o).target := ModelWithCorners.isInteriorPoint_iff.mp hi
  obtain ⟨K,hc,hKi,hsub⟩ := exists_compact_subset isOpen_interior ht
  have hK := mem_interior_iff_mem_nhds.mp hKi
  have hs := hsub.trans interior_subset
  have hcont := (continuousOn_extChartAt_symm o).mono hs
  let B := (chart o).symm '' K
  have hb : IsCompact B := hc.image_of_continuousOn hcont
  have ho : B ∈ 𝓝 o := by
    filter_upwards [(continuousAt_extChartAt (I := M.model) o).preimage_mem_nhds hK,
      (isOpen_extChartAt_source (I := M.model) o).mem_nhds (mem_extChartAt_source o)] with x hx hx'
    exact ⟨chart o x,hx,(chart o).left_inv hx'⟩
  refine ⟨B,ho,hb.measurableSet,?_⟩
  filter_upwards [volume_comparison C d ha V W o hc hsub he he',
    eventual_maps C d,C.exhausts B hb] with n hn hn' hu
  intro S hS hm
  let T := (chart o).symm ⁻¹' S ∩ K
  have e : (chart o).symm '' T = S := by
    unfold T
    rw [image_preimage_inter]
    exact inter_eq_self_of_subset_left hS
  have mt : MeasurableSet T := meas_pre hcont hc.measurableSet hm
  rw [← e,image_image]
  refine ⟨mt.image_of_continuousOn_injOn ?_ ?_,?_⟩
  · exact ((hn'.1.smooth.continuousOn.comp hcont
      (mapsTo_iff_image_subset.mpr hu)).mono inter_subset_right)
  · exact (hn'.1.inj.comp ((chart o).symm.injOn.mono hs)
      (mapsTo_iff_image_subset.mpr hu)).mono inter_subset_right
  · simpa only [image_image] using hn T inter_subset_right mt

lemma domain_comparison (C : Comparison q p) (d : Domain D q)
    {g : RiemannianMetric M} {G : ∀ n, RiemannianMetric (A n)}
    (ha : sliceAlong C G g) (V : Volume g) (W : ∀ n, Volume (G n))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n in atTop, ∀ S ⊆ closure D, MeasurableSet S →
      MeasurableSet (C.map n '' S) ∧
      ENNReal.ofReal (1 - ε) * V.measure.μ S ≤ (W n).measure.μ (C.map n '' S) ∧
      (W n).measure.μ (C.map n '' S) ≤ ENNReal.ofReal (1 + ε) * V.measure.μ S := by
  classical
  choose B hb hm hv using fun x => patch_comparison C d ha V W x he he'
  obtain ⟨t,ht⟩ := d.compact.elim_finite_subcover (fun x => interior (B x))
    (fun _ => isOpen_interior) (fun x _ =>
      mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hb x)⟩)
  filter_upwards [eventual_maps C d,(eventually_all_finset t).mpr (fun x _ => hv x)]
    with n hn hv'
  intro S hs hS
  have cov : ∀ y ∈ S, ∃ x ∈ t, y ∈ B x := by
    intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp (ht (hs hy))
    obtain ⟨hx',hy'⟩ := mem_iUnion.mp hx
    exact ⟨x,hx',interior_subset hy'⟩
  clear ht
  induction t using Finset.induction_on generalizing S with
  | empty =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using cov x hx
    simp [e]
  | @insert a t _ ih =>
    have inj := hn.1.inj.mono (hs.trans hn.2.1)
    have dis : Disjoint (S \ B a) (S ∩ B a) := disjoint_left.mpr fun _ h k => h.2 k.2
    have dis' : Disjoint (C.map n '' (S \ B a)) (C.map n '' (S ∩ B a)) := by
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      exact hx.2 ((inj hy.1 hx.1 e) ▸ hy.2)
    obtain ⟨m₁,l₁,r₁⟩ := ih (fun x hx => hv' x (Finset.mem_insert_of_mem hx))
      (S \ B a) (sdiff_subset.trans hs) (hS.diff (hm a)) (by
        intro x hx
        obtain ⟨b,hb',h⟩ := cov x hx.1
        rcases Finset.mem_insert.mp hb' with rfl|ht'
        · exact (hx.2 h).elim
        exact ⟨b,ht',h⟩)
    obtain ⟨m₂,l₂,r₂⟩ := hv' a (Finset.mem_insert_self _ _) (S ∩ B a)
      inter_subset_right (hS.inter (hm a))
    have e : S = (S \ B a) ∪ (S ∩ B a) := by ext; simp
    rw [e,image_union,measure_union dis' m₂,measure_union dis (hS.inter (hm a)),
      mul_add,mul_add]
    exact ⟨m₁.union m₂,add_le_add l₁ l₂,add_le_add r₁ r₂⟩


lemma measure_comparison (C : Comparison q p) (d : Domain D q)
    {g : RiemannianMetric M} {G : ∀ n, RiemannianMetric (A n)}
    (ha : sliceAlong C G g) (V : Volume g) (W : ∀ n, Volume (G n))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n in atTop,
      let μ := (V.measure.μ.restrict D).map (C.map n)
      let ν := (W n).measure.μ.restrict (C.map n '' D)
      ENNReal.ofReal (1 - ε) • μ ≤ ν ∧ ν ≤ ENNReal.ofReal (1 + ε) • μ := by
  filter_upwards [eventual_maps C d,domain_comparison C d ha V W he he'] with n hn h
  have hc := hn.1.smooth.continuousOn.mono (subset_closure.trans hn.2.1)
  have hm := hc.aemeasurable (μ := V.measure.μ) d.opened.measurableSet
  have aux (T : Set (A n)) (hT : MeasurableSet T) :=
    (h _ (inter_subset_right.trans subset_closure) (meas_pre hc d.opened.measurableSet hT)).2
  dsimp only
  constructor
  · refine Measure.le_intro fun T hT _ => ?_
    rw [Measure.smul_apply,Measure.map_apply_of_aemeasurable hm hT,
      Measure.restrict_apply' d.opened.measurableSet,Measure.restrict_apply hT]
    simpa only [image_preimage_inter,smul_eq_mul] using (aux T hT).1
  · refine Measure.le_intro fun T hT _ => ?_
    rw [Measure.smul_apply,Measure.map_apply_of_aemeasurable hm hT,
      Measure.restrict_apply' d.opened.measurableSet,Measure.restrict_apply hT]
    simpa only [image_preimage_inter,smul_eq_mul] using (aux T hT).2


lemma remove_density {X : Type} [MeasurableSpace X] {μ ν : Measure X} {f : X → ℝ}
    (hf : Integrable f ν) (hp : 0 ≤ᵐ[ν] f) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (hl : ENNReal.ofReal (1 - ε) • μ ≤ ν) (hr : ν ≤ ENNReal.ofReal (1 + ε) • μ) :
    Integrable f μ ∧ (1 - ε) * (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν) ∧
      (∫ x, f x ∂ν) ≤ (1 + ε) * (∫ x, f x ∂μ) := by
  have h0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr he')).ne'
  have hμ := (integrable_smul_measure h0 ENNReal.ofReal_ne_top).mp (hf.mono_measure hl)
  have hpm : 0 ≤ᵐ[μ] f := by
    have h := ae_mono hl hp
    rwa [Measure.ae_ennreal_smul_measure_eq h0] at h
  have h₁ := integral_mono_measure hl hp hf
  have h₂ := integral_mono_measure hr (Measure.ae_smul_measure hpm _)
    (hμ.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr he'.le)] at h₁
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity)] at h₂
  exact ⟨hμ,h₁,h₂⟩

lemma squeeze_pairings {w y : ℕ → ℝ} {L : ℝ} (hy : Tendsto y atTop (𝓝 L))
    (hb : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in atTop,
      (1-ε) * w n ≤ y n ∧ y n ≤ (1+ε) * w n) : Tendsto w atTop (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have h : Tendsto (fun ε : ℝ => (1+ε) * r) (𝓝[>] 0) (𝓝 r) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const r
    obtain ⟨ε,hε,h1,h2⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
      (h.eventually (gt_mem_nhds hr)))).exists
    filter_upwards [hb ε hε h1,hy.eventually (lt_mem_nhds h2)] with n h₁ h₂
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le h₂ h₁.2) (by linarith [show 0 < ε from hε])
  · intro r hr
    have h : Tendsto (fun ε : ℝ => (1-ε) * r) (𝓝[>] 0) (𝓝 r) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const r
    obtain ⟨ε,hε,h1,h2⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
      (h.eventually (lt_mem_nhds hr)))).exists
    filter_upwards [hb ε hε h1,hy.eventually (gt_mem_nhds h2)] with n h₁ h₂
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h₁.1 h₂) (sub_nonneg.mpr (le_of_lt h1))


lemma transfer_nonnegative (C : Comparison q p) (d : Domain D q)
    {g : RiemannianMetric M} {G : ∀ n, RiemannianMetric (A n)}
    (ha : sliceAlong C G g) (V : Volume g) (W : ∀ n, Volume (G n))
    (f : ∀ n, A n → ℝ) {L : ℝ}
    (hf : ∀ᶠ n in atTop, IntegrableOn (f n) (C.map n '' D) (W n).measure.μ ∧
      0 ≤ᵐ[(W n).measure.μ.restrict (C.map n '' D)] f n)
    (hl : Tendsto (fun n => ∫ y in C.map n '' D, f n y ∂(W n).measure.μ) atTop (𝓝 L)) :
    Tendsto (fun n => ∫ x in D, f n (C.map n x) ∂V.measure.μ) atTop (𝓝 L) := by
  apply squeeze_pairings hl
  intro ε he he'
  filter_upwards [hf,eventual_maps C d,measure_comparison C d ha V W he he'.le]
    with n hn hc hm
  have h := remove_density hn.1 hn.2 he he' hm.1 hm.2
  have am := (hc.1.smooth.continuousOn.mono (subset_closure.trans hc.2.1)).aemeasurable
    (μ := V.measure.μ) d.opened.measurableSet
  rw [← integral_map am h.1.aestronglyMeasurable]
  exact h.2

lemma test_integrable {φ v : M → ℝ} (hφ : Test D φ)
    {μ : Measure M} (hv : Integrable v μ) : Integrable (fun x => φ x * v x) μ := by
  have hc := continuousOn_univ.mp hφ.1.continuousOn
  obtain ⟨B,hB⟩ := hφ.2.1.exists_bound_of_continuousOn hc.continuousOn
  apply hv.bdd_mul (c := |B|) hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact (hB x hx).trans (le_abs_self _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma positive_tests (d : Domain D q) {φ : M → ℝ} (hφ : Test D φ) :
    ∃ χ, Test D χ ∧ Test D (φ + χ) ∧ (∀ x ∈ D, 0 ≤ χ x) ∧
      ∀ x ∈ D, 0 ≤ (φ + χ) x := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional M.model
  obtain ⟨B,hB⟩ := d.compact.exists_bound_of_continuousOn
    (hφ.1.continuousOn.mono (subset_univ _))
  obtain ⟨f,h0,h1,hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (n := ⊤) d.opened.isClosed_compl (isClosed_tsupport φ) (disjoint_compl_left.mono_right hφ.2.2)
  let χ := fun x => |B| * f x
  have pos (x) : 0 ≤ χ x := mul_nonneg (abs_nonneg _) (hf x).1
  have sc : ScalarOn M univ χ :=
    contMDiffOn_const.mul f.contMDiff.contMDiffOn
  have make {u : M → ℝ} (hu : ScalarOn M univ u)
      (hz : ∀ x ∉ D, u =ᶠ[𝓝 x] 0) : Test D u := by
    have sub : tsupport u ⊆ D := fun x hx =>
      Classical.byContradiction fun h => (notMem_tsupport_iff_eventuallyEq.mpr (hz x h)) hx
    exact ⟨hu,d.compact.of_isClosed_subset (isClosed_tsupport _) (sub.trans subset_closure),sub⟩
  have zero (x) (hx : x ∉ D) : χ =ᶠ[𝓝 x] 0 := by
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show x ∈ Dᶜ from hx))] with y hy
    simp [χ,hy]
  refine ⟨χ,make sc zero,make (hφ.1.add sc) ?_,fun x _ => pos x,?_⟩
  · intro x hx
    have h : φ =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφ.2.2 h))
    simpa using h.add (zero x hx)
  intro x hx
  rw [Pi.add_apply]
  by_cases ht : x ∈ tsupport φ
  · have e : χ x = |B| := by unfold χ; rw [h1.self_of_nhdsSet x ht,mul_one]
    rw [e]
    have a := (hB x (subset_closure hx)).trans (le_abs_self B)
    rw [Real.norm_eq_abs] at a
    linarith [(abs_le.mp a).1]
  · rw [image_eq_zero_of_notMem_tsupport ht,zero_add]; exact pos x


/-- A nonnegative image test controls the unweighted pullback because the two
measures are uniformly comparable. Split a signed test using a smooth majorant. -/
lemma from_image_tests (C : Comparison q p) (d : Domain D q)
    {g : RiemannianMetric M} {G : ∀ n, RiemannianMetric (A n)}
    (ha : sliceAlong C G g) (V : Volume g) (W : ∀ n, Volume (G n))
    {u : M → ℝ} {v : ∀ n, A n → ℝ}
    (hu : IntegrableOn u D V.measure.μ)
    (hv : ∀ᶠ n in atTop, IntegrableOn (v n) (C.map n '' D) (W n).measure.μ ∧
      ∀ y ∈ C.map n '' D, 0 ≤ v n y)
    (tests : ∀ φ, Test D φ → (∀ x ∈ D, 0 ≤ φ x) →
      ∃ ψ : ∀ n, A n → ℝ,
        (∀ᶠ n in atTop, Test (C.map n '' D) (ψ n) ∧ EqOn (ψ n ∘ C.map n) φ D) ∧
        Tendsto (fun n => ∫ y in C.map n '' D, ψ n y * v n y ∂(W n).measure.μ)
          atTop (𝓝 (∫ x in D, φ x * u x ∂V.measure.μ)))
    {φ : M → ℝ} (hφ : Test D φ) :
    Tendsto (fun n => ∫ x in D, φ x * v n (C.map n x) ∂V.measure.μ)
      atTop (𝓝 (∫ x in D, φ x * u x ∂V.measure.μ)) := by
  have trans (w : M → ℝ) (hw : Test D w) (pos : ∀ x ∈ D, 0 ≤ w x) :
      (∀ᶠ n in atTop, IntegrableOn (fun x => w x * v n (C.map n x)) D V.measure.μ) ∧
      Tendsto (fun n => ∫ x in D, w x * v n (C.map n x) ∂V.measure.μ)
        atTop (𝓝 (∫ x in D, w x * u x ∂V.measure.μ)) := by
    obtain ⟨ψ,hψ,hl⟩ := tests w hw pos
    let f := fun n y => ψ n y * v n y
    have hp : ∀ᶠ n in atTop, IntegrableOn (f n) (C.map n '' D) (W n).measure.μ ∧
        0 ≤ᵐ[(W n).measure.μ.restrict (C.map n '' D)] f n := by
      filter_upwards [hv,hψ,domain_comparison C d ha V W zero_lt_one le_rfl] with n hn h en
      refine ⟨test_integrable h.1 hn.1,?_⟩
      filter_upwards [ae_restrict_mem (en D subset_closure d.opened.measurableSet).1] with y hy
      obtain ⟨x,hx,rfl⟩ := hy
      exact mul_nonneg ((pos x hx).trans_eq (h.2 hx).symm) (hn.2 _ (mem_image_of_mem _ hx))
    have eq : ∀ᶠ n in atTop, (f n ∘ C.map n) =ᵐ[V.measure.μ.restrict D]
        (fun x => w x * v n (C.map n x)) := by
      filter_upwards [hψ] with n hn
      filter_upwards [ae_restrict_mem d.opened.measurableSet] with x hx
      exact congrArg (fun r => r * v n (C.map n x)) (hn.2 hx)
    constructor
    · filter_upwards [hp,eq,eventual_maps C d,
        measure_comparison C d ha V W (show (0:ℝ)<1/2 by norm_num) (by norm_num)]
        with n hn e hc hm
      have h := remove_density hn.1 hn.2 (show (0:ℝ)<1/2 by norm_num) (by norm_num) hm.1 hm.2
      exact (h.1.comp_aemeasurable
        ((hc.1.smooth.continuousOn.mono (subset_closure.trans hc.2.1)).aemeasurable
          d.opened.measurableSet)).congr e
    · exact (transfer_nonnegative C d ha V W f hp hl).congr'
        (eq.mono fun _ e => integral_congr_ae e)
  obtain ⟨χ,hχ,hs,hp,hp'⟩ := positive_tests d hφ
  obtain ⟨i₁,t₁⟩ := trans (φ + χ) hs hp'
  obtain ⟨i₂,t₂⟩ := trans χ hχ hp
  have e (k : M → ℝ) (h₁ : IntegrableOn (fun x => (φ + χ) x * k x) D V.measure.μ)
      (h₂ : IntegrableOn (fun x => χ x * k x) D V.measure.μ) :
      (∫ x in D, (φ + χ) x * k x ∂V.measure.μ) - (∫ x in D, χ x * k x ∂V.measure.μ) =
        ∫ x in D, φ x * k x ∂V.measure.μ := by
    rw [← integral_sub h₁ h₂]
    simp only [Pi.add_apply,add_mul,add_sub_cancel_right]
  rw [← e u (test_integrable hs hu) (test_integrable hχ hu)]
  apply (t₁.sub t₂).congr'
  filter_upwards [i₁,i₂] with n h₁ h₂
  exact e (v n ∘ C.map n) h₁ h₂

open Parabolic KernelComparison
open scoped ContDiff
set_option maxHeartbeats 700000

lemma eval_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ → E →L[ℝ] ℝ} {A : E →L[ℝ] ℝ} {y : ℕ → E} {a : E}
    (hl : Tendsto L atTop (𝓝 A)) (hy : Tendsto y atTop (𝓝 a)) :
    Tendsto (fun n => L n (y n)) atTop (𝓝 (A a)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (A,a)).comp (hl.prodMk_nhds hy)

section Jets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : ℕ → E} {x : E} {f k : ℕ → E → ℝ} {u w : E → ℝ}

/-- Spatial jets evaluated along moving space-time points. The time is
already incorporated into the choice of slice for each index. -/
structure First (z : ℕ → E) (x : E) (f : ℕ → E → ℝ) (u : E → ℝ) : Prop where
  smooth : ∀ᶠ n in atTop, DifferentiableAt ℝ (f n) (z n)
  limit : DifferentiableAt ℝ u x
  value : Tendsto (fun n => f n (z n)) atTop (𝓝 (u x))
  rate : ∀ v, Tendsto (fun n => fderiv ℝ (f n) (z n) v) atTop (𝓝 (fderiv ℝ u x v))

namespace First
lemma const (c : ℝ) : First z x (fun _ _ => c) (fun _ => c) := by
  refine ⟨Eventually.of_forall fun _ => differentiableAt_const _,differentiableAt_const _,
    tendsto_const_nhds,fun v => ?_⟩
  simp

lemma add (h : First z x f u) (g : First z x k w) :
    First z x (fun n y => f n y + k n y) (fun y => u y + w y) := by
  refine ⟨(h.smooth.and g.smooth).mono fun _ e => e.1.add e.2,
    h.limit.add g.limit,h.value.add g.value,fun v => ?_⟩
  rw [fderiv_fun_add h.limit g.limit]
  apply ((h.rate v).add (g.rate v)).congr'
  filter_upwards [h.smooth,g.smooth] with n hn gn
  rw [fderiv_fun_add hn gn]
  rfl

lemma mul (h : First z x f u) (g : First z x k w) :
    First z x (fun n y => f n y * k n y) (fun y => u y * w y) := by
  refine ⟨(h.smooth.and g.smooth).mono fun _ e => e.1.mul e.2,
    h.limit.mul g.limit,h.value.mul g.value,fun v => ?_⟩
  rw [fderiv_fun_mul h.limit g.limit]
  apply ((h.value.mul (g.rate v)).add (g.value.mul (h.rate v))).congr'
  filter_upwards [h.smooth,g.smooth] with n hn gn
  rw [fderiv_fun_mul hn gn]
  rfl

lemma comp (h : First z x f u) {φ : ℝ → ℝ} (hp : ContDiffAt ℝ 1 φ (u x)) :
    First z x (fun n y => φ (f n y)) (fun y => φ (u y)) := by
  have hd := hp.differentiableAt one_ne_zero
  have ed := h.value.eventually (hp.eventually (by simp))
  refine ⟨?_,hd.comp x h.limit,hp.continuousAt.tendsto.comp h.value,fun v => ?_⟩
  · filter_upwards [h.smooth,ed] with n hn hu
    exact (hu.differentiableAt one_ne_zero).comp _ hn
  have H := eval_limit ((hp.continuousAt_fderiv one_ne_zero).tendsto.comp h.value) (h.rate v)
  change Tendsto _ _ (𝓝 (fderiv ℝ (φ ∘ u) x v))
  rw [fderiv_comp x hd h.limit]
  apply H.congr'
  filter_upwards [h.smooth,ed] with n hn hu
  exact (DFunLike.congr_fun (fderiv_comp (z n) (hu.differentiableAt one_ne_zero) hn) v).symm

lemma sum {ι : Type} (s : Finset ι) {F : ι → ℕ → E → ℝ} {G : ι → E → ℝ}
    (h : ∀ i, First z x (F i) (G i)) :
    First z x (fun n y => ∑ i ∈ s, F i n y) (fun y => ∑ i ∈ s, G i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (z := z) (x := x) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma prod {ι : Type} (s : Finset ι) {F : ι → ℕ → E → ℝ} {G : ι → E → ℝ}
    (h : ∀ i, First z x (F i) (G i)) :
    First z x (fun n y => ∏ i ∈ s, F i n y) (fun y => ∏ i ∈ s, G i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (z := z) (x := x) 1)
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {P : ℕ → E → Matrix ι ι ℝ} {Q : E → Matrix ι ι ℝ}
lemma det (h : ∀ i j, First z x (fun n y => P n y i j) (fun y => Q y i j)) :
    First z x (fun n y => (P n y).det) (fun y => (Q y).det) := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  apply sum
  intro σ
  apply (const _).mul
  apply prod
  exact fun j => h _ _

lemma inv (h : ∀ i j, First z x (fun n y => P n y i j) (fun y => Q y i j))
    (hd : 0 < (Q x).det) (i j : ι) :
    First z x (fun n y => (P n y)⁻¹ i j) (fun y => (Q y)⁻¹ i j) := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply]
  refine ((det h).comp (contDiffAt_inv ℝ hd.ne')).mul ?_
  apply det
  intro a b
  simp only [Matrix.updateRow_apply]
  split <;> first | exact h _ _ | exact const _

end First

variable {O : Set E} {I : Set ℝ} {r : E × ℝ} {F : E × ℝ → ℝ}

lemma slice_deriv (ho : IsOpen O) (hr : r ∈ O ×ˢ I)
    (hf : DifferentiableWithinAt ℝ F (O ×ˢ I) r) :
    HasFDerivAt (fun y => F (y,r.2)) ((fderivWithin ℝ F (O ×ˢ I) r).comp
      (ContinuousLinearMap.inl ℝ E ℝ)) r.1 := by
  have hu : HasFDerivAt (fun y : E => (y,r.2)) (ContinuousLinearMap.inl ℝ E ℝ) r.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact (hf.hasFDerivWithinAt.comp r.1 hu.hasFDerivWithinAt
    (show MapsTo (fun y => (y,r.2)) O (O ×ˢ I) from fun _ h => ⟨h,hr.2⟩)).hasFDerivAt
      (ho.mem_nhds hr.1)

lemma slice_rate_smooth (ho : IsOpen O) (hi : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ ∞ F (O ×ˢ I)) (v : E) :
    ContDiffOn ℝ ∞ (fun y : E × ℝ => fderiv ℝ (fun w => F (w,y.2)) y.1 v) (O ×ˢ I) := by
  apply ((hf.fderivWithin (ho.uniqueDiffOn.prod hi) (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := (v,(0:ℝ))))).congr
  intro y hy
  exact DFunLike.congr_fun (slice_deriv ho hy (hf.differentiableOn (by simp) y hy)).fderiv v

lemma slice_jet {K : Set (E × ℝ)} (ho : IsOpen O) (hi : UniqueDiffOn ℝ I)
    {P : ℕ → E × ℝ → ℝ} (hp : smoothLimitOn (O ×ˢ I) P F)
    (hk : IsCompact K) (hs : K ⊆ O ×ˢ I)
    {u : ℕ → E × ℝ} (hu : ∀ᶠ n in atTop, u n ∈ K) (hr : r ∈ K) (ht : Tendsto u atTop (𝓝 r))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    First (fun n => (u n).1) r.1 (fun n y => P (σ n) (y,(u n).2)) (fun y => F (y,r.2)) := by
  have hd := ho.uniqueDiffOn.prod hi
  have ev := hσ.eventually (hp.2 K hk hs).1
  have d := slice_deriv ho (hs hr) (hp.1.differentiableOn (by simp) _ (hs hr))
  have t : Tendsto u atTop (𝓝[K] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,hu⟩
  have V : TendstoUniformlyOn (fun n => P (σ n)) F atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    exact fun ε hε => hσ.eventually
      (Metric.tendstoUniformlyOn_iff.mp (smoothLimit_values hp hk hs) ε hε)
  refine ⟨?_,d.differentiableAt,V.tendsto_comp (hp.1.continuousOn.mono hs _ hr) t,fun v => ?_⟩
  · filter_upwards [ev,hu] with n hn hu'
    exact (slice_deriv ho (hs hu') ((hn _ hu').differentiableWithinAt
      (by simp))).differentiableAt
  have U : TendstoUniformlyOn (fun n => fderivWithin ℝ (P (σ n)) (O ×ˢ I))
      (fderivWithin ℝ F (O ×ˢ I)) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hσ.eventually (Metric.tendstoUniformlyOn_iff.mp
      ((hp.2 K hk hs).2 1) ε hε)] with n hn y hy
    simpa only [dist_iteratedFDerivWithin_one _ _ (hd _ (hs hy)) (hd _ (hs hy))] using hn y hy
  have h := U.tendsto_comp ((hp.1.continuousOn_fderivWithin hd (by simp)).mono hs _ hr) t
  rw [d.fderiv]
  apply (eval_limit h (tendsto_const_nhds (x := (v,(0:ℝ))))).congr'
  filter_upwards [ev,hu] with n hn hu'
  exact (DFunLike.congr_fun (slice_deriv ho (hs hu')
    ((hn _ hu').differentiableWithinAt (by simp))).fderiv v).symm
end Jets

def drift (M : Manifold) (P : X M → Sq M) (x : X M) : X M :=
  fun j => (∑ k, fderiv ℝ (fun y => (P y)⁻¹ k j) x (Pi.single k 1)) +
    ∑ k, fderiv ℝ (fun y => Real.log (Real.sqrt (P y).det)) x (Pi.single k 1) * (P x)⁻¹ k j

def action (M : Manifold) (P : X M → Sq M) (f : X M → ℝ) (x : X M) :=
  operator (P x)⁻¹ ((forget M).symm (drift M P x)) (f ∘ forget M) ((forget M).symm x)

lemma action_expand (P : X M → Sq M) {f : X M → ℝ} {x : X M}
    (hf : ContDiffAt ℝ ∞ f x) :
    action M P f x =
      (∑ j, drift M P x j * fderiv ℝ f x (Pi.single j 1)) +
        ∑ i, ∑ j, (P x)⁻¹ i j * Flat.d2 (M := M) f x i j := by
  unfold action operator contract
  rw [linear_part]
  simp only [second _ _ hf]

lemma action_tendsto {O : Set (X M)} {I : Set ℝ} (ho : IsOpen O)
    (hi : UniqueDiffOn ℝ I) {f : X M × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (O ×ˢ I))
    {z : ℕ → X M × ℝ} {x : X M × ℝ} (hz : ∀ᶠ n in atTop, z n ∈ O ×ˢ I) (hx : x ∈ O ×ˢ I)
    (ht : Tendsto z atTop (𝓝 x)) {P : ℕ → X M → Sq M} {Q : X M → Sq M}
    (h : ∀ i j, First (fun n => (z n).1) x.1 (fun n y => P n y i j) (fun y => Q y i j))
    (hd : 0 < (Q x.1).det) :
    Tendsto (fun n => action M (P n) (fun y => f (y,(z n).2)) (z n).1)
      atTop (𝓝 (action M Q (fun y => f (y,x.2)) x.1)) := by
  have sl (r : X M × ℝ) (hr : r ∈ O ×ˢ I) :
      ContDiffAt ℝ ∞ (fun y => f (y,r.2)) r.1 :=
    (hf.comp (contDiffOn_id.prodMk contDiffOn_const)
      (show MapsTo (fun y => (y,r.2)) O (O ×ˢ I) from fun _ hy => ⟨hy,hr.2⟩)).contDiffAt
        (ho.mem_nhds hr.1)
  have t := tendsto_nhdsWithin_iff.mpr ⟨ht,hz⟩
  have s (j : Fin M.dim) := slice_rate_smooth ho hi hf (Pi.single j 1)
  have hs (i j : Fin M.dim) :=
    (slice_rate_smooth ho hi (s j) (Pi.single i 1)).continuousOn x hx |>.tendsto.comp t
  have hlog := (First.det h).comp
    (((contDiffAt_id (𝕜 := ℝ) (n := 1)).sqrt hd.ne').log (Real.sqrt_pos.mpr hd).ne')
  have hb (j : Fin M.dim) :
      Tendsto (fun n => drift M (P n) (z n).1 j) atTop (𝓝 (drift M Q x.1 j)) :=
    (tendsto_finsetSum _ (fun k _ => (First.inv h hd k j).rate (Pi.single k 1))).add
      (tendsto_finsetSum _ (fun k _ => (hlog.rate (Pi.single k 1)).mul (First.inv h hd k j).value))
  rw [action_expand _ (sl x hx)]
  apply ((tendsto_finsetSum Finset.univ (fun j _ =>
    (hb j).mul (((s j).continuousOn x hx).tendsto.comp t))).add
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
      (First.inv h hd i j).value.mul (hs i j))).congr'
  filter_upwards [hz] with n hn
  exact (action_expand (P n) (sl (z n) hn)).symm

/-- Germ-locality is needed since neither a Dirichlet solution nor its pullback
is required to be a smooth function on the whole ambient space. -/
lemma lap_germ (m : RiemannianMetric M) {x : M} {f k : M → ℝ}
    (he : f =ᶠ[𝓝 x] k) : laplacian m f x = laplacian m k x := by
  have hg : Geometry.gradient m f =ᶠ[𝓝 x] Geometry.gradient m k := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    unfold Geometry.gradient Geometry.d
    rw [EventuallyEq.mfderiv_eq hy]
    rfl
  have h (v : Tangent M x) : leviCivita m (Geometry.gradient m f) x v =
      leviCivita m (Geometry.gradient m k) x v := by
    have h' := TensorCalculus.nabla_congr m (Geometry.extend x v) hg
    unfold nabla at h'
    rwa [Transport.Native.extend_self] at h'
  simp only [laplacian, divergence, traceMetric, h]

def LocalScalar (f : M → ℝ) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ f y

lemma local_of_on {x : M} {f : M → ℝ} (ho : IsOpen D) (hx : x ∈ D)
    (hf : ScalarOn M D f) : LocalScalar f x :=
  (eventually_mem_nhds_iff.mpr (ho.mem_nhds hx)).mono fun _ h =>
    hf.contMDiffAt h

lemma LocalScalar.extension {x : M} {f : M → ℝ} (hf : LocalScalar f x) :
    ∃ k, ScalarOn M univ k ∧ f =ᶠ[𝓝 x] k := by
  obtain ⟨β,_,hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp hf
  refine ⟨fun y => β y * f y, ?_, ?_⟩
  · intro y _
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hy : y ∈ tsupport β
    · exact β.contMDiff.contMDiffAt.mul (hβ hy)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hy)] with z hz
    simp [show β z = 0 from hz]
  · filter_upwards [β.eventuallyEq_one] with y hy
    simp [show β y = 1 from hy]

def pullLap (U : Set M) (F : M → N) (m : RiemannianMetric N) (f : M → ℝ) (x : M) :=
  let _ : Nonempty M := ⟨x⟩
  laplacian m (f ∘ Function.invFunOn F U) (F x)

lemma ChartMap.pull_comp (c : ChartMap U F) (m : RiemannianMetric N)
    {x : M} (hx : x ∈ U) (k : N → ℝ) :
    pullLap U F m (k ∘ F) x = laplacian m k (F x) := by
  let _ : Nonempty M := ⟨x⟩
  apply lap_germ
  rw [← c.map_nhds hx,EventuallyEq,eventually_map]
  filter_upwards [c.opened.mem_nhds hx] with y hy
  simp only [Function.comp_apply,c.inj.leftInvOn_invFunOn hy]

lemma ChartMap.lift (c : ChartMap U F) {x : M} (hx : x ∈ U) {f : M → ℝ}
    (hf : LocalScalar f x) (m : RiemannianMetric N) :
    ∃ k, ScalarOn N univ k ∧ f =ᶠ[𝓝 x] k ∘ F ∧
      pullLap U F m f x = laplacian m k (F x) := by
  let _ : Nonempty M := ⟨x⟩
  let u := f ∘ Function.invFunOn F U
  have eq : f =ᶠ[𝓝 x] u ∘ F := by
    filter_upwards [c.opened.mem_nhds hx] with y hy
    simp only [u,Function.comp_apply,c.inj.leftInvOn_invFunOn hy]
  have h : LocalScalar u (F x) := by
    unfold LocalScalar
    rw [← c.map_nhds hx,eventually_map]
    filter_upwards [c.opened.mem_nhds hx,hf,eventually_eventually_nhds.mpr eq] with y hy h1 h2
    exact c.descend hy (h1.congr_of_eventuallyEq (show f =ᶠ[𝓝 y] u ∘ F from h2).symm)
  obtain ⟨k,hk,he⟩ := h.extension
  exact ⟨k,hk,eq.trans (he.comp_tendsto (c.smooth.continuousOn.continuousAt
    (c.opened.mem_nhds hx))),lap_germ m he⟩

def pullMat (F : M → N) (m : RiemannianMetric N) (o : M) (z : X M) : Sq M :=
  Matrix.of fun i j => pulledCoefficient F m o i j z

lemma gram_injection {y : N} (m : RiemannianMetric N) {r : ℕ} (hr : r = N.dim)
    (L : Box r →ₗ[ℝ] Tangent N y) (hi : Function.Injective L) :
    (Matrix.of fun i j => m.g y (L (Pi.single i 1)) (L (Pi.single j 1))).PosDef := by
  subst r
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L) (by rw [Module.finrank_eq_card_basis (basis y)]; simp [Box])).mp hi
  let e := LinearEquiv.ofBijective L ⟨hi,hs⟩
  simpa only [Module.Basis.map_apply,Pi.basisFun_apply,gram] using!
    Transport.Native.gramPositive m y ((Pi.basisFun ℝ (Fin N.dim)).map e)

lemma ChartMap.positive (c : ChartMap U F) (m : RiemannianMetric N)
    {o : M} {z : X M} (hz : z ∈ (chart o).target) (hu : (chart o).symm z ∈ U) :
    (pullMat F m o z).PosDef := by
  let y := (chart o).symm z
  let L := mfderiv M.model N.model F y
  obtain ⟨B,hB⟩ := isInvertible_mfderiv_extChartAt ((chart o).map_target hz)
  let b : Frame M y := (Pi.basisFun ℝ (Fin M.dim)).map B.symm.toLinearEquiv
  have he (i) : chartFrame o y i = b i := by
    unfold chartFrame Geometry.extend
    rw [TensorCalculus.coord_basis]
    apply (isInvertible_mfderiv_extChartAt ((chart o).map_target hz)).inverse_apply_eq.mpr
    rw [← hB]
    exact (B.apply_symm_apply _).symm
  change (Matrix.of fun i j => m.g (F y) (L (chartFrame o y i)) (L (chartFrame o y j))).PosDef
  simp only [he]
  have hbi (i : Fin M.dim) : b i = B.symm (Pi.single i 1) := by
    unfold b
    erw [Module.Basis.map_apply,Pi.basisFun_apply]
    rfl
  simp only [hbi]
  exact gram_injection (y := F y) m c.dim
    (L.toLinearMap.comp B.symm.toLinearEquiv.toLinearMap)
    ((c.immersion y hu).comp B.symm.injective)

lemma ChartMap.in_chart (c : ChartMap U F) (m : RiemannianMetric N)
    {o : M} {z : X M} (hz : z ∈ interior (chart o).target) (hu : (chart o).symm z ∈ U)
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => (pullMat F m o y)⁻¹ i j) z)
    {k : N → ℝ} (hk : ScalarOn N univ k) :
    action M (pullMat F m o) (k ∘ F ∘ (chart o).symm) z =
      laplacian m k (F ((chart o).symm z)) := by
  let P : X M × ℝ → Sq M := fun r => pullMat F m o r.1
  let H := F ∘ (chart o).symm
  let v : X M × ℝ → ℝ := fun r => k (H r.1)
  have sm (y : X M) (hy : y ∈ interior (chart o).target) (h : (chart o).symm y ∈ U) :
      ContMDiffAt 𝓘(ℝ, X M) N.model ∞ H y :=
    (c.smooth.contMDiffAt (c.opened.mem_nhds h)).comp _
      ((contMDiffOn_extChartAt_symm o).contMDiffAt (mem_interior_iff_mem_nhds.mp hy))
  have hv : ContDiffAt ℝ ∞ (k ∘ H) z := contMDiffAt_iff_contDiffAt.mp
    ((hk.contMDiffAt univ_mem).comp _ (sm z hz hu))
  have he := scaled_lap (F := H) c.dim m hk 1 one_pos (pullMat F m o)
    (flux M P v 0) (x := z) (flux_diff (z := (z,0)) (v := v) (P := P) hv ha) (by
      filter_upwards [isOpen_interior.mem_nhds hz,
        ((continuousOn_extChartAt_symm o).continuousAt (mem_interior_iff_mem_nhds.mp hz)).preimage_mem_nhds
          (c.opened.mem_nhds hu)] with y hy hu'
      refine ⟨sm y hy hu',(c.positive m (interior_subset hy) hu').det_pos,?_,fun _ => rfl⟩
      rw [one_smul]
      have eq (i : Fin M.dim) :
          mfderiv 𝓘(ℝ, X M) N.model H y (Pi.single i 1) =
            mfderiv M.model N.model F ((chart o).symm y) (chartFrame o ((chart o).symm y) i) := by
        unfold H
        rw [mfderiv_comp y
          ((c.smooth.contMDiffAt (c.opened.mem_nhds hu')).mdifferentiableAt (by simp)) (chart_deriv hy)]
        exact congrArg (mfderiv M.model N.model F ((chart o).symm y)) (inverse_frame hy i)
      simp only [eq,pullMat,pulledCoefficient]; rfl)
  rw [one_mul] at he
  change _ = traceFlux M P v (z,0) + fderiv ℝ (fun y => logDensity M P (y,0)) z
    (flux M P v 0 z) at he
  change action M (pullMat F m o) (k ∘ H) z = laplacian m k (H z)
  rw [action_expand _ hv,he,logFlux P v (z,0),trace_expand (P := P) (v := v) (z := (z,0)) hv ha]
  simp only [drift,add_mul,Finset.sum_add_distrib,spatialRate,volumeDrift,P,v]
  rw [add_comm,← add_assoc]
  rfl

lemma action_germ (P : X M → Sq M) {x : X M} {f h : X M → ℝ}
    (e : f =ᶠ[𝓝 x] h) : action M P f x = action M P h x := by
  have ht : Tendsto (forget M) (𝓝 ((forget M).symm x)) (𝓝 x) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (forget M).continuous.tendsto ((forget M).symm x)
  have eq := e.comp_tendsto ht
  unfold action operator
  rw [eq.fderiv_eq,eq.fderiv.fderiv_eq]

def Represents (L : (M → ℝ) → ℝ) (x : M) : Prop :=
  ∃ (e : OpenPartialHomeomorph M (Coord M.dim)) (B : Principal M.dim) (v : Coord M.dim),
    x ∈ e.source ∧ B.PosSemidef ∧ ∀ f, LocalScalar f x →
      ContDiffAt ℝ ∞ (f ∘ e.symm) (e x) ∧ operator B v (f ∘ e.symm) (e x) = L f

lemma ChartMap.action_at (c : ChartMap U F) (m : RiemannianMetric N)
    {o x : M} (hx : x ∈ (chart o).source) (ho : chart o x ∈ interior (chart o).target)
    (hu : x ∈ U)
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => (pullMat F m o y)⁻¹ i j) (chart o x)) :
    Represents (fun f => pullLap U F m f x) x ∧
    ∀ f, LocalScalar f x → action M (pullMat F m o) (f ∘ (chart o).symm) (chart o x) =
      pullLap U F m f x := by
  have h0 := (chart o).left_inv hx
  have hu' : (chart o).symm (chart o x) ∈ U := h0.symm ▸ hu
  have eq (f) (hf : LocalScalar f x) : action M (pullMat F m o)
      (f ∘ (chart o).symm) (chart o x) = pullLap U F m f x := by
    obtain ⟨k,hk,he,hL⟩ := c.lift hu hf m
    have ht := ((continuousOn_extChartAt_symm o).continuousAt
      (mem_interior_iff_mem_nhds.mp ho)).tendsto
    rw [h0] at ht
    rw [action_germ _ (he.comp_tendsto ht),hL]
    simpa only [h0] using! c.in_chart m ho hu' ha hk
  let e := localChart o _ isOpen_interior (interior_subset (s := (chart o).target))
  refine ⟨⟨e,_,(forget M).symm (drift M (pullMat F m o) (chart o x)),⟨hx,ho⟩,
    (c.positive m (interior_subset ho) hu').inv.posSemidef,?_⟩,eq⟩
  intro f hf
  have hs : ContDiffAt ℝ ∞ (f ∘ (chart o).symm) (chart o x) := by
    have hc : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ f ((chart o).symm (chart o x)) := by
      rw [h0]
      exact Eventually.self_of_nhds hf
    exact (hc.comp _ ((contMDiffOn_extChartAt_symm o).contMDiffAt
      (mem_interior_iff_mem_nhds.mp ho))).contDiffAt
  rw [← (forget M).apply_symm_apply (chart o x)] at hs
  exact ⟨hs.comp _ (forget M).contDiff.contDiffAt,eq f hf⟩

lemma chart_id (h : M.model.boundary M = ∅) : ChartMap (univ : Set M) (id : M → M) := by
  refine ⟨h,isOpen_univ,rfl,contMDiffOn_id,?_,isOpen_univ.isOpenEmbedding_subtypeVal⟩
  intro x _
  rw [mfderiv_id]
  exact Function.injective_id

lemma pull_id (m : RiemannianMetric M) (o : M) :
    pullMat (id : M → M) m o = fun z => Matrix.of fun i j => coefficient m o i j z := by
  funext z
  unfold pullMat pulledCoefficient coefficient
  simp only [mfderiv_id]
  rfl

variable {a b s : ℝ} {g : ℝ → RiemannianMetric M} {G : ∀ n, ℝ → RiemannianMetric (A n)}

lemma open_target (h : M.model.boundary M = ∅) (o : M) : IsOpen (chart o).target := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hi := (M.model.isInteriorPoint_iff_not_isBoundaryPoint ((chart o).symm z)).mpr
    (show (chart o).symm z ∉ M.model.boundary M by simp [h])
  have he : chart o ((chart o).symm z) ∈ interior (chart o).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞) (by simp)
      (chart_mem_atlas _ o) (by simpa only [chart,extChartAt_source] using ((chart o).map_target hz))).mp hi
  rwa [(chart o).right_inv hz,mem_interior_iff_mem_nhds] at he

lemma slice_scalar {I : Set ℝ} {u : ℝ → M → ℝ} (hu : SmoothOnCylinder I D u)
    {t : ℝ} (ht : t ∈ I) : ScalarOn M D (u t) :=
  hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => ⟨ht,hx⟩)

def Varies (U : ℕ → Set M) (F : ∀ n, M → A n) (G : ∀ n, ℝ → RiemannianMetric (A n))
    (g : ℝ → RiemannianMetric M) (a b : ℝ) (D : Set M) :=
  (∀ᶠ n in atTop, ChartMap (U n) (F n) ∧ closure D ⊆ U n) ∧
  ∀ o : M, ∀ i j, smoothLimitOn ((chart o).target ×ˢ Icc a b)
    (fun n z => pullMat (F n) (G n z.2) o z.1 i j)
    (fun z => coefficient (g z.2) o i j z.1)

def L (U : ℕ → Set M) (F : ∀ n, M → A n) (G : ∀ n, ℝ → RiemannianMetric (A n))
    (n : ℕ) (t : ℝ) := pullLap (U n) (F n) (G n t)

lemma fixed_varies (d : Domain D q) (hg : IsFlow g (Icc a b)) :
    Varies (A := fun _ => M) (fun _ => univ) (fun _ => id) (fun _ => g) g a b D := by
  refine ⟨Eventually.of_forall fun _ => ⟨chart_id d.ambient,subset_univ _⟩,?_⟩
  intro o i j
  simp only [pull_id,Matrix.of_apply]
  have h := entries hg o i j
  refine ⟨h,fun K hk hs => ⟨Eventually.of_forall fun n x hx => h _ (hs hx),fun l => ?_⟩⟩
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun ε hε => Eventually.of_forall fun n x hx => by simpa using hε

section Varying
variable {U : ℕ → Set M} {F : ∀ n, M → A n}

/-- Evaluate the pullback Laplacian along any convergent sequence inside a
smooth test cylinder. Only the spatial derivatives are used, so the time
interval may include its right endpoint. The chart is fixed at the limit. -/
lemma moving_lap (d : Domain D q) (hab : a < b) (ha : Varies U F G g a b D)
    {I : Set ℝ} (hi : UniqueDiffOn ℝ I) (hs : I ⊆ Icc a b)
    {B : Set M} (hb : IsOpen B) {h : ℝ → M → ℝ} (hh : SmoothOnCylinder I B h)
    {z : ℕ → ℝ × M} {x : ℝ × M} (hx : x ∈ I ×ˢ B)
    (hz : ∀ᶠ n in atTop, z n ∈ I ×ˢ (B ∩ closure D)) (ht : Tendsto z atTop (𝓝 x))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    (∀ᶠ n in atTop, Represents (fun f => L U F G (σ n) (z n).1 f (z n).2) (z n).2) ∧
    Tendsto (fun n => L U F G (σ n) (z n).1 (h (z n).1) (z n).2)
      atTop (𝓝 (laplacian (g x.1) (h x.1) x.2)) := by
  let o := x.2
  let e := chart o
  let u := fun n => (e (z n).2,(z n).1)
  let r := (e o,x.1)
  have h0 : o ∈ e.source := mem_extChartAt_source o
  have h1 : e o ∈ e.target := e.map_source h0
  have he : IsOpen e.target := open_target d.ambient o
  have te : Tendsto u atTop (𝓝 r) :=
    (((continuousAt_extChartAt (I := M.model) o).tendsto.comp ht.snd_nhds).prodMk_nhds ht.fst_nhds)
  obtain ⟨K,hK,hKi,hsub⟩ := exists_compact_subset he h1
  have ev : ∀ᶠ n in atTop, u n ∈ K ×ˢ Icc a b :=
    ((te.fst_nhds.eventually (mem_interior_iff_mem_nhds.mp hKi)).and hz).mono fun n hn => ⟨hn.1,hs hn.2.1⟩
  let P := fun n => pullMat (F (σ n)) (G (σ n) (z n).1) o
  let Q := pullMat (id : M → M) (g x.1) o
  have hj (i j) : First (fun n => (u n).1) r.1
      (fun n y => P n y i j) (fun y => Q y i j) := by
    unfold Q
    rw [pull_id]
    exact slice_jet he (uniqueDiffOn_Icc hab) (ha.2 o i j) (hK.prod isCompact_Icc)
      (Set.prod_mono hsub (Subset.refl _)) ev ⟨interior_subset hKi,hs hx.1⟩ te hσ
  have hdet : 0 < (Q r.1).det := by
    unfold Q
    rw [pull_id]
    exact (chartPositive _ h1).det_pos
  have einv := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (First.inv hj hdet i j).smooth
  have em := hσ.eventually ha.1
  have es : ∀ᶠ n in atTop, (z n).2 ∈ e.source :=
    ht.snd_nhds.eventually ((isOpen_extChartAt_source (I := M.model) o).mem_nhds h0)
  have ec : ∀ᶠ n in atTop,
      Represents (fun f => L U F G (σ n) (z n).1 f (z n).2) (z n).2 ∧
      action M (P n) (h (z n).1 ∘ e.symm) (u n).1 =
        L U F G (σ n) (z n).1 (h (z n).1) (z n).2 := by
    filter_upwards [em,es,einv,hz] with n hn en hnn zn
    have aa := hn.1.action_at (G (σ n) (z n).1) en
      (mem_interior_iff_mem_nhds.mpr (he.mem_nhds (e.map_source en))) (hn.2 zn.2.2) hnn
    exact ⟨aa.1,aa.2 _ (local_of_on hb zn.2.1 (slice_scalar hh zn.1))⟩
  refine ⟨ec.mono fun _ h => h.1,?_⟩
  let O := e.target ∩ e.symm ⁻¹' B
  have ho : IsOpen O := (continuousOn_extChartAt_symm o).isOpen_inter_preimage he hb
  have hr : r ∈ O ×ˢ I := ⟨⟨h1,show e.symm (e o) ∈ B by rw [e.left_inv h0]; exact hx.2⟩,hx.1⟩
  have eu : ∀ᶠ n in atTop, u n ∈ O ×ˢ I :=
    ((te.fst_nhds.eventually (ho.mem_nhds hr.1)).and hz).mono fun n hn => ⟨hn.1,hn.2.1⟩
  let f := fun y : X M × ℝ => h y.2 (e.symm y.1)
  have hf : ContDiffOn ℝ ∞ f (O ×ˢ I) := by
    have hm : ContMDiffOn 𝓘(ℝ, X M × ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞
        (fun y => (y.2,e.symm y.1)) (O ×ˢ I) :=
      contDiffOn_snd.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm (I := M.model) o).comp
        contDiffOn_fst.contMDiffOn (show MapsTo Prod.fst (O ×ˢ I) e.target from fun _ hy => hy.1.1))
    exact (hh.comp hm (fun _ hy => ⟨hy.2,hy.1.2⟩)).contDiffOn
  have co := chart_id d.ambient
  have ar := (co.action_at (g x.1) h0
    (mem_interior_iff_mem_nhds.mpr (he.mem_nhds h1)) (mem_univ o)
    (fun i j => (First.inv hj hdet i j).limit)).2 _ (local_of_on hb hx.2 (slice_scalar hh hx.1))
  have eq : action M Q (h x.1 ∘ e.symm) r.1 = laplacian (g x.1) (h x.1) x.2 :=
    ar.trans (co.pull_comp _ (mem_univ o) (h x.1))
  rw [← eq]
  exact (action_tendsto ho hi hf eu hr te hj hdet).congr' (ec.mono fun _ h => h.2)

lemma on_compact {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    {K : Set Y} (hk : IsCompact K) {P : ℕ → Y → Prop}
    (h : ∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop → ∀ (z : ℕ → Y), (∀ n, z n ∈ K) →
      ∀ x ∈ K, Tendsto z atTop (𝓝 x) → ∀ᶠ n in atTop, P (σ n) (z n)) :
    ∀ᶠ n in atTop, ∀ y ∈ K, P n y := by
  by_contra! bad
  choose i hi y hy hn using frequently_atTop.mp bad
  obtain ⟨x,hx,σ,hσ,ht⟩ := hk.tendsto_subseq hy
  have ev := h (i ∘ σ) (tendsto_atTop_mono (fun j => hi (σ j)) hσ.tendsto_atTop)
    (y ∘ σ) (fun _ => hy _) x hx ht
  exact ev.exists.elim fun n h => hn (σ n) h

lemma static_smooth {f : M → ℝ} {B : Set M} (hf : ScalarOn M B f) (I : Set ℝ) :
    SmoothOnCylinder I B (fun _ => f) :=
  hf.comp contMDiffOn_snd fun _ h => h.2

lemma represent_all (d : Domain D q) (hab : a < b) (ha : Varies U F G g a b D) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ closure D,
      Represents (fun f => L U F G n t f x) x := by
  suffices H : ∀ᶠ n in atTop, ∀ y ∈ Icc a b ×ˢ closure D,
      Represents (fun f => L U F G n y.1 f y.2) y.2 from
    H.mono fun n hn t ht x hx => hn (t,x) ⟨ht,hx⟩
  apply on_compact (isCompact_Icc.prod d.compact)
  intro σ hσ z hz x hx ht
  exact (moving_lap d hab ha (uniqueDiffOn_Icc hab) (Subset.refl _) isOpen_univ
    (static_smooth (f := fun _ => (0 : ℝ)) contMDiffOn_const _) ⟨hx.1,mem_univ _⟩
    (Eventually.of_forall fun n => ⟨(hz n).1,mem_univ _,(hz n).2⟩) ht hσ).1

end Varying

lemma op_diff {n : ℕ} (B : Principal n) (v : Coord n) {f k : Coord n → ℝ} {x : Coord n}
    (hf : ContDiffAt ℝ ∞ f x) (hk : ContDiffAt ℝ ∞ k x) (c : ℝ) :
    operator B v (fun y => f y - k y + c) x = operator B v f x - operator B v k x := by
  have he : fderiv ℝ (fun y => f y - k y + c) =ᶠ[𝓝 x] fderiv ℝ f - fderiv ℝ k := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
      (hk.of_le (m := 1) (by simp)).eventually (by simp)] with y hy hz
    rw [fderiv_add_const,fderiv_fun_sub (hy.differentiableAt one_ne_zero)
      (hz.differentiableAt one_ne_zero)]
    rfl
  unfold operator contract
  rw [he.eq_of_nhds,he.fderiv_eq, fderiv_sub
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    ((hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))]
  simp only [Pi.sub_apply,sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

abbrev Op (M : Manifold) := ℝ → (M → ℝ) → M → ℝ

def Elliptic (D : Set M) (s b : ℝ) (P : Op M) :=
  ∀ t ∈ Icc s b, ∀ x ∈ closure D, Represents (fun f => P t f x) x

lemma compare (d : Domain D q) (hsb : s ≤ b) {P : Op M} (hel : Elliptic D s b P)
    {h k : ℝ → M → ℝ}
    (ch : ContinuousOn (Function.uncurry h) (Icc s b ×ˢ closure D))
    (ck : ContinuousOn (Function.uncurry k) (Icc s b ×ˢ closure D))
    (sh : ∀ t ∈ Ioc s b, ScalarOn M D (h t)) (sk : ∀ t ∈ Ioc s b, ScalarOn M D (k t))
    {η C : ℝ} (hC : 0 ≤ C)
    (ini : ∀ x ∈ D, h s x ≤ k s x + η)
    (bd : ∀ t ∈ Icc s b, ∀ x ∈ frontier D, h t x ≤ k t x + η)
    (rate : ∀ t ∈ Ioc s b, ∀ x ∈ D, k t x + η < h t x →
      ∃ r, HasDerivWithinAt (fun y => k y x - h y x) r (Ioc s b) t ∧
        P t (k t) x - P t (h t) x ≤ r + C) :
    ∀ t ∈ Icc s b, ∀ x ∈ closure D, h t x ≤ k t x + η + C * (t-s) := by
  let w := fun t x => k t x - h t x + (η + C * (t-s))
  suffices hh : ∀ t ∈ Icc s b, ∀ x ∈ closure D, 0 ≤ w t x from
    fun t ht x hx => by have H := hh t ht x hx; unfold w at H; linarith
  apply matrixComparison _ _ _ 0 (fun _ _ => 0) w d.compact
    ((ck.sub ch).add (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_fst.sub continuousOn_const))))
  · intro x hx
    have h0 : h s x ≤ k s x + η := by
      by_cases h : x ∈ D
      · exact ini x h
      exact bd s (left_mem_Icc.mpr hsb) x ⟨hx,fun h' => h (interior_subset h')⟩
    unfold w
    linarith
  intro t ht x hx hn
  have bad : k t x + η < h t x := by
    unfold w at hn
    linarith [mul_nonneg hC (sub_nonneg.mpr ht.1.le)]
  have hxD : x ∈ D := by
    by_contra h
    exact bad.not_ge (bd t (Ioc_subset_Icc_self ht) x ⟨hx,fun h' => h (interior_subset h')⟩)
  obtain ⟨e,B,v,he,hB,H⟩ := hel t (Ioc_subset_Icc_self ht) x hx
  obtain ⟨dh,eh⟩ := H _ (local_of_on d.opened hxD (sh t ht))
  obtain ⟨dk,ek⟩ := H _ (local_of_on d.opened hxD (sk t ht))
  obtain ⟨r,hr,le⟩ := rate t ht x hxD bad
  have hl : HasDerivAt (fun y => η + C * (y-s)) C t := by
    simpa using ((((hasDerivAt_id' t).sub_const s).const_mul C).const_add η)
  refine ⟨mem_of_superset (d.opened.mem_nhds hxD) subset_closure,le_rfl,M.dim,e,B,v,he,hB,
    ((dk.sub dh).add contDiffAt_const).of_le (by simp),_,
    (hr.add hl.hasDerivWithinAt).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLT_of_mem ht),?_⟩
  rw [zero_mul,add_zero]
  exact (op_diff B v dk dh (η + C * (t-s))).le.trans (by rwa [ek,eh])

lemma op_scale {n : ℕ} (B : Principal n) (v : Coord n) {f : Coord n → ℝ} {x : Coord n}
    (hf : ContDiffAt ℝ ∞ f x) (c : ℝ) :
    operator B v (fun y => c * f y) x = c * operator B v f x := by
  have he : fderiv ℝ (fun y => c * f y) =ᶠ[𝓝 x] c • fderiv ℝ f := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact fderiv_const_smul (hy.differentiableAt one_ne_zero) c
  unfold operator contract
  rw [he.eq_of_nhds,he.fderiv_eq,fderiv_const_smul
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))]
  simp only [Pi.smul_apply,smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Represents.scale {x : M} {P : (M → ℝ) → ℝ} (hp : Represents P x)
    {f : M → ℝ} (hf : ScalarOn M univ f) (c : ℝ) :
    P (fun y => c * f y) = c * P f := by
  obtain ⟨e,B,v,_,_,H⟩ := hp
  obtain ⟨h,h'⟩ := H f (local_of_on isOpen_univ (mem_univ _) hf)
  have hh := H (fun y => c * f y) (local_of_on isOpen_univ (mem_univ _)
    (contMDiffOn_const.mul hf))
  rw [← hh.2,← h']
  exact op_scale B v h c

lemma Represents.const {x : M} {P : (M → ℝ) → ℝ} (hp : Represents P x) (c : ℝ) :
    P (fun _ => c) = 0 := by
  obtain ⟨e,B,v,_,_,H⟩ := hp
  rw [← (H _ (local_of_on isOpen_univ (mem_univ _) (f := fun _ => c) contMDiffOn_const)).2]
  simp [operator,contract,Function.comp_def]

lemma Represents.sub {x : M} {P : (M → ℝ) → ℝ} (hp : Represents P x)
    {f h : M → ℝ} (hf : ScalarOn M univ f) (hh : ScalarOn M univ h) :
    P (fun y => f y - h y) = P f - P h := by
  obtain ⟨e,B,v,_,_,H⟩ := hp
  obtain ⟨df,ef⟩ := H f (local_of_on isOpen_univ (mem_univ _) hf)
  obtain ⟨dh,eh⟩ := H h (local_of_on isOpen_univ (mem_univ _) hh)
  rw [← (H (fun y => f y - h y) (local_of_on isOpen_univ (mem_univ _) (hf.sub hh))).2,← ef,← eh]
  simpa only [add_zero] using! op_diff B v df dh 0

lemma op_square {n : ℕ} {B : Principal n} (hb : B.PosDef) (v : Coord n)
    {f : Coord n → ℝ} {x : Coord n} (hf : ContDiffAt ℝ ∞ f x) (hz : f x = 0)
    (hd : fderiv ℝ f x ≠ 0) :
    0 < operator B v (fun y => f y * f y) x := by
  let w : Fin n → ℝ := fun i => fderiv ℝ f x (EuclideanSpace.single i 1)
  have hw : w ≠ 0 := by
    intro h
    apply hd
    ext y
    have h' := congrArg (fderiv ℝ f x) ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y)
    have he (i) : fderiv ℝ f x (EuclideanSpace.single i 1) = 0 := congrFun h i
    simpa only [map_sum,map_smul,EuclideanSpace.basisFun_apply,he,smul_zero,Finset.sum_const_zero,
      zero_apply] using h'.symm
  have e : fderiv ℝ (fun y => f y * f y) =ᶠ[𝓝 x]
      (fun y => f y • fderiv ℝ f y) + (fun y => f y • fderiv ℝ f y) := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact fderiv_fun_mul (hy.differentiableAt one_ne_zero) (hy.differentiableAt one_ne_zero)
  have d1 := hf.differentiableAt (by simp)
  have d2 := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have dm : DifferentiableAt ℝ (fun y => f y • fderiv ℝ f y) x := d1.smul d2
  unfold operator contract
  rw [e.eq_of_nhds,e.fderiv_eq,fderiv_add dm dm]
  simp only [fderiv_fun_smul d1 d2,Pi.add_apply,add_apply,
    ContinuousLinearMap.smulRight_apply,smul_apply,hz,zero_smul,
    zero_apply,zero_add,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  have pos := hb.dotProduct_mulVec_pos hw
  simp only [w,star_trivial,dotProduct,Matrix.mulVec,Finset.mul_sum] at pos
  exact add_pos (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pos)
    (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pos)

lemma lap_square (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    {o : M} {f : M → ℝ} (hf : ScalarOn M univ f) (hz : f o = 0)
    (hd : mfderiv M.model 𝓘(ℝ, ℝ) f o ≠ 0) (t : ℝ) (ht : t ∈ Icc a b) :
    0 < laplacian (g t) (fun y => f y * f y) o := by
  have hi := (M.model.isInteriorPoint_iff_not_isBoundaryPoint o).mpr
    (show o ∉ M.model.boundary M by simp [d.ambient])
  have hr : range M.model ∈ 𝓝 (chart o o) := mem_interior_iff_mem_nhds.mp hi
  have ho : o ∈ (chart o).source := mem_extChartAt_source o
  have h0 := (chart o).left_inv ho
  obtain ⟨r,hp,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((open_target d.ambient o).mem_nhds ((chart o).map_source ho))
  have H := Metric.ball_subset_closedBall.trans hs
  have hy := Metric.mem_ball_self (x := chart o o) hp
  have hb := bounds hg hab hp hs
  have he := lap Metric.isOpen_ball H hy hb ht (f := fun y => f y * f y) (hf.mul hf)
  rw [h0] at he
  rw [← he]
  let k := f ∘ (chart o).symm
  have hk : ContDiffAt ℝ ∞ k (chart o o) := space_smooth Metric.isOpen_ball H hy hf
  have hc : ContDiffAt ℝ ∞ (k ∘ forget M) ((forget M).symm (chart o o)) := by
    rw [← (forget M).apply_symm_apply (chart o o)] at hk
    exact hk.comp _ (forget M).contDiff.contDiffAt
  refine op_square (chartPositive (g t) (H hy)).inv _ hc ?_ ?_
  · simp only [ContinuousLinearEquiv.apply_symm_apply,h0,hz]
  intro h
  change fderiv ℝ (k ∘ forget M) ((forget M).symm (chart o o)) = 0 at h
  rw [(forget M).comp_right_fderiv,ContinuousLinearEquiv.apply_symm_apply] at h
  have heq : fderiv ℝ k (chart o o) = 0 := by
    ext v
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,zero_apply] using
      DFunLike.congr_fun h ((forget M).symm v)
  apply hd
  rw [mfderiv,ite_eq_left ((hf.contMDiffAt univ_mem).mdifferentiableAt (by simp)),
    fderivWithin_of_mem_nhds hr]
  have he' : fderiv ℝ (writtenInExtChartAt M.model 𝓘(ℝ, ℝ) o f) (chart o o) = 0 := heq
  rw [he']
  simp

section Varying
variable {U : ℕ → Set M} {F : ∀ n, M → A n}

lemma fixed_L (n : ℕ) (t : ℝ) (f : M → ℝ) (x : M) (d : Domain D q) :
    L (A := fun _ => M) (fun _ => univ) (fun _ => id) (fun _ => g) n t f x =
      laplacian (g t) f x :=
  (chart_id d.ambient).pull_comp (g t) (mem_univ x) f

lemma fixed_elliptic (d : Domain D q) (hab : a < b) (hg : IsFlow g (Icc a b)) :
    Elliptic D a b (fun t => laplacian (g t)) := by
  obtain ⟨n,h⟩ := (represent_all d hab (fixed_varies d hg)).exists
  intro t ht x hx
  simpa only [fixed_L (g := g) n t _ x d] using h t ht x hx

lemma static_limit (d : Domain D q) (hab : a < b) (ha : Varies U F G g a b D)
    {f : M → ℝ} (hf : ScalarOn M univ f) {z : ℕ → ℝ × M} {x : ℝ × M}
    (hx : x ∈ Icc a b ×ˢ closure D) (hz : ∀ n, z n ∈ Icc a b ×ˢ closure D)
    (ht : Tendsto z atTop (𝓝 x)) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    Tendsto (fun n => L U F G (σ n) (z n).1 f (z n).2)
      atTop (𝓝 (laplacian (g x.1) f x.2)) :=
  (moving_lap d hab ha (uniqueDiffOn_Icc hab) (Subset.refl _) isOpen_univ
    (static_smooth hf _) ⟨hx.1,mem_univ _⟩
    (Eventually.of_forall fun n => ⟨(hz n).1,mem_univ _,(hz n).2⟩) ht hσ).2

lemma uniform_static (d : Domain D q) (hab : a < b) (ha : Varies U F G g a b D)
    {f : M → ℝ} (hf : ScalarOn M univ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ closure D,
      |L U F G n t f x| ≤ C := by
  by_contra! H
  choose i hi t ht x hx h using fun n : ℕ =>
    frequently_atTop.mp (H n (Nat.cast_nonneg n)) n
  obtain ⟨y,hy,σ,hσ,hz⟩ := (isCompact_Icc.prod d.compact).tendsto_subseq
    (x := fun n => (t n,x n)) (fun n => ⟨ht n,hx n⟩)
  have lim := (static_limit d hab ha hf hy (fun n => ⟨ht (σ n),hx (σ n)⟩) hz
    (tendsto_atTop_mono (fun n => hi (σ n)) hσ.tendsto_atTop)).abs
  let R := |laplacian (g y.1) f y.2| + 1
  have e : ∀ᶠ n in atTop, R ≤ (σ n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop R)
  obtain ⟨n,hn,hn'⟩ := (e.and (lim.eventually
    (gt_mem_nhds (show |laplacian (g y.1) f y.2| < R by unfold R; linarith)))).exists
  exact (h (σ n)).not_ge ((le_of_lt hn').trans hn)

lemma lap_continuous (d : Domain D q) (hab : a < b) (hg : IsFlow g (Icc a b))
    {f : M → ℝ} (hf : ScalarOn M univ f) {x : M} (hx : x ∈ closure D) :
    ContinuousOn (fun t => laplacian (g t) f x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have h := (continuous_subtype_val.tendsto t).comp hu
  have lim := static_limit d hab (fixed_varies d hg) hf (x := (t.val,x)) (z := fun n => ((u n).val,x))
    ⟨t.property,hx⟩ (fun n => ⟨(u n).property,hx⟩) (h.prodMk_nhds tendsto_const_nhds) tendsto_id
  exact lim.congr' (Eventually.of_forall fun n => fixed_L (g := g) n (u n).val f x d)

/-- Add a smooth function vanishing only at x to a local defining function
minus a large multiple of its square. The square has strictly positive
Laplacian at x. Localize the correction after choosing the multiple. -/
lemma boundary_barrier (d : Domain D q) (hab : a < b) (hg : IsFlow g (Icc a b))
    {x : M} (hx : x ∈ frontier D) :
    ∃ B : M → ℝ, ScalarOn M univ B ∧ B x = 0 ∧ (∀ y ∈ closure D, 0 ≤ B y) ∧
      (∀ y ∈ closure D, B y = 0 → y = x) ∧
      ∀ t ∈ Icc a b, laplacian (g t) B x < 0 := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional M.model
  obtain ⟨O,ho,hxO,u,hu,h0,hdu,reg⟩ := d.regular x hx
  obtain ⟨f,hf,ef⟩ := (local_of_on ho hxO hu).extension
  have hz : f x = 0 := ef.eq_of_nhds.symm.trans h0
  have hd : mfderiv M.model 𝓘(ℝ,ℝ) f x ≠ 0 := by
    intro h
    apply hdu
    rw [ef.mfderiv_eq,h]
    simp
  obtain ⟨r,hr,hrb,hrz,_⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    (I := M.model) (n := ⊤) (isClosed_singleton (x := x)) (show IsClosed (∅ : Set M) from isClosed_empty) (by simp)
  have hr0 := (hrz x).mp rfl
  let w := fun y => r y + f y
  let v := fun y => f y * f y
  have hw : ScalarOn M univ w := hr.contMDiffOn.add hf
  have hv : ScalarOn M univ v := hf.mul hf
  have pos (t) (ht : t ∈ Icc a b) : 0 < laplacian (g t) v x :=
    lap_square d hg hab hf hz hd t ht
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((lap_continuous d hab hg hw hx.1).div (lap_continuous d hab hg hv hx.1)
      (fun t ht => (pos t ht).ne'))
  let R := C + 1
  have hn (t) (ht : t ∈ Icc a b) : laplacian (g t) w x < R * laplacian (g t) v x := by
    apply (div_lt_iff₀ (pos t ht)).mp
    have h := hC t ht
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans_lt (h.trans_lt (lt_add_one _))
  have small : ∀ᶠ y in 𝓝 x, R * f y < 1 :=
    (continuous_const.mul (continuousOn_univ.mp hf.continuousOn)).continuousAt.eventually
      (gt_mem_nhds (by simp [hz]))
  obtain ⟨β,_,hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (inter_mem (ho.mem_nhds hxO) (inter_mem ef small))
  let B := fun y => r y + β y * (f y - R * v y)
  have hB : ScalarOn M univ B := hr.contMDiffOn.add
    (β.contMDiff.contMDiffOn.mul (hf.sub (contMDiffOn_const.mul hv)))
  have hb (y) (hy : y ∈ D) : r y ≤ B y := by
    apply le_add_of_nonneg_right
    by_cases h : y ∈ tsupport β
    · obtain ⟨hO,he,hl⟩ := hβ h
      have hp : 0 < f y := ((reg y hO).mp hy).trans_eq he
      apply mul_nonneg β.nonneg
      unfold v
      nlinarith [mul_pos hp (sub_pos.mpr (show R * f y < 1 from hl))]
    · simp [image_eq_zero_of_notMem_tsupport h]
  have hb' (y) (hy : y ∈ closure D) : r y ≤ B y :=
    ContinuousWithinAt.closure_le hy hr.continuous.continuousWithinAt
      (continuousOn_univ.mp hB.continuousOn).continuousWithinAt hb
  have hr' (y) : 0 ≤ r y := (hrb (mem_range_self y)).1
  refine ⟨B,hB,by simp [B,v,hr0,hz],fun y hy => (hr' y).trans (hb' y hy),
    fun y hy he => (hrz y).mpr (le_antisymm ((hb' y hy).trans_eq he) (hr' y)),?_⟩
  intro t ht
  have eq : B =ᶠ[𝓝 x] fun y => w y - R * v y := by
    filter_upwards [β.eventuallyEq_one] with y hy
    simp [B,w,show β y = 1 from hy,add_sub_assoc]
  have op := fixed_elliptic d hab hg t ht x hx.1
  rw [lap_germ (g t) eq]
  have es : laplacian (g t) (fun y => w y - R * v y) x =
      laplacian (g t) w x - laplacian (g t) (fun y => R * v y) x :=
    op.sub hw (contMDiffOn_const.mul hv)
  rw [es,show laplacian (g t) (fun y => R * v y) x = R * laplacian (g t) v x from op.scale hv R]
  exact sub_neg.mpr (hn t ht)

/-- One fixed multiple works on the entire tail. A sequence violating the
claim for increasing multiples must approach the unique zero of the barrier. -/
lemma scale_barrier (d : Domain D q) (hab : a < b) (hg : IsFlow g (Icc a b))
    (ha : Varies U F G g a b D) {x : M} (hx : x ∈ frontier D)
    {φ : M → ℝ} (hφ : Test D φ) (R : ℝ) :
    ∃ B : M → ℝ, ScalarOn M univ B ∧ B x = 0 ∧ (∀ y ∈ closure D, 0 ≤ B y) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ y ∈ closure D,
        B y < R → φ y = 0 ∧ L U F G n t B y ≤ 0 := by
  obtain ⟨w,hw,h0,hp,hz,hl⟩ := boundary_barrier d hab hg hx
  have ex : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ y ∈ closure D,
      C * w y < R → φ y = 0 ∧ L U F G n t w y ≤ 0 := by
    by_contra! H
    choose i hi t ht y hy hbad hfail using fun j : ℕ =>
      frequently_atTop.mp (H (j+1 : ℝ) (by positivity)) j
    obtain ⟨z,hz',σ,hσ,he⟩ := (isCompact_Icc.prod d.compact).tendsto_subseq
      (x := fun j => (t j,y j)) (fun j => ⟨ht j,hy j⟩)
    have eq : z.2 = x := by
      apply hz _ hz'.2
      by_contra h
      have hpos := (hp _ hz'.2).lt_of_ne (Ne.symm h)
      let r := w z.2 / 2
      have hr : 0 < r := half_pos hpos
      have hlim := ((continuousOn_univ.mp hw.continuousOn).tendsto z.2).comp he.snd_nhds
      have ec : ∀ᶠ j in atTop, R / r ≤ (σ j : ℝ) :=
        (tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop _)
      obtain ⟨j,hj,hw'⟩ := (ec.and (hlim.eventually (lt_mem_nhds (half_lt_self hpos)))).exists
      have hh : r < w (y (σ j)) := hw'
      exact (hbad (σ j)).not_ge (((div_le_iff₀ hr).mp hj).trans
        (mul_le_mul (by linarith) hh.le hr.le (by positivity)))
    have lim := static_limit d hab ha hw hz' (fun j => ⟨ht (σ j),hy (σ j)⟩) he
      (tendsto_atTop_mono (fun j => hi (σ j)) hσ.tendsto_atTop)
    have hneg : laplacian (g z.1) w z.2 < 0 := by rw [eq]; exact hl _ hz'.1
    have out : z.2 ∉ tsupport φ := by
      rw [eq]
      exact fun h => hx.2 (d.opened.interior_eq.symm ▸ hφ.2.2 h)
    obtain ⟨j,hj,hn⟩ := ((he.snd_nhds.eventually (notMem_tsupport_iff_eventuallyEq.mp out)).and
      (lim.eventually (gt_mem_nhds hneg))).exists
    exact (hfail (σ j) hj).not_ge (le_of_lt hn)
  obtain ⟨C,hC,h⟩ := ex
  refine ⟨fun y => C * w y,contMDiffOn_const.mul hw,by simp [h0],
    fun y hy => mul_nonneg hC.le (hp y hy),?_⟩
  filter_upwards [h,represent_all d hab ha] with n hn en t ht y hy hlt
  obtain ⟨h1,h2⟩ := hn t ht y hy hlt
  exact ⟨h1,((en _ ht _ hy).scale hw C).le.trans (mul_nonpos_of_nonneg_of_nonpos hC.le h2)⟩

end Varying

structure HeatTest (D : Set M) (s b : ℝ) (φ : M → ℝ) (P : Op M)
    (u : ℝ → M → ℝ) : Prop where
  boundary : ZeroBoundary (Icc s b) D u
  initial : EqOn (u s) φ D
  smooth : ∀ t ∈ Ioc s b, ScalarOn M D (u t)
  rate : ∀ t ∈ Ioc s b, ∀ x ∈ D, HasDerivWithinAt (fun y => u y x)
    (P t (u t) x) (Ioc s b) t

variable {φ : M → ℝ} {P : Op M} {u : ℝ → M → ℝ}

lemma HeatTest.bounds (hw : HeatTest D s b φ P u) (d : Domain D q) (hs : s ≤ b)
    (he : Elliptic D s b P) {R : ℝ} (hr : 0 ≤ R) (hi : ∀ x ∈ D, 0 ≤ φ x ∧ φ x ≤ R) :
    ∀ t ∈ Icc s b, ∀ x ∈ closure D, 0 ≤ u t x ∧ u t x ≤ R := by
  have lo := compare d hs he (h := fun _ _ => 0) (k := u) continuousOn_const hw.boundary.1
    (fun _ _ => contMDiffOn_const) hw.smooth (η := 0) (C := 0) le_rfl
    (fun x hx => by rw [hw.initial hx,add_zero]; exact (hi x hx).1)
    (fun t ht x hx => by rw [hw.boundary.2 t ht x hx,add_zero]) (by
      intro t ht x hx _
      exact ⟨_,(hw.rate t ht x hx).sub_const 0,by
        have e : P t (fun _ => 0) x = 0 :=
          (he t (Ioc_subset_Icc_self ht) x (subset_closure hx)).const 0
        rw [e,sub_zero,add_zero]⟩)
  have up := compare d hs he (h := u) (k := fun _ _ => R) hw.boundary.1 continuousOn_const
    hw.smooth (fun _ _ => contMDiffOn_const) (η := 0) (C := 0) le_rfl
    (fun x hx => by rw [hw.initial hx,add_zero]; exact (hi x hx).2)
    (fun t ht x hx => by rw [hw.boundary.2 t ht x hx,add_zero]; exact hr) (by
      intro t ht x hx _
      exact ⟨_,(hasDerivWithinAt_const t (Ioc s b) R).sub (hw.rate t ht x hx),by
        have e : P t (fun _ => R) x = 0 :=
          (he t (Ioc_subset_Icc_self ht) x (subset_closure hx)).const R
        rw [e,add_zero]⟩)
  intro t ht x hx
  simpa using And.intro (lo t ht x hx) (up t ht x hx)

lemma test_frontier (d : Domain D q) (hφ : Test D φ) {x : M} (hx : x ∈ frontier D) :
    φ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
  hx.2 (d.opened.interior_eq.symm ▸ hφ.2.2 h)

lemma HeatTest.initial_bound (hw : HeatTest D s b φ P u) (d : Domain D q) (hs : s ≤ b)
    (he : Elliptic D s b P) (hφ : Test D φ) {R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ t ∈ Icc s b, ∀ x ∈ closure D, |P t φ x| ≤ R) :
    ∀ t ∈ Icc s b, ∀ x ∈ closure D, |u t x - φ x| ≤ R * (t-s) := by
  have sc : ContinuousOn (Function.uncurry (fun _ : ℝ => φ)) (Icc s b ×ˢ closure D) :=
    (continuousOn_univ.mp hφ.1.continuousOn).comp_continuousOn continuousOn_snd
  have lo := compare d hs he (h := fun _ => φ) (k := u) sc hw.boundary.1
    (fun _ _ => hφ.1.mono (subset_univ _)) hw.smooth (η := 0) hr
    (fun x hx => by rw [hw.initial hx,add_zero])
    (fun t ht x hx => by rw [hw.boundary.2 t ht x hx,test_frontier d hφ hx,add_zero]) (by
      intro t ht x hx _
      refine ⟨_,(hw.rate t ht x hx).sub_const (φ x),?_⟩
      linarith [(abs_le.mp (hb t (Ioc_subset_Icc_self ht) x (subset_closure hx))).1])
  have up := compare d hs he (h := u) (k := fun _ => φ) hw.boundary.1 sc
    hw.smooth (fun _ _ => hφ.1.mono (subset_univ _)) (η := 0) hr
    (fun x hx => by rw [hw.initial hx,add_zero])
    (fun t ht x hx => by rw [hw.boundary.2 t ht x hx,test_frontier d hφ hx,add_zero]) (by
      intro t ht x hx _
      refine ⟨_,(hasDerivAt_const t (φ x)).hasDerivWithinAt.sub (hw.rate t ht x hx),?_⟩
      linarith [(abs_le.mp (hb t (Ioc_subset_Icc_self ht) x (subset_closure hx))).2])
  intro t ht x hx
  rw [abs_le]
  constructor <;> linarith [lo t ht x hx,up t ht x hx]

lemma HeatTest.lateral (hw : HeatTest D s b φ P u) (d : Domain D q) (hs : s ≤ b)
    (he : Elliptic D s b P) {R : ℝ} (hr : 0 ≤ R)
    (hi : ∀ x ∈ D, 0 ≤ φ x ∧ φ x ≤ R)
    {B : M → ℝ} (hB : ScalarOn M univ B) (hp : ∀ y ∈ closure D, 0 ≤ B y)
    (hb : ∀ t ∈ Icc s b, ∀ y ∈ closure D, B y < R → φ y = 0 ∧ P t B y ≤ 0) :
    ∀ t ∈ Icc s b, ∀ x ∈ closure D, 0 ≤ u t x ∧ u t x ≤ B x := by
  have hu := hw.bounds d hs he hr hi
  have up := compare d hs he (h := u) (k := fun _ => B) hw.boundary.1
    ((continuousOn_univ.mp hB.continuousOn).comp_continuousOn continuousOn_snd)
    hw.smooth (fun _ _ => hB.mono (subset_univ _)) (η := 0) (C := 0) le_rfl (by
      intro x hx
      rw [hw.initial hx,add_zero]
      by_cases hl : B x < R
      · rw [(hb s (left_mem_Icc.mpr hs) x (subset_closure hx) hl).1]
        exact hp x (subset_closure hx)
      exact (hi _ hx).2.trans (le_of_not_gt hl)) (by
      intro t ht x hx
      rw [hw.boundary.2 t ht x hx,add_zero]
      exact hp _ hx.1) (by
      intro t ht x hx h
      rw [add_zero] at h
      have hn := (hb t (Ioc_subset_Icc_self ht) x (subset_closure hx)
        (h.trans_le (hu t (Ioc_subset_Icc_self ht) x (subset_closure hx)).2)).2
      refine ⟨_,(hasDerivAt_const t (B x)).hasDerivWithinAt.sub (hw.rate t ht x hx),?_⟩
      linarith)
  intro t ht x hx
  exact ⟨(hu t ht x hx).1,by simpa using up t ht x hx⟩

lemma HeatTest.compare_limit (hw : HeatTest D s b φ P u) (d : Domain D q) (hs : s ≤ b)
    (he : Elliptic D s b P) {h : ℝ → M → ℝ} (hh : Adjoint g D s b φ h)
    {η : ℝ} (hη : 0 ≤ η)
    (hb : ∀ t ∈ Ioc s b, ∀ x ∈ D, η < |u t x - h t x| →
      |P t (h t) x - laplacian (g t) (h t) x| ≤ η) :
    ∀ t ∈ Icc s b, ∀ x ∈ closure D, |u t x - h t x| ≤ η + η * (t-s) := by
  have sh := fun t (ht : t ∈ Ioc s b) => slice_scalar hh.2.2.1 ht
  have lo := compare d hs he (h := h) (k := u) hh.1.1 hw.boundary.1 sh hw.smooth
    (η := η) hη (by
      intro x hx
      rw [hw.initial hx,hh.2.1 hx]
      exact le_add_of_nonneg_right hη) (by
      intro t ht x hx
      rw [hw.boundary.2 t ht x hx,hh.1.2 t ht x hx,zero_add]
      exact hη) (by
      intro t ht x hx hlt
      have hp := (abs_le.mp (hb t ht x hx (by linarith [neg_le_abs (u t x - h t x)]))).1
      refine ⟨_,(hw.rate t ht x hx).sub (hh.2.2.2 t ht x hx),?_⟩
      linarith)
  have up := compare d hs he (h := u) (k := h) hw.boundary.1 hh.1.1 hw.smooth sh
    (η := η) hη (by
      intro x hx
      rw [hw.initial hx,hh.2.1 hx]
      exact le_add_of_nonneg_right hη) (by
      intro t ht x hx
      rw [hw.boundary.2 t ht x hx,hh.1.2 t ht x hx,zero_add]
      exact hη) (by
      intro t ht x hx hlt
      have hp := (abs_le.mp (hb t ht x hx (by linarith [le_abs_self (u t x - h t x)]))).2
      refine ⟨_,(hh.2.2.2 t ht x hx).sub (hw.rate t ht x hx),?_⟩
      linarith)
  intro t ht x hx
  rw [abs_le]
  constructor <;> linarith [lo t ht x hx,up t ht x hx]

section Stability
variable {U : ℕ → Set M} {F : ∀ n, M → A n}
  {w : ℕ → ℝ → M → ℝ} {h : ℝ → M → ℝ}

lemma interior_error (d : Domain D q) (hs : s ∈ Ico a b)
    (ha : Varies U F G g a b D) (hg : IsFlow g (Icc a b)) (hh : Adjoint g D s b φ h)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {z : ℕ → ℝ × M} {x : ℝ × M} (hz : ∀ n, z n ∈ Icc s b ×ˢ closure D)
    (hx : x ∈ Ioc s b ×ˢ D) (ht : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => |L U F G (σ n) (z n).1 (h (z n).1) (z n).2 -
      laplacian (g (z n).1) (h (z n).1) (z n).2|) atTop (𝓝 0) := by
  have ev : ∀ᶠ n in atTop, z n ∈ Ioc s b ×ˢ (D ∩ closure D) := by
    filter_upwards [ht.fst_nhds.eventually (lt_mem_nhds hx.1.1),
      ht.snd_nhds.eventually (d.opened.mem_nhds hx.2)] with n hn hy
    exact ⟨⟨hn,(hz n).1.2⟩,hy,(hz n).2⟩
  have hab := hs.1.trans_lt hs.2
  have sub : Ioc s b ⊆ Icc a b := fun _ h => ⟨hs.1.trans h.1.le,h.2⟩
  have v := (moving_lap d hab ha (uniqueDiffOn_Ioc _ _) sub d.opened hh.2.2.1 hx ev ht hσ).2
  have u := (moving_lap d hab (fixed_varies d hg) (uniqueDiffOn_Ioc _ _) sub
    d.opened hh.2.2.1 hx ev ht hσ).2
  have u' : Tendsto (fun n => laplacian (g (z n).1) (h (z n).1) (z n).2) atTop
      (𝓝 (laplacian (g x.1) (h x.1) x.2)) :=
    u.congr' (Eventually.of_forall fun n => fixed_L (g := g) _ _ _ _ d)
  simpa only [sub_self,abs_zero] using (v.sub u').abs

/-- Control the operator error wherever the two solutions differ by more
than η. At an initial or lateral limit point the barriers preclude this
discrepancy. At every other limit point moving_lap controls the error. -/
lemma eventual_comparison (d : Domain D q) (hs : s ∈ Ico a b)
    (ha : Varies U F G g a b D) (hg : IsFlow g (Icc a b)) (hh : Adjoint g D s b φ h)
    (hw : ∀ᶠ n in atTop, HeatTest D s b φ (L U F G n) (w n))
    (hφ : Test D φ) (hp : ∀ x ∈ D, 0 ≤ φ x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc s b, ∀ x ∈ closure D,
      |w n t x - h t x| ≤ η + η * (t-s) := by
  have hab := hs.1.trans_lt hs.2
  have sub : Icc s b ⊆ Icc a b := fun _ h => ⟨hs.1.trans h.1,h.2⟩
  have rep : ∀ᶠ n in atTop, Elliptic D s b (L U F G n) :=
    (represent_all d hab ha).mono fun _ hn t ht => hn t (sub ht)
  obtain ⟨R,hR⟩ := d.compact.exists_bound_of_continuousOn (hφ.1.continuousOn.mono (subset_univ _))
  have hi (x) (hx : x ∈ D) : 0 ≤ φ x ∧ φ x ≤ |R| := by
    have h1 := hR x (subset_closure hx)
    rw [Real.norm_eq_abs] at h1
    exact ⟨hp _ hx,(le_abs_self _).trans (h1.trans (le_abs_self _))⟩
  obtain ⟨C,hC,he⟩ := uniform_static d hab ha hφ.1
  have main : ∀ᶠ n in atTop, ∀ z ∈ Icc s b ×ˢ closure D,
      η < |w n z.1 z.2 - h z.1 z.2| →
      |L U F G n z.1 (h z.1) z.2 - laplacian (g z.1) (h z.1) z.2| ≤ η := by
    apply on_compact (isCompact_Icc.prod d.compact)
    intro σ hσ z hz x hx ht
    have hhlim : Tendsto (fun n => h (z n).1 (z n).2) atTop (𝓝 (h x.1 x.2)) :=
      (hh.1.1 x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hz⟩)
    by_cases hd : x.2 ∈ D
    · rcases hx.1.1.eq_or_lt with hxs|hxs
      · have h0 : h x.1 x.2 = φ x.2 := by rw [← hxs]; exact hh.2.1 hd
        rw [h0] at hhlim
        have hφlim := ((continuousOn_univ.mp hφ.1.continuousOn).tendsto x.2).comp ht.snd_nhds
        have htime := ((ht.fst_nhds.sub_const s).const_mul C)
        have lim : Tendsto (fun n => C * ((z n).1-s) + |φ (z n).2 - h (z n).1 (z n).2|)
            atTop (𝓝 0) := by
          simpa only [Function.comp_def,← hxs,sub_self,abs_zero,mul_zero,add_zero]
            using htime.add (hφlim.sub hhlim).abs
        filter_upwards [hσ.eventually hw,hσ.eventually rep,hσ.eventually he,
          lim.eventually (gt_mem_nhds hη)] with n hn en un hlt
        intro bad
        have h1 := hn.initial_bound d hs.2.le en hφ hC (fun t ht => un t (sub ht))
          _ (hz n).1 _ (hz n).2
        exact False.elim (bad.not_ge (((abs_sub_le _ (φ (z n).2) _).trans
          (add_le_add_left h1 _)).trans (le_of_lt hlt)))
      · have h1 := interior_error d hs ha hg hh hσ hz ⟨⟨hxs,hx.1.2⟩,hd⟩ ht
        filter_upwards [h1.eventually (gt_mem_nhds hη)] with n hn
        exact fun _ => le_of_lt hn
    have hx' : x.2 ∈ frontier D := ⟨hx.2,fun H => hd (interior_subset H)⟩
    obtain ⟨B,hB,h0,hp',hb⟩ := scale_barrier d hab hg ha hx' hφ |R|
    rw [hh.1.2 _ hx.1 _ hx'] at hhlim
    have hbl := ((continuousOn_univ.mp hB.continuousOn).tendsto x.2).comp ht.snd_nhds
    rw [h0] at hbl
    have lim : Tendsto (fun n => B (z n).2 + |h (z n).1 (z n).2|) atTop (𝓝 0) := by
      simpa only [abs_zero,add_zero] using! hbl.add hhlim.abs
    filter_upwards [hσ.eventually hw,hσ.eventually rep,hσ.eventually hb,
      lim.eventually (gt_mem_nhds hη)] with n hn en bn hlt
    intro bad
    obtain ⟨hnn,hle⟩ := hn.lateral d hs.2.le en (abs_nonneg _) hi hB hp'
      (fun t ht => bn t (sub ht)) _ (hz n).1 _ (hz n).2
    have he' := abs_sub (w (σ n) (z n).1 (z n).2) (h (z n).1 (z n).2)
    rw [abs_of_nonneg hnn] at he'
    exact False.elim (bad.not_ge ((he'.trans (add_le_add_left hle _)).trans (le_of_lt hlt)))
  filter_upwards [hw,rep,main] with n hn en mn
  exact hn.compare_limit d hs.2.le en hh hη.le
    (fun t ht x hx => mn (t,x) ⟨Ioc_subset_Icc_self ht,subset_closure hx⟩)

lemma pole_limit (d : Domain D q) (hs : s ∈ Ico a b)
    (ha : Varies U F G g a b D) (hg : IsFlow g (Icc a b)) (hh : Adjoint g D s b φ h)
    (hw : ∀ᶠ n in atTop, HeatTest D s b φ (L U F G n) (w n))
    (hφ : Test D φ) (hp : ∀ x ∈ D, 0 ≤ φ x) :
    Tendsto (fun n => w n b q) atTop (𝓝 (h b q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : 0 < b-s := sub_pos.mpr hs.2
  let η := ε / 2 / (1 + (b-s))
  have he : 0 < η := by unfold η; positivity
  filter_upwards [eventual_comparison d hs ha hg hh hw hφ hp he] with n hn
  rw [Real.dist_eq]
  refine (hn b (right_mem_Icc.mpr hs.2.le) q (subset_closure d.pole)).trans_lt ?_
  rw [← mul_one_add,show η * (1 + (b-s)) = ε / 2 from
    div_mul_cancel₀ _ (by positivity : (1 + (b-s)) ≠ 0)]
  exact half_lt_self hε

end Stability

/-- Apply the image kernel pairing to the transported test. Pull back its
forward solution and evaluate it at the marked point at time b. -/
lemma pair_slice (C : Comparison q p) (d : Domain D q)
    (hs : s ∈ Ico a b) (ha : Varies C.domain C.map G g a b D)
    (hg : IsFlow g (Icc a b)) {W : ∀ n t, Volume (G n t)}
    {v : ∀ n, ℝ → A n → ℝ}
    (hv : ∀ᶠ n in atTop, Kernel (W n) (C.map n '' D) a b (p n) (v n))
    {h : ℝ → M → ℝ} (hh : Adjoint g D s b φ h) (hφ : Test D φ)
    (hp : ∀ x ∈ D, 0 ≤ φ x) :
    ∃ ψ : ∀ n, A n → ℝ,
      (∀ᶠ n in atTop, Test (C.map n '' D) (ψ n) ∧ EqOn (ψ n ∘ C.map n) φ D) ∧
      Tendsto (fun n => ∫ y in C.map n '' D, ψ n y * v n s y ∂(W n s).measure.μ)
        atTop (𝓝 (h b q)) := by
  have ev : ∀ᶠ n in atTop, ∃ (ψ : A n → ℝ) (w : ℝ → M → ℝ),
      (Test (C.map n '' D) ψ ∧ EqOn (ψ ∘ C.map n) φ D) ∧
      HeatTest D s b φ (L C.domain C.map G n) w ∧
      (∫ y in C.map n '' D, ψ y * v n s y ∂(W n s).measure.μ) = w b q := by
    filter_upwards [hv,eventual_maps C d] with n hn en
    obtain ⟨c,du,hq⟩ := en
    rw [← hq] at hn
    obtain ⟨ψ,k,hψ,e,hk,htr,hi,hpair⟩ := paired_transport d c du hn hs hφ
    have sub : D ⊆ C.domain n := subset_closure.trans du
    refine ⟨ψ,fun t x => k t (C.map n x),⟨hψ,e.mono sub⟩,⟨htr,hi,?_,?_⟩,hpair⟩
    · intro t ht
      exact (slice_scalar hk.2.2.1 ht).comp (c.smooth.mono sub)
        (mapsTo_image (C.map n) D)
    intro t ht x hx
    have e' : L C.domain C.map G n t (fun y => k t (C.map n y)) x =
        laplacian (G n t) (k t) (C.map n x) := c.pull_comp _ (sub hx) _
    rw [e']
    exact hk.2.2.2 t ht _ (mem_image_of_mem _ hx)
  obtain ⟨N,hN⟩ := ev.exists_forall_of_atTop
  choose! ψ w hw using hN
  have e := (eventually_ge_atTop N).mono fun n hn => hw n hn
  exact ⟨ψ,e.mono fun _ hn => hn.1,
    (pole_limit d hs ha hg hh (e.mono fun _ hn => hn.2.1) hφ hp).congr'
      (e.mono fun _ hn => hn.2.2.symm)⟩

end AdjointLimit

open AdjointLimit in
theorem adjoint_test_limit : adjointTestLimit := by
  intro M A q p C a b hab g G hg _ ha D d V W u v hu hv s hs φ hφ
  obtain ⟨h,hh⟩ := hu.adjoint s hs φ hφ
  refine ⟨h,hh,?_⟩
  rw [← hu.pairing s hs φ hφ h hh]
  have vary : Varies C.domain C.map G g a b D :=
    ⟨(eventual_maps C d).mono fun _ hn => ⟨hn.1,hn.2.1⟩,
      ha.2.2 ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩⟩
  refine from_image_tests C d (ha.2.1 s (Ico_subset_Icc_self hs)) (V s)
    (fun n => W n s) (v := fun n => v n s) (hu.integrable s hs)
    (hv.mono fun _ hn => ⟨hn.integrable s hs,hn.fundamental.2.2.1 s hs⟩) ?_ hφ
  intro f hf hp
  obtain ⟨k,hk⟩ := hu.adjoint s hs f hf
  rw [hu.pairing s hs f hf k hk]
  exact pair_slice C d hs vary hg hv hk hf hp

end IndexGeometry.GEO12.DirichletKernels
