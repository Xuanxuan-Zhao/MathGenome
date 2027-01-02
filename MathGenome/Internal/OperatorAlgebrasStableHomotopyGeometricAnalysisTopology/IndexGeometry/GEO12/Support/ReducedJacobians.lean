import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedJacobians
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Instances.Matrix

noncomputable section
open scoped Manifold Topology ENNReal ContDiff Matrix
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.Pointed
namespace IndexGeometry.GEO12.ReducedJacobians
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M N : Manifold}
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

abbrev P (n : ℕ) := Fin n → ℝ
abbrev unitVec {n : ℕ} := Pi.basisFun ℝ (Fin n)

def root {n : ℕ} (k : RiemannianMetric M) (x : M) (L : P n →L[ℝ] Model M) :=
  Real.sqrt (Matrix.of (fun i j => k.g x (L (unitVec i)) (L (unitVec j)))).det

lemma root_comp {n : ℕ} (k : RiemannianMetric M) (x : M) (L : P n →L[ℝ] Model M)
    (A : P n →L[ℝ] P n) :
    root k x (L.comp A) = |A.det| * root k x L := by
  let B := LinearMap.toMatrix' A.toLinearMap
  let G := Matrix.of fun i j => k.g x (L (unitVec i)) (L (unitVec j))
  have h (i) : A (unitVec i) = ∑ j, B j i • unitVec j := by
    simpa [B, LinearMap.toMatrix'_apply, unitVec] using
      (Pi.basisFun ℝ (Fin n)).sum_repr (A (unitVec i)) |>.symm
  have he : Matrix.of (fun i j => k.g x (L (A (unitVec i))) (L (A (unitVec j)))) =
      Bᵀ * G * B := by
    ext i j
    simp only [Matrix.of_apply,h,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,G,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  unfold root
  simp only [ContinuousLinearMap.comp_apply,he,Matrix.det_mul,Matrix.det_transpose]
  rw [mul_right_comm,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  simp only [B,LinearMap.det_toMatrix']
  rfl

abbrev D (a x : M) : Model M →L[ℝ] Model M :=
  mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) x

lemma frame_eq (a x : M) (i : Fin M.dim) :
    chartFrame a x i = (D a x).inverse (unitVec i) := by
  have e : components a a (basis a i) = unitVec i := by
    unfold components
    erw [mfderiv_extChartAt_self]
    rfl
  unfold chartFrame Geometry.extend
  rw [e]
  rfl

def weight (k : RiemannianMetric M) (a x : M) := root k x (D a x).inverse

variable {a x : M} {k : RiemannianMetric M}
lemma weight_eq (k : RiemannianMetric M) (a x : M) :
    weight k a x = Real.sqrt (Matrix.of fun i j =>
      k.g x (chartFrame a x i) (chartFrame a x j)).det := by
  simp only [frame_eq,weight,root]

lemma weight_cont (k : RiemannianMetric M) (a : M) :
    ContinuousOn (weight k a) (extChartAt M.model a).source := by
  have hs (i) : VectorFieldOn M (extChartAt M.model a).source (fun x => chartFrame a x i) :=
    Transport.Native.extend_smooth a _
  simp only [funext (weight_eq k a)]
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact ContinuousOn.sqrt (continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
    (continuousOn_finsetProd _ fun i _ =>
      (k.smooth _ (isOpen_extChartAt_source a) _ _ (hs _) (hs _)).continuousOn))

lemma invD (hx : x ∈ (extChartAt M.model a).source) : (D a x).IsInvertible :=
  isInvertible_mfderiv_extChartAt hx

lemma weight_mul (V : Volume k) (hx : x ∈ (extChartAt M.model a).source) :
    |(D a x).det| * weight k a x = V.density.value x unitVec := by
  unfold weight
  rw [← root_comp,(invD hx).inverse_comp_self,V.metric]
  rfl

lemma weight_pos (V : Volume k) (hx : x ∈ (extChartAt M.model a).source) :
    0 < weight k a x := by
  have hp := V.density.positive x unitVec
  rw [← weight_mul V hx] at hp
  exact pos_of_mul_pos_right hp (abs_nonneg _)

lemma rho_eq (V : Volume k) (hx : x ∈ (extChartAt M.model a).source) :
    Sobolev.rho V.density a x = weight k a x := by
  have hd : MDifferentiableAt M.model 𝓘(ℝ, Model M) (extChartAt M.model a) x :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source M.model])
  have he : D a x = tangentCoordChange M.model x a x := by
    unfold D mfderiv
    rw [ite_eq_left hd]
    rfl
  have hp := V.density.positive x unitVec
  rw [← weight_mul V hx] at hp
  change V.density.value x unitVec / |(tangentCoordChange M.model x a x).det| = _
  rw [← he,← weight_mul V hx,mul_div_cancel_left₀ _ (left_ne_zero_of_mul hp.ne')]

abbrev derivMap (f : N → M) (y : N) : Model N →L[ℝ] Model M :=
  mfderiv N.model M.model f y

def ratio (h : RiemannianMetric N) (k : RiemannianMetric M) (f : N → M) (y : N) :=
  root k (f y) (derivMap f y) / root h y (ContinuousLinearMap.id ℝ (Model N))

lemma ratio_chart {h : RiemannianMetric N} (U : Volume h) (k : RiemannianMetric M)
    (f : N → M) {b y : N} (hy : y ∈ (extChartAt N.model b).source) :
    ratio h k f y = root k (f y) ((derivMap f y).comp (D b y).inverse) / weight h b y := by
  have he : ((derivMap f y).comp (D b y).inverse).comp (D b y) = derivMap f y := by
    ext v : 1
    exact congrArg (derivMap f y) ((invD hy).inverse_apply_self v)
  have hp := U.density.positive y unitVec
  rw [← weight_mul U hy] at hp
  unfold ratio
  conv_lhs =>
    lhs
    rw [← he,root_comp]
  rw [← (invD hy).inverse_comp_self,root_comp h y _ (D b y),mul_div_mul_left _ _ (left_ne_zero_of_mul hp.ne')]
  rfl

local instance lc (M : Manifold) : LocallyCompactSpace M := by
  let _ := M.model.locallyCompactSpace
  exact ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) M

abbrev C (a : M) := extChartAt M.model a

lemma push_chart (V : Volume k) (a : M) {K : Set M} (hc : IsCompact K)
    (hs : K ⊆ (C a).source) :
    Measure.map (C a) (V.measure.μ.restrict K) =
      (volume.restrict (C a '' K)).withDensity
        (fun z => ENNReal.ofReal (weight k a ((C a).symm z))) := by
  let e := C a
  have ho : IsOpen e.source := isOpen_extChartAt_source a
  have hm := (continuousOn_extChartAt (I := M.model) a).aemeasurable
    (μ := V.measure.μ) ho.measurableSet
  have hi := (hc.image_of_continuousOn ((continuousOn_extChartAt a).mono hs)).measurableSet
  have ht : e '' K ⊆ e.target := image_subset_iff.mpr fun _ hx => e.map_source (hs hx)
  have he : e ⁻¹' (e '' K) ∩ e.source = K := by
    refine Subset.antisymm ?_ (subset_inter (subset_preimage_image _ _) hs)
    rintro x ⟨⟨y,hy,eq⟩,hx⟩
    exact e.injOn (hs hy) hx eq ▸ hy
  have hh := congrArg (fun μ : Measure (Model M) => μ.restrict (e '' K)) (V.measure.formula a)
  dsimp only [Sobolev.chart] at hh
  rw [Measure.restrict_map_of_aemeasurable hm hi,Measure.restrict_restrict' ho.measurableSet,
    he,restrict_withDensity hi,Measure.restrict_restrict_of_subset ht] at hh
  refine hh.trans (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem hi] with z hz
  exact congrArg ENNReal.ofReal (rho_eq V (e.map_target (ht hz)))

lemma finite_local (V : Volume k) : IsLocallyFiniteMeasure V.measure.μ := by
  constructor
  intro a
  let e := C a
  obtain ⟨K,hn,hs,hc⟩ := local_compact_nhds
    ((isOpen_extChartAt_source (I := M.model) a).mem_nhds (mem_extChartAt_source a))
  refine ⟨K,hn,?_⟩
  have hi := hc.image_of_continuousOn ((continuousOn_extChartAt a).mono hs)
  have ht : e '' K ⊆ e.target := image_subset_iff.mpr fun _ hx => e.map_source (hs hx)
  have hint := (((weight_cont k a).comp (continuousOn_extChartAt_symm a)
    e.mapsTo_symm).mono ht).integrableOn_compact (μ := volume) hi
  have hm := ((continuousOn_extChartAt a).mono hs).aemeasurable (μ := V.measure.μ) hc.measurableSet
  have eq := congrArg (fun μ : Measure (Model M) => μ univ) (push_chart V a hc hs)
  rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at eq
  rw [eq]
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
    hint.aestronglyMeasurable (Eventually.of_forall fun _ => Real.sqrt_nonneg _)).mpr hint)

lemma chart_int (V : Volume k) (a : M) {K : Set M} (hc : IsCompact K)
    (hs : K ⊆ (C a).source) (F : M → ℝ) (hf : ContinuousOn F K) :
    (∫ x in K, F x ∂V.measure.μ) =
      ∫ z in C a '' K, weight k a ((C a).symm z) * F ((C a).symm z) := by
  let e := C a
  have hi := (hc.image_of_continuousOn ((continuousOn_extChartAt a).mono hs)).measurableSet
  have ht : e '' K ⊆ e.target := image_subset_iff.mpr fun _ hx => e.map_source (hs hx)
  have hm := ((continuousOn_extChartAt a).mono hs).aemeasurable (μ := V.measure.μ) hc.measurableSet
  have hsym : MapsTo e.symm (e '' K) K := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [e.left_inv (hs hx)]
  have ha : AEStronglyMeasurable (F ∘ e.symm) (Measure.map e (V.measure.μ.restrict K)) := by
    rw [push_chart V a hc hs]
    exact ((hf.comp ((continuousOn_extChartAt_symm a).mono ht) hsym).aestronglyMeasurable hi).mono_ac
      (withDensity_absolutelyContinuous _ _)
  refine Eq.trans ?_ ((integral_map hm ha).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    exact congrArg F (e.left_inv (hs hx)).symm
  rw [push_chart V a hc hs]
  have hr := (ENNReal.continuous_ofReal.comp_continuousOn
    (((weight_cont k a).comp (continuousOn_extChartAt_symm a) e.mapsTo_symm).mono ht)).aemeasurable
      (μ := volume) hi
  refine (integral_withDensity_eq_integral_toReal_smul₀ hr
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hi] with z hz
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (weight_pos V (e.map_target (ht hz))).le,
    smul_eq_mul,e]

def jacAbs {n m : ℕ} (h : n = m) (L : P n →L[ℝ] P m) : ℝ := by
  subst n
  exact |L.det|

lemma rect_comp {n m : ℕ} (hd : n = m) (k : RiemannianMetric M) (x : M)
    (L : P m →L[ℝ] Model M) (A : P n →L[ℝ] P m) :
    root k x (L.comp A) = jacAbs hd A * root k x L := by
  subst n
  exact root_comp k x L A

lemma subst_int {n m : ℕ} (hd : n = m) {S : Set (P n)} (hs : MeasurableSet S)
    (f : P n → P m) (h : ∀ x ∈ S, DifferentiableAt ℝ f x) (hi : InjOn f S)
    (g : P m → ℝ) :
    (∫ z in f '' S, g z) = ∫ z in S, jacAbs hd (fderiv ℝ f z) * g (f z) := by
  subst n
  exact integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x hx => (h x hx).hasFDerivAt.hasFDerivWithinAt) hi g

lemma inverse_deriv (hb : M.model.boundary M = ∅) {z : Model M} (hz : z ∈ (C a).target) :
    MDifferentiableAt 𝓘(ℝ, Model M) M.model (C a).symm z ∧
    mfderiv 𝓘(ℝ, Model M) M.model (C a).symm z = (D a ((C a).symm z)).inverse := by
  have hi : M.model.IsInteriorPoint ((C a).symm z) := by
    apply (M.model.isInteriorPoint_or_isBoundaryPoint _).resolve_right
    change (C a).symm z ∉ M.model.boundary M
    simp [hb]
  have ht : C a ((C a).symm z) ∈ interior (C a).target :=
    (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) (by simpa only [C,extChartAt_source] using (C a).map_target hz)).mp hi
  rw [(C a).right_inv hz,mem_interior_iff_mem_nhds] at ht
  refine ⟨((contMDiffOn_extChartAt_symm (n := ∞) a).contMDiffAt ht).mdifferentiableAt (by simp),?_⟩
  have e := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz
  rw [mfderivWithin_of_mem_nhds (mem_of_superset ht (extChartAt_target_subset_range a))] at e
  ext v : 1
  symm
  exact (invD ((C a).map_target hz)).inverse_apply_eq.mpr (DFunLike.congr_fun e v).symm

lemma chart_deriv (hb : N.model.boundary N = ∅) {f : N → M} {b : N} {z : Model N}
    (hz : z ∈ (C b).target) (hf : MDifferentiableAt N.model M.model f ((C b).symm z))
    (ha : f ((C b).symm z) ∈ (C a).source) :
    let H := C a ∘ f ∘ (C b).symm
    let y := (C b).symm z
    DifferentiableAt ℝ H z ∧
      fderiv ℝ H z = (D a (f y)).comp ((derivMap f y).comp (D b y).inverse) := by
  intro H y
  obtain ⟨hs,he⟩ := inverse_deriv hb hz
  have hc : MDifferentiableAt M.model 𝓘(ℝ, Model M) (C a) (f y) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source M.model])
  refine ⟨mdifferentiableAt_iff_differentiableAt.mp (hc.comp z (hf.comp z hs)),?_⟩
  have eq := mfderiv_comp z hc (hf.comp z hs)
  rw [mfderiv_eq_fderiv,mfderiv_comp z hf hs,he] at eq
  exact eq

variable {h : RiemannianMetric N} {f : N → M} {K : Set N}

lemma patch_change (hb : N.model.boundary N = ∅) (hd : N.dim = M.dim)
    (U : Volume h) (V : Volume k) (hc : IsCompact K)
    (hf : ∀ y ∈ K, MDifferentiableAt N.model M.model f y)
    (hi : InjOn f K) (hj : ContinuousOn (ratio h k f) K)
    (b : N) (a : M) (hs : K ⊆ (C b).source) (ha : f '' K ⊆ (C a).source)
    (F : M → ℝ) (hF : Continuous F) :
    (∫ x in f '' K, F x ∂V.measure.μ) =
      ∫ y in K, F (f y) * ratio h k f y ∂U.measure.μ := by
  have hfc : ContinuousOn f K := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  rw [chart_int V a (hc.image_of_continuousOn hfc) ha F hF.continuousOn,
    chart_int U b hc hs (fun y => F (f y) * ratio h k f y) ((hF.comp_continuousOn hfc).mul hj)]
  let H := C a ∘ f ∘ (C b).symm
  let S := C b '' K
  have ht : S ⊆ (C b).target := image_subset_iff.mpr fun _ hy => (C b).map_source (hs hy)
  have hm : MapsTo (C b).symm S K := by
    rintro _ ⟨y,hy,rfl⟩
    rwa [(C b).left_inv (hs hy)]
  have hm' : MapsTo (f ∘ (C b).symm) S ((C a).source) :=
    fun _ hz => ha (mem_image_of_mem _ (hm hz))
  have he : H '' S = C a '' (f '' K) := by
    rw [show H = C a ∘ f ∘ (C b).symm from rfl, image_comp,image_comp,
      (C b).symm_image_image_of_subset_source hs]
  have hin : InjOn H S :=
    (C a).injOn.comp (hi.comp ((C b).symm.injOn.mono ht) hm) hm'
  have hS := (hc.image_of_continuousOn ((continuousOn_extChartAt b).mono hs)).measurableSet
  have hdH := fun z (hz : z ∈ S) =>
    chart_deriv (a := a) hb (ht hz) (hf _ (hm hz)) (hm' hz)
  rw [← he,subst_int hd hS H (fun z hz => (hdH z hz).1) hin]
  apply setIntegral_congr_fun hS
  intro z hz
  let y := (C b).symm z
  have hy : y ∈ K := hm hz
  have hy' : f y ∈ (C a).source := hm' hz
  have eh : (C a).symm (H z) = f y := (C a).left_inv hy'
  let L := (derivMap f y).comp (D b y).inverse
  have hh : root k (f y) L = jacAbs hd (fderiv ℝ H z) * weight k a (f y) := by
    have e : (D a (f y)).inverse.comp (fderiv ℝ H z) = L := by
      rw [(hdH z hz).2]
      ext v : 1
      exact (invD hy').inverse_apply_self (L v)
    exact (congrArg (root k (f y)) e.symm).trans
      (rect_comp hd k (f y) (D a (f y)).inverse _)
  dsimp only
  rw [eh,ratio_chart U k f (hs hy),hh]
  change _ = weight h b y * (F (f y) * (_ / weight h b y))
  rw [mul_left_comm (weight h b y),mul_div_cancel₀ _ (weight_pos U (hs hy)).ne']
  ring

lemma compact_glue {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {S : Set X} (hc : IsCompact S) (Q : Set X → Prop)
    (empty : Q ∅)
    (join : ∀ A B, IsCompact A → IsCompact B → A ⊆ S → B ⊆ S →
      Q A → Q B → Q (A ∩ B) → Q (A ∪ B))
    (loc : ∀ x ∈ S, ∃ T ∈ 𝓝 x, ∀ A ⊆ S, IsCompact A → A ⊆ T → Q A) : Q S := by
  classical
  choose! T ht hq using loc
  have aux (x) (hx : x ∈ S) := local_compact_nhds (ht x hx)
  choose! R hr hs hR using aux
  obtain ⟨t,ht',hcov⟩ := hc.elim_nhds_subcover R hr
  suffices ∀ A ⊆ S, IsCompact A → A ⊆ ⋃ i ∈ t, R i → Q A from this S Subset.rfl hc hcov
  clear hcov
  induction t using Finset.induction_on with
  | empty =>
    intro A _ _ ha
    have e : A = ∅ := by simpa using ha
    rwa [e]
  | @insert x t _ ih =>
    intro A hA hca ha
    have hx := ht' x (by simp)
    have ht'' : ∀ i ∈ t, i ∈ S := fun i hi => ht' i (Finset.mem_insert_of_mem hi)
    let B := ⋃ i ∈ t, R i
    have hB : IsCompact B := t.isCompact_biUnion fun i hi => hR i (ht'' i hi)
    have eu : A ∩ R x ∪ A ∩ B = A := by
      rw [← inter_union_distrib_left,inter_eq_self_of_subset_left]
      simpa [B] using ha
    have ca := hca.inter_right (hR x hx).isClosed
    have cb := hca.inter_right hB.isClosed
    rw [← eu]
    exact join _ _ ca cb (inter_subset_left.trans hA) (inter_subset_left.trans hA)
      (hq x hx _ (inter_subset_left.trans hA) ca (inter_subset_right.trans (hs x hx)))
      (ih ht'' _ (inter_subset_left.trans hA) cb inter_subset_right)
      (hq x hx _ (inter_subset_left.trans (inter_subset_left.trans hA))
        (ca.inter_right cb.isClosed) (inter_subset_left.trans (inter_subset_right.trans (hs x hx))))

lemma union_int {X : Type} [MeasurableSpace X] (μ : Measure X) {A B : Set X}
    {g : X → ℝ} (hm : MeasurableSet B) (hi : IntegrableOn g (A ∪ B) μ) :
    (∫ x in A ∪ B, g x ∂μ) + (∫ x in A ∩ B, g x ∂μ) =
      (∫ x in A, g x ∂μ) + (∫ x in B, g x ∂μ) := by
  have ha := hi.mono_set (subset_union_left (s := A) (t := B))
  have hb := hi.mono_set (subset_union_right (s := A) (t := B))
  have hab : IntegrableOn g (A ∩ B) μ := ha.mono_set inter_subset_left
  rw [← integral_add_measure hi hab,Measure.restrict_union_add_inter A hm,integral_add_measure ha hb]

lemma compact_change (hb : N.model.boundary N = ∅) (hd : N.dim = M.dim)
    (U : Volume h) (V : Volume k) (hc : IsCompact K)
    (hf : ∀ y ∈ K, MDifferentiableAt N.model M.model f y)
    (hi : InjOn f K) (hj : ContinuousOn (ratio h k f) K)
    (F : M → ℝ) (hF : Continuous F) :
    (∫ x in f '' K, F x ∂V.measure.μ) =
      ∫ y in K, F (f y) * ratio h k f y ∂U.measure.μ := by
  let _ := finite_local V
  let _ := finite_local U
  have hfc : ContinuousOn f K := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  let G := fun y => F (f y) * ratio h k f y
  have hg : ContinuousOn G K := (hF.comp_continuousOn hfc).mul hj
  refine compact_glue hc (fun S => (∫ x in f '' S, F x ∂V.measure.μ) =
    ∫ y in S, G y ∂U.measure.μ) (by simp) ?_ ?_
  · intro A B ca cb sa sb ea eb ei
    have cs := ca.union cb
    have ss := union_subset sa sb
    have hm := (cb.image_of_continuousOn (hfc.mono sb)).measurableSet
    have hint := hF.continuousOn.integrableOn_compact (μ := V.measure.μ)
      (cs.image_of_continuousOn (hfc.mono ss))
    rw [image_union] at hint ⊢
    rw [hi.image_inter sa sb] at ei
    apply add_right_cancel (b := ∫ y in A ∩ B, G y ∂U.measure.μ)
    rw [union_int U.measure.μ cb.measurableSet ((hg.mono ss).integrableOn_compact cs),
      ← ei,union_int V.measure.μ hm hint,ea,eb]
  · intro y hy
    refine ⟨(C y).source ∩ f ⁻¹' (C (f y)).source,
      inter_mem ((isOpen_extChartAt_source y).mem_nhds (mem_extChartAt_source y))
        ((hf y hy).continuousAt ((isOpen_extChartAt_source (f y)).mem_nhds
          (mem_extChartAt_source (f y)))),?_⟩
    intro A sa ca sub
    exact patch_change hb hd U V ca (fun z hz => hf z (sa hz)) (hi.mono sa)
      (hj.mono sa) y (f y) (sub.trans inter_subset_left)
      (image_subset_iff.mpr (sub.trans inter_subset_right)) F hF

lemma smooth_values {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D K : Set X} {G : ℕ → X → ℝ} {g : X → ℝ} (hs : smoothLimitOn D G g)
    (hc : IsCompact K) (hk : K ⊆ D) :
    TendstoUniformlyOn G g atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ((hs.2 K hc hk).2 0) ε he] with j hj
  simpa only [dist_iteratedFDerivWithin_zero] using hj

lemma joint_values {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D K : Set X} {G : ℕ → X → ℝ} {g : X → ℝ} (hs : smoothLimitOn D G g)
    (hc : IsCompact K) (hk : K ⊆ D) {x : X} (hx : x ∈ K) :
    Tendsto (fun z : ℕ × X => G z.1 z.2) (atTop ×ˢ 𝓝[K] x) (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  have H := Metric.tendstoUniformlyOn_iff.mp (smooth_values hs hc hk) _ hp
  have H' := Metric.tendsto_nhds.mp ((hs.1.continuousOn.mono hk) x hx) _ hp
  filter_upwards [H.prod_mk (H'.and eventually_mem_nhdsWithin)] with z hz
  exact (dist_triangle _ (g z.2) _).trans_lt (by
    rw [dist_comm (G z.1 z.2)]
    exact add_halves ε ▸ add_lt_add (hz.1 z.2 hz.2.2) hz.2.1)

lemma determinant_limit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D K : Set X} {n : ℕ} {G : ℕ → X → Matrix (Fin n) (Fin n) ℝ}
    {g : X → Matrix (Fin n) (Fin n) ℝ}
    (hs : ∀ i j, smoothLimitOn D (fun k z => G k z i j) (fun z => g z i j))
    (hc : IsCompact K) (hk : K ⊆ D) (hp : ∀ x ∈ K, 0 < (g x).det) :
    TendstoUniformlyOn (fun k z => Real.sqrt (G k z).det / Real.sqrt (g z).det)
      (fun _ => 1) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  let L := (atTop : Filter ℕ) ×ˢ 𝓝[K] x
  have h1 : Tendsto (fun z : ℕ × X => G z.1 z.2) L (𝓝 (g x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      joint_values (hs i j) hc hk hx
  have h2 : Tendsto (fun z : ℕ × X => g z.2) L (𝓝 (g x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (((hs i j).1.continuousOn.mono hk) x hx).tendsto.comp tendsto_snd
  have hdet : Continuous (fun m : Matrix (Fin n) (Fin n) ℝ => m.det) :=
    continuous_id.matrix_det
  have hn := (Real.sqrt_pos.mpr (hp x hx)).ne'
  have h := ((hdet.tendsto _).comp h1).sqrt.div ((hdet.tendsto _).comp h2).sqrt hn
  simp only [Function.comp_def,div_self hn] at h
  obtain ⟨a,ha,b,hb,he⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp h ε hε)
  refine ⟨{y | b y},hb,ha.mono fun j hj y hy => ?_⟩
  rw [dist_comm]
  exact he hj hy

lemma patch_limit (U : Volume h) (b : N) (hc : IsCompact K) (hs : K ⊆ (C b).source)
    (g : ℕ → RiemannianMetric M) (φ : ℕ → N → M)
    (hl : ∀ i j, smoothLimitOn (C b).target
      (fun n => pulledCoefficient (φ n) (g n) b i j) (coefficient h b i j)) :
    TendstoUniformlyOn (fun n => ratio h (g n) (φ n)) (fun _ => 1) atTop K ∧
    ∀ᶠ n in atTop, ContinuousOn (ratio h (g n) (φ n)) K := by
  let G := fun n (z : Model N) => Matrix.of fun i j => pulledCoefficient (φ n) (g n) b i j z
  let H := fun (z : Model N) => Matrix.of fun i j => coefficient h b i j z
  let S := C b '' K
  have cs : IsCompact S := hc.image_of_continuousOn ((continuousOn_extChartAt b).mono hs)
  have ht : S ⊆ (C b).target := image_subset_iff.mpr fun _ hy => (C b).map_source (hs hy)
  have he (z) : Real.sqrt (H z).det = weight h b ((C b).symm z) :=
    (weight_eq h b _).symm
  have hp (z) (hz : z ∈ S) : 0 < (H z).det := by
    apply Real.sqrt_pos.mp
    rw [he]
    exact weight_pos U ((C b).map_target (ht hz))
  let R := fun n z => Real.sqrt (G n z).det / Real.sqrt (H z).det
  have er (n) (y) (hy : y ∈ K) : ratio h (g n) (φ n) y = R n (C b y) := by
    rw [ratio_chart U (g n) (φ n) (hs hy)]
    unfold R
    have num (z : Model N) : Real.sqrt (G n z).det =
        root (g n) (φ n ((C b).symm z))
          ((derivMap (φ n) ((C b).symm z)).comp (D b ((C b).symm z)).inverse) := by
      simp only [G,pulledCoefficient,frame_eq,root,ContinuousLinearMap.comp_apply] <;> rfl
    rw [he,num,(C b).left_inv (hs hy)]
  constructor
  · have hd : TendstoUniformlyOn R (fun _ => 1) atTop S :=
      determinant_limit (G := G) (g := H) hl cs ht hp
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hd ε hε] with n hn y hy
    rw [er n y hy]
    exact hn _ (mem_image_of_mem _ hy)
  · have hG : ∀ᶠ n in atTop, ∀ i j, ContinuousOn (fun z => G n z i j) S := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      filter_upwards [((hl i j).2 S cs ht).1] with n hn z hz
      exact (hn z hz).continuousWithinAt.mono ht
    have hdet : Continuous (fun A : Matrix (Fin N.dim) (Fin N.dim) ℝ => A.det) :=
      continuous_id.matrix_det
    filter_upwards [hG] with n hn
    have cg : ContinuousOn (G n) S :=
      continuousOn_pi.mpr fun i => continuousOn_pi.mpr (hn i)
    have ch : ContinuousOn H S :=
      continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
        (hl i j).1.continuousOn.mono ht
    have cr : ContinuousOn (R n) S := (hdet.comp_continuousOn cg).sqrt.div
      (hdet.comp_continuousOn ch).sqrt (fun z hz => (Real.sqrt_pos.mpr (hp z hz)).ne')
    exact (cr.comp ((continuousOn_extChartAt b).mono hs) (mapsTo_image _ _)).congr (er n)

lemma slice_limit (U : Volume h) (hc : IsCompact K)
    (g : ℕ → RiemannianMetric M) (φ : ℕ → N → M)
    (hl : ∀ b i j, smoothLimitOn (C b).target
      (fun n => pulledCoefficient (φ n) (g n) b i j) (coefficient h b i j)) :
    TendstoUniformlyOn (fun n => ratio h (g n) (φ n)) (fun _ => 1) atTop K ∧
    ∀ᶠ n in atTop, ContinuousOn (ratio h (g n) (φ n)) K := by
  let J := fun n => ratio h (g n) (φ n)
  refine compact_glue hc (fun A => TendstoUniformlyOn J (fun _ => 1) atTop A ∧
    ∀ᶠ n in atTop, ContinuousOn (J n) A) ?_ ?_ ?_
  · simp [Metric.tendstoUniformlyOn_iff]
  · intro A B ca cb _ _ ha hb _
    constructor
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp ha.1 ε hε,
        Metric.tendstoUniformlyOn_iff.mp hb.1 ε hε] with n hA hB y hy
      exact hy.elim (hA y) (hB y)
    · filter_upwards [ha.2,hb.2] with n hA hB
      exact hA.union_of_isClosed hB ca.isClosed cb.isClosed
  · intro b _
    exact ⟨(C b).source,(isOpen_extChartAt_source b).mem_nhds (mem_extChartAt_source b),
      fun _ _ ca hs => patch_limit U b ca hs g φ (hl b)⟩

theorem jacobians : Specs.IndexGeometry.GEO12.ReducedJacobians.jacobians := by
  intro M g T _ p l _ r _ _ k _ N q h _ hb _ _ E hE W U s hs K hc
  let _ := finite_local (U s)
  obtain ⟨hu,hj⟩ := slice_limit (U s) hc (fun j => k j s) E.map (hE.2.1 s hs)
  refine ⟨hc.measure_ne_top,fun j => ratio (h s) (k j s) (E.map j),hu,hj,?_⟩
  filter_upwards [hj,E.exhausts K hc,E.pointedEmbedding] with j hJ hK he F hF
  have hi : InjOn (E.map j) (E.domain j) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (he.2.2.2.2.2.injective
      (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  apply compact_change hb he.1 (U s) (W j s) hc _ (hi.mono hK) hJ F hF
  intro y hy
  exact (he.2.2.2.1.contMDiffAt ((E.opened j).mem_nhds (hK hy))).mdifferentiableAt (by simp)

end IndexGeometry.GEO12.ReducedJacobians
