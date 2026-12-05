import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.AbstractTubular
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EuclideanTubular
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.WhitneyProperEmbedding
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InjectiveShrinking
import Batteries.Tactic.OpenPrivate

/-! Normalized tubular neighborhoods of boundaryless embedded submanifolds. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.style.haveILetI false

namespace Geo06.AbstractTubular

open _root_.SmoothManifolds (ModelKind manifoldContDiff_comp manifoldContDiffAt_congr
  manifoldContDiffAt_comp manifoldContDiff_of_le transportAtlas_maps mem_transportedChart_source
  standardEuclidean_exists mem_modelFace_iff_not_mem_interior)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.EmbeddedData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.FiniteRegularityData _root_.SmoothManifolds.GoodProjectionData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.ConstantRankData
  _root_.SmoothManifolds.TubularLocalGeometry
open Specs.Geo06.ManifoldMapClasses (IsSmoothEmbeddingValue)
open Specs.Geo06.TubularParametrizations Specs.Geo06.AbstractTubular
open Bundle Set Filter Topology
open scoped Topology ContDiff

universe u v

open private transportManifold from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
open private uniform_isMixedContDiffAtlas uniform_contDiffAt_iff contDiffAtlas_one
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction

private theorem exists_retraction
    {n : ℕ} {b : ModelKind} {M : Type u} [TopologicalSpace M]
    (A : SmoothManifold n b M) (hA : intrinsicBoundary A = ∅) :
    ∃ (j : M → Euclidean (2 * n + 1))
      (R : SmoothManifold (2 * n + 1) .euclidean (Euclidean (2 * n + 1)))
      (W : Set (Euclidean (2 * n + 1))) (hW : IsOpen W) (r : W → M),
      IsSmoothEuclidean A j ∧ euclideanChart (2 * n + 1) ∈ R.smoothStructure.val ∧
      range j ⊆ W ∧
      ManifoldSmooth (openSubsetAtlas R.smoothStructure.val W hW) A.smoothStructure.val r ∧
      ∀ x (hx : j x ∈ W), r ⟨j x, hx⟩ = x := by
  obtain ⟨j, hj, _⟩ := WhitneyProperEmbedding.exists_proper_embedding A
  obtain ⟨H, hH⟩ := hj.1.2.2
  have h1 : (1 : ℕ∞) ≤ ⊤ := le_top
  have hE := (WhitneyProjectionDirections.euclidean_immersion_iff_manifold
    A.smoothStructure.property.1 h1).mpr ⟨hj.2, hj.1.1⟩
  have hcoords := (WhitneyProjectionDirections.euclidean_immersion_iff h1).mp hE
  have hj' : IsEuclideanImmersion A j :=
    ⟨hcoords.1, fun c hc x hx => hcoords.2 x c hc hx⟩
  let Q := transportManifold A H
  have hQ : intrinsicBoundary Q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨_, ⟨c, hc, rfl⟩, hy, hface⟩
    have hx := (mem_transportedChart_source H c y).mp hy
    have hb : H.symm y ∈ intrinsicBoundary A := ⟨c, hc, hx, hface⟩
    simp only [hA, mem_empty_iff_false] at hb
  have hval : (fun y : range j => j (H.symm y)) = Subtype.val := by
    funext y
    rw [← hH, H.apply_symm_apply]
  have hInc := euclideanImmersion_transport A H j hj'
  rw [hval] at hInc
  obtain ⟨R, hR⟩ := standardEuclidean_exists (2 * n + 1)
  have hsm := smoothEuclidean_to_smoothMap Q Subtype.val R hR hInc.1
  have hsm₁ := manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ h1 hsm
  have himm : Specs.Geo06.ManifoldMapClasses.IsImmersionValue Q.smoothStructure.val
      R.smoothStructure.val (Subtype.val : range j → Euclidean (2 * n + 1)) := by
    intro y
    obtain ⟨c, hc, hy⟩ := Q.smoothStructure.property.1.1 y
    exact ((Geo06.ManifoldMapClasses.chart_invariants
      (contDiffAtlas_one h1 Q.smoothStructure.property.1)
      (contDiffAtlas_one h1 R.smoothStructure.property.1)
      Subtype.val y (hsm₁ y) c (euclideanChart (2 * n + 1)) hc hR hy (mem_univ _)).2.1).mpr
      (hInc.2 c hc y hy)
  have hEmb : IsSmoothEmbeddingValue Q R Subtype.val :=
    ⟨⟨himm, Subtype.val_injective, IsEmbedding.subtypeVal.toHomeomorph, fun _ => rfl⟩, hsm⟩
  obtain ⟨_, _, _, N, _, _, τ, _, ⟨r, hr, _, hrzero⟩, _⟩ :=
    EuclideanTubular.euclidean_tubular Q R hR hQ hEmb
  letI := normalTopology N
  let W := τ.tube.target
  have hjW : range j ⊆ W := by
    intro y hy
    let p : range j := ⟨y, hy⟩
    change p.val ∈ τ.tube.target
    rw [← τ.tube.zero_eq p]
    exact τ.tube.bijOn.mapsTo (τ.tube.zero_mem p)
  have hback := (transportAtlas_maps (⊤ : ℕ∞) A.smoothStructure.val H
    A.smoothStructure.property.1).2
  refine ⟨j, R, W, τ.tube.open_target, H.symm ∘ r, hj'.1, hR, hjW, ?_, ?_⟩
  · exact manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ Q.smoothStructure.property.1.1
      r H.symm hr hback
  · intro x hx
    have he : (⟨j x, hx⟩ : W) = ⟨(H x).val, (hH x).symm ▸ hx⟩ :=
      Subtype.ext (hH x).symm
    rw [Function.comp_apply, he, hrzero, H.symm_apply_apply]

private theorem local_inverse_on_open
    {m n : ℕ} {a b : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold n b Y)
    (f : X → Y) (U : Set X) (hU : IsOpen U)
    (hf : ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val f U)
    (p : X) (hpU : p ∈ U)
    (c : ModelChart m a X) (d : ModelChart n b Y)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (hp : p ∈ c.source) (hfp : f p ∈ d.source)
    (hci : (c p).val ∈ interior (modelSet m a))
    (hdi : (d (f p)).val ∈ interior (modelSet n b))
    (hbij : Function.Bijective (chartDerivative c d f p)) :
    ∃ e : OpenPartialHomeomorph X Y,
      p ∈ e.source ∧ e.source ⊆ U ∧ EqOn e f e.source ∧
      ManifoldSmoothOn T.smoothStructure.val S.smoothStructure.val e.symm e.target := by
  let pU : U := ⟨p, hpU⟩
  let inc := (⟨U, hU⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe ⟨pU⟩
  let cU := c.subtypeRestr (s := ⟨U, hU⟩) ⟨pU⟩
  let C := openSubsetAtlas S.smoothStructure.val U hU
  have hC := _root_.SmoothManifolds.openSubsetAtlas_isContDiffAtlas
    (⊤ : ℕ∞) _ S.smoothStructure.property.1 U hU
  have hcU : cU ∈ C := ⟨⟨pU⟩, c, hc, rfl⟩
  have hpU' : pU ∈ cU.source := by
    simpa only [cU, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp
  have hfr : ManifoldSmooth C T.smoothStructure.val (fun x : U => f x.val) :=
    (Geo06.ManifoldMaps.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ f U hU).mp hf
  have hder : chartDerivative cU d (fun x : U => f x.val) pU = chartDerivative c d f p := by
    obtain ⟨F, hF, heq⟩ := _root_.SmoothManifolds.FiniteRegularity.chartDerivative_exists
      (⊤ : ℕ∞) (by simp) c d f p ((hf p hpU).2 c hc d hd hp hfp)
    exact _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq cU _ pU hpU' _
      ⟨F, hF, heq.comp_tendsto continuousAt_subtype_val⟩
  obtain ⟨j, hpj, _, _, _, hj, _, hinv⟩ :=
    Geo06.InteriorInverseFunction.mixed_interior_inverse (⊤ : ℕ∞) (by simp)
      (uniform_isMixedContDiffAtlas hC) (uniform_isMixedContDiffAtlas T.smoothStructure.property.1)
      (fun x : U => f x.val) (fun x => uniform_contDiffAt_iff.mp (hfr x))
      pU ⟨a, cU⟩ ⟨b, d⟩ ⟨cU, hcU, rfl⟩ ⟨d, hd, rfl⟩ hpU' hfp hci hdi (hder ▸ hbij)
  let e := inc.symm.trans j
  have hincU : inc.target = U := by
    simp only [inc, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    rfl
  have hincp : inc.symm p = pU := inc.left_inv (mem_univ pU)
  refine ⟨e, ?_, fun _ hx => hincU ▸ hx.1, ?_, ?_⟩
  · change p ∈ inc.target ∧ inc.symm p ∈ j.source
    exact ⟨hincU.symm ▸ hpU, hincp.symm ▸ hpj⟩
  · intro x hx
    exact (hj hx.2).trans (congrArg f (inc.right_inv hx.1))
  · intro y hy
    have hy' : y ∈ j.target := hy.1
    have hs : ManifoldSmoothAt T.smoothStructure.val C j.symm y :=
      uniform_contDiffAt_iff.mpr (hinv y hy')
    have hco := _root_.SmoothManifolds.BundleTubularGlobalization.smoothAt_domRestrict hU
      ((_root_.SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _
        S.smoothStructure.property.1) (j.symm y).val)
    exact manifoldContDiffAt_comp hC.1 hs hco

private theorem chart_point_interior
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (hS : intrinsicBoundary S = ∅)
    {c : ModelChart n a M} (hc : c ∈ S.smoothStructure.val) {p : M} (hp : p ∈ c.source) :
    (c p).val ∈ interior (modelSet n a) := by
  by_contra h
  have hb : p ∈ intrinsicBoundary S := ⟨c, hc, hp, (mem_modelFace_iff_not_mem_interior _).mpr h⟩
  simp only [hS, mem_empty_iff_false] at hb

/-- A Euclidean representative of the retraction has a derivative that
takes the embedded tangent vectors back to their given chart coordinates. -/
private theorem retraction_chart
    {n q : ℕ} {b : ModelKind} {M : Type u} [TopologicalSpace M]
    (A : SmoothManifold n b M) (j : M → Euclidean q) (hj : IsSmoothEuclidean A j)
    (R : SmoothManifold q .euclidean (Euclidean q))
    (hR : euclideanChart q ∈ R.smoothStructure.val)
    (W : Set (Euclidean q)) (hW : IsOpen W) (r : W → M) (hjW : range j ⊆ W)
    (hr : ManifoldSmooth (openSubsetAtlas R.smoothStructure.val W hW) A.smoothStructure.val r)
    (hrj : ∀ x (hx : j x ∈ W), r ⟨j x, hx⟩ = x)
    (p : M) (d : ModelChart n b M) (hd : d ∈ A.smoothStructure.val) (hp : p ∈ d.source) :
    ∃ (H : Euclidean q → Euclidean n) (J : Euclidean q →L[ℝ] Euclidean n),
      HasFDerivAt H J (j p) ∧
      (fun y : W => H y.val) =ᶠ[𝓝 (⟨j p, hjW ⟨p, rfl⟩⟩ : W)]
        (fun y => (d (r y)).val) ∧
      J.comp (coordinateDerivative d j p) = ContinuousLinearMap.id ℝ (Euclidean n) := by
  let jp : W := ⟨j p, hjW ⟨p, rfl⟩⟩
  let e := (euclideanChart q).subtypeRestr (s := ⟨W, hW⟩) ⟨jp⟩
  have he : e ∈ openSubsetAtlas R.smoothStructure.val W hW :=
    ⟨⟨jp⟩, euclideanChart q, hR, rfl⟩
  have hje : jp ∈ e.source := by
    simp only [e, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]
    exact mem_univ _
  obtain ⟨U, hU, hjU, H, hH, heq⟩ := (hr jp).2 e he d hd hje (by simpa [jp, hrj] using hp)
  have hHD := ((hH.contDiffAt (hU.mem_nhds hjU)).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt H (fderiv ℝ H (j p)) (j p) at hHD
  let jW (x : M) : W := ⟨j x, hjW ⟨x, rfl⟩⟩
  have hjWcont : ContinuousAt jW p := IsInducing.subtypeVal.continuousAt_iff.mpr (hj p).1
  have heq' : (fun x => H (j x)) =ᶠ[𝓝 p] fun x => (d x).val := by
    filter_upwards [heq.comp_tendsto hjWcont] with x hx
    change H (j x) = (d (r (jW x))).val at hx
    simpa only [jW, hrj] using hx
  obtain ⟨V, hV, hpV, G, hG, hg⟩ := (hj p).2 d hd hp
  have hGD := ((hG.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)).hasFDerivAt
  have hD := _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq d j p hp _
    ⟨G, hGD, hg⟩
  have hcomp : coordinateDerivative d (fun x => (d x).val) p =
      (fderiv ℝ H (j p)).comp (fderiv ℝ G (d p).val) := by
    apply _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq d _ p hp
    refine ⟨H ∘ G, ?_, (hg.fun_comp H).trans heq'⟩
    exact (show HasFDerivAt H (fderiv ℝ H (j p)) (G (d p).val) from
      hg.eq_of_nhds.symm ▸ hHD).comp _ hGD
  exact ⟨H, _, hHD, heq, by rw [hD, ← hcomp]; exact
    _root_.SmoothManifolds.FiniteRegularity.chartDerivative_id d p hp⟩

/-- In a linear bundle chart, the derivatives along the zero section and
along the fiber determine the derivative at a zero vector. -/
private theorem bundle_chart_derivative_at_zero
    {m r q : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold m a P} {ι : Type v} {V : P → Type u}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    [TopologicalSpace (TotalSpace (Euclidean r) V)]
    (B : SmoothVectorBundle S r ι V)
    (F : TotalSpace (Euclidean r) V → Euclidean q) (f : P → Euclidean q)
    (p : P) (k : ι) (hpk : p ∈ B.baseSet k)
    (c : ModelChart m a P) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source)
    (hF : ManifoldContDiffToEuclideanAt (⊤ : ℕ∞)
      B.totalManifold.smoothStructure.val F ⟨p, 0⟩)
    (hz : ∀ x, F ⟨x, 0⟩ = f x)
    (K : Euclidean r →L[ℝ] Euclidean q)
    (hK : HasFDerivAt (fun v => F ⟨p, (B.fiberCoordinates k p hpk).symm v⟩) K 0) :
    let e := bundleChart B.coordinates (B.trivialization k) c
    (coordinateDerivative e F ⟨p, 0⟩).comp B.coordinates.linearEquiv.toContinuousLinearMap =
      (coordinateDerivative c f p).coprod K := by
  intro e
  let E := B.trivialization k
  have heBase : p ∈ E.baseSet := (B.trivialization_baseSet k).symm ▸ hpk
  have he : (⟨p, 0⟩ : TotalSpace (Euclidean r) V) ∈ e.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨heBase, hp⟩
  let C := B.coordinates.linearEquiv.toContinuousLinearMap
  have hzeroChart (x : P) (hx : x ∈ B.baseSet k) : (e ⟨x, 0⟩).val = C ((c x).val, 0) := by
    rw [bundleChart_val B.coordinates E c _ ((B.trivialization_baseSet k).symm ▸ hx)]
    change C ((c x).val, B.fiberCoordinates k x hx 0) = _
    rw [map_zero]
  obtain ⟨U, hU, hpU, G, hG, hg⟩ := hF.2 e (B.chart_mem k c hc) he
  let L := fderiv ℝ G (e ⟨p, 0⟩).val
  have hL : HasFDerivAt G L (e ⟨p, 0⟩).val :=
    ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  rw [_root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e F _ he L ⟨G, hL, hg⟩]
  rw [hzeroChart p hpk] at hL
  let H := C.comp (ContinuousLinearMap.inl ℝ (Euclidean m) (Euclidean r))
  let J := C.comp (ContinuousLinearMap.inr ℝ (Euclidean m) (Euclidean r))
  have hh : coordinateDerivative c f p = L.comp H := by
    apply _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c f p hp
    refine ⟨G ∘ H, hL.comp (c p).val H.hasFDerivAt, ?_⟩
    have hkOpen := B.trivialization_baseSet k ▸ E.open_baseSet
    filter_upwards [hg.comp_tendsto (B.zero_smooth p).1, hkOpen.mem_nhds hpk] with x hxG hxk
    exact (congrArg G (hzeroChart x hxk)).symm.trans (hxG.trans (hz x))
  let γ : Euclidean r → TotalSpace (Euclidean r) V :=
    fun v => ⟨p, (B.fiberCoordinates k p hpk).symm v⟩
  have hγ : Continuous γ :=
    E.continuousOn_symm.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨heBase, mem_univ _⟩)
  have hγ0 : γ 0 = ⟨p, 0⟩ := by simp only [γ, map_zero]
  have hγe (v : Euclidean r) : (e (γ v)).val = C ((c p).val, v) := by
    rw [bundleChart_val B.coordinates E c _ heBase]
    change C ((c p).val, B.fiberCoordinates k p hpk ((B.fiberCoordinates k p hpk).symm v)) = _
    rw [LinearEquiv.apply_symm_apply]
  have hv : L.comp J = K := by
    have ht := hγ.tendsto 0
    rw [hγ0] at ht
    have hEq := hg.comp_tendsto ht
    have hline : HasFDerivAt (fun v : Euclidean r => C ((c p).val, v)) J 0 := by
      convert C.hasFDerivAt.comp (0 : Euclidean r)
        ((hasFDerivAt_const (c p).val (0 : Euclidean r)).prodMk (hasFDerivAt_id 0)) using 1 <;>
        ext v i <;> simp [J]
    have hNear : (fun v => F (γ v)) =ᶠ[𝓝 0] fun v => G (C ((c p).val, v)) := by
      filter_upwards [hEq] with v hv
      exact hv.symm.trans (congrArg G (hγe v))
    exact ((hL.comp 0 hline).congr_of_eventuallyEq hNear).unique hK
  apply ContinuousLinearMap.ext
  rintro ⟨x, v⟩
  have hsum : C (x, v) = H x + J v := by
    change C (x, v) = C (x, 0) + C (0, v)
    rw [← map_add]
    simp
  change L (C (x, v)) = _
  rw [hsum, map_add, ContinuousLinearMap.coprod_apply]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun hh.symm x) (DFunLike.congr_fun hv v)

private theorem tube_from_local_inverses
    {m n r : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} (A : SmoothManifold n b M)
    {ι : Type v} {E : s → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] (B : SmoothVectorBundle S r ι E)
    (F : TotalSpace (Euclidean r) E → M) (V : Set (TotalSpace (Euclidean r) E))
    (hV : IsOpen V) (hF : ManifoldSmoothOn B.totalManifold.smoothStructure.val
      A.smoothStructure.val F V)
    (hinj : InjOn F V) (hz : ∀ p : s, (⟨p, 0⟩ : TotalSpace (Euclidean r) E) ∈ V)
    (hFz : ∀ p : s, F ⟨p, 0⟩ = p.val)
    (hloc : ∀ x ∈ V, ∃ e : OpenPartialHomeomorph (TotalSpace (Euclidean r) E) M,
      x ∈ e.source ∧ EqOn e F e.source ∧
        ManifoldSmoothOn A.smoothStructure.val B.totalManifold.smoothStructure.val e.symm e.target) :
    ∃ θ : Tube B A, θ.source = V ∧ θ.map = F := by
  classical
  let W := F '' V
  have hW : IsOpen W := _root_.SmoothManifolds.BundleTubularGlobalization.open_image_of_local_inverses
    F V (fun x hx => by
      obtain ⟨e, he, hEq, _⟩ := hloc x hx
      exact ⟨e, he, hEq⟩) hV subset_rfl
  let hb : BijOn F V W := ⟨mapsTo_image _ _, hinj, surjOn_image _ _⟩
  let g := (hb.equiv F).symm
  have hg (y : W) : F (g y).val = y.val := congrArg Subtype.val ((hb.equiv F).apply_symm_apply y)
  refine ⟨⟨V, W, hV, hW, F, hb, hF, ?_, hz, hFz⟩, rfl, rfl⟩
  intro y
  obtain ⟨e, hxe, hEq, hSmooth⟩ := hloc (g y).val (g y).property
  have hEy : e (g y).val = y.val := (hEq hxe).trans (hg y)
  have hy : y.val ∈ e.target := hEy ▸ e.map_source hxe
  have hgy : e.symm y.val = (g y).val := hEy ▸ e.left_inv hxe
  have hval : ContinuousAt (Subtype.val : W → M) y := continuous_subtype_val.continuousAt
  have hVnear : ∀ᶠ z : W in 𝓝 y, e.symm z.val ∈ V :=
    ((e.symm.continuousAt hy).comp hval).preimage_mem_nhds
      (hV.mem_nhds (show e.symm y.val ∈ V by rw [hgy]; exact (g y).property))
  apply manifoldContDiffAt_congr
    (_root_.SmoothManifolds.BundleTubularGlobalization.smoothAt_domRestrict hW (hSmooth _ hy))
  filter_upwards [hVnear, hval.preimage_mem_nhds (e.open_target.mem_nhds hy)] with z hzV hzE
  apply hinj hzV (g z).property
  calc
    F (e.symm z.val) = e (e.symm z.val) := (hEq (e.map_target hzE)).symm
    _ = z.val := e.right_inv hzE
    _ = F (g z).val := (hg z).symm

private theorem shrink_near_zero
    {m n r : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} (A : SmoothManifold n b M)
    {ι : Type v} {E : s → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] (B : SmoothVectorBundle S r ι E)
    (F : TotalSpace (Euclidean r) E → M) (O : Set (TotalSpace (Euclidean r) E))
    (hO : IsOpen O) (hFO : ManifoldSmoothOn B.totalManifold.smoothStructure.val
      A.smoothStructure.val F O)
    (hzO : ∀ p : s, (⟨p, 0⟩ : TotalSpace (Euclidean r) E) ∈ O)
    (hzF : ∀ p : s, F ⟨p, 0⟩ = p.val)
    (hs : IsLocallyClosed s)
    (hloc : ∀ x ∈ O, ∃ e : OpenPartialHomeomorph (TotalSpace (Euclidean r) E) M,
      x ∈ e.source ∧ EqOn e F e.source) :
    ∃ V : Set (TotalSpace (Euclidean r) E), IsOpen V ∧ V ⊆ O ∧
      (∀ p : s, (⟨p, 0⟩ : TotalSpace (Euclidean r) E) ∈ V) ∧ InjOn F V := by
  let z (p : s) : O := ⟨⟨p, 0⟩, hzO p⟩
  let f (x : O) := F x.val
  have hz : IsEmbedding z := Function.LeftInverse.isEmbedding (g := z)
    (f := fun x : O => x.val.proj) (fun _ => rfl)
    ((continuous_iff_continuousAt.mpr fun x => (B.projection_smooth x).1).comp continuous_subtype_val)
    ((continuous_iff_continuousAt.mpr fun x => (B.zero_smooth x).1).subtype_mk _)
  have hfz : (fun x : range z => f x.val) = Subtype.val ∘ hz.toHomeomorph.symm := by
    funext x
    obtain ⟨x, p, rfl⟩ := x
    change F ⟨p, 0⟩ = (hz.toHomeomorph.symm (hz.toHomeomorph p)).val
    rw [Homeomorph.symm_apply_apply, hzF]
  have himg : f '' range z = s := by
    ext y
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      change F ⟨p, 0⟩ ∈ s
      rw [hzF]
      exact p.property
    · intro hy
      exact ⟨z ⟨y, hy⟩, mem_range_self _, hzF ⟨y, hy⟩⟩
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    ((hFO x.val x.property).1.comp continuousAt_subtype_val)
  obtain ⟨U, hU, hZ, hUi⟩ := InjectiveShrinking.injective_shrinking A.topologicalManifold
    f (range z) hf (hfz.symm ▸ IsEmbedding.subtypeVal.comp hz.toHomeomorph.symm.isEmbedding)
    (himg.symm ▸ hs) (by
      intro x _
      obtain ⟨e, he, hEq⟩ := hloc x.val x.property
      refine ⟨Subtype.val ⁻¹' e.source, e.open_source.preimage continuous_subtype_val, he, ?_⟩
      intro x₁ hx₁ x₂ hx₂ h
      exact Subtype.ext (e.injOn hx₁ hx₂ ((hEq hx₁).trans (h.trans (hEq hx₂).symm))))
  refine ⟨Subtype.val '' U, hO.isOpenMap_subtype_val U hU, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · intro p
    exact ⟨z p, hZ (mem_range_self _), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    exact congrArg Subtype.val (hUi hx hy h)

section Normal

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
  {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
  (N : NormalBundle S A Subtype.val)

attribute [local instance] normalTopology

local notation "Z" => NormalTotal N

private theorem exists_normal_lift :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    ∃ t : SmoothBundleMorphism (normalBundle N) N.pullback.space.bundle,
      ∀ p v, normalProjection N p (t.linearMap p v) = v := by
  letI := N.ambientRealization.space.topology
  letI := N.sourceRealization.space.topology
  letI := N.pullback.space.topology
  let d : SmoothBundleMorphism N.sourceRealization.space.bundle N.pullback.space.bundle :=
    ⟨N.differential, N.differential_smooth⟩
  exact quotient_rightInverse N.sourceRealization.space.bundle N.pullback.space.bundle
    d N.injective N.quotient

private theorem lifted_addition_smooth
    (hi : IsSmoothMap S A Subtype.val)
    {q : ℕ} (j : M → Euclidean q) (hj : IsSmoothEuclidean A j)
    (D : (p : M) → TangentSpace A p →ₗ[ℝ] Euclidean q)
    (hD : letI := N.ambientTangent.topology
      IsSmoothEuclidean N.ambientTangent.manifold (fun z => D z.1 z.2)) :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    ∀ t : SmoothBundleMorphism (normalBundle N) N.pullback.space.bundle,
      IsSmoothEuclidean (normalBundle N).totalManifold
        (fun z : Z => j z.proj.val + D z.proj.val (t.linearMap z.proj z.snd)) := by
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  letI := N.ambientTangent.topology
  intro t
  have ht := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    N.pullback.space.bundle.totalManifold.smoothStructure.property.1.1
    _ _ t.smooth N.pullback.canonical_smooth
  have hLift := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    N.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1
    _ _ ht N.ambientRealization.smooth_to_original
  exact smoothEuclidean_add (normalBundle N).totalManifold _ _
    (smoothEuclidean_comp (normalBundle N).totalManifold A _ j
      (manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ S.smoothStructure.property.1.1
        _ Subtype.val (normalBundle N).projection_smooth hi) hj)
    (smoothEuclidean_comp (normalBundle N).totalManifold N.ambientTangent.manifold
      _ _ hLift hD)

private theorem bundle_zero_chart_interior
    (hS : intrinsicBoundary S = ∅)
    (p : s) (k : s) (hpk : p ∈ (normalBundle N).baseSet k)
    (c : ModelChart m a s) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source) :
    let B := normalBundle N
    let e := bundleChart B.coordinates (B.trivialization k) c
    (e (⟨p, 0⟩ : Z)).val ∈ interior
      (modelSet (m + (n - m)) (_root_.SmoothManifolds.ProductData.productKind m a (n - m) .euclidean)) := by
  intro B e
  rw [bundleChart_val B.coordinates (B.trivialization k) c _
    ((B.trivialization_baseSet k).symm ▸ hpk)]
  let L := B.coordinates.linearEquiv.toHomeomorph
  change ((c p).val, (B.trivialization k (⟨p, 0⟩ : Z)).2) ∈ L ⁻¹' interior _
  rw [L.preimage_interior]
  have hpre : L ⁻¹' modelSet _ _ = modelSet m a ×ˢ modelSet (n - m) .euclidean :=
    Set.ext B.coordinates.mem_model
  rw [hpre, interior_prod_eq]
  exact ⟨chart_point_interior S hS hc hp, by simp [_root_.SmoothManifolds.ModelData.modelSet]⟩

private theorem chart_coprod_bijective
    (hi : IsSmoothMap S A Subtype.val)
    (t : (p : s) → NormalFiber N p →ₗ[ℝ] TangentSpace A p.val)
    (ht : ∀ p v, normalProjection N p (t p v) = v)
    (p : s) (k : s) (hpk : p ∈ (normalBundle N).baseSet k)
    (c : ModelChart m a s) (d : ModelChart n b M)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ A.smoothStructure.val)
    (hp : p ∈ c.source) (hpd : p.val ∈ d.source)
    (K : Euclidean (n - m) →L[ℝ] Euclidean n)
    (hK : ∀ v, K v = N.ambientTangent.fiberCoordinates.equiv d hd p.val hpd
      (t p (((normalBundle N).fiberCoordinates k p hpk).symm v))) :
    Function.Bijective ((chartDerivative c d Subtype.val p).coprod K) := by
  let C := N.sourceTangent.fiberCoordinates.equiv c hc p hp
  let E := N.ambientTangent.fiberCoordinates.equiv d hd p.val hpd
  let Q := (normalBundle N).fiberCoordinates k p hpk
  have hsum : Function.Bijective ((N.differential p).coprod (t p)) :=
    @quotient_sum_bijective s (TangentSpace S) (fun p : s => TangentSpace A p.val)
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
      N.differential N.injective t ht p
  have hForm (z : Euclidean m × Euclidean (n - m)) :
      ((chartDerivative c d Subtype.val p).coprod K) z =
        E (((N.differential p).coprod (t p)) (C.symm z.1, Q.symm z.2)) := by
    rw [ContinuousLinearMap.coprod_apply, LinearMap.coprod_apply, map_add, hK]
    have h := _root_.SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative
      S A Subtype.val hi p (N.differential p) (N.isDifferential p) c d hc hd hp hpd C E
      (N.sourceTangent.fiberCoordinates.isCoordinates c hc p hp)
      (N.ambientTangent.fiberCoordinates.isCoordinates d hd p.val hpd) (C.symm z.1)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [← h]
  change Function.Bijective (fun z => ((chartDerivative c d Subtype.val p).coprod K) z)
  rw [show (fun z => ((chartDerivative c d Subtype.val p).coprod K) z) =
      E ∘ (N.differential p).coprod (t p) ∘ (C.symm.prodCongr Q.symm) from funext hForm]
  exact E.bijective.comp (hsum.comp (C.symm.prodCongr Q.symm).bijective)

private theorem normalized_tube_exists
    (hS : intrinsicBoundary S = ∅) (hA : intrinsicBoundary A = ∅)
    (hi : IsSmoothEmbeddingValue S A Subtype.val) :
    ∃ τ : NormalizedTube N, ∀ g : SmoothFiberMetric (normalBundle N),
      ∃ (ε : s → ℝ) (σ : NormalizedTube N),
        _root_.SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val ε ∧
        (∀ p, 0 < ε p) ∧
        σ.tube.source = {z : Z | Real.sqrt (g.form z.proj z.snd z.snd) < ε z.proj} ∧
        σ.tube.source ⊆ τ.tube.source ∧ σ.tube.map = τ.tube.map := by
  classical
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  let B := normalBundle N
  obtain ⟨t, ht⟩ := exists_normal_lift N
  obtain ⟨j, R, W, hW, r, hj, hR, hjW, hr, hrj⟩ := exists_retraction A hA
  obtain ⟨D, hD, hDcoord⟩ := exists_smooth_euclidean_differential A N.ambientTangent j hj
  let add (z : Z) := j z.proj.val + D z.proj.val (t.linearMap z.proj z.snd)
  have hadd := lifted_addition_smooth N hi.2 j hj D hD t
  have haddMap := smoothEuclidean_to_smoothMap B.totalManifold add R hR hadd
  let U := add ⁻¹' W
  have hU : IsOpen U := hW.preimage (continuous_iff_continuousAt.mpr fun z => (hadd z).1)
  let zero (p : s) : Z := ⟨p, 0⟩
  have haddz (p : s) : add (zero p) = j p.val := by simp [add, zero]
  have hzU (p : s) : zero p ∈ U := by
    change add (zero p) ∈ W
    rw [haddz]
    exact hjW (mem_range_self _)
  obtain ⟨F, hF, hEq⟩ := smooth_open_composition_totalization B.totalManifold R A
    add haddMap W hW r hr (fun z => z.proj.val)
  have hFz (p : s) : F (zero p) = p.val := by
    rw [hEq _ (hzU p)]
    exact (congrArg r (Subtype.ext (haddz p))).trans (hrj p.val (hjW (mem_range_self _)))
  have hFiber (p : s) (d : ModelChart n b M) (hd : d ∈ A.smoothStructure.val)
      (hp : p.val ∈ d.source) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
      [FiniteDimensional ℝ K] (L : K →ₗ[ℝ] NormalFiber N p) :
      let E := N.ambientTangent.fiberCoordinates.equiv d hd p.val hp
      HasFDerivAt (fun v => (d (F ⟨p, L v⟩)).val)
        (E.toLinearMap.comp ((t.linearMap p).comp L)).toContinuousLinearMap 0 := by
    intro E
    obtain ⟨H, J, hJ, hH, hleft⟩ := retraction_chart A j hj R hR W hW r hjW hr hrj p.val d hd hp
    have hJD (v : TangentSpace A p.val) : J (D p.val v) = E v := by
      rw [hDcoord p.val d hd hp E (N.ambientTangent.fiberCoordinates.isCoordinates d hd p.val hp)]
      exact DFunLike.congr_fun hleft (E v)
    exact retraction_linear_curve_hasFDerivAt add F (fun y => (d y).val)
      W hW r hEq (fun v => ⟨p, L v⟩) (j p.val) (hjW (mem_range_self _))
      (D p.val) E.toLinearMap ((t.linearMap p).comp L) (fun _ => rfl) H J hJ hH hJD
  have hloc (p : s) : ∃ e : OpenPartialHomeomorph Z M,
      zero p ∈ e.source ∧ e.source ⊆ U ∧ EqOn e F e.source ∧
      ManifoldSmoothOn A.smoothStructure.val B.totalManifold.smoothStructure.val e.symm e.target := by
    obtain ⟨k, hk⟩ := B.covers p
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
    obtain ⟨d, hd, hpd⟩ := A.smoothStructure.property.1.1 p.val
    let e := bundleChart B.coordinates (B.trivialization k) c
    have he : zero p ∈ e.source := (mem_bundleChart_source _ _ _ _).mpr
      ⟨(B.trivialization_baseSet k).symm ▸ hk, hp⟩
    have hFpd : F (zero p) ∈ d.source := hFz p ▸ hpd
    let K := ((N.ambientTangent.fiberCoordinates.equiv d hd p.val hpd).toLinearMap.comp
      ((t.linearMap p).comp (B.fiberCoordinates k p hk).symm.toLinearMap)).toContinuousLinearMap
    have hsplit := bundle_chart_derivative_at_zero B (fun z => (d (F z)).val)
      (fun x => (d x.val).val) p k hk c hc hp
      (smoothAt_target_chart _ _ F (zero p) (hF _ (hzU p)) d hd hFpd)
      (fun x => congrArg (fun y => (d y).val) (hFz x)) K
      (hFiber p d hd hpd (B.fiberCoordinates k p hk).symm.toLinearMap)
    have hBij := chart_coprod_bijective N hi.2 t.linearMap ht p k hk c d hc hd hp hpd K (fun _ => rfl)
    have hDer : Function.Bijective (chartDerivative e d F (zero p)) := by
      apply (B.coordinates.linearEquiv.bijective.of_comp_iff _).mp
      change Function.Bijective ((coordinateDerivative e (fun z => (d (F z)).val) (zero p)).comp
        B.coordinates.linearEquiv.toContinuousLinearMap)
      rw [hsplit]
      exact hBij
    exact local_inverse_on_open B.totalManifold A F U hU hF (zero p) (hzU p)
      e d (B.chart_mem k c hc) hd he hFpd (bundle_zero_chart_interior N hS p k hk c hc hp)
      (chart_point_interior A hA hd hFpd) hDer
  obtain ⟨O, hO, hZO, _, hFO, hOloc⟩ := local_inverse_locus
    B.totalManifold.smoothStructure.val A.smoothStructure.val F U (range zero) hF
    (by rintro _ ⟨p, rfl⟩; exact hloc p)
  have hs : IsLocallyClosed s := by
    have hA' : Specs.Geo06.IntrinsicBoundary.mixedIntrinsicBoundaryValue
        (Specs.Geo06.EmbeddedSubmanifoldSlices.asMixed A.smoothStructure.val) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_, ⟨c, hc, rfl⟩, hx, hf⟩
      have hbd : x ∈ intrinsicBoundary A := ⟨c, hc, hx, hf⟩
      simp only [hA, mem_empty_iff_false] at hbd
    obtain ⟨P, hP, hsp, hcl⟩ := EmbeddedSubmanifoldSlices.locally_closed_image (⊤ : ℕ∞)
      (by simp) S.smoothStructure.property.1 A.smoothStructure.property.1 hA' Subtype.val hi
    have hRange : range (Subtype.val : s → M) = s := Subtype.range_coe
    rw [hRange] at hsp hcl
    exact isLocallyClosed_iff_isLocallyClosedAt.mpr fun x hx =>
      isLocallyClosedAt_iff_exists_isClosed_preimage_val.mpr ⟨P, hP.mem_nhds (hsp hx), hcl⟩
  obtain ⟨V, hV, hVO, hzV, hVi⟩ := shrink_near_zero A B F O hO hFO
    (fun p => hZO (mem_range_self p)) hFz hs (by
      intro x hx
      obtain ⟨e, he, _, hEq, _⟩ := hOloc x hx
      exact ⟨e, he, hEq⟩)
  have makeTube (T : Set Z) (hT : IsOpen T) (hTV : T ⊆ V) (hzT : ∀ p : s, zero p ∈ T) :
      ∃ τ : NormalizedTube N, τ.tube.source = T ∧ τ.tube.map = F := by
    have hTO := hTV.trans hVO
    obtain ⟨θ, hθ, hθF⟩ := tube_from_local_inverses A B F T hT
      (fun x hx => hFO x (hTO hx)) (hVi.mono hTV) hzT hFz (by
        intro x hx
        obtain ⟨e, he, _, hEq, hei⟩ := hOloc x (hTO hx)
        exact ⟨e, he, hEq, hei⟩)
    refine ⟨⟨θ, ?_⟩, hθ, hθF⟩
    intro p v
    obtain ⟨w, hw, _⟩ := TubularParametrizations.verticalImage_existsUnique θ p v
    refine ⟨w, hw, ?_⟩
    obtain ⟨d, hd, hp⟩ := A.smoothStructure.property.1.1 p.val
    let E := N.ambientTangent.fiberCoordinates.equiv d hd p.val hp
    let L : ℝ →ₗ[ℝ] NormalFiber N p := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v
    have hCurve := hFiber p d hd hp L
    have hDeriv : HasDerivWithinAt (fun x => (d ((θ.map ∘ fiberRay p v) x)).val)
        (E (t.linearMap p v)) (curveParameterSet .twoSided) 0 := by
      rw [hθF]
      simpa [L, fiberRay] using hCurve.hasDerivAt.hasDerivWithinAt
    have hwt : w = t.linearMap p v := by
      apply E.injective
      obtain ⟨germs, hGerms, hEval⟩ := N.ambientTangent.fiberCoordinates.isCoordinates d hd p.val hp
      funext i
      rw [hEval]
      have hG : germs i = _root_.SmoothManifolds.coordinateGerm A p.val d hd hp i :=
        Subtype.ext (hGerms i)
      rw [hG]
      exact _root_.SmoothManifolds.curve_coordinate_values A p.val d hd hp .twoSided
        (θ.map ∘ fiberRay p v) w hw _ hDeriv i
    rw [hwt]
    exact ht p v
  obtain ⟨τ, hτV, hτF⟩ := makeTube V hV subset_rfl hzV
  refine ⟨τ, fun g => ?_⟩
  obtain ⟨ε, hε, hεpos, hDisc, hzDisc, hDiscV⟩ :=
    BundleDiscShrinking.exists_smooth_disc_neighborhood g V hV hzV
  obtain ⟨σ, hσ, hσF⟩ := makeTube _ hDisc hDiscV hzDisc
  refine ⟨ε, σ, hε, hεpos, hσ, ?_, hσF.trans hτF.symm⟩
  simpa only [hσ, hτV] using hDiscV

end Normal

theorem abstract_tubular : abstract_tubularType.{u} := by
  intro m n a b M _ s S A hS hA hi
  obtain ⟨N⟩ := TubularParametrizations.normalBundle_exists S A hi
  exact ⟨N, normalized_tube_exists N hS hA hi⟩

end Geo06.AbstractTubular
