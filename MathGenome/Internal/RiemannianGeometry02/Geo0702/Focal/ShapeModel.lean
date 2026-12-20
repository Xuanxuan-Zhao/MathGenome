import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.ShapeModel
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.ModelGeometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Complete
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Normal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.VolumeFirstVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Focal.ShapeModel

open Set Filter Topology
open scoped Topology
open SmoothManifolds.MaximalFlowData SmoothManifolds.ModelData
  SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open P202.MetricData P202.GeodesicData P202.ConnectionData P202.LeviCivitaData
open SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData
open P202.Geometry.VolumeFirstVariation (coordinateCorrection pullback_derivative_vector_chart)
open P202.Geometry.LeviCivita (coordinate_expansion)
open Specs.Geo0702.Immersion.ImmersionData (Geometry NormalFiber ambientBundle)
open Specs.Geo0702.Focal.ShapeModel

universe u

theorem completeUnitRadial : CompleteUnitRadial.{u} := by
  intro d k Q
  letI := Q.topology
  letI := Q.simply_connected
  intro p ν hν
  let w : Phase Q.manifold := ⟨p, ν⟩
  let F := maximalGeodesicFamily Q.connection
  let I := F.interval w
  let q := F.curve w
  have hmax : IsMaximalThrough Q.manifold Q.connection w I q :=
    maximalGeodesicFamily_spec Q.connection w
  have hconn : leviCivitaConnection Q.metric = Q.connection :=
    (leviCivita_exists_unique Q.metric).unique
      (leviCivitaConnection_spec Q.metric) Q.leviCivita
  have hcomplete := (complete_iff_geodesicallyComplete Q.metric).mp Q.complete
  have hI : I.carrier = univ := by
    change P202.HopfRinowData.GeodesicallyComplete Q.manifold
      (leviCivitaConnection Q.metric) at hcomplete
    rw [hconn] at hcomplete
    exact hcomplete w I q hmax
  have hgeod : IsGeodesicOn Q.manifold Q.connection univ q :=
    hI ▸ hmax.2.2.1
  have hunit (t : ℝ) : P202.MetricData.tangentNorm Q.metric (q t).1 (q t).2 = 1 := by
    have ht : t ∈ I.carrier := hI.symm ▸ mem_univ t
    have hspeed := Geo0701.C0105.constant_speed Q.manifold Q.metric Q.connection
      Q.leviCivita I q hmax.2.2.1 0 hmax.1 t ht
    rw [← hspeed, hmax.2.1]
    exact hν
  refine ⟨q, hgeod, hmax.2.1, hunit, ?_⟩
  intro t v hv
  have hpair := P202.Geometry.SmoothMetrics.tangentNorm_sq Q.metric (q t).1 (q t).2
  rw [hunit t, one_pow] at hpair
  rw [Geo0702.ModelGeometry.curvature_formula Q.curvature k Q.leviCivita
    Q.represents Q.constant_sectional, ← hpair, hv, one_smul, zero_smul,
    P202.Geometry.LeviCivita.tangent_sub_as_add, smul_zero, add_zero]

private def graph (n : ℕ) (a : ℝ) (x : Euclidean n) : Euclidean (n + 1) :=
  Fin.snoc x ((a / 2) * ∑ i : Fin n, x i * x i)

private theorem graph_castSucc {n : ℕ} (a : ℝ) (x : Euclidean n) (i : Fin n) :
    graph n a x i.castSucc = x i :=
  Fin.snoc_castSucc ..

private theorem graph_last {n : ℕ} (a : ℝ) (x : Euclidean n) :
    graph n a x (Fin.last n) = (a / 2) * ∑ i : Fin n, x i * x i :=
  Fin.snoc_last ..

private theorem graph_smooth (n : ℕ) (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (graph n a) := by
  apply contDiff_pi.mpr
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [graph_last]
    exact contDiff_const.mul (ContDiff.sum fun i _ => ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i)).mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i)))
  · simp only [graph_castSucc]
    exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

private theorem graph_zero (n : ℕ) (a : ℝ) : graph n a 0 = 0 := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [graph_last]
  · simp [graph_castSucc]

private theorem graph_fderiv (n : ℕ) (a : ℝ) (x v : Euclidean n) :
    fderiv ℝ (graph n a) x v = Fin.snoc v (a * ∑ i : Fin n, x i * v i) := by
  have hd : DifferentiableAt ℝ (graph n a) x :=
    (graph_smooth n a).differentiable (by simp) x
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.snoc_last, ← P202.Geometry.VolumeFirstVariation.fderiv_component_apply _ _ _ hd]
    simp only [graph_last]
    have h := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i : Fin n =>
      fun _ => ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := x)).mul
        ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := x)))).const_mul (a / 2)
    rw [show fderiv ℝ (fun y : Euclidean n => a / 2 * ∑ i, y i * y i) x = _
      from h.fderiv]
    simp only [smul_apply, sum_apply,
      add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [Fin.snoc_castSucc, ← P202.Geometry.VolumeFirstVariation.fderiv_component_apply _ _ _ hd]
    simp only [graph_castSucc]
    exact congrArg (fun L : Euclidean n →L[ℝ] ℝ => L v)
      (ContinuousLinearMap.proj (R := ℝ) i).fderiv

private theorem graph_embedding (n : ℕ) (a : ℝ) : IsEmbedding (graph n a) := by
  have hleft : Function.LeftInverse (fun y : Euclidean (n + 1) => fun i : Fin n => y i.castSucc)
      (graph n a) := by
    intro x
    funext i
    exact graph_castSucc a x i
  exact hleft.isEmbedding (continuous_pi fun i => continuous_apply i.castSucc)
    (graph_smooth n a).continuous

private theorem singletonChart_atlas {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : ModelChart n .euclidean M) (he : e.source = univ) :
    IsContDiffAtlas (⊤ : ℕ∞) ({e} : Set (ModelChart n .euclidean M)) := by
  constructor
  · intro x
    exact ⟨e, rfl, he.symm ▸ mem_univ x⟩
  · intro c hc d hd
    have hce : c = e := mem_singleton_iff.mp hc
    have hde : d = e := mem_singleton_iff.mp hd
    subst c
    subst d
    constructor <;> intro x hx
    all_goals
      refine ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
      intro y hy _
      change y ∈ (e.symm.trans e).source at hy
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact (congrArg Subtype.val (e.right_inv hy.1)).symm

private def chartManifold {n : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] (e : ModelChart n .euclidean M)
    (he : e.source = univ) : SmoothManifold n .euclidean M :=
  ⟨⟨inferInstance, inferInstance, {e}, (singletonChart_atlas e he).1⟩,
    ⟨SmoothManifolds.maximalExtension (⊤ : ℕ∞) {e},
      SmoothManifolds.maximalExtension_isMaximal (singletonChart_atlas e he)⟩⟩

private theorem chartManifold_mem {n : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] (e : ModelChart n .euclidean M)
    (he : e.source = univ) : e ∈ (chartManifold e he).smoothStructure.val :=
  SmoothManifolds.subset_maximalExtension (singletonChart_atlas e he) (mem_singleton e)

/-- In the same charts used to define the graph, its tangent map is its
ordinary Fréchet derivative. The first coordinates show injectivity. -/
private theorem chartGraph_immersion {n : ℕ} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold (n + 1) .euclidean N)
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val) (hcsrc : c.source = univ)
    (e : ModelChart (n + 1) .euclidean N) (he : e ∈ T.smoothStructure.val)
    (a : ℝ) (f : M → N) (hf : Continuous f)
    (hfe : ∀ x, f x ∈ e.source)
    (hgraph : ∀ x, (e (f x)).val = graph n a (c x).val) :
    ∃ i : SmoothImmersion S T f, ∀ x (v : TangentSpace S x),
      let hx : x ∈ c.source := hcsrc.symm ▸ mem_univ x
      (tangentStructure T).fiberCoordinates.equiv e he _ (hfe x) (i.differential x v) =
        Fin.snoc ((tangentStructure S).fiberCoordinates.equiv c hc x hx v)
          (a * ∑ j : Fin n, (c x).val j *
            (tangentStructure S).fiberCoordinates.equiv c hc x hx v j) := by
  have hs : SmoothManifolds.MapData.IsSmoothMap S T f := by
    intro x
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
      S.smoothStructure.property.1 T.smoothStructure.property.1 _ _).mpr
    exact ⟨hf.continuousAt, c, hc, e, he, hcsrc.symm ▸ mem_univ x, hfe x, univ,
      isOpen_univ, mem_univ _, graph n a, (graph_smooth n a).contDiffOn,
      Eventually.of_forall fun y => (hgraph y).symm⟩
  let df := SmoothManifolds.differential S T f hs
  have hdf (x : M) (v : TangentSpace S x) :
      let hx : x ∈ c.source := hcsrc.symm ▸ mem_univ x
      (tangentStructure T).fiberCoordinates.equiv e he _ (hfe x) (df x v) =
        Fin.snoc ((tangentStructure S).fiberCoordinates.equiv c hc x hx v)
          (a * ∑ j : Fin n, (c x).val j *
            (tangentStructure S).fiberCoordinates.equiv c hc x hx v j) := by
    dsimp only
    let hx : x ∈ c.source := hcsrc.symm ▸ mem_univ x
    let E := (tangentStructure S).fiberCoordinates
    let D := (tangentStructure T).fiberCoordinates
    rw [← graph_fderiv]
    exact SmoothManifolds.differential_jacobian S T f hs x (df x)
      (SmoothManifolds.differential_spec S T f hs x) c e hc he hx (hfe x)
      (E.equiv c hc x hx) (D.equiv e he _ (hfe x))
      (E.isCoordinates c hc x hx) (D.isCoordinates e he _ (hfe x)) univ
      (graph n a) isOpen_univ (mem_univ _) (graph_smooth n a).contDiffOn
      (Eventually.of_forall fun y => (hgraph y).symm) v
  refine ⟨⟨hs, df, SmoothManifolds.differential_spec S T f hs, ?_⟩, hdf⟩
  intro x v w hvw
  let hx : x ∈ c.source := hcsrc.symm ▸ mem_univ x
  apply ((tangentStructure S).fiberCoordinates.equiv c hc x hx).injective
  funext j
  have h := congrArg (fun z : TangentSpace T (f x) =>
    (tangentStructure T).fiberCoordinates.equiv e he _ (hfe x) z j.castSucc) hvw
  simpa only [hdf, Fin.snoc_castSucc] using h

private theorem graphPatch {n : ℕ} {N : Type u} [TopologicalSpace N]
    (e : ModelChart (n + 1) .euclidean N) (p : N) (hp : p ∈ e.source)
    (hzero : (e p).val = 0) (a : ℝ) :
    ∃ (M : Type u) (τ : TopologicalSpace M),
      letI := τ
      ∃ (S : SmoothManifold n .euclidean M) (c : ModelChart n .euclidean M)
        (f : M → N) (x : M), c ∈ S.smoothStructure.val ∧ c.source = univ ∧
        f x = p ∧ (c x).val = 0 ∧ IsEmbedding f ∧
        (∀ y, f y ∈ e.source) ∧ (∀ y, (e (f y)).val = graph n a (c y).val) := by
  let H : Euclidean n → ModelSpace (n + 1) .euclidean :=
    fun y => ⟨graph n a y, mem_univ _⟩
  have hH : IsEmbedding H := by
    apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    exact graph_embedding n a
  let h : ULift.{u} (Euclidean n) ≃ₜ Euclidean n := Homeomorph.ulift
  let U : Set (ULift.{u} (Euclidean n)) := (H ∘ h) ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage (hH.continuous.comp h.continuous)
  have hHp : H 0 = e p := Subtype.ext (by simpa only [H, graph_zero] using hzero.symm)
  let x : U := ⟨ULift.up 0, show H 0 ∈ e.target by rw [hHp]; exact e.map_source hp⟩
  letI : Nonempty U := ⟨x⟩
  let liftChart : ULift.{u} (Euclidean n) ≃ₜ ModelSpace n .euclidean :=
    h.trans (Homeomorph.Set.univ (Euclidean n)).symm
  let c : ModelChart n .euclidean U :=
    (⟨U, hU⟩ : TopologicalSpace.Opens _).openPartialHomeomorphSubtypeCoe
      (inferInstance : Nonempty U) |>.transHomeomorph liftChart
  have hc : c.source = univ := by simp [c, OpenPartialHomeomorph.transHomeomorph]
  let H' : U → e.target := fun y => ⟨H (h y.val), y.property⟩
  have hH' : IsEmbedding H' :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
      (hH.comp (h.isEmbedding.comp IsEmbedding.subtypeVal))
  let f : U → N := fun y => e.symm (H' y).val
  have hf : IsEmbedding f := e.symm.toPartialHomeomorph.isEmbedding_restrict.comp hH'
  refine ⟨U, inferInstance, chartManifold c hc, c, f, x, chartManifold_mem c hc, hc,
    ?_, rfl, hf, fun y => e.map_target (H' y).property, ?_⟩
  · change e.symm (H 0) = p
    rw [hHp, e.left_inv hp]
  · intro y
    exact congrArg Subtype.val (e.right_inv (H' y).property)

private theorem coordinateCorrection_zero {n : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold n .euclidean N} (K : Connection (tangentBundle T))
    (d : TangentIndex T) (p : (tangentBundle T).baseSet d)
    (hΓ : ∀ k i j, christoffel K d p k i j = 0)
    (v w : TangentSpace T p.val) :
    coordinateCorrection K d p.val p.property v w = 0 := by
  have hpoint (j : Fin n) : pointDerivative K (coordinateVector d j) p.val v = 0 := by
    let D := (tangentBundle T).fiberCoordinates d p.val p.property
    apply D.injective
    rw [map_zero]
    funext k
    rw [Pi.zero_apply, ← P202.Geometry.VolumeFirstVariation.connectionForm_coordinate_frame]
    conv_lhs => rw [← coordinate_expansion d p.val p.property v]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    change _ • christoffel K d p k i j = _
    rw [hΓ, smul_zero]
  simp [coordinateCorrection, hpoint]

private theorem pairing_of_metricMatrix {n : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold n .euclidean N} (h : RiemannianMetric T)
    (d : TangentIndex T) (p : (tangentBundle T).baseSet d)
    (hδ : ∀ i j, metricMatrix h d p.val i j = if i = j then 1 else 0)
    (v w : TangentSpace T p.val) :
    let D := (tangentBundle T).fiberCoordinates d p.val p.property
    pairing h p.val v w = ∑ j : Fin n, D v j * D w j := by
  classical
  dsimp only
  conv_lhs => rw [← coordinate_expansion d p.val p.property v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  conv_lhs => rw [← coordinate_expansion d p.val p.property w]
  simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ i : Fin n, _ * metricMatrix h d p.val j i) = _
  simp [hδ, mul_ite]

private theorem localConstantCoordinates {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (c : TangentIndex S)
    (p : (tangentBundle S).baseSet c) (w : Euclidean n) :
    ∃ Y : Field S, ∀ᶠ q in 𝓝 p.val, ∃ hq : q ∈ (tangentBundle S).baseSet c,
      (tangentBundle S).fiberCoordinates c q hq (Y.val q) = w := by
  let B := tangentBundle S
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame B c
  let U := B.baseSet c
  have hU : IsOpen U := by
    change IsOpen (B.baseSet c)
    rw [← B.trivialization_baseSet c]
    exact (B.trivialization c).open_baseSet
  let s : (q : U) → TangentSpace S q.val := fun q => (b.basis q).equivFun.symm w
  have hs : ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      B.totalManifold.smoothStructure.val
      (fun q => (⟨q.val, s q⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S))) := by
    apply (SmoothManifolds.Frames.smooth_section_iff_coefficients B U hU b s).mpr
    intro j
    have heq : (fun q : U => coefficients b s q j) = fun _ => w j := by
      funext q
      change (b.basis q).equivFun ((b.basis q).equivFun.symm w) j = w j
      rw [LinearEquiv.apply_symm_apply]
    rw [heq]
    exact fun q => ⟨continuousAt_const, fun _ _ _ =>
      ⟨univ, isOpen_univ, mem_univ _, fun _ => w j, contDiffOn_const,
        Eventually.of_forall fun _ => rfl⟩⟩
  obtain ⟨Y, hY⟩ := P202.Geometry.ConnectionForms.exists_section_representative B U hU
    (SmoothManifolds.SectionExtension.totalSection s)
    (SmoothManifolds.SectionExtension.totalSection_smooth B hU s hs) p.val p.property
  refine ⟨Y, ?_⟩
  filter_upwards [hY, hU.mem_nhds p.property] with q he hq
  refine ⟨hq, ?_⟩
  rw [he, SmoothManifolds.SectionExtension.totalSection_of_mem s q hq,
    ← P202.Geometry.LeviCivita.trivializationFrame_coordinates c ⟨q, hq⟩]
  exact LinearEquiv.apply_symm_apply _ _

private theorem graphSlope_smooth {n : ℕ} (a : ℝ) (w : Euclidean n) (j : Fin (n + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : Euclidean n =>
      Fin.snoc (α := fun _ => ℝ) w (a * ∑ i : Fin n, u i * w i) j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]
    fun_prop
  · simp only [Fin.snoc_castSucc]
    exact contDiff_const

private theorem graphSlope_fderiv {n : ℕ} (a : ℝ) (y v w : Euclidean n) :
    (fun j : Fin (n + 1) => fderiv ℝ (fun u : Euclidean n =>
      Fin.snoc (α := fun _ => ℝ) w (a * ∑ i : Fin n, u i * w i) j) y v) =
      (a * ∑ i : Fin n, v i * w i) • Pi.single (Fin.last n) 1 := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    have h := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i : Fin n =>
      fun _ => ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := y)).mul_const
        (w i))).const_mul a
    rw [show fderiv ℝ (fun u : Euclidean n => a * ∑ i, u i * w i) y = _ from h.fderiv]
    simp [smul_apply, sum_apply, mul_comm]
  · have hi : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
    simp [Fin.snoc_castSucc, hi]

private theorem graphShape {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold (n + 1) .euclidean N}
    {f : M → N} (i : SmoothImmersion S T f) {g : RiemannianMetric S} {h : RiemannianMetric T}
    (G : Geometry i g h) (x : M) (a : ℝ)
    (c : TangentIndex S) (d : TangentIndex T) (hxc : x ∈ (tangentBundle S).baseSet c)
    (hyc : ∀ y : M, y ∈ c.val.source) (hyd : ∀ y : M, f y ∈ d.val.source)
    (hxd : f x ∈ (tangentBundle T).baseSet d)
    (hzero : (c.val x).val = 0)
    (hδ : ∀ j l, metricMatrix h d (f x) j l = if j = l then 1 else 0)
    (hΓ : ∀ j k l, christoffel G.ambientLeviCivita d ⟨f x, hxd⟩ j k l = 0)
    (hi : ∀ y (v : TangentSpace S y),
      let ycoord := (tangentStructure S).fiberCoordinates.equiv c.val c.property y (hyc y) v
      (tangentStructure T).fiberCoordinates.equiv d.val d.property _ (hyd y)
        (i.differential y v) =
        Fin.snoc ycoord (a * ∑ j : Fin n, (c.val y).val j * ycoord j)) :
    ∃ ν : NormalFiber i G.ambientMetric x, tangentNorm h (f x) ν.val = 1 ∧
      ∀ v : TangentSpace S x, G.shape x ν v = a • v := by
  classical
  letI := (ambientBundle i).space.topology
  letI := (Specs.Geo0702.Immersion.ImmersionData.normalSpace
    i G.ambientMetric G.splitting).topology
  let D := (tangentBundle T).fiberCoordinates d (f x) hxd
  let E := (tangentStructure S).fiberCoordinates.equiv c.val c.property x (hyc x)
  let en : Euclidean (n + 1) := Pi.single (Fin.last n) 1
  let ξ := D.symm en
  have hcoord (y : M) (v : TangentSpace S y) :
      ∀ (hy : f y ∈ (tangentBundle T).baseSet d),
        (tangentBundle T).fiberCoordinates d (f y) hy (i.differential y v) =
          let ycoord := (tangentStructure S).fiberCoordinates.equiv c.val c.property y (hyc y) v
          Fin.snoc ycoord (a * ∑ j : Fin n, (c.val y).val j * ycoord j) := by
    intro hy
    rw [SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply,
      (tangentRealization T).coordinates d (f y) (hyd y)]
    exact hi y v
  have hatx (v : TangentSpace S x) : D (i.differential x v) = Fin.snoc (E v) 0 := by
    rw [hcoord x v hxd]
    simp [E, hzero]
  have hpair := pairing_of_metricMatrix h d ⟨f x, hxd⟩ hδ
  have hξ (z : TangentSpace T (f x)) : pairing h (f x) z ξ = D z (Fin.last n) := by
    rw [hpair]
    change (∑ j, D z j * D (D.symm en) j) = _
    simp [en, Pi.single_apply, mul_ite]
  let ν : NormalFiber i G.ambientMetric x := ⟨ξ, by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    rintro _ ⟨v, rfl⟩
    rw [G.ambientForm]
    change pairing h (f x) (i.differential x v) ξ = _
    rw [hξ, hatx, Fin.snoc_last]⟩
  have hn : tangentNorm h (f x) ν.val = 1 := by
    change Real.sqrt (pairing h (f x) ξ ξ) = 1
    rw [hξ, show D ξ = en from D.apply_symm_apply en]
    simp [en]
  refine ⟨ν, hn, ?_⟩
  intro v
  apply P202.Geometry.LeviCivita.pairing_ext g x
  intro W
  let w := E (W.val x)
  obtain ⟨Y, hY⟩ := localConstantCoordinates c ⟨x, hxc⟩ w
  have hYcoords : ∀ᶠ y in 𝓝 x,
      (tangentStructure S).fiberCoordinates.equiv c.val c.property y (hyc y) (Y.val y) = w := by
    filter_upwards [hY] with y hy
    obtain ⟨hyy, heq⟩ := hy
    rw [← (tangentRealization S).coordinates c y (hyc y)]
    exact (SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply
      (tangentBundle S) c y hyy _).symm.trans heq
  have hYx : Y.val x = W.val x := E.injective hYcoords.self_of_nhds
  obtain ⟨X, hXx⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) x v
  obtain ⟨V, hV, hproj⟩ := G.secondFundamental_eq_projection X Y
  let slope (j : Fin (n + 1)) (z : Euclidean n) := Fin.snoc (α := fun _ => ℝ) w
    (a * ∑ l : Fin n, z l * w l) j
  have hVrep (j : Fin (n + 1)) :
      (fun y => slope j (c.val y).val) =ᶠ[𝓝 x]
        totalize (fun y : f ⁻¹' (tangentBundle T).baseSet d =>
          ((SmoothManifolds.ConstantRankBundles.trivializationFrame (tangentBundle T) d).basis
            ⟨f y.val, y.property⟩).equivFun (V.val y.val) j) := by
    filter_upwards [hYcoords] with y hYy
    have hdy : f y ∈ (tangentBundle T).baseSet d :=
      (tangentRealization T).baseSet d ▸ hyd y
    rw [totalize_of_mem _ y hdy, P202.Geometry.LeviCivita.trivializationFrame_coordinates,
      hV, hcoord y _ hdy, hYy]
  have hD := pullback_derivative_vector_chart f i.smooth G.ambientLeviCivita (ambientBundle i)
    G.ambientConnection G.isPullback d V x hxd c.val c.property (hyc x)
    univ isOpen_univ (mem_univ _) slope (fun j => (graphSlope_smooth a w j).contDiffOn)
    hVrep v
  rw [coordinateCorrection_zero _ d ⟨f x, hxd⟩ hΓ, add_zero,
    graphSlope_fderiv a (c.val x).val (E v) w, map_smul] at hD
  have hD' : (G.ambientConnection.cov X V).val x =
      (a * ∑ j : Fin n, E v j * w j) • ξ := by
    rw [← P202.Geometry.ConnectionForms.pointDerivative_global, hXx]
    exact hD
  rw [G.shape_pairing, ← hXx, ← hYx, hproj x, hD', map_smul]
  rw [LinearMap.BilinForm.smul_left, G.normalForm]
  have hprojν : Specs.Geo0702.Immersion.ImmersionData.normalProjection i G.ambientMetric
      G.splitting x ξ = ν :=
    P202.Geometry.GaussWeingarten.normalProjection_normal i (ambientBundle i)
      G.ambientMetric G.splitting x ν
  rw [hprojν]
  change (a * ∑ j : Fin n, E v j * w j) * pairing h (f x) ξ ξ =
    pairing g x (a • X.val x) (Y.val x)
  rw [hξ, show D ξ = en from D.apply_symm_apply en]
  simp only [en, Pi.single_eq_same, mul_one, hXx, hYx, LinearMap.BilinForm.smul_left]
  rw [← G.isometric, hpair, hatx, hatx, Fin.sum_univ_castSucc]
  simp [w]

theorem localScalarShape : LocalScalarShape.{u} := by
  intro d k Q hd
  letI := Q.topology
  intro a p
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨r, U, E, e, hE, he, _⟩ := normalBall_exists Q.metric p
  obtain ⟨M, τ, S, c, f, x, hc, hcsrc, hfx, hzero, hf, hfe, hfgraph⟩ :=
    graphPatch e p he.2.2.1 he.2.2.2.1 a
  letI := τ
  subst p
  obtain ⟨i, hi⟩ := chartGraph_immersion S Q.manifold c hc hcsrc e he.2.1 a f
    hf.continuous hfe hfgraph
  let g := Geo0702.Immersion.ImmersionData.inducedMetric i Q.metric
  let G := Geo0702.Immersion.ImmersionData.immersionGeometry i Q.metric
  let c' : TangentIndex S := ⟨c, hc⟩
  let e' : TangentIndex Q.manifold := ⟨e, he.2.1⟩
  have hxc : x ∈ (tangentBundle S).baseSet c' := by
    rw [(tangentRealization S).baseSet c']
    exact hcsrc.symm ▸ mem_univ x
  have hxd : f x ∈ (tangentBundle Q.manifold).baseSet e' :=
    (tangentRealization Q.manifold).baseSet e' ▸ hfe x
  have hδ := P202.Geometry.ExponentialNormalCoordinates.normal_chart_metric
    (leviCivitaConnection Q.metric) (riemannianGeodesicFamily Q.metric)
    (riemannianGeodesicFamily_spec Q.metric) Q.metric (f x) E hE r e he
  have hΓ := P202.Geometry.ExponentialNormalCoordinates.normal_chart_christoffel
    (leviCivitaConnection Q.metric) (riemannianGeodesicFamily Q.metric)
    (riemannianGeodesicFamily_spec Q.metric) Q.metric (leviCivitaConnection_spec Q.metric)
    (f x) E r e he
  have hK : leviCivitaConnection Q.metric = G.ambientLeviCivita :=
    P202.Geometry.LeviCivita.uniqueness Q.metric _ _
      (leviCivitaConnection_spec Q.metric) G.isAmbientLeviCivita
  dsimp only at hΓ
  rw [hK] at hΓ
  obtain ⟨ν, hν, hshape⟩ := graphShape i (g := g) G x a c' e' hxc
    (fun y => hcsrc.symm ▸ mem_univ y) hfe hxd hzero hδ hΓ hi
  exact ⟨M, τ, S, f, i, g, G, x, ν, hf, rfl, hν, hshape⟩

end Geo0702.Focal.ShapeModel
