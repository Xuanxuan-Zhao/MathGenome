import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCoordinates
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransverseHomotopy
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Boundary
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.Products
import Mathlib.Tactic.FunProp

namespace JointTopology.DCoordinates
open CoordinateContracts SmoothManifolds SmoothManifolds.ProductData
  SmoothManifolds.BoundaryRegularLevels SmoothManifolds.BoundaryRegularLevelData
  SmoothManifolds.BoundaryOrientationData SmoothManifolds.FiniteRegularityData
  Filter Set Topology
noncomputable section
universe u v w

theorem euclidean_conditional : euclideanType := by
  intro n
  let E := (EuclideanSpace.equiv (Fin n) ℝ).symm
  refine ⟨E, fun _ _ => rfl, fun x => EuclideanSpace.real_norm_sq_eq (E x), ?_⟩
  intro x r
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg (E x)),
    EuclideanSpace.real_norm_sq_eq]
  rfl

theorem atlases_conditional : atlasesType.{u,v} :=
  ⟨exists_product_smoothManifold, exists_ordinaryProduct_smoothManifold,
    exists_product_leftBoundaryless, exists_product_rightBoundaryless, productChart_source_apply⟩

open SmoothManifolds.CornerProducts in
theorem corners_conditional : cornersType.{u,v} :=
  ⟨orthant_product_coordinates, ordinary_model_coordinates, ordinary_corner_bridge,
    product_corner_structure, product_projections, product_inclusions, coordinate_tangent_sum,
    transition_derivative, interval_boundary_product⟩

theorem boundary_conditional : boundaryType.{u,v} := by
  intro m a M _ S
  obtain ⟨B,h⟩ := natural_boundary_exists S
  refine ⟨B,h,intrinsicBoundary_euclidean B,?_⟩
  intro n b N _ T f hf
  exact manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ h.1 hf

theorem differential_conditional : differentialType.{u,v} := by
  intro m n a b M N _ _ S T f hf p
  refine ⟨FiniteRegularity.fiberModel_exists ⊤ le_top _ S.smoothStructure.property.1 p, ?_⟩
  intro F G
  obtain ⟨L,hL,hu⟩ := FiniteRegularity.coordinateDifferential_exists ⊤ le_top _ _
    S.smoothStructure.property.1 T.smoothStructure.property.1 f hf p F G
  exact ⟨L, ⟨manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hf p,hL⟩,fun K hK => hu K hK.2⟩

theorem chain_conditional : chainType.{u,v,w} := by
  intro m n l a b k M N P _ _ _ S T R f g hf hg
  have h := manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 _ _ hf hg
  refine ⟨h, ?_⟩
  intro p F G H L K hL hK
  exact ⟨manifoldContDiff_of_le ⊤ 1 _ _ _ le_top h p,
    FiniteRegularity.coordinateDifferential_comp ⊤ le_top _ _ _
      S.smoothStructure.property.1 T.smoothStructure.property.1 R.smoothStructure.property.1
      f g hf hg p F G H L K hL.2 hK.2⟩

theorem face_conditional : faceType.{u} := by
  intro m M _ S B hB p F G
  let groupF := F.group
  let moduleF := F.module
  obtain ⟨L,hL,_⟩ := (differential_conditional B S Subtype.val hB.1 p).2 F G
  have hcharts : ∀ c ∈ S.smoothStructure.val,
      Nonempty {q : boundary S // q.val ∈ c.source} →
      ∃ d ∈ B.smoothStructure.val, IsFaceRestriction S c d := hB.2
  have formula (c) (hc : c ∈ S.smoothStructure.val) (hp : p.val ∈ c.source) (d)
      (hd : d ∈ B.smoothStructure.val) (hface : IsFaceRestriction S c d) (hq : p ∈ d.source)
      (v : Tangent B p) :
      G.coordinates c hc hp (L v) = Fin.snoc (F.coordinates d hd hq v) (0 : ℝ) := by
    rw [hL.2 d c hd hc hq hp, boundary_chartDerivative_inclusion S B c d hface p hc hp,
      snocZero_apply]
  refine ⟨L,hL,?_,?_⟩
  · obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p.val
    obtain ⟨d,hd,hdc⟩ := hcharts c hc ⟨⟨p,hp⟩⟩
    have hq : p ∈ d.source := by rw [hdc.1]; exact hp
    intro x y h
    have e := congrArg (G.coordinates c hc hp) h
    rw [formula c hc hp d hd hdc hq, formula c hc hp d hd hdc hq] at e
    apply (F.coordinates d hd hq).injective
    funext i
    simpa only [Fin.snoc_castSucc] using congrFun e i.castSucc
  · intro c hc hp
    obtain ⟨d,hd,hdc⟩ := hcharts c hc ⟨⟨p,hp⟩⟩
    have hq : p ∈ d.source := by rw [hdc.1]; exact hp
    exact ⟨d,hd,hdc,hq,fun _ _ => formula c hc hp d hd hdc hq⟩

theorem interior_conditional : interiorType.{u} := by
  intro m a M _ S
  have ho := isOpen_manifoldInterior S
  obtain ⟨R,_,he,hi⟩ := exists_openSubset_smoothManifold S _ ho
  have hr : IsInteriorStructure S R := ⟨ho,he,hi⟩
  refine ⟨R,hr,BoundaryOrientations.interior_boundary_empty S R hr,?_⟩
  intro p F G
  let groupF := F.group
  let moduleF := F.module
  let groupG := G.group
  let moduleG := G.module
  obtain ⟨L,hL,_⟩ := (differential_conditional R S Subtype.val hi p).2 F G
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p.val
  let d := c.subtypeRestr (s := ⟨manifoldInterior S, ho⟩) ⟨p⟩
  have hd : d ∈ R.smoothStructure.val := by
    rw [he]
    exact subset_maximalExtension (BoundaryOrientations.openSubsetAtlas_isContDiffAtlas S _ ho)
      ⟨⟨p⟩,c,hc,rfl⟩
  have hq : p ∈ d.source := by
    simpa only [d, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp
  have hj : chartDerivative d c Subtype.val p = ContinuousLinearMap.id ℝ (Euclidean m) :=
    FiniteRegularity.coordinateDerivative_eq d _ p hq _
      ⟨id,hasFDerivAt_id _, Eventually.of_forall fun _ => rfl⟩
  let E := (F.coordinates d hd hq).trans (G.coordinates c hc hp).symm
  refine ⟨E, ?_⟩
  have eq : E.toLinearMap = L := by
    ext v
    apply (G.coordinates c hc hp).injective
    erw [hL.2 d c hd hc hq hp, hj]
    exact (G.coordinates c hc hp).apply_symm_apply _
  rw [eq]
  exact hL

private theorem pull {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
    {i : X → E} {g : X → Euclidean n} {h : Y → X} {y : Y}
    (e : JointExtension i g (h y)) (hh : ContinuousAt h y)
    (j : Y → D) (A : D → E) (ha : ContDiff ℝ (⊤ : ℕ∞) A)
    (eq : ∀ z, A (j z) = i (h z)) : JointExtension j (g ∘ h) y := by
  obtain ⟨U,ho,hx,G,hG,he⟩ := e
  refine ⟨A ⁻¹' U,ho.preimage ha.continuous,?_,G ∘ A,
    hG.comp ha.contDiffOn (fun _ h => h),?_⟩
  · exact show A (j y) ∈ U from (eq y).symm ▸ hx
  · filter_upwards [he.comp_tendsto hh] with z hz
    exact (congrArg G (eq z)).trans hz

theorem time_conditional : timeType.{u,v} := by
  refine ⟨⟨TransverseHomotopy.intervalManifold,TransverseHomotopy.intervalManifold_standard⟩,?_⟩
  intro m n a b M N _ _ S T H h
  constructor
  · intro t x
    have hh : Continuous (fun y : M => (t,y)) := continuous_const.prodMk continuous_id
    refine ⟨(h.1.comp hh).continuousAt,?_⟩
    intro c hc d hd hx hy
    exact pull (h.2 (t,x) c hc d hd hx hy) hh.continuousAt (fun y => (c y).val)
      (fun z => (t.val,z)) (contDiff_const.prodMk contDiff_id) (fun _ => rfl)
  · have hh : Continuous (fun z : unitInterval × M => (unitInterval.symm z.1,z.2)) :=
      (unitInterval.symmHomeomorph.continuous.comp continuous_fst).prodMk continuous_snd
    refine ⟨h.1.comp hh,?_⟩
    intro z c hc d hd hx hy
    exact pull (h := fun z : unitInterval × M => (unitInterval.symm z.1,z.2)) (y := z) (h.2 (unitInterval.symm z.1,z.2) c hc d hd hx hy) hh.continuousAt
      (fun y => (y.1.val,(c y.2).val)) (fun w : ℝ × Euclidean m => (1-w.1,w.2))
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd) (fun _ => rfl)

private theorem linearChart {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (c : ModelChart m a M) (d : ModelChart n b N)
    (f : M → N) (p : M) (hp : p ∈ c.source) (A : Euclidean m →L[ℝ] Euclidean n)
    (e : ∀ y, A (c y).val = (d (f y)).val) :
    ChartContDiffAt ⊤ c d f p ∧ chartDerivative c d f p = A :=
  ⟨⟨univ,isOpen_univ,mem_univ _,A,A.contDiff.contDiffOn,Eventually.of_forall e⟩,
    FiniteRegularity.coordinateDerivative_eq c _ p hp _
      ⟨A,A.hasFDerivAt,Eventually.of_forall e⟩⟩

set_option maxHeartbeats 1000000 in
theorem product_conditional : productType.{u,v,w} := by
  intro m n a b k M N _ _ S T C R hr
  have mem (c) (hc : c ∈ S.smoothStructure.val) (d) (hd : d ∈ T.smoothStructure.val) :
      productChart C c d ∈ R.smoothStructure.val := by
    rw [hr]
    exact subset_maximalExtension (productAtlas_isContDiffAtlas C _ _ _
      S.smoothStructure.property.1 T.smoothStructure.property.1) ⟨c,hc,d,hd,rfl⟩
  let A := (ContinuousLinearMap.fst ℝ (Euclidean m) (Euclidean n)).comp
    C.linearEquiv.symm.toContinuousLinearMap
  let B := (ContinuousLinearMap.snd ℝ (Euclidean m) (Euclidean n)).comp
    C.linearEquiv.symm.toContinuousLinearMap
  have fstChart (c : ModelChart m a M) (d : ModelChart n b N) (p : M × N)
      (hp : p ∈ (productChart C c d).source) :=
    linearChart (productChart C c d) c Prod.fst p hp A (fun y =>
      congrArg Prod.fst (C.linearEquiv.symm_apply_apply ((c y.1).val,(d y.2).val)))
  have sndChart (c : ModelChart m a M) (d : ModelChart n b N) (p : M × N)
      (hp : p ∈ (productChart C c d).source) :=
    linearChart (productChart C c d) d Prod.snd p hp B (fun y =>
      congrArg Prod.snd (C.linearEquiv.symm_apply_apply ((c y.1).val,(d y.2).val)))
  have hf : IsSmooth R S Prod.fst := by
    intro p
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 p.1
    obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 p.2
    have hp : p ∈ (productChart C c d).source := by
      rw [(productChart_source_apply C c d).1]; exact ⟨hx,hy⟩
    exact (manifoldContDiffAt_iff_oneChart _ _ _ R.smoothStructure.property.1
      S.smoothStructure.property.1 _ _).2 ⟨continuous_fst.continuousAt,_,mem c hc d hd,
        c,hc,hp,hx,(fstChart c d p hp).1⟩
  have hg : IsSmooth R T Prod.snd := by
    intro p
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 p.1
    obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 p.2
    have hp : p ∈ (productChart C c d).source := by
      rw [(productChart_source_apply C c d).1]; exact ⟨hx,hy⟩
    exact (manifoldContDiffAt_iff_oneChart _ _ _ R.smoothStructure.property.1
      T.smoothStructure.property.1 _ _).2 ⟨continuous_snd.continuousAt,_,mem c hc d hd,
        d,hd,hp,hy,(sndChart c d p hp).1⟩
  refine ⟨hf,hg,?_,?_,?_⟩
  · intro l j P _ U f
    constructor
    · intro h
      refine ⟨continuous_iff_continuousAt.mpr (fun x => (h x).1),?_⟩
      intro p c hc d hd e he hx hy hz
      have hp : p ∈ (productChart C c d).source := by
        rw [(productChart_source_apply C c d).1]; exact ⟨hx,hy⟩
      exact pull (h := id) (y := p) (i := fun y => (productChart C c d y).val)
        (g := fun y => (e (f y)).val) ((h p).2 _ (mem c hc d hd) e he hp hz)
        continuousAt_id (fun y => ((c y.1).val,(d y.2).val))
        C.linearEquiv C.linearEquiv.contDiff (fun _ => rfl)
    · intro h p
      obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 p.1
      obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 p.2
      obtain ⟨e,he,hz⟩ := U.smoothStructure.property.1.1 (f p)
      have hp : p ∈ (productChart C c d).source := by
        rw [(productChart_source_apply C c d).1]; exact ⟨hx,hy⟩
      apply (manifoldContDiffAt_iff_oneChart _ _ _ R.smoothStructure.property.1
        U.smoothStructure.property.1 _ _).2
      refine ⟨h.1.continuousAt,_,mem c hc d hd,e,he,hp,hz,?_⟩
      exact pull (h := id) (y := p) (h.2 p c hc d hd e he hx hy hz) continuousAt_id
        (fun y => (productChart C c d y).val) C.linearEquiv.symm C.linearEquiv.symm.contDiff
        (fun y => C.linearEquiv.symm_apply_apply ((c y.1).val,(d y.2).val))
  · intro l j P _ U f g h₁ h₂ p
    obtain ⟨e,he,hp⟩ := U.smoothStructure.property.1.1 p
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (f p)
    obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 (g p)
    apply (manifoldContDiffAt_iff_oneChart _ _ _ U.smoothStructure.property.1
      R.smoothStructure.property.1 _ _).2
    refine ⟨(h₁ p).1.prodMk_nhds (h₂ p).1,e,he,_,mem c hc d hd,hp,?_,?_⟩
    · rw [(productChart_source_apply C c d).1]; exact ⟨hx,hy⟩
    obtain ⟨V,hV,hv,F,hF,ef⟩ := (h₁ p).2 e he c hc hp hx
    obtain ⟨W,hW,hw,G,hG,eg⟩ := (h₂ p).2 e he d hd hp hy
    refine ⟨V ∩ W,hV.inter hW,⟨hv,hw⟩,fun x => C.linearEquiv (F x,G x),
      C.linearEquiv.contDiff.comp_contDiffOn
        ((hF.mono inter_subset_left).prodMk (hG.mono inter_subset_right)),?_⟩
    filter_upwards [ef,eg] with y ey ez
    exact congrArg C.linearEquiv (Prod.ext ey ez)
  · intro p F G H
    let groupF := F.group
    let moduleF := F.module
    let groupG := G.group
    let moduleG := G.module
    let groupH := H.group
    let moduleH := H.module
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 p.1
    obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 p.2
    have hp : p ∈ (productChart C c d).source := by
      rw [(productChart_source_apply C c d).1]; exact ⟨hx,hy⟩
    let X := F.coordinates c hc hx
    let Y := G.coordinates d hd hy
    let Z := H.coordinates _ (mem c hc d hd) hp
    let E := (Z.trans C.linearEquiv.symm.toLinearEquiv).trans
      (X.symm.prodCongr Y.symm)
    refine ⟨E,?_,?_⟩
    · obtain ⟨L,hL,_⟩ := (differential_conditional R S Prod.fst hf p).2 H F
      have eq : (LinearMap.fst ℝ _ _).comp E.toLinearMap = L := by
        apply LinearMap.ext
        intro v
        apply X.injective
        rw [show X (L v) = _ from hL.2 _ c (mem c hc d hd) hc hp hx v,
          (fstChart c d p hp).2]
        exact X.apply_symm_apply (A (Z v))
      rw [eq]
      exact hL
    · obtain ⟨L,hL,_⟩ := (differential_conditional R T Prod.snd hg p).2 H G
      have eq : (LinearMap.snd ℝ _ _).comp E.toLinearMap = L := by
        apply LinearMap.ext
        intro v
        apply Y.injective
        rw [show Y (L v) = _ from hL.2 _ d (mem c hc d hd) hd hp hy v,
          (sndChart c d p hp).2]
        exact Y.apply_symm_apply (B (Z v))
      rw [eq]
      exact hL

private theorem pullLocal {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
    {i : X → E} {g : X → Euclidean n} {h : Y → X} {y : Y}
    (e : JointExtension i g (h y)) (hh : ContinuousAt h y)
    (j : Y → D) (A : D → E) (V : Set D) (ho : IsOpen V) (hy : j y ∈ V)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) A V)
    (eq : (fun z => A (j z)) =ᶠ[𝓝 y] i ∘ h) : JointExtension j (g ∘ h) y := by
  obtain ⟨U,hu,hx,G,hG,he⟩ := e
  refine ⟨V ∩ A ⁻¹' U,ha.continuousOn.isOpen_inter_preimage ho hu,⟨hy,?_⟩,G ∘ A,
    hG.comp (ha.mono inter_subset_left) (fun _ h => h.2),?_⟩
  · change A (j y) ∈ U
    rw [eq.eq_of_nhds]
    exact hx
  · exact (eq.fun_comp G).trans (he.comp_tendsto hh)

theorem restriction_conditional : restrictionType.{u,v,w} := by
  intro r m n l k a b j P M N X _ _ _ _ A S T R H f hh hf
  have hc : Continuous (fun z : P × X => (z.1,f z.2)) :=
    continuous_fst.prodMk ((continuous_iff_continuousAt.mpr (fun x => (hf x).1)).comp continuous_snd)
  refine ⟨hh.1.comp hc,?_⟩
  intro z p hp c hc' d hd hz hx hy
  obtain ⟨b,hb,ht⟩ := S.smoothStructure.property.1.1 (f z.2)
  obtain ⟨U,ho,hu,F,hF,he⟩ := (hf z.2).2 c hc' b hb hx ht
  refine pullLocal (h := fun y : P × X => (y.1,f y.2)) (y := z)
    (hh.2 (z.1,f z.2) p hp b hb d hd hz ht hy) hc.continuousAt
    (fun y => ((p y.1).val,(c y.2).val)) (fun w : Euclidean r × Euclidean l => (w.1,F w.2))
    (Prod.snd ⁻¹' U) (ho.preimage continuous_snd) hu
    (contDiffOn_fst.prodMk (hF.comp contDiffOn_snd (fun _ h => h))) ?_
  filter_upwards [he.comp_tendsto (continuous_snd.continuousAt (x := z))] with y ey
  exact Prod.ext rfl ey

open SmoothManifolds.TransverseHomotopy SmoothManifolds.TransverseHomotopyData

private theorem affineTime (t : unitInterval) :
    ∃ c ∈ intervalAtlas, t ∈ c.source ∧ ∃ (A : ℝ → Euclidean 1) (B : Euclidean 1 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) A ∧ ContDiff ℝ (⊤ : ℕ∞) B ∧
      (∀ s : unitInterval, A s.val = (c s).val) ∧ ∀ s, B (c s).val = s.val := by
  obtain ⟨c,hc,ht⟩ := intervalAtlas_isContDiffAtlas.1 t
  refine ⟨c,hc,ht,?_⟩
  rcases hc with h|h
  · subst c
    exact ⟨fun x _ => x,fun x => x 0,by fun_prop,by fun_prop,fun _ => rfl,fun _ => rfl⟩
  · have eq : c = intervalRightChart := h
    subst c
    refine ⟨fun x _ => 1-x,fun x => 1-x 0,by fun_prop,by fun_prop,fun _ => rfl,?_⟩
    intro s
    exact sub_sub_cancel (1 : ℝ) s.val

theorem intervalFamily_conditional : intervalFamilyType.{u,v} := by
  intro I hi m n a b M N _ _ S T H
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro z p hp c hc d hd hz hx hy
    obtain ⟨q,hq,ht,A,B,_,hB,_,eB⟩ := affineTime z.1
    obtain ⟨U,ho,hu,F,hF,he⟩ := chartContDiffAt_of_compatible
      (I.smoothStructure.property.1.2 p hp q (intervalAtlas_subset I hi hq)) hz ht
    refine pullLocal (h := id) (y := z) (h.2 z c hc d hd hx hy) continuousAt_id
      (fun y => ((p y.1).val,(c y.2).val))
      (fun w : Euclidean 1 × Euclidean m => (B (F w.1),w.2))
      (Prod.fst ⁻¹' U) (ho.preimage continuous_fst) hu
      ((hB.comp_contDiffOn (hF.comp contDiffOn_fst (fun _ h => h))).prodMk contDiffOn_snd) ?_
    filter_upwards [he.comp_tendsto (continuous_fst.continuousAt (x := z))] with y ey
    exact Prod.ext ((congrArg B ey).trans (eB y.1)) rfl
  · intro h
    refine ⟨h.1,?_⟩
    intro z c hc d hd hx hy
    obtain ⟨q,hq,ht,A,B,hA,_,eA,_⟩ := affineTime z.1
    exact pull (h := id) (y := z)
      (h.2 z q (intervalAtlas_subset I hi hq) c hc d hd ht hx hy) continuousAt_id
      (fun y => (y.1.val,(c y.2).val)) (fun w : ℝ × Euclidean m => (A w.1,w.2))
      ((hA.comp contDiff_fst).prodMk contDiff_snd) (fun y => Prod.ext (eA y.1) rfl)

end
end JointTopology.DCoordinates

universe v8_closure_d6cf1d8e1ac42b26_u0 v8_closure_d6cf1d8e1ac42b26_u1 v8_closure_d6cf1d8e1ac42b26_u2
theorem _root_.«JointTopology».«DCoordinates».«atlases» : _root_.«JointTopology».«CoordinateContracts».«atlasesType».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1} :=
  @_root_.«JointTopology».«DCoordinates».«atlases_conditional».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1}
theorem _root_.«JointTopology».«DCoordinates».«boundary» : _root_.«JointTopology».«CoordinateContracts».«boundaryType».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1} :=
  @_root_.«JointTopology».«DCoordinates».«boundary_conditional».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1}
theorem _root_.«JointTopology».«DCoordinates».«chain» : _root_.«JointTopology».«CoordinateContracts».«chainType».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1, v8_closure_d6cf1d8e1ac42b26_u2} :=
  @_root_.«JointTopology».«DCoordinates».«chain_conditional».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1, v8_closure_d6cf1d8e1ac42b26_u2}
theorem _root_.«JointTopology».«DCoordinates».«corners» : _root_.«JointTopology».«CoordinateContracts».«cornersType».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1} :=
  @_root_.«JointTopology».«DCoordinates».«corners_conditional».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1}
theorem _root_.«JointTopology».«DCoordinates».«differential» : _root_.«JointTopology».«CoordinateContracts».«differentialType».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1} :=
  @_root_.«JointTopology».«DCoordinates».«differential_conditional».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1}
theorem _root_.«JointTopology».«DCoordinates».«euclidean» : _root_.«JointTopology».«CoordinateContracts».«euclideanType» :=
  @_root_.«JointTopology».«DCoordinates».«euclidean_conditional»
theorem _root_.«JointTopology».«DCoordinates».«face» : _root_.«JointTopology».«CoordinateContracts».«faceType».{v8_closure_d6cf1d8e1ac42b26_u0} :=
  @_root_.«JointTopology».«DCoordinates».«face_conditional».{v8_closure_d6cf1d8e1ac42b26_u0}
theorem _root_.«JointTopology».«DCoordinates».«interior» : _root_.«JointTopology».«CoordinateContracts».«interiorType».{v8_closure_d6cf1d8e1ac42b26_u0} :=
  @_root_.«JointTopology».«DCoordinates».«interior_conditional».{v8_closure_d6cf1d8e1ac42b26_u0}
theorem _root_.«JointTopology».«DCoordinates».«intervalFamily» : _root_.«JointTopology».«CoordinateContracts».«intervalFamilyType».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1} :=
  @_root_.«JointTopology».«DCoordinates».«intervalFamily_conditional».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1}
theorem _root_.«JointTopology».«DCoordinates».«product» : _root_.«JointTopology».«CoordinateContracts».«productType».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1, v8_closure_d6cf1d8e1ac42b26_u2} :=
  @_root_.«JointTopology».«DCoordinates».«product_conditional».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1, v8_closure_d6cf1d8e1ac42b26_u2}
theorem _root_.«JointTopology».«DCoordinates».«restriction» : _root_.«JointTopology».«CoordinateContracts».«restrictionType».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1, v8_closure_d6cf1d8e1ac42b26_u2} :=
  @_root_.«JointTopology».«DCoordinates».«restriction_conditional».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1, v8_closure_d6cf1d8e1ac42b26_u2}
theorem _root_.«JointTopology».«DCoordinates».«time» : _root_.«JointTopology».«CoordinateContracts».«timeType».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1} :=
  @_root_.«JointTopology».«DCoordinates».«time_conditional».{v8_closure_d6cf1d8e1ac42b26_u0, v8_closure_d6cf1d8e1ac42b26_u1}
