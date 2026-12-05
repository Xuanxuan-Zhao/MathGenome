import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.MaximalIntegralLeaves
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FrobeniusCoordinates
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.IrrationalLeaf
import Batteries.Tactic.OpenPrivate

/-! The intrinsic leaf construction and factorization through its plaque charts. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo06.MaximalIntegralLeaves

open _root_.SmoothManifolds (ModelKind manifoldContDiffAt_iff_oneChart
  manifoldContDiff_of_le manifoldContDiffAt_congr contDiffCompatible_of_germs)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.DistributionData _root_.SmoothManifolds.FrobeniusData
  _root_.SmoothManifolds.LeafData _root_.SmoothManifolds.GlobalLeaves Set Filter
open Specs.Geo06.MaximalIntegralLeaves
open Specs.Geo06.DistributionInvolutivity (IsIntegralImmersion)
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Specs.Geo06.IntrinsicBoundary (mixedManifoldInteriorValue)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open scoped Topology

open private atlas_of_le integral_chart_range from MathGenome.Internal.SmoothManifoldCalculus.Geo06.DistributionInvolutivity

universe u v

abbrev HasLeafFactorization : HasLeafFactorizationType.{u} := @HasLeafFactorizationValue.{u,v}
abbrev IsIntegralImage : IsIntegralImageType.{u} := @IsIntegralImageValue.{u,v}

theorem open_overlaps : open_overlapsType.{u} := _root_.SmoothManifolds.PlaqueOverlap.open_overlaps

theorem smooth_transitions : smooth_transitionsType.{u} :=
  _root_.SmoothManifolds.PlaqueOverlap.smooth_transitions

theorem countable_plaque_cover : countable_plaque_coverType.{u} :=
  fun D A hA p => _root_.SmoothManifolds.LeafStructures.countable_plaque_cover A D hA p

theorem empty_factor : empty_factorType.{u,v} := by
  intro n k M _ A p T N _ _ a B f
  exact ⟨fun x => isEmptyElim x, ⟨fun x => isEmptyElim x, fun _ x => isEmptyElim x⟩,
    fun _ _ => funext fun x => isEmptyElim x⟩

theorem irrational_leaf : irrational_leafType := _root_.SmoothManifolds.IrrationalLeaf.irrational_leaf

theorem irrational_leaf_recurrence : irrational_leaf_recurrenceType :=
  _root_.SmoothManifolds.IrrationalLeaf.recurrence

section Factorization

variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
  {N : Type v} [TopologicalSpace N] {a : ModelKind}
  {B : Set (ModelChart k a N)} {f : N → M}

/-- Vanishing of the full transverse derivative yields constancy on an
ordinary coordinate ball intersected with the source model. -/
private theorem locally_in_plaque (D : SmoothDistribution C k)
    (hf : IsIntegralImmersion D B f)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (had : IsAdaptedChart D d hd) (p : N) (hpd : f p ∈ d.source) :
    ∃ V : Set N, IsOpen V ∧ p ∈ V ∧
      ∀ q ∈ V, f q ∈ coordinateSlice d k (transverseCoordinates k (d (f p)).val) := by
  have hf' := hf
  obtain ⟨_, _, _, _, hB, hf1, _, _⟩ := hf'
  obtain ⟨e, he, hp⟩ := hB.1 p
  obtain ⟨U, hU, hepU, F, hF, hrep⟩ := (hf1 p).2 e he d hd hp hpd
  have hcoord : ContinuousAt (fun q => (e q).val) p :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
  have hgood : ∀ᶠ q in 𝓝 p, F (e q).val = (d (f q)).val ∧ q ∈ e.source ∧
      f q ∈ d.source ∧ (e q).val ∈ U := by
    filter_upwards [hrep, e.open_source.mem_nhds hp,
      (hf1 p).1.preimage_mem_nhds (d.open_source.mem_nhds hpd),
      hcoord.preimage_mem_nhds (hU.mem_nhds hepU)] with q hq hqe hqd hqU
    exact ⟨hq, hqe, hqd, hqU⟩
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp hgood
  have hVe : V ⊆ e.source := fun q hq => (hVsub hq).2.1
  obtain ⟨W, hW, hWrep⟩ := (e.isOpen_image_of_subset_source hV hVe).image_val
  have hepW : (e p).val ∈ W := by
    have h : (e p).val ∈ Subtype.val '' (e '' V) := ⟨e p, ⟨p, hpV, rfl⟩, rfl⟩
    rw [hWrep] at h
    exact h.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU.inter hW) (e p).val ⟨hepU, hepW⟩
  let K := Metric.ball (e p).val r ∩ modelSet k a
  let H := fun x => transverseCoordinates k (F x)
  have hzero (x : Euclidean k) (hx : x ∈ K) : fderiv ℝ H x = 0 := by
    have hx' : x ∈ Subtype.val '' (e '' V) := by
      rw [hWrep]
      exact ⟨(hball hx.1).2, hx.2⟩
    obtain ⟨y, ⟨q, hq, rfl⟩, rfl⟩ := hx'
    have hqe := hVe hq
    have hqd := (hVsub hq).2.2.1
    have hrepq : (fun y => F (e y).val) =ᶠ[𝓝 q] (fun y => (d (f y)).val) := by
      filter_upwards [hV.mem_nhds hq] with y hy using (hVsub hy).1
    have hdF := ((hF.contDiffAt (hU.mem_nhds (hball hx.1).1)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hJ : chartDerivative e d f q = fderiv ℝ F (e q).val :=
      _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ q hqe _
        ⟨F, hdF, hrepq⟩
    have hrange := (integral_chart_range D hf e he d hd q hqe hqd).2
    have hdH := (transverseLinear k).hasFDerivAt.comp (e q).val hdF
    change fderiv ℝ (⇑(transverseLinear k) ∘ F) (e q).val = 0
    rw [hdH.fderiv]
    ext v j
    change transverseCoordinates k (fderiv ℝ F (e q).val v) j = 0
    have hv : fderiv ℝ F (e q).val v ∈ (D.fiber (f q)).map
        ((C.tangent.fiberCoordinates.equiv d hd (f q) hqd).toLinearMap) := by
      rw [← hrange, ← hJ]
      exact LinearMap.mem_range_self _ _
    obtain ⟨w, hw, hwv⟩ := hv
    have hplane := (had (f q) hqd w).mp hw
    change C.tangent.fiberCoordinates.equiv d hd (f q) hqd w = _ at hwv
    rw [← hwv]
    exact hplane ⟨k+j.val, by omega⟩ (by change k ≤ k+j.val; omega)
  have hdiff (x : Euclidean k) (hx : x ∈ K) : DifferentiableAt ℝ H x :=
    (transverseLinear k).differentiableAt.comp x
      ((hF.contDiffAt (hU.mem_nhds (hball hx.1).1)).differentiableAt (by norm_num))
  have hconst (x y : Euclidean k) (hx : x ∈ K) (hy : y ∈ K) : H x = H y := by
    have hK := (convex_ball (e p).val r).inter (convex_modelSet k a)
    have bound := hK.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
        (fun z hz => (hdiff z hz).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz => by simp [hzero z hz]) hx hy
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, eq_comm] using bound
  let V' := V ∩ (fun q => (e q).val) ⁻¹' Metric.ball (e p).val r
  refine ⟨V', ?_, ⟨hpV, Metric.mem_ball_self hr⟩, ?_⟩
  · have hVe_cont := continuous_subtype_val.comp_continuousOn (e.continuousOn.mono hVe)
    exact hVe_cont.isOpen_inter_preimage hV Metric.isOpen_ball
  · intro q hq
    refine ⟨(hVsub hq.1).2.2.1, ?_⟩
    have hh := hconst (e q).val (e p).val ⟨hq.2, (e q).property⟩
      ⟨Metric.mem_ball_self hr, (e p).property⟩
    change transverseCoordinates k (F (e q).val) = transverseCoordinates k (F (e p).val) at hh
    rwa [(hVsub hq.1).1, (hVsub hpV).1] at hh

private theorem image_in_leaf [ConnectedSpace N] (D : SmoothDistribution C k)
    (hf : IsIntegralImmersion D B f) (A : Set (ModelChart n .euclidean M))
    (hA : IsCountableAdaptedAtlas D A) (p : M) (x₀ : N) (hx₀ : f x₀ ∈ leafSet A k p) :
    ∀ x, f x ∈ leafSet A k p := by
  have hloc (x : N) : ∀ᶠ y in 𝓝 x, SamePlaque A k (f x) (f y) := by
    obtain ⟨d, hd, hxd⟩ := hA.2.1 (f x)
    obtain ⟨hdS, had, _⟩ := hA.2.2 d hd
    obtain ⟨V, hV, hxV, hpl⟩ := locally_in_plaque D hf d hdS had x hxd
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact ⟨d, hd, _, ⟨hxd, rfl⟩, hpl y hy⟩
  let Q := f ⁻¹' leafSet A k p
  have hlocal (x : N) : ∀ᶠ y in 𝓝 x, y ∈ Q ↔ x ∈ Q := by
    filter_upwards [hloc x] with y hy
    have hxy := Relation.EqvGen.rel (f x) (f y) hy
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hxy),
      fun h => Relation.EqvGen.trans _ _ _ h hxy⟩
  have ho : IsOpen Q := isOpen_iff_mem_nhds.mpr fun x hx =>
    (hlocal x).mono fun _ hy => hy.mpr hx
  have hc : IsOpen Qᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (hlocal x).mono fun _ hy hy' => hx (hy.mp hy')
  have hQ := (IsClopen.eq_univ ⟨by simpa only [compl_compl] using hc.isClosed_compl, ho⟩
    ⟨x₀, hx₀⟩)
  intro x
  change x ∈ Q
  rw [hQ]
  exact mem_univ x

private theorem lift_regular (D : SmoothDistribution C k) (hf : IsIntegralImmersion D B f)
    (A : Set (ModelChart n .euclidean M)) (hA : IsCountableAdaptedAtlas D A) (p : M)
    (T : @SmoothManifold k .euclidean (leafSet A k p) (leafTopology A k p))
    (hcharts : HasPlaqueCharts A p T) (himage : ∀ x, f x ∈ leafSet A k p)
    (r : ℕ∞) (hB : IsContDiffAtlas r B) (hfr : ManifoldContDiff r B S.smoothStructure.val f) :
    letI := leafTopology A k p
    ManifoldContDiff r B T.smoothStructure.val (fun x => ⟨f x, himage x⟩) := by
  letI := leafTopology A k p
  let g : N → leafSet A k p := fun x => ⟨f x, himage x⟩
  intro x
  obtain ⟨d, hd, hxd⟩ := hA.2.1 (f x)
  obtain ⟨hdS, had, _⟩ := hA.2.2 d hd
  obtain ⟨V, hV, hxV, hpl⟩ := locally_in_plaque D hf d hdS had x hxd
  let z := transverseCoordinates k (d (f x)).val
  obtain ⟨hk, c, hc, hsrc, hcoords⟩ := hcharts d hd z
    (plaque_subset_leaf A p d hd z (f x) (himage x) ⟨hxd, rfl⟩)
  have hgc (y : N) (hy : y ∈ V) : g y ∈ c.source := by
    rw [hsrc]
    exact hpl y hy
  have hcoord (y : N) (hy : y ∈ V) : (c (g y)).val = longitudinalLinear hk (d (f y)).val :=
    hcoords (g y) (hgc y hy)
  let l : N → ModelSpace k .euclidean := fun y =>
    euclideanPoint (longitudinalLinear hk (d (f y)).val)
  have hlx : l x = c (g x) := Subtype.ext (hcoord x hxV).symm
  have hl : ContinuousAt l x := (continuous_euclideanPoint k).continuousAt.comp
    ((longitudinalLinear hk).continuous.continuousAt.comp
      (continuous_subtype_val.continuousAt.comp ((d.continuousAt hxd).comp (hfr x).1)))
  have heq : (fun y => c.symm (l y)) =ᶠ[𝓝 x] g := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    have hly : l y = c (g y) := Subtype.ext (hcoord y hy).symm
    rw [hly, c.left_inv (hgc y hy)]
  have hcont : ContinuousAt g x :=
    (((c.symm.continuousAt (hlx.symm ▸ c.map_source (hgc x hxV))).comp hl).congr heq)
  apply (manifoldContDiffAt_iff_oneChart r _ _ hB
    (atlas_of_le T.smoothStructure.property.1 le_top) g x).mpr
  obtain ⟨e, he, hxe⟩ := hB.1 x
  obtain ⟨U, hU, hxU, F, hF, hrep⟩ := (hfr x).2 e he d hdS hxe hxd
  refine ⟨hcont, e, he, c, hc, hxe, hgc x hxV, U, hU, hxU,
    fun y => longitudinalLinear hk (F y),
    (longitudinalLinear hk).contDiff.comp_contDiffOn hF, ?_⟩
  filter_upwards [hrep, hV.mem_nhds hxV] with y hy hyV
  change longitudinalLinear hk (F (e y).val) = (c (g y)).val
  rw [hy, hcoord y hyV]

private theorem lift_differential_bijective
    (D : SmoothDistribution C k) (hf : IsIntegralImmersion D B f)
    (A : Set (ModelChart n .euclidean M)) (p : M)
    (T : @SmoothManifold k .euclidean (leafSet A k p) (leafTopology A k p))
    (hinc : IsIntegralLeaf D A p T) (himage : ∀ x, f x ∈ leafSet A k p)
    (hB : IsContDiffAtlas 1 B) :
    letI := leafTopology A k p
    let g : N → leafSet A k p := fun x => ⟨f x, himage x⟩
    ManifoldContDiff 1 B T.smoothStructure.val g →
    ∀ x (F : FiberModel B x) (G : FiberModel T.smoothStructure.val (g x)),
      letI := F.group; letI := F.module; letI := G.group; letI := G.module
      Function.Bijective (coordinateDifferential hB.1 T.smoothStructure.property.1.1 g x F G) := by
  letI := leafTopology A k p
  intro g hg x F G
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  let L := T.smoothStructure.val
  let E := S.smoothStructure.val
  have hL : IsContDiffAtlas 1 L := atlas_of_le T.smoothStructure.property.1 le_top
  have hE : IsContDiffAtlas 1 E := atlas_of_le S.smoothStructure.property.1 le_top
  have hf1 : ManifoldContDiff 1 B E f := by
    obtain ⟨_, _, _, _, _, h, _, _⟩ := hf
    exact h
  let inc : leafSet A k p → M := Subtype.val
  have hinc1 : ManifoldContDiff 1 L E inc :=
    manifoldContDiff_of_le (⊤ : ℕ∞) 1 L E inc le_top hinc.1
  obtain ⟨H⟩ := Geo06.FiniteRegularityTangent.fiberModel_exists 1 le_rfl E hE (f x)
  letI := H.group; letI := H.module
  let J := coordinateDifferential hB.1 hL.1 g x F G
  let K := coordinateDifferential hL.1 hE.1 inc (g x) G H
  let P := coordinateDifferential hB.1 hE.1 f x F H
  have hcomp : P = K.comp J :=
    Geo06.FiniteRegularityTangent.coordinateDifferential_comp hB hL hE g inc x
      (hg x) (hinc1 (g x)) F G H
  obtain ⟨e, he, hxe⟩ := hB.1 x
  obtain ⟨d, hd, hxd⟩ := hE.1 (f x)
  obtain ⟨c, hc, hxc⟩ := hL.1 (g x)
  have hspec := (Geo06.FiniteRegularityTangent.coordinateDifferential_spec hB hE f x
    (hf1 x) F H).1 e d he hd hxe hxd
  have hPinj : Function.Injective P := by
    have hJinj := (integral_chart_range D hf e he d hd x hxe hxd).1
    intro v w hvw
    apply (F.coordinates e he hxe).injective
    apply hJinj
    rw [← hspec v, ← hspec w]
    exact congrArg (H.coordinates d hd hxd) hvw
  have hJinj : Function.Injective J := by
    intro v w hw
    apply hPinj
    rw [hcomp]
    exact congrArg K hw
  let Fc := F.coordinates e he hxe
  let Gc := G.coordinates c hc hxc
  letI := Fc.symm.finiteDimensional
  letI := Gc.symm.finiteDimensional
  exact ⟨hJinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Fc.finrank_eq.trans Gc.finrank_eq.symm)).mp hJinj⟩

private theorem euclidean_atlas_interior {m : ℕ} {X : Type v} [TopologicalSpace X]
    {E : Set (ModelChart m .euclidean X)} (hE : IsAtlas E) (x : X) :
    x ∈ mixedManifoldInteriorValue ((fun e => (⟨.euclidean, e⟩ : MixedModelChartValue m X)) '' E) := by
  obtain ⟨e, he, hx⟩ := hE x
  exact ⟨⟨.euclidean, e⟩, ⟨e, he, rfl⟩, hx, by simp [modelSet]⟩

private theorem leaf_factorization (D : SmoothDistribution C k)
    (A : Set (ModelChart n .euclidean M)) (hA : IsCountableAdaptedAtlas D A) (p : M)
    (T : @SmoothManifold k .euclidean (leafSet A k p) (leafTopology A k p))
    (hcharts : HasPlaqueCharts A p T) (hinc : IsIntegralLeaf D A p T) :
    HasLeafFactorization.{u,v} D A p T := by
  letI := leafTopology A k p
  intro N _ _ a B f hf x₀ hx₀
  obtain ⟨s₀, hs₀, hB₀, hf1⟩ :
      ∃ s : ℕ∞, 1 ≤ s ∧ IsContDiffAtlas s B ∧ ManifoldContDiff 1 B S.smoothStructure.val f := by
    obtain ⟨_, _, s, hs, hB, hf1, _, _⟩ := hf
    exact ⟨s, hs, hB, hf1⟩
  have himage := image_in_leaf D hf A hA p x₀ hx₀
  let g : N → leafSet A k p := fun x => ⟨f x, himage x⟩
  have hB1 := atlas_of_le hB₀ hs₀
  have hg1 := lift_regular D hf A hA p T hcharts himage 1 hB1 hf1
  have hbij := lift_differential_bijective D hf A p T hinc himage hB1 hg1
  refine ⟨g, ⟨fun _ => rfl, hg1, fun _ _ _ => hbij, ?_⟩, ?_⟩
  · intro s r hB hr hrs hfr
    have hBr := atlas_of_le hB hrs
    have hTr : IsContDiffAtlas r T.smoothStructure.val :=
      atlas_of_le T.smoothStructure.property.1 le_top
    have hgr := lift_regular D hf A hA p T hcharts himage r hBr hfr
    refine ⟨hgr, fun x hx => ?_⟩
    obtain ⟨F⟩ := Geo06.FiniteRegularityTangent.fiberModel_exists r hr B hBr x
    obtain ⟨G⟩ := Geo06.FiniteRegularityTangent.fiberModel_exists r hr _ hTr (g x)
    obtain ⟨h, hxs, hxt, _, _, heq, hforward, hback⟩ :=
      Geo06.InteriorInverseFunction.interior_inverse r hr hBr hTr g hgr x hx
        (euclidean_atlas_interior hTr.1 (g x)) F G (hbij x F G)
    exact ⟨h, hxs, hxt, heq, hforward, hback⟩
  · intro g' hg'
    exact funext fun x => Subtype.ext (hg'.1 x)

end Factorization

theorem leaf_structures : leaf_structuresType.{u,v} := by
  intro n k M _ S C D A hA p
  obtain ⟨T, hconn, hbasis, hcharts, hinc⟩ :=
    _root_.SmoothManifolds.LeafStructures.leaf_structures D A hA p
  exact ⟨T, hconn, hbasis, hcharts, hinc, leaf_factorization D A hA p T hcharts hinc⟩

theorem global_leaves : global_leavesType.{u,v} := by
  intro n k M _ S C D had
  have hD := _root_.SmoothManifolds.Frobenius.involutive_of_adapted_coordinates D had
  obtain ⟨A, hA⟩ := _root_.SmoothManifolds.LeafStructures.countable_adapted_atlas D hD
  obtain ⟨hcover, hdisj⟩ := _root_.SmoothManifolds.LeafStructures.partition A k
  exact ⟨A, hA, hcover, hdisj, leaf_structures D A hA⟩

private theorem equal_atlases_of_smooth_identity {k : ℕ} {X : Type u}
    {t t' : TopologicalSpace X} (ht : t = t')
    {B : Set (@ModelChart k .euclidean X t)} {E : Set (@ModelChart k .euclidean X t')}
    (hB : @IsMaximalContDiffAtlas k .euclidean X t (⊤ : ℕ∞) B)
    (hE : @IsMaximalContDiffAtlas k .euclidean X t' (⊤ : ℕ∞) E)
    (hBE : @ManifoldContDiff k k .euclidean .euclidean X X t t' (⊤ : ℕ∞) B E id)
    (hEB : @ManifoldContDiff k k .euclidean .euclidean X X t' t (⊤ : ℕ∞) E B id) :
    HEq B E := by
  subst t'
  have hcross (e : ModelChart k .euclidean X) (he : e ∈ B)
      (d : ModelChart k .euclidean X) (hd : d ∈ E) :
      ContDiffCompatible (⊤ : ℕ∞) e d :=
    contDiffCompatible_of_germs (fun x hx hy => (hBE x).2 e he d hd hx hy)
      (fun x hx hy => (hEB x).2 d hd e he hx hy)
  have hunion : IsContDiffAtlas (⊤ : ℕ∞) (B ∪ E) := by
    refine ⟨fun x => ?_, ?_⟩
    · obtain ⟨e, he, hx⟩ := hB.1.1 x
      exact ⟨e, Or.inl he, hx⟩
    · rintro e (he | he) d (hd | hd)
      · exact hB.1.2 e he d hd
      · exact hcross e he d hd
      · exact contDiffCompatible_of_germs (fun x hx hy => (hEB x).2 e he d hd hx hy)
          (fun x hx hy => (hBE x).2 d hd e he hx hy)
      · exact hE.1.2 e he d hd
  exact heq_of_eq ((hB.2 _ hunion subset_union_left).symm.trans
    (hE.2 _ hunion subset_union_right))

theorem unique_leaf_structure : unique_leaf_structureType.{u} := by
  intro n k M _ S C D A hA p T hcharts hinc t ht R B E hsm hint
  let X := leafSet A k p
  let x₀ : X := ⟨p, Relation.EqvGen.refl p⟩
  have hu : HasLeafFactorization.{u,u} D A p T :=
    leaf_factorization D A hA p T hcharts hinc
  obtain ⟨g, hg, _⟩ := @hu X t ht .euclidean B Subtype.val hint x₀ x₀.property
  have hgid : g = id := funext fun x => Subtype.ext (hg.1 x)
  subst g
  have hR := (@SmoothManifold.smoothStructure k .euclidean X t R).property
  have hT := (@SmoothManifold.smoothStructure k .euclidean X (leafTopology A k p) T).property
  obtain ⟨hforward, hlocal⟩ := hg.2.2.2 ⊤ ⊤ hR.1 le_top le_rfl hsm
  have hback : @ManifoldContDiff k k .euclidean .euclidean X X (leafTopology A k p) t
      (⊤ : ℕ∞) E B id := by
    intro y
    obtain ⟨j, _, hy, heq, _, hInv⟩ := hlocal y
      (@euclidean_atlas_interior k X t B hR.1.1 y)
    apply @manifoldContDiffAt_congr k k .euclidean .euclidean X X (leafTopology A k p) t
      (⊤ : ℕ∞) E B _ id y (hInv y hy)
    let e := @PartialHomeomorph.toPartialEquiv X X t (leafTopology A k p)
      (@OpenPartialHomeomorph.toPartialHomeomorph X X t (leafTopology A k p) j)
    have he := @OpenPartialHomeomorph.open_target X X t (leafTopology A k p) j
    have hy' : y ∈ e.target := hy
    have hEq : EqOn e id e.source := heq
    exact mem_of_superset (@IsOpen.mem_nhds X (leafTopology A k p) y e.target he hy')
      (fun z hz => (hEq (e.map_target hz)).symm.trans (e.right_inv hz))
  have htf : @Continuous X X t (leafTopology A k p) id :=
    (@continuous_iff_continuousAt X X t (leafTopology A k p) id).mpr fun x => (hforward x).1
  have htb : @Continuous X X (leafTopology A k p) t id :=
    (@continuous_iff_continuousAt X X (leafTopology A k p) t id).mpr fun x => (hback x).1
  have he : t = leafTopology A k p :=
    le_antisymm (continuous_id_iff_le.mp htf) (continuous_id_iff_le.mp htb)
  exact ⟨hforward, hback, he, equal_atlases_of_smooth_identity he hR hT hforward hback⟩

section Transport

universe w
open _root_.SmoothManifolds (manifoldContDiff_comp transportAtlas_isContDiffAtlas
  transportAtlas_maps mem_transportedChart_source)

/-- A homeomorphic copy, with the transported atlas, has the same
integral-immersion image. This permits the maximality test in larger universes. -/
private theorem transport_integral
    {n k : ℕ} {M : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S} {a : ModelKind}
    (D : SmoothDistribution C k) {A : Set (ModelChart k a X)} {f : X → M}
    (hf : IsIntegralImmersion D A f) (h : X ≃ₜ Y) :
    IsIntegralImmersion D (transportAtlas h A) (f ∘ h.symm) := by
  obtain ⟨ht2, hsc, s, hs, hAs, hf1, himm, himage⟩ := hf
  let E := S.smoothStructure.val
  have hA := atlas_of_le hAs hs
  have hE : IsContDiffAtlas 1 E := atlas_of_le S.smoothStructure.property.1 le_top
  let B := transportAtlas h A
  let g : Y → X := h.symm
  have hB : IsContDiffAtlas 1 B := transportAtlas_isContDiffAtlas 1 A h hA
  have hg : ManifoldContDiff 1 B A g := (transportAtlas_maps 1 A h hA).2
  have hfg := manifoldContDiff_comp 1 B A E hA.1 g f hg hf1
  have hJ (e : ModelChart k a X) (y : Y) (hy : g y ∈ e.source) :
      chartDerivative (h.symm.toOpenPartialHomeomorph.trans e) e g y =
        ContinuousLinearMap.id ℝ (Euclidean k) :=
    _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq _ _ y
      ((mem_transportedChart_source h e y).mpr hy) _
      ⟨id, hasFDerivAt_id _, Eventually.of_forall (fun _ => rfl)⟩
  letI := ht2; letI := hsc
  refine ⟨h.t2Space, h.symm.secondCountableTopology, 1, le_rfl, hB, hfg, ?_, ?_⟩
  · intro y
    obtain ⟨e, he, hey⟩ := hA.1 (g y)
    obtain ⟨d, hd, hdy⟩ := hE.1 (f (g y))
    let e' := h.symm.toOpenPartialHomeomorph.trans e
    have he' : e' ∈ B := ⟨e, he, rfl⟩
    have hey' : y ∈ e'.source := (mem_transportedChart_source h e y).mpr hey
    have hgJ : chartDerivative e' e g y = _ := hJ e y hey
    have hc := _root_.SmoothManifolds.FiniteRegularity.chartDerivative_comp 1 le_rfl
      e' e d g f y hey' (hg y).1
      ((hg y).2 e' he' e he hey' hey)
      ((hf1 (g y)).2 e he d hd hey hdy)
    rw [hgJ, ContinuousLinearMap.comp_id] at hc
    exact (Geo06.ManifoldMapClasses.chart_invariants hB hE (f ∘ g) y (hfg y)
      e' d he' hd hey' hdy).2.1.mpr (hc ▸
        (Geo06.ManifoldMapClasses.chart_invariants hA hE f (g y) (hf1 (g y))
          e d he hd hey hdy).2.1.mp (himm (g y)))
  · intro y
    obtain ⟨F, G, himage'⟩ := himage (g y)
    obtain ⟨K⟩ := Geo06.FiniteRegularityTangent.fiberModel_exists 1 le_rfl B hB y
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    letI := K.group; letI := K.module
    obtain ⟨E', hE', hrange⟩ := himage'
    let L := coordinateDifferential hB.1 hA.1 g y K F
    let P := coordinateDifferential hA.1 hE.1 f (g y) F G
    let Q := coordinateDifferential hB.1 hE.1 (f ∘ g) y K G
    have hcomp : Q = P.comp L := Geo06.FiniteRegularityTangent.coordinateDifferential_comp
      hB hA hE g f y (hg y) (hf1 (g y)) K F G
    obtain ⟨e, he, hey⟩ := hA.1 (g y)
    let e' := h.symm.toOpenPartialHomeomorph.trans e
    have he' : e' ∈ B := ⟨e, he, rfl⟩
    have hey' : y ∈ e'.source := (mem_transportedChart_source h e y).mpr hey
    have hgJ : chartDerivative e' e g y = _ := hJ e y hey
    have hL := (Geo06.FiniteRegularityTangent.coordinateDifferential_spec hB hA
      g y (hg y) K F).1 e' e he' he hey' hey
    have hsurj : Function.Surjective L := by
      intro z
      refine ⟨(K.coordinates e' he' hey').symm (F.coordinates e he hey z),
        (F.coordinates e he hey).injective ?_⟩
      rw [hL, hgJ, LinearEquiv.apply_symm_apply]
      rfl
    refine ⟨K, G, E', hE', ?_⟩
    change LinearMap.range (E'.toLinearMap.comp Q) = D.fiber (f (g y))
    rw [← hrange]
    ext z
    change (∃ w, E' (Q w) = z) ↔ (∃ w, E' (P w) = z)
    rw [hcomp]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨L x, hx⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hsurj x
      exact ⟨y, by simpa only [LinearMap.comp_apply, hy] using hx⟩

end Transport

theorem maximal_leaf_sets : maximal_leaf_setsType.{u,v} := by
  intro n k M _ S C D A hA L
  have hleaf (p : M) : IsIntegralImage.{u,max u v} D (leafSet A k p) := by
    obtain ⟨T, hconn, _, _, hinc⟩ := _root_.SmoothManifolds.LeafStructures.leaf_structures D A hA p
    let X := leafSet A k p
    letI := leafTopology A k p
    letI : ConnectedSpace X := hconn
    let f : X → M := Subtype.val
    have hs : IsSmoothMap T S f := hinc.1
    have hint : IsIntegralImmersion D T.smoothStructure.val f := by
      obtain ⟨K, hK, hr⟩ := hinc.2.2.2
      apply (Geo06.DistributionInvolutivity.smooth_integral_immersion_iff T D f hs).mpr
      intro x
      obtain ⟨L, _, hUnique⟩ := Geo06.TangentDifferential.differential_exists T S f hs x
      have hEq := (hUnique (K x) (hK x)).trans
        (hUnique _ (Geo06.TangentDifferential.differential_spec T S f hs x)).symm
      rw [← hEq]
      exact ⟨differential_injective T S f hs hinc.2.1 x (K x) (hK x), hr x⟩
    let h : X ≃ₜ ULift.{v,u} X := Homeomorph.ulift.symm
    have hconn' : ConnectedSpace (ULift.{v,u} X) :=
      h.surjective.connectedSpace h.continuous
    refine ⟨ULift.{v,u} X, inferInstance, hconn', .euclidean,
      transportAtlas h T.smoothStructure.val, f ∘ h.symm, transport_integral D hint h, ?_⟩
    ext q
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (h.symm x).property, fun hq => ⟨h ⟨q, hq⟩, rfl⟩⟩
  have hcont (Q : Set M) (hQ : IsIntegralImage.{u,max u v} D Q) :
      ∃ p : M, p ∈ Q ∧ Q ⊆ leafSet A k p := by
    obtain ⟨N, t, hc, a, B, f, hf, rfl⟩ := hQ
    letI := t
    letI := hc
    obtain ⟨x⟩ := (inferInstance : Nonempty N)
    exact ⟨f x, ⟨x, rfl⟩, fun q ⟨y, hy⟩ =>
      hy ▸ image_in_leaf D hf A hA (f x) x (Relation.EqvGen.refl (f x)) y⟩
  constructor
  · rintro ⟨hint, hmax⟩
    obtain ⟨p, _, hLp⟩ := hcont L hint
    exact ⟨p, (hmax _ (hleaf p) hLp).symm⟩
  · rintro ⟨p, rfl⟩
    refine ⟨hleaf p, fun Q hQ hsub => ?_⟩
    obtain ⟨q, _, hQq⟩ := hcont Q hQ
    have hpQ := hsub (Relation.EqvGen.refl p)
    have he : leafSet A k q = leafSet A k p :=
      _root_.SmoothManifolds.LeafStructures.leafSet_eq_of_related A k (hQq hpQ)
    exact Subset.antisymm (he ▸ hQq) hsub

end Geo06.MaximalIntegralLeaves
