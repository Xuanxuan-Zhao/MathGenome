import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ProductProbeCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductDiagonal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathLayerIncidence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_RelativeShuffleCompatibility
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped unitInterval DirectSum TensorProduct

universe u v

namespace JointGeometry.PathSerre

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.PathLayers.Specs (endpoint pathSpace stage stageSet stageToTotal skeletonBelow layer)
open JointGeometry.Homology.Specs (Pair relativeChainFunctor HR relativeHomologyFunctor)
open ProductProbeSpecs

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section WeakProductComparison

open Set Topology
open JointGeometry.PathLayers.Specs (Cell)
open ProductDiagonalSpecs (WeakProduct rectangle closedCell)
open private JointGeometry.SpaceCofibers.openCell_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
open private continuous_rectangle weakPoint_injective productBasedCW productCW_skeleton endpointProduct_stage from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductDiagonal

private theorem compact_covered_by_closedCells (B : BasedCW.{u})
    (K : Set B.toBasedSpace) (hK : IsCompact K) :
    ∃ A : Set (Σ n, Cell B n), A.Finite ∧
      K ⊆ ⋃ d ∈ A, closedCell B d.1 d.2 := by
  let := JointGeometry.SpaceCofibers.cwStructure B
  let := B.cells
  obtain ⟨A, hA, hsub⟩ :=
    P202.Topology.compactContainedInFiniteSubcomplex K hK
  refine ⟨{d | d.2 ∈ A.cells d.1}, hA, ?_⟩
  intro x hx
  obtain ⟨n, c, hc⟩ := mem_iUnion₂.mp (hsub hx)
  rw [JointGeometry.SpaceCofibers.openCell_eq B] at hc
  exact mem_iUnion₂.mpr ⟨⟨n, c.val⟩, c.property,
    Topology.RelCWComplex.openCell_subset_closedCell _ _ hc⟩

private theorem compact_range_rectangle (B : BasedCW.{u}) {i j : ℕ}
    (c : Cell B i) (d : Cell B j) : IsCompact (range (rectangle c d)) := by
  let := B.hausdorff
  let := B.cells
  let : CompactSpace (closedCell B i c) :=
    isCompact_iff_compactSpace.mp Topology.RelCWComplex.isCompact_closedCell
  let : CompactSpace (closedCell B j d) :=
    isCompact_iff_compactSpace.mp Topology.RelCWComplex.isCompact_closedCell
  exact isCompact_range (continuous_rectangle c d)

/-- The weak and ordinary products agree on maps from a compact source.
This applies in particular to singular simplices and their prisms. -/
theorem continuous_to_weakProduct_of_compact (B : BasedCW.{u})
    {X : Type v} [TopologicalSpace X] [CompactSpace X]
    (f : X → B.toBasedSpace × B.toBasedSpace) (hf : Continuous f) :
    Continuous (fun x => (⟨f x⟩ : WeakProduct B)) := by
  let := B.hausdorff
  obtain ⟨A, hA, ha⟩ := compact_covered_by_closedCells B (range (Prod.fst ∘ f))
    (isCompact_range hf.fst)
  obtain ⟨D, hD, hd⟩ := compact_covered_by_closedCells B (range (Prod.snd ∘ f))
    (isCompact_range hf.snd)
  let K : Set (WeakProduct B) := ⋃ c ∈ A, ⋃ d ∈ D, range (rectangle c.2 d.2)
  have hK : IsCompact K := hA.isCompact_biUnion fun c _ =>
    hD.isCompact_biUnion fun d _ => compact_range_rectangle B c.2 d.2
  have hfK (x : X) : (⟨f x⟩ : WeakProduct B) ∈ K := by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (ha (mem_range_self x))
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp (hd (mem_range_self x))
    exact mem_iUnion₂.mpr ⟨c, hc, mem_iUnion₂.mpr ⟨d, hd, ⟨(⟨(f x).1, hxc⟩,
      ⟨(f x).2, hxd⟩), rfl⟩⟩⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (WeakProduct.point ∘ (Subtype.val : K → WeakProduct B)) :=
    (weakProductToProduct B).comp continuous_subtype_val
  have h := hc.isClosedEmbedding (weakPoint_injective.comp Subtype.val_injective)
  let g (x : X) : K := ⟨⟨f x⟩, hfK x⟩
  exact continuous_subtype_val.comp (h.isEmbedding.continuous_iff.mpr (show
    Continuous ((WeakProduct.point ∘ Subtype.val) ∘ g) from hf))


private def weakPathProjection (B : BasedCW.{u}) (π : C(WeakProduct B, B.toBasedSpace))
    (hπ : π ⟨(B.point, B.point)⟩ = B.point) :
    C(pathSpace (productBasedCW B), pathSpace B) where
  toFun γ := ⟨π.comp γ.val, (congrArg π γ.property).trans hπ⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact π.continuous.comp ((continuous_subtype_val.comp continuous_fst).eval continuous_snd)

/-- Project paths in the weak product to the two based paths. -/
def weakPathsToProduct (B : BasedCW.{u}) :
    pathSpace (productBasedCW B) ⟶ ExternalProductSpecs.total B :=
  TopCat.ofHom ((weakPathProjection B ⟨fun x => x.point.1,
    continuous_fst.comp (weakProductToProduct B)⟩ rfl).prodMk
    (weakPathProjection B ⟨fun x => x.point.2,
      continuous_snd.comp (weakProductToProduct B)⟩ rfl))

theorem weakPathsToProduct_injective (B : BasedCW.{u}) :
    Function.Injective (weakPathsToProduct B) := by
  intro γ η h
  apply Subtype.ext
  ext t
  apply weakPoint_injective
  exact Prod.ext
    (congrArg (fun p : ExternalProductSpecs.total B => p.1.val t) h)
    (congrArg (fun p : ExternalProductSpecs.total B => p.2.val t) h)

/-- A continuously parametrized pair of paths with compact parameter space
lifts to a continuous family of paths in the weak product. -/
theorem weakPathsToProduct_lift (B : BasedCW.{u}) {X : Type v}
    [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ExternalProductSpecs.total B)) :
    ∃ g : C(X, pathSpace (productBasedCW B)), ∀ x, weakPathsToProduct B (g x) = f x := by
  let a (xt : X × unitInterval) : B.toBasedSpace × B.toBasedSpace :=
    ((f xt.1).1.val xt.2, (f xt.1).2.val xt.2)
  have ca : Continuous a := by
    exact ((continuous_subtype_val.comp (f.continuous.comp continuous_fst).fst).eval
      continuous_snd).prodMk
      ((continuous_subtype_val.comp (f.continuous.comp continuous_fst).snd).eval continuous_snd)
  let b : C(X × unitInterval, WeakProduct B) :=
    ⟨fun xt => ⟨a xt⟩, continuous_to_weakProduct_of_compact B a ca⟩
  let γ (x : X) : C(unitInterval, WeakProduct B) :=
    b.comp ⟨fun t => (x, t), continuous_const.prodMk continuous_id⟩
  have hγ (x : X) : γ x 0 = (productBasedCW B).point := by
    apply weakPoint_injective
    exact Prod.ext (f x).1.property (f x).2.property
  refine ⟨⟨fun x => ⟨γ x, hγ x⟩, ?_⟩, fun x => ?_⟩
  · exact (ContinuousMap.continuous_of_continuous_uncurry γ b.continuous).subtype_mk hγ
  · apply Prod.ext <;> apply Subtype.ext <;> ext t <;> rfl


open JointGeometry.Homology.Specs (Pair relativeChainFunctor relativeHomologyFunctor)
open JointGeometry.PathLayers.Specs (layer)
open ExternalProductSpecs (productLayer productStageSpace)
open P202Specs.RelativeFundamentalClass.Triple (subspacePair)
open scoped Simplicial

/-- The paths based in the weak CW product project to the product stages
with exactly the same skeletal index. -/
theorem weakPathsToProduct_mem_stage (B : BasedCW.{u}) (n : ℕ)
    (γ : pathSpace (productBasedCW B)) :
    weakPathsToProduct B γ ∈ ProductDiagonalSpecs.endpointProductStage B n ↔
      γ ∈ stageSet (endpoint (productBasedCW B)) n := by
  rw [endpointProduct_stage B]
  change (γ.val 1).point ∈ ProductDiagonalSpecs.baseProductStage B n ↔
    γ.val 1 ∈ skeletonBelow (productBasedCW B) n
  exact congrArg (fun A : Set (WeakProduct B) => γ.val 1 ∈ A) (productCW_skeleton B n).symm
    |>.to_iff

/-- Projection on the path layers over the two product topologies. -/
def weakPathLayerToProduct (B : BasedCW.{u}) (n : ℕ) :
    layer (endpoint (productBasedCW B)) n ⟶ productLayer B n :=
  P202Specs.RelativeFundamentalClass.CollarLocalization.subspacePairMap
    (weakPathsToProduct B).hom
    (fun γ hγ => (weakPathsToProduct_mem_stage B n γ).mpr hγ)
    (fun γ hγ => (weakPathsToProduct_mem_stage B (n+1) γ).mpr hγ)

private theorem bijective_singular_of_compact_lift {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : Function.Injective f)
    (hl : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (h : C(T, Y)),
      ∃ g : C(T, X), ∀ t, f (g t) = h t) :
    IsIso (TopCat.toSSet.map f) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((TopCat.toSSet.map f).app n) := by
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    constructor
    · intro a b hab
      apply (TopCat.toSSetObjEquiv X n).injective
      ext t
      apply hf
      exact congrArg (fun z => TopCat.toSSetObjEquiv Y n z t) hab
    · intro b
      obtain ⟨g, hg⟩ := hl _ (TopCat.toSSetObjEquiv Y n b)
      refine ⟨(TopCat.toSSetObjEquiv X n).symm g, ?_⟩
      apply (TopCat.toSSetObjEquiv Y n).injective
      ext t
      change f (TopCat.toSSetObjEquiv X n ((TopCat.toSSetObjEquiv X n).symm g) t) = _
      rw [Equiv.apply_symm_apply]
      exact hg t
  exact NatIso.isIso_of_isIso_app _

private theorem weakPathLayerToProduct_iso_singular (B : BasedCW.{u}) (n : ℕ) :
    IsIso (TopCat.toSSet.map (weakPathLayerToProduct B n).map) := by
  apply bijective_singular_of_compact_lift
  · intro x y h
    exact Subtype.ext (weakPathsToProduct_injective B (congrArg Subtype.val h))
  · intro T _ _ f
    let F := (ExternalProductSpecs.productStageInclusion B (n+1)).hom.comp f
    obtain ⟨g, hg⟩ := weakPathsToProduct_lift B F
    have hm (t : T) : g t ∈ stageSet (endpoint (productBasedCW B)) (n+1) :=
      (weakPathsToProduct_mem_stage B (n+1) (g t)).mp ((hg t).symm ▸ (f t).property)
    exact ⟨⟨fun t => ⟨g t, hm t⟩, g.continuous.subtype_mk hm⟩,
      fun t => Subtype.ext (hg t)⟩

private theorem weakPathLayerToProduct_iso_singular_subspace (B : BasedCW.{u}) (n : ℕ) :
    IsIso (TopCat.toSSet.map (weakPathLayerToProduct B n).restrict) := by
  apply bijective_singular_of_compact_lift
  · intro x y h
    exact Subtype.ext (Subtype.ext
      (weakPathsToProduct_injective B (congrArg (fun z => z.val.val) h)))
  · intro T _ _ f
    let F := (ExternalProductSpecs.productStageInclusion B (n+1)).hom.comp
      ((productLayer B n).inclusion.hom.comp f)
    obtain ⟨g, hg⟩ := weakPathsToProduct_lift B F
    have hm (t : T) : g t ∈ stageSet (endpoint (productBasedCW B)) (n+1) :=
      (weakPathsToProduct_mem_stage B (n+1) (g t)).mp ((hg t).symm ▸ (f t).val.property)
    have hl (t : T) : g t ∈ stageSet (endpoint (productBasedCW B)) n :=
      (weakPathsToProduct_mem_stage B n (g t)).mp ((hg t).symm ▸ (f t).property)
    exact ⟨⟨fun t => ⟨⟨g t, hm t⟩, hl t⟩, (g.continuous.subtype_mk hm).subtype_mk hl⟩,
      fun t => Subtype.ext (Subtype.ext (hg t))⟩

/-- Passage from weak-product based paths to the ordinary product of paths
is an isomorphism on the relative singular chain complex of each layer. -/
theorem weakPathLayerToProduct_isIso_chains (B : BasedCW.{u}) (n : ℕ) :
    IsIso ((relativeChainFunctor F₂).map (weakPathLayerToProduct B n)) := by
  have := weakPathLayerToProduct_iso_singular B n
  have := weakPathLayerToProduct_iso_singular_subspace B n
  let K := P202Specs.SingularChains.ordinaryFunctor F₂ F₂
  let g := weakPathLayerToProduct B n
  have : IsIso (K.map g.map) := by
    dsimp only [K, P202Specs.SingularChains.ordinaryFunctor, P202Specs.SingularChains.chainFunctor,
      Functor.comp_map]
    infer_instance
  have : IsIso (K.map g.restrict) := by
    dsimp only [K, P202Specs.SingularChains.ordinaryFunctor, P202Specs.SingularChains.chainFunctor,
      Functor.comp_map]
    infer_instance
  change IsIso (P202Specs.RelativeSingularChains.relativeMap K g)
  unfold P202Specs.RelativeSingularChains.relativeMap
  infer_instance

theorem weakPathLayerToProduct_isIso_homology (B : BasedCW.{u}) (n : ℕ) (k : ℤ) :
    IsIso ((relativeHomologyFunctor F₂ k).map (weakPathLayerToProduct B n)) := by
  have := weakPathLayerToProduct_isIso_chains B n
  change IsIso ((HomologicalComplex.homologyFunctor _ _ k).map
    ((relativeChainFunctor F₂).map (weakPathLayerToProduct B n)))
  infer_instance

end WeakProductComparison

section ProbeNormalization

open JointGeometry.Homology.Specs (H HR HCR relativeHomologyFunctor)
open JointGeometry.PathLayers.Specs
open JointGeometry.PathLayers

private theorem layerEndpointMap_injective_of_simplyConnected (B : BasedCW.{u})
    [SimplyConnectedSpace B.toBasedSpace] (p : ℕ) :
    Function.Injective ((relativeHomologyFunctor F₂ p).map (layerEndpointMap B p)) := by
  let : PathConnectedSpace (fiber B) := fiber_pathConnected B
  let d := P202.PoincareDuality.DegreeZero.augmentationH0Equiv F₂ (fiber B)
  obtain ⟨g, b, l, hg, hb, hl, he⟩ := exists_homologyRowCoordinates B p
  obtain ⟨a, ha⟩ := he 0
  exact layerEndpointMap_injective B p g hg b l a d hb hl ha

/-- A disk lift affects the probe only through the bottom-degree class of
its section. Simple connectivity makes this class independent of the lift. -/
theorem cellProbe_eq_of_diskLifts (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace]
    (p q : ℕ) (i : Cell B p) (g : HR F₂ (disk p) p)
    (l l' : diskProduct B p ⟶ layer (endpoint B) p)
    (hl : IsDiskLift B p i l) (hl' : IsDiskLift B p i l')
    (z : H F₂ (fiber B) q) :
    cellProbe B p q g l z = cellProbe B p q g l' z := by
  obtain ⟨s, hbase, hs⟩ := diskLift_factors_through_loopAction B p i l hl
  obtain ⟨s', hbase', hs'⟩ := diskLift_factors_through_loopAction B p i l' hl'
  let F := relativeHomologyFunctor F₂ (p : ℤ)
  have hy : F.map s g = F.map s' g := by
    apply layerEndpointMap_injective_of_simplyConnected B p
    change F.map (layerEndpointMap B p) (F.map s g) =
      F.map (layerEndpointMap B p) (F.map s' g)
    rw [← ModuleCat.comp_apply, ← F.map_comp, hbase,
      ← ModuleCat.comp_apply, ← F.map_comp, hbase']
  rw [← hs, ← hs', ← loopActionHomology_disk, ← loopActionHomology_disk, hy]

/-- Over the field of two elements the nonzero disk generator is unique. -/
theorem disk_generator_eq (p : ℕ) (g g' : HR F₂ (disk.{u} p) p)
    (hg : g ≠ 0) (hg' : g' ≠ 0) : g = g' := by
  obtain ⟨e⟩ := (disk_homology.{u} p p).1 rfl
  apply e.injective
  have he : e g ≠ 0 := fun h => hg (by simpa using e.injective (h.trans (e.map_zero.symm)))
  have he' : e g' ≠ 0 := fun h => hg' (by simpa using e.injective (h.trans (e.map_zero.symm)))
  apply ZMod.val_injective 2
  have ha := (ZMod.val_eq_zero (e g)).not.mpr he
  have hb := (ZMod.val_eq_zero (e g')).not.mpr he'
  have hla : (e g).val < 2 := ZMod.val_lt _
  have hlb : (e g').val < 2 := ZMod.val_lt _
  omega

/-- The normalized probes detect a class for every choice of the mod-two
disk generator and every family of characteristic disk lifts. -/
theorem layerEval_ext_of_diskLifts (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace]
    (p q : ℕ) (g : HR F₂ (disk p) p) (hg : g ≠ 0)
    (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p))
    (hl : ∀ i, IsDiskLift B p i (l i))
    {x y : HCR F₂ (layer (endpoint B) p) ((p+q : ℕ) : ℤ)}
    (h : ∀ (i : Cell B p) (z : H F₂ (fiber B) q),
      layerEval (layer (endpoint B) p) ((p+q : ℕ) : ℤ) x (cellProbe B p q g (l i) z) =
      layerEval (layer (endpoint B) p) ((p+q : ℕ) : ℤ) y (cellProbe B p q g (l i) z)) :
    x = y := by
  obtain ⟨g', b, l', e, hg', hb, hl', he⟩ := exists_cohomologyRowCoordinates B p
  have hgg := disk_generator_eq p g g' hg hg'
  apply (e q).injective
  funext i
  apply (P202.UniversalCoefficients.evaluation_bijective F₂
    ((JointGeometry.Homology.Specs.chains F₂).obj (fiber B)) q).1
  apply LinearMap.ext
  intro z
  change fiberEval B q (e q x i) z = fiberEval B q (e q y i) z
  rw [he, he, ← hgg]
  erw [← cellProbe_eq_of_diskLifts B p q i g (l i) (l' i) (hl i) (hl' i)]
  exact h i z

end ProbeNormalization
section WeakProductLoops

open JointGeometry.Homology.Specs (homologyFunctor)
open JointGeometry.PathLayers.Specs (fiber)
open ProductDiagonalSpecs (WeakProduct)
open P202Specs.AlexanderWhitney (productSpace)
open private productBasedCW weakPoint_injective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductDiagonal

theorem weakProduct_simplyConnected (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace] :
    SimplyConnectedSpace (WeakProduct B) := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  let π₁ : C(WeakProduct B, B.toBasedSpace) :=
    ⟨fun z => z.point.1, continuous_fst.comp (weakProductToProduct B)⟩
  let π₂ : C(WeakProduct B, B.toBasedSpace) :=
    ⟨fun z => z.point.2, continuous_snd.comp (weakProductToProduct B)⟩
  constructor
  · refine ⟨⟨⟨(B.point,B.point)⟩⟩, fun x y => ?_⟩
    let p := PathConnectedSpace.somePath (π₁ x) (π₁ y)
    let q := PathConnectedSpace.somePath (π₂ x) (π₂ y)
    refine ⟨⟨⟨fun t => ⟨(p t,q t)⟩,
      continuous_to_weakProduct_of_compact B _ (p.continuous.prodMk q.continuous)⟩, ?_, ?_⟩⟩
    · exact weakPoint_injective (Prod.ext p.source q.source)
    · exact weakPoint_injective (Prod.ext p.target q.target)
  · intro x p
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.map π₁.continuous) (Path.refl (π₁ x))
    obtain ⟨J⟩ := SimplyConnectedSpace.paths_homotopic (p.map π₂.continuous) (Path.refl (π₂ x))
    refine ⟨{ toFun := fun t => ⟨(H t, J t)⟩
              continuous_toFun := continuous_to_weakProduct_of_compact B _
                (H.continuous.prodMk J.continuous)
              map_zero_left := fun t => weakPoint_injective (Prod.ext (H.map_zero_left t) (J.map_zero_left t))
              map_one_left := fun t => weakPoint_injective (Prod.ext (H.map_one_left t) (J.map_one_left t))
              prop' := ?_ }⟩
    intro t s hs
    exact weakPoint_injective (Prod.ext (H.prop' t s hs) (J.prop' t s hs))

private abbrev baseLoop (B : BasedCW.{u}) := Path B.point B.point

/-- Project the based loops of the weak product to the pair of based loops. -/
def weakLoopsToProduct (B : BasedCW.{u}) :
    fiber (productBasedCW B) ⟶ productSpace (fiber B) (fiber B) :=
  TopCat.ofHom ⟨fun γ =>
      (γ.map (continuous_fst.comp (weakProductToProduct B)),
       γ.map (continuous_snd.comp (weakProductToProduct B))),
    by
      have hc : Continuous (fun xt : baseLoop (productBasedCW B) × unitInterval => xt.1 xt.2) :=
        (Path.continuous_uncurry_iff (g := (id : baseLoop (productBasedCW B) → _))).mpr continuous_id
      have h₁ : Continuous (fun xt : baseLoop (productBasedCW B) × unitInterval => (xt.1 xt.2).point.1) :=
        (continuous_fst.comp (weakProductToProduct B)).comp hc
      have h₂ : Continuous (fun xt : baseLoop (productBasedCW B) × unitInterval => (xt.1 xt.2).point.2) :=
        (continuous_snd.comp (weakProductToProduct B)).comp hc
      apply Continuous.prodMk
      · apply Path.continuous_uncurry_iff.mp
        exact h₁
      · apply Path.continuous_uncurry_iff.mp
        exact h₂⟩

theorem weakLoopsToProduct_lift (B : BasedCW.{u}) {X : Type u}
    [TopologicalSpace X] [CompactSpace X]
    (f : C(X, productSpace (fiber B) (fiber B))) :
    ∃ g : C(X, fiber (productBasedCW B)), ∀ x, weakLoopsToProduct B (g x) = f x := by
  change C(X, baseLoop B × baseLoop B) at f
  let γ (x : X) : Path (productBasedCW B).point (productBasedCW B).point := {
    toFun t := ⟨((f x).1 t, (f x).2 t)⟩
    continuous_toFun := continuous_to_weakProduct_of_compact B _
      ((f x).1.continuous.prodMk (f x).2.continuous)
    source' := weakPoint_injective (Prod.ext (f x).1.source (f x).2.source)
    target' := weakPoint_injective (Prod.ext (f x).1.target (f x).2.target) }
  have c₁ : Continuous (fun xt : X × unitInterval => (f xt.1).1 xt.2) :=
    (Path.continuous_uncurry_iff (g := fun x => (f x).1)).mpr f.continuous.fst
  have c₂ : Continuous (fun xt : X × unitInterval => (f xt.1).2 xt.2) :=
    (Path.continuous_uncurry_iff (g := fun x => (f x).2)).mpr f.continuous.snd
  exact ⟨⟨γ, (Path.continuous_uncurry_iff (g := γ)).mp
    (continuous_to_weakProduct_of_compact B _ (c₁.prodMk c₂))⟩, fun x =>
      Prod.ext (Path.ext (funext fun _ => rfl)) (Path.ext (funext fun _ => rfl))⟩

theorem weakLoopsToProduct_isIso_homology (B : BasedCW.{u}) (k : ℤ) :
    IsIso ((homologyFunctor F₂ k).map (weakLoopsToProduct B)) := by
  have h : IsIso (TopCat.toSSet.map (weakLoopsToProduct B)) := by
    apply bijective_singular_of_compact_lift
    · intro x y h
      apply Path.ext
      funext t
      exact weakPoint_injective (Prod.ext
        (congrArg (fun p : baseLoop B × baseLoop B => p.1 t) h)
        (congrArg (fun p : baseLoop B × baseLoop B => p.2 t) h))
    · intro T _ _ f
      -- The simplex parameter has universe zero, independently of the target.
      let f' : C(ULift.{u} T, productSpace (fiber B) (fiber B)) :=
        f.comp ⟨ULift.down, continuous_uliftDown⟩
      obtain ⟨g, hg⟩ := weakLoopsToProduct_lift B f'
      exact ⟨g.comp ⟨ULift.up, continuous_uliftUp⟩, fun t => hg ⟨t⟩⟩
  change IsIso ((P202Specs.SingularChains.homologyFunctor F₂ F₂ k).map (weakLoopsToProduct B))
  dsimp only [P202Specs.SingularChains.homologyFunctor, P202Specs.SingularChains.ordinaryFunctor,
    P202Specs.SingularChains.chainFunctor, Functor.comp_map]
  infer_instance

end WeakProductLoops

section DiagonalTransport

open Set
open JointGeometry.PathLayers.Specs (skeletonBelow layer)
open ProductDiagonalSpecs (WeakProduct)
open private productBasedCW weakPoint_injective productCW_skeleton
  diagonalToWeak_continuous pathLiftValue clampTime_subtype from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductDiagonal

/-- The ordinary reparametrization homotopy for associativity of paths,
with the same time change in every member of a continuous family. -/
private def pathAssocTime : C(unitInterval × unitInterval, unitInterval) := by
  let f (st : unitInterval × unitInterval) : ℝ :=
    (1 - (st.1 : ℝ)) * Path.Homotopy.transAssocReparamAux st.2 + (st.1 : ℝ) * (st.2 : ℝ)
  refine ⟨fun st => ⟨f st, ?_⟩, ?_⟩
  · apply (convex_Icc (𝕜 := ℝ) 0 1) (Path.Homotopy.transAssocReparamAux_mem_I st.2)
      st.2.property
    · linarith [st.1.property.2]
    · exact st.1.property.1
    · ring
  · apply Continuous.subtype_mk
    dsimp [f]
    fun_prop

private theorem pathAssocTime_zero (t : unitInterval) :
    pathAssocTime (0,t) = ⟨Path.Homotopy.transAssocReparamAux t,
      Path.Homotopy.transAssocReparamAux_mem_I t⟩ := by
  apply Subtype.ext
  change (1 - 0) * Path.Homotopy.transAssocReparamAux t + 0 * (t : ℝ) = _
  ring

@[simp] private theorem pathAssocTime_one (t : unitInterval) : pathAssocTime (1,t) = t := by
  apply Subtype.ext
  change (1 - 1) * Path.Homotopy.transAssocReparamAux t + 1 * (t : ℝ) = (t : ℝ)
  ring

@[simp] private theorem pathAssocTime_at_zero (s : unitInterval) : pathAssocTime (s,0) = 0 := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * Path.Homotopy.transAssocReparamAux 0 + (s : ℝ) * 0 = 0
  simp [Path.Homotopy.transAssocReparamAux_zero]

@[simp] private theorem pathAssocTime_at_one (s : unitInterval) : pathAssocTime (s,1) = 1 := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * Path.Homotopy.transAssocReparamAux 1 + (s : ℝ) * 1 = 1
  rw [Path.Homotopy.transAssocReparamAux_one]
  ring

private theorem pathAssocTime_at_zeroHomotopy {X : Type u} [TopologicalSpace X]
    {a b c d : X} (p : Path a b) (q : Path b c) (r : Path c d) (t : unitInterval) :
    (p.trans (q.trans r)) (pathAssocTime (0,t)) = ((p.trans q).trans r) t := by
  rw [pathAssocTime_zero]
  exact congrArg (fun k : Path a d => k t) (Path.Homotopy.trans_assoc_reparam p q r).symm

private def endpointTrack {W : BasedCW.{u}} {S : Type v} [TopologicalSpace S]
    (H : C(unitInterval × S, W.toBasedSpace)) (x : S) :
    Path (H (0,x)) (H (1,x)) :=
  ⟨H.comp ⟨fun t => (t,x), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩

private theorem liftPathHomotopy_one_eq_trans {W : BasedCW.{u}} {S : Type v} [TopologicalSpace S]
    (γ : C(S, pathSpace W)) (H : C(unitInterval × S, W.toBasedSpace))
    (h : ∀ x : S, H (0,x) = (γ x).val 1) (x : S) (t : unitInterval) :
    (liftPathHomotopy γ H h (1,x)).val t =
      ((⟨(γ x).val, (γ x).property, (h x).symm⟩ : Path W.point (H (0,x))).trans
        (endpointTrack H x)) t := by
  change pathLiftValue γ H 1 x t = _
  rw [Path.trans_apply]
  have h₂ : (t : ℝ) * (1 + (↑(1 : unitInterval) : ℝ)) = 2 * (t : ℝ) := by
    change (t : ℝ) * (1+1) = 2 * (t : ℝ)
    ring
  dsimp only [pathLiftValue]
  rw [h₂]
  by_cases ht : (t : ℝ) ≤ 1/2
  · have ht' : 2 * (t : ℝ) ≤ 1 := by linarith
    rw [ite_eq_left ht', dite_eq_left ht]
    exact congrArg (γ x).val (clampTime_subtype ⟨2 * (t : ℝ), ⟨mul_nonneg (by norm_num) t.property.1, ht'⟩⟩)
  · have ht' : ¬ 2 * (t : ℝ) ≤ 1 := by intro hle; apply ht; linarith
    rw [ite_eq_right ht', dite_eq_right ht]
    exact congrArg (fun t => H (t,x))
      (clampTime_subtype ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.property.2]⟩⟩)

private def weakDiagonalOnPaths (B : BasedCW.{u}) :
    C(pathSpace B, pathSpace (productBasedCW B)) := by
  let d : C(B.toBasedSpace, WeakProduct B) :=
    ⟨fun x => ⟨(x,x)⟩, diagonalToWeak_continuous B⟩
  refine ⟨fun x => ⟨d.comp x.val, congrArg d x.property⟩, ?_⟩
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact d.continuous.comp ((continuous_subtype_val.comp continuous_fst).eval continuous_snd)

/-- Lift the base diagonal homotopy within the path space of the weak
product, starting at the diagonal on paths. -/
def weakDiagonalLift (B : BasedCW.{u}) (H : C(unitInterval × B.toBasedSpace, WeakProduct B))
    (h₀ : ∀ x, (H (0,x)).point = (x,x)) :
    C(unitInterval × pathSpace B, pathSpace (productBasedCW B)) :=
  liftPathHomotopy (weakDiagonalOnPaths B)
    (H.comp ⟨fun tx => (tx.1, endpoint B tx.2),
      continuous_fst.prodMk ((endpoint B).hom.continuous.comp continuous_snd)⟩)
    (fun x => weakPoint_injective (h₀ (endpoint B x)))

theorem endpoint_weakDiagonalLift (B : BasedCW.{u})
    (H : C(unitInterval × B.toBasedSpace, WeakProduct B))
    (h₀ : ∀ x, (H (0,x)).point = (x,x)) (t : unitInterval) (x : pathSpace B) :
    endpoint (productBasedCW B) (weakDiagonalLift B H h₀ (t,x)) = H (t, endpoint B x) :=
  endpoint_liftPathHomotopy _ _ _ t x

/-- The terminal lift preserves the index of the endpoint skeleton. -/
theorem weakDiagonalLift_mapsTo_stage (B : BasedCW.{u})
    (H : C(unitInterval × B.toBasedSpace, WeakProduct B))
    (h₀ : ∀ x, (H (0,x)).point = (x,x))
    (h₁ : ∀ n, MapsTo (fun x => (H (1,x)).point) (skeletonBelow B n)
      (ProductDiagonalSpecs.baseProductStage B n)) (n : ℕ) :
    MapsTo (fun x => weakDiagonalLift B H h₀ (1,x)) (stageSet (endpoint B) n)
      (stageSet (endpoint (productBasedCW B)) n) := by
  intro x hx
  change endpoint (productBasedCW B) (weakDiagonalLift B H h₀ (1,x)) ∈
    skeletonBelow (productBasedCW B) n
  rw [endpoint_weakDiagonalLift]
  have hs : skeletonBelow (productBasedCW B) n =
      WeakProduct.point ⁻¹' ProductDiagonalSpecs.baseProductStage B n := productCW_skeleton B n
  rw [hs]
  exact h₁ n hx

end DiagonalTransport

section WeakDiagonalAction

open Set
open JointGeometry.PathLayers.Specs (skeletonBelow layer fiber emptyPair)
open JointGeometry.PathLayers (layerLoopAction prependLoop endpoint_prependLoop)
open JointGeometry.Homology.Specs (Pair)
open ProductDiagonalSpecs (WeakProduct)
open P202Specs.PrismHomotopy (PairHomotopy)
open Top03Specs.HomologyCrossProduct (unionPair)
open Top03.Products.Expected (productPairMap)
open private productBasedCW weakPoint_injective diagonalToWeak_continuous productCW_skeleton from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductDiagonal

variable (B : BasedCW.{u})

private def weakBaseDiagonal : C(B.toBasedSpace, WeakProduct B) :=
  ⟨fun x => ⟨(x,x)⟩, diagonalToWeak_continuous B⟩

/-- A based loop projects under the weak diagonal to the diagonal loop. -/
def weakDiagonalOnLoops : fiber B ⟶ fiber (productBasedCW B) :=
  TopCat.ofHom ⟨fun x => (show Path B.point B.point from x).map (weakBaseDiagonal B).continuous,
    Path.continuous_uncurry_iff.mp ((weakBaseDiagonal B).continuous.comp
      ((Path.continuous_uncurry_iff (g := (id : Path B.point B.point → _))).mpr continuous_id))⟩

section Lift
variable (H : C(unitInterval × B.toBasedSpace, WeakProduct B))
  (h₀ : ∀ x, (H (0,x)).point = (x,x))
  (h₁ : ∀ n, MapsTo (fun x => (H (1,x)).point) (skeletonBelow B n)
    (ProductDiagonalSpecs.baseProductStage B n))

/-- The terminal weak lift induces a map of skeletal layer pairs. -/
def weakDiagonalOnLayer (n : ℕ) :
    layer (endpoint B) n ⟶ layer (endpoint (productBasedCW B)) n :=
  P202Specs.RelativeFundamentalClass.CollarLocalization.subspacePairMap
    ((weakDiagonalLift B H h₀).comp ⟨fun x => (1,x), continuous_const.prodMk continuous_id⟩)
    (weakDiagonalLift_mapsTo_stage B H h₀ h₁ n)
    (weakDiagonalLift_mapsTo_stage B H h₀ h₁ (n+1))

private def weakDiagonalEndpointTrack (x : B.toBasedSpace) :
    Path (H (0,x)) (H (1,x)) :=
  ⟨H.comp ⟨fun t => (t,x), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩

private def weakDiagonalInputPath (x : pathSpace B) :
    Path (productBasedCW B).point (H (0, endpoint B x)) :=
  ⟨(weakBaseDiagonal B).comp x.val, congrArg (weakBaseDiagonal B) x.property,
    weakPoint_injective (h₀ (endpoint B x)).symm⟩

private theorem weakDiagonalLift_one_eval (x : pathSpace B) (t : unitInterval) :
    (weakDiagonalLift B H h₀ (1,x)).val t =
      ((weakDiagonalInputPath B H h₀ x).trans
        (weakDiagonalEndpointTrack B H (endpoint B x))).toFun t := by
  exact liftPathHomotopy_one_eq_trans _ _ _ x t

private def loopActionBefore (n : ℕ) :
    unionPair (layer (endpoint B) n) (emptyPair (fiber B)) ⟶
      layer (endpoint (productBasedCW B)) n :=
  layerLoopAction B n ≫ weakDiagonalOnLayer B H h₀ h₁ n

private def loopActionAfter (n : ℕ) :
    unionPair (layer (endpoint B) n) (emptyPair (fiber B)) ⟶
      layer (endpoint (productBasedCW B)) n :=
  (productPairMap (weakDiagonalOnLayer B H h₀ h₁ n)
    (⟨weakDiagonalOnLoops B, fun _ h => (notMem_empty _ h).elim⟩ :
      emptyPair (fiber B) ⟶ emptyPair (fiber (productBasedCW B)))).unionMap ≫
    layerLoopAction (productBasedCW B) n

private theorem pathTrans_toFun {X : Type u} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) (t : unitInterval) :
    (p.trans q).toFun t =
      if h : (t : ℝ) ≤ 1/2 then p.toFun ⟨2*t, ⟨by linarith [t.property.1], by linarith⟩⟩
      else q.toFun ⟨2*t-1, ⟨by linarith, by linarith [t.property.2]⟩⟩ :=
  Path.trans_apply p q t

private theorem actionAfter_eval (n : ℕ)
    (x : (unionPair (layer (endpoint B) n) (emptyPair (fiber B))).space) (t : unitInterval) :
    ((loopActionAfter B H h₀ h₁ n).map x).val.val t =
      ((show Path (productBasedCW B).point (productBasedCW B).point from weakDiagonalOnLoops B x.2).trans
        ((weakDiagonalInputPath B H h₀ x.1.val).trans
          (weakDiagonalEndpointTrack B H (endpoint B x.1.val)))).toFun t := by
  change (((show Path (productBasedCW B).point (productBasedCW B).point from weakDiagonalOnLoops B x.2).trans
    (⟨(weakDiagonalLift B H h₀ (1,x.1.val)).val, _, _⟩ : Path _ _)).toFun t) = _
  erw [pathTrans_toFun, pathTrans_toFun]
  split_ifs
  · rfl
  · exact weakDiagonalLift_one_eval B H h₀ _ _

private theorem actionBefore_eval (n : ℕ)
    (x : (unionPair (layer (endpoint B) n) (emptyPair (fiber B))).space) (t : unitInterval) :
    ((loopActionBefore B H h₀ h₁ n).map x).val.val t =
      (((show Path (productBasedCW B).point (productBasedCW B).point from weakDiagonalOnLoops B x.2).trans
        (weakDiagonalInputPath B H h₀ x.1.val)).trans
          (weakDiagonalEndpointTrack B H (endpoint B x.1.val))).toFun t := by
  change (weakDiagonalLift B H h₀ (1,prependLoop B (x.1.val,x.2))).val t = _
  rw [weakDiagonalLift_one_eval]
  erw [pathTrans_toFun, pathTrans_toFun]
  split_ifs
  · change weakBaseDiagonal B (((show Path B.point B.point from x.2).trans
      (⟨x.1.val.val, x.1.val.property, rfl⟩ : Path B.point (endpoint B x.1.val))).toFun _) = _
    erw [pathTrans_toFun, pathTrans_toFun]
    split_ifs <;> rfl
  · exact congrArg (fun y => H (_, y)) (endpoint_prependLoop B x.1.val x.2)

/-- Appending the lifted base track commutes with prepending the fiber loop
up to a pair homotopy, using only a time change of the resulting path. -/
def weakDiagonalLayer_actionHomotopy (n : ℕ) :
    PairHomotopy (loopActionBefore B H h₀ h₁ n) (loopActionAfter B H h₀ h₁ n) := by
  let W := productBasedCW B
  let S := (unionPair (layer (endpoint B) n) (emptyPair (fiber B))).space
  let Q := layer (endpoint W) n
  let R := loopActionAfter B H h₀ h₁ n
  let K (sx : unitInterval × S) : C(unitInterval, WeakProduct B) :=
    (R.map sx.2).val.val.comp (pathAssocTime.comp
      ⟨fun t => (sx.1,t), continuous_const.prodMk continuous_id⟩)
  have cK : Continuous (fun sx => K sx) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have c₁ : Continuous (fun y : Q.space => (y.val : pathSpace W)) := continuous_subtype_val
    have c₂ : Continuous (fun y : pathSpace W => (y.val : C(unitInterval, WeakProduct B))) :=
      continuous_subtype_val
    have c : Continuous (fun sx : (unitInterval × S) × unitInterval =>
        (R.map sx.1.2).val.val) :=
      (c₂.comp c₁).comp
        (R.map.hom.continuous.comp (continuous_snd.comp continuous_fst))
    exact c.eval (pathAssocTime.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      continuous_snd))
  have hpoint (sx : unitInterval × S) : K sx 0 = W.point := by
    change (R.map sx.2).val.val (pathAssocTime (sx.1,0)) = W.point
    rw [pathAssocTime_at_zero]
    exact (R.map sx.2).val.property
  have hend (sx : unitInterval × S) : K sx 1 = (R.map sx.2).val.val 1 := by
    change (R.map sx.2).val.val (pathAssocTime (sx.1,1)) = _
    rw [pathAssocTime_at_one]
  have hstage (sx : unitInterval × S) : K sx 1 ∈ skeletonBelow W (n+1) :=
    hend sx ▸ (R.map sx.2).property
  let G (sx : unitInterval × S) : Q.space := ⟨⟨K sx, hpoint sx⟩, hstage sx⟩
  refine ⟨⟨⟨G, (cK.subtype_mk hpoint).subtype_mk hstage⟩, ?_, ?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    ext t
    change (R.map x).val.val (pathAssocTime (0,t)) = _
    exact (actionAfter_eval B H h₀ h₁ n x _).trans
      ((pathAssocTime_at_zeroHomotopy _ _ _ _).trans (actionBefore_eval B H h₀ h₁ n x t).symm)
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    ext t
    change (R.map x).val.val (pathAssocTime (1,t)) = _
    rw [pathAssocTime_one]
  · intro t x
    change K (t,x.val) 1 ∈ skeletonBelow W n
    rw [hend]
    exact R.mapsTo x.property


open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs (H HR homologyFunctor relativeHomologyFunctor)
open JointGeometry.PathLayers (loopActionHomology layerEndpointMap diskLift_factors_through_loopAction
  loopActionHomology_disk)
open JointGeometry.PathLayers.Specs (Cell disk diskProduct characteristic IsDiskLift cellProbe)
open Top03Specs.HomologyCrossProduct (homologyCrossProduct absoluteToRelative)
open scoped TensorProduct

private theorem absoluteToRelative_natural {P Q : Pair.{u}} (f : P ⟶ Q)
    (n : ℕ) (x : JointGeometry.Homology.Specs.H F₂ P.space n) :
    (relativeHomologyFunctor F₂ n).map f (absoluteToRelative F₂ P n x) =
      absoluteToRelative F₂ Q n ((homologyFunctor F₂ n).map f.map x) := by
  let K := P202Specs.SingularChains.ordinaryFunctor F₂ F₂
    -- The comparison is the natural square for the quotient maps.
  have h := P202Specs.RelativeSingularChains.projection_map K f
  have he := congrArg (HomologicalComplex.homologyMap · (n : ℤ)) h
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at he
  exact ConcreteCategory.congr_hom he x

/-- The lifted cellular diagonal commutes with the loop action on relative
homology after applying the diagonal to the loop class. -/
theorem weakDiagonalOnLayer_loopAction (p q : ℕ)
    (x : HR F₂ (layer (endpoint B) p) p) (z : JointGeometry.Homology.Specs.H F₂ (fiber B) q) :
    (relativeHomologyFunctor F₂ ((p+q : ℕ) : ℤ)).map (weakDiagonalOnLayer B H h₀ h₁ p)
        (loopActionHomology B p q z x) =
      loopActionHomology (productBasedCW B) p q
        ((homologyFunctor F₂ q).map (weakDiagonalOnLoops B) z)
        ((relativeHomologyFunctor F₂ p).map (weakDiagonalOnLayer B H h₀ h₁ p) x) := by
  let W := productBasedCW B
  let f := weakDiagonalOnLayer B H h₀ h₁ p
  let g : emptyPair (fiber B) ⟶ emptyPair (fiber W) :=
    ⟨weakDiagonalOnLoops B, fun _ h => (notMem_empty _ h).elim⟩
  let F := relativeHomologyFunctor F₂ ((p+q : ℕ) : ℤ)
  let y := absoluteToRelative F₂ (emptyPair (fiber B)) q z
  let w : F.obj (unionPair (layer (endpoint B) p) (emptyPair (fiber B))) :=
    homologyCrossProduct F₂ (layer (endpoint B) p) (emptyPair (fiber B)) p q
    (x ⊗ₜ[F₂] y)
  have hH : F.map (loopActionBefore B H h₀ h₁ p) = F.map (loopActionAfter B H h₀ h₁ p) :=
    (P202.PrismHomotopy.relativeHomology F₂ F₂
      (weakDiagonalLayer_actionHomotopy B H h₀ h₁ p) ((p+q : ℕ) : ℤ)).1
  have hnat := LinearMap.congr_fun (Top03.Products.homologyCrossProduct_natural F₂ f g p q)
    (x ⊗ₜ[F₂] y)
  change F.map (productPairMap f g).unionMap w =
    homologyCrossProduct F₂ (layer (endpoint W) p) (emptyPair (fiber W)) p q
      (((relativeHomologyFunctor F₂ p).map f x) ⊗ₜ[F₂]
        ((relativeHomologyFunctor F₂ q).map g y)) at hnat
  have hg := absoluteToRelative_natural g q z
  change F.map f (F.map (layerLoopAction B p) w) =
    F.map (layerLoopAction W p) (homologyCrossProduct F₂ (layer (endpoint W) p)
      (emptyPair (fiber W)) p q
        (((relativeHomologyFunctor F₂ p).map f x) ⊗ₜ[F₂]
          (absoluteToRelative F₂ (emptyPair (fiber W)) q
            ((homologyFunctor F₂ q).map g.map z))))
  calc
    _ = F.map (loopActionBefore B H h₀ h₁ p) w :=
      (ConcreteCategory.congr_hom (F.map_comp (layerLoopAction B p) f) w).symm
    _ = F.map (loopActionAfter B H h₀ h₁ p) w := ConcreteCategory.congr_hom hH w
    _ = F.map (layerLoopAction W p) (F.map (productPairMap f g).unionMap w) :=
      ConcreteCategory.congr_hom (F.map_comp (productPairMap f g).unionMap (layerLoopAction W p)) w
    _ = _ := by
      rw [hnat]
      exact congrArg (fun a => F.map (layerLoopAction W p)
        (homologyCrossProduct F₂ (layer (endpoint W) p) (emptyPair (fiber W)) p q
          (((relativeHomologyFunctor F₂ p).map f x) ⊗ₜ[F₂] a))) hg

/-- Evaluation at the endpoint commutes with the lifted map of layer pairs. -/
def weakDiagonalOnBaseLayer (p : ℕ) :
    layer (𝟙 B.space) p ⟶ layer (𝟙 (productBasedCW B).space) p := by
  let W := productBasedCW B
  let g : C(B.toBasedSpace, W.toBasedSpace) :=
    H.comp ⟨fun x => (1,x), continuous_const.prodMk continuous_id⟩
  have hg (n : ℕ) : MapsTo g (stageSet (𝟙 B.space) n) (stageSet (𝟙 W.space) n) := by
    intro x hx
    change g x ∈ skeletonBelow W n
    have h : skeletonBelow W n = WeakProduct.point ⁻¹' ProductDiagonalSpecs.baseProductStage B n :=
      productCW_skeleton B n
    rw [h]
    exact h₁ n hx
  exact P202Specs.RelativeFundamentalClass.CollarLocalization.subspacePairMap g (hg p) (hg (p+1))

theorem weakDiagonalOnLayer_endpoint (p : ℕ) :
    weakDiagonalOnLayer B H h₀ h₁ p ≫ layerEndpointMap (productBasedCW B) p =
      layerEndpointMap B p ≫ weakDiagonalOnBaseLayer B H h₁ p := by
  apply P202Specs.RelativeSingularChains.PairMap.ext
  apply TopCat.ext
  intro x
  apply Subtype.ext
  exact endpoint_weakDiagonalLift B H h₀ 1 x.val

/-- For a characteristic disk probe the lifted diagonal sends its loop
factor through the loop diagonal, and its section class through the layer map. -/
theorem weakDiagonalOnLayer_cellProbe (p q : ℕ) (i : Cell B p)
    (g : HR F₂ (disk p) p) (l : diskProduct B p ⟶ layer (endpoint B) p)
    (hl : IsDiskLift B p i l) (z : JointGeometry.Homology.Specs.H F₂ (fiber B) q) :
    ∃ s : disk p ⟶ layer (endpoint B) p,
      s ≫ layerEndpointMap B p = characteristic B p i ∧
      (relativeHomologyFunctor F₂ ((p+q : ℕ) : ℤ)).map (weakDiagonalOnLayer B H h₀ h₁ p)
        (cellProbe B p q g l z) =
      loopActionHomology (productBasedCW B) p q
        ((homologyFunctor F₂ q).map (weakDiagonalOnLoops B) z)
        ((relativeHomologyFunctor F₂ p).map (s ≫ weakDiagonalOnLayer B H h₀ h₁ p) g) := by
  obtain ⟨s, hbase, hs⟩ := diskLift_factors_through_loopAction B p i l hl
  refine ⟨s, hbase, ?_⟩
  rw [← hs, ← loopActionHomology_disk]
  rw [weakDiagonalOnLayer_loopAction, Functor.map_comp, ModuleCat.comp_apply]


/-- In the weak product's layer coordinates the coefficients of the lifted
disk are exactly the cellular coefficients of the map on the base. Each
coefficient carries the same diagonal image of the loop class. -/
theorem weakDiagonalOnLayer_probe_sum [SimplyConnectedSpace B.toBasedSpace]
    (p q : ℕ) (i : Cell B p) (g : HR F₂ (disk p) p)
    (l : diskProduct B p ⟶ layer (endpoint B) p) (hl : IsDiskLift B p i l)
    (z : JointGeometry.Homology.Specs.H F₂ (fiber B) q)
    (gW : HR F₂ (disk p) p)
    (bW : Module.Basis (Cell (productBasedCW B) p) F₂
      (HR F₂ (layer (𝟙 (productBasedCW B).space) p) p))
    (hbW : ∀ j, bW j = (relativeHomologyFunctor F₂ p).map
      (characteristic (productBasedCW B) p j) gW)
    (lW : Cell (productBasedCW B) p → (diskProduct (productBasedCW B) p ⟶
      layer (endpoint (productBasedCW B)) p))
    (hlW : ∀ j, IsDiskLift (productBasedCW B) p j (lW j)) :
    let c := bW.repr ((relativeHomologyFunctor F₂ p).map
      (characteristic B p i ≫ weakDiagonalOnBaseLayer B H h₁ p) g)
    (relativeHomologyFunctor F₂ ((p+q : ℕ) : ℤ)).map (weakDiagonalOnLayer B H h₀ h₁ p)
        (cellProbe B p q g l z) =
      c.sum (fun j a => a • cellProbe (productBasedCW B) p q gW (lW j)
        ((homologyFunctor F₂ q).map (weakDiagonalOnLoops B) z)) := by
  classical
  let W := productBasedCW B
  let : SimplyConnectedSpace W.toBasedSpace := weakProduct_simplyConnected B
  let F := relativeHomologyFunctor F₂ (p : ℤ)
  let δ := weakDiagonalOnBaseLayer B H h₁ p
  let δ' := weakDiagonalOnLayer B H h₀ h₁ p
  let ε := layerEndpointMap W p
  let c := bW.repr (F.map (characteristic B p i ≫ δ) g)
  let w := (homologyFunctor F₂ q).map (weakDiagonalOnLoops B) z
  obtain ⟨s, hs, hprobe⟩ := weakDiagonalOnLayer_cellProbe B H h₀ h₁ p q i g l hl z
  choose sec hbase hsection using fun j => diskLift_factors_through_loopAction W p j (lW j) (hlW j)
  let b (j : Cell W p) := F.map (sec j) gW
  have hb (j : Cell W p) : F.map ε (b j) = bW j := by
    change F.map ε (F.map (sec j) gW) = bW j
    rw [← ModuleCat.comp_apply, ← F.map_comp, hbase, hbW]
  have he : F.map (s ≫ δ') g = c.sum (fun j a => a • b j) := by
    apply layerEndpointMap_injective_of_simplyConnected W p
    change F.map ε (F.map (s ≫ δ') g) = (F.map ε).hom _
    rw [← ModuleCat.comp_apply, ← F.map_comp, Category.assoc,
      weakDiagonalOnLayer_endpoint, ← Category.assoc, hs]
    simp only [Finsupp.sum, map_sum, map_smul]
    change _ = Finset.sum c.support fun j => c j • F.map ε (b j)
    simp only [hb]
    exact (bW.linearCombination_repr (F.map (characteristic B p i ≫ δ) g)).symm
  have hbprobe (j : Cell W p) :
      loopActionHomology W p q w (b j) =
      cellProbe W p q gW (lW j) w := by
    rw [← hsection j]
    exact loopActionHomology_disk W p q (sec j) gW w
  change _ = c.sum _
  rw [hprobe, he]
  simp only [Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun a => c j • a) (hbprobe j)


open ExternalProductSpecs (total)

/-- The weak cellular lift, viewed in the ordinary product of path spaces. -/
def weakDiagonalProductMap : pathSpace B ⟶ total B :=
  TopCat.ofHom ((weakDiagonalLift B H h₀).comp
    ⟨fun x => (1,x), continuous_const.prodMk continuous_id⟩) ≫ weakPathsToProduct B

include h₁ in
theorem weakDiagonalProductMap_mapsTo_stage (p : ℕ) :
    MapsTo (weakDiagonalProductMap B H h₀) (stageSet (endpoint B) p)
      (ProductDiagonalSpecs.endpointProductStage B p) :=
  fun _ hx => (weakPathsToProduct_mem_stage B p _).mpr
    (weakDiagonalLift_mapsTo_stage B H h₀ h₁ p hx)

def weakDiagonalProductHomotopy :
    TopCat.Homotopy (TopCat.ofHom (ProductDiagonalSpecs.diagonal (pathSpace B)))
      (weakDiagonalProductMap B H h₀) where
  toFun := (weakPathsToProduct B).hom.comp (weakDiagonalLift B H h₀)
  continuous_toFun := ((weakPathsToProduct B).hom.comp (weakDiagonalLift B H h₀)).continuous
  map_zero_left x := by
    change weakPathsToProduct B (weakDiagonalLift B H h₀ (0,x)) = (x,x)
    unfold weakDiagonalLift
    erw [liftPathHomotopy_zero]
    rfl
  map_one_left _ := rfl

theorem weakDiagonalProduct_layer (p : ℕ) :
    pathLayerMap B (weakDiagonalProductMap B H h₀)
      (weakDiagonalProductMap_mapsTo_stage B H h₀ h₁) p =
      weakDiagonalOnLayer B H h₀ h₁ p ≫ weakPathLayerToProduct B p := by
  apply P202Specs.RelativeSingularChains.PairMap.ext
  exact TopCat.ext fun _ => rfl

end Lift

end WeakDiagonalAction


section BaseProduct

open Set
open JointGeometry.PathLayers.Specs (Cell disk characteristic emptyPair)
open ProductDiagonalSpecs (WeakProduct baseProductStage)
open Top03Specs.HomologyCrossProduct (unionPair homologyCrossProduct)
open Top03.Products.Expected (productPairMap)
open RelativeShuffleSpecs (ProductCell productDiskIso cross)
open P202Specs.RelativeFundamentalClass.CollarLocalization (subspacePairMap)
open P202Specs.RelativeSingularChains (PairMap)
open private productBasedCW productCW_skeleton weakPoint_injective from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductDiagonal

private def weakBaseLayerToProduct (B : BasedCW.{u}) (n : ℕ) :
    layer (𝟙 (productBasedCW B).space) n ⟶ baseProductLayer B n :=
  subspacePairMap ⟨WeakProduct.point, JointGeometry.PathSerre.weakProductToProduct B⟩
    (fun _ hx => (Set.ext_iff.mp (productCW_skeleton B n) _).mp hx)
    (fun _ hx => (Set.ext_iff.mp (productCW_skeleton B (n+1)) _).mp hx)

private theorem weakBaseLayerToProduct_isIso (B : BasedCW.{u}) (n : ℕ) (k : ℤ) :
    IsIso ((relativeHomologyFunctor F₂ k).map (weakBaseLayerToProduct B n)) := by
  let f := weakBaseLayerToProduct B n
  have ha : IsIso (TopCat.toSSet.map f.map) := by
    apply bijective_singular_of_compact_lift
    · intro x y h
      exact Subtype.ext (weakPoint_injective (congrArg Subtype.val h))
    · intro T _ _ g
      have hg : Continuous (fun t : T => (⟨(g t).val⟩ : WeakProduct B)) :=
        continuous_to_weakProduct_of_compact B _ (continuous_subtype_val.comp g.continuous)
      have hm (t : T) : (⟨(g t).val⟩ : WeakProduct B) ∈
          skeletonBelow (productBasedCW B) (n+1) := by
        rw [show skeletonBelow (productBasedCW B) (n+1) =
          WeakProduct.point ⁻¹' baseProductStage B (n+1) from productCW_skeleton B (n+1)]
        exact (g t).property
      exact ⟨⟨fun t => ⟨⟨(g t).val⟩,hm t⟩, hg.subtype_mk hm⟩, fun t => Subtype.ext rfl⟩
  have hb : IsIso (TopCat.toSSet.map f.restrict) := by
    apply bijective_singular_of_compact_lift
    · intro x y h
      exact Subtype.ext (Subtype.ext (weakPoint_injective (congrArg (fun z => z.val.val) h)))
    · intro T _ _ g
      have hg : Continuous (fun t : T => (⟨(g t).val.val⟩ : WeakProduct B)) :=
        continuous_to_weakProduct_of_compact B _
          (continuous_subtype_val.comp ((baseProductLayer B n).inclusion.hom.continuous.comp g.continuous))
      have hm (t : T) : (⟨(g t).val.val⟩ : WeakProduct B) ∈
          skeletonBelow (productBasedCW B) (n+1) := by
        rw [show skeletonBelow (productBasedCW B) (n+1) =
          WeakProduct.point ⁻¹' baseProductStage B (n+1) from productCW_skeleton B (n+1)]
        exact (g t).val.property
      have hl (t : T) : (⟨(g t).val.val⟩ : WeakProduct B) ∈
          skeletonBelow (productBasedCW B) n := by
        rw [show skeletonBelow (productBasedCW B) n =
          WeakProduct.point ⁻¹' baseProductStage B n from productCW_skeleton B n]
        exact (g t).property
      exact ⟨⟨fun t => ⟨⟨⟨(g t).val.val⟩,hm t⟩,hl t⟩,
        (hg.subtype_mk hm).subtype_mk hl⟩, fun t => Subtype.ext (Subtype.ext rfl)⟩
  let K := P202Specs.SingularChains.ordinaryFunctor F₂ F₂
  have : IsIso (K.map f.map) := by
    dsimp only [K, P202Specs.SingularChains.ordinaryFunctor, P202Specs.SingularChains.chainFunctor,
      Functor.comp_map]
    infer_instance
  have : IsIso (K.map f.restrict) := by
    dsimp only [K, P202Specs.SingularChains.ordinaryFunctor, P202Specs.SingularChains.chainFunctor,
      Functor.comp_map]
    infer_instance
  have : IsIso (P202Specs.RelativeSingularChains.relativeMap K f) := by
    unfold P202Specs.RelativeSingularChains.relativeMap
    infer_instance
  change IsIso ((HomologicalComplex.homologyFunctor _ _ k).map
    (P202Specs.RelativeSingularChains.relativeMap K f))
  infer_instance

private def weakBaseLayerEquiv (B : BasedCW.{u}) (n : ℕ) :
    HR F₂ (layer (𝟙 (productBasedCW B).space) n) n ≃ₗ[F₂] HR F₂ (baseProductLayer B n) n :=
  letI := weakBaseLayerToProduct_isIso B n n
  (asIso ((relativeHomologyFunctor F₂ n).map (weakBaseLayerToProduct B n))).toLinearEquiv

private theorem productCharacteristic_projects (B : BasedCW.{u}) (i j : ℕ) (a : Cell B i)
    (b : Cell B j) :
    characteristic (productBasedCW B) (i+j) (⟨(⟨i,a⟩,⟨j,b⟩),rfl⟩ : ProductCell B (i+j)) ≫
      weakBaseLayerToProduct B (i+j) =
      (productDiskIso i j).hom ≫
        (productPairMap (characteristic B i a) (characteristic B j b)).unionMap ≫
        baseRectangleMap B i j := by
  apply PairMap.ext
  apply TopCat.ext
  intro x
  apply Subtype.ext
  rfl

private theorem map_productDiskGenerator
    (hgen : RelativeShuffleSpecs.Expected.diskGenerator.{u})
    {i j : ℕ} (x : HR F₂ (disk.{u} i) i) (y : HR F₂ (disk.{u} j) j)
    (g : HR F₂ (disk.{u} (i+j)) ((i+j : ℕ) : ℤ))
    (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0) :
    (relativeHomologyFunctor F₂ ((i+j : ℕ) : ℤ)).map (productDiskIso i j).hom g =
      cross (disk i) (disk j) i j x y := by
  let F := relativeHomologyFunctor F₂ ((i+j : ℕ) : ℤ)
  let e := productDiskIso.{u} i j
  let v := cross (disk i) (disk j) i j x y
  have h := disk_generator_eq (i+j) g (F.map e.inv v) hg (hgen i j x y hx hy)
  change F.map e.hom g = v
  rw [h, ← ModuleCat.comp_apply, ← F.map_comp, e.inv_hom_id, F.map_id, ModuleCat.id_apply]

private theorem weakBaseLayerEquiv_characteristic
    (hgen : RelativeShuffleSpecs.Expected.diskGenerator.{u}) (B : BasedCW.{u})
    (g : DiskGenerators B) (hg : ∀ n, g n ≠ 0) (n : ℕ) (c : ProductCell B n) :
    weakBaseLayerEquiv B n
      ((relativeHomologyFunctor F₂ n).map (characteristic (productBasedCW B) n c) (g n)) =
      baseRectangleClass B g n c := by
  obtain ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,hc⟩ := c
  change i+j=n at hc
  subst n
  let F := relativeHomologyFunctor F₂ ((i+j : ℕ) : ℤ)
  change F.map (weakBaseLayerToProduct B (i+j))
    (F.map (characteristic (productBasedCW B) (i+j) ⟨(⟨i,a⟩,⟨j,b⟩),rfl⟩) (g (i+j))) = _
  rw [← ModuleCat.comp_apply, ← F.map_comp, productCharacteristic_projects,
    F.map_comp, F.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply,
    map_productDiskGenerator hgen (g i) (g j) (g (i+j)) (hg i) (hg j) (hg (i+j))]
  exact congrArg (F.map (baseRectangleMap B i j))
    (LinearMap.congr_fun (Top03.Products.homologyCrossProduct_natural F₂
      (characteristic B i a) (characteristic B j b) i j) (g i ⊗ₜ[F₂] g j))

theorem baseProductBasis_conditional (hgen : RelativeShuffleSpecs.Expected.diskGenerator.{u}) :
    ProductProbeSpecs.Expected.baseProductBasis.{u} := by
  intro B g hg n
  obtain ⟨g', b, hg', hb⟩ := JointGeometry.PathLayers.exists_base_layer_basis (productBasedCW B) n
  refine ⟨b.map (weakBaseLayerEquiv B n), fun c => ?_⟩
  change weakBaseLayerEquiv B n (b c) = _
  rw [hb (show Cell (productBasedCW B) n from c), disk_generator_eq n g' (g n) hg' (hg n)]
  exact weakBaseLayerEquiv_characteristic hgen B g hg n c

end BaseProduct

open P202Specs.AlexanderWhitney (Diagonal) in
theorem fiberCross_lof (B : BasedCW.{u}) (r s : ℕ)
    (x : LoopTensor B (r,s)) :
    fiberCross B (r+s) (DirectSum.lof F₂ (Diagonal (r+s))
      (fun d => LoopTensor B d.val) ⟨(r,s),rfl⟩ x) =
      Top03Specs.HomologyCrossProduct.homologyCrossProduct F₂ (LoopPair B) (LoopPair B) r s x := by
  classical
  unfold fiberCross
  erw [DirectSum.toModule_lof]
  rfl

open P202Specs.AlexanderWhitney (Diagonal) in
theorem fiberCrossBijective_conditional : ProductProbeSpecs.Expected.fiberCrossBijective.{u} := by
  classical
  intro B q
  obtain ⟨e, he⟩ := JointGeometry.PathLayers.exists_openProductHomologyEquiv
    ⟨LoopPair B, isOpen_empty⟩ ⟨LoopPair B, isOpen_empty⟩
  have h : fiberCross B q = (e q).toLinearMap := by
    apply DirectSum.linearMap_ext
    rintro ⟨⟨r,s⟩,h⟩
    change r+s=q at h
    subst q
    apply LinearMap.ext
    intro x
    exact (fiberCross_lof B r s x).trans (LinearMap.congr_fun (he r s) x).symm
  rw [h]
  exact (e q).bijective


section ProductRectangles

open Set
open JointGeometry.PathLayers.Specs (Cell disk characteristic fiber emptyPair diskProduct IsDiskLift cellProbe)
open JointGeometry.Homology.Specs (H homologyFunctor)
open JointGeometry.PathLayers (layerEndpointMap layerLoopAction prependLoop diskLift_factors_through_loopAction)
open ProductDiagonalSpecs (WeakProduct baseProductStage)
open Top03Specs.HomologyCrossProduct (unionPair homologyCrossProduct absoluteToRelative)
open Top03.Products.Expected (productPairMap)
open RelativeShuffleSpecs (ProductCell productDiskIso cross interchange)
open P202Specs.RelativeSingularChains (PairMap)
open P202Specs.AlexanderWhitney (Diagonal productSpace)
open ExternalProductSpecs (productLayer rectangleLayerMap rectangleCross total)
open private productBasedCW productCW_skeleton weakPoint_injective from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductDiagonal

private abbrev fiberProductEmpty (B : BasedCW.{u}) := emptyPair (productSpace (fiber B) (fiber B))

private def loopUnionToEmpty (B : BasedCW.{u}) :
    unionPair (LoopPair B) (LoopPair B) ⟶ fiberProductEmpty B :=
  ⟨𝟙 _, fun _ hx => hx.elim False.elim False.elim⟩

private def weakLoopPairMap (B : BasedCW.{u}) :
    LoopPair (productBasedCW B) ⟶ fiberProductEmpty B :=
  ⟨weakLoopsToProduct B, fun _ hx => False.elim hx⟩

private def undoInterchange (P Q : Pair.{u}) (U V : TopCat.{u}) :
    unionPair (unionPair P Q) (emptyPair (productSpace U V)) ⟶
      unionPair (unionPair P (emptyPair U)) (unionPair Q (emptyPair V)) :=
  ⟨TopCat.ofHom ⟨fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)), by fun_prop⟩,
    fun _ hx => (hx.resolve_right (notMem_empty _)).elim
      (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))⟩

private theorem interchange_undo (P Q : Pair.{u}) (U V : TopCat.{u}) :
    interchange P Q U V ≫ undoInterchange P Q U V = 𝟙 _ := by
  apply PairMap.ext
  exact TopCat.ext fun _ => rfl

private abbrev rectangleDiskMap (B : BasedCW.{u}) (i j : ℕ)
    (l₁ : diskProduct B i ⟶ layer (endpoint B) i)
    (l₂ : diskProduct B j ⟶ layer (endpoint B) j) :=
  (productPairMap l₁ l₂).unionMap ≫ rectangleLayerMap B i j

private abbrev splitDiskLoopMap (B : BasedCW.{u}) (i j : ℕ) :=
  (productPairMap (productDiskIso.{u} i j).hom (weakLoopPairMap B)).unionMap

private theorem exists_rectangleDiskLift (B : BasedCW.{u}) (i j : ℕ)
    (a : Cell B i) (b : Cell B j)
    (l₁ : diskProduct B i ⟶ layer (endpoint B) i) (hl₁ : IsDiskLift B i a l₁)
    (l₂ : diskProduct B j ⟶ layer (endpoint B) j) (hl₂ : IsDiskLift B j b l₂) :
    ∃ lW : diskProduct (productBasedCW B) (i+j) ⟶ layer (endpoint (productBasedCW B)) (i+j),
      IsDiskLift (productBasedCW B) (i+j) (⟨(⟨i,a⟩,⟨j,b⟩),rfl⟩ : ProductCell B (i+j)) lW ∧
      lW ≫ weakPathLayerToProduct B (i+j) =
        splitDiskLoopMap B i j ≫ undoInterchange (disk i) (disk j) (fiber B) (fiber B) ≫
          rectangleDiskMap B i j l₁ l₂ := by
  let W := productBasedCW B
  let c : ProductCell B (i+j) := ⟨(⟨i,a⟩,⟨j,b⟩),rfl⟩
  let e := productDiskIso.{u} i j
  obtain ⟨s, hs, h₁⟩ := diskLift_factors_through_loopAction B i a l₁ hl₁
  obtain ⟨t, ht, h₂⟩ := diskLift_factors_through_loopAction B j b l₂ hl₂
  let K := (disk.{u} (i+j)).space
  let f : C(K, total B) :=
    ⟨fun x => ((s.map (e.hom.map x).1).val, (t.map (e.hom.map x).2).val),
      ((continuous_subtype_val.comp s.map.hom.continuous).comp
        (continuous_fst.comp e.hom.map.hom.continuous)).prodMk
      ((continuous_subtype_val.comp t.map.hom.continuous).comp
        (continuous_snd.comp e.hom.map.hom.continuous))⟩
  letI : CompactSpace K := inferInstanceAs (CompactSpace (ULift.{u} (JointGeometry.PathLayers.Specs.Disk (i+j))))
  obtain ⟨γ, hγ⟩ := weakPathsToProduct_lift B f
  have he (x : K) : endpoint W (γ x) = ((characteristic W (i+j) c).map x).val := by
    apply weakPoint_injective
    have h := congrArg (fun y : total B => (endpoint B y.1, endpoint B y.2)) (hγ x)
    change (endpoint W (γ x)).point =
      (endpoint B (s.map (e.hom.map x).1).val, endpoint B (t.map (e.hom.map x).2).val) at h
    have hs' := congrArg (fun m : disk i ⟶ layer (𝟙 B.space) i =>
      (m.map (e.hom.map x).1).val) hs
    have ht' := congrArg (fun m : disk j ⟶ layer (𝟙 B.space) j =>
      (m.map (e.hom.map x).2).val) ht
    change endpoint B (s.map (e.hom.map x).1).val = _ at hs'
    change endpoint B (t.map (e.hom.map x).2).val = _ at ht'
    rw [h, hs', ht']
    rfl
  have hm (x : K) : γ x ∈ stageSet (endpoint W) (i+j+1) := by
    change endpoint W (γ x) ∈ skeletonBelow W (i+j+1)
    rw [he]
    exact ((characteristic W (i+j) c).map x).property
  let sec : disk (i+j) ⟶ layer (endpoint W) (i+j) :=
    ⟨TopCat.ofHom ⟨fun x => ⟨γ x, hm x⟩, γ.continuous.subtype_mk hm⟩, fun x hx => by
      change endpoint W (γ x) ∈ skeletonBelow W (i+j)
      rw [he]
      exact (characteristic W (i+j) c).mapsTo hx⟩
  let lW := (productPairMap sec (𝟙 (emptyPair (fiber W)))).unionMap ≫ layerLoopAction W (i+j)
  refine ⟨lW, ⟨fun x => ⟨(γ x).val, (γ x).property, he x⟩, fun _ _ _ => rfl⟩, ?_⟩
  rw [← h₁, ← h₂]
  apply PairMap.ext
  apply TopCat.ext
  rintro ⟨x,z⟩
  apply Subtype.ext
  have hs' := congrArg Prod.fst (hγ x)
  have ht' := congrArg Prod.snd (hγ x)
  change (weakPathsToProduct B (γ x)).1 = (s.map (e.hom.map x).1).val at hs'
  change (weakPathsToProduct B (γ x)).2 = (t.map (e.hom.map x).2).val at ht'
  apply Prod.ext
  · apply Subtype.ext
    ext u
    change ((prependLoop W (γ x,z)).val u).point.1 =
      (prependLoop B ((s.map (e.hom.map x).1).val,(weakLoopsToProduct B z).1)).val u
    rw [← hs']
    change ((Path.trans z (⟨(γ x).val,(γ x).property,rfl⟩ : Path W.point (endpoint W (γ x)))).toFun u).point.1 =
      (Path.trans ((weakLoopsToProduct B z).1)
        (⟨(weakPathsToProduct B (γ x)).1.val,(weakPathsToProduct B (γ x)).1.property,rfl⟩ : Path _ _)).toFun u
    erw [pathTrans_toFun, pathTrans_toFun]
    split_ifs <;> rfl
  · apply Subtype.ext
    ext u
    change ((prependLoop W (γ x,z)).val u).point.2 =
      (prependLoop B ((t.map (e.hom.map x).2).val,(weakLoopsToProduct B z).2)).val u
    rw [← ht']
    change ((Path.trans z (⟨(γ x).val,(γ x).property,rfl⟩ : Path W.point (endpoint W (γ x)))).toFun u).point.2 =
      (Path.trans ((weakLoopsToProduct B z).2)
        (⟨(weakPathsToProduct B (γ x)).2.val,(weakPathsToProduct B (γ x)).2.property,rfl⟩ : Path _ _)).toFun u
    erw [pathTrans_toFun, pathTrans_toFun]
    split_ifs <;> rfl


private theorem projected_diagonal_loop_class (B : BasedCW.{u}) (q : ℕ)
    (z : H F₂ (fiber B) q) :
    (relativeHomologyFunctor F₂ q).map (weakLoopPairMap B)
      (absoluteToRelative F₂ (LoopPair (productBasedCW B)) q
        ((homologyFunctor F₂ q).map (weakDiagonalOnLoops B) z)) =
    (relativeHomologyFunctor F₂ q).map (loopUnionToEmpty B) (fiberDiagonalClass B q z) := by
  unfold fiberDiagonalClass
  erw [absoluteToRelative_natural (weakLoopPairMap B) q,
    absoluteToRelative_natural (loopUnionToEmpty B) q]
  let G := homologyFunctor F₂ (q : ℤ)
  let V := productSpace (fiber B) (fiber B)
  let F := absoluteToRelative F₂ (fiberProductEmpty B) q
  change F (G.map (weakLoopsToProduct B) (G.map (weakDiagonalOnLoops B) z)) =
    F (G.map (𝟙 V) (G.map (TopCat.ofHom (ProductDiagonalSpecs.diagonal (fiber B))) z))
  have h : weakDiagonalOnLoops B ≫ weakLoopsToProduct B =
      TopCat.ofHom (ProductDiagonalSpecs.diagonal (fiber B)) := by
    exact TopCat.ext fun _ => rfl
  have hm := G.map_comp (weakDiagonalOnLoops B) (weakLoopsToProduct B)
  have hpush : G.map (weakLoopsToProduct B) (G.map (weakDiagonalOnLoops B) z) =
      G.map (TopCat.ofHom (ProductDiagonalSpecs.diagonal (fiber B))) z :=
    (ConcreteCategory.congr_hom hm z).symm.trans
      (congrArg (fun f : fiber B ⟶ V => G.map f z) h)
  rw [G.map_id]
  exact congrArg F hpush

private theorem push_degree_cast {P Q : Pair.{u}} (f : P ⟶ Q) {k n : ℕ}
    (h : k=n) (x : HR F₂ P k) :
    (relativeHomologyFunctor F₂ n).map f (h ▸ x) =
      h ▸ (relativeHomologyFunctor F₂ k).map f x := by subst n; rfl

private theorem linear_degree_cast_apply {M : Type u} [AddCommMonoid M] [Module F₂ M]
    {P : Pair.{u}} {k n : ℕ} (h : k=n) (f : M →ₗ[F₂] ↥(HR F₂ P k)) (v : M) :
    (h ▸ f : M →ₗ[F₂] ↥(HR F₂ P n)) v = h ▸ f v := by subst n; rfl

theorem endpointRectangle_pure (B : BasedCW.{u}) (g : DiskGenerators B) (l : DiskLifts B)
    (i j r s : ℕ) (a : Cell B i) (b : Cell B j)
    (x : HR F₂ (LoopPair B) r) (y : HR F₂ (LoopPair B) s) :
    endpointRectangle B g l (i+j) (r+s) ⟨(⟨i,a⟩,⟨j,b⟩),rfl⟩
      (DirectSum.lof F₂ _ _ (⟨(r,s),rfl⟩ : Diagonal (r+s)) (x ⊗ₜ[F₂] y)) =
    (Nat.add_add_add_comm i r j s) ▸
      rectangleCross B i j (i+r) (j+s)
        (relativeProbe B i r (g i) (l i a) x) (relativeProbe B j s (g j) (l j b) y) := by
  classical
  dsimp only [endpointRectangle]
  erw [DirectSum.toModule_lof, linear_degree_cast_apply]
  rfl

private theorem fiberCross_pure (B : BasedCW.{u}) (r s : ℕ)
    (x : HR F₂ (LoopPair B) r) (y : HR F₂ (LoopPair B) s) :
    fiberCross B (r+s) (DirectSum.lof F₂ _ _ (⟨(r,s),rfl⟩ : Diagonal (r+s))
      (x ⊗ₜ[F₂] y)) = cross (LoopPair B) (LoopPair B) r s x y := by
  exact fiberCross_lof B r s (x ⊗ₜ[F₂] y)

private theorem rectangle_cross_interchange (hint : RelativeShuffleSpecs.Expected.crossInterchange.{u})
    (B : BasedCW.{u}) (g : DiskGenerators B) (l : DiskLifts B)
    (i j q : ℕ) (a : Cell B i) (b : Cell B j) (w : LoopTensorSum B q) :
    let D := unionPair (disk.{u} i) (disk.{u} j)
    let Q := fiberProductEmpty B
    let F := relativeHomologyFunctor F₂ (((i+j)+q : ℕ) : ℤ)
    let m := undoInterchange (disk i) (disk j) (fiber B) (fiber B) ≫ rectangleDiskMap B i j (l i a) (l j b)
    F.map m (cross D Q (i+j) q (cross (disk i) (disk j) i j (g i) (g j))
      ((relativeHomologyFunctor F₂ q).map (loopUnionToEmpty B) (fiberCross B q w))) =
      endpointRectangle B g l (i+j) q ⟨(⟨i,a⟩,⟨j,b⟩),rfl⟩ w := by
  classical
  let D := unionPair (disk.{u} i) (disk.{u} j)
  let Q := fiberProductEmpty B
  let m := undoInterchange (disk i) (disk j) (fiber B) (fiber B) ≫ rectangleDiskMap B i j (l i a) (l j b)
  let C (k : ℕ) := relativeHomologyFunctor F₂ (k : ℤ)
  let A := cross (disk i) (disk j) i j (g i) (g j)
  let Φ : LoopTensorSum B q →ₗ[F₂] HR F₂ (productLayer B (i+j)) (((i+j)+q : ℕ) : ℤ) :=
    ((C ((i+j)+q)).map m).hom.comp
      ((homologyCrossProduct F₂ D Q (i+j) q).comp
        ((TensorProduct.mk F₂ (↥(HR F₂ D (i+j : ℕ))) (↥(HR F₂ Q q)) A).comp
          (((C q).map (loopUnionToEmpty B)).hom.comp (fiberCross B q))))
  suffices he : Φ = endpointRectangle B g l (i+j) q ⟨(⟨i,a⟩,⟨j,b⟩),rfl⟩ from
    LinearMap.congr_fun he w
  apply DirectSum.linearMap_ext
  rintro ⟨⟨r,s⟩,h⟩
  change r+s=q at h
  subst q
  apply TensorProduct.ext'
  intro x y
  change (C ((i+j)+(r+s))).map m
    (cross D Q (i+j) (r+s) A ((C (r+s)).map (loopUnionToEmpty B)
      (fiberCross B (r+s) (DirectSum.lof F₂ _ _ (⟨(r,s),rfl⟩ : Diagonal (r+s)) (x ⊗ₜ[F₂] y))))) =
    endpointRectangle B g l (i+j) (r+s) ⟨(⟨i,a⟩,⟨j,b⟩),rfl⟩
      (DirectSum.lof F₂ _ _ (⟨(r,s),rfl⟩ : Diagonal (r+s)) (x ⊗ₜ[F₂] y))
  erw [fiberCross_pure B r s x y, endpointRectangle_pure B g l i j r s a b x y]
  let C₁ := cross (disk i) (LoopPair B) i r (g i) x
  let C₂ := cross (disk j) (LoopPair B) j s (g j) y
  let X := cross (diskProduct B i) (diskProduct B j) (i+r) (j+s) C₁ C₂
  let e : (i+r)+(j+s) = (i+j)+(r+s) := Nat.add_add_add_comm i r j s
  have hh := hint (disk i) (disk j) (fiber B) (fiber B) i r j s (g i) x (g j) y
  change (C ((i+j)+(r+s))).map (interchange (disk i) (disk j) (fiber B) (fiber B))
    (e ▸ X) = cross D Q (i+j) (r+s) A
      ((C (r+s)).map (loopUnionToEmpty B) (cross (LoopPair B) (LoopPair B) r s x y)) at hh
  rw [← hh, ← ModuleCat.comp_apply, ← Functor.map_comp]
  have hmap : interchange (disk i) (disk j) (fiber B) (fiber B) ≫ m =
      rectangleDiskMap B i j (l i a) (l j b) := by
    dsimp only [m]
    rw [← Category.assoc, interchange_undo, Category.id_comp]
  rw [hmap, push_degree_cast]
  refine congrArg (fun z : HR F₂ (productLayer B (i+j)) ((i+r)+(j+s) : ℕ) =>
    (e ▸ z : HR F₂ (productLayer B (i+j)) ((i+j)+(r+s) : ℕ))) ?_
  have hn := LinearMap.congr_fun (Top03.Products.homologyCrossProduct_natural F₂
      (l i a) (l j b) (i+r) (j+s)) (C₁ ⊗ₜ[F₂] C₂)
  change (C ((i+r)+(j+s))).map (productPairMap (l i a) (l j b)).unionMap X =
    cross (layer (endpoint B) i) (layer (endpoint B) j) (i+r) (j+s)
      (relativeProbe B i r (g i) (l i a) x) (relativeProbe B j s (g j) (l j b) y) at hn
  rw [Functor.map_comp, ModuleCat.comp_apply, hn]
  rfl

private theorem weakProbe_projects
    (hgen : RelativeShuffleSpecs.Expected.diskGenerator.{u})
    (hint : RelativeShuffleSpecs.Expected.crossInterchange.{u})
    (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace] (g : DiskGenerators B) (hg : ∀ n, g n ≠ 0)
    (l : DiskLifts B) (hl : ∀ n c, IsDiskLift B n c (l n c))
    (n q : ℕ) (c : ProductCell B n)
    (lW : diskProduct (productBasedCW B) n ⟶ layer (endpoint (productBasedCW B)) n)
    (hlW : IsDiskLift (productBasedCW B) n c lW) (z : H F₂ (fiber B) q)
    (w : LoopTensorSum B q) (hw : fiberCross B q w = fiberDiagonalClass B q z) :
    (relativeHomologyFunctor F₂ ((n+q : ℕ) : ℤ)).map (weakPathLayerToProduct B n)
      (cellProbe (productBasedCW B) n q (g n) lW
        ((homologyFunctor F₂ q).map (weakDiagonalOnLoops B) z)) =
      endpointRectangle B g l n q c w := by
  obtain ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,hc⟩ := c
  change i+j=n at hc
  subst n
  let n := i+j
  let W := productBasedCW B
  let : SimplyConnectedSpace W.toBasedSpace := weakProduct_simplyConnected B
  let c : ProductCell B n := ⟨(⟨i,a⟩,⟨j,b⟩),rfl⟩
  obtain ⟨l', hl', hp⟩ := exists_rectangleDiskLift B i j a b (l i a) (hl i a) (l j b) (hl j b)
  let zW := (homologyFunctor F₂ q).map (weakDiagonalOnLoops B) z
  rw [cellProbe_eq_of_diskLifts W n q c (g n) lW l' hlW hl' zW]
  let F := relativeHomologyFunctor F₂ ((n+q : ℕ) : ℤ)
  let U := cross (disk n) (LoopPair W) n q (g n) (absoluteToRelative F₂ (LoopPair W) q zW)
  let m := undoInterchange (disk i) (disk j) (fiber B) (fiber B) ≫ rectangleDiskMap B i j (l i a) (l j b)
  change F.map (weakPathLayerToProduct B n) (F.map l' U) = _
  rw [← ModuleCat.comp_apply, ← F.map_comp, hp, F.map_comp, ModuleCat.comp_apply]
  have hnat := LinearMap.congr_fun (Top03.Products.homologyCrossProduct_natural F₂
    (productDiskIso i j).hom (weakLoopPairMap B) n q)
      ((g n) ⊗ₜ[F₂] absoluteToRelative F₂ (LoopPair W) q zW)
  change F.map (splitDiskLoopMap B i j) U =
    cross (unionPair (disk i) (disk j)) (fiberProductEmpty B) n q
      ((relativeHomologyFunctor F₂ n).map (productDiskIso i j).hom (g n))
      ((relativeHomologyFunctor F₂ q).map (weakLoopPairMap B)
        (absoluteToRelative F₂ (LoopPair W) q zW)) at hnat
  rw [hnat, map_productDiskGenerator hgen (g i) (g j) (g n) (hg i) (hg j) (hg n),
    projected_diagonal_loop_class, ← hw]
  exact rectangle_cross_interchange hint B g l i j q a b w

end ProductRectangles

section ProbeCoordinates

open Set
open JointGeometry.PathLayers.Specs (Cell disk characteristic fiber emptyPair diskProduct IsDiskLift cellProbe)
open JointGeometry.Homology.Specs (H homologyFunctor)
open ProductDiagonalSpecs (WeakProduct baseProductStage endpointProduct)
open P202Specs.RelativeSingularChains (PairMap)
open private productBasedCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductDiagonal

theorem productProbeCoordinates_conditional
    (hint : RelativeShuffleSpecs.Expected.crossInterchange.{u})
    (hgen : RelativeShuffleSpecs.Expected.diskGenerator.{u}) :
    ProductProbeSpecs.Expected.productProbeCoordinates.{u} := by
  classical
  intro B _ A h₀ h₁ g hg l hl b hb
  let δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace) :=
    ⟨fun x => (A (1,x)).point, (weakProductToProduct B).comp
      (A.continuous.comp (continuous_const.prodMk continuous_id))⟩
  let hδ : BaseStagePreserving B δ := h₁
  let L := (weakPathsToProduct B).hom.comp (weakDiagonalLift B A h₀)
  have hL (t : unitInterval) (x : pathSpace B) :
      endpointProduct B (L (t,x)) = (A (t,endpoint B x)).point := by
    change (endpoint (productBasedCW B) (weakDiagonalLift B A h₀ (t,x))).point = _
    rw [endpoint_weakDiagonalLift]
  have hstage : PathStagePreserving B
      (TopCat.ofHom (L.comp ⟨fun x => (1,x), continuous_const.prodMk continuous_id⟩)) :=
    weakDiagonalProductMap_mapsTo_stage B A h₀ h₁
  refine ⟨δ, fun _ => rfl, L, hL, hstage, fun x => (weakDiagonalProductHomotopy B A h₀).map_zero_left x, ?_⟩
  intro n q i z w hw
  let W := productBasedCW B
  letI : SimplyConnectedSpace W.toBasedSpace := weakProduct_simplyConnected B
  let e := weakBaseLayerEquiv B n
  let bW : Module.Basis (Cell W n) F₂ (HR F₂ (layer (𝟙 W.space) n) n) := (b n).map e.symm
  have hbW (c : Cell W n) :
      bW c = (relativeHomologyFunctor F₂ n).map (characteristic W n c) (g n) := by
    apply e.injective
    change e (e.symm (b n c)) = _
    rw [e.apply_symm_apply, hb n (show RelativeShuffleSpecs.ProductCell B n from c)]
    exact (weakBaseLayerEquiv_characteristic hgen B g hg n c).symm
  choose lW hlW using JointGeometry.PathLayers.exists_diskLift W n
  have hbase :
      weakDiagonalOnBaseLayer B A h₁ n ≫ weakBaseLayerToProduct B n =
        baseLayerMap B δ hδ n := by
    apply PairMap.ext
    exact TopCat.ext fun _ => rfl
  let F := relativeHomologyFunctor F₂ (n : ℤ)
  let x := F.map (characteristic B n i ≫ weakDiagonalOnBaseLayer B A h₁ n) (g n)
  have hx : e x = F.map (characteristic B n i ≫ baseLayerMap B δ hδ n) (g n) := by
    change F.map (weakBaseLayerToProduct B n)
      (F.map (characteristic B n i ≫ weakDiagonalOnBaseLayer B A h₁ n) (g n)) = _
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, Category.assoc, hbase]
  have hcoeff : bW.repr x = (b n).repr
      (F.map (characteristic B n i ≫ baseLayerMap B δ hδ n) (g n)) := by
    change (b n).repr (e.symm.symm x) = _
    rw [LinearEquiv.symm_symm, hx]
  change (relativeHomologyFunctor F₂ ((n+q : ℕ) : ℤ)).map
    (pathLayerMap B (weakDiagonalProductMap B A h₀) (weakDiagonalProductMap_mapsTo_stage B A h₀ h₁) n)
    (cellProbe B n q (g n) (l n i) z) = _
  rw [weakDiagonalProduct_layer B A h₀ h₁ n, Functor.map_comp, ModuleCat.comp_apply]
  erw [weakDiagonalOnLayer_probe_sum B A h₀ h₁ n q i (g n) (l n i) (hl n i) z
    (g n) bW hbW lW hlW]
  simp only [Finsupp.sum, map_sum, map_smul]
  change (∑ c ∈ (bW.repr x).support, (bW.repr x) c •
      (relativeHomologyFunctor F₂ ((n+q : ℕ) : ℤ)).map (weakPathLayerToProduct B n)
        (cellProbe W n q (g n) (lW c) ((homologyFunctor F₂ q).map (weakDiagonalOnLoops B) z))) =
    ∑ c ∈ ((b n).repr (F.map (characteristic B n i ≫ baseLayerMap B δ hδ n) (g n))).support,
      ((b n).repr (F.map (characteristic B n i ≫ baseLayerMap B δ hδ n) (g n))) c •
        endpointRectangle B g l n q c w
  rw [hcoeff]
  apply Finset.sum_congr rfl
  intro c _
  exact congrArg (fun y => ((b n).repr (F.map (characteristic B n i ≫ baseLayerMap B δ hδ n) (g n))) c • y)
    (weakProbe_projects hgen hint B g hg l hl n q c (lW c) (hlW c) z w hw)

end ProbeCoordinates

theorem baseProductBasis : ProductProbeSpecs.Expected.baseProductBasis.{u} :=
  baseProductBasis_conditional diskGenerator

theorem fiberCrossBijective : ProductProbeSpecs.Expected.fiberCrossBijective.{u} :=
  fiberCrossBijective_conditional

theorem productProbeCoordinates : ProductProbeSpecs.Expected.productProbeCoordinates.{u} :=
  productProbeCoordinates_conditional crossInterchange diskGenerator

end JointGeometry.PathSerre
