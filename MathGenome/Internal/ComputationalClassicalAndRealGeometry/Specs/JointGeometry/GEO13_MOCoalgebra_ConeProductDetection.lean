import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConeGeometry
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SubcomplexNeighborhoods
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory Opposite Set Topology
open scoped unitInterval
open JointGeometry.Spectra.Specs
open JointGeometry.Homology.Specs (Pair HC HCR cohomologyFunctor relativeCohomologyFunctor)
open JointGeometry.MOClasses.Specs (pointPair pointPairToReduced)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.SpaceCofibers.Specs.ConeGeometry
open JointGeometry.SpaceCofibers.ConeGeometry (coneBaseHomeomorph coneBase_closedEmbedding)
open P202Specs.GoodPairQuotient
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.CohomologyPairs (cochainSequence relativeToAbsolute)
open P202Specs.ChainLES (connecting)

namespace JointGeometry.MOCoalgebra.Specs.ConeProduct

def pairTimes (P : Pair.{0}) (Y : TopCat.{0}) : Pair.{0} :=
  ⟨productSpace P.space Y, {p | p.1 ∈ P.subspace}⟩

def pairTimesMap {P Q : Pair.{0}} {Y Y' : TopCat.{0}} (f : P ⟶ Q) (g : Y ⟶ Y') :
    pairTimes P Y ⟶ pairTimes Q Y' :=
  ⟨TopCat.ofHom ⟨Prod.map f.map g, f.map.hom.continuous.prodMap g.hom.continuous⟩,
    fun _ hx => f.mapsTo hx⟩

def pairTimesProjection (P : Pair.{0}) (Y : TopCat.{0}) : pairTimes P Y ⟶ P :=
  ⟨TopCat.ofHom ⟨Prod.fst, continuous_fst⟩, fun _ hx => hx⟩

def pairTimesBase (X : BasedSpace.{0}) [T1Space X] (Y : TopCat.{0}) :
    (X × Y) ≃ₜ (pairTimes (conePair X) Y).sub := by
  let f : X × Y → (pairTimes (conePair X) Y).sub :=
    fun p => ⟨(coneBase X p.1, p.2), ⟨p.1, rfl⟩⟩
  have he : IsEmbedding (fun p : X × Y => (coneBase X p.1, p.2)) :=
    (coneBase_closedEmbedding X).isEmbedding.prodMap IsEmbedding.id
  have hf : IsEmbedding f := by
    apply (IsEmbedding.subtypeVal.of_comp_iff (f := f)).mp
    exact he
  have hs : Function.Surjective f := by
    rintro ⟨⟨x,y⟩,⟨a,ha⟩⟩
    exact ⟨(a,y), Subtype.ext (congrArg (fun c => (c,y)) ha)⟩
  exact (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hf, hs⟩).homeomorph

def coneCollapsePair (X : BasedSpace.{0}) : conePair X ⟶ pointPair (suspension X) :=
  ⟨TopCat.ofHom (toSuspension X).hom, by
    rintro _ ⟨x,rfl⟩
    exact suspMk_eq_point (Or.inr (Or.inl rfl))⟩

abbrev smashProjection (X Y : BasedSpace.{0}) (p : X × Y) : smash X Y :=
  smashClass p.1 p.2

abbrev smashAxes (X Y : BasedSpace.{0}) : Set (X × Y) :=
  {p | p.1 = X.point ∨ p.2 = Y.point}

theorem smashProjection_quotient (X Y : BasedSpace.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    IsQuotientMap (smashProjection X Y) := by
  have h := @isQuotientMap_quot_mk (X × Y) (TopologicalSpace.compactlyGenerated.{0} (X × Y))
    (collapseRel (· ∈ smashAxes X Y))
  have ht : TopologicalSpace.compactlyGenerated.{0} (X × Y) = (inferInstance : TopologicalSpace (X × Y)) :=
    eq_compactlyGenerated.symm
  exact (congrArg (fun t => @IsQuotientMap (X × Y) (smash X Y) t _
    (smashProjection X Y)) ht).mp h

theorem smash_eq_point_of_axis {X Y : BasedSpace.{0}} {x : X} {y : Y}
    (h : x = X.point ∨ y = Y.point) : smashClass x y = (smash X Y).point :=
  Quot.sound ⟨h, Or.inl rfl⟩

open private collapseRel_eq_iff basedCollapse_t2 collapseHomeomorph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

theorem smashProjection_eq {X Y : BasedSpace.{0}} (a b : X × Y)
    (h : smashProjection X Y a = smashProjection X Y b) :
    a = b ∨ (a ∈ smashAxes X Y ∧ b ∈ smashAxes X Y) :=
  (collapseRel_eq_iff (S := (· ∈ smashAxes X Y)) a b).1 h

theorem smashHausdorff (X Y : BasedSpace.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] : T2Space (smash X Y) := by
  let S (p : X × Y) := p ∈ smashAxes X Y
  change @T2Space (Quot (collapseRel S)) (@instTopologicalSpaceQuot _ _
    (TopologicalSpace.compactlyGenerated.{0} (X × Y)))
  rw [show TopologicalSpace.compactlyGenerated.{0} (X × Y) = (inferInstance : TopologicalSpace (X × Y)) from
    eq_compactlyGenerated.symm]
  let : T2Space (UniversalBundle.BasedCollapse S) := basedCollapse_t2 ((isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const))
  exact (collapseHomeomorph (X.point, Y.point) (Or.inl rfl : S _)).symm.isEmbedding.t2Space

def smashQuotientBased (X Y : BasedSpace.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    BasedMap ⟨productSpace X.space Y.space, (X.point, Y.point)⟩ (smash X Y) := by
  let f := @ContinuousMap.mk (X × Y) (smash X Y) _ (smash X Y).space.str
    (smashProjection X Y) (smashProjection_quotient X Y).continuous
  exact ⟨f, rfl⟩

def smashQuotientPair (X Y : BasedSpace.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    wedgePair X Y ⟶ pointPair (smash X Y) :=
  ⟨@TopCat.ofHom (wedgePair X Y).space (smash X Y).space (wedgePair X Y).space.str (smash X Y).space.str (smashQuotientBased X Y).hom, fun _ hp => smash_eq_point_of_axis hp⟩

def coneTimesToSmash (X Y : BasedSpace.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    pairTimes (conePair X) Y.space ⟶ conePair (smash X Y) := by
  let Z := smash X Y
  let f : reducedCone X × Y → reducedCone Z := fun p =>
    Quotient.liftOn p.1 (fun z : I × X => coneMk Z (z.1, smashClass z.2 p.2)) (by
      intro a b h
      rcases h with rfl | ⟨ha,hb⟩
      · rfl
      · have collapse (z : I × X) (hz : z.1 = 0 ∨ z.2 = X.point) :
            coneMk Z (z.1, smashClass z.2 p.2) = (reducedCone Z).point :=
          coneMk_eq_point (hz.imp id (fun e => smash_eq_point_of_axis (Or.inl e)))
        exact (collapse a ha).trans (collapse b hb).symm)
  have hq : IsQuotientMap (Prod.map (coneMk X) (id : Y → Y)) :=
    P202.Topology.quotientMap_prod_locallyCompact
      (P202.GoodPairQuotient.quotientProjection_isQuotientMap (cylinderPair X))
  refine ⟨TopCat.ofHom ⟨f, hq.continuous_iff.mpr ?_⟩, ?_⟩
  · exact (coneMk Z).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk ((smashProjection_quotient X Y).continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  · rintro ⟨_,y⟩ ⟨x,rfl⟩
    exact ⟨smashClass x y, rfl⟩

def coneTimesCollapse (X Y : BasedSpace.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    pairTimes (conePair X) Y.space ⟶ pointPair (suspension (smash X Y)) :=
  coneTimesToSmash X Y ≫ coneCollapsePair (smash X Y)

abbrev pairForget (P : Pair.{0}) (k : ℤ) : HCR F₂ P k ⟶ HC F₂ P.space k :=
  HomologicalComplex.homologyMap (relativeToAbsolute F₂ F₂ P) k

def pairBoundary (P : Pair.{0}) (k : ℤ) : HC F₂ P.sub k ⟶ HCR F₂ P (k + 1) :=
  connecting (P202.CohomologyPairs.short_exact F₂ F₂ P) k (k + 1) (by simp)

abbrev coneBaseTop (X : BasedSpace.{0}) : X.space ⟶ (conePair X).sub :=
  TopCat.ofHom ⟨fun x => ⟨coneBase X x, ⟨x, rfl⟩⟩, (coneBase X).hom.continuous.subtype_mk _⟩

def homeomorphHom {A B : TopCat.{0}} (e : A ≃ₜ B) : A ⟶ B :=
  TopCat.ofHom ⟨e, e.continuous⟩

abbrev pairTimesBaseTop (X : BasedSpace.{0}) [T1Space X] (Y : TopCat.{0}) :
    productSpace X.space Y ⟶ (pairTimes (conePair X) Y).sub :=
  homeomorphHom (pairTimesBase X Y)

open private finiteThom_compact finiteThom_t2 from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

theorem finiteCompact (n N : ℕ) : CompactSpace (T n N) := finiteThom_compact n N
theorem finiteHausdorff (n N : ℕ) : T2Space (T n N) := finiteThom_t2 n N

attribute [local instance] finiteCompact finiteHausdorff smashHausdorff

namespace Expected

def normalizedConeBoundary : Prop :=
  ∀ (W : StableModel) (X : BasedSpace.{0}) [T1Space X] (k : ℤ)
    (s : Reduced X k ≃ₗ[F₂] Reduced (suspension X) (k + 1)),
    IsSuspension W X k s →
    ∀ (a : HCR F₂ (pointPair X) k) (b : HCR F₂ (pointPair (suspension X)) (k + 1)),
      pointPairToReduced (suspension X) (k + 1) b = s (pointPairToReduced X k a) →
      (relativeCohomologyFunctor F₂ (k + 1)).map (coneCollapsePair X).op b =
        pairBoundary (conePair X) k
          ((cohomologyFunctor F₂ k).map
            (homeomorphHom (coneBaseHomeomorph X).symm).op
            (pairForget (pointPair X) k a))

def coneTimesToSmash_apply : Prop :=
  ∀ n m N L (t : I) (x : T n N) (y : T m L),
    (coneTimesToSmash (T n N) (T m L)).map (coneMk (T n N) (t,x),y) =
      coneMk (StagePair n m N L) (t, smashClass x y)

def pairTimesBase_apply : Prop :=
  ∀ (X : BasedSpace.{0}) [T1Space X] (Y : TopCat.{0}) (p : X × Y),
    (pairTimesBase X Y p).val = (coneBase X p.1, p.2)

def coneTimesToSmash_base : Prop :=
  ∀ n m N L,
    pairTimesBaseTop (T n N) (T m L).space ≫
      (coneTimesToSmash (T n N) (T m L)).restrict =
    (smashQuotientPair (T n N) (T m L)).map ≫ coneBaseTop (StagePair n m N L)

def coneTimesBoundary : Prop :=
  ∀ n m N L (W : StableModel) (k : ℤ)
    (s : Reduced (StagePair n m N L) k ≃ₗ[F₂]
      Reduced (suspension (StagePair n m N L)) (k + 1)),
    IsSuspension W (StagePair n m N L) k s →
    ∀ (a : HCR F₂ (pointPair (StagePair n m N L)) k)
      (b : HCR F₂ (pointPair (suspension (StagePair n m N L))) (k + 1)),
      pointPairToReduced (suspension (StagePair n m N L)) (k + 1) b =
        s (pointPairToReduced (StagePair n m N L) k a) →
      (relativeCohomologyFunctor F₂ (k + 1)).map (coneTimesCollapse (T n N) (T m L)).op b =
        pairBoundary (pairTimes (conePair (T n N)) (T m L).space) k
          ((cohomologyFunctor F₂ k).map
            ((homeomorphHom (pairTimesBase (T n N) (T m L).space).symm) ≫
              (smashQuotientPair (T n N) (T m L)).map).op
            (pairForget (pointPair (StagePair n m N L)) k a))

def coneTimes_detects : Prop :=
  ∀ n m N L (W : StableModel) (k : ℕ)
    (s : Reduced (StagePair n m N L) k ≃ₗ[F₂]
      Reduced (suspension (StagePair n m N L)) ((k : ℤ) + 1)),
    IsSuspension W (StagePair n m N L) k s →
    Function.Injective ((relativeCohomologyFunctor F₂ ((k : ℤ) + 1)).map
      (coneTimesCollapse (T n N) (T m L)).op)

def pointReduction_bijective : Prop :=
  ∀ (X : BasedSpace.{0}) (k : ℤ), Function.Bijective (pointPairToReduced X k)

def pointReduction_natural : Prop :=
  ∀ {X Y : BasedSpace.{0}} (f : pointPair X ⟶ pointPair Y) (k : ℤ)
    (a : HCR F₂ (pointPair Y) k),
    (Homology.Specs.reducedCohomologyFunctor F₂ k).map f.map.op (pointPairToReduced Y k a) =
      pointPairToReduced X k ((relativeCohomologyFunctor F₂ k).map f.op a)

def smashPoint_detects : Prop :=
  ∀ n m N L (k : ℕ), Function.Injective
    ((relativeCohomologyFunctor F₂ k).map (smashQuotientPair (T n N) (T m L)).op ≫
      pairForget (wedgePair (T n N) (T m L)) k)

def suspensionTimes_forget_injective : Prop :=
  ∀ (X Y : BasedSpace.{0}) (k : ℤ),
    Function.Injective (pairForget (pairTimes (pointPair (suspension X)) Y.space) k)

end Expected
end JointGeometry.MOCoalgebra.Specs.ConeProduct
