import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.PlusCellModel

/-! Extension and ring-map coherence for the CW pair of the ring plus construction. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open P202.Cellular P202.Attachments P202Specs.Topology

namespace KTheoryFoundations.PlusExtensionSpec

open GroupClassifyingSpec TopologyModelSpec CoverSpec CoverHomologySpec PlusCellModelSpec

universe u v

/-- The three-cells are attached along the projections of the chosen lifted spheres. -/
def projectedSpheres {R : Type u} [Ring R] [(P R).Normal]
    {κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))}
    (t : TwoCellPresentation R κ) (U : BasedUniversalCover t.W t.point)
    (s : P R → BasedMap SphereHurewiczSpec.sphereBasepoint.{u} U.point) :
    P R → C(Sphere 3, t.W) :=
  fun j => U.projection.map.comp ((s j).map.comp ⟨ULift.up, continuous_uliftUp⟩)

abbrev plusSpace {R : Type u} [Ring R]
    {W : TopCat.{u}} (a : P R → C(Sphere 3, W)) : TopCat.{u} :=
  TopCat.of (Attached (fun _ : P R => 3) a)

abbrev intoPlus {R : Type u} [Ring R] {W : TopCat.{u}} (a : P R → C(Sphere 3, W)) :
    C(W, plusSpace a) := inclusion (fun _ : P R => 3) a

set_option maxHeartbeats 1000000 in
/-- Data from the C06 cell model used for the extension. The bases are the
oriented characteristic disk lifts of the actual two- and three-cells. -/
structure PlusPair (R : Type u) [Ring R] where
  normal : (P R).Normal
  piBG : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))
  edges : EdgeFormula piBG
  bgCW : CWStructure (BG (G R))
  two : @TwoCellPresentation R _ normal piBG
  twoCW : @AttachmentCW (BG (G R)) bgCW (P R) 2 two.attaching
  universalTwo : BasedUniversalCover two.W two.point
  spheres : P R → BasedMap SphereHurewiczSpec.sphereBasepoint.{u} universalTwo.point
  threeCW : @AttachmentCW two.W (@AttachmentCW.cw (BG (G R)) bgCW (P R) 2 two.attaching twoCW) (P R) 3 (projectedSpheres two universalTwo spheres)
  original :
    letI := bgCW
    letI := twoCW.cw
    let cwOfThree := threeCW.cw
    @Subcomplex (plusSpace (projectedSpheres two universalTwo spheres)) _ cwOfThree
  original_carrier :
    letI := bgCW
    letI := twoCW.cw
    letI := threeCW.cw
    original.carrier =
      range ((intoPlus (projectedSpheres two universalTwo spheres)).comp two.incl)
  connected : PathConnectedSpace (plusSpace (projectedSpheres two universalTwo spheres))
  piPlus : @Q R _ normal ≃*
    Pi1 (plusSpace (projectedSpheres two universalTwo spheres))
      (intoPlus (projectedSpheres two universalTwo spheres) two.point)
  piPlus_eq : ∀ q, piPlus q =
    (PointedMap.mk (intoPlus (projectedSpheres two universalTwo spheres)) rfl).induced (two.piOne q)
  universalPlus : BasedUniversalCover (plusSpace (projectedSpheres two universalTwo spheres))
    (intoPlus (projectedSpheres two universalTwo spheres) two.point)
  otherCellsZero :
    letI := bgCW
    letI := twoCW.cw
    letI := threeCW.cw
    ∀ n, n ≠ 2 → n ≠ 3 → IsZero ((cellularChains universalPlus.projection.map
      (piPlus.trans universalPlus.deckEquiv).toMonoidHom original).X n)
  twoBasis :
    letI := bgCW
    letI := twoCW.cw
    let cwOfThree := threeCW.cw
    @LiftedBasis (plusSpace (projectedSpheres two universalTwo spheres)) universalPlus.space
      universalPlus.projection.map (@Q R _ normal) _
      (piPlus.trans universalPlus.deckEquiv).toMonoidHom cwOfThree original 2 (P R)
  threeBasis :
    letI := bgCW
    letI := twoCW.cw
    let cwOfThree := threeCW.cw
    @LiftedBasis (plusSpace (projectedSpheres two universalTwo spheres)) universalPlus.space
      universalPlus.projection.map (@Q R _ normal) _
      (piPlus.trans universalPlus.deckEquiv).toMonoidHom cwOfThree original 3 (P R)
  boundary_eq :
    letI := bgCW
    letI := twoCW.cw
    letI := threeCW.cw
    ∀ j, cellularBoundary universalPlus.projection.map
      (piPlus.trans universalPlus.deckEquiv).toMonoidHom original 2 (threeBasis.basis j) =
      twoBasis.basis j

namespace PlusPair

variable {R : Type u} [Ring R] (M : PlusPair R)

abbrev space : TopCat.{u} :=
  letI := M.normal
  plusSpace (projectedSpheres M.two M.universalTwo M.spheres)

abbrev intermediate : TopCat.{u} :=
  letI := M.normal
  M.two.W

abbrev fromTwo : C(M.intermediate, M.space) :=
  letI := M.normal
  intoPlus (projectedSpheres M.two M.universalTwo M.spheres)

abbrev incl : C(BG (G R), M.space) :=
  letI := M.normal
  M.fromTwo.comp M.two.incl

abbrev point : M.space := M.incl (bgPoint (G R))

abbrev basedIncl : BasedMap (bgPoint (G R)) M.point := ⟨M.incl, rfl⟩

end PlusPair

/-- The map induced by a unital ring homomorphism on the stable classifying spaces. -/
def classifyingRingMap {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    C(BG (G R), BG (G S)) :=
  (classifyingSpace.map (groupFunctor (Specs.StableLinear.map f)).toCatHom).hom

/-- The C06 construction supplies the pair used by extension. -/
def plusPairExists : Prop :=
  ∀ (R : Type u) [Ring R], Nonempty (PlusPair R)

/-- A based map killing the elementary subgroup extends exactly over BG.
Any two extensions are homotopic with the whole image of BG fixed. -/
def plusExtension : Prop :=
  ∀ (R : Type u) [Ring R] (M : PlusPair R)
    (Y : TopCat.{v}) [CWStructure Y] [PathConnectedSpace Y] (y : Y)
    (f : BasedMap (bgPoint (G R)) y),
    (∀ j : P R, f.induced (sourcePiOne M.piBG j.val) = 1) →
    (∃ F : BasedMap M.point y, F.map.comp M.incl = f.map) ∧
    ∀ (F₀ F₁ : BasedMap M.point y),
      F₀.map.comp M.incl = f.map → F₁.map.comp M.incl = f.map →
      F₀.map.HomotopicRel F₁.map (range M.incl)

/-- Strict extension squares give a functor on based homotopy classes. Its
identity and composition laws have homotopies relative to the original BG. -/
def ringNaturality : Prop :=
  ∀ M : ∀ (R : Type u) [Ring R], PlusPair R,
  ∃ maps : ∀ {R S : Type u} [Ring R] [Ring S], (R →+* S) →
      BasedMap (M R).point (M S).point,
    (∀ {R S : Type u} [Ring R] [Ring S] (f : R →+* S),
      (maps f).map.comp (M R).incl = (M S).incl.comp (classifyingRingMap f)) ∧
    (∀ (R : Type u) [Ring R],
      (maps (RingHom.id R)).map.HomotopicRel (ContinuousMap.id (M R).space)
        (range (M R).incl)) ∧
    ∀ {R S T : Type u} [Ring R] [Ring S] [Ring T]
      (f : R →+* S) (g : S →+* T),
      (maps (g.comp f)).map.HomotopicRel ((maps g).map.comp (maps f).map)
        (range (M R).incl)

end KTheoryFoundations.PlusExtensionSpec
