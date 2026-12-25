import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConeGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpaceCofibers_ConnectingComparison

noncomputable section

open CategoryTheory Opposite Set
open JointGeometry.Homology.Specs JointGeometry.Spectra.Specs
open P202Specs.ChainLES P202Specs.GoodPairQuotient

universe u r

namespace JointGeometry.SpaceCofibers

open JointGeometry.SpaceCofibers.Specs (BasedPair pair subspace pullback reducedPairSequence subspaceMap)
open JointGeometry.SpaceCofibers.ConeGeometry
open Specs.ConeGeometry (ConeComparison)

private abbrev cohomology (R : Type r) [CommRing R] (k : ℤ) :
    TopCat.{u}ᵒᵖ ⥤ ModuleCat.{max u r} R :=
  reducedCohomologyFunctor R k

private theorem pairExact (R : Type r) [CommRing R] (P : Pair.{u}) :
    DegreewiseShortExact (reducedPairSequence R P) :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (reducedCochainSequence_shortExact R P)

private def pairBoundary (R : Type r) [CommRing R] (P : Pair.{u}) (k : ℤ) :
    reducedHC R P.sub k ⟶ reducedHCR R P (k + 1) :=
  connecting (pairExact R P) k (k + 1) (by simp)

private theorem pairBoundary_natural (R : Type r) [CommRing R]
    {P Q : Pair.{u}} (f : P ⟶ Q) (k : ℤ) :
    (cohomology R k).map f.restrict.op ≫ pairBoundary R P k =
      pairBoundary R Q k ≫ reducedPairCohomologyMap R f (k + 1) := by
  obtain ⟨h, _, natural⟩ := reducedPairLongExact.{u,r} R
  exact natural f k

private def baseComparison (R : Type r) [CommRing R] (A : BasedSpace.{u})
    [T1Space A] (k : ℤ) :
    reducedHC R (conePair A).sub k ≅ reducedHC R A.space k :=
  (cohomology R k).mapIso (TopCat.isoOfHomeo (coneBaseHomeomorph A)).op

private def coneBoundaryIso (R : Type r) [CommRing R] (A : BasedSpace.{u}) (k : ℤ) :
    reducedHC R (conePair A).sub k ≅ reducedHCR R (conePair A) (k + 1) := by
  letI : ContractibleSpace (conePair A).space := coneContractible A
  haveI : IsIso (pairBoundary R (conePair A) k) :=
    contractiblePairConnecting.{u,r} R (conePair A) (pairExact R (conePair A)) k
  exact asIso (pairBoundary R (conePair A) k)

private def suspensionComparison (R : Type r) [CommRing R]
    (A : PointedCellularSpace.{u}) (k : ℤ) :
    reducedHC R (suspension A.toBasedSpace).space k ≅
      reducedHCR R (conePair A.toBasedSpace) k :=
  (cohomology R k).mapIso
    (TopCat.isoOfHomeo (coneQuotientHomeomorph A.toBasedSpace)).op ≪≫
      reducedQuotientComparison R (coneGoodPair A) k

private def coneSuspension (R : Type r) [CommRing R]
    (A : PointedCellularSpace.{u}) [T1Space A.toBasedSpace] (k : ℤ) :
    reducedHC R A.space k ≅ reducedHC R (suspension A.toBasedSpace).space (k + 1) :=
  (baseComparison R A.toBasedSpace k).symm ≪≫
    coneBoundaryIso R A.toBasedSpace k ≪≫ (suspensionComparison R A (k + 1)).symm

private theorem map_op_square {C : Type*} [Category C] (F : TopCat.{u}ᵒᵖ ⥤ C)
    {A B D E : TopCat.{u}} {f : A ⟶ B} {g : A ⟶ D} {p : B ⟶ E} {q : D ⟶ E}
    (h : f ≫ p = g ≫ q) : F.map p.op ≫ F.map f.op = F.map q.op ≫ F.map g.op := by
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, h]

private theorem inverse_square {C : Type*} [Category C] {A B D E : C}
    (e : D ≅ A) (e' : E ≅ B) {f : A ⟶ B} {g : D ⟶ E}
    (h : g ≫ e'.hom = e.hom ≫ f) : f ≫ e'.inv = e.inv ≫ g := by
  apply (cancel_mono e'.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]

private theorem baseComparison_natural (R : Type r) [CommRing R]
    {A B : BasedSpace.{u}} [T1Space A] [T1Space B] (f : BasedMap A B) (k : ℤ) :
    pullback R k f ≫ (baseComparison R A k).inv =
      (baseComparison R B k).inv ≫ (cohomology R k).map (conePairMap f).restrict.op := by
  apply inverse_square
  symm
  let eA : A.space ≅ (conePair A).sub := TopCat.isoOfHomeo (coneBaseHomeomorph A)
  let eB : B.space ≅ (conePair B).sub := TopCat.isoOfHomeo (coneBaseHomeomorph B)
  have square : TopCat.ofHom f.hom ≫ eB.hom = eA.hom ≫ (conePairMap f).restrict := by
    ext a
    exact congrArg Subtype.val (coneBaseHomeomorph_natural f a).symm
  exact map_op_square (cohomology R k) square

private theorem suspensionComparison_natural (R : Type r) [CommRing R]
    {A B : PointedCellularSpace.{u}} (f : BasedMap A.toBasedSpace B.toBasedSpace) (k : ℤ) :
    pullback R k (suspMap f) ≫ (suspensionComparison R A k).hom =
      (suspensionComparison R B k).hom ≫ reducedPairCohomologyMap R (conePairMap f) k := by
  let F := cohomology R k
  let eA := TopCat.isoOfHomeo (coneQuotientHomeomorph A.toBasedSpace)
  let eB := TopCat.isoOfHomeo (coneQuotientHomeomorph B.toBasedSpace)
  let g := quotientMapOfPair (conePairMap f)
  have square : eA.hom ≫ TopCat.ofHom (suspMap f).hom = g ≫ eB.hom := by
    ext x
    exact (coneQuotientHomeomorph_natural f x).symm
  change pullback R k (suspMap f) ≫
      (F.map eA.hom.op ≫ (reducedQuotientComparison R (coneGoodPair A) k).hom) = _
  erw [← Category.assoc, show pullback R k (suspMap f) ≫ F.map eA.hom.op =
    F.map eB.hom.op ≫ F.map g.op from map_op_square F square, Category.assoc]
  change _ = (F.map eB.hom.op ≫ (reducedQuotientComparison R (coneGoodPair B) k).hom) ≫ _
  erw [Category.assoc]
  exact congrArg (F.map eB.hom.op ≫ ·) (reducedQuotientComparison_natural R
    (coneGoodPair A) (coneGoodPair B) (conePairMap f) k)

set_option maxHeartbeats 600000 in
private theorem coneSuspension_natural (R : Type r) [CommRing R]
    {A B : PointedCellularSpace.{u}} [T1Space A.toBasedSpace] [T1Space B.toBasedSpace]
    (f : BasedMap A.toBasedSpace B.toBasedSpace) (k : ℤ) :
    pullback R k f ≫ (coneSuspension R A k).hom =
      (coneSuspension R B k).hom ≫ pullback R (k + 1) (suspMap f) := by
  have hs : reducedPairCohomologyMap R (conePairMap f) (k + 1) ≫
      (suspensionComparison R A (k + 1)).inv =
        (suspensionComparison R B (k + 1)).inv ≫ pullback R (k + 1) (suspMap f) :=
    inverse_square (suspensionComparison R B (k + 1))
      (suspensionComparison R A (k + 1)) (suspensionComparison_natural R f (k + 1))
  change pullback R k f ≫ ((baseComparison R A.toBasedSpace k).inv ≫
      pairBoundary R (conePair A.toBasedSpace) k ≫ (suspensionComparison R A (k + 1)).inv) =
    ((baseComparison R B.toBasedSpace k).inv ≫
      pairBoundary R (conePair B.toBasedSpace) k ≫ (suspensionComparison R B (k + 1)).inv) ≫ _
  rw [← Category.assoc, baseComparison_natural, Category.assoc, ← Category.assoc
    ((cohomology R k).map (conePairMap f).restrict.op), pairBoundary_natural,
    Category.assoc, hs]
  simp only [Category.assoc]

local instance (X : BasedCW.{u}) : T2Space X.toBasedSpace := X.hausdorff

local instance {X : BasedCW.{u}} (A : BasedPair X) : T1Space (subspace A) :=
  inferInstanceAs (T1Space (A.subcomplex : Set X.toBasedSpace))

local instance {X : BasedCW.{u}} (A : BasedPair X) :
    T1Space (subcomplexCellular A).toBasedSpace :=
  inferInstanceAs (T1Space (subspace A))

set_option maxHeartbeats 600000 in
private theorem comparison_pullback (R : Type r) [CommRing R]
    {X : BasedCW.{u}} {A : BasedPair X} (E : ConeComparison A) (k : ℤ) :
    pullback R k E.arrow ≫ (reducedQuotientComparison R (goodPair A) k).hom =
      (suspensionComparison R (subcomplexCellular A) k).hom ≫
        reducedPairCohomologyMap R E.pairMap k := by
  let F := cohomology R k
  let e := TopCat.isoOfHomeo (coneQuotientHomeomorph (subspace A))
  let g := quotientMapOfPair E.pairMap
  have hg : (TopCat.ofHom E.arrow.hom) = g ≫ e.hom := by
    ext x
    exact comparison_arrow_apply E x
  change F.map (TopCat.ofHom E.arrow.hom).op ≫ _ =
    (F.map e.hom.op ≫ (reducedQuotientComparison R (coneGoodPair (subcomplexCellular A)) k).hom) ≫ _
  erw [hg, op_comp, F.map_comp, Category.assoc, Category.assoc]
  exact congrArg (F.map e.hom.op ≫ ·) (reducedQuotientComparison_natural R
    (goodPair A) (coneGoodPair (subcomplexCellular A)) E.pairMap k)

set_option maxHeartbeats 600000 in
private theorem comparison_boundary (R : Type r) [CommRing R]
    {X : BasedCW.{u}} {A : BasedPair X} (E : ConeComparison A) (k : ℤ) :
    (coneSuspension R (subcomplexCellular A) k).hom ≫ pullback R (k + 1) E.arrow ≫
      (reducedQuotientComparison R (goodPair A) (k + 1)).hom = pairBoundary R (pair A) k := by
  erw [comparison_pullback R E (k + 1)]
  change ((baseComparison R (subspace A) k).inv ≫
      pairBoundary R (conePair (subspace A)) k ≫
        (suspensionComparison R (subcomplexCellular A) (k + 1)).inv) ≫
      (suspensionComparison R (subcomplexCellular A) (k + 1)).hom ≫
      reducedPairCohomologyMap R E.pairMap (k + 1) = _
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← pairBoundary_natural R E.pairMap k, comparison_restrict E]
  exact Iso.inv_hom_id_assoc (baseComparison R (subspace A) k) _

set_option maxHeartbeats 900000 in
/-- The positive reduced pair boundary factors through suspension and the
connecting arrow of the based quotient cofiber sequence. -/
theorem connectingThroughCofiber :
    Specs.ConnectingComparison.Expected.connectingThroughCofiber.{u,r} := by
  change Specs.Expected.connectingThroughCofiber.{u,r}
  refine ⟨fun A => (comparisonToCone A).arrow, fun A => boundaryHomotopy A _, ?_⟩
  intro R _
  refine ⟨fun A => coneSuspension R (subcomplexCellular A), ?_, ?_⟩
  · intro X Y A B f hf k
    exact coneSuspension_natural R (A := subcomplexCellular A) (B := subcomplexCellular B)
      (subspaceMap f hf) k
  · intro X A h k
    exact ⟨reducedQuotientComparison R (goodPair A) (k + 1),
      reducedQuotientComparison_projection R (goodPair A) (k + 1),
      comparison_boundary R (comparisonToCone A) k⟩

end JointGeometry.SpaceCofibers
