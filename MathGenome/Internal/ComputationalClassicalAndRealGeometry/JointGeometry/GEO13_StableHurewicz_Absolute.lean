import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableHurewicz_Absolute
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Set HomologicalComplex
open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs JointGeometry.SpaceCofibers.Specs
open JointGeometry.RelativeExcision.Specs (ConnectedThrough)
open KTheoryFoundations.TopologyModelSpec hiding BasedMap
open KTheoryFoundations.RelativeHurewiczSpec
open P202Specs.RelativeSingularChains P202Specs.GoodPairQuotient
open P202Specs.CellularChains (referenceDiskPair)
open P202.Cellular
open KTheoryFoundations.FiberGroups (boundaryMap exactHomotopyGroups)
open P202.Homology.CellularDegrees.ConnectingBridge (singletonSubspaceProjectionIso)
open P202.Homology.CellularDegrees.PositiveComparison

set_option backward.isDefEq.respectTransparency false

universe u

namespace JointGeometry.StableHurewicz.Absolute

export Specs (cubeSphere representative Orientation)

@[simp] theorem representative_projection {d : ℕ} {X : BasedSpace.{u}} (hd : 0 < d)
    (g : CubicalLoop d X) (z : Fin d → I) :
    representative hd g (quotientProjection (cubePair d) (ULift.up z)) = g z := rfl

open JointGeometry.StableHurewicz.Absolute.Specs (reducedIntegralHomology)

open private referenceCubeIso quotientPairFunctor quotientPairMap_natural prismCubeIso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeHurewicz

open KTheoryFoundations.FiberGroupSpec (cubeShift)

open private simplyConnected_of_piOne exists_vertexPair connectedThrough_iff_reducedHomology
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs

/-- The exact sequence of the singleton inclusion identifies the relative group
with the absolute group through the boundary homomorphism. -/
private def singletonBoundaryEquiv {P : SpacePair.{u}} (a : P.sub)
    [Subsingleton P.sub] (n : ℕ) : PiSucc (n + 1) a.val ≃* RelativePi n a := by
  let f := pointedInclusion a
  obtain ⟨h₁, h₂, _⟩ := exactHomotopyGroups f n
  have htriv (k : ℕ) : Subsingleton (PiSucc k a) :=
    ⟨fun b c => Quotient.inductionOn₂ b c
      (fun p q => congrArg Quotient.mk' (GenLoop.ext p q (fun _ => Subsingleton.elim _ _)))⟩
  refine MulEquiv.ofBijective (boundaryMap f n) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_one (boundaryMap f n)).mpr
    intro b hb
    obtain ⟨c, hc⟩ := (h₁ b).mp hb
    rw [(htriv (n + 1)).elim c 1, map_one] at hc
    exact hc.symm
  · intro b
    exact (h₂ b).mp ((htriv n).elim _ _)

private def boundaryRepresentative {P : SpacePair.{u}} (a : P.sub) {n : ℕ}
    (g : GenLoop (Fin (n + 2)) P.space a.val) : RelativeLoop n a :=
  P202Specs.Topology.cubeMap (loopsToFiber (pointedInclusion a)) (cubeShift (n + 1) g)

private theorem singletonBoundaryEquiv_mk {P : SpacePair.{u}} (a : P.sub)
    [Subsingleton P.sub] {n : ℕ} (g : GenLoop (Fin (n + 2)) P.space a.val) :
    singletonBoundaryEquiv a n (Quotient.mk _ g) =
      Quotient.mk _ (boundaryRepresentative a g) := rfl

private def cubeSpherePairMap {P : SpacePair.{u}} (a : P.sub) {n : ℕ}
    (g : GenLoop (Fin (n + 2)) P.space a.val) : quotientPair (cubePair (n + 2)) ⟶ P :=
  ⟨TopCat.ofHom (representative (by omega) (X := ⟨P.space, a.val⟩) g).hom, by
    rintro _ ⟨z, hz, rfl⟩
    change g z.down ∈ P.subspace
    rw [GenLoop.boundary g _ hz]
    exact a.property⟩

private theorem relativeDisk_boundaryRepresentative {P : SpacePair.{u}} (a : P.sub)
    {n : ℕ} (g : GenLoop (Fin (n + 2)) P.space a.val) :
    relativeDisk (boundaryRepresentative a g) =
      (prismCubeIso (n + 1)).hom ≫ quotientPairMap (cubePair (n + 2)) ≫
        cubeSpherePairMap a g := by
  apply PairMap.ext
  ext z
  rfl

private theorem cubeProjection_isIso (n : ℕ) :
    IsIso ((relativeIntegralHomology ((n + 2 : ℕ) : ℤ)).map
      (quotientPairMap (cubePair.{u} (n + 2)))) := by
  let d := n + 2
  let F := relativeIntegralHomology.{u} (d : ℤ)
  let E := referenceCubeIso.{u} d
  let b : P202.Cellular.Sphere d :=
    ⟨EuclideanSpace.single ⟨0, by dsimp [d]; omega⟩ (1 : ℝ), by simp⟩
  have : IsIso (F.map (quotientPairMap (referenceDiskPair.{u} d))) := by
    let D : Data.{u} := P202.Homology.CellularDegrees.Geometry.referenceDiskGoodPairData d b
    exact P202.Homology.CellularDegrees.CoefficientAction.goodPairQuotient_relative ℤ ℤ D d
  let T := F.mapIso (quotientPairFunctor.mapIso E)
  let Q := asIso (F.map (quotientPairMap (referenceDiskPair d)))
  let q : referenceDiskPair.{u} d ⟶ quotientPair (referenceDiskPair d) := quotientPairMap _
  let q' : cubePair.{u} d ⟶ quotientPair (cubePair d) := quotientPairMap _
  have h : F.map E.hom ≫ F.map q' = (Q ≪≫ T).hom :=
    calc
      _ = F.map (E.hom ≫ q') := (F.map_comp E.hom q').symm
      _ = F.map (q ≫ quotientPairFunctor.map E.hom) :=
        congrArg (fun g : referenceDiskPair.{u} d ⟶ quotientPair (cubePair d) ↦ F.map g)
          (quotientPairMap_natural E.hom).symm
      _ = _ := F.map_comp q (quotientPairFunctor.map E.hom)
  have : IsIso (F.map E.hom ≫ F.map q') := h.symm ▸ (Q ≪≫ T).isIso_hom
  exact IsIso.of_isIso_comp_left (F.map E.hom) _

private instance cubeSphereSubsingleton (n : ℕ) :
    Subsingleton (quotientPair (cubePair.{u} (n + 2))).sub where
  allEq := by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    exact Subtype.ext (Quotient.sound (Or.inr ⟨ha, hb⟩))

private instance cubeSphereNonempty (n : ℕ) :
    Nonempty (quotientPair (cubePair.{u} (n + 2))).sub :=
  ⟨⟨(cubeSphere (n + 2)).point, ULift.up (fun _ ↦ 0), ⟨0, Or.inl rfl⟩, rfl⟩⟩

private def reducedSingletonIso (n : ℕ) (P : SpacePair.{u}) [Nonempty P.sub]
    [Subsingleton P.sub] :
    (reducedIntegralHomology ((n + 2 : ℕ) : ℤ)).obj P.space ≅
      H P ((n + 2 : ℕ) : ℤ) := by
  let f := homologyMap (reducedToOrdinary ℤ ℤ P.space) ((n + 2 : ℕ) : ℤ)
  haveI : IsIso f := reducedToOrdinary_homology_isIso ℤ ℤ P.space (n + 1)
  exact asIso f ≪≫ singletonSubspaceProjectionIso ℤ ℤ P (n + 2) (by omega)

private theorem reducedSingletonIso_natural (n : ℕ) {P Q : SpacePair.{u}}
    [Nonempty P.sub] [Subsingleton P.sub] [Nonempty Q.sub] [Subsingleton Q.sub] (f : P ⟶ Q) :
    (reducedIntegralHomology ((n + 2 : ℕ) : ℤ)).map f.map ≫ (reducedSingletonIso n Q).hom =
      (reducedSingletonIso n P).hom ≫ (relativeIntegralHomology ((n + 2 : ℕ) : ℤ)).map f := by
  simp only [reducedSingletonIso, Iso.trans_hom, asIso_hom]
  rw [← Category.assoc, reducedToOrdinary_homology_natural]
  simp only [Category.assoc]
  congr 1
  let j : ℤ := ((n + 2 : ℕ) : ℤ)
  change homologyMap (integralChains.map f.map) j ≫
      homologyMap (projection integralChains Q) j =
    homologyMap (projection integralChains P) j ≫
      homologyMap (relativeMap integralChains f) j
  rw [← homologyMap_comp, ← homologyMap_comp, projection_map]

private def cubeOrientationIso (n : ℕ) :
    H (prismPair.{u} (n + 1)) ((n + 2 : ℕ) : ℤ) ≅
      (reducedIntegralHomology ((n + 2 : ℕ) : ℤ)).obj (cubeSphere.{u} (n + 2)).space :=
  let F := relativeIntegralHomology.{u} ((n + 2 : ℕ) : ℤ)
  haveI := cubeProjection_isIso.{u} n
  F.mapIso (prismCubeIso (n + 1)) ≪≫ asIso (F.map (quotientPairMap (cubePair (n + 2)))) ≪≫
    (reducedSingletonIso n (quotientPair (cubePair (n + 2)))).symm

private theorem cubeOrientationIso_natural (n : ℕ) {P : SpacePair.{u}} (a : P.sub)
    [Subsingleton P.sub] (g : GenLoop (Fin (n + 2)) P.space a.val) :
    letI : Nonempty P.sub := ⟨a⟩
    (cubeOrientationIso n).hom ≫
      (reducedIntegralHomology ((n + 2 : ℕ) : ℤ)).map (cubeSpherePairMap a g).map ≫
      (reducedSingletonIso n P).hom =
      (relativeIntegralHomology ((n + 2 : ℕ) : ℤ)).map
        (relativeDisk (boundaryRepresentative a g)) := by
  let : Nonempty P.sub := ⟨a⟩
  rw [reducedSingletonIso_natural n (cubeSpherePairMap a g), relativeDisk_boundaryRepresentative]
  simp [cubeOrientationIso, Functor.map_comp, Category.assoc]

/-- The first possibly nonzero cubical homotopy group is the first possibly
nonzero reduced integral singular homology group, via fundamental classes. -/
theorem absoluteHurewicz : Specs.absoluteHurewicz.{u} := by
  intro n
  obtain ⟨o, ho⟩ := KTheoryFoundations.RelativeHurewicz.relativeHurewicz.{u} n
  refine ⟨o.trans (cubeOrientationIso n).toLinearEquiv, ?_⟩
  intro X hX
  have : SimplyConnectedSpace X.toBasedSpace :=
    simplyConnected_of_piOne hX.1 (hX.2 1 le_rfl (by omega))
  refine ⟨fun j hj => (connectedThrough_iff_reducedHomology X (n + 1)).mp hX j (by omega), ?_⟩
  let := X.cells
  let := JointGeometry.SpaceCofibers.cwStructure X
  obtain ⟨A, hA⟩ := exists_vertexPair X
  let B := JointGeometry.SpaceCofibers.toP202Subcomplex X A.subcomplex
  have hB : B.carrier = {X.point} :=
    (JointGeometry.SpaceCofibers.toP202Subcomplex_carrier X A.subcomplex).trans hA
  let P := cwPair (X := X.space) B
  let a : P.sub := ⟨X.point, by change X.point ∈ B.carrier; rw [hB]; exact mem_singleton _⟩
  have : Nonempty P.sub := ⟨a⟩
  have : Subsingleton P.sub := by
    have atPoint (b : P.sub) : b.val = X.point := by
      have hb : b.val ∈ B.carrier := b.property
      rw [hB] at hb
      exact mem_singleton_iff.mp hb
    exact ⟨fun b c => Subtype.ext ((atPoint b).trans (atPoint c).symm)⟩
  have : SimplyConnectedSpace P.sub := inferInstance
  have hLower (k : ℕ) (hk : k < n) : Subsingleton (RelativePi k a) := by
    have : Subsingleton (PiSucc (k + 1) a.val) := hX.2 (k + 2) (by omega) (by omega)
    exact (singletonBoundaryEquiv a k).surjective.subsingleton
  obtain ⟨e, he⟩ := (ho X.space B a hLower).2
  let J := reducedSingletonIso n P
  let m := AddEquiv.toMultiplicative J.toLinearEquiv.toAddEquiv
  refine ⟨(singletonBoundaryEquiv a n).trans (e.trans m.symm), ?_⟩
  intro g
  apply m.injective
  change m (m.symm (e (singletonBoundaryEquiv a n (Quotient.mk _ g)))) = _
  rw [m.apply_symm_apply, singletonBoundaryEquiv_mk, he]
  exact congrArg Multiplicative.ofAdd
    (ConcreteCategory.congr_hom (cubeOrientationIso_natural n a g).symm (o 1))

/-- The global orientation used for the absolute comparison in degree `n + 2`. -/
def orientation (n : ℕ) : Orientation.{u} (n + 2) :=
  Classical.choose (absoluteHurewicz.{u} n)

theorem comparison (n : ℕ) (X : BasedCW.{u})
    (hX : ConnectedThrough X.toBasedSpace (n + 1)) :
    (∀ j : ℤ, j < ((n + 2 : ℕ) : ℤ) →
      IsZero ((reducedIntegralHomology j).obj X.space)) ∧
    ∃ e : HomotopyGroup.Pi (n + 2) X.toBasedSpace X.point ≃*
        Multiplicative ((reducedIntegralHomology ((n + 2 : ℕ) : ℤ)).obj X.space),
      ∀ g : CubicalLoop (n + 2) X.toBasedSpace,
        e (Quotient.mk _ g) = Multiplicative.ofAdd
          ((reducedIntegralHomology ((n + 2 : ℕ) : ℤ)).map
            (TopCat.ofHom (representative (by omega) g).hom) (orientation n 1)) :=
  Classical.choose_spec (absoluteHurewicz.{u} n) X hX

end JointGeometry.StableHurewicz.Absolute
