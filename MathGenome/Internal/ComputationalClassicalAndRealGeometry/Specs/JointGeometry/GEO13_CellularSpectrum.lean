import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableChains
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.CellularDegrees
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! The skeletal filtration of a sequential CW spectrum and its ordinary cellular chains. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs
open JointGeometry.StableChains.Specs (FilteredCW Chains assembledChains assembledMap
  chainsDiagramMap homology relativeHomology relativeProjection)
open JointGeometry.CWReplacement.Specs (HasCWStructure)
open JointGeometry.StableExcision.Specs (BoundedBelow)
open scoped unitInterval

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace JointGeometry.CellularSpectrum.Specs

def inducedHomology (R : Type v) [CommRing R] {E F : Spectrum.{u}} (f : E ⟶ F) (q : ℤ) :
    homology R E q ⟶ homology R F q :=
  colimMap (Functor.whiskerRight (chainsDiagramMap R f) (HomologicalComplex.homologyFunctor _ _ q))

def skeletonToSpectrum (E : FilteredCW.{u}) (k : ℤ) : E.skeleton k ⟶ E.spectrum where
  level _ := ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl⟩
  commute _ _ _ := rfl

/-- A lower bound on stable cell dimensions. The skeleta below it consist of the point. -/
def CellBoundedBelow (E : FilteredCW.{u}) : Prop :=
  ∃ b : ℤ, ∀ k < b, ∀ n, E.skel k n = {(E.spectrum.stage n).point}

private theorem projection_connecting (R : Type v) [CommRing R]
    {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n, Topology.IsEmbedding (f.level n).hom) (k : ℤ) :
    relativeProjection R f k ≫ StableChains.Specs.relativeConnecting R f hf k = 0 := by
  unfold relativeProjection StableChains.Specs.relativeConnecting P202Specs.ChainLES.connecting
  exact ShortComplex.ShortExact.comp_δ
    (S := ShortComplex.cokernelSequence (assembledMap R f)) _ k (k-1) (by
      change k - 1 + 1 = k
      omega)

set_option maxHeartbeats 1000000 in
def cellularComplex (R : Type v) [CommRing R] (E : FilteredCW.{u}) : Chains.{u,v} R where
  X := E.layer R
  d i j := if h : i - 1 = j then E.boundary R i ≫ eqToHom (congrArg (E.layer R) h) else 0
  shape i j h := by
    change ¬ (j + 1 = i) at h
    rw [dite_eq_right (show i - 1 ≠ j by omega)]
  d_comp_d' i j k hij hjk := by
    change j + 1 = i at hij
    change k + 1 = j at hjk
    have hj : i - 1 = j := by omega
    have hk : i - 1 - 1 = k := by omega
    clear hij hjk
    subst j
    subst k
    simp only [dite_true, eqToHom_refl, Category.comp_id]
    unfold FilteredCW.boundary
    rw [Category.assoc, ← Category.assoc (relativeProjection R _ _) _ _,
      projection_connecting, zero_comp, comp_zero]

/-- A presentation of the ordinary CW structure on a stage. The equality of
skeleta records the same filtration as the original relative CW structure
with the distinguished vertex as its base. -/
structure StageCW (E : FilteredCW.{u}) (n : ℕ) where
  cw : P202.Cellular.CWStructure (E.spectrum.stage n)
  skeletal (d : ℕ) :
    letI := cw
    P202.Cellular.skeletonLT (E.spectrum.stage n) (d + 1) = E.skel ((d : ℤ) - n) n

open P202.Cellular P202Specs.CellularChains P202Specs.CellularDegrees in
/-- The finite-stage cellular groups, with their ordinary characteristic maps.
Their maps to the stable layers will use the stage inclusion of relative chains. -/
abbrev stageCellularGroup (R : Type v) [CommRing R] {E : FilteredCW.{u}} {n : ℕ}
    (A : StageCW E n) (d : ℕ) : ModuleCat.{max u v} R :=
  letI := A.cw
  chainGroup (E.spectrum.stage n) R R d

open P202.Cellular P202Specs.CellularChains in
def stageCellularBoundary (R : Type v) [CommRing R] {E : FilteredCW.{u}} {n : ℕ}
    (A : StageCW E n) (d : ℕ) : stageCellularGroup R A (d + 1) ⟶ stageCellularGroup R A d :=
  letI := A.cw
  differential (E.spectrum.stage n) R R d

open JointGeometry.StableChains.Specs in
/-- The map of stage relative chains into the assembled relative chains. Both
quotients use the very same inclusion of skeletons. -/
def stageRelativeToAssembly (R : Type v) [CommRing R] {E F : Spectrum.{u}} (f : E ⟶ F)
    (n : ℕ) :
    cokernel ((chainsDiagramMap R f).app n) ⟶ relativeChains R f :=
  cokernel.map _ _ (colimit.ι (chainsDiagram R E) n) (colimit.ι (chainsDiagram R F) n)
    (by exact (ι_colimMap (chainsDiagramMap R f) n).symm)

open JointGeometry.StableChains.Specs in
abbrev stageLayer (R : Type v) [CommRing R] (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) :=
  (cokernel ((chainsDiagramMap R (E.skelInclusion (show k - 1 ≤ k by omega))).app n)).homology k

def stageLayerToAssembly (R : Type v) [CommRing R] (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) :
    stageLayer R E k n ⟶ E.layer R k :=
  homologyMap (stageRelativeToAssembly R (E.skelInclusion (show k - 1 ≤ k by omega)) n) k

/-- The increasing skeletal diagram, starting at dimension b. -/
def skeletalDiagram (E : FilteredCW.{u}) (b : ℤ) : ℕ ⥤ Spectrum.{u} :=
  Functor.ofSequence (X := fun n => E.skeleton (b + n))
    (fun n => E.skelInclusion (show b + (n : ℤ) ≤ b + (↑(n + 1) : ℤ) by omega))

namespace Expected

/-- Stabilized ordinary singular homology is invariant under a stable equivalence
of the bounded-below CW spectra. -/
def stableInvariance : Prop :=
  ∀ (R : Type v) [CommRing R] {E F : Spectrum.{u}} (f : E ⟶ F),
    HasCWStructure E → HasCWStructure F → BoundedBelow E → BoundedBelow F →
    stableEquivalence f → ∀ q : ℤ, IsIso (inducedHomology R f q)

/-- In degree q the map out of the (q+1)-skeleton identifies its stable homology
with that of the union. This assertion includes the actual comparison map. -/
def skeletalStabilization : Prop :=
  ∀ (R : Type v) [CommRing R] (E : FilteredCW.{u}) (q k : ℤ), q + 1 ≤ k →
    IsIso (inducedHomology R (skeletonToSpectrum E k) q)

/-- CW stage charts can be taken on the actual underlying stage, with the
basepoint contributing the distinguished vertex. -/
def stagePresentation : Prop :=
  ∀ (E : FilteredCW.{u}) (n : ℕ), Nonempty (StageCW E n)

/-- The stable sphere shifts include every integer cell dimension.
The coproduct comparison uses the inclusions of the actual wedge. -/
def sphereWedgeHomology : Prop :=
  ∀ (R : Type v) [CommRing R] (J : Type u) (k : ℤ),
    let S := shift k StableExact.Specs.sphereSpectrum.{u}
    let W := wedge (fun _ : J => S)
    (∀ q : ℤ, q ≠ k → IsZero (homology R W q)) ∧
    ∃ s : R ≃ₗ[R] homology R S k,
      ∃ e : homology R W k ≃ₗ[R] (J →₀ R),
        ∀ i m, e (inducedHomology R (wedgeSummand (fun _ : J => S) i) k (s m)) =
          Finsupp.single i m

/-- Each successive pair has homology concentrated in its cell degree. -/
def layerVanishing : Prop :=
  ∀ (R : Type v) [CommRing R] (E : FilteredCW.{u}) (k q : ℤ), q ≠ k →
    IsZero (relativeHomology R (E.skelInclusion (show k - 1 ≤ k by omega)) q)

def cellularComparison : Prop :=
  ∀ (R : Type v) [CommRing R] (E : FilteredCW.{u}), CellBoundedBelow E → ∀ q : ℤ,
    Nonempty ((cellularComplex R E).homology q ≅ homology R E.spectrum q)

open P202.Cellular P202Specs.CellularChains P202Specs.CellularDegrees in
/-- At any positive target dimension, the actual attaching map followed by the
collapse onto a selected cell gives the integral degree in that matrix position.
The orientations are tracked by the boundary-sphere and disk-quotient charts. -/
def stageDegreeFormula : Prop :=
  ∀ (R : Type v) [CommRing R] (E : FilteredCW.{u}) (n : ℕ) (A : StageCW E n),
  letI := A.cw
  ∀ (d : ℕ) (_hd : 0 < d)
    (b : (referenceDiskPair.{u} d).sub)
    (hS : ∀ _ : Cell (E.spectrum.stage n) (d + 1),
      (referenceDiskPair.{u} (d + 1)).sub ≃ₜ liftedSphere.{u} d)
    (hT : ∀ _ : Cell (E.spectrum.stage n) d,
      P202Specs.GoodPairQuotient.quotientSpace (referenceDiskPair.{u} d) ≃ₜ liftedSphere.{u} d)
    (s : R ≃ₗ[R] P202Specs.SingularChains.homology R R (liftedSphere.{u} d) d),
    ∃ (gS : ∀ _ : Cell (E.spectrum.stage n) (d + 1), R ≃ₗ[R]
        P202Specs.RelativeSingularChains.relativeHomology R R (referenceDiskPair.{u} (d + 1))
          ((d + 1 : ℕ) : ℤ))
      (gT : ∀ _ : Cell (E.spectrum.stage n) d, R ≃ₗ[R]
        P202Specs.RelativeSingularChains.relativeHomology R R (referenceDiskPair.{u} d) d)
      (e : stageCellularGroup R A d ≃ₗ[R] (Cell (E.spectrum.stage n) d →₀ R)),
      (∀ c, SourceChartCoordinate R R d (hS c) s (gS c)) ∧
      (∀ c, TargetChartCoordinate R R d (hT c) s (gT c)) ∧
      CellwiseCharacteristicCoordinates R R (E.spectrum.stage n) d gT e ∧
      (∀ j, ∃ q, SelectedCellCollapse (E.spectrum.stage n) d j b q ∧
        ∀ i m, e (stageCellularBoundary R A d
            (cellClass (E.spectrum.stage n) R R (d + 1) i (gS i m))) j =
          P202Specs.Degree.degree d (chartAttachingMap (E.spectrum.stage n) d (hS i) (hT j) q i) • m) ∧
      ∀ i, ∃ F : Finset (Cell (E.spectrum.stage n) d),
        ∀ a j, j ∉ F →
          e (stageCellularBoundary R A d (cellClass (E.spectrum.stage n) R R (d + 1) i a)) j = 0

open P202.Cellular in
/-- The cellular groups of a stage use a direct sum, including for infinite
cell sets. The successive-pair isomorphisms must transport the actual stage
differential to the stable boundary, with the regrading sign. Positive stage
dimensions suffice by taking a later spectrum stage. At stage dimension zero
the ordinary cellular chains also have the distinguished base vertex. -/
def stageCellularAssembly : Prop :=
  ∀ (R : Type v) [CommRing R] (E : FilteredCW.{u}) (n : ℕ) (A : StageCW E n),
    letI := A.cw
    ∃ φ : (∀ (d : ℕ) (_ : 0 < d), @Iso (ModuleCat.{max u v} R) _
        (stageCellularGroup R A d) (stageLayer R E ((d : ℤ) - n) n)),
      (∀ d : ℕ, Nonempty (stageCellularGroup R A d ≃ₗ[R] (Cell (E.spectrum.stage n) d →₀ R))) ∧
      ∀ (d : ℕ) (hd : 0 < d),
        (φ (d + 1) (Nat.succ_pos d)).hom ≫ stageLayerToAssembly R E ((↑(d + 1) : ℤ) - n) n ≫
          (cellularComplex R E).d ((↑(d + 1) : ℤ) - n) ((d : ℤ) - n) =
        ((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • (stageCellularBoundary R A d ≫
          (φ d hd).hom ≫ stageLayerToAssembly R E ((d : ℤ) - n) n)

/-- Every element of the stable cellular group is already represented at a
spectrum stage, and equality of stage representatives is detected in a common
later stage of the actual relative chain diagram. -/
def layerAssembly : Prop :=
  ∀ (R : Type v) [CommRing R] (E : FilteredCW.{u}) (k : ℤ),
    let f := E.skelInclusion (show k - 1 ≤ k by omega)
    let D := cokernel (chainsDiagramMap R f) ⋙ HomologicalComplex.homologyFunctor _ _ k
    ∃ e : colimit D ≅ E.layer R k,
      ∀ n, ∃ a : D.obj n ≅ stageLayer R E k n,
        colimit.ι D n ≫ e.hom = a.hom ≫ stageLayerToAssembly R E k n

def coefficientChange : Prop :=
  ∀ (E : FilteredCW.{u}), CellBoundedBelow E →
    Nonempty (((ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).mapHomologicalComplex
      (ComplexShape.down ℤ)).obj (cellularComplex ℤ E) ≅ cellularComplex (ZMod 2) E)

end Expected
end JointGeometry.CellularSpectrum.Specs
