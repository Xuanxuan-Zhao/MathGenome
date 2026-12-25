import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMSpaces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FieldProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.RelativeFundamentalClass
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Skeletal layers of the compact-open based path space. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped unitInterval TensorProduct

universe u

namespace JointGeometry.PathLayers.Specs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂ HasHomotopyGroups loops)
open JointGeometry.Homology.Specs
open P202Specs.RelativeSingularChains (PairMap)
open P202Specs.RelativeFundamentalClass.Triple
open P202Specs.ChainLES
open Top03Specs.HomologyCrossProduct (unionPair homologyCrossProduct absoluteToRelative)

abbrev Cell (B : BasedCW.{u}) (p : ℕ) :=
  letI := B.cells
  Topology.RelCWComplex.cell (Set.univ : Set B.toBasedSpace) p

/-- The union of cells of dimension strictly less than p, so stage 0 is empty. -/
def skeletonBelow (B : BasedCW.{u}) (p : ℕ) : Set B.toBasedSpace :=
  letI := B.hausdorff
  letI := B.cells
  Topology.RelCWComplex.skeletonLT (Set.univ : Set B.toBasedSpace) p

theorem skeletonBelow_mono (B : BasedCW.{u}) : Monotone (skeletonBelow B) := by
  letI := B.hausdorff
  letI := B.cells
  intro p q hpq
  exact Topology.RelCWComplex.skeletonLT_mono (C := (Set.univ : Set B.toBasedSpace)) (n := q) (m := p) (by exact_mod_cast hpq)

def pathSpace (B : BasedCW.{u}) : TopCat.{u} :=
  TopCat.of {γ : C(unitInterval, B.toBasedSpace) // γ 0 = B.point}

def endpoint (B : BasedCW.{u}) : pathSpace B ⟶ B.space :=
  TopCat.ofHom ⟨fun γ => γ.1 1, (continuous_eval_const 1).comp continuous_subtype_val⟩

abbrev fiber (B : BasedCW.{u}) : TopCat.{u} := (loops B.toBasedSpace).space

variable {B : BasedCW.{u}} {X : TopCat.{u}}

def stageSet (f : X ⟶ B.space) (p : ℕ) : Set X := f ⁻¹' skeletonBelow B p

abbrev stage (f : X ⟶ B.space) (p : ℕ) : TopCat.{u} := TopCat.of (stageSet f p)

def stageInclusion (f : X ⟶ B.space) {p q : ℕ} (h : p ≤ q) :
    stage f p ⟶ stage f q :=
  subspaceInclusion (Set.preimage_mono (skeletonBelow_mono B h))

def stageToTotal (f : X ⟶ B.space) (p : ℕ) : stage f p ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- At p this is the pair over the p-skeleton and the preceding skeleton. -/
def layer (f : X ⟶ B.space) (p : ℕ) : Pair.{u} :=
  subspacePair (stageSet f p) (stageSet f (p + 1))

def tripleChains (f : X ⟶ B.space) (p : ℕ) :=
  tripleSequence (M := stageSet f (p + 2)) (chains F₂)
    (Set.preimage_mono (f := Subtype.val)
      (Set.preimage_mono (f := f) (skeletonBelow_mono B (Nat.le_succ p))))

def tripleCochains (f : X ⟶ B.space) (p : ℕ) :=
  (tripleChains f p).op.map
    (P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ))

/-- Reassociate the two nested subtypes occurring in the lower triple layer. -/
def tripleLower (f : X ⟶ B.space) (p : ℕ) : Pair.{u} :=
  let A : Set (stageSet f (p + 2)) := Subtype.val ⁻¹' stageSet f p
  let C : Set (stageSet f (p + 2)) := Subtype.val ⁻¹' stageSet f (p + 1)
  subspacePair A C

def tripleLowerMap (f : X ⟶ B.space) (p : ℕ) : tripleLower f p ⟶ layer f p :=
  ⟨TopCat.ofHom ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩, fun _ h => h⟩

abbrev layerBoundary (f : X ⟶ B.space) (p : ℕ)
    (h : DegreewiseShortExact (tripleChains f p)) :=
  connecting h (p + 1 : ℤ) (p : ℤ) (by simp) ≫
    (relativeHomologyFunctor F₂ p).map (tripleLowerMap f p)

abbrev layerCoboundary (f : X ⟶ B.space) (p q : ℕ)
    (h : DegreewiseShortExact (tripleCochains f p)) :=
  (relativeCohomologyFunctor F₂ ((p + q : ℕ) : ℤ)).map (tripleLowerMap f p).op ≫
  connecting h ((p + q : ℕ) : ℤ) (((p + 1) + q : ℕ) : ℤ) (by
    simp [Nat.cast_add]
    omega)

abbrev Disk (p : ℕ) := Metric.closedBall (0 : Fin p → ℝ) 1

def disk (p : ℕ) : Pair.{u} :=
  ⟨TopCat.of (ULift.{u} (Disk p)), {x | x.down.val ∈ Metric.sphere 0 1}⟩

def emptyPair (Y : TopCat.{u}) : Pair.{u} := ⟨Y, ∅⟩

/-- Characteristic map from the actual closed disk, including its boundary. -/
def characteristic (B : BasedCW.{u}) (p : ℕ) (i : Cell B p) :
    disk p ⟶ layer (𝟙 B.space) p := by
  letI := B.hausdorff
  letI := B.cells
  let g : (disk p).space → B.toBasedSpace :=
    fun x => Topology.RelCWComplex.map (C := (Set.univ : Set B.toBasedSpace)) p i x.down.val
  have cg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp (Topology.RelCWComplex.continuousOn (C := (Set.univ : Set B.toBasedSpace)) p i)).comp
      continuous_uliftDown
  have hg (x : (disk p).space) : g x ∈ stageSet (𝟙 B.space) (p + 1) :=
    by simpa only [g, stageSet, skeletonBelow, Set.mem_preimage, TopCat.coe_id, id_eq, Nat.cast_add, Nat.cast_one] using
      Topology.RelCWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set B.toBasedSpace)) p i ⟨x.down.val, x.down.property, rfl⟩
  exact ⟨TopCat.ofHom ⟨fun x => ⟨g x, hg x⟩, cg.subtype_mk hg⟩, fun x hx =>
    Topology.RelCWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set B.toBasedSpace)) p i
      ⟨x.down.val, hx, rfl⟩⟩

abbrev diskProduct (B : BasedCW.{u}) (p : ℕ) : Pair.{u} :=
  unionPair (disk p) (emptyPair (fiber B))

/-- The disk-product map projects to the characteristic map. On each fiber it
appends a path from the basepoint to the image of that disk point. -/
def IsDiskLift (B : BasedCW.{u}) (p : ℕ) (i : Cell B p)
    (l : diskProduct B p ⟶ layer (endpoint B) p) : Prop :=
  ∃ s : ∀ x : (disk p).space, Path B.point ((characteristic B p i).map x).val,
    ∀ (x : (disk p).space) (z : fiber B) (t : unitInterval),
      (l.map (x, z)).val.val t = (Path.trans z (s x)) t

abbrev layerEval (P : Pair.{u}) (k : ℤ) :=
  P202Specs.UniversalCoefficients.evaluation F₂ F₂ (relativeChains F₂ P) k

abbrev fiberEval (B : BasedCW.{u}) (q : ℕ) :=
  P202Specs.UniversalCoefficients.evaluation F₂ F₂ ((chains F₂).obj (fiber B)) q

/-- Homological probe obtained by crossing with the disk generator and mapping
the product into the skeletal layer. Evaluation against it fixes the cohomology
coordinate without requiring finite-dimensional fiber cohomology. -/
def cellProbe (B : BasedCW.{u}) (p q : ℕ)
    (g : HR F₂ (disk p) p)
    (l : diskProduct B p ⟶ layer (endpoint B) p) (z : H F₂ (fiber B) q) :
    HR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ) :=
  (relativeHomologyFunctor F₂ ((p + q : ℕ) : ℤ)).map l
    (homologyCrossProduct F₂ (disk p) (emptyPair (fiber B)) p q
      (g ⊗ₜ[F₂] absoluteToRelative F₂ (emptyPair (fiber B)) q z))

def restrict (f : X ⟶ B.space) (k : ℤ) {p q : ℕ} (h : p ≤ q) :
    HC F₂ (stage f q) k ⟶ HC F₂ (stage f p) k :=
  (cohomologyFunctor F₂ k).map (stageInclusion f h).op

def restrictTotal (f : X ⟶ B.space) (k : ℤ) (p : ℕ) :
    HC F₂ X k ⟶ HC F₂ (stage f p) k :=
  (cohomologyFunctor F₂ k).map (stageToTotal f p).op

def Compatible (f : X ⟶ B.space) (k : ℤ) :=
  {x : ∀ p, HC F₂ (stage f p) k // ∀ p, restrict f k (Nat.le_succ p) (x (p + 1)) = x p}

def toCompatible (f : X ⟶ B.space) (k : ℤ) (x : HC F₂ X k) : Compatible f k :=
  ⟨fun p => restrictTotal f k p x, fun p => by
    have e : stageInclusion f (Nat.le_succ p) ≫ stageToTotal f (p + 1) =
        stageToTotal f p := rfl
    have he := congrArg (fun m => ((cohomologyFunctor F₂ k).map m.op) x) e
    simpa only [restrict, restrictTotal, op_comp, Functor.map_comp, ModuleCat.comp_apply] using he⟩

namespace Expected

/-- Positive simply connected bases in the Eilenberg–Mac Lane family have
unique transport up to homotopy rel endpoints. -/
def transport : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n + 1) B →
    SimplyConnectedSpace B.toBasedSpace

/-- The cellular cohomology row uses the ordinary incidence coefficients.
The basis is prescribed by the characteristic disks, and the row isomorphisms
are prescribed by evaluating against the actual relative cross products. -/
def layers : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n + 1) B →
    ∃ (g : ∀ p : ℕ, HR F₂ (disk p) p)
      (b : ∀ p : ℕ, Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p))
      (l : ∀ (p : ℕ) (i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p)
      (e : ∀ p q : ℕ, HCR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ) ≃ₗ[F₂]
        (Cell B p → HC F₂ (fiber B) q)),
      (∀ p, g p ≠ 0) ∧
      (∀ p i, b p i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) (g p)) ∧
      (∀ p i, IsDiskLift B p i (l p i)) ∧
      (∀ (p : ℕ) (k : ℤ), k < p → IsZero (HCR F₂ (layer (endpoint B) p) k)) ∧
      (∀ p q x i z, fiberEval B q (e p q x i) z =
        layerEval (layer (endpoint B) p) ((p + q : ℕ) : ℤ) x
          (cellProbe B p q (g p) (l p i) z)) ∧
      ∀ p : ℕ, ∃ (hb : DegreewiseShortExact (tripleChains (𝟙 B.space) p))
        (he : DegreewiseShortExact (tripleCochains (endpoint B) p)),
        ∀ (q : ℕ) (x : HCR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ)) (i : Cell B (p + 1)),
        let a := (b p).repr (layerBoundary (𝟙 B.space) p hb (b (p + 1) i))
        e (p + 1) q (layerCoboundary (endpoint B) p q he x) i =
          a.sum (fun j c => c • e p q x j)

/-- Stage p is the inverse image of the (p-1)-skeleton. In degree k the
restriction is invertible for p > k+1. The map to the full inverse limit is
induced by the actual restriction maps in every degree. -/
def convergence : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n + 1) B →
    ∀ k : ℤ,
      Function.Bijective (toCompatible (endpoint B) k) ∧
      ∀ (p : ℕ), k + 1 < (p : ℤ) →
        IsIso (restrictTotal (endpoint B) k p) ∧
        ∀ (q : ℕ) (h : p ≤ q), IsIso (restrict (endpoint B) k h)

end Expected
end JointGeometry.PathLayers.Specs
