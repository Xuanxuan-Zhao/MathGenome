import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonoAdaptedCells
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_7
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.LocalOrientation

noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202Specs.LocalOrientation
open JointTopology JointTopology.Homotopy HCover.Spec HCellularCover
open JointTopology.CellQuotients JointTopology.CellChains
open Top03Specs.LocalSystem (fiber)
namespace IndexGeometry.TOP08.MonoCells
namespace CycleSpec

variable {X : Type} [TopologicalSpace X] [CWStructure X] {k : ℕ} {A : Subcomplex X}

def topFinite (h : Adapted k A) : Fintype (Relative A (k+1)) := by
  letI := h.finite
  letI : Finite (Cell X (k+1)) := Finite.of_injective (Sigma.mk (k+1))
    (fun _ _ e => by cases e; rfl)
  exact Fintype.ofFinite _

abbrev homol (R : Type) [CommRing R] (n : ℕ) := relativeHomologyFunctor R R (n : ℤ)

def liftedSum (h : Adapted k A) {b : X} [CWStructure (Total b)]
    (R : Lifted A b) (e : Orientation.{0} (k+1)) : C3_7.C R (k+1) :=
  letI := topFinite h
  ∑ c : Relative A (k+1), (homol ℤ (k+1)).map
    (diskMap R.sub (k+1) (R.label _ (c,1))) (e 1)

def evenBoundary : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] {k : ℕ}, 3 ≤ k →
  ∀ {A : Subcomplex X} (h : Adapted k A) {b : X} [CWStructure (Total b)]
    (R : Lifted A b) (e : Orientation.{0} (k+1)),
    ∃ w, boundary R.sub ℤ ℤ k (liftedSum h R e) = w + w

def detection : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] {k : ℕ}, 3 ≤ k →
  ∀ {A : Subcomplex X} (h : Adapted k A) {b : X} [CWStructure (Total b)]
    {R : Lifted A b} (e : Orientation.{0} (k+1))
    {L : LocalSystems.integral.{0,0} X} (W : C3_7.Model R L)
    (χ : fiber L b ≃+ ZMod 2) (z : W.dual.X (k+1)),
    (LinearMap.range (W.dual.d k (k+1)).hom).mkQ z = 0 ↔
      χ ((W.h (k+1) z).val (liftedSum h R e)) = 0

def pointRestriction (A : Subcomplex X) (x : X) (hx : x ∉ A.carrier) :
    total A ⟶ localPair X x :=
  ⟨𝟙 _,fun y hy he => hx (by change y = x at he; rwa [← he])⟩

def project (A : Subcomplex X) (n : ℕ) : stagePair A (n+1) ⟶ layer A n :=
  ⟨𝟙 _, fun _ h => Or.inl h⟩

/-- Projection to the top layer reads the reduction of each projected disk
with coefficient one. The same singular class generates every local group. -/
def Fundamental (h : Adapted k A) : Prop :=
  letI := topFinite h
  let F := homol (ZMod 2) (k+1)
  ∃ (o : ZMod 2 ≃ₗ[ZMod 2] F.obj (referenceDiskPair.{0} (k+1)))
    (u : F.obj (stagePair A (k+2))),
    F.map (project A (k+1)) u =
      ∑ c : Relative A (k+1), F.map (diskMap A (k+1) c) (o 1) ∧
    ∀ (x : X) (hx : x ∉ A.carrier), IsGenerator (ZMod 2)
      (F.map (toUnion A (k+2) ≫ pointRestriction A x hx) u)

def fundamentalClass : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (∀ [CWStructure (Cylinder k)] (A : Subcomplex (Cylinder k)),
      A.carrier = {x | x.1 = 0 ∨ x.1 = 1} → ∀ h : Adapted k A, Fundamental h) ∧
    ∀ {b : ℕ} (H : Holes k b) [CWStructure H.domain] (A : Subcomplex H.domain),
      A.carrier = H.rim → ∀ h : Adapted k A, Fundamental h

end CycleSpec
end IndexGeometry.TOP08.MonoCells
