import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellStructures
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Metrizable.Basic

open Set Topology P202.Cellular

namespace Geo0702.Spin.Nerve

universe u v

/-- The cover hypotheses used to form the locally finite nerve. -/
structure OpenCover (M : Type u) (ι : Type v) [TopologicalSpace M] where
  sets : ι → Set M
  isOpen : ∀ i, IsOpen (sets i)
  nonempty : ∀ i, (sets i).Nonempty
  compact_closure : ∀ i, IsCompact (closure (sets i))
  locallyFinite : LocallyFinite sets
  covers : (⋃ i, sets i) = univ

/-- The nerve consists of the nonempty finite faces with common intersection. -/
def nerve {M : Type u} {ι : Type v} (U : ι → Set M) : AbstractSimplicialComplex ι where
  simplices := {s | s.Nonempty ∧ ∃ x : M, ∀ i ∈ s, x ∈ U i}
  nonempty _ hs := hs.1
  face hs hts ht := ⟨ht, by
    obtain ⟨x, hx⟩ := hs.2
    exact ⟨x, fun i hi => hx i (hts hi)⟩⟩

/-- The open vertex star is the locus with positive barycentric coordinate. -/
def vertexStar {ι : Type v} (K : AbstractSimplicialComplex ι) (i : ι) :
    Set K.Realization :=
  {x | 0 < x.1.weights i}

/-- The common intersection of the vertex stars indexed by a face. -/
def starIntersection {ι : Type v} (K : AbstractSimplicialComplex ι) (s : Finset ι) :
    Set K.Realization :=
  {x | ∀ i ∈ s, x ∈ vertexStar K i}

namespace Expected

def countableNerve : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (U : OpenCover M ι),
    Countable ι ∧ (nerve U.sets).simplices.Countable

def locallyFiniteNerve : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (U : OpenCover M ι) (i : ι),
    {s ∈ (nerve U.sets).simplices | i ∈ s}.Finite

def nerveCW : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (U : OpenCover M ι),
    let K := nerve U.sets
    ∃ (C : CWStructure K.Realization)
      (indices : ∀ n, C.toCellStructure.Cell n ≃ {s : K.Simplex // s.1.card = n + 1}),
      letI : CWStructure K.Realization := C
      ∀ n (c : Cell K.Realization n),
        let s := (indices n c).1
        openCell K.Realization n c = K.simplexChart s '' K.simplexInterior s ∧
        ∃ e : Disk n ≃ₜ K.GeometricSimplex s,
          (characteristic K.Realization n c : Disk n → K.Realization) =
            K.simplexChart s ∘ e

def realizationTopology : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (U : OpenCover M ι),
    let X := (nerve U.sets).Realization
    TopologicalSpace.MetrizableSpace X ∧ LocallyCompactSpace X ∧
      SecondCountableTopology X ∧ LocallyPathConnectedSpace X

def vertexStarCover : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (U : OpenCover M ι),
    let K := nerve U.sets
    (∀ i, IsOpen (vertexStar K i)) ∧ LocallyFinite (vertexStar K) ∧
      (⋃ i, vertexStar K i) = univ ∧
      ∀ s : Finset ι, s.Nonempty →
        ((starIntersection K s).Nonempty ↔ s ∈ K.simplices) ∧
        ((starIntersection K s).Nonempty → ContractibleSpace (starIntersection K s))

def barycenterContraction : Prop := by
  classical
  exact
    ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] (U : OpenCover M ι),
      let K := nerve U.sets
      ∀ s ∈ K.simplices,
        ∃ (b : starIntersection K s)
          (H : C(unitInterval × starIntersection K s, starIntersection K s)),
          (∀ i, b.1.1.weights i = (if i ∈ s then (s.card : ℝ)⁻¹ else 0)) ∧
          ∀ t x i, (H (t, x)).1.1.weights i =
            (1 - (t : ℝ)) * x.1.1.weights i + (t : ℝ) * b.1.1.weights i

def emptyNerve : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [IsEmpty M] (U : OpenCover M ι),
    IsEmpty ι ∧ (nerve U.sets).simplices = ∅ ∧ IsEmpty (nerve U.sets).Realization

end Expected

end Geo0702.Spin.Nerve
