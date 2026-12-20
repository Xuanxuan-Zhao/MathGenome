import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Nerve
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SimplicialApproximation

open Set Topology P202.Cellular

namespace Geo0702.Spin.Subdivision

open Nerve (OpenCover nerve)
universe u v

/-- The union of the closed simplices containing the given face. -/
def closedStar {ι : Type v} (K : AbstractSimplicialComplex ι) (s : K.Simplex) :
    Set K.Realization :=
  ⋃ (t : K.Simplex) (_ : s.1 ⊆ t.1), range (K.simplexChart t)

/-- A vertex of a subdivision simplex is its first face if it is contained
in every vertex of the chain. -/
def IsFirst {ι : Type v} {K : AbstractSimplicialComplex ι}
    (c : K.barycentricSubdivision.Simplex) (s : K.Simplex) : Prop :=
  s ∈ c.1 ∧ ∀ t ∈ c.1, s.1 ⊆ t.1

/-- The last face contains every vertex of the chain. -/
def IsLast {ι : Type v} {K : AbstractSimplicialComplex ι}
    (c : K.barycentricSubdivision.Simplex) (s : K.Simplex) : Prop :=
  s ∈ c.1 ∧ ∀ t ∈ c.1, t.1 ⊆ s.1

namespace Expected

def subdivisionHomeomorphism : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (U : OpenCover M ι),
    let K := nerve U.sets
    ∃ h : K.barycentricSubdivision.Realization ≃ₜ K.Realization,
      (h : K.barycentricSubdivision.Realization → K.Realization) = K.subdivisionMap

def chainEndpoints : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (U : OpenCover M ι),
    let K := nerve U.sets
    ∀ c : K.barycentricSubdivision.Simplex,
      (∃ s, IsFirst c s) ∧ (∃ s, IsLast c s)

def openChainCoordinates : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (U : OpenCover M ι),
    let K := nerve U.sets
    let Sd := K.barycentricSubdivision
    ∀ (c : Sd.Simplex) (s : K.Simplex), IsLast c s →
      ∀ p ∈ Sd.simplexInterior c, ∀ i,
        0 < (K.subdivisionMap (Sd.simplexChart c p)).1.weights i ↔ i ∈ s.1

def closedChainCarrier : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (U : OpenCover M ι),
    let K := nerve U.sets
    let Sd := K.barycentricSubdivision
    ∀ (c d : Sd.Simplex) (s : K.Simplex), IsFirst c s → d.1 ⊆ c.1 →
      K.subdivisionMap '' range (Sd.simplexChart d) ⊆ closedStar K s

def faceStarInclusion : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (U : OpenCover M ι),
    let K := nerve U.sets
    ∀ (c d : K.barycentricSubdivision.Simplex) (s t : K.Simplex),
      IsFirst c s → IsFirst d t → d.1 ⊆ c.1 →
      closedStar K t ⊆ closedStar K s

def closedStarContraction : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (U : OpenCover M ι),
    let K := nerve U.sets
    ∀ s : K.Simplex,
      IsClosed (closedStar K s) ∧
      ∃ (b : closedStar K s) (H : C(unitInterval × closedStar K s, closedStar K s)),
        b.1.1 = K.simplexBarycenter s ∧
        (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = b) ∧
        ∀ t x i, (H (t, x)).1.1.weights i =
          (1 - (t : ℝ)) * x.1.1.weights i + (t : ℝ) * b.1.1.weights i

end Expected
end Geo0702.Spin.Subdivision
