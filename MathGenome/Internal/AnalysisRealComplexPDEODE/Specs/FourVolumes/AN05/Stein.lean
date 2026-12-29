import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Spaces

noncomputable section
open TopologicalSpace Filter Topology
universe u
namespace FourVolumes.AN05

variable {X : TopCat.{u}} (A : ComplexSpace X)

/-- Global sections of the given structure sheaf, including nilpotents. -/
abbrev GlobalHolomorphic := Scalars A.ring ⊤

def globalGerm (s : GlobalHolomorphic A) (x : X) : analyticStalk A.ring x :=
  TopCat.Presheaf.germ A.ring.obj ⊤ x (by trivial) s

/-- Evaluate a lift in a chart through the point. The defining equations
vanish there, so this computes the residue of the section. -/
def globalValue (s : GlobalHolomorphic A) (x : X) : ℂ :=
  let h := (A.cover x).choose_spec
  let e := h.choose
  let y : e.domain := ⟨x, h.choose_spec⟩
  germValue (e.coord y) ((e.onto y (globalGerm A s x)).choose)

/-- The nonemptiness condition makes the empty hull empty independently
of the convention for the real supremum of the empty set. -/
def ComplexSpace.holomorphicHull (K : Set X) : Set X :=
  {x | K.Nonempty ∧ ∀ s : GlobalHolomorphic A,
    ‖globalValue A s x‖ ≤ sSup ((fun y => ‖globalValue A s y‖) '' K)}

def ComplexSpace.HolomorphicallyConvex : Prop :=
  ∀ K : Set X, IsCompact K → IsCompact (ComplexSpace.holomorphicHull A K)

def HolomorphicallySeparable : Prop :=
  ∀ x y : X, x ≠ y → ∃ s : GlobalHolomorphic A, globalValue A s x ≠ globalValue A s y

/-- A chart is a closed subspace of its open ambient set. Each coordinate
must be the restriction of one global section on the entire chart domain,
with equality in the quotient stalks even at nonreduced points. -/
def GlobalChartCoordinates {n : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n) : Prop :=
  ∃ F : Fin n → GlobalHolomorphic A, ∀ (y : e.domain) (j : Fin n),
    ∃ g : germRing (e.coord y),
      g.val = ((fun z : Cn n => z j) : Germ (𝓝 (e.coord y)) ℂ) ∧
      e.proj y g = globalGerm A (F j) y.val

def IsStein : Prop :=
  SecondCountableTopology X ∧ T2Space X ∧ ComplexSpace.HolomorphicallyConvex A ∧
    HolomorphicallySeparable A ∧
    ∀ x : X, ∃ n, ∃ e : AnalyticChart A.toLocalComplexSheaf n,
      x ∈ e.domain ∧ GlobalChartCoordinates A e

namespace Expected
def GlobalHolomorphicType := type_of% (@GlobalHolomorphic.{u})
def globalGermType := type_of% (@globalGerm.{u})
def globalValueType := type_of% (@globalValue.{u})
def spaceHolomorphicHullType := type_of% (@ComplexSpace.holomorphicHull.{u})
def spaceHolomorphicallyConvexType := type_of% (@ComplexSpace.HolomorphicallyConvex.{u})
def HolomorphicallySeparableType := type_of% (@HolomorphicallySeparable.{u})
def GlobalChartCoordinatesType := type_of% (@GlobalChartCoordinates.{u})
def IsSteinType := type_of% (@IsStein.{u})
end Expected
end FourVolumes.AN05
