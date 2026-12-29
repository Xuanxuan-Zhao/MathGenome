import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PlaneData
import Mathlib.Analysis.Convex.Topology

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ENNReal
namespace A056

variable {N k : ℕ} {m : ℤ}

def IsChainBox (K : Set (E N)) : Prop :=
  ∃ a b : E N, (∀ i, a i ≤ b i) ∧ K = {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

def FullPolytope (P : Set (E k)) : Prop :=
  (∃ s : Set (E k), s.Finite ∧ P = convexHull ℝ s) ∧ (interior P).Nonempty

private abbrev normInst (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance polyhedralSpecExteriorENorm : ContinuousENorm (ExteriorVector N m) := normInst (ExteriorVector N m)

/-- Used with finite measures. -/
def constantCurrent (μ : Measure (E N)) (ξ : ExteriorVector N m) : Current (⊤ : Opens (E N)) m :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.apply ℝ ℝ) μ (fun _ => ξ)

def pointCurrent (x : E N) : Current (⊤ : Opens (E N)) 0 :=
  constantCurrent (m := 0) (Measure.dirac x) (frameVector (k := 0) Fin.elim0)

def polytopeCurrent (f : E k →ᵃⁱ[ℝ] E N) (P : Set (E k)) : Current (⊤ : Opens (E N)) k :=
  constantCurrent (m := k) ((H k).restrict (f '' P))
    (frameVector (fun i => f.linearIsometry (EuclideanSpace.basisFun (Fin k) ℝ i)))

/-- Both signs are included, in particular for the empty frame. -/
def polyhedralGenerators (K : Set (E N)) : (m : ℤ) → Set (Current (⊤ : Opens (E N)) m)
  | .negSucc _ => ∅
  | .ofNat 0 => {T | ∃ x ∈ K, T = pointCurrent x ∨ T = -pointCurrent x}
  | .ofNat (k+1) => {T | ∃ (f : E (k+1) →ᵃⁱ[ℝ] E N) (P : Set (E (k+1))),
      FullPolytope P ∧ f '' P ⊆ K ∧ (T = polytopeCurrent f P ∨ T = -polytopeCurrent f P)}

def polyhedralIn (K : Set (E N)) (m : ℤ) : AddSubgroup (Current (⊤ : Opens (E N)) m) :=
  AddSubgroup.closure (polyhedralGenerators K m)

abbrev PolyhedralChain (N : ℕ) (m : ℤ) := ↥(polyhedralIn (Set.univ : Set (E N)) m)

def polyhedralMass (A : PolyhedralChain N m) : ℝ≥0∞ := currentMass A.val

def fillingBoundary (C : PolyhedralChain N (m+1)) : Current (⊤ : Opens (E N)) m :=
  (add_sub_cancel_right m 1 : m+1-1 = m) ▸ currentBoundary C.val

def polyhedralFlat (A : PolyhedralChain N m) : ℝ≥0∞ :=
  ⨅ (B : PolyhedralChain N m) (C : PolyhedralChain N (m+1))
    (_ : A.val = B.val + fillingBoundary (m := m) C), polyhedralMass B + polyhedralMass C

def parameterSimplex (k : ℕ) : Set (E k) :=
  convexHull ℝ (insert 0 (Set.range (EuclideanSpace.basisFun (Fin k) ℝ)))

def simplexEdges (v : Fin (k+1) → E N) (i : Fin k) : E N := v i.succ - v 0

def simplexParam (v : Fin (k+1) → E N) (t : E k) : E N :=
  v 0 + ∑ i, t i • simplexEdges v i

open Classical in
def orderedSimplex (v : Fin (k+1) → E N) : Current (⊤ : Opens (E N)) k :=
  if LinearIndependent ℝ (simplexEdges v) then
    constantCurrent (m := k) (((euclideanVolume k).restrict (parameterSimplex k)).map
      (simplexParam v)) (frameVector (simplexEdges v))
  else 0

namespace PolyhedralDataSpec

def AmbientCurrentType := ℕ → ℤ → Type
def AmbientCurrentValue : AmbientCurrentType := fun N m => Current (⊤ : Opens (E N)) m

def IsChainBoxType := {N : ℕ} → Set (E N) → Prop
def IsChainBoxValue : IsChainBoxType := @A056.IsChainBox

def FullPolytopeType := {k : ℕ} → Set (E k) → Prop
def FullPolytopeValue : FullPolytopeType := @A056.FullPolytope

def constantCurrentType := {N : ℕ} → {m : ℤ} → Measure (E N) → ExteriorVector N m → Current (⊤ : Opens (E N)) m
def constantCurrentValue : constantCurrentType := @A056.constantCurrent

def pointCurrentType := {N : ℕ} → E N → Current (⊤ : Opens (E N)) 0
def pointCurrentValue : pointCurrentType := @A056.pointCurrent

def polytopeCurrentType := {N k : ℕ} → (E k →ᵃⁱ[ℝ] E N) → Set (E k) → Current (⊤ : Opens (E N)) k
def polytopeCurrentValue : polytopeCurrentType := @A056.polytopeCurrent

def polyhedralGeneratorsType := {N : ℕ} → Set (E N) → (m : ℤ) → Set (Current (⊤ : Opens (E N)) m)
def polyhedralGeneratorsValue : polyhedralGeneratorsType := @A056.polyhedralGenerators

def polyhedralInType := {N : ℕ} → Set (E N) → (m : ℤ) → AddSubgroup (Current (⊤ : Opens (E N)) m)
def polyhedralInValue : polyhedralInType := @A056.polyhedralIn

def PolyhedralChainType := ℕ → ℤ → Type
def PolyhedralChainValue : PolyhedralChainType := @A056.PolyhedralChain

def polyhedralMassType := {N : ℕ} → {m : ℤ} → PolyhedralChain N m → ℝ≥0∞
def polyhedralMassValue : polyhedralMassType := @A056.polyhedralMass

def fillingBoundaryType := {N : ℕ} → {m : ℤ} → PolyhedralChain N (m+1) → Current (⊤ : Opens (E N)) m
def fillingBoundaryValue : fillingBoundaryType := @A056.fillingBoundary

def polyhedralFlatType := {N : ℕ} → {m : ℤ} → PolyhedralChain N m → ℝ≥0∞
def polyhedralFlatValue : polyhedralFlatType := @A056.polyhedralFlat

def parameterSimplexType := (k : ℕ) → Set (E k)
def parameterSimplexValue : parameterSimplexType := @A056.parameterSimplex

def simplexEdgesType := {N k : ℕ} → (Fin (k+1) → E N) → Fin k → E N
def simplexEdgesValue : simplexEdgesType := @A056.simplexEdges

def simplexParamType := {N k : ℕ} → (Fin (k+1) → E N) → E k → E N
def simplexParamValue : simplexParamType := @A056.simplexParam

def orderedSimplexType := {N k : ℕ} → (Fin (k+1) → E N) → Current (⊤ : Opens (E N)) k
def orderedSimplexValue : orderedSimplexType := @A056.orderedSimplex

def polyhedral_outside : Prop :=
  ∀ {N : ℕ} {m : ℤ}, m < 0 ∨ (N : ℤ) < m → Subsingleton (PolyhedralChain N m)

def pointCurrent_apply : Prop :=
  ∀ {N : ℕ} (x : E N) (α : TestForm (⊤ : Opens (E N)) 0),
    pointCurrent x α = α x Fin.elim0

def polytopeCurrent_apply : Prop :=
  ∀ {N k : ℕ} (f : E k →ᵃⁱ[ℝ] E N) (P : Set (E k)), FullPolytope P →
    ∀ α : TestForm (⊤ : Opens (E N)) k,
    polytopeCurrent f P α = ∫ x in f '' P,
      α x (fun i => f.linearIsometry (EuclideanSpace.basisFun (Fin k) ℝ i)) ∂H k

def orderedSimplex_apply : Prop :=
  ∀ {N k : ℕ} (v : Fin (k+1) → E N), LinearIndependent ℝ (simplexEdges v) →
    ∀ α : TestForm (⊤ : Opens (E N)) k,
    orderedSimplex v α = ∫ t in parameterSimplex k,
      α (simplexParam v t) (simplexEdges v) ∂euclideanVolume k

def orderedSimplex_degenerate : Prop :=
  ∀ {N k : ℕ} (v : Fin (k+1) → E N), ¬ LinearIndependent ℝ (simplexEdges v) →
    orderedSimplex v = 0

end PolyhedralDataSpec
end A056
