import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolytopeCuts
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GTriangulateComplex

noncomputable section
open MeasureTheory A056.Geometry
open scoped RealInnerProductSpace

namespace A056.Refinement
variable {N : ℕ}

def topCells (D : Set (Set (E N))) (P : Set (E N)) (k : ℕ) :=
  {S ∈ D | S ⊆ P ∧ affineDim S = k}

namespace Spec

def common : Prop :=
  ∀ {N : ℕ} {C : Set (Set (E N))} {L : Set (E N × ℝ)},
    C.Finite → (∀ P ∈ C, IsPolytope P) → L.Finite →
    ∃ D, IsTriangulation D (complexSupport C) ∧
      (∀ S ∈ D, ∃ P ∈ C, S ⊆ P) ∧
      (∀ S ∈ D, ∀ h ∈ L, (∀ x ∈ S, ⟪h.1, x⟫ ≤ h.2) ∨ (∀ x ∈ S, h.2 ≤ ⟪h.1, x⟫)) ∧
      (∀ P ∈ C, ∀ F, IsFace P F → IsTriangulation (Pulling.cells D F) F) ∧
      D.PairwiseDisjoint (intrinsicInterior ℝ)

def support : Prop :=
  ∀ {N k : ℕ} (f : E k →ᵃⁱ[ℝ] E N) {P : Set (E k)}, FullPolytope P →
    IsPolytope (f '' P) ∧ affineDim (f '' P) = k

def null : Prop :=
  ∀ {N k : ℕ} {S : Set (E N)}, Convex ℝ S → affineDim S < k → H k S = 0

def overlap : Prop :=
  ∀ {N k : ℕ} {D : Set (Set (E N))}, IsPolytopeComplex D →
    ∀ S ∈ D, ∀ T ∈ D, S ≠ T → affineDim S = k → affineDim T = k → H k (S ∩ T) = 0

def oriented : Prop :=
  ∀ {N k : ℕ} (f : E k →ᵃⁱ[ℝ] E N) {P : Set (E k)}, FullPolytope P →
    ∀ {D : Set (Set (E N))}, D.Finite → IsTriangulation (Pulling.cells D (f '' P)) (f '' P) →
      ∃ s : Finset (Set (E N)), (s : Set _) = topCells D (f '' P) k ∧
        (∀ S ∈ s, FullPolytope (f ⁻¹' S) ∧ f '' (f ⁻¹' S) = S) ∧
        polytopeCurrent f P = ∑ S ∈ s, polytopeCurrent f (f ⁻¹' S)

def point : Prop :=
  ∀ {N : ℕ} (x : E N) {D : Set (Set (E N))}, IsTriangulation (Pulling.cells D {x}) {x} →
    topCells D {x} 0 = {{x}} ∧
    pointCurrent x = ∑ _S ∈ ({ {x} } : Finset (Set (E N))), pointCurrent x

end Spec
end A056.Refinement
