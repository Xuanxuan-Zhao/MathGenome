import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarFunctional

noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace A056.Geometry

def santaloPoint {n : ℕ} (K : Set (E n)) : E n :=
  Classical.epsilon fun z => z ∈ interior K ∧ IsMinOn (polarVolume K) (interior K) z

namespace GPolarMinimumSpec
def santaloPointType := ∀ {n : ℕ}, Set (E n) → E n
def santaloPointValue {n : ℕ} (K : Set (E n)) : E n :=
  Classical.epsilon fun z => z ∈ interior K ∧ IsMinOn (polarVolume K) (interior K) z

def polarVolume_boundary : Prop := ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n)),
  (interior (K : Set (E n))).Nonempty → ∀ q ∈ frontier (K : Set (E n)),
    Tendsto (polarVolume K) (𝓝[interior (K : Set (E n))] q) atTop

def santaloPoint_minimum : Prop := ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n)),
  (interior (K : Set (E n))).Nonempty →
    santaloPoint K ∈ interior (K : Set (E n)) ∧
    ∀ z ∈ interior (K : Set (E n)),
      IsMinOn (polarVolume K) (interior (K : Set (E n))) z ↔ z = santaloPoint K

def polarVolume_min_iff_centroid : Prop := ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n))
    {z : E n}, z ∈ interior (K : Set (E n)) →
    (IsMinOn (polarVolume K) (interior (K : Set (E n))) z ↔
      (polarVolume K z)⁻¹ • (∫ y in diamondPolar ((fun x => x - z) '' (K : Set (E n))),
        y ∂euclideanVolume n) = 0)

def santaloPoint_affine : Prop := ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n)),
  (interior (K : Set (E n))).Nonempty → ∀ (T : E n ≃ₗ[ℝ] E n) (b : E n),
  santaloPoint ((fun x => T x + b) '' (K : Set (E n))) = T (santaloPoint K) + b

def polarVolume_hyperplane : Prop := ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n))
    (u : E n) (m : ℝ),
  let S := interior (K : Set (E n)) ∩ {x | ⟪u,x⟫ = m}
  S.Nonempty → ∃ z ∈ S, IsMinOn (polarVolume K) S z ∧
    (∀ y ∈ S, IsMinOn (polarVolume K) S y → y = z) ∧
    ∀ v : E n, ⟪u,v⟫ = 0 → ⟪gradient (polarVolume K) z,v⟫ = 0

end GPolarMinimumSpec
end A056.Geometry
