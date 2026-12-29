import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies
open scoped RealInnerProductSpace NNReal
universe u
namespace A056.Geometry.C04_01Spec

def support_max : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K : ConvexBody V) (u : V),
    IsGreatest ((fun x : V => ⟪x, u⟫) '' (K : Set V)) (bodySupport K u)

def support_lipschitz : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K : ConvexBody V) (R : ℝ), (∀ x ∈ K, ‖x‖ ≤ R) →
    ∀ u v : V, |bodySupport K u - bodySupport K v| ≤ R * ‖u - v‖

def le_iff_support : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K L : ConvexBody V),
    K ≤ L ↔ ∀ u, bodySupport K u ≤ bodySupport L u

def support_combination : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K L : ConvexBody V) (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ u : V,
    bodySupport (a • K + b • L) u = a * bodySupport K u + b * bodySupport L u

def dist_le_iff_parallel : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K L : ConvexBody V) (r : ℝ), 0 ≤ r →
    (dist K L ≤ r ↔ K ≤ L + r • unitBody V ∧ L ≤ K + r • unitBody V)

def dist_le_iff_support : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K L : ConvexBody V) (r : ℝ), 0 ≤ r →
    (dist K L ≤ r ↔ ∀ u : V, ‖u‖ = 1 → |bodySupport K u - bodySupport L u| ≤ r)

def dist_support_max : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K L : ConvexBody V), 0 < Module.finrank ℝ V →
    IsGreatest ((fun u => |bodySupport K u - bodySupport L u|) '' {u : V | ‖u‖ = 1}) (dist K L)

def dist_dimension_zero : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K L : ConvexBody V), Module.finrank ℝ V = 0 →
    (K : Set V) = {0} ∧ dist K L = 0

def continuous_body_add : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    Continuous (fun p : ConvexBody V × ConvexBody V => p.1 + p.2)

def continuous_body_smul : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    Continuous (fun p : ℝ≥0 × ConvexBody V => (p.1 : ℝ) • p.2)

end A056.Geometry.C04_01Spec
