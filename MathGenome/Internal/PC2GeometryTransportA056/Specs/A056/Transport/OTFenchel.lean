import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open scoped RealInnerProductSpace
namespace A056.OTPotential.FenchelSpec

def conjugate_proper : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : V → EReal} {a b : V}, ProperConvex φ → b ∈ subdifferential φ a →
    ProperConvex (conjugate φ)

def conjugate_lsc : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : V → EReal), LowerSemicontinuous (conjugate φ)

def fenchel : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : V → EReal}, ProperConvex φ → ∀ x y : V,
    (⟪x, y⟫ : EReal) ≤ φ x + conjugate φ y

def fenchel_eq_iff : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : V → EReal}, ProperConvex φ → ∀ x y : V,
    φ x + conjugate φ y = (⟪x, y⟫ : EReal) ↔ y ∈ subdifferential φ x

def dual_contact : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : V → EReal} {x y : V}, ProperConvex φ →
    φ x + conjugate φ y = (⟪x, y⟫ : EReal) → x ∈ subdifferential (conjugate φ) y

def affine_bounds : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : V → EReal} {a b : V}, b ∈ subdifferential φ a →
    (∀ x, ((realPart φ a + ⟪b, x - a⟫ : ℝ) : EReal) ≤ φ x) ∧
    (∀ y, ((⟪y, a⟫ - realPart φ a : ℝ) : EReal) ≤ conjugate φ y)

def potential_measurable : Prop :=
  ∀ {V : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    {φ : V → EReal}, LowerSemicontinuous φ → Measurable φ

def contact_measurable : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {φ : V → EReal}, ProperConvex φ → LowerSemicontinuous φ →
    MeasurableSet {p : V × V | p.2 ∈ subdifferential φ p.1}

end A056.OTPotential.FenchelSpec
