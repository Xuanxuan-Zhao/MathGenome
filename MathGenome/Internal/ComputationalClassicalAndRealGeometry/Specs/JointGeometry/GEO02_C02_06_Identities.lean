import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs

/-! # Explicit bounded critical-pair representations for GEO02-C02-06 -/

universe u v

namespace Specs.JointGeometry.Groebner

open MvPolynomial

/-- The componentwise minimum describes the gcd of the two leading monomials.
The coefficient at each index is the sum of the contributions at that index. -/
def productCriterionType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (G : List (MvPolynomial (Fin n) K)) (i j : Fin G.length),
    m.leadingCoeff (G.get i) = 1 →
    m.leadingCoeff (G.get j) = 1 →
    m.degree (G.get i) ⊓ m.degree (G.get j) = 0 →
    isBoundedPairRepresentationValue m G (G.get i) (G.get j)
      (fun k =>
        (if k = j then G.get i - leadingMonomialValue m (G.get i) else 0) -
        (if k = i then G.get j - leadingMonomialValue m (G.get j) else 0))

/-- The given representations are oriented through the middle index.
Each is multiplied by the quotient of the target lcm by its own lcm. -/
def chainCriterionType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (G : List (MvPolynomial (Fin n) K)) (i j k : Fin G.length)
    (p q : Fin G.length → MvPolynomial (Fin n) K),
    m.leadingCoeff (G.get i) = 1 →
    m.leadingCoeff (G.get j) = 1 →
    m.leadingCoeff (G.get k) = 1 →
    m.degree (G.get j) ≤ m.degree (G.get i) ⊔ m.degree (G.get k) →
    isBoundedPairRepresentationValue m G (G.get i) (G.get j) p →
    isBoundedPairRepresentationValue m G (G.get j) (G.get k) q →
    let L := m.degree (G.get i) ⊔ m.degree (G.get k)
    let L₁ := m.degree (G.get i) ⊔ m.degree (G.get j)
    let L₂ := m.degree (G.get j) ⊔ m.degree (G.get k)
    isBoundedPairRepresentationValue m G (G.get i) (G.get k)
      (fun l => monomial (L - L₁) (1 : K) * p l + monomial (L - L₂) (1 : K) * q l)

end Specs.JointGeometry.Groebner
