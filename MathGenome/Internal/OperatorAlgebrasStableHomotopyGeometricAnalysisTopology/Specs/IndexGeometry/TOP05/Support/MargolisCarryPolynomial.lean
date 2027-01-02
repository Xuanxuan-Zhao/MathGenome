import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic

noncomputable section
namespace IndexGeometry.TOP05.CarryPolynomial
variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]

def W (a b : R) : R :=
  ∑ i ∈ Finset.Ico 1 p, algebraMap (ZMod p) R ((i.factorial : ZMod p)⁻¹) * a^i *
    (algebraMap (ZMod p) R (((p-i).factorial : ZMod p)⁻¹) * b^(p-i))

def compose (a b : R × R × R) : R × R × R :=
  (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2+a.1*b.2.1)

def L (a b : R × R × R) : R :=
  W p a.2.2 b.2.2 + W p (a.2.2+b.2.2) (a.1*b.2.1)

namespace Spec
universe u
variable (p : ℕ) [Fact p.Prime]
def symmetry : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [Algebra (ZMod p) R] (a b : R), W p a b = W p b a
def additive : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [Algebra (ZMod p) R] (a b c : R),
    W p a b + W p (a+b) c = W p b c + W p a (b+c)
def multiplicative : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [Algebra (ZMod p) R] (a b c : R),
    p ≠ 2 → a^p = 0 → b^p = 0 → c^p = 0 →
      W p a b * W p (a+b) c = W p b c * W p a (b+c)
def initial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [Algebra (ZMod p) R] (a b c : R × R × R),
    a.1^p = 0 →
    L p b c - L p (compose a b) c + L p a (compose b c) - L p a b =
      W p a.1 b.1 * c.2.1^p
end Spec
end IndexGeometry.TOP05.CarryPolynomial
