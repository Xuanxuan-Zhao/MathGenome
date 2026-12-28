import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace JointFoundations.FND03.PAdic
open Valued

def integers (p : ℕ) [Fact p.Prime] : ValuationSubring ℚ_[p] :=
  ValuationSubring.ofSubring (PadicInt.subring p) fun x => by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact or_iff_not_imp_left.mpr fun h => inv_le_one_of_one_le₀ (le_of_not_ge h)

def angular (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : Residue (integers p) :=
  residue (integers p) (x / (p : ℚ_[p]) ^ x.valuation)

def reduction (p : ℕ) [Fact p.Prime] : Residue (integers p) ≃+* ZMod p :=
  PadicInt.residueField

def integersType := ∀ (p : ℕ) [Fact p.Prime], ValuationSubring ℚ_[p]
def angularType := ∀ (p : ℕ) [Fact p.Prime], ℚ_[p] → Residue (integers p)
def reductionType := ∀ (p : ℕ) [Fact p.Prime], Residue (integers p) ≃+* ZMod p

namespace Laws
def completion : Prop := ∀ (p : ℕ) [Fact p.Prime],
  CompleteSpace ℚ_[p] ∧ DenseRange ((↑) : ℚ → ℚ_[p]) ∧
  ∀ q : ℚ, ‖(q : ℚ_[p])‖ = (padicNorm p q : ℝ) ∧
    (q : ℚ_[p]).valuation = padicValRat p q

def values : Prop := ∀ (p : ℕ) [Fact p.Prime],
  (p : ℚ_[p]).valuation = 1 ∧
  (∀ n : ℤ, ((p : ℚ_[p]) ^ n).valuation = n) ∧
  ∃ e : Gamma (integers p) ≃+o ℤ,
    ∀ x : ℚ_[p], WithTop.map e (value (integers p) x) = Padic.addValuation x

def residues : Prop := ∀ (p : ℕ) [Fact p.Prime],
  (∀ x : integers p, reduction p (IsLocalRing.residue _ x) = PadicInt.toZMod x) ∧
  (∀ x : integers p, (x ∈ maximalIdeal (integers p) ↔ 0 < value (integers p) x) ∧
    (PadicInt.toZMod (p := p) x = 0 ↔ x ∈ maximalIdeal (integers p))) ∧
  (∀ q : ℚ, (q : ℚ_[p]) ∈ integers p →
    (q.den : ZMod p) ≠ 0 ∧ reduction p (residue (integers p) (q : ℚ_[p])) =
      (q.num : ZMod p) / q.den)

def angularLaw : Prop := ∀ (p : ℕ) [Fact p.Prime],
  IsAngularComponent (integers p) (angular p) ∧
  ∀ x : ℚ_[p], x ≠ 0 → value (integers p) (x / (p : ℚ_[p]) ^ x.valuation) = 0
end Laws
end JointFoundations.FND03.PAdic
