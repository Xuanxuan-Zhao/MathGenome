import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch17.OrderDivisorDefinitions

namespace Specs.FourVolumeAnalysis.AN04.C06_05
open _root_.D12Complex.OrderDivisorDefinitions
open Specs.D12Complex.Ch17.OrderDivisorDefinitions

def omittedValue : Prop :=
  ∀ f : NonzeroEntireFunction, (¬ ∃ c : ℂ, ∀ z, f.toFun z = c) →
    order_value f ≠ ⊤ →
    ∀ a : ℂ, (∀ z, f.toFun z ≠ a) →
      ∃ Q : Polynomial ℂ, 0 < Q.natDegree ∧
        (∀ z, f.toFun z = a + Complex.exp (Q.eval z)) ∧
        ∀ b : ℂ, b ≠ a → Set.Infinite {z : ℂ | f.toFun z = b}

def nonintegralOrder : Prop :=
  ∀ f : NonzeroEntireFunction, (¬ ∃ c : ℂ, ∀ z, f.toFun z = c) →
    order_value f ≠ ⊤ → (∀ n : ℕ, order_value f ≠ ↑n) →
    ∀ b : ℂ, Set.Infinite {z : ℂ | f.toFun z = b}

end Specs.FourVolumeAnalysis.AN04.C06_05
