import Mathlib.Algebra.BigOperators.Pi
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CharacterData

/-! Compact-open duals of finite products and coordinatewise bidual evaluation. -/

namespace Specs.AN06.Groups

universe u v

/-- The finite-product identifications on the dual and bidual, with their coordinate formulas. -/
def productDualProp : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (G : ι → Type v)
    [∀ i, CommMonoid (G i)] [∀ i, TopologicalSpace (G i)],
    ∃ e : PontryaginDual (∀ i, G i) ≃ₜ* (∀ i, PontryaginDual (G i)),
      (∀ (χ : PontryaginDual (∀ i, G i)) (i : ι) (x : G i),
        e χ i x = χ (Pi.mulSingle i x)) ∧
      (∀ (χ : ∀ i, PontryaginDual (G i)) (x : ∀ i, G i),
        e.symm χ x = ∏ i, χ i (x i)) ∧
      ∃ b : PontryaginDual (PontryaginDual (∀ i, G i)) ≃ₜ*
          (∀ i, PontryaginDual (PontryaginDual (G i))),
        (∀ (Ψ : PontryaginDual (PontryaginDual (∀ i, G i))) (i : ι)
            (χ : PontryaginDual (G i)),
          b Ψ i χ = Ψ (e.symm (Pi.mulSingle i χ))) ∧
        ∀ x : ∀ i, G i, b (bidualEval x) = fun i => bidualEval (x i)

/-- When evaluation is a topological isomorphism on every factor, it is so on the product. -/
def productBidualityProp : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (G : ι → Type v)
    [∀ i, CommMonoid (G i)] [∀ i, TopologicalSpace (G i)]
    (e : ∀ i, G i ≃ₜ* PontryaginDual (PontryaginDual (G i))),
    (∀ (i : ι) (x : G i), e i x = bidualEval x) →
    ∃ b : (∀ i, G i) ≃ₜ* PontryaginDual (PontryaginDual (∀ i, G i)),
      ∀ x : ∀ i, G i, b x = bidualEval x

end Specs.AN06.Groups
