import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SobolevDerivatives
import MathGenome.Internal.LinearPDE.P201Specs.Common.Cutoff

noncomputable section
namespace Geo0701.DifferentiatedEquation.Spec

open P201Specs P201Specs.InteriorH2
open P102.U4 (coefficientPartial)
open P102.U4.DifferenceQuotient
open Geo0701.SobolevDerivatives.Spec (RepresentsDerivative)
open scoped ENNReal ContDiff

/-- The matrix entry in the fixed Euclidean coordinates used by the weak equation. -/
def coefficientEntry {n : ℕ} {Ω : Domain n}
    {A : Space n → Space n →L[ℝ] Space n}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω) (i j : Fin n) : SmoothCoefficient ℝ Ω :=
  ⟨fun x => A x (coordinate n j) i,
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)⟩

/-- Split each direction between the coefficient and the derivative index.
Equal directions are split separately, retaining the multinomial multiplicities. -/
def productExpansion {n : ℕ} {Ω : Domain n} {R : Type*} [Add R]
    (term : SmoothCoefficient ℝ Ω → MultiIndex n → R) :
    List (Fin n) → SmoothCoefficient ℝ Ω → MultiIndex n → R
  | [], a, β => term a β
  | i :: l, a, β =>
      productExpansion term l (coefficientPartial i a) β +
      productExpansion term l a ({i} + β)

/-- The part of the Leibniz sum with at least one derivative on the coefficient. -/
def commutatorExpansion {n : ℕ} {Ω : Domain n} {R : Type*} [Add R] [Zero R]
    (term : SmoothCoefficient ℝ Ω → MultiIndex n → R) :
    List (Fin n) → SmoothCoefficient ℝ Ω → MultiIndex n → R
  | [], _, _ => 0
  | i :: l, a, β =>
      productExpansion term l (coefficientPartial i a) β +
      commutatorExpansion term l a ({i} + β)

/-- The sum of the positive divergences of the commutator fluxes, with the
outer divergence derivative expanded by the first derivative product rule. -/
def load {n : ℕ} {Ω : Domain n} {A : Space n → Space n →L[ℝ] Space n}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω) (α : MultiIndex n)
    (d : MultiIndex n → Space n → ℝ) : Space n → ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    commutatorExpansion
      (fun a β x => (coefficientPartial i a).val x * d β x + a.val x * d ({i} + β) x)
      (α.sort (· ≤ ·)) (coefficientEntry hA i j) {j}

/-- The differentiated equation on an open domain, in particular on each
coordinate ball. The weak equation uses the sign of −div(A grad). -/
def differentiatedEquation : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Domain n}
    {A : Space n → Space n →L[ℝ] Space n}, ∀ hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω,
    ∀ {m : ℕ} {u : Space n → ℝ}, 1 ≤ m → LocallyH Ω m u →
    LocalWeakEquation Ω A u (fun _ => 0) →
    ∀ α : MultiIndex n, α.card = m - 1 →
      ∃ v f : Space n → ℝ,
        LocallyH Ω 1 v ∧ RepresentsDerivative Ω α u v ∧
        LocallyMemLp Ω 2 f ∧ LocalWeakEquation Ω A v f ∧
        ∃ d : MultiIndex n → Space n → ℝ,
          (∀ β : MultiIndex n, β.card ≤ m →
            LocallyMemLp Ω 2 (d β) ∧ RepresentsDerivative Ω β u (d β)) ∧
          v = d α ∧ f = load hA α d

end Geo0701.DifferentiatedEquation.Spec
