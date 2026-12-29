import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CauchyKernel

noncomputable section
open Complex Real Filter
open scoped Topology
namespace FourVolumes.AN05.Expected

def borelOfSeparateContinuous : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ}, IsOpen U →
    (∀ a ∈ U, ∀ j : Fin n, ContinuousAt (fun w => f (Function.update a j w)) (a j)) →
    Measurable (U.domRestrict f)

def borelOfSeparate : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ},
    SeparatelyHolomorphicOn f U → Measurable (U.domRestrict f)

def boundedProductCauchy : Prop :=
  ∀ {n : ℕ} {a : Cn n} {r : Polyradius n} {U : Set (Cn n)} {f : Cn n → ℂ},
    closedPolydisc a r ⊆ U → (∀ x ∈ U, ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M) → SeparatelyHolomorphicOn f U →
    (∀ z ∈ polydisc a r,
      f z = 1 / (2 * π * I : ℂ)^n * orderedCircleIntegral a r.val (cauchyIntegrand f z) ∧
      orderedCircleIntegral a r.val (cauchyIntegrand f z) =
        torusIntegral (cauchyIntegrand f z) a r.val) ∧
    let M := sSup ((fun w => ‖f w‖) '' distinguishedBoundary a r)
      ∃ c : MultiIndex n → ℂ, HasPolydiscSeries f c a r ∧
        (∀ α, c α = mixedDeriv α f a / (multiFactorial α : ℂ) ∧ ‖c α‖ ≤ M / radiusPow r α) ∧
        ∀ s : Polyradius n, (∀ j, s.val j < r.val j) →
          TendstoUniformlyOn (fun t : Finset (MultiIndex n) => fun z =>
            ∑ α ∈ t, c α * multiPow (z - a) α) f Filter.atTop (closedPolydisc a s)

def holomorphicOfBoundedSeparate : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ},
    (∀ x ∈ U, ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M) → SeparatelyHolomorphicOn f U → HolomorphicOn f U

end FourVolumes.AN05.Expected
