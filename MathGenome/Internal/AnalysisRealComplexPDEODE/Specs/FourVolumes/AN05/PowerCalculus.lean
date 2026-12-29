import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo

noncomputable section
namespace FourVolumes.AN05.Expected

def powerOfSum : Prop :=
  ∀ {n : ℕ} {f : Cn n → ℂ} {c : MultiIndex n → ℂ} {a : Cn n} {r : Polyradius n},
    (∀ z ∈ polydisc a r, HasSum (fun α => c α * multiPow (z - a) α) (f z)) →
    HasPolydiscSeries f c a r

def powerMixed : Prop :=
  ∀ {n : ℕ} {f : Cn n → ℂ} {c : MultiIndex n → ℂ} {a : Cn n} {r : Polyradius n},
    HasPolydiscSeries f c a r → ∀ β : MultiIndex n,
    (∀ s : Polyradius n, (∀ j, s.val j < r.val j) →
      ∃ u : MultiIndex n → ℝ, Summable u ∧ ∀ α, ∀ z ∈ closedPolydisc a s,
        ‖mixedDeriv β (fun w => c α * multiPow (w - a) α) z‖ ≤ u α) ∧
    (∀ z ∈ polydisc a r, HasSum
      (fun α => mixedDeriv β (fun w => c α * multiPow (w - a) α) z) (mixedDeriv β f z)) ∧
    DifferentiableOn ℂ (mixedDeriv β f) (polydisc a r) ∧
    HolomorphicOn (mixedDeriv β f) (polydisc a r) ∧
    mixedDeriv β f a = (multiFactorial β : ℂ) * c β

def powerUnique : Prop :=
  ∀ {n : ℕ} {f : Cn n → ℂ} {c d : MultiIndex n → ℂ} {a : Cn n} {r s : Polyradius n},
    HasPolydiscSeries f c a r → HasPolydiscSeries f d a s → c = d

def powerReexpand : Prop :=
  ∀ {n : ℕ} {f : Cn n → ℂ} {c : MultiIndex n → ℂ} {a : Cn n} {r : Polyradius n},
    HasPolydiscSeries f c a r → HolomorphicOn f (polydisc a r)

def powerDifferentiable : Prop :=
  ∀ {n : ℕ} {f : Cn n → ℂ} {U : Set (Cn n)}, HolomorphicOn f U → DifferentiableOn ℂ f U
end FourVolumes.AN05.Expected
