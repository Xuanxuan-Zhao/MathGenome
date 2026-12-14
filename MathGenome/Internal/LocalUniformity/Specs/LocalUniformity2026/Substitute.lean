import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Geom

open scoped BigOperators

namespace LocalUniformity.SubstituteSpec

universe u v

noncomputable section

def smoothBound (k : ℕ) (Q R : ℝ) : ℝ := (k + 1 : ℕ) * 2 ^ k * Q * R ^ k

def smoothAffineStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (g : ℝ → N.G)
    (J I : ShortInterval) (Q R a b : ℝ),
    B.smoothOn g J Q → 0 ≤ Q → 1 ≤ R → 0 < I.length →
    |a * I.length / J.length| ≤ R → |(a * I.v + b - J.v) / J.length| ≤ R →
    B.smoothOn (fun t => g (a * t + b)) I (smoothBound k Q R)

def restrictionStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (g : ℝ → N.G)
    (J I : ShortInterval) (Q : ℝ),
    B.smoothOn g J Q → 0 < I.length → J.v ≤ I.v →
    I.v + I.length ≤ J.v + J.length → B.smoothOn g I (smoothBound k Q 1)

def smoothReverseStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (g : ℝ → N.G)
    (J I : ShortInterval) (Q : ℝ) (q : ℕ) (r : ℤ),
    B.smoothOn g J Q → 1 ≤ Q → 0 < I.length → 0 < q → (q : ℝ) ≤ Q →
    I.length ≤ Q * ((q : ℝ) * J.length) →
    |I.v - (r : ℝ) - (q : ℝ) * J.v| ≤ Q * I.length + (q : ℝ) * J.length →
    B.smoothOn (fun t => g ((t - (r : ℝ)) / q)) I (smoothBound k Q (Q ^ 2 + 1))

def rationalAffineStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (g : ℝ → N.G)
    (Q : ℝ) (a b : ℤ) (p q : ℕ),
    B.denominatorAtMost g Q → 0 < p → 0 < q →
    B.denominatorAtMost (fun t => g ((a : ℝ) / p * t + (b : ℝ) / q))
      (Q * ((p : ℝ) * q) ^ k)

def rationalReverseStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (g : ℝ → N.G)
    (Q : ℝ) (q : ℕ) (r : ℤ),
    B.denominatorAtMost g Q → 0 < q →
    B.denominatorAtMost (fun t => g ((t - (r : ℝ)) / q)) (Q * (q : ℝ) ^ k)

def rationalTranslateStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (g : ℝ → N.G) (Q : ℝ) (r : ℤ),
    B.denominatorAtMost g Q →
    B.denominatorAtMost (fun t => g (t - (r : ℝ))) Q

def translateStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (g : ℝ → N.G)
    (Q L H : ℝ) (v₀ : ℤ),
    B.smoothOn g ⟨0, H⟩ Q → 1 ≤ Q → 0 < L → |(v₀ : ℝ)| ≤ Q * L →
    L / Q ≤ H →
    M.IsAdapted (fun t => g (t - (v₀ : ℝ))) ∧
      ∃ X : Fin (k + 1) → N.Algebra,
        (∀ i, ‖fun l : Fin d => B.basis.repr (X i) l‖ ≤
          smoothBound k Q (Q ^ 2) / L ^ (i : ℕ)) ∧
        ∀ t : ℝ, N.log (g (t - (v₀ : ℝ))) = ∑ i : Fin (k + 1), t ^ (i : ℕ) • X i

/-- The coefficient of degree `i` in `(a*t+b)^j`. -/
def binomialCoefficient (a b : ℝ) (j i : ℕ) : ℝ :=
  (j.choose i : ℝ) * a ^ i * b ^ (j - i)

def productBinomialStatement : Prop :=
  ∀ (m : ℕ) (j : Fin m → ℕ) (a b x R : Fin m → ℝ),
    (∀ l, 1 ≤ R l) → (∀ l, |a l| ≤ R l) → (∀ l, |b l| ≤ R l) →
    (∏ l, (a l * x l + b l) ^ j l) =
      ∑ i ∈ Fintype.piFinset (fun l => Finset.range (j l + 1)),
        ∏ l, binomialCoefficient (a l) (b l) (j l) (i l) * x l ^ i l ∧
    ∀ i : Fin m → ℕ,
      |∏ l, binomialCoefficient (a l) (b l) (j l) (i l)| ≤
        ∏ l, 2 ^ j l * R l ^ j l

end

end LocalUniformity.SubstituteSpec
