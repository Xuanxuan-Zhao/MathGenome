import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CentralFactorization
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Controlled

namespace LocalUniformity.ResultVSpec

open InvPairSpec InvSizeSpec

noncomputable section

universe u v

/-- The period vector and the bounded-height Lie basis describe the same line.
The height bound is imposed on the basis vector, and the integer frequency is
measured in the primitive period. -/
def LineData {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis X d) (T : Submodule ℝ N.Algebra)
    (a : Module.Basis (Fin 1) ℝ T) (Z : T) (m : ℤ) (F : X.Quotient → ℂ) (M : ℝ) : Prop :=
  HasCentralFrequency X (Z : N.Algebra) m F ∧ m ≠ 0 ∧ |(m : ℝ)| ≤ M ∧
    ∀ i, RationalEntryHeightAtMost (B.basis.repr (a 0 : N.Algebra) i) M

/-- Bias on the progression with samples `r+q, …, r+q*n`. At step one this
is the interval with integer left endpoint `r`. -/
def progressionMean {N : NilpotentLieGroup.{u,v}} {j : ℕ} {X : FilteredNilmanifold N j}
    (F : X.Quotient → ℂ) (g : ℝ → N.G) (r : ℤ) (q n : ℕ) : ℂ :=
  mean (cube (0 : Point 1) n)
    (fun x => F (QuotientGroup.mk (g ((q : ℝ) * (x 0 : ℝ) + (r : ℝ)))))

def Factorization {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis X d) (T : Submodule ℝ N.Algebra) (g : ℝ → N.G)
    (J : ShortInterval) (Qsmooth Qrat : ℝ) : Prop :=
  ∃ (H : Subgroup N.G) (ε w γ : ℝ → N.G),
    B.subgroupHeightAtMost H Qsmooth ∧ B.smoothOn ε J Qsmooth ∧
    X.IsAdapted w ∧ B.denominatorAtMost γ Qrat ∧
    (∀ t, g t = ε t * w t * γ t) ∧ (∀ t, w t ∈ H) ∧
    (∀ Z : T, N.exp (Z : N.Algebra) ∈ H → N.exp (Z : N.Algebra) = 1) ∧
    (g J.v = 1 → ε J.v = 1 ∧ w J.v = 1 ∧ γ J.v = 1)

def statement : Prop :=
  ∀ k : ℕ, ∃ C : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d n : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d) (T : Submodule ℝ N.Algebra)
      (a : Module.Basis (Fin 1) ℝ T) (Z : T) (m : ℤ) (F : X.Quotient → ℂ)
      (p : X.AdaptedPolynomial) (M δ : ℝ),
      let A := 2 + (d : ℝ) + Real.log (M / δ)
      2 ≤ M → 0 < δ → δ < 1 / 10 →
      B.structureConstantsHeightAtMost M → B.LipschitzObservable F → B.lipschitzNorm F ≤ M →
      LineData B T a Z m F M →
      A ^ C ≤ Real.log (n : ℝ) → FilteredNilmanifold.AdaptedPolynomial.eval X p 0 = 1 →
      δ ≤ ‖progressionMean F (FilteredNilmanifold.AdaptedPolynomial.eval X p) 0 1 n‖ →
      Factorization B T (FilteredNilmanifold.AdaptedPolynomial.eval X p) ⟨0, n⟩ (Q A C) (Q A C)

def progressionStatement : Prop :=
  ∀ k : ℕ, ∃ C : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d n : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d) (T : Submodule ℝ N.Algebra)
      (a : Module.Basis (Fin 1) ℝ T) (Z : T) (m : ℤ) (F : X.Quotient → ℂ)
      (p : X.AdaptedPolynomial) (M δ : ℝ) (r : ℤ) (q : ℕ),
      let A := 2 + (d : ℝ) + Real.log (M / δ)
      2 ≤ M → 0 < δ → δ < 1 / 10 → 0 < q →
      B.structureConstantsHeightAtMost M → B.LipschitzObservable F → B.lipschitzNorm F ≤ M →
      LineData B T a Z m F M → A ^ C ≤ Real.log (n : ℝ) →
      δ ≤ ‖progressionMean F (FilteredNilmanifold.AdaptedPolynomial.eval X p) r q n‖ →
      Factorization B T (FilteredNilmanifold.AdaptedPolynomial.eval X p) ⟨r, (q : ℝ) * n⟩
        (Q A C) (Q A C * (q : ℝ) ^ k)

end

end LocalUniformity.ResultVSpec
