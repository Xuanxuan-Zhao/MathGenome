import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Polar
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Splitting

namespace LocalUniformity.IntUSpec

open InvMultidegreeDataSpec InvPolarizeSpec InvSizeSpec PolarSpec SplittingSpec

universe u v

variable {G : NilpotentLieGroup.{u,v}} {t k : ℕ}
  {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
  {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}

/-- Each pair of diagonal coordinates has a separated approximation on `[N]²`. -/
def IntegratedOnSegment (P : PolarizedTests φ η A C) (N p D : ℕ) : Prop :=
  ∀ a b : Fin P.m₀, ∃ (m : ℕ) (base : Fin m → ℝ → ℂ) (shifted : Fin m → ℕ → ℝ → ℂ),
    (m : ℝ) ≤ Q A D ∧
    (∀ i, IsOrdinaryFactor t A D (base i)) ∧
    (∀ i h, h ∈ initialSegment N → IsOrdinaryFactor (t - 1) A D (shifted i h)) ∧
    ∀ h ∈ initialSegment N, ∀ n ∈ initialSegment N,
      ‖φ.eval ![(h : ℝ), (n : ℝ)] *
          conjugate (rescaledValue P (fun _ => (h : ℝ) + n) a) *
          rescaledValue P (fun _ => (n : ℝ)) b -
          ∑ i, base i n * shifted i h n‖ ≤ precision A p

/-- Integration of the same rescaled vector for which the swap bound is given. -/
def integratedStatement.{a,b} : Prop :=
  ∀ t k C Ccancel Cswap p : ℕ, 1 ≤ t → ∃ D : ℕ,
    ∀ (A : ℝ) (N : ℕ), 2 ≤ A → 0 < N →
    ∀ {G : NilpotentLieGroup.{a,b}} {M : FilteredNilmanifold G k}
      {L : Filtration G (inputDegree t)} {φ : ScalarTest L M}
      {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} (P : PolarizedTests φ η A C),
      InverseCancellation P Ccancel → SwapOnBox P N Cswap →
      ∃ q : P.grid.space.AdaptedPolynomial,
        (∀ x : ℝ, q.eval P.grid.space x = P.trajectory.eval (fun _ => x)) ∧
        IntegratedOnSegment P N p D

end LocalUniformity.IntUSpec
