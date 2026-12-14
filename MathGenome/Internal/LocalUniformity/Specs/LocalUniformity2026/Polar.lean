import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PolarTaggedLayers
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeGridBounds

namespace LocalUniformity.PolarSpec

open InvMultidegreeDataSpec InvPolySpec InvPolarizeSpec InvPolarizeGridsSpec InvSizeSpec

universe u v

private theorem degreeSet_eq {r : ℕ} {D E : DegreeSet r}
    (indices : D.indices = E.indices) (bound : D.bound = E.bound) : D = E := by
  cases D
  cases E
  cases indices
  cases bound
  rfl

/-- The tuple convention for the mixed mean describes the same indices as polarization. -/
theorem inputDegree_eq_tupleDegreeSet (t : ℕ) : inputDegree t = tupleDegreeSet (inputTop t) := by
  apply degreeSet_eq
  · rfl
  · simp [inputDegree, tupleDegreeSet, totalDegree, inputTop, Fin.sum_univ_two, Nat.add_comm]

def castScalarTest {N : NilpotentLieGroup.{u,v}} {r k : ℕ} {D E : DegreeSet r}
    (h : D = E) {L : Filtration N D} {M : FilteredNilmanifold N k}
    (φ : ScalarTest L M) : ScalarTest (h ▸ L) M := by
  subst E
  exact φ

theorem castScalarTest_eval {N : NilpotentLieGroup.{u,v}} {r k : ℕ} {D E : DegreeSet r}
    (h : D = E) {L : Filtration N D} {M : FilteredNilmanifold N k}
    (φ : ScalarTest L M) (x : Fin r → ℝ) : (castScalarTest h φ).eval x = φ.eval x := by
  subst E
  rfl

/-- One choice of both unit vectors works for every bounded factor pattern. -/
def polarizationStatement.{a,b} : Prop :=
  ∀ t k nilStep c variableBound factorBound slopes : ℕ, ∃ C E : ℕ,
    ∀ {N : NilpotentLieGroup.{a,b}} {d e : ℕ}
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (L : Filtration N (inputDegree t)) (A : ℝ) (φ : ScalarTest L M)
      (btop : Module.Basis (Fin e) ℝ (L.layer (inputTop t)))
      (η : L.layer (inputTop t) →ₗ[ℝ] ℝ),
      1 ≤ t → 2 ≤ A → N.lowerCentral (nilStep + 1) = ⊥ →
      φ.IsControlled B A c → InvUnitSpec.ControlledCentralBasis B A c btop →
      HasVerticalFrequency M η φ.observable → (∀ j, |η (btop j)| ≤ Q A c) →
      ∃ P : PolarizedTests φ η A C,
        GridBasisBounds P.grid (Q A (C + 1)) ∧ PackedProjectionHeights P.grid (Q A C) ∧
        ∀ r ≤ variableBound, ∀ n ≤ factorBound,
          CancellationIn P (t + 1) r n slopes E ∧ Expansion P r n slopes E

variable {N : NilpotentLieGroup.{u,v}} {t k : ℕ}
  {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
  {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}

/-- Enough affine factors for the mixed difference and derivative integration.
The coefficients of their linear forms are in `{-1,0,1}`. -/
def InverseCancellation (P : PolarizedTests φ η A C) (E : ℕ) : Prop :=
  ∀ r ≤ t + 2, ∀ n ≤ 8 * 2 ^ (t - 1) + 2 * t.factorial + (3 + 2 * t + 2 ^ (t + 1)),
    CancellationIn P (t + 1) r n 0 E

/-- The rescaled unit vector evaluated on the original square-free trajectory. -/
noncomputable def rescaledValue (P : PolarizedTests φ η A C) (x : Fin (t + 1) → ℝ) :
    EuclideanSpace ℂ (Fin P.m₀) :=
  P.χ₀ (QuotientGroup.mk (P.trajectory.eval x))

/-- On the specified integer box, each swapped coordinate product has a
representation of total degree at most `t` and ordinary ambient degree `t`. -/
def SwapOnBox (P : PolarizedTests φ η A C) (N Cswap : ℕ) : Prop :=
  ∀ a b : Fin P.m₀, ∃ g : (Fin (t + 1) → ℝ) → ℂ,
    CommonDegreeIn t t A Cswap (fun _ : Unit => g) ∧
    ∀ x : Fin (t + 1) → ℤ, (∀ i, |x i| ≤ 3 * (N : ℤ)) →
      g (fun i => (x i : ℝ)) =
        rescaledValue P (fun i => (x i : ℝ)) a *
          conjugate (rescaledValue P (fun i => (x (Equiv.swap 0 1 i) : ℝ)) b)

end LocalUniformity.PolarSpec
