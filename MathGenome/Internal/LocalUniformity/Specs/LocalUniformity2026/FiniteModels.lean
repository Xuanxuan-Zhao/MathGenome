import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms

namespace LocalUniformity.FiniteModelsSpec

universe u v
noncomputable section

/-- A model equipped with the ordered coordinates used to measure its complexity. -/
structure Model (k e : ℕ) where
  group : NilpotentLieGroup.{u, v}
  space : FilteredNilmanifold group k
  basis : AdaptedIntegralBasis space e

def Model.HasComplexity {k e : ℕ} (A : Model.{u,v} k e) (M : ℕ) : Prop :=
  ChartSpec.RationalBasis A.basis.basis M

/-- The start of the tail spanning the specified filtration layer.
In dimension `e` the dimension of the layer is `e - layerStart A i`. -/
def Model.layerStart {k e : ℕ} (A : Model.{u,v} k e) (i : ℕ) : ℕ :=
  Nat.find (A.basis.adapted_tail i)

def SameData {k e : ℕ} (A B : Model.{u,v} k e) : Prop :=
  (∀ i j l : Fin e,
    A.basis.basis.repr ⁅A.basis.basis i, A.basis.basis j⁆ l =
      B.basis.basis.repr ⁅B.basis.basis i, B.basis.basis j⁆ l) ∧
  ∀ i : Fin (k + 1), A.layerStart i = B.layerStart i

/-- Coordinate identification, with the resulting maps on the quotient and
on the full class of adapted polynomial trajectories. -/
structure Identification {k e : ℕ} (A B : Model.{u,v} k e) where
  lie : A.group.Algebra ≃ₗ⁅ℝ⁆ B.group.Algebra
  group : A.group.G ≃* B.group.G
  basis : ∀ i, lie (A.basis.basis i) = B.basis.basis i
  exp : ∀ x, group (A.group.exp x) = B.group.exp (lie x)
  ordered : ∀ x, group (orderedExponential (fun i => A.basis.basis i) x) =
    orderedExponential (fun i => B.basis.basis i) x
  lattice : A.space.lattice.map group.toMonoidHom = B.space.lattice
  layers : ∀ i, (A.space.layer i).map group.toMonoidHom = B.space.layer i
  chain : ∀ x y, B.basis.chainDistance (group x) (group y) = A.basis.chainDistance x y
  quotient : A.space.Quotient ≃ B.space.Quotient
  quotient_mk : ∀ x, quotient (QuotientGroup.mk x) = QuotientGroup.mk (group x)
  quotient_dist : ∀ x y, B.basis.quotientDistance (quotient x) (quotient y) =
    A.basis.quotientDistance x y
  polynomial : A.space.AdaptedPolynomial ≃ B.space.AdaptedPolynomial
  polynomial_eval : ∀ p t,
    FilteredLieGroup.AdaptedPolynomial.eval (polynomial p) t =
      group (FilteredLieGroup.AdaptedPolynomial.eval p t)
  nilsequence : ∀ (F : B.space.Quotient → ℂ) p,
    AtomSpec.nilsequence F (polynomial p) = AtomSpec.nilsequence (F ∘ quotient) p

def identificationStatement.{a,b} : Prop :=
  ∀ {k e : ℕ} (A B : Model.{a,b} k e), SameData A B → Nonempty (Identification A B)

/-- The representatives are actual models of the prescribed complexity. -/
def Represents {k d M n : ℕ} (L : Fin n → Σ e, Model.{u,v} k e) : Prop :=
  (∀ j, (L j).1 ≤ d ∧ (L j).2.HasComplexity M) ∧
  ∀ e ≤ d, ∀ A : Model.{u,v} k e, A.HasComplexity M →
    ∃ j : Fin n, ∃ h : (L j).1 = e, SameData (h ▸ (L j).2) A

/-- The natural-height encoding gives the same class for a real complexity bound. -/
def complexityFloorStatement.{a,b} : Prop :=
  ∀ {k e : ℕ} (A : Model.{a,b} k e) {M : ℝ}, 0 ≤ M →
    (A.HasComplexity ⌊M⌋₊ ↔ A.basis.structureConstantsHeightAtMost M)

def modelCountStatement.{a,b} : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ (d : ℕ) (M : ℝ), 2 ≤ M →
    ∃ (n : ℕ) (L : Fin n → Σ e, Model.{a,b} k e),
      Represents (d := d) (M := ⌊M⌋₊) L ∧
      (n : ℝ) ≤ Real.exp ((1 + (d : ℝ) + Real.log (2 * M)) ^ C)

def modelCountFixedDimensionStatement.{a,b} : Prop :=
  ∀ k d : ℕ, ∃ C : ℕ, ∀ M : ℝ, 2 ≤ M →
    ∃ (n : ℕ) (L : Fin n → Σ e, Model.{a,b} k e),
      Represents (d := d) (M := ⌊M⌋₊) L ∧ (n : ℝ) ≤ (2 * M) ^ C

def Observable {k e : ℕ} (A : Model.{u,v} k e) (M : ℝ) (F : A.space.Quotient → ℂ) : Prop :=
  (∀ x, ‖F x‖ ≤ 1) ∧ A.basis.LipschitzObservable F ∧ A.basis.lipschitzNorm F ≤ M

def observableNetStatement.{a,b} : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ (d : ℕ) (M : ℝ), 2 ≤ M → ∀ (e : ℕ), e ≤ d →
    ∀ (A : Model.{a,b} k e), A.HasComplexity ⌊M⌋₊ → ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
      ∃ (n : ℕ) (L : Fin n → A.space.Quotient → ℂ),
        (∀ j, Observable A M (L j)) ∧
        (∀ F, Observable A M F → ∃ j : Fin n, ∀ x, ‖F x - L j x‖ ≤ ζ) ∧
        Real.log (n : ℝ) ≤ Real.exp ((1 + (d : ℝ) + Real.log (2 * M / ζ)) ^ C)

end

end LocalUniformity.FiniteModelsSpec
