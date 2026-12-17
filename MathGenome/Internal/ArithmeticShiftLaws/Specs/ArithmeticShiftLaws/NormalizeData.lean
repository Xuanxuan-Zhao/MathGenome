import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MaxDetScale
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SwitchDomination
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AdditiveMoment

open scoped BigOperators ENNReal InnerProductSpace

namespace ArithmeticShiftLaws.NormalizeDataSpec

open Classical CoreSpec MaxDetScaleSpec BalancedColour.Specs BandDetectionSpec
  BinExperimentSpec SwitchLawSpec SwitchDominationSpec

noncomputable section

/-- Coordinates identify the entire span of the retained labels. -/
structure Coordinates (P : Finset ℕ) {m : ℕ} (a : ℕ → Row m) (d : ℕ) where
  labels : ℕ → Row d
  inclusion : Row d →ₗ[ℝ] Row m
  injective : Function.Injective inclusion
  range_eq : LinearMap.range inclusion =
    Submodule.span ℝ (Set.range fun p : P => a p.val)
  label_eq : ∀ p ∈ P, inclusion (labels p) = a p

/-- The row choices in the determinant normalization. -/
structure RowChoices {d : ℕ} (P : Finset ℕ) (a : ℕ → Row d)
    (B : Matrix (Fin d) (Fin d) ℝ) (H : ℝ) where
  slope : Fin d → ℝ
  deletion : Fin d → Finset ℕ
  slope_bound : ∀ i, |slope i| ≤ 1
  deletion_subset : ∀ i, deletion i ⊆ P
  deletion_mass : ∀ i, bandMass (deletion i) ≤ H
  residual_bound : ∀ i, (∑ p ∈ P \ deletion i,
    |⟪rowOf B i, a p⟫_ℝ - slope i * Real.log p| ^ 2 / (p : ℝ)) ≤ 1

variable {d : ℕ} {P : Finset ℕ} {a : ℕ → Row d}
  {B : Matrix (Fin d) (Fin d) ℝ} {H : ℝ}

def RowChoices.residual (s : RowChoices P a B H) (i : Fin d) (p : ℕ) : ℝ :=
  if p ∈ P \ s.deletion i then ⟪rowOf B i, a p⟫_ℝ - s.slope i * Real.log p else 0

def RowChoices.mark (s : RowChoices P a B H) (N : ℕ) (p : ℕ) : Row d :=
  WithLp.toLp 2 fun i =>
    if p ∈ s.deletion i then ⟪rowOf B i, a p⟫_ℝ - s.slope i * Real.log p
    else if p ∈ N.primesLE \ P then -s.slope i * Real.log p else 0

def RowChoices.center (s : RowChoices P a B H) (N : ℕ) : Row d :=
  WithLp.toLp 2 fun i => s.slope i * Real.log N +
    ∑ p ∈ N.primesLE, s.residual i p / ((p : ℝ) - 1)

def RowChoices.remainder (s : RowChoices P a B H) (N n : ℕ) : Row d :=
  WithLp.toLp 2 fun i => s.slope i * Real.log ((n : ℝ) / N) +
    ∑ p ∈ N.primesLE, s.residual i p * ((primeExponent p n : ℝ) - 1 / ((p : ℝ) - 1))

/-- The constant for domination of the doubled law with the cofactor forgotten. -/
def PairDomination {k : ℕ} (N : ℕ) (β : ℝ) (P : Finset ℕ) (Q : Fin k → Finset ℕ)
    (w : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ E : Set (PairSample k),
    let T := ∑' x, switchMass N β P Q w x
    (∑' y : PairSample k, if y ∈ E then
      ∑' r : ℕ, switchDoubleMass N β P Q w (r, y.1, y.2.1) y.2.2 / T else 0) ≤
      ENNReal.ofReal C *
        ∑' y : PairSample k, if y ∈ E then
          ∏ i, binJoint (Q i) w (y.2.1 i) (y.1 i) (y.2.2 i) else 0

/-- The positive-dimensional scale and small-ball data used by both cube estimates. -/
structure PositiveScale (N D : ℕ) (ε β ηmin : ℝ) (w : ℝ → ℝ)
    {d : ℕ} (P : Finset ℕ) (a : ℕ → Row d)
    (B : Matrix (Fin d) (Fin d) ℝ) (H : ℝ) where
  k : ℕ
  k_eq : k = d * (D + 1)
  A : ℝ
  K : ℝ → ℝ
  A_pos : 0 < A
  K_pos : ∀ T, 0 < K T
  colour : P → Fin k
  balanced : IsBalanced (fun p i => a p.val i) colour A K
  split : IsPrimeSplit P (colourPrimes colour)
  C₀ : ℝ
  C₀_pos : 0 < C₀
  domination : PairDomination N β P (colourPrimes colour) w C₀
  δ : ℝ
  δ_pos : 0 < δ
  small : C₀ * ((d * k.choose d + k : ℕ) : ℝ) * δ <
    (Real.exp (-4 * (k : ℝ)) * ε / 2) ^ (2 ^ k)
  C : ℝ
  C_ge_one : 1 ≤ C
  C_lt_H : C < H
  η : ℝ
  η_eq : η = (2 * Real.sqrt (d : ℝ) * C)⁻¹
  η_ge : ηmin ≤ η
  spans : SpansAfterDeletion P a H
  maximal : IsMaxDet (rowSet P a H) B
  exclusion : ExcludesScaledRows (rowSet P a H) B
  spread : ∀ (i : Fin k) (v : Row d), ‖v‖ = 1 →
    let F := primeContribution P a
    (∑' q : ℕ × ℤ × ℕ,
      if |⟪v, matrixMul B (F q.2.2 - F q.1)⟫_ℝ| ≤ η then
        binJoint (colourPrimes colour i) w q.1 q.2.1 q.2.2 else 0) < ENNReal.ofReal δ

/-- One choice of exceptions, coordinates, scale, and additive decomposition. -/
structure Normalization (N D m : ℕ) (ε α β ηmin M V : ℝ) (w : ℝ → ℝ)
    (initial : Finset ℕ) (a : ℕ → Row m) where
  exceptions : Finset ℕ
  initial_subset : initial ⊆ exceptions
  exceptions_subset : exceptions ⊆ N.primesLE
  large_subset : ∀ p ∈ N.primesLE, (N : ℝ) ^ α < p → p ∈ exceptions
  mass_bound : bandMass exceptions ≤ M
  d : ℕ
  dim_le : d ≤ m
  coordinates : Coordinates (primePool N α exceptions) a d
  B : Matrix (Fin d) (Fin d) ℝ
  det_ne_zero : B.det ≠ 0
  H : ℝ
  rows : RowChoices (primePool N α exceptions) coordinates.labels B H
  positive : 0 < d → Nonempty
    (PositiveScale N D ε β ηmin w (primePool N α exceptions) coordinates.labels B H)
  markSupport : Finset ℕ
  markSupport_subset : markSupport ⊆ N.primesLE
  mark_mass : bandMass markSupport ≤ M
  mark_supported : ∀ p, rows.mark N p ≠ 0 → p ∈ markSupport
  decomposition : ∀ n ∈ Finset.Icc 1 N,
    matrixMul B (primeContribution (primePool N α exceptions) coordinates.labels n) =
      rows.center N + (∑ p ∈ N.primesLE, (primeExponent p n : ℝ) • rows.mark N p) +
        rows.remainder N n
  remainder_translated : ∀ u v : ℕ, 0 < u → 0 < v →
    rows.remainder N (u * v) + rows.remainder N 1 = rows.remainder N u + rows.remainder N v
  moment : prefixAverage N (fun n => ‖rows.remainder N n‖ ^ 2) ≤ V

def normalizeStatement : Prop :=
  ∀ (m D : ℕ), 1 ≤ m → 1 ≤ D → ∀ R ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ (α β ηmin M V : ℝ) (N₀ : ℕ) (w : ℝ → ℝ),
      0 < α ∧ α < β ∧ β < 1 / 4 ∧ 0 < ηmin ∧ 0 < M ∧ 0 < V ∧ 3 ≤ N₀ ∧
      IsBinWindow w ∧
      ∀ N ≥ N₀,
        (((Finset.Icc 1 N).filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ)
          ≤ ε * N / 2 ∧
        ∀ (initial : Finset ℕ), initial ⊆ N.primesLE → bandMass initial ≤ R →
          ∀ a : ℕ → Row m, Nonempty (Normalization N D m ε α β ηmin M V w initial a)

end
end ArithmeticShiftLaws.NormalizeDataSpec
