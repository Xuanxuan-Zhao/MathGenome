import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.InverseControls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped NNReal

namespace Geo05

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem coarseEquivalence_iff_exists_coarseInverse [Nonempty X] [Nonempty Y]
    {f : X → Y} (hf : IsCoarseEmbedding f) :
    IsCoarseEquivalence f ↔
      ∃ g : Y → X, IsCoarseEmbedding g ∧ IsInverseUpToBoundedDistance f g := by
  constructor
  · intro h
    obtain ⟨D, hD⟩ := isCoarselySurjective_iff.mp h.2
    choose g hg using hD
    obtain ⟨hgEmbedding, hLeft⟩ := coarseEmbedding_inverseControls hf hg
    exact ⟨g, hgEmbedding, hLeft, D, hg⟩
  · rintro ⟨g, -, -, D, hRight⟩
    exact ⟨hf, isCoarselySurjective_iff.mpr ⟨D, fun y => ⟨g y, hRight y⟩⟩⟩

private theorem dist_le_of_endpoint_bounds {Z : Type*} [MetricSpace Z]
    {a b c d : Z} {A : ℝ} (ha : dist a c ≤ A) (hb : dist b d ≤ A) :
    dist a b ≤ dist c d + 2 * A := by
  have hcb := dist_triangle c d b
  rw [dist_comm d b] at hcb
  linarith [dist_triangle a c b]

/-- Affine control of the inverse and the left composite for any bounded selection. -/
theorem quasiInverse_estimates [Nonempty X] [Nonempty Y]
    {f : X → Y} {g : Y → X} {lam ε : ℝ} {D : ℝ≥0}
    (hf : IsQuasiIsometricEmbeddingWith lam ε f)
    (hg : ∀ y, dist (f (g y)) y ≤ (D : ℝ) + 1) :
    (∀ x, dist (g (f x)) x ≤ lam * ((D : ℝ) + 1 + ε)) ∧
    (∀ y y', (dist y y' - 2 * ((D : ℝ) + 1) - ε) / lam ≤ dist (g y) (g y') ∧
      dist (g y) (g y') ≤ lam * (dist y y' + 2 * ((D : ℝ) + 1) + ε)) := by
  obtain ⟨hLam, -, hPair⟩ := hf
  have hPos : 0 < lam := lt_of_lt_of_le zero_lt_one hLam
  constructor
  · intro x
    have hLower := (hPair (g (f x)) x).1
    rw [← div_eq_inv_mul] at hLower
    rw [mul_comm lam, ← div_le_iff₀ hPos]
    linarith [hg (f x)]
  · intro y y'
    have hForward := dist_le_of_endpoint_bounds (hg y) (hg y')
    have hBackward := dist_le_of_endpoint_bounds
      (by simpa only [dist_comm] using hg y : dist y (f (g y)) ≤ (D : ℝ) + 1)
      (by simpa only [dist_comm] using hg y' : dist y' (f (g y')) ≤ (D : ℝ) + 1)
    obtain ⟨hLower, hUpper⟩ := hPair (g y) (g y')
    rw [← div_eq_inv_mul] at hLower
    constructor
    · rw [div_le_iff₀ hPos, mul_comm (dist (g y) (g y'))]
      linarith
    · rw [mul_comm lam, ← div_le_iff₀ hPos]
      linarith

/-- A (D)-dense quasi-isometric embedding admits a quasi-isometric inverse
with quantitative bounds on both composites and on distances. -/
theorem exists_quasiInverse [Nonempty X] [Nonempty Y]
    {f : X → Y} {lam ε : ℝ} {D : ℝ≥0}
    (hf : IsQuasiIsometricEmbeddingWith lam ε f)
    (hD : ∀ y, ∃ x, dist (f x) y ≤ (D : ℝ)) :
    ∃ g : Y → X, IsQuasiIsometry g ∧
      (∀ y, dist (f (g y)) y ≤ (D : ℝ) + 1) ∧
      (∀ x, dist (g (f x)) x ≤ lam * ((D : ℝ) + 1 + ε)) ∧
      (∀ y y', (dist y y' - 2 * ((D : ℝ) + 1) - ε) / lam ≤ dist (g y) (g y') ∧
        dist (g y) (g y') ≤ lam * (dist y y' + 2 * ((D : ℝ) + 1) + ε)) := by
  choose g hg using hD
  have hRight (y : Y) : dist (f (g y)) y ≤ (D : ℝ) + 1 :=
    (hg y).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨hLeft, hDist⟩ := quasiInverse_estimates hf hRight
  obtain ⟨hLam, hε, -⟩ := hf
  have hPos : 0 < lam := lt_of_lt_of_le zero_lt_one hLam
  have hD₀ := D.coe_nonneg
  let C : ℝ := 2 * ((D : ℝ) + 1) + ε
  have hC : 0 ≤ C := by
    dsimp [C]
    linarith
  have hCmul : C ≤ lam * C := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hLam hC
  have hCdiv : C / lam ≤ C := (div_le_iff₀ hPos).2 (by rwa [mul_comm])
  refine ⟨g, ⟨⟨lam, lam * C, hLam, mul_nonneg hPos.le hC, ?_⟩, ?_⟩,
    hRight, hLeft, hDist⟩
  · intro y y'
    obtain ⟨hLower, hUpper⟩ := hDist y y'
    have hNumerator : dist y y' - 2 * ((D : ℝ) + 1) - ε = dist y y' - C := by
      dsimp [C]
      ring
    rw [hNumerator, sub_div, div_eq_inv_mul (dist y y') lam] at hLower
    have hUpper' : dist (g y) (g y') ≤ lam * (dist y y' + C) := by
      simpa only [C, ← add_assoc] using hUpper
    rw [mul_add] at hUpper'
    exact ⟨by linarith, hUpper'⟩
  · let R : ℝ≥0 := ⟨lam * ((D : ℝ) + 1 + ε),
      mul_nonneg hPos.le (by linarith)⟩
    exact isCoarselySurjective_iff.mpr ⟨R, fun x => ⟨f x, hLeft x⟩⟩

end Geo05
