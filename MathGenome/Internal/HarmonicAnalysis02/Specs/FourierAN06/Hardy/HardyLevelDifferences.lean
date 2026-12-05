import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.HardyLevelDecomposition

/-! Splitting the differences of the good parts at successive Hardy levels. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Specs.FourierAN06.Hardy.HardyLevelDifferences

open RealHardyDefinitions
open _root_.FourierAN06.Hardy.Whitney
open _root_.FourierAN06.Hardy.HardyLevelDecomposition

/-- Coefficients and the essential bound are uniform in the distribution and
in the integer level. The functions are supported in a fixed concentric dilate
of the corresponding lower-level cube, and their sum is the actual difference
of the two successive good distributions. -/
def LevelDifferencePieces : Prop :=
  ∀ (d m N : ℕ), 0 < d →
    ∀ (C b K P : ℝ) (A : ℕ → ℝ) (J : ℕ),
      0 < C → 0 < b → 0 < K → 0 < P → (∀ n, 0 < A n) →
      ∃ (L M : ℝ), 0 < L ∧ 0 < M ∧
        ∀ {f : Tempered d} {c : ℝ} (W : LevelGeometry N f c C b A J)
          (B : LevelPieces m W) (G : GoodParts B),
          (∀ k (Q : (W.partition k).cubes), ∀ x ∈ star Q.val,
            ‖polynomial Q.val (B.coeff k Q) x‖ ≤ P * height k) →
          (∀ k, ‖G.good k‖ ≤ K * height k) →
          ∃ D : ∀ k, (W.partition k).cubes → Euclidean d → ℂ,
            (∀ k Q, Measurable (D k Q) ∧
              (∀ x ∉ closedDilate Q.val L, D k Q x = 0) ∧
              (∀ᵐ x ∂volume, ‖D k Q x‖ ≤ M * height k) ∧
              HasVanishingMoments m (D k Q)) ∧
            (∀ k (v : Schwartz d),
              HasSum (fun Q => ∫ x, v x * D k Q x ∂volume)
                ((ofBounded (G.good (k + 1)) - ofBounded (G.good k)) v))

/-- Discrete layer bound for the strict dyadic superlevel sets. -/
def DyadicLevelMassBound : Prop :=
  ∀ p : ℝ, 0 < p → ∃ H : ℝ≥0∞, 0 < H ∧ H < ⊤ ∧
    ∀ {d N : ℕ} (f : Tempered d),
      (∑' k : ℤ, (ENNReal.ofReal (height k)) ^ p * volume (level N f k)) ≤
        H * ∫⁻ x, grandMaximal N f x ^ p ∂volume

/-- Normalize the pieces into atoms on the same fixed concentric dilates.
Zero pieces may be discarded by giving them coefficient zero. The dyadic
index and Whitney index are retained for telescoping in the atomic expansion. -/
def LevelDifferenceAtoms : Prop :=
  ∀ (d : ℕ) (p : ℝ) (N : ℕ), Admissible d p N →
    ∃ (L : ℝ) (M H : ℝ≥0∞), 0 < L ∧ 0 < M ∧ M < ⊤ ∧ 0 < H ∧ H < ⊤ ∧
      ∀ (f : Tempered d), IsHardy p N f →
        ∃ (c C b : ℝ) (A : ℕ → ℝ) (J : ℕ)
          (W : LevelGeometry N f c C b A J)
          (B : LevelPieces (cancellationOrder d p) W) (G : GoodParts B)
          (coeff : ∀ k, (W.partition k).cubes → ℂ)
          (a : ∀ k, (W.partition k).cubes → Euclidean d → ℂ),
          (∀ k (Q : (W.partition k).cubes),
            ∃ I : AN06.Geometry.Cube d,
              AN06.Geometry.cubeSet I = closedDilate Q.val L ∧
              IsAtom p ⊤ (cancellationOrder d p) I (a k Q) ∧
              IsAtom p 2 (cancellationOrder d p) I (a k Q) ∧
              ‖coeff k Q‖ₑ ≤ M * ENNReal.ofReal (height k) *
                volume (halfOpenCube Q.val) ^ p⁻¹) ∧
          (∀ k (v : Schwartz d), HasSum
            (fun Q => coeff k Q * (∫ x, v x * a k Q x ∂volume))
            ((ofBounded (G.good (k + 1)) - ofBounded (G.good k)) v)) ∧
          (∑' k : ℤ, ∑' Q : (W.partition k).cubes, ‖coeff k Q‖ₑ ^ p) ≤
            M ^ p * (∑' k : ℤ, (ENNReal.ofReal (height k)) ^ p * volume (level N f k)) ∧
          (∑' k : ℤ, ∑' Q : (W.partition k).cubes, ‖coeff k Q‖ₑ ^ p) ≤
            M ^ p * H * hardyENorm p N f ^ p ∧
          Filter.Tendsto (fun k => ofBounded (G.good k)) Filter.atBot (nhds 0) ∧
          Filter.Tendsto (fun k => ofBounded (G.good k)) Filter.atTop (nhds f)

end Specs.FourierAN06.Hardy.HardyLevelDifferences
