import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.LocalizedTests
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.WhitneyPartition
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Whitney data and the good distributions for the real Hardy atomic decomposition. -/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff Topology BigOperators

namespace FourierAN06.Hardy.HardyLevelDecomposition

open Specs.FourierAN06.Hardy.RealHardyDefinitions
open FourierAN06.Hardy.Whitney
open _root_.ExpandedFA.PartIV.HardyWhitney (DyadicCube)

abbrev MultiIndex (d m : ℕ) :=
  {α : Fin d → Fin (m + 1) // (∑ i, (α i : ℕ)) ≤ m}

abbrev Coefficients (d m : ℕ) := MultiIndex d m → ℂ

def cubeCenter {d : ℕ} (Q : DyadicCube d) : Euclidean d := WithLp.toLp 2 Q.center

/-- Monomials in the coordinates centered and scaled to the cube of side one. -/
def scaledMonomial {d m : ℕ} (Q : DyadicCube d) (α : MultiIndex d m)
    (x : Euclidean d) : ℂ :=
  ∏ i, ((((x i - Q.center i) * Q.side⁻¹ : ℝ) : ℂ)) ^ (α.val i : ℕ)

def polynomial {d m : ℕ} (Q : DyadicCube d) (a : Coefficients d m)
    (x : Euclidean d) : ℂ :=
  ∑ α, a α * scaledMonomial Q α x

theorem polynomial_smooth {d m : ℕ} (Q : DyadicCube d) (a : Coefficients d m) :
    ContDiff ℝ ∞ (polynomial Q a) := by
  unfold polynomial scaledMonomial
  apply ContDiff.sum
  intro α _
  refine contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact (Complex.ofRealCLM.contDiff.comp
    (((contDiff_piLp_apply (E := fun _ : Fin d => ℝ) (i := i) 2).sub contDiff_const).mul
      contDiff_const)).pow _

/-- The Schwartz realization of a polynomial times a Whitney weight. -/
def weightedPolynomial {d m : ℕ} (Q : DyadicCube d) (a : Coefficients d m)
    (ζ : Euclidean d → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) : Schwartz d :=
  by
    have h : ContDiff ℝ ∞ (fun x => (ζ x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hζ
    have hc' : HasCompactSupport (fun x => (ζ x : ℂ)) :=
      hc.comp_left (g := Complex.ofReal) (by simp)
    exact (hc'.mul_right (f' := polynomial Q a)).toSchwartzMap
      (h.mul (polynomial_smooth Q a))

def normalizedGram {d m : ℕ} (Q : DyadicCube d) (ζ : Euclidean d → ℝ)
    (a : Coefficients d m) (α : MultiIndex d m) : ℂ :=
  ((Q.side ^ d : ℝ)⁻¹ : ℂ) *
    ∫ x, (ζ x : ℂ) * polynomial Q a x * starRingEnd ℂ (scaledMonomial Q α x) ∂volume

/-- Positive, real dyadic thresholds, on both sides of the integer index. -/
def height (k : ℤ) : ℝ := (2 : ℝ) ^ k

def level {d : ℕ} (N : ℕ) (f : Tempered d) (k : ℤ) : Set (Euclidean d) :=
  {x | ENNReal.ofReal (height k) < grandMaximal N f x}

abbrev BoundedFunction (d : ℕ) :=
  Lp ℂ ⊤ (volume : Measure (Euclidean d))

def ofBounded {d : ℕ} (g : BoundedFunction d) : Tempered d :=
  letI : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
  Lp.toTemperedDistribution g

/-- Geometry is chosen simultaneously, including empty partitions at empty levels. -/
structure LevelGeometry {d : ℕ} (N : ℕ) (f : Tempered d)
    (c C b : ℝ) (A : ℕ → ℝ) (J : ℕ) where
  region : ℤ → Opens (Euclidean d)
  region_eq : ∀ k, (region k : Set (Euclidean d)) = level N f k
  finite_measure : ∀ k, volume (region k : Set (Euclidean d)) < ⊤
  partition : ℤ → Partition d
  empty_cubes : ∀ k, level N f k = ∅ → (partition k).cubes = ∅
  estimates : ∀ k, PartitionEstimates (region k) (partition k) c C b A J
  nested : ∀ k l : ℤ, k ≤ l → NestedEstimates (partition k) (partition l) C J

/-- The distributional pieces, expressed using the ordinary complex-linear
action on Schwartz functions. The interpolation equation uses the source's
sesquilinear pairing. -/
structure LevelPieces {d N : ℕ} {f : Tempered d} (m : ℕ)
    {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ} (W : LevelGeometry N f c C b A J) where
  coeff : ∀ k, (W.partition k).cubes → Coefficients d m
  bad : ∀ k, (W.partition k).cubes → Tempered d
  moments : ∀ k (Q : (W.partition k).cubes) (q : Coefficients d m),
    (∫ x, ((W.partition k).weight Q x : ℂ) *
      polynomial Q.val (coeff k Q) x * starRingEnd ℂ (polynomial Q.val q x) ∂volume) =
    pairing f (weightedPolynomial Q.val q ((W.partition k).weight Q)
      ((W.estimates k).smooth Q) ((W.estimates k).support Q).1)
  bad_eq : ∀ k (Q : (W.partition k).cubes) (v : Schwartz d),
    bad k Q v = f (SchwartzMap.smulLeftCLM ℂ (fun x => ((W.partition k).weight Q x : ℂ)) v) -
      ∫ x, v x * (((W.partition k).weight Q x : ℂ) * polynomial Q.val (coeff k Q) x) ∂volume
  supported : ∀ k (Q : (W.partition k).cubes) (v : Schwartz d),
    EqOn v 0 (tsupport ((W.partition k).weight Q)) → bad k Q v = 0
  cancellation : ∀ k (Q : (W.partition k).cubes) (q : Coefficients d m) (v : Schwartz d),
    EqOn v (polynomial Q.val q) (tsupport ((W.partition k).weight Q)) → bad k Q v = 0

/-- The convergent sum subtracted from the original distribution at each level. -/
structure GoodParts {d N : ℕ} {f : Tempered d} {m : ℕ}
    {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ} {W : LevelGeometry N f c C b A J}
    (B : LevelPieces m W) where
  good : ℤ → BoundedFunction d
  decomposition : ∀ k, HasSum (B.bad k) (f - ofBounded (good k))

end FourierAN06.Hardy.HardyLevelDecomposition

namespace Specs.FourierAN06.Hardy.HardyLevelDecomposition

open RealHardyDefinitions
open _root_.FourierAN06.Hardy.Whitney
open _root_.FourierAN06.Hardy.HardyLevelDecomposition
open _root_.ExpandedFA.PartIV.HardyWhitney (DyadicCube)

/-- Uniform inverse estimate in the scaled monomial coordinates, with the
weighted Gram matrix normalized by the volume of the original cube. -/
def UniformGramInverse : Prop :=
  ∀ (d m : ℕ) (b : ℝ), 0 < b → ∃ K : ℝ, 0 < K ∧
    ∀ (Q : DyadicCube d) (ζ : Euclidean d → ℝ),
      Continuous ζ → tsupport ζ ⊆ star Q → (∀ x, 0 ≤ ζ x) →
      (∀ x ∈ halfOpenCube Q, b ≤ ζ x) →
      Function.Bijective (normalizedGram (m := m) Q ζ) ∧
      ∀ a : Coefficients d m, ‖a‖ ≤ K * ‖normalizedGram Q ζ a‖

/-- The Hardy level construction and its two distributional limits. -/
def Decomposition : Prop :=
  ∀ (d : ℕ) (p : ℝ) (N : ℕ), Admissible d p N →
    ∃ (c C b K : ℝ) (A : ℕ → ℝ) (J : ℕ) (P : ℝ → ℝ),
      0 < c ∧ 0 < C ∧ 0 < b ∧ 0 < K ∧ (∀ n, 0 < A n) ∧ 0 < J ∧
      (∀ r > 0, 0 < P r) ∧
      ∀ f : Tempered d, IsHardy p N f →
        ∃ (W : LevelGeometry N f c C b A J)
          (B : LevelPieces (cancellationOrder d p) W) (G : GoodParts B),
          (∀ k (Q : (W.partition k).cubes) r, 0 < r →
            ∀ x ∈ closedDilate Q.val r,
              ‖polynomial Q.val (B.coeff k Q) x‖ ≤ P r * height k) ∧
          (∀ k, ‖G.good k‖ ≤ K * height k) ∧
          (∀ (v : Schwartz d) L, 0 < L → ∃ D : ℝ, 0 < D ∧
            ∀ k (Q : (W.partition k).cubes), Q.val.side ≤ L →
              ‖B.bad k Q v‖ ≤ D * height k * Q.val.side ^ d *
                Q.val.side ^ (cancellationOrder d p + 1)) ∧
          (∀ v : Schwartz d, ∃ D : ℝ, 0 < D ∧
            ∀ᶠ k in atTop, ‖(f - ofBounded (G.good k)) v‖ ≤
              D * height k * (volume (level N f k)).toReal ^
                (1 + ((cancellationOrder d p + 1 : ℕ) : ℝ) / (d : ℝ))) ∧
          Tendsto (fun k => ofBounded (G.good k)) atBot (𝓝 0) ∧
          Tendsto (fun k => ofBounded (G.good k)) atTop (𝓝 f)

end Specs.FourierAN06.Hardy.HardyLevelDecomposition
