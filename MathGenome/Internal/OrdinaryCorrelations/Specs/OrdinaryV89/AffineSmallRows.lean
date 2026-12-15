import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePhaseAverage
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeCs
import Mathlib.Logic.Equiv.Fin.Basic

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OrdinaryV89.AffineSmallRowsSpec

open AffineModelSpec AffineRecords AffinePredictionSpec AffinePhaseAverageSpec
open AffineCubeCounts
open LocalUniformity (CubeVertex finiteAverage)
open LocalUniformity.CubeSpec

noncomputable section

/-- Split a word address into its block and its offset. -/
def blockSlots (P J : ℕ+) : Fin J.val × Fin P.val ≃ Fin (P * J).val :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm J.val P.val))

/-- The cube density at a fixed base, with a separate letter for the empty vertex. -/
def baseDensity (s : ℕ) (P : ℕ+) (f : Fin P.val → ℂ) (j : Fin P.val)
    (a : ℂ) : ℂ :=
  ((P.val : ℂ) / ((cubes s P.val).card : ℂ)) *
    a * ∑ c ∈ cubesAtBase s P.val (j.val : ℤ),
      ∏ ω ∈ (Finset.univ : Finset (CubeVertex s)).erase ∅,
        conjugateAt ω (zeroExtendWord f (position c.1 c.2 ω))

variable {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}

/-- The same array is used on every row, and its decoder reads only the background. -/
def cubeArrays (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (m : Fin D.context.messageCount.val) (x : Sample k Aux) (i : Fin (P * J).val) : ℂ :=
  let bj := (blockSlots P J).symm i
  baseDensity k P (fun j => D.decode m x ⟨0, hk⟩ (blockIndex P J bj.1 j)) bj.2
    (D.decode m x ⟨0, hk⟩ i)

/-- Only the empty vertex uses the projected reading, even in a degenerate cube. -/
def replacedDensity (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (x : Sample k Aux) (i : Fin (P * J).val) : ℂ :=
  let bj := (blockSlots P J).symm i
  baseDensity k P (firstBlock D hk x bj.1) bj.2
    (AffineFieldsSpec.shiftedProjectedReading A ⟨0, hk⟩ i.val x.1)

def blockPowerMean (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (x : Sample k Aux) : ℂ :=
  finiteAverage Finset.univ fun b : Fin J.val =>
    ((blockGowers k P.val (zeroExtendWord (firstBlock D hk x b)) ^ (2 ^ k : ℕ) : ℝ) : ℂ)

def smallRowMean (z : ProfiniteInt) (F : Fin (P * J).val → ℂ) : ℂ :=
  primeMean ℂ (smallPrimes B P) (fun r => rowMean ℂ P J r z F)

def densityBoundStatement : Prop :=
  ∀ (s : ℕ) (P : ℕ+) (f : Fin P.val → ℂ) (j : Fin P.val) (a a' : ℂ),
    (∀ t, ‖f t‖ ≤ 1) →
    ‖baseDensity s P f j a - baseDensity s P f j a'‖ ≤
      ((s + 1 : ℕ) : ℝ) ^ (s + 1) * ‖a - a'‖

def cubeArrayStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
    (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k),
    (∀ m i, Measurable[D.context.background] (fun x => cubeArrays D hk m x i)) ∧
    (∀ m x i, ‖cubeArrays D hk m x i‖ ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1)) ∧
    ∀ x, intervalMean ℂ P J (cubeArrays D hk (D.context.message x) x) =
      blockPowerMean D hk x

def replacementBoundStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
    (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k) (x : Sample k Aux),
      ‖smallRowMean (B := B) (A.prefixModel.z x.1) (cubeArrays D hk (D.context.message x) x) -
        smallRowMean (B := B) (A.prefixModel.z x.1) (replacedDensity D hk x)‖ ≤
      ((k + 1 : ℕ) : ℝ) ^ (k + 1) *
        primeMean ℝ (smallPrimes B P) (fun r =>
          rowMean ℝ P J r (A.prefixModel.z x.1) (discrepancy D x))

/-- The two errors in taking the cube mean to the small-prime rows and
substituting the conditioned base letter, for the same simultaneous prediction. -/
def smallRowsStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d₀ : ℕ+) (B : ℕ), AdmissibleB B →
    ∀ (hk : 2 ≤ k) (Aux : ℕ → Type) [∀ n, MeasurableSpace (Aux n)]
      (P J : ℕ → ℕ+) (ν : ∀ n, Measure (Aux n))
      (D : ∀ n, VectorPrediction A d₀ B (P n) (J n) (ν n)) (M : ℕ → ℕ+),
      Tendsto (fun n => (P n).val) atTop atTop →
      Tendsto (fun n => (J n).val) atTop atTop →
      (∀ n, ∀ᵐ x ∂law A (P n) (ν n),
        (conditionalMessageSupport (D n).context x).card ≤ (M n).val) →
      Tendsto (fun n => Real.log (M n).val / ((P n).val / Real.log (P n).val)) atTop (𝓝 0) →
      Tendsto (fun n => combinedError (D n)) atTop (𝓝 0) →
      let E := fun n (f : Sample k (Aux n) → ℂ) => ∫ x, f x ∂law A (P n) (ν n)
      let F := fun n x => cubeArrays (D n) (by omega : 0 < k) ((D n).context.message x) x
      let F' := fun n x => replacedDensity (D n) (by omega : 0 < k) x
      let rows := fun n x (f : Fin (P n * J n).val → ℂ) =>
        smallRowMean (B := B) (A.prefixModel.z x.1) f
      Tendsto (fun n => E n (fun x => rows n x (F n x)) -
        E n (blockPowerMean (D n) (by omega : 0 < k))) atTop (𝓝 0) ∧
      Tendsto (fun n => E n (fun x => rows n x (F n x)) -
        E n (fun x => rows n x (F' n x))) atTop (𝓝 0)

def blockSlotsType := type_of% @blockSlots
def baseDensityType := type_of% @baseDensity
def cubeArraysType := type_of% @cubeArrays
def replacedDensityType := type_of% @replacedDensity
def blockPowerMeanType := type_of% @blockPowerMean
def smallRowMeanType := type_of% @smallRowMean

end
end OrdinaryV89.AffineSmallRowsSpec
