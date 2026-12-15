import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrdinaryClassical
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SignLaw

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace OrdinaryV89.SignExamplesSpec

open SingleSignSpec SignSymmetrySpec
open ApDisintegration.Specs (Disintegrates)

universe u

noncomputable section

/-- The two parity weights, on integer arguments. -/
def parityWeight (t : ℤ) : ℝ := if t % 2 = 0 then 1 / 2 else 1

def parityLiouville : ArithmeticSequence := fun n => liouville n * (parityWeight n : ℂ)

def parityWeightType := ℤ → ℝ
def parityLiouvilleType := ArithmeticSequence

def ClassicalTargets {r : ℕ} (B : AffineObservations r) : Prop :=
  ∀ i, B.factors i = liouville ∨ B.factors i = moebius

/-- The conditional law on any joint empirical limit of the given targets. -/
def ConditionalSigns {r : ℕ} (B : AffineObservations r) : Prop :=
  ∀ (k : ℕ) (Z : AffineObservations k),
    (∀ i j, (B.forms i).ratio ≠ (Z.forms j).ratio) →
    ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      [MeasurableSpace Y] [BorelSpace Y]
      (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
      ∀ (y : Y) (μ : ProbabilityMeasure (SignVector r × ((Fin k → ↥K) × Y)))
        (l : Filter ℕ) [l.NeBot], l ≤ atTop →
        Tendsto (empiricalLaw (fun n : ℕ => (targetPoint B n, Z.point n, (T^[n]) y))) l (𝓝 μ) →
        ∃ κ : Kernel ((Fin r → Magnitude) × ((Fin k → ↥K) × Y)) (SignVector r),
          IsMarkovKernel κ ∧
          Disintegrates (μ : Measure _) (fun p => (magnitude p.1, p.2)) Prod.fst κ ∧
          ∀ p, κ p = Measure.pi (fun i : Fin r =>
            (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (positivePoint (p.1 i)) +
              Measure.dirac (negative (positivePoint (p.1 i)))))

def classicalSignsStatement : Prop :=
  ∀ (r : ℕ) (B : AffineObservations r), ClassicalTargets B →
    Function.Injective (fun i => (B.forms i).ratio) →
    SignTest.{u} B ∧ ConditionalSigns.{u} B ∧
    (∃ μ : ProbabilityMeasure (Fin r → Magnitude),
      Tendsto (empiricalLaw (fun n : ℕ => magnitude (targetPoint B n))) atTop (𝓝 μ)) ∧
    (∃ μ : ProbabilityMeasure (SignVector r),
      Tendsto (empiricalLaw (fun n : ℕ => targetPoint B n)) atTop (𝓝 μ))

def parityLiouvillePropertiesStatement : Prop :=
  OneBounded parityLiouville ∧ Multiplicative parityLiouville ∧
    (∀ n : ℕ, 0 < n → (parityLiouville n).im = 0)

def parityLiouvilleCancellationStatement : Prop := E parityLiouville

def parityForms (i : Fin 2) : AffineForm := ⟨1, (i.val : ℤ), Nat.one_pos⟩

def unitMagnitude : Magnitude := ⟨1, by norm_num⟩
def halfMagnitude : Magnitude := ⟨1 / 2, by norm_num⟩

def oddMagnitudes (i : Fin 2) : Magnitude := if i = 0 then unitMagnitude else halfMagnitude
def evenMagnitudes (i : Fin 2) : Magnitude := if i = 0 then halfMagnitude else unitMagnitude

def parityMagnitudeLaw : ProbabilityMeasure (Fin 2 → Magnitude) :=
  ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac oddMagnitudes + Measure.dirac evenMagnitudes),
    ⟨by
      rw [Measure.smul_apply, Measure.add_apply]
      simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, one_add_one_eq_two]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩⟩

def unitEvent (i : Fin 2) : Set (Fin 2 → Magnitude) := {m | m i = unitMagnitude}

def noObservations : AffineObservations 0 :=
  ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩

def parityMagnitudeDependenceStatement : Prop :=
  ∃ B : AffineObservations 2, B.forms = parityForms ∧ B.factors = (fun _ => parityLiouville) ∧
    Tendsto (empiricalLaw (fun n : ℕ => magnitude (targetPoint B n)))
      atTop (𝓝 parityMagnitudeLaw) ∧
    (∀ n : ℕ, 0 < n → ∀ i, 0 < (magnitude (targetPoint B n) i).val) ∧
    (∀ i, (parityMagnitudeLaw : Measure _) (unitEvent i) = (2 : ℝ≥0∞)⁻¹) ∧
    (parityMagnitudeLaw : Measure _) (unitEvent 0 ∩ unitEvent 1) = 0 ∧
    (parityMagnitudeLaw : Measure _) (unitEvent 0 ∩ unitEvent 1) ≠
      (parityMagnitudeLaw : Measure _) (unitEvent 0) * (parityMagnitudeLaw : Measure _) (unitEvent 1) ∧
    (∀ᵐ m ∂(parityMagnitudeLaw : Measure (Fin 2 → Magnitude)), ∀ i, 0 < (m i).val)

/-- The two targets also have fair conditional signs in the one-point system
with no external observations. -/
def parityConditionalSignsStatement : Prop :=
  ∃ B : AffineObservations 2, B.forms = parityForms ∧ B.factors = (fun _ => parityLiouville) ∧
    ∃ μ : ProbabilityMeasure (SignVector 2 × ((Fin 0 → ↥K) × PUnit.{1})),
      Tendsto (empiricalLaw (fun n : ℕ => (targetPoint B n, noObservations.point n, PUnit.unit)))
        atTop (𝓝 μ) ∧
      μ.map (fun p => magnitude p.1) = parityMagnitudeLaw ∧
      ∃ κ : Kernel ((Fin 2 → Magnitude) × ((Fin 0 → ↥K) × PUnit.{1})) (SignVector 2),
        IsMarkovKernel κ ∧
        Disintegrates (μ : Measure _) (fun p => (magnitude p.1, p.2)) Prod.fst κ ∧
        ∀ p, κ p = Measure.pi (fun i : Fin 2 =>
          (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (positivePoint (p.1 i)) +
            Measure.dirac (negative (positivePoint (p.1 i)))))

end
end OrdinaryV89.SignExamplesSpec
