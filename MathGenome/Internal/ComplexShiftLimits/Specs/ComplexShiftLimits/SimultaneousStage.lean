import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.OldPrimes
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointTaylor
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointPartitions

open Filter
open scoped Topology BigOperators

namespace ComplexShiftLimits.SimultaneousStageSpec

open ShiftSpec ResidueSpec NoiseSpec JointModelSpec

noncomputable section

/-- The unmarked arithmetic phase in a fixed coordinate. -/
def fixedPhase {s b l : ℕ} (a : JointModelData s b l) (i : Fin b) : Phase :=
  characterStar (a.χ (Fin.castAdd l i)) * a.w (Fin.castAdd l i) * twist (a.t i)

/-- The prescribed arithmetic phase in a moving coordinate before restoring old primes. -/
def idealPhase {s b l : ℕ} (a : JointModelData s b l) (K : PartSize → Torus l)
    (N : Positive) (t : ℝ) (i : Fin l) : Phase :=
  characterStar (a.χ (Fin.natAdd b i)) * a.w (Fin.natAdd b i) * twist t *
    LargeFactorsSpec.stepPhase (fun x => K x i) N

/-- The common sample is used for both fixed and moving coordinates. -/
def phaseRow {b l : ℕ} (f : Fin b → Phase) (g : Fin l → Phase) :
    Path (Torus (b + l)) :=
  fun h => Fin.append (fun i => (f i).circleExtend h) (fun i => (g i).circleExtend h)

def independentLeading {l : ℕ} (d : Fin l → Positive) (β : Fin l → ℝ) : Prop :=
  ∀ e : Positive,
    LinearIndependent ℚ (fun i : {i : Fin l // d i = e ∧ β i ≠ 0} => β i.val)

def simultaneousSeparationStatement : Prop :=
  ∀ {l : ℕ} (D : ℕ) (d : Fin l → Positive) (β α : Fin l → ℝ)
    (N : ℕ → Positive) (t : ℕ → Fin l → ℝ),
    independentLeading d β →
    Function.Injective α → (∀ i, 0 < α i ∧ α i < 1) →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∃ L : ℝ, ∀ j i, |t j i - OldPrimesSpec.targetTime (d i) (β i) (α i) (N j)| ≤ L) →
    JointTaylorSpec.IsSeparated D d N t

/-- Ideal convergence at a stage uses the step law on one common partition. -/
def simultaneousIdealLimitStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l) (N : ℕ → Positive)
    (K : PartSize → Torus l) (t : ℕ → Fin l → ℝ) (D : ℕ),
    (∀ i, AdmissiblePhase (a.w i)) →
    IsIntervalStepMark K →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => jointFixedCentre a (N j)) atTop (𝓝 a.η) →
    (∀ i, (a.degree i : ℕ) ≤ D) →
    (∀ i, PolynomialSpec.HasPolynomialScale (a.degree i) (a.β i) N (fun j => t j i)) →
    JointTaylorSpec.IsSeparated D a.degree N t →
    IsMarkedShiftLimitAlong
      (fun j => phaseRow (fixedPhase a) (fun i => idealPhase a K (N j) (t j i) i)) N
      (jointProjectedMarkedLaw { a with ρ := stepNoiseLaw K })

/-- Restoring the old primes costs at most the chosen tolerance per coordinate
and site, plus the shift endpoint error. The remaining future values are free. -/
def simultaneousStageStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l) (N : ℕ → Positive)
    (K : PartSize → Torus l) (B : ℕ) (ε : ℝ) (old future : Fin l → ℕ → Circle),
    (∀ i, AdmissiblePhase (a.w i)) →
    independentLeading a.degree a.β →
    IsIntervalStepMark K → 0 < ε →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => jointFixedCentre a (N j)) atTop (𝓝 a.η) →
    ∃ (α : Fin l → ℝ) (t : ℕ → Fin l → ℝ) (actual : ℕ → Fin l → Phase) (L : ℝ),
      Function.Injective α ∧ (∀ i, 0 < α i ∧ α i < 1) ∧
      (∀ j i, |t j i - OldPrimesSpec.targetTime (a.degree i) (a.β i) (α i) (N j)| ≤ L) ∧
      (∀ D, JointTaylorSpec.IsSeparated D a.degree N t) ∧
      IsMarkedShiftLimitAlong
        (fun j => phaseRow (fixedPhase a) (fun i => idealPhase a K (N j) (t j i) i)) N
        (jointProjectedMarkedLaw { a with ρ := stepNoiseLaw K }) ∧
      ∀ᶠ j in atTop, ∀ i, let ideal := idealPhase a K (N j) (t j i) i
        (∀ p : ℕ, p.Prime → p ≤ B → actual j i p = old i p) ∧
        (∀ p : ℕ, p.Prime → B < p → p ≤ (N j : ℕ) → actual j i p = ideal p) ∧
        (∀ p : ℕ, p.Prime → (N j : ℕ) < p → actual j i p = future i p) ∧
        (∀ h : ℤ, (∑ n ∈ Finset.Icc 1 (N j : ℕ),
          ‖((actual j i).circleExtend ((n : ℤ) + h) : ℂ) -
            (ideal.circleExtend ((n : ℤ) + h) : ℂ)‖) / ((N j : ℕ) : ℝ) ≤
            ε + 2 * (h.natAbs : ℝ) / ((N j : ℕ) : ℝ))

/-- Testing a fixed window uses the same mark in both samples. A bound on the
test's modulus of continuity on that window transfers the one-site estimates
to its entire prefix average. -/
def stageTestErrorStatement : Prop :=
  ∀ {A E : Type} [NormedAddCommGroup E] {b l : ℕ}
    (N : Positive) (H : Finset ℤ) (f : Fin b → Phase) (actual ideal : Fin l → Phase)
    (mark : ℕ → A) (test : A → (H → Torus (b + l)) → E)
    (ε δ C : ℝ), 0 ≤ C →
    (∀ n : ℕ, ∀ u : H → Torus b, ∀ v w : H → Torus l,
      ‖test (mark n) (fun h => Fin.append (u h) (v h)) -
        test (mark n) (fun h => Fin.append (u h) (w h))‖ ≤
        δ + C * ∑ h : H, ∑ i : Fin l, ‖(v h i : ℂ) - (w h i : ℂ)‖) →
    (∀ i h, (∑ n ∈ Finset.Icc 1 (N : ℕ),
      ‖((actual i).circleExtend ((n : ℤ) + h) : ℂ) -
        ((ideal i).circleExtend ((n : ℤ) + h) : ℂ)‖) / ((N : ℕ) : ℝ) ≤
        ε + 2 * (h.natAbs : ℝ) / ((N : ℕ) : ℝ)) →
    (∑ n ∈ Finset.Icc 1 (N : ℕ),
      ‖test (mark n) (fun h => phaseRow f actual ((n : ℤ) + h.val)) -
        test (mark n) (fun h => phaseRow f ideal ((n : ℤ) + h.val))‖) / ((N : ℕ) : ℝ) ≤
        δ + C * ∑ h : H, ∑ _i : Fin l, (ε + 2 * (h.val.natAbs : ℝ) / ((N : ℕ) : ℝ))


end
end ComplexShiftLimits.SimultaneousStageSpec
