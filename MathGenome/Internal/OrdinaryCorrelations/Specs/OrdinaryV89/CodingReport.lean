import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingJoint
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropyDefs

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OrdinaryV89.CodingReportSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
  CodingVersionsSpec CodingInvariantSpec CodingScoresSpec

noncomputable section

instance optionMeasurableSpace (α : Type*) : MeasurableSpace (Option α) := ⊤

instance (α : Type*) : MeasurableSingletonClass (Option α) := ⟨fun _ => trivial⟩

/-- The positions in the block run from `-N` to `2*N`, inclusive. -/
abbrev Slot (N : ℕ) := Fin (3 * N + 1)

def address {N : ℕ} (i : Slot N) : ℤ := (i.val : ℤ) - (N : ℤ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}

/-- The report addresses, as a subset of the ordered slots. -/
def addresses (P : PrefixModel Ω) (H N : ℕ) (C : ℝ) (w : Marks H C)
    (s : ℝ) (y : Ω) : Finset (Slot N) := by
  classical
  exact Finset.univ.filter fun i => s ≤ positionScore P H C w y (address i)

/-- One finite word. The reported letters come first, in natural address order.
The remaining slots contain the fixed null symbol. -/
def message (O : Observable P) (H N : ℕ) (C : ℝ) (w : Marks H C)
    (s : ℝ) (y : Ω) : Slot N → Option ↥(alphabet O) :=
  let ordered := (addresses P H N C w s y).sort
  fun j => (ordered[j.val]?).map fun i =>
    ⟨letter O (address i) y, by
      rw [alphabet, Set.Finite.mem_toFinset]
      exact ⟨shift P (address i) y, rfl⟩⟩

/-- The finite report bound under an unweighted prefix law. The pool must lie
in the residue information available at the reporting scale. -/
def ReportStatement : Prop :=
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H N : ℕ) (C : ℝ) (w : Marks H C) (s : ℝ)
    (t : Cutoff) (ht : P.M t ≪ P.toPrefixData.reference),
    (∀ p ∈ pool H C, p.val ≤ N) →
    let ν := completedPrefix P.toPrefixData t ht
    let A := addresses P H N C w s
    let msg := message O H N C w s
    Measurable[P.toPrefixData.lowPrimeInformation N] A ∧ Measurable[@PrefixData.completedSpace Ω m P.toPrefixData] msg ∧
      @ApEntropyDefsSpec.conditionalEntropyReal _ Ω (@PrefixData.completedSpace Ω m P.toPrefixData) ν (P.toPrefixData.lowPrimeInformation N) msg ≤
        (3 * (N : ℝ) + 1) * Real.log (2 + ((Set.range O.V).ncard : ℝ)) *
          (scoreTail H C w s).toReal

/-- The entropy bound gives the saving along the localized diagonal for any
fixed observable range. The cutoff is the left endpoint of the chosen cell. -/
def SavingStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (H k : ℕ → ℕ) (M₀ entropy : ℕ → ℝ) (q : ℕ),
      Tendsto H atTop atTop →
      (∀ n, 1 ≤ M₀ n) →
      Tendsto (fun n => Real.log (M₀ n) / logHeight (H n)) atTop (𝓝 0) →
      let N := fun n => ⌈(H n : ℝ) * CodingCellSpec.cellLeft (H n) (k n)⌉₊
      (∀ᶠ n in atTop, Real.log (N n) ≤ 1.002 * logHeight (H n)) →
      (∀ᶠ n in atTop, entropy n ≤ (3 * (N n : ℝ) + 1) * Real.log (2 + (q : ℝ)) *
        Real.exp (-6 * ((walkLength (H n) C : ℝ) * logLogHeight (H n)))) →
      ∀ᶠ n in atTop,
        let M := M₀ n * Real.exp (2 * ((walkLength (H n) C : ℝ) * logLogHeight (H n)))
        M * (1 + entropy n) / (N n : ℝ) ≤ (N n : ℝ) ^ (-κ)

end

end OrdinaryV89.CodingReportSpec
