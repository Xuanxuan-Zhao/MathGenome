import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SequenceTrees
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.BaireMeasurable

open MeasureTheory Set ProbabilityTheory
open scoped symmDiff
noncomputable section
namespace PC2D1.FND06.Binary
open PC2D1.FND05.SequenceTrees

def bitLaw := bernoulliMeasure false true (⟨1/2, by constructor <;> norm_num⟩ : unitInterval)
instance : IsProbabilityMeasure bitLaw := by unfold bitLaw; infer_instance

def coin : Measure Cantor := Measure.infinitePi (fun _ : ℕ => bitLaw)

def binary (x : Cantor) : ℝ := Real.ofDigits (fun i => if x i then (1 : Fin 2) else 0)

def regular {X : Type} [MeasurableSpace X] (small : Set X → Prop) (s : Set X) : Prop :=
  ∃ b, MeasurableSet b ∧ small (s ∆ b)

def nullRegular {X : Type} [MeasurableSpace X] (μ : Measure X) :=
  regular (fun s => μ s = 0)

namespace Expected

def correspondence : Prop :=
  Continuous binary ∧ range binary = Icc 0 1 ∧
  ∃ D : Set Cantor, ∃ E : Set ℝ, Dᶜ.Countable ∧ (Icc 0 1 \ E).Countable ∧
    Dense D ∧ closure E = Icc 0 1 ∧ binary ⁻¹' E = D ∧
    ∃ e : D ≃ₜ E, ∀ x : D, (e x).val = binary x.val

def distribution : Prop :=
  IsProbabilityMeasure coin ∧ coin.map binary = volume.restrict (Icc 0 1)

def transport : Prop :=
  (∀ s : Set Cantor,
    (nullRegular coin s ↔ nullRegular volume (binary '' s)) ∧
    (regular IsMeagre s ↔ regular IsMeagre (binary '' s))) ∧
  (∀ t : Set ℝ, t ⊆ Icc 0 1 →
    (nullRegular volume t ↔ nullRegular coin (binary ⁻¹' t)) ∧
    (regular IsMeagre t ↔ regular IsMeagre (binary ⁻¹' t)))

def lineTransport : Prop :=
  ∀ t : Set ℝ,
    (nullRegular volume t ↔ ∀ z : ℤ, nullRegular coin ((fun x => (z : ℝ) + binary x) ⁻¹' t)) ∧
    (regular IsMeagre t ↔ ∀ z : ℤ, regular IsMeagre ((fun x => (z : ℝ) + binary x) ⁻¹' t))

def exampleSet : Prop :=
  let A : Set Cantor := {x | ∀ n, x (2*n) = false}
  (¬ A.Countable) ∧ IsClosed A ∧ IsNowhereDense A ∧ coin A = 0

end Expected
end PC2D1.FND06.Binary
