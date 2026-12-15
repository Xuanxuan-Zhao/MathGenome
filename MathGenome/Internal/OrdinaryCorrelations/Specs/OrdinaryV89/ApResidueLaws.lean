import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidues
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPadic
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSampling
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Probability.Independence.InfinitePi

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace OrdinaryV89.ApResidueLawsSpec

abbrev Modulus := {q : ℕ // q ≠ 0}

instance (q : Modulus) : NeZero q.val := ⟨q.property⟩

/-- Compatible residue systems, with the topology induced by the product of the
finite discrete residue rings. -/
def compatibleSystems : Subring ((q : Modulus) → ZMod q.val) where
  carrier := {r | ∀ (m n : Modulus) (h : m.val ∣ n.val),
    ZMod.castHom h (ZMod m.val) (r n) = r m}
  zero_mem' := by
    intro m n h
    exact map_zero (ZMod.castHom h (ZMod m.val))
  one_mem' := by
    intro m n h
    exact map_one (ZMod.castHom h (ZMod m.val))
  add_mem' := by
    intro a b ha hb m n h
    change ZMod.castHom h (ZMod m.val) (a n + b n) = a m + b m
    rw [map_add, ha m n h, hb m n h]
  neg_mem' := by
    intro a ha m n h
    change ZMod.castHom h (ZMod m.val) (-a n) = -a m
    rw [map_neg, ha m n h]
  mul_mem' := by
    intro a b ha hb m n h
    change ZMod.castHom h (ZMod m.val) (a n * b n) = a m * b m
    rw [map_mul, ha m n h, hb m n h]

def compactMetrizableStatement : Prop :=
  CompactSpace ProfiniteInt ∧ TopologicalSpace.MetrizableSpace ProfiniteInt

def compatibleRingStatement : Prop :=
  ∃ e : ProfiniteInt ≃+* compatibleSystems,
    Continuous e ∧ Continuous e.symm ∧
    ∀ (z : ProfiniteInt) (q : Modulus), (e z).val q = ProfiniteInt.residue q.val z

def integerDenseStatement : Prop :=
  Function.Injective (fun k : ℤ => (k : ProfiniteInt)) ∧
    DenseRange (fun k : ℤ => (k : ProfiniteInt))

def haarCharacterizationStatement : Prop :=
  IsProbabilityMeasure ProfiniteInt.haar ∧
    Measure.IsAddHaarMeasure ProfiniteInt.haar ∧
    ∀ μ : Measure ProfiniteInt, μ = ProfiniteInt.haar ↔
      ∀ (q : ℕ) [NeZero q] (r : ZMod q),
        μ {z : ProfiniteInt | ProfiniteInt.residue q z = r} = (q : ℝ≥0∞)⁻¹

def coprimeResiduesStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (m : ι → ℕ) [∀ i, NeZero (m i)],
    Pairwise (fun i j => (m i).Coprime (m j)) →
    iIndepFun (fun i z => ProfiniteInt.residue (m i) z) ProfiniteInt.haar ∧
    ∀ i r, (ProfiniteInt.haar.map (ProfiniteInt.residue (m i))) {r} =
      (m i : ℝ≥0∞)⁻¹

def coordinateLawsStatement : Prop :=
  iIndepFun (fun (p : Nat.Primes) (z : ProfiniteInt) => z p) ProfiniteInt.haar ∧
    ∀ p : Nat.Primes, (ProfiniteInt.haar.map fun z => z p) =
      LocalUniformity.Compatible.haar p.val

/-- The joint sample uses one real uniform input for all primes and all positions. -/
def digitSamplingStatement : Prop :=
  let μ := Specs.OrdinaryV89.ApSampling.unitLaw
  ∃ (X : (i : Nat.Primes × ℕ) → ℝ → Fin i.1.val)
    (e : (p : Nat.Primes) → (ℕ → Fin p.val) ≃ᵐ PrimeIntegers p),
    (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
    (∀ i (a : Fin i.1.val), (μ.map (X i)) {a} = (i.1.val : ℝ≥0∞)⁻¹) ∧
    (∀ (p : Nat.Primes) (d : ℕ → Fin p.val) (n : ℕ),
      LocalUniformity.Compatible.residue p.val n (e p d) =
        ApPadicSpec.prefixResidue p.val n (fun i => d i)) ∧
    MeasurePreserving (fun x p => e p (fun n => X (p, n) x)) μ ProfiniteInt.haar

def localInvarianceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ℤ_[p]) (u : ℤ_[p]ˣ),
    let μ := LocalUniformity.Compatible.haar p
    MeasurePreserving (fun z => t + z) μ μ ∧
      MeasurePreserving (fun z => (u : ℤ_[p]) * z) μ μ

def profiniteInvarianceStatement : Prop :=
  ∀ (t : ProfiniteInt) (u : ProfiniteIntˣ),
    let μ := ProfiniteInt.haar
    MeasurePreserving (fun z => t + z) μ μ ∧
      MeasurePreserving (fun z => (u : ProfiniteInt) * z) μ μ

abbrev RetainedIntegers (S : Set Nat.Primes) := (p : S) → PrimeIntegers p.val

noncomputable def retainedHaar (S : Set Nat.Primes) : Measure (RetainedIntegers S) :=
  Measure.infinitePi fun p : S => LocalUniformity.Compatible.haar p.val.val

def retainedInvarianceStatement : Prop :=
  ∀ (S : Set Nat.Primes) (t : RetainedIntegers S) (u : (RetainedIntegers S)ˣ),
    let μ := retainedHaar S
    MeasurePreserving (fun z : ProfiniteInt => fun p : S => z p.val)
      ProfiniteInt.haar μ ∧
    MeasurePreserving (fun z => t + z) μ μ ∧
    MeasurePreserving (fun z => (u : RetainedIntegers S) * z) μ μ ∧
    ∀ k : ℤ, (∀ p : S, ¬ ((p.val.val : ℤ) ∣ k)) →
      MeasurePreserving (fun z : RetainedIntegers S => (k : RetainedIntegers S) * z) μ μ

end OrdinaryV89.ApResidueLawsSpec
