import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRows
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCode
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTransport
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingDescentSpec

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingTransportSpec

noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}

def downstairsCutoff (D : Block P N) (p s : ℕ+) : Cutoff :=
  ⟨(p.val : ℝ) * D.T.val / s.val, div_pos (mul_pos (Nat.cast_pos.mpr p.property) D.T.property)
    (Nat.cast_pos.mpr s.property)⟩

def phaseEvent (P : PrefixModel Ω) (s : ℕ+) (j : Fin s.val) : Set Ω :=
  letI : NeZero s.val := ⟨s.property.ne'⟩
  {x | CodingRowsSpec.phase s.val (P.z x) = j}

def descendAt (P : PrefixModel Ω) (s : ℕ+) (j : Fin s.val) : Ω → Ω :=
  CodingRawSpec.inverse P.toPrefixData s (P.dilationInverse s) ∘ (P.S : Ω → Ω)^[j.val]

def descend (P : PrefixModel Ω) (s : ℕ+) (x : Ω) : Ω :=
  letI : NeZero s.val := ⟨s.property.ne'⟩
  descendAt P s (CodingRowsSpec.phase s.val (P.z x)) x

@[instance_reducible] def background (P : PrefixModel Ω) (N s : ℕ+) : MeasurableSpace Ω :=
  letI : NeZero s.val := ⟨s.property.ne'⟩
  withObservation (P.toPrefixData.lowPrimeInformation (N.val : ℝ))
    (fun x => CodingRowsSpec.phase s.val (P.z x))

def rowMessage (D : Block P N) (s : ℕ+) : Ω → Fin D.alphabetSize :=
  D.C ∘ descend P s

/-- Fill positions outside the progression with zero to use a fixed word space. -/
def rowWord (D : Block P N) (O : Observable P) (p s : ℕ+) (x : Ω) :
    Fin (N.val * p.val) → ℝ := fun i =>
  letI : NeZero s.val := ⟨s.property.ne'⟩
  if h : i.val % s.val = (CodingRowsSpec.phase s.val (P.z x)).val ∧ i.val / s.val < N.val
  then O.χ s * D.B (descend P s x) ⟨i.val / s.val, h.2⟩ else 0

def descendType := ∀ {Ω : Type*} [MeasurableSpace Ω], PrefixModel Ω → ℕ+ → Ω → Ω

def rowMessageType := ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N), ℕ+ → Ω → Fin D.alphabetSize

def rowWordType := ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+},
    Block P N → Observable P → (p : ℕ+) → ℕ+ → Ω → Fin (N.val * p.val) → ℝ

variable (D : Block P N) (p s : ℕ+)

def lawFor : Prop :=
  ∀ j : Fin s.val,
    MeasurePreserving (descend P s)
      (cond (P.M (scaleCutoff p D.T)) (phaseEvent P s j))
      (P.M (downstairsCutoff D p s))

def densityFor : Prop :=
  ∀ c : ℝ, p.val ≤ s.val → (s.val : ℝ) ≤ c * p.val →
    P.M (downstairsCutoff D p s) =
        ENNReal.ofReal ((s.val : ℝ) / p.val) •
          (P.M D.T).restrict (P.toPrefixData.cutoffEvent (downstairsCutoff D p s)) ∧
      P.M (downstairsCutoff D p s) ≤ ENNReal.ofReal c • P.M D.T

def informationFor : Prop :=
  aeClosure (P.M (scaleCutoff p D.T)) ((P.toPrefixData.lowPrimeInformation
    (N.val : ℝ)).comap (descend P s)) ≤ aeClosure (P.M (scaleCutoff p D.T)) (background P N s)

def coordinatesFor (O : Observable P) : Prop :=
  p.val ≤ s.val → (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
  letI : NeZero s.val := ⟨s.property.ne'⟩
  ∀ᵐ x ∂P.M (scaleCutoff p D.T),
    ∀ i ∈ CodingRowsSpec.rowIndices (N.val * p.val) s.val (P.z x),
      ∃ l : Fin N.val,
        i.val = (CodingRowsSpec.phase s.val (P.z x)).val + s.val * l.val ∧
        word O (N.val * p.val) x i = O.χ s * word O N.val (descend P s x) l ∧
        rowWord D O p s x i = O.χ s * D.B (descend P s x) l ∧
        blockWeight D (P.z x + (i.val : ProfiniteInt)) =
          blockWeight D (P.z (descend P s x) + (l.val : ProfiniteInt)) ∧
        ∀ q : Nat.Primes, ¬q.val ∣ s.val →
          (ProfiniteInt.Divides q.val (P.z x + (i.val : ProfiniteInt)) ↔
            ProfiniteInt.Divides q.val (P.z (descend P s x) + (l.val : ProfiniteInt)))

def readableFor (O : Observable P) : Prop :=
  p.val ≤ s.val → EventuallyMeasurable (withObservation (background P N s) (rowMessage D s))
    (ae (P.M (scaleCutoff p D.T))) (rowWord D O p s)

def entropyFor : Prop :=
  ∀ c : ℝ, p.val ≤ s.val → (s.val : ℝ) ≤ c * p.val →
    @ApEntropyDefsSpec.conditionalEntropyReal (Fin D.alphabetSize) (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T))) _
      (P.M (scaleCutoff p D.T)).completion
      (@background Ω mΩ P N s) (@rowMessage Ω mΩ P N D s) ≤ c * messageEntropy D

def errorFor (O : Observable P) : Prop :=
  ∀ c : ℝ, p.val ≤ s.val → (s.val : ℝ) ≤ c * p.val →
    (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
    letI : NeZero s.val := ⟨s.property.ne'⟩
    letI : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.property.ne' p.property.ne'⟩
    (∫ x, CodingRowsSpec.rowAverage ℝ (N.val * p.val) s.val (P.z x) (fun i =>
      blockWeight D (P.z x + (i.val : ProfiniteInt)) *
        |word O (N.val * p.val) x i - rowWord D O p s x i|)
      ∂P.M (scaleCutoff p D.T)) ≤ c ^ 2 * absoluteError D O

def lawStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+),
    lawFor D p s

def densityStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+),
    densityFor D p s

def informationStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+),
    informationFor D p s

def coordinatesStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+) (O : Observable P),
    coordinatesFor D p s O

def readableStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+) (O : Observable P),
    readableFor D p s O

def entropyStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+),
    entropyFor D p s

def errorStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+) (O : Observable P),
    errorFor D p s O

end
end OrdinaryV89.CodingDescentSpec
