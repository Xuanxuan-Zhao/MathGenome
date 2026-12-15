import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDescent

open MeasureTheory

namespace OrdinaryV89.CodingRowErrorSpec

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingDescentSpec CodingRowsSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}

/-- The downstairs block error with a further weight evaluated at each translated residue. -/
def blockWeightedError (D : Block P N) (O : Observable P) (W : ProfiniteInt → ℝ)
    (x : Ω) : ℝ :=
  (∑ l : Fin N.val, blockWeight D (P.z x + (l.val : ProfiniteInt)) *
    W (P.z x + (l.val : ProfiniteInt)) * |word O N.val x l - D.B x l|) / (N.val : ℝ)

/-- The normalized error of the descended code on the actual row. -/
def rowWeightedError (D : Block P N) (p s : ℕ+) (O : Observable P)
    (W : ProfiniteInt → ℝ) (x : Ω) : ℝ :=
  letI : NeZero s.val := ⟨s.property.ne'⟩
  letI : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.property.ne' p.property.ne'⟩
  rowAverage ℝ (N.val * p.val) s.val (P.z x) fun i =>
    blockWeight D (P.z x + (i.val : ProfiniteInt)) *
      W (P.z x + (i.val : ProfiniteInt)) * |word O (N.val * p.val) x i - rowWord D O p s x i|

def blockWeightedErrorType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+},
    Block P N → Observable P → (ProfiniteInt → ℝ) → Ω → ℝ

def rowWeightedErrorType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+},
    Block P N → ℕ+ → ℕ+ → Observable P → (ProfiniteInt → ℝ) → Ω → ℝ

def weightedErrorStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+) (O : Observable P) (c : ℝ)
    (F : Finset Nat.Primes) (W : ProfiniteInt → ℝ),
    p.val ≤ s.val → (s.val : ℝ) ≤ c * p.val →
    (∀ q ∈ D.primes, ¬q.val ∣ s.val) → (∀ q ∈ F, ¬q.val ∣ s.val) →
    (∀ z, 0 ≤ W z) → Integrable W ProfiniteInt.haar →
    (∀ z z', (∀ q ∈ F, ProfiniteInt.Divides q.val z ↔ ProfiniteInt.Divides q.val z') →
      W z = W z') →
    (∫ x, rowWeightedError D p s O W x ∂P.M (scaleCutoff p D.T)) ≤
      ((s.val : ℝ) / p.val) * (∫ x, blockWeightedError D O W x ∂P.M (downstairsCutoff D p s)) ∧
    ((s.val : ℝ) / p.val) * (∫ x, blockWeightedError D O W x ∂P.M (downstairsCutoff D p s)) ≤
      c ^ 2 * (∫ x, blockWeightedError D O W x ∂P.M D.T)

def errorStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+) (O : Observable P) (c : ℝ),
    p.val ≤ s.val → (s.val : ℝ) ≤ c * p.val → (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
    (∫ x, rowWeightedError D p s O (fun _ => 1) x ∂P.M (scaleCutoff p D.T)) ≤
      c ^ 2 * absoluteError D O

/-- The unnormalized row second moment admits the constant one. -/
def secondMomentStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+),
    p.val ≤ s.val → (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
    letI : NeZero s.val := ⟨s.property.ne'⟩
    (∫ x, ∑ i ∈ rowIndices (N.val * p.val) s.val (P.z x),
      blockWeight D (P.z x + (i.val : ProfiniteInt)) ^ 2 ∂P.M (scaleCutoff p D.T)) ≤
      (N.val : ℝ) * D.M

end
end OrdinaryV89.CodingRowErrorSpec
