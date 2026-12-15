import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBackground
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingFamilySampling
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSame
import Mathlib.Probability.Kernel.Condexp

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology BigOperators

namespace OrdinaryV89.CodingPropagationSpec

open CodingBackgroundSpec CodingCodeSpec CodingModelSpec CodingObservableSpec
open CodingRowsSpec CodingSameSpec CodingTableSpec CodingTestsSpec

noncomputable section

universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- The two draws have the conditional product law over the information field.
The Borel subfield `m` represents that field modulo null sets of the prefix.
The diagonal law identifies `k` as the conditional law of the original sample. -/
def ConditionalPair (μ : Measure Ω) (info : MeasurableSpace Ω)
    (ν : @Measure (Ω × Ω) (mΩ.prod mΩ)) : Prop :=
  ∃ (m : MeasurableSpace Ω) (hm : m ≤ mΩ),
    (∀ S : Set Ω, MeasurableSet[info] S →
      ∃ T : Set Ω, MeasurableSet[m] T ∧ S =ᵐ[μ] T) ∧
    (∀ T : Set Ω, MeasurableSet[m] T →
      ∃ S : Set Ω, MeasurableSet[info] S ∧ T =ᵐ[μ] S) ∧
    ∃ k : @Kernel Ω Ω m mΩ, ∃ _ : IsMarkovKernel k,
      (μ.trim hm) ⊗ₘ k =
        @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ ∧
      @Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ) ((μ.trim hm) ⊗ₘ (k ×ₖ k)) = ν

def longMeasure {P : PrefixModel Ω} {κ : ℝ} {n : ℕ} (a : Table κ n) (T : Cutoff) :
    Measure Ω := P.M (longCutoff a T)

/-- The common prior and internal phases, followed by the first-level letters. -/
def TableCoupling {P : PrefixModel Ω} {κ : ℝ} {n : ℕ}
    (O : Observable P) (a : Table κ n) (hκ : 0 < κ) (T : Cutoff)
    (ν : @Measure (Ω × Ω) (mΩ.prod mΩ)) : Prop :=
  ConditionalPair (longMeasure (P := P) a T) (information O a hκ) ν

def stepPNat {κ : ℝ} {n : ℕ} {a : Table κ n} {j : Fin (height κ)}
    (x : LevelDraw a j) : ℕ+ :=
  ⟨levelStep x, Nat.mul_pos x.1.val.property.pos
    (Finset.prod_pos fun i _ => (x.2 i).val.property.pos)⟩

def lastLevel {κ : ℝ} (hκ : 0 < κ) : Fin (height κ) :=
  ⟨height κ - 1, Nat.sub_lt (Nat.ceil_pos.mpr (div_pos (by norm_num) hκ)) (by decide)⟩

/-- The absolute difference of the original letters on the long interval. -/
def delta {P : PrefixModel Ω} (O : Observable P) (l : ℕ) (x : Ω × Ω)
    (i : Fin l) : ℝ :=
  |word O l x.1 i - word O l x.2 i|

def rowGap {P : PrefixModel Ω} {N : ℕ+} (L : Block P N) (O : Observable P)
    (p s : ℕ+) (W : ProfiniteInt → ℝ) (x : Ω × Ω) : ℝ :=
  letI : NeZero s.val := ⟨s.property.ne'⟩
  letI : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.property.ne' p.property.ne'⟩
  rowAverage ℝ (N.val * p.val) s.val (P.z x.1) fun i =>
    blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) *
      W (P.z x.1 + (i.val : ProfiniteInt)) * delta O (N.val * p.val) x i

def levelGap {P : PrefixModel Ω} {N : ℕ+} (L : Block P N) (O : Observable P)
    {κ : ℝ} (a : Table κ N.val) (ν : Measure (Ω × Ω)) (j : Fin (height κ))
    (W : ProfiniteInt → ℝ) : ℝ :=
  ∑ s : LevelDraw a j, levelMass a j s *
    (∫ x, rowGap L O (CodingFamilySamplingSpec.rowScale a) (stepPNat s) W x ∂ν)

def couplingStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (a : Table κ n) (T : Cutoff),
    ∃ ν : Measure (Ω × Ω), TableCoupling O a hκ T ν

def sharingStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (hκ : 0 < κ)
    (a : Table κ N.val) (ν : Measure (Ω × Ω)), TableCoupling O a hκ L.T ν →
    MeasurePreserving Prod.fst ν (longMeasure (P := P) a L.T) ∧
    MeasurePreserving Prod.snd ν (longMeasure (P := P) a L.T) ∧
    (∀ S : Set Ω, MeasurableSet[information O a hκ] S →
      (Prod.fst ⁻¹' S) =ᵐ[ν] (Prod.snd ⁻¹' S)) ∧
    ∀ᵐ x ∂ν,
      (∀ q ∈ internalPrimes a,
        samplePhase P.toPrefixData ⟨q.val, q.property.pos⟩ x.1 =
        samplePhase P.toPrefixData ⟨q.val, q.property.pos⟩ x.2) ∧
      (∀ i : Fin (N.val * scale a),
        blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) =
        blockWeight L (P.z x.2 + (i.val : ProfiniteInt))) ∧
      message O a hκ x.1 = message O a hκ x.2

def levelPhasesStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B → ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (N : ℕ+) (_ : N.val = n) (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (ν : Measure (Ω × Ω)), TableCoupling O a hκ L.T ν →
    ∀ᵐ x ∂ν, ∀ (j : Fin (height κ)) (s : LevelDraw a j),
      samplePhase P.toPrefixData (stepPNat s) x.1 =
        samplePhase P.toPrefixData (stepPNat s) x.2

def firstStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B → ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (N : ℕ+) (_ : N.val = n) (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (ν : Measure (Ω × Ω)), TableCoupling O a hκ L.T ν →
    levelGap L O a ν (firstLevel hκ) (fun _ => 1) = 0

def intersectionStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B → ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (N : ℕ+) (_ : N.val = n) (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (ν : Measure (Ω × Ω)), TableCoupling O a hκ L.T ν →
    ∀ (i j : Fin (height κ)), i.val + 1 = j.val →
    levelGap L O a ν i (CodingAveragedWeightsSpec.weight (D a j)) =
      levelGap L O a ν j (fun z =>
        CodingAveragedWeightsSpec.weight (D a i) z * CodingAveragedWeightsSpec.weight (A a j) z)

def consecutiveStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
    absoluteCode O L κ →
    ∀ ν : ∀ n, Table κ (length n).val → Measure (Ω × Ω),
    (∀ n a, TableCoupling O a hκ (L n).T (ν n a)) →
    ∀ (i j : Fin (height κ)), i.val + 1 = j.val →
      Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
        |levelGap (L n) O a (ν n a) j (fun _ => 1) -
          levelGap (L n) O a (ν n a) i (fun _ => 1)|) atTop (𝓝 0)

def finalStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
    absoluteCode O L κ →
    ∀ ν : ∀ n, Table κ (length n).val → Measure (Ω × Ω),
    (∀ n a, TableCoupling O a hκ (L n).T (ν n a)) →
      Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
        let j := lastLevel hκ
        ∑ p : D a j, ((D a j).card : ℝ)⁻¹ *
          (∫ x, rowGap (L n) O (CodingFamilySamplingSpec.rowScale a)
            ⟨p.val.val, p.val.property.pos⟩ (fun _ => 1) x ∂ν n a)) atTop (𝓝 0)

end

end OrdinaryV89.CodingPropagationSpec
