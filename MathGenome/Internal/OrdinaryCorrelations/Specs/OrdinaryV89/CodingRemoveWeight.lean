import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingLift
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRowLaws

open Filter MeasureTheory

namespace OrdinaryV89.CodingRemoveWeightSpec

open CodingModelSpec CodingObservableSpec CodingTestsSpec CodingTableSpec
open CodingCodeSpec CodingLiftSpec CodingRowsSpec
open CodingBackgroundSpec (information message longCutoff)

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} {κ : ℝ} {N : ℕ+}

abbrev LongWord (b : Table κ N.val) := Fin (N.val * scale b) → ℝ
abbrev ShortWord (b : Table κ N.val) := Fin (starredLength (scale b) N.val) → ℝ

/-- The position in the long interval reached by a letter in the sampled segment. -/
def position (b : Table κ N.val) (π : CodingWeightSpec.DivisorLaw)
    (t : Auxiliary b π) (n : Fin (starredLength (scale b) N.val)) :
    Fin (N.val * scale b) :=
  ⟨liftedIndex b t.1.val t.2.1.val t.2.2.val n.val, by
    let a := t.1.val.val
    let L := starredLength (scale b) N.val
    have h₁ : t.2.2.val * L + n.val < segmentCount b t.1.val * L := by
      have h := Nat.mul_le_mul_right L (Nat.succ_le_of_lt t.2.2.isLt)
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at h
      exact lt_of_lt_of_le (Nat.add_lt_add_left n.isLt _) h
    have h₂ : a * (t.2.2.val * L + n.val + 1) ≤ a * (segmentCount b t.1.val * L) :=
      Nat.mul_le_mul_left a h₁
    have h₃ : a * (segmentCount b t.1.val * L) ≤ N.val * scale b := by
      simpa only [segmentCount, a, L, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        using Nat.mul_div_le (N.val * scale b) (a * L)
    exact (Nat.add_lt_add_right t.2.1.isLt _).trans_le
      (by
        change a + a * (t.2.2.val * L + n.val) ≤ _
        calc
          _ = a * (t.2.2.val * L + n.val + 1) := by ring
          _ ≤ _ := h₂.trans h₃)⟩

def sample (M : PrefixModel Ω) (b : Table κ N.val) (π : CodingWeightSpec.DivisorLaw)
    (x : Auxiliary b π × Ω) : Ω :=
  liftedSample M b x.1.1.val x.1.2.1.val x.1.2.2.val x.2

/-- The word after removing the coding weight, with the divisor, phase and
segment recorded in the short background. -/
def prediction (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (x : Auxiliary b D.law × Ω) : ShortWord b :=
  fun n => D.w₀.toFun (M.z x.2 + (n.val : ProfiniteInt)) * V.χ x.1.1.val *
    g (sample M b D.law x) (position b D.law x.1 n)

def predictionType := type_of% @prediction

@[instance_reducible] def liftedInformation (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (hκ : 0 < κ) : MeasurableSpace (Auxiliary b D.law × Ω) :=
  MeasurableSpace.prod ⊤ (sourceInformation M.toPrefixData b) ⊔
    MeasurableSpace.comap (message V b hκ ∘ sample M b D.law) inferInstance

def shortRowError (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (s : ℕ+) : ℝ :=
  letI : NeZero s.val := ⟨s.property.ne'⟩
  letI : NeZero (starredLength (scale b) N.val) :=
    ⟨Nat.mul_ne_zero (by unfold scale; positivity)
      (Nat.ne_of_gt (Nat.sqrt_pos.mpr N.property))⟩
  ∫ x, rowAverage ℝ (starredLength (scale b) N.val) s.val (M.z x.2)
    (fun n => |word V (starredLength (scale b) N.val) x.2 n - prediction D V b g x n|)
    ∂(auxiliaryLaw b D.law).prod (M.M (shortCutoff b))

def longRowError (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (s : ℕ+) : ℝ :=
  letI : NeZero s.val := ⟨s.property.ne'⟩
  letI : NeZero (N.val * scale b) := ⟨Nat.mul_ne_zero N.property.ne' (by unfold scale; positivity)⟩
  ∫ y, rowAverage ℝ (N.val * scale b) s.val (M.z y)
    (fun i => blockWeight D (M.z y + (i.val : ProfiniteInt)) *
      |word V (N.val * scale b) y i - g y i|) ∂M.M (longCutoff b D.T)

def boundedStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} {κ : ℝ} {N : ℕ+}
    (D : Block M N) (V : Observable M) (b : Table κ N.val) (g : Ω → LongWord b),
    (∀ y i, |g y i| ≤ 1) → ∀ x n, |prediction D V b g x n| ≤ 1

def readableStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} {κ : ℝ} {N : ℕ+}
    (D : Block M N) (V : Observable M) (b : Table κ N.val) (hκ : 0 < κ)
    (g : Ω → LongWord b),
    M.toPrefixData.Readable (information V b hκ) g →
    EventuallyMeasurable (liftedInformation D V b hκ)
      (ae ((auxiliaryLaw b D.law).prod M.toPrefixData.reference)) (prediction D V b g)

def errorBoundStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} {κ : ℝ} {N : ℕ+}
    (D : Block M N) (V : Observable M) (b : Table κ N.val) (hκ : 0 < κ)
    (g : Ω → LongWord b) (s : ℕ+),
    M.toPrefixData.Readable (information V b hκ) g →
    (∀ y i, |g y i| ≤ 1) →
    (∀ p ∈ D.primes, ¬p.val ∣ s.val) →
    (∀ a ∈ D.law.mass.support, a.val.Coprime s.val) →
    (∀ a ∈ D.law.mass.support,
      0 < segmentCount b a ∧
        N.val * scale b ≤ 2 * (a.val * segmentCount b a * starredLength (scale b) N.val)) →
    shortRowError D V b g s ≤ 1 - cutoffMass D + 4 * longRowError D V b g s

def testErrorBoundStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (κ : ℝ) (hκ : 0 < κ), κ < 1 →
    ∀ B, validBase B → ∀ E, validDilates E →
    ∀ {length : ℕ → ℕ+} (D : ∀ l, Block M (length l)), asymptoticData D →
    ∀ᶠ l in atTop, ∀ (b : Table κ (length l).val) (V : Observable M)
      (g : Ω → LongWord b),
      M.toPrefixData.Readable (information V b hκ) g →
      (∀ y i, |g y i| ≤ 1) →
      ∀ (F : TestFamily) (d : ℕ), d ∈ testDilates E F →
      ∀ v ∈ testPrimes B (scale b) F, ∀ s : ℕ+, s.val = d * v.val →
        shortRowError (D l) V b g s ≤ 1 - cutoffMass (D l) + 4 * longRowError (D l) V b g s

end
end OrdinaryV89.CodingRemoveWeightSpec
