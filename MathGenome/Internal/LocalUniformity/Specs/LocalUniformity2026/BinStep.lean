import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Sched
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.WeightMom

open Filter
open scoped BigOperators Topology

namespace LocalUniformity.BinStepSpec

noncomputable section

/-- The geometric partition starts at the lower band endpoint. Intersecting
with the band truncates its last interval and assigns each prime once. -/
def bin (lower upper t : ℝ) (k : ℕ) : Finset ℕ :=
  let q := 1 + DownSpec.bandWidth t
  completePrimeBand (lower * q ^ k) (min upper (lower * q ^ (k + 1)))

def binLeft (lower t : ℝ) (k : ℕ) : ℝ :=
  lower * (1 + DownSpec.bandWidth t) ^ k

def retained (lower upper t : ℝ) (k : ℕ) : Prop :=
  let P := binLeft lower t k
  (bin lower upper t k).Nonempty ∧
    DownSpec.bandWidth t * P / (t ^ 2 * Real.log P) ≤ (bin lower upper t k).card

/-- All parameters at one member of an admissible sequence. Stage numbers
start at one, while the selected bin indices start at zero. -/
structure Stage where
  X : ℝ
  m : ℕ
  t : ℕ → ℝ
  b₁ : ℝ
  B₁ : ℝ
  b₂ : ℝ
  B : ℝ
  a : ℝ
  s₀ : ℕ

def Stage.ends (e : Stage) (i : ℕ) : ℝ × ℝ :=
  SchedSpec.endpoints e.b₁ e.B₁ e.b₂ e.B e.a e.X e.m e.t (i + 1)

def Stage.band (e : Stage) (i : ℕ) : Finset ℕ :=
  SchedSpec.band e.b₁ e.B₁ e.b₂ e.B e.a e.X e.m e.t i

def Stage.primes (e : Stage) (i k : ℕ) : Finset ℕ :=
  bin (e.ends i).1 (e.ends i).2 (e.t i) k

def Stage.left (e : Stage) (i k : ℕ) : ℝ :=
  binLeft (e.ends i).1 (e.t i) k

def Stage.good (e : Stage) (i k : ℕ) : Prop :=
  retained (e.ends i).1 (e.ends i).2 (e.t i) k

def Stage.heat (e : Stage) : ℝ := StartSpec.stageLength (e.t 0) / e.X

def Stage.degree (e : Stage) (i : ℕ) : ℕ := if i < e.m then 2 else e.s₀

def Stage.scale (e : Stage) (i : ℕ) (history : ℕ → ℕ) : ℝ :=
  e.X * ∏ j ∈ Finset.Ico 1 i, e.left j (history j)

def Stage.old (e : Stage) (i : ℕ) (history : ℕ → ℕ) :
    Option (Finset ℕ × (ℕ → ℝ)) :=
  if 1 < i then
    let S := e.primes (i - 1) (history (i - 1))
    some (S, harmonicLaw S)
  else none

def Stage.past (e : Stage) (i : ℕ) (history : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 i,
    primeDrawWeight (e.primes j (history j)) (harmonicLaw (e.primes j (history j))) 2 n

def Stage.future (e : Stage) (i : ℕ) (n : ℕ) : ℝ :=
  bandWeight (e.band 0) n * bandWeight (e.band 1) n *
    SchedSpec.productWeight e.band (Finset.Icc (i + 2) (e.m + 1)) n

def cutoffVector (Z : ℝ) (r : ArithmeticSequence) (D : ℕ → ℝ) :
    DownSpec.Representative := by
  classical
  exact fun y n => if y ∈ QuantSpec.locationRange Z (1 / 4) 6 then
    zeroExtend r n * (D n.toNat : ℂ) else 0

def Stage.vector (e : Stage) (i k : ℕ) (history : ℕ → ℕ) (r : ArithmeticSequence) :
    DownSpec.Representative :=
  cutoffVector (e.scale i history / e.left i k) r
    (fun n => e.past (i - 1) history n * e.future i n)

def correlation (θ : ℝ) (D : ℕ → ℝ) (r : ArithmeticSequence) (b : DownSpec.Representative) : ℂ :=
  DownSpec.pairing θ (fun n => D n.toNat) (fun _ => zeroExtend r) b

def sequenceStage (b₁ B₁ b₂ B a : ℝ) (s₀ : ℕ) (X : ℕ → ℝ) (m : ℕ → ℕ)
    (t : ℕ → ℕ → ℝ) (j : ℕ) : Stage :=
  ⟨X j, m j, t j, b₁, B₁, b₂, B, a, s₀⟩

def badMass (lower upper t : ℝ) : ℝ := by
  classical
  exact harmonicMass ((completePrimeBand lower upper).filter fun p =>
    ¬ ∃ k, retained lower upper t k ∧ p ∈ bin lower upper t k)

def lossStatement : Prop :=
  ∀ b₁ B₁ b₂ B a : ℝ, SchedSpec.fixedExponents b₁ B₁ b₂ B a →
  ∃ C > (0 : ℝ), ∀ X H m t, SchedSpec.scheduledAlong X H m t →
    ∀ᶠ j in atTop, ∀ i : ℕ, 1 ≤ i → i ≤ m j →
      let e := sequenceStage b₁ B₁ b₂ B a 2 X m t j
      badMass (e.ends i).1 (e.ends i).2 (e.t i) ≤
        C / (e.t i) ^ 2 * harmonicMass (e.band (i + 1))

def selectStatement.{u,v} : Prop :=
  ∀ b₁ B₁ b₂ B a : ℝ, SchedSpec.fixedExponents b₁ B₁ b₂ B a →
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
  ∀ X H m t, SchedSpec.scheduledAlong X H m t →
    ∀ᶠ j in atTop, ∀ i : ℕ, 1 ≤ i → i ≤ m j →
    ∀ history : ℕ → ℕ,
      let e := sequenceStage b₁ B₁ b₂ B a 2 X m t j
      (∀ l ∈ Finset.Ico 1 i, e.good l (history l)) →
      ∀ (r : ArithmeticSequence) (b : DownSpec.Representative), OneBounded r →
      DownSpec.isUnitTest F e.heat (e.scale i history) 1 1 (1 / 2) 4 b →
      (e.t i) ^ (-1 / 100 : ℝ) ≤
        ‖correlation e.heat (fun n => e.past i history n * bandWeight (e.band (i + 1)) n *
          e.future i n) r b‖ →
      ∃ k, e.good i k ∧ (e.t i) ^ (-1 / 100 : ℝ) / 2 ≤
        ‖correlation e.heat (fun n => e.past i history n *
          primeDrawWeight (e.primes i k) (harmonicLaw (e.primes i k)) 1 n *
          e.future i n) r b‖

def scaleStatement : Prop :=
  ∀ b₁ B₁ b₂ B a : ℝ, SchedSpec.fixedExponents b₁ B₁ b₂ B a →
  ∀ X H m t, SchedSpec.scheduledAlong X H m t →
  ∀ (i k : ℕ → ℕ) (history : ℕ → ℕ → ℕ),
    let e := sequenceStage b₁ B₁ b₂ B a 2 X m t
    (∀ᶠ j in atTop, 1 ≤ i j ∧ i j ≤ m j ∧ (e j).good (i j) (k j) ∧
      ∀ l ∈ Finset.Ico 1 (i j), (e j).good l (history j l)) →
    let T := fun j => t j (i j)
    let Y := fun j => (e j).scale (i j) (history j)
    let h := fun j => (e j).heat * Y j
    let P := fun j => (e j).left (i j) (k j)
    let S := fun j => (e j).primes (i j) (k j)
    QuantSpec.LocalScale atTop T h P X S (fun j => harmonicLaw (S j)) ∧
    (∀ᶠ j in atTop, 0 < (e j).heat ∧ (e j).heat ≤ 1 ∧
      P j ≤ Real.log (X j) ^ (1 / 10 : ℝ) ∧ DownSpec.bandLaw (T j) (P j) (S j)
        (harmonicLaw (S j))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, 0 < Y j ∧
      X j * Real.log (X j) ^ (-C) ≤ Y j ∧ Y j ≤ X j * Real.log (X j) ^ C) ∧
    QuantSpec.PreviousPrimeBand (atTop ⊓ 𝓟 {j | 1 < i j}) T h
      (fun j => (e j).left (i j - 1) (history j (i j - 1)))
      (fun j => (e j).primes (i j - 1) (history j (i j - 1)))
      (fun j => harmonicLaw ((e j).primes (i j - 1) (history j (i j - 1))))

/-- Length bounds use the same fixed range as the location averages. -/
def fullWindowStatement : Prop :=
  ∀ (θ Y P A B : ℝ), 0 < θ → 0 < Y → 0 < P →
    ∀ l : ℕ, 1 ≤ l →
      ∀ y ∈ QuantSpec.locationRange (DownSpec.levelScale Y P l) A B,
        let V := (DownSpec.window θ y).length
        V = θ * y ∧ A * (θ * Y * P ^ (l - 1)) ≤ V ∧ V ≤ B * (θ * Y * P ^ (l - 1))

/-- The long second moment main term is the expected gcd of two
independently drawn divisors, each formed using two ordered prime labels. -/
def secondMain (S : Finset ℕ) (ν : ℕ → ℝ) : ℝ :=
  let pairs := Fintype.piFinset fun _ : Fin 2 => S
  ∑ p ∈ pairs, ∑ q ∈ pairs,
    (∏ j, ν (p j)) * (∏ j, ν (q j)) *
      (Nat.gcd (∏ j, p j) (∏ j, q j) : ℝ)

def earlyCostStatement : Prop :=
  ∀ b₁ B₁ b₂ B a : ℝ, SchedSpec.fixedExponents b₁ B₁ b₂ B a →
  ∀ X H m t, SchedSpec.scheduledAlong X H m t →
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ i : ℕ, 1 ≤ i → i ≤ m j →
    ∀ history : ℕ → ℕ,
      let e := sequenceStage b₁ B₁ b₂ B a 2 X m t j
      (∀ l ∈ Finset.Ico 1 i, e.good l (history l)) →
      (∑ l ∈ Finset.Ico 1 (i - 1),
        Real.log (secondMain (e.primes l (history l)) (harmonicLaw (e.primes l (history l))))) ≤
        ε * Real.log (e.t i)

/-- Exact finite interval error for the second moment of two independent draws. -/
def secondMomentStatement : Prop :=
  ∃ C > (0 : ℝ), ∀ P S ν, 1 ≤ P → QuantSpec.PrimeBandLaw P S ν →
    secondMain S ν ≤ C * (1 + P / (S.card : ℝ)) ^ 4 ∧
    ∀ J : ShortInterval, 0 ≤ J.v → 0 < J.length →
      |WeightMomSpec.longMean J (fun n => primeDrawWeight S ν 2 n ^ 2) - secondMain S ν| ≤
        (2 * P) ^ 4 / J.length

def normStatement : Prop :=
  ∀ b₁ B₁ b₂ B a : ℝ, SchedSpec.fixedExponents b₁ B₁ b₂ B a →
  ∀ X H m t, SchedSpec.scheduledAlong X H m t →
    ∀ᶠ j in atTop, ∀ i : ℕ, 1 ≤ i → i ≤ m j →
    ∀ k history,
      let e := sequenceStage b₁ B₁ b₂ B a 2 X m t j
      e.good i k → (∀ l ∈ Finset.Ico 1 i, e.good l (history l)) →
      ∀ (r : ArithmeticSequence), OneBounded r →
      let W := fun n : ℤ => QuantSpec.previousWeight (e.old i history) n.toNat
      let f := e.vector i k history r
      DownSpec.finiteNorm e.heat W f ∧ DownSpec.sampleNorm e.heat W f ≤ (e.t i) ^ (1 / 100 : ℝ)

/-- A version of the change of variables with an explicit support bound.
The two weights outside the current band can be any weights invariant
under multiplication by the current prime labels. -/
def dilationStatement : Prop :=
  ∀ (θ Y P u R : ℝ) (S : Finset ℕ) (ν : ℕ → ℝ) (r α : ArithmeticSequence)
    (W D : ℕ → ℝ) (l : ℕ) (b : DownSpec.Representative),
    0 < θ → 0 < Y → 0 < P → 0 ≤ u → 1 ≤ l → (1 + u) ^ l ≤ 2 →
    (∀ p ∈ S, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ (1 + u) * P ∧ (p : ℝ) ≤ R) →
    DilSpec.ExactPrimeDilations R r α →
    (∀ p ∈ S, ∀ n, W (p * n) = W n ∧ D (p * n) = D n) →
    DownSpec.measurableRepresentative b →
    (∀ y > 0, ∀ n ∈ (DownSpec.window θ y).integers, ‖b y n‖ ≤ 1) →
    DownSpec.supportedOn θ b (QuantSpec.locationRange (DownSpec.levelScale Y P l) (1 / 2) 4) →
    DownSpec.pairing θ (fun n => W n.toNat) (cutoffVector (Y / P) r D)
        (((DownSpec.down S ν α : DownSpec.Representative → DownSpec.Representative)^[l]) b) =
      correlation θ (fun n => W n * D n * primeDrawWeight S ν l n) r b

def exactStageStatement.{u,v} : Prop :=
  ∀ b₁ B₁ b₂ B a : ℝ, SchedSpec.fixedExponents b₁ B₁ b₂ B a →
  ∀ s₀ : ℕ, 2 ≤ s₀ →
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
  ∀ X H m t, SchedSpec.scheduledAlong X H m t →
    ∀ᶠ j in atTop, ∀ i : ℕ, 1 ≤ i → i ≤ m j →
    ∀ k history,
      let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t j
      e.good i k → (∀ v ∈ Finset.Ico 1 i, e.good v (history v)) →
      ∀ (r α : ArithmeticSequence), DilSpec.DilationHypotheses B (X j) r α →
      ∀ l : ℕ, l = 1 ∨ l = e.degree i → ∀ b : DownSpec.Representative,
      DownSpec.isUnitTest F e.heat (e.scale i history) (e.left i k) l (1 / 2) 4 b →
      let S := e.primes i k
      DownSpec.pairing e.heat (fun n => QuantSpec.previousWeight (e.old i history) n.toNat)
        (e.vector i k history r)
        (((DownSpec.down S (harmonicLaw S) α : DownSpec.Representative → DownSpec.Representative)^[l]) b) =
        correlation e.heat (fun n => e.past i history n *
          primeDrawWeight S (harmonicLaw S) l n * e.future i n) r b

end
end LocalUniformity.BinStepSpec
