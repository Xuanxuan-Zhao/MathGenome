import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRows
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdealSizes

namespace OrdinaryV89.SexticPowerfulRows.Spec

open LocalUniformity.Eisenstein LocalUniformity.Eisenstein.CompletedSpec Classical

noncomputable section

def Powerful (t : NonzeroIdeal) : Prop :=
  ∀ P, idealValuation P t ≠ 1

abbrev Factors := Integerˣ × NonzeroIdeal × NonzeroIdeal × NonzeroIdeal

/-- The unit and the three ideal factors are determined by the element and its prime exponents. -/
def RowSplit (S : Set (Ideal Integer)) (f I : NonzeroIdeal) (k : Integer)
    (a : Factors) : Prop :=
  let (u,t,d,m) := a
  k = (u : Integer) * normalizedGenerator t * normalizedGenerator d * normalizedGenerator m ∧
  ∀ P,
    let e := idealValuation P I
    let exceptional := P ∈ S ∨ f.val ≤ P
    idealValuation P t = (if 2 ≤ e then e else 0) ∧
    idealValuation P d = (if e = 1 ∧ exceptional then 1 else 0) ∧
    idealValuation P m = (if e = 1 ∧ ¬ exceptional then 1 else 0)

def rowSplitType := Set (Ideal Integer) → NonzeroIdeal → NonzeroIdeal → Integer → Factors → Prop
def rowSplitValue : rowSplitType := RowSplit

def decomposition : Prop :=
  ∀ S f (k : NonzeroElement) (I : NonzeroIdeal), I.val = principal k.val →
    ∃! a : Factors, RowSplit S f I k.val a

def splitProperties : Prop :=
  ∀ S f (k : NonzeroElement) (I : NonzeroIdeal) (a : Factors),
    (∀ P ∈ S, P ≠ ⊥ ∧ P.IsPrime) →
    I.val = principal k.val → RowSplit S f I k.val a →
    let (_,t,d,m) := a
    Powerful t ∧ CoeffSpec.Squarefree d ∧ CoeffSpec.Squarefree m ∧ IsGood S m.val ∧
    t.val ⊔ d.val = ⊤ ∧ t.val ⊔ m.val = ⊤ ∧ d.val ⊔ m.val = ⊤ ∧
    f.val ⊔ m.val = ⊤ ∧
    (idealNorm t : ℝ) * idealNorm d * idealNorm m = normSquared (embedding k.val)

def blockBound : Prop :=
  ∀ S f H (k : SexticRows.Spec.rowIndexValue H) (I : NonzeroIdeal) (a : Factors) J M,
    I.val = principal k.val.val → RowSplit S f I k.val.val a →
    1 ≤ J → InDyadicBand J (idealNorm a.2.1 : ℝ) →
    1 ≤ M → InDyadicBand M (idealNorm a.2.2.2 : ℝ) → M ≤ H / J

def powerfulRepresentation : Prop :=
  ∀ t, Powerful t ↔ ∃! a : NonzeroIdeal × NonzeroIdeal,
    CoeffSpec.Squarefree a.2 ∧ t.val = a.1.val ^ 2 * a.2.val ^ 3

def powerfulBand (J : ℝ) : Set NonzeroIdeal :=
  {t | Powerful t ∧ InDyadicBand J (idealNorm t : ℝ)}

def powerfulCount : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J →
    (powerfulBand J).Finite ∧ (Nat.card (powerfulBand J) : ℝ) ≤ C * Real.sqrt J

/-- All possible exceptional squarefree factors, independent of the rows or columns. -/
def exceptionalDivisors (S : Set (Ideal Integer)) (f : NonzeroIdeal) :
    Set NonzeroIdeal :=
  {d | CoeffSpec.Squarefree d ∧
    ∀ P, idealValuation P d ≠ 0 → P ∈ S ∨ f.val ≤ P}

def exceptionalCount : Prop :=
  ∀ moduli S, ValidExclusions moduli S → ∀ f,
    (exceptionalDivisors S f).Finite ∧
    Nat.card (exceptionalDivisors S f) ≤ 2 ^ Nat.card S * idealDivisorCount f ∧
    ∀ d ∈ exceptionalDivisors S f, d.val ∣ f.val * ∏ᶠ P : S, P.val

def rowExceptional : Prop :=
  ∀ S f I k a, RowSplit S f I k a → a.2.2.1 ∈ exceptionalDivisors S f

def smallExceptionalCount : Prop :=
  ∀ moduli S, ValidExclusions moduli S → ∀ (ratios : CompactRatios) hUpper (ε : ℝ),
    0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (f : CompletedSpec.SquarefreeGoodIdeal S) D R F H,
      SexticRows.Spec.rangeValue ratios hUpper f D R F H → F < D ^ (1 / 100 : ℝ) →
      (Nat.card (exceptionalDivisors S f.val.val) : ℝ) ≤ C * D ^ ε

def smallGroupCount : Prop :=
  ∀ moduli S, ValidExclusions moduli S → ∀ (ratios : CompactRatios) hUpper (ε : ℝ),
    0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (f : CompletedSpec.SquarefreeGoodIdeal S) D R F H J,
      SexticRows.Spec.rangeValue ratios hUpper f D R F H → F < D ^ (1 / 100 : ℝ) →
      1 ≤ J →
      (Nat.card (Integerˣ × powerfulBand J × exceptionalDivisors S f.val.val) : ℝ)
        ≤ C * D ^ ε * Real.sqrt J

abbrev Group := ℕ × ℕ × Integerˣ × NonzeroIdeal × NonzeroIdeal

def InGroup (S : Set (Ideal Integer)) (f : NonzeroIdeal)
    (k : NonzeroElement) (g : Group) : Prop :=
  let (j,b,u,t,d) := g
  ∃ I : NonzeroIdeal, I.val = principal k.val ∧ ∃ m : NonzeroIdeal,
    RowSplit S f I k.val (u,t,d,m) ∧
    InDyadicBand (2 ^ j) (idealNorm t : ℝ) ∧ InDyadicBand (2 ^ b) (idealNorm m : ℝ)

def partition : Prop :=
  ∀ S f k, ∃! g : Group, InGroup S f k g

def partitionMass : Prop :=
  ∀ S f H (c : SexticRows.Spec.rowIndexValue H → ℂ),
    SexticRows.Spec.coefficientBoundValue H c →
    (∑' g : Group, ∑' k : {k : SexticRows.Spec.rowIndexValue H // InGroup S f k.val g},
      ‖c k.val‖ ^ 2) ≤ 1

end

end OrdinaryV89.SexticPowerfulRows.Spec
