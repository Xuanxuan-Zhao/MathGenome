import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_02

namespace PC2D1.FND05.DigitObstructions
open MetricNames RationalCodes Enumeration Filter Topology
noncomputable section

def partialDecimal (d : Name) : ℕ → ℚ
  | 0 => 0
  | n+1 => partialDecimal d n + (d n : ℚ) / 10^(n+1)

def Decimal (d : Name) (x : ℝ) : Prop :=
  (∀ i, d i < 10) ∧ Tendsto (fun n => (partialDecimal d n : ℝ)) atTop (𝓝 x)

def codingSpec : Prop :=
  ∃ (p q : ℕ → ℕ → Name) (x : ℕ → ℕ → ℝ),
    Primrec (fun a : ℕ × ℕ × ℕ => p a.1 a.2.1 a.2.2) ∧
    Primrec (fun a : ℕ × ℕ × ℕ => q a.1 a.2.1 a.2.2) ∧
    (∀ e i, Valid center (p e i) (x e i) ∧ Valid center (q e i) (-x e i) ∧
      (x e i = 0 ↔ i ∉ W e) ∧ (0 ≤ x e i ↔ i ∉ W e) ∧ (-x e i ≤ 0 ↔ i ∉ W e)) ∧
    ¬ CE {e | x e e = 0} ∧ ¬ CE {e | 0 ≤ x e e} ∧ ¬ CE {e | -x e e ≤ 0}

def Agrees (p q : Name) (n : ℕ) := ∀ i < n, p i = q i

/-- A semidecision's accepting runs depend on finitely many entries. -/
def OpenTest (P : ℝ → Prop) : Prop :=
  ∃ T : Name → Prop, (∀ x p, Valid center p x → (T p ↔ P x)) ∧
    ∀ p, T p → ∃ n, ∀ q, Agrees p q n → T q

def testsSpec : Prop :=
  ¬ OpenTest (· = 0) ∧ ¬ OpenTest (0 ≤ ·) ∧ ¬ OpenTest (· ≤ 0)

/-- Only the first output coordinate must be locally fixed on the promised domain. -/
def obstructionSpec : Prop :=
  ¬ ∃ F : Name → Name,
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ p, Valid center p x → Decimal (F p) x) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ p, Valid center p x →
      ∃ n, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ q, Valid center q y →
        Agrees p q n → F p 0 = F q 0

/-- Uniform online computation with rational state coded by a natural number. -/
def reverseSpec : Prop :=
  ∃ step : ℕ × ℕ × ℕ → ℕ, Primrec step ∧
    ∀ d x, Decimal d x →
      let r : Name := Nat.rec (motive := fun _ => ℕ) (code 0) (fun n a => step (n,d n,a))
      (∀ n, r n = code (partialDecimal d n)) ∧
      (∀ n, 0 ≤ x - center (r n) ∧ x - center (r n) ≤ (10 ^ n : ℝ)⁻¹) ∧
      Valid center (fun n => r (n+1)) x
end
end PC2D1.FND05.DigitObstructions
