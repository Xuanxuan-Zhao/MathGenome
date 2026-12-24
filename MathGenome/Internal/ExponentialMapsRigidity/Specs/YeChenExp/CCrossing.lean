import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Specs.YeChenExp.CCrossing

open CPuzzleDef CHeightDef CWidthDef CLossDef

/-- A family of orbit segments using either affine width convention. -/
structure CrossingFamily where
  relative : Bool
  c : ℕ → ℂ
  Γ : ℕ → Set ℂ
  x : ℕ → ℂ
  q : ℕ → ℕ
  m : ℕ → ℕ

def CrossingFamily.first (s : CrossingFamily) : ℕ := if s.relative then 1 else 0

def CrossingFamily.width (s : CrossingFamily) (n : ℕ) : ℕ → ℝ :=
  if s.relative then relativeWidth (s.c n) (s.Γ n) (s.x n) (s.q n) (s.m n)
  else additiveWidth (s.c n) (s.Γ n) (s.x n) (s.q n) (s.m n)

def CrossingFamily.height (s : CrossingFamily) (n i : ℕ) : ℝ :=
  (lagHeight (s.c n) (s.Γ n) (s.x n) (s.q n) (s.m n) i).toReal

def CrossingFamily.AdmissibleAt (s : CrossingFamily) (n : ℕ) : Prop :=
  PuzzleBoundary (s.c n) (s.Γ n) ∧
  PuzzleAdmissible (s.c n) (s.Γ n) (s.x n) (s.q n) (s.m n) ∧
  (s.relative = true →
    0 ∈ lagPiece (s.c n) (s.Γ n) (s.x n) (s.q n) (s.m n) 0 ∧
    lagPoint (s.c n) (s.x n) (s.q n) 0 ≠ 0)

/-- The input lags bracket the band strictly. Smallness holds at the
step lags in [p,b), covering both the entering and the leaving step. -/
def CrossingFamily.Brackets (s : CrossingFamily) (n p b : ℕ) (e c₁ c₂ : ℝ) : Prop :=
  0 < e ∧ s.first ≤ p ∧ p < b ∧ b ≤ s.q n ∧
  c₂ * e < s.width n p ∧ s.width n b < c₁ * e

def CrossingFamily.Crosses (s : CrossingFamily) (F : Filter ℕ) (p b : ℕ → ℕ)
    (e : ℕ → ℝ) (c₁ c₂ : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, ∀ i ∈ Finset.Ico (p n) (b n),
    |s.width n (i + 1) / s.width n i - 1| < ε) ∧
  ∃ a l : ℕ → ℕ,
    (∀ᶠ n in F, p n < a n ∧ a n ≤ l n ∧ l n < b n ∧
      ∀ i, (s.first ≤ i ∧ i < s.q n ∧ c₁ * e n ≤ s.width n i ∧
        s.width n i ≤ c₂ * e n) ↔ i ∈ Finset.Icc (a n) (l n)) ∧
    Tendsto (fun n => s.width n (a n) / e n) F (𝓝 c₂) ∧
    Tendsto (fun n => s.width n (l n + 1) / e n) F (𝓝 c₁) ∧
    Tendsto (fun n => ∑ i ∈ Finset.Icc (a n) (l n), (s.height n i) ^ 2)
      F (𝓝 (6 * Real.log (c₂ / c₁)))

def width_crossing_of_small_heights_type : Prop :=
  ∀ (F : Filter ℕ) (s : CrossingFamily) (p b : ℕ → ℕ) (e : ℕ → ℝ) (c₁ c₂ : ℝ),
    0 < c₁ → c₁ < c₂ →
    (∀ᶠ n in F, s.AdmissibleAt n ∧ s.Brackets n (p n) (b n) (e n) c₁ c₂) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, ∀ i ∈ Finset.Ico (p n) (b n), s.height n i ≤ ε) →
    s.Crosses F p b e c₁ c₂

def width_crossing_of_small_radii_type : Prop :=
  ∀ (F : Filter ℕ) (s : CrossingFamily) (p b : ℕ → ℕ) (e r : ℕ → ℝ) (c₁ c₂ : ℝ),
    0 < c₁ → c₁ < c₂ →
    (∀ᶠ n in F, s.AdmissibleAt n ∧ s.Brackets n (p n) (b n) (e n) c₁ c₂ ∧
      0 < r n ∧ ∀ i ∈ Finset.Ico (p n) (b n),
        PuzzlePieceDefined (s.c n) (s.Γ n) (s.m n + i) 0 ∧
        r n ≤ ‖lagPoint (s.c n) (s.x n) (s.q n) i‖) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, ∀ i ∈ Finset.Ico (p n) (b n),
      centralRadius (s.c n) (s.Γ n) (s.m n + i) / r n ≤ ε) →
    s.Crosses F p b e c₁ c₂

/-- An explicit O(e) bound at the preceding lag, provided the preceding
width is defined. In the relative chart this requires a ≥ 2. -/
def width_preceding_le_type : Prop :=
  ∀ (s : CrossingFamily) (n a : ℕ) (M e c₂ : ℝ),
    s.AdmissibleAt n → 1 ≤ a → s.first ≤ a - 1 → a ≤ s.q n →
    s.height n (a - 1) ≤ M → s.width n a ≤ c₂ * e →
    s.width n (a - 1) ≤ s.width n a / B M ∧
      s.width n (a - 1) ≤ (c₂ / B M) * e

end Specs.YeChenExp.CCrossing
