import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergyDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHistoryDef

noncomputable section

namespace Specs.YeChenExp.CCount

open CPuzzleDef CHeightDef CEnergyDef CHistoryDef

/-- Active lags in the closed counting interval. Each lag has its own entry. -/
abbrev activeIntervalLags_type := ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → ℕ → Finset ℕ

open scoped Classical in
def activeIntervalLags : activeIntervalLags_type := fun c Γ x q m lo hi =>
  (Finset.Icc lo hi).filter (fun t => 0 ∈ lagPiece c Γ x q m t)

abbrev ScaledShortIntervalMultiplicityBound_type :=
  ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → ℝ → Prop

open scoped Classical in
/-- The short-interval bound with a given positive disk factor and a scale at each lag. -/
def ScaledShortIntervalMultiplicityBound : ScaledShortIntervalMultiplicityBound_type :=
  fun c Γ x q m lo hi η K ρ M =>
    ∀ lo' hi' : ℕ, lo ≤ lo' → lo' ≤ hi' → hi' ≤ hi →
      (hi' : ℝ) ≤ (1 + η) * (lo' : ℝ) →
      ∀ (z : ℂ) (s : ℝ), 0 < s →
        (((activeIntervalLags c Γ x q m lo' hi').filter fun t =>
          ‖lagPoint c x q t - z‖ ≤ K * s ∧ s ≤ ρ t ∧ ρ t ≤ 2 * s).card : ℝ) ≤ M

def lagRadius_pos_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m t : ℕ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → t ≤ q →
    0 < lagRadius c Γ x q m t

def shortIntervalMultiplicityBound_mono_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m lo hi lo' hi' : ℕ} {η M : ℝ},
    lo ≤ lo' → hi' ≤ hi →
    ShortIntervalMultiplicityBound c Γ x q m lo hi η M →
    ShortIntervalMultiplicityBound c Γ x q m lo' hi' η M

def shortIntervalMultiplicityBound_iff_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m lo hi : ℕ} {η M : ℝ},
    1 ≤ lo → 0 ≤ M →
    (ShortIntervalMultiplicityBound c Γ x q m lo hi η M ↔
      (shortIntervalMultiplicity η 0 (activeIntervalLags c Γ x q m lo hi)
        (lagPoint c x q) (lagRadius c Γ x q m) : ℝ) ≤ M)

def activeIntervalMultiplicity_empty_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m lo hi : ℕ} {η : ℝ},
    activeIntervalLags c Γ x q m lo hi = ∅ →
    shortIntervalMultiplicity η 0 (activeIntervalLags c Γ x q m lo hi)
      (lagPoint c x q) (lagRadius c Γ x q m) = 0

def shortIntervalMultiplicityBound_of_disjoint_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m lo hi : ℕ} {d : ℝ},
    0 < d →
    (↑(activeIntervalLags c Γ x q m lo hi) : Set ℕ).PairwiseDisjoint
      (fun t => Base.disk (lagPoint c x q t) (d * lagRadius c Γ x q m t)) →
    ∀ η : ℝ, ShortIntervalMultiplicityBound c Γ x q m lo hi η (((10 + d) / d) ^ 2)

def scaledShortIntervalMultiplicityBound_standard_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m lo hi : ℕ) (η M : ℝ),
    ScaledShortIntervalMultiplicityBound c Γ x q m lo hi η 10 (lagRadius c Γ x q m) M ↔
      ShortIntervalMultiplicityBound c Γ x q m lo hi η M

/-- The loss in the bound depends only on the two disk factors and the scale comparison. -/
def scaledShortIntervalMultiplicityBound_change_type : Prop :=
  ∀ (K K' α β : ℝ), 0 < K → 0 < K' → 0 < α → 0 < β →
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m lo hi : ℕ} {η M : ℝ} {ρ ρ' : ℕ → ℝ},
        0 ≤ M →
        (∀ t ∈ activeIntervalLags c Γ x q m lo hi, α * ρ' t ≤ ρ t ∧ ρ t ≤ β * ρ' t) →
        ScaledShortIntervalMultiplicityBound c Γ x q m lo hi η K ρ M →
        ScaledShortIntervalMultiplicityBound c Γ x q m lo hi η K' ρ' ((N : ℝ) * M)

end Specs.YeChenExp.CCount
