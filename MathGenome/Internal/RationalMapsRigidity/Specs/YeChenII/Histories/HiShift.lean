import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.History

noncomputable section

namespace YeChenII.HiShiftSpec

open Set Filter DiskSpec CoverdefsSpec RatdefsSpec HistorySpec
open scoped Topology

/-- Uniform continuity of the radius ratio in units of the radius at the center. -/
def coveringRadius_ratioNear_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y : S,
      sphericalDist x y < δ * coveringRadius U x →
      y ∈ U ∧ |coveringRadius U y / coveringRadius U x - 1| < ε

/-- The family and points may vary along a filter with common thickness constants. -/
def coveringRadius_ratio_tendsto_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∀ (U : ι → Set S) (x y : ι → S),
      (∀ᶠ n in l, U n ∈ 𝒰 ∧ x n ∈ U n) →
      Tendsto (fun n => sphericalDist (x n) (y n) / coveringRadius (U n) (x n)) l (𝓝 0) →
      Tendsto (fun n => coveringRadius (U n) (y n) / coveringRadius (U n) (x n)) l (𝓝 1)

abbrev shiftedHistoryMark_type := {d N : ℕ} → {f : Rat d} → {U : ℕ → Set S} →
  BackwardHistory f U N → (u : ℕ) → u ≤ N → Fin (N - u + 1) → S

/-- Move the marks back by `u` while keeping each level at its original index. -/
def shiftedHistoryMark : shiftedHistoryMark_type := fun {_ _ _ _} h u hu i =>
  h.mark ⟨i.val + u, by have := i.isLt; omega⟩

abbrev shiftedHistoryWidth_type := {d N : ℕ} → {f : Rat d} → {U : ℕ → Set S} →
  BackwardHistory f U N → (u : ℕ) → u ≤ N → Fin (N - u + 1) → ℝ

/-- The width of the shifted mark in the units of the old endpoint. -/
def shiftedHistoryWidth : shiftedHistoryWidth_type := fun {_ _ _ U} h u hu i =>
  let j : Fin _ := ⟨i.val + u, by have := i.isLt; omega⟩
  coveringRadius (U i.val) (shiftedHistoryMark h u hu i) / historyRadius h j *
    historyWidth h j

def shiftedHistory_exists_type : Prop :=
  ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S} (h : BackwardHistory f U N)
    (u : ℕ) (hu : u ≤ N),
    ∃ h' : BackwardHistory f U (N - u), h'.mark = shiftedHistoryMark h u hu

def shiftedHistoryWidth_eq_type : Prop :=
  ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S} (h : BackwardHistory f U N)
    (u : ℕ) (hu : u ≤ N) (h' : BackwardHistory f U (N - u)),
    h'.mark = shiftedHistoryMark h u hu →
    let j : Fin (N + 1) := ⟨u, by omega⟩
    historyWidth h j ≠ 0 →
    ∀ i, shiftedHistoryWidth h u hu i = historyWidth h' i / historyInverseScale h j ∧
      historyWidth h' i = historyInverseScale h j * shiftedHistoryWidth h u hu i

/-- This monotonicity requires neither clearance nor a small return. -/
def shiftedHistoryWidth_antitone_type : Prop :=
  ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S} (h : BackwardHistory f U N)
    (u : ℕ) (hu : u ≤ N), Antitone (shiftedHistoryWidth h u hu)

/-- A uniform relative return bound implies clearance with the same late data.
It also gives the shifted lower width ratio with a uniform constant. -/
def shiftedHistory_clearance_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∀ (η ε : ℝ), 0 < η → 0 < ε →
    ∃ δ > (0 : ℝ), ∃ β ∈ Ioo (0 : ℝ) 1,
      ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N)
        (m : HistoryCutoffs f) (s : HistoryUnits f),
        range U ⊆ 𝒰 → HasHistoryClearance h η ε m s →
        ∀ (u : ℕ) (hu : u ≤ N) (h' : BackwardHistory f U (N - u)),
          h'.mark = shiftedHistoryMark h u hu →
          historyDistance h (⟨u, by omega⟩ : Fin (N + 1)) < δ * historyRadius h 0 →
          HasHistoryClearance h' (η / 2) ε m s ∧
            (∀ i, 0 < historyWidth h' i) ∧
            ∀ i : Fin (N - u), β ≤ historyWidth h' i.succ / historyWidth h' i.castSucc

/-- Radius comparison for nested levels, including the case of equal indices. -/
def history_nestedRadiusComparison_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∃ ξ₀ > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ ξ ∈ Ioc (0 : ℝ) ξ₀, ∀ C ≥ (0 : ℝ), ∃ α₀ > (0 : ℝ),
        ∀ α ∈ Ioc (0 : ℝ) α₀,
          ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S} (h : BackwardHistory f U N),
            range U ⊆ 𝒰 →
            ∀ (i j : Fin (N + 1)), i ≤ j → ∀ y ∈ U i.val, ∀ z : S,
              z ∈ sphericalDisk y (ξ * coveringRadius (U i.val) y) →
              sphericalDist z (h.mark j) ≤ C * α * historyRadius h j →
              sphericalDist y (h.mark j) ≤ 2 * ξ * coveringRadius (U i.val) y ∧
              coveringRadius (U i.val) (h.mark j) ≤ K * coveringRadius (U i.val) y ∧
              coveringRadius (U i.val) y ≤ K * coveringRadius (U i.val) (h.mark j)

end YeChenII.HiShiftSpec
