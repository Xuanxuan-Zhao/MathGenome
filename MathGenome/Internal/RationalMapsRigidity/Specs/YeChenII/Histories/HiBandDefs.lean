import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.History
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Green
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs

noncomputable section

open Filter
open scoped Topology

namespace YeChenII.HiBandSpec

open DiskSpec (S sphericalDisk sphericalDist)
open CoverdefsSpec (IsUniformlyThick)
open RatdefsSpec (Rat ratIterate)
open HistorySpec (BackwardHistory HistoryCriticalPoint HistoryCutoffs HistoryUnits
  HasHistoryClearance IsHistoryInverseBranch historyRadius historyWidth)
open GreenSpec (sphereGreen)

abbrev historyBandScale_type := ℝ → ℕ → ℝ

/-- The dyadic grid with initial scale `e₀`. -/
def historyBandScale : historyBandScale_type := fun e₀ k => e₀ / (2 : ℝ) ^ k

abbrev IsCompleteHistoryBand_type := {d N : ℕ} → {f : Rat d} → {U : ℕ → Set S} →
  BackwardHistory f U N → ℝ → ℝ → ℕ → Fin (N + 1) → Fin (N + 1) → Prop

/-- The terminal width crosses the lower threshold of the grid band. The endpoints
are the last crossing of the upper threshold and the first subsequent crossing
of the lower threshold, respectively. -/
def IsCompleteHistoryBand : IsCompleteHistoryBand_type := fun {_ N _ _} h A e₀ k a l =>
  let e := historyBandScale e₀ k
  2 < A ∧ historyRadius h 0 / 2 ≤ e₀ ∧ e₀ ≤ historyRadius h 0 ∧
    historyWidth h (Fin.last N) ≤ e / A ∧
    IsGreatest {i | e ≤ historyWidth h i} a ∧
    IsLeast {i | a < i ∧ historyWidth h i ≤ e / A} l

abbrev historyBandWidth_type := HistorySpec.historyQuantity_type

/-- The width `E` at the initial time of the band. -/
def historyBandWidth : historyBandWidth_type := @historyWidth

abbrev HistoryBandHasConstantStatus_type := {d N : ℕ} → {f : Rat d} →
  HistoryCutoffs f → Fin (N + 1) → Fin (N + 1) → Prop

/-- Each label is either early throughout the closed band interval or late throughout. -/
def HistoryBandHasConstantStatus : HistoryBandHasConstantStatus_type := fun m a l =>
  ∀ c, (∀ i, a ≤ i → i ≤ l → (i.val : ℕ∞) < m c) ∨
    (∀ i, a ≤ i → i ≤ l → m c ≤ (i.val : ℕ∞))

abbrev historyBandGreenValues_type := {d N : ℕ} → {f : Rat d} → {U : ℕ → Set S} →
  BackwardHistory f U N → HistoryCutoffs f → Fin (N + 1) → Fin (N + 1) → Set ℝ

/-- The Green heights in the initial level, at all subsequent marks through the
last endpoint, with poles at the labels late at the relevant time. -/
def historyBandGreenValues : historyBandGreenValues_type := fun {_ _ f U} h m a l =>
  {v | ∃ (i : Fin _) (c : HistoryCriticalPoint f),
    a < i ∧ i ≤ l ∧ m c ≤ (i.val : ℕ∞) ∧
      v = sphereGreen (U a.val) c.val (h.mark i)}

abbrev historyBandGreenHeight_type := {d N : ℕ} → {f : Rat d} → {U : ℕ → Set S} →
  BackwardHistory f U N → HistoryCutoffs f → Fin (N + 1) → Fin (N + 1) → ℝ

/-- The supremum is the maximum on the nonempty finite set of heights.
When there are no heights, the band height is zero. -/
def historyBandGreenHeight : historyBandGreenHeight_type := by
  classical
  exact fun h m a l =>
    let V := historyBandGreenValues h m a l
    if V.Nonempty then sSup V else 0

abbrev HasHistoryBandRepetition_type := {d N : ℕ} → {f : Rat d} → {U : ℕ → Set S} →
  BackwardHistory f U N → Fin (N + 1) → Fin (N + 1) → ℝ → ℝ → ℝ → ℝ → Prop

/-- Repetition of the actual inverse branches at band scale `e`. The local
inverse disks have radii `κ * w_i`, and the test disk has radius `κ₀ * e`. -/
def HasHistoryBandRepetition : HasHistoryBandRepetition_type :=
  fun {_ N f _} h a l e κ κ₀ τ =>
    let B := sphericalDisk (h.mark 0) (κ₀ * e)
    let BInv := fun i => sphericalDisk (h.mark 0) (κ * historyWidth h i)
    0 < κ₀ ∧ 0 < τ ∧
    ∃ (L D : Fin (N + 1)) (I : Fin (N + 1) → S → S),
      a < L ∧ 0 < D.val ∧ L.val + D.val ≤ l.val ∧
      IsHistoryInverseBranch h D 0 (κ * historyWidth h D) (I D) ∧ B ⊆ BInv D ∧
      (∀ (j k : Fin (N + 1)), j ≤ L → k.val = j.val + D.val →
        IsHistoryInverseBranch h j 0 (κ * historyWidth h j) (I j) ∧
        IsHistoryInverseBranch h k 0 (κ * historyWidth h k) (I k) ∧
        B ⊆ BInv k ∧ Set.MapsTo (I D) B (BInv j) ∧ Set.EqOn (I k) (I j ∘ I D) B) ∧
      ∀ z ∈ B, sphericalDist (I D z) z + sphericalDist (ratIterate f D.val z) z ≤ τ * e

abbrev HistoryBandData_type := {d : ℕ} → Rat d → Type

/-- The varying data for one marked band in a sequence for a fixed rational map. -/
structure HistoryBandData {d : ℕ} (f : Rat d) where
  N : ℕ
  levels : ℕ → Set S
  history : BackwardHistory f levels N
  cutoffs : HistoryCutoffs f
  units : HistoryUnits f
  initialScale : ℝ
  gridIndex : ℕ
  a : Fin (N + 1)
  l : Fin (N + 1)

abbrev HistoryBandData_value : HistoryBandData_type := @HistoryBandData

abbrev IsSmallGreenBandSequence_type :=
  {d : ℕ} → {f : Rat d} → Filter ℕ → ℝ → ℝ → ℝ → (ℕ → HistoryBandData f) → Prop

/-- The hypotheses of the small-Green reduction, at common thresholds `η, ε`
and fixed band parameter `A`. The same thickness constants cover every level
of every history. Use `atTop` for ordinary sequences or a free ultrafilter for
the manuscript's ultrafilter convention. -/
def IsSmallGreenBandSequence : IsSmallGreenBandSequence_type := fun F η ε A bands =>
  2 < A ∧ IsUniformlyThick {U | ∃ n i, (bands n).levels i = U} ∧
    (∀ n, let b := bands n
      HasHistoryClearance b.history η ε b.cutoffs b.units ∧
      IsCompleteHistoryBand b.history A b.initialScale b.gridIndex b.a b.l ∧
      1 ≤ b.a.val ∧ HistoryBandHasConstantStatus b.cutoffs b.a b.l) ∧
    Tendsto (fun n => let b := bands n
      historyBandWidth b.history b.a / historyRadius b.history 0) F (𝓝 0) ∧
    Tendsto (fun n => let b := bands n
      historyBandGreenHeight b.history b.cutoffs b.a b.l) F (𝓝 0)

end YeChenII.HiBandSpec
