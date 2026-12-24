import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.History
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs

open Filter

noncomputable section

namespace YeChenII.HiLevelSequenceSpec

open DiskSpec (S sphereSphericalDeriv)
open CoverdefsSpec (IsUniformlyThick coveringRadius)
open DynSpec (juliaSet)
open HistorySpec (BackwardHistory HistoryCutoffs HistoryUnits historyLevel IsHistorySystem)
open LeveldefsSpec (IsLevelComplement levelDomain levelRadius)
open LimitSpec (FreeUltrafilter freeFilter)
open RatdefsSpec (Rat ratIterate)

abbrev LevelHistory_type := {d : ℕ} → Rat d → Type

/-- A positive-length history specified by its mark at time `N` and the
single seed and base used at all its levels. -/
structure LevelHistory {d : ℕ} (f : Rat d) where
  seed : Set S
  admissible : IsLevelComplement f seed
  base : ℕ
  length : ℕ
  length_pos : 0 < length
  source : S
  source_mem_julia : source ∈ juliaSet f
  source_mem_level : source ∈ historyLevel f seed base length

abbrev LevelHistory_value : LevelHistory_type := @LevelHistory

def LevelHistory.level {d : ℕ} {f : Rat d} (h : LevelHistory f) : ℕ → Set S :=
  historyLevel f h.seed h.base

def LevelHistory.mark {d : ℕ} {f : Rat d} (h : LevelHistory f)
    (i : Fin (h.length + 1)) : S :=
  ratIterate f (h.length - i.val) h.source

def LevelHistory.radius {d : ℕ} {f : Rat d} (h : LevelHistory f)
    (i : Fin (h.length + 1)) : ℝ :=
  coveringRadius (h.level i.val) (h.mark i)

def LevelHistory.width {d : ℕ} {f : Rat d} (h : LevelHistory f)
    (i : Fin (h.length + 1)) : ℝ :=
  h.radius i * sphereSphericalDeriv (ratIterate f i.val) (h.mark i)

abbrev LevelHistory_level_type := {d : ℕ} → {f : Rat d} → LevelHistory f → ℕ → Set S
abbrev LevelHistory_mark_type := {d : ℕ} → {f : Rat d} →
  (h : LevelHistory f) → Fin (h.length + 1) → S
abbrev LevelHistory_quantity_type := {d : ℕ} → {f : Rat d} →
  (h : LevelHistory f) → Fin (h.length + 1) → ℝ

abbrev LevelHistorySequence_type := {d : ℕ} → Rat d → FreeUltrafilter → Type

/-- A sequence for a fixed rational map, with uniform geometric control across
all the level systems used by the sequence. -/
structure LevelHistorySequence {d : ℕ} (f : Rat d) (u : FreeUltrafilter) where
  history : ℕ → LevelHistory f
  base_tendsto : Tendsto (fun n => (history n).base) (freeFilter u) atTop
  uniform_thickness : IsUniformlyThick
    (Set.range fun p : ℕ × ℕ => levelDomain f (history p.1).seed p.2)
  uniform_decay : ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ,
    ∀ n k : ℕ, k₀ ≤ k → ∀ z ∈ juliaSet f, |levelRadius f (history n).seed k z| < ε

abbrev LevelHistorySequence_value : LevelHistorySequence_type := @LevelHistorySequence

abbrev HasFiniteCutoffRadiusBounds_type := {d : ℕ} → {f : Rat d} → LevelHistory f →
  HistoryCutoffs f → HistoryUnits f → Prop

/-- The radius condition at each finite cutoff, including zero and cutoffs
beyond the length of the history. -/
def HasFiniteCutoffRadiusBounds : HasFiniteCutoffRadiusBounds_type :=
  fun h m s => ∀ c (k : ℕ), m c = (k : ℕ∞) →
    coveringRadius (h.level k) c.val ≤ (s c).val

abbrev HasTransferCutoffs_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  LevelHistorySequence f u → (ℕ → HistoryCutoffs f) → (ℕ → HistoryUnits f) → Prop

/-- The transfer conventions on a common large set, with a uniform upper
bound on the positive units. -/
def HasTransferCutoffs : HasTransferCutoffs_type := fun {_ _ u} data m s =>
  ∃ upper : ℝ, 0 < upper ∧ ∀ᶠ n in freeFilter u,
    (∀ c, (s n c).val ≤ upper) ∧ HasFiniteCutoffRadiusBounds (data.history n) (m n) (s n)

def LevelHistory_level_eq_preimage_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (h : LevelHistory f) (i : ℕ),
    h.level i = ratIterate f i ⁻¹' h.level 0

def LevelHistory_mark_mem_level_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (h : LevelHistory f) (i : Fin (h.length + 1)),
    h.mark i ∈ h.level i.val

def LevelHistory_mark_step_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (h : LevelHistory f) (i : Fin h.length),
    ratIterate f 1 (h.mark i.succ) = h.mark i.castSucc

def LevelHistorySequence_history_system_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : LevelHistorySequence f u) (n : ℕ),
    IsHistorySystem f (data.history n).level

end YeChenII.HiLevelSequenceSpec
