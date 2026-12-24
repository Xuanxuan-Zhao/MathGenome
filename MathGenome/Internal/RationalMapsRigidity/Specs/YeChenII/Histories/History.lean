import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Leveldefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import Mathlib.Data.ENat.Basic

noncomputable section

namespace YeChenII.HistorySpec

open DiskSpec (S sphericalDisk sphericalDist sphereSphericalDeriv SphereUnivalentOn)
open CoverdefsSpec (coveringRadius IsUniformlyThick)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet)

abbrev IsHistorySystem_type := {d : ℕ} → Rat d → (ℕ → Set S) → Prop

/-- The open levels of §13, with common thickness constants. -/
def IsHistorySystem {d : ℕ} (f : Rat d) (U : ℕ → Set S) : Prop :=
  Antitone U ∧ (∀ i : ℕ, U i = ratIterate f i ⁻¹' U 0) ∧
    IsUniformlyThick (Set.range U)

abbrev historyLevel_type := {d : ℕ} → Rat d → Set S → ℕ → ℕ → Set S

/-- The level sequence associated with a seed complement and a base level. -/
def historyLevel {d : ℕ} (f : Rat d) (H : Set S) (b i : ℕ) : Set S :=
  LeveldefsSpec.levelDomain f H (b + i)

abbrev BackwardHistory_type := {d : ℕ} → Rat d → (ℕ → Set S) → ℕ → Type

/-- A marked orbit segment of length `N` where time increases backwards.
The terminal mark is in the Julia set. -/
structure BackwardHistory {d : ℕ} (f : Rat d) (U : ℕ → Set S) (N : ℕ) where
  degree_ge_two : 2 ≤ d
  system : IsHistorySystem f U
  mark : Fin (N + 1) → S
  mem_level : ∀ i, mark i ∈ U i.val
  terminal_mem_julia : mark 0 ∈ juliaSet f
  step : ∀ i : Fin N, ratIterate f 1 (mark i.succ) = mark i.castSucc

abbrev BackwardHistory_value : BackwardHistory_type := @BackwardHistory

abbrev HistoryCriticalPoint_type := {d : ℕ} → Rat d → Type

/-- Critical labels range over the whole sphere. -/
def HistoryCriticalPoint {d : ℕ} (f : Rat d) : Type :=
  ↥(DegreeDefsSpec.criticalSet Set.univ f.val)

abbrev HistoryCutoffs_type := {d : ℕ} → Rat d → Type

def HistoryCutoffs {d : ℕ} (f : Rat d) : Type :=
  HistoryCriticalPoint f → ℕ∞

abbrev HistoryUnits_type := {d : ℕ} → Rat d → Type

def HistoryUnits {d : ℕ} (f : Rat d) : Type :=
  HistoryCriticalPoint f → {s : ℝ // 0 < s}

abbrev shiftHistoryCutoffs_type := {d : ℕ} → {f : Rat d} →
  ℕ → HistoryCutoffs f → HistoryCutoffs f

/-- Under a shift of the base by `j`, the units stay fixed and the cutoff
becomes the truncated difference. Infinite cutoffs stay infinite. -/
def shiftHistoryCutoffs {d : ℕ} {f : Rat d} (j : ℕ) (m : HistoryCutoffs f) :
    HistoryCutoffs f :=
  fun c => m c - (j : ℕ∞)

abbrev historyQuantity_type := {d N : ℕ} → {f : Rat d} → {U : ℕ → Set S} →
  BackwardHistory f U N → Fin (N + 1) → ℝ

def historyRadius : historyQuantity_type := fun {_ _ _ U} h i =>
  coveringRadius (U i.val) (h.mark i)

/-- The width is defined also for a critical history, where it can vanish. -/
def historyWidth : historyQuantity_type := fun {_ _ f _} h i =>
  historyRadius h i * sphereSphericalDeriv (ratIterate f i.val) (h.mark i)

/-- The quotient defining the inverse scale is used on the nonzero-width locus. -/
def historyInverseScale : historyQuantity_type := fun h i =>
  historyRadius h i / historyWidth h i

def historyDistance : historyQuantity_type := fun h i =>
  sphericalDist (h.mark i) (h.mark 0)

abbrev HasHistoryClearance_type := {d N : ℕ} → {f : Rat d} → {U : ℕ → Set S} →
  BackwardHistory f U N → ℝ → ℝ → HistoryCutoffs f → HistoryUnits f → Prop

/-- Early and late clearance at the positive times of the history. -/
def HasHistoryClearance : HasHistoryClearance_type := fun {_ _ f U} h η ε m s =>
  0 < η ∧ 0 < ε ∧
    ∀ (i : Fin _) (_ : 1 ≤ i.val) (c : HistoryCriticalPoint f),
      ((i.val : ℕ∞) < m c →
        η * historyRadius h 0 ≤ sphericalDist (ratIterate f i.val c.val) (h.mark 0)) ∧
      (m c ≤ (i.val : ℕ∞) →
        ε * (s c).val ≤ sphericalDist (h.mark i) c.val ∧
          coveringRadius (U i.val) c.val ≤ (s c).val)

abbrev IsHistoryInverseBranch_type := {d N : ℕ} → {f : Rat d} → {U : ℕ → Set S} →
  BackwardHistory f U N → Fin (N + 1) → Fin (N + 1) → ℝ → (S → S) → Prop

/-- The inverse of the segment from time `i` to time `j` on the stated
open disk about the mark at `j`. Its value at that mark selects the germ. -/
def IsHistoryInverseBranch : IsHistoryInverseBranch_type := fun {_ _ f U} h i j r I =>
  let D := sphericalDisk (h.mark j) r
  j ≤ i ∧ 0 < r ∧ D ⊆ U j.val ∧ SphereUnivalentOn D I ∧
    Set.MapsTo I D (U i.val) ∧ I (h.mark j) = h.mark i ∧
    Set.EqOn (ratIterate f (i.val - j.val) ∘ I) id D

def historyWidth_zero_type : Prop :=
  ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S} (h : BackwardHistory f U N),
    historyWidth h 0 = historyRadius h 0

def shiftHistoryCutoffs_nat_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (m : HistoryCutoffs f) (c : HistoryCriticalPoint f)
    (j k : ℕ), m c = (k : ℕ∞) →
    shiftHistoryCutoffs j m c = ((k - j : ℕ) : ℕ∞) ∧ j + (k - j) = max j k

def shiftHistoryCutoffs_top_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (m : HistoryCutoffs f) (c : HistoryCriticalPoint f)
    (j : ℕ), m c = ⊤ → shiftHistoryCutoffs j m c = ⊤

end YeChenII.HistorySpec
