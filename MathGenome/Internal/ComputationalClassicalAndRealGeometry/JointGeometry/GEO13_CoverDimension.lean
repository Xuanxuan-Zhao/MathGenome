import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CoverDimension
import Mathlib.Data.Fintype.EquivFin

namespace JointGeometry

open TopologicalSpace

universe u v

variable (X : Type u) [TopologicalSpace X]

/-- Number of members of an indexed finite open family containing a point. -/
noncomputable def openCoverMultiplicity {ι : Type v} [Fintype ι]
    (U : ι → Opens X) (x : X) : ℕ :=
  Specs.JointGeometry.CoverDimension.multiplicityValue X U x

variable [MetrizableSpace X] [CompactSpace X] [Nonempty X]

/-- Every finite open cover has a finite open refinement of multiplicity at most `d + 1`. -/
def coveringDimensionLE (d : ℕ) : Prop :=
  Specs.JointGeometry.CoverDimension.dimensionLEValue X d

/-- Lebesgue covering dimension of a nonempty compact metrizable space. -/
noncomputable def coveringDimension : ℕ∞ :=
  Specs.JointGeometry.CoverDimension.dimensionValue X

theorem coveringDimensionLE_mono {a b : ℕ} (hab : a ≤ b)
    (ha : coveringDimensionLE X a) : coveringDimensionLE X b := by
  intro n U hU
  obtain ⟨m, V, hV, hRef, hMult⟩ := ha n U hU
  exact ⟨m, V, hV, hRef, fun x ↦ (hMult x).trans (Nat.succ_le_succ hab)⟩

theorem coveringDimension_le_iff (d : ℕ) :
    coveringDimension X ≤ (d : ℕ∞) ↔ coveringDimensionLE X d := by
  classical
  change (if h : ∃ n, coveringDimensionLE X n then (Nat.find h : ℕ∞) else ⊤) ≤
    (d : ℕ∞) ↔ coveringDimensionLE X d
  split
  next h =>
    rw [ENat.natCast_le_natCast]
    exact ⟨fun hle ↦ coveringDimensionLE_mono X hle (Nat.find_spec h), Nat.find_min' h⟩
  next h =>
    have hd : ¬ coveringDimensionLE X d := fun hd ↦ h ⟨d, hd⟩
    simp [hd]

theorem coveringDimension_eq_iff_isLeast (d : ℕ) :
    coveringDimension X = (d : ℕ∞) ↔ IsLeast {n | coveringDimensionLE X n} d := by
  classical
  change (if h : ∃ n, coveringDimensionLE X n then (Nat.find h : ℕ∞) else ⊤) =
    (d : ℕ∞) ↔ IsLeast {n | coveringDimensionLE X n} d
  split
  next h =>
    rw [ENat.natCast_inj]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h, fun _ hn ↦ Nat.find_min' h hn⟩
    · intro hd
      exact Nat.le_antisymm (Nat.find_min' h hd.1) (hd.2 (Nat.find_spec h))
  next h =>
    exact ⟨fun heq ↦ (ENat.natCast_ne_top d heq.symm).elim, fun hd ↦ (h ⟨d, hd.1⟩).elim⟩

theorem coveringDimension_eq_top_iff :
    coveringDimension X = ⊤ ↔ ¬ ∃ d, coveringDimensionLE X d := by
  classical
  change (if h : ∃ d, coveringDimensionLE X d then (Nat.find h : ℕ∞) else ⊤) =
    ⊤ ↔ ¬ ∃ d, coveringDimensionLE X d
  split <;> simp_all

theorem coveringDimensionLE_iff_openCovers (d : ℕ) :
    coveringDimensionLE X d ↔
      ∀ (ι : Type v) (U : ι → Opens X), (∀ x : X, ∃ i, x ∈ U i) →
        ∃ (m : ℕ) (V : Fin m → Opens X),
          (∀ x : X, ∃ j, x ∈ V j) ∧
          (∀ j, ∃ i, V j ≤ U i) ∧
          (∀ x : X, openCoverMultiplicity X V x ≤ d + 1) := by
  classical
  constructor
  · intro h ι U hU
    have hUnion : (Set.univ : Set X) ⊆ ⋃ i, (U i : Set X) :=
      fun x _ ↦ Set.mem_iUnion.mpr (hU x)
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun i ↦ (U i : Set X)) (fun i ↦ (U i).isOpen) hUnion
    let e := s.equivFin
    have hCover (x : X) : ∃ i : Fin s.card, x ∈ U (e.symm i) := by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
      obtain ⟨his, hxi⟩ := Set.mem_iUnion.mp hi
      exact ⟨e ⟨i, his⟩, by simpa using hxi⟩
    obtain ⟨m, V, hV, hRef, hMult⟩ := h s.card (fun i ↦ U (e.symm i)) hCover
    refine ⟨m, V, hV, ?_, hMult⟩
    intro j
    obtain ⟨i, hi⟩ := hRef j
    exact ⟨e.symm i, hi⟩
  · intro h n U hU
    have hLift (x : X) : ∃ i : ULift.{v} (Fin n), x ∈ U i.down := by
      obtain ⟨i, hi⟩ := hU x
      exact ⟨⟨i⟩, hi⟩
    obtain ⟨m, V, hV, hRef, hMult⟩ := h (ULift.{v} (Fin n)) (fun i ↦ U i.down) hLift
    refine ⟨m, V, hV, ?_, hMult⟩
    intro j
    obtain ⟨i, hi⟩ := hRef j
    exact ⟨i.down, hi⟩

end JointGeometry
