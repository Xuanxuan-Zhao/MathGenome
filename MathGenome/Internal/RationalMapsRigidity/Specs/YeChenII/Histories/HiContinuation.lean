import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled

open Set

namespace YeChenII.HiContinuationSpec

open HiRescaledSpec LimitSpec RatdefsSpec

/-- Continuation of a local relation from the patch in (C) to all of (C).
The prefix limit is the same one as on the patch. -/
def rescaledLocalRelation_continuation_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (α : ℝ),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    (h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀) →
    let C := match h.terminal with
      | .positiveScale => h.positiveComponent α
      | .smallerScale .. => h.kernel
    ∀ {j : RescaledLag h} {V : Set ℂ} {T G : ℂ → ℂ},
      IsRescaledLocalRelation j V T → V ⊆ C → MapsTo T V C →
      HasRescaledPrefixLimit j G → EqOn G (h.F ∘ T) V →
      ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧
        let L := fun z : ℂ => (a : ℂ) * z + b
        EqOn T L V ∧ MapsTo L C h.kernel ∧ EqOn G (h.F ∘ L) C

/-- At lag zero the continued affine map is a symmetry of (F) on (C). -/
def rescaledZeroLagRelation_automorphism_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (α : ℝ),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    (h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀) →
    let C := match h.terminal with
      | .positiveScale => h.positiveComponent α
      | .smallerScale .. => h.kernel
    ∀ {V : Set ℂ} {T : ℂ → ℂ},
      IsRescaledLocalRelation (RescaledLag.zero h) V T → V ⊆ C → MapsTo T V C →
      ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧
        let L := fun z : ℂ => (a : ℂ) * z + b
        EqOn T L V ∧ L '' C = C ∧ EqOn h.F (h.F ∘ L) C

/-- Uniform separation for positive-lag affine relations in the full source component. -/
def rescaledComponentRelationGap_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (α : ℝ),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    (h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀) →
    let C := match h.terminal with
      | .positiveScale => h.positiveComponent α
      | .smallerScale .. => h.kernel
    HasRescaledRelationGap h C

end YeChenII.HiContinuationSpec
