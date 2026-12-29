import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U282.Cycle

open Set Metric MeasureTheory
open D12Complex D12Complex.IndentedHalfDisk.Definitions

namespace Specs.NotesR057.D12.U282

/-- R057-D12-282. Local residue formula for independently chosen indentations. -/
def finiteIndentedHalfDisk_type : Prop :=
  ∀ (A : Finset ℂ) (f : ℂ → ℂ) (r : ℝ) (Ω : Set ℂ),
    0 < r → (∀ a ∈ A, ‖a‖ < r) → IsOpen Ω → closedBall 0 r ⊆ Ω →
    HolomorphicOn (Ω \ (A : Set ℂ)) f →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : realSingularities A → ℝ,
      (∀ x, 0 < ε x ∧ ε x < η) →
      IntegrableOn (fun x : ℝ => f (x : ℂ)) (deletedDiameter (realSingularities A) r ε) ∧
      IntervalIntegrable (arcIntegrand f 0 r) volume 0 Real.pi ∧
      (∀ x : realSingularities A,
        IntervalIntegrable (arcIntegrand f (x.val : ℂ) (ε x)) volume 0 Real.pi) ∧
      (∃ Γ : IntegralCycle,
        Γ.trace = boundaryTrace A r ε ∧ Γ.trace ⊆ closedBall 0 r ∧
        Disjoint Γ.trace (A : Set ℂ) ∧
        (∀ a ∈ A, Γ.index a = if 0 < a.im then 1 else 0) ∧
        (∀ w ∉ Ω, Γ.index w = 0) ∧ Γ.integral f = boundaryIntegral A f r ε) ∧
      boundaryIntegral A f r ε = (2 * Real.pi * Complex.I : ℂ) *
        ∑ a ∈ A.filter (fun a => 0 < a.im), Residue.residue f a

/-- R057-D12-282. Ordinary half-disk, with the same cycle construction. -/
def noRealSingularities_type : Prop :=
  ∀ (A : Finset ℂ) (f : ℂ → ℂ) (r : ℝ) (Ω : Set ℂ),
    0 < r → (∀ a ∈ A, ‖a‖ < r) → IsOpen Ω → closedBall 0 r ⊆ Ω →
    HolomorphicOn (Ω \ (A : Set ℂ)) f → (∀ a ∈ A, a.im ≠ 0) →
    ∀ ε : realSingularities A → ℝ,
      deletedDiameter (realSingularities A) r ε = Icc (-r) r ∧
      (∑ x : realSingularities A,
        ∫ t in (0 : ℝ)..Real.pi, arcIntegrand f (x.val : ℂ) (ε x) t) = 0 ∧
      IntegrableOn (fun x : ℝ => f (x : ℂ)) (Icc (-r) r) ∧
      IntervalIntegrable (arcIntegrand f 0 r) volume 0 Real.pi ∧
      (∃ Γ : IntegralCycle,
        Γ.trace = boundaryTrace A r ε ∧ Γ.trace ⊆ closedBall 0 r ∧
        Disjoint Γ.trace (A : Set ℂ) ∧
        (∀ a ∈ A, Γ.index a = if 0 < a.im then 1 else 0) ∧
        (∀ w ∉ Ω, Γ.index w = 0) ∧ Γ.integral f = boundaryIntegral A f r ε) ∧
      (∫ x in Icc (-r) r, f (x : ℂ)) +
        (∫ t in (0 : ℝ)..Real.pi, arcIntegrand f 0 r t) =
        (2 * Real.pi * Complex.I : ℂ) *
          ∑ a ∈ A.filter (fun a => 0 < a.im), Residue.residue f a

end Specs.NotesR057.D12.U282
