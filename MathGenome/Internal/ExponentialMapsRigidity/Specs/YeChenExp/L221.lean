import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LFixedLift

open Filter Set MeasureTheory
open scoped Function Topology

namespace Specs.YeChenExp.L221

open Base CDepthDef CPuzzleDef LComponentData LReturns LLiftData Limits

/-- An automorphism is parabolic when it is conformally conjugate to a
nonzero vertical translation of the right half-plane. -/
def IsParabolic {A : Set ℂ} (g : LAut.Aut A) : Prop :=
  ∃ (P Q : ℂ → ℂ) (b : ℝ), b ≠ 0 ∧
    D12Complex.BiholomorphicPair depthHalfPlane A P Q ∧
    ∀ Z ∈ depthHalfPlane, LAut.toPlaneMap g (P Z) = P (Z + (b : ℂ) * Complex.I)

/-- Proposition 22.1, with the fixed puzzle boundary and the free ultrafilter
of the standing conventions made explicit. -/
def fixed_disk_vanishing_area_type : Prop :=
  ∀ {param : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d : ℕ → ℕ} {mark : ℂ} {Γ E : Set ℂ} {R : ℝ},
    LComponentData param μ U r d mark →
    PuzzleBoundary param Γ →
    let A := returnComponent param U r d mark
    (∀ g : returnGroup param U r A, g ≠ 1 → IsParabolic (g : LAut.Aut A)) →
    E ⊆ disk 0 R → NullMeasurableSet E planeArea → LiftLebesgueSet μ E →
    ∀ w ∈ A, ∃ (V : Set ℂ) (η : ℝ),
      IsOpen V ∧ w ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ A ∧
      0 < η ∧ η < ‖w‖ ∧
      let Eₙ := fun n => {x | ∃ k, LFixedLift.QualifyingVisit param E V (r n) w η x k}
      (∀ n, NullMeasurableSet (Eₙ n) planeArea) ∧
      Tendsto (fun n => planeArea (Eₙ n)) (freeFilter U) (𝓝 0)

end Specs.YeChenExp.L221
