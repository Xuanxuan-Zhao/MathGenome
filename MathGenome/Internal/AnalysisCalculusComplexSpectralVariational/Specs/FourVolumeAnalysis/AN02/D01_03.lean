import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

open Set
open scoped ContDiff

namespace Specs.FourVolumeAnalysis.AN02

/-- Split level set in Banach spaces, with velocities of local C¹ curves. -/
def split_level : Prop :=
  ∀ {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (k : WithTop ℕ∞) (_ : 1 ≤ k) (U : Set X) (_ : IsOpen U)
    (F : X → Y) (_ : ContDiffOn ℝ k F U) (a : X) (_ : a ∈ U)
    (R : Y →L[ℝ] X),
    let L := fderiv ℝ F a
    let K := L.ker
    Function.RightInverse R L →
    (∃ e : (K × Y) ≃L[ℝ] X,
      (∀ u z, e (u, z) = (u : X) + R z) ∧
      (∀ v, ((e.symm v).1 : X) = v - R (L v) ∧ (e.symm v).2 = L v) ∧
      ∃ (W : Set K) (V : Set Y) (φ : K → Y),
        IsOpen W ∧ IsOpen V ∧ 0 ∈ W ∧ 0 ∈ V ∧
        MapsTo (fun p => a + e p) (W ×ˢ V) U ∧ MapsTo φ W V ∧
        ContDiffOn ℝ k φ W ∧ φ 0 = 0 ∧ HasFDerivAt φ (0 : K →L[ℝ] Y) 0 ∧
        ∀ u ∈ W, ∀ z ∈ V, F (a + e (u, z)) = F a ↔ z = φ u) ∧
    ∀ v : X, v ∈ K ↔
      ∃ (γ : ℝ → X) (I : Set ℝ), IsOpen I ∧ 0 ∈ I ∧ ContDiffOn ℝ 1 γ I ∧
        γ 0 = a ∧ HasDerivAt γ v 0 ∧ ∀ t ∈ I, γ t ∈ U ∧ F (γ t) = F a

end Specs.FourVolumeAnalysis.AN02
