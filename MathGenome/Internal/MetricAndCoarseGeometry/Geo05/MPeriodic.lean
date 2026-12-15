import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorus
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace Geo05

abbrev TorusL2 : Type := MPeriodicSpec.TorusL2
abbrev TorusVectorL2 : Type := MPeriodicSpec.TorusVectorL2
abbrev torusRepresentative := MPeriodicSpec.torusRepresentative
abbrev IsSmoothPeriodic := MPeriodicSpec.IsSmoothPeriodic
abbrev periodicPartial := MPeriodicSpec.periodicPartial
abbrev HasDistributionalGradient := MPeriodicSpec.HasDistributionalGradient
abbrev IsPeriodicSobolev := MPeriodicSpec.IsPeriodicSobolev
abbrev fieldEnergy := MPeriodicSpec.fieldEnergy

@[simp] theorem proj_torusRepresentative (x : T) :
    proj (torusRepresentative x) = x :=
  (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 => 0)).symm_apply_apply x

open private projHom proj_intCast exists_intCast_of_proj_zero from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorus

/-- The coordinate derivative computed on the fundamental cell agrees with its
value at any lift. Translation preserves the total Fréchet derivative. -/
@[simp] theorem periodicPartial_proj (φ : T → ℝ) (i : Fin 2) (x : E) :
    periodicPartial φ i (proj x) = fderiv ℝ (φ ∘ proj) x (Pi.single i 1) := by
  let y := torusRepresentative (proj x)
  have hproj : projHom y = projHom x := proj_torusRepresentative (proj x)
  have hz : projHom (y - x) = 0 := by rw [map_sub, hproj, sub_self]
  obtain ⟨k, hk⟩ := exists_intCast_of_proj_zero hz
  let a : E := fun j => (k j : ℝ)
  have hy : x + a = y := by
    change x + (fun j => (k j : ℝ)) = y
    rw [hk, add_sub_cancel]
  have hperiod : (fun z : E => (φ ∘ proj) (z + a)) = φ ∘ proj := by
    funext z
    change φ (projHom (z + a)) = φ (projHom z)
    rw [map_add, proj_intCast k, add_zero]
  have hderiv := fderiv_comp_add_right (𝕜 := ℝ) (f := φ ∘ proj) (x := x) a
  rw [hperiod, hy] at hderiv
  exact congrFun (congrArg DFunLike.coe hderiv.symm) (Pi.single i 1)

end Geo05
