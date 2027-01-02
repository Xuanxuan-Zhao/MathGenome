import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bott

noncomputable section
namespace IndexGeometry.TOP05.Bott

abbrev CP1 := @BottSpec.CP1
abbrev S2 := @BottSpec.S2
abbrev projective := @BottSpec.projective
abbrev z := @BottSpec.z
abbrev affine := @BottSpec.affine
abbrev domain := @BottSpec.domain
abbrev multiplier := @BottSpec.multiplier
abbrev lineCore := @BottSpec.lineCore
abbrev line := @BottSpec.line
abbrev H := @BottSpec.H
abbrev beta := @BottSpec.beta
abbrev disk := @BottSpec.disk
abbrev boundary := @BottSpec.boundary
abbrev LoopIso.{u} := @BottSpec.LoopIso.{u}
abbrev normalized.{u} := @BottSpec.normalized.{u}
abbrev DiskIso.{u} := @BottSpec.DiskIso.{u}
abbrev clutched.{u} := @BottSpec.clutched.{u}
abbrev Coefficients.{u} := @BottSpec.Coefficients.{u}
abbrev polynomial.{u} := @BottSpec.polynomial.{u}
abbrev pencil.{u} := @BottSpec.pencil.{u}

/-- In homogeneous coordinates the infinity frame is the reciprocal
multiple of the zero frame on the equator. -/
theorem frame_relation (w : Circle) :
    ((1 : ℂ), (z w)⁻¹) = multiplier true false (↑(z w)) • (z w, (1 : ℂ)) := by
  change ((1 : ℂ), (z w)⁻¹) = ((z w)⁻¹ * z w, (z w)⁻¹ * 1)
  rw [inv_mul_cancel₀ (show z w ≠ 0 from w.coe_ne_zero), mul_one]

variable {X : Type*} [TopologicalSpace X] {E : PlaneBundle ℂ X} {n : ℕ}
  (a : Coefficients E n) (x : X) (w : Circle) (v : Fin (n+1) → E.Fiber x)

@[simp] theorem pencil_castSucc (i : Fin n) :
    pencil a x w v i.castSucc = v i.castSucc - z w • v i.succ := by
  simp [pencil, BottSpec.pencil]

@[simp] theorem pencil_last :
    pencil a x w v (Fin.last n) = ∑ i, (a i.rev).linear x (v i) := by
  simp [pencil, BottSpec.pencil]
  exact map_sum (LinearMap.applyₗ (R := ℂ) (M₂ := E.Fiber x) v) (fun i : Fin (n+1) => ((a i.rev).linear x).comp (LinearMap.proj i)) Finset.univ

end IndexGeometry.TOP05.Bott
