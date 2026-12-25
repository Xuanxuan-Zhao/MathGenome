import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SphericalTriangle

/-! The polar triangle and its side and angle relations in GEO03-C05-02. -/

set_option autoImplicit false

noncomputable section

namespace JointGeometry.SphericalPolarSpecs

open JointGeometry.SpaceFormSpecs (Sphere sphereDot)
open JointGeometry.SphericalTriangleSpecs
open scoped BigOperators RealInnerProductSpace

private theorem polarVertex_independent (T : Triangle) :
    LinearIndependent ℝ (fun i => (polarVertex T i).val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have hnorm (j : Fin 3) : ‖dualNormal T j‖ ≠ 0 := by
    intro hz
    have hd := dualNormal_dot T j j
    rw [norm_eq_zero.mp hz] at hd
    simp [sphereDot] at hd
  have hpair (j : Fin 3) :
      ⟪(polarVertex T j).val, (T.vertex i).val⟫ =
        if j = i then ‖dualNormal T j‖⁻¹ else 0 := by
    change ⟪‖dualNormal T j‖⁻¹ • dualNormal T j, (T.vertex i).val⟫ = _
    rw [real_inner_smul_left]
    change ‖dualNormal T j‖⁻¹ * sphereDot (dualNormal T j) (T.vertex i).val = _
    rw [dualNormal_dot]
    split <;> simp
  have hi := congrArg (fun v => ⟪v, (T.vertex i).val⟫) h
  simp only [sum_inner, real_inner_smul_left, hpair, inner_zero_left] at hi
  have hp : c i * ‖dualNormal T i‖⁻¹ = 0 := by
    simpa [mul_ite] using hi
  exact (mul_eq_zero.mp hp).resolve_right (inv_ne_zero (hnorm i))

/-- The triangle of inward unit side normals, ordered by the opposite vertices. -/
def polar (T : Triangle) : Triangle :=
  ⟨polarVertex T, polarVertex_independent T⟩

namespace Expected

def polarType := Triangle → Triangle
def polarValue : polarType := polar

def existsUnique_inwardNormalType : Prop :=
  ∀ (T : Triangle) (i : Fin 3), ∃! x : Sphere 2, IsInwardNormal T i x

def polar_sideLengthType : Prop :=
  ∀ (T : Triangle) (i : Fin 3), sideLength (polar T) i = Real.pi - angle T i

def polar_polarType : Prop :=
  ∀ T : Triangle, polar (polar T) = T

def polar_angleType : Prop :=
  ∀ (T : Triangle) (i : Fin 3), angle (polar T) i = Real.pi - sideLength T i

end Expected

end JointGeometry.SphericalPolarSpecs
