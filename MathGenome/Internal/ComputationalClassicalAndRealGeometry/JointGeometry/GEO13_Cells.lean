import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cells
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cylinders
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_OMin

namespace JointGeometry.GEO13

universe u v w

abbrev DefinableLevels := @Specs.JointGeometry.GEO13_Cells.DefinableLevels
abbrev IsDefinableDecomposition := @Specs.JointGeometry.GEO13_Cells.IsDefinableDecomposition
abbrev DefinableScalarMap := @Specs.JointGeometry.GEO13_Cells.DefinableScalarMap
abbrev U := @Specs.JointGeometry.GEO13_Cells.U
abbrev D := @Specs.JointGeometry.GEO13_Cells.D
abbrev P := @Specs.JointGeometry.GEO13_Cells.P

section ZeroDecomposition

variable {F : Type u} [LinearOrder F]

private def zeroDecomposition : CylindricalDecomposition F 0 :=
  ⟨{pointCell F}, .zero⟩

private theorem zeroDecomposition_compatible (marked : Set (Set (Fin 0 → F))) :
    Compatible zeroDecomposition marked := by
  intro s _
  refine ⟨{c | c = pointCell F ∧ s.Nonempty}, ?_, ?_⟩
  · intro c hc
    exact Set.mem_singleton_iff.mpr hc.1
  · ext x
    constructor
    · intro hx
      exact ⟨pointCell F, ⟨rfl, ⟨x, hx⟩⟩, Set.mem_univ _⟩
    · rintro ⟨c, ⟨_, y, hy⟩, _⟩
      exact Subsingleton.elim y x ▸ hy

end ZeroDecomposition

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

/-- The unique point of the zero-dimensional power suffices for every marked set. -/
theorem d_zero (E : Expansion.{u, v, w} F) : D E 0 := by
  intro marked _ _
  exact ⟨zeroDecomposition, trivial, zeroDecomposition_compatible marked⟩

set_option linter.style.haveILetI false in
/-- Every scalar function on a subset of the zero-dimensional power is continuous. -/
theorem p_zero (E : Expansion.{u, v, w} F) : P E 0 := by
  intro marked _ _ k domain f _ _
  refine ⟨zeroDecomposition, trivial,
    zeroDecomposition_compatible (marked ∪ Set.range domain), ?_⟩
  intro i c _
  letI : TopologicalSpace F := Preorder.topology F
  letI : TopologicalSpace (Fin 0 → F) := coordinateTopology F 0
  change ContinuousOn (f i) (Subtype.val ⁻¹' c.carrier)
  intro x hx
  have hconstant : f i = fun _ => f i x :=
    funext fun y => congrArg (f i) (Subsingleton.elim y x)
  rw [hconstant]
  exact continuousOn_const x hx

end JointGeometry.GEO13
