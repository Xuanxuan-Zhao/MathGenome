import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Projective
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Frame

namespace JointGeometry.Projective

@[inherit_doc FrameSpec.IsFrame]
abbrev IsFrame := @FrameSpec.IsFrame

@[inherit_doc FrameSpec.IsCollineation]
abbrev IsCollineation := @FrameSpec.IsCollineation

@[inherit_doc FrameSpec.LineValue]
abbrev LineValue := FrameSpec.LineValue

@[inherit_doc FrameSpec.linePoint]
abbrev linePoint := @FrameSpec.linePoint

section LineCoordinates

variable {F : Type*} [Field F]

@[simp]
theorem linePoint_none :
    linePoint (none : LineValue F) =
      Projectivization.mk F ![0, 1] (by
        intro h
        exact one_ne_zero (congrFun h (1 : Fin 2))) :=
  rfl

@[simp]
theorem linePoint_some (t : F) :
    linePoint (some t) =
      Projectivization.mk F ![1, t] (by
        intro h
        exact one_ne_zero (congrFun h (0 : Fin 2))) :=
  rfl

/-- Every projective line point has a unique extended field coordinate. -/
theorem linePoint_bijective : Function.Bijective (@linePoint F _) := by
  constructor
  · intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        rw [linePoint_none, linePoint_some, Projectivization.mk_eq_mk_iff'] at h
        obtain ⟨a, ha⟩ := h
        have ha0 : a = 0 := by simpa using congrFun ha (0 : Fin 2)
        have ha1 := congrFun ha (1 : Fin 2)
        simp [ha0] at ha1
    | some x =>
      cases y with
      | none =>
        rw [linePoint_some, linePoint_none, Projectivization.mk_eq_mk_iff'] at h
        obtain ⟨a, ha⟩ := h
        simpa using congrFun ha (0 : Fin 2)
      | some y =>
        rw [linePoint_some, linePoint_some, Projectivization.mk_eq_mk_iff'] at h
        obtain ⟨a, ha⟩ := h
        have ha1 : a = 1 := by simpa using congrFun ha (0 : Fin 2)
        have hyx : y = x := by simpa [ha1] using congrFun ha (1 : Fin 2)
        rw [hyx]
  · intro p
    induction p using Projectivization.ind with
    | h v hv =>
      by_cases h : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h1 => hv (funext (Fin.forall_fin_two.mpr ⟨h, h1⟩))
        refine ⟨none, ?_⟩
        rw [linePoint_none, Projectivization.mk_eq_mk_iff']
        refine ⟨(v 1)⁻¹, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
        · simp [h]
        · simp [hv1]
      · refine ⟨some ((v 0)⁻¹ * v 1), ?_⟩
        rw [linePoint_some, Projectivization.mk_eq_mk_iff']
        refine ⟨(v 0)⁻¹, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
        · simp [h]
        · rfl

/-- The projective line parametrized by the extended field. -/
noncomputable def linePointEquiv : LineValue F ≃ Projectivization F (Fin 2 → F) :=
  Equiv.ofBijective linePoint linePoint_bijective

@[simp]
theorem linePointEquiv_apply (t : LineValue F) : linePointEquiv t = linePoint t :=
  rfl

end LineCoordinates

end JointGeometry.Projective
