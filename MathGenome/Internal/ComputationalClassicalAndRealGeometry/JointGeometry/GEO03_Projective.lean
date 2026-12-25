import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Projective

open MulOpposite

namespace JointGeometry.Projective

@[inherit_doc ProjectiveSpec.pointSet]
abbrev pointSet := @ProjectiveSpec.pointSet

@[inherit_doc ProjectiveSpec.dimension]
noncomputable abbrev dimension := @ProjectiveSpec.dimension

/-- A projective line comes from a vector subspace of dimension two. -/
abbrev IsLine := @ProjectiveSpec.IsLine

/-- A projective plane comes from a vector subspace of dimension three. -/
abbrev IsPlane := @ProjectiveSpec.IsPlane

@[inherit_doc ProjectiveSpec.IsHyperplane]
abbrev IsHyperplane := @ProjectiveSpec.IsHyperplane

@[inherit_doc ProjectiveSpec.projectivity]
abbrev projectivity := @ProjectiveSpec.projectivity

@[inherit_doc ProjectiveSpec.IsProjectivity]
abbrev IsProjectivity := @ProjectiveSpec.IsProjectivity

section Projectivity

variable {K V W : Type*} [DivisionRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

@[simp]
theorem projectivity_mk (e : V ≃ₗ[K] W) (v : V) (hv : v ≠ 0) :
    projectivity e (Projectivization.mk K v hv) =
      Projectivization.mk K (e v) (map_zero e ▸ e.injective.ne hv) :=
  Projectivization.map_mk e.toLinearMap e.injective v hv

theorem projectivity_bijective (e : V ≃ₗ[K] W) : Function.Bijective (projectivity e) := by
  refine ⟨Projectivization.map_injective e.toLinearMap e.injective, ?_⟩
  intro p
  induction p using Projectivization.ind with
  | h w hw =>
    have hv : e.symm w ≠ 0 := map_zero e.symm ▸ e.symm.injective.ne hw
    exact ⟨Projectivization.mk K (e.symm w) hv, by simp⟩

end Projectivity

@[inherit_doc ProjectiveSpec.rightSMul]
abbrev rightSMul := @ProjectiveSpec.rightSMul

@[simp]
theorem rightCoordinate_smul {D ι : Type*} [DivisionRing D] (v : ι → D) (a : D) (i : ι) :
    rightSMul v a i = v i * a :=
  rfl

theorem right_mk_eq_mk_iff {D V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] (v w : V) (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk Dᵐᵒᵖ v hv = Projectivization.mk Dᵐᵒᵖ w hw ↔
      ∃ a : D, a ≠ 0 ∧ rightSMul w a = v := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨unop b, ?_, hb⟩
    intro h
    have hb₀ : b = 0 := unop_injective h
    exact hv (by simpa [hb₀] using hb.symm)
  · rintro ⟨a, _, ha⟩
    exact ⟨op a, ha⟩

@[inherit_doc ProjectiveSpec.fieldCoordinateEquiv]
abbrev fieldCoordinateEquiv := ProjectiveSpec.fieldCoordinateEquiv

@[inherit_doc ProjectiveSpec.fieldCoordinateMap]
abbrev fieldCoordinateMap := ProjectiveSpec.fieldCoordinateMap

@[simp]
theorem fieldCoordinateMap_mk (F ι : Type*) [Field F] (v : ι → F) (hv : v ≠ 0) :
    fieldCoordinateMap F ι (Projectivization.mk F v hv) = Projectivization.mk Fᵐᵒᵖ v hv :=
  rfl

theorem fieldCoordinateMap_bijective (F ι : Type*) [Field F] :
    Function.Bijective (fieldCoordinateMap F ι) := by
  constructor
  · intro p q h
    induction p using Projectivization.ind with
    | h v hv =>
      induction q using Projectivization.ind with
      | h w hw =>
        rw [fieldCoordinateMap_mk, fieldCoordinateMap_mk, right_mk_eq_mk_iff] at h
        obtain ⟨a, _, ha⟩ := h
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨a, funext fun i => ?_⟩
        exact (mul_comm a (w i)).trans (congrFun ha i)
  · intro p
    induction p using Projectivization.ind with
    | h v hv => exact ⟨Projectivization.mk F v hv, fieldCoordinateMap_mk F ι v hv⟩

end JointGeometry.Projective
