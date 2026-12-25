import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_CoordinatePlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_02_RightChart
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PlaneOrder
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_FieldPlane
import MathGenome.Internal.D07.Ch13.Existence
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projectivization.Cardinality

namespace JointGeometry.FieldPlane

open Projective

@[inherit_doc FieldPlaneSpec.rightLinePoint]
abbrev rightLinePoint := FieldPlaneSpec.rightLinePoint

theorem rightLinePoint_bijective (D : Type*) [DivisionRing D] :
    Function.Bijective (rightLinePoint D) := by
  constructor
  · intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        obtain ⟨a, ha, he⟩ := (right_mk_eq_mk_iff _ _ _ _).mp h
        have hfst : (1 : D) * a = 0 := congrArg Prod.fst he
        exact (ha (by simpa using hfst)).elim
    | some x =>
      cases y with
      | none =>
        obtain ⟨a, _, he⟩ := (right_mk_eq_mk_iff _ _ _ _).mp h
        have hfst : (0 : D) * a = 1 := congrArg Prod.fst he
        exact (zero_ne_one (by simpa only [zero_mul] using hfst)).elim
      | some y =>
        obtain ⟨a, _, he⟩ := (right_mk_eq_mk_iff _ _ _ _).mp h
        have hfst : (1 : D) * a = 1 := congrArg Prod.fst he
        have hsnd : y * a = x := congrArg Prod.snd he
        have ha : a = 1 := by simpa using hfst
        exact congrArg some (by simpa [ha] using hsnd.symm)
  · intro p
    induction p using Projectivization.ind with
    | h v hv =>
      obtain ⟨a, b⟩ := v
      by_cases ha : a = 0
      · subst a
        have hb : b ≠ 0 := fun he => hv (Prod.ext rfl he)
        refine ⟨none, ?_⟩
        symm
        exact (right_mk_eq_mk_iff _ _ _ _).mpr
          ⟨b, hb, Prod.ext (zero_mul b) (one_mul b)⟩
      · exact ⟨some (b * a⁻¹), (RightChart.right_normalize a b ha).symm⟩

/-- Projectivizing the vector subspace of a line gives exactly its incident points. -/
private noncomputable def lineProjectivization {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (L : Submodule K V) :
    Projectivization K L ≃ {p : Projectivization K V // p ∈ pointSet L} := by
  let f := Projectivization.map L.subtype Subtype.val_injective
  have hf (p : Projectivization K L) : f p ∈ pointSet L := by
    induction p using Projectivization.ind with
    | h v hv =>
      exact (mem_pointSet_mk L (v : V) (Subtype.val_injective.ne hv)).mpr v.property
  refine Equiv.ofBijective (fun p => ⟨f p, hf p⟩) ⟨?_, ?_⟩
  · intro p q hpq
    exact Projectivization.map_injective L.subtype Subtype.val_injective (congrArg Subtype.val hpq)
  · rintro ⟨p, hp⟩
    induction p using Projectivization.ind with
    | h v hv =>
      let w : L := ⟨v, (mem_pointSet_mk L v hv).mp hp⟩
      have hw : w ≠ 0 := fun h => hv (congrArg Subtype.val h)
      exact ⟨Projectivization.mk K w hw, Subtype.ext rfl⟩

theorem right_line_points : FieldPlaneSpec.rightLinePoints := by
  intro D _ l
  let coordinates : (D × D) ≃ₗ[Dᵐᵒᵖ] (Dᵐᵒᵖ × Dᵐᵒᵖ) :=
    RightChart.rightCoordinates.trans
      ((LinearEquiv.prodComm Dᵐᵒᵖ Dᵐᵒᵖ D).trans RightChart.rightCoordinates)
  let : Module.Finite Dᵐᵒᵖ (D × D) := coordinates.symm.finiteDimensional
  have hpair : Module.finrank Dᵐᵒᵖ (D × D) = 2 := by
    rw [coordinates.finrank_eq]
    simp
  let : Module.Finite Dᵐᵒᵖ l.val := Module.finite_of_finrank_eq_succ l.property
  let e : (D × D) ≃ₗ[Dᵐᵒᵖ] l.val := LinearEquiv.ofFinrankEq _ _ (hpair.trans l.property.symm)
  exact ⟨(Equiv.ofBijective (rightLinePoint D) (rightLinePoint_bijective D)).trans
    ((Equiv.ofBijective (projectivity e) (projectivity_bijective e)).trans
      (lineProjectivization l.val))⟩

instance fieldPlane_finite_points (F : Type*) [Field F] [Finite F] :
    Finite (CoordinatePlane.fieldPlane F).Point :=
  inferInstanceAs (Finite (Projectivization F (Fin 3 → F)))

instance fieldPlane_finite_lines (F : Type*) [Field F] [Finite F] :
    Finite (CoordinatePlane.fieldPlane F).Line :=
  Finite.of_injective (fun l => (l.val : Set (Fin 3 → F)))
    (SetLike.coe_injective.comp Subtype.val_injective)

theorem fieldPlane_hasOrder (F : Type*) [Field F] [Finite F] (q : ℕ)
    (hq : Nat.card F = q) : (CoordinatePlane.fieldPlane F).HasOrder q := by
  intro l
  calc
    Nat.card {p // (CoordinatePlane.fieldPlane F).Incident p l} =
        Nat.card (Projectivization F l.val) := Nat.card_congr (lineProjectivization l.val).symm
    _ = Nat.card F + 1 := Projectivization.card_of_finrank_two F l.val l.property
    _ = q + 1 := by rw [hq]

theorem prime_power_plane : FieldPlaneSpec.primePowerPlane := by
  intro p n hp hn
  obtain ⟨F, hField, hFinite, hcard⟩ := D07.Ch13.Existence.prime_power_existence p n hp hn
  let := hField
  let := hFinite
  exact ⟨F, hField, hFinite, hcard, CoordinatePlane.fieldPlane F, rfl, inferInstance,
    inferInstance, fieldPlane_hasOrder F (p ^ n) hcard⟩

end JointGeometry.FieldPlane
