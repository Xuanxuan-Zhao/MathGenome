import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Scalars
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Coordinates
import Mathlib.Algebra.Field.Opposite

namespace JointGeometry.CoordinateSpec

open scoped IsMulCommutative
open private incident_join line_eq_join_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Onto
open private eq_of_parallel_of_incident dilation_mul from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Regular
open private RegularDirections.eval_bijective RegularDirections.mem_direction_of_moves
  RegularDirections.parallel_of_mem_direction RegularDirections.eq_zero_of_distinct_directions
  difference_moves from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Scalars

universe u v

set_option linter.checkUnivs false in
abbrev rightScale : rightScaleType.{u, v} := rightScaleValue

variable {A : AffinePlane.{u, v}} {T : Subgroup (Equiv.Perm A.Point)}
  {Td : A.Direction → Subgroup T} [IsMulCommutative T]
  (h : ScalarSpec.RegularDirections A T Td)

include h

omit [IsMulCommutative T] in
private theorem conjugate_translation (f : Equiv.Perm A.Point)
    (hf : A.IsDilation f) (t : T) : f * t.val * f⁻¹ ∈ T := by
  have ht := (h.translation t.val).1 t.property
  apply (h.translation _).2
  refine ⟨dilation_mul A (dilation_mul A hf ht.1) (AffinePlane.IsDilation.symm A hf), ?_⟩
  rcases ht.2 with he | hfree
  · change t.val = 1 at he
    left
    change f * t.val * f⁻¹ = 1
    rw [he, mul_one, mul_inv_cancel]
  · right
    intro X hX
    apply hfree (f.symm X)
    have hX' : X = f (t.val (f.symm X)) := hX
    simpa only [Equiv.symm_apply_apply] using congrArg f.symm hX'

private def conjugate (f : Equiv.Perm A.Point) (hf : A.IsDilation f) :
    ScalarSpec.scalars Td :=
  ⟨{ toFun := fun t => Additive.ofMul ⟨_, conjugate_translation h f hf t.toMul⟩
     map_zero' := by
       apply Subtype.ext
       change f * 1 * f⁻¹ = 1
       simp
     map_add' := fun t s => by
       apply Subtype.ext
       exact (MulAut.conj f).map_mul t.toMul.val s.toMul.val },
    fun d => Quot.inductionOn d fun l t ht => by
      change t.toMul ∈ Td (A.direction l) at ht
      let s : T := ⟨f * t.toMul.val * f⁻¹, conjugate_translation h f hf t.toMul⟩
      change s ∈ Td (A.direction l)
      apply (h.directional l s).2
      refine ⟨(h.translation _).1 s.property, fun X hX => ?_⟩
      have hpre : f.symm X ≠ t.toMul.val (f.symm X) := by
        intro he
        apply hX
        change X = f (t.toMul.val (f.symm X))
        rw [← he, f.apply_symm_apply]
      have hpar := ((h.directional l t.toMul).1 ht).2 _ hpre
      have image_parallel {U V W Z : A.Point} (hne : U ≠ V) (hout : W ≠ Z)
          (hW : f U = W) (hZ : f V = Z) : A.Parallel (A.join hne) (A.join hout) := by
        subst W
        subst Z
        exact hf hne
      have hmap := image_parallel hpre hX (f.apply_symm_apply X) rfl
      exact A.parallel_equivalence.trans (A.parallel_equivalence.symm hmap) hpar⟩

omit [IsMulCommutative T] h in
theorem conjugation_scalar : conjugationScalar.{u, v} := by
  intro A T _ Td h f hf
  let k := conjugate h f hf
  let μ := conjugate h f⁻¹ (AffinePlane.IsDilation.symm A hf)
  have hmul : k * μ = 1 := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro t
    apply Subtype.ext
    change f * (f⁻¹ * t.toMul.val * (f⁻¹)⁻¹) * f⁻¹ = t.toMul.val
    simp [← mul_assoc]
  have hmul' : μ * k = 1 := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro t
    apply Subtype.ext
    change f⁻¹ * (f * t.toMul.val * f⁻¹) * (f⁻¹)⁻¹ = t.toMul.val
    simp [← mul_assoc]
  exact ⟨k, ⟨⟨k, μ, hmul, hmul'⟩, rfl⟩, fun _ => rfl⟩

omit [IsMulCommutative T] in
private theorem displacement_mem_iff {t : Additive T} {X Y : A.Point} {l : A.Line}
    (hX : A.Incident X l) (ht : t.toMul • X = Y) :
    t ∈ (Td (A.direction l)).toAddSubgroup ↔ A.Incident Y l := by
  by_cases hXY : X = Y
  · have he : t = 0 := (RegularDirections.eval_bijective h X).1 (ht.trans hXY.symm)
    rw [he]
    exact iff_of_true ((Td _).toAddSubgroup.zero_mem) (hXY ▸ hX)
  constructor
  · intro hm
    have hpar := RegularDirections.parallel_of_mem_direction h hXY ht hm
    have hj := incident_join A hXY
    exact (eq_of_parallel_of_incident A hpar hj.1 hX) ▸ hj.2
  · intro hY
    have he := (line_eq_join_iff A hXY l).2 ⟨hX, hY⟩
    rw [he]
    exact RegularDirections.mem_direction_of_moves h hXY ht

omit [IsMulCommutative T] h in
theorem direction_orbit : directionOrbit.{u, v} := by
  intro A T _ Td h O hr d t ht htd u
  constructor
  · intro hud
    by_cases hu : u = 0
    · exact ⟨0, hu.trans (map_zero (0 : AddMonoid.End (Additive T))).symm⟩
    obtain ⟨l, ⟨hOl, hl⟩, _⟩ := A.existsUnique_direction_through d O
    have radial (s : Additive T) (hs : s ≠ 0) (hsd : s ∈ (Td d).toAddSubgroup) :
        A.Incident (s.toMul • O) l ∧ s.toMul • O ≠ O := by
      refine ⟨(displacement_mem_iff h hOl rfl).1 (hl.symm ▸ hsd), ?_⟩
      exact fun he => hs ((RegularDirections.eval_bijective h O).1 he)
    obtain ⟨f, hf, hfO, hft⟩ := hr l _ _ hOl (radial t ht htd).1
      (radial u hu hud).1 (radial t ht htd).2 (radial u hu hud).2
    obtain ⟨k, _, hk⟩ := conjugation_scalar A T Td h f hf
    refine ⟨MulOpposite.op k, ?_⟩
    change u = k.val t
    apply (RegularDirections.eval_bijective h O).1
    have hsymm : f.symm O = O := (congrArg f.symm hfO.symm).trans (f.symm_apply_apply O)
    change u.toMul.val O = (k.val t).toMul.val O
    rw [hk]
    change u.toMul.val O = f (t.toMul.val (f.symm O))
    rw [hsymm]
    exact hft.symm
  · rintro ⟨a, rfl⟩
    exact a.unop.property d t htd

omit [IsMulCommutative T] h in
theorem affine_line_coordinates : affineLineCoordinates.{u, v} := by
  intro A T _ Td h O hr
  let ev := Equiv.ofBijective (fun t : Additive T => t.toMul • O) (RegularDirections.eval_bijective h O)
  let τ := ev.symm
  refine ⟨τ, ev.apply_symm_apply, fun X Y Z hXY => ?_⟩
  have moves (Y : A.Point) : (τ Y - τ X).toMul • X = Y := by
    calc
      _ = (τ Y - τ X).toMul • ev (τ X) := by rw [ev.apply_symm_apply]
      _ = ev (τ Y) := difference_moves (τ X) (τ Y) O
      _ = Y := ev.apply_symm_apply Y
  have hn : τ Y - τ X ≠ 0 := sub_ne_zero.mpr (τ.injective.ne hXY.symm)
  have hX := (incident_join A hXY).1
  have hdir := direction_orbit A T Td h O hr _ _ hn (RegularDirections.mem_direction_of_moves h hXY (moves Y))
    (τ Z - τ X)
  rw [← displacement_mem_iff h hX (moves Z), hdir]
  exact exists_congr fun a => sub_eq_iff_eq_add'.trans (by rw [add_comm])

/-- The right scalar division ring with the opposite of the inherited
composition multiplication. -/
noncomputable abbrev rightScalarDivisionRing : DivisionRing (RightScalars Td) :=
  letI := ScalarSpec.divisionRing h
  inferInstance

/-- Translations in any two distinct directions give a basis, provided
both translations are nonzero. -/
theorem basis_of_directions (O : A.Point) (hr : RadialTransitivity A O)
    {d e : A.Direction} (hde : d ≠ e) {t s : Additive T}
    (ht : t ≠ 0) (hs : s ≠ 0)
    (htd : t ∈ (Td d).toAddSubgroup) (hse : s ∈ (Td e).toAddSubgroup) :
    letI := evaluationModule Td
    ∃ b : Module.Basis (Fin 2) (ScalarSpec.scalars Td) (Additive T), b 0 = t ∧ b 1 = s := by
  letI := evaluationModule Td
  let R := ScalarSpec.scalars Td
  let F : (Fin 2 → R) →ₗ[R] Additive T :=
    { toFun := fun c => c 0 • t + c 1 • s
      map_add' := fun c c' => by
        change (c 0 + c' 0) • t + (c 1 + c' 1) • s = _
        simp only [add_smul]
        ac_rfl
      map_smul' := fun a c => by
        change (a * c 0) • t + (a * c 1) • s = a • (c 0 • t + c 1 • s)
        simp only [mul_smul, smul_add] }
  have kernel (c : Fin 2 → R) (hc : F c = 0) : c = 0 := by
    change c 0 • t + c 1 • s = 0 at hc
    have hd : c 0 • t ∈ (Td d).toAddSubgroup := (c 0).property _ _ htd
    have he : c 1 • s ∈ (Td e).toAddSubgroup := (c 1).property _ _ hse
    have hn : -(c 0 • t) = c 1 • s := by
      have heq := congrArg (fun z : Additive T => -(c 0 • t) + z) hc
      simpa only [← add_assoc, neg_add_cancel, zero_add, add_zero] using heq.symm
    have hz : c 0 • t = 0 := by
      apply RegularDirections.eq_zero_of_distinct_directions h hde hd
      have hneg : -(c 0 • t) ∈ (Td e).toAddSubgroup := hn.symm ▸ he
      exact (Td e).toAddSubgroup.neg_mem_iff.mp hneg
    have hz' : c 1 • s = 0 := by
      rw [hz, zero_add] at hc
      exact hc
    have coeff_zero (k : R) (x : Additive T) (hx : x ≠ 0) (hkx : k • x = 0) : k = 0 := by
      by_contra hk
      have hinj := (ScalarSpec.nonzero_scalar_inverse A T Td h k hk).1.1
      exact hx (hinj (hkx.trans (map_zero k.val).symm))
    exact funext (Fin.forall_fin_two.2 ⟨coeff_zero _ t ht hz, coeff_zero _ s hs hz'⟩)
  have hF : Function.Bijective F := by
    constructor
    · intro a b hab
      apply sub_eq_zero.mp
      apply kernel
      rw [map_sub, hab, sub_self]
    · intro w
      let X := w.toMul • O
      obtain ⟨l, ⟨hOl, hld⟩, _⟩ := A.existsUnique_direction_through d O
      obtain ⟨m, ⟨hXm, hme⟩, _⟩ := A.existsUnique_direction_through e X
      have hpar : ¬ A.Parallel l m := by
        intro hp
        exact hde (hld.symm.trans (((A.direction_eq_iff l m).2 hp).trans hme))
      obtain ⟨B, ⟨hBl, hBm⟩, _⟩ := A.existsUnique_meet_of_not_parallel hpar
      obtain ⟨r, hrB, _⟩ := h.regular O B
      obtain ⟨q, hqX, _⟩ := h.regular B X
      have hrd : Additive.ofMul r ∈ (Td d).toAddSubgroup :=
        hld ▸ (displacement_mem_iff h hOl hrB).2 hBl
      have hqe : Additive.ofMul q ∈ (Td e).toAddSubgroup :=
        hme ▸ (displacement_mem_iff h hBm hqX).2 hXm
      obtain ⟨a, ha⟩ := (direction_orbit A T Td h O hr d t ht htd _).1 hrd
      obtain ⟨b, hb⟩ := (direction_orbit A T Td h O hr e s hs hse _).1 hqe
      refine ⟨fun i => if i = 0 then a.unop else b.unop, ?_⟩
      have heval : Additive.ofMul r + Additive.ofMul q = w := by
        rw [add_comm]
        apply (RegularDirections.eval_bijective h O).1
        change (q * r) • O = X
        rw [mul_smul, hrB, hqX]
      change rightScaleValue Td t a + rightScaleValue Td s b = w
      exact ha ▸ hb ▸ heval
  let E := LinearEquiv.ofBijective F hF
  refine ⟨Module.Basis.ofEquivFun E.symm, ?_, ?_⟩
  · change (Module.Basis.ofEquivFun E.symm : Fin 2 → Additive T) 0 = t
    rw [Module.Basis.coe_ofEquivFun]
    change (Pi.single (M := fun _ : Fin 2 => R) (0 : Fin 2) (1 : R) 0) • t + (Pi.single (M := fun _ : Fin 2 => R) (0 : Fin 2) (1 : R) 1) • s = t
    simp
  · change (Module.Basis.ofEquivFun E.symm : Fin 2 → Additive T) 1 = s
    rw [Module.Basis.coe_ofEquivFun]
    change (Pi.single (M := fun _ : Fin 2 => R) (1 : Fin 2) (1 : R) 0) • t + (Pi.single (M := fun _ : Fin 2 => R) (1 : Fin 2) (1 : R) 1) • s = s
    simp

omit [IsMulCommutative T] h in
theorem basis_in_directions : basisInDirections.{u, v} := by
  intro A T _ Td h O hr
  obtain ⟨X, Y, Z, hXY, hXZ, _, hXYZ⟩ := A.exists_triangle
  obtain ⟨t, ht, _⟩ := h.regular X Y
  obtain ⟨s, hs, _⟩ := h.regular X Z
  have ht0 : Additive.ofMul t ≠ 0 := by
    intro he
    have he' : t = 1 := he
    rw [he', one_smul] at ht
    exact hXY ht
  have hs0 : Additive.ofMul s ≠ 0 := by
    intro he
    have he' : s = 1 := he
    rw [he', one_smul] at hs
    exact hXZ hs
  have hde : A.direction (A.join hXY) ≠ A.direction (A.join hXZ) := by
    intro he
    have hpar := (A.direction_eq_iff _ _).1 he
    have hXYinc := incident_join A hXY
    have hXZinc := incident_join A hXZ
    have heq := eq_of_parallel_of_incident A hpar hXYinc.1 hXZinc.1
    exact hXYZ ⟨A.join hXY, hXYinc.1, hXYinc.2, heq.symm ▸ hXZinc.2⟩
  have htmem := RegularDirections.mem_direction_of_moves h hXY ht
  have hsmem := RegularDirections.mem_direction_of_moves h hXZ hs
  obtain ⟨b, hb0, hb1⟩ := basis_of_directions h O hr hde ht0 hs0 htmem hsmem
  exact ⟨_, _, b, hde, hb0.symm ▸ htmem, hb1.symm ▸ hsmem⟩

end JointGeometry.CoordinateSpec
