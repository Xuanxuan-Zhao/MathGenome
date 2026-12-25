import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_CoordinatePlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Configurations
import Mathlib.Tactic.Module

/-! Pappus's theorem for the point-line model over a field. -/

namespace JointGeometry.CoordinatePlane

private theorem exists_line_through (P : ProjectivePlane) (p q : P.Point) :
    ∃ l : P.Line, P.Incident p l ∧ P.Incident q l := by
  classical
  by_cases hpq : p = q
  · subst q
    obtain ⟨a, b, c, d, h⟩ := P.exists_quadrangle
    by_cases hpa : p = a
    · subst a
      have hab : p ≠ b := h.1.1
      have hp := (P.toIncidenceStructure.join_eq_iff P.unique_join hab _).mp rfl
      exact ⟨P.join hab, hp.1, hp.1⟩
    · have hp := (P.toIncidenceStructure.join_eq_iff P.unique_join hpa _).mp rfl
      exact ⟨P.join hpa, hp.1, hp.1⟩
  · exact ⟨P.join hpq, (P.toIncidenceStructure.join_eq_iff P.unique_join hpq _).mp rfl⟩

private theorem collinear_of_repeat {P : ProjectivePlane} {p q r : P.Point}
    (h : p = q ∨ p = r ∨ q = r) : P.toIncidenceStructure.Collinear p q r := by
  rcases h with h | h | h
  · subst q
    obtain ⟨l, hp, hr⟩ := exists_line_through P p r
    exact ⟨l, hp, hp, hr⟩
  · subst r
    obtain ⟨l, hp, hq⟩ := exists_line_through P p q
    exact ⟨l, hp, hq, hp⟩
  · subst r
    obtain ⟨l, hp, hq⟩ := exists_line_through P p q
    exact ⟨l, hp, hq, hq⟩

private theorem meet_comm {P : ProjectivePlane} {l m : P.Line} (h : l ≠ m) :
    P.meet h = P.meet h.symm := by
  exact (P.meet_eq_iff h.symm _).mpr ((P.meet_eq_iff h _).mp rfl).symm

private theorem cross_meet_of_shared_a {P : ProjectivePlane} (C : PappusConfiguration P)
    {i j : Fin 3}
    (h : P.join (C.distinctAB i j) ≠ P.join (C.distinctAB j i))
    (hi : P.Incident (C.a i) C.supportB) : P.meet h = C.b i := by
  have hl : C.supportB = P.join (C.distinctAB i j) :=
    (P.toIncidenceStructure.join_eq_iff P.unique_join _ _).mpr ⟨hi, C.onSupportB j⟩
  apply Eq.symm
  apply (P.meet_eq_iff h _).mpr
  exact ⟨hl ▸ C.onSupportB i,
    ((P.toIncidenceStructure.join_eq_iff P.unique_join (C.distinctAB j i) _).mp rfl).2⟩

private theorem cross_meet_of_shared_b {P : ProjectivePlane} (C : PappusConfiguration P)
    {i j : Fin 3}
    (h : P.join (C.distinctAB i j) ≠ P.join (C.distinctAB j i))
    (hi : P.Incident (C.b i) C.supportA) : P.meet h = C.a i := by
  have hl : C.supportA = P.join (C.distinctAB j i) :=
    (P.toIncidenceStructure.join_eq_iff P.unique_join _ _).mpr ⟨C.onSupportA j, hi⟩
  apply Eq.symm
  apply (P.meet_eq_iff h _).mpr
  exact ⟨((P.toIncidenceStructure.join_eq_iff P.unique_join (C.distinctAB i j) _).mp rfl).1,
    hl ▸ C.onSupportA i⟩

private theorem collinear_of_shared_a {P : ProjectivePlane} (C : PappusConfiguration P)
    (i : Fin 3) (hi : P.Incident (C.a i) C.supportB) :
    P.toIncidenceStructure.Collinear C.crossMeet12 C.crossMeet13 C.crossMeet23 := by
  apply collinear_of_repeat
  fin_cases i
  · exact Or.inl ((cross_meet_of_shared_a C C.crossLines12_ne hi).trans
      (cross_meet_of_shared_a C C.crossLines13_ne hi).symm)
  · exact Or.inr (Or.inl ((meet_comm C.crossLines12_ne).trans
      ((cross_meet_of_shared_a C C.crossLines12_ne.symm hi).trans
        (cross_meet_of_shared_a C C.crossLines23_ne hi).symm)))
  · exact Or.inr (Or.inr ((meet_comm C.crossLines13_ne).trans
      ((cross_meet_of_shared_a C C.crossLines13_ne.symm hi).trans
        ((meet_comm C.crossLines23_ne).trans
          (cross_meet_of_shared_a C C.crossLines23_ne.symm hi)).symm)))

private theorem collinear_of_shared_b {P : ProjectivePlane} (C : PappusConfiguration P)
    (i : Fin 3) (hi : P.Incident (C.b i) C.supportA) :
    P.toIncidenceStructure.Collinear C.crossMeet12 C.crossMeet13 C.crossMeet23 := by
  apply collinear_of_repeat
  fin_cases i
  · exact Or.inl ((cross_meet_of_shared_b C C.crossLines12_ne hi).trans
      (cross_meet_of_shared_b C C.crossLines13_ne hi).symm)
  · exact Or.inr (Or.inl ((meet_comm C.crossLines12_ne).trans
      ((cross_meet_of_shared_b C C.crossLines12_ne.symm hi).trans
        (cross_meet_of_shared_b C C.crossLines23_ne hi).symm)))
  · exact Or.inr (Or.inr ((meet_comm C.crossLines13_ne).trans
      ((cross_meet_of_shared_b C C.crossLines13_ne.symm hi).trans
        ((meet_comm C.crossLines23_ne).trans
          (cross_meet_of_shared_b C C.crossLines23_ne.symm hi)).symm)))

section Coordinates

open scoped LinearAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private theorem rep_mem_iff {p : Projectivization F V} {S : Submodule F V} :
    p.rep ∈ S ↔ p.submodule ≤ S := by
  rw [p.submodule_eq, Submodule.span_singleton_le_iff_mem]

/-- On the line spanned by `o` and `u`, normalize the coefficient of `u` to one. -/
private theorem normalized_rep [FiniteDimensional F V]
    {S T : Submodule F V} (hS : Module.finrank F S = 2)
    (o u p : Projectivization F V)
    (hoS : o.submodule ≤ S) (hoT : o.submodule ≤ T)
    (huS : u.submodule ≤ S) (huT : ¬ u.submodule ≤ T)
    (hpS : p.submodule ≤ S) (hpT : ¬ p.submodule ≤ T) :
    ∃ k : F, ∃ hn : k • o.rep + u.rep ≠ 0, Projectivization.mk F _ hn = p := by
  have hou : o ≠ u := fun h => huT (h ▸ hoT)
  have hspan : o.submodule ⊔ u.submodule = S := by
    have hr : Module.finrank F ↥(o.submodule ⊔ u.submodule) = 2 :=
      (Projective.line_through_points o u hou).1
    exact Submodule.eq_of_le_of_finrank_le (sup_le hoS huS) (hS.trans_le hr.ge)
  have hp : p.rep ∈ o.submodule ⊔ u.submodule :=
    hspan.symm ▸ rep_mem_iff.mpr hpS
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hp
  rw [o.submodule_eq] at hx
  rw [u.submodule_eq] at hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hb : b ≠ 0 := by
    intro hz
    apply hpT
    apply rep_mem_iff.mp
    rw [← hxy, hz, zero_smul, add_zero]
    exact T.smul_mem _ (rep_mem_iff.mpr hoT)
  have he : b • ((b⁻¹ * a) • o.rep + u.rep) = p.rep := by
    rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hb, one_mul, hxy]
  have hn : (b⁻¹ * a) • o.rep + u.rep ≠ 0 := by
    intro hz
    exact p.rep_nonzero (by simpa [hz] using he.symm)
  refine ⟨b⁻¹ * a, hn, ?_⟩
  rw [← p.mk_rep]
  exact ((Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨b, he⟩).symm

private theorem cross_vector_eq (a b c d : F) (o u v : V) :
    ((a * c - b * d) • o + (c - d) • u + (a - b) • v) =
      (c - d) • (a • o + u) + (a - b) • (d • o + v) := by
  module

private theorem pappus_off_supports [FiniteDimensional F V]
    (hj hm hq) (C : PappusConfiguration (ProjectivePlane.mk (incidence F V) hj hm hq))
    (ha : ∀ i, ¬ (C.a i).submodule ≤ C.supportB.val)
    (hb : ∀ i, ¬ (C.b i).submodule ≤ C.supportA.val) :
    (incidence F V).Collinear C.crossMeet12 C.crossMeet13 C.crossMeet23 := by
  let P : ProjectivePlane := ⟨incidence F V, hj, hm, hq⟩
  let O := P.meet C.supports_ne
  have hO := (P.meet_eq_iff C.supports_ne O).mp rfl
  let u := (C.a 0).rep
  let v := (C.b 0).rep
  let o := O.rep
  have hu : u ∉ C.supportB.val := fun h => ha 0 (rep_mem_iff.mp h)
  have hv : v ∈ C.supportB.val := rep_mem_iff.mpr (C.onSupportB 0)
  have ho : o ∈ C.supportB.val := rep_mem_iff.mpr hO.2
  choose a an ha' using fun i =>
    normalized_rep C.supportA.property O (C.a 0) (C.a i)
      hO.1 hO.2 (C.onSupportA 0) (ha 0) (C.onSupportA i) (ha i)
  choose b bn hb' using fun i =>
    normalized_rep C.supportB.property O (C.b 0) (C.b i)
      hO.2 hO.1 (C.onSupportB 0) (hb 0) (C.onSupportB i) (hb i)
  change ∀ i, Projectivization.mk F (a i • o + u) (an i) = C.a i at ha'
  change ∀ i, Projectivization.mk F (b i • o + v) (bn i) = C.b i at hb'
  have b_injective : Function.Injective b := by
    intro i j he
    apply C.injectiveB
    rw [← hb' i, ← hb' j]
    congr 1
    rw [he]
  let x (i j : Fin 3) := (a i * b i - a j * b j) • o +
    (b i - b j) • u + (a i - a j) • v
  have hx (i j : Fin 3) (hij : i ≠ j) : x i j ≠ 0 := by
    intro hz
    have hcoef : b i - b j ≠ 0 :=
      sub_ne_zero.mpr (fun h => hij (b_injective h))
    have hmem : (b i - b j) • u ∈ C.supportB.val := by
      have he : (b i - b j) • u =
          x i j - (a i * b i - a j * b j) • o - (a i - a j) • v := by
        dsimp [x]
        abel
      rw [he, hz]
      exact C.supportB.val.sub_mem
        (C.supportB.val.sub_mem C.supportB.val.zero_mem (C.supportB.val.smul_mem _ ho))
        (C.supportB.val.smul_mem _ hv)
    apply hu
    simpa [smul_smul, inv_mul_cancel₀ hcoef] using
      C.supportB.val.smul_mem ((b i - b j)⁻¹) hmem
  have join_mem (i j : Fin 3) : x i j ∈ (P.join (C.distinctAB i j)).val := by
    obtain ⟨hA, hB⟩ :=
      (P.toIncidenceStructure.join_eq_iff P.unique_join (C.distinctAB i j) _).mp rfl
    let l := P.join (C.distinctAB i j)
    change P.Incident (C.a i) l at hA
    change P.Incident (C.b j) l at hB
    rw [← ha' i] at hA
    rw [← hb' j] at hB
    have ha_mem := (Projective.mem_pointSet_mk l.val _ (an i)).mp hA
    have hb_mem := (Projective.mem_pointSet_mk l.val _ (bn j)).mp hB
    rw [show x i j = _ from cross_vector_eq (a i) (a j) (b i) (b j) o u v]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha_mem) (Submodule.smul_mem _ _ hb_mem)
  have meet_rep {i j : Fin 3} (hij : i ≠ j)
      (h : P.join (C.distinctAB i j) ≠ P.join (C.distinctAB j i)) :
      Projectivization.mk F (x i j) (hx i j hij) = P.meet h := by
    apply (P.meet_eq_iff h _).mpr
    constructor
    · exact (Projective.mem_pointSet_mk _ _ _).mpr (join_mem i j)
    · apply (Projective.mem_pointSet_mk _ _ _).mpr
      have he : x i j = -x j i := by
        dsimp [x]
        module
      rw [he]
      exact Submodule.neg_mem _ (join_mem j i)
  have h12 := meet_rep (by decide : (0 : Fin 3) ≠ 1) C.crossLines12_ne
  have h13 := meet_rep (by decide : (0 : Fin 3) ≠ 2) C.crossLines13_ne
  have h23 := meet_rep (by decide : (1 : Fin 3) ≠ 2) C.crossLines23_ne
  obtain ⟨l, h₁, h₂⟩ := exists_line_through P C.crossMeet12 C.crossMeet23
  refine ⟨l, h₁, ?_, h₂⟩
  change P.Incident (P.meet C.crossLines13_ne) l
  rw [← h13]
  apply (Projective.mem_pointSet_mk _ _ _).mpr
  change P.Incident (P.meet C.crossLines12_ne) l at h₁
  change P.Incident (P.meet C.crossLines23_ne) l at h₂
  rw [← h12] at h₁
  rw [← h23] at h₂
  have h₁' := (Projective.mem_pointSet_mk _ _ _).mp h₁
  have h₂' := (Projective.mem_pointSet_mk _ _ _).mp h₂
  have he : x 0 2 = x 0 1 + x 1 2 := by
    dsimp [x]
    module
  rw [he]
  exact l.val.add_mem h₁' h₂'

end Coordinates

/-- The coordinate projective plane over a commutative field is Pappian. -/
theorem pappian : PappusSpec.coordinatePappus := by
  classical
  intro F V _ _ _ hV P hP
  let : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  cases P with
  | mk I hj hm hq =>
    cases hP
    intro C
    by_cases ha : ∃ i, (incidence F V).Incident (C.a i) C.supportB
    · obtain ⟨i, hi⟩ := ha
      exact collinear_of_shared_a C i hi
    by_cases hb : ∃ i, (incidence F V).Incident (C.b i) C.supportA
    · obtain ⟨i, hi⟩ := hb
      exact collinear_of_shared_b C i hi
    exact pappus_off_supports hj hm hq C (fun i hi => ha ⟨i, hi⟩)
      (fun i hi => hb ⟨i, hi⟩)

end JointGeometry.CoordinatePlane
