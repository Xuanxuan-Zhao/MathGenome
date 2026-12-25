import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RealizationEquations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Realization
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_01
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

namespace JointGeometry.RealizationEquations

open RealizationSpec RealizationEquationsSpec
open MvPolynomial
open scoped BigOperators

open private coordinate pairing
  fixedMinors from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RealizationEquations

noncomputable abbrev constraints := @RealizationEquationsSpec.constraints
noncomputable abbrev conjunctive := @RealizationEquationsSpec.conjunctive
noncomputable abbrev assignmentOfCoordinates := @RealizationEquationsSpec.assignmentOfCoordinates

private theorem forall_mem_iff_get {α : Type*} (xs : List α) (Q : α → Prop) :
    (∀ x ∈ xs, Q x) ↔ ∀ i : Fin xs.length, Q (xs.get i) := by
  constructor
  · intro h i
    exact h _ (List.getElem_mem i.isLt)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact h ⟨i, hi⟩

private theorem exists_mem_iff_get {α : Type*} (xs : List α) (Q : α → Prop) :
    (∃ x ∈ xs, Q x) ↔ ∃ i : Fin xs.length, Q (xs.get i) := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨i, hi⟩, h⟩
  · rintro ⟨i, h⟩
    exact ⟨xs.get i, List.getElem_mem i.isLt, h⟩

private theorem exists_sum_mul_eq_one {F : Type*} [Field F] {n : ℕ} (f : Fin n → F) :
    (∃ i, f i ≠ 0) ↔ ∃ z : Fin n → F, (∑ i, z i * f i) = 1 := by
  classical
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨fun i => if i = k then (f k)⁻¹ else 0, ?_⟩
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro i _ hi
      simp [hi]
    · simp
  · rintro ⟨z, hz⟩
    by_contra! h
    simp [h] at hz

theorem conjunctive_correct : conjunctiveCorrect := by
  intro I A F _ _ b x T
  classical
  have hclause (z : Aux T → F) (i : Fin T.nonzero.length) :
      ((∑ j : Fin (T.nonzero.get i).length,
          X (Sum.inr ⟨i, j⟩) * rename Sum.inl ((T.nonzero.get i).get j)) - 1 :
        MvPolynomial (I ⊕ Aux T) A).eval₂ b (Sum.elim x z) = 0 ↔
      (∑ j : Fin (T.nonzero.get i).length,
        z ⟨i, j⟩ * ((T.nonzero.get i).get j).eval₂ b x) = 1 := by
    change eval₂Hom b (Sum.elim x z) _ = 0 ↔ _
    simp only [map_sub, map_sum, map_mul, map_one, eval₂Hom_X', eval₂Hom_rename,
      Function.comp_def, Sum.elim_inr, Sum.elim_inl, sub_eq_zero]
    rfl
  have hsystem (z : Aux T → F) :
      (∀ p ∈ conjunctive T, p.eval₂ b (Sum.elim x z) = 0) ↔
      (∀ p ∈ T.equations, p.eval₂ b x = 0) ∧
      (∀ i : Fin T.nonzero.length, (∑ j : Fin (T.nonzero.get i).length,
        z ⟨i, j⟩ * ((T.nonzero.get i).get j).eval₂ b x) = 1) := by
    simp only [conjunctive, RealizationEquationsSpec.conjunctive, List.forall_mem_append,
      List.forall_mem_map, eval₂_rename, Sum.elim_comp_inl]
    rw [and_congr_right_iff]
    intro _
    simp only [List.mem_ofFn, forall_exists_index]
    exact ⟨fun h i => (hclause z i).mp (h _ i rfl),
      fun h p i hi => hi ▸ (hclause z i).mpr (h i)⟩
  simp only [Satisfies, hsystem]
  rw [forall_mem_iff_get T.nonzero]
  constructor
  · rintro ⟨he, hn⟩
    have hz (i : Fin T.nonzero.length) := (exists_sum_mul_eq_one _).mp
      ((exists_mem_iff_get _ _).mp (hn i))
    choose z hz using hz
    exact ⟨fun ij => z ij.1 ij.2, he, hz⟩
  · rintro ⟨z, he, hz⟩
    exact ⟨he, fun i => (exists_mem_iff_get _ _).mpr
      ((exists_sum_mul_eq_one _).mpr ⟨fun j => z ⟨i, j⟩, hz i⟩)⟩

section Geometry

variable {F : Type*} [Field F]

private theorem all_minors_zero_iff {u v : Coordinates F} (hu : u ≠ 0) :
    (∀ i j, u i * v j - u j * v i = 0) ↔ ∃ a : F, v = a • u := by
  classical
  constructor
  · intro h
    have hne : ∃ k, u k ≠ 0 := by
      by_contra! hn
      exact hu (funext hn)
    obtain ⟨k, hk⟩ := hne
    refine ⟨v k / u k, funext fun j => ?_⟩
    change v j = v k / u k * u j
    rw [div_mul_eq_mul_div, eq_div_iff hk]
    simpa [mul_comm] using sub_eq_zero.mp (h k j)
  · rintro ⟨a, rfl⟩ i j
    change u i * (a * u j) - u j * (a * u i) = 0
    ring

private theorem point_eq_iff_minors (u v : NonzeroCoordinates F) :
    pointOfCoordinates u = pointOfCoordinates v ↔
      ∀ i j, u.val i * v.val j - u.val j * v.val i = 0 := by
  rw [all_minors_zero_iff u.property]
  unfold pointOfCoordinates
  rw [eq_comm, Projectivization.mk_eq_mk_iff']
  exact exists_congr fun _ => eq_comm

private theorem dot_ne_zero (u : NonzeroCoordinates F) :
    dotProductEquiv F (Fin 3) u.val ≠ 0 := by
  intro h
  exact u.property ((dotProductEquiv F (Fin 3)).injective (h.trans (map_zero _).symm))

private theorem line_eq_iff_minors (u v : NonzeroCoordinates F) :
    lineOfCoordinates u = lineOfCoordinates v ↔
      ∀ i j, u.val i * v.val j - u.val j * v.val i = 0 := by
  rw [all_minors_zero_iff u.property]
  rw [Subtype.ext_iff]
  change LinearMap.ker (dotProductEquiv F (Fin 3) u.val) =
    LinearMap.ker (dotProductEquiv F (Fin 3) v.val) ↔ _
  rw [Projective.kernel_eq_iff _ _ (dot_ne_zero u) (dot_ne_zero v)]
  constructor
  · rintro ⟨a, _, ha⟩
    refine ⟨a, (dotProductEquiv F (Fin 3)).injective ?_⟩
    simpa only [map_smul] using ha
  · rintro ⟨a, ha⟩
    have hne : a ≠ 0 := fun h => v.property (by simpa [h] using ha)
    exact ⟨a, hne, by rw [ha, map_smul]⟩

private theorem incident_iff_pairing (u v : NonzeroCoordinates F) :
    Incident (pointOfCoordinates u) (lineOfCoordinates v) ↔
      (∑ k, v.val k * u.val k) = 0 :=
  Projective.incidence_iff (dotProductEquiv F (Fin 3) v.val) u.val u.property

theorem assignment_representable : assignmentRepresentable := by
  intro F P L _ a
  classical
  have hp (i : P) : ∃ v : NonzeroCoordinates F, pointOfCoordinates v = a.point i := by
    induction a.point i using Projectivization.ind with
    | h v hv => exact ⟨⟨v, hv⟩, rfl⟩
  have hl (i : L) : ∃ v : NonzeroCoordinates F, lineOfCoordinates v = a.line i := by
    let U := (a.line i).val
    have hU : Module.finrank F U = 2 := (a.line i).property
    have hdim : Module.finrank F (Coordinates F) = 3 := Module.finrank_fin_fun F
    have hsum := Submodule.finrank_quotient_add_finrank U
    have hh : Projective.IsHyperplane U := by
      change Module.finrank F (Coordinates F ⧸ U) = 1
      omega
    obtain ⟨f, hf, hk⟩ := (Projective.hyperplane_iff_kernel U).mp hh
    let v := (dotProductEquiv F (Fin 3)).symm f
    have hv : v ≠ 0 := fun h => hf ((dotProductEquiv F (Fin 3)).symm.injective
      (h.trans (map_zero _).symm))
    refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
    change LinearMap.ker (dotProductEquiv F (Fin 3) v) = U
    simpa [v] using hk
  choose p hp using hp
  choose l hl using hl
  refine ⟨p, l, ?_⟩
  rcases a with ⟨ap, al⟩
  change Assignment.mk (fun i => pointOfCoordinates (p i))
    (fun j => lineOfCoordinates (l j)) = Assignment.mk ap al
  rw [funext hp, funext hl]


variable {P L : Type*} {S : Subfield F}

private theorem eval_pairing (p : P → Coordinates F) (l : L → Coordinates F) (q : P × L) :
    (pairing (A := S) q).eval₂ S.subtype (valuation p l) =
      ∑ k, l q.2 k * p q.1 k := by
  simp [pairing, coordinate, eval₂_mul, eval₂_X, valuation]

private theorem eval_minors_zero_iff (x : Variables P L → F)
    (u v : Fin 3 → MvPolynomial (Variables P L) S) :
    (∀ f ∈ minors u v, f.eval₂ S.subtype x = 0) ↔
      ∀ i j, (u i).eval₂ S.subtype x * (v j).eval₂ S.subtype x -
        (u j).eval₂ S.subtype x * (v i).eval₂ S.subtype x = 0 := by
  simp only [minors, List.forall_mem_flatMap, List.forall_mem_map, List.mem_finRange,
    forall_const]
  change (∀ i j, eval₂Hom S.subtype x _ = 0) ↔ _
  simp only [map_sub, map_mul, coe_eval₂Hom]

private theorem eval_minors_nonzero_iff (x : Variables P L → F)
    (u v : Fin 3 → MvPolynomial (Variables P L) S) :
    (∃ f ∈ minors u v, f.eval₂ S.subtype x ≠ 0) ↔
      ¬ ∀ i j, (u i).eval₂ S.subtype x * (v j).eval₂ S.subtype x -
        (u j).eval₂ S.subtype x * (v i).eval₂ S.subtype x = 0 := by
  classical
  rw [← eval_minors_zero_iff]
  push Not
  rfl

private theorem eval_coordinates_nonzero_iff
    (x : Variables P L → F) (a : P ⊕ L) :
    (∃ f ∈ List.ofFn (coordinate (A := S) a), f.eval₂ S.subtype x ≠ 0) ↔
      (fun i => x (a, i)) ≠ 0 := by
  classical
  rw [exists_mem_iff_get]
  simp only [List.get_eq_getElem, List.getElem_ofFn, coordinate, eval₂_X]
  exact ⟨fun ⟨i, hi⟩ h => hi (congrFun h i), fun h => by
    by_contra! hz
    exact h (funext hz)⟩

theorem constraints_correct : constraintsCorrect := by
  intro F P L _ S _ _ G p l
  classical
  simp only [Satisfies, RealizationEquationsSpec.constraints,
    List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    Finset.mem_toList, Finset.mem_univ, forall_const, eval_coordinates_nonzero_iff,
    eval_pairing, List.mem_singleton, exists_eq_left, fixedMinors,
    eval_minors_zero_iff, eval_minors_nonzero_iff, coordinate, eval₂_X, eval₂_C, valuation,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨⟨hi, hfp⟩, hfl⟩, ⟨⟨⟨hn, hni⟩, hdp⟩, hdl⟩⟩
    have hp (i : P) : p i ≠ 0 := hn (Sum.inl i)
    have hl (j : L) : l j ≠ 0 := hn (Sum.inr j)
    refine ⟨hp, hl, ?_⟩
    refine ⟨fun q h => (incident_iff_pairing _ _).mpr (hi q h),
      fun q h => (not_congr (incident_iff_pairing _ _)).mpr (hni q h),
      fun q h => (not_congr (point_eq_iff_minors _ _)).mpr (hdp q h),
      fun q h => (not_congr (line_eq_iff_minors _ _)).mpr (hdl q h),
      fun q h => (point_eq_iff_minors _ _).mpr (hfp q h),
      fun q h => (line_eq_iff_minors _ _).mpr (hfl q h)⟩
  · rintro ⟨hp, hl, hi, hni, hdp, hdl, hfp, hfl⟩
    have hn (a : P ⊕ L) : (fun i => Sum.elim p l a i) ≠ 0 := by
      cases a with
      | inl i => exact hp i
      | inr j => exact hl j
    exact ⟨⟨⟨fun q h => (incident_iff_pairing _ _).mp (hi q h),
      fun q h => (point_eq_iff_minors _ _).mp (hfp q h)⟩,
      fun q h => (line_eq_iff_minors _ _).mp (hfl q h)⟩,
      ⟨⟨⟨hn, fun q h => (not_congr (incident_iff_pairing _ _)).mp (hni q h)⟩,
      fun q h => (not_congr (point_eq_iff_minors _ _)).mp (hdp q h)⟩,
      fun q h => (not_congr (line_eq_iff_minors _ _)).mp (hdl q h)⟩⟩

/-- For an assignment of nonzero representatives, the polynomial conditions depend
only on the geometric classes they represent. -/
theorem satisfies_iff_isRealization [Finite P] [Finite L] (G : Configuration S P L)
    (p : P → NonzeroCoordinates F) (l : L → NonzeroCoordinates F) :
    Satisfies S.subtype (valuation (fun i => (p i).val) (fun j => (l j).val)) (constraints G) ↔
      IsRealization G (assignmentOfCoordinates p l) := by
  rw [constraints_correct G]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨fun i => (p i).property, fun j => (l j).property, h⟩⟩

end Geometry
end JointGeometry.RealizationEquations
