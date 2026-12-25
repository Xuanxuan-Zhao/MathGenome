import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Onto
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Regular
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.AffinePlane

open private line_eq_join_iff incident_join from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Onto

universe u v

variable (A : AffinePlane.{u, v})

private theorem eq_of_parallel_of_incident {l m : A.Line} {X : A.Point}
    (h : A.toIncidenceStructure.Parallel l m) (hl : A.Incident X l) (hm : A.Incident X m) :
    l = m :=
  h.elim id fun hdisjoint => (hdisjoint ⟨X, hl, hm⟩).elim

private theorem isTranslation_one : A.IsTranslation (1 : Equiv.Perm A.Point) :=
  ⟨fun _ _ _ => Or.inl rfl, Or.inl rfl⟩

private theorem dilation_mul {t s : Equiv.Perm A.Point}
    (ht : A.IsDilation t) (hs : A.IsDilation s) : A.IsDilation (t * s) := by
  intro X Y h
  exact A.parallel_equivalence.trans (hs h) (ht (s.injective.ne h))

private theorem preserves_displacement_line {t : Equiv.Perm A.Point} (ht : A.IsDilation t)
    {X : A.Point} (hX : X ≠ t X) :
    ∀ Y : A.Point, A.Incident (t Y) (A.join hX) ↔ A.Incident Y (A.join hX) := by
  obtain ⟨m, hpar, hm⟩ := IsDilation.maps_line A ht (A.join hX)
  have hXinc := incident_join A hX
  have heq := A.eq_of_parallel_of_incident hpar hXinc.2 ((hm X).2 hXinc.1)
  rwa [← heq] at hm

/-- Any two nontrivial displacements of a translation are parallel. -/
theorem IsTranslation.displacements_parallel (t : Equiv.Perm A.Point) (ht : A.IsTranslation t)
    (X Y : A.Point) (hX : X ≠ t X) (hY : Y ≠ t Y) :
    A.toIncidenceStructure.Parallel (A.join hX) (A.join hY) := by
  rcases ht.2 with he | hfree
  · exact (hX (congrArg (fun f : Equiv.Perm A.Point => f X) he).symm).elim
  by_contra hpar
  obtain ⟨Z, hZ, huniq⟩ := A.existsUnique_meet_of_not_parallel hpar
  exact hfree Z (huniq (t Z) ⟨(A.preserves_displacement_line ht.1 hX Z).2 hZ.1,
    (A.preserves_displacement_line ht.1 hY Z).2 hZ.2⟩).symm

/-- Membership in a direction class is equivalent to fixing each of its lines as a set. -/
theorem isTranslationOfDirection_iff_preserves_lines (d : A.Line) (t : Equiv.Perm A.Point)
    (ht : A.IsTranslation t) :
    A.IsTranslationOfDirection d t ↔
      ∀ l : A.Line, A.toIncidenceStructure.Parallel l d →
        ∀ X : A.Point, A.Incident (t X) l ↔ A.Incident X l := by
  classical
  constructor
  · intro hd l hld
    obtain ⟨m, hlm, hm⟩ := IsDilation.maps_line A ht.1 l
    obtain ⟨X, _, _, hX, _⟩ := A.exists_two_points_on_line l
    have htX : A.Incident (t X) l := by
      by_cases he : X = t X
      · exact he ▸ hX
      · have hjl := A.parallel_equivalence.trans (hd.2 X he)
          (A.parallel_equivalence.symm hld)
        have heq := A.eq_of_parallel_of_incident hjl (incident_join A he).1 hX
        exact heq ▸ (incident_join A he).2
    have heq := A.eq_of_parallel_of_incident hlm htX ((hm X).2 hX)
    rwa [← heq] at hm
  · intro hp
    refine ⟨ht, fun X hX => ?_⟩
    obtain ⟨l, ⟨hl, hld⟩, _⟩ := A.existsUnique_parallel_through d X
    have heq := (line_eq_join_iff A hX l).2 ⟨hl, (hp l hld X).2 hl⟩
    rwa [heq] at hld

theorem IsTranslation.inv (t : Equiv.Perm A.Point) (ht : A.IsTranslation t) :
    A.IsTranslation t⁻¹ := by
  refine ⟨IsDilation.symm A ht.1, ?_⟩
  rcases ht.2 with he | hfree
  · change t = 1 at he
    exact Or.inl (he ▸ inv_one)
  · exact Or.inr fun X hX => hfree (t.symm X) (hX.symm.trans (t.apply_symm_apply X).symm)

private theorem eq_one_of_fixed_of_preserves_lines {t : Equiv.Perm A.Point} {d : A.Line}
    (ht : A.IsDilation t) (X : A.Point) (hX : t X = X) (hXd : A.Incident X d)
    (hp : ∀ l : A.Line, A.toIncidenceStructure.Parallel l d →
      ∀ Y : A.Point, A.Incident (t Y) l ↔ A.Incident Y l) : t = 1 := by
  classical
  have hex : ∃ Y : A.Point, ¬ A.Incident Y d := by
    by_contra! hall
    obtain ⟨a, b, c, _, _, _, hnc⟩ := A.exists_triangle
    exact hnc ⟨d, hall a, hall b, hall c⟩
  obtain ⟨Y, hYd⟩ := hex
  have hXY : X ≠ Y := fun he => hYd (he ▸ hXd)
  obtain ⟨l, ⟨hYl, hld⟩, _⟩ := A.existsUnique_parallel_through d Y
  have hXl : ¬ A.Incident X l := fun h =>
    hYd (A.eq_of_parallel_of_incident hld h hXd ▸ hYl)
  have hj := incident_join A hXY
  have hnonpar : ¬ A.toIncidenceStructure.Parallel (A.join hXY) l := fun hpar =>
    hXl (A.eq_of_parallel_of_incident hpar hj.2 hYl ▸ hj.1)
  obtain ⟨m, hjm, hm⟩ := IsDilation.maps_line A ht (A.join hXY)
  have hmX : A.Incident X m := hX ▸ (hm X).2 hj.1
  have heq := A.eq_of_parallel_of_incident hjm hj.1 hmX
  have htYj : A.Incident (t Y) (A.join hXY) := heq.symm ▸ (hm Y).2 hj.2
  obtain ⟨Z, _, hZ⟩ := A.existsUnique_meet_of_not_parallel hnonpar
  have htY : t Y = Y := (hZ (t Y) ⟨htYj, (hp l hld Y).2 hYl⟩).trans
    (hZ Y ⟨hj.2, hYl⟩).symm
  exact IsDilation.eq_refl_of_two_fixed_points A t ht hXY hX htY

/-- A composite of translations with a fixed point is the identity. -/
theorem IsTranslation.mul_eq_one_of_fixed (t s : Equiv.Perm A.Point)
    (ht : A.IsTranslation t) (hs : A.IsTranslation s)
    (X : A.Point) (hX : (t * s) X = X) : t * s = 1 := by
  rcases ht.2 with he | htfree
  · change t = 1 at he
    have hfix : s X = X := by simpa [he] using hX
    rcases hs.2 with he' | hsfree
    · change s = 1 at he'
      rw [he, he', one_mul]
    · exact (hsfree X hfix.symm).elim
  rcases hs.2 with he | hsfree
  · change s = 1 at he
    have hfix : t X = X := by simpa [he] using hX
    exact (htfree X hfix.symm).elim
  have hfixed : t (s X) = X := hX
  let d := A.join (hsfree X)
  have hXd : A.Incident X d := (incident_join A (hsfree X)).1
  have hsd : A.IsTranslationOfDirection d s :=
    ⟨hs, fun Y hY => IsTranslation.displacements_parallel A s hs Y X hY (hsfree X)⟩
  have hdt : d = A.join (htfree (s X)) :=
    (line_eq_join_iff A (htfree (s X)) d).2
      ⟨(incident_join A (hsfree X)).2, hfixed.symm ▸ hXd⟩
  have htd : A.IsTranslationOfDirection d t := by
    refine ⟨ht, fun Y hY => ?_⟩
    rw [hdt]
    exact IsTranslation.displacements_parallel A t ht Y (s X) hY (htfree (s X))
  have htp := (A.isTranslationOfDirection_iff_preserves_lines d t ht).1 htd
  have hsp := (A.isTranslationOfDirection_iff_preserves_lines d s hs).1 hsd
  exact A.eq_one_of_fixed_of_preserves_lines (A.dilation_mul ht.1 hs.1) X hX hXd
    (fun l hl Y => (htp l hl (s Y)).trans (hsp l hl Y))

theorem IsTranslation.mul (t s : Equiv.Perm A.Point)
    (ht : A.IsTranslation t) (hs : A.IsTranslation s) : A.IsTranslation (t * s) := by
  classical
  refine ⟨A.dilation_mul ht.1 hs.1, ?_⟩
  by_cases h : ∃ X : A.Point, (t * s) X = X
  · obtain ⟨X, hX⟩ := h
    exact Or.inl (IsTranslation.mul_eq_one_of_fixed A t s ht hs X hX)
  · exact Or.inr fun X hX => h ⟨X, hX.symm⟩

/-- The group of translations, with multiplication given by composition. -/
def translationGroup : Subgroup (Equiv.Perm A.Point) where
  carrier := {t | A.IsTranslation t}
  one_mem' := A.isTranslation_one
  mul_mem' := fun {t s} ht hs => IsTranslation.mul A t s ht hs
  inv_mem' := fun {t} ht => IsTranslation.inv A t ht

@[simp]
theorem mem_translationGroup (t : Equiv.Perm A.Point) :
    t ∈ A.translationGroup ↔ A.IsTranslation t := Iff.rfl

/-- The translations fixing each line of a given parallel class as a set. -/
def directionTranslationGroup (d : A.Direction) : Subgroup A.translationGroup where
  carrier := {t | ∀ l : A.Line, A.direction l = d →
    ∀ X : A.Point, A.Incident (t • X) l ↔ A.Incident X l}
  one_mem' := fun _ _ _ => Iff.rfl
  mul_mem' := fun {t s} ht hs l hl X => (ht l hl (s • X)).trans (hs l hl X)
  inv_mem' := by
    intro t ht l hl X
    have h := (ht l hl (t⁻¹ • X)).symm
    rwa [smul_inv_smul] at h

@[simp]
theorem mem_directionTranslationGroup (d : A.Line) (t : A.translationGroup) :
    t ∈ A.directionTranslationGroup (A.direction d) ↔ A.IsTranslationOfDirection d t.val :=
  ((A.isTranslationOfDirection_iff_preserves_lines d t.val t.property).trans
    ⟨fun h l hl => h l ((A.direction_eq_iff l d).1 hl),
      fun h l hl => h l ((A.direction_eq_iff l d).2 hl)⟩).symm

theorem disjoint_directionTranslationGroups (d e : A.Direction) (hde : d ≠ e) :
    Disjoint (A.directionTranslationGroup d) (A.directionTranslationGroup e) := by
  induction d using Quot.inductionOn with
  | _ l =>
    induction e using Quot.inductionOn with
    | _ m =>
      change A.direction l ≠ A.direction m at hde
      apply Subgroup.disjoint_def.mpr
      intro t htl htm
      have hl := (A.mem_directionTranslationGroup l t).1 htl
      have hm := (A.mem_directionTranslationGroup m t).1 htm
      apply Subtype.ext
      change t.val = 1
      rcases hl.1.2 with he | hfree
      · exact he
      · obtain ⟨X, _, _, _⟩ := A.exists_triangle
        exact (hde ((A.direction_eq_iff l m).2 (A.parallel_equivalence.trans
          (A.parallel_equivalence.symm (hl.2 X (hfree X))) (hm.2 X (hfree X))))).elim

theorem translation_eq_of_apply_eq (t s : A.translationGroup) (X : A.Point)
    (h : t • X = s • X) : t = s := by
  have hfix : (s.val⁻¹ * t.val) X = X := by
    change (s⁻¹ * t) • X = X
    rw [mul_smul, h, inv_smul_smul]
  have hquot := IsTranslation.mul_eq_one_of_fixed A s.val⁻¹ t.val
    (IsTranslation.inv A s.val s.property) t.property X hfix
  exact Subtype.ext (inv_mul_eq_one.mp hquot).symm

theorem existsUnique_translation_smul
    (h : ∀ (X Y : A.Point), X ≠ Y →
      ∃ t : Equiv.Perm A.Point, A.IsDilation t ∧ (∀ Z : A.Point, Z ≠ t Z) ∧ t X = Y)
    (X Y : A.Point) : ∃! t : A.translationGroup, t • X = Y := by
  classical
  suffices ∃ t : A.translationGroup, t • X = Y by
    obtain ⟨t, ht⟩ := this
    exact ⟨t, ht, fun s hs => A.translation_eq_of_apply_eq s t X (hs.trans ht.symm)⟩
  by_cases hXY : X = Y
  · exact ⟨1, (one_smul _ X).trans hXY⟩
  · obtain ⟨t, htd, htf, ht⟩ := h X Y hXY
    exact ⟨⟨t, htd, Or.inr htf⟩, ht⟩

/-- Fixed-point-free dilations between distinct points give a sharply transitive
translation action, with disjoint subgroups for distinct directions. -/
theorem exists_regular_translation_group : TranslationSpec.regularTranslationGroup.{u, v} := by
  intro A h
  exact ⟨A.translationGroup, A.directionTranslationGroup, A.mem_translationGroup,
    A.existsUnique_translation_smul h, A.mem_directionTranslationGroup,
    A.disjoint_directionTranslationGroups⟩

end JointGeometry.AffinePlane
