import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Regular
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Abelian

namespace JointGeometry.AffinePlane

open private incident_join incident_image_of_parallel from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Onto
open private eq_of_parallel_of_incident from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Regular

universe u v

variable (A : AffinePlane.{u, v})

/-- Translations with nonparallel displacements commute by the unique
intersection of the two parallels forming the opposite corner. -/
private theorem commute_of_nonparallel_displacements (t s : A.translationGroup)
    (a : A.Point) (ht : ∀ X : A.Point, X ≠ t.val X) (hs : ∀ X : A.Point, X ≠ s.val X)
    (h : ¬ A.toIncidenceStructure.Parallel (A.join (ht a)) (A.join (hs a))) :
    t * s = s * t := by
  have htpar := IsTranslation.displacements_parallel A t.val t.property
    a (s.val a) (ht a) (ht (s.val a))
  have hspar := IsTranslation.displacements_parallel A s.val s.property
    a (t.val a) (hs a) (hs (t.val a))
  have hnonpar : ¬ A.toIncidenceStructure.Parallel
      (A.join (ht (s.val a))) (A.join (hs (t.val a))) := fun hp =>
    h (A.parallel_equivalence.trans htpar
      (A.parallel_equivalence.trans hp (A.parallel_equivalence.symm hspar)))
  obtain ⟨p, _, hp⟩ := A.existsUnique_meet_of_not_parallel hnonpar
  have hts : t.val (s.val a) = p :=
    hp _ ⟨(incident_join A (ht (s.val a))).2,
      incident_image_of_parallel A t.property.1 (incident_join A (hs a)).1
        (incident_join A (hs a)).2 (incident_join A (hs (t.val a))).1 hspar⟩
  have hst : s.val (t.val a) = p :=
    hp _ ⟨incident_image_of_parallel A s.property.1 (incident_join A (ht a)).1
        (incident_join A (ht a)).2 (incident_join A (ht (s.val a))).1 htpar,
      (incident_join A (hs (t.val a))).2⟩
  exact A.translation_eq_of_apply_eq (t * s) (s * t) a (hts.trans hst.symm)

/-- The canonical translation subgroup is commutative when its action is
transitive, as supplied by fixed-point-free dilations between distinct points. -/
theorem translationGroup_isMulCommutative
    (h : ∀ (X Y : A.Point), X ≠ Y →
      ∃ t : Equiv.Perm A.Point, A.IsDilation t ∧ (∀ Z : A.Point, Z ≠ t Z) ∧ t X = Y) :
    IsMulCommutative A.translationGroup := by
  classical
  apply IsMulCommutative.of_comm
  intro t s
  rcases t.property.2 with ht | htf
  · have ht' : t = 1 := Subtype.ext ht
    simp [ht']
  rcases s.property.2 with hs | hsf
  · have hs' : s = 1 := Subtype.ext hs
    simp [hs']
  obtain ⟨a, b, c, _, _, _, htriangle⟩ := A.exists_triangle
  let d := A.join (htf a)
  let e := A.join (hsf a)
  have ha : A.Incident a d := (incident_join A (htf a)).1
  by_cases hde : A.toIncidenceStructure.Parallel d e
  · obtain ⟨w, hw⟩ : ∃ w : A.Point, ¬ A.Incident w d := by
      by_contra! hall
      exact htriangle ⟨d, hall a, hall b, hall c⟩
    obtain ⟨v, hvd, hvf, hvaw⟩ := h a w (fun he => hw (he ▸ ha))
    let r : A.translationGroup := ⟨v, hvd, Or.inr hvf⟩
    have hr_off : ¬ A.Incident (r.val a) d := hvaw ▸ hw
    have htd : A.IsTranslationOfDirection d t.val :=
      ⟨t.property, fun X hX =>
        IsTranslation.displacements_parallel A t.val t.property X a hX (htf a)⟩
    have htr_off : ¬ A.Incident ((t * r).val a) d := fun hi =>
      hr_off (((A.isTranslationOfDirection_iff_preserves_lines d t.val t.property).1
        htd d (Or.inl rfl) (r.val a)).1 hi)
    have displacements_nonparallel (q : A.translationGroup) (hq : a ≠ q.val a)
        (hoff : ¬ A.Incident (q.val a) d) :
        ¬ A.toIncidenceStructure.Parallel (A.join hq) e := by
      intro hpar
      have heq := eq_of_parallel_of_incident A
        (A.parallel_equivalence.trans hpar (A.parallel_equivalence.symm hde))
        (incident_join A hq).1 ha
      exact hoff (heq ▸ (incident_join A hq).2)
    have htrf : ∀ X : A.Point, X ≠ (t * r).val X :=
      (t * r).property.2.resolve_left (fun he =>
        htr_off ((congrArg (fun f : Equiv.Perm A.Point => f a) he).symm ▸ ha))
    have hrs := A.commute_of_nonparallel_displacements r s a hvf hsf
      (displacements_nonparallel r (hvf a) hr_off)
    have htrs := A.commute_of_nonparallel_displacements (t * r) s a htrf hsf
      (displacements_nonparallel (t * r) (htrf a) htr_off)
    apply mul_right_cancel (b := r)
    calc
      (t * s) * r = (t * r) * s := by rw [mul_assoc t s r, ← hrs, ← mul_assoc]
      _ = s * (t * r) := htrs
      _ = (s * t) * r := (mul_assoc _ _ _).symm
  · exact A.commute_of_nonparallel_displacements t s a htf hsf hde

/-- Under the transitivity premise, any two translations commute. -/
theorem IsTranslation.mul_comm : TranslationSpec.abelianTranslationGroup.{u, v} := by
  intro A h t s ht hs
  let t' : A.translationGroup := ⟨t, ht⟩
  let s' : A.translationGroup := ⟨s, hs⟩
  exact congrArg Subtype.val (isMulCommutative_iff.mp (A.translationGroup_isMulCommutative h) t' s')

end JointGeometry.AffinePlane
