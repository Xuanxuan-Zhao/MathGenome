import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_AffineDirections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Dilation

namespace JointGeometry.AffinePlane

universe u v

variable (A : AffinePlane.{u, v})

private theorem line_eq_join_iff {a b : A.Point} (hab : a ≠ b) (l : A.Line) :
    l = A.join hab ↔ A.Incident a l ∧ A.Incident b l :=
  A.toIncidenceStructure.join_eq_iff A.unique_join hab l

private theorem incident_join {a b : A.Point} (hab : a ≠ b) :
    A.Incident a (A.join hab) ∧ A.Incident b (A.join hab) :=
  (A.line_eq_join_iff hab _).1 rfl

private theorem joins_to_off_line_not_parallel {a b x : A.Point} (hab : a ≠ b)
    (hx : ¬ A.Incident x (A.join hab)) (hax : a ≠ x) (hbx : b ≠ x) :
    ¬ A.toIncidenceStructure.Parallel (A.join hax) (A.join hbx) := by
  rintro (heq | hdisjoint)
  · have hjoin : A.join hbx = A.join hab :=
      (A.line_eq_join_iff hab _).2 ⟨heq ▸ (A.incident_join hax).1, (A.incident_join hbx).1⟩
    exact hx (hjoin ▸ (A.incident_join hbx).2)
  · exact hdisjoint ⟨x, (A.incident_join hax).2, (A.incident_join hbx).2⟩

/-- If a property extends from any two points satisfying it to every point off
their join, then two distinct points satisfying it suffice for the whole plane. -/
private theorem all_of_off_join {P : A.Point → Prop} {a b : A.Point}
    (hab : a ≠ b) (ha : P a) (hb : P b)
    (extend : ∀ {p q : A.Point} (hpq : p ≠ q), P p → P q →
      ∀ {x : A.Point}, ¬ A.Incident x (A.join hpq) → P x) :
    ∀ x, P x := by
  classical
  obtain ⟨p, q, r, _, _, _, htri⟩ := A.exists_triangle
  obtain ⟨c, hc⟩ : ∃ c : A.Point, ¬ A.Incident c (A.join hab) := by
    by_contra h
    have hall (x : A.Point) : A.Incident x (A.join hab) := by
      by_contra hx
      exact h ⟨x, hx⟩
    exact htri ⟨A.join hab, hall p, hall q, hall r⟩
  have hac : a ≠ c := fun h => hc (h ▸ (A.incident_join hab).1)
  have hPc := extend hab ha hb hc
  intro x
  by_cases hx : A.Incident x (A.join hab)
  · by_cases hax : a = x
    · exact hax ▸ ha
    · apply extend hac ha hPc
      intro hxac
      have hjoin : A.join hac = A.join hab :=
        ((A.line_eq_join_iff hax _).2 ⟨(A.incident_join hac).1, hxac⟩).trans
          ((A.line_eq_join_iff hax _).2 ⟨(A.incident_join hab).1, hx⟩).symm
      exact hc (hjoin ▸ (A.incident_join hac).2)
  · exact extend hab ha hb hx

/-- A parallel through the image of one point contains the images of all
points on the source line. -/
private theorem incident_image_of_parallel {f : A.Point → A.Point} {hf : Function.Injective f}
    (h : A.PreservesJoinDirections f hf) {l m : A.Line} {a x : A.Point}
    (hal : A.Incident a l) (hxl : A.Incident x l)
    (ham : A.Incident (f a) m) (hlm : A.toIncidenceStructure.Parallel l m) :
    A.Incident (f x) m := by
  classical
  by_cases hax : a = x
  · exact hax ▸ ham
  · have hfax : f a ≠ f x := fun heq => hax (hf heq)
    have hl : l = A.join hax := (A.line_eq_join_iff hax l).2 ⟨hal, hxl⟩
    have hpar : A.toIncidenceStructure.Parallel (A.join hfax) m :=
      A.parallel_equivalence.trans (A.parallel_equivalence.symm (h hax)) (hl ▸ hlm)
    obtain ⟨n, _, hn⟩ := A.existsUnique_parallel_through m (f a)
    have hjm : A.join hfax = m :=
      (hn _ ⟨(A.incident_join hfax).1, hpar⟩).trans (hn _ ⟨ham, Or.inl rfl⟩).symm
    exact hjm ▸ (A.incident_join hfax).2

/-- An injective point map of an affine plane preserving join directions is surjective. -/
theorem surjective_of_preservesJoinDirections (f : A.Point → A.Point)
    (hf : Function.Injective f) (h : A.PreservesJoinDirections f hf) :
    Function.Surjective f := by
  obtain ⟨a, b, _, hab, _, _, _⟩ := A.exists_triangle
  apply A.all_of_off_join (P := fun x => ∃ y, f y = x)
    (fun heq => hab (hf heq)) ⟨a, rfl⟩ ⟨b, rfl⟩
  rintro p q hpq ⟨a, rfl⟩ ⟨b, rfl⟩ x hx
  have hax : f a ≠ x := fun heq => hx (heq ▸ (A.incident_join hpq).1)
  have hbx : f b ≠ x := fun heq => hx (heq ▸ (A.incident_join hpq).2)
  have hdirs := A.joins_to_off_line_not_parallel hpq hx hax hbx
  obtain ⟨l, ⟨hal, hl⟩, _⟩ := A.existsUnique_parallel_through (A.join hax) a
  obtain ⟨m, ⟨hbm, hm⟩, _⟩ := A.existsUnique_parallel_through (A.join hbx) b
  have hnot : ¬ A.toIncidenceStructure.Parallel l m := fun hlm =>
    hdirs (A.parallel_equivalence.trans (A.parallel_equivalence.symm hl)
      (A.parallel_equivalence.trans hlm hm))
  obtain ⟨y, ⟨hyl, hym⟩, _⟩ := A.existsUnique_meet_of_not_parallel hnot
  obtain ⟨z, _, hz⟩ := A.existsUnique_meet_of_not_parallel hdirs
  exact ⟨y, (hz (f y) ⟨A.incident_image_of_parallel h hal hyl (A.incident_join hax).1 hl,
    A.incident_image_of_parallel h hbm hym (A.incident_join hbx).1 hm⟩).trans
      (hz x ⟨(A.incident_join hax).2, (A.incident_join hbx).2⟩).symm⟩

/-- Fixing two distinct points forces a dilation to be the identity. -/
theorem IsDilation.eq_refl_of_two_fixed_points (f : A.Point ≃ A.Point)
    {a b : A.Point} (h : A.IsDilation f) (hab : a ≠ b)
    (ha : f a = a) (hb : f b = b) : f = Equiv.refl A.Point := by
  apply Equiv.ext
  apply A.all_of_off_join (P := fun x => f x = x) hab ha hb
  intro p q hpq hp hq x hx
  have hpx : p ≠ x := fun heq => hx (heq ▸ (A.incident_join hpq).1)
  have hqx : q ≠ x := fun heq => hx (heq ▸ (A.incident_join hpq).2)
  obtain ⟨z, _, hz⟩ :=
    A.existsUnique_meet_of_not_parallel (A.joins_to_off_line_not_parallel hpq hx hpx hqx)
  have hpInc := A.incident_join hpx
  have hqInc := A.incident_join hqx
  exact (hz (f x) ⟨A.incident_image_of_parallel h hpInc.1 hpInc.2 (hp.symm ▸ hpInc.1)
    (Or.inl rfl), A.incident_image_of_parallel h hqInc.1 hqInc.2 (hq.symm ▸ hqInc.1)
    (Or.inl rfl)⟩).trans (hz x ⟨hpInc.2, hqInc.2⟩).symm

end JointGeometry.AffinePlane
