import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Incidence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_AffineDirections

namespace JointGeometry.AffinePlane

universe u v

variable (A : AffinePlane.{u, v})

/-- The unique parallel through a point on the original line is the line itself. -/
theorem existsUnique_parallel_through (l : A.Line) (p : A.Point) :
    ∃! m : A.Line, A.Incident p m ∧ A.toIncidenceStructure.Parallel m l := by
  classical
  by_cases hp : A.Incident p l
  · refine ⟨l, ⟨hp, Or.inl rfl⟩, ?_⟩
    rintro m ⟨hm, heq | hdisjoint⟩
    · exact heq
    · exact (hdisjoint ⟨p, hm, hp⟩).elim
  · exact A.unique_parallel l p hp

theorem parallel_equivalence : Equivalence A.toIncidenceStructure.Parallel := by
  classical
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro l m h
    rcases h with heq | hdisjoint
    · exact Or.inl heq.symm
    · exact Or.inr (fun ⟨p, hm, hl⟩ => hdisjoint ⟨p, hl, hm⟩)
  · intro l m n hlm hmn
    rcases hmn with rfl | hmn
    · exact hlm
    by_cases h : ∃ p : A.Point, A.Incident p l ∧ A.Incident p n
    · obtain ⟨p, hpl, hpn⟩ := h
      have hpm : ¬ A.Incident p m := fun hpm => hmn ⟨p, hpm, hpn⟩
      have hnm : A.toIncidenceStructure.Parallel n m :=
        Or.inr (fun ⟨q, hqn, hqm⟩ => hmn ⟨q, hqm, hqn⟩)
      obtain ⟨k, _, hk⟩ := A.unique_parallel m p hpm
      exact Or.inl ((hk l ⟨hpl, hlm⟩).trans (hk n ⟨hpn, hnm⟩).symm)
    · exact Or.inr h

theorem direction_eq_iff (l m : A.Line) :
    A.direction l = A.direction m ↔ A.toIncidenceStructure.Parallel l m := by
  let parallelSetoid : Setoid A.Line := ⟨A.toIncidenceStructure.Parallel, A.parallel_equivalence⟩
  change Quotient.mk parallelSetoid l = Quotient.mk parallelSetoid m ↔ _
  exact ⟨@Quotient.exact _ parallelSetoid l m, @Quotient.sound _ parallelSetoid l m⟩

theorem existsUnique_direction_through (d : A.Direction) (p : A.Point) :
    ∃! m : A.Line, A.Incident p m ∧ A.direction m = d := by
  refine Quot.inductionOn d ?_
  intro l
  obtain ⟨m, ⟨hpm, hml⟩, hm⟩ := A.existsUnique_parallel_through l p
  refine ⟨m, ⟨hpm, (A.direction_eq_iff m l).2 hml⟩, ?_⟩
  exact fun n ⟨hpn, hnl⟩ => hm n ⟨hpn, (A.direction_eq_iff n l).1 hnl⟩

theorem existsUnique_meet_of_not_parallel {l m : A.Line}
    (h : ¬ A.toIncidenceStructure.Parallel l m) :
    ∃! p : A.Point, A.Incident p l ∧ A.Incident p m := by
  classical
  have hex : ∃ p : A.Point, A.Incident p l ∧ A.Incident p m := by
    by_contra hdisjoint
    exact h (Or.inr hdisjoint)
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, ?_⟩
  intro q hq
  by_contra hqp
  have hl := (A.toIncidenceStructure.join_eq_iff A.unique_join hqp l).2 ⟨hq.1, hp.1⟩
  have hm := (A.toIncidenceStructure.join_eq_iff A.unique_join hqp m).2 ⟨hq.2, hp.2⟩
  exact h (Or.inl (hl.trans hm.symm))

theorem exists_two_points_on_line (l : A.Line) :
    ∃ p q : A.Point, p ≠ q ∧ A.Incident p l ∧ A.Incident q l := by
  classical
  obtain ⟨a, b, c, hab, hac, _, htriangle⟩ := A.exists_triangle
  let ab := A.join hab
  let ac := A.join hac
  have habInc := (A.toIncidenceStructure.join_eq_iff A.unique_join hab ab).1 rfl
  have hacInc := (A.toIncidenceStructure.join_eq_iff A.unique_join hac ac).1 rfl
  -- Two sides of the triangle through a common vertex have distinct directions.
  have hSides : ¬ A.toIncidenceStructure.Parallel ab ac := by
    rintro (heq | hdisjoint)
    · exact htriangle ⟨ac, hacInc.1, heq ▸ habInc.2, hacInc.2⟩
    · exact hdisjoint ⟨a, habInc.1, hacInc.1⟩
  have hDirection : ∃ m : A.Line, ¬ A.toIncidenceStructure.Parallel l m := by
    by_cases habParallel : A.toIncidenceStructure.Parallel l ab
    · exact ⟨ac, fun hacParallel =>
        hSides (A.parallel_equivalence.trans (A.parallel_equivalence.symm habParallel) hacParallel)⟩
    · exact ⟨ab, habParallel⟩
  obtain ⟨m, hlm⟩ := hDirection
  have hOutside : ∃ x : A.Point, ¬ A.Incident x m := by
    by_contra h
    have hall (x : A.Point) : A.Incident x m := by
      by_contra hx
      exact h ⟨x, hx⟩
    exact htriangle ⟨m, hall a, hall b, hall c⟩
  obtain ⟨x, hxm⟩ := hOutside
  obtain ⟨n, ⟨hxn, hnm⟩, _⟩ := A.unique_parallel m x hxm
  have hln : ¬ A.toIncidenceStructure.Parallel l n :=
    fun h => hlm (A.parallel_equivalence.trans h hnm)
  obtain ⟨p, hp, _⟩ := A.existsUnique_meet_of_not_parallel hlm
  obtain ⟨q, hq, _⟩ := A.existsUnique_meet_of_not_parallel hln
  refine ⟨p, q, ?_, hp.1, hq.1⟩
  intro hpq
  rcases hnm with heq | hdisjoint
  · exact hxm (heq ▸ hxn)
  · exact hdisjoint ⟨q, hq.2, hpq ▸ hp.2⟩

/-- The indexing map assigns to each point of the transversal its line of direction d. -/
theorem exists_transversal_equiv (d : A.Direction) (t : A.Line)
    (ht : A.direction t ≠ d) :
    ∃ e : {p : A.Point // A.Incident p t} ≃ {l : A.Line // A.direction l = d},
      ∀ p, A.Incident p.val (e p).val := by
  classical
  let through (p : A.Point) := A.existsUnique_direction_through d p
  let lineAt (p : {p : A.Point // A.Incident p t}) : {l : A.Line // A.direction l = d} :=
    ⟨Classical.choose (through p.val), (Classical.choose_spec (through p.val)).1.2⟩
  have incidentLineAt (p : {p : A.Point // A.Incident p t}) :
      A.Incident p.val (lineAt p).val :=
    (Classical.choose_spec (through p.val)).1.1
  have meet (l : {l : A.Line // A.direction l = d}) :
      ∃! p : A.Point, A.Incident p t ∧ A.Incident p l.val :=
    A.existsUnique_meet_of_not_parallel
      (fun h => ht (((A.direction_eq_iff t l.val).2 h).trans l.property))
  have hBij : Function.Bijective lineAt := by
    constructor
    · intro p q hpq
      obtain ⟨x, _, hx⟩ := meet (lineAt p)
      apply Subtype.ext
      exact (hx p.val ⟨p.property, incidentLineAt p⟩).trans
        (hx q.val ⟨q.property, hpq.symm ▸ incidentLineAt q⟩).symm
    · intro l
      obtain ⟨p, hp, _⟩ := meet l
      refine ⟨⟨p, hp.1⟩, Subtype.ext ?_⟩
      exact ((Classical.choose_spec (through p)).2 l.val ⟨hp.2, l.property⟩).symm
  exact ⟨Equiv.ofBijective lineAt hBij, incidentLineAt⟩

end JointGeometry.AffinePlane
