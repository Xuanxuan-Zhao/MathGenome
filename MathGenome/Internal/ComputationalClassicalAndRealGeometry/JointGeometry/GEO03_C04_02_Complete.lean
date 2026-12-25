import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_AffineDirections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_02_Complete

namespace JointGeometry.AffinePlane

universe u v

variable (A : AffinePlane.{u, v})

/-- The incidence structure obtained by adjoining the ideal points and line. -/
def completionIncidence : IncidenceStructure.{max u v, v} :=
  CompletionSpec.incidenceValue A

theorem completion_unique_join : A.completionIncidence.HasUniqueJoins := by
  intro p q hpq
  rcases p with p | d
  · rcases q with q | e
    · obtain ⟨l, hl, unique⟩ := A.unique_join (fun h : p = q => hpq (congrArg Sum.inl h))
      refine ⟨some l, hl, ?_⟩
      rintro (_ | m) hm
      · exact hm.1.elim
      · exact congrArg some (unique m hm)
    · obtain ⟨l, hl, unique⟩ := A.existsUnique_direction_through e p
      refine ⟨some l, hl, ?_⟩
      rintro (_ | m) hm
      · exact hm.1.elim
      · exact congrArg some (unique m hm)
  · rcases q with q | e
    · obtain ⟨l, hl, unique⟩ := A.existsUnique_direction_through d q
      refine ⟨some l, ⟨hl.2, hl.1⟩, ?_⟩
      rintro (_ | m) hm
      · exact hm.2.elim
      · exact congrArg some (unique m ⟨hm.2, hm.1⟩)
    · refine ⟨none, ⟨trivial, trivial⟩, ?_⟩
      rintro (_ | m) hm
      · rfl
      · have hdm : A.direction m = d := hm.1
        have hem : A.direction m = e := hm.2
        exact (hpq (congrArg Sum.inr (hdm.symm.trans hem))).elim

theorem completion_unique_meet : A.completionIncidence.HasUniqueMeets := by
  classical
  intro l m hlm
  rcases l with _ | l
  · rcases m with _ | m
    · exact (hlm rfl).elim
    · refine ⟨Sum.inr (A.direction m), ⟨trivial, rfl⟩, ?_⟩
      rintro (p | d) hp
      · exact hp.1.elim
      · exact congrArg Sum.inr (show A.direction m = d from hp.2).symm
  · rcases m with _ | m
    · refine ⟨Sum.inr (A.direction l), ⟨rfl, trivial⟩, ?_⟩
      rintro (p | d) hp
      · exact hp.2.elim
      · exact congrArg Sum.inr (show A.direction l = d from hp.1).symm
    · by_cases h : A.direction l = A.direction m
      · have disjoint : ¬ ∃ p : A.Point, A.Incident p l ∧ A.Incident p m := by
          rcases (A.direction_eq_iff l m).1 h with heq | hdisjoint
          · exact (hlm (congrArg some heq)).elim
          · exact hdisjoint
        refine ⟨Sum.inr (A.direction l), ⟨rfl, h.symm⟩, ?_⟩
        rintro (p | d) hp
        · exact (disjoint ⟨p, hp⟩).elim
        · exact congrArg Sum.inr (show A.direction l = d from hp.1).symm
      · obtain ⟨p, hp, unique⟩ :=
          A.existsUnique_meet_of_not_parallel (fun hpar => h ((A.direction_eq_iff l m).2 hpar))
        refine ⟨Sum.inl p, hp, ?_⟩
        rintro (q | d) hq
        · exact congrArg Sum.inl (unique q hq)
        · have hld : A.direction l = d := hq.1
          have hmd : A.direction m = d := hq.2
          exact (h (hld.trans hmd.symm)).elim

private theorem ordinary_triangle {a b c : A.Point}
    (h : A.toIncidenceStructure.Triangle a b c) :
    A.completionIncidence.Triangle (.inl a) (.inl b) (.inl c) := by
  obtain ⟨hab, hac, hbc, hnc⟩ := h
  refine ⟨fun h => hab (Sum.inl.inj h), fun h => hac (Sum.inl.inj h),
    fun h => hbc (Sum.inl.inj h), ?_⟩
  rintro ⟨(_ | l), ha, hb, hc⟩
  · exact ha.elim
  · exact hnc ⟨l, ha, hb, hc⟩

private theorem not_incident_of_parallel_of_off {l m : A.Line} {p q : A.Point}
    (hpar : A.toIncidenceStructure.Parallel m l)
    (hq : A.Incident q m) (hqoff : ¬ A.Incident q l)
    (hp : A.Incident p m) : ¬ A.Incident p l := by
  intro hpl
  rcases hpar with rfl | disjoint
  · exact hqoff hq
  · exact disjoint ⟨p, hp, hpl⟩

private theorem not_collinear_of_off_join {a b p : A.Point}
    (hab : a ≠ b) (hp : ¬ A.Incident p (A.join hab)) :
    ¬ A.toIncidenceStructure.Collinear a b p := by
  rintro ⟨l, ha, hb, hpl⟩
  have hl := (A.toIncidenceStructure.join_eq_iff A.unique_join hab l).2 ⟨ha, hb⟩
  change ¬ A.Incident p (A.toIncidenceStructure.join A.unique_join hab) at hp
  exact hp (hl ▸ hpl)

theorem completion_exists_ordinary_quadrangle : ∃ a b c d : A.Point,
    A.completionIncidence.Quadrangle (.inl a) (.inl b) (.inl c) (.inl d) := by
  obtain ⟨a, b, c, hab, hac, hbc, hnc⟩ := A.exists_triangle
  let ab := A.join hab
  let ac := A.join hac
  have abInc := (A.toIncidenceStructure.join_eq_iff A.unique_join hab ab).1 rfl
  have acInc := (A.toIncidenceStructure.join_eq_iff A.unique_join hac ac).1 rfl
  have hbOff : ¬ A.Incident b ac := fun hb => hnc ⟨ac, acInc.1, hb, acInc.2⟩
  have hcOff : ¬ A.Incident c ab := fun hc => hnc ⟨ab, abInc.1, abInc.2, hc⟩
  obtain ⟨m, ⟨hbm, hm⟩, _⟩ := A.unique_parallel ac b hbOff
  obtain ⟨n, ⟨hcn, hn⟩, _⟩ := A.unique_parallel ab c hcOff
  have distinctDirections : ¬ A.toIncidenceStructure.Parallel m n := by
    intro h
    have parallelSides := A.parallel_equivalence.trans (A.parallel_equivalence.symm hm)
      (A.parallel_equivalence.trans h hn)
    rcases parallelSides with heq | disjoint
    · exact hcOff (heq ▸ acInc.2)
    · exact disjoint ⟨a, acInc.1, abInc.1⟩
  obtain ⟨d, ⟨hdm, hdn⟩, _⟩ := A.existsUnique_meet_of_not_parallel distinctDirections
  have hdOffAB := A.not_incident_of_parallel_of_off hn hcn hcOff hdn
  have hdOffAC := A.not_incident_of_parallel_of_off hm hbm hbOff hdm
  have had : a ≠ d := fun h => hdOffAB (h ▸ abInc.1)
  have hbd : b ≠ d := fun h => hdOffAB (h ▸ abInc.2)
  have hcd : c ≠ d := fun h => hdOffAC (h ▸ acInc.2)
  have hnBCD : ¬ A.toIncidenceStructure.Collinear b c d := by
    rintro ⟨l, hbl, hcl, hdl⟩
    have hl := (A.toIncidenceStructure.join_eq_iff A.unique_join hbd l).2 ⟨hbl, hdl⟩
    have hm' := (A.toIncidenceStructure.join_eq_iff A.unique_join hbd m).2 ⟨hbm, hdm⟩
    have hcm : A.Incident c m := (hl.trans hm'.symm) ▸ hcl
    exact A.not_incident_of_parallel_of_off hm hbm hbOff hcm acInc.2
  exact ⟨a, b, c, d, A.ordinary_triangle ⟨hab, hac, hbc, hnc⟩,
    A.ordinary_triangle ⟨hab, had, hbd, A.not_collinear_of_off_join hab hdOffAB⟩,
    A.ordinary_triangle ⟨hac, had, hcd, A.not_collinear_of_off_join hac hdOffAC⟩,
    A.ordinary_triangle ⟨hbc, hbd, hcd, hnBCD⟩⟩

/-- The projective completion of an affine plane. Its line at infinity is `none`. -/
def completion : ProjectivePlane.{max u v, v} where
  toIncidenceStructure := A.completionIncidence
  unique_join := A.completion_unique_join
  unique_meet := A.completion_unique_meet
  exists_quadrangle := by
    obtain ⟨a, b, c, d, h⟩ := A.completion_exists_ordinary_quadrangle
    exact ⟨.inl a, .inl b, .inl c, .inl d, h⟩

end JointGeometry.AffinePlane
