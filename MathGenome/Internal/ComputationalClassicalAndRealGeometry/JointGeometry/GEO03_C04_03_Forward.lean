import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_CoordinatePlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PerspectiveCases
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_03_Forward
import Mathlib.Tactic.Abel

namespace JointGeometry.CoordinatePlane

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable {hV : Module.finrank K V = 3}

private theorem mk_eq_point_of_mem {p : Projectivization K V} {v : V}
    (hv : v ≠ 0) (hmem : v ∈ p.submodule) : Projectivization.mk K v hv = p := by
  rw [Projectivization.submodule_eq] at hmem
  rw [← p.mk_rep]
  exact (Projectivization.mk_eq_mk_iff' K v p.rep hv p.rep_nonzero).2
    (Submodule.mem_span_singleton.mp hmem)

private theorem incident_mk_iff {v : V} (hv : v ≠ 0) (l : (plane hV).Line) :
    (plane hV).Incident (Projectivization.mk K v hv) l ↔ v ∈ l.val :=
  Projective.mem_pointSet_mk l.val v hv

private theorem join_incidence {a b : (plane hV).Point} (hab : a ≠ b) :
    (plane hV).Incident a ((plane hV).join hab) ∧
    (plane hV).Incident b ((plane hV).join hab) :=
  ((plane hV).toIncidenceStructure.join_eq_iff (plane hV).unique_join hab _).1 rfl

private theorem normalize_representatives {p q o : (plane hV).Point}
    (hpq : p ≠ q) (hop : o ≠ p) (hoq : o ≠ q)
    (ho : (plane hV).Incident o ((plane hV).join hpq)) :
    ∃ a b : V, a ≠ 0 ∧ a ∈ p.submodule ∧ b ≠ 0 ∧ b ∈ q.submodule ∧
      a - b = o.rep := by
  let := Module.finite_of_finrank_eq_succ hV
  let l : (plane hV).Line :=
    ⟨p.submodule ⊔ q.submodule, (Projective.line_through_points p q hpq).1⟩
  have hl : l = (plane hV).join hpq :=
    ((plane hV).toIncidenceStructure.join_eq_iff (plane hV).unique_join hpq l).2
      ⟨le_sup_left, le_sup_right⟩
  rw [← hl] at ho
  have hrep : o.rep ∈ p.submodule ⊔ q.submodule := by
    have hor : (plane hV).Incident (Projectivization.mk K o.rep o.rep_nonzero) l := by
      rw [o.mk_rep]
      exact ho
    exact (incident_mk_iff o.rep_nonzero l).1 hor
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hrep
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_add] at hac
    exact hoq (o.mk_rep.symm.trans (mk_eq_point_of_mem o.rep_nonzero (hac ▸ hc)))
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, add_zero] at hac
    exact hop (o.mk_rep.symm.trans (mk_eq_point_of_mem o.rep_nonzero (hac ▸ ha)))
  exact ⟨a, -c, ha0, ha, neg_ne_zero.mpr hc0, q.submodule.neg_mem hc, by simpa using hac⟩

private theorem difference_represents_meet
    {p₁ p₂ q₁ q₂ : (plane hV).Point} {hp : p₁ ≠ p₂} {hq : q₁ ≠ q₂}
    (hsides : (plane hV).join hp ≠ (plane hV).join hq)
    {a₁ a₂ b₁ b₂ : V} (ha₁0 : a₁ ≠ 0)
    (ha₁ : a₁ ∈ p₁.submodule) (ha₂ : a₂ ∈ p₂.submodule)
    (hb₁ : b₁ ∈ q₁.submodule) (hb₂ : b₂ ∈ q₂.submodule)
    (hnormalized : a₁ - b₁ = a₂ - b₂) :
    ∃ h : a₁ - a₂ ≠ 0, Projectivization.mk K (a₁ - a₂) h = (plane hV).meet hsides := by
  have hd : a₁ - a₂ ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    exact hp ((mk_eq_point_of_mem ha₁0 ha₁).symm.trans
      (mk_eq_point_of_mem ha₁0 (he'.symm ▸ ha₂)))
  have hdiff : a₁ - a₂ = b₁ - b₂ := by
    calc
      a₁ - a₂ = (a₁ - b₁) - (a₂ - b₂) + (b₁ - b₂) := by abel
      _ = b₁ - b₂ := by rw [hnormalized, sub_self, zero_add]
  have hA := join_incidence (hV := hV) hp
  have hB := join_incidence (hV := hV) hq
  refine ⟨hd, ((plane hV).meet_eq_iff hsides _).2 ⟨?_, ?_⟩⟩
  · exact (incident_mk_iff hd _).2 (((plane hV).join hp).val.sub_mem (hA.1 ha₁) (hA.2 ha₂))
  · apply (incident_mk_iff hd _).2
    rw [hdiff]
    exact ((plane hV).join hq).val.sub_mem (hB.1 hb₁) (hB.2 hb₂)

/-- Desargues' forward implication in the plane of a three-dimensional vector space. -/
theorem desarguesian (hV : Module.finrank K V = 3) : (plane hV).Desarguesian := by
  intro C ⟨o, ho⟩
  by_cases hv : C.IsVertex o
  · exact C.collinearOfCenterIsVertex ho hv
  simp only [DesarguesConfiguration.IsVertex, not_or] at hv
  obtain ⟨hoa₁, hoa₂, hoa₃, hob₁, hob₂, hob₃⟩ := hv
  obtain ⟨a₁, b₁, ha₁0, ha₁, _, hb₁, h₁⟩ :=
    normalize_representatives (hV := hV) C.distinct₁ hoa₁ hob₁ ho.1
  obtain ⟨a₂, b₂, ha₂0, ha₂, _, hb₂, h₂⟩ :=
    normalize_representatives (hV := hV) C.distinct₂ hoa₂ hob₂ ho.2.1
  obtain ⟨a₃, b₃, _, ha₃, _, hb₃, h₃⟩ :=
    normalize_representatives (hV := hV) C.distinct₃ hoa₃ hob₃ ho.2.2
  obtain ⟨hd12, hm12⟩ :=
    difference_represents_meet (hV := hV) C.sides12_ne ha₁0 ha₁ ha₂ hb₁ hb₂ (h₁.trans h₂.symm)
  obtain ⟨hd13, hm13⟩ :=
    difference_represents_meet (hV := hV) C.sides13_ne ha₁0 ha₁ ha₃ hb₁ hb₃ (h₁.trans h₃.symm)
  obtain ⟨hd23, hm23⟩ :=
    difference_represents_meet (hV := hV) C.sides23_ne ha₂0 ha₂ ha₃ hb₂ hb₃ (h₂.trans h₃.symm)
  change Projectivization.mk K _ hd12 = C.sideMeet12 at hm12
  change Projectivization.mk K _ hd13 = C.sideMeet13 at hm13
  change Projectivization.mk K _ hd23 = C.sideMeet23 at hm23
  have ⟨l, hl12, hl13⟩ :
      ∃ l : (plane hV).Line, (plane hV).Incident C.sideMeet12 l ∧
        (plane hV).Incident C.sideMeet13 l := by
    by_cases h : C.sideMeet12 = C.sideMeet13
    · have h12 := (((plane hV).meet_eq_iff C.sides12_ne C.sideMeet12).1 rfl).1
      exact ⟨_, h12, h ▸ h12⟩
    · exact ⟨_, join_incidence (hV := hV) h⟩
  refine ⟨l, hl12, hl13, ?_⟩
  rw [← hm12, incident_mk_iff hd12] at hl12
  rw [← hm13, incident_mk_iff hd13] at hl13
  rw [← hm23, incident_mk_iff hd23]
  rw [show a₂ - a₃ = (a₁ - a₃) - (a₁ - a₂) by abel]
  exact l.val.sub_mem hl13 hl12

/-- Any plane with this coordinate incidence structure satisfies forward Desargues. -/
theorem desarguesian_of_incidence (hV : Module.finrank K V = 3)
    (P : ProjectivePlane) (hP : P.toIncidenceStructure = incidence K V) : P.Desarguesian := by
  have heq : P = plane hV := by
    cases P with
    | mk I _ _ _ =>
      change I = incidence K V at hP
      subst I
      rfl
  rw [heq]
  exact desarguesian hV

end JointGeometry.CoordinatePlane
