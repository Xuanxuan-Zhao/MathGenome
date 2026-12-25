import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A01_Missing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A01_Circumscribed
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Tauto

namespace JointGeometry

universe u v

namespace DesarguesConfiguration

variable {P : ProjectivePlane.{u, v}}

open private join_incidence meet_incidence lines_eq_of_incident
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PerspectiveCases

private theorem join_reverse {a b : P.Point} (h : a ≠ b) :
    P.join h.symm = P.join h :=
  lines_eq_of_incident h (join_incidence h.symm).2 (join_incidence h.symm).1
    (join_incidence h).1 (join_incidence h).2

private theorem meet_reverse {l m : P.Line} (h : l ≠ m) :
    P.meet h.symm = P.meet h :=
  ((P.meet_eq_iff h.symm _).2 ⟨(meet_incidence h).2, (meet_incidence h).1⟩).symm

/-- Cyclically relabel both triangles by taking their vertices in order 2, 3, 1. -/
private noncomputable def cycle (C : DesarguesConfiguration P) : DesarguesConfiguration P where
  a₁ := C.a₂
  a₂ := C.a₃
  a₃ := C.a₁
  b₁ := C.b₂
  b₂ := C.b₃
  b₃ := C.b₁
  triangleA := ⟨C.triangleA.2.2.1, C.triangleA.1.symm, C.triangleA.2.1.symm,
    fun ⟨l, h₂, h₃, h₁⟩ => C.triangleA.2.2.2 ⟨l, h₁, h₂, h₃⟩⟩
  triangleB := ⟨C.triangleB.2.2.1, C.triangleB.1.symm, C.triangleB.2.1.symm,
    fun ⟨l, h₂, h₃, h₁⟩ => C.triangleB.2.2.2 ⟨l, h₁, h₂, h₃⟩⟩
  distinct₁ := C.distinct₂
  distinct₂ := C.distinct₃
  distinct₃ := C.distinct₁
  sides12_ne := C.sides23_ne
  sides13_ne := by
    rw [join_reverse C.triangleA.1, join_reverse C.triangleB.1]
    exact C.sides12_ne
  sides23_ne := by
    rw [join_reverse C.triangleA.2.1, join_reverse C.triangleB.2.1]
    exact C.sides13_ne

private theorem cycle_perspective (C : DesarguesConfiguration P) {o : P.Point}
    (h : C.PerspectiveFrom o) : C.cycle.PerspectiveFrom o :=
  ⟨h.2.1, h.2.2, h.1⟩

private theorem cycle_not_vertex (C : DesarguesConfiguration P) {o : P.Point}
    (h : ¬ C.IsVertex o) : ¬ C.cycle.IsVertex o := by
  simp only [cycle, IsVertex] at *
  tauto

private theorem sideMeet_cycle13 (C : DesarguesConfiguration P) :
    C.cycle.sideMeet13 = C.sideMeet12 := by
  symm
  apply (P.meet_eq_iff C.cycle.sides13_ne C.sideMeet12).2
  change P.Incident C.sideMeet12 (P.join C.triangleA.1.symm) ∧
    P.Incident C.sideMeet12 (P.join C.triangleB.1.symm)
  rw [join_reverse C.triangleA.1, join_reverse C.triangleB.1]
  exact meet_incidence C.sides12_ne

private theorem sideMeet_cycle23 (C : DesarguesConfiguration P) :
    C.cycle.sideMeet23 = C.sideMeet13 := by
  symm
  apply (P.meet_eq_iff C.cycle.sides23_ne C.sideMeet13).2
  change P.Incident C.sideMeet13 (P.join C.triangleA.2.1.symm) ∧
    P.Incident C.sideMeet13 (P.join C.triangleB.2.1.symm)
  rw [join_reverse C.triangleA.2.1, join_reverse C.triangleB.2.1]
  exact meet_incidence C.sides13_ne

private theorem collinear_of_cycle (C : DesarguesConfiguration P)
    (h : P.toIncidenceStructure.Collinear
      C.cycle.sideMeet12 C.cycle.sideMeet13 C.cycle.sideMeet23) :
    P.toIncidenceStructure.Collinear C.sideMeet12 C.sideMeet13 C.sideMeet23 := by
  rw [sideMeet_cycle13, sideMeet_cycle23] at h
  obtain ⟨l, h₂₃, h₁₂, h₁₃⟩ := h
  exact ⟨l, h₁₂, h₁₃, h₂₃⟩

private def exchange (C : DesarguesConfiguration P) : DesarguesConfiguration P where
  a₁ := C.b₁
  a₂ := C.b₂
  a₃ := C.b₃
  b₁ := C.a₁
  b₂ := C.a₂
  b₃ := C.a₃
  triangleA := C.triangleB
  triangleB := C.triangleA
  distinct₁ := C.distinct₁.symm
  distinct₂ := C.distinct₂.symm
  distinct₃ := C.distinct₃.symm
  sides12_ne := C.sides12_ne.symm
  sides13_ne := C.sides13_ne.symm
  sides23_ne := C.sides23_ne.symm

private theorem exchange_perspective (C : DesarguesConfiguration P) {o : P.Point}
    (h : C.PerspectiveFrom o) : C.exchange.PerspectiveFrom o := by
  change P.Incident o (P.join C.distinct₁.symm) ∧
    P.Incident o (P.join C.distinct₂.symm) ∧ P.Incident o (P.join C.distinct₃.symm)
  rwa [join_reverse C.distinct₁, join_reverse C.distinct₂, join_reverse C.distinct₃]

private theorem exchange_not_vertex (C : DesarguesConfiguration P) {o : P.Point}
    (h : ¬ C.IsVertex o) : ¬ C.exchange.IsVertex o := by
  simp only [exchange, IsVertex] at *
  tauto

private theorem collinear_of_exchange (C : DesarguesConfiguration P)
    (h : P.toIncidenceStructure.Collinear
      C.exchange.sideMeet12 C.exchange.sideMeet13 C.exchange.sideMeet23) :
    P.toIncidenceStructure.Collinear C.sideMeet12 C.sideMeet13 C.sideMeet23 := by
  change P.toIncidenceStructure.Collinear
    (P.meet C.sides12_ne.symm) (P.meet C.sides13_ne.symm) (P.meet C.sides23_ne.symm) at h
  rwa [meet_reverse C.sides12_ne, meet_reverse C.sides13_ne, meet_reverse C.sides23_ne] at h

-- These two incidences would identify both sides with the third vertex join.
private theorem incompatible_opposite_incidences (C : DesarguesConfiguration P) {o : P.Point}
    (h : C.PerspectiveFrom o) (ho : ¬ C.IsVertex o)
    (ha₁ : P.Incident C.a₁ (P.join C.triangleB.2.2.1)) :
    ¬ P.Incident C.b₂ (P.join C.triangleA.2.1) := by
  intro hb₂
  have ha := join_incidence C.triangleA.2.1
  have hb := join_incidence C.triangleB.2.2.1
  have hside := lines_eq_of_incident
    (C.crossVerticesDistinct h ho).1.2.1 ha.1 hb₂ ha₁ hb.1
  have hray := lines_eq_of_incident C.distinct₃ ha.2 (hside.symm ▸ hb.2)
    (join_incidence C.distinct₃).1 (join_incidence C.distinct₃).2
  exact (C.centerOffSides h ho).1.2.1 (hray.symm ▸ h.2.2)

private theorem collinear_of_nonvertex_center (C : DesarguesConfiguration P) {o : P.Point}
    (hP : P.Pappian) (h : C.PerspectiveFrom o) (ho : ¬ C.IsVertex o) :
    P.toIncidenceStructure.Collinear C.sideMeet12 C.sideMeet13 C.sideMeet23 := by
  classical
  have hcycle := C.cycle_perspective h
  have hocycle := C.cycle_not_vertex ho
  have hcycle₂ := C.cycle.cycle_perspective hcycle
  have hocycle₂ := C.cycle.cycle_not_vertex hocycle
  by_cases h₁ : P.Incident C.a₁ (P.join C.triangleB.2.2.1) ∨
      P.Incident C.b₃ (P.join C.triangleA.1)
  · by_cases h₂ : P.Incident C.a₂ (P.join C.triangleB.2.1) ∨
        P.Incident C.b₁ (P.join C.triangleA.2.2.1)
    · by_cases h₃ : P.Incident C.a₃ (P.join C.triangleB.1) ∨
          P.Incident C.b₂ (P.join C.triangleA.2.1)
      · have hi₁ := C.incompatible_opposite_incidences h ho
        have hi₂ : P.Incident C.a₂ (P.join C.triangleB.2.1) →
            ¬ P.Incident C.b₃ (P.join C.triangleA.1) := by
          have hi := C.cycle.incompatible_opposite_incidences hcycle hocycle
          change P.Incident C.a₂ (P.join C.triangleB.2.1.symm) →
            ¬ P.Incident C.b₃ (P.join C.triangleA.1.symm) at hi
          rwa [join_reverse C.triangleB.2.1, join_reverse C.triangleA.1] at hi
        have hi₃ : P.Incident C.a₃ (P.join C.triangleB.1) →
            ¬ P.Incident C.b₁ (P.join C.triangleA.2.2.1) := by
          have hi := C.cycle.cycle.incompatible_opposite_incidences hcycle₂ hocycle₂
          change P.Incident C.a₃ (P.join C.triangleB.1) →
            ¬ P.Incident C.b₁ (P.join C.triangleA.2.2.1.symm) at hi
          rwa [join_reverse C.triangleA.2.2.1] at hi
        -- Each true A-incidence forces the preceding one around the cycle.
        -- If all A-incidences fail, the three disjunctions give all B-incidences.
        have hcirc :
            (P.Incident C.a₁ (P.join C.triangleB.2.2.1) ∧
             P.Incident C.a₂ (P.join C.triangleB.2.1) ∧
             P.Incident C.a₃ (P.join C.triangleB.1)) ∨
            (P.Incident C.b₁ (P.join C.triangleA.2.2.1) ∧
             P.Incident C.b₂ (P.join C.triangleA.2.1) ∧
             P.Incident C.b₃ (P.join C.triangleA.1)) := by
          by_cases ha₁ : P.Incident C.a₁ (P.join C.triangleB.2.2.1)
          · have ha₃ := h₃.resolve_right (hi₁ ha₁)
            exact Or.inl ⟨ha₁, h₂.resolve_right (hi₃ ha₃), ha₃⟩
          · have hb₃ := h₁.resolve_left ha₁
            have hb₁ := h₂.resolve_left (fun ha₂ => hi₂ ha₂ hb₃)
            exact Or.inr ⟨hb₁, h₃.resolve_left (fun ha₃ => hi₃ ha₃ hb₁), hb₃⟩
        rcases hcirc with ⟨ha₁, ha₂, ha₃⟩ | ⟨hb₁, hb₂, hb₃⟩
        · exact collinearOfCircumscribed hP C h ho ha₁ ha₂ ha₃
        · exact C.collinear_of_exchange
            (collinearOfCircumscribed hP C.exchange (C.exchange_perspective h)
              (C.exchange_not_vertex ho) hb₁ hb₂ hb₃)
      · push Not at h₃
        apply C.collinear_of_cycle
        apply C.cycle.collinear_of_cycle
        exact C.cycle.cycle.collinearOfMissingIncidences hP hcycle₂ hocycle₂
          (by simpa only [cycle, join_reverse C.triangleB.1] using h₃.1)
          (by simpa only [cycle, join_reverse C.triangleA.2.1] using h₃.2)
    · push Not at h₂
      apply C.collinear_of_cycle
      exact C.cycle.collinearOfMissingIncidences hP hcycle hocycle
        (by simpa only [cycle, join_reverse C.triangleB.2.1] using h₂.1) h₂.2
  · push Not at h₁
    exact C.collinearOfMissingIncidences hP h ho h₁.1 h₁.2

end DesarguesConfiguration

/-- GEO03-C04-A01. Every abstract Pappian projective plane is Desarguesian. -/
theorem ProjectivePlane.desarguesian_of_pappian (P : ProjectivePlane.{u, v})
    (hP : P.Pappian) : P.Desarguesian := by
  classical
  intro C h
  obtain ⟨o, h⟩ := h
  by_cases ho : C.IsVertex o
  · exact C.collinearOfCenterIsVertex h ho
  · exact C.collinear_of_nonvertex_center hP h ho

end JointGeometry
