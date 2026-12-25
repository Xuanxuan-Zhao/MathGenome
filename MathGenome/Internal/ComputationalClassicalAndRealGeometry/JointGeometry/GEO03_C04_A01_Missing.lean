import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PerspectiveCases
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace JointGeometry.DesarguesConfiguration

open private join_incidence meet_incidence lines_eq_of_incident points_eq_of_incident
  not_vertex_iff point_on_side_ne_vertex center_off_side
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PerspectiveCases

universe u v

variable {P : ProjectivePlane.{u, v}}

private theorem ne_of_off_line {a b : P.Point} {l : P.Line}
    (ha : ¬ P.Incident a l) (hb : P.Incident b l) : a ≠ b :=
  fun h => ha (h.symm ▸ hb)

private theorem lines_ne_of_off_point {a : P.Point} {l m : P.Line}
    (hl : P.Incident a l) (hm : ¬ P.Incident a m) : l ≠ m :=
  fun h => hm (h ▸ hl)

private theorem triple_injective {a b c : P.Point} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : Function.Injective (![a, b, c] : Fin 3 → P.Point) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact False.elim (hab h) | exact False.elim (hab h.symm) |
      exact False.elim (hac h) | exact False.elim (hac h.symm) |
      exact False.elim (hbc h) | exact False.elim (hbc h.symm)

private theorem cross_joins_ne {a b : Fin 3 → P.Point}
    {l m : P.Line} (hlm : l ≠ m)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (onA : ∀ i, P.Incident (a i) l) (onB : ∀ i, P.Incident (b i) m)
    (hab : ∀ i j, a i ≠ b j) {i j : Fin 3} (hij : i ≠ j) :
    P.join (hab i j) ≠ P.join (hab j i) := by
  intro he
  have first := join_incidence (hab i j)
  have second := join_incidence (hab j i)
  exact hlm ((lines_eq_of_incident (ha.ne hij) (onA i) (onA j)
    first.1 (he.symm ▸ second.1)).trans
    (lines_eq_of_incident (hb.ne hij) (he.symm ▸ second.2) first.2 (onB i) (onB j)))

/-- The proposed cross-intersection is incident to both lines through the indicated pairs. -/
private def Crosses (P : ProjectivePlane.{u, v}) (a b c d x : P.Point) : Prop :=
  ∃ l m : P.Line, (P.Incident a l ∧ P.Incident b l ∧ P.Incident x l) ∧
    (P.Incident c m ∧ P.Incident d m ∧ P.Incident x m)

private theorem cross_eq_meet {a b c d x : P.Point} {hab : a ≠ b} {hcd : c ≠ d}
    (hne : P.join hab ≠ P.join hcd) (hx : Crosses P a b c d x) : x = P.meet hne := by
  obtain ⟨l, m, ⟨ha, hb, hx₁⟩, hc, hd, hx₂⟩ := hx
  have hl : l = P.join hab := (P.toIncidenceStructure.join_eq_iff P.unique_join hab l).2 ⟨ha, hb⟩
  have hm : m = P.join hcd := (P.toIncidenceStructure.join_eq_iff P.unique_join hcd m).2 ⟨hc, hd⟩
  apply (P.meet_eq_iff hne x).2
  rw [← hl, ← hm]
  exact ⟨hx₁, hx₂⟩

/-- Pappus in the order of the cross-pairs 12, 13, 23. The three points
in the first triple are off the line of the second triple. -/
private theorem pappus_six (hP : P.Pappian)
    {a₁ a₂ a₃ b₁ b₂ b₃ x₁₂ x₁₃ x₂₃ : P.Point} {l m : P.Line}
    (hlm : l ≠ m)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃)
    (ha₁ : P.Incident a₁ l) (ha₂ : P.Incident a₂ l) (ha₃ : P.Incident a₃ l)
    (hb₁ : P.Incident b₁ m) (hb₂ : P.Incident b₂ m) (hb₃ : P.Incident b₃ m)
    (off₁ : ¬ P.Incident a₁ m) (off₂ : ¬ P.Incident a₂ m) (off₃ : ¬ P.Incident a₃ m)
    (hx₁₂ : Crosses P a₁ b₂ a₂ b₁ x₁₂)
    (hx₁₃ : Crosses P a₁ b₃ a₃ b₁ x₁₃)
    (hx₂₃ : Crosses P a₂ b₃ a₃ b₂ x₂₃) :
    P.toIncidenceStructure.Collinear x₁₂ x₁₃ x₂₃ := by
  have ha := triple_injective ha₁₂ ha₁₃ ha₂₃
  have hb := triple_injective hb₁₂ hb₁₃ hb₂₃
  have onA (i : Fin 3) : P.Incident (![a₁, a₂, a₃] i) l := by
    fin_cases i <;> assumption
  have onB (i : Fin 3) : P.Incident (![b₁, b₂, b₃] i) m := by
    fin_cases i <;> assumption
  have offA (i : Fin 3) : ¬ P.Incident (![a₁, a₂, a₃] i) m := by
    fin_cases i <;> assumption
  have hab (i j : Fin 3) : ![a₁, a₂, a₃] i ≠ ![b₁, b₂, b₃] j :=
    ne_of_off_line (offA i) (onB j)
  let D : PappusConfiguration P :=
    { a := ![a₁, a₂, a₃]
      b := ![b₁, b₂, b₃]
      injectiveA := ha
      injectiveB := hb
      distinctAB := hab
      supportA := l
      supportB := m
      supports_ne := hlm
      onSupportA := onA
      onSupportB := onB
      crossLines12_ne := cross_joins_ne hlm ha hb onA onB hab (by decide)
      crossLines13_ne := cross_joins_ne hlm ha hb onA onB hab (by decide)
      crossLines23_ne := cross_joins_ne hlm ha hb onA onB hab (by decide) }
  have eq₁₂ : x₁₂ = D.crossMeet12 := cross_eq_meet D.crossLines12_ne hx₁₂
  have eq₁₃ : x₁₃ = D.crossMeet13 := cross_eq_meet D.crossLines13_ne hx₁₃
  have eq₂₃ : x₂₃ = D.crossMeet23 := cross_eq_meet D.crossLines23_ne hx₂₃
  rw [eq₁₂, eq₁₃, eq₂₃]
  exact hP D

/-- The nonvertex perspective case with (A_1) off (B_2B_3) and
(B_3) off (A_1A_2). -/
theorem collinearOfMissingIncidences (C : DesarguesConfiguration P) {o : P.Point}
    (hP : P.Pappian) (hPerspective : C.PerspectiveFrom o) (ho : ¬ C.IsVertex o)
    (offA₁ : ¬ P.Incident C.a₁ (P.join C.triangleB.2.2.1))
    (offB₃ : ¬ P.Incident C.b₃ (P.join C.triangleA.1)) :
    P.toIncidenceStructure.Collinear C.sideMeet12 C.sideMeet13 C.sideMeet23 := by
  obtain ⟨h₁, h₂, h₃⟩ := hPerspective
  obtain ⟨⟨hoa₁, _, hoa₃⟩, hob₁, _, hob₃⟩ := (not_vertex_iff C).1 ho
  obtain ⟨⟨offOa12, offOa13, _⟩, _, offOb13, offOb23⟩ :=
    C.centerOffSides ⟨h₁, h₂, h₃⟩ ho
  obtain ⟨⟨_, _, ha₁b₃⟩, _, _⟩ := C.crossVerticesDistinct ⟨h₁, h₂, h₃⟩ ho
  obtain ⟨r12, r13, _⟩ := C.raysPairwiseDistinct
  have ray₁ := join_incidence C.distinct₁
  have ray₂ := join_incidence C.distinct₂
  have ray₃ := join_incidence C.distinct₃
  have a12 := join_incidence C.triangleA.1
  have a13 := join_incidence C.triangleA.2.1
  have a23 := join_incidence C.triangleA.2.2.1
  have b12 := join_incidence C.triangleB.1
  have b13 := join_incidence C.triangleB.2.1
  have b23 := join_incidence C.triangleB.2.2.1
  have p12 := meet_incidence C.sides12_ne
  have p13 := meet_incidence C.sides13_ne
  have p23 := meet_incidence C.sides23_ne
  have offA₃ : ¬ P.Incident C.a₃ (P.join C.triangleA.1) :=
    fun h => C.triangleA.2.2.2 ⟨_, a12.1, a12.2, h⟩
  have offB₁ : ¬ P.Incident C.b₁ (P.join C.triangleB.2.2.1) :=
    fun h => C.triangleB.2.2.2 ⟨_, h, b23.1, b23.2⟩
  have offA₁ray₂ : ¬ P.Incident C.a₁ (P.join C.distinct₂) := by
    intro h
    exact hoa₁ (points_eq_of_incident r12 h₁ h₂ ray₁.1 h)

  let qLines := lines_ne_of_off_point a12.1 offA₁
  let Q := P.meet qLines
  have onQ := meet_incidence qLines
  have q_ne_a₁ := (ne_of_off_line offA₁ onQ.2).symm
  have q_ne_b₃ := (ne_of_off_line offB₃ onQ.1).symm
  have q_ne_a₂ : Q ≠ C.a₂ :=
    point_on_side_ne_vertex h₂ offOb23 ray₂.1 ray₂.2 b23.1 onQ.2 C.distinct₂
  have q_ne_b₂ : Q ≠ C.b₂ :=
    point_on_side_ne_vertex h₂ offOa12 ray₂.2 ray₂.1 a12.2 onQ.1 C.distinct₂.symm
  have o_ne_q : o ≠ Q := ne_of_off_line offOa12 onQ.1

  have mixed := join_incidence ha₁b₃
  let xLines := lines_ne_of_off_point mixed.1 offA₁ray₂
  let X := P.meet xLines
  have onX := meet_incidence xLines
  have x_ne_a₂ : X ≠ C.a₂ := by
    intro h
    have eq := lines_eq_of_incident C.triangleA.1 mixed.1 (h ▸ onX.1) a12.1 a12.2
    exact offB₃ (eq ▸ mixed.2)
  have x_ne_b₂ : X ≠ C.b₂ := by
    intro h
    have eq := lines_eq_of_incident C.triangleB.2.2.1 (h ▸ onX.1) mixed.2 b23.1 b23.2
    exact offA₁ (eq ▸ mixed.1)
  have x_ne_o : X ≠ o :=
    (ne_of_off_line (center_off_side r13 hoa₁ hob₃ ha₁b₃ h₁ h₃ ray₁.1 ray₃.2)
      onX.1).symm
  have ray₂_ne_a12 := lines_ne_of_off_point h₂ offOa12
  have ray₂_ne_b23 := lines_ne_of_off_point h₂ offOb23
  have offXa12 : ¬ P.Incident X (P.join C.triangleA.1) := by
    intro hx
    exact x_ne_a₂ (points_eq_of_incident ray₂_ne_a12 onX.2 hx ray₂.1 a12.2)
  have offXb23 : ¬ P.Incident X (P.join C.triangleB.2.2.1) := by
    intro hx
    exact x_ne_b₂ (points_eq_of_incident ray₂_ne_b23 onX.2 hx ray₂.2 b23.1)

  have onOQ := join_incidence o_ne_q
  let eLines := (lines_ne_of_off_point onOQ.1 offOa13).symm
  let fLines := (lines_ne_of_off_point onOQ.1 offOb13).symm
  let E := P.meet eLines
  let F := P.meet fLines
  have onE := meet_incidence eLines
  have onF := meet_incidence fLines
  have oq_ne_a12 := lines_ne_of_off_point onOQ.1 offOa12
  have oq_ne_b23 := lines_ne_of_off_point onOQ.1 offOb23
  have offA₁oq : ¬ P.Incident C.a₁ (P.join o_ne_q) := by
    intro h
    exact q_ne_a₁ (points_eq_of_incident oq_ne_a12 onOQ.2 onQ.1 h a12.1)
  have offB₃oq : ¬ P.Incident C.b₃ (P.join o_ne_q) := by
    intro h
    exact q_ne_b₃ (points_eq_of_incident oq_ne_b23 onOQ.2 onQ.2 h b23.2)
  have offXoq : ¬ P.Incident X (P.join o_ne_q) := by
    intro h
    have eq := lines_eq_of_incident x_ne_o h onOQ.1 onX.2 h₂
    exact q_ne_a₂ (points_eq_of_incident ray₂_ne_a12 (eq ▸ onOQ.2) onQ.1 ray₂.1 a12.2)

  -- The array (O, A₃, B₃) and (A₁, Q, A₂) gives (E, X, P₁)
  -- in the cross-pair order 12, 13, 23.
  have first : P.toIncidenceStructure.Collinear E X C.sideMeet23 :=
    pappus_six hP (lines_ne_of_off_point h₃ offOa12)
      hoa₃ hob₃ C.distinct₃ q_ne_a₁.symm C.triangleA.1 q_ne_a₂
      h₃ ray₃.1 ray₃.2 a12.1 onQ.1 a12.2 offOa12 offA₃ offB₃
      ⟨_, _, ⟨onOQ.1, onOQ.2, onE.2⟩, a13.2, a13.1, onE.1⟩
      ⟨_, _, ⟨h₂, ray₂.1, onX.2⟩, mixed.2, mixed.1, onX.1⟩
      ⟨_, _, ⟨a23.2, a23.1, p23.1⟩, b23.2, onQ.2, p23.2⟩
  -- The array (O, A₁, B₁) and (B₃, B₂, Q) gives (X, F, P₃).
  have second : P.toIncidenceStructure.Collinear X F C.sideMeet12 :=
    pappus_six hP (lines_ne_of_off_point h₁ offOb23)
      hoa₁ hob₁ C.distinct₁ C.triangleB.2.2.1.symm q_ne_b₃.symm q_ne_b₂.symm
      h₁ ray₁.1 ray₁.2 b23.2 b23.1 onQ.2 offOb23 offA₁ offB₁
      ⟨_, _, ⟨h₂, ray₂.2, onX.2⟩, mixed.1, mixed.2, onX.1⟩
      ⟨_, _, ⟨onOQ.1, onOQ.2, onF.2⟩, b13.1, b13.2, onF.1⟩
      ⟨_, _, ⟨a12.1, onQ.1, p12.1⟩, b12.1, b12.2, p12.2⟩

  obtain ⟨l, el, xl, p23l⟩ := first
  obtain ⟨m, xm, fm, p12m⟩ := second
  by_cases hef : E = F
  · have ep13 : E = C.sideMeet13 :=
      (P.meet_eq_iff C.sides13_ne _).2 ⟨onE.1, hef.symm ▸ onF.1⟩
    -- Both axes now contain the distinct points X and P₂.
    have em : P.Incident E m := hef.symm ▸ fm
    have eq := lines_eq_of_incident (ne_of_off_line offXoq onE.2) xl el xm em
    exact ⟨l, eq.symm ▸ p12m, ep13 ▸ el, p23l⟩
  · have e_ne_q : E ≠ Q := by
      intro h
      have a12_ne_a13 := lines_ne_of_off_point a13.2 offA₃
      have qa13 : P.Incident Q (P.join C.triangleA.2.1) := h ▸ onE.1
      exact q_ne_a₁ (points_eq_of_incident a12_ne_a13 qa13 onQ.1 a13.1 a12.1)
    have f_ne_q : F ≠ Q := by
      intro h
      have b13_ne_b23 := lines_ne_of_off_point b13.1 offB₁
      have qb13 : P.Incident Q (P.join C.triangleB.2.1) := h ▸ onF.1
      exact q_ne_b₃ (points_eq_of_incident b13_ne_b23 qb13 onQ.2 b13.2 b23.2)
    -- The array (A₁, B₃, X) and (F, E, Q) gives (P₂, P₃, P₁).
    obtain ⟨axis, p13axis, p12axis, p23axis⟩ :
        P.toIncidenceStructure.Collinear C.sideMeet13 C.sideMeet12 C.sideMeet23 :=
      pappus_six hP (lines_ne_of_off_point mixed.1 offA₁oq)
        ha₁b₃ (ne_of_off_line offXa12 a12.1).symm (ne_of_off_line offXb23 b23.2).symm
        (Ne.symm hef) f_ne_q e_ne_q mixed.1 mixed.2 onX.1 onF.2 onE.2 onOQ.2
        offA₁oq offB₃oq offXoq
        ⟨_, _, ⟨a13.1, onE.1, p13.1⟩, b13.2, onF.1, p13.2⟩
        ⟨_, _, ⟨a12.1, onQ.1, p12.1⟩, xm, fm, p12m⟩
        ⟨_, _, ⟨b23.2, onQ.2, p23.2⟩, xl, el, p23l⟩
    exact ⟨axis, p12axis, p13axis, p23axis⟩

end JointGeometry.DesarguesConfiguration
