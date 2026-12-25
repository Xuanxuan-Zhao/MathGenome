import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PerspectiveCases
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A01_Circumscribed
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace JointGeometry.DesarguesConfiguration

universe u v

variable {P : ProjectivePlane.{u, v}}

open private join_incidence meet_incidence lines_eq_of_incident points_eq_of_incident
  not_vertex_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PerspectiveCases

private theorem off_line_of_distinct_intersection {l m : P.Line} {x y : P.Point}
    (hlm : l ≠ m) (hxy : x ≠ y) (hxl : P.Incident x l)
    (hyl : P.Incident y l) (hym : P.Incident y m) : ¬ P.Incident x m :=
  fun hxm => hxy (points_eq_of_incident hlm hxl hxm hyl hym)

private theorem on_join_of_collinear {a b x : P.Point} (hab : a ≠ b)
    (h : P.toIncidenceStructure.Collinear a b x) : P.Incident x (P.join hab) := by
  obtain ⟨l, ha, hb, hx⟩ := h
  rw [← lines_eq_of_incident hab ha hb (join_incidence hab).1 (join_incidence hab).2]
  exact hx

private theorem injective_triple {X : Type*} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → X) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact (hab h).elim
    | exact (hab h.symm).elim
    | exact (hac h).elim
    | exact (hac h.symm).elim
    | exact (hbc h).elim
    | exact (hbc h.symm).elim

/-- Pappus with specified cross intersections. The first triple avoids the
second support, which ensures cross distinctness and distinct cross lines. -/
private theorem pappus_of_collinear (hP : P.Pappian) {a b : Fin 3 → P.Point}
    (ha : Function.Injective a) (hb : Function.Injective b) {l m : P.Line}
    (hal : ∀ i, P.Incident (a i) l) (hbm : ∀ i, P.Incident (b i) m)
    (ham : ∀ i, ¬ P.Incident (a i) m)
    {x12 x13 x23 : P.Point}
    (h12 : P.toIncidenceStructure.Collinear (a 0) (b 1) x12)
    (h21 : P.toIncidenceStructure.Collinear (a 1) (b 0) x12)
    (h13 : P.toIncidenceStructure.Collinear (a 0) (b 2) x13)
    (h31 : P.toIncidenceStructure.Collinear (a 2) (b 0) x13)
    (h23 : P.toIncidenceStructure.Collinear (a 1) (b 2) x23)
    (h32 : P.toIncidenceStructure.Collinear (a 2) (b 1) x23) :
    P.toIncidenceStructure.Collinear x12 x13 x23 := by
  have hd (i j : Fin 3) : a i ≠ b j := fun e => ham i (e.symm ▸ hbm j)
  have cross_ne {i j : Fin 3} (hij : i ≠ j) :
      P.join (hd i j) ≠ P.join (hd j i) := by
    intro e
    have hbi : P.Incident (b i) (P.join (hd i j)) := e.symm ▸ (join_incidence (hd j i)).2
    have hl := lines_eq_of_incident (fun he => hij (hb he))
      hbi (join_incidence (hd i j)).2 (hbm i) (hbm j)
    exact ham i (hl ▸ (join_incidence (hd i j)).1)
  let conf : PappusConfiguration P :=
    { a := a, b := b, injectiveA := ha, injectiveB := hb, distinctAB := hd,
      supportA := l, supportB := m, supports_ne := fun e => ham 0 (e ▸ hal 0),
      onSupportA := hal, onSupportB := hbm,
      crossLines12_ne := cross_ne (by decide), crossLines13_ne := cross_ne (by decide),
      crossLines23_ne := cross_ne (by decide) }
  have meet_eq {i j : Fin 3} (hij : P.join (hd i j) ≠ P.join (hd j i)) {x : P.Point}
      (h : P.toIncidenceStructure.Collinear (a i) (b j) x)
      (h' : P.toIncidenceStructure.Collinear (a j) (b i) x) : x = P.meet hij :=
    (P.meet_eq_iff hij x).2
      ⟨on_join_of_collinear (hd i j) h, on_join_of_collinear (hd j i) h'⟩
  have e12 : x12 = conf.crossMeet12 := meet_eq conf.crossLines12_ne h12 h21
  have e13 : x13 = conf.crossMeet13 := meet_eq conf.crossLines13_ne h13 h31
  have e23 : x23 = conf.crossMeet23 := meet_eq conf.crossLines23_ne h23 h32
  rw [e12, e13, e23]
  exact hP conf

/-- The circumscribed case in the synthetic implication from Pappus to Desargues. -/
theorem collinearOfCircumscribed (hP : P.Pappian) (C : DesarguesConfiguration P)
    {o : P.Point} (h : C.PerspectiveFrom o) (ho : ¬ C.IsVertex o)
    (ha₁ : P.Incident C.a₁ (P.join C.triangleB.2.2.1))
    (ha₂ : P.Incident C.a₂ (P.join C.triangleB.2.1))
    (ha₃ : P.Incident C.a₃ (P.join C.triangleB.1)) :
    P.toIncidenceStructure.Collinear C.sideMeet12 C.sideMeet13 C.sideMeet23 := by
  obtain ⟨⟨o_ne_a₁, o_ne_a₂, o_ne_a₃⟩, o_ne_b₁, _, o_ne_b₃⟩ :=
    (not_vertex_iff C).1 ho
  obtain ⟨⟨o_off_A12, _, _⟩, o_off_B12, _, o_off_B23⟩ := C.centerOffSides h ho
  obtain ⟨⟨p₃_ne_a₁, p₃_ne_a₂, p₃_ne_a₃⟩, p₃_ne_b₁, p₃_ne_b₂, p₃_ne_b₃⟩ :=
    (not_vertex_iff C).1 (C.sideMeetsOffVertices h ho).1
  obtain ⟨r₁₂, _, _⟩ := C.raysPairwiseDistinct
  obtain ⟨⟨_, _, a₁_ne_b₃⟩, ⟨_, _, a₂_ne_b₃⟩, _⟩ := C.crossVerticesDistinct h ho
  obtain ⟨o₁, o₂, o₃⟩ := h
  let L₁ := P.join C.distinct₁
  let L₂ := P.join C.distinct₂
  let L₃ := P.join C.distinct₃
  let A12 := P.join C.triangleA.1
  let A13 := P.join C.triangleA.2.1
  let A23 := P.join C.triangleA.2.2.1
  let B12 := P.join C.triangleB.1
  let B13 := P.join C.triangleB.2.1
  let B23 := P.join C.triangleB.2.2.1
  let p₃ := C.sideMeet12
  have ⟨a₁L₁, b₁L₁⟩ := join_incidence C.distinct₁
  have ⟨a₂L₂, b₂L₂⟩ := join_incidence C.distinct₂
  have ⟨a₃L₃, b₃L₃⟩ := join_incidence C.distinct₃
  have ⟨a₁A12, a₂A12⟩ := join_incidence C.triangleA.1
  have ⟨a₁A13, a₃A13⟩ := join_incidence C.triangleA.2.1
  have ⟨a₂A23, a₃A23⟩ := join_incidence C.triangleA.2.2.1
  have ⟨b₁B12, b₂B12⟩ := join_incidence C.triangleB.1
  have ⟨b₁B13, b₃B13⟩ := join_incidence C.triangleB.2.1
  have ⟨b₂B23, b₃B23⟩ := join_incidence C.triangleB.2.2.1
  have ⟨p₃A12, p₃B12⟩ := meet_incidence C.sides12_ne
  have ⟨p₂A13, p₂B13⟩ := meet_incidence C.sides13_ne
  have ⟨p₁A23, p₁B23⟩ := meet_incidence C.sides23_ne

  -- The line through B₃ and P₃ avoids O and meets each of the first two rays.
  have p₃_off_L₃ : ¬ P.Incident p₃ L₃ :=
    off_line_of_distinct_intersection (fun e : B12 = L₃ => o_off_B12 (show P.Incident o B12 from e.symm ▸ o₃))
      p₃_ne_a₃ p₃B12 ha₃ a₃L₃
  let M := P.join p₃_ne_b₃.symm
  have ⟨b₃M, p₃M⟩ := join_incidence p₃_ne_b₃.symm
  have M_ne_L₃ : M ≠ L₃ := fun e => p₃_off_L₃ (e ▸ p₃M)
  have o_off_M : ¬ P.Incident o M :=
    off_line_of_distinct_intersection M_ne_L₃.symm o_ne_b₃ o₃ b₃L₃ b₃M
  have M_ne_L₁ : M ≠ L₁ := fun e => o_off_M (e.symm ▸ o₁)
  have M_ne_L₂ : M ≠ L₂ := fun e => o_off_M (e.symm ▸ o₂)
  let q₁ := P.meet M_ne_L₁
  let q₂ := P.meet M_ne_L₂
  have ⟨q₁M, q₁L₁⟩ := meet_incidence M_ne_L₁
  have ⟨q₂M, q₂L₂⟩ := meet_incidence M_ne_L₂
  have q₁_ne_o : q₁ ≠ o := fun e => o_off_M (e ▸ q₁M)
  have q₂_ne_o : q₂ ≠ o := fun e => o_off_M (e ▸ q₂M)

  -- P₃ lies on neither side of B through B₃. Thus M cannot be either of those sides.
  have b₃_off_B12 : ¬ P.Incident C.b₃ B12 :=
    fun hb => C.triangleB.2.2.2 ⟨B12, b₁B12, b₂B12, hb⟩
  have p₃_off_B13 : ¬ P.Incident p₃ B13 :=
    off_line_of_distinct_intersection (fun e : B12 = B13 => b₃_off_B12 (e.symm ▸ b₃B13))
      p₃_ne_b₁ p₃B12 b₁B12 b₁B13
  have p₃_off_B23 : ¬ P.Incident p₃ B23 :=
    off_line_of_distinct_intersection (fun e : B12 = B23 => b₃_off_B12 (e.symm ▸ b₃B23))
      p₃_ne_b₂ p₃B12 b₂B12 b₂B23
  have M_ne_B13 : M ≠ B13 := fun e => p₃_off_B13 (e ▸ p₃M)
  have M_ne_B23 : M ≠ B23 := fun e => p₃_off_B23 (e ▸ p₃M)
  have vertex_off_M {x : P.Point} {l : P.Line} (hl : M ≠ l) (hx : x ≠ C.b₃)
      (hxl : P.Incident x l) (hb : P.Incident C.b₃ l) : ¬ P.Incident x M :=
    off_line_of_distinct_intersection hl.symm hx hxl hb b₃M
  have q₁_ne_a₁ : q₁ ≠ C.a₁ :=
    fun e => vertex_off_M M_ne_B23 a₁_ne_b₃ ha₁ b₃B23 (e ▸ q₁M)
  have q₁_ne_b₁ : q₁ ≠ C.b₁ :=
    fun e => vertex_off_M M_ne_B13 C.triangleB.2.1 b₁B13 b₃B13 (e ▸ q₁M)
  have q₂_ne_a₂ : q₂ ≠ C.a₂ :=
    fun e => vertex_off_M M_ne_B13 a₂_ne_b₃ ha₂ b₃B13 (e ▸ q₂M)
  have q₂_ne_b₂ : q₂ ≠ C.b₂ :=
    fun e => vertex_off_M M_ne_B23 C.triangleB.2.2.1 b₂B23 b₃B23 (e ▸ q₂M)

  have a₃_off_A12 : ¬ P.Incident C.a₃ A12 :=
    fun ha => C.triangleA.2.2.2 ⟨A12, a₁A12, a₂A12, ha⟩
  have a₂_off_B23 : ¬ P.Incident C.a₂ B23 :=
    off_line_of_distinct_intersection (fun e : L₂ = B23 => o_off_B23 (show P.Incident o B23 from e ▸ o₂))
      C.distinct₂ a₂L₂ b₂L₂ b₂B23
  have b₃_off_A12 : ¬ P.Incident C.b₃ A12 := by
    intro hb
    have e : A12 = B23 := lines_eq_of_incident a₁_ne_b₃ a₁A12 hb ha₁ b₃B23
    exact a₂_off_B23 (e ▸ a₂A12)
  have first_on (i : Fin 3) : P.Incident (![o, C.a₃, C.b₃] i) L₃ := by
    fin_cases i
    · exact o₃
    · exact a₃L₃
    · exact b₃L₃
  have first_off (i : Fin 3) : ¬ P.Incident (![o, C.a₃, C.b₃] i) A12 := by
    fin_cases i
    · exact o_off_A12
    · exact a₃_off_A12
    · exact b₃_off_A12
  have first_inj := injective_triple o_ne_a₃ o_ne_b₃ C.distinct₃

  -- The first two applications give the lines B₂Q₁P₂ and B₁Q₂P₁.
  have row₁ : P.toIncidenceStructure.Collinear C.b₂ q₁ C.sideMeet13 := by
    refine pappus_of_collinear hP first_inj
      (injective_triple p₃_ne_a₂ p₃_ne_a₁ C.triangleA.1.symm) first_on ?_ first_off
      ⟨L₂, o₂, a₂L₂, b₂L₂⟩ ⟨B12, ha₃, p₃B12, b₂B12⟩
      ⟨L₁, o₁, a₁L₁, q₁L₁⟩ ⟨M, b₃M, p₃M, q₁M⟩
      ⟨A13, a₃A13, a₁A13, p₂A13⟩ ⟨B13, b₃B13, ha₂, p₂B13⟩
    intro i
    fin_cases i
    · exact p₃A12
    · exact a₂A12
    · exact a₁A12
  have row₂ : P.toIncidenceStructure.Collinear C.b₁ q₂ C.sideMeet23 := by
    refine pappus_of_collinear hP first_inj
      (injective_triple p₃_ne_a₁ p₃_ne_a₂ C.triangleA.1) first_on ?_ first_off
      ⟨L₁, o₁, a₁L₁, b₁L₁⟩ ⟨B12, ha₃, p₃B12, b₁B12⟩
      ⟨L₂, o₂, a₂L₂, q₂L₂⟩ ⟨M, b₃M, p₃M, q₂M⟩
      ⟨A23, a₃A23, a₂A23, p₁A23⟩ ⟨B23, b₃B23, ha₁, p₁B23⟩
    intro i
    fin_cases i
    · exact p₃A12
    · exact a₁A12
    · exact a₂A12
  obtain ⟨l₂, b₂l₂, q₁l₂, p₂l₂⟩ := row₁
  obtain ⟨l₁, b₁l₁, q₂l₁, p₁l₁⟩ := row₂

  -- The final array is supported on the first two rays.
  have final_on₁ (i : Fin 3) : P.Incident (![q₁, C.a₁, C.b₁] i) L₁ := by
    fin_cases i
    · exact q₁L₁
    · exact a₁L₁
    · exact b₁L₁
  have final_on₂ (i : Fin 3) : P.Incident (![C.a₂, q₂, C.b₂] i) L₂ := by
    fin_cases i
    · exact a₂L₂
    · exact q₂L₂
    · exact b₂L₂
  have final_off (i : Fin 3) : ¬ P.Incident (![q₁, C.a₁, C.b₁] i) L₂ := by
    fin_cases i
    · exact off_line_of_distinct_intersection r₁₂ q₁_ne_o q₁L₁ o₁ o₂
    · exact off_line_of_distinct_intersection r₁₂ o_ne_a₁.symm a₁L₁ o₁ o₂
    · exact off_line_of_distinct_intersection r₁₂ o_ne_b₁.symm b₁L₁ o₁ o₂
  exact pappus_of_collinear hP (injective_triple q₁_ne_a₁ q₁_ne_b₁ C.distinct₁)
    (injective_triple q₂_ne_a₂.symm C.distinct₂ q₂_ne_b₂) final_on₁ final_on₂ final_off
    ⟨M, q₁M, q₂M, p₃M⟩ ⟨A12, a₁A12, a₂A12, p₃A12⟩
    ⟨l₂, q₁l₂, b₂l₂, p₂l₂⟩ ⟨B13, b₁B13, ha₂, p₂B13⟩
    ⟨B23, ha₁, b₂B23, p₁B23⟩ ⟨l₁, b₁l₁, q₂l₁, p₁l₁⟩

end JointGeometry.DesarguesConfiguration
