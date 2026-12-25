import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Incidence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_ProjectiveRichness

namespace JointGeometry.ProjectivePlane

universe u v

variable (P : ProjectivePlane.{u, v})

private theorem join_incidence {a b : P.Point} (hab : a ≠ b) :
    P.Incident a (P.join hab) ∧ P.Incident b (P.join hab) :=
  (P.toIncidenceStructure.join_eq_iff P.unique_join hab _).mp rfl

private theorem meet_incidence {l m : P.Line} (hlm : l ≠ m) :
    P.Incident (P.meet hlm) l ∧ P.Incident (P.meet hlm) m :=
  (P.meet_eq_iff hlm _).mp rfl

private theorem eq_of_two_points {a b : P.Point} (hab : a ≠ b)
    {l m : P.Line} (hl : P.Incident a l ∧ P.Incident b l)
    (hm : P.Incident a m ∧ P.Incident b m) : l = m := by
  have h := P.toIncidenceStructure.join_eq_iff P.unique_join hab
  exact ((h l).mpr hl).trans ((h m).mpr hm).symm

private theorem eq_of_two_lines {l m : P.Line} (hlm : l ≠ m)
    {a b : P.Point} (ha : P.Incident a l ∧ P.Incident a m)
    (hb : P.Incident b l ∧ P.Incident b m) : a = b :=
  ((P.meet_eq_iff hlm a).mpr ha).trans ((P.meet_eq_iff hlm b).mpr hb).symm

theorem exists_line_avoiding_point (p : P.Point) :
    ∃ l : P.Line, ¬ P.Incident p l := by
  obtain ⟨a, b, c, d, ⟨hab, hac, hbc, hn⟩, _⟩ := P.exists_quadrangle
  by_cases hpab : P.Incident p (P.join hab)
  · by_cases hpac : P.Incident p (P.join hac)
    · have hne : P.join hab ≠ P.join hac := by
        intro h
        exact hn ⟨P.join hab, (P.join_incidence hab).1, (P.join_incidence hab).2,
          h.symm ▸ (P.join_incidence hac).2⟩
      have hpa : p = a := P.eq_of_two_lines hne ⟨hpab, hpac⟩
        ⟨(P.join_incidence hab).1, (P.join_incidence hac).1⟩
      refine ⟨P.join hbc, ?_⟩
      intro hpbc
      exact hn ⟨P.join hbc, hpa ▸ hpbc, (P.join_incidence hbc).1,
        (P.join_incidence hbc).2⟩
    · exact ⟨P.join hac, hpac⟩
  · exact ⟨P.join hab, hpab⟩

theorem exists_pencilEquiv (p : P.Point) (l : P.Line) (hp : ¬ P.Incident p l) :
    ∃ e : {m : P.Line // P.Incident p m} ≃ {x : P.Point // P.Incident x l},
      ∀ m, P.Incident (e m).val m.val := by
  have hm (m : {m : P.Line // P.Incident p m}) : m.val ≠ l :=
    fun h => hp (h ▸ m.property)
  have hx (x : {x : P.Point // P.Incident x l}) : p ≠ x.val :=
    fun h => hp (h.symm ▸ x.property)
  let intersect (m : {m : P.Line // P.Incident p m}) :
      {x : P.Point // P.Incident x l} :=
    ⟨P.meet (hm m), (P.meet_incidence (hm m)).2⟩
  let connect (x : {x : P.Point // P.Incident x l}) :
      {m : P.Line // P.Incident p m} :=
    ⟨P.join (hx x), (P.join_incidence (hx x)).1⟩
  have ht (m : {m : P.Line // P.Incident p m}) :
      P.Incident (intersect m).val m.val := (P.meet_incidence (hm m)).1
  refine ⟨⟨intersect, connect, ?_, ?_⟩, ht⟩
  · intro m
    apply Subtype.ext
    exact P.eq_of_two_points (hx (intersect m)) (P.join_incidence (hx (intersect m)))
      ⟨m.property, ht m⟩
  · intro x
    apply Subtype.ext
    exact P.eq_of_two_lines (hm (connect x))
      ⟨ht (connect x), (intersect (connect x)).property⟩
      ⟨(P.join_incidence (hx x)).2, x.property⟩

theorem exists_perspectivity_of_center (l m : P.Line) (p : P.Point)
    (hl : ¬ P.Incident p l) (hm : ¬ P.Incident p m) :
    ∃ e : {x : P.Point // P.Incident x l} ≃ {y : P.Point // P.Incident y m},
      ∀ x, P.Incident (e x).val (P.join (show p ≠ x.val from
        fun h => hl (h.symm ▸ x.property))) := by
  obtain ⟨el, hel⟩ := P.exists_pencilEquiv p l hl
  obtain ⟨em, hem⟩ := P.exists_pencilEquiv p m hm
  refine ⟨el.symm.trans em, ?_⟩
  intro x
  have hx : P.Incident x.val (el.symm x).val := by
    simpa only [el.apply_symm_apply] using hel (el.symm x)
  have he := (P.toIncidenceStructure.join_eq_iff P.unique_join
    (show p ≠ x.val from fun h => hl (h.symm ▸ x.property)) (el.symm x).val).mpr
      ⟨(el.symm x).property, hx⟩
  exact Eq.mp (congrArg (P.Incident (em (el.symm x)).val) he) (hem (el.symm x))

private theorem swap_first {a b c : P.Point} (h : P.toIncidenceStructure.Triangle a b c) :
    P.toIncidenceStructure.Triangle b a c :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun ⟨l, hb, ha, hc⟩ => h.2.2.2 ⟨l, ha, hb, hc⟩⟩

private theorem rotate {a b c : P.Point} (h : P.toIncidenceStructure.Triangle a b c) :
    P.toIncidenceStructure.Triangle c a b :=
  ⟨h.2.1.symm, h.2.2.1.symm, h.1, fun ⟨l, hc, ha, hb⟩ => h.2.2.2 ⟨l, ha, hb, hc⟩⟩

private theorem joins_ne_of_triangle {p a b : P.Point}
    (h : P.toIncidenceStructure.Triangle p a b) : P.join h.1 ≠ P.join h.2.1 := by
  intro he
  exact h.2.2.2 ⟨P.join h.1, (P.join_incidence h.1).1, (P.join_incidence h.1).2,
    he.symm ▸ (P.join_incidence h.2.1).2⟩

/-- Project the three sides through a quadrangle vertex onto the given line. -/
theorem exists_three_points_on_line (l : P.Line) :
    ∃ a b c : P.Point, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      P.Incident a l ∧ P.Incident b l ∧ P.Incident c l := by
  have transfer {p a b c : P.Point} (hp : ¬ P.Incident p l)
      (hab : P.toIncidenceStructure.Triangle p a b)
      (hac : P.toIncidenceStructure.Triangle p a c)
      (hbc : P.toIncidenceStructure.Triangle p b c) :
      ∃ x y z : P.Point, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        P.Incident x l ∧ P.Incident y l ∧ P.Incident z l := by
    obtain ⟨e, _⟩ := P.exists_pencilEquiv p l hp
    let A : {m : P.Line // P.Incident p m} :=
      ⟨P.join hab.1, (P.join_incidence hab.1).1⟩
    let B : {m : P.Line // P.Incident p m} :=
      ⟨P.join hab.2.1, (P.join_incidence hab.2.1).1⟩
    let C : {m : P.Line // P.Incident p m} :=
      ⟨P.join hac.2.1, (P.join_incidence hac.2.1).1⟩
    have distinct {s t : {m : P.Line // P.Incident p m}} (h : s.val ≠ t.val) :
        (e s).val ≠ (e t).val :=
      fun hst => h (congrArg Subtype.val (e.injective (Subtype.ext hst)))
    exact ⟨(e A).val, (e B).val, (e C).val, distinct (P.joins_ne_of_triangle hab),
      distinct (P.joins_ne_of_triangle hac), distinct (P.joins_ne_of_triangle hbc),
      (e A).property, (e B).property, (e C).property⟩
  obtain ⟨a, b, c, d, habc, habd, hacd, hbcd⟩ := P.exists_quadrangle
  by_cases ha : P.Incident a l
  · by_cases hb : P.Incident b l
    · have hc : ¬ P.Incident c l := fun hc => habc.2.2.2 ⟨l, ha, hb, hc⟩
      exact transfer hc (P.rotate habc) (P.swap_first hacd) (P.swap_first hbcd)
    · exact transfer hb (P.swap_first habc) (P.swap_first habd) hbcd
  · exact transfer ha habc habd hacd

theorem exists_three_lines_through_point (p : P.Point) :
    ∃ l m n : P.Line, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧
      P.Incident p l ∧ P.Incident p m ∧ P.Incident p n := by
  obtain ⟨l, hl⟩ := P.exists_line_avoiding_point p
  obtain ⟨e, _⟩ := P.exists_pencilEquiv p l hl
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := P.exists_three_points_on_line l
  let A := e.symm ⟨a, ha⟩
  let B := e.symm ⟨b, hb⟩
  let C := e.symm ⟨c, hc⟩
  have distinct {x y : {x : P.Point // P.Incident x l}} (h : x.val ≠ y.val) :
      (e.symm x).val ≠ (e.symm y).val :=
    fun hxy => h (congrArg Subtype.val (e.symm.injective (Subtype.ext hxy)))
  exact ⟨A.val, B.val, C.val, distinct hab, distinct hac, distinct hbc,
    A.property, B.property, C.property⟩

private theorem exists_two_points_off_line {l m : P.Line} (hlm : l ≠ m) :
    ∃ a b : P.Point, a ≠ b ∧ P.Incident a l ∧ P.Incident b l ∧
      ¬ P.Incident a m ∧ ¬ P.Incident b m := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := P.exists_three_points_on_line l
  by_cases ham : P.Incident a m
  · exact ⟨b, c, hbc, hb, hc,
      fun hbm => hab (P.eq_of_two_lines hlm ⟨ha, ham⟩ ⟨hb, hbm⟩),
      fun hcm => hac (P.eq_of_two_lines hlm ⟨ha, ham⟩ ⟨hc, hcm⟩)⟩
  · by_cases hbm : P.Incident b m
    · exact ⟨a, c, hac, ha, hc, ham,
        fun hcm => hbc (P.eq_of_two_lines hlm ⟨hb, hbm⟩ ⟨hc, hcm⟩)⟩
    · exact ⟨a, b, hab, ha, hb, ham, hbm⟩

theorem exists_point_outside_two_lines (l m : P.Line) :
    ∃ p : P.Point, ¬ P.Incident p l ∧ ¬ P.Incident p m := by
  by_cases hlm : l = m
  · subst m
    obtain ⟨a, b, c, d, habc, _⟩ := P.exists_quadrangle
    by_cases ha : P.Incident a l
    · by_cases hb : P.Incident b l
      · have hc : ¬ P.Incident c l := fun hc => habc.2.2.2 ⟨l, ha, hb, hc⟩
        exact ⟨c, hc, hc⟩
      · exact ⟨b, hb, hb⟩
    · exact ⟨a, ha, ha⟩
  · obtain ⟨a, b, hab, hal, hbl, ham, hbm⟩ := P.exists_two_points_off_line hlm
    obtain ⟨c, d, hcd, hcm, hdm, hcl, hdl⟩ := P.exists_two_points_off_line (fun h => hlm h.symm)
    have hac : a ≠ c := fun h => hcl (h ▸ hal)
    have hbd : b ≠ d := fun h => hdl (h ▸ hbl)
    let j := P.join hac
    let k := P.join hbd
    have hj := P.join_incidence hac
    have hk := P.join_incidence hbd
    have hjl : j ≠ l := fun h => hcl (h ▸ hj.2)
    have hkl : k ≠ l := fun h => hdl (h ▸ hk.2)
    have hjm : j ≠ m := fun h => ham (h ▸ hj.1)
    have hkm : k ≠ m := fun h => hbm (h ▸ hk.1)
    have hjk : j ≠ k := by
      intro h
      exact hab (P.eq_of_two_lines hjl ⟨hj.1, hal⟩ ⟨h.symm ▸ hk.1, hbl⟩)
    have hx := P.meet_incidence hjk
    refine ⟨P.meet hjk, ?_, ?_⟩
    · intro hxl
      exact hab ((P.eq_of_two_lines hjl ⟨hj.1, hal⟩ ⟨hx.1, hxl⟩).trans
        (P.eq_of_two_lines hkl ⟨hx.2, hxl⟩ ⟨hk.1, hbl⟩))
    · intro hxm
      exact hcd ((P.eq_of_two_lines hjm ⟨hj.2, hcm⟩ ⟨hx.1, hxm⟩).trans
        (P.eq_of_two_lines hkm ⟨hx.2, hxm⟩ ⟨hk.2, hdm⟩))

theorem exists_perspectivity (l m : P.Line) :
    ∃ (p : P.Point) (hl : ¬ P.Incident p l), ¬ P.Incident p m ∧
      ∃ e : {x : P.Point // P.Incident x l} ≃ {y : P.Point // P.Incident y m},
        ∀ x, P.Incident (e x).val (P.join (show p ≠ x.val from
          fun h => hl (h.symm ▸ x.property))) := by
  obtain ⟨p, hl, hm⟩ := P.exists_point_outside_two_lines l m
  exact ⟨p, hl, hm, P.exists_perspectivity_of_center l m p hl hm⟩

end JointGeometry.ProjectivePlane
