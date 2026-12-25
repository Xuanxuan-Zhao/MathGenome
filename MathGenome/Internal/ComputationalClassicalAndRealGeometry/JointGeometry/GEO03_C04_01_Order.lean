import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Incidence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_01_Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace JointGeometry.CoordinateOrder

universe u

variable {F : Type u} [Field F]

@[simp] theorem incident_vertical (p : F × F) (c : F) :
    (incidence F).Incident p (.vertical c) ↔ p.1 = c :=
  sub_eq_zero

@[simp] theorem incident_graph (p : F × F) (m c : F) :
    (incidence F).Incident p (.graph m c) ↔ p.2 = m * p.1 + c := by
  change p.2 - m * p.1 - c = 0 ↔ _
  rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm]

private theorem uniqueJoins : (incidence F).HasUniqueJoins := by
  intro a b hab
  change F × F at a b
  by_cases hx : a.1 = b.1
  · have hy : a.2 ≠ b.2 := fun h => hab (Prod.ext hx h)
    refine ⟨.vertical a.1, ⟨by simp, by simpa using hx.symm⟩, ?_⟩
    intro l hl
    change Line F at l
    cases l with
    | vertical d =>
      rw [(incident_vertical _ _).mp hl.1]
    | graph m d =>
      obtain ⟨ha, hb⟩ := hl
      simp only [incident_graph] at ha hb
      exact (hy (ha.trans ((congrArg (fun x => m * x + d) hx).trans hb.symm))).elim
  · let m := (b.2 - a.2) / (b.1 - a.1)
    have hm : m * (b.1 - a.1) = b.2 - a.2 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hx))
    refine ⟨.graph m (a.2 - m * a.1), ⟨?_, ?_⟩, ?_⟩
    · rw [incident_graph]
      ring
    · rw [incident_graph]
      linear_combination -hm
    · intro l hl
      change Line F at l
      obtain ⟨ha, hb⟩ := hl
      cases l with
      | vertical d =>
        exact (hx ((incident_vertical _ _).mp ha |>.trans
          ((incident_vertical _ _).mp hb).symm)).elim
      | graph n d =>
        simp only [incident_graph] at ha hb
        have hs : n * (b.1 - a.1) = b.2 - a.2 := by
          linear_combination ha - hb
        have hn : n = m := mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hx)) (hs.trans hm.symm)
        subst n
        have hd : d = a.2 - m * a.1 := by linear_combination -ha
        rw [hd]

private theorem vertical_not_parallel_graph (x m c : F) :
    ¬ (incidence F).Parallel (.vertical x) (.graph m c) := by
  rintro (h | h)
  · cases h
  · exact h ⟨(x, m * x + c), by simp, by simp⟩

private theorem graph_not_parallel_vertical (m c x : F) :
    ¬ (incidence F).Parallel (.graph m c) (.vertical x) := by
  rintro (h | h)
  · cases h
  · exact h ⟨(x, m * x + c), by simp, by simp⟩

private theorem graph_parallel_iff (m c n d : F) :
    (incidence F).Parallel (.graph m c) (.graph n d) ↔ m = n := by
  constructor
  · rintro (h | h)
    · cases h
      rfl
    · by_contra hmn
      let x := (d - c) / (m - n)
      have hx : x * (m - n) = d - c :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hmn)
      refine h ⟨(x, m * x + c), by simp, ?_⟩
      rw [incident_graph]
      change m * x + c = n * x + d
      linear_combination hx
  · rintro rfl
    by_cases hcd : c = d
    · left
      rw [hcd]
    · right
      rintro ⟨p, hp, hq⟩
      change F × F at p
      simp only [incident_graph] at hp hq
      apply hcd
      linear_combination hq - hp

private theorem uniqueParallels : (incidence F).HasUniqueParallels := by
  intro l p hp
  change F × F at p
  change Line F at l
  cases l with
  | vertical c =>
    refine ⟨.vertical p.1, ⟨by simp, Or.inr ?_⟩, ?_⟩
    · rintro ⟨q, hq, hqc⟩
      apply hp
      apply (incident_vertical _ _).mpr
      exact
        ((incident_vertical _ _).mp hq).symm.trans ((incident_vertical _ _).mp hqc)
    · rintro l ⟨hl, hpar⟩
      change Line F at l
      cases l with
      | vertical d => rw [(incident_vertical _ _).mp hl]
      | graph m d => exact (graph_not_parallel_vertical m d c hpar).elim
  | graph m c =>
    refine ⟨.graph m (p.2 - m * p.1), ⟨?_, (graph_parallel_iff ..).mpr rfl⟩, ?_⟩
    · rw [incident_graph]
      ring
    · rintro l ⟨hl, hpar⟩
      change Line F at l
      cases l with
      | vertical d => exact (vertical_not_parallel_graph d m c hpar).elim
      | graph n d =>
        have hn := (graph_parallel_iff n d m c).mp hpar
        subst n
        have hd := (incident_graph _ _ _).mp hl
        suffices d = p.2 - m * p.1 by rw [this]
        linear_combination -hd

private theorem existsTriangle : ∃ a b c : F × F, (incidence F).Triangle a b c := by
  refine ⟨(0, 0), (1, 0), (0, 1), ?_, ?_, ?_, ?_⟩
  · intro h
    exact zero_ne_one (congrArg Prod.fst h)
  · intro h
    exact zero_ne_one (congrArg Prod.snd h)
  · intro h
    exact one_ne_zero (congrArg Prod.fst h)
  · rintro ⟨l, ha, hb, hc⟩
    cases l with
    | vertical d =>
      simp only [incident_vertical] at ha hb
      exact zero_ne_one (ha.trans hb.symm)
    | graph m d =>
      simp only [incident_graph, mul_zero, zero_add] at ha hc
      exact zero_ne_one (ha.trans hc.symm)

theorem affineAxioms (F : Type u) [Field F] :
    (incidence F).HasUniqueJoins ∧ (incidence F).HasUniqueParallels ∧
      ∃ a b c : F × F, (incidence F).Triangle a b c :=
  ⟨uniqueJoins, uniqueParallels, existsTriangle⟩

/-- The affine plane on pairs of field elements with ordinary lines. -/
def plane (F : Type u) [Field F] : AffinePlane :=
  AffinePlane.ofAxioms (incidence F) (affineAxioms F).1 (affineAxioms F).2.1
    (affineAxioms F).2.2

theorem lineHasParametrization (F : Type u) [Field F] (l : Line F) :
    ∃ a v : F × F, v ≠ (0, 0) ∧
      ∀ p : F × F, (incidence F).Incident p l ↔ ∃ t : F, p = linePoint a v t := by
  cases l with
  | vertical c =>
    refine ⟨(c, 0), (0, 1), fun h => one_ne_zero (congrArg Prod.snd h), ?_⟩
    intro p
    simp only [incident_vertical, linePoint, mul_zero, add_zero, mul_one, zero_add]
    exact ⟨fun hp => ⟨p.2, Prod.ext hp rfl⟩, by rintro ⟨t, rfl⟩; rfl⟩
  | graph m c =>
    refine ⟨(0, c), (1, m), fun h => one_ne_zero (congrArg Prod.fst h), ?_⟩
    intro p
    simp only [incident_graph, linePoint, mul_one, zero_add]
    constructor
    · intro hp
      exact ⟨p.1, Prod.ext rfl (by rw [hp]; ring)⟩
    · rintro ⟨t, rfl⟩
      dsimp
      ring

private theorem linePoint_injective (a v : F × F) (hv : v ≠ (0, 0)) :
    Function.Injective (linePoint a v) := by
  intro s t h
  by_cases h₁ : v.1 = 0
  · have h₂ : v.2 ≠ 0 := fun h₂ => hv (Prod.ext h₁ h₂)
    exact mul_right_cancel₀ h₂ (add_left_cancel (congrArg Prod.snd h))
  · exact mul_right_cancel₀ h₁ (add_left_cancel (congrArg Prod.fst h))

private theorem linePoint_on_line (l : Line F) (a v : F × F)
    (h0 : (incidence F).Incident (linePoint a v 0) l)
    (h1 : (incidence F).Incident (linePoint a v 1) l) (t : F) :
    (incidence F).Incident (linePoint a v t) l := by
  cases l with
  | vertical c =>
    simp only [incident_vertical, linePoint, zero_mul, one_mul, add_zero] at *
    linear_combination (1 - t) * h0 + t * h1
  | graph m c =>
    simp only [incident_graph, linePoint, zero_mul, one_mul, add_zero] at *
    linear_combination (1 - t) * h0 + t * h1

theorem parametrizationIsLine (F : Type u) [Field F] (a v : F × F) (hv : v ≠ (0, 0)) :
    ∃! l : Line F,
      ∀ p : F × F, (incidence F).Incident p l ↔ ∃ t : F, p = linePoint a v t := by
  have h01 : linePoint a v 0 ≠ linePoint a v 1 :=
    fun h => zero_ne_one (linePoint_injective a v hv h)
  obtain ⟨l, ⟨h0, h1⟩, hl⟩ := uniqueJoins h01
  change Line F at l
  have onLine := linePoint_on_line l a v h0 h1
  refine ⟨l, ?_, ?_⟩
  · intro p
    refine ⟨?_, by rintro ⟨t, rfl⟩; exact onLine t⟩
    intro hp
    cases l with
    | vertical c =>
      have hx : v.1 = 0 := by
        simp only [incident_vertical, linePoint, zero_mul, one_mul, add_zero] at h0 h1
        linear_combination h1 - h0
      have hy : v.2 ≠ 0 := fun h => hv (Prod.ext hx h)
      refine ⟨(p.2 - a.2) / v.2, Prod.ext ?_ ?_⟩
      · have ha : a.1 = c := by simpa [linePoint] using h0
        simpa [linePoint, hx] using ((incident_vertical _ _).mp hp).trans ha.symm
      · dsimp [linePoint]
        rw [div_mul_cancel₀ _ hy]
        ring
    | graph m c =>
      have hx : v.1 ≠ 0 := by
        intro hx
        have hy : v.2 = 0 := by
          simp only [incident_graph, linePoint, zero_mul, one_mul, add_zero, hx] at h0 h1
          linear_combination h1 - h0
        exact hv (Prod.ext hx hy)
      let t := (p.1 - a.1) / v.1
      have heq : p.1 = (linePoint a v t).1 := by
        dsimp [linePoint, t]
        rw [div_mul_cancel₀ _ hx]
        ring
      refine ⟨t, Prod.ext heq ?_⟩
      rw [(incident_graph _ _ _).mp hp, (incident_graph _ _ _).mp (onLine t), heq]
  · intro k hk
    exact hl k ⟨(hk _).mpr ⟨0, rfl⟩, (hk _).mpr ⟨1, rfl⟩⟩


private theorem eval_interpolate (l : Line F) (a c : F × F) (t : F) :
    l.eval (interpolate a c t) = (1 - t) * l.eval a + t * l.eval c := by
  cases l <;> simp only [Line.eval, interpolate] <;> ring

private theorem interpolate_injective (a c : F × F) (hac : a ≠ c) :
    Function.Injective (interpolate a c) := by
  let v : F × F := (c.1 - a.1, c.2 - a.2)
  have hv : v ≠ (0, 0) := by
    intro h
    apply hac
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h)).symm
      (sub_eq_zero.mp (congrArg Prod.snd h)).symm
  have hfun : interpolate a c = linePoint a v := by
    funext t
    apply Prod.ext <;> simp only [interpolate, linePoint, v] <;> ring
  rw [hfun]
  exact linePoint_injective a v hv

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem strictParameterTest (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a b c : F × F) (hac : a ≠ c) :
    StrictBetween a b c ↔ ∃! t : F, 0 < t ∧ t < 1 ∧ b = interpolate a c t := by
  constructor
  · rintro ⟨_, t, ht₀, ht₁, hbt⟩
    exact ⟨t, ⟨ht₀, ht₁, hbt⟩, fun s hs =>
      interpolate_injective a c hac (hs.2.2.symm.trans hbt)⟩
  · rintro ⟨t, ht, _⟩
    exact ⟨hac, t, ht⟩

theorem betweennessOnLine (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a b c : F × F) (l : Line F) (h : StrictBetween a b c)
    (ha : (incidence F).Incident a l) (hc : (incidence F).Incident c l) :
    (incidence F).Incident b l := by
  obtain ⟨_, t, _, _, rfl⟩ := h
  change l.eval a = 0 at ha
  change l.eval c = 0 at hc
  change l.eval (interpolate a c t) = 0
  simp [eval_interpolate, ha, hc]

theorem betweennessReversal (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a b c : F × F) : StrictBetween a b c ↔ StrictBetween c b a := by
  have reverse (x y : F × F) (h : StrictBetween x b y) : StrictBetween y b x := by
    obtain ⟨hxy, t, ht₀, ht₁, rfl⟩ := h
    refine ⟨hxy.symm, 1 - t, sub_pos.mpr ht₁, sub_lt_self _ ht₀, ?_⟩
    apply Prod.ext <;> simp only [interpolate] <;> ring
  exact ⟨reverse a c, reverse c a⟩

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem interpolate_linePoint (a v : F × F) (s r w : F) :
    interpolate (linePoint a v s) (linePoint a v r) w =
      linePoint a v (s + w * (r - s)) := by
  apply Prod.ext <;> simp only [interpolate, linePoint] <;> ring

private theorem betweenness_increasing (a v : F × F) (hv : v ≠ (0, 0))
    (s t r : F) (hsr : s < r) :
    StrictBetween (linePoint a v s) (linePoint a v t) (linePoint a v r) ↔
      s < t ∧ t < r := by
  have hd : 0 < r - s := sub_pos.mpr hsr
  constructor
  · rintro ⟨_, w, hw₀, hw₁, ht⟩
    rw [interpolate_linePoint] at ht
    have he := linePoint_injective a v hv ht
    have hp := mul_pos hw₀ hd
    have hq := mul_pos (sub_pos.mpr hw₁) hd
    constructor <;> linarith [show (1 - w) * (r - s) = r - s - w * (r - s) by ring]
  · rintro ⟨hst, htr⟩
    have hnum : t - s < r - s := sub_lt_sub_right htr _
    refine ⟨fun he => hsr.ne (linePoint_injective a v hv he), (t - s) / (r - s),
      div_pos (sub_pos.mpr hst) hd, (div_lt_one hd).mpr hnum, ?_⟩
    rw [interpolate_linePoint, div_mul_cancel₀ _ hd.ne', add_sub_cancel]

theorem betweennessInLineCoordinates
    (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a v : F × F) (hv : v ≠ (0, 0)) (s t r : F) :
    StrictBetween (linePoint a v s) (linePoint a v t) (linePoint a v r) ↔
      (s < t ∧ t < r) ∨ (r < t ∧ t < s) := by
  rcases lt_trichotomy s r with h | rfl | h
  · rw [betweenness_increasing a v hv s t r h]
    exact ⟨Or.inl, fun hh => hh.elim id (fun h' => (h.not_gt (h'.1.trans h'.2)).elim)⟩
  · constructor
    · rintro ⟨h, _⟩
      exact (h rfl).elim
    · rintro (⟨h, k⟩ | ⟨h, k⟩) <;> exact (h.not_gt k).elim
  · rw [betweennessReversal F, betweenness_increasing a v hv r t s h]
    exact ⟨Or.inr, fun hh => hh.elim (fun h' => (h.not_gt (h'.1.trans h'.2)).elim) id⟩

private theorem zero_between_values {x y : F} (hx : x < 0) (hy : 0 < y) :
    ∃ t : F, 0 < t ∧ t < 1 ∧ (1 - t) * x + t * y = 0 := by
  have hd : 0 < y - x := sub_pos.mpr (hx.trans hy)
  have hn : -x < y - x := by linarith
  refine ⟨-x / (y - x), div_pos (neg_pos.mpr hx) hd, (div_lt_one hd).mpr hn, ?_⟩
  have he : -x / (y - x) * (y - x) = -x := div_mul_cancel₀ _ hd.ne'
  linear_combination he

theorem openSideSignTest (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (l : Line F) (a b : F × F) (hab : a ≠ b)
    (ha : ¬ (incidence F).Incident a l) (hb : ¬ (incidence F).Incident b l) :
    MeetsOpenSide l a b ↔
      (l.eval a < 0 ∧ 0 < l.eval b) ∨ (l.eval b < 0 ∧ 0 < l.eval a) := by
  change l.eval a ≠ 0 at ha
  change l.eval b ≠ 0 at hb
  constructor
  · rintro ⟨p, ⟨_, t, ht₀, ht₁, rfl⟩, hp⟩
    change l.eval (interpolate a b t) = 0 at hp
    rw [eval_interpolate] at hp
    have hwt := sub_pos.mpr ht₁
    rcases lt_or_gt_of_ne ha with hx | hx <;> rcases lt_or_gt_of_ne hb with hy | hy
    · exact ((add_neg (mul_neg_of_pos_of_neg hwt hx) (mul_neg_of_pos_of_neg ht₀ hy)).ne hp).elim
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
    · exact ((add_pos (mul_pos hwt hx) (mul_pos ht₀ hy)).ne' hp).elim
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · obtain ⟨t, ht₀, ht₁, hz⟩ := zero_between_values hx hy
      refine ⟨interpolate a b t, ⟨hab, t, ht₀, ht₁, rfl⟩, ?_⟩
      change l.eval (interpolate a b t) = 0
      rwa [eval_interpolate]
    · obtain ⟨t, ht₀, ht₁, hz⟩ := zero_between_values hy hx
      refine ⟨interpolate b a t, (betweennessReversal F b _ a).mp
        ⟨hab.symm, t, ht₀, ht₁, rfl⟩, ?_⟩
      change l.eval (interpolate b a t) = 0
      rwa [eval_interpolate]

theorem pasch (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (l : Line F) (a b c : F × F) (htri : (incidence F).Triangle a b c)
    (ha : ¬ (incidence F).Incident a l) (hb : ¬ (incidence F).Incident b l)
    (hc : ¬ (incidence F).Incident c l) (hab : MeetsOpenSide l a b) :
    (MeetsOpenSide l a c ∧ ¬ MeetsOpenSide l b c) ∨
      (MeetsOpenSide l b c ∧ ¬ MeetsOpenSide l a c) := by
  obtain ⟨hab', hac', hbc', _⟩ := htri
  rw [openSideSignTest F l a b hab' ha hb] at hab
  rw [openSideSignTest F l a c hac' ha hc, openSideSignTest F l b c hbc' hb hc]
  change l.eval c ≠ 0 at hc
  rcases hab with ⟨hA, hB⟩ | ⟨hB, hA⟩ <;>
    rcases lt_or_gt_of_ne hc with hC | hC
  · exact Or.inr ⟨Or.inr ⟨hC, hB⟩, fun h => h.elim
      (fun h => hC.not_gt h.2) (fun h => hA.not_gt h.2)⟩
  · exact Or.inl ⟨Or.inl ⟨hA, hC⟩, fun h => h.elim
      (fun h => hB.not_gt h.1) (fun h => hC.not_gt h.1)⟩
  · exact Or.inl ⟨Or.inr ⟨hC, hA⟩, fun h => h.elim
      (fun h => hC.not_gt h.2) (fun h => hB.not_gt h.2)⟩
  · exact Or.inr ⟨Or.inl ⟨hB, hC⟩, fun h => h.elim
      (fun h => hA.not_gt h.1) (fun h => hC.not_gt h.1)⟩

end JointGeometry.CoordinateOrder
