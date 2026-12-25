import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Spread
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SpreadAffine

namespace JointGeometry.GraphSpread

universe u v

variable {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]
variable (M : Set (W →ₗ[K] W))

/-- The vertical direction is none, and a graph line has its slope as direction. -/
def direction : Line K W M → Option M
  | .inl _ => none
  | .inr (m, _) => some m

@[simp] private theorem incident_vertical (p : W × W) (a : W) :
    (incidence K W M).Incident p (.inl a) ↔ p.1 = a := Iff.rfl

@[simp] private theorem incident_graph (p : W × W) (m : M) (b : W) :
    (incidence K W M).Incident p (.inr (m, b)) ↔ p.2 = m.val p.1 + b := Iff.rfl

theorem evaluation_bijective [Finite W] (q : ℕ) (hW : Nat.card W = q)
    (hM : Nat.card M = q) (hDiff : InvertibleDifferences M)
    (x : W) (hx : x ≠ 0) : Function.Bijective (fun m : M => m.val x) := by
  apply (Nat.bijective_iff_injective_and_card _).2
  refine ⟨?_, hM.trans hW.symm⟩
  intro m n h
  by_contra hmn
  apply hx ((hDiff m n hmn).1 ?_)
  simp [LinearMap.sub_apply, h]

theorem unique_line_in_direction (p : W × W) (d : Option M) :
    ∃! l : Line K W M, (incidence K W M).Incident p l ∧ direction M l = d := by
  cases d with
  | none =>
    refine ⟨.inl p.1, ⟨rfl, rfl⟩, ?_⟩
    rintro (a | ⟨m, b⟩) ⟨hp, hd⟩
    · exact congrArg Sum.inl ((incident_vertical M p a).1 hp).symm
    · cases hd
  | some m =>
    refine ⟨.inr (m, p.2 - m.val p.1), ⟨?_, rfl⟩, ?_⟩
    · simp [add_comm (m.val p.1)]
    rintro (a | ⟨n, b⟩) ⟨hp, hd⟩
    · cases hd
    · have hnm : n = m := Option.some.inj hd
      subst n
      have hb : b = p.2 - m.val p.1 :=
        eq_sub_of_add_eq ((add_comm _ _).trans ((incident_graph M p m b).1 hp).symm)
      rw [hb]

private theorem unique_meet_vertical_graph (a : W) (m : M) (b : W) :
    ∃! p : W × W, (incidence K W M).Incident p (.inl a) ∧
      (incidence K W M).Incident p (.inr (m, b)) := by
  refine ⟨(a, m.val a + b), ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change x = a at hx
  subst x
  exact Prod.ext rfl hy

private theorem unique_meet_graph_graph (hDiff : InvertibleDifferences M)
    (m n : M) (hmn : m ≠ n) (b c : W) :
    ∃! p : W × W, (incidence K W M).Incident p (.inr (m, b)) ∧
      (incidence K W M).Incident p (.inr (n, c)) := by
  have hcoord (x : W) : (m.val - n.val) x = c - b ↔
      m.val x + b = n.val x + c := by
    rw [LinearMap.sub_apply, sub_eq_sub_iff_add_eq_add, add_comm c]
  obtain ⟨x, hx⟩ := (hDiff m n hmn).2 (c - b)
  refine ⟨(x, m.val x + b), ⟨rfl, (hcoord x).1 hx⟩, ?_⟩
  rintro ⟨s, t⟩ ⟨hm, hn⟩
  change t = m.val s + b at hm
  change t = n.val s + c at hn
  have hs : s = x := (hDiff m n hmn).1 (((hcoord s).2 (hm.symm.trans hn)).trans hx.symm)
  subst s
  exact Prod.ext rfl hm

theorem unique_meet_of_different_directions (hDiff : InvertibleDifferences M)
    (l l' : Line K W M) (h : direction M l ≠ direction M l') :
    ∃! p : W × W, (incidence K W M).Incident p l ∧ (incidence K W M).Incident p l' := by
  rcases l with a | ⟨m, b⟩ <;> rcases l' with a' | ⟨n, c⟩
  · exact (h rfl).elim
  · exact unique_meet_vertical_graph M a n c
  · simpa only [and_comm] using unique_meet_vertical_graph M a' m b
  · exact unique_meet_graph_graph M hDiff m n (fun e => h (congrArg some e)) b c

theorem parallel_iff_direction (hDiff : InvertibleDifferences M) (l l' : Line K W M) :
    (incidence K W M).Parallel l l' ↔ direction M l = direction M l' := by
  classical
  constructor
  · rintro (rfl | hDisjoint)
    · rfl
    · by_contra h
      obtain ⟨p, hp, _⟩ := unique_meet_of_different_directions M hDiff l l' h
      exact hDisjoint ⟨p, hp⟩
  · intro h
    by_cases he : l = l'
    · exact Or.inl he
    · right
      rintro ⟨p, hp, hp'⟩
      obtain ⟨a, _, ha⟩ := unique_line_in_direction M p (direction M l')
      exact he ((ha l ⟨hp, h⟩).trans (ha l' ⟨hp', rfl⟩).symm)

private theorem unique_join [Finite W] (q : ℕ) (hW : Nat.card W = q)
    (hM : Nat.card M = q) (hDiff : InvertibleDifferences M) :
    (incidence K W M).HasUniqueJoins := by
  classical
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
  by_cases hx : x₁ = x₂
  · subst x₂
    refine ⟨.inl x₁, ⟨rfl, rfl⟩, ?_⟩
    rintro (a | ⟨m, b⟩) ⟨h₁, h₂⟩
    · exact congrArg Sum.inl ((incident_vertical M (x₁, y₁) a).1 h₁).symm
    · exact (hne (Prod.ext rfl (h₁.trans h₂.symm))).elim
  · have hEval := evaluation_bijective M q hW hM hDiff (x₂ - x₁)
      (sub_ne_zero.mpr (Ne.symm hx))
    obtain ⟨m, hm⟩ := hEval.2 (y₂ - y₁)
    change m.val (x₂ - x₁) = y₂ - y₁ at hm
    have hsecond : y₂ = m.val x₂ + (y₁ - m.val x₁) := by
      rw [map_sub, sub_eq_sub_iff_add_eq_add] at hm
      rw [← add_sub_assoc]
      exact eq_sub_of_add_eq hm.symm
    refine ⟨.inr (m, y₁ - m.val x₁), ⟨?_, hsecond⟩, ?_⟩
    · simp [add_comm (m.val x₁)]
    rintro (a | ⟨n, b⟩) ⟨h₁, h₂⟩
    · exact (hx (((incident_vertical M (x₁, y₁) a).1 h₁).trans
        ((incident_vertical M (x₂, y₂) a).1 h₂).symm)).elim
    · change y₁ = n.val x₁ + b at h₁
      change y₂ = n.val x₂ + b at h₂
      have hn : n.val (x₂ - x₁) = y₂ - y₁ := by
        rw [map_sub, h₁, h₂, add_sub_add_right_eq_sub]
      have hnm : n = m := hEval.1 (hn.trans hm.symm)
      subst n
      have hb : b = y₁ - m.val x₁ :=
        eq_sub_of_add_eq ((add_comm _ _).trans h₁.symm)
      rw [hb]

private theorem unique_parallel (hDiff : InvertibleDifferences M) :
    (incidence K W M).HasUniqueParallels := by
  intro l p _
  obtain ⟨a, ha, hUnique⟩ := unique_line_in_direction M p (direction M l)
  refine ⟨a, ⟨ha.1, (parallel_iff_direction M hDiff a l).2 ha.2⟩, ?_⟩
  intro b hb
  exact hUnique b ⟨hb.1, (parallel_iff_direction M hDiff b l).1 hb.2⟩

private theorem exists_triangle [Finite W] (q : ℕ) (hq : 2 ≤ q) (hW : Nat.card W = q) :
    ∃ a b c : (incidence K W M).Point, (incidence K W M).Triangle a b c := by
  let := Fintype.ofFinite W
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 (by
    rw [← Nat.card_eq_fintype_card, hW]
    exact hq)
  obtain ⟨z, hz⟩ := exists_ne (0 : W)
  refine ⟨(0, 0), (0, z), (z, 0), ?_, ?_, ?_, ?_⟩
  · exact fun h => hz (congrArg Prod.snd h).symm
  · exact fun h => hz (congrArg Prod.fst h).symm
  · exact fun h => hz (congrArg Prod.fst h).symm
  · rintro ⟨(a | ⟨m, b⟩), h₁, h₂, h₃⟩
    · exact hz (h₃.trans h₁.symm)
    · exact hz (h₂.trans h₁.symm)

/-- The graph-spread affine plane, with its original points, lines and incidence. -/
def affinePlane [Finite W] (q : ℕ) (hq : 2 ≤ q) (hW : Nat.card W = q)
    (hM : Nat.card M = q) (hDiff : InvertibleDifferences M) : AffinePlane.{v, v} :=
  AffinePlane.ofAxioms (incidence K W M) (unique_join M q hW hM hDiff)
    (unique_parallel M hDiff) (exists_triangle M q hq hW)

theorem isAffine [Finite W] (q : ℕ) (hq : 2 ≤ q) (hW : Nat.card W = q)
    (hM : Nat.card M = q) (hDiff : InvertibleDifferences M) :
    ∃ A : AffinePlane.{v, v}, A.toIncidenceStructure = incidence K W M :=
  ⟨affinePlane M q hq hW hM hDiff, rfl⟩

theorem line_card (q : ℕ) (hW : Nat.card W = q) (l : Line K W M) :
    Nat.card {p // (incidence K W M).Incident p l} = q := by
  rw [← hW]
  apply Nat.card_congr
  rcases l with a | ⟨m, b⟩
  · exact {
      toFun := fun p => p.val.2
      invFun := fun y => ⟨(a, y), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext p.property.symm rfl)
      right_inv := fun _ => rfl }
  · exact {
      toFun := fun p => p.val.1
      invFun := fun x => ⟨(x, m.val x + b), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.property.symm)
      right_inv := fun _ => rfl }

end JointGeometry.GraphSpread
