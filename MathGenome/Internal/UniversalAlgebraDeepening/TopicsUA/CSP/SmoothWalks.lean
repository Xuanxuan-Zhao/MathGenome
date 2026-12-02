import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SmoothWalks
import Mathlib.Data.Set.Finite.Basic

namespace TopicsUA.CSP.SmoothWalks

universe u

abbrev Word := Spec.Word
abbrev algebraicLength := Spec.algebraicLength
abbrev wordWalk {α : Type u} := @Spec.wordWalk α
abbrev smooth {α : Type u} := @Spec.smooth α
abbrev weakComponent {α : Type u} := @Spec.weakComponent α
abbrev fence := Spec.fence

variable {α : Type u} {E : α → α → Prop} {a b c : α}

theorem algebraicLength_append (v w : Word) :
    algebraicLength (v ++ w) = algebraicLength v + algebraicLength w := by
  induction v with
  | nil => simp [Spec.algebraicLength]
  | cons s v ih =>
    cases s <;> simp only [List.cons_append, Spec.algebraicLength, ih, Int.add_assoc]

theorem wordWalk_append (v w : Word) :
    wordWalk E (v ++ w) a b ↔ ∃ c, wordWalk E v a c ∧ wordWalk E w c b := by
  induction v generalizing a with
  | nil => simp [Spec.wordWalk]
  | cons s v ih =>
    cases s <;> simp only [List.cons_append, Spec.wordWalk, ih] <;>
      exact ⟨fun ⟨x, hax, y, hxy, hyb⟩ => ⟨y, ⟨x, hax, hxy⟩, hyb⟩,
        fun ⟨y, ⟨x, hax, hxy⟩, hyb⟩ => ⟨x, hax, y, hxy, hyb⟩⟩

theorem wordWalk_append_of {v w : Word}
    (hv : wordWalk E v a b) (hw : wordWalk E w b c) : wordWalk E (v ++ w) a c :=
  (wordWalk_append v w).2 ⟨b, hv, hw⟩

theorem weakComponent_iff_wordWalk :
    b ∈ weakComponent E a ↔ ∃ w : Word, wordWalk E w a b := by
  change Relation.ReflTransGen (fun x y => E x y ∨ E y x) a b ↔ _
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨w, hw⟩ := ih
      rcases hxy with hxy | hyx
      · exact ⟨w ++ [.forward], wordWalk_append_of (w := [.forward]) hw ⟨y, hxy, rfl⟩⟩
      · exact ⟨w ++ [.backward], wordWalk_append_of (w := [.backward]) hw ⟨y, hyx, rfl⟩⟩
  · rintro ⟨w, hw⟩
    induction w generalizing a with
    | nil =>
      change a = b at hw
      subst b
      exact .refl
    | cons s w ih =>
      cases s
      · obtain ⟨x, hax, hxb⟩ := hw
        exact (ih hxb).head (Or.inl hax)
      · obtain ⟨x, hxa, hxb⟩ := hw
        exact (ih hxb).head (Or.inr hxa)

/-- Follow a first edge of the given walk when its orientation agrees with the word.
When there is no matching first edge, insert a detour at the start. -/
private theorem expandBoth (hE : smooth E) (w : Word) :
    (∀ {n : ℕ} {a b : α}, algebraicLength w = (n : ℤ) →
      wordWalk E (List.replicate n .forward) a b → wordWalk E w a b) ∧
    (∀ {n : ℕ} {a b : α}, algebraicLength w = -(n : ℤ) →
      wordWalk E (List.replicate n .backward) a b → wordWalk E w a b) := by
  induction w with
  | nil =>
    constructor
    · intro n a b hl hw
      change (0 : ℤ) = (n : ℤ) at hl
      have hn : n = 0 := by omega
      subst n
      exact hw
    · intro n a b hl hw
      change (0 : ℤ) = -(n : ℤ) at hl
      have hn : n = 0 := by omega
      subst n
      exact hw
  | cons s w ih =>
    cases s with
    | forward =>
      constructor
      · intro n a b hl hw
        change 1 + algebraicLength w = (n : ℤ) at hl
        cases n with
        | zero =>
          obtain ⟨x, hax⟩ := (hE a).2
          exact ⟨x, hax, ih.2 (n := 1) (by omega) ⟨a, hax, hw⟩⟩
        | succ n =>
          obtain ⟨x, hax, hxb⟩ := hw
          exact ⟨x, hax, ih.1 (by omega) hxb⟩
      · intro n a b hl hw
        change 1 + algebraicLength w = -(n : ℤ) at hl
        obtain ⟨x, hax⟩ := (hE a).2
        exact ⟨x, hax, ih.2 (n := n + 1) (by omega) ⟨a, hax, hw⟩⟩
    | backward =>
      constructor
      · intro n a b hl hw
        change -1 + algebraicLength w = (n : ℤ) at hl
        obtain ⟨x, hxa⟩ := (hE a).1
        exact ⟨x, hxa, ih.1 (n := n + 1) (by omega) ⟨a, hxa, hw⟩⟩
      · intro n a b hl hw
        change -1 + algebraicLength w = -(n : ℤ) at hl
        cases n with
        | zero =>
          obtain ⟨x, hxa⟩ := (hE a).1
          exact ⟨x, hxa, ih.1 (n := 1) (by omega) ⟨a, hxa, hw⟩⟩
        | succ n =>
          obtain ⟨x, hxa, hxb⟩ := hw
          exact ⟨x, hxa, ih.2 (by omega) hxb⟩

theorem expandForward (hE : smooth E) {w : Word} {n : ℕ} {a b : α}
    (hl : algebraicLength w = (n : ℤ)) (hw : wordWalk E (List.replicate n .forward) a b) :
    wordWalk E w a b :=
  (expandBoth hE w).1 hl hw

theorem expandBackward (hE : smooth E) {w : Word} {n : ℕ} {a b : α}
    (hl : algebraicLength w = -(n : ℤ)) (hw : wordWalk E (List.replicate n .backward) a b) :
    wordWalk E w a b :=
  (expandBoth hE w).2 hl hw

/-- Every word of length zero admits a walk returning to any chosen vertex. -/
theorem wordWalk_self_of_algebraicLength_zero (hE : smooth E) {w : Word}
    (hl : algebraicLength w = 0) (a : α) : wordWalk E w a a :=
  expandForward hE (n := 0) hl rfl

def Orientation.flip : Orientation → Orientation
  | .forward => .backward
  | .backward => .forward

/-- The orientation word of a walk read from its end back to its start. -/
def reverseWord (w : Word) : Word := w.reverse.map Orientation.flip

theorem algebraicLength_reverseWord (w : Word) :
    algebraicLength (reverseWord w) = -algebraicLength w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [reverseWord, List.reverse_cons, List.map_append, algebraicLength_append]
    change algebraicLength (reverseWord w) + algebraicLength [s.flip] = _
    rw [ih]
    cases s <;> simp only [algebraicLength, Spec.algebraicLength, Orientation.flip] <;> omega

theorem wordWalk_reverse {w : Word} (hw : wordWalk E w a b) :
    wordWalk E (reverseWord w) b a := by
  induction w generalizing a b with
  | nil => exact hw.symm
  | cons s w ih =>
    rw [reverseWord, List.reverse_cons, List.map_append]
    cases s
    · obtain ⟨x, hax, hxb⟩ := hw
      exact wordWalk_append_of (ih hxb) (show wordWalk E [.backward] x a from ⟨a, hax, rfl⟩)
    · obtain ⟨x, hxa, hxb⟩ := hw
      exact wordWalk_append_of (ih hxb) (show wordWalk E [.forward] x a from ⟨a, hxa, rfl⟩)

private theorem closedWordMultiple {q : Word} (hq : wordWalk E q a a) (n : ℕ) :
    ∃ w : Word, algebraicLength w = (n : ℤ) * algebraicLength q ∧ wordWalk E w a a := by
  induction n with
  | zero => exact ⟨[], by simp [Spec.algebraicLength], rfl⟩
  | succ n ih =>
    obtain ⟨w, hl, hw⟩ := ih
    refine ⟨w ++ q, ?_, wordWalk_append_of hw hq⟩
    rw [algebraicLength_append, hl, Int.natCast_succ, Int.add_mul, Int.one_mul]

private theorem closedWordOfLength {q : Word} (hl : algebraicLength q = 1)
    (hq : wordWalk E q a a) (d : ℤ) :
    ∃ w : Word, algebraicLength w = d ∧ wordWalk E w a a := by
  cases d with
  | ofNat n => simpa [hl] using closedWordMultiple hq n
  | negSucc n =>
    obtain ⟨w, hw, hwa⟩ := closedWordMultiple hq (n + 1)
    refine ⟨reverseWord w, ?_, wordWalk_reverse hwa⟩
    rw [algebraicLength_reverseWord, hw, hl, Int.mul_one]
    rfl

/-- One balanced word reaches every vertex of the weak component of the given basepoint. -/
theorem uniformBalancedReach [Finite α] (hE : smooth E) {q : Word}
    (hl : algebraicLength q = 1) (hq : wordWalk E q a a) :
    ∃ w : Word, algebraicLength w = 0 ∧ ∀ b ∈ weakComponent E a, wordWalk E w a b := by
  have toVertex (b : α) (hb : b ∈ weakComponent E a) :
      ∃ w : Word, algebraicLength w = 0 ∧ wordWalk E w a b := by
    obtain ⟨v, hv⟩ := weakComponent_iff_wordWalk.mp hb
    obtain ⟨p, hp, hpa⟩ := closedWordOfLength hl hq (-algebraicLength v)
    refine ⟨p ++ v, ?_, wordWalk_append_of hpa hv⟩
    rw [algebraicLength_append, hp]
    omega
  have toFiniteSet (s : Set α) (hs : s.Finite) :
      s ⊆ weakComponent E a →
        ∃ w : Word, algebraicLength w = 0 ∧ ∀ b ∈ s, wordWalk E w a b := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨[], rfl, by simp⟩
    | @insert b s _ _ ih =>
      intro hs
      obtain ⟨v, hvl, hv⟩ := ih (fun _ hx => hs (Set.mem_insert_of_mem b hx))
      obtain ⟨w, hwl, hw⟩ := toVertex b (hs (Set.mem_insert b s))
      refine ⟨v ++ w, by rw [algebraicLength_append, hvl, hwl]; rfl, ?_⟩
      -- A walk can use either block to reach its target and return to itself in the other.
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact wordWalk_append_of (wordWalk_self_of_algebraicLength_zero hE hvl a) hw
      · exact wordWalk_append_of (hv x hx) (wordWalk_self_of_algebraicLength_zero hE hwl x)
  exact toFiniteSet _ (Set.toFinite _) (fun _ hx => hx)

theorem uniformReach {α : Type u} [Finite α] {E : α → α → Prop}
    (hE : smooth E) {a : α} {q : Word}
    (hl : algebraicLength q = 1) (hq : wordWalk E q a a) :
    ∃ w : Word, ∀ b ∈ weakComponent E a, wordWalk E w a b := by
  obtain ⟨w, _, hw⟩ := uniformBalancedReach hE hl hq
  exact ⟨w, hw⟩

end TopicsUA.CSP.SmoothWalks
