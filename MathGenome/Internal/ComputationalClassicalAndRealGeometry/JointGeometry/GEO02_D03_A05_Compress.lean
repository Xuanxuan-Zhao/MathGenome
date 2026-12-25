import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Levels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A05_Compress

namespace JointGeometry.Amplifier

open Specs.JointGeometry.Amplifier
open Relation (ReflTransGen)

noncomputable section
variable {α β : Type*} {r : ℕ}

private theorem step_mono {R T : List (Word α × Word α)}
    (h : ∀ p ∈ R, p ∈ T) {x y} (s : Word.Step R x y) : Word.Step T x y := by
  obtain ⟨p, hp, a, ha⟩ := s
  exact ⟨p, h p hp, a, ha⟩

private theorem step_append {R T : List (Word α × Word α)} {x y} :
    Word.Step (R ++ T) x y ↔ Word.Step R x y ∨ Word.Step T x y := by
  constructor
  · rintro ⟨p, hp, a, ha⟩
    rcases List.mem_append.mp hp with h | h
    · exact Or.inl ⟨p, h, a, ha⟩
    · exact Or.inr ⟨p, h, a, ha⟩
  · rintro (h | h)
    · exact step_mono (fun _ hp => List.mem_append_left _ hp) h
    · exact step_mono (fun _ hp => List.mem_append_right _ hp) h

private theorem step_symm {R : List (Word α × Word α)} {x y}
    (h : Word.Step R x y) : Word.Step R y x := by
  obtain ⟨p, hp, a, ha | ha⟩ := h
  · exact ⟨p, hp, a, Or.inr ⟨ha.2, ha.1⟩⟩
  · exact ⟨p, hp, a, Or.inl ⟨ha.2, ha.1⟩⟩

private theorem rtc_of_chain {R : α → α → Prop} {x z : α} {xs : List α}
    (hc : (x :: xs).IsChain R) (hz : (x :: xs).getLast? = some z) :
    ReflTransGen R x z := by
  induction xs generalizing x with
  | nil =>
    have e : x = z := by simpa using hz
    subst z
    exact .refl
  | cons y ys ih => exact (ih hc.tail (by simpa using hz)).head hc.rel

private theorem joined_iff_rtc {R : List (Word α × Word α)} {x y} :
    Word.Joined R x y ↔ ReflTransGen (Word.Step R) x y := by
  constructor
  · rintro ⟨xs, hx, hy, hc⟩
    cases xs with
    | nil => simp at hx
    | cons z zs =>
      have e : z = x := by simpa using hx
      subst z
      exact rtc_of_chain hc hy
  · intro h
    obtain ⟨xs, hc, hy⟩ := List.exists_isChain_cons_of_relationReflTransGen h
    exact ⟨x :: xs, rfl, by simpa [List.getLast?_eq_getLast_of_ne_nil] using congrArg some hy, hc⟩

private abbrev inside (e : α ↪ β) (w : Word β) : Word α :=
  w.comapDomain e e.injective.injOn

private def outside (e : α ↪ β) (w : Word β) : Word β := by
  classical
  exact w.filter (· ∉ Set.range e)

private theorem split_word (e : α ↪ β) (w : Word β) :
    (inside e w).embDomain e + outside e w = w := by
  classical
  ext x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hx
    simp [outside]
  · rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hx, zero_add]
    simp only [outside, Finsupp.filter_apply, ite_eq_left hx]

private theorem lift_step (e : α ↪ β) {R : List (Word α × Word α)} {x y}
    (a : Word β) (h : Word.Step R x y) :
    Word.Step (liftRules e R) (x.embDomain e + a) (y.embDomain e + a) := by
  obtain ⟨p, hp, d, hh | hh⟩ := h
  all_goals
    refine ⟨(p.1.embDomain e, p.2.embDomain e), List.mem_map_of_mem hp, d.embDomain e + a, ?_⟩
  · left
    rw [hh.1, hh.2]
    simp [Finsupp.embDomain_add, add_assoc]
  · right
    rw [hh.1, hh.2]
    simp [Finsupp.embDomain_add, add_assoc]

private theorem lower_step (e : α ↪ β) {R : List (Word α × Word α)} {x y}
    (h : Word.Step (liftRules e R) x y) :
    Word.Step R (inside e x) (inside e y) ∧ outside e x = outside e y := by
  classical
  obtain ⟨p, hp, a, hh⟩ := h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  refine ⟨⟨q, hq, inside e a, ?_⟩, ?_⟩
  · rcases hh with hh | hh
    · left
      rw [hh.1, hh.2]
      simp [Finsupp.comapDomain_add_of_injective e.injective]
    · right
      rw [hh.1, hh.2]
      simp [Finsupp.comapDomain_add_of_injective e.injective]
  · ext z
    by_cases hz : z ∈ Set.range e
    · simp only [outside, Finsupp.filter_apply, ite_eq_right (not_not_intro hz)]
    · rcases hh with hh | hh <;> rw [hh.1, hh.2] <;>
        simp only [outside, Finsupp.filter_apply, ite_eq_left hz, Finsupp.add_apply,
          Finsupp.embDomain_of_notMem_range _ _ _ hz, zero_add]

private theorem lower_walk (e : α ↪ β) {R : List (Word α × Word α)} {x y}
    (h : ReflTransGen (Word.Step (liftRules e R)) x y) :
    ReflTransGen (Word.Step R) (inside e x) (inside e y) ∧ outside e x = outside e y := by
  induction h with
  | refl => exact ⟨.refl, rfl⟩
  | tail _ h ih =>
    obtain ⟨hp, hf⟩ := lower_step e h
    exact ⟨ih.1.tail hp, ih.2.trans hf⟩

private theorem reverse_walk {R : List (Word α × Word α)} {x y}
    (h : ReflTransGen (Word.Step R) x y) : ReflTransGen (Word.Step R) y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (step_symm e)

private theorem expand_shortcut (e : TaggedAlphabet r ↪ α) (ih : TaggedEndpoints r)
    {x y} (h : Word.Step (liftRules e (shortcutRules r)) x y) :
    ReflTransGen (Word.Step (liftRules e (taggedRules r))) x y := by
  obtain ⟨p, hp, a, hh⟩ := h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  have hw : Counted r 0 := fun _ h => (h rfl).elim
  have hj := joined_iff_rtc.mp (ih.1 i 0 hw)
  rw [zero_add] at hj
  have hf := hj.lift (fun w => w.embDomain e + a) (fun _ _ h => lift_step e a h)
  rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hf
  · exact reverse_walk hf

private theorem liftRules_append (e : α ↪ β) (R T : List (Word α × Word α)) :
    liftRules e (R ++ T) = liftRules e R ++ liftRules e T := List.map_append

private theorem liftRules_trans {γ : Type*} (e : α ↪ β) (g : β ↪ γ)
    (R : List (Word α × Word α)) :
    liftRules g (liftRules e R) = liftRules (e.trans g) R := by
  simp only [Specs.JointGeometry.Amplifier.liftRules, List.map_map, Function.comp_def,
    Finsupp.embDomain_trans_apply]

section Boundary

variable {l : TaggedAlphabet r ↪ α} {U : Fin 2 ↪ α}
variable (disj : ∀ t, U t ∉ Set.range l)

private abbrev cargoLetter (l : TaggedAlphabet r ↪ α) (U : Fin 2 ↪ α) (x : α) :=
  (x ∉ Set.range l ∧ x ∉ Set.range U) ∨ ∃ i, x = l (taggedTop r (b i))

private theorem cargo_add {a d : Word α} (ha : Cargo l U a) (hd : Cargo l U d) :
    Cargo l U (a + d) := by
  intro x hx
  by_cases h : a x = 0
  · apply hd x
    simpa [Finsupp.add_apply, h] using hx
  · exact ha x h

private theorem cargo_single {x : α} {n : ℕ} (h : cargoLetter l U x) :
    Cargo l U (Finsupp.single x n) := by
  intro y hy
  rw [(Finsupp.single_apply_ne_zero.mp hy).1]
  exact h

private theorem cargo_zero : Cargo l U 0 := fun _ h => (h rfl).elim

include disj in
private theorem cargo_at_upper {a : Word α} (ha : Cargo l U a) (t : Fin 2) :
    a (U t) = 0 := by
  by_contra hn
  rcases ha _ hn with h | ⟨i, h⟩
  · exact h.2 ⟨t, rfl⟩
  · exact disj t ⟨_, h.symm⟩

private theorem lowerState_ne_c (t : Fin 2) (i : Fin 4) :
    lowerState r t ≠ taggedTop r (c i) := by
  simp [lowerState, Specs.JointGeometry.Amplifier.taggedTop, Specs.JointGeometry.Amplifier.c]

private theorem lowerState_ne_b (t : Fin 2) (i : Fin 4) :
    lowerState r t ≠ taggedTop r (b i) := by
  simp [lowerState, Specs.JointGeometry.Amplifier.taggedTop, Specs.JointGeometry.Amplifier.b]

private theorem tag_ne_b (i j : Fin 4) :
    taggedTop r (c i) ≠ taggedTop r (b j) := by
  simp [Specs.JointGeometry.Amplifier.taggedTop, Specs.JointGeometry.Amplifier.c,
    Specs.JointGeometry.Amplifier.b]

private theorem control_lower (t : Fin 2) (i : Fin 4) :
    control l U (.inr (t, i)) =
      letter (l (lowerState r t)) + letter (l (taggedTop r (c i))) := by
  simp [Specs.JointGeometry.Amplifier.control, endpoint, Finsupp.embDomain_add, Finsupp.embDomain_single]

private theorem control_boundary (k) (a : Word α) : AtBoundary l U (control l U k + a) := by
  classical
  cases k with
  | inl t => exact Or.inl ⟨t, by simp [Specs.JointGeometry.Amplifier.control, Finsupp.add_apply]⟩
  | inr p =>
    obtain ⟨t, i⟩ := p
    exact Or.inr ⟨t, by simp [control_lower, Finsupp.add_apply]⟩

include disj in
private theorem control_le {k q : Fin 2 ⊕ (Fin 2 × Fin 4)}
    (h : ∀ x, control l U k x ≤ control l U q x) : k = q := by
  classical
  have ne (t : Fin 2) (x : TaggedAlphabet r) : U t ≠ l x :=
    fun he => disj t ⟨x, he.symm⟩
  cases k with
  | inl t =>
    have ht := h (U t)
    cases q with
    | inl u =>
      by_cases he : t = u
      · rw [he]
      · simp [Specs.JointGeometry.Amplifier.control, Ne.symm he] at ht
    | inr p =>
      obtain ⟨u, i⟩ := p
      simp [Specs.JointGeometry.Amplifier.control, Finsupp.embDomain_of_notMem_range _ _ _ (disj t)] at ht
  | inr p =>
    obtain ⟨t, i⟩ := p
    have ht := h (l (lowerState r t))
    cases q with
    | inl u =>
      rw [control_lower] at ht
      simp [Specs.JointGeometry.Amplifier.control, Finsupp.add_apply, ne,
        (lowerState_ne_c t i).symm] at ht
    | inr p =>
      obtain ⟨u, j⟩ := p
      have htu : t = u := by
        by_contra htu
        have hs : lowerState r u ≠ lowerState r t := by
          intro he
          exact htu (Sum.inl.inj (congrArg Prod.snd he)).symm
        simp [control_lower, Finsupp.add_apply, Finsupp.single_apply, hs,
          (lowerState_ne_c t j).symm] at ht
      subst u
      have hi := h (l (taggedTop r (c i)))
      have hij : i = j := by
        by_contra hij
        have hs : taggedTop r (c j) ≠ taggedTop r (c i) := by
          intro he
          exact hij (Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd he))).symm
        simp [control_lower, Finsupp.add_apply, hs, lowerState_ne_c] at hi
      rw [hij]

private theorem cargo_of_sum_left {a d : Word α} (h : Cargo l U (a + d)) :
    Cargo l U a := by
  intro x hx
  exact h x (by simp only [Finsupp.add_apply]; omega)

private theorem cargo_of_sum_right {a d : Word α} (h : Cargo l U (a + d)) :
    Cargo l U d := by
  rw [add_comm] at h
  exact cargo_of_sum_left h

include disj in
private theorem clean_step_of_sides {R : List (Word α × Word α)}
    (hs : ∀ p ∈ R, Clean l U p.1 ∧ Clean l U p.2)
    {x y} (h : Word.Step R x y) (hx : Clean l U x) : Clean l U y := by
  obtain ⟨p, hp, d, he⟩ := h
  have advance (v w : Word α) (hv : Clean l U v) (hw : Clean l U w)
      (h1 : x = v + d) (h2 : y = w + d) : Clean l U y := by
    obtain ⟨k, a, ha, hka⟩ := hx
    obtain ⟨q, j, hj, rfl⟩ := hv
    obtain ⟨q', j', hj', rfl⟩ := hw
    have hkq : q = k := by
      apply control_le disj
      intro z
      have hz := congrArg (fun w : Word α => w z) (h1.symm.trans hka)
      simp only [Finsupp.add_apply] at hz
      by_cases hcz : cargoLetter l U z
      · have hz0 : control l U q z = 0 := by
          cases q with
          | inl t =>
            apply Finsupp.single_eq_of_ne
            intro e
            subst z
            rcases hcz with h | ⟨i, h⟩
            · exact h.2 ⟨t, rfl⟩
            · exact disj t ⟨_, h.symm⟩
          | inr p =>
            obtain ⟨t, i⟩ := p
            rw [control_lower, Finsupp.add_apply]
            have hz' : ∀ u : TaggedAlphabet r, (∀ j, u ≠ taggedTop r (b j)) → l u ≠ z := by
              intro u hu e
              subst z
              rcases hcz with h | ⟨j, h⟩
              · exact h.1 ⟨_, rfl⟩
              · exact hu j (l.injective h)
            rw [Finsupp.single_eq_of_ne (hz' _ (lowerState_ne_b t)).symm,
              Finsupp.single_eq_of_ne (hz' _ (tag_ne_b i)).symm, zero_add]
        omega
      · have hza : a z = 0 := by
          by_contra hn
          exact hcz (ha z hn)
        omega
    subst q
    have heq : j + d = a := add_left_cancel (by simpa only [add_assoc] using h1.symm.trans hka)
    exact ⟨q', j' + d, cargo_add hj' (cargo_of_sum_right (heq ▸ ha)), by simpa [add_assoc] using h2⟩
  rcases he with h | h
  · exact advance _ _ (hs p hp).1 (hs p hp).2 h.1 h.2
  · exact advance _ _ (hs p hp).2 (hs p hp).1 h.1 h.2

private theorem step_boundary_of_sides {R : List (Word α × Word α)}
    (hs : ∀ p ∈ R, Clean l U p.1 ∧ Clean l U p.2)
    {x y} (h : Word.Step R x y) : AtBoundary l U x ∧ AtBoundary l U y := by
  obtain ⟨p, hp, a, he⟩ := h
  have side (v : Word α) (hv : Clean l U v) : AtBoundary l U (v + a) := by
    obtain ⟨k, d, _, rfl⟩ := hv
    rw [add_assoc]
    exact control_boundary k (d + a)
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨side _ (hs p hp).1, side _ (hs p hp).2⟩
  · exact ⟨side _ (hs p hp).2, side _ (hs p hp).1⟩

end Boundary

private theorem clean_upper {l : TaggedAlphabet r ↪ α} {U : Fin 2 ↪ α} (t)
    {a : Word α} (ha : Cargo l U a) : Clean l U (letter (U t) + a) :=
  ⟨.inl t, a, ha, rfl⟩

private theorem clean_lower {l : TaggedAlphabet r ↪ α} {U : Fin 2 ↪ α} (t i)
    {a : Word α} (ha : Cargo l U a) :
    Clean l U (letter (l (lowerState r t)) + letter (l (taggedTop r (c i))) + a) :=
  ⟨.inr (t, i), a, ha, by rw [control_lower]⟩

private theorem clean_lower_zero {l : TaggedAlphabet r ↪ α} {U : Fin 2 ↪ α} (t i) :
    Clean l U (letter (l (lowerState r t)) + letter (l (taggedTop r (c i)))) := by
  simpa using clean_lower t i (cargo_zero (l := l) (U := U))

private theorem clean_upper_zero {l : TaggedAlphabet r ↪ α} {U : Fin 2 ↪ α} (t) :
    Clean l U (letter (U t)) := by
  simpa using clean_upper t (cargo_zero (l := l) (U := U))

private theorem lower_b_cargo {l : TaggedAlphabet r ↪ α} {U : Fin 2 ↪ α} (i) (n) :
    Cargo l U (Finsupp.single (l (taggedTop r (b i))) n) :=
  cargo_single (Or.inr ⟨i, rfl⟩)

private theorem link_clean (l : TaggedAlphabet r ↪ α) (U : Fin 2 ↪ α)
    (p : Word α × Word α)
    (hp : p ∈ linkRules (fun a => l (taggedTop r a)) (U 0) (U 1)) :
    Clean l U p.1 ∧ Clean l U p.2 := by
  simp only [Specs.JointGeometry.Amplifier.linkRules, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨clean_upper_zero 0, clean_lower_zero 0 0⟩
  · exact ⟨clean_lower_zero 1 0, clean_lower_zero 0 1⟩
  · exact ⟨clean_lower 1 1 (lower_b_cargo 0 1), clean_lower 1 2 (lower_b_cargo 3 1)⟩
  · exact ⟨clean_lower_zero 0 2, clean_lower_zero 0 1⟩
  · exact ⟨clean_lower_zero 0 2, clean_lower_zero 1 3⟩
  · exact ⟨clean_lower_zero 0 3, clean_upper_zero 1⟩

private theorem liftRules_link (e : α ↪ β) (l : LevelLetter → α) (S F : α) :
    liftRules e (linkRules l S F) = linkRules (e ∘ l) (e S) (e F) := by
  simp [Specs.JointGeometry.Amplifier.liftRules, Specs.JointGeometry.Amplifier.linkRules,
    Finsupp.embDomain_add, Finsupp.embDomain_single]

private theorem tagged_level_ne (x : TaggedAlphabet r) :
    (taggedLower r x).1 ≠ Fin.last (r + 1) := by
  intro h
  have hval := congrArg Fin.val h
  change x.1.val = r + 1 at hval
  exact (Nat.ne_of_lt x.1.isLt) hval

private theorem tagged_top_clean (e : TaggedAlphabet (r + 1) ↪ α)
    (p : Word α × Word α) (hp : p ∈ liftRules e (taggedTopRules r)) :
    Clean ((taggedLower r).trans e) ((taggedStates (r + 1)).trans e) p.1 ∧
    Clean ((taggedLower r).trans e) ((taggedStates (r + 1)).trans e) p.2 := by
  let l := (taggedLower r).trans e
  let U := (taggedStates (r + 1)).trans e
  have cargo_top (a : LevelLetter) (ha : ∀ t : Fin 2, a ≠ Sum.inl t) :
      Cargo l U (letter (e (taggedTop (r + 1) a))) := by
    apply cargo_single
    left
    constructor
    · rintro ⟨x, hx⟩
      exact tagged_level_ne x (congrArg Prod.fst (e.injective hx))
    · rintro ⟨t, ht⟩
      exact ha t (congrArg Prod.snd (e.injective ht)).symm
  unfold taggedTopRules Specs.JointGeometry.Amplifier.taggedTopRules at hp
  rw [liftRules_append, liftRules_link, List.mem_append] at hp
  rcases hp with hp | hp
  · exact link_clean l U p hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    simp only [Finsupp.embDomain_add, Finsupp.embDomain_single]
    constructor
    · change Clean l U (letter (l (lowerState r 1)) + letter (l (taggedTop r (c 1))) +
        letter (e (taggedTop (r + 1) (c i))) + letter (l (taggedTop r (b 1))))
      rw [add_assoc (letter (l (lowerState r 1)) + letter (l (taggedTop r (c 1))))]
      exact clean_lower 1 1
        (cargo_add (cargo_top (c i) (by intro t; simp [Specs.JointGeometry.Amplifier.c]))
          (lower_b_cargo 1 1))
    · change Clean l U
        ((letter (l (lowerState r 1)) + letter (l (taggedTop r (c 1))) +
          letter (e (taggedTop (r + 1) (c i)))) + letter (e (taggedTop (r + 1) (b i))) +
          letter (l (taggedTop r (b 2))))
      simp only [add_assoc]
      simpa only [add_assoc] using clean_lower (l := l) (U := U) 1 1
        (cargo_add (cargo_top (c i) (by intro t; simp [Specs.JointGeometry.Amplifier.c]))
          (cargo_add (cargo_top (b i) (by intro t; simp [Specs.JointGeometry.Amplifier.b]))
            (lower_b_cargo 2 1)))

private theorem final_top_clean (e : FinalAlphabet (r + 1) ↪ α)
    (p : Word α × Word α) (hp : p ∈ liftRules e (finalTopRules r)) :
    Clean ((finalLower r).trans e) ((finalStates (r + 1)).trans e) p.1 ∧
    Clean ((finalLower r).trans e) ((finalStates (r + 1)).trans e) p.2 := by
  let l := (finalLower r).trans e
  let U := (finalStates (r + 1)).trans e
  unfold finalTopRules Specs.JointGeometry.Amplifier.finalTopRules at hp
  rw [liftRules_append, liftRules_link, List.mem_append] at hp
  rcases hp with hp | hp
  · exact link_clean l U p hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have he := List.mem_singleton.mp hq
    subst q
    simp only [Finsupp.embDomain_add, Finsupp.embDomain_single]
    exact ⟨clean_lower (l := l) (U := U) 1 1 (lower_b_cargo 1 1),
      clean_lower (l := l) (U := U) 1 1 (lower_b_cargo 2 1)⟩

private def HasAnyState (r : ℕ) (w : Word (TaggedAlphabet r)) : Prop :=
  ∃ (j : Fin (r + 1)) (t : Fin 2), w (j, Sum.inl t) ≠ 0

private theorem tag_rule_state (r : ℕ) (p : Word (TaggedAlphabet r) × Word (TaggedAlphabet r))
    (hp : p ∈ taggedRules r) : HasAnyState r p.1 ∧ HasAnyState r p.2 := by
  classical
  induction r with
  | zero =>
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨⟨Fin.last 0, 0, ?_⟩, ⟨Fin.last 0, 1, ?_⟩⟩ <;>
      simp [Finsupp.add_apply, Specs.JointGeometry.Amplifier.taggedTop,
        Specs.JointGeometry.Amplifier.s, Specs.JointGeometry.Amplifier.f]
  | succ r ih =>
    change p ∈ liftRules (taggedLower r) (taggedRules r) ++ taggedTopRules r at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨j, t, hj⟩, ⟨k, u, hk⟩⟩ := ih q hq
      refine ⟨⟨j.castSucc, t, ?_⟩, ⟨k.castSucc, u, ?_⟩⟩
      · change q.1.embDomain (taggedLower r) (taggedLower r (j, Sum.inl t)) ≠ 0
        simpa using hj
      · change q.2.embDomain (taggedLower r) (taggedLower r (k, Sum.inl u)) ≠ 0
        simpa using hk
    · let e := Function.Embedding.refl (TaggedAlphabet (r + 1))
      have hm : p ∈ liftRules e (taggedTopRules r) := by
        refine List.mem_map.mpr ⟨p, hp, ?_⟩
        simp [e]
      obtain ⟨h1, h2⟩ := tagged_top_clean e p hm
      have run (w : Word (TaggedAlphabet (r + 1)))
          (h : Clean ((taggedLower r).trans e) ((taggedStates (r + 1)).trans e) w) :
          HasAnyState (r + 1) w := by
        obtain ⟨k, a, _, rfl⟩ := h
        rcases control_boundary k a with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨Fin.last (r + 1), t, ht⟩
        · exact ⟨(Fin.last r).castSucc, t, ht⟩
      exact ⟨run _ h1, run _ h2⟩

private theorem no_counted_step {w z : Word (TaggedAlphabet r)} (hw : Counted r w)
    (h : Word.Step (taggedRules r) w z) : False := by
  obtain ⟨p, hp, a, hh⟩ := h
  have rule_side (v : Word (TaggedAlphabet r)) (hv : HasAnyState r v) (he : w = v + a) :
      False := by
    obtain ⟨j, t, ht⟩ := hv
    have hn : w (j, Sum.inl t) ≠ 0 := by rw [he, Finsupp.add_apply]; omega
    obtain ⟨i, hi⟩ := hw _ hn
    simpa [Specs.JointGeometry.Amplifier.taggedTop, Specs.JointGeometry.Amplifier.b]
      using congrArg Prod.snd hi
  rcases hh with hh | hh
  · exact rule_side _ (tag_rule_state r p hp).1 hh.1
  · exact rule_side _ (tag_rule_state r p hp).2 hh.1

section Excursion

variable {l : TaggedAlphabet r ↪ α} {U : Fin 2 ↪ α}
variable (disj : ∀ t, U t ∉ Set.range l)

private theorem inside_cargo {a : Word α} (ha : Cargo l U a) : Counted r (inside l a) := by
  intro x hx
  rcases ha (l x) hx with h | ⟨i, h⟩
  · exact (h.1 ⟨x, rfl⟩).elim
  · exact ⟨i, l.injective h⟩

private theorem outside_cargo {a : Word α} (ha : Cargo l U a) : Cargo l U (outside l a) := by
  classical
  intro x hx
  apply ha x
  by_contra h
  simp [outside, Finsupp.filter_apply, h] at hx

private theorem emb_counted_cargo {a : Word (TaggedAlphabet r)} (ha : Counted r a) :
    Cargo l U (a.embDomain l) := by
  intro x hx
  by_cases he : x ∈ Set.range l
  · obtain ⟨z, rfl⟩ := he
    obtain ⟨i, rfl⟩ := ha z (by simpa using hx)
    exact Or.inr ⟨i, rfl⟩
  · exact (hx (Finsupp.embDomain_of_notMem_range _ _ _ he)).elim

private theorem counted_single (i : Fin 4) (n : ℕ) :
    Counted r (Finsupp.single (taggedTop r (b i)) n) :=
  fun _ h => ⟨i, (Finsupp.single_apply_ne_zero.mp h).1⟩

private theorem counted_add {a d : Word (TaggedAlphabet r)}
    (ha : Counted r a) (hd : Counted r d) : Counted r (a + d) := by
  intro x hx
  by_cases h : a x = 0
  · exact hd x (by simpa [Finsupp.add_apply, h] using hx)
  · exact ha x h

include disj in
private theorem close_excursion (ih : TaggedEndpoints r) {x y : Word α}
    (hx : Clean l U x) (hy : AtBoundary l U y)
    (walk : ReflTransGen (Word.Step (liftRules l (taggedRules r))) x y) :
    Clean l U y ∧ (y = x ∨ Word.Step (liftRules l (shortcutRules r)) x y) := by
  classical
  obtain ⟨k, a, ha, hx'⟩ := hx
  obtain ⟨hinner, houter⟩ := lower_walk l walk
  let w := inside l a
  have hw : Counted r w := inside_cargo ha
  cases k with
  | inl t =>
    have hproj : inside l x = w := by
      rw [hx']
      simp only [inside, Finsupp.comapDomain_add_of_injective l.injective]
      have hz : inside l (letter (U t)) = 0 := by
        ext v
        exact Finsupp.single_eq_of_ne (fun he => disj t ⟨v, he⟩)
      change inside l (letter (U t)) + w = w
      rw [hz, zero_add]
    have stopped (v : Word (TaggedAlphabet r))
        (h : ReflTransGen (Word.Step (taggedRules r)) w v) : v = w := by
      induction h with
      | refl => rfl
      | tail _ h ih => exact (no_counted_step hw (ih ▸ h)).elim
    have hv := stopped _ (hproj ▸ hinner)
    have heq : x = y :=
      (split_word l x).symm.trans (by rw [hproj, houter, ← hv, split_word])
    exact ⟨heq ▸ ⟨.inl t, a, ha, hx'⟩, Or.inl heq.symm⟩
  | inr pair =>
    obtain ⟨t, i⟩ := pair
    have hproj : inside l x = endpoint r t i w := by
      rw [hx']
      simp only [inside, Finsupp.comapDomain_add_of_injective l.injective]
      simp [Specs.JointGeometry.Amplifier.control, endpoint, w, add_assoc,
        Finsupp.comapDomain_add_of_injective l.injective]
    have hrest : outside l x = outside l a := by
      ext v
      by_cases hv : v ∈ Set.range l
      · simp only [outside, Finsupp.filter_apply, ite_eq_right (not_not_intro hv)]
      · rw [hx']
        simp only [outside, Finsupp.filter_apply, ite_eq_left hv, Finsupp.add_apply,
          Specs.JointGeometry.Amplifier.control, Finsupp.embDomain_of_notMem_range _ _ _ hv, zero_add]
    have hactive : HasState r (inside l y) := by
      rcases hy with ⟨u, hu⟩ | h
      · have hEq := congrArg (fun w : Word α => w (U u)) (houter.symm.trans hrest)
        have eval (v : Word α) : outside l v (U u) = v (U u) := by
          simp only [outside, Finsupp.filter_apply, ite_eq_left (disj u)]
        rw [eval, eval, cargo_at_upper disj ha] at hEq
        exact (hu hEq).elim
      · exact h
    have rebuild (v : Word α) (hv : v = x ∨ v = y) :
        v = (inside l v).embDomain l + outside l a := by
      have h : outside l v = outside l a := by
        rcases hv with rfl | rfl
        · exact hrest
        · exact houter.symm.trans hrest
      rw [← h, split_word]
    have clean (u : Fin 2) (d : Word (TaggedAlphabet r)) (hd : Counted r d)
        (he : inside l y = endpoint r u i d) : Clean l U y := by
      rw [rebuild y (Or.inr rfl), he]
      exact ⟨.inr (u, i), d.embDomain l + outside l a,
        cargo_add (emb_counted_cargo hd) (outside_cargo ha), by
          simp [Specs.JointGeometry.Amplifier.control, endpoint, Finsupp.embDomain_add, add_assoc]⟩
    have shortcut (d : Word (TaggedAlphabet r)) :
        Word.Step (liftRules l (shortcutRules r))
          ((endpoint r 0 i d).embDomain l + outside l a)
          ((endpoint r 1 i (d + Finsupp.single (taggedTop r (b i)) (exponent r))).embDomain l +
            outside l a) := by
      apply lift_step
      refine ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, d, Or.inl ⟨?_, ?_⟩⟩
      · simp [endpoint]
      · simp [endpoint, add_assoc, add_comm, add_left_comm]
    rcases ih.2 t i w (inside l y) hw hactive (joined_iff_rtc.mpr (hproj ▸ hinner)) with he | he | he
    · exact ⟨clean t w hw he, Or.inl (by rw [rebuild y (Or.inr rfl), he, ← hproj, ← hrest, split_word])⟩
    · obtain ⟨rfl, he⟩ := he
      refine ⟨clean 1 _ (counted_add hw (counted_single i _)) he, Or.inr ?_⟩
      rw [rebuild x (Or.inl rfl), rebuild y (Or.inr rfl), hproj, he]
      exact shortcut w
    · obtain ⟨rfl, d, hd, hw', he⟩ := he
      refine ⟨clean 0 d hd he, Or.inr ?_⟩
      rw [rebuild x (Or.inl rfl), rebuild y (Or.inr rfl), hproj, he, hw']
      exact step_symm (shortcut d)

end Excursion

private theorem shortcut_ne (l : TaggedAlphabet r ↪ α) {x y}
    (h : Word.Step (liftRules l (shortcutRules r)) x y) : x ≠ y := by
  classical
  obtain ⟨p, hp, a, hh⟩ := (lower_step l h).1
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  intro he
  have hval := congrArg (fun w : Word α => w (l (lowerState r 0))) he
  change (inside l x) (lowerState r 0) = (inside l y) (lowerState r 0) at hval
  have h01 : lowerState r 0 ≠ lowerState r 1 := by
    intro h
    have := Sum.inl.inj (congrArg Prod.snd h)
    contradiction
  rcases hh with hh | hh <;> rw [hh.1, hh.2] at hval <;>
    simp [endpoint, Finsupp.add_apply, lowerState_ne_c, lowerState_ne_b, h01] at hval

private theorem expand_chain (l : TaggedAlphabet r ↪ α) (ih : TaggedEndpoints r)
    (T : List (Word α × Word α)) (x z : Word α) (xs : List (Word α))
    (hc : (x :: xs).IsChain (Word.Step (liftRules l (shortcutRules r) ++ T)))
    (hz : (x :: xs).getLast? = some z) :
    ∃ expanded, Word.Path (liftRules l (taggedRules r) ++ T) x z expanded ∧
      (x :: xs).Sublist expanded := by
  induction xs generalizing x with
  | nil =>
    exact ⟨[x], ⟨rfl, hz, .singleton _⟩, .refl _⟩
  | cons y ys rec =>
    obtain ⟨expanded, ⟨hy, hz', hc'⟩, hsub⟩ := rec y hc.tail (by simpa using hz)
    have segment : ∃ middle : List (Word α),
        (x :: middle ++ [y]).IsChain (Word.Step (liftRules l (taggedRules r) ++ T)) := by
      rcases step_append.mp hc.rel with h | h
      · obtain ⟨q, hq, he⟩ :=
          List.exists_isChain_cons_of_relationReflTransGen (expand_shortcut l ih h)
        have hqn : q ≠ [] := by
          rintro rfl
          exact shortcut_ne l h he
        have hq' : q.getLast hqn = y := by simpa [List.getLast_cons hqn] using he
        refine ⟨q.dropLast, ?_⟩
        change List.IsChain _ (x :: (q.dropLast ++ [y]))
        rw [← hq', List.dropLast_concat_getLast hqn]
        exact hq.imp (fun _ _ hh => step_append.mpr (Or.inl hh))
      · exact ⟨[], List.isChain_pair.mpr (step_append.mpr (Or.inr h))⟩
    obtain ⟨middle, hm⟩ := segment
    cases expanded with
    | nil => simp at hy
    | cons u us =>
      have eu : u = y := by simpa using hy
      subst u
      have hh : ([y] ++ us).IsChain (Word.Step (liftRules l (taggedRules r) ++ T)) := hc'
      have hm' := List.IsChain.append_overlap (l₁ := x :: middle) (l₂ := [y]) (l₃ := us)
        (by simpa using hm) hh (by simp)
      have hend : (x :: (middle ++ y :: us)).getLast? = some z := by
        rw [List.getLast?_cons_of_ne_nil (by simp),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y us)]
        exact hz'
      exact ⟨x :: (middle ++ y :: us), ⟨rfl, hend, by simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using hm'⟩,
        (List.sublist_append_of_sublist_right hsub).cons_cons x⟩

private theorem compress_chain {l : TaggedAlphabet r ↪ α} {U : Fin 2 ↪ α}
    (disj : ∀ t, U t ∉ Set.range l) (ih : TaggedEndpoints r)
    (T : List (Word α × Word α))
    (sides : ∀ p ∈ T, Clean l U p.1 ∧ Clean l U p.2)
    (z : Word α) (hz : AtBoundary l U z) (xs : List (Word α))
    (k x : Word α) (hk : Clean l U k)
    (pending : ReflTransGen (Word.Step (liftRules l (taggedRules r))) k x)
    (hcurrent : AtBoundary l U x → x = k)
    (hc : (x :: xs).IsChain (Word.Step (liftRules l (taggedRules r) ++ T)))
    (he : (x :: xs).getLast? = some z) :
    ∃ kept, kept.Sublist xs ∧
      Word.Path (liftRules l (shortcutRules r) ++ T) k z (k :: kept) ∧
      (∀ w ∈ k :: kept, Clean l U w) ∧
      (∀ w ∈ xs, AtBoundary l U w → w ∈ k :: kept) := by
  classical
  induction xs generalizing k x with
  | nil =>
    have hxz : x = z := by simpa using he
    have hxk := hcurrent (hxz.symm ▸ hz)
    exact ⟨[], .refl _, ⟨rfl, by simp [← hxz, hxk], .singleton _⟩,
      by simpa using hk, by simp⟩
  | cons y ys rec =>
    have hend : (y :: ys).getLast? = some z := by simpa using he
    have keep (hy : Clean l U y)
        (hs : Word.Step (liftRules l (shortcutRules r) ++ T) k y) :
        ∃ kept, kept.Sublist (y :: ys) ∧
          Word.Path (liftRules l (shortcutRules r) ++ T) k z (k :: kept) ∧
          (∀ w ∈ k :: kept, Clean l U w) ∧
          (∀ w ∈ y :: ys, AtBoundary l U w → w ∈ k :: kept) := by
      obtain ⟨kept, hsub, ⟨_, he', hc'⟩, hclean, hmem⟩ :=
        rec y y hy .refl (fun _ => rfl) hc.tail hend
      refine ⟨y :: kept, hsub.cons_cons y, ⟨rfl, by simpa using he', hc'.cons_cons hs⟩,
        ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hk
        · exact hclean w hw
      · intro w hw hb
        apply List.mem_cons_of_mem
        rcases List.mem_cons.mp hw with rfl | hw
        · exact List.mem_cons_self
        · exact hmem w hw hb
    rcases step_append.mp hc.rel with h | h
    · have next := pending.tail h
      by_cases hb : AtBoundary l U y
      · obtain ⟨hy, hyk | hs⟩ := close_excursion disj ih hk hb next
        · obtain ⟨kept, hsub, hp, hclean, hmem⟩ :=
            rec k y hk next (fun _ => hyk) hc.tail hend
          refine ⟨kept, hsub.cons y, hp, hclean, ?_⟩
          intro w hw hbw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact List.mem_cons.mpr (Or.inl hyk)
          · exact hmem w hw hbw
        · exact keep hy (step_append.mpr (Or.inl hs))
      · obtain ⟨kept, hsub, hp, hclean, hmem⟩ :=
          rec k y hk next (fun h => (hb h).elim) hc.tail hend
        refine ⟨kept, hsub.cons y, hp, hclean, ?_⟩
        intro w hw hbw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact (hb hbw).elim
        · exact hmem w hw hbw
    · have hxb := (step_boundary_of_sides sides h).1
      have hxk := hcurrent hxb
      rw [hxk] at h
      exact keep (clean_step_of_sides disj sides h hk) (step_append.mpr (Or.inr h))

private theorem compress {l : TaggedAlphabet r ↪ α} {U : Fin 2 ↪ α}
    (disj : ∀ t, U t ∉ Set.range l) (ih : TaggedEndpoints r)
    (T : List (Word α × Word α))
    (sides : ∀ p ∈ T, Clean l U p.1 ∧ Clean l U p.2) :
    Compression l U (liftRules l (taggedRules r) ++ T) (liftRules l (shortcutRules r) ++ T) := by
  constructor
  · intro t a z vertices ha hz hpath
    obtain ⟨hh, he, hc⟩ := hpath
    cases vertices with
    | nil => simp at hh
    | cons x xs =>
      have hx : x = letter (U t) + a := by simpa using hh
      have hk : Clean l U x := hx ▸ clean_upper t (fun y hy => Or.inl (ha y hy))
      obtain ⟨kept, hsub, hp, hclean, hmem⟩ :=
        compress_chain disj ih T sides z (Or.inl hz) xs x x hk .refl (fun _ => rfl) hc he
      refine ⟨x :: kept, hx ▸ hp, hsub.cons_cons x, hclean, ?_⟩
      intro w hw hb
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_cons_self
      · exact hmem w hw hb
  · intro u v kept hk
    obtain ⟨hh, he, hc⟩ := hk
    cases kept with
    | nil => simp at hh
    | cons x xs =>
      have hx : x = u := by simpa using hh
      subst x
      exact expand_chain l ih T u v xs hc he

private theorem liftRules_refl (R : List (Word α × Word α)) :
    liftRules (Function.Embedding.refl α) R = R := by
  induction R with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    change (x.embDomain (Function.Embedding.refl α), y.embDomain (Function.Embedding.refl α))
      :: liftRules (Function.Embedding.refl α) ps = (x, y) :: ps
    simp [ih]

private theorem tagged_compression_along (e : TaggedAlphabet (r + 1) ↪ α)
    (ih : TaggedEndpoints r) :
    Compression ((taggedLower r).trans e) ((taggedStates (r + 1)).trans e)
      (liftRules e (taggedRules (r + 1))) (liftRules e (taggedCompressedRules r)) := by
  have hd (t : Fin 2) : (taggedStates (r + 1)).trans e t ∉ Set.range ((taggedLower r).trans e) := by
    rintro ⟨x, hx⟩
    exact tagged_level_ne x (congrArg Prod.fst (e.injective hx))
  change Compression _ _
    (liftRules e (liftRules (taggedLower r) (taggedRules r) ++ taggedTopRules r))
    (liftRules e (liftRules (taggedLower r) (shortcutRules r) ++ taggedTopRules r))
  rw [liftRules_append, liftRules_append, liftRules_trans, liftRules_trans]
  exact compress hd ih _ (tagged_top_clean e)

private theorem final_compression_along (e : FinalAlphabet (r + 1) ↪ α)
    (ih : TaggedEndpoints r) :
    Compression ((finalLower r).trans e) ((finalStates (r + 1)).trans e)
      (liftRules e (finalRules r)) (liftRules e (finalCompressedRules r)) := by
  have hd (t : Fin 2) : (finalStates (r + 1)).trans e t ∉ Set.range ((finalLower r).trans e) := by
    rintro ⟨x, hx⟩
    cases e.injective hx
  change Compression _ _
    (liftRules e (liftRules (finalLower r) (taggedRules r) ++ finalTopRules r))
    (liftRules e (liftRules (finalLower r) (shortcutRules r) ++ finalTopRules r))
  rw [liftRules_append, liftRules_append, liftRules_trans, liftRules_trans]
  exact compress hd ih _ (final_top_clean e)

/-- Compression on the original ordinary-level alphabet. -/
theorem taggedCompression_base (ih : TaggedEndpoints r) :
    Compression (taggedLower r) (taggedStates (r + 1)) (taggedRules (r + 1))
      (taggedCompressedRules r) := by
  simpa only [liftRules_refl, Function.Embedding.trans_refl] using
    tagged_compression_along (Function.Embedding.refl _) ih

/-- Compression on the original final-level alphabet. -/
theorem finalCompression_base (ih : TaggedEndpoints r) :
    Compression (finalLower r) (finalStates (r + 1)) (finalRules r)
      (finalCompressedRules r) := by
  simpa only [liftRules_refl, Function.Embedding.trans_refl] using
    final_compression_along (Function.Embedding.refl _) ih

/-- Compression and expansion for an ordinary level, with disjoint passive letters. -/
theorem taggedCompression : Specs.JointGeometry.Amplifier.taggedCompression :=
  fun _ ih _ => tagged_compression_along Function.Embedding.inl ih

/-- Compression and expansion for the final level with only two new states. -/
theorem finalCompression : Specs.JointGeometry.Amplifier.finalCompression :=
  fun _ ih _ => final_compression_along Function.Embedding.inl ih

end
end JointGeometry.Amplifier
