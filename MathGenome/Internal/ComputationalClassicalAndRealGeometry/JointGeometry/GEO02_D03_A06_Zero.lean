import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Tagged
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Counters
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Zero
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finsupp.Order

namespace JointGeometry.CounterWords

open Specs.JointGeometry.CounterWords
open Specs.JointGeometry.Amplifier
open CounterMachine
open Relation (ReflTransGen)

set_option maxHeartbeats 1000000
open private joined_iff_rtc step_append step_symm inside outside split_word lower_step
  lower_walk lift_step reverse_walk no_counted_step lowerState_ne_c lowerState_ne_b
  tag_ne_b from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Compress

noncomputable section

universe u
variable {Q : Type u} {r : ℕ}

abbrev configurationWord := @Specs.JointGeometry.CounterWords.configurationWord
abbrev rules := @Specs.JointGeometry.CounterWords.rules

private abbrev W (r : ℕ) (Q : Type u) := Word (Alphabet r Q)
private abbrev token (s : Control Q) : W r Q := letter (controlLetter s)
private abbrev B (i : Fin 3) : Alphabet r Q := complementLetter i
private abbrev A (i : Fin 3) : Alphabet r Q := counterLetter i

private def Stock (w : W r Q) : Prop :=
  ∀ x, w x ≠ 0 → ∃ i, x = A i ∨ x = B i

private def Balanced (w : W r Q) : Prop :=
  ∀ i : Fin 3, w (A i) + w (B i) = exponent r

private theorem stock_at {w : W r Q} (h : Stock w) {x : Alphabet r Q}
    (ha : ∀ i, x ≠ A i) (hb : ∀ i, x ≠ B i) : w x = 0 := by
  by_contra hn
  obtain ⟨i, hi | hi⟩ := h x hn
  · exact ha i hi
  · exact hb i hi

@[simp] private theorem B_inj {i j : Fin 3} :
    (B i : Alphabet r Q) = B j ↔ i = j := by
  simp [complementLetter, taggedTop, b]

@[simp] private theorem A_ne_B (i j : Fin 3) : (A i : Alphabet r Q) ≠ B j := by
  simp [complementLetter]

@[simp] private theorem B_ne_A (i j : Fin 3) : (B i : Alphabet r Q) ≠ A j :=
  (A_ne_B j i).symm

@[simp] private theorem control_ne_B (s : Control Q) (i : Fin 3) :
    (controlLetter s : Alphabet r Q) ≠ B i := by simp [complementLetter]

@[simp] private theorem B_ne_control (s : Control Q) (i : Fin 3) :
    (B i : Alphabet r Q) ≠ controlLetter s := (control_ne_B s i).symm

@[simp] private theorem stock_control {w : W r Q} (h : Stock w) (s : Control Q) :
    w (controlLetter s) = 0 :=
  stock_at h (by simp) (by simp)

private theorem stock_add {w v : W r Q} (hw : Stock w) (hv : Stock v) : Stock (w + v) := by
  intro x hx
  by_cases h : w x = 0
  · exact hv x (by simpa [h] using hx)
  · exact hw x h

private theorem stock_single {x : Alphabet r Q} {n : ℕ} (h : ∃ i, x = A i ∨ x = B i) :
    Stock (Finsupp.single x n) := by
  intro y hy
  have he : y = x := by
    by_contra hn
    exact hy (Finsupp.single_eq_of_ne hn)
  rwa [he]

private theorem stock_of_add {w v : W r Q} (h : Stock (w + v)) : Stock v := by
  intro x hx
  apply h x
  simp only [Finsupp.add_apply]
  omega

private theorem inventory_stock (v : Fin 3 → ℕ) : Stock (inventory (Q := Q) r v) := by
  unfold inventory
  apply Finset.sum_induction _ Stock
  · exact fun _ _ => stock_add
  · simp [Stock]
  · intro i _
    exact stock_add (stock_single ⟨i, Or.inl rfl⟩) (stock_single ⟨i, Or.inr rfl⟩)

@[simp] private theorem inventory_at_A (v : Fin 3 → ℕ) (i : Fin 3) :
    (inventory (Q := Q) r v) (A i) = v i := by
  classical
  simp [inventory, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

@[simp] private theorem inventory_at_B (v : Fin 3 → ℕ) (i : Fin 3) :
    (inventory (Q := Q) r v) (B i) = exponent r - v i := by
  classical
  simp only [inventory, Finsupp.finsetSum_apply, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (B_ne_A _ _), zero_add, Finsupp.single_apply, B_inj]
  simp [eq_comm]

private theorem inventory_balanced {v : Fin 3 → ℕ} (hv : ∀ i, v i ≤ exponent r) :
    Balanced (inventory (Q := Q) r v) := by
  intro i
  simp [Nat.add_sub_of_le (hv i)]

private theorem stock_ext {w v : W r Q} (hw : Stock w) (hv : Stock v)
    (ha : ∀ i, w (A i) = v (A i)) (hb : ∀ i, w (B i) = v (B i)) : w = v := by
  ext x
  by_cases h : ∃ i, x = A i ∨ x = B i
  · obtain ⟨i, rfl | rfl⟩ := h
    · exact ha i
    · exact hb i
  · push Not at h
    exact (stock_at hw (fun i => (h i).1) (fun i => (h i).2)).trans
      (stock_at hv (fun i => (h i).1) (fun i => (h i).2)).symm

private theorem inventory_read {w : W r Q} (hw : Stock w) (h : Balanced w) :
    inventory r (fun i => w (A i)) = w := by
  apply stock_ext (inventory_stock _) hw
  · simp
  · intro i
    simpa [inventory_at_B] using (show exponent r - w (A i) = w (B i) by
      have := h i
      omega)

private theorem configurationWord_injective :
    Function.Injective (configurationWord (Q := Q) r) := by
  classical
  intro a b h
  have hs : a.state = b.state := by
    have he := congrArg (fun w : W r Q => w (controlLetter (.inl a.state))) h
    by_contra hn
    simp [configurationWord, Specs.JointGeometry.CounterWords.configurationWord,
      letter, stock_control (inventory_stock _), hn] at he
  cases a with
  | mk aq av =>
    cases b with
    | mk bq bv =>
      cases hs
      congr
      funext i
      have he := congrArg (fun w : W r Q => w (A i)) h
      simpa [configurationWord, Specs.JointGeometry.CounterWords.configurationWord,
        letter, Finsupp.single_apply] using he

private theorem program_rule_mem [Finite Q] (p : Program Q) (q : Q)
    {rule : W r Q × W r Q} (h : rule ∈ instructionRules r q (p.instruction q)) :
    rule ∈ programRules r p := by
  exact List.mem_flatMap.mpr ⟨q, by simp, h⟩

private theorem instruction_of_mem [Finite Q] (p : Program Q)
    {rule : W r Q × W r Q} (h : rule ∈ programRules r p) :
    ∃ q, rule ∈ instructionRules r q (p.instruction q) := by
  obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp h
  exact ⟨q, hq⟩

private theorem amp_joined_lift {x y : Word (TaggedAlphabet r)}
    (h : Word.Joined (taggedRules r) x y) (a : W r Q) :
    ReflTransGen (Word.Step (amplifierRules r Q)) (x.embDomain amp + a)
      (y.embDomain amp + a) :=
  (joined_iff_rtc.mp h).lift _ (fun _ _ s => lift_step amp a s)

private theorem amp_power (q : Q) (side : Bool) (i : Fin 3) (a : W r Q) :
    ReflTransGen (Word.Step (amplifierRules r Q)) (privatePort q side 0 i + a)
      (privatePort q side 1 i + (a + Finsupp.single (B i) (exponent r))) := by
  have h := (JointGeometry.Amplifier.allTaggedEndpoints r).1 (counterIndex i) 0
    (fun _ hn => (hn rfl).elim)
  have he := amp_joined_lift h (token (.inr (q, side)) + a)
  have h₀ : (endpoint r 0 (counterIndex i) 0).embDomain amp +
        (token (.inr (q, side)) + a) = privatePort q side 0 i + a := by
    unfold privatePort
    ac_rfl
  have h₁ : (endpoint r 1 (counterIndex i)
        (0 + Finsupp.single (taggedTop r (b (counterIndex i))) (exponent r))).embDomain amp +
        (token (.inr (q, side)) + a) =
        privatePort q side 1 i + (a + Finsupp.single (B i) (exponent r)) := by
    change (endpoint r 1 (counterIndex i) _).embDomain amp + _ =
      (token (.inr (q, side)) + (endpoint r 1 (counterIndex i) 0).embDomain amp) +
        (a + Finsupp.single (B i) (exponent r))
    simp only [endpoint, zero_add, Finsupp.embDomain_add, Finsupp.embDomain_single,
      complementLetter, add_zero]
    abel
  exact h₀ ▸ h₁ ▸ he

private theorem inside_stock {w : W r Q} (h : Stock w) : Counted r (inside amp w) := by
  intro x hx
  have hx' : w (amp x) ≠ 0 := hx
  obtain ⟨i, hi | hi⟩ := h _ hx'
  · cases hi
  · exact ⟨counterIndex i, Sum.inl.inj hi⟩

private theorem amp_blocked (s : Control Q) {w z : W r Q} (h : Stock w) :
    ¬ Word.Step (amplifierRules r Q) (token s + w) z := by
  intro he
  obtain ⟨hp, _⟩ := lower_step amp he
  apply no_counted_step (w := inside amp (token s + w)) (z := inside amp z) _ hp
  have hh : inside amp (token s + w) = inside amp w := by
    classical
    ext x
    simp [inside]
  rw [hh]
  exact inside_stock h

private abbrev ampWalk {x y : W r Q} :=
  ReflTransGen (Word.Step (amplifierRules r Q)) x y

private theorem outside_apply_control (w : W r Q) (s : Control Q) :
    outside amp w (controlLetter s) = w (controlLetter s) := by
  classical
  simp [outside]

private theorem port_at_control (t : Fin 2) (i : Fin 3) (s : Control Q) :
    (port (r := r) t i : W r Q) (controlLetter s) = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  simp

private def PureControl (s : Control Q) (w : W r Q) : Prop := by
  classical
  exact ∀ t, w (controlLetter t) = if t = s then 1 else 0

private theorem pure_control (s : Control Q) {w : W r Q} (h : Stock w) :
    PureControl s (token s + w) := by
  classical
  intro t
  simp [token, letter, Finsupp.single_apply, stock_control h, eq_comm]

private theorem pure_private (q : Q) (side : Bool) (t : Fin 2) (i : Fin 3)
    {w : W r Q} (h : Stock w) : PureControl (.inr (q, side)) (privatePort q side t i + w) := by
  classical
  intro k
  simp [privatePort, letter, Finsupp.single_apply, stock_control h, eq_comm]

private theorem pure_amplifier {s : Control Q} {x y : W r Q} (hx : PureControl s x)
    (h : ampWalk (x := x) (y := y)) : PureControl s y := by
  intro t
  rw [← outside_apply_control y t, ← (lower_walk amp h).2, outside_apply_control]
  exact hx t

private theorem force_control {s t : Control Q} {w a d : W r Q} (h : PureControl s w)
    (hz : d (controlLetter t) = 0) (he : w = token t + d + a) : s = t := by
  classical
  by_contra hn
  have hv := h t
  simp only [ite_eq_right (Ne.symm hn), he, Finsupp.add_apply, hz, add_zero,
    Finsupp.single_eq_same] at hv
  omega

private theorem take_power (w : W r Q) (x : Alphabet r Q) {n : ℕ} (h : n ≤ w x) :
    ∃ a : W r Q, w = a + Finsupp.single x n := by
  exact ⟨w - Finsupp.single x n, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)).symm⟩

private theorem port_inside (q : Q) (side : Bool) (t : Fin 2) (i : Fin 3) (w : W r Q) :
    inside amp (privatePort q side t i + w) = endpoint r t (counterIndex i) (inside amp w) := by
  classical
  ext x
  change ((privatePort q side t i : W r Q) + w) (amp x) = _
  simp [privatePort, endpoint, Finsupp.add_apply, add_assoc]

private theorem port_outside (q : Q) (side : Bool) (t : Fin 2) (i : Fin 3) (w : W r Q) :
    outside amp (privatePort q side t i + w) = outside amp (token (.inr (q, side)) + w) := by
  classical
  ext x
  cases x with
  | inl x => simp only [outside, Finsupp.filter_apply, show Sum.inl x ∈ Set.range (amp (r := r) (Q := Q)) from ⟨x, rfl⟩, not_true_eq_false, ↓reduceIte]
  | inr x => simp [outside, privatePort, Finsupp.add_apply]

/-- The only two ways to meet an outer amplifier state after entering at F. -/
private theorem amp_F_boundary (q : Q) (side : Bool) (i : Fin 3) {w z : W r Q}
    (hw : Stock w) (h : ampWalk (x := privatePort q side 1 i + w) (y := z))
    (hz : HasState r (inside amp z)) :
    z = privatePort q side 1 i + w ∨
    ∃ a, Stock a ∧ w = a + Finsupp.single (B i) (exponent r) ∧
      z = privatePort q side 0 i + a := by
  obtain ⟨hi, ho⟩ := lower_walk amp h
  rw [port_inside] at hi
  rcases (JointGeometry.Amplifier.allTaggedEndpoints r).2 1 (counterIndex i) (inside amp w)
      (inside amp z) (inside_stock hw) hz (joined_iff_rtc.mpr hi) with hF | hbad | hS
  · left
    rw [← split_word amp z, hF, ← port_inside q side, ← ho, split_word]
  · exact (by simpa using hbad.1 : False).elim
  · obtain ⟨_, d, _, he, hs⟩ := hS
    have hn : exponent r ≤ w (B i) := by
      have hh := congrArg (fun v : Word (TaggedAlphabet r) => v (taggedTop r (b (counterIndex i)))) he
      change w (B i) = _ at hh
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hh
      omega
    obtain ⟨a, ha⟩ := take_power w (B i) hn
    have hstock : Stock a := stock_of_add (by simpa only [ha, add_comm] using hw)
    have hda : inside amp a = d := by
      apply add_right_cancel (b := Finsupp.single (taggedTop r (b (counterIndex i))) (exponent r))
      rw [← he, ha]
      simp only [inside, Finsupp.comapDomain_add_of_injective amp.injective, complementLetter,
        Finsupp.comapDomain_single]
    have hoa : outside amp (token (.inr (q, side)) + w) =
        outside amp (token (.inr (q, side)) + a) := by
      classical
      ext x
      cases x with
      | inl x => simp only [outside, Finsupp.filter_apply, show Sum.inl x ∈ Set.range (amp (r := r) (Q := Q)) from ⟨x, rfl⟩, not_true_eq_false, ↓reduceIte]
      | inr x => simp [outside, ha, Finsupp.add_apply, complementLetter]
    right
    refine ⟨a, hstock, ha, ?_⟩
    rw [← split_word amp z, hs, ← hda, ← port_inside q side, ← ho, port_outside, hoa,
      ← port_outside q side 0 i, split_word]

private theorem port_state_at (t t' : Fin 2) (i : Fin 3) :
    (port (r := r) t i : W r Q) (amp (lowerState r t')) = if t' = t then 1 else 0 := by
  classical
  simp [endpoint, Finsupp.single_apply, lowerState, taggedTop, c, eq_comm]

private theorem port_tag_at (t : Fin 2) (i j : Fin 3) :
    (port (r := r) t i : W r Q) (amp (taggedTop r (c (counterIndex j)))) =
      if j = i then 1 else 0 := by
  classical
  simp [endpoint, Finsupp.single_apply, lowerState, taggedTop, c, eq_comm]

private theorem private_at_amp (q : Q) (side : Bool) (t : Fin 2) (i : Fin 3)
    (x : TaggedAlphabet r) :
    (privatePort q side t i : W r Q) (amp x) = (port t i : W r Q) (amp x) := by
  simp [privatePort]

private theorem port_unique {q q' : Q} {side side' : Bool} {t t' : Fin 2} {i j : Fin 3}
    {w a : W r Q} (hw : Stock w)
    (he : privatePort q side t i + w = privatePort q' side' t' j + a) :
    q = q' ∧ side = side' ∧ t = t' ∧ i = j ∧ w = a := by
  classical
  have hc := force_control (pure_private q side t i hw) (port_at_control t' j _) he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hc)
  have ht : t = t' := by
    by_contra hn
    have hh := congrArg (fun v : W r Q => v (amp (lowerState r t'))) he
    have hz : w (amp (lowerState r t')) = 0 :=
      stock_at hw (by simp) (by simp [complementLetter, lowerState, taggedTop, b])
    simp only [Finsupp.add_apply, private_at_amp, port_state_at, ite_eq_right (Ne.symm hn),
      hz, add_zero] at hh
    simp at hh
    omega
  subst t'
  have hj : i = j := by
    by_contra hn
    have hh := congrArg (fun v : W r Q => v (amp (taggedTop r (c (counterIndex j))))) he
    have hz : w (amp (taggedTop r (c (counterIndex j)))) = 0 :=
      stock_at hw (by simp) (by simp [complementLetter, taggedTop, b, c])
    simp only [Finsupp.add_apply, private_at_amp, port_tag_at, ite_eq_right (Ne.symm hn),
      hz, add_zero] at hh
    simp at hh
    omega
  subst j
  exact ⟨rfl, rfl, rfl, rfl, add_left_cancel he⟩

private theorem amp_at_port {q q' : Q} {side side' : Bool} {i j : Fin 3} {t : Fin 2}
    {w a : W r Q} (hw : Stock w)
    (h : ampWalk (x := privatePort q side 1 i + w) (y := privatePort q' side' t j + a)) :
    q = q' ∧ side = side' ∧ i = j ∧
      ((t = 1 ∧ a = w) ∨ (t = 0 ∧ w = a + Finsupp.single (B i) (exponent r))) := by
  have hz : HasState r (inside amp (privatePort q' side' t j + a)) := by
    refine ⟨t, ?_⟩
    change ((privatePort q' side' t j : W r Q) + a) (amp (lowerState r t)) ≠ 0
    simp only [Finsupp.add_apply, private_at_amp, port_state_at]
    simp
  rcases amp_F_boundary q side i hw h hz with he | ⟨w', hw', hww, he⟩
  · obtain ⟨hq, hs, ht, hi, ha⟩ := port_unique hw he.symm
    exact ⟨hq, hs, hi, Or.inl ⟨ht.symm, ha.symm⟩⟩
  · obtain ⟨hq, hs, ht, hi, rfl⟩ := port_unique hw' he.symm
    exact ⟨hq, hs, hi, Or.inr ⟨ht.symm, hww⟩⟩

private abbrev decode (q : Q) (w : W r Q) : Configuration Q :=
  ⟨q, fun i => w (A i)⟩

private theorem decode_bounded {w : W r Q} (h : Balanced w) (q : Q) :
    Spec.bounded (decode q w) (exponent r) := by
  intro i
  exact Nat.le.intro (h i)

private theorem decode_word {w : W r Q} (hw : Stock w) (hb : Balanced w) (q : Q) :
    configurationWord r (decode q w) = token (.inl q) + w := by
  change token (.inl q) + inventory r _ = _
  rw [inventory_read hw hb]

private theorem decode_inventory (q : Q) (v : Fin 3 → ℕ) :
    decode q (inventory r v) = ⟨q, v⟩ := by
  apply congrArg (Configuration.mk q)
  funext i
  exact inventory_at_A v i

private theorem swap_balanced (i : Fin 3) {x y : Alphabet r Q} {a : W r Q}
    (hx : x = A i ∨ x = B i) (hy : y = A i ∨ y = B i)
    (h : Balanced (letter x + a)) : Balanced (letter y + a) := by
  classical
  intro j
  have hj := h j
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [letter, Finsupp.single_apply, B_inj] at hj ⊢ <;> omega

private inductive Direct [Finite Q] (p : Program Q) :
    Q → Q → Fin 3 → Alphabet r Q → Alphabet r Q → Prop
  | inc {q q' i} : p.instruction q = some (.increment i q') → Direct p q q' i (B i) (A i)
  | dec {q q' i} : p.instruction q = some (.decrement i q') → Direct p q q' i (A i) (B i)
  | pos {q qZero qPos i} : p.instruction q = some (.branch i qZero qPos) →
      Direct p q qPos i (A i) (A i)

private theorem direct_slots [Finite Q] {p : Program Q} {q q' : Q} {i : Fin 3}
    {x y : Alphabet r Q} (h : Direct p q q' i x y) :
    (x = A i ∨ x = B i) ∧ (y = A i ∨ y = B i) := by
  cases h <;> simp

private theorem direct_sound [Finite Q] {p : Program Q} {q q' : Q} {i : Fin 3}
    {x y : Alphabet r Q} (h : Direct p q q' i x y) (a : W r Q)
    (hb : Balanced (letter x + a)) :
    p.Step (some (exponent r)) (decode q (letter x + a)) (decode q' (letter y + a)) := by
  classical
  refine ⟨decode_bounded hb q, ?_⟩
  have countA (j k : Fin 3) : ((letter (A j) : W r Q) + a) (A k) = (if k = j then 1 else 0) + a (A k) := by
    simp [letter, Finsupp.single_apply, eq_comm]
  have countB (j k : Fin 3) : ((letter (B j) : W r Q) + a) (A k) = a (A k) := by
    simp [letter]
  cases h with
  | inc hi =>
    simp only [hi, Spec.canIncrement]
    constructor
    · have hbi := hb i
      change ((letter (B i) : W r Q) + a) (A i) +
        ((letter (B i) : W r Q) + a) (B i) = exponent r at hbi
      rw [countB] at hbi
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hbi
      change ((letter (B i) : W r Q) + a) (A i) < exponent r
      rw [countB]
      omega
    · apply congrArg (Configuration.mk _)
      funext j
      by_cases hj : j = i
      · subst j
        simp [countA, countB, Nat.add_comm]
      · simp [countA, countB, hj]
  | dec hi =>
    simp only [hi]
    constructor
    · change 0 < ((letter (A i) : W r Q) + a) (A i)
      rw [countA, ite_eq_left (show i = i from rfl)]
      omega
    · apply congrArg (Configuration.mk _)
      funext j
      by_cases hj : j = i
      · subst j
        simp [countA, countB]
      · simp [countA, countB, hj]
  | pos hi =>
    simp only [hi]
    right
    refine ⟨?_, True.intro⟩
    change 0 < ((letter (A i) : W r Q) + a) (A i)
    rw [countA, ite_eq_left (show i = i from rfl)]
    omega

private theorem zero_sound [Finite Q] {p : Program Q} {q qZero qPos : Q} {i : Fin 3}
    (h : p.instruction q = some (.branch i qZero qPos))
    {w a : W r Q} (hb : Balanced w) (he : w = a + Finsupp.single (B i) (exponent r)) :
    p.Step (some (exponent r)) (decode q w) (decode qZero w) := by
  refine ⟨decode_bounded hb q, ?_⟩
  simp only [h]
  left
  refine ⟨?_, True.intro⟩
  have hi := hb i
  have hj := congrArg (fun z : W r Q => z (B i)) he
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hj
  change w (A i) = 0
  omega

private theorem take_letter {x : Alphabet r Q} {w : W r Q} (h : 0 < w x) :
    ∃ a, w = letter x + a := by
  obtain ⟨a, ha⟩ := take_power w x h
  exact ⟨a, ha.trans (add_comm _ _)⟩

private theorem rule_step [Finite Q] {p : Program Q} {l k : W r Q}
    (h : (l, k) ∈ programRules r p) (a : W r Q) :
    Word.Step (rules r p) (l + a) (k + a) :=
  step_append.mpr (Or.inr ⟨(l, k), h, a, Or.inl ⟨rfl, rfl⟩⟩)

private theorem amp_in_rules [Finite Q] {p : Program Q} {x y : W r Q}
    (h : ampWalk (x := x) (y := y)) : ReflTransGen (Word.Step (rules r p)) x y := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (step_append.mpr (Or.inl e))

private theorem realize_direct [Finite Q] {p : Program Q} {q q' : Q} {i : Fin 3}
    {x y : Alphabet r Q} (hd : Direct p q q' i x y) {v : Fin 3 → ℕ}
    (hv : ∀ j, v j ≤ exponent r) (hx : 0 < (inventory r v) x) :
    ∃ d : Configuration Q, p.Step (some (exponent r)) ⟨q, v⟩ d ∧
      ReflTransGen (Word.Step (rules r p)) (configurationWord r ⟨q, v⟩) (configurationWord r d) := by
  obtain ⟨a, ha⟩ := take_letter hx
  have hb := inventory_balanced (Q := Q) hv
  rw [ha] at hb
  have hs : Stock a := by
    apply stock_of_add (w := letter x)
    rw [← ha]
    exact inventory_stock v
  have hout : Stock (letter y + a) := stock_add (stock_single ⟨i, (direct_slots hd).2⟩) hs
  refine ⟨decode q' (letter y + a), ?_, ?_⟩
  · have h := direct_sound hd a hb
    rw [← ha, decode_inventory] at h
    exact h
  · have hm : ordinaryRule q q' x y ∈ programRules r p := by
      apply program_rule_mem p q
      cases hd <;> rename_i hi <;> simp [hi, instructionRules]
    apply ReflTransGen.single
    rw [decode_word hout (swap_balanced i (direct_slots hd).1 (direct_slots hd).2 hb)]
    change Word.Step _ (token (.inl q) + inventory r v) _
    rw [ha, ← add_assoc, ← add_assoc]
    exact rule_step hm a

private theorem realize_zero [Finite Q] {p : Program Q} {q qZero qPos : Q} {i : Fin 3}
    (hi : p.instruction q = some (.branch i qZero qPos)) {v : Fin 3 → ℕ} (hz : v i = 0) :
    ReflTransGen (Word.Step (rules r p)) (configurationWord r ⟨q, v⟩)
      (configurationWord r ⟨qZero, v⟩) := by
  let w : W r Q := inventory r v
  have hb : exponent r ≤ w (B i) := by simp [w, hz]
  obtain ⟨a, ha⟩ := take_power w (B i) hb
  have hm : ∀ rule ∈ zeroRules r q qZero i, rule ∈ programRules r p := by
    intro rule h
    apply program_rule_mem p q
    simp [hi, instructionRules, h]
  have first := rule_step (hm _ (by simp [zeroRules])) w
    (l := token (.inl q)) (k := privatePort q false 1 i)
  have cross := rule_step (hm _ (by simp [zeroRules])) a
    (l := privatePort q false 0 i) (k := privatePort q true 0 i)
  have last := rule_step (hm _ (by simp [zeroRules])) w
    (l := privatePort q true 1 i) (k := token (.inl qZero))
  have leftWalk := reverse_walk (amp_power q false i a)
  have rightWalk := amp_power q true i a
  rw [← ha] at leftWalk rightWalk
  exact (ReflTransGen.single first).trans
    (((amp_in_rules leftWalk).tail cross).trans ((amp_in_rules rightWalk).tail last))

private theorem realize_step [Finite Q] {p : Program Q} {r : ℕ} {c d : Configuration Q}
    (h : p.Step (some (exponent r)) c d) :
    ReflTransGen (Word.Step (rules r p)) (configurationWord r c) (configurationWord r d) := by
  obtain ⟨q, v⟩ := c
  rcases h with ⟨hv, hstep⟩
  cases hi : p.instruction q with
  | none => simp [hi] at hstep
  | some instr =>
    have run {q' : Q} {i : Fin 3} {x y : Alphabet r Q}
        (hd : Direct p q q' i x y) (hx : 0 < (inventory r v) x) :
        ReflTransGen (Word.Step (rules r p)) (configurationWord r ⟨q, v⟩) (configurationWord r d) := by
      obtain ⟨d', hs, hw⟩ := realize_direct hd hv hx
      exact p.step_deterministic _ _ _ _ hs ⟨hv, hstep⟩ ▸ hw
    cases instr with
    | increment i q' =>
      simp only [hi, Spec.canIncrement] at hstep
      exact run (.inc hi) (by rw [inventory_at_B]; exact Nat.sub_pos_of_lt hstep.1)
    | decrement i q' =>
      simp only [hi] at hstep
      exact run (.dec hi) (by rw [inventory_at_A]; exact hstep.1)
    | branch i qZero qPos =>
      simp only [hi] at hstep
      rcases hstep with ⟨hz, rfl⟩ | ⟨hp, rfl⟩
      · exact realize_zero hi hz
      · exact run (.pos hi) (by rw [inventory_at_A]; exact hp)

private abbrev Reach [Finite Q] (p : Program Q) (r : ℕ) :=
  ReflTransGen (Undirected p r)

private abbrev sideState (q qZero : Q) (side : Bool) : Q :=
  if side then qZero else q

/-- Each private phase retains an anchor at its own F-port, with the
inventory of the ordinary configuration on that side. -/
private inductive Live [Finite Q] (p : Program Q) (r : ℕ) (start : Configuration Q) :
    W r Q → Prop
  | ordinary (q : Q) (w : W r Q) :
      Stock w → Balanced w → Reach p r start (decode q w) →
      Live p r start (token (.inl q) + w)
  | testing (q qZero qPos : Q) (i : Fin 3) (side : Bool) (w z : W r Q) :
      p.instruction q = some (.branch i qZero qPos) →
      Stock w → Balanced w → Reach p r start (decode (sideState q qZero side) w) →
      ampWalk (x := privatePort q side 1 i + w) (y := z) → Live p r start z

private theorem Live.amp [Finite Q] {p : Program Q} {start : Configuration Q}
    {x y : W r Q} (h : Live p r start x) (e : Word.Step (amplifierRules r Q) x y) :
    Live p r start y := by
  cases h with
  | ordinary q w hw _ _ => exact (amp_blocked (.inl q) hw e).elim
  | testing q qZero qPos i side w z hi hw hb hr hp =>
    exact .testing q qZero qPos i side w y hi hw hb hr (hp.tail e)

private theorem Live.at_ordinary [Finite Q] {p : Program Q} {start : Configuration Q}
    {q : Q} {w : W r Q} (h : Live p r start (token (.inl q) + w)) :
    Stock w ∧ Balanced w ∧ Reach p r start (decode q w) := by
  generalize he : token (.inl q) + w = z at h
  cases h with
  | ordinary q' w' hw hb hr =>
    have hc := force_control (t := .inl q) (a := w) (pure_control (.inl q') hw)
      (show (0 : W r Q) _ = 0 from rfl)
      (by rw [add_zero]; exact he.symm)
    obtain rfl := Sum.inl.inj hc
    obtain rfl := add_left_cancel he
    exact ⟨hw, hb, hr⟩
  | testing q' qZero qPos i side w' z hi hw hb hr hs =>
    have hp := pure_amplifier (pure_private q' side 1 i hw) hs
    have hc := force_control (t := .inl q) (a := w) hp (show (0 : W r Q) _ = 0 from rfl)
      (by rw [add_zero]; exact he.symm)
    cases hc

private theorem Live.at_private [Finite Q] {p : Program Q} {start : Configuration Q}
    {q qZero qPos : Q} {i : Fin 3} {side : Bool} {t : Fin 2} {a : W r Q}
    (hi : p.instruction q = some (.branch i qZero qPos))
    (h : Live p r start (privatePort q side t i + a)) :
    ∃ w, Stock w ∧ Balanced w ∧ Reach p r start (decode (sideState q qZero side) w) ∧
      ((t = 1 ∧ a = w) ∨ (t = 0 ∧ w = a + Finsupp.single (B i) (exponent r))) := by
  generalize he : privatePort q side t i + a = z at h
  cases h with
  | ordinary q' w hw _ _ =>
    have hc := force_control (pure_control (.inl q') hw) (port_at_control t i (.inr (q, side)))
      he.symm
    cases hc
  | testing q' z0 zPos j side' w z hi' hw hb hr hs =>
    rw [← he] at hs
    obtain ⟨rfl, rfl, rfl, ha⟩ := amp_at_port hw hs
    rw [hi] at hi'
    injection hi' with hInstr
    injection hInstr with _ h0 _
    subst z0
    exact ⟨w, hw, hb, hr, ha⟩

private theorem live_direct_pair [Finite Q] {p : Program Q} {start : Configuration Q}
    {q q' : Q} {i : Fin 3} {x y : Alphabet r Q} (hd : Direct p q q' i x y) (a : W r Q) :
    Live p r start ((ordinaryRule q q' x y).1 + a) ↔
      Live p r start ((ordinaryRule q q' x y).2 + a) := by
  have ⟨hx, hy⟩ := direct_slots hd
  change Live p r start (token (.inl q) + letter x + a) ↔
    Live p r start (token (.inl q') + letter y + a)
  rw [add_assoc, add_assoc]
  constructor
  · intro h
    obtain ⟨hw, hb, hr⟩ := h.at_ordinary
    exact .ordinary q' _ (stock_add (stock_single ⟨i, hy⟩) (stock_of_add hw))
      (swap_balanced i hx hy hb) (hr.tail (Or.inl (direct_sound hd a hb)))
  · intro h
    obtain ⟨hw, hb, hr⟩ := h.at_ordinary
    have hb' := swap_balanced i hy hx hb
    exact .ordinary q _ (stock_add (stock_single ⟨i, hx⟩) (stock_of_add hw))
      hb' (hr.tail (Or.inr (direct_sound hd a hb')))

private theorem live_entry_pair [Finite Q] {p : Program Q} {start : Configuration Q}
    {q qZero qPos : Q} {i : Fin 3} (hi : p.instruction q = some (.branch i qZero qPos))
    (side : Bool) (w : W r Q) :
    Live p r start (token (.inl (sideState q qZero side)) + w) ↔
      Live p r start (privatePort q side 1 i + w) := by
  constructor
  · intro h
    obtain ⟨hw, hb, hr⟩ := h.at_ordinary
    exact .testing q qZero qPos i side w _ hi hw hb hr .refl
  · intro h
    obtain ⟨a, ha, hb, hr, hh⟩ := h.at_private hi
    rcases hh with ⟨_, rfl⟩ | ⟨ht, _⟩
    · exact .ordinary _ _ ha hb hr
    · simp at ht

private theorem live_crossing [Finite Q] {p : Program Q} {start : Configuration Q}
    {q qZero qPos : Q} {i : Fin 3} (hi : p.instruction q = some (.branch i qZero qPos))
    (side : Bool) (a : W r Q) (h : Live p r start (privatePort q side 0 i + a)) :
    Live p r start (privatePort q (!side) 0 i + a) := by
  obtain ⟨w, hw, hb, hr, he⟩ := h.at_private hi
  rcases he with ⟨ht, _⟩ | ⟨_, ha⟩
  · simp at ht
  · have hs := zero_sound hi hb ha
    have hnext : Reach p r start (decode (sideState q qZero (!side)) w) := by
      cases side
      · exact hr.tail (Or.inl hs)
      · exact hr.tail (Or.inr hs)
    have hp := reverse_walk (amp_power q (!side) i a)
    rw [← ha] at hp
    exact .testing q qZero qPos i _ w _ hi hw hb hnext hp

private theorem live_zero_pair [Finite Q] {p : Program Q} {start : Configuration Q}
    {q qZero qPos : Q} {i : Fin 3} (hi : p.instruction q = some (.branch i qZero qPos))
    {rule : W r Q × W r Q} (hm : rule ∈ zeroRules r q qZero i) (a : W r Q) :
    Live p r start (rule.1 + a) ↔ Live p r start (rule.2 + a) := by
  simp only [zeroRules, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact live_entry_pair hi false a
  · exact ⟨live_crossing hi false a, live_crossing hi true a⟩
  · exact (live_entry_pair hi true a).symm

private theorem live_program_pair [Finite Q] {p : Program Q} {start : Configuration Q}
    {rule : W r Q × W r Q} (hm : rule ∈ programRules r p) (a : W r Q) :
    Live p r start (rule.1 + a) ↔ Live p r start (rule.2 + a) := by
  obtain ⟨q, hm⟩ := instruction_of_mem p hm
  cases hi : p.instruction q with
  | none => simp [hi, instructionRules] at hm
  | some instr =>
    cases instr with
    | increment i q' =>
      simp only [hi, instructionRules, List.mem_singleton] at hm
      subst rule
      exact live_direct_pair (.inc hi) a
    | decrement i q' =>
      simp only [hi, instructionRules, List.mem_singleton] at hm
      subst rule
      exact live_direct_pair (.dec hi) a
    | branch i qZero qPos =>
      simp only [hi, instructionRules, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact live_direct_pair (.pos hi) a
      · exact live_zero_pair hi hm a

private theorem Live.step [Finite Q] {p : Program Q} {start : Configuration Q}
    {x y : W r Q} (hx : Live p r start x) (h : Word.Step (rules r p) x y) :
    Live p r start y := by
  rcases step_append.mp h with h | ⟨rule, hm, a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hx.amp h
  · exact (live_program_pair hm a).mp hx
  · exact (live_program_pair hm a).mpr hx

theorem ordinaryReachability : OrdinaryReachability.{u} := by
  intro Q _ p r a w ha hw hOrd
  have hInit : Live p r a (configurationWord r a) := by
    apply Live.ordinary
    · exact inventory_stock _
    · exact inventory_balanced ha
    · rw [decode_inventory]
  have hl : Live p r a w := by
    clear hOrd
    have hh := joined_iff_rtc.mp hw
    clear hw
    induction hh with
    | refl => exact hInit
    | tail _ hs ih => exact ih.step hs
  cases hl with
  | ordinary q v hv hb hr =>
    exact ⟨decode q v, decode_bounded hb q, (decode_word hv hb q).symm, hr⟩
  | testing q qZero qPos i side v z hi hv hb hr hs =>
    obtain ⟨k, hk⟩ := hOrd
    have he := pure_amplifier (pure_private q side 1 i hv) hs (.inl k)
    simp at he
    exact (hk he).elim

theorem configurationReachability : ConfigurationReachability.{u} := by
  intro Q _ p r a b ha hb
  constructor
  · intro hj
    have ht : (configurationWord r b) (controlLetter (.inl b.state)) ≠ 0 := by
      have he : configurationWord r b (controlLetter (.inl b.state)) = 1 := by
        change (token (.inl b.state) + inventory r b.counts : W r Q)
          (controlLetter (.inl b.state)) = 1
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          stock_control (inventory_stock _), add_zero]
      rw [he]
      decide
    obtain ⟨d, _, hd, hr⟩ := ordinaryReachability p r a _ ha hj ⟨b.state, ht⟩
    exact configurationWord_injective hd ▸ hr
  · intro h
    apply joined_iff_rtc.mpr
    clear hb ha
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      rcases e with e | e
      · exact ih.trans (realize_step e)
      · exact ih.trans (reverse_walk (realize_step e))

end
end JointGeometry.CounterWords
