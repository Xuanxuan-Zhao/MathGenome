import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorEmbedding
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorCodes
import Mathlib.SetTheory.Ordinal.Principal

namespace PC2D1.FND04.Cantor
open Pack Ordinal

private noncomputable def valOrd (x : ℕ) : Ordinal.{0} :=
  if _h : left x < x ∧ right x < x then
    ω ^ valOrd (left x) + valOrd (right x)
  else 0
termination_by x
decreasing_by all_goals first | exact _h.1 | exact _h.2

private theorem val_zero : valOrd 0 = 0 := by
  rw [valOrd, dite_eq_right (by simp)]

private theorem val_cell (a t : ℕ) :
    valOrd (pack a t) = ω ^ valOrd a + valOrd t := by
  rw [valOrd]
  simp only [(decode a t).1, (decode a t).2, dite_eq_left (bounds a t)]

private theorem val_fold (xs : List ℕ) :
    valOrd (payload xs) = xs.foldr (fun x s => ω ^ valOrd x + s) 0 := by
  induction xs with
  | nil => exact val_zero
  | cons a xs ih =>
    change valOrd (pack a (payload xs)) = ω ^ valOrd a + _
    rw [val_cell, ih]

private theorem forms {x : ℕ} (hx : Term x) : x = 0 ∨ ∃ a t, x = pack a t := by
  obtain ⟨xs,rfl,_⟩ := (terms x).mp hx
  cases xs with
  | nil => exact .inl rfl
  | cons a xs => exact .inr ⟨a,payload xs,rfl⟩

private theorem start {x : ℕ} (hx : Term x) (hne : x ≠ 0) : Lt 0 x := by
  obtain ⟨xs,rfl,_⟩ := (terms x).mp hx
  cases xs with
  | nil => exact (hne rfl).elim
  | cons a xs => exact (lex [] (a :: xs)).mpr .nil

private theorem no_end {x : ℕ} (hx : Term x) : ¬ Lt x 0 := by
  obtain ⟨xs,rfl,_⟩ := (terms x).mp hx
  intro h
  cases (lex xs []).mp h

private def SoundAt (n : ℕ) : Prop :=
  ∀ {x y : ℕ}, x ≤ n → y ≤ n → Term x → Term y → Lt x y → valOrd x < valOrd y

private def SmallAt (n : ℕ) : Prop :=
  ∀ {a t : ℕ}, pack a t ≤ n → Term (pack a t) →
    ∀ β : Ordinal.{0}, valOrd a < β → valOrd (pack a t) < ω ^ β

private theorem small_step {n : ℕ} (hs : SoundAt n) (hb : SmallAt n) :
    SmallAt (n+1) := by
  intro a t hp ht β hβ
  obtain ⟨ha, htail, hsort⟩ := (cell a t).mp ht
  have an := Nat.le_of_lt_succ ((bounds a t).1.trans_le hp)
  have tn := Nat.le_of_lt_succ ((bounds a t).2.trans_le hp)
  rw [val_cell]
  refine isPrincipal_add_omega0_opow β ((opow_lt_opow_iff_right one_lt_omega0).mpr hβ) ?_
  rcases hsort with rfl | hsort
  · rw [val_zero]
    exact opow_pos β omega0_pos
  rcases forms htail with rfl | ⟨b,u,rfl⟩
  · rw [val_zero]
    exact opow_pos β omega0_pos
  rw [(decode b u).1] at hsort
  apply hb tn htail β
  rcases hsort with rfl | hba
  · exact hβ
  exact (hs ((bounds b u).1.le.trans tn) an ((cell b u).mp htail).1 ha hba).trans hβ

private theorem sound_step {n : ℕ} (hs : SoundAt n) (hb : SmallAt (n+1)) :
    SoundAt (n+1) := by
  intro x y hx hy tx ty h
  rcases forms ty with rfl | ⟨b,u,rfl⟩
  · exact (no_end tx h).elim
  rcases forms tx with rfl | ⟨a,t,rfl⟩
  · rw [val_zero, val_cell]
    exact (opow_pos _ omega0_pos).trans_le (le_add_right le_rfl)
  obtain ⟨ha,ht,_⟩ := (cell a t).mp tx
  obtain ⟨hb',hu,_⟩ := (cell b u).mp ty
  rcases (lt_pack a t b u).mp h with hab | ⟨rfl,htu⟩
  · have e := hs (Nat.le_of_lt_succ ((bounds a t).1.trans_le hx))
      (Nat.le_of_lt_succ ((bounds b u).1.trans_le hy)) ha hb' hab
    rw [val_cell b u]
    exact (hb hx tx _ e).trans_le (le_add_right le_rfl)
  · rw [val_cell, val_cell]
    exact add_lt_add_right (hs (Nat.le_of_lt_succ ((bounds a t).2.trans_le hx))
      (Nat.le_of_lt_succ ((bounds a u).2.trans_le hy)) ht hu htu) _

private theorem estimates (n : ℕ) : SoundAt n ∧ SmallAt n := by
  induction n with
  | zero =>
    constructor
    · intro x y _ hy tx _ h
      rw [Nat.eq_zero_of_le_zero hy] at h
      exact (no_end tx h).elim
    · intro a t hp
      exact (Nat.not_lt_zero _ ((bounds a t).1.trans_le hp)).elim
  | succ n ih =>
    have hb : SmallAt (n+1) := small_step ih.1 ih.2
    exact ⟨sound_step ih.1 hb, hb⟩

private theorem below (x : ℕ) (hx : Term x) : valOrd x < ε₀ := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases forms hx with rfl | ⟨a,t,rfl⟩
    · rw [val_zero]
      exact epsilon_pos 0
    have ha := ih a (bounds a t).1 ((cell a t).mp hx).1
    have h := (estimates (pack a t)).2 le_rfl hx ε₀ ha
    rwa [omega0_opow_epsilon] at h

private theorem compareAt (n : ℕ) {x y : ℕ} (hx : x < n) (hy : y < n)
    (tx : Term x) (ty : Term y) : Lt x y ∨ x = y ∨ Lt y x := by
  induction n generalizing x y with
  | zero => exact (Nat.not_lt_zero _ hx).elim
  | succ n ih =>
    rcases forms tx with rfl | ⟨a,t,rfl⟩
    · by_cases h : y = 0
      · exact .inr (.inl h.symm)
      exact .inl (start ty h)
    rcases forms ty with rfl | ⟨b,u,rfl⟩
    · exact .inr (.inr (start tx (Nat.ne_of_gt ((Nat.zero_le a).trans_lt (bounds a t).1))))
    obtain ⟨ha,ht,_⟩ := (cell a t).mp tx
    obtain ⟨hb,hu,_⟩ := (cell b u).mp ty
    rw [lt_pack, lt_pack]
    rcases ih ((bounds a t).1.trans_le (Nat.le_of_lt_succ hx))
        ((bounds b u).1.trans_le (Nat.le_of_lt_succ hy)) ha hb with h | rfl | h
    · exact .inl (.inl h)
    · rcases ih ((bounds a t).2.trans_le (Nat.le_of_lt_succ hx))
          ((bounds a u).2.trans_le (Nat.le_of_lt_succ hy)) ht hu with h | rfl | h
      · exact .inl (.inr ⟨rfl,h⟩)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr ⟨rfl,h⟩))
    · exact .inr (.inr (.inl h))

private theorem soundOrd {x y : ℕ} (tx : Term x) (ty : Term y) (h : Lt x y) :
    valOrd x < valOrd y :=
  (estimates (max x y)).1 (le_max_left _ _) (le_max_right _ _) tx ty h

theorem embedding : Spec.embedding := by
  refine ⟨valOrd, fun xs _ => val_fold xs, fun x hx => below x hx, ?_, ?_⟩
  · intro x tx y ty e
    rcases compareAt (x+y+1) (by omega : x < _) (by omega : y < _) tx ty with h | h | h
    · exact ((soundOrd tx ty h).ne e).elim
    · exact h
    · exact ((soundOrd ty tx h).ne e.symm).elim
  · intro x y tx ty
    refine ⟨soundOrd tx ty, fun h => ?_⟩
    rcases compareAt (x+y+1) (by omega : x < _) (by omega : y < _) tx ty with l | rfl | l
    · exact l
    · exact (lt_irrefl _ h).elim
    · exact (h.not_ge (soundOrd ty tx l).le).elim

end PC2D1.FND04.Cantor
