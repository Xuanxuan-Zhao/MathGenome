import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Pair
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.StringCodes

namespace PC2D1.FND05.StringCodes
open PC2D1.FND04 PairData

theorem pairing : Spec.pairing :=
  ⟨Pair.projections, Pair.reconstruction, Pair.primitive, Pair.recoding, Pair.evaluation⟩

theorem boundedOperations : Spec.boundedOperations :=
  ⟨PRScheme.tuple_iff, PRScheme.bounded, PRScheme.search, PRScheme.least⟩

@[simp] theorem head_cons (a v : ℕ) : head (cons a v) = a := by
  rw [cons, Nat.add_comm, head]
  exact (Pair.projections a v).1

@[simp] theorem tail_cons (a v : ℕ) : tail (cons a v) = v := by
  rw [cons, Nat.add_comm, tail]
  exact (Pair.projections a v).2

theorem tail_lt (u : ℕ) (h : 0 < u) : tail u < u := by
  cases u with
  | zero => omega
  | succ n => exact Nat.lt_succ_of_le (Pair.reconstruction n).2.2

theorem code_surjective : Function.Surjective code := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    cases u with
    | zero => exact ⟨[], rfl⟩
    | succ n =>
      obtain ⟨l, hl⟩ := ih (tail (n+1)) (tail_lt _ (Nat.succ_pos _))
      exact ⟨fstT n :: l, by rw [code, hl, tail, cons, (Pair.reconstruction n).1, Nat.add_comm]⟩

theorem length_le_code (l : List ℕ) : l.length ≤ code l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have h := (Pair.reconstruction (pairT a (code l))).2.2
    rw [(Pair.projections _ _).2] at h
    rw [List.length_cons, code, cons]
    omega

theorem tails_succ (u i : ℕ) : tails u (i+1) = tails (tail u) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg tail ih

@[simp] theorem tails_zero (i : ℕ) : tails 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tails, ih, tail]

theorem empty_suffix (l : List ℕ) (i : ℕ) : tails (code l) i = 0 ↔ l.length ≤ i := by
  induction l generalizing i with
  | nil => simp [code]
  | cons a l ih =>
    cases i with
    | zero => simp [tails, code, cons]
    | succ i => rw [tails_succ, code, tail_cons, ih, List.length_cons, Nat.succ_le_succ_iff]

theorem read_code (l : List ℕ) (i : ℕ) : read (code l) i = l.getD i 0 := by
  unfold read
  induction l generalizing i with
  | nil => simp [code, head, List.getD_eq_getElem?_getD]
  | cons a l ih =>
    cases i with
    | zero => exact head_cons _ _
    | succ i =>
      rw [tails_succ, code, tail_cons, ih]
      simp [List.getD_eq_getElem?_getD]

private def emptyTest (u i : ℕ) := decide (tails u i = 0)

private theorem first_empty (l : List ℕ) :
    PRScheme.first Nat.succ emptyTest (code l) = l.length := by
  obtain ⟨h, ok, prev, _⟩ := PRScheme.least Nat.succ emptyTest (code l)
  have upper := length_le_code l
  have le : PRScheme.first Nat.succ emptyTest (code l) ≤ l.length := by
    by_contra! ht
    have e := prev _ ht
    simp [emptyTest, empty_suffix] at e
  have e := ok (by omega)
  simp only [emptyTest, decide_eq_true_eq, empty_suffix] at e
  exact le_antisymm le e

@[simp] theorem length_code (l : List ℕ) : length (code l) = l.length := by
  have eq : (fun i => tails (code l) i == 0) = emptyTest (code l) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [emptyTest]
  unfold length
  rw [eq, List.find?_eq_getElem?_findIdx]
  change (List.range (code l + 1))[PRScheme.first Nat.succ emptyTest (code l)]?.getD _ = _
  rw [first_empty, List.getElem?_range (Nat.lt_succ_of_le (length_le_code l))]
  rfl

@[simp] theorem decode_code (l : List ℕ) : decode (code l) = l := by
  rw [decode, length_code]
  apply List.ext_getElem (by simp)
  intro i h hi
  simp [read_code, List.getD_eq_getElem?_getD, hi]

@[simp] theorem code_decode (u : ℕ) : code (decode u) = u := by
  obtain ⟨l, rfl⟩ := code_surjective u
  rw [decode_code]

theorem inverse : Spec.inverse := ⟨decode_code, code_decode⟩

theorem access : Spec.access := by
  refine ⟨length_code, read_code, ?_, ?_, tail_lt⟩
  · intro u
    obtain ⟨l, rfl⟩ := code_surjective u
    rw [length_code]
    exact length_le_code l
  · intro u i h
    obtain ⟨l, rfl⟩ := code_surjective u
    rw [length_code] at h
    rw [read, (empty_suffix l i).2 h, head]

theorem edits : Spec.edits := by
  refine ⟨?_, ?_, ?_⟩
  · intro l i a
    rw [replace, length_code, decode_code]
    split
    · rfl
    · next h => rw [List.set_eq_of_length_le (Nat.le_of_not_lt h)]
  · intro u i a h
    rw [replace, ite_eq_right (Nat.not_lt.mpr h)]
  · intro l r
    rw [concat, decode_code, decode_code]

theorem cons_pr : Primrec₂ cons :=
  (Primrec.nat_add.comp (.const 1) (Pair.pairT_pr.comp .fst .snd)).to₂

theorem code_pr : Primrec code := by
  have h : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => cons p.1 p.2) :=
    (cons_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  apply (Primrec.list_foldr .id (.const 0) h).of_eq
  intro l
  change l.foldr cons 0 = code l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, code]

theorem head_pr : Primrec head :=
  (Primrec.nat_casesOn₁ 0 Pair.fstT_pr).of_eq fun n => by cases n <;> rfl

theorem tail_pr : Primrec tail :=
  (Primrec.nat_casesOn₁ 0 Pair.sndT_pr).of_eq fun n => by cases n <;> rfl

theorem tails_pr : Primrec₂ tails := by
  have h : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => tail p.2) :=
    (tail_pr.comp (Primrec.snd.comp .snd)).to₂
  apply (Primrec.nat_rec .id h).of_eq
  intro u i
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg tail ih

theorem read_pr : Primrec₂ read :=
  (head_pr.comp (tails_pr.comp .fst .snd)).to₂

theorem length_pr : Primrec length := by
  have h : Primrec₂ emptyTest :=
    (Primrec.eq.decide.comp (tails_pr.comp .fst .snd) (.const 0)).to₂
  apply (PRScheme.search Primrec.succ h).of_eq
  intro u
  obtain ⟨l, rfl⟩ := code_surjective u
  rw [first_empty, length_code]

theorem decode_pr : Primrec decode :=
  Primrec.list_map (Primrec.list_range.comp length_pr) read_pr

theorem replace_pr : Primrec₂ (fun u (p : ℕ × ℕ) => replace u p.1 p.2) :=
  (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp .snd) (length_pr.comp .fst))
    (code_pr.comp (Primrec.list_set.comp (decode_pr.comp .fst) .snd)) .fst).to₂

theorem concat_pr : Primrec₂ concat :=
  (code_pr.comp (Primrec.list_append.comp (decode_pr.comp .fst) (decode_pr.comp .snd))).to₂

theorem stringPR : Spec.stringPR :=
  ⟨cons_pr, code_pr, head_pr, tail_pr, tails_pr, read_pr, length_pr, decode_pr,
    replace_pr, concat_pr⟩

theorem tabulation : Spec.tabulation := by
  intro α inst b f hb hf
  exact code_pr.comp (Primrec.list_map (Primrec.list_range.comp hb) hf)

end PC2D1.FND05.StringCodes
