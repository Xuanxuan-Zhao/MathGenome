import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Lightface

namespace PC2D1.FND05.Lightface
open SequenceTrees
noncomputable section
namespace Impl
abbrev Numbers := @Lightface.Numbers
abbrev Reals := @Lightface.Reals
abbrev Relation := @Lightface.Relation
abbrev Base := @Lightface.Base
abbrev oracle := @Lightface.oracle
abbrev address := @Lightface.address
abbrev interleave := @Lightface.interleave
abbrev numbers := @Lightface.numbers
abbrev columns := @Lightface.columns
abbrev graph := @Lightface.graph
abbrev inputOracle := @Lightface.inputOracle
abbrev RecursiveTest := @Lightface.RecursiveTest
abbrev Arithmetic := @Lightface.Arithmetic
abbrev Sigma11 := @Lightface.Sigma11
abbrev Pi11 := @Lightface.Pi11
abbrev Delta11 := @Lightface.Delta11
abbrev EffectivelyOpen := @Lightface.EffectivelyOpen
abbrev WellFoundedTree := @Lightface.WellFoundedTree
abbrev RecursiveTree := @Lightface.RecursiveTree
abbrev rows := @Lightface.rows
abbrev flatten := @Lightface.flatten
abbrev blocks := @Lightface.blocks
abbrev RecursiveFamily := @Lightface.RecursiveFamily
abbrev serialNodes := @Lightface.serialNodes
abbrev parallelNodes := @Lightface.parallelNodes
abbrev sectionNodes := @Lightface.sectionNodes
end Impl

open Primrec in
theorem effective : Expected.effective := by
  exact ⟨nat_add.comp fst (nat_add.comp (nat_mul.comp (fst.comp (snd.comp snd))
    (fst.comp snd)) (snd.comp (snd.comp snd))),
    pair (nat_div.comp (nat_sub.comp fst (fst.comp snd)) (snd.comp snd))
      (nat_mod.comp (nat_sub.comp fst (fst.comp snd)) (snd.comp snd)),
    list_take.comp (nat_mul.comp (nat_div.comp (list_length.comp snd) fst) fst) snd,
    list_append⟩

theorem unpack : Expected.unpack := by
  intro m r a x
  constructor
  · funext j
    simp [numbers, interleave]
  · funext j i
    have hr : 0 < r := Nat.zero_lt_of_lt j.isLt
    simp [columns, address, interleave, hr, Nat.mul_comm i r,
      Nat.mod_eq_of_lt j.isLt, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt]

theorem repack : Expected.repack := by
  intro m r hr y
  funext k
  by_cases hk : k < m
  · simp [interleave, hk, numbers]
  · simp only [interleave, dite_eq_right hk, dite_eq_left hr, columns, address]
    rw [Nat.mul_comm, Nat.div_add_mod, Nat.add_sub_of_le (by omega)]

private theorem init_take {α : Type} (y : Stream α) {n k : ℕ} (h : k ≤ n) :
    (initial y n).take k = initial y k := by
  apply List.ext_getElem
  · simp [initial, h]
  · intro i hi hj
    simp [initial]

private theorem init_prefix {α : Type} (y : Stream α) {n k : ℕ} (h : k ≤ n) :
    List.IsPrefix (initial y k) (initial y n) := by
  rw [← init_take y h]
  exact List.take_prefix _ _

private theorem extend_word {α : Type} [Inhabited α] (s : Word α) :
    initial (fun i => s.getD i default) s.length = s := by
  apply List.ext_getElem
  · simp [initial]
  · intro i hi hj
    simp [initial, List.getD_eq_getElem?_getD]

private theorem flat_init (r : ℕ) (y : Baire) (n : ℕ) :
    flatten (initial (rows (columns 0 r y)) n) = initial y (n*r) := by
  unfold flatten initial
  rw [List.map_ofFn, List.ofFn_mul]
  unfold Function.comp rows columns address
  simp

private theorem block_init (r : ℕ) (y : Baire) (n : ℕ) :
    blocks r (initial y n) = initial (rows (columns 0 r y)) (n/r) := by
  unfold blocks initial
  simp only [List.length_ofFn]
  congr 1
  funext i j
  have h : i.val*r+j.val < n := calc
    _ < (i.val+1)*r := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _
    _ ≤ n/r*r := Nat.mul_le_mul_right _ i.isLt
    _ ≤ n := Nat.div_mul_le_self _ _
  simp [List.getD_eq_getElem?_getD, rows, columns, address, h]

theorem completeRows : Expected.completeRows := by
  intro r s
  generalize hs : s.length = n
  have e := extend_word s
  rw [hs] at e
  rw [← e, block_init, flat_init, init_take _ (Nat.div_mul_le_self _ _)]

private theorem flat_rows {r : ℕ} (x : Reals r) (n : ℕ) :
    flatten (initial (rows x) n) = initial (interleave (m := 0) Fin.elim0 x) (n*r) := by
  rw [← flat_init, (unpack _ x).2]

private theorem block_rows {r : ℕ} (x : Reals r) (n : ℕ) :
    blocks r (initial (interleave (m := 0) Fin.elim0 x) n) = initial (rows x) (n/r) := by
  rw [block_init, (unpack _ x).2]

theorem recoverRows : Expected.recoverRows := by
  intro r hr s
  let x : Reals r := fun j i => s.getD i default j
  have h : initial (rows x) s.length = s := extend_word s
  conv => lhs; rw [← h, flat_rows, block_rows, Nat.mul_div_cancel _ hr]
  exact h

private theorem common {α : Type} [Inhabited α] {s t : Word α} (h : List.IsPrefix s t) :
    ∃ y : Stream α, initial y s.length = s ∧ initial y t.length = t := by
  refine ⟨_, ?_, extend_word t⟩
  rw [← init_take _ h.length_le, extend_word]
  obtain ⟨u,rfl⟩ := h
  simp

theorem serialize : Expected.serialize := by
  intro r hr T
  refine ⟨?_, ?_⟩
  · intro s t h ht
    apply T.property _ (show blocks r t ∈ T.val from ht)
    obtain ⟨y,hs,ht'⟩ := common h
    rw [← hs, ← ht', block_init, block_init]
    exact init_prefix _ (Nat.div_le_div_right h.length_le)
  · intro x
    change (∀ n, blocks r (initial (interleave (m := 0) Fin.elim0 x) n) ∈ T.val) ↔
      ∀ n, initial (rows x) n ∈ T.val
    simp only [block_rows]
    exact ⟨fun h n => by simpa [Nat.mul_div_cancel _ hr] using h (n*r), fun h n => h _⟩

theorem synchronize : Expected.synchronize := by
  intro r hr T
  refine ⟨?_, ?_⟩
  · intro s t h ht
    obtain ⟨u,hu⟩ := h
    apply T.property _ (show flatten t ∈ T.val from ht)
    rw [← hu]
    simp [flatten]
  · intro x
    change (∀ n, flatten (initial (rows x) n) ∈ T.val) ↔
      ∀ n, initial (interleave (m := 0) Fin.elim0 x) n ∈ T.val
    simp only [flat_rows]
    exact ⟨fun h n => T.property (init_prefix _ (Nat.le_mul_of_pos_right n hr)) (h n),
      fun h n => h _⟩

private theorem header_init {m r} (a : Numbers m) (x : Reals r) (n : ℕ) :
    initial (interleave a x) (m+n) =
      List.ofFn a ++ initial (interleave (m := 0) Fin.elim0 x) n := by
  unfold initial
  rw [List.ofFn_add]
  congr 1
  · exact congrArg List.ofFn (unpack a x).1
  · congr 1
    funext i
    simp [interleave, Fin.val_natAdd]

theorem header : Expected.header := by
  intro m r a T
  refine ⟨?_, ?_⟩
  · intro s t h ht
    obtain ⟨u,hu⟩ := h
    apply T.property _ (show List.ofFn a ++ t ∈ T.val from ht)
    change List.IsPrefix (List.ofFn a ++ s) _
    rw [← hu, ← List.append_assoc]
    exact List.prefix_append _ _
  · intro x
    change (∀ n, initial (interleave a x) n ∈ T.val) ↔
      ∀ n, List.ofFn a ++ initial (interleave (m := 0) Fin.elim0 x) n ∈ T.val
    simp only [← header_init]
    exact ⟨fun h n => h _, fun h n => T.property (init_prefix _ (Nat.le_add_left n m)) (h n)⟩

/-- With no real coordinates, use one zero per level to retain the length
of the sequence of empty rows. The mixed presentation has the same zero tail. -/
theorem serializeEmpty (T : SequenceTrees.Tree (Numbers 0)) :
    ∃ S : SequenceTrees.Tree ℕ,
      (∀ s, s ∈ S.val ↔ s = initial (fun _ => 0) s.length ∧
        initial (rows (r := 0) Fin.elim0) s.length ∈ T.val) ∧
      ∀ x : Reals 0, interleave (m := 0) Fin.elim0 x ∈ body S ↔ rows x ∈ body T := by
  let z : Baire := fun _ => 0
  let w : Stream (Numbers 0) := rows Fin.elim0
  let S : Set (Word ℕ) := {s | s = initial z s.length ∧ initial w s.length ∈ T.val}
  have hs : IsTree S := by
    intro s t h ht
    obtain ⟨e,ht'⟩ := ht
    refine ⟨?_, T.property (init_prefix w h.length_le) ht'⟩
    have q := init_take z h.length_le
    rw [← e] at q
    obtain ⟨u,rfl⟩ := h
    simpa using q
  refine ⟨⟨S,hs⟩, fun _ => Iff.rfl, ?_⟩
  intro x
  have e : x = Fin.elim0 := funext fun i => i.elim0
  rw [e]
  have ez : interleave (m := 0) Fin.elim0 (r := 0) Fin.elim0 = z := by
    funext i
    simp [interleave,z]
  rw [ez]
  change (∀ n, initial z n = initial z (initial z n).length ∧
    initial w (initial z n).length ∈ T.val) ↔ ∀ n, initial w n ∈ T.val
  simp [initial]

theorem synchronizeEmpty (T : SequenceTrees.Tree ℕ) :
    ∃ S : SequenceTrees.Tree (Numbers 0),
      (∀ s, s ∈ S.val ↔ initial (fun _ => 0) s.length ∈ T.val) ∧
      ∀ x : Reals 0, rows x ∈ body S ↔ interleave (m := 0) Fin.elim0 x ∈ body T := by
  let z : Baire := fun _ => 0
  let S : Set (Word (Numbers 0)) := {s | initial z s.length ∈ T.val}
  have hs : IsTree S := fun _ _ h ht => T.property (init_prefix z h.length_le) ht
  refine ⟨⟨S,hs⟩, fun _ => Iff.rfl, ?_⟩
  intro x
  change (∀ n, initial z (initial (rows x) n).length ∈ T.val) ↔
    ∀ n, initial (interleave (m := 0) Fin.elim0 x) n ∈ T.val
  simp [initial, interleave, z]

end
end PC2D1.FND05.Lightface
