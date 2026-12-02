import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.UnaryStackPrograms
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.EqualityWordSemantics
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.EqualityClassMachine
import Mathlib.Tactic.Linarith

namespace TopicsUA.CSP.EqualityClassMachine

open StackProgram EqualityClassMachineSpec
open scoped StackProgram
open EqualityWordSemantics (readMany_cons readMany_length readEdge_bounds readPrefix_bounds
  relabel_length relabel_bound labels_length labels_bound representatives_bounds)
open TimeModelSpec (unary)

abbrev classStage : Program := EqualityClassMachineSpec.classStage

private theorem buildTable_exec (n : Nat) (s : Memory)
    (hv : s varCount = List.replicate n true) (hn : s numeral = []) (hb : s copyBuffer = []) :
    ExecutesWithin buildTable s
      (Function.update (Function.update s varCount []) table
        (numerals (List.range n) ++ s table))
      (7 * n * n + 6 * n + 1) := by
  induction n generalizing s with
  | zero =>
    have htest : (Test.nonempty varCount).run s = false := by
      simp [Test.run, Test.reg, Test.accept, hv]
    have hv' : s varCount = [] := hv
    have hs : Function.update s varCount [] = s := by rw [← hv', Function.update_eq_self]
    rw [hs]
    simp only [numerals, List.range_zero, List.flatMap_nil, List.nil_append, Function.update_eq_self,
      Nat.mul_zero, Nat.zero_add]
    exact (Executes.done htest).within
  | succ n ih =>
    let v := List.replicate n true
    let t := Function.update s varCount v
    let u := Function.update t numeral v
    let w := Function.update t table (TimeModelSpec.unary n ++ s table)
    have htbuffer : t copyBuffer = [] := by simpa [t, Function.update_of_ne (by decide : copyBuffer ≠ varCount)] using hb
    have htvar : t varCount = v := by simp [t]
    have htnum : t numeral = [] := by simpa [t, Function.update_of_ne (by decide : numeral ≠ varCount)] using hn
    have hunum : u numeral = v := by simp [u]
    have htest : (Test.nonempty varCount).run s = true := by
      simp [Test.run, Test.reg, Test.accept, hv, List.replicate_succ]
    have pop : Executes (popBit varCount) s t 1 := by
      simpa only [t, v, Operation.run, hv, List.replicate_succ, List.tail_cons] using
        (Executes.operation (.pop varCount) s)
    have cp : Executes (copy varCount numeral) t u (5 * n + 2) := by
      simpa only [copy, u, htvar, htnum, List.append_nil, v, List.length_replicate] using
        copyOnto_exec (by decide : varCount ≠ numeral) (by decide : varCount ≠ copyBuffer)
          (by decide : numeral ≠ copyBuffer) t htbuffer
    have put : Executes (pushUnary numeral table) u w (2 * n + 2) := by
      have r := pushUnary_exec (by decide : numeral ≠ table) u n hunum
      have htable : u table = s table := by
        simp [u, t, Function.update_of_ne (by decide : table ≠ numeral),
          Function.update_of_ne (by decide : table ≠ varCount)]
      have hrestore : Function.update u numeral [] = t := by
        simp only [u, Function.update_idem, ← htnum, Function.update_eq_self]
      rw [hrestore, htable] at r
      exact r
    have hwcnt : w varCount = v := by
      simpa only [w, Function.update_of_ne (by decide : varCount ≠ table)] using htvar
    have hwnum : w numeral = [] := by
      simpa only [w, Function.update_of_ne (by decide : numeral ≠ table)] using htnum
    have hwbuf : w copyBuffer = [] := by
      simpa only [w, Function.update_of_ne (by decide : copyBuffer ≠ table)] using htbuffer
    obtain ⟨cost, hc, finish⟩ := ih w hwcnt hwnum hwbuf
    let body := popBit varCount ;;ₛ copy varCount numeral ;;ₛ pushUnary numeral table
    change Executes (Program.loop (.nonempty varCount) body) _ _ _ at finish
    have run := Executes.next htest (pop.seq (cp.seq put)) finish
    have hend :
        Function.update (Function.update w varCount []) table (numerals (List.range n) ++ w table) =
          Function.update (Function.update s varCount []) table (numerals (List.range (n + 1)) ++ s table) := by
      rw [List.range_succ]
      simp only [w, t, Function.update_self, numerals, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      rw [Function.update_comm (by decide : table ≠ varCount), Function.update_idem,
        Function.update_idem]
    rw [hend] at run
    refine ⟨_, ?_, run⟩
    rw [Nat.mul_succ 7 n, Nat.mul_succ (7 * n + 7) n, Nat.add_mul, Nat.mul_succ 6 n]
    omega


private theorem compareCopies_exec (s : Memory) (x y : Nat)
    (hx : s rightLabel = List.replicate x true) (hy : s numeral = List.replicate y true)
    (hp : s preservedCopy = []) (hq : s soughtCopy = []) (hm : s mismatch = [])
    (hb : s copyBuffer = []) (hs : s skip = []) :
    ExecutesWithin compareCopies s
      (Function.update s mismatch (if x = y then [] else [true])) (9 * x + 7 * y + 10) := by
  let t := Function.update s preservedCopy (List.replicate y true)
  let w := Function.update t soughtCopy (List.replicate x true)
  have ht (k : Register) (hk : k ≠ preservedCopy) : t k = s k := Function.update_of_ne hk _ _
  have hw (k : Register) (hk : k ≠ soughtCopy) : w k = t k := Function.update_of_ne hk _ _
  have r₁ : Executes (copy numeral preservedCopy) s t (5 * y + 2) := by
    simpa only [copy, t, hx, hy, hp, List.length_replicate, List.append_nil] using
      copyOnto_exec (by decide : numeral ≠ preservedCopy) (by decide : numeral ≠ copyBuffer)
        (by decide : preservedCopy ≠ copyBuffer) s hb
  have r₂ : Executes (copy rightLabel soughtCopy) t w (5 * x + 2) := by
    simpa only [copy, w, ht rightLabel (by decide), ht soughtCopy (by decide), hx, hq,
      List.length_replicate, List.append_nil] using
      copyOnto_exec (by decide : rightLabel ≠ soughtCopy) (by decide : rightLabel ≠ copyBuffer)
        (by decide : soughtCopy ≠ copyBuffer) t ((ht copyBuffer (by decide)).trans hb)
  have r₃ := compare_exec (by decide : soughtCopy ≠ preservedCopy)
    (by decide : soughtCopy ≠ mismatch) (by decide : preservedCopy ≠ mismatch)
    (by decide : preservedCopy ≠ skip) (by decide : soughtCopy ≠ skip) w x y
    (Function.update_self ..) ((hw preservedCopy (by decide)).trans (Function.update_self ..))
    ((hw mismatch (by decide)).trans ((ht mismatch (by decide)).trans hm))
    ((hw skip (by decide)).trans ((ht skip (by decide)).trans hs))
  have hrestore : Function.update (Function.update w soughtCopy []) preservedCopy [] = s := by
    simp only [w, Function.update_idem, update_empty t soughtCopy ((ht soughtCopy (by decide)).trans hq),
      t, update_empty s preservedCopy hp]
  rw [hrestore] at r₃
  exact (r₁.within.seq (r₂.within.seq r₃)).weaken (by omega)

private theorem selectLabel_exec (s : Memory) (x y z : Nat)
    (hx : s leftLabel = List.replicate x true) (hz : s numeral = List.replicate z true)
    (hm : s mismatch = if y = z then [] else [true]) (hb : s copyBuffer = []) :
    ExecutesWithin selectLabel s (Function.update (Function.update s mismatch []) numeral
      (List.replicate (if z = y then x else z) true)) (5 * x + 2 * z + 4) := by
  by_cases h : y = z
  · have hempty : s mismatch = [] := by simp only [hm, ite_eq_left h]
    have ht : (Test.empty mismatch).run s = true := by
      simp [Test.run, Test.reg, Test.accept, hempty]
    let t := Function.update s numeral []
    have eq (k : Register) (hk : k ≠ numeral) : t k = s k := Function.update_of_ne hk _ _
    have r₁ : Executes (clear numeral) s t (2 * z + 1) := by
      simpa only [t, hz, List.length_replicate] using clear_exec numeral s
    have r₂ : Executes (copy leftLabel numeral) t (Function.update s numeral (List.replicate x true))
        (5 * x + 2) := by
      have he : t numeral = [] := Function.update_self ..
      simpa only [copy, eq leftLabel (by decide), hx, he, List.length_replicate, List.append_nil,
        t, Function.update_idem] using copyOnto_exec (by decide : leftLabel ≠ numeral)
        (by decide : leftLabel ≠ copyBuffer) (by decide : numeral ≠ copyBuffer) t
        ((eq copyBuffer (by decide)).trans hb)
    have r : ExecutesWithin selectLabel s _ (1 + ((2 * z + 1) + (5 * x + 2))) :=
      ExecutesWithin.yes ht (r₁.seq r₂).within
    simp only [ite_eq_left h.symm, update_empty s mismatch hempty]
    exact r.weaken (by omega)
  · have hflag : s mismatch = [true] := by simp only [hm, ite_eq_right h]
    have ht : (Test.empty mismatch).run s = false := by
      simp [Test.run, Test.reg, Test.accept, hflag]
    have r := clear_exec mismatch s
    rw [hflag] at r
    have r' : ExecutesWithin selectLabel s (Function.update s mismatch []) (1 + 3) :=
      ExecutesWithin.no ht r.within
    have he : Function.update s mismatch [] numeral = List.replicate z true :=
      (Function.update_of_ne (by decide : numeral ≠ mismatch) _ _).trans hz
    simp only [ite_eq_right (Ne.symm h), ← he, Function.update_eq_self]
    exact r'.weaken (by omega)

private theorem rewriteLabel_exec (s : Memory) (x y z : Nat) (rest : Word)
    (ht : s table = TimeModelSpec.unary z ++ rest)
    (hx : s leftLabel = List.replicate x true) (hy : s rightLabel = List.replicate y true)
    (hn : s numeral = []) (hp : s preservedCopy = []) (hq : s soughtCopy = [])
    (hm : s mismatch = []) (hb : s copyBuffer = []) (hs : s skip = []) :
    ExecutesWithin rewriteLabel s
      (Function.update (Function.update s table rest) reverseTable
        (TimeModelSpec.unary (if z = y then x else z) ++ s reverseTable))
      (7 * x + 9 * y + 13 * z + 18) := by
  let t := Function.update s table rest
  let r := Function.update t numeral (List.replicate z true)
  have r₁ : Executes (readUnary table numeral) s r (2 * z + 2) := by
    simpa only [t, r, hn, List.append_nil] using readUnary_exec (by decide : table ≠ numeral) s z rest ht
  have eq (k : Register) (hk : k ≠ table) : t k = s k := Function.update_of_ne hk _ _
  have eq' (k : Register) (hk : k ≠ table) (hk' : k ≠ numeral) : r k = s k :=
    (Function.update_of_ne hk' _ _).trans (eq k hk)
  have rn : r numeral = List.replicate z true := Function.update_self ..
  have r₂ := compareCopies_exec r y z ((eq' rightLabel (by decide) (by decide)).trans hy) rn
    ((eq' preservedCopy (by decide) (by decide)).trans hp) ((eq' soughtCopy (by decide) (by decide)).trans hq)
    ((eq' mismatch (by decide) (by decide)).trans hm) ((eq' copyBuffer (by decide) (by decide)).trans hb)
    ((eq' skip (by decide) (by decide)).trans hs)
  let f := if z = y then x else z
  let q := Function.update r mismatch (if y = z then [] else [true])
  let w := Function.update t numeral (List.replicate f true)
  have eq'' (k : Register) (h₁ : k ≠ table) (h₂ : k ≠ numeral) (h₃ : k ≠ mismatch) :
      q k = s k := (Function.update_of_ne h₃ _ _).trans (eq' k h₁ h₂)
  have r₃ := selectLabel_exec q x y z ((eq'' leftLabel (by decide) (by decide) (by decide)).trans hx)
    ((Function.update_of_ne (by decide : numeral ≠ mismatch) _ _).trans rn)
    (Function.update_self ..) ((eq'' copyBuffer (by decide) (by decide) (by decide)).trans hb)
  have he : Function.update (Function.update q mismatch []) numeral (List.replicate f true) = w := by
    simp only [q, Function.update_idem, update_empty r mismatch ((eq' mismatch (by decide) (by decide)).trans hm),
      r, w]
  change ExecutesWithin selectLabel q (Function.update (Function.update q mismatch []) numeral
    (List.replicate f true)) _ at r₃
  rw [he] at r₃
  have r₄ := pushUnary_exec (by decide : numeral ≠ reverseTable) w f (Function.update_self ..)
  have hw : Function.update w numeral [] = t := by
    simp only [w, Function.update_idem, update_empty t numeral ((eq numeral (by decide)).trans hn)]
  have hw' : w reverseTable = s reverseTable :=
    (Function.update_of_ne (by decide : reverseTable ≠ numeral) _ _).trans (eq reverseTable (by decide))
  rw [hw, hw'] at r₄
  have hcost : f ≤ x + z := by
    dsimp [f]
    split <;> omega
  exact (r₁.within.seq (r₂.seq (r₃.seq r₄.within))).weaken (by omega)


private theorem rewriteTable_exec (s : Memory) (xs : List Nat) (x y B : Nat)
    (hp : ∀ n ∈ xs, n ≤ B) (ht : s table = numerals xs)
    (hx : s leftLabel = List.replicate x true) (hy : s rightLabel = List.replicate y true)
    (hs : ∀ k ∈ [numeral, preservedCopy, soughtCopy, mismatch, copyBuffer, skip], s k = []) :
    ExecutesWithin rewriteTable s
      (Function.update (Function.update s table []) reverseTable
        (numerals (xs.map (fun z => if z = y then x else z)).reverse ++ s reverseTable))
      ((7 * x + 9 * y + 13 * B + 19) * xs.length + 1) := by
  induction xs generalizing s with
  | nil =>
    have ht' : s table = [] := ht
    have hstop : (Test.nonempty table).run s = false := by
      simp [Test.run, Test.reg, Test.accept, ht']
    simp only [update_empty s table ht', List.map_nil, List.reverse_nil, numerals,
      List.flatMap_nil, List.nil_append, Function.update_eq_self, List.length_nil, Nat.mul_zero, Nat.zero_add]
    exact (Executes.done (p := rewriteLabel) hstop).within
  | cons z xs ih =>
    let f := fun z => if z = y then x else z
    let t := Function.update (Function.update s table (numerals xs)) reverseTable
      (TimeModelSpec.unary (f z) ++ s reverseTable)
    have step : ExecutesWithin rewriteLabel s t (7 * x + 9 * y + 13 * z + 18) :=
      rewriteLabel_exec s x y z (numerals xs) ht hx hy (hs _ (by decide)) (hs _ (by decide))
        (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide))
    have eq (k : Register) (h₁ : k ≠ table) (h₂ : k ≠ reverseTable) : t k = s k :=
      (Function.update_of_ne h₂ _ _).trans (Function.update_of_ne h₁ _ _)
    have ht' : t table = numerals xs := by
      simp [t, Function.update_of_ne (by decide : table ≠ reverseTable)]
    have htgt : t reverseTable = TimeModelSpec.unary (f z) ++ s reverseTable := Function.update_self ..
    have hscratch (k : Register) (hk : k ∈ [numeral, preservedCopy, soughtCopy, mismatch, copyBuffer, skip]) :
        t k = [] := by
      have hne₁ : k ≠ table := fun e => (by decide : table ∉ [numeral, preservedCopy, soughtCopy,
        mismatch, copyBuffer, skip]) (e ▸ hk)
      have hne₂ : k ≠ reverseTable := fun e => (by decide : reverseTable ∉ [numeral, preservedCopy,
        soughtCopy, mismatch, copyBuffer, skip]) (e ▸ hk)
      exact (eq k hne₁ hne₂).trans (hs k hk)
    have tail := ih t (fun n hn => hp n (List.mem_cons_of_mem _ hn)) ht'
      ((eq leftLabel (by decide) (by decide)).trans hx)
      ((eq rightLabel (by decide) (by decide)).trans hy) hscratch
    change ExecutesWithin (.loop (.nonempty table) rewriteLabel) _ _ _ at tail
    have hstart : (Test.nonempty table).run s = true := by
      simp [Test.run, Test.reg, Test.accept, ht, numerals_cons, TimeModelSpec.unary]
    have run := ExecutesWithin.next hstart step tail
    have hf :
        Function.update (Function.update t table []) reverseTable
          (numerals (xs.map f).reverse ++ t reverseTable) =
        Function.update (Function.update s table []) reverseTable
          (numerals (((z :: xs).map f).reverse) ++ s reverseTable) := by
      rw [htgt, List.map_cons, List.reverse_cons, numerals_append]
      simp only [numerals, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, t]
      rw [Function.update_comm (by decide : reverseTable ≠ table), Function.update_idem,
        Function.update_idem]
    change ExecutesWithin _ _ (Function.update (Function.update t table []) reverseTable
      (numerals (xs.map f).reverse ++ t reverseTable)) _ at run
    rw [hf] at run
    refine run.weaken ?_
    have hz := hp z List.mem_cons_self
    simp only [List.length_cons, Nat.mul_succ]
    omega

private theorem relabelTable_exec (s : Memory) (xs : List Nat) (x y B : Nat)
    (hp : ∀ n ∈ xs, n ≤ B) (hB : x ≤ B) (ht : s table = numerals xs)
    (hx : s leftLabel = List.replicate x true) (hy : s rightLabel = List.replicate y true)
    (he : s reverseTable = [])
    (hs : ∀ k ∈ [numeral, preservedCopy, soughtCopy, mismatch, copyBuffer, skip], s k = []) :
    ExecutesWithin relabelTable s
      (Function.update s table (numerals (xs.map (fun z => if z = y then x else z))))
      ((7 * x + 9 * y + 17 * B + 24) * xs.length + 2) := by
  let ys := xs.map (fun z => if z = y then x else z)
  let t := Function.update (Function.update s table []) reverseTable (numerals ys.reverse)
  have r : ExecutesWithin rewriteTable s t ((7 * x + 9 * y + 13 * B + 19) * xs.length + 1) := by
    simpa only [t, ys, he, List.append_nil] using rewriteTable_exec s xs x y B hp ht hx hy hs
  have ht' : t reverseTable = numerals ys.reverse := Function.update_self ..
  have hnum : t numeral = [] := by
    simpa only [t, Function.update_of_ne (by decide : numeral ≠ reverseTable),
      Function.update_of_ne (by decide : numeral ≠ table)] using hs numeral (by decide)
  have r' := reverseNumerals_exec (by decide : reverseTable ≠ table)
    (by decide : reverseTable ≠ numeral) (by decide : table ≠ numeral) t ys.reverse ht' hnum
  have he' : t table = [] := by simp [t, Function.update_of_ne (by decide : table ≠ reverseTable)]
  have hmem : Function.update t reverseTable [] = Function.update s table [] := by
    simp only [t, Function.update_idem]
    rw [Function.update_comm (by decide : table ≠ reverseTable), update_empty s reverseTable he]
  rw [hmem, Function.update_idem, he', List.append_nil, List.reverse_reverse,
    List.length_reverse, show ys.length = xs.length from List.length_map _] at r'
  have hh (i : Nat) (hi : i ∈ ys.reverse) : i ≤ B := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hi)
    split
    · exact hB
    · exact hp z hz
  have hsize := numerals_length_le ys.reverse B hh
  rw [List.length_reverse, show ys.length = xs.length from List.length_map _] at hsize
  have hmul := Nat.mul_le_mul_left 4 hsize
  simp only [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.add_mul] at hmul
  exact (r.seq r'.within).weaken (by
    rw [show 17 * B = 13 * B + 4 * B by omega]
    simp only [Nat.add_mul]
    omega)

private theorem lookup_le {xs : List Nat} {B : Nat} (h : ∀ n ∈ xs, n ≤ B) (i : Nat) :
    xs[i]?.getD 0 ≤ B := by
  cases e : xs[i]? with
  | none => simp
  | some n => exact h n (List.mem_of_getElem? e)

private def endpoints (es : List (Nat × Nat)) : List Nat :=
  es.flatMap (fun p => [p.1, p.2])

private theorem mergeLabels_exec (s : Memory) (p : Nat × Nat) (rest : Word)
    (xs : List Nat) (B : Nat)
    (he : s edges = TimeModelSpec.unary p.1 ++ (TimeModelSpec.unary p.2 ++ rest))
    (ht : s table = numerals xs) (hp : ∀ z ∈ xs, z ≤ B)
    (h₁ : p.1 ≤ B) (h₂ : p.2 ≤ B) (hs : emptyOutside s [source, edges, table]) :
    ExecutesWithin mergeLabels s
      (Function.update (Function.update s edges rest) table (numerals (EqualityWordSemanticsSpec.relabel xs p)))
      ((60 * (B + 1)) * xs.length + 20 * (B + 1)) := by
  let x := xs[p.1]?.getD 0
  let y := xs[p.2]?.getD 0
  let t := Function.update (Function.update s edges (TimeModelSpec.unary p.2 ++ rest)) leftLabel
    (List.replicate x true)
  have rp : takeNumber (s edges) = (p.1, TimeModelSpec.unary p.2 ++ rest) :=
    he ▸ takeNumber_encode p.1 _
  have r₁ : ExecutesWithin (readLabel edges leftLabel) s t (11 * (numerals xs).length + 6 * p.1 + 8) := by
    simpa only [t, x, hs leftLabel (by decide), List.append_nil] using
      readLabel_exec (dst := leftLabel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        s xs p.1 _ rp ht (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide))
  have et (k : Register) (h₁ : k ≠ edges) (h₂ : k ≠ leftLabel) : t k = s k :=
    (Function.update_of_ne h₂ _ _).trans (Function.update_of_ne h₁ _ _)
  have et' : t edges = TimeModelSpec.unary p.2 ++ rest := by
    simp [t, Function.update_of_ne (by decide : edges ≠ leftLabel)]
  let u := Function.update (Function.update t edges rest) rightLabel (List.replicate y true)
  have rp' : takeNumber (t edges) = (p.2, rest) := et' ▸ takeNumber_encode p.2 _
  have r₂ : ExecutesWithin (readLabel edges rightLabel) t u (11 * (numerals xs).length + 6 * p.2 + 8) := by
    have e : t rightLabel = [] := (et _ (by decide) (by decide)).trans (hs _ (by decide))
    simpa only [u, y, e, List.append_nil] using
      readLabel_exec (dst := rightLabel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        t xs p.2 _ rp' ((et _ (by decide) (by decide)).trans ht)
        ((et _ (by decide) (by decide)).trans (hs _ (by decide)))
        ((et _ (by decide) (by decide)).trans (hs _ (by decide)))
        ((et _ (by decide) (by decide)).trans (hs _ (by decide)))
  have eu (k : Register) (h₁ : k ≠ edges) (h₂ : k ≠ rightLabel) : u k = t k :=
    (Function.update_of_ne h₂ _ _).trans (Function.update_of_ne h₁ _ _)
  have hl : u leftLabel = List.replicate x true := (eu _ (by decide) (by decide)).trans (Function.update_self ..)
  have hr : u rightLabel = List.replicate y true := Function.update_self ..
  have hscratch (k : Register) (hk : k ∈ [numeral, preservedCopy, soughtCopy, mismatch, copyBuffer, skip]) :
      u k = [] := by
    have one (j : Register) (hj : j ∉ [numeral, preservedCopy, soughtCopy, mismatch, copyBuffer, skip]) :
        k ≠ j := fun e => hj (e ▸ hk)
    have hne : k ∉ [source, edges, table] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨one _ (by decide), one _ (by decide), one _ (by decide)⟩
    exact (eu k (one _ (by decide)) (one _ (by decide))).trans
      ((et k (one _ (by decide)) (one _ (by decide))).trans (hs k hne))
  let ys := EqualityWordSemanticsSpec.relabel xs p
  have hx : x ≤ B := lookup_le hp p.1
  have hy : y ≤ B := lookup_le hp p.2
  have r₃ : ExecutesWithin relabelTable u (Function.update u table (numerals ys))
      ((7 * x + 9 * y + 17 * B + 24) * xs.length + 2) :=
    relabelTable_exec u xs x y B hp hx ((eu _ (by decide) (by decide)).trans
      ((et _ (by decide) (by decide)).trans ht)) hl hr
      ((eu _ (by decide) (by decide)).trans ((et _ (by decide) (by decide)).trans (hs _ (by decide))))
      hscratch
  let w := Function.update u table (numerals ys)
  let v := Function.update w leftLabel []
  have wl : w leftLabel = List.replicate x true :=
    (Function.update_of_ne (by decide : leftLabel ≠ table) _ _).trans hl
  have vr : v rightLabel = List.replicate y true := by
    simpa only [v, w, Function.update_of_ne (by decide : rightLabel ≠ leftLabel),
      Function.update_of_ne (by decide : rightLabel ≠ table)] using hr
  have r₄ : Executes (clear leftLabel) w v (2 * x + 1) := by
    simpa only [v, wl, List.length_replicate] using clear_exec leftLabel w
  have r₅ := clear_exec rightLabel v
  have hmem : Function.update v rightLabel [] =
      Function.update (Function.update s edges rest) table (numerals ys) := by
    funext k
    by_cases kt : k = table
    · subst k
      simp [v, w, Function.update_of_ne (by decide : table ≠ leftLabel),
        Function.update_of_ne (by decide : table ≠ rightLabel)]
    by_cases ke : k = edges
    · subst k
      simp [v,w,u,Function.update_of_ne (by decide : edges ≠ leftLabel),
        Function.update_of_ne (by decide : edges ≠ rightLabel),
        Function.update_of_ne (by decide : edges ≠ table)]
    by_cases ka : k = leftLabel
    · subst k
      simp [v, hs leftLabel (by decide), Function.update_of_ne (by decide : leftLabel ≠ rightLabel),
        Function.update_of_ne (by decide : leftLabel ≠ table), Function.update_of_ne (by decide : leftLabel ≠ edges)]
    by_cases kb : k = rightLabel
    · subst k
      simp [hs rightLabel (by decide), Function.update_of_ne (by decide : rightLabel ≠ edges),
        Function.update_of_ne (by decide : rightLabel ≠ table)]
    simp only [v, w, u, t, Function.update_of_ne kt, Function.update_of_ne ke,
      Function.update_of_ne ka, Function.update_of_ne kb]
  rw [vr, List.length_replicate, hmem] at r₅
  have hcost := numerals_length_le xs B hp
  have hmul := Nat.mul_le_mul_left 22 hcost
  have hcoeff := Nat.mul_le_mul_right xs.length (show 7*x + 9*y + 17*B + 24 ≤ 33*B + 24 by omega)
  simp only [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.add_mul] at hmul
  simp only [Nat.add_mul] at hcoeff
  refine (r₁.seq (r₂.seq (r₃.seq (r₄.within.seq r₅.within)))).weaken ?_
  have htotal := Nat.mul_le_mul_right xs.length (show 22 * B + 22 + (33 * B + 24) ≤ 60 * (B + 1) by omega)
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at htotal ⊢
  omega


private theorem mergeAll_exec (s : Memory) (es : List (Nat × Nat)) (xs : List Nat) (B : Nat)
    (he : s edges = numerals (endpoints es)) (ht : s table = numerals xs)
    (hp : ∀ z ∈ xs, z ≤ B) (hi : ∀ p ∈ es, p.1 ≤ B ∧ p.2 ≤ B)
    (hs : emptyOutside s [source, edges, table]) :
    ExecutesWithin mergeAll s
      (Function.update (Function.update s edges []) table (numerals (es.foldl EqualityWordSemanticsSpec.relabel xs)))
      (((60 * (B + 1)) * xs.length + 20 * (B + 1) + 1) * es.length + 1) := by
  induction es generalizing s xs with
  | nil =>
    have he' : s edges = [] := he
    have hf : (Test.nonempty edges).run s = false := by
      simp [Test.run, Test.reg, Test.accept, he']
    simp only [update_empty s edges he', List.foldl_nil, ← ht, Function.update_eq_self,
      List.length_nil, Nat.mul_zero, Nat.zero_add]
    exact (Executes.done (p := mergeLabels) hf).within
  | cons p es ih =>
    let ys := EqualityWordSemanticsSpec.relabel xs p
    let r := numerals (endpoints es)
    let t := Function.update (Function.update s edges r) table (numerals ys)
    have h := hi p List.mem_cons_self
    have he' : s edges = TimeModelSpec.unary p.1 ++ (TimeModelSpec.unary p.2 ++ r) := he
    have one : ExecutesWithin mergeLabels s t _ := mergeLabels_exec s p r xs B he' ht hp h.1 h.2 hs
    have hen : t edges = r := by
      simp [t, Function.update_of_ne (by decide : edges ≠ table)]
    have tEmpty : emptyOutside t [source, edges, table] :=
      (hs.update (by decide : edges ∈ [source, edges, table]) r).update (by decide) _
    have tail := ih t ys hen (Function.update_self ..) (relabel_bound B xs p hp)
      (fun q hq => hi q (List.mem_cons_of_mem _ hq)) tEmpty
    change ExecutesWithin (.loop (.nonempty edges) mergeLabels) _ _ _ at tail
    have hgo : (Test.nonempty edges).run s = true := by
      simp [Test.run, Test.reg, Test.accept, he', TimeModelSpec.unary]
    have run := ExecutesWithin.next hgo one tail
    rw [show ys.length = xs.length from relabel_length xs p] at run
    simp only [List.foldl_cons, List.length_cons]
    rw [Nat.mul_succ ((60 * (B + 1)) * xs.length + 20 * (B + 1) + 1) es.length]
    have hf (w : Word) :
        Function.update (Function.update t edges []) table w =
          Function.update (Function.update s edges []) table w := by
      simp only [t]
      rw [Function.update_comm (by decide : table ≠ edges), Function.update_idem,
        Function.update_idem]
    rw [hf] at run
    exact run.weaken (by omega)

private def insertRepresentative (xs : List Nat) (a : Nat) : List Nat :=
  if a ∈ xs then xs else a :: xs

private def searchBound (B T : Nat) : Nat :=
  (9 * B + 20) * T + 9 * ((B + 1) * T) + 5

private theorem findLabel_bounded {src : Register} (h₁ : src ≠ scanTape) (h₂ : src ≠ copyBuffer)
    (s : Memory) (xs : List Nat) (a B T : Nat)
    (hp : s src = numerals xs) (hkey : s label = List.replicate a true)
    (hclear : ∀ k ∈ [scanTape, scanNumeral, soughtCopy, found, mismatch, copyBuffer, skip], s k = [])
    (ha : a ≤ B) (hx : xs.length ≤ T) (hv : ∀ n ∈ xs, n ≤ B) :
    ExecutesWithin (findLabel src) s
      (Function.update (Function.update s found (if a ∈ xs then [true] else []))
        lookupIndex (List.replicate (xs.idxOf a) true ++ s lookupIndex))
      (searchBound B T) := by
  have e := findLabel_exec src h₁ h₂ s a xs hp (hclear _ (by decide)) hkey
    (hclear _ (by decide)) (hclear _ (by decide)) (hclear _ (by decide))
    (hclear _ (by decide)) (hclear _ (by decide)) (hclear _ (by decide))
  apply e.weaken
  have h1 := Nat.mul_le_mul (show 9*a + 20 ≤ 9*B + 20 by omega) hx
  have h2 := Nat.mul_le_mul_left 9 ((numerals_length_le xs B hv).trans (Nat.mul_le_mul_left _ hx))
  unfold searchBound
  omega

private theorem registerRepresentative_exec (s : Memory) (xs : List Nat) (a : Nat)
    (hr : s representativesTape = numerals xs) (hc : s repCount = List.replicate xs.length true)
    (hl : s label = List.replicate a true) (hf : s found = if a ∈ xs then [true] else []) :
    let ys := insertRepresentative xs a
    ExecutesWithin registerRepresentative s
      (Function.update (Function.update (Function.update (Function.update s label []) found [])
        representativesTape (numerals ys)) repCount (List.replicate ys.length true))
      (2 * a + 4) := by
  by_cases h : a ∈ xs
  · have hf' : s found = [true] := by simp [hf, h]
    have ht : (Test.empty found).run s = false := by
      simp [Test.run, Test.reg, Test.accept, hf']
    let t := Function.update s label []
    let u := Function.update t found []
    have r₁ : Executes (clear label) s t (2 * a + 1) := by
      simpa only [t, hl, List.length_replicate] using clear_exec label s
    have hft : t found = [true] :=
      (Function.update_of_ne (by decide : found ≠ label) _ _).trans hf'
    have r₂ : Executes (popBit found) t u 1 := by
      simpa only [u, Operation.run, hft, List.tail_cons] using (Executes.operation (.pop found) t)
    have er : u representativesTape = numerals xs := by
      simp [u, t, Function.update_of_ne (by decide : representativesTape ≠ label),
        Function.update_of_ne (by decide : representativesTape ≠ found), hr]
    have ec : u repCount = List.replicate xs.length true := by
      simp [u, t, Function.update_of_ne (by decide : repCount ≠ label),
        Function.update_of_ne (by decide : repCount ≠ found), hc]
    have e : ExecutesWithin registerRepresentative s u (1 + ((2 * a + 1) + 1)) :=
      ExecutesWithin.no ht (r₁.seq r₂).within
    simp only [insertRepresentative, ite_eq_left h]
    change ExecutesWithin _ _ (Function.update (Function.update u representativesTape _) repCount _) _
    rw [← er, Function.update_eq_self, ← ec, Function.update_eq_self]
    exact e.weaken (by omega)
  · have hf' : s found = [] := by simp [hf, h]
    have ht : (Test.empty found).run s = true := by
      simp [Test.run, Test.reg, Test.accept, hf']
    let t := Function.update (Function.update s label []) representativesTape (numerals (a :: xs))
    have p : Executes (pushUnary label representativesTape) s t (2 * a + 2) := by
      simpa only [t, hr, numerals_cons] using pushUnary_exec (by decide : label ≠ representativesTape) s a hl
    have ep : t repCount = List.replicate xs.length true := by
      simp [t, Function.update_of_ne (by decide : repCount ≠ label),
        Function.update_of_ne (by decide : repCount ≠ representativesTape), hc]
    have f : Function.update (Function.update s label []) found [] = Function.update s label [] := by
      rw [Function.update_comm (by decide : label ≠ found), update_empty s found hf']
    simp only [insertRepresentative, ite_eq_right h, f]
    change ExecutesWithin _ _ (Function.update t repCount _) _
    rw [List.length_cons, List.replicate_succ, ← ep]
    exact (ExecutesWithin.yes ht (p.seq (.operation (.push repCount true) t)).within).weaken (by omega)



private theorem readField_exec {src dst : Register} (hne : src ≠ dst) (s : Memory)
    (n : Nat) (rest : Word) (h : EqualityWordSemanticsSpec.takeNumber (s src) = (n, rest))
    (hdst : s dst = []) :
    Executes (readUnary src dst) s
      (Function.update (Function.update s src rest) dst (List.replicate n true)) (2 * n + 2) := by
  have e := readUnary_any_exec hne s
  rw [takeNumber_eq_readUnary, ← show EqualityWordSemanticsSpec.takeNumber (s src) =
    (TimeModelSpec.readUnary (s src)).getD ((s src).length, []) from rfl, h] at e
  simpa only [hdst, List.append_nil] using e

private theorem moveField_exec (s : Memory) (n : Nat) (rest : Word)
    (h : EqualityWordSemanticsSpec.takeNumber (s source) = (n, rest)) (hn : s numeral = []) :
    ExecutesWithin (moveNumeral source reverseEdges numeral) s
      (Function.update (Function.update s source rest) reverseEdges (unary n ++ s reverseEdges))
      (4 * n + 4) := by
  let t := Function.update s source rest
  let u := Function.update t numeral (List.replicate n true)
  have hread : Executes (readUnary source numeral) s u (2 * n + 2) :=
    readField_exec (by decide) s n rest h hn
  have hpush := pushUnary_exec (src := numeral) (dst := reverseEdges) (by decide) u n
    (Function.update_self ..)
  have hnum : t numeral = [] := (Function.update_of_ne (by decide) ..).trans hn
  have hf : Function.update u numeral [] = t := by
    simp only [u, Function.update_idem, update_empty t numeral hnum]
  rw [hf] at hpush
  have he : u reverseEdges = s reverseEdges := by
    simp (disch := decide) only [u, t, Function.update_of_ne]
  rw [he] at hpush
  exact (hread.seq hpush).within.weaken (by omega)

private theorem endpoints_length (es : List (Nat × Nat)) :
    (endpoints es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    simp only [endpoints, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons] at ih ⊢
    omega

private theorem endpoints_bound (es : List (Nat × Nat)) (B : Nat)
    (h : ∀ p ∈ es, p.1 ≤ B ∧ p.2 ≤ B) : ∀ n ∈ endpoints es, n ≤ B := by
  intro n hn
  obtain ⟨p, hp, hn⟩ := List.mem_flatMap.mp hn
  rcases h p hp with ⟨hx, hy⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact hx
  · exact hy

open EqualityWordSemanticsSpec (readMany readEdge readPrefix labels representatives)

private theorem reverseEdgeInput_exec (k B : Nat) (s : Memory)
    (hc : s edgeCount = List.replicate k true) (hn : s numeral = [])
    (hw : (s source).length ≤ B) :
    let fields := readMany readEdge k (s source)
    ExecutesWithin reverseEdgeInput s
      (Function.update
        (Function.update (Function.update s edgeCount []) source fields.2) reverseEdges
        (numerals (endpoints fields.1).reverse ++ s reverseEdges))
      ((8 * B + 10) * k + 1) := by
  induction k generalizing s with
  | zero =>
    have hstop : (Test.nonempty edgeCount).run s = false := by
      simp [Test.run, Test.reg, Test.accept, hc]
    simpa only [reverseEdgeInput, readMany, endpoints, List.flatMap_nil, List.reverse_nil, numerals,
      List.nil_append, update_empty s edgeCount hc, Function.update_eq_self,
      Nat.mul_zero, Nat.zero_add] using
      (Executes.done (p := popBit edgeCount ;;ₛ moveNumeral source reverseEdges numeral ;;ₛ
        moveNumeral source reverseEdges numeral) hstop).within
  | succ k ih =>
    let x := EqualityWordSemanticsSpec.takeNumber (s source)
    let y := EqualityWordSemanticsSpec.takeNumber x.2
    let t := Function.update s edgeCount (List.replicate k true)
    let u := Function.update (Function.update t source x.2) reverseEdges
      (unary x.1 ++ s reverseEdges)
    let v := Function.update (Function.update u source y.2) reverseEdges
      (unary y.1 ++ (unary x.1 ++ s reverseEdges))
    have pop : Executes (popBit edgeCount) s t 1 := by
      simpa only [t, Operation.run, hc, List.replicate_succ, List.tail_cons]
        using popBit_exec edgeCount s
    have tx : EqualityWordSemanticsSpec.takeNumber (t source) = x := by
      simp (disch := decide) only [t, x, Function.update_of_ne]
    have ty : EqualityWordSemanticsSpec.takeNumber (u source) = y := by
      simp (disch := decide) only [u, y, Function.update_of_ne, Function.update_self]
    have r₁ : ExecutesWithin (moveNumeral source reverseEdges numeral) t u (4 * x.1 + 4) := by
      simpa (disch := decide) only [u, t, Function.update_of_ne] using
        moveField_exec t x.1 x.2 tx
          (by simpa (disch := decide) only [t, Function.update_of_ne] using hn)
    have r₂ : ExecutesWithin (moveNumeral source reverseEdges numeral) u v (4 * y.1 + 4) := by
      simpa only [v, u, Function.update_self] using
        moveField_exec u y.1 y.2 ty
          (by simpa (disch := decide) only [u, t, Function.update_of_ne] using hn)
    have hread : readEdge (s source) = ((x.1, y.1), y.2) := rfl
    obtain ⟨hlen, hx, hy⟩ := hread ▸ readEdge_bounds B (s source) hw
    change x.1 ≤ B at hx
    change y.1 ≤ B at hy
    have hvsrc : v source = y.2 := by
      simp (disch := decide) only [v, Function.update_of_ne, Function.update_self]
    have hvc : v edgeCount = List.replicate k true := by
      simp (disch := decide) only [v, u, t, Function.update_of_ne, Function.update_self]
    have hvn : v numeral = [] := by
      simpa (disch := decide) only [v, u, t, Function.update_of_ne] using hn
    have tail := ih v hvc hvn (by rwa [hvsrc])
    have hgo : (Test.nonempty edgeCount).run s = true := by
      simp [Test.run, Test.reg, Test.accept, hc, List.replicate_succ]
    have run := ExecutesWithin.next hgo (pop.within.seq (r₁.seq r₂)) tail
    rw [hvsrc] at run
    rw [readMany_cons, hread]
    dsimp only
    let fields := readMany readEdge k y.2
    change ExecutesWithin _ _
      (Function.update (Function.update (Function.update v edgeCount []) source fields.2)
        reverseEdges (numerals (endpoints fields.1).reverse ++ v reverseEdges)) _ at run
    have hf :
        Function.update (Function.update (Function.update v edgeCount []) source fields.2)
          reverseEdges (numerals (endpoints fields.1).reverse ++ v reverseEdges) =
        Function.update (Function.update (Function.update s edgeCount []) source fields.2)
          reverseEdges (numerals (endpoints ((x.1, y.1) :: fields.1)).reverse ++ s reverseEdges) := by
      have he : endpoints ((x.1, y.1) :: fields.1) = x.1 :: y.1 :: endpoints fields.1 := rfl
      rw [he, List.reverse_cons, List.reverse_cons, numerals_append, numerals_append]
      have hword : v reverseEdges = unary y.1 ++ (unary x.1 ++ s reverseEdges) :=
        Function.update_self ..
      rw [hword]
      simp only [numerals, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      funext j
      by_cases he : j = reverseEdges
      · subst j
        simp only [Function.update_self]
      by_cases hs : j = source
      · subst j
        simp (disch := decide) only [Function.update_of_ne, Function.update_self]
      by_cases hc : j = edgeCount
      · subst j
        simp (disch := decide) only [Function.update_of_ne, Function.update_self]
      simp only [v, u, t, Function.update_of_ne he, Function.update_of_ne hs, Function.update_of_ne hc]
    rw [hf] at run
    refine run.weaken ?_
    rw [Nat.mul_succ]
    omega


private theorem collectEdges_exec (w : Word) :
    let k := EqualityWordSemanticsSpec.takeNumber w
    let fields := readMany readEdge k.1 k.2
    ExecutesWithin collectEdges (input w)
      (Function.update (input fields.2) edges (numerals (endpoints fields.1)))
      (32 * (w.length + 1)^2) := by
  let B := w.length
  let k := EqualityWordSemanticsSpec.takeNumber w
  let fields := readMany readEdge k.1 k.2
  let s := input w
  let t := Function.update (input k.2) edgeCount (List.replicate k.1 true)
  let u := Function.update (input fields.2) reverseEdges (numerals (endpoints fields.1).reverse)
  have inputUpdate (w' : Word) : Function.update s source w' = input w' := by
    simp only [s, input, Function.update_idem]
  have hsrc : s source = w := Function.update_self ..
  have r₁ : Executes (readUnary source edgeCount) s t (2 * k.1 + 2) := by
    have h := readField_exec (src := source) (dst := edgeCount) (by decide) s k.1 k.2
      (by rw [hsrc]) (by simp (disch := decide) only [s, input, Function.update_of_ne])
    rw [inputUpdate] at h
    exact h
  have ht : t source = k.2 := by
    simp (disch := decide) only [t, input, Function.update_of_ne, Function.update_self]
  have hk := EqualityWordSemantics.takeNumber_length w
  change k.1 + k.2.length ≤ B at hk
  have r₂ : ExecutesWithin reverseEdgeInput t u ((8 * B + 10) * k.1 + 1) := by
    have e := reverseEdgeInput_exec k.1 B t (Function.update_self ..)
      (by simp (disch := decide) only [t, input, Function.update_of_ne])
      (by rw [ht]; omega)
    rw [ht] at e
    change ExecutesWithin _ _
      (Function.update (Function.update (Function.update t edgeCount []) source fields.2)
        reverseEdges (numerals (endpoints fields.1).reverse ++ t reverseEdges)) _ at e
    have hrev : t reverseEdges = [] := by
      simp (disch := decide) only [t, input, Function.update_of_ne]
    have hf : Function.update (Function.update t edgeCount []) source fields.2 = input fields.2 := by
      simp only [t, Function.update_idem]
      rw [update_empty _ _ (by simp (disch := decide) only [input, Function.update_of_ne])]
      simp only [input, Function.update_idem]
    rw [hf, hrev, List.append_nil] at e
    exact e
  let ns := (endpoints fields.1).reverse
  have r₃ := reverseNumerals_exec
    (by decide : reverseEdges ≠ edges) (by decide : reverseEdges ≠ numeral)
    (by decide : edges ≠ numeral) u ns (Function.update_self ..)
    (by simp (disch := decide) only [u, input, Function.update_of_ne])
  rw [show Function.update u reverseEdges [] = input fields.2 by
      simp only [u, Function.update_idem]
      apply update_empty
      simp (disch := decide) only [input, Function.update_of_ne],
    show u edges = [] by simp (disch := decide) only [u, input, Function.update_of_ne],
    List.append_nil, show ns.reverse = endpoints fields.1 from List.reverse_reverse _] at r₃
  have hfields := EqualityWordSemantics.readMany_bounds readEdge
    (fun p => p.1 ≤ B ∧ p.2 ≤ B) B (readEdge_bounds B) k.1 k.2 (by omega)
  have hwidth : ∀ x ∈ ns, x ≤ B :=
    fun x hx => endpoints_bound fields.1 B hfields.2 x (List.mem_reverse.mp hx)
  have hlen : ns.length = 2 * k.1 := by
    simp only [ns, List.length_reverse, endpoints_length, fields]
    rw [readMany_length readEdge k.1 k.2]
  have htape := numerals_length_le ns B hwidth
  have hkn : k.1 ≤ B := by omega
  have hm := Nat.mul_le_mul_left (8 * B + 10) hkn
  have hs := Nat.mul_le_mul_left (B + 1) (show ns.length ≤ 2 * B by omega)
  exact (r₁.within.seq (r₂.seq r₃.within)).weaken (by
    change _ ≤ 32 * (B + 1)^2
    nlinarith only [hm, hs, htape, hlen, hkn])

private theorem initializeTable_exec (s : Memory)
    (hv : s varCount = []) (hn : s numeral = []) (hb : s copyBuffer = []) :
    let field := EqualityWordSemanticsSpec.takeNumber (s source).tail
    ExecutesWithin initializeTable s
      (Function.update (Function.update s source field.2) table
        (numerals (List.range field.1) ++ s table))
      (7 * field.1 * field.1 + 8 * field.1 + 4) := by
  let field := EqualityWordSemanticsSpec.takeNumber (s source).tail
  let t := Function.update s source (s source).tail
  let u := Function.update (Function.update s source field.2) varCount
    (List.replicate field.1 true)
  have r₁ : Executes (popBit source) s t 1 := popBit_exec source s
  have r₂ : Executes (readUnary source varCount) t u (2 * field.1 + 2) := by
    simpa only [t, u, Function.update_idem] using readField_exec (src := source)
      (dst := varCount) (by decide) t field.1 field.2
      (by rw [show t source = (s source).tail from Function.update_self ..])
      (by simpa (disch := decide) only [t, Function.update_of_ne] using hv)
  have r₃ := buildTable_exec field.1 u (Function.update_self ..)
    (by simpa (disch := decide) only [u, Function.update_of_ne] using hn)
    (by simpa (disch := decide) only [u, Function.update_of_ne] using hb)
  have hf : Function.update u varCount [] = Function.update s source field.2 := by
    simp only [u, Function.update_idem]
    apply update_empty
    simpa (disch := decide) only [Function.update_of_ne] using hv
  have htab : u table = s table := by
    simp (disch := decide) only [u, Function.update_of_ne]
  rw [hf, htab] at r₃
  exact (r₁.within.seq (r₂.within.seq r₃)).weaken (by
    change _ ≤ 7 * field.1 * field.1 + 8 * field.1 + 4
    omega)


private theorem representativeStep_exec (s : Memory) (a : Nat) (todo rs : List Nat) (B : Nat)
    (ht : s reverseTable = numerals (a :: todo))
    (hr : s representativesTape = numerals rs) (hc : s repCount = List.replicate rs.length true)
    (hs : emptyOutside s [source, table, reverseTable, representativesTape, repCount])
    (ha : a ≤ B) (hrlen : rs.length ≤ B) (hrwidth : ∀ x ∈ rs, x ≤ B) :
    let ys := insertRepresentative rs a
    ExecutesWithin representativeStep s
      (Function.update (Function.update (Function.update s reverseTable (numerals todo))
        representativesTape (numerals ys)) repCount (List.replicate ys.length true))
      (searchBound B B + 6 * B + 7) := by
  let ys := insertRepresentative rs a
  let t := Function.update s reverseTable (numerals todo)
  let u := Function.update t label (List.replicate a true)
  let v := Function.update (Function.update u found (if a ∈ rs then [true] else []))
    lookupIndex (List.replicate (rs.idxOf a) true)
  have r₁ : Executes (readUnary reverseTable label) s u (2 * a + 2) := by
    simpa only [t, u, hs label (by decide), List.append_nil] using
      readUnary_exec (by decide : reverseTable ≠ label) s a (numerals todo) ht
  have hu (k : Register) (ht : k ≠ reverseTable) (hl : k ≠ label) : u k = s k :=
    (Function.update_of_ne hl ..).trans (Function.update_of_ne ht ..)
  have r₂ : ExecutesWithin (findLabel representativesTape) u v (searchBound B B) := by
    have hs' (k : Register) (hk : k ∈ [scanTape, scanNumeral, soughtCopy, found, mismatch,
        copyBuffer, skip]) : u k = [] := by
      have ne (j : Register) (h : j ∉ [scanTape, scanNumeral, soughtCopy, found, mismatch,
          copyBuffer, skip]) : k ≠ j := fun e => h (e ▸ hk)
      exact (hu k (ne _ (by decide)) (ne _ (by decide))).trans
        (hs k (by simp [ne source (by decide), ne table (by decide), ne reverseTable (by decide),
          ne representativesTape (by decide), ne repCount (by decide)]))
    have hi : u lookupIndex = [] := (hu _ (by decide) (by decide)).trans (hs _ (by decide))
    simpa only [v, hi, List.append_nil] using
      findLabel_bounded (src := representativesTape) (by decide) (by decide) u rs a B B
        ((hu _ (by decide) (by decide)).trans hr) (Function.update_self ..) hs' ha hrlen hrwidth
  let q := Function.update (Function.update (Function.update (Function.update v label []) found [])
    representativesTape (numerals ys)) repCount (List.replicate ys.length true)
  have veq (k : Register) (hf : k ≠ found) (hi : k ≠ lookupIndex) : v k = u k :=
    (Function.update_of_ne hi ..).trans (Function.update_of_ne hf ..)
  have r₃ : ExecutesWithin registerRepresentative v q (2 * a + 4) :=
    registerRepresentative_exec v rs a
      ((veq _ (by decide) (by decide)).trans ((hu _ (by decide) (by decide)).trans hr))
      ((veq _ (by decide) (by decide)).trans ((hu _ (by decide) (by decide)).trans hc))
      ((veq _ (by decide) (by decide)).trans (Function.update_self ..))
      ((Function.update_of_ne (by decide : found ≠ lookupIndex) ..).trans (Function.update_self ..))
  have hidx : q lookupIndex = List.replicate (rs.idxOf a) true := by
    simp (disch := decide) only [q, v, Function.update_of_ne, Function.update_self]
  have r₄ := clear_exec lookupIndex q
  have hf : Function.update q lookupIndex [] =
      Function.update (Function.update t representativesTape (numerals ys))
        repCount (List.replicate ys.length true) := by
    funext j
    by_cases h : j = repCount
    · subst j
      simp (disch := decide) only [q, Function.update_self, Function.update_of_ne]
    by_cases h' : j = representativesTape
    · subst j
      simp (disch := decide) only [q, Function.update_self, Function.update_of_ne]
    by_cases hi : j = lookupIndex
    · subst j
      simp (disch := decide) only [t, Function.update_self, Function.update_of_ne, hs lookupIndex (by decide)]
    by_cases hfound : j = found
    · subst j
      simp (disch := decide) only [q, t, Function.update_self, Function.update_of_ne, hs found (by decide)]
    by_cases hlabel : j = label
    · subst j
      simp (disch := decide) only [q, t, Function.update_self, Function.update_of_ne, hs label (by decide)]
    simp only [q, v, u, Function.update_of_ne h, Function.update_of_ne h',
      Function.update_of_ne hi, Function.update_of_ne hfound, Function.update_of_ne hlabel]
  rw [hidx, List.length_replicate, hf] at r₄
  have hcost := (List.idxOf_le_length (l := rs) (a := a)).trans hrlen
  exact (r₁.within.seq (r₂.seq (r₃.seq r₄.within))).weaken (by omega)

private theorem buildRepresentatives_exec (s : Memory) (todo rs : List Nat) (B : Nat)
    (ht : s reverseTable = numerals todo)
    (hr : s representativesTape = numerals rs) (hc : s repCount = List.replicate rs.length true)
    (hs : emptyOutside s [source, table, reverseTable, representativesTape, repCount])
    (hsize : todo.length + rs.length ≤ B)
    (htwidth : ∀ a ∈ todo, a ≤ B) (hrwidth : ∀ a ∈ rs, a ≤ B) :
    let ys := todo.foldl insertRepresentative rs
    ExecutesWithin buildRepresentatives s
      (Function.update (Function.update (Function.update s reverseTable []) representativesTape
        (numerals ys)) repCount (List.replicate ys.length true))
      ((searchBound B B + 6 * B + 8) * todo.length + 1) := by
  induction todo generalizing s rs with
  | nil =>
    have he : s reverseTable = [] := ht
    have hstop : (Test.nonempty reverseTable).run s = false := by
      simp [Test.run, Test.reg, Test.accept, he]
    simpa only [buildRepresentatives, update_empty s reverseTable he, List.foldl_nil, ← hr, ← hc,
      Function.update_eq_self, List.length_nil, Nat.mul_zero, Nat.zero_add] using
      (Executes.done (p := representativeStep) hstop).within
  | cons a todo ih =>
    let zs := insertRepresentative rs a
    let t := Function.update (Function.update (Function.update s reverseTable (numerals todo))
      representativesTape (numerals zs)) repCount (List.replicate zs.length true)
    have ha := htwidth a List.mem_cons_self
    have hstep : ExecutesWithin representativeStep s t _ :=
      representativeStep_exec s a todo rs B ht hr hc hs ha (by omega) hrwidth
    have hgo : (Test.nonempty reverseTable).run s = true := by
      simp [Test.run, Test.reg, Test.accept, ht, numerals_cons, unary]
    have ht' : t reverseTable = numerals todo := by
      simp (disch := decide) only [t, Function.update_of_ne, Function.update_self]
    have hr' : t representativesTape = numerals zs := by
      simp (disch := decide) only [t, Function.update_of_ne, Function.update_self]
    have htEmpty : emptyOutside t [source, table, reverseTable, representativesTape, repCount] :=
      ((hs.update (by decide : reverseTable ∈ _) _).update
        (by decide : representativesTape ∈ _) _).update (by decide : repCount ∈ _) _
    have hzs : zs.length ≤ rs.length + 1 := by
      unfold zs insertRepresentative
      split <;> simp
    have hzwidth : ∀ x ∈ zs, x ≤ B := by
      unfold zs insertRepresentative
      split
      · exact hrwidth
      · exact List.forall_mem_cons.mpr ⟨ha, hrwidth⟩
    have tail := ih t zs ht' hr' (Function.update_self ..) htEmpty (by
      simp only [List.length_cons] at hsize
      omega) (fun x hx => htwidth x (List.mem_cons_of_mem _ hx)) hzwidth
    have run := ExecutesWithin.next hgo hstep tail
    let ys := todo.foldl insertRepresentative zs
    change ExecutesWithin _ _
      (Function.update (Function.update (Function.update t reverseTable []) representativesTape
        (numerals ys)) repCount (List.replicate ys.length true)) _ at run
    have hf : Function.update (Function.update (Function.update t reverseTable [])
        representativesTape (numerals ys)) repCount (List.replicate ys.length true) =
      Function.update (Function.update (Function.update s reverseTable [])
        representativesTape (numerals ys)) repCount (List.replicate ys.length true) := by
      funext j
      by_cases h : j = repCount
      · subst j
        simp only [Function.update_self]
      by_cases h' : j = representativesTape
      · subst j
        simp (disch := decide) only [Function.update_of_ne, Function.update_self]
      by_cases h'' : j = reverseTable
      · subst j
        simp (disch := decide) only [Function.update_of_ne, Function.update_self]
      simp only [t, Function.update_of_ne h, Function.update_of_ne h', Function.update_of_ne h'']
    rw [hf] at run
    refine run.weaken ?_
    rw [List.length_cons, Nat.mul_succ]
    omega

private theorem fold_representatives (xs : List Nat) :
    xs.reverse.foldl insertRepresentative [] = xs.dedup := by
  rw [List.foldl_reverse]
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldr_cons, ih, List.dedup_cons']; rfl

private theorem sweepRun (s : Memory) (xs : List Nat) (B : Nat)
    (ht : s reverseTable = numerals xs.reverse)
    (hs : emptyOutside s [source, table, reverseTable])
    (hlen : xs.length ≤ B) (hwidth : ∀ a ∈ xs, a ≤ B) :
    ExecutesWithin buildRepresentatives s
      (Function.update (Function.update (Function.update s reverseTable [])
        representativesTape (numerals xs.dedup)) repCount (List.replicate xs.dedup.length true))
      ((searchBound B B + 6 * B + 8) * xs.length + 1) := by
  have hs' : emptyOutside s [source, table, reverseTable, representativesTape, repCount] :=
    fun k hk => hs k (fun hm => hk (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      tauto))
  have he := buildRepresentatives_exec s xs.reverse [] B ht (hs _ (by decide)) (hs _ (by decide))
    hs' (by simpa using hlen) (fun a ha => hwidth a (List.mem_reverse.mp ha)) (by simp)
  simpa only [fold_representatives, List.length_reverse] using he


private theorem timeBound_eval (B : Nat) : timeBound.eval B = 256 * (B + 1)^3 := by
  simp [timeBound, Polynomial.eval_mul, Polynomial.eval_pow]

private theorem sweep_cost (B n : Nat) (hn : n ≤ B) :
    (searchBound B B + 6 * B + 8) * n + 1 ≤ 32 * (B + 1)^3 := by
  have hcoef : searchBound B B + 6 * B + 8 ≤ 20 * (B + 1)^2 := by
    unfold searchBound
    nlinarith only [Nat.zero_le B, Nat.zero_le (B^2)]
  have hprod := Nat.mul_le_mul hcoef (show n ≤ B + 1 by omega)
  nlinarith only [hprod, Nat.zero_le B, Nat.zero_le (B^2), Nat.zero_le (B^3)]

theorem representativeSweep : RepresentativeSweep := by
  intro s xs B ht hs hlen hwidth
  rw [timeBound_eval]
  apply (sweepRun s xs B ht hs hlen hwidth).weaken
  exact (sweep_cost B xs.length hlen).trans (Nat.mul_le_mul_right _ (by decide))

private theorem collectRepresentatives_exec (s : Memory) (xs : List Nat) (B : Nat)
    (ht : s table = numerals xs) (hs : emptyOutside s [source, table])
    (hlen : xs.length ≤ B) (hwidth : ∀ a ∈ xs, a ≤ B) :
    ExecutesWithin collectRepresentatives s
      (Function.update (Function.update s representativesTape (numerals xs.dedup))
        repCount (List.replicate xs.dedup.length true))
      (64 * (B + 1)^3) := by
  let t := Function.update s scanTape (numerals xs)
  let u := Function.update s reverseTable (numerals xs.reverse)
  have r₁ : Executes (copy table scanTape) s t (5 * (numerals xs).length + 2) := by
    simpa only [copy, t, ht, hs scanTape (by decide), List.append_nil] using
      copyOnto_exec (by decide : table ≠ scanTape) (by decide : table ≠ copyBuffer)
        (by decide : scanTape ≠ copyBuffer) s (hs _ (by decide))
  have r₂ : Executes (reverseNumerals scanTape reverseTable numeral) t u
      (4 * (numerals xs).length + xs.length + 1) := by
    have e := reverseNumerals_exec (by decide : scanTape ≠ reverseTable)
      (by decide : scanTape ≠ numeral) (by decide : reverseTable ≠ numeral)
      t xs (Function.update_self ..)
      (by simpa (disch := decide) only [t, Function.update_of_ne] using hs numeral (by decide))
    have hf : Function.update t scanTape [] = s := by
      simp only [t, Function.update_idem, update_empty s scanTape (hs _ (by decide))]
    have hu : t reverseTable = [] := by
      simpa (disch := decide) only [t, Function.update_of_ne] using hs reverseTable (by decide)
    rw [hf, hu, List.append_nil] at e
    exact e
  have hu : emptyOutside u [source, table, reverseTable] := by
    intro j hj
    have he : j ≠ reverseTable := fun h => hj (h.symm ▸ (by decide : reverseTable ∈ _))
    rw [show u j = s j from Function.update_of_ne he ..]
    exact hs j (fun hm => hj (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      tauto))
  have r₃ := (sweepRun u xs B (Function.update_self ..) hu hlen hwidth).weaken
    (sweep_cost B xs.length hlen)
  have hf : Function.update u reverseTable [] = s := by
    simp only [u, Function.update_idem, update_empty s reverseTable (hs _ (by decide))]
  rw [hf] at r₃
  have htape := (numerals_length_le xs B hwidth).trans (Nat.mul_le_mul_left (B + 1) hlen)
  exact (r₁.within.seq (r₂.within.seq r₃)).weaken (by
    nlinarith only [htape, hlen, Nat.zero_le B, Nat.zero_le (B^2), Nat.zero_le (B^3)])


private theorem input_empty (w : Word) : emptyOutside (input w) [source] := by
  intro j hj
  exact Function.update_of_ne (fun h => hj (List.mem_singleton.mpr h)) ..

private theorem mergeCost (B m n : Nat) (hm : m ≤ B) (hn : n ≤ B) :
    ((60 * (B + 1)) * m + 20 * (B + 1) + 1) * n + 1 ≤ 90 * (B + 1)^3 := by
  have htab := Nat.mul_le_mul_left (60 * (B + 1)) hm
  have hcoef : (60 * (B + 1)) * m + 20 * (B + 1) + 1 ≤ 81 * (B + 1)^2 := by
    nlinarith only [htab, Nat.zero_le B, Nat.zero_le (B^2)]
  have hprod := Nat.mul_le_mul hcoef (show n ≤ B + 1 by omega)
  nlinarith only [hprod, Nat.zero_le B, Nat.zero_le (B^2), Nat.zero_le (B^3)]

theorem classStage_exec : ClassStageRun := by
  intro w
  let B := w.length
  let k := EqualityWordSemanticsSpec.takeNumber w
  let fields := readMany readEdge k.1 k.2
  let p := readPrefix w
  let initial := List.range p.numVars
  let xs := labels p.numVars p.edges
  let e := numerals (endpoints p.edges)
  let s₁ := Function.update (input fields.2) edges e
  let s₂ := Function.update (Function.update (input p.rest) edges e) table (numerals initial)
  let s₃ := Function.update (input p.rest) table (numerals xs)
  obtain ⟨hedges, hn, _, hwidth⟩ := readPrefix_bounds w
  change p.edges.length ≤ B at hedges
  change p.numVars ≤ B at hn
  change ∀ e ∈ p.edges, e.1 ≤ B ∧ e.2 ≤ B at hwidth
  have initialLen : initial.length = p.numVars := List.length_range
  have initialWidth (x : Nat) (hx : x ∈ initial) : x ≤ B :=
    (List.mem_range.mp hx).le.trans hn
  have r₁ : ExecutesWithin collectEdges (input w) s₁ (32 * (B + 1)^2) :=
    collectEdges_exec w
  have s₁src : s₁ source = fields.2 := by
    simp (disch := decide) only [s₁, input, Function.update_of_ne, Function.update_self]
  have r₂ : ExecutesWithin initializeTable s₁ s₂ (8 * (B + 1)^2) := by
    have run := initializeTable_exec s₁
      (by simp (disch := decide) only [s₁, input, Function.update_of_ne])
      (by simp (disch := decide) only [s₁, input, Function.update_of_ne])
      (by simp (disch := decide) only [s₁, input, Function.update_of_ne])
    rw [s₁src] at run
    change ExecutesWithin _ _
      (Function.update (Function.update s₁ source p.rest) table
        (numerals initial ++ s₁ table)) (7 * p.numVars * p.numVars + 8 * p.numVars + 4) at run
    have hs : Function.update s₁ source p.rest = Function.update (input p.rest) edges e := by
      simp only [s₁, input]
      rw [Function.update_comm (by decide : edges ≠ source), Function.update_idem]
    rw [hs, show s₁ table = [] by
      simp (disch := decide) only [s₁, input, Function.update_of_ne], List.append_nil] at run
    have hsq := Nat.mul_le_mul hn hn
    exact run.weaken (by nlinarith only [hsq, hn, Nat.zero_le B, Nat.zero_le (B^2)])
  have hs₂ : emptyOutside s₂ [source, edges, table] := by
    have h : emptyOutside (input p.rest) [source, edges, table] :=
      fun j hj => input_empty _ j (fun hm => hj (List.mem_cons.mpr
        (Or.inl (List.mem_singleton.mp hm))))
    exact (h.update (by decide : edges ∈ _) _).update (by decide : table ∈ _) _
  have r₃ : ExecutesWithin mergeAll s₂ s₃ (90 * (B + 1)^3) := by
    have run := mergeAll_exec s₂ p.edges initial B
      (by simp (disch := decide) only [s₂, Function.update_of_ne, Function.update_self, e])
      (Function.update_self ..) initialWidth hwidth hs₂
    have ht : Function.update (Function.update s₂ edges []) table (numerals xs) = s₃ := by
      simp only [s₂, s₃]
      rw [Function.update_comm (by decide : table ≠ edges)]
      simp only [Function.update_idem, update_empty (input p.rest) edges (input_empty _ _ (by decide))]
    change ExecutesWithin _ _ (Function.update (Function.update s₂ edges []) table (numerals xs)) _ at run
    rw [ht] at run
    exact run.weaken (mergeCost B initial.length p.edges.length (initialLen.le.trans hn) hedges)
  have hs₃ : emptyOutside s₃ [source, table] := by
    have h : emptyOutside (input p.rest) [source, table] :=
      fun j hj => input_empty _ j (fun hm => hj (List.mem_cons.mpr
        (Or.inl (List.mem_singleton.mp hm))))
    exact h.update (by decide : table ∈ _) _
  have r₄ := collectRepresentatives_exec s₃ xs B (Function.update_self ..) hs₃
    ((labels_length p.numVars p.edges).le.trans hn)
    (fun x hx => (labels_bound p.numVars p.edges x hx).le.trans hn)
  change ExecutesWithin classStage (input w) (prefixMemory w) (timeBound.eval B)
  rw [timeBound_eval]
  refine (r₁.seq (r₂.seq (r₃.seq r₄))).weaken ?_
  nlinarith only [Nat.zero_le B, Nat.zero_le (B^2), Nat.zero_le (B^3)]

theorem classStage_sizes : ClassStageSizes := by
  intro w
  let p := readPrefix w
  let xs := labels p.numVars p.edges
  let rs := representatives xs
  have hp := readPrefix_bounds w
  have hn : p.numVars ≤ w.length := hp.2.1
  have hrest : p.rest.length ≤ w.length := hp.2.2.1
  have hlen : xs.length = p.numVars := labels_length p.numVars p.edges
  have hx : ∀ x ∈ xs, x < p.numVars := labels_bound p.numVars p.edges
  obtain ⟨hrlen, hrmem⟩ := representatives_bounds xs
  have hxl : xs.length ≤ w.length := hlen.le.trans hn
  have hwidth (x : Nat) (hm : x ∈ xs) : x ≤ w.length := (hx x hm).le.trans hn
  refine ⟨hrest, hlen, hxl, hx, hrlen, hrmem, ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact (numerals_length_le xs w.length hwidth).trans (Nat.mul_le_mul_left _ hxl)
  · rw [Nat.mul_comm]
    exact (numerals_length_le rs w.length (fun x hm => hwidth x (hrmem x hm))).trans
      (Nat.mul_le_mul_left _ (hrlen.trans hxl))

end TopicsUA.CSP.EqualityClassMachine
