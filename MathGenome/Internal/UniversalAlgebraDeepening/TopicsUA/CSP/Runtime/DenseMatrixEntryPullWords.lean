import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.DenseMatrixEntryPullWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fintype.Sigma

namespace TopicsUA.CSP.Runtime.DenseMatrixEntryPullWords

open DenseMatrixEntryPullWordsSpec Affine Affine.LiftingQueriesSpec
open scoped BigOperators

open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem readUnary_prefix (n : Nat) (r : Word) :
    TimeModelSpec.readUnary (TimeModelSpec.unary n ++ r) = some (n, r) :=
  readUnary_encode n r

private def allowedPrimes (m : Nat) : List Nat :=
  (List.range m).filter fun p => decide (p.Prime ∧ p ∣ m - 1)

private theorem allowedPrime_spec {m p : Nat} : p ∈ allowedPrimes m ↔
    p < m ∧ p.Prime ∧ p ∣ m - 1 := by
  simp [allowedPrimes]

/-- Prime and coordinate count, in increasing prime order. -/
abbrev Shape := List (Nat × Nat)
structure MatrixRow where
  constant : Nat
  coefficient : List Nat

abbrev Block := List MatrixRow
abbrev Matrices := List Block

inductive Row
  | identity
  | contradiction
  | linear (prime rhs : Nat) (coeff : List Nat)

private inductive ScalarOp
  | add | sub | mul

private def ScalarOp.eval {p : Nat} (op : ScalarOp) (a b : ZMod p) : ZMod p :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

structure ScalarTable where
  prime : Nat
  add : Nat → Nat → Nat
  sub : Nat → Nat → Nat
  mul : Nat → Nat → Nat

private def scalarEntry {p : Nat} [Fact p.Prime]
    (op : ScalarOp) (a b : Fin p) : Nat :=
  (op.eval (a.val : ZMod p) (b.val : ZMod p)).val

/-- The functions in a scalar table read fixed lists of prime-specific residues.
A matrix coefficient never stores any arithmetic expression. -/
private def makeScalarTable (p : Nat) (hp : p.Prime) : ScalarTable :=
  letI : Fact p.Prime := ⟨hp⟩
  let rows := fun op : ScalarOp =>
    (List.finRange p).map fun a => (List.finRange p).map fun b => scalarEntry op a b
  let add := rows .add
  let sub := rows .sub
  let mul := rows .mul
  let read := fun (table : List (List Nat)) a b =>
    ((table[a]?).getD [])[b]?.getD 0
  ⟨p, read add, read sub, read mul⟩

private def dictionaries (m : Nat) : List ScalarTable :=
  (allowedPrimes m).attach.map fun p =>
    makeScalarTable p.val (allowedPrime_spec.mp p.property).2.1

private def dictionary (tables : List ScalarTable) (p : Nat) : Option ScalarTable :=
  tables.find? fun r => r.prime == p

private def item {α : Type} [Inhabited α] (xs : List α) (i : Nat) : α :=
  xs[i]?.getD default

private def dot (T : ScalarTable) (a b : List Nat) : Nat :=
  (a.zip b).foldl (fun acc (x, y) => T.add acc (T.mul x y)) 0

private def normalizeRow (p b : Nat) (a : List Nat) : Row :=
  if a.all (· == 0) then
    if b == 0 then .identity else .contradiction
  else .linear p b a

def pullBlock (T : ScalarTable) (inputs : Nat) (M : Block) (b : Nat) (f : List Nat) : Row :=
  let rhs := T.sub b (dot T f (M.map MatrixRow.constant))
  let coeff := (List.range inputs).map fun j => dot T f (M.map fun row => item row.coefficient j)
  normalizeRow T.prime rhs coeff

private abbrev Reader (α : Type) := Word → Option (α × Word)

private def readBy {α β : Type} (read : α → Reader β) :
    List α → Reader (List β)
  | [], w => some ([], w)
  | a :: as, w => do
    let (b, tail) ← read a w
    let (bs, rest) ← readBy read as tail
    pure (b :: bs, rest)

private def readCounted {α : Type} (reader : Reader α) : Reader (List α) := fun w => do
  let (n, rest) ← TimeModelSpec.readUnary w
  TimeModelSpec.readList reader n rest

private def readScalar (p : Nat) : Reader Nat := fun w => do
  let (a, rest) ← TimeModelSpec.readUnary w
  if a < p then some (a, rest) else none

private def readBit : Reader Bool
  | [] => none
  | b :: rest => some (b, rest)

private theorem readUnary_length {w t : Word} {n : Nat}
    (h : TimeModelSpec.readUnary w = some (n, t)) : n + 1 + t.length = w.length := by
  induction w generalizing n t with
  | nil => simp [TimeModelSpec.readUnary] at h
  | cons b w ih =>
    cases b
    · obtain ⟨rfl, rfl⟩ : n = 0 ∧ t = w := by
        simpa [TimeModelSpec.readUnary, eq_comm] using h
      simp [Nat.add_comm]
    · cases hr : TimeModelSpec.readUnary w with
      | none => simp [TimeModelSpec.readUnary, hr] at h
      | some r =>
        rcases r with ⟨i, s⟩
        have hlen := ih hr
        simp only [TimeModelSpec.readUnary, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_cons]
        omega

private theorem readBy_length {α β : Type} (read : α → Reader β) (as : List α)
    (hread : ∀ a w b rest, read a w = some (b, rest) → rest.length ≤ w.length)
    {w rest : Word} {bs : List β} (h : readBy read as w = some (bs, rest)) :
    bs.length = as.length ∧ rest.length ≤ w.length := by
  induction as generalizing w rest bs with
  | nil =>
    simp [readBy] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons a as ih =>
    cases hr : read a w with
    | none => simp [readBy, hr] at h
    | some entry =>
      obtain ⟨b, mid⟩ := entry
      cases ht : readBy read as mid with
      | none => simp [readBy, hr, ht] at h
      | some out =>
        obtain ⟨tail, finish⟩ := out
        have ht' := ih ht
        have hr' := hread a w b mid hr
        simp [readBy, hr, ht] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨congrArg Nat.succ ht'.1, ht'.2.trans hr'⟩

private def readShape (tables : List ScalarTable) : Reader Shape := fun w => do
  let one : Reader (Nat × Nat) := fun bits => do
    let (p, next) ← TimeModelSpec.readUnary bits
    let _ ← dictionary tables p
    let (n, tail) ← TimeModelSpec.readUnary next
    pure ((p, n), tail)
  let (shape, rest) ← readCounted one w
  if (shape.map Prod.fst).Pairwise (· < ·) then some (shape, rest) else none

private def readDimensions (shape : Shape) : Reader (List Nat) :=
  TimeModelSpec.readList TimeModelSpec.readUnary shape.length

private def readMatrices (shape : Shape) (input output : List Nat) : Reader Matrices :=
  readBy (fun ((p, _), a, b) =>
    TimeModelSpec.readList (fun w => do
      let (c, rest) ← readScalar p w
      let (xs, tail) ← TimeModelSpec.readList (readScalar p) a rest
      pure (⟨c, xs⟩, tail)) b) (shape.zip (input.zip output))

private def readRow (shape : Shape) : Reader Row
  | [] => none
  | false :: w => do
    let (bad, rest) ← readBit w
    pure (if bad then .contradiction else .identity, rest)
  | true :: w => do
    let (p, rest) ← TimeModelSpec.readUnary w
    let block ← shape.find? fun (q, _) => p == q
    let (rhs, tail) ← readScalar p rest
    let (coeff, next) ← TimeModelSpec.readList (readScalar p) block.2 tail
    if coeff.all (· == 0) then none else some (.linear p rhs coeff, next)

private def encodeMatrices (M : Matrices) : Word :=
  M.flatMap (List.flatMap fun row =>
    TimeModelSpec.unary row.constant ++ row.coefficient.flatMap TimeModelSpec.unary)

private def encodeRow : Row → Word
  | .identity => [false, false]
  | .contradiction => [false, true]
  | .linear p rhs coeff =>
    true :: (TimeModelSpec.unary p ++ TimeModelSpec.unary rhs ++ coeff.flatMap TimeModelSpec.unary)

private def runEntry (shape : Shape) : Reader Word := fun w => do
  let (ins, rest) ← readDimensions shape w
  let (mat, rest) ← readMatrices shape ins (shape.map Prod.snd) rest
  let (p, rest) ← TimeModelSpec.readUnary rest
  let k ← (List.range shape.length).find? fun k => (item shape k).1 == p
  let (i, rest) ← TimeModelSpec.readUnary rest
  let (j, rest) ← TimeModelSpec.readUnary rest
  let block ← mat[k]?
  let row ← block[i]?
  let a ← row.coefficient[j]?
  pure (TimeModelSpec.unary a, rest)

private def pullRowNumeric (tables : List ScalarTable) (shape : Shape) (ins : List Nat)
    (M : Matrices) : Row → Option Row
  | .identity => some .identity
  | .contradiction => some .contradiction
  | .linear p rhs coeff => do
    let T ← dictionary tables p
    let k ← (List.range shape.length).find? fun k => (item shape k).1 == p
    let n ← ins[k]?
    let block ← M[k]?
    pure (pullBlock T n block rhs coeff)

private def runPull (tables : List ScalarTable) (shape : Shape) : Reader Word := fun w => do
  let (ins, rest) ← readDimensions shape w
  let (M, rest) ← readMatrices shape ins (shape.map Prod.snd) rest
  let (row, rest) ← readRow shape rest
  let out ← pullRowNumeric tables shape ins M row
  pure (encodeRow out, rest)

private def dispatch (tables : List ScalarTable) (shape : Shape) : Nat → Reader Word
  | 1 => runEntry shape
  | 5 => runPull tables shape
  | _ => fun _ => none

private def runWordOption (m : Nat) (w : Word) : Option Word := do
  let (tag, rest) ← TimeModelSpec.readUnary w
  let tables := dictionaries m
  let (shape, rest) ← readShape tables rest
  let (out, tail) ← dispatch tables shape tag rest
  if tail.isEmpty then some (true :: out) else none

/-- Executable reference for the dense word kernels. The successful prefix is
emitted only after the complete request, including its operand shape, has been validated. -/
def runWord (m : Nat) (w : Word) : Word :=
  (runWordOption m w).getD []

section Representation

private def residues {p n : Nat} (x : Fin n → ZMod p) : List Nat :=
  List.ofFn (fun i => (x i).val)

private def matrixRows {p a b : Nat} (M : Matrix (ZMod p) a b) : Block :=
  List.ofFn fun i => ⟨(M.offset i).val, residues (M.coeff i)⟩

private theorem item_residues {p n : Nat} (x : Fin n → ZMod p) (i : Fin n) :
    item (residues x) i.val = (x i).val := by
  simp [item, residues, i.isLt]

private theorem tableEntry {p : Nat} [Fact p.Prime] (op : ScalarOp) (a b : ZMod p) :
    let rows := (List.finRange p).map fun x => (List.finRange p).map fun y => scalarEntry op x y
    ((rows[a.val]?).getD [])[b.val]?.getD 0 = (op.eval a b).val := by
  dsimp only
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  simp [ha, hb, scalarEntry]

private theorem scalar_add {p : Nat} (hp : p.Prime) (a b : ZMod p) :
    (makeScalarTable p hp).add a.val b.val = (a + b).val :=
  @tableEntry p ⟨hp⟩ .add a b

private theorem scalar_mul {p : Nat} (hp : p.Prime) (a b : ZMod p) :
    (makeScalarTable p hp).mul a.val b.val = (a * b).val :=
  @tableEntry p ⟨hp⟩ .mul a b

private theorem scalar_sub {p : Nat} (hp : p.Prime) (a b : ZMod p) :
    (makeScalarTable p hp).sub a.val b.val = (a - b).val :=
  @tableEntry p ⟨hp⟩ .sub a b

private theorem scalar_fold {p : Nat} (hp : p.Prime) (a : ZMod p)
    (xs : List (ZMod p × ZMod p)) :
    (xs.map fun (x, y) => (x.val, y.val)).foldl (fun acc (x, y) =>
      (makeScalarTable p hp).add acc ((makeScalarTable p hp).mul x y)) a.val =
      (a + (xs.map fun (x, y) => x * y).sum).val := by
  induction xs generalizing a with
  | nil => simp
  | cons xy xs ih =>
    obtain ⟨x, y⟩ := xy
    simp only [List.map_cons, List.foldl_cons, scalar_mul, scalar_add, List.sum_cons]
    rw [ih, add_assoc]

private theorem zip_residues {p n : Nat} (x y : Fin n → ZMod p) :
    (residues x).zip (residues y) = List.ofFn (fun i => ((x i).val, (y i).val)) := by
  induction n with
  | zero => simp [residues]
  | succ n ih =>
    simp only [residues, List.ofFn_succ] at ih ⊢
    rw [List.zip_cons_cons, ih]

private theorem dot_residues {p n : Nat} (hp : p.Prime) (x y : Fin n → ZMod p) :
    dot (makeScalarTable p hp) (residues x) (residues y) = (∑ i, x i * y i).val := by
  rw [dot, zip_residues]
  have h := scalar_fold hp 0 (List.ofFn fun i => (x i, y i))
  simpa only [List.map_ofFn, Function.comp_def, ZMod.val_zero, List.sum_ofFn, zero_add] using h

private theorem range_ofFn (n : Nat) : List.range n = List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem <;> simp

end Representation

section RoundTrip

private abbrev primeOrder (P : PrimeSpace) : List P.primes :=
  (Finset.univ : Finset P.primes).sort

private def shapeOf (P : PrimeSpace) (n : Dimensions P) : Shape :=
  (primeOrder P).map fun p => (p.val, n p)

private def matricesOf {P : PrimeSpace} {a b : Dimensions P} (M : Dense P a b) : Matrices :=
  (primeOrder P).map fun p => matrixRows (M p)

private theorem dictionary_found {m p : Nat} (hm : 3 ≤ m) (hp : p.Prime) (hd : p ∣ m - 1) :
    dictionary (dictionaries m) p = some (makeScalarTable p hp) := by
  have hlt : p < m := by
    have := Nat.le_of_dvd (n := m - 1) (by omega) hd
    omega
  let q : {p : Nat // p ∈ allowedPrimes m} := ⟨p, allowedPrime_spec.mpr ⟨hlt, hp, hd⟩⟩
  have hq : makeScalarTable p hp ∈ dictionaries m :=
    List.mem_map_of_mem (f := fun i : {p // p ∈ allowedPrimes m} =>
      makeScalarTable i.val (allowedPrime_spec.mp i.property).2.1) (List.mem_attach _ q)
  unfold dictionary
  cases he : (dictionaries m).find? (fun row => row.prime == p) with
  | none =>
    exact False.elim (List.find?_eq_none.mp he _ hq (beq_self_eq_true _))
  | some row =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    have hfind : i.val = p := beq_iff_eq.mp
      (List.find?_some (p := fun row : ScalarTable => row.prime == p) he)
    congr 1
    rcases i with ⟨a, ha⟩
    change a = p at hfind
    subst a
    rfl

private theorem readList_prefix {α : Type} (reader : Reader α) (encode : α → Word)
    {xs : List α} (good : ∀ x, x ∈ xs → ∀ w, reader (encode x ++ w) = some (x, w)) (w : Word) :
    TimeModelSpec.readList reader xs.length (xs.flatMap encode ++ w) = some (xs, w) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, TimeModelSpec.readList]
    simp only [good a (List.mem_cons_self ..), Option.bind_eq_bind, Option.bind_some]
    rw [ih (fun x hx => good x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem readScalar_prefix {p : Nat} [NeZero p] (x : ZMod p) (w : Word) :
    readScalar p (TimeModelSpec.unary x.val ++ w) = some (x.val, w) := by
  simp [readScalar, readUnary_prefix, ZMod.val_lt x]

private theorem readResidues_prefix {p n : Nat} [NeZero p] (x : Fin n → ZMod p) (w : Word) :
    TimeModelSpec.readList (readScalar p) n
      ((residues x).flatMap TimeModelSpec.unary ++ w) = some (residues x, w) := by
  have hx : (residues x).length = n := by simp [residues]
  have h := readList_prefix (readScalar p) TimeModelSpec.unary (xs := residues x) (by
    intro a ha tail
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact readScalar_prefix (x i) tail) w
  simpa only [hx] using h

private theorem readBy_map_prefix {α β γ : Type} (read : β → Reader γ) (ls : List α)
    (shape : α → β) (vals : α → γ) (encode : α → Word)
    (good : ∀ x ∈ ls, ∀ w, read (shape x) (encode x ++ w) = some (vals x, w))
    (w : Word) :
    readBy read (ls.map shape) (ls.flatMap encode ++ w) = some (ls.map vals, w) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc, readBy,
      good x (List.mem_cons_self ..), Option.bind_eq_bind, Option.bind_some]
    rw [ih (fun y hy => good y (List.mem_cons_of_mem _ hy))]
    rfl

private theorem readShape_prefix {m : Nat} (hm : 3 ≤ m) (P : PrimeSpace)
    (hp : ∀ p : P.primes, p.val ∣ m - 1) (w : Word) :
    readShape (dictionaries m) (encodeSpace P ++ w) = some (shapeOf P P.dimension, w) := by
  unfold encodeSpace encodeList
  rw [List.append_assoc]
  let xs := shapeOf P P.dimension
  let encode := fun (r : Nat × Nat) => TimeModelSpec.unary r.1 ++ TimeModelSpec.unary r.2
  let one : Reader (Nat × Nat) := fun bits => do
    let (p, next) ← TimeModelSpec.readUnary bits
    let _ ← dictionary (dictionaries m) p
    let (n, tail) ← TimeModelSpec.readUnary next
    pure ((p, n), tail)
  have hxs : xs.length = (primeOrder P).length := by simp [xs, shapeOf]
  have hbody : xs.flatMap encode =
      (primeOrder P).flatMap (fun p => TimeModelSpec.unary p.val ++ TimeModelSpec.unary (P.dimension p)) :=
    List.flatMap_map _ _ _
  have hread := readList_prefix one encode (xs := xs) (by
    intro r hr tail
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    simp [one, encode, List.append_assoc, readUnary_prefix,
      dictionary_found hm (P.isPrime p.val p.property) (hp p)]) w
  rw [hxs, hbody] at hread
  have hsort : (xs.map Prod.fst).Pairwise (· < ·) := by
    simp only [xs, shapeOf, List.map_map, List.pairwise_map, Function.comp_def]
    change (primeOrder P).Pairwise (· < ·)
    exact (Finset.sortedLT_sort (Finset.univ : Finset P.primes)).pairwise
  simp only [readShape, readCounted, readUnary_prefix, Option.bind_eq_bind, Option.bind_some]
  change (do
    let (shape, r) ← TimeModelSpec.readList one (primeOrder P).length _
    if (shape.map Prod.fst).Pairwise (· < ·) then some (shape, r) else none) = some (xs, w)
  rw [hread]
  simp [hsort]

private theorem readDimensions_prefix (P : PrimeSpace) (n a : Dimensions P) (w : Word) :
    readDimensions (shapeOf P n) (encodeDimensions P a ++ w) =
      some ((primeOrder P).map a, w) := by
  have h := readList_prefix TimeModelSpec.readUnary TimeModelSpec.unary
    (xs := (primeOrder P).map a) (fun x _ tail => readUnary_prefix x tail) w
  change TimeModelSpec.readList TimeModelSpec.readUnary ((primeOrder P).map _).length
    ((primeOrder P).flatMap (fun p => TimeModelSpec.unary (a p)) ++ w) = _
  simpa only [List.length_map, List.flatMap_map] using h

private theorem flatMap_ofFn {α β : Type} {n : Nat} (f : Fin n → α) (g : α → List β) :
    (List.ofFn f).flatMap g = (List.finRange n).flatMap (fun i => g (f i)) := by
  have h : List.ofFn f = (List.finRange n).map f := by
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  rw [h, List.flatMap_map]

private theorem encodeMatrices_of {P : PrimeSpace} {a b : Dimensions P} (M : Dense P a b) :
    encodeMatrices (matricesOf M) = encodeDense M := by
  simp only [encodeMatrices, matricesOf, encodeDense, List.flatMap_map]
  apply congrArg (fun f => (primeOrder P).flatMap f)
  funext p
  simp only [matrixRows, residues, flatMap_ofFn]

private theorem readMatrixBlock_prefix {p : Nat} [NeZero p] {a b : Nat}
    (M : Matrix (ZMod p) a b) (w : Word) :
    TimeModelSpec.readList (fun bits => do
      let (c, rest) ← readScalar p bits
      let (xs, tail) ← TimeModelSpec.readList (readScalar p) a rest
      pure (MatrixRow.mk c xs, tail)) b
      ((matrixRows M).flatMap (fun row => TimeModelSpec.unary row.constant ++
        row.coefficient.flatMap TimeModelSpec.unary) ++ w) = some (matrixRows M, w) := by
  have h := readList_prefix
    (fun bits => do
      let (c, rest) ← readScalar p bits
      let (xs, tail) ← TimeModelSpec.readList (readScalar p) a rest
      pure (MatrixRow.mk c xs, tail))
    (fun row => TimeModelSpec.unary row.constant ++ row.coefficient.flatMap TimeModelSpec.unary)
    (xs := matrixRows M) (by
      intro row hrow tail
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      rw [List.append_assoc]
      simp [readScalar_prefix, readResidues_prefix]) w
  simpa only [matrixRows, List.length_ofFn] using h

private theorem readMatrices_prefix {P : PrimeSpace} {a b n : Dimensions P}
    (M : Dense P a b) (w : Word) :
    readMatrices (shapeOf P n) ((primeOrder P).map a) ((primeOrder P).map b)
      (encodeDense M ++ w) = some (matricesOf M, w) := by
  rw [← encodeMatrices_of]
  simp only [readMatrices, shapeOf, encodeMatrices, matricesOf, List.flatMap_map, List.zip_map']
  apply readBy_map_prefix
  intro p _ tail
  exact readMatrixBlock_prefix (M p) tail

private theorem primeIndex_found {P : PrimeSpace} (p : P.primes) :
    ∃ i : Fin (primeOrder P).length, (primeOrder P)[i] = p ∧
      (List.range (shapeOf P P.dimension).length).find?
        (fun k => (item (shapeOf P P.dimension) k).1 == p.val) = some i.val := by
  have hp : p ∈ primeOrder P := Finset.mem_sort (· ≤ ·) |>.mpr (Finset.mem_univ _)
  have hlen : (shapeOf P P.dimension).length = (primeOrder P).length := List.length_map _
  have atIndex (i : Fin (primeOrder P).length) :
      item (shapeOf P P.dimension) i.val = ((primeOrder P)[i].val, P.dimension (primeOrder P)[i]) := by
    have hi : i.val < (shapeOf P P.dimension).length := by rw [hlen]; exact i.isLt
    unfold item
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_map _
  cases h : (List.range (shapeOf P P.dimension).length).find?
    (fun k => (item (shapeOf P P.dimension) k).1 == p.val) with
  | none =>
    obtain ⟨i, hi⟩ := List.get_of_mem hp
    have hi' : i.val < (shapeOf P P.dimension).length := by rw [hlen]; exact i.isLt
    have hi'' := (List.find?_eq_none.mp h) i.val (List.mem_range.mpr hi')
    rw [atIndex i, show (primeOrder P)[i] = p from hi] at hi''
    simp at hi''
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hi' : i < (primeOrder P).length := hlen ▸ hi
    let j : Fin (primeOrder P).length := ⟨i, hi'⟩
    have hfind : (item (shapeOf P P.dimension) i).1 == p.val :=
      List.find?_some (p := fun k => (item (shapeOf P P.dimension) k).1 == p.val) h
    change (item (shapeOf P P.dimension) j.val).1 == p.val at hfind
    rw [atIndex j, beq_iff_eq] at hfind
    exact ⟨j, Subtype.ext hfind, rfl⟩

theorem entryWord_agreement {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (hp : ∀ p : P.primes, p.val ∣ m - 1) (a : Dimensions P)
    (M : Dense P a P.dimension) (p : P.primes) (i : Fin (P.dimension p)) (j : Fin (a p)) :
    runWord m (Request.entry P a M p i j).encode = (Request.entry P a M p i j).result := by
  obtain ⟨idx, hidx, hfind⟩ := primeIndex_found p
  simp only [runWord, runWordOption, dispatch, Request.encode, Request.result, List.append_assoc, readUnary_prefix,
    Option.bind_eq_bind, Option.bind_some]
  rw [readShape_prefix hm P hp]
  simp only [Option.bind_eq_bind, Option.bind_some, runEntry]
  rw [readDimensions_prefix, show (shapeOf P P.dimension).map Prod.snd =
    (primeOrder P).map P.dimension by simp [shapeOf, List.map_map, Function.comp_def]]
  simp only [Option.bind_some]
  rw [readMatrices_prefix]
  simp only [Option.bind_some, readUnary_prefix, hfind]
  rw [show TimeModelSpec.unary j.val = TimeModelSpec.unary j.val ++ [] by simp]
  have hblock : (matricesOf M)[idx.val]? = some (matrixRows (M p)) := by
    unfold matricesOf
    rw [List.getElem?_map, List.getElem?_eq_getElem idx.isLt]
    exact congrArg (fun q : P.primes => some (matrixRows (M q))) hidx
  simp only [readUnary_prefix, Option.bind_some, hblock, matrixRows, List.getElem?_ofFn,
    dite_eq_left i.isLt, residues, dite_eq_left j.isLt, Option.pure_def, List.isEmpty_nil,
    ite_true, Option.getD_some]


private theorem row_unit {P : PrimeSpace} (p : P.primes) (f : P.Block p) (i : Fin (P.dimension p)) :
    rowFunctional p f (Pi.single i 1) = f i := by
  simp [rowFunctional, Pi.single_apply, mul_ite]

private theorem row_expansion {P : PrimeSpace} (p : P.primes)
    (g : P.Block p →ₗ[P.Scalar p] P.Scalar p) (x : P.Block p) :
    g x = ∑ i, g (Pi.single i 1) * x i := by
  have hx : (∑ i : Fin (P.dimension p), x i • Pi.single i (1 : P.Scalar p)) = x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hx]
  simp [map_sum, smul_eq_mul, mul_comm]

private theorem all_residues_zero {p n : Nat} (f : Fin n → ZMod p) :
    ((residues f).all (· == 0)) = true ↔ ∀ i, f i = 0 := by
  simp [List.all_eq_true, residues, ZMod.val_eq_zero]

private theorem normalizeRow_agreement {P : PrimeSpace} (p : P.primes)
    (f : P.Block p) (rhs : P.Scalar p) :
    encodeRow (normalizeRow p.val rhs.val (residues f)) =
      encodeEquation (FiniteDecisionSpec.makeEquation P p (rowFunctional p f) rhs) := by
  unfold FiniteDecisionSpec.makeEquation
  split
  · rename_i h
    have hz (i : Fin (P.dimension p)) : f i = 0 := by
      have hi := List.find?_eq_none.mp h i (by simp [blockCoordinates])
      simpa [row_unit] using hi
    have hall := (all_residues_zero f).mpr hz
    by_cases hb : rhs = 0 <;>
      simp only [normalizeRow, hall, beq_iff_eq, ZMod.val_eq_zero, hb,
        if_pos, ite_false, encodeRow, encodeEquation]
  · rename_i i h
    have hn : f i ≠ 0 := by
      simpa [row_unit] using List.find?_some h
    have hf : (residues f).all (· == 0) = false := Bool.eq_false_iff.mpr fun ha =>
      hn ((all_residues_zero f).mp ha i)
    simp only [normalizeRow, hf, Bool.false_eq_true, ite_false, encodeRow, encodeEquation, row_unit]
    exact congrArg (fun w => true :: (TimeModelSpec.unary p.val ++
      TimeModelSpec.unary rhs.val ++ w)) (flatMap_ofFn _ _)

private theorem pullBlock_agreement {P : PrimeSpace} {a : Dimensions P}
    (p : P.primes) (M : Matrix (P.Scalar p) (a p) (P.dimension p))
    (g : P.Block p →ₗ[P.Scalar p] P.Scalar p) (rhs : P.Scalar p) :
    encodeRow (pullBlock (makeScalarTable p.val (P.isPrime _ p.property)) (a p) (matrixRows M)
      rhs.val (residues fun i => g (Pi.single i 1))) =
      encodeEquation (FiniteDecisionSpec.makeEquation (⟨P.primes, P.isPrime, a⟩ : PrimeSpace) p
        (rowFunctional (P := (⟨P.primes, P.isPrime, a⟩ : PrimeSpace)) p
          (fun j => g (fun i => M.coeff i j))) (rhs - g M.offset)) := by
  rw [← normalizeRow_agreement]
  unfold pullBlock
  have hOff : (matrixRows M).map MatrixRow.constant = residues M.offset := by
    simp [matrixRows, residues, Function.comp_def]
  have hCol (j : Fin (a p)) :
      (matrixRows M).map (fun row => item row.coefficient j.val) =
        residues (fun i => M.coeff i j) := by
    simp only [matrixRows, List.map_ofFn, Function.comp_def]
    apply congrArg List.ofFn
    funext i
    exact item_residues (M.coeff i) j
  rw [hOff, dot_residues, ← row_expansion p g, scalar_sub]
  change encodeRow (normalizeRow p.val (rhs - g M.offset).val _) = _
  congr 2
  rw [range_ofFn, List.map_ofFn]
  unfold residues
  apply congrArg List.ofFn
  funext j
  change dot _ (residues fun i => g (Pi.single i 1))
    ((matrixRows M).map (fun row => item row.coefficient j.val)) = _
  rw [hCol, dot_residues, ← row_expansion p g]

private theorem readRow_prefix {P : PrimeSpace} (e : Equation P) (w : Word) :
    readRow (shapeOf P P.dimension) (encodeEquation e ++ w) =
      some ((match e with
        | .identity => .identity
        | .contradiction => .contradiction
        | .linear p f _ rhs => .linear p.val rhs.val (residues fun i => f (Pi.single i 1))), w) := by
  cases e with
  | identity => rfl
  | contradiction => rfl
  | linear p f hn rhs =>
    have hblock :
        (shapeOf P P.dimension).find? (fun (q, _) => p.val == q) = some (p.val, P.dimension p) := by
      unfold shapeOf
      rw [List.find?_map]
      have hfind : (primeOrder P).find? (fun q => p.val == q.val) = some p := by
        cases hh : (primeOrder P).find? (fun q => p.val == q.val) with
        | none =>
          exact False.elim (List.find?_eq_none.mp hh p (by simp [primeOrder]) (by simp))
        | some q =>
          have hpq : p.val = q.val := beq_iff_eq.mp (List.find?_some (p := fun q : P.primes => p.val == q.val) hh)
          rw [Subtype.ext hpq]
      rw [show ((fun r : Nat × Nat => p.val == r.1) ∘
        (fun q : P.primes => (q.val, P.dimension q))) = (fun q => p.val == q.val) from rfl, hfind]
      rfl
    have hnon : (residues fun i => f (Pi.single i 1)).all (· == 0) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      apply hn
      apply LinearMap.ext
      intro x
      rw [row_expansion p f]
      simp [(all_residues_zero _).mp h]
    simp only [encodeEquation, List.cons_append, readRow, List.append_assoc, readUnary_prefix,
      Option.bind_eq_bind, Option.bind_some, hblock, readScalar_prefix]
    rw [← flatMap_ofFn (fun i : Fin (P.dimension p) => (f (Pi.single i 1)).val)]
    rw [show (List.ofFn fun i : Fin (P.dimension p) => (f (Pi.single i 1)).val) =
      residues (fun i => f (Pi.single i 1)) from rfl, readResidues_prefix]
    simp only [Option.bind_some, hnon, Bool.false_eq_true, ite_false]

theorem pullWord_agreement {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (hp : ∀ p : P.primes, p.val ∣ m - 1) (a : Dimensions P)
    (M : Dense P a P.dimension) (e : Equation P) :
    runWord m (Request.pull P a M e).encode = (Request.pull P a M e).result := by
  simp only [runWord, runWordOption, dispatch, Request.encode, Request.result, List.append_assoc, readUnary_prefix,
    Option.bind_eq_bind, Option.bind_some]
  rw [readShape_prefix hm P hp]
  simp only [Option.bind_some, runPull, Option.bind_eq_bind]
  rw [readDimensions_prefix, show (shapeOf P P.dimension).map Prod.snd =
    (primeOrder P).map P.dimension by simp [shapeOf, List.map_map, Function.comp_def]]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readMatrices_prefix]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [show encodeEquation e = encodeEquation e ++ [] by simp, readRow_prefix]
  cases e with
  | identity => rfl
  | contradiction => rfl
  | linear p f hn rhs =>
    obtain ⟨idx, hidx, hfind⟩ := primeIndex_found p
    simp only [Option.bind_some, pullRowNumeric, Option.bind_eq_bind,
      dictionary_found hm (P.isPrime p.val p.property) (hp p), hfind]
    have hblock : (matricesOf M)[idx.val]? = some (matrixRows (M p)) := by
      unfold matricesOf
      rw [List.getElem?_map, List.getElem?_eq_getElem idx.isLt]
      exact congrArg (fun q : P.primes => some (matrixRows (M q))) hidx
    have hdim : ((primeOrder P).map a)[idx.val]? = some (a p) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem idx.isLt]
      exact congrArg (fun q : P.primes => some (a q)) hidx
    simp only [hdim, hblock, Option.bind_some, Option.pure_def, List.isEmpty_nil,
      ite_true, Option.getD_some, List.cons.injEq, true_and]
    exact pullBlock_agreement p (M p) f rhs

/-- The executable word kernels agree with the typed affine specification. -/
theorem runWord_agreement {m : Nat} (hm : 3 ≤ m) (r : Request)
    (hp : ∀ p ∈ r.space, p ∣ m - 1) : runWord m r.encode = r.result := by
  cases r with
  | entry P a M p i j => exact entryWord_agreement hm (fun q => hp _ q.property) a M p i j
  | pull P a M e => exact pullWord_agreement hm (fun q => hp _ q.property) a M e

end RoundTrip

section ExactDecoding

open TimeModelSpec (readList readUnary unary)

private theorem readList_fields {α β : Type} (read : Reader α) (value : β → α)
    (write : β → Word)
    (hread : ∀ w a rest, read w = some (a, rest) →
      ∃ b, a = value b ∧ w = write b ++ rest)
    {n : Nat} {w rest : Word} {as : List α} (h : readList read n w = some (as, rest)) :
    ∃ b : Fin n → β, as = List.ofFn (value ∘ b) ∧
      w = (List.ofFn b).flatMap write ++ rest := by
  induction n generalizing w as rest with
  | zero =>
    simp only [readList, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨Fin.elim0, by simp [← h.1], by simp [h.2]⟩
  | succ n ih =>
    simp only [readList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, mid⟩, ha, ⟨bs, tail⟩, hb, hc⟩ := h
    obtain ⟨b, rfl, rfl⟩ := hread _ _ _ ha
    obtain ⟨f, rfl, he⟩ := ih hb
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨Fin.cons b f, ?_, ?_⟩
    · simp [List.ofFn_succ, Function.comp_def, Fin.cons_succ]
    · change mid = _ at he
      simp [List.ofFn_succ, Fin.cons_succ, he, List.append_assoc]

private theorem readBy_fields {α β : Type} [DecidableEq α] {γ : α → Type}
    (read : α → Reader β) (value : (a : α) → γ a → β) (write : (a : α) → γ a → Word)
    (hread : ∀ a w b rest, read a w = some (b, rest) →
      ∃ c, b = value a c ∧ w = write a c ++ rest)
    (defaultField : ∀ a, γ a) {shape : List α} (nd : shape.Nodup)
    {w rest : Word} {bs : List β} (h : readBy read shape w = some (bs, rest)) :
    ∃ f : ∀ a, γ a, bs = shape.map (fun a => value a (f a)) ∧
      w = shape.flatMap (fun a => write a (f a)) ++ rest := by
  induction shape generalizing w bs rest with
  | nil =>
    simp only [readBy, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨defaultField, by simpa using h.1.symm, by simpa using h.2⟩
  | cons a shape ih =>
    simp only [readBy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, mid⟩, hb, ⟨cs, tail⟩, hc, hd⟩ := h
    obtain ⟨c, rfl, rfl⟩ := hread _ _ _ _ hb
    obtain ⟨f, rfl, he⟩ := ih (List.nodup_cons.mp nd).2 hc
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    have hx (x : α) (hm : x ∈ shape) : x ≠ a :=
      fun h => (List.nodup_cons.mp nd).1 (h ▸ hm)
    refine ⟨Function.update f a c, ?_, ?_⟩
    · simp only [List.map_cons, Function.update_self, List.cons.injEq, true_and]
      exact List.map_congr_left (fun x hm => by rw [Function.update_of_ne (hx x hm)])
    · change mid = _ at he
      simp only [List.flatMap_cons, Function.update_self, he, List.append_assoc]
      have hw : shape.flatMap (fun x => write x (f x)) =
          shape.flatMap (fun x => write x (Function.update f a c x)) := by
        exact List.flatMap_congr (fun x hm => by rw [Function.update_of_ne (hx x hm)])
      rw [hw]

private theorem dictionary_prime {m p : Nat} {T : ScalarTable}
    (h : dictionary (dictionaries m) p = some T) : p.Prime ∧ p ∣ m - 1 := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  have hp := List.find?_some (p := fun row : ScalarTable => row.prime == p) h
  have he : q.val = p := beq_iff_eq.mp hp
  exact he ▸ (allowedPrime_spec.mp q.property).2

private theorem encodeSpace_of {P : PrimeSpace} :
    encodeSpace P = unary (shapeOf P P.dimension).length ++
      (shapeOf P P.dimension).flatMap (fun (p, n) => unary p ++ unary n) := by
  unfold encodeSpace encodeList shapeOf
  rw [List.length_map, List.flatMap_map]

private theorem readShape_exact {m : Nat} {w rest : Word} {shape : Shape}
    (h : readShape (dictionaries m) w = some (shape, rest)) :
    ∃ P : PrimeSpace, (∀ p ∈ P.primes, p ∣ m - 1) ∧
      shape = shapeOf P P.dimension ∧ w = encodeSpace P ++ rest := by
  unfold readShape readCounted at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨raw, tail⟩, ⟨⟨n, body⟩, hn, hr⟩, hs⟩ := h
  change (if (raw.map Prod.fst).Pairwise (· < ·) then some (raw, tail) else none) =
    some (shape, rest) at hs
  have hsort : (raw.map Prod.fst).Pairwise (· < ·) := by
    split at hs
    · assumption
    · contradiction
  rw [if_pos hsort] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  let β := {p : Nat // p ∈ allowedPrimes m} × Nat
  let value : β → Nat × Nat := fun r => (r.1.val, r.2)
  let write : β → Word := fun r => unary r.1.val ++ unary r.2
  have entry {w : Word} {r : Nat × Nat} {t : Word}
      (he : (do
        let (p, next) ← readUnary w
        let _ ← dictionary (dictionaries m) p
        let (d, tail) ← readUnary next
        pure ((p, d), tail)) = some (r, t)) :
      ∃ b : β, r = value b ∧ w = write b ++ t := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨p, next⟩, hp, T, hT, ⟨d, tail⟩, hd, hr⟩ := he
    simp only [Option.pure_def, Option.some.injEq] at hr
    cases hr
    have hm := dictionary_prime hT
    have hlt : p < m := by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hT)
      have he : q.val = p := beq_iff_eq.mp
        (List.find?_some (p := fun row : ScalarTable => row.prime == p) hT)
      exact he ▸ (allowedPrime_spec.mp q.property).1
    change readUnary next = _ at hd
    exact ⟨(⟨p, allowedPrime_spec.mpr ⟨hlt, hm⟩⟩, d), rfl,
      by rw [readUnary_exact.mp hp, readUnary_exact.mp hd]; simp [write, List.append_assoc]⟩
  obtain ⟨a, ha, hb⟩ := readList_fields _ value write (fun _ _ _ => entry) hr
  have had (p : Nat) (hp : p ∈ raw.map Prod.fst) : p.Prime ∧ p ∣ m - 1 := by
    rw [ha, List.map_ofFn] at hp
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hp
    change (a i).1.val = p at hi
    exact hi ▸ (allowedPrime_spec.mp (a i).1.property).2
  let P : PrimeSpace :=
    ⟨(raw.map Prod.fst).toFinset, fun p hp => (had p (List.mem_toFinset.mp hp)).1,
      fun p => ((raw.find? fun r => r.1 == p.val).map Prod.snd).getD 0⟩
  have hpOrder : (primeOrder P).map Subtype.val = raw.map Prod.fst := by
    have h₀ : ((primeOrder P).map Subtype.val).SortedLT :=
      ((Finset.sortedLT_sort (Finset.univ : Finset P.primes)).pairwise.map
        (fun p : P.primes => p.val) (fun _ _ h => h)).sortedLT
    exact h₀.eq_of_mem_iff (List.sortedLT_iff_pairwise.mpr hsort) (by simp [P])
  have huniq : ∀ {rs : Shape}, (rs.map Prod.fst).Pairwise (· < ·) →
      ∀ r ∈ rs, ∀ s ∈ rs, r.1 = s.1 → r = s := by
    intro rs hs
    induction rs with
    | nil => simp
    | cons a as ih =>
      simp only [List.pairwise_map, List.pairwise_cons, List.mem_cons] at hs ⊢
      intro r hr s ht he
      rcases hr with rfl | hr <;> rcases ht with rfl | ht
      · rfl
      · exact ((hs.1 s ht).ne he).elim
      · exact ((hs.1 r hr).ne he.symm).elim
      · exact ih (List.pairwise_map.mpr hs.2) r hr s ht he
  have hrel (r : Nat × Nat) (hm : r ∈ raw) :
      (raw.find? fun s => s.1 == r.1) = some r := by
    cases he : raw.find? (fun s => s.1 == r.1) with
    | none => exact False.elim (List.find?_eq_none.mp he _ hm (by simp))
    | some s =>
      have hval := beq_iff_eq.mp (List.find?_some (p := fun s : Nat × Nat => s.1 == r.1) he)
      exact congrArg some (huniq hsort _ (List.mem_of_find?_eq_some he) _ hm hval)
  have hshape : shapeOf P P.dimension = raw := by
    let f := fun p : Nat => (p, ((raw.find? fun r => r.1 == p).map Prod.snd).getD 0)
    calc
      shapeOf P P.dimension = ((primeOrder P).map Subtype.val).map f := by
        simp only [shapeOf, List.map_map]
        rfl
      _ = raw := by
        rw [hpOrder, List.map_map]
        conv_rhs => rw [← List.map_id (l := raw)]
        apply List.map_congr_left
        intro r hm
        simp [f, Function.comp_def, hrel r hm]
  refine ⟨P, fun p hm => (had p (List.mem_toFinset.mp hm)).2, hshape.symm, ?_⟩
  change body = _ at hb
  rw [readUnary_exact.mp hn, hb, encodeSpace_of, hshape, ha]
  simp only [List.length_ofFn, List.append_assoc]
  rw [show List.ofFn (value ∘ a) = (List.ofFn a).map value by rw [List.map_ofFn]]
  rw [List.flatMap_map]

private theorem readScalar_exact {p : Nat} [NeZero p] {w rest : Word} {a : Nat}
    (h : readScalar p w = some (a, rest)) :
    ∃ b : ZMod p, a = b.val ∧ w = unary b.val ++ rest := by
  simp only [readScalar, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨b, tail⟩, hb, hc⟩ := h
  split at hc
  · rename_i hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨(b : ZMod p), (ZMod.val_natCast_of_lt hlt).symm,
      by simpa [ZMod.val_natCast_of_lt hlt] using readUnary_exact.mp hb⟩
  · contradiction

private theorem readResidues_exact {p n : Nat} [NeZero p] {w rest : Word} {xs : List Nat}
    (h : readList (readScalar p) n w = some (xs, rest)) :
    ∃ x : Fin n → ZMod p, xs = residues x ∧ w = (residues x).flatMap unary ++ rest := by
  obtain ⟨x, hx, hw⟩ := readList_fields (readScalar p) ZMod.val (unary ∘ ZMod.val)
    (fun _ _ _ => readScalar_exact) h
  refine ⟨x, hx, ?_⟩
  rw [residues, show (List.ofFn fun i => (x i).val) = (List.ofFn x).map ZMod.val by
    rw [List.map_ofFn]; rfl, List.flatMap_map]
  exact hw

private theorem readBy_map {α β γ : Type} (read : β → Reader γ) (f : α → β)
    (xs : List α) (w : Word) :
    readBy read (xs.map f) w = readBy (read ∘ f) xs w := by
  induction xs generalizing w with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, readBy, Function.comp_apply, ih]

private theorem readBy_const {α β : Type} (read : Reader β) (xs : List α) (w : Word) :
    readBy (fun _ => read) xs w = readList read xs.length w := by
  induction xs generalizing w with
  | nil => rfl
  | cons a as ih => simp only [List.length_cons, readBy, readList, ih]

private theorem readDimensions_exact {P : PrimeSpace} {n : Dimensions P} {w rest : Word}
    {xs : List Nat} (h : readDimensions (shapeOf P n) w = some (xs, rest)) :
    ∃ a : Dimensions P, xs = (primeOrder P).map a ∧ w = encodeDimensions P a ++ rest := by
  unfold readDimensions at h
  rw [shapeOf, List.length_map, ← readBy_const readUnary (primeOrder P)] at h
  exact readBy_fields (fun _ => readUnary) (fun _ d => d) (fun _ => unary)
      (fun _ w n t h => ⟨n, rfl, readUnary_exact.mp h⟩) (fun _ => 0)
      (Finset.sort_nodup (Finset.univ : Finset P.primes) (· ≤ ·)) h

private theorem readBlock_exact {p a b : Nat} [NeZero p] {w rest : Word} {rows : Block}
    (h : readList (fun bits => do
      let (c, tail) ← readScalar p bits
      let (xs, next) ← readList (readScalar p) a tail
      pure (MatrixRow.mk c xs, next)) b w = some (rows, rest)) :
    ∃ M : Matrix (ZMod p) a b, rows = matrixRows M ∧
      w = (matrixRows M).flatMap (fun row =>
        unary row.constant ++ row.coefficient.flatMap unary) ++ rest := by
  let val : ZMod p × (Fin a → ZMod p) → MatrixRow :=
    fun e => ⟨e.1.val, residues e.2⟩
  let enc : ZMod p × (Fin a → ZMod p) → Word :=
    fun e => unary e.1.val ++ (residues e.2).flatMap unary
  have cell {w t : Word} {row : MatrixRow} (hr : (do
        let (c, tail) ← readScalar p w
        let (xs, next) ← readList (readScalar p) a tail
        pure (MatrixRow.mk c xs, next)) = some (row, t)) :
      ∃ e, row = val e ∧ w = enc e ++ t := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨c, tail⟩, hc, ⟨xs, next⟩, hx, hy⟩ := hr
    obtain ⟨cs, rfl, hcw⟩ := readScalar_exact hc
    obtain ⟨x, rfl, hxw⟩ := readResidues_exact hx
    simp only [Option.pure_def, Option.some.injEq] at hy
    cases hy
    change tail = _ at hxw
    exact ⟨(cs, x), rfl, by rw [hcw, hxw]; simp [enc, List.append_assoc]⟩
  obtain ⟨xs, hx, hw⟩ := readList_fields _ val enc (fun _ _ _ => cell) h
  refine ⟨⟨fun i => (xs i).1, fun i => (xs i).2⟩, hx, ?_⟩
  rwa [matrixRows, show (List.ofFn fun i => val (xs i)) = (List.ofFn xs).map val by
      rw [List.map_ofFn]; rfl, List.flatMap_map]

private theorem readMatrices_exact {P : PrimeSpace} {a b n : Dimensions P} {w rest : Word}
    {mat : Matrices} (h : readMatrices (shapeOf P n) ((primeOrder P).map a)
      ((primeOrder P).map b) w = some (mat, rest)) :
    ∃ M : Dense P a b, mat = matricesOf M ∧ w = encodeDense M ++ rest := by
  unfold readMatrices at h
  simp only [shapeOf, List.zip_map', readBy_map, Function.comp_def] at h
  have hcarry := readBy_fields (γ := fun p : P.primes => Matrix (P.Scalar p) (a p) (b p))
    (fun p => readList (fun w => do
      let (c, rest) ← readScalar p.val w
      let (xs, tail) ← readList (readScalar p.val) (a p) rest
      pure (MatrixRow.mk c xs, tail)) (b p)) (fun _ => matrixRows)
    (fun _ M => (matrixRows M).flatMap (fun r => unary r.constant ++ r.coefficient.flatMap unary))
    (fun _ _ _ _ => readBlock_exact) (fun _ => ⟨fun _ => 0, fun _ _ => 0⟩)
    (Finset.sort_nodup (Finset.univ : Finset P.primes) (· ≤ ·)) h
  obtain ⟨M, hM, hw⟩ := hcarry
  refine ⟨M, hM, hw.trans ?_⟩
  rw [← encodeMatrices_of M]
  simp only [encodeMatrices, matricesOf, List.flatMap_map, Function.comp_def]

private theorem readRow_exact {P : PrimeSpace} {w rest : Word} {r : Row}
    (h : readRow (shapeOf P P.dimension) w = some (r, rest)) :
    ∃ e : Equation P, w = encodeEquation e ++ rest := by
  cases w with
  | nil => simp [readRow] at h
  | cons bit w =>
    cases bit
    · cases w with
      | nil => simp [readRow, readBit] at h
      | cons flag w =>
        simp only [readRow, readBit, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at h
        have ht : w = rest := h.2
        cases flag
        · exact ⟨.identity, by simpa [encodeEquation] using ht⟩
        · exact ⟨.contradiction, by simpa [encodeEquation] using ht⟩
    · simp only [readRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨p, mid⟩, hp, selected, hs, ⟨rhs, tail⟩, hb, ⟨xs, next⟩, hc, hd⟩ := h
      obtain ⟨q, _, hr⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hs)
      subst selected
      have hq : p = q.val := beq_iff_eq.mp (List.find?_some
        (p := fun r : Nat × Nat => p == r.1) hs)
      subst p
      obtain ⟨b, rfl, hbw⟩ := readScalar_exact hb
      obtain ⟨f, rfl, hfw⟩ := readResidues_exact hc
      split at hd
      · contradiction
      · rename_i hn
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨-, rfl⟩ := hd
        have hlin : rowFunctional q f ≠ 0 := by
          intro hz
          apply hn
          apply (all_residues_zero f).mpr
          intro i
          have hi := DFunLike.congr_fun hz (Pi.single i 1)
          simpa only [row_unit, LinearMap.zero_apply] using hi
        refine ⟨.linear q (rowFunctional q f) hlin b, ?_⟩
        change mid = _ at hbw
        change tail = _ at hfw
        rw [readUnary_exact.mp hp, hbw, hfw]
        simp [encodeEquation, row_unit, residues, flatMap_ofFn, List.append_assoc]


private theorem shape_dimensions (P : PrimeSpace) :
    (shapeOf P P.dimension).map Prod.snd = (primeOrder P).map P.dimension := by
  simp [shapeOf, List.map_map, Function.comp_def]

private theorem shape_zip_dimensions (P : PrimeSpace) (a : Dimensions P) :
    (shapeOf P P.dimension).zipWith (fun (p, _) n => (p, n)) ((primeOrder P).map a) =
      shapeOf P a := by
  simp only [shapeOf, List.zipWith_map, List.zipWith_self]

private theorem primeIndex_exact {P : PrimeSpace} {p i : Nat}
    (h : (List.range (shapeOf P P.dimension).length).find?
      (fun k => (item (shapeOf P P.dimension) k).1 == p) = some i) :
    ∃ hi : i < (primeOrder P).length, ((primeOrder P)[i]).val = p := by
  have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
  have he := beq_iff_eq.mp (List.find?_some
    (p := fun k => (item (shapeOf P P.dimension) k).1 == p) h)
  have hidx : i < (primeOrder P).length := by simpa [shapeOf] using hi
  refine ⟨hidx, ?_⟩
  unfold item at he
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at he
  simpa only [shapeOf, List.getElem_map] using he

private theorem entry_exact {P : PrimeSpace} {w out : Word}
    (h : runEntry (shapeOf P P.dimension) w = some (out, [])) :
    ∃ (a : Dimensions P) (M : Dense P a P.dimension) (p : P.primes)
      (i : Fin (P.dimension p)) (j : Fin (a p)),
      w = encodeDimensions P a ++ encodeDense M ++ unary p.val ++ unary i.val ++ unary j.val := by
  simp only [runEntry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ins, dTail⟩, hd, ⟨mat, mTail⟩, hm, ⟨p, pTail⟩, hp, k, hk,
    ⟨i, iTail⟩, hi, ⟨j, jTail⟩, hj, block, hBlock, row, hRow, val, hVal, hDone⟩ := h
  obtain ⟨a, rfl, he₁⟩ := readDimensions_exact hd
  rw [shape_dimensions] at hm
  obtain ⟨M, rfl, he₂⟩ := readMatrices_exact (b := P.dimension) hm
  obtain ⟨iK, hiK⟩ := primeIndex_exact hk
  let q := (primeOrder P)[k]
  have hBlock' : (matricesOf M)[k]? = some block := hBlock
  rw [matricesOf, List.getElem?_map, List.getElem?_eq_getElem iK, Option.map_some] at hBlock'
  have hB : matrixRows (M q) = block := Option.some.inj hBlock'
  subst block
  have hRow' : (matrixRows (M q))[i]? = some row := hRow
  obtain ⟨iR, hiR⟩ := List.getElem?_eq_some_iff.mp hRow'
  have hi' : i < P.dimension q := by simpa [matrixRows] using iR
  let i₀ : Fin (P.dimension q) := ⟨i, hi'⟩
  have hiRow : row = ⟨(M q).offset i₀ |>.val, residues ((M q).coeff i₀)⟩ := by
    simpa only [matrixRows, List.getElem_ofFn] using hiR.symm
  rw [hiRow] at hVal
  obtain ⟨hj', _⟩ := List.getElem?_eq_some_iff.mp hVal
  have hj₀ : j < a q := by simpa [residues] using hj'
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hDone
  have he₃ : mTail = unary p ++ pTail := readUnary_exact.mp hp
  have he₄ : pTail = unary i ++ iTail := readUnary_exact.mp hi
  have he₅ : iTail = unary j ++ jTail := readUnary_exact.mp hj
  change dTail = _ at he₂
  have hEnd : jTail = [] := hDone.2
  refine ⟨a, M, q, i₀, ⟨j, hj₀⟩, ?_⟩
  change q.val = p at hiK
  rw [he₁, he₂, he₃, he₄, he₅, hEnd, ← hiK]
  simp only [List.append_nil, List.append_assoc, q, i₀]

private theorem pull_exact {m : Nat} {P : PrimeSpace} {w out : Word}
    (h : runPull (dictionaries m) (shapeOf P P.dimension) w = some (out, [])) :
    ∃ (a : Dimensions P) (M : Dense P a P.dimension) (e : Equation P),
      w = encodeDimensions P a ++ encodeDense M ++ encodeEquation e := by
  simp only [runPull, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ins, dTail⟩, hd, ⟨mat, mTail⟩, hm, ⟨row, rTail⟩, hr, result, ho, hf⟩ := h
  obtain ⟨a, rfl, he₁⟩ := readDimensions_exact hd
  rw [shape_dimensions] at hm
  obtain ⟨M, _, he₂⟩ := readMatrices_exact (b := P.dimension) hm
  obtain ⟨e, he₃⟩ := readRow_exact hr
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  change dTail = _ at he₂
  change mTail = _ at he₃
  have hEnd : rTail = [] := hf.2
  refine ⟨a, M, e, ?_⟩
  simp only [he₁, he₂, he₃, hEnd, List.append_nil, List.append_assoc]

/-- Every successful parse is the exact encoding of a request from this tag
group, including the validity of all indices and the allowed prime labels. -/
theorem runWord_rejects {m : Nat} {w : Word}
    (hw : ¬ ∃ r : Request, (∀ p ∈ r.space, p ∣ m - 1) ∧ r.encode = w) :
    runWord m w = [] := by
  by_contra hn
  cases h : runWordOption m w with
  | none => exact hn (by simp [runWord, h])
  | some u =>
    clear hn
    unfold runWordOption at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨tag, mid⟩, ht, ⟨shape, rest⟩, hs, ⟨out, tail⟩, ho, hf⟩ := h
    obtain ⟨P, hP, rfl, he⟩ := readShape_exact hs
    have ht' : w = unary tag ++ mid := readUnary_exact.mp ht
    change mid = _ at he
    rw [ht', he] at hw
    change (if tail.isEmpty then some (true :: out) else none) = some u at hf
    have hz : tail = [] := by
      cases tail <;> simp at hf ⊢
    subst tail
    change dispatch (dictionaries m) (shapeOf P P.dimension) tag rest = some (out, []) at ho
    apply hw
    unfold dispatch at ho
    split at ho
    · obtain ⟨a, M, p, i, j, rfl⟩ := entry_exact ho
      exact ⟨.entry P a M p i j, hP, by simp only [Request.encode, List.append_assoc]⟩
    · obtain ⟨a, M, e, rfl⟩ := pull_exact ho
      exact ⟨.pull P a M e, hP, by simp only [Request.encode, List.append_assoc]⟩
    · contradiction

/-- The executable reference gives the specified words on all inputs. -/
theorem runWord_correct (m : Nat) (hm : 3 ≤ m) : Correct m (runWord m) :=
  ⟨fun r hr => runWord_agreement hm r hr, fun _ hw => runWord_rejects hw⟩

end ExactDecoding

section Storage

private theorem flatMap_length_le {α : Type*} (xs : List α) (f : α → Word) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  rw [List.length_flatMap]
  simpa [Nat.mul_comm] using
    (List.sum_le_length_nsmul (xs.map fun x => (f x).length) n (by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      exact h x hx))

/-- Bound the storage of an affine map between rounds by counting the encoded
offset and coefficients. A zero-width input still has one offset per output. -/
theorem encodeDense_length {P : PrimeSpace} {a b : Dimensions P} (M : Dense P a b)
    (n bound : Nat) (hp : ∀ p : P.primes, p.val ≤ bound)
    (ha : ∀ p, a p ≤ n) (hb : ∀ p, b p ≤ n) :
    (encodeDense M).length ≤ P.primes.card * (n * ((n + 1) * bound)) := by
  have scalarLen (p : P.primes) (x : P.Scalar p) : (TimeModelSpec.unary x.val).length ≤ bound := by
    simp only [TimeModelSpec.unary, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, Nat.zero_add]
    exact (ZMod.val_lt x).trans_le (hp p)
  unfold encodeDense
  have hlen : ((Finset.univ : Finset P.primes).sort (· ≤ ·)).length = P.primes.card := by simp
  rw [← hlen]
  apply flatMap_length_le
  intro p _
  have h := flatMap_length_le (List.finRange (b p)) (fun i =>
    TimeModelSpec.unary ((M p).offset i).val ++
      (List.finRange (a p)).flatMap fun j => TimeModelSpec.unary ((M p).coeff i j).val)
    ((n + 1) * bound) (by
      intro i _
      rw [List.length_append]
      have hcoeff := flatMap_length_le (List.finRange (a p))
        (fun j => TimeModelSpec.unary ((M p).coeff i j).val) bound
        (by intro j _; exact scalarLen p _)
      rw [List.length_finRange] at hcoeff
      calc
        _ ≤ bound + a p * bound := Nat.add_le_add (scalarLen p _) hcoeff
        _ ≤ (n + 1) * bound := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm bound]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (ha p)) _)
  rw [List.length_finRange] at h
  exact h.trans (Nat.mul_le_mul_right _ (hb p))

end Storage


namespace StackProgram

open Turing.TM2.Stmt

variable {K σ : Type} {Γ : K → Type}

/-- The data of a stack machine configuration while it is inside a subprogram. -/
abbrev Data (Γ : K → Type) (σ : Type) := σ × (∀ k, List (Γ k))

inductive Instruction (Γ : K → Type) (σ : Type) where
  | push (k : K) (f : σ → Γ k)
  | pop (k : K) (f : σ → Option (Γ k) → σ)
  | peek (k : K) (f : σ → Option (Γ k) → σ)
  | load (f : σ → σ)

def Instruction.step [DecidableEq K] (a : Instruction Γ σ) (s : Data Γ σ) : Data Γ σ :=
  match a with
  | .push k f => (s.1, Function.update s.2 k (f s.1 :: s.2 k))
  | .pop k f => (f s.1 (s.2 k).head?, Function.update s.2 k (s.2 k).tail)
  | .peek k f => (f s.1 (s.2 k).head?, s.2)
  | .load f => (f s.1, s.2)

def Instruction.code {Λ : Type} (a : Instruction Γ σ) (next : Turing.TM2.Stmt Γ Λ σ) :
    Turing.TM2.Stmt Γ Λ σ :=
  match a with
  | .push k f => .push k f next
  | .pop k f => .pop k f next
  | .peek k f => .peek k f next
  | .load f => .load f next

/-- Structured finite stack code. The guard only reads the finite state. -/
inductive Program (Γ : K → Type) (σ : Type) where
  | atom (a : Instruction Γ σ)
  | seq (left right : Program Γ σ)
  | ite (guard : σ → Bool) (yes no : Program Γ σ)
  | while (guard : σ → Bool) (body : Program Γ σ)

namespace Program

/-- One finite label per instruction or guard. The constructors of the label
type record which subprogram owns an instruction. -/
@[reducible] def Label : Program Γ σ → Type
  | .atom _ => Unit
  | .seq a b => a.Label ⊕ b.Label
  | .ite _ a b => Option (a.Label ⊕ b.Label)
  | .while _ a => Option a.Label

@[instance_reducible] def labelFinite : (p : Program Γ σ) → Fintype p.Label
  | .atom _ => inferInstanceAs (Fintype Unit)
  | .seq a b => letI := a.labelFinite; letI := b.labelFinite; inferInstanceAs (Fintype (_ ⊕ _))
  | .ite _ a b => letI := a.labelFinite; letI := b.labelFinite
                  inferInstanceAs (Fintype (Option (_ ⊕ _)))
  | .while _ a => letI := a.labelFinite; inferInstanceAs (Fintype (Option _))

def start : (p : Program Γ σ) → p.Label
  | .atom _ => ()
  | .seq a _ => Sum.inl a.start
  | .ite .. => none
  | .while .. => none

def code {Λ : Type} : (p : Program Γ σ) → (p.Label → Λ) → Λ →
    p.Label → Turing.TM2.Stmt Γ Λ σ
  | .atom a, _, exit, _ => a.code (goto (fun _ => exit))
  | .seq a b, j, exit, l => match l with
    | .inl u => a.code (j ∘ Sum.inl) (j (.inr b.start)) u
    | .inr v => b.code (j ∘ Sum.inr) exit v
  | .ite g a b, j, exit, l => match l with
    | none => branch g (goto (fun _ => j (some (.inl a.start))))
        (goto (fun _ => j (some (.inr b.start))))
    | some (.inl u) => a.code (j ∘ some ∘ Sum.inl) exit u
    | some (.inr v) => b.code (j ∘ some ∘ Sum.inr) exit v
  | .while g a, j, exit, l => match l with
    | none => branch g (goto (fun _ => j (some a.start))) (goto (fun _ => exit))
    | some u => a.code (j ∘ some) (j none) u

variable [DecidableEq K]

/-- A finite execution and its cost, counting the same steps as the TM2 code:
one per primitive instruction or guard evaluation. -/
inductive Executes : Program Γ σ → Data Γ σ → Data Γ σ → Nat → Prop
  | atom (a : Instruction Γ σ) (s : Data Γ σ) : Executes (.atom a) s (a.step s) 1
  | seq {a b : Program Γ σ} {s t u : Data Γ σ} {i j : Nat}
      (ha : Executes a s t i) (hb : Executes b t u j) : Executes (.seq a b) s u (i + j)
  | yes {g : σ → Bool} {a b : Program Γ σ} {s t : Data Γ σ} {i : Nat}
      (hg : g s.1 = true) (ha : Executes a s t i) : Executes (.ite g a b) s t (i + 1)
  | no {g : σ → Bool} {a b : Program Γ σ} {s t : Data Γ σ} {i : Nat}
      (hg : g s.1 = false) (hb : Executes b s t i) : Executes (.ite g a b) s t (i + 1)
  | stop {g : σ → Bool} {a : Program Γ σ} {s : Data Γ σ}
      (hg : g s.1 = false) : Executes (.while g a) s s 1
  | more {g : σ → Bool} {a : Program Γ σ} {s t u : Data Γ σ} {i j : Nat}
      (hg : g s.1 = true) (ha : Executes a s t i) (hr : Executes (.while g a) t u j) :
      Executes (.while g a) s u (j + (i + 1))

abbrev cfg {Λ : Type} (label : Λ) (d : Data Γ σ) : Turing.TM2.Cfg Γ Λ σ :=
  ⟨some label, d.1, d.2⟩

abbrev Runs {Λ : Type} (P : Λ → Turing.TM2.Stmt Γ Λ σ)
    (s t : Turing.TM2.Cfg Γ Λ σ) (n : Nat) :=
  Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step P) s (some t) n)

theorem Runs.one {Λ : Type} {P : Λ → Turing.TM2.Stmt Γ Λ σ}
    {s t : Turing.TM2.Cfg Γ Λ σ} (h : Turing.TM2.step P s = some t) :
    Runs P s t 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem Runs.trans {Λ : Type} {P : Λ → Turing.TM2.Stmt Γ Λ σ}
    {s t u : Turing.TM2.Cfg Γ Λ σ} {i j : Nat}
    (h : Runs P s t i) (h' : Runs P t u j) : Runs P s u (i + j) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  rw [Nat.add_comm]
  exact ⟨h.trans _ _ _ _ _ _ h'⟩

/-- Every verified run of the structured code is a run of its literal TM2
instructions, with the very same bound. The ambient code at the exit is free. -/
theorem Executes.toRuns {Λ : Type} {p : Program Γ σ} {s t : Data Γ σ} {n : Nat}
    (h : Executes p s t n) (P : Λ → Turing.TM2.Stmt Γ Λ σ) (j : p.Label → Λ) (exit : Λ)
    (hc : ∀ l, P (j l) = p.code j exit l) :
    Runs P (cfg (j p.start) s) (cfg exit t) n := by
  induction h generalizing exit with
  | atom a s =>
    apply Runs.one
    rw [Turing.TM2.step, hc]
    cases a <;> rfl
  | @seq a b s t u i k ha hb ia ib =>
    have h₁ := ia (j ∘ Sum.inl) (j (.inr b.start)) (fun l => hc (.inl l))
    have h₂ := ib (j ∘ Sum.inr) exit (fun l => hc (.inr l))
    exact h₁.trans h₂
  | @yes g a b s t i hg hbody ih =>
    have h₀ : Runs P (cfg (j none) s) (cfg (j (some (.inl a.start))) s) 1 := by
      apply Runs.one
      rw [Turing.TM2.step, hc]
      simp [code, hg]
    have h₁ := ih (j ∘ some ∘ Sum.inl) exit (fun l => hc (some (.inl l)))
    rw [Nat.add_comm]
    exact h₀.trans h₁
  | @no g a b s t i hg hbody ih =>
    have h₀ : Runs P (cfg (j none) s) (cfg (j (some (.inr b.start))) s) 1 := by
      apply Runs.one
      rw [Turing.TM2.step, hc]
      simp [code, hg]
    have h₁ := ih (j ∘ some ∘ Sum.inr) exit (fun l => hc (some (.inr l)))
    rw [Nat.add_comm]
    exact h₀.trans h₁
  | @stop g a s hg =>
    apply Runs.one
    rw [Turing.TM2.step, hc]
    simp [start, code, hg]
  | @more g a s t u i k hg ha htail ia it =>
    have h₀ : Runs P (cfg (j none) s) (cfg (j (some a.start)) s) 1 := by
      apply Runs.one
      rw [Turing.TM2.step, hc]
      simp [code, hg]
    have h₁ := ia (j ∘ some) (j none) (fun l => hc (some l))
    have h₂ := it j exit hc
    rw [Nat.add_comm k (i + 1), Nat.add_comm i 1]
    exact (h₀.trans h₁).trans h₂

def clearStack (k : K) (load : σ → Option (Γ k) → σ) (seen : σ → Bool) : Program Γ σ :=
  .seq (.atom (.peek k load))
    (.while seen (.seq (.atom (.pop k (fun s _ => s))) (.atom (.peek k load))))

/-- Clear a stack using one initial peek, a guard/pop/peek per stored cell,
and a final guard. The other stacks retain their contents. -/
theorem executes_clearStack (k : K) (load : σ → Option (Γ k) → σ) (seen : σ → Bool)
    (hseen : ∀ c a, seen (load c a) = a.isSome)
    (hover : ∀ c a b, load (load c a) b = load c b)
    (c : σ) (s : ∀ k, List (Γ k)) :
    Executes (clearStack k load seen) (c, s) (load c none, Function.update s k [])
      (3 * (s k).length + 2) := by
  let pop : Program Γ σ := .atom (.pop k (fun s _ => s))
  let peek : Program Γ σ := .atom (.peek k load)
  have loop (xs : List (Γ k)) (s : ∀ k, List (Γ k)) (hs : s k = xs) :
      Executes (.while seen (.seq pop peek)) (load c xs.head?, s)
        (load c none, Function.update s k []) (3 * xs.length + 1) := by
    induction xs generalizing s with
    | nil =>
      rw [show Function.update s k [] = s from
        (Function.update_eq_self_iff (f := s)).2 hs.symm]
      exact .stop (by simp [hseen])
    | cons a xs ih =>
      have next := ih (Function.update s k xs) (Function.update_self k xs s)
      rw [Function.update_idem] at next
      have body : Executes (.seq pop peek) (load c (some a), s)
          (load c xs.head?, Function.update s k xs) (1 + 1) := by
        refine .seq (.atom _ _) ?_
        simpa [pop, peek, Instruction.step, hs, Function.update_self, hover] using
          (Executes.atom (.peek k load) (load c (some a), Function.update s k xs))
      have h := Executes.more (g := seen) (by simp [hseen]) body next
      simpa [List.length_cons, Nat.mul_succ, Nat.add_assoc] using h
  have start := Executes.atom (.peek k load) (c, s)
  have h := Executes.seq start (loop (s k) s rfl)
  rw [show 3 * (s k).length + 2 = 1 + (3 * (s k).length + 1) by omega]
  exact h

def transferStack (src dst : K) (load : σ → Option (Γ src) → σ) (seen : σ → Bool)
    (put : σ → Γ dst) : Program Γ σ :=
  .seq (.atom (.peek src load)) (.while seen
    (.seq (.atom (.push dst put)) (.seq (.atom (.pop src (fun s _ => s)))
      (.seq (.atom (.peek src load)) (.atom (.load id))))))

/-- Transfer all cells to the destination, reversing their order. -/
theorem executes_transferStack (src dst : K) (load : σ → Option (Γ src) → σ)
    (seen : σ → Bool) (put : σ → Γ dst) (enc : Γ src → Γ dst) (hne : src ≠ dst)
    (hseen : ∀ c a, seen (load c a) = a.isSome)
    (hover : ∀ c a b, load (load c a) b = load c b)
    (hput : ∀ c a, put (load c (some a)) = enc a)
    (c : σ) (s : ∀ k, List (Γ k)) :
    Executes (transferStack src dst load seen put) (c, s)
      (load c none, Function.update (Function.update s dst (((s src).map enc).reverse ++ s dst))
        src []) (5 * (s src).length + 2) := by
  let push : Program Γ σ := .atom (.push dst put)
  let pop : Program Γ σ := .atom (.pop src (fun s _ => s))
  let peek : Program Γ σ := .atom (.peek src load)
  let pass : Program Γ σ := .atom (.load id)
  have loop (xs : List (Γ src)) (s : ∀ k, List (Γ k)) (hs : s src = xs) :
      Executes (.while seen (.seq push (.seq pop (.seq peek pass)))) (load c xs.head?, s)
        (load c none, Function.update (Function.update s dst ((xs.map enc).reverse ++ s dst))
          src []) (5 * xs.length + 1) := by
    induction xs generalizing s with
    | nil =>
      simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self,
        List.head?_nil, List.length_nil, Nat.mul_zero, Nat.zero_add]
      rw [show Function.update s src [] = s from (Function.update_eq_self_iff (f := s)).2 hs.symm]
      exact .stop (by simp [hseen])
    | cons a xs ih =>
      let t := Function.update s dst (enc a :: s dst)
      let u := Function.update t src xs
      have hbody : Executes (.seq push (.seq pop (.seq peek pass))) (load c (some a), s)
          (load c xs.head?, u) (1 + (1 + (1 + 1))) := by
        have h₁ : Executes push (load c (some a), s) (load c (some a), t) 1 := by
          simpa [push, t, Instruction.step, hput] using
            (Executes.atom (.push dst put) (load c (some a), s))
        have h₂ : Executes pop (load c (some a), t) (load c (some a), u) 1 := by
          simpa [pop, u, t, Instruction.step, Function.update_of_ne hne, hs] using
            (Executes.atom (.pop src (fun s _ => s)) (load c (some a), t))
        have h₃ : Executes peek (load c (some a), u) (load c xs.head?, u) 1 := by
          simpa [peek, u, Instruction.step, Function.update_self, hover] using
            (Executes.atom (.peek src load) (load c (some a), u))
        exact .seq h₁ (.seq h₂ (.seq h₃ (.atom _ _)))
      have htail := ih u (Function.update_self src xs t)
      have hu : u dst = enc a :: s dst := by
        simp [u, t, Function.update_of_ne hne.symm, Function.update_self]
      rw [hu] at htail
      have hfinal :
        Function.update (Function.update u dst ((xs.map enc).reverse ++ enc a :: s dst)) src [] =
        Function.update (Function.update s dst (((a :: xs).map enc).reverse ++ s dst)) src [] := by
        simp only [u, t, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        funext k
        by_cases hks : k = src
        · subst k
          simp [Function.update_of_ne hne, Function.update_self]
        by_cases hkd : k = dst
        · subst k
          simp [Function.update_of_ne hne.symm, Function.update_self]
        simp [Function.update_of_ne hks, Function.update_of_ne hkd]
      rw [hfinal] at htail
      have h := Executes.more (g := seen) (by simp [hseen]) hbody htail
      simpa [List.length_cons, Nat.mul_succ, Nat.add_assoc] using h
  have start := Executes.atom (.peek src load) (c, s)
  have h := Executes.seq start (loop (s src) s rfl)
  rw [show 5 * (s src).length + 2 = 1 + (5 * (s src).length + 1) by omega]
  exact h

/-- A loop with a decreasing natural rank and a uniform bound on each body
execution terminates in at most its initial rank times the cost per iteration,
plus the final test. -/
theorem Executes.while_of_decreasing {g : σ → Bool} {a : Program Γ σ}
    (inv : Data Γ σ → Prop) (rank : Data Γ σ → Nat) (bodyCost : Nat)
    (hbody : ∀ s, inv s → g s.1 = true →
      ∃ t i, Executes a s t i ∧ inv t ∧ rank t < rank s ∧ i ≤ bodyCost)
    {s : Data Γ σ} (hs : inv s) :
    ∃ t n, Executes (.while g a) s t n ∧ inv t ∧ g t.1 = false ∧
      n ≤ (bodyCost + 1) * rank s + 1 := by
  have run (fuel : Nat) : ∀ d, inv d → rank d ≤ fuel →
      ∃ t n, Executes (.while g a) d t n ∧ inv t ∧ g t.1 = false ∧
        n ≤ (bodyCost + 1) * fuel + 1 := by
    induction fuel with
    | zero =>
      intro d hd hr
      cases hg : g d.1 with
      | false => exact ⟨d, 1, .stop hg, hd, hg, by simp⟩
      | true =>
        obtain ⟨t, i, he, hi, hlt, hc⟩ := hbody d hd hg
        omega
    | succ fuel ih =>
      intro d hd hr
      cases hg : g d.1 with
      | false => exact ⟨d, 1, .stop hg, hd, hg, Nat.le_add_left 1 _⟩
      | true =>
        obtain ⟨u, i, he, hu, hlt, hc⟩ := hbody d hd hg
        obtain ⟨t, n, htail, ht, hg', hb⟩ := ih u hu (by omega)
        refine ⟨t, n + (i + 1), .more hg he htail, ht, hg', ?_⟩
        rw [Nat.mul_succ]
        omega
  exact run (rank s) s hs le_rfl

/-- Execute a loop along a prescribed sequence of intermediate states, with a
uniform upper bound on each body execution. -/
theorem Executes.while_along {g : σ → Bool} {a : Program Γ σ}
    (states : Nat → Data Γ σ) (count bodyCost : Nat)
    (hnext : ∀ i < count, g (states i).1 = true ∧
      ∃ n, Executes a (states i) (states (i + 1)) n ∧ n ≤ bodyCost)
    (hstop : g (states count).1 = false) :
    ∃ n, Executes (.while g a) (states 0) (states count) n ∧
      n ≤ 1 + count * (bodyCost + 1) := by
  induction count generalizing states with
  | zero => exact ⟨1, .stop hstop, by simp⟩
  | succ count ih =>
    obtain ⟨hg, i, hstep, hi⟩ := hnext 0 (Nat.zero_lt_succ _)
    obtain ⟨j, htail, hj⟩ := ih (fun k => states (k + 1))
      (fun k hk => hnext (k + 1) (Nat.succ_lt_succ hk)) hstop
    refine ⟨j + (i + 1), .more hg hstep htail, ?_⟩
    rw [Nat.succ_mul]
    omega

end Program
variable [DecidableEq K]

/-- The registers read or changed by an instruction. -/
def Instruction.registers : Instruction Γ σ → List K
  | .push k _ | .pop k _ | .peek k _ => [k]
  | .load _ => []

/-- Replace all registers outside a designated list, leaving the control
state and every designated register intact. -/
def Data.withFrame (s : Data Γ σ) (keys : List K) (outside : ∀ k, List (Γ k)) : Data Γ σ :=
  (s.1, fun k => if k ∈ keys then s.2 k else outside k)

theorem Instruction.step_withFrame (a : Instruction Γ σ) (s : Data Γ σ)
    (keys : List K) (outside : ∀ k, List (Γ k)) (ha : a.registers ⊆ keys) :
    a.step (s.withFrame keys outside) = (a.step s).withFrame keys outside := by
  cases a with
  | push k f =>
    have hk : k ∈ keys := ha (by simp [Instruction.registers])
    apply Prod.ext
    · rfl
    · funext j
      by_cases h : j = k
      · subst j
        simp [Instruction.step, Data.withFrame, hk, Function.update_self]
      · simp [Instruction.step, Data.withFrame, h, Function.update_of_ne]
  | pop k f =>
    have hk : k ∈ keys := ha (by simp [Instruction.registers])
    apply Prod.ext
    · simp [Instruction.step, Data.withFrame, hk]
    · funext j
      by_cases h : j = k
      · subst j
        simp [Instruction.step, Data.withFrame, hk, Function.update_self]
      · simp [Instruction.step, Data.withFrame, h, Function.update_of_ne]
  | peek k f =>
    have hk : k ∈ keys := ha (by simp [Instruction.registers])
    simp [Instruction.step, Data.withFrame, hk]
  | load f => rfl

/-- The registers a program can read or change, including both branches. -/
def Program.registers : Program Γ σ → List K
  | .atom a => a.registers
  | .seq a b | .ite _ a b => a.registers ++ b.registers
  | .while _ a => a.registers

namespace Program

/-- An execution can be reused on arbitrary contents of registers not read
or modified by the program, with the same time and control trace. -/
theorem Executes.withFrame {p : Program Γ σ} {s t : Data Γ σ} {n : Nat}
    (h : Executes p s t n) (keys : List K) (outside : ∀ k, List (Γ k))
    (hp : p.registers ⊆ keys) : Executes p (s.withFrame keys outside) (t.withFrame keys outside) n := by
  induction h with
  | atom a s =>
    rw [← Instruction.step_withFrame a s keys outside hp]
    exact .atom a _
  | seq ha hb ia ib =>
    apply Executes.seq (ia ?_) (ib ?_)
    · exact fun k hk => hp (List.mem_append_left _ hk)
    · exact fun k hk => hp (List.mem_append_right _ hk)
  | yes hg ha ia =>
    exact .yes hg (ia (fun k hk => hp (List.mem_append_left _ hk)))
  | no hg hb ib =>
    exact .no hg (ib (fun k hk => hp (List.mem_append_right _ hk)))
  | stop hg => exact .stop hg
  | more hg ha hr ia ir => exact .more hg (ia hp) (ir hp)

/-- Registers outside a program's access list keep their initial contents. -/
theorem Executes.untouched {p : Program Γ σ} {s t : Data Γ σ} {n : Nat}
    (h : Executes p s t n) {k : K} (hk : k ∉ p.registers) : t.2 k = s.2 k := by
  induction h with
  | atom a s =>
    cases a with
    | push j f =>
      have hne : k ≠ j := by simpa [Program.registers, Instruction.registers] using hk
      simp [Instruction.step, Function.update_of_ne hne]
    | pop j f =>
      have hne : k ≠ j := by simpa [Program.registers, Instruction.registers] using hk
      simp [Instruction.step, Function.update_of_ne hne]
    | peek j f => rfl
    | load f => rfl
  | seq ha hb ia ib =>
    exact (ib (fun hb => hk (List.mem_append_right _ hb))).trans
      (ia (fun ha => hk (List.mem_append_left _ ha)))
  | yes hg ha ia => exact ia (fun ha => hk (List.mem_append_left _ ha))
  | no hg hb ib => exact ib (fun hb => hk (List.mem_append_right _ hb))
  | stop hg => rfl
  | more hg ha hr ia ir => exact (ir hk).trans (ia hk)

end Program

theorem Instruction.stack_length_le {K σ : Type} {Γ : K → Type} [DecidableEq K]
    (a : Instruction Γ σ) (s : Data Γ σ) (k : K) :
    ((a.step s).2 k).length ≤ (s.2 k).length + 1 := by
  cases a with
  | push j f =>
    by_cases h : k = j
    · subst k
      simp [Instruction.step]
    · simp [Instruction.step, Function.update_of_ne h]
  | pop j f =>
    by_cases h : k = j
    · subst k
      simp only [Instruction.step, Function.update_self, List.length_tail]
      omega
    · simp [Instruction.step, Function.update_of_ne h]
  | peek | load => simp [Instruction.step]

/-- Each instruction adds at most one cell to any stack. -/
theorem Program.Executes.stack_length_le {K σ : Type} {Γ : K → Type} [DecidableEq K]
    {p : Program Γ σ} {s t : Data Γ σ} {n : Nat} (h : Program.Executes p s t n) (k : K) :
    (t.2 k).length ≤ (s.2 k).length + n := by
  induction h with
  | atom a s => exact a.stack_length_le s k
  | seq ha hb iha ihb => omega
  | yes hg ha ih => omega
  | no hg hb ih => omega
  | stop hg => omega
  | more hg ha hr iha ihr => omega

end StackProgram

namespace StackProgram.Program

variable {K : Type} {Γ : K → Type} {σ β : Type} [DecidableEq K]

/-- A projection of the state is preserved whenever each elementary
instruction preserves it. -/
private def Preserves (observe : Data Γ σ → β) : Program Γ σ → Prop
  | .atom a => ∀ s, observe (a.step s) = observe s
  | .seq a b | .ite _ a b => Preserves observe a ∧ Preserves observe b
  | .while _ a => Preserves observe a

private theorem Executes.preserved {p : Program Γ σ} {s t : Data Γ σ} {n : Nat}
    (h : Executes p s t n) (obs : Data Γ σ → β) (hp : Preserves obs p) :
    obs t = obs s := by
  induction h with
  | atom _ s => exact hp s
  | seq _ _ ia ib => exact (ib hp.2).trans (ia hp.1)
  | yes _ _ ia => exact ia hp.1
  | no _ _ ib => exact ib hp.2
  | stop _ => rfl
  | more _ _ _ ia ir => exact (ir hp).trans (ia hp)

end StackProgram.Program

namespace Machine

open StackProgram

/-- Each possible prime of the fixed template has a separate group of stacks.
This permits input blocks to be visited in their encoded ascending order. -/
inductive FieldStack
  | present | height | width | matrix | vector
  deriving DecidableEq

inductive Scratch
  | count | inputRow | inputCol | row | col | inner
  | copyCount | rowCount | colCount | innerCount | seekRow | seekCol
  | cursor | twins | coefficients
  deriving DecidableEq

private def fieldStacks : List FieldStack :=
  [.present, .height, .width, .matrix, .vector]

private def scratchStacks : List Scratch :=
  [.count, .inputRow, .inputCol, .row, .col, .inner, .copyCount, .rowCount, .colCount,
    .innerCount, .seekRow, .seekCol, .cursor, .twins, .coefficients]

private instance : Fintype FieldStack :=
  Fintype.ofList fieldStacks (by intro k; cases k <;> simp [fieldStacks])

private instance : Fintype Scratch :=
  Fintype.ofList scratchStacks (by intro k; cases k <;> simp [scratchStacks])

private abbrev Cell (m : Nat) := Fin (m + 7)
private abbrev Work (m : Nat) := Scratch ⊕ (Cell m × FieldStack)
private abbrev Register (m : Nat) := Fin 3 ⊕ Work m

private def workStacks (m : Nat) : List (Work m) :=
  scratchStacks.map Sum.inl ++ (List.finRange (m + 7)).flatMap
    (fun p => fieldStacks.map fun k => .inr (p, k))

private abbrev Alphabet {m : Nat} : Register m → Type :=
  PortAlphabet (fun _ : Work m => Cell m)

private instance alphabetFinite {m : Nat} (k : Register m) : Fintype (Alphabet k) := by
  cases k <;> exact inferInstanceAs (Fintype _)

private structure Control (m : Nat) where
  ok : Bool := true
  mark : Bool := false
  bit : Option Bool := none
  top : Option (Cell m) := none
  scalar : Cell m := 0
  tag : Cell m := 0
  prev : Cell m := 0
  accum : Cell m := 0
  rhs : Cell m := 0
  left : Cell m := 0
  right : Cell m := 0

private instance controlFinite (m : Nat) : Fintype (Control m) :=
  Fintype.ofEquiv
    (Bool × Bool × Option Bool × Option (Cell m) × Cell m × Cell m × Cell m ×
      Cell m × Cell m × Cell m × Cell m)
    { toFun := fun (ok, mark, bit, top, scalar, tag, prev, accum, rhs, left, right) =>
        ⟨ok, mark, bit, top, scalar, tag, prev, accum, rhs, left, right⟩
      invFun := fun s =>
        (s.ok, s.mark, s.bit, s.top, s.scalar, s.tag, s.prev, s.accum, s.rhs, s.left, s.right)
      left_inv := by rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rfl
      right_inv := by intro s; cases s; rfl }

private abbrev Code (m : Nat) := Program (@Alphabet m) (Control m)

private abbrev input {m : Nat} : Register m := .inl 0
private abbrev output {m : Nat} : Register m := .inl 1
private abbrev reverseOutput {m : Nat} : Register m := .inl 2

private def cell {m : Nat} (a : Nat) : Cell m := ⟨a % (m + 7), Nat.mod_lt _ (by omega)⟩
private def scratch {m : Nat} (r : Scratch) : Work m := .inl r
private def field {m : Nat} (p : Nat) (r : FieldStack) : Work m := .inr (cell p, r)

private def set {m : Nat} (f : Control m → Control m) : Code m := .atom (.load f)
private def pass {m : Nat} : Code m := set id
private def reject {m : Nat} : Code m := set fun s => { s with ok := false }

private def pushWork {m : Nat} (k : Work m) (f : Control m → Cell m) : Code m :=
  .atom (.push (.inr k) f)

private def popWork {m : Nat} (k : Work m) (f : Control m → Option (Cell m) → Control m) : Code m :=
  .atom (.pop (.inr k) f)

private def peekWork {m : Nat} (k : Work m) : Code m :=
  .atom (.peek (.inr k) (fun s a => { s with top := a }))

private def putBit {m : Nat} (b : Bool) : Code m :=
  .atom (.push reverseOutput (fun _ => b))

private def getBit {m : Nat} : Code m :=
  .atom (.pop input (fun s b => { s with bit := b }))

private def peekBit {m : Nat} (k : Fin 3) : Code m :=
  .atom (.peek (.inl k) (fun s b => { s with bit := b }))

private def dropBit {m : Nat} (k : Fin 3) : Code m :=
  .atom (.pop (.inl k) (fun s _ => s))

private def drop {m : Nat} (k : Work m) : Code m := popWork k (fun s _ => s)
private def tick {m : Nat} (k : Work m) : Code m := pushWork k fun _ => 0

private def sequence {m : Nat} (xs : List (Code m)) : Code m :=
  xs.foldr Program.seq pass

private def test {m : Nat} (b : Control m → Bool) (a : Code m) : Code m :=
  .ite b a pass

private def clearWork {m : Nat} (k : Work m) : Code m :=
  Program.clearStack (.inr k) (fun s a => { s with top := a }) (·.top.isSome)

private def clearBits {m : Nat} (k : Fin 3) : Code m :=
  Program.clearStack (.inl k) (fun s a => { s with bit := a }) (·.bit.isSome)

private def moveWork {m : Nat} (src dst : Work m) : Code m :=
  Program.transferStack (.inr src) (.inr dst) (fun s a => { s with top := a })
    (·.top.isSome) (fun s => s.top.getD 0)

private abbrev State (m : Nat) := Data (@Alphabet m) (Control m)

private theorem clearWork_executes {m : Nat} (k : Work m) (s : State m) :
    Program.Executes (clearWork k) s
      ({ s.1 with top := none }, Function.update s.2 (.inr k) [])
      (3 * (s.2 (.inr k)).length + 2) := by
  rcases s with ⟨c, s⟩
  exact Program.executes_clearStack (Γ := @Alphabet m) (.inr k)
    (fun s a => { s with top := a }) (·.top.isSome) (by intros; rfl) (by intros; rfl) c s

private theorem clearBits_executes {m : Nat} (k : Fin 3) (s : State m) :
    Program.Executes (clearBits k) s
      ({ s.1 with bit := none }, Function.update s.2 (.inl k) [])
      (3 * (s.2 (.inl k)).length + 2) := by
  rcases s with ⟨c, s⟩
  exact Program.executes_clearStack (Γ := @Alphabet m) (.inl k)
    (fun s a => { s with bit := a }) (·.bit.isSome) (by intros; rfl) (by intros; rfl) c s

private theorem moveWork_executes {m : Nat} (src dst : Work m) (hne : src ≠ dst) (s : State m) :
    Program.Executes (moveWork src dst) s
      ({ s.1 with top := none }, Function.update
        (Function.update s.2 (.inr dst) ((s.2 (.inr src)).reverse ++ s.2 (.inr dst))) (.inr src) [])
      (5 * (s.2 (.inr src)).length + 2) := by
  simpa only [moveWork, List.map_id_fun, id_eq] using
    (Program.executes_transferStack (.inr src) (.inr dst) _ _ _ id
      (fun h => hne (Sum.inr.inj h)) (by intros; rfl) (by intros; rfl) (by intros; rfl) s.1 s.2)

/-- Copy a stored list, restoring its order via a separate work stack. -/
private def copyWork {m : Nat} (src dst : Work m) : Code m :=
  let twins := scratch .twins
  sequence [clearWork dst, clearWork twins, moveWork src twins, peekWork twins,
    .while (·.top.isSome) (sequence [pushWork src (fun s => s.top.getD 0),
      pushWork dst (fun s => s.top.getD 0), drop twins, peekWork twins])]

private def restoreOrder {m : Nat} (k : Work m) : Code m :=
  let cursor := scratch .cursor
  sequence [clearWork cursor, moveWork k cursor, copyWork cursor k, clearWork cursor]


private def duplicateBody {m : Nat} (origin src dst : Work m) : Code m :=
  sequence [pushWork src (fun s => s.top.getD 0),
    pushWork dst (fun s => s.top.getD 0), drop origin, peekWork origin]

private theorem duplicateBody_exec {m : Nat} {origin src dst : Work m}
    (h₁ : origin ≠ src) (h₂ : origin ≠ dst) (h₃ : src ≠ dst)
    (c : Control m) (a : ∀ k : Register m, List (Alphabet k))
    (x : Cell m) (xs : List (Cell m)) (h : a (.inr origin) = x :: xs) :
    Program.Executes (duplicateBody origin src dst)
      ({c with top := some x}, a)
      ({c with top := xs.head?}, Function.update
        (Function.update (Function.update a (.inr src) (x :: a (.inr src)))
          (.inr dst) (x :: a (.inr dst))) (.inr origin) xs) 5 := by
  unfold duplicateBody sequence
  simp only [List.foldr_cons, List.foldr_nil]
  refine Program.Executes.seq (j := 4) (Program.Executes.atom
    (.push (.inr src) (fun s => s.top.getD 0) : Instruction (@Alphabet m) (Control m)) _) ?_
  refine Program.Executes.seq (j := 3) (Program.Executes.atom
    (.push (.inr dst) (fun s => s.top.getD 0) : Instruction (@Alphabet m) (Control m)) _) ?_
  refine Program.Executes.seq (j := 2) (Program.Executes.atom
    (.pop (.inr origin) (fun s _ => s) : Instruction (@Alphabet m) (Control m)) _) ?_
  refine Program.Executes.seq (j := 1) (Program.Executes.atom
    (.peek (.inr origin) (fun s x => { s with top := x }) : Instruction (@Alphabet m) (Control m)) _) ?_
  unfold pass set
  convert Program.Executes.atom (Instruction.load id : Instruction (@Alphabet m) (Control m)) _ using 1
  simp [Instruction.step, Function.update_of_ne, h₁, h₂, Ne.symm h₃, h]

private theorem duplicateWhile_exec {m : Nat} {origin src dst : Work m}
    (h₁ : origin ≠ src) (h₂ : origin ≠ dst) (h₃ : src ≠ dst)
    (c : Control m) (a : ∀ k : Register m, List (Alphabet k)) :
    Program.Executes (.while (·.top.isSome) (duplicateBody origin src dst))
      ({c with top := (a (.inr origin)).head?}, a)
      ({c with top := none}, Function.update (Function.update (Function.update
        a (.inr src) ((a (.inr origin)).reverse ++ a (.inr src)))
        (.inr dst) ((a (.inr origin)).reverse ++ a (.inr dst))) (.inr origin) [])
      (6 * (a (.inr origin)).length + 1) := by
  generalize h : a (.inr origin) = xs
  induction xs generalizing a with
  | nil =>
    have hc : Function.update (Function.update (Function.update a (.inr src)
        ([].reverse ++ a (.inr src))) (.inr dst) ([].reverse ++ a (.inr dst)))
        (.inr origin) [] = a := by
      simp only [List.reverse_nil, List.nil_append, Function.update_eq_self]
      rw [← h, Function.update_eq_self]
    simp only [List.head?_nil, hc, List.length_nil, Nat.mul_zero, Nat.zero_add]
    exact Program.Executes.stop rfl
  | cons x xs ih =>
    let b := Function.update (Function.update (Function.update a (.inr src) (x :: a (.inr src)))
      (.inr dst) (x :: a (.inr dst))) (.inr origin) xs
    have hb : b (.inr origin) = xs := by simp [b]
    have step := duplicateBody_exec h₁ h₂ h₃ c a x xs h
    have run := Program.Executes.more (show ({c with top := some x} : Control m).top.isSome = true from rfl)
      step (ih b hb)
    have he : Function.update (Function.update (Function.update b (.inr src)
        (xs.reverse ++ b (.inr src))) (.inr dst) (xs.reverse ++ b (.inr dst))) (.inr origin) [] =
        Function.update (Function.update (Function.update a (.inr src)
        ((x :: xs).reverse ++ a (.inr src))) (.inr dst) ((x :: xs).reverse ++ a (.inr dst))) (.inr origin) [] := by
      funext k
      by_cases hf : k = .inr origin
      · subst k
        simp
      by_cases hs : k = .inr src
      · subst k
        simp [b, h₃, Ne.symm h₁, Ne.symm h₂]
      by_cases hd : k = .inr dst
      · subst k
        simp [b, h₃, Ne.symm h₁, Ne.symm h₂]
      simp [b, hf, hs, hd]
    have cost : (6 * xs.length + 1) + (5 + 1) = 6 * (x :: xs).length + 1 := by
      simp [Nat.mul_succ]
    rw [he, cost] at run
    exact run


/-- Copies a stored list without changing its source. The two cleared stacks
contribute their initial lengths, and both transfer passes charge every symbol. -/
private theorem copyWork_executes {m : Nat} (src dst : Work m) (h₁ : src ≠ dst)
    (h₂ : src ≠ scratch .twins) (h₃ : dst ≠ scratch .twins) (s : State m) :
    Program.Executes (copyWork src dst) s
      ({s.1 with top := none}, Function.update
        (Function.update s.2 (.inr dst) (s.2 (.inr src))) (.inr (scratch .twins)) [])
      (11 * (s.2 (.inr src)).length + 3 * (s.2 (.inr dst)).length +
        3 * (s.2 (.inr (scratch .twins))).length + 9) := by
  rcases s with ⟨c, a⟩
  let twins : Work m := scratch .twins
  let A := Function.update a (.inr dst) []
  let B := Function.update A (.inr twins) []
  let C := Function.update
    (Function.update B (.inr twins) ((B (.inr src)).reverse ++ B (.inr twins))) (.inr src) []
  have hA : A (.inr twins) = a (.inr twins) := by simp [A, twins, h₃.symm]
  have hB : B (.inr src) = a (.inr src) := by simp [B, A, twins, h₂, h₁]
  have hC : C (.inr twins) = (a (.inr src)).reverse := by simp [C, B, A, twins, h₂.symm, h₂, h₁]
  have hcleanDst := clearWork_executes dst (c, a)
  have hcleanTwins := clearWork_executes twins ({c with top := none}, A)
  have hmove := moveWork_executes src twins h₂ ({c with top := none}, B)
  have hpeek : Program.Executes (peekWork twins) ({c with top := none}, C)
      ({c with top := (C (.inr twins)).head?}, C) 1 :=
    Program.Executes.atom _ _
  have hdup := duplicateWhile_exec h₂.symm h₃.symm h₁ c C
  have hf :
      Function.update (Function.update (Function.update C (.inr src)
        ((C (.inr twins)).reverse ++ C (.inr src)))
        (.inr dst) ((C (.inr twins)).reverse ++ C (.inr dst))) (.inr twins) [] =
      Function.update (Function.update a (.inr dst) (a (.inr src))) (.inr twins) [] := by
    rw [hC, List.reverse_reverse]
    funext k
    by_cases hkT : k = .inr twins
    · subst k
      simp
    by_cases hkS : k = .inr src
    · subst k
      simp [C, twins, h₁, h₂]
    by_cases hkD : k = .inr dst
    · subst k
      simp [C, B, A, twins, h₁.symm, h₃]
    simp [C, B, A, hkT, hkS, hkD]
  have hdup' : Program.Executes (.while (·.top.isSome) (duplicateBody twins src dst))
      ({c with top := (C (.inr twins)).head?}, C)
      ({c with top := none}, Function.update (Function.update a (.inr dst) (a (.inr src)))
        (.inr twins) []) (6 * (C (.inr twins)).length + 1) := by
    rwa [hf] at hdup
  have hpass (t : State m) : Program.Executes pass t t 1 := Program.Executes.atom _ _
  have h := Program.Executes.seq hcleanDst (Program.Executes.seq hcleanTwins
    (Program.Executes.seq hmove (Program.Executes.seq hpeek (Program.Executes.seq hdup' (hpass _)))))
  convert h using 1
  all_goals try rfl
  simp only [hA, hB, hC, List.length_reverse]
  dsimp only [twins]
  omega

/-- Reverse a work stack, with exact costs for clearing both scratch stacks
and for reversing, copying, and removing its duplicate. -/
private theorem restoreOrder_executes {m : Nat} (k : Work m) (h₁ : k ≠ scratch .cursor)
    (h₂ : k ≠ scratch .twins) (s : State m) :
    Program.Executes (restoreOrder k) s
      ({s.1 with top := none}, Function.update (Function.update
        (Function.update s.2 (.inr k) (s.2 (.inr k)).reverse)
        (.inr (scratch .twins)) []) (.inr (scratch .cursor)) [])
      (19 * (s.2 (.inr k)).length + 3 * (s.2 (.inr (scratch .cursor))).length +
        3 * (s.2 (.inr (scratch .twins))).length + 16) := by
  rcases s with ⟨c, a⟩
  let cursor : Work m := scratch .cursor
  let twins : Work m := scratch .twins
  have h₃ : cursor ≠ twins := by
    intro h
    exact Scratch.noConfusion (Sum.inl.inj h)
  let A := Function.update a (.inr cursor) []
  let B := Function.update
    (Function.update A (.inr cursor) ((A (.inr k)).reverse ++ A (.inr cursor))) (.inr k) []
  let C := Function.update (Function.update B (.inr k) (B (.inr cursor))) (.inr twins) []
  have hkc : (Sum.inr k : Register m) ≠ .inr cursor := fun h => h₁ (Sum.inr.inj h)
  have hkt : (Sum.inr k : Register m) ≠ .inr twins := fun h => h₂ (Sum.inr.inj h)
  have hct : (Sum.inr cursor : Register m) ≠ .inr twins := fun h => h₃ (Sum.inr.inj h)
  have hA : A (.inr k) = a (.inr k) := by simp [A, cursor, h₁]
  have hB : B (.inr cursor) = (a (.inr k)).reverse := by simp [B, A, cursor, h₁, h₁.symm]
  have hBk : B (.inr k) = [] := by simp [B]
  have hBt : B (.inr twins) = a (.inr twins) := by
    simp only [B, A, Function.update_of_ne hkt.symm, Function.update_of_ne hct.symm]
  have hC : C (.inr cursor) = (a (.inr k)).reverse := by
    simp only [C, Function.update_of_ne hct, Function.update_of_ne hkc.symm, hB]
  have hclear := clearWork_executes cursor (c, a)
  have hmove := moveWork_executes k cursor h₁ ({c with top := none}, A)
  have hcopy := copyWork_executes cursor k h₁.symm h₃ h₂ ({c with top := none}, B)
  have hfinish := clearWork_executes cursor ({c with top := none}, C)
  have hf : Function.update C (.inr cursor) [] =
      Function.update (Function.update (Function.update a (.inr k) (a (.inr k)).reverse)
        (.inr twins) []) (.inr cursor) [] := by
    funext j
    by_cases hjC : j = .inr cursor
    · subst j
      simp
    by_cases hjT : j = .inr twins
    · subst j
      simp only [C, Function.update_of_ne hct.symm, Function.update_self]
    by_cases hjK : j = .inr k
    · subst j
      simp only [C, Function.update_of_ne hkc, Function.update_of_ne hkt, Function.update_self, hB]
    simp [C, B, A, hjC, hjT, hjK]
  have hfinish' : Program.Executes (clearWork cursor) ({c with top := none}, C)
      ({c with top := none}, Function.update (Function.update
        (Function.update a (.inr k) (a (.inr k)).reverse) (.inr twins) []) (.inr cursor) [])
      (3 * (C (.inr cursor)).length + 2) := by
    rwa [hf] at hfinish
  have hpass (t : State m) : Program.Executes pass t t 1 := Program.Executes.atom _ _
  have h := Program.Executes.seq hclear
    (Program.Executes.seq hmove (Program.Executes.seq hcopy (Program.Executes.seq hfinish' (hpass _))))
  convert h using 1
  all_goals try rfl
  have hBt' : B (.inr (scratch .twins)) = a (.inr (scratch .twins)) := hBt
  simp only [hA, hB, hBk, hBt', hC, List.length_reverse, List.length_nil, Nat.mul_zero]
  dsimp only [cursor, twins]
  omega

private def repeatCount {m : Nat} (num snapshot : Work m) (body : Code m) : Code m :=
  sequence [copyWork num snapshot, peekWork snapshot,
    .while (fun s => s.ok && s.top.isSome)
      (sequence [drop snapshot, body, peekWork snapshot]),
    clearWork snapshot]

private abbrev workContents {m : Nat} (s : State m) (k : Work m) : List (Cell m) :=
  s.2 (.inr k)

private def dropSnapshot {m : Nat} (snapshot : Work m) (s : State m) : State m :=
  (.pop (.inr snapshot) (fun c _ => c) : Instruction (@Alphabet m) (Control m)).step s

private def peekSnapshot {m : Nat} (snapshot : Work m) (s : State m) : State m :=
  (.peek (.inr snapshot) (fun c a => { c with top := a }) :
    Instruction (@Alphabet m) (Control m)).step s

/-- The central counter loop preserves its body invariant and stops either
at an empty snapshot or after rejection. Its cost includes the pop, peek,
sequencing tail and guard around each body execution. -/
private theorem repeatLoop_exec {m : Nat} (snapshot : Work m) (body : Code m)
    (inv : State m → Prop) (bodyCost : Nat)
    (hdrop : ∀ d, inv d → inv (dropSnapshot snapshot d))
    (hpeek : ∀ d, inv d → inv (peekSnapshot snapshot d))
    (hbody : ∀ d, inv d → d.1.ok = true →
      ∃ e c, Program.Executes body d e c ∧ inv e ∧
        workContents e snapshot = workContents d snapshot ∧ c ≤ bodyCost)
    (s : State m) (hs : inv s) (htop : s.1.top = (workContents s snapshot).head?) :
    ∃ t n, Program.Executes
      (.while (fun c => c.ok && c.top.isSome)
        (sequence [drop snapshot, body, peekWork snapshot])) s t n ∧
      inv t ∧ (t.1.ok = false ∨ workContents t snapshot = []) ∧
      (workContents t snapshot).length ≤ (workContents s snapshot).length ∧
      n ≤ (bodyCost + 4) * (workContents s snapshot).length + 1 := by
  let rank := fun d : State m => (workContents d snapshot).length
  let inv' := fun d : State m =>
    inv d ∧ d.1.top = (workContents d snapshot).head? ∧ rank d ≤ rank s
  have bodyExec (d : State m) (hd : inv' d)
      (hg : (d.1.ok && d.1.top.isSome) = true) :
      ∃ e c, Program.Executes (sequence [drop snapshot, body, peekWork snapshot]) d e c ∧
        inv' e ∧ rank e < rank d ∧ c ≤ bodyCost + 3 := by
    have hok : d.1.ok = true := (Bool.and_eq_true_iff.mp hg).1
    have hsome := (Bool.and_eq_true_iff.mp hg).2
    have htail : (workContents (dropSnapshot snapshot d) snapshot).length < rank d := by
      simp only [rank, workContents, dropSnapshot, Instruction.step, Function.update_self]
      cases hxs : workContents d snapshot with
      | nil => simp [hd.2.1, hxs] at hsome
      | cons x xs => simp [hxs]
    obtain ⟨e, c, he, hi, hkeep, hc⟩ :=
      hbody (dropSnapshot snapshot d) (hdrop d hd.1) hok
    have hdecreases : rank (peekSnapshot snapshot e) < rank d := by
      change (workContents e snapshot).length < rank d
      rw [hkeep]
      exact htail
    refine ⟨peekSnapshot snapshot e, 1 + (c + (1 + 1)), ?_, ?_, hdecreases, by omega⟩
    · exact .seq (.atom _ _) (.seq he (.seq (.atom _ _) (.atom _ _)))
    · exact ⟨hpeek e hi, rfl, (Nat.le_of_lt hdecreases).trans hd.2.2⟩
  obtain ⟨t, n, he, ht, hg, hn⟩ := Program.Executes.while_of_decreasing (g := fun c : Control m => c.ok && c.top.isSome)
    (a := sequence [drop snapshot, body, peekWork snapshot]) inv' rank
    (bodyCost + 3) bodyExec (s := s) ⟨hs, htop, le_rfl⟩
  refine ⟨t, n, he, ht.1, ?_, ht.2.2, hn⟩
  rw [ht.2.1] at hg
  cases hok : t.1.ok
  · exact Or.inl rfl
  · right
    cases hxs : workContents t snapshot with
    | nil => rfl
    | cons _ _ => simp [hok, hxs] at hg

/-- Compose copying, the central repeat loop and unconditional cleanup. The
copy and cleanup hypotheses can be discharged by the primitive stack specs. -/
private theorem repeatCount_exec {m : Nat} (num snapshot : Work m) (body : Code m)
    (inv : State m → Prop) (copyCost bodyCost clearCost : Nat)
    (hdrop : ∀ d, inv d → inv (dropSnapshot snapshot d))
    (hpeek : ∀ d, inv d → inv (peekSnapshot snapshot d))
    (hbody : ∀ d, inv d → d.1.ok = true →
      ∃ e c, Program.Executes body d e c ∧ inv e ∧
        workContents e snapshot = workContents d snapshot ∧ c ≤ bodyCost)
    (hclear : ∀ d, inv d → (workContents d snapshot).length ≤ clearCost →
      ∃ e c, Program.Executes (clearWork snapshot) d e c ∧ inv e ∧
        workContents e snapshot = [] ∧ e.1.ok = d.1.ok ∧ c ≤ 3 * clearCost + 2)
    (s : State m) (hsize : (workContents s num).length ≤ clearCost)
    (hcopy : ∃ e c, Program.Executes (copyWork num snapshot) s e c ∧ inv e ∧
      workContents e snapshot = workContents s num ∧ c ≤ copyCost) :
    ∃ t n, Program.Executes (repeatCount num snapshot body) s t n ∧
      inv t ∧ workContents t snapshot = [] ∧
      n ≤ copyCost + (bodyCost + 4) * (workContents s num).length + 3 * clearCost + 5 := by
  obtain ⟨d, c, hcopy, hd, hdcopy, hc⟩ := hcopy
  let e := peekSnapshot snapshot d
  have hecopy : workContents e snapshot = workContents s num := hdcopy
  obtain ⟨f, i, hf, hfi, hfstop, hfsize, hi⟩ := repeatLoop_exec snapshot body inv bodyCost
    hdrop hpeek hbody e (hpeek d hd) rfl
  rw [hecopy] at hfsize hi
  obtain ⟨t, j, hclear, ht, htnil, htok, hj⟩ := hclear f hfi (hfsize.trans hsize)
  refine ⟨t, c + (1 + (i + (j + 1))), ?_, ht, htnil, by omega⟩
  exact .seq hcopy (.seq (.atom _ _) (.seq hf (.seq hclear (.atom _ _))))

/-- On successful runs, an indexed invariant is advanced by each iteration.
The index starts at any given value and advances once per saved counter cell. -/
private theorem repeatLoop_indexed_exec {m : Nat} (snapshot : Work m) (body : Code m)
    (inv : Nat → State m → Prop) (bodyCost : Nat)
    (hbody : ∀ j d, inv j d → d.1.ok = true → (workContents d snapshot).length > 0 →
      ∃ e c, Program.Executes body (dropSnapshot snapshot d) e c ∧
        inv (j + 1) (peekSnapshot snapshot e) ∧ e.1.ok = true ∧
        workContents e snapshot = (workContents d snapshot).tail ∧ c ≤ bodyCost)
    (j : Nat) (s : State m) (hs : inv j s) (hok : s.1.ok = true)
    (htop : s.1.top = (workContents s snapshot).head?) :
    ∃ t n, Program.Executes
      (.while (fun c => c.ok && c.top.isSome)
        (sequence [drop snapshot, body, peekWork snapshot])) s t n ∧
      inv (j + (workContents s snapshot).length) t ∧ t.1.ok = true ∧
      workContents t snapshot = [] ∧
      n ≤ (bodyCost + 4) * (workContents s snapshot).length + 1 := by
  let loop := Program.while (fun c : Control m => c.ok && c.top.isSome)
    (sequence [drop snapshot, body, peekWork snapshot])
  have run (l : Nat) : ∀ (j : Nat) (d : State m), inv j d → d.1.ok = true →
      d.1.top = (workContents d snapshot).head? → (workContents d snapshot).length = l →
      ∃ t n, Program.Executes loop d t n ∧ inv (j + l) t ∧ t.1.ok = true ∧
        workContents t snapshot = [] ∧ n ≤ (bodyCost + 4) * l + 1 := by
    induction l with
    | zero =>
      intro j d hd hok htop hs
      have hnil := List.length_eq_zero_iff.mp hs
      have hg : (d.1.ok && d.1.top.isSome) = false := by simp [htop, hnil]
      exact ⟨d, 1, .stop hg, by simpa, hok, hnil, by simp⟩
    | succ l ih =>
      intro j d hd hok htop hlen
      have hpos : 0 < (workContents d snapshot).length := by omega
      have hg : (d.1.ok && d.1.top.isSome) = true := by
        cases h : workContents d snapshot with
        | nil => simp [h] at hlen
        | cons x xs => simp [hok, htop, h]
      obtain ⟨e, c, he, hei, heok, hes, hc⟩ := hbody j d hd hok hpos
      let f := peekSnapshot snapshot e
      have hf : (workContents f snapshot).length = l := by
        change (workContents e snapshot).length = l
        rw [hes, List.length_tail, hlen]
        omega
      obtain ⟨t, n, hrun, ht, htok, htnil, hn⟩ := ih (j + 1) f hei heok rfl hf
      have hstep : Program.Executes (sequence [drop snapshot, body, peekWork snapshot])
          d f (1 + (c + (1 + 1))) :=
        .seq (.atom _ _) (.seq he (.seq (.atom _ _) (.atom _ _)))
      refine ⟨t, n + ((1 + (c + (1 + 1))) + 1), .more hg hstep hrun, ?_, htok, htnil, ?_⟩
      · rwa [show j + (l + 1) = j + 1 + l by omega]
      · rw [Nat.mul_succ]
        omega
  exact run (workContents s snapshot).length j s hs hok htop rfl

private def forIndex {m : Nat} (num idx snapshot : Work m) (body : Code m) : Code m :=
  .seq (clearWork idx) (repeatCount num snapshot (.seq body (tick idx)))

private def forColumns {m : Nat} (num idx snapshot : Work m) (body : Code m) : Code m :=
  sequence [clearWork idx, body, repeatCount num snapshot (.seq (tick idx) body)]

private theorem dropCountLoop_executes {m : Nat} (snapshot dst : Work m) (hne : dst ≠ snapshot)
    (c : Control m) (s : ∀ k : Register m, List (Alphabet k)) :
    let xs := s (.inr snapshot)
    let ys := s (.inr dst)
    let n := if c.ok then xs.length else 0
    ∃ cost, Program.Executes (.while (fun t => t.ok && t.top.isSome)
      (sequence [drop snapshot, drop dst, peekWork snapshot])) ({ c with top := xs.head? }, s)
      ({ c with top := (xs.drop n).head? },
        Function.update (Function.update s (.inr snapshot) (xs.drop n)) (.inr dst) (ys.drop n)) cost ∧
      cost ≤ 1 + 5 * n := by
  dsimp only
  let xs := s (.inr snapshot)
  let ys := s (.inr dst)
  let n := if c.ok then xs.length else 0
  let stage (i : Nat) : State m :=
    ({ c with top := (xs.drop i).head? },
      Function.update (Function.update s (.inr snapshot) (xs.drop i)) (.inr dst) (ys.drop i))
  have hnext : ∀ i < n, ((stage i).1.ok && (stage i).1.top.isSome) = true ∧
      ∃ cost, Program.Executes (sequence [drop snapshot, drop dst, peekWork snapshot])
        (stage i) (stage (i + 1)) cost ∧ cost ≤ 4 := by
    intro i hi
    have ho : c.ok = true := by
      cases h : c.ok <;> simp [n, h] at hi ⊢
    have hlt : i < xs.length := by simpa [n, ho] using hi
    have hdiff : (Sum.inr dst : Register m) ≠ .inr snapshot := Sum.inr_injective.ne hne
    constructor
    · simpa [stage, ho] using hlt
    refine ⟨4, ?_, le_rfl⟩
    let s₀ := stage i
    let x₁ := (xs.drop i).tail
    let y₁ := (ys.drop i).tail
    let a := Function.update s₀.2 (.inr snapshot) x₁
    let b := Function.update a (.inr dst) y₁
    have hdrop₁ : Program.Executes (drop snapshot) s₀ (s₀.1, a) 1 := by
      simpa only [drop, popWork, Instruction.step, s₀, stage, a, x₁, Function.update_of_ne hdiff.symm,
        Function.update_self] using
        (Program.Executes.atom (.pop (.inr snapshot) (fun t _ => t)) s₀)
    have hdrop₂ : Program.Executes (drop dst) (s₀.1, a) (s₀.1, b) 1 := by
      simpa only [drop, popWork, Instruction.step, s₀, stage, b, a, y₁, Function.update_of_ne hdiff,
        Function.update_self] using
        (Program.Executes.atom (.pop (.inr dst) (fun t _ => t)) (s₀.1, a))
    have hb : b = (stage (i + 1)).2 := by
      simp only [b, a, s₀, stage, x₁, y₁, List.tail_drop]
      funext k
      by_cases hks : k = .inr snapshot
      · subst k
        simp only [Function.update_self, Function.update_of_ne hdiff.symm]
      by_cases hkd : k = .inr dst
      · subst k
        simp only [Function.update_self]
      simp only [Function.update_of_ne hks, Function.update_of_ne hkd]
    have hp : Program.Executes (peekWork snapshot) (s₀.1, b) (stage (i + 1)) 1 := by
      rw [hb]
      simpa only [peekWork, Instruction.step, s₀, stage, Function.update_of_ne hdiff.symm,
        Function.update_self] using
        (Program.Executes.atom (.peek (.inr snapshot) (fun t h => { t with top := h }))
          (s₀.1, (stage (i + 1)).2))
    exact .seq hdrop₁ (.seq hdrop₂ (.seq hp (.atom _ _)))
  have hstop : ((stage n).1.ok && (stage n).1.top.isSome) = false := by
    cases h : c.ok <;> simp [stage, n, h]
  have hstart : stage 0 = ({ c with top := xs.head? }, s) := by
    simp only [stage, List.drop_zero, xs, ys, Function.update_eq_self]
  obtain ⟨cost, hrun, hcost⟩ := Program.Executes.while_along
    (g := fun t : Control m => t.ok && t.top.isSome)
    (a := sequence [drop snapshot, drop dst, peekWork snapshot]) stage n 4 hnext hstop
  rw [hstart] at hrun
  change cost ≤ 1 + n * 5 at hcost
  exact ⟨cost, hrun, by rwa [Nat.mul_comm 5 n]⟩

/-- Apply a saved unary counter to sequential access. Copying the counter,
traversing the cells, and clearing the scratch registers are charged explicitly. -/
private theorem repeatDrop_executes {m : Nat} (num snapshot dst : Work m)
    (hne : num ≠ snapshot) (hn : num ≠ scratch .twins) (hs : snapshot ≠ scratch .twins)
    (hd : dst ≠ snapshot) (ht : dst ≠ scratch .twins) (s : State m) :
    let amount := if s.1.ok then (s.2 (.inr num)).length else 0
    ∃ cost, Program.Executes (repeatCount num snapshot (drop dst)) s
      ({ s.1 with top := none },
        Function.update
          (Function.update (Function.update s.2 (.inr (scratch .twins)) []) (.inr snapshot) [])
          (.inr dst) ((s.2 (.inr dst)).drop amount)) cost ∧
      cost ≤ 16 * (s.2 (.inr num)).length + 3 * (s.2 (.inr snapshot)).length +
        3 * (s.2 (.inr (scratch .twins))).length + 14 := by
  dsimp only
  let c := s.1
  let a := s.2
  let twins : Work m := scratch .twins
  let xs := a (.inr num)
  let ca := Function.update (Function.update a (.inr snapshot) xs) (.inr twins) []
  have hsnap : ca (.inr snapshot) = xs := by simp [ca, twins, hs]
  have hdst : ca (.inr dst) = a (.inr dst) := by simp [ca, twins, hd, ht]
  have hcopy := copyWork_executes num snapshot hne hn hs s
  have hp : Program.Executes (peekWork snapshot) ({ c with top := none }, ca)
      ({ c with top := (ca (.inr snapshot)).head? }, ca) 1 := Program.Executes.atom _ _
  rw [hsnap] at hp
  obtain ⟨cost, hloop, hcost⟩ := dropCountLoop_executes snapshot dst hd c ca
  rw [hsnap, hdst] at hloop
  rw [hsnap] at hcost
  let amount := if c.ok then xs.length else 0
  let mid := Function.update (Function.update ca (.inr snapshot) (xs.drop amount))
    (.inr dst) ((a (.inr dst)).drop amount)
  let out := Function.update mid (.inr snapshot) []
  have hclear := clearWork_executes snapshot (({ c with top := (xs.drop amount).head? }, mid) : State m)
  have hout :
      out = Function.update (Function.update (Function.update a (.inr twins) []) (.inr snapshot) [])
        (.inr dst) ((a (.inr dst)).drop amount) := by
    funext k
    by_cases hks : k = .inr snapshot
    · subst k
      simp [out, mid, Function.update_of_ne (Sum.inr_injective.ne hd.symm)]
    by_cases hkd : k = .inr dst
    · subst k
      simp [out, mid, Function.update_of_ne (Sum.inr_injective.ne hd)]
    by_cases hkt : k = .inr twins
    · subst k
      simp only [out, mid, ca, Function.update_of_ne hks, Function.update_of_ne hkd,
        Function.update_self]
    simp only [out, mid, ca, Function.update_of_ne hks, Function.update_of_ne hkd,
      Function.update_of_ne hkt]
  have hc : mid (.inr snapshot) = xs.drop amount := by
    simp [mid, Function.update_of_ne (Sum.inr_injective.ne hd.symm)]
  let result : State m := ({ c with top := none }, out)
  have hall := Program.Executes.seq hcopy (.seq hp (.seq hloop (.seq hclear
    (show Program.Executes pass result result 1 from Program.Executes.atom _ _))))
  refine ⟨11 * xs.length + 3 * (a (.inr snapshot)).length + 3 * (a (.inr twins)).length + 9 +
      (1 + (cost + ((3 * (mid (.inr snapshot)).length + 2) + 1))), ?_, ?_⟩
  · simpa only [result, hout, repeatCount, sequence, List.foldr_cons, List.foldr_nil] using hall
  · change 11 * xs.length + 3 * (a (.inr snapshot)).length + 3 * (a (.inr twins)).length + 9 +
        (1 + (cost + ((3 * (mid (.inr snapshot)).length + 2) + 1))) ≤
        16 * xs.length + 3 * (a (.inr snapshot)).length + 3 * (a (.inr twins)).length + 14
    rw [hc, List.length_drop]
    cases h : c.ok <;> simp [h, amount] at hcost ⊢ <;> omega

private def ifPresent {m : Nat} (p : Nat) (body : Code m) : Code m :=
  .seq (peekWork (field p .present)) (test (fun s => s.ok && s.top.isSome) body)

private def require {m : Nat} (b : Control m → Bool) : Code m := .ite b pass reject

private def readCount {m : Nat} (dst : Work m) : Code m :=
  sequence [clearWork dst, getBit, .while (fun s => s.bit == some true)
    (.seq (tick dst) getBit), require (fun s => s.bit == some false)]

/-- The counter loop transfers each true bit to one unary counter cell. It
stops at the first false bit or at the end of input. -/
private theorem countLoop_executes {m : Nat} (dst : Work m) (n : Nat) (tail : Word)
    (hstop : tail.head? ≠ some true) (s : State m)
    (hbit : s.1.bit = (List.replicate n true ++ tail).head?)
    (hin : s.2 input = (List.replicate n true ++ tail).tail) :
    Program.Executes
      (.while (fun s => s.bit == some true) (.seq (tick dst) getBit)) s
      ({ s.1 with bit := tail.head? },
        Function.update (Function.update s.2 input tail.tail) (.inr dst)
          (List.replicate n 0 ++ s.2 (.inr dst))) (3 * n + 1) := by
  induction n generalizing s with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add] at *
    rw [← hin, Function.update_eq_self, Function.update_eq_self]
    have hstate : { s.1 with bit := tail.head? } = s.1 := by
      rw [← hbit]
    rw [hstate]
    exact .stop (by simpa [hbit] using hstop)
  | succ n ih =>
    let bits := List.replicate n true ++ tail
    have hbit' : s.1.bit = some true := by simpa [List.replicate_succ] using hbit
    have hin' : s.2 input = bits := by simpa [bits, List.replicate_succ] using hin
    let stk := Function.update s.2 (.inr dst) (0 :: s.2 (.inr dst))
    let t : State m := ({ s.1 with bit := bits.head? }, Function.update stk input bits.tail)
    have hbody : Program.Executes (.seq (tick dst) getBit) s t (1 + 1) := by
      refine .seq (.atom _ _) ?_
      simpa [getBit, t, Instruction.step, stk, Function.update_of_ne, hin'] using
        (Program.Executes.atom (.pop input (fun c b => { c with bit := b })) (s.1, stk))
    have htail := ih t rfl (by simp [t, Function.update_self, bits])
    have hstate : { t.1 with bit := tail.head? } = { s.1 with bit := tail.head? } := rfl
    rw [hstate] at htail
    have finalStacks :
        Function.update (Function.update t.2 input tail.tail) (.inr dst)
          (List.replicate n 0 ++ t.2 (.inr dst)) =
        Function.update (Function.update s.2 input tail.tail) (.inr dst)
          (List.replicate (n + 1) 0 ++ s.2 (.inr dst)) := by
      have hrep : List.replicate n (0 : Cell m) ++ 0 :: s.2 (.inr dst) =
          List.replicate (n + 1) 0 ++ s.2 (.inr dst) := by
        rw [List.replicate_add]
        simp
      funext k
      by_cases hi : k = input
      · subst k
        simp [t, Function.update_of_ne, Function.update_self]
      by_cases hd : k = .inr dst
      · subst k
        simpa [t, stk, Function.update_of_ne, Function.update_self] using hrep
      simp [t, stk, Function.update_of_ne hi, Function.update_of_ne hd]
    rw [finalStacks] at htail
    have h := Program.Executes.more (g := fun c : Control m => c.bit == some true)
      (by simp [hbit']) hbody htail
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Consume a unary counter field, or reject if its delimiter is missing.
The time charges the initial clear and every transferred bit. -/
private theorem readCount_executes {m : Nat} (dst : Work m) (n : Nat) (tail : Word)
    (hstop : tail.head? ≠ some true) (s : State m)
    (hin : s.2 input = List.replicate n true ++ tail) :
    Program.Executes (readCount dst) s
      ({ s.1 with top := none, bit := tail.head?, ok := s.1.ok && (tail.head? == some false) },
        Function.update (Function.update s.2 input tail.tail) (.inr dst) (List.replicate n 0))
      (3 * (s.2 (.inr dst)).length + 3 * n + 7) := by
  let c := { s.1 with top := none }
  let stk := Function.update s.2 (.inr dst) []
  let w := List.replicate n true ++ tail
  let t : State m := ({ c with bit := w.head? }, Function.update stk input w.tail)
  have hget : Program.Executes getBit (c, stk) t 1 := by
    simpa [getBit, Instruction.step, t, stk, Function.update_of_ne, hin, w] using
      (Program.Executes.atom (.pop input (fun c b => { c with bit := b })) (c, stk))
  have hloop := countLoop_executes dst n tail hstop t rfl (by simp [t, w, Function.update_self])
  have hstk :
      Function.update (Function.update t.2 input tail.tail) (.inr dst)
        (List.replicate n 0 ++ t.2 (.inr dst)) =
      Function.update (Function.update s.2 input tail.tail) (.inr dst) (List.replicate n 0) := by
    funext k
    by_cases hi : k = input
    · subst k
      simp [t, Function.update_of_ne, Function.update_self]
    by_cases hd : k = .inr dst
    · subst k
      simp [t, stk, Function.update_of_ne, Function.update_self]
    simp [t, stk, Function.update_of_ne hi, Function.update_of_ne hd]
  rw [hstk] at hloop
  let u : State m := ({ c with bit := tail.head? },
    Function.update (Function.update s.2 input tail.tail) (.inr dst) (List.replicate n 0))
  let v : State m := ({ u.1 with ok := s.1.ok && (tail.head? == some false) }, u.2)
  have hreq : Program.Executes (require (fun s => s.bit == some false)) u v (1 + 1) := by
    cases h : tail.head? == some false
    · simpa [v, h, require, reject, set, Instruction.step] using
        (Program.Executes.no (g := fun s : Control m => s.bit == some false) (by exact h)
          (Program.Executes.atom (.load (fun s => { s with ok := false })) u))
    · simpa [v, h, require, pass, set, Instruction.step] using
        (Program.Executes.yes (g := fun s : Control m => s.bit == some false) (by exact h)
          (Program.Executes.atom (.load id) u))
  have h := Program.Executes.seq (clearWork_executes dst s)
    (.seq hget (.seq hloop (.seq hreq (Program.Executes.atom (.load id) v))))
  rw [show 3 * (s.2 (.inr dst)).length + 3 * n + 7 =
    (3 * (s.2 (.inr dst)).length + 2) + (1 + ((3 * n + 1) + ((1 + 1) + 1))) by omega]
  exact h

/-- A bounded input field fits in finite control. Its delimiter is consumed
only by the bit reader, and a value outside the dictionary fails the guard. -/
private def readSmall {m : Nat} (limit : Nat) : Code m :=
  sequence [set (fun s => { s with scalar := 0 }), getBit,
    .while (fun s => s.ok && s.bit == some true)
      (.ite (fun s => s.scalar.val + 1 < limit)
        (.seq (set (fun s => { s with scalar := cell (s.scalar.val + 1) })) getBit) reject),
    require (fun s => s.bit == some false && s.scalar.val < limit)]

private def smallLoop {m : Nat} (limit : Nat) : Code m :=
  .while (fun s => s.ok && s.bit == some true)
    (.ite (fun s => s.scalar.val + 1 < limit)
      (.seq (set (fun s => { s with scalar := cell (s.scalar.val + 1) })) getBit) reject)

private def boundedDelimiter {m : Nat} (limit : Nat) (s : Control m) : Bool :=
  (s.bit == some false) && decide (s.scalar.val < limit)

/-- Read the rest of a bounded field, allowing rejection on an oversized
prefix. A successful run preserves the control fields outside scalar and bit,
and replaces only the input stack. The guard and every scalar increment
are included in the time bound. -/
private theorem smallLoop_executes {m : Nat} (limit : Nat) (hlimit : limit ≤ m + 7)
    (n : Nat) (tail : Word) (hstop : tail.head? ≠ some true) (s : State m)
    (hbit : s.1.bit = (List.replicate n true ++ tail).head?)
    (hin : s.2 input = (List.replicate n true ++ tail).tail) :
    ∃ t k, Program.Executes (smallLoop limit) s t k ∧ k ≤ 4 * n + 1 ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      (t.1.ok && boundedDelimiter limit t.1) =
        (s.1.ok && ((tail.head? == some false) && decide (s.1.scalar.val + n < limit))) ∧
      (s.1.ok = true → s.1.scalar.val + n < limit →
        t = ({ s.1 with scalar := cell (s.1.scalar.val + n), bit := tail.head? },
          Function.update s.2 input tail.tail)) := by
  induction n generalizing s with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at *
    have hg : (s.1.ok && s.1.bit == some true) = false := by
      have hb : (s.1.bit == some true) = false := by
        simpa [hbit] using hstop
      simp [hb]
    refine ⟨s, 1, .stop hg, le_rfl, le_rfl, by simp [boundedDelimiter, hbit], ?_⟩
    intro hok hs
    have hc : cell s.1.scalar.val = s.1.scalar := Fin.ext (Nat.mod_eq_of_lt s.1.scalar.isLt)
    rw [hc, ← hbit, ← hin, Function.update_eq_self]
  | succ n ih =>
    let bits := List.replicate n true ++ tail
    have hbit' : s.1.bit = some true := by simpa [List.replicate_succ] using hbit
    have hin' : s.2 input = bits := by simpa [bits, List.replicate_succ] using hin
    cases hok : s.1.ok
    · exact ⟨s, 1, .stop (by simp [hok]), by omega, le_rfl, by simp [hok],
        fun h => by contradiction⟩
    have hg : (s.1.ok && s.1.bit == some true) = true := by simp [hok, hbit']
    by_cases hnext : s.1.scalar.val + 1 < limit
    · let next := cell (s.1.scalar.val + 1) (m := m)
      let d : State m := ({ s.1 with scalar := next }, s.2)
      let u : State m := ({ d.1 with bit := bits.head? }, Function.update s.2 input bits.tail)
      have hnextval : next.val = s.1.scalar.val + 1 :=
        Nat.mod_eq_of_lt (hnext.trans_le hlimit)
      have hcore : Program.Executes
          (.seq (set (fun s => { s with scalar := cell (s.scalar.val + 1) })) getBit)
          s u (1 + 1) := by
        refine .seq (.atom _ _) ?_
        simpa [getBit, Instruction.step, d, u, hin'] using
          (Program.Executes.atom (.pop input (fun c b => { c with bit := b })) d)
      obtain ⟨t, k, ht, hk, hsize, haccept, hgood⟩ :=
        ih u rfl (by simp [u, bits, Function.update_self])
      have hu : (u.2 input).length ≤ (s.2 input).length := by
        simp [u, Function.update_self, hin']
      have he : Program.Executes (smallLoop limit) s t (k + ((1 + 1 + 1) + 1)) :=
        .more hg (.yes (by simpa using hnext) hcore) ht
      refine ⟨t, _, he, by omega, hsize.trans hu, ?_, ?_⟩
      · rw [haccept]
        change (s.1.ok && ((tail.head? == some false) && decide (next.val + n < limit))) = _
        rw [hnextval, hok, show s.1.scalar.val + 1 + n = s.1.scalar.val + (n + 1) by omega]
      · intro hs hval
        have hv : u.1.scalar.val + n < limit := by
          change next.val + n < limit
          rw [hnextval]
          omega
        rw [hgood hok hv]
        have hsum : u.1.scalar.val + n = s.1.scalar.val + (n + 1) := by
          change next.val + n = _
          rw [hnextval]
          omega
        rw [hsum]
        simp [u, d, Function.update_idem]
    · let u : State m := ({ s.1 with ok := false }, s.2)
      have hre : Program.Executes reject s u 1 := .atom _ _
      have he : Program.Executes (smallLoop limit) s u 4 :=
        .more hg (.no (by simpa using hnext) hre) (.stop (by simp [u]))
      have hsum : ¬s.1.scalar.val + (n + 1) < limit := by omega
      exact ⟨u, 4, he, by omega, le_rfl, by simp [u, hsum], fun _ h => (hsum h).elim⟩

/-- Read a unary value into a finite control cell. An oversized or truncated
field sets rejection, even if reading starts in an already rejected state. -/
private theorem readSmall_executes {m : Nat} (limit : Nat) (hlimit : limit ≤ m + 7)
    (n : Nat) (tail : Word) (hstop : tail.head? ≠ some true) (s : State m)
    (hin : s.2 input = List.replicate n true ++ tail) :
    ∃ t k, Program.Executes (readSmall limit) s t k ∧ k ≤ 4 * n + 6 ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && ((tail.head? == some false) && decide (n < limit))) ∧
      (s.1.ok = true → tail.head? = some false → n < limit →
        t = ({ s.1 with scalar := cell n, bit := some false }, Function.update s.2 input tail.tail)) := by
  let bits := List.replicate n true ++ tail
  let d : State m := ({ s.1 with scalar := 0 }, s.2)
  let u : State m := ({ d.1 with bit := bits.head? }, Function.update s.2 input bits.tail)
  have hread : Program.Executes getBit d u 1 := by
    simpa [getBit, Instruction.step, d, u, bits, hin] using
      (Program.Executes.atom (.pop input (fun c b => { c with bit := b })) d)
  obtain ⟨v, k, hv, hk, hsize, haccept, hgood⟩ :=
    smallLoop_executes limit hlimit n tail hstop u rfl (by simp [u, bits, Function.update_self])
  have hu : (u.2 input).length ≤ (s.2 input).length := by
    simp [u, Function.update_self, hin, bits]
  let t : State m := ({ v.1 with ok := v.1.ok && boundedDelimiter limit v.1 }, v.2)
  have hreq : Program.Executes (require (boundedDelimiter limit)) v t (1 + 1) := by
    cases h : boundedDelimiter limit v.1
    · simpa [t, h, require, reject, set, Instruction.step] using
        (Program.Executes.no (g := boundedDelimiter limit) h
          (Program.Executes.atom (.load (fun c => { c with ok := false })) v))
    · simpa [t, h, require, pass, set, Instruction.step] using
        (Program.Executes.yes (g := boundedDelimiter limit) h
          (Program.Executes.atom (.load id) v))
  have hzero : u.1.scalar.val = 0 := Fin.val_zero _
  have hseq : Program.Executes (readSmall limit) s t (1 + (1 + (k + ((1 + 1) + 1)))) :=
    .seq (.atom _ _) (.seq hread (.seq hv (.seq hreq (.atom _ _))))
  refine ⟨t, _, hseq, by omega, hsize.trans hu, ?_, ?_⟩
  · simpa [t, u, d, hzero] using haccept
  · intro hok htail hn
    have hvu : v = ({ u.1 with scalar := cell (u.1.scalar.val + n), bit := tail.head? },
        Function.update u.2 input tail.tail) := hgood hok (by simpa [hzero] using hn)
    simp [t, hvu, u, d, htail, hn, hok, boundedDelimiter, cell,
      Nat.mod_eq_of_lt (hn.trans_le hlimit), Function.update_idem]

private theorem unaryInput_shape (w : Word) :
    ∃ n tail : _, w = List.replicate n true ++ tail ∧ tail.head? ≠ some true := by
  induction w with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons b w ih =>
    cases b
    · exact ⟨0, false :: w, rfl, by simp⟩
    · obtain ⟨n, tail, hw, htail⟩ := ih
      exact ⟨n + 1, tail, by simp [List.replicate_succ, hw], htail⟩

private theorem unaryInput_decodes (n : Nat) (tail : Word) (htail : tail.head? ≠ some true) :
    TimeModelSpec.readUnary (List.replicate n true ++ tail) =
      if tail.head? = some false then some (n, tail.tail) else none := by
  cases tail with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.head?_nil, List.append_nil, reduceCtorEq, ↓reduceIte] at ih
      simp [List.replicate_succ, TimeModelSpec.readUnary, ih]
  | cons b w =>
    cases b
    · induction n with
      | zero => rfl
      | succ n ih =>
        simp only [List.head?_cons, ↓reduceIte, List.tail_cons] at ih
        simp [List.replicate_succ, TimeModelSpec.readUnary, ih]
    · simp at htail

/-- Interpret the bounded reader as the same unary parser used by the word
codec, with a bound in the full remaining input length even on malformed
fields. Only the input stack can be changed. -/
private theorem readSmall_onWord {m : Nat} (limit : Nat) (hlimit : limit ≤ m + 7) (s : State m) :
    let decoded := TimeModelSpec.readUnary (s.2 input)
    ∃ t k, Program.Executes (readSmall limit) s t k ∧
      k ≤ 4 * (s.2 input).length + 6 ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && (match decoded with
        | some (n, _) => decide (n < limit)
        | none => false)) ∧
      (∀ n rest, decoded = some (n, rest) → s.1.ok = true → n < limit →
        t = ({ s.1 with scalar := cell n, bit := some false }, Function.update s.2 input rest)) ∧
      ∀ k, k ≠ input → t.2 k = s.2 k := by
  dsimp
  obtain ⟨n, tail, hw, htail⟩ := unaryInput_shape (s.2 input)
  obtain ⟨t, k, he, hcost, hsize, hok, hgood⟩ := readSmall_executes limit hlimit n tail htail s hw
  have hle : n ≤ (s.2 input).length := by simp [hw]
  have hdecode := unaryInput_decodes n tail htail
  rw [← hw] at hdecode
  refine ⟨t, k, he, by omega, hsize, ?_, ?_, ?_⟩
  · rw [hok, hdecode]
    by_cases h : tail.head? = some false <;> simp [h]
  · intro a rest hread hOK hlim
    rw [hdecode] at hread
    by_cases h : tail.head? = some false
    · simp [h] at hread
      obtain ⟨rfl, rfl⟩ := hread
      exact hgood hOK h hlim
    · simp [h] at hread
  · intro k hk
    apply he.untouched
    simpa [readSmall, Program.registers, Instruction.registers, sequence, set, getBit, reject,
      require, pass] using hk

/-- Unary fields are charged by their consumed bits. A truncated field
rejects after consuming the entire remainder. -/
private theorem readCount_onWord {m : Nat} (dst : Work m) (s : State m) :
    let decoded := TimeModelSpec.readUnary (s.2 input)
    ∃ t cost, Program.Executes (readCount dst) s t cost ∧
      cost ≤ 3 * (s.2 (.inr dst)).length + 3 * (s.2 input).length + 7 ∧
      (t.2 input).length + (t.2 (.inr dst)).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && decoded.isSome) ∧
      (∀ n rest, decoded = some (n, rest) →
        t = ({ s.1 with top := none, bit := some false },
          Function.update (Function.update s.2 input rest) (.inr dst) (List.replicate n 0))) ∧
      ∀ k, k ≠ input → k ≠ .inr dst → t.2 k = s.2 k := by
  dsimp
  obtain ⟨n, tail, hw, htail⟩ := unaryInput_shape (s.2 input)
  have h := readCount_executes dst n tail htail s hw
  have hd := unaryInput_decodes n tail htail
  rw [← hw] at hd
  have hn : n ≤ (s.2 input).length := by simp [hw]
  refine ⟨_, _, h, by omega, ?_, ?_, ?_, ?_⟩
  · have hne : input ≠ (.inr dst : Register m) := by simp
    simp only [Function.update_self, Function.update_of_ne hne, List.length_replicate,
      List.length_tail, hw, List.length_append]
    omega
  · rw [hd]
    by_cases ht : tail.head? = some false <;> simp [ht]
  · intro a rest ha
    rw [hd] at ha
    by_cases ht : tail.head? = some false
    · simp [ht] at ha
      obtain ⟨rfl, rfl⟩ := ha
      simp [ht]
    · simp [ht] at ha
  · intro k hi hk
    simp only [Function.update_of_ne hi, Function.update_of_ne hk]

private def casesSmall {m : Nat} (key : Control m → Cell m) (bs : List (Nat × Code m))
    (other : Code m) : Code m :=
  bs.foldr (fun (n, a) b => .ite (fun s => (key s).val == n) a b) other

private def emitSmall {m : Nat} (key : Control m → Cell m) : Code m :=
  .seq (casesSmall key ((List.range (m + 7)).map fun n =>
    (n, sequence (List.replicate n (putBit true)))) pass) (putBit false)

private def readHeaderCase {m : Nat} (p : Nat) : Code m :=
  .seq (tick (field p .present)) (readCount (field p .height))

private def readHeaderItem (m : Nat) : Code m :=
  .seq (.seq (readSmall m) (require fun s => s.prev.val < s.scalar.val))
    (test (·.ok) (.seq (set fun s => {s with prev := s.scalar})
      (casesSmall (·.scalar) ((allowedPrimes m).map fun p => (p, readHeaderCase p)) reject)))

private def readHeader (m : Nat) : Code m :=
  let count := scratch .count
  sequence [readCount count, repeatCount count (scratch .copyCount) (readHeaderItem m)]

private def banks (m : Nat) (body : Nat → Code m) : Code m :=
  sequence ((allowedPrimes m).map fun p => ifPresent p (body p))

private def storeScalar {m : Nat} (p : Nat) (dst : Work m) : Code m :=
  sequence [readSmall p, test (·.ok) (pushWork dst (·.scalar))]

/-- Store one well-formed scalar in the designated work stack. Reading the
unary scalar and pushing its dictionary cell cost at most four steps per
true bit and nine steps for the tests, delimiter and sequencing. -/
private theorem storeScalar_executes {m : Nat} (p : Nat) (hlimit : p ≤ m + 7)
    (dst : Work m) (n : Nat) (hn : n < p) (rest : Word) (s : State m)
    (hok : s.1.ok = true) (hin : s.2 input = TimeModelSpec.unary n ++ rest) :
    ∃ k, Program.Executes (storeScalar p dst) s
      ({ s.1 with scalar := cell n, bit := some false },
        Function.update (Function.update s.2 input rest) (.inr dst)
          (cell n :: s.2 (.inr dst))) k ∧ k ≤ 4 * n + 9 := by
  have hin' : s.2 input = List.replicate n true ++ false :: rest := by
    simpa [TimeModelSpec.unary, List.append_assoc] using hin
  obtain ⟨t, c, hr, hc, hsize, hvalid, ht⟩ :=
    readSmall_executes p hlimit n (false :: rest) (by simp) s hin'
  have hteq : t = ({ s.1 with scalar := cell n, bit := some false },
      Function.update s.2 input rest) := ht hok rfl hn
  subst t
  let u : State m := ({ s.1 with scalar := cell n, bit := some false },
    Function.update (Function.update s.2 input rest) (.inr dst)
      (cell n :: s.2 (.inr dst)))
  have hpush : Program.Executes (pushWork dst (·.scalar))
      ({ s.1 with scalar := cell n, bit := some false }, Function.update s.2 input rest) u 1 := by
    simpa [u, pushWork, Instruction.step, Function.update_of_ne] using
      (Program.Executes.atom (.push (.inr dst) (·.scalar))
        ({ s.1 with scalar := cell n, bit := some false }, Function.update s.2 input rest))
  refine ⟨c + ((1 + 1) + 1), ?_, by omega⟩
  exact .seq hr (.seq (.yes hok hpush) (.atom _ _))

/-- The scalar store agrees with the parser on all words. A failed scalar
test cannot write to the destination stack. -/
private theorem storeScalar_onWord {m : Nat} (p : Nat) (hlimit : p ≤ m + 7)
    (dst : Work m) (s : State m) :
    ∃ t k, Program.Executes (storeScalar p dst) s t k ∧
      k ≤ 4 * (s.2 input).length + 9 ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && (readScalar p (s.2 input)).isSome) ∧
      (workContents t dst).length ≤ (workContents s dst).length + 1 ∧
      (∀ n rest, readScalar p (s.2 input) = some (n, rest) → s.1.ok = true →
        t.2 input = rest ∧ workContents t dst = cell n :: workContents s dst) := by
  obtain ⟨u, n, he, hc, hs, hok, hgood, hframe⟩ := readSmall_onWord p hlimit s
  have hdecode : (readScalar p (s.2 input)).isSome =
      (match TimeModelSpec.readUnary (s.2 input) with
        | some (n, _) => decide (n < p)
        | none => false) := by
    cases h : TimeModelSpec.readUnary (s.2 input) with
    | none => simp [readScalar, h]
    | some nr =>
      obtain ⟨x, rest⟩ := nr
      by_cases hx : x < p <;> simp [readScalar, h, hx]
  rw [← hdecode] at hok
  cases hTest : u.1.ok
  · refine ⟨u, n + ((1 + 1) + 1), .seq he (.seq (.no hTest (.atom _ _)) (.atom _ _)),
      by omega, hs, hok, ?_, ?_⟩
    · rw [show workContents u dst = workContents s dst from hframe _ (by simp [input])]
      omega
    · intro x rest hread hsok
      simp [hTest, hread, hsok] at hok
  · let t : State m := (u.1, Function.update u.2 (.inr dst) (u.1.scalar :: u.2 (.inr dst)))
    have hpush : Program.Executes (pushWork dst (·.scalar)) u t 1 := .atom _ _
    refine ⟨t, n + ((1 + 1) + 1), .seq he (.seq (.yes hTest hpush) (.atom _ _)),
      by omega, ?_, hok, ?_, ?_⟩
    · simpa [t, Function.update_of_ne] using hs
    · have hEq : u.2 (.inr dst) = s.2 (.inr dst) := hframe _ (by simp [input])
      simp [t, workContents, hEq]
    · intro x rest hread hsok
      cases hu : TimeModelSpec.readUnary (s.2 input) with
      | none => simp [readScalar, hu] at hread
      | some nr =>
        obtain ⟨a, tail⟩ := nr
        by_cases ha : a < p
        · simp [readScalar, hu, ha] at hread
          obtain ⟨rfl, rfl⟩ := hread
          dsimp only [t]
          rw [hgood a tail hu hsok ha]
          simp [workContents, Function.update_of_ne]
        · simp [readScalar, hu, ha] at hread

/-- A reader's store is in reverse order while fields are being appended.
Rejection is recorded in finite control even if a malformed field has
already consumed part of the input. -/
private def StoreResult {m : Nat} {α : Type} (reader : Reader α)
    (pack : α → List (Cell m)) (dst : Work m) (s t : State m) : Prop :=
  (t.2 input).length ≤ (s.2 input).length ∧
    t.1.ok = (s.1.ok && (reader (s.2 input)).isSome) ∧
    ∀ x tail, reader (s.2 input) = some (x, tail) → s.1.ok = true →
      t.2 input = tail ∧ workContents t dst = (pack x).reverse ++ workContents s dst

/-- Execute the reading loop with a preloaded snapshot of the requested
field count. The same bound covers an early failure of the item reader. -/
private theorem readListLoop_executes {m : Nat} {α : Type}
    (reader : Reader α) (pack : α → List (Cell m)) (dst snapshot : Work m)
    (hne : dst ≠ snapshot) (body : Code m) (bodyCost : Nat) (inv : State m → Prop)
    (hdrop : ∀ s, inv s → inv (dropSnapshot snapshot s))
    (hpeek : ∀ s, inv s → inv (peekSnapshot snapshot s))
    (hbody : ∀ s, inv s → s.1.ok = true → ∃ t k,
      Program.Executes body s t k ∧ k ≤ bodyCost ∧ inv t ∧
      workContents t snapshot = workContents s snapshot ∧ StoreResult reader pack dst s t)
    (s : State m) (hs : inv s) (htop : s.1.top = (workContents s snapshot).head?) :
    ∃ t n, Program.Executes (.while (fun c => c.ok && c.top.isSome)
      (sequence [drop snapshot, body, peekWork snapshot])) s t n ∧
      n ≤ (bodyCost + 4) * (workContents s snapshot).length + 1 ∧
      inv t ∧ (workContents t snapshot).length ≤ (workContents s snapshot).length ∧
      StoreResult (TimeModelSpec.readList reader (workContents s snapshot).length)
        (List.flatMap pack) dst s t := by
  generalize hc : (workContents s snapshot).length = count
  induction count generalizing s with
  | zero =>
    have hz := List.length_eq_zero_iff.mp hc
    have hg : (s.1.ok && s.1.top.isSome) = false := by simp [htop, hz]
    refine ⟨s, 1, .stop hg, by simp, hs, by omega, le_rfl, ?_, ?_⟩
    · simp [TimeModelSpec.readList]
    · intro xs tail h _
      simp [TimeModelSpec.readList] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | succ count ih =>
    cases hok : s.1.ok
    · refine ⟨s, 1, .stop (by simp [hok]), by omega, hs, by omega,
        le_rfl, by simp [hok], ?_⟩
      simp [hok]
    have hg : (s.1.ok && s.1.top.isSome) = true := by
      rw [hok, htop]
      cases h : workContents s snapshot with
      | nil => simp [h] at hc
      | cons => simp
    let d := dropSnapshot snapshot s
    have hdInput : d.2 input = s.2 input := by
      simp [d, dropSnapshot, Instruction.step, Function.update_of_ne]
    have hdDst : workContents d dst = workContents s dst := by
      simp [d, dropSnapshot, Instruction.step, workContents, Function.update_of_ne, hne]
    obtain ⟨e, c, he, heCost, heInv, heSnap, heInput, heOk, heGood⟩ :=
      hbody d (hdrop s hs) hok
    let u := peekSnapshot snapshot e
    have huCount : (workContents u snapshot).length = count := by
      change (workContents e snapshot).length = _
      rw [heSnap]
      simp [d, dropSnapshot, Instruction.step, workContents, hc]
    obtain ⟨t, k, ht, htCost, htInv, htSnap, htInput, htOk, htGood⟩ :=
      ih u (hpeek e heInv) rfl huCount
    have hrun : Program.Executes (sequence [drop snapshot, body, peekWork snapshot])
        s u (1 + (c + (1 + 1))) :=
      .seq (.atom _ _) (.seq he (.seq (.atom _ _) (.atom _ _)))
    have hmul : (bodyCost + 4) * (count + 1) = (bodyCost + 4) * count + bodyCost + 4 := by
      rw [Nat.mul_succ]
      omega
    have huInput : u.2 input = e.2 input := rfl
    have huOk : u.1.ok = (s.1.ok && (reader (s.2 input)).isSome) := by
      change e.1.ok = (d.1.ok && (reader (s.2 input)).isSome)
      rwa [hdInput] at heOk
    refine ⟨t, k + ((1 + (c + (1 + 1))) + 1), .more hg hrun ht, ?_,
      htInv, by omega, htInput.trans (huInput ▸ (hdInput ▸ heInput)), ?_, ?_⟩
    · change _ ≤ (bodyCost + 4) * (count + 1) + 1
      rw [hmul]
      omega
    · rw [htOk, huOk]
      cases hr : reader (s.2 input) with
      | none => simp [hr, TimeModelSpec.readList]
      | some pair =>
        obtain ⟨x, tail⟩ := pair
        have hrest := (heGood x tail (by rwa [hdInput]) hok).1
        rw [huInput, hrest]
        cases htail : TimeModelSpec.readList reader count tail <;>
          simp [TimeModelSpec.readList, hr, htail, hok]
    · intro xs tail hread _
      cases hr : reader (s.2 input) with
      | none => simp [TimeModelSpec.readList, hr] at hread
      | some pair =>
        obtain ⟨x, mid⟩ := pair
        obtain ⟨heRest, heDst⟩ := heGood x mid (by rwa [hdInput]) hok
        have huRest : u.2 input = mid := heRest
        have huGood : u.1.ok = true := by simp [huOk, hok, hr]
        cases htail : TimeModelSpec.readList reader count mid with
        | none => simp [TimeModelSpec.readList, hr, htail] at hread
        | some pair =>
          obtain ⟨ys, rest⟩ := pair
          simp [TimeModelSpec.readList, hr, htail] at hread
          obtain ⟨rfl, rfl⟩ := hread
          obtain ⟨htRest, htDst⟩ := htGood ys rest (by rwa [huRest]) huGood
          refine ⟨htRest, ?_⟩
          change workContents t dst = (List.flatMap pack (x :: ys)).reverse ++ workContents s dst
          rw [htDst]
          change _ ++ workContents e dst = _
          rw [heDst, hdDst]
          simp [List.reverse_append, List.append_assoc]

private def readRectangle {m : Nat} (p : Nat) (height width dst : Work m) : Code m :=
  sequence [repeatCount height (scratch .rowCount)
    (.seq (storeScalar p dst) (repeatCount width (scratch .colCount) (storeScalar p dst))),
    restoreOrder dst]

private def readBankRectangle {m : Nat} (p : Nat) : Code m :=
  .seq (clearWork (field p .matrix))
    (readRectangle p (field p .height) (field p .width) (field p .matrix))

private def readVector {m : Nat} (p : Nat) (width dst : Work m) : Code m :=
  sequence [set (fun s => { s with mark := false }),
    repeatCount width (scratch .colCount)
      (.seq (storeScalar p dst) (set fun s => { s with mark := s.mark || s.scalar.val != 0 })),
    restoreOrder dst]

private def vectorBody {m : Nat} (p : Nat) (dst : Work m) : Code m :=
  .seq (storeScalar p dst) (set fun s => { s with mark := s.mark || s.scalar.val != 0 })

private theorem vectorBody_executes {m : Nat} (p : Nat) (hlimit : p ≤ m + 7)
    (dst : Work m) (n : Nat) (hn : n < p) (rest : Word) (s : State m)
    (hok : s.1.ok = true) (hin : s.2 input = TimeModelSpec.unary n ++ rest) :
    ∃ k, Program.Executes (vectorBody p dst) s
      ({ s.1 with scalar := cell n, bit := some false, mark := s.1.mark || n != 0 },
        Function.update (Function.update s.2 input rest) (.inr dst)
          (cell n :: s.2 (.inr dst))) k ∧ k ≤ 4 * n + 10 := by
  obtain ⟨k, he, hk⟩ := storeScalar_executes p hlimit dst n hn rest s hok hin
  have hv : (cell n : Cell m).val = n := Nat.mod_eq_of_lt (hn.trans_le hlimit)
  refine ⟨k + 1, ?_, by omega⟩
  have ha := Program.Executes.seq he (Program.Executes.atom
    (.load fun s => { s with mark := s.mark || s.scalar.val != 0 }) _)
  simpa [vectorBody, set, Instruction.step, hv] using ha

/-- The vector reader pushes scalars in the reverse of their input order. Its
nonzero flag is the disjunction of the marks from all consumed scalars. -/
private theorem vectorLoop_executes {m : Nat} (p : Nat) (hlimit : p ≤ m + 7)
    (snapshot dst : Work m) (hne : dst ≠ snapshot) (xs : List Nat) (rest : Word)
    (hxs : ∀ x ∈ xs, x < p) (s : State m) (hok : s.1.ok = true)
    (hinput : s.2 input = xs.flatMap TimeModelSpec.unary ++ rest)
    (hcount : (workContents s snapshot).length = xs.length)
    (htop : s.1.top = (workContents s snapshot).head?) :
    ∃ t k, Program.Executes
      (.while (fun c => c.ok && c.top.isSome)
        (sequence [drop snapshot, vectorBody p dst, peekWork snapshot])) s t k ∧
      k ≤ (4 * p + 14) * xs.length + 1 ∧
      t.1.ok = true ∧ t.1.mark = (s.1.mark || xs.any (· != 0)) ∧
      t.2 input = rest ∧ workContents t dst = (xs.map cell).reverse ++ workContents s dst ∧
      workContents t snapshot = [] := by
  induction xs generalizing s with
  | nil =>
    have hnil : workContents s snapshot = [] :=
      List.length_eq_zero_iff.mp (by simpa using hcount)
    have hg : (s.1.ok && s.1.top.isSome) = false := by simp [htop, hnil]
    exact ⟨s, 1, .stop hg, by simp, hok, by simp, by simpa using hinput, by simp, hnil⟩
  | cons x xs ih =>
    have hg : (s.1.ok && s.1.top.isSome) = true := by
      rw [hok, htop]
      cases he : workContents s snapshot with
      | nil => simp [he] at hcount
      | cons a tail => simp
    let d := dropSnapshot snapshot s
    have hd : d.2 input = TimeModelSpec.unary x ++ (xs.flatMap TimeModelSpec.unary ++ rest) := by
      simpa [d, dropSnapshot, Instruction.step, Function.update_of_ne, List.append_assoc] using hinput
    obtain ⟨n, he, hn⟩ := vectorBody_executes p hlimit dst x (hxs x (by simp))
      (xs.flatMap TimeModelSpec.unary ++ rest) d hok hd
    let e : State m := ({ d.1 with scalar := cell x, bit := some false, mark := d.1.mark || x != 0 },
      Function.update (Function.update d.2 input (xs.flatMap TimeModelSpec.unary ++ rest)) (.inr dst)
        (cell x :: d.2 (.inr dst)))
    let u := peekSnapshot snapshot e
    have hucount : (workContents u snapshot).length = xs.length := by
      simp only [u, e, peekSnapshot, Instruction.step, workContents,
        Function.update_of_ne (Sum.inr_injective.ne hne.symm)]
      have htail : d.2 (.inr snapshot) = (workContents s snapshot).tail := by
        simp [d, dropSnapshot, Instruction.step, Function.update_self]
      rw [Function.update_of_ne (by simp [input]), htail, List.length_tail, hcount, List.length_cons]
      omega
    have huinput : u.2 input = xs.flatMap TimeModelSpec.unary ++ rest := by
      simp [u, e, peekSnapshot, Instruction.step, Function.update_of_ne]
    have hudst : workContents u dst = cell x :: workContents s dst := by
      simp [u, e, peekSnapshot, d, dropSnapshot, Instruction.step, Function.update_of_ne,
        hne, workContents]
    obtain ⟨t, k, hr, hk, hok', hm, hi, hv, hs⟩ := ih
      (fun v hv => hxs v (List.mem_cons_of_mem x hv)) u hok huinput hucount rfl
    have hbody : Program.Executes (sequence [drop snapshot, vectorBody p dst, peekWork snapshot])
        s u (1 + (n + (1 + 1))) :=
      .seq (.atom _ _) (.seq he (.seq (.atom _ _) (.atom _ _)))
    refine ⟨t, k + ((1 + (n + (1 + 1))) + 1), .more hg hbody hr, ?_, hok', ?_, hi, ?_, hs⟩
    · rw [List.length_cons, Nat.mul_succ]
      have hx := hxs x (by simp)
      omega
    · simpa [u, e, d, peekSnapshot, dropSnapshot, Instruction.step, Bool.or_assoc] using hm
    · simpa [hudst, List.reverse_cons, List.append_assoc] using hv

/-- The vector loop either consumes the requested list of scalar fields or
sets rejection at the first invalid field. The bound applies to either
case. -/
private theorem vectorLoop_onWord {m : Nat} (p : Nat) (hlimit : p ≤ m + 7)
    (snapshot dst : Work m) (hne : dst ≠ snapshot) (s : State m)
    (htop : s.1.top = (workContents s snapshot).head?) :
    ∃ t k, Program.Executes
      (.while (fun c => c.ok && c.top.isSome)
        (sequence [drop snapshot, vectorBody p dst, peekWork snapshot])) s t k ∧
      k ≤ (4 * (s.2 input).length + 14) * (workContents s snapshot).length + 1 ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && (TimeModelSpec.readList (readScalar p)
        (workContents s snapshot).length (s.2 input)).isSome) := by
  generalize hn : (workContents s snapshot).length = n
  induction n generalizing s with
  | zero =>
    have hsnap := List.length_eq_zero_iff.mp hn
    have hg : (s.1.ok && s.1.top.isSome) = false := by simp [htop, hsnap]
    exact ⟨s, 1, .stop hg, by simp, le_rfl, by simp [TimeModelSpec.readList]⟩
  | succ n ih =>
    cases hok : s.1.ok
    · exact ⟨s, 1, .stop (by simp [hok]), Nat.le_add_left 1 _, le_rfl, by simp [hok]⟩
    have hg : (s.1.ok && s.1.top.isSome) = true := by
      rw [hok, htop]
      cases h : workContents s snapshot with
      | nil => simp [h] at hn
      | cons => simp
    let d := dropSnapshot snapshot s
    have hd : d.2 input = s.2 input := by
      simp [d, dropSnapshot, Instruction.step, Function.update_of_ne]
    obtain ⟨e, c, he, hc, hein, heok, hdLen, hgood⟩ := storeScalar_onWord p hlimit dst d
    rw [hd] at hc hein heok hgood
    let f : State m := ({ e.1 with mark := e.1.mark || e.1.scalar.val != 0 }, e.2)
    let u := peekSnapshot snapshot f
    have hrun : Program.Executes (vectorBody p dst) d f (c + 1) := .seq he (.atom _ _)
    have hbody : Program.Executes (sequence [drop snapshot, vectorBody p dst, peekWork snapshot])
        s u (1 + ((c + 1) + (1 + 1))) :=
      .seq (.atom _ _) (.seq hrun (.seq (.atom _ _) (.atom _ _)))
    have hSnap : workContents e snapshot = workContents d snapshot := by
      apply he.untouched
      simp [storeScalar, readSmall, sequence, Program.registers, Instruction.registers, set, getBit,
        test, pushWork, reject, require, pass, hne.symm]
    have hu : (workContents u snapshot).length = n := by
      change (workContents e snapshot).length = _
      rw [hSnap]
      simp only [d, dropSnapshot, Instruction.step, Function.update_self, workContents,
        List.length_tail, hn]
      omega
    obtain ⟨t, k, ht, htCost, htIn, htOk⟩ := ih u rfl hu
    have hle : 4 * (u.2 input).length + 14 ≤ 4 * (s.2 input).length + 14 := by
      change (e.2 input).length ≤ (s.2 input).length at hein
      change 4 * (e.2 input).length + 14 ≤ _
      omega
    refine ⟨t, k + ((1 + ((c + 1) + (1 + 1))) + 1), .more hg hbody ht, ?_,
      htIn.trans hein, ?_⟩
    · have hcost := htCost.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) 1)
      rw [Nat.mul_succ]
      omega
    · have hU : u.1.ok = (s.1.ok && (readScalar p (s.2 input)).isSome) := heok
      rw [htOk, hU]
      cases hh : readScalar p (s.2 input) with
      | none => simp [hh, TimeModelSpec.readList]
      | some z =>
        obtain ⟨a, rest⟩ := z
        have hrest : u.2 input = rest := (hgood a rest hh hok).1
        rw [hrest]
        cases hnext : TimeModelSpec.readList (readScalar p) n rest <;>
          simp [TimeModelSpec.readList, hh, hnext, hok]

/-- Validate and materialize a vector of exactly the number of coordinates
stored in the width register, in input order. Includes the linear costs
of counter copying, scalar reading, restoring order and scratch cleanup. -/
private theorem readVector_executes {m : Nat} (p : Nat) (hlimit : p ≤ m + 7)
    (width dst : Work m) (hw : width ≠ scratch .colCount) (hwt : width ≠ scratch .twins)
    (hds : dst ≠ scratch .colCount) (hdc : dst ≠ scratch .cursor)
    (hdt : dst ≠ scratch .twins) (xs : List Nat) (rest : Word) (s : State m)
    (hxs : ∀ x ∈ xs, x < p) (hok : s.1.ok = true)
    (hin : s.2 input = xs.flatMap TimeModelSpec.unary ++ rest)
    (hwidth : (workContents s width).length = xs.length) :
    ∃ t k, Program.Executes (readVector p width dst) s t k ∧
      k ≤ (4 * p + 44) * xs.length + 19 * (workContents s dst).length +
        3 * (workContents s (scratch .colCount)).length +
        3 * (workContents s (scratch .cursor)).length +
        3 * (workContents s (scratch .twins)).length + 32 ∧
      t.1.ok = true ∧ t.1.mark = xs.any (· != 0) ∧
      t.2 input = rest ∧ workContents t dst = (workContents s dst).reverse ++ xs.map cell := by
  let snap : Work m := scratch .colCount
  let twins : Work m := scratch .twins
  let cursor : Work m := scratch .cursor
  have hst : snap ≠ twins := by simp [snap, twins, scratch]
  have hsc : snap ≠ cursor := by simp [snap, cursor, scratch]
  have htc : twins ≠ cursor := by simp [twins, cursor, scratch]
  let a : State m := ({ s.1 with mark := false }, s.2)
  let b : State m := ({ a.1 with top := none },
    Function.update (Function.update a.2 (.inr snap) (workContents a width)) (.inr twins) [])
  let c := peekSnapshot snap b
  have hcopy := copyWork_executes width snap hw hwt hst a
  have hpeek : Program.Executes (peekWork snap) b c 1 := .atom _ _
  have hpeekWork (k : Work m) (hs : k ≠ snap) (ht : k ≠ twins) :
      workContents c k = workContents s k := by
    have h1 : (Sum.inr k : Register m) ≠ .inr snap := Sum.inr_injective.ne hs
    have h2 : (Sum.inr k : Register m) ≠ .inr twins := Sum.inr_injective.ne ht
    simp only [c, peekSnapshot, Instruction.step, b, a, workContents,
      Function.update_of_ne h1, Function.update_of_ne h2]
  have hcsnap : (workContents c snap).length = xs.length := by
    have h1 : (Sum.inr snap : Register m) ≠ .inr twins := Sum.inr_injective.ne hst
    simpa only [c, peekSnapshot, Instruction.step, b, a, workContents,
      Function.update_of_ne h1, Function.update_self] using hwidth
  have hcin : c.2 input = xs.flatMap TimeModelSpec.unary ++ rest := by
    simpa [c, peekSnapshot, Instruction.step, b, a, Function.update_of_ne] using hin
  obtain ⟨d, l, hloop, hl, hdok, hmark, hdin, hddst, hdsnap⟩ :=
    vectorLoop_executes p hlimit snap dst hds xs rest hxs c hok hcin hcsnap rfl
  have hloopFrame (k : Work m) (hs : k ≠ snap) (hd : k ≠ dst) :
      workContents d k = workContents c k := by
    apply hloop.untouched
    simp [Program.registers, Instruction.registers, sequence, drop, popWork, peekWork,
      vectorBody, storeScalar, readSmall, set, getBit, test, reject, require, pass, pushWork, hs, hd]
  let e : State m := ({ d.1 with top := none }, Function.update d.2 (.inr snap) [])
  let t : State m := ({ e.1 with top := none }, Function.update (Function.update
    (Function.update e.2 (.inr dst) (workContents e dst).reverse) (.inr twins) []) (.inr cursor) [])
  have hclear : Program.Executes (clearWork snap) d e 2 := by
    have h := clearWork_executes snap d
    change d.2 (.inr snap) = [] at hdsnap
    simpa only [e, hdsnap, List.length_nil, Nat.mul_zero, Nat.zero_add] using h
  have hrestore := restoreOrder_executes dst hdc hdt e
  have hcurTwins : workContents e cursor = workContents s cursor ∧ workContents e twins = [] := by
    have h1 : (Sum.inr cursor : Register m) ≠ .inr snap :=
      Sum.inr_injective.ne hsc.symm
    have h2 : (Sum.inr twins : Register m) ≠ .inr snap :=
      Sum.inr_injective.ne hst.symm
    constructor
    · change Function.update d.2 (.inr snap) [] (.inr cursor) = _
      rw [Function.update_of_ne h1, ← show workContents d cursor = d.2 (.inr cursor) from rfl,
        hloopFrame cursor hsc.symm hdc.symm, hpeekWork cursor hsc.symm htc.symm]
    · change Function.update d.2 (.inr snap) [] (.inr twins) = _
      rw [Function.update_of_ne h2, ← show workContents d twins = d.2 (.inr twins) from rfl,
        hloopFrame twins hst.symm hdt.symm]
      simp only [c, peekSnapshot, Instruction.step, b, workContents, Function.update_self]
  have hedst : workContents e dst = (xs.map cell).reverse ++ workContents s dst := by
    have h1 : (Sum.inr dst : Register m) ≠ .inr snap := Sum.inr_injective.ne hds
    change Function.update d.2 (.inr snap) [] (.inr dst) = _
    rw [Function.update_of_ne h1, ← show workContents d dst = d.2 (.inr dst) from rfl,
      hddst, hpeekWork dst hds hdt]
  let k := 1 + (((11 * (workContents s width).length + 3 * (workContents s snap).length +
        3 * (workContents s twins).length + 9) + (1 + (l + (2 + 1)))) +
      ((19 * (workContents e dst).length + 3 * (workContents e cursor).length +
        3 * (workContents e twins).length + 16) + 1))
  have he : Program.Executes (readVector p width dst) s t k :=
    .seq (.atom _ _) (.seq (.seq hcopy (.seq hpeek (.seq hloop
      (.seq hclear (.atom _ _))))) (.seq hrestore (.atom _ _)))
  refine ⟨t, k, he, ?_, hdok, ?_, ?_, ?_⟩
  · dsimp only [k]
    rw [hwidth, hedst, hcurTwins.1, hcurTwins.2, List.length_append, List.length_reverse,
      List.length_map, List.length_nil]
    have hm : (4 * p + 44) * xs.length = (4 * p + 14) * xs.length + 30 * xs.length := by
      rw [show 4 * p + 44 = 4 * p + 14 + 30 by omega, Nat.add_mul]
    change _ ≤ (4 * p + 44) * xs.length + 19 * (workContents s dst).length +
      3 * (workContents s snap).length + 3 * (workContents s cursor).length +
      3 * (workContents s twins).length + 32
    rw [hm]
    omega
  · simpa [t, e, c, peekSnapshot, Instruction.step, b, a] using hmark
  · simpa [t, e, Function.update_of_ne] using hdin
  · have h1 : (Sum.inr dst : Register m) ≠ .inr cursor := Sum.inr_injective.ne hdc
    have h2 : (Sum.inr dst : Register m) ≠ .inr twins := Sum.inr_injective.ne hdt
    simp only [t, workContents, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_self]
    rw [← show workContents e dst = e.2 (.inr dst) from rfl, hedst, List.reverse_append,
      List.reverse_reverse]

private def fetch {m : Nat} (dst : Control m → Cell m → Control m) : Code m :=
  .seq (peekWork (scratch .cursor))
    (.ite (·.top.isSome) (set fun s => dst s (s.top.getD 0)) reject)

private def listAccess {m : Nat} (src idx : Work m)
    (dst : Control m → Cell m → Control m) : Code m :=
  let cursor := scratch .cursor
  sequence [copyWork src cursor, repeatCount idx (scratch .seekCol) (drop cursor),
    fetch dst, clearWork cursor]

/-- Access a cell of the indicated row. Each seek copies the stored matrix
and advances by complete rows. The extra cell per row is the offset. -/
private def matrixAccess {m : Nat} (src width i j : Work m) (coeff : Bool)
    (dst : Control m → Cell m → Control m) : Code m :=
  let cursor := scratch .cursor
  sequence [copyWork src cursor, repeatCount i (scratch .seekRow)
      (.seq (drop cursor) (repeatCount width (scratch .seekCol) (drop cursor))),
    repeatCount j (scratch .seekCol) (drop cursor),
    if coeff then drop cursor else pass, fetch dst, clearWork cursor]

private def captureLeft {m : Nat} : Control m → Cell m → Control m :=
  fun s a => { s with left := a }

private def captureRight {m : Nat} : Control m → Cell m → Control m :=
  fun s a => { s with right := a }

private def captureAcc {m : Nat} : Control m → Cell m → Control m :=
  fun s a => { s with accum := a }

private def accumulation {m : Nat} (T : ScalarTable) : Code m :=
  set fun s => { s with accum := cell (T.add s.accum.val (T.mul s.left.val s.right.val)) }

private def zeroAcc {m : Nat} : Code m := set fun s => { s with accum := 0 }

private def tableCode (m : Nat) (p : Nat) (body : ScalarTable → Code m) : Code m :=
  match dictionary (dictionaries m) p with
  | none => reject
  | some T => body T

private def boundedIndex {m : Nat} (n idx : Work m) : Code m :=
  sequence [copyWork n (scratch .cursor), repeatCount idx (scratch .seekCol) (drop (scratch .cursor)),
    peekWork (scratch .cursor), require (·.top.isSome), clearWork (scratch .cursor)]

private def entryCode (m : Nat) : Code m :=
  sequence [readSmall m, set (fun s => { s with prev := s.scalar }),
    readCount (scratch .inputRow), readCount (scratch .inputCol),
    casesSmall (·.prev) ((allowedPrimes m).map fun p =>
      (p, sequence [peekWork (field p .present), require (·.top.isSome),
        boundedIndex (field p .height) (scratch .inputRow),
        boundedIndex (field p .width) (scratch .inputCol),
        test (·.ok) (.seq
          (matrixAccess (field p .matrix) (field p .width) (scratch .inputRow)
            (scratch .inputCol) true captureAcc)
          (emitSmall (·.accum)))])) reject]

private def emitCoefficients {m : Nat} (k : Work m) : Code m :=
  .seq (peekWork k) (.while (·.top.isSome)
    (sequence [set (fun s => { s with accum := s.top.getD 0 }),
      emitSmall (·.accum), drop k, peekWork k]))

private def emitNormalized {m : Nat} (p : Nat) (result : Work m) : Code m :=
  .ite (·.mark)
        (sequence [putBit true, emitSmall (fun _ => cell p), emitSmall (·.rhs),
          restoreOrder result, emitCoefficients result])
        (.seq (putBit false) (.ite (fun s => s.rhs.val == 0) (putBit false) (putBit true)))

private def pullDotBody {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  let i := scratch .inner
  let j := scratch .col
  sequence [listAccess (field p .vector) i captureLeft,
    matrixAccess (field p .matrix) (field p .width) i j false captureRight, accumulation T]

private def pullDotColumn {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  .seq zeroAcc (forIndex (field p .height) (scratch .inner) (scratch .innerCount)
    (pullDotBody p T))

private def pullCoeffBody {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  sequence [tick (scratch .col), pullDotColumn p T,
    pushWork (scratch .coefficients) (·.accum),
    set (fun s => {s with mark := s.mark || s.accum.val != 0})]

private def pullCoefficients {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  repeatCount (field p .width) (scratch .colCount) (pullCoeffBody p T)

private def subtractOffset {m : Nat} (T : ScalarTable) : Code m :=
  set (fun s => { s with
    rhs := cell (T.sub s.rhs.val s.accum.val)
    mark := false })

private def pullCompute {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  sequence [clearWork (scratch .col), pullDotColumn p T, subtractOffset T,
    pullCoefficients p T, emitNormalized p (scratch .coefficients)]

private def pullReadFields {m : Nat} (p : Nat) : Code m :=
  let g := field p .vector
  sequence [peekWork (field p .present), require (·.top.isSome),
    readSmall p, set (fun s => { s with rhs := s.scalar }),
    clearWork g, readVector p (field p .height) g, require (·.mark)]

private def pullLinear (m p : Nat) : Code m :=
  tableCode m p fun T =>
    .seq (pullReadFields p)
      (test (·.ok) (.seq (clearWork (scratch .coefficients)) (pullCompute p T)))

private def pullConstant {m : Nat} : Code m :=
  sequence [require (fun s => s.bit == some false), getBit, require (·.bit.isSome),
      putBit false, .ite (fun s => s.bit == some true) (putBit true) (putBit false)]

private def pullLinearDispatch (m : Nat) : Code m :=
  .seq (readSmall m) (test (·.ok) (casesSmall (·.scalar)
    ((allowedPrimes m).map fun p => (p, pullLinear m p)) reject))

private def pullCode (m : Nat) : Code m :=
  sequence [getBit, .ite (fun s => s.bit == some true)
    (pullLinearDispatch m)
    pullConstant]

private def flushOutput {m : Nat} : Code m :=
  .seq (Program.transferStack reverseOutput output
    (fun s b => { s with bit := b }) (·.bit.isSome) (fun s => s.bit.getD false))
    (.atom (.push output (fun _ => true)))

private def commitPrefix {m : Nat} : Code m :=
  sequence [peekBit 0, require (fun s => s.bit.isNone), test (·.ok) flushOutput]

private def cleanup {m : Nat} : Code m :=
  .seq (clearBits 0) (.seq (clearBits 2) (sequence ((workStacks m).map clearWork)))

private def commit {m : Nat} : Code m := .seq commitPrefix cleanup

private def readMatrixPrefixCode (m : Nat) : Code m :=
  sequence [readHeader m, banks m (fun p => readCount (field p .width)),
    banks m readBankRectangle]


/-- Decode and execute the two dense word operations over the fixed prime
dictionary. All unbounded quantities are stored on stacks. -/
private def preCommit (m : Nat) : Code m :=
  sequence [readSmall 6, set (fun s => { s with tag := s.scalar }),
    require (fun s => [1, 5].contains s.tag.val),
    test (·.ok) (readMatrixPrefixCode m),
    test (·.ok) (casesSmall (·.tag) [(1, entryCode m), (5, pullCode m)] reject)]

private def program (m : Nat) : Code m := .seq (preCommit m) commit

/-- Finite-alphabet TM2 obtained by lowering the two kernels to pushes, pops,
peeks, and guards on finite control. -/
noncomputable def denseMachine (m : Nat) : Turing.FinTM2 :=
  let p := program m
  letI : Fintype p.Label := p.labelFinite
  portMachine (fun _ : Work m => Cell m) (some p.start) ({} : Control m) fun
    | none => .load (fun _ => {}) .halt
    | some q => p.code some none q

theorem denseMachine_finite (m : Nat) : Nonempty (∀ k, Fintype ((denseMachine m).Γ k)) := by
  change Nonempty (∀ k : Register m, Fintype (Alphabet k))
  exact ⟨fun _ => inferInstance⟩

private noncomputable def initialData (m : Nat) (w : Word) : Data (@Alphabet m) (Control m) :=
  let c := Turing.initList (denseMachine m) w
  (c.var, c.stk)

private noncomputable def outputStacks (m : Nat) (w : Word) : ∀ k : Register m, List (Alphabet k) :=
  (Turing.haltList (denseMachine m) w).stk

/-- The lowering preserves the cost of the structured execution. One extra TM2
instruction restores the initial control state and halts. -/
private theorem denseOutputs {m n : Nat} {w out : Word} {d : Data (@Alphabet m) (Control m)}
    (run : (program m).Executes (initialData m w) d n)
    (hclean : d.2 = outputStacks m out) :
    Nonempty (Turing.TM2OutputsInTime (denseMachine m) w (some out) (n + 1)) := by
  let M := denseMachine m
  have run' := run.toRuns M.m some none (by intro l; rfl)
  obtain ⟨run'⟩ := run'
  have hend : M.step (Program.cfg none d) = some (Turing.haltList M out) := by
    change some (Turing.TM2.Cfg.mk (Γ := Alphabet) (Λ := Option (program m).Label) none ({} : Control m) d.2) = _
    rw [hclean]
    rfl
  have last : StateTransition.EvalsToInTime M.step (Program.cfg none d)
      (some (Turing.haltList M out)) 1 := ⟨⟨1, hend⟩, le_rfl⟩
  unfold Turing.TM2OutputsInTime
  rw [Nat.add_comm]
  exact ⟨run'.trans _ _ _ _ _ _ last⟩

/-- A uniform polynomial bound for the structured runs yields the corresponding
finite-alphabet bit-cost bound in the shared time model. -/
private theorem densePolyTime (m : Nat) (bound : Polynomial Nat)
    (runs : ∀ w : Word, ∃ n d, n ≤ bound.eval w.length ∧
      (program m).Executes (initialData m w) d n ∧ d.2 = outputStacks m (runWord m w)) :
    HasPortMachine (runWord m) := by
  let p := program m
  letI : Fintype p.Label := p.labelFinite
  refine ⟨Work m, inferInstance, inferInstance, fun _ => Cell m, fun _ => inferInstance,
    Option p.Label, inferInstance, Control m, inferInstance, some p.start, {},
    (fun | none => .load (fun _ => {}) .halt | some q => p.code some none q),
    bound + 1, ?_⟩
  change ∀ w : Word, Nonempty (Turing.TM2OutputsInTime (denseMachine m) w (some (runWord m w)) _)
  intro w
  simp only [Polynomial.eval_add, Polynomial.eval_one]
  obtain ⟨n, d, hn, hrun, hd⟩ := runs w
  obtain ⟨hr⟩ := denseOutputs hrun hd
  exact ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans (Nat.add_le_add_right hn 1)⟩⟩

private abbrev DenseStacks (m : Nat) := ∀ k : Register m, List (Alphabet k)

private theorem workStacks_complete (m : Nat) (k : Work m) : k ∈ workStacks m := by
  cases k with
  | inl r => cases r <;> simp [workStacks, scratchStacks]
  | inr r =>
    obtain ⟨p, r⟩ := r
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨p, List.mem_finRange _, ?_⟩
    apply List.mem_map_of_mem
    cases r <;> simp [fieldStacks]

private theorem bit_register_ne {m : Nat} {i j : Fin 3} (h : i ≠ j) :
    (Sum.inl i : Register m) ≠ Sum.inl j := fun he => h (Sum.inl.inj he)

private theorem outputStacks_same (m : Nat) (w : Word) :
    outputStacks m w output = w := rfl

private theorem outputStacks_other (m : Nat) (w : Word) (k : Register m) (h : k ≠ output) :
    outputStacks m w k = [] := by
  change (if hk : k = output then _ else []) = []
  rw [dite_eq_right h]

private theorem clearWorkSequence_runs {m : Nat} (ks : List (Work m)) (c : Control m)
    (s : DenseStacks m) (B : Nat) (hs : ∀ k : Work m, (s (.inr k)).length ≤ B) :
    ∃ c' s' n, Program.Executes (sequence (ks.map clearWork)) (c, s) (c', s') n ∧
      n ≤ ks.length * (3 * B + 2) + 1 ∧
      (∀ k : Fin 3, s' (.inl k) = s (.inl k)) ∧
      (∀ k : Work m, s' (.inr k) = if k ∈ ks then [] else s (.inr k)) := by
  induction ks generalizing c s with
  | nil =>
    exact ⟨c, s, 1, Program.Executes.atom (.load id) (c, s),
      by simp, fun _ => rfl, by simp⟩
  | cons k ks ih =>
    let mid := Function.update s (.inr k : Register m) []
    have hmid : ∀ j : Work m, (mid (.inr j)).length ≤ B := by
      intro j
      by_cases e : j = k
      · subst j
        simp [mid]
      · simpa [mid, Function.update_of_ne (Sum.inr_injective.ne e)] using hs j
    obtain ⟨c', s', n, he, hn, hbits, hwork⟩ := ih { c with top := none } mid hmid
    refine ⟨c', s', (3 * (s (.inr k)).length + 2) + n,
      .seq (clearWork_executes k (c, s)) he, ?_, ?_, ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hk := hs k
      omega
    · intro j
      simp [hbits j, mid]
    · intro j
      rw [hwork j]
      by_cases hj : j = k
      · subst j
        simp [mid]
      · by_cases hmem : j ∈ ks <;>
          simp [hmem, hj, mid]

private theorem cleanup_runs {m : Nat} (c : Control m) (s : DenseStacks m)
    (B : Nat) (hs : ∀ k, k ≠ output → (s k).length ≤ B) :
    ∃ c' s' n, Program.Executes cleanup (c, s) (c', s') n ∧
      n ≤ (2 + (workStacks m).length) * (3 * B + 2) + 1 ∧
      s' = outputStacks m (s output) := by
  let sin := Function.update s (input : Register m) []
  let sr := Function.update sin (reverseOutput : Register m) []
  have hinr (j : Work m) : sr (.inr j) = s (.inr j) := by
    simp [sr, sin]
  obtain ⟨c', s', n, he, hn, hbits, hwork⟩ :=
    clearWorkSequence_runs (workStacks m) { c with bit := none } sr B
      (fun k => by rw [hinr]; exact hs (.inr k) Sum.inr_ne_inl)
  refine ⟨c', s', (3 * (s input).length + 2) + ((3 * (sin reverseOutput).length + 2) + n),
    .seq (clearBits_executes 0 (c, s)) (.seq (clearBits_executes 2 ({ c with bit := none }, sin)) he), ?_, ?_⟩
  · have hrev : sin reverseOutput = s reverseOutput :=
      Function.update_of_ne (bit_register_ne (by decide : (2 : Fin 3) ≠ 0)) _ _
    rw [hrev, Nat.add_mul]
    have h0 := hs input (bit_register_ne (by decide : (0 : Fin 3) ≠ 1))
    have h2 := hs reverseOutput (bit_register_ne (by decide : (2 : Fin 3) ≠ 1))
    omega
  · funext k
    cases k with
    | inl k =>
      rw [hbits k]
      fin_cases k
      · change sr input = outputStacks m (s output) input
        rw [outputStacks_other m _ _ (bit_register_ne (by decide : (0 : Fin 3) ≠ 1))]
        simp [sr, sin]
      · change sr output = outputStacks m (s output) output
        rw [outputStacks_same]
        unfold sr
        rw [Function.update_of_ne (bit_register_ne (by decide : (1 : Fin 3) ≠ 2))]
        exact Function.update_of_ne (bit_register_ne (by decide : (1 : Fin 3) ≠ 0)) _ _
      · change sr reverseOutput = outputStacks m (s output) reverseOutput
        rw [outputStacks_other m _ _ (bit_register_ne (by decide : (2 : Fin 3) ≠ 1))]
        simp [sr]
    | inr k => simp [hwork k, workStacks_complete, outputStacks_other, output]

private theorem flushOutput_runs {m : Nat} (c : Control m) (s : DenseStacks m) :
    Program.Executes flushOutput (c, s)
      ({ c with bit := none }, Function.update (Function.update s reverseOutput []) output
        (true :: ((s reverseOutput).reverse ++ s output)))
      (5 * (s reverseOutput).length + 3) := by
  have transfer := Program.executes_transferStack (Γ := Alphabet) (σ := Control m)
    reverseOutput output (fun s b => { s with bit := b }) (·.bit.isSome)
    (fun s => s.bit.getD false) id (bit_register_ne (by decide : (2 : Fin 3) ≠ 1))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) c s
  simp only [List.map_id_fun, id_eq] at transfer
  let mid := Function.update (Function.update s output ((s reverseOutput).reverse ++ s output))
    reverseOutput []
  have hmid : mid output = (s reverseOutput).reverse ++ s output := by
    unfold mid
    rw [Function.update_of_ne (bit_register_ne (by decide : (1 : Fin 3) ≠ 2))]
    exact Function.update_self _ _ _
  have emit := Program.Executes.atom (.push output (fun _ => true)) ({ c with bit := none }, mid)
  have run := Program.Executes.seq transfer emit
  have hstacks :
      Function.update mid output (true :: mid output) =
        Function.update (Function.update s reverseOutput []) output
          (true :: ((s reverseOutput).reverse ++ s output)) := by
    rw [hmid]
    unfold mid
    rw [Function.update_comm (bit_register_ne (by decide : (1 : Fin 3) ≠ 2))]
    rw [Function.update_idem]
  simpa only [flushOutput, Instruction.step, hstacks, Nat.add_assoc] using run

private theorem require_runs {m : Nat} (b : Control m → Bool) (c : Control m)
    (s : DenseStacks m) :
    Program.Executes (require b) (c, s) ({ c with ok := c.ok && b c }, s) 2 := by
  cases he : b c
  · exact Program.Executes.no he (by
      simpa [reject, set, Instruction.step, he] using
        (Program.Executes.atom (.load (fun c : Control m => { c with ok := false })) (c, s)))
  · apply Program.Executes.yes he
    rw [Bool.and_true]
    change Program.Executes pass (c, s) (c, s) 1
    exact Program.Executes.atom (.load id) (c, s)

private def commitWord {m : Nat} (c : Control m) (s : DenseStacks m) : Word :=
  if c.ok && (s input).isEmpty then true :: ((s reverseOutput).reverse ++ s output)
  else s output

private theorem commitPrefix_runs {m : Nat} (c : Control m) (s : DenseStacks m)
    (B : Nat) (hs : ∀ k, k ≠ output → (s k).length ≤ B) :
    ∃ c' s' n, Program.Executes commitPrefix (c, s) (c', s') n ∧ n ≤ 5 * B + 8 ∧
      s' output = commitWord c s ∧ ∀ k, k ≠ output → (s' k).length ≤ B := by
  let c0 := { c with bit := (s input).head? }
  let c1 := { c0 with ok := c0.ok && c0.bit.isNone }
  have r0 : Program.Executes (peekBit 0) (c, s) (c0, s) 1 := by
    simpa only [peekBit, Instruction.step, c0] using
      (Program.Executes.atom (.peek input (fun (c : Control m) b => { c with bit := b })) (c, s))
  have r1 := require_runs (fun (q : Control m) => q.bit.isNone) c0 s
  have hc1 : c1.ok = (c.ok && (s input).isEmpty) := by
    have he : (s input).head?.isNone = (s input).isEmpty := by cases s input <;> rfl
    exact congrArg (c.ok && ·) he
  cases hg : c1.ok with
  | false =>
    have r2 : Program.Executes (test (·.ok) flushOutput) (c1, s) (c1, s) 2 :=
      Program.Executes.no hg (Program.Executes.atom (.load id) (c1, s))
    have run : Program.Executes commitPrefix (c, s) (c1, s) 6 :=
      .seq r0 (.seq r1 (.seq r2 (.atom (.load id) (c1, s))))
    exact ⟨c1, s, 6, run, by omega, by simp [commitWord, ← hc1, hg], hs⟩
  | true =>
    let c2 := { c1 with bit := none }
    let s2 := Function.update (Function.update s reverseOutput []) output
      (true :: ((s reverseOutput).reverse ++ s output))
    have r2 : Program.Executes (test (·.ok) flushOutput) (c1, s) (c2, s2)
        ((5 * (s reverseOutput).length + 3) + 1) :=
      .yes hg (flushOutput_runs c1 s)
    have run : Program.Executes commitPrefix (c, s) (c2, s2)
        (1 + (2 + (((5 * (s reverseOutput).length + 3) + 1) + 1))) :=
      .seq r0 (.seq r1 (.seq r2 (.atom (.load id) (c2, s2))))
    refine ⟨c2, s2, _, run, ?_, ?_, ?_⟩
    · have h := hs reverseOutput (bit_register_ne (by decide : (2 : Fin 3) ≠ 1))
      omega
    · simp [s2, commitWord, ← hc1, hg]
    · intro k hk
      change (Function.update (Function.update s reverseOutput []) output _ k).length ≤ B
      rw [Function.update_of_ne hk]
      by_cases hrev : k = reverseOutput
      · subst k
        simp
      · rw [Function.update_of_ne hrev]
        exact hs k hk

/-- Running the final commit clears all work and input stacks. It reverses the
accumulated payload and emits the success bit exactly if the computation
accepted and the input was completely consumed. -/
private theorem commit_runs {m : Nat} (c : Control m) (s : DenseStacks m)
    (B : Nat) (hs : ∀ k, k ≠ output → (s k).length ≤ B) :
    ∃ d n, Program.Executes commit (c, s) d n ∧
      n ≤ 5 * B + 8 + ((2 + (workStacks m).length) * (3 * B + 2) + 1) ∧
      d.2 = outputStacks m (commitWord c s) := by
  obtain ⟨c', s', n, hp, hn, hout, hsize⟩ := commitPrefix_runs c s B hs
  obtain ⟨c'', s'', k, hq, hk, hfinal⟩ := cleanup_runs c' s' B hsize
  exact ⟨(c'', s''), n + k, .seq hp hq, Nat.add_le_add hn hk, by rwa [hout] at hfinal⟩

/-- It remains to show the body produces the reference payload and a polynomial
bound on its running time and stack sizes. The final reversal and cleanup are
already included in the resulting actual TM2 bound. -/
private theorem densePolyTime_of_preCommit (m : Nat) (bound : Polynomial Nat)
    (runs : ∀ w : Word, ∃ d n, (preCommit m).Executes (initialData m w) d n ∧
      n ≤ bound.eval w.length ∧
      (∀ k, k ≠ output → (d.2 k).length ≤ bound.eval w.length) ∧
      commitWord d.1 d.2 = runWord m w) :
    HasPortMachine (runWord m) := by
  let finalBound : Polynomial Nat :=
    5 * bound + 8 + (Polynomial.C (2 + (workStacks m).length) * (3 * bound + 2) + 1)
  apply densePolyTime m (bound + finalBound)
  intro w
  obtain ⟨⟨c, s⟩, n, hn, hcost, hsize, hword⟩ := runs w
  obtain ⟨d, k, hk, hkcost, hclean⟩ := commit_runs c s (bound.eval w.length) hsize
  rw [hword] at hclean
  refine ⟨n + k, d, ?_, .seq hn hk, hclean⟩
  simpa only [finalBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_one] using Nat.add_le_add hcost hkcost

private theorem initialData_control (m : Nat) (w : Word) :
    (initialData m w).1 = ({} : Control m) := rfl

private theorem initialData_input (m : Nat) (w : Word) :
    (initialData m w).2 input = w := rfl

private theorem initialData_noninput (m : Nat) (w : Word) (k : Register m) (hk : k ≠ input) :
    (initialData m w).2 k = [] := by
  change (if h : k = input then _ else []) = []
  rw [dite_eq_right hk]

/-- The stack bound needed by the wrapper follows from the input size and
the time spent inside the body. -/
private theorem densePolyTime_of_body (m : Nat) (bound : Polynomial Nat)
    (runs : ∀ w : Word, ∃ d n, (preCommit m).Executes (initialData m w) d n ∧
      n ≤ bound.eval w.length ∧ commitWord d.1 d.2 = runWord m w) :
    HasPortMachine (runWord m) := by
  apply densePolyTime_of_preCommit m (Polynomial.X + bound)
  intro w
  obtain ⟨d, n, hr, hcost, hw⟩ := runs w
  simp only [Polynomial.eval_add, Polynomial.eval_X]
  refine ⟨d, n, hr, hcost.trans (Nat.le_add_left _ _), ?_, hw⟩
  intro k _
  have hin : ((initialData m w).2 k).length ≤ w.length := by
    by_cases he : k = input
    · subst k
      rw [initialData_input]
    · rw [initialData_noninput m w k he]
      exact Nat.zero_le _
  exact (hr.stack_length_le k).trans (Nat.add_le_add hin hcost)

/-- Unsupported or truncated tags leave the output empty, and still take a
bounded run through the same dispatcher and cleanup code. -/
theorem denseMachine_invalidTag (m : Nat) (w : Word)
    (invalid : ¬ ∃ tag tail, TimeModelSpec.readUnary w = some (tag, tail) ∧
      tag ∈ ([1, 5] : List Nat)) :
    Nonempty (Turing.TM2OutputsInTime (denseMachine m) w (some [])
      (9 * w.length + 24 + (2 + (workStacks m).length) * (3 * w.length + 2))) := by
  let start := initialData m w
  have hinput : start.2 input = w := initialData_input m w
  have hok : start.1.ok = true := rfl
  obtain ⟨t, k, hr, hcost, hsize, ha, hgood, hframe⟩ :=
    readSmall_onWord 6 (by omega : 6 ≤ m + 7) start
  rw [hinput] at hcost hsize ha hgood
  let c := { t.1 with tag := t.1.scalar }
  let supported : Control m → Bool := fun s => [1, 5].contains s.tag.val
  have hno : (c.ok && supported c) = false := by
    cases h : TimeModelSpec.readUnary w with
    | none =>
      rw [h] at ha
      simp [c, ha]
    | some v =>
      obtain ⟨tag, tail⟩ := v
      by_cases hlim : tag < 6
      · have htag : tag ∉ ([1, 5] : List Nat) := fun hmem =>
          invalid ⟨tag, tail, h, hmem⟩
        have hval : c.tag.val = tag := by
          change t.1.scalar.val = tag
          rw [hgood tag tail h hok hlim]
          exact Nat.mod_eq_of_lt (by omega)
        have hsup : supported c = false := by simpa [supported, hval] using htag
        simp [hsup]
      · rw [h] at ha
        simp [c, ha, hlim]
  let r : State m := ({ c with ok := c.ok && supported c }, t.2)
  have hset : Program.Executes (set (fun s => { s with tag := s.scalar })) t (c, t.2) 1 :=
    Program.Executes.atom _ _
  have hreq := require_runs supported c t.2
  have rfalse : r.1.ok = false := hno
  have htest (p : Code m) : Program.Executes (test (·.ok) p) r r 2 :=
    Program.Executes.no rfalse (Program.Executes.atom (.load id) r)
  have hpre : Program.Executes (preCommit m) start r (k + 8) :=
    .seq hr (.seq hset (.seq hreq (.seq (htest _) (.seq (htest _) (.atom (.load id) r)))))
  have hbound : ∀ j, j ≠ output → (r.2 j).length ≤ w.length := by
    intro j _
    by_cases hj : j = input
    · subst j
      exact hsize
    · change (t.2 j).length ≤ w.length
      rw [hframe j hj, initialData_noninput _ _ _ hj]
      exact Nat.zero_le _
  obtain ⟨u, n, hfinish, hn, hclean⟩ := commit_runs r.1 r.2 w.length hbound
  have hout : r.2 output = [] := by
    have hne : (output : Register m) ≠ input := bit_register_ne (by decide)
    exact (hframe _ hne).trans (initialData_noninput _ _ _ hne)
  have hword : commitWord r.1 r.2 = [] := by simp [commitWord, rfalse, hout]
  rw [hword] at hclean
  obtain ⟨run⟩ := denseOutputs (.seq hpre hfinish) hclean
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans (by omega)⟩⟩

private theorem casesSmall_runs {m : Nat} (key : Control m → Cell m)
    (bs : List (Nat × Code m)) (other : Code m) {s t : State m} {n : Nat}
    (h : Program.Executes ((bs.find? (fun p => (key s.1).val == p.1)).map Prod.snd |>.getD other)
      s t n) :
    ∃ k, k ≤ bs.length ∧ Program.Executes (casesSmall key bs other) s t (n + k) := by
  induction bs with
  | nil => exact ⟨0, Nat.le_refl _, h⟩
  | cons pair rest ih =>
    obtain ⟨i, p⟩ := pair
    cases he : (key s.1).val == i
    · have hr : Program.Executes
          ((rest.find? (fun p => (key s.1).val == p.1)).map Prod.snd |>.getD other) s t n := by
        simpa only [List.find?_cons, he] using h
      obtain ⟨k, hk, hrun⟩ := ih hr
      exact ⟨k + 1, Nat.succ_le_succ hk, by
        simpa only [casesSmall, List.foldr_cons, Nat.add_assoc] using (Program.Executes.no he hrun)⟩
    · have hp : Program.Executes p s t n := by
        simpa only [List.find?_cons, he, Option.map_some, Option.getD_some] using h
      exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), Program.Executes.yes he hp⟩

private theorem putBits_runs {m : Nat} (b : Bool) (n : Nat) (c : Control m) (s : DenseStacks m) :
    Program.Executes (sequence (List.replicate n (putBit b))) (c, s)
      (c, Function.update s reverseOutput (List.replicate n b ++ s reverseOutput)) (n + 1) := by
  induction n generalizing s with
  | zero => simpa [Function.update_eq_self, sequence, pass, set, Instruction.step] using
      (Program.Executes.atom (.load id) (c, s))
  | succ n ih =>
    let s1 := Function.update s reverseOutput (b :: s reverseOutput)
    have hp : Program.Executes (putBit b) (c, s) (c, s1) 1 :=
      Program.Executes.atom (.push reverseOutput (fun _ => b) : Instruction (@Alphabet m) (Control m)) (c, s)
    have he := Program.Executes.seq hp (ih s1)
    have hstacks :
        Function.update s1 reverseOutput (List.replicate n b ++ s1 reverseOutput) =
        Function.update s reverseOutput (List.replicate (n + 1) b ++ s reverseOutput) := by
      simp only [s1, Function.update_self, Function.update_idem]
      rw [List.replicate_succ', List.append_assoc]
      rfl
    simpa only [hstacks, Nat.add_left_comm, List.replicate_succ, sequence, List.foldr_cons] using he

/-- Emitting the bounded residue writes its entire unary code, in reverse, on
the pending output stack. All other stacks and the control state are preserved. -/
private theorem emitSmall_runs {m : Nat} (key : Control m → Cell m)
    (c : Control m) (s : DenseStacks m) :
    ∃ n, Program.Executes (emitSmall key) (c, s)
      (c, Function.update s reverseOutput ((TimeModelSpec.unary (key c).val).reverse ++
        s reverseOutput)) n ∧ n ≤ 2 * (m + 7) + 1 := by
  let bank : List (Nat × Code m) := (List.range (m + 7)).map fun n =>
    (n, sequence (List.replicate n (putBit true)))
  let a := (key c).val
  have hbank : bank.find? (fun p => a == p.1) =
      some (a, sequence (List.replicate a (putBit true))) := by
    have ha : a ∈ List.range (m + 7) := List.mem_range.mpr (key c).isLt
    have hm : ((List.range (m + 7)).find? (fun n => a == n)).isSome := by
      exact List.find?_isSome.mpr ⟨a, ha, beq_self_eq_true _⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hm
    have hja : a = j := beq_iff_eq.mp (List.find?_some hj)
    subst j
    simp [bank, hj]
  let s1 := Function.update s reverseOutput (List.replicate a true ++ s reverseOutput)
  have hr := putBits_runs true a c s
  have hsel : Program.Executes
      ((bank.find? (fun p => (key (c, s).1).val == p.1)).map Prod.snd |>.getD pass)
      (c, s) (c, s1) (a + 1) := by
    simpa only [show (key (c, s).1).val = a from rfl, hbank, Option.map_some, Option.getD_some] using hr
  obtain ⟨k, hk, hcases⟩ := casesSmall_runs key bank pass hsel
  have hpush : Program.Executes (putBit false) (c, s1)
      (c, Function.update s1 reverseOutput (false :: s1 reverseOutput)) 1 :=
    Program.Executes.atom (.push reverseOutput (fun _ => false) :
      Instruction (@Alphabet m) (Control m)) (c, s1)
  refine ⟨a + 1 + k + 1, ?_, ?_⟩
  · have hstacks :
        Function.update s1 reverseOutput (false :: s1 reverseOutput) =
        Function.update s reverseOutput ((TimeModelSpec.unary a).reverse ++ s reverseOutput) := by
      simp [s1, TimeModelSpec.unary, List.reverse_replicate]
    simpa only [emitSmall, bank, hstacks] using Program.Executes.seq hcases hpush
  · have ha := (key c).isLt
    have hk' : k ≤ m + 7 := by simpa [bank] using hk
    change a < m + 7 at ha
    omega

private theorem emitCoefficientsLoop_runs {m : Nat} (k : Work m)
    (xs : List (Cell m)) (c : Control m) (s : DenseStacks m) (hs : s (.inr k) = xs) :
    ∃ c' n, Program.Executes
      (.while (·.top.isSome) (sequence [set (fun s => { s with accum := s.top.getD 0 }),
        emitSmall (·.accum), drop k, peekWork k]))
      ({ c with top := xs.head? }, s)
      (c', Function.update (Function.update s reverseOutput
        ((xs.flatMap (fun a => TimeModelSpec.unary a.val)).reverse ++ s reverseOutput))
        (.inr k) []) n ∧ c'.ok = c.ok ∧ n ≤ (2 * (m + 7) + 6) * xs.length + 1 := by
  induction xs generalizing c s with
  | nil =>
    refine ⟨{ c with top := none }, 1, ?_, rfl, by simp⟩
    simp only [List.head?_nil, List.flatMap_nil, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    rw [show Function.update s (.inr k) [] = s from
      (Function.update_eq_self_iff (f := s)).2 hs.symm]
    exact .stop rfl
  | cons a xs ih =>
    let c0 := { c with top := some a }
    let c1 := { c0 with accum := a }
    let s1 := Function.update s reverseOutput ((TimeModelSpec.unary a.val).reverse ++ s reverseOutput)
    let s2 := Function.update s1 (.inr k) xs
    let step : Code m := sequence [set (fun s => { s with accum := s.top.getD 0 }),
      emitSmall (·.accum), drop k, peekWork k]
    have r0 : Program.Executes (set (fun s => { s with accum := s.top.getD 0 }))
        (c0, s) (c1, s) 1 := .atom _ _
    obtain ⟨i, ri, hi⟩ := emitSmall_runs (·.accum) c1 s
    have r2 : Program.Executes (drop k) (c1, s1) (c1, s2) 1 := by
      have he : s1 (.inr k) = a :: xs := by simp [s1, hs]
      simpa only [drop, popWork, Instruction.step, s2, he, List.tail_cons] using
        (Program.Executes.atom (.pop (.inr k) (fun (c : Control m) _ => c)) (c1, s1))
    have r3 : Program.Executes (peekWork k) (c1, s2) ({ c1 with top := xs.head? }, s2) 1 := by
      simpa only [peekWork, Instruction.step, s2, Function.update_self] using
        (Program.Executes.atom (.peek (.inr k) (fun (c : Control m) t => { c with top := t }))
          (c1, s2))
    have body : Program.Executes step (c0, s) ({ c1 with top := xs.head? }, s2)
        (1 + (i + (1 + (1 + 1)))) := .seq r0 (.seq ri (.seq r2 (.seq r3 (.atom _ _))))
    obtain ⟨c', j, rj, hok, hj⟩ := ih c1 s2 (Function.update_self _ _ _)
    have hstacks :
        Function.update (Function.update s2 reverseOutput
          ((xs.flatMap (fun a => TimeModelSpec.unary a.val)).reverse ++ s2 reverseOutput))
          (.inr k) [] =
        Function.update (Function.update s reverseOutput
          (((a :: xs).flatMap (fun a => TimeModelSpec.unary a.val)).reverse ++ s reverseOutput))
          (.inr k) [] := by
      have he : s2 reverseOutput = (TimeModelSpec.unary a.val).reverse ++ s reverseOutput := by
        simp [s2, s1]
      rw [he]
      simp only [s2, s1, List.flatMap_cons, List.reverse_append, List.append_assoc]
      funext l
      by_cases hl : l = Sum.inr k
      · subst l
        simp
      · by_cases hv : l = reverseOutput
        · subst l
          simp
        · simp only [Function.update_of_ne hl, Function.update_of_ne hv]
    rw [hstacks] at rj
    refine ⟨c', j + (1 + (i + (1 + (1 + 1))) + 1), .more rfl body rj, hok, ?_⟩
    have hstep : 1 + (i + (1 + (1 + 1))) + 1 ≤ 2 * (m + 7) + 6 := by omega
    calc
      _ ≤ ((2 * (m + 7) + 6) * xs.length + 1) + (2 * (m + 7) + 6) :=
        Nat.add_le_add hj hstep
      _ = _ := by rw [List.length_cons, Nat.mul_succ _ xs.length]; ac_rfl

/-- Emit stored coefficients in order, retaining the exact reverse output
invariant and emptying their materialized stack. -/
private theorem emitCoefficients_runs {m : Nat} (k : Work m) (c : Control m) (s : DenseStacks m) :
    ∃ c' n, Program.Executes (emitCoefficients k) (c, s)
      (c', Function.update (Function.update s reverseOutput
        (((s (.inr k)).flatMap (fun a => TimeModelSpec.unary a.val)).reverse ++ s reverseOutput))
        (.inr k) []) n ∧ c'.ok = c.ok ∧
      n ≤ (2 * (m + 7) + 6) * (s (.inr k)).length + 2 := by
  obtain ⟨c', j, h, hok, hj⟩ := emitCoefficientsLoop_runs k (s (.inr k)) c s rfl
  exact ⟨c', 1 + j, .seq (.atom _ _) h, hok, by omega⟩

private def peekPresence {m : Nat} (p : Nat) (s : State m) : State m :=
  ({ s.1 with top := (workContents s (field p .present)).head? }, s.2)

private theorem ifPresent_active_runs {m : Nat} (p : Nat) (body : Code m)
    {s t : State m} {n : Nat} (hok : s.1.ok = true)
    (hmark : workContents s (field p .present) ≠ [])
    (hbody : Program.Executes body (peekPresence p s) t n) :
    Program.Executes (ifPresent p body) s t (1 + (n + 1)) := by
  have hguard : ((peekPresence p s).1.ok && (peekPresence p s).1.top.isSome) = true := by
    change (s.1.ok && (workContents s (field p .present)).head?.isSome) = true
    cases he : workContents s (field p .present) with
    | nil => exact (hmark he).elim
    | cons x xs => simp [hok]
  exact .seq (.atom _ _) (.yes hguard hbody)

private theorem ifPresent_skip_runs {m : Nat} (p : Nat) (body : Code m) (s : State m)
    (hskip : s.1.ok = false ∨ workContents s (field p .present) = []) :
    Program.Executes (ifPresent p body) s (peekPresence p s) 3 := by
  have hguard : ((peekPresence p s).1.ok && (peekPresence p s).1.top.isSome) = false := by
    change (s.1.ok && (workContents s (field p .present)).head?.isSome) = false
    rcases hskip with hskip | hskip <;> simp [hskip]
  exact .seq (.atom _ _) (.no hguard (.atom _ _))

/-- A finite sequence accumulates its indexed invariant in traversal order.
The cost includes the terminal pass of the sequence representation. -/
private theorem sequence_indexed_runs {α : Type} {m : Nat} (keys : List α) (body : α → Code m)
    (inv : List α → State m → Prop) (cost : Nat)
    (step : ∀ done x, x ∈ keys → ∀ s, inv done s →
      ∃ t n, Program.Executes (body x) s t n ∧ inv (done ++ [x]) t ∧ n ≤ cost)
    (done : List α) (s : State m) (hs : inv done s) :
    ∃ t n, Program.Executes (sequence (keys.map body)) s t n ∧
      inv (done ++ keys) t ∧ n ≤ cost * keys.length + 1 := by
  induction keys generalizing done s with
  | nil =>
    exact ⟨s, 1, .atom _ _, by simpa using hs, by simp⟩
  | cons x xs ih =>
    obtain ⟨mid, i, hstep, hmid, hi⟩ := step done x (List.mem_cons_self) s hs
    obtain ⟨t, n, hrun, ht, hn⟩ :=
      ih (fun done y h => step done y (List.mem_cons_of_mem _ h)) (done ++ [x]) mid hmid
    refine ⟨t, i + n, .seq hstep hrun, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using ht
    · rw [List.length_cons, Nat.mul_succ cost]
      omega

/-- Prime banks are visited in the fixed dictionary order, with a separately
charged test for each presence marker in the header. -/
private theorem banks_runs {m : Nat} (body : Nat → Code m)
    (inv : List Nat → State m → Prop) (cost : Nat)
    (step : ∀ done p, p ∈ allowedPrimes m → ∀ s, inv done s →
      ∃ t n, Program.Executes (ifPresent p (body p)) s t n ∧
        inv (done ++ [p]) t ∧ n ≤ cost)
    (s : State m) (hs : inv [] s) :
    ∃ t n, Program.Executes (banks m body) s t n ∧
      inv (allowedPrimes m) t ∧ n ≤ cost * (allowedPrimes m).length + 1 :=
  sequence_indexed_runs (allowedPrimes m) (fun p => ifPresent p (body p)) inv cost step [] s hs

private def copiedCounter {m : Nat} (num snapshot : Work m) (s : State m) : State m :=
  ({s.1 with top := none}, Function.update
    (Function.update s.2 (.inr snapshot) (workContents s num)) (.inr (scratch .twins)) [])

private def loopSeed {m : Nat} (num snapshot : Work m) (s : State m) : State m :=
  peekSnapshot snapshot (copiedCounter num snapshot s)

private def copyCost {m : Nat} (src dst : Work m) (s : State m) : Nat :=
  11 * (workContents s src).length + 3 * (workContents s dst).length +
    3 * (workContents s (scratch .twins)).length + 9

/-- Enter an indexed loop by materializing the counter snapshot and finish
by clearing it. On a successful run the empty snapshot has constant cleanup cost. -/
private theorem repeatCount_indexed_exec {m : Nat} (num snapshot : Work m) (body : Code m)
    (inv : Nat → State m → Prop) (bodyCost : Nat)
    (hne : num ≠ snapshot) (hnum : num ≠ scratch .twins) (hsnap : snapshot ≠ scratch .twins)
    (hbody : ∀ j d, inv j d → d.1.ok = true → (workContents d snapshot).length > 0 →
      ∃ e c, Program.Executes body (dropSnapshot snapshot d) e c ∧
        inv (j + 1) (peekSnapshot snapshot e) ∧ e.1.ok = true ∧
        workContents e snapshot = (workContents d snapshot).tail ∧ c ≤ bodyCost)
    (j : Nat) (s : State m) (hs : inv j (loopSeed num snapshot s)) (hok : s.1.ok = true) :
    ∃ t n, Program.Executes (repeatCount num snapshot body) s t n ∧
      inv (j + (workContents s num).length) t ∧ t.1.ok = true ∧
      workContents t snapshot = [] ∧
      n ≤ copyCost num snapshot s + (bodyCost + 4) * (workContents s num).length + 5 := by
  let start := loopSeed num snapshot s
  let inv' := fun j d => inv j d ∧ d.1.top = (workContents d snapshot).head?
  have hstartSnap : workContents start snapshot = workContents s num := by
    change (Function.update (Function.update s.2 (.inr snapshot) (workContents s num))
      (.inr (scratch .twins)) []) (.inr snapshot) = _
    rw [Function.update_of_ne (Sum.inr_injective.ne hsnap), Function.update_self]
  have hstep (i : Nat) (d : State m) (hd : inv' i d) (hdok : d.1.ok = true)
      (hlen : 0 < (workContents d snapshot).length) :
      ∃ e c, Program.Executes body (dropSnapshot snapshot d) e c ∧
        inv' (i + 1) (peekSnapshot snapshot e) ∧ e.1.ok = true ∧
        workContents e snapshot = (workContents d snapshot).tail ∧ c ≤ bodyCost := by
    obtain ⟨e, c, hr, hi, ho, hlen, hc⟩ := hbody i d hd.1 hdok hlen
    exact ⟨e, c, hr, ⟨hi, rfl⟩, ho, hlen, hc⟩
  obtain ⟨t, n, hr, ht, htok, htnil, hn⟩ :=
    repeatLoop_indexed_exec snapshot body inv' bodyCost hstep j start ⟨hs, rfl⟩ hok rfl
  rw [hstartSnap] at ht hn
  have hclear := clearWork_executes snapshot t
  have hstate : ({t.1 with top := none}, Function.update t.2 (.inr snapshot) []) = t := by
    rw [(Function.update_eq_self_iff (f := t.2)).2 htnil.symm]
    have htop : t.1.top = none := ht.2.trans (by rw [htnil]; rfl)
    rw [← htop]
  have hcost : 3 * (workContents t snapshot).length + 2 = 2 := by simp [htnil]
  rw [hstate, hcost] at hclear
  refine ⟨t, copyCost num snapshot s + (1 + (n + (2 + 1))), ?_, ht.1, htok, htnil, ?_⟩
  · exact .seq (copyWork_executes num snapshot hne hnum hsnap s)
      (.seq (.atom _ _) (.seq hr (.seq hclear (.atom _ _))))
  · omega

private abbrev seekCursor {m : Nat} : Work m := scratch .cursor
private abbrev seekColumn {m : Nat} : Work m := scratch .seekCol
private abbrev seekRow {m : Nat} : Work m := scratch .seekRow
private abbrev seekTwins {m : Nat} : Work m := scratch .twins

private abbrev AccessStacks (m : Nat) := ∀ k : Register m, List (Alphabet k)

private def workPut {m : Nat} (a : AccessStacks m) (k : Work m) (xs : List (Cell m)) :
    AccessStacks m := Function.update a (.inr k) xs

@[simp] private theorem workPut_same {m : Nat} (a : AccessStacks m) (k : Work m)
    (xs : List (Cell m)) : workPut a k xs (.inr k) = xs :=
  Function.update_self ..

@[simp] private theorem workPut_other {m : Nat} (a : AccessStacks m) (k : Work m)
    (xs : List (Cell m)) (j : Register m) (h : j ≠ .inr k) : workPut a k xs j = a j :=
  Function.update_of_ne h ..

private def accessBuffers {m : Nat} (a : AccessStacks m) (xs : List (Cell m)) :
    AccessStacks m :=
  workPut (workPut (workPut a seekTwins []) seekColumn []) seekCursor xs

private theorem accessBuffers_cell {m : Nat} (a : AccessStacks m) (xs : List (Cell m)) :
    accessBuffers a xs (.inr seekCursor) = xs := by simp [accessBuffers]

private theorem accessBuffers_unchanged {m : Nat} (a : AccessStacks m) (xs : List (Cell m))
    (k : Register m) (hc : k ≠ .inr seekCursor) (hs : k ≠ .inr seekColumn)
    (ht : k ≠ .inr seekTwins) : accessBuffers a xs k = a k := by
  simp [accessBuffers, hc, hs, ht]

private theorem accessBuffers_bound {m : Nat} (a : AccessStacks m) (xs : List (Cell m))
    (B : Nat) (ha : ∀ k, (a k).length ≤ B) (hx : xs.length ≤ B) :
    ∀ k, (accessBuffers a xs k).length ≤ B := by
  intro k
  by_cases hc : k = .inr seekCursor
  · subst k
    simpa [accessBuffers] using hx
  by_cases hs : k = .inr seekColumn
  · subst k
    have hn : (Sum.inr seekColumn : Register m) ≠ .inr seekCursor := by simp [scratch]
    simp [accessBuffers, hn]
  by_cases ht : k = .inr seekTwins
  · subst k
    have hn : (Sum.inr seekTwins : Register m) ≠ .inr seekCursor := by simp [scratch]
    have hm : (Sum.inr seekTwins : Register m) ≠ .inr seekColumn := by simp [scratch]
    simp [accessBuffers, hn, hm]
  simpa [accessBuffers, hc, hs, ht] using ha k

private theorem seekSuffix_executes {m : Nat} (src idx : Work m)
    (hc : src ≠ seekCursor) (ht : src ≠ seekTwins)
    (hic : idx ≠ seekCursor) (his : idx ≠ seekColumn) (hit : idx ≠ seekTwins)
    (s : State m) (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) :
    let xs := s.2 (.inr src)
    let amount := if s.1.ok then (s.2 (.inr idx)).length else 0
    ∃ cost, Program.Executes
      (.seq (copyWork src seekCursor) (repeatCount idx seekColumn (drop seekCursor))) s
      ({s.1 with top := none}, accessBuffers s.2 (xs.drop amount)) cost ∧
      cost ≤ 39 * B + 23 := by
  let xs := s.2 (.inr src)
  let a := workPut (workPut s.2 seekCursor xs) seekTwins []
  let hcursor : (Sum.inr idx : Register m) ≠ .inr seekCursor := Sum.inr_injective.ne hic
  let htwins : (Sum.inr idx : Register m) ≠ .inr seekTwins := Sum.inr_injective.ne hit
  have hct : (Sum.inr seekCursor : Register m) ≠ .inr seekTwins := by simp [scratch]
  have hst : (Sum.inr seekColumn : Register m) ≠ .inr seekTwins := by simp [scratch]
  have hsc : (Sum.inr seekColumn : Register m) ≠ .inr seekCursor := by simp [scratch]
  have hcopy := copyWork_executes src seekCursor hc ht (by simp [scratch]) s
  change Program.Executes (copyWork src seekCursor) s
    ({s.1 with top := none}, a)
    (11 * xs.length + 3 * (s.2 (.inr seekCursor)).length +
      3 * (s.2 (.inr seekTwins)).length + 9) at hcopy
  obtain ⟨nd, hd, hnd⟩ := repeatDrop_executes idx seekColumn seekCursor his hit
    (by simp [scratch]) (by simp [scratch]) (by simp [scratch]) ({s.1 with top := none}, a)
  have hcursorContents : a (.inr seekCursor) = xs := by simp [a, hct]
  have hindexContents : a (.inr idx) = s.2 (.inr idx) := by simp [a, hcursor, htwins]
  have hcolumnContents : a (.inr seekColumn) = s.2 (.inr seekColumn) := by simp [a, hsc, hst]
  have htwinsContents : a (.inr seekTwins) = [] := by simp [a]
  simp only [hcursorContents, hindexContents] at hd
  have he :
      workPut (workPut (workPut a seekTwins []) seekColumn []) seekCursor
        (xs.drop (if s.1.ok then (s.2 (.inr idx)).length else 0)) =
      accessBuffers s.2 (xs.drop (if s.1.ok then (s.2 (.inr idx)).length else 0)) := by
    funext k
    by_cases hc' : k = .inr seekCursor
    · subst k
      simp [accessBuffers]
    by_cases hs : k = .inr seekColumn
    · subst k
      simp [accessBuffers, hsc]
    by_cases ht' : k = .inr seekTwins
    · subst k
      simp [accessBuffers, hct.symm, hst.symm]
    simp [accessBuffers, a, hc', hs, ht']
  change Program.Executes _ _
    ({s.1 with top := none}, workPut (workPut (workPut a seekTwins []) seekColumn []) seekCursor
      (xs.drop (if s.1.ok then (s.2 (.inr idx)).length else 0))) nd at hd
  rw [he] at hd
  refine ⟨_, .seq hcopy hd, ?_⟩
  simp only [hindexContents, hcolumnContents, htwinsContents, List.length_nil,
    Nat.mul_zero, Nat.add_zero] at hnd
  have ha := hB (.inr src)
  have hb := hB (.inr seekCursor)
  have hh := hB (.inr seekTwins)
  have hi := hB (.inr idx)
  have hcol := hB (.inr seekColumn)
  change xs.length ≤ B at ha
  omega

private def fetchControl {m : Nat} (dst : Control m → Cell m → Control m)
    (c : Control m) (top : Option (Cell m)) : Control m :=
  match top with
  | some x => dst {c with top := some x} x
  | none => {c with top := none, ok := false}

private theorem fetch_executes {m : Nat} (dst : Control m → Cell m → Control m)
    (s : State m) :
    Program.Executes (fetch dst) s
      (fetchControl dst s.1 (s.2 (.inr seekCursor)).head?, s.2) 3 := by
  let c : Control m := {s.1 with top := (s.2 (.inr seekCursor)).head?}
  have hp : Program.Executes (peekWork seekCursor) s (c, s.2) 1 := .atom _ _
  cases hx : (s.2 (.inr seekCursor)).head? with
  | none =>
    have hfalse : c.top.isSome = false := by simp [c, hx]
    have hload : Program.Executes reject (c, s.2) ({c with ok := false}, s.2) 1 := .atom _ _
    simpa [fetchControl, fetch, c, hx] using Program.Executes.seq hp (.no hfalse hload)
  | some x =>
    have htrue : c.top.isSome = true := by simp [c, hx]
    have hval : c.top.getD 0 = x := by simp [c, hx]
    have hload : Program.Executes (set (fun s => dst s (s.top.getD 0))) (c, s.2)
        (dst c x, s.2) 1 := by
      rw [← hval]
      exact .atom _ _
    simpa [fetchControl, fetch, c, hx] using Program.Executes.seq hp (.yes htrue hload)

private theorem listAccess_executes {m : Nat} (src idx : Work m)
    (dst : Control m → Cell m → Control m)
    (hc : src ≠ seekCursor) (ht : src ≠ seekTwins)
    (hic : idx ≠ seekCursor) (his : idx ≠ seekColumn) (hit : idx ≠ seekTwins)
    (s : State m) (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) :
    let amount := if s.1.ok then (s.2 (.inr idx)).length else 0
    ∃ cost, Program.Executes (listAccess src idx dst) s
      ({fetchControl dst s.1 ((s.2 (.inr src)).drop amount).head? with top := none},
        accessBuffers s.2 []) cost ∧ cost ≤ 42 * B + 29 := by
  let amount := if s.1.ok then (s.2 (.inr idx)).length else 0
  let xs := (s.2 (.inr src)).drop amount
  let a := accessBuffers s.2 xs
  let sa : State m := ({s.1 with top := none}, a)
  let b := fetchControl dst s.1 xs.head?
  have ha : a (.inr seekCursor) = xs := accessBuffers_cell ..
  obtain ⟨ns, hs, hns⟩ := seekSuffix_executes src idx hc ht hic his hit s B hB
  have hf := fetch_executes dst sa
  have hp : fetchControl dst sa.1 (sa.2 (.inr seekCursor)).head? = b := by
    cases hx : xs.head? <;> simp [fetchControl, sa, ha, b, hx]
  rw [hp] at hf
  have hg := clearWork_executes seekCursor (b, a)
  have hg' : Program.Executes (clearWork seekCursor) (b, a)
      ({b with top := none}, accessBuffers s.2 []) (3 * xs.length + 2) := by
    change Program.Executes _ _ ({b with top := none}, workPut a seekCursor [])
      (3 * (a (.inr seekCursor)).length + 2) at hg
    have he : workPut a seekCursor [] = accessBuffers s.2 [] := by
      simp [a, accessBuffers, workPut, Function.update_idem]
    rwa [ha, he] at hg
  let t : State m := ({b with top := none}, accessBuffers s.2 [])
  have hpass : Program.Executes pass t t 1 := .atom _ _
  have hb : xs.length ≤ B := by
    simpa only [xs, List.length_drop] using (Nat.sub_le _ amount).trans (hB (.inr src))
  refine ⟨ns + (3 + ((3 * xs.length + 2) + 1)), ?_, by omega⟩
  cases hs with
  | seq hcopy hdrop =>
    have hr := Program.Executes.seq hcopy (.seq hdrop (.seq hf (.seq hg' hpass)))
    simpa only [listAccess, sequence, List.foldr_cons, List.foldr_nil, Nat.add_assoc] using hr

private theorem boundedIndex_executes {m : Nat} (src idx : Work m)
    (hc : src ≠ seekCursor) (ht : src ≠ seekTwins)
    (hic : idx ≠ seekCursor) (his : idx ≠ seekColumn) (hit : idx ≠ seekTwins)
    (s : State m) (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) :
    ∃ cost, Program.Executes (boundedIndex src idx) s
      ({s.1 with top := none, ok := (s.1.ok &&
        decide ((s.2 (.inr idx)).length < (s.2 (.inr src)).length))},
        accessBuffers s.2 []) cost ∧ cost ≤ 42 * B + 29 := by
  let amount := if s.1.ok then (s.2 (.inr idx)).length else 0
  let xs := (s.2 (.inr src)).drop amount
  let a := accessBuffers s.2 xs
  let sa : State m := ({s.1 with top := none}, a)
  let c : Control m := {s.1 with top := xs.head?}
  let b : Control m := {c with ok := (s.1.ok &&
    decide ((s.2 (.inr idx)).length < (s.2 (.inr src)).length))}
  have ha : a (.inr seekCursor) = xs := accessBuffers_cell ..
  obtain ⟨ns, hs, hns⟩ := seekSuffix_executes src idx hc ht hic his hit s B hB
  have hp : Program.Executes (peekWork seekCursor) sa (c, a) 1 := by
    have hr : Program.Executes (peekWork seekCursor) sa
        ({sa.1 with top := (a (.inr seekCursor)).head?}, a) 1 := .atom _ _
    rw [ha] at hr
    exact hr
  have hguard : (c.ok && c.top.isSome) = b.ok := by
    have hsome : xs.head?.isSome = decide (amount < (s.2 (.inr src)).length) := by
      apply Bool.eq_iff_iff.mpr
      simp [xs]
    change (s.1.ok && xs.head?.isSome) = _
    rw [hsome]
    cases hok : s.1.ok <;> simp [amount, b, hok]
  have hr : Program.Executes (require (·.top.isSome)) (c, a) (b, a) 2 := by
    cases h : c.top.isSome
    · have he : b = {c with ok := false} := by
        have hbad : b.ok = false := by simpa [h] using hguard
        change {c with ok := b.ok} = {c with ok := false}
        rw [hbad]
      rw [he]
      exact .no h (.atom _ _)
    · have he : b = c := by
        have hok : b.ok = c.ok := by simpa [h] using hguard.symm
        change {c with ok := b.ok} = c
        rw [hok]
      rw [he]
      exact .yes h (.atom _ _)
  have hg := clearWork_executes seekCursor (b, a)
  have hg' : Program.Executes (clearWork seekCursor) (b, a)
      ({b with top := none}, accessBuffers s.2 []) (3 * xs.length + 2) := by
    change Program.Executes _ _ ({b with top := none}, workPut a seekCursor [])
      (3 * (a (.inr seekCursor)).length + 2) at hg
    have he : workPut a seekCursor [] = accessBuffers s.2 [] := by
      simp [a, accessBuffers, workPut, Function.update_idem]
    rwa [ha, he] at hg
  let t : State m := ({b with top := none}, accessBuffers s.2 [])
  have hpass : Program.Executes pass t t 1 := .atom _ _
  have hb : xs.length ≤ B := by
    simpa only [xs, List.length_drop] using (Nat.sub_le _ amount).trans (hB (.inr src))
  refine ⟨ns + (1 + (2 + ((3 * xs.length + 2) + 1))), ?_, by omega⟩
  cases hs with
  | seq hcopy hdrop =>
    have hrun := Program.Executes.seq hcopy (.seq hdrop (.seq hp (.seq hr (.seq hg' hpass))))
    simpa only [boundedIndex, sequence, List.foldr_cons, List.foldr_nil, Nat.add_assoc] using hrun

private theorem workPut_bound {m : Nat} (a : AccessStacks m) (k : Work m)
    (xs : List (Cell m)) (B : Nat) (hB : ∀ j, (a j).length ≤ B) (hxs : xs.length ≤ B) :
    ∀ j, (workPut a k xs j).length ≤ B := by
  intro j
  by_cases hj : j = .inr k
  · subst j
    simpa only [workPut_same] using hxs
  · simpa only [workPut_other _ _ _ _ hj] using hB j

private theorem dropCursor_executes {m : Nat} (s : State m) :
    Program.Executes (drop seekCursor) s
      (s.1, workPut s.2 seekCursor (s.2 (.inr seekCursor)).tail) 1 := .atom _ _

private theorem seekColumns_executes {m : Nat} (idx : Work m)
    (hs : idx ≠ seekColumn) (ht : idx ≠ seekTwins) (s : State m)
    (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) (hok : s.1.ok = true) :
    ∃ cost, Program.Executes (repeatCount idx seekColumn (drop seekCursor)) s
      ({s.1 with top := none},
        accessBuffers s.2 ((s.2 (.inr seekCursor)).drop (s.2 (.inr idx)).length)) cost ∧
      cost ≤ 22 * B + 14 := by
  obtain ⟨n, hr, hn⟩ := repeatDrop_executes idx seekColumn seekCursor hs ht
    (by simp [scratch]) (by simp [scratch]) (by simp [scratch]) s
  simp only [ite_eq_left hok] at hr
  have ha := hB (.inr idx)
  have hb := hB (.inr seekColumn)
  have hc := hB (.inr (scratch .twins))
  exact ⟨n, hr, by omega⟩

private def skipRowBody {m : Nat} (width : Work m) : Code m :=
  .seq (drop seekCursor) (repeatCount width seekColumn (drop seekCursor))

private theorem skipRowBody_executes {m : Nat} (width : Work m)
    (hc : width ≠ seekCursor) (hs : width ≠ seekColumn) (ht : width ≠ seekTwins)
    (s : State m) (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) (hok : s.1.ok = true) :
    let stride := (s.2 (.inr width)).length + 1
    ∃ cost, Program.Executes (skipRowBody width) s
      ({s.1 with top := none}, accessBuffers s.2 ((s.2 (.inr seekCursor)).drop stride)) cost ∧
      cost ≤ 22 * B + 15 := by
  let a := workPut s.2 seekCursor (s.2 (.inr seekCursor)).tail
  have hsize : ∀ k, (a k).length ≤ B :=
    workPut_bound _ _ _ _ hB (by rw [List.length_tail]; exact (Nat.sub_le ..).trans (hB (.inr seekCursor)))
  obtain ⟨n, hrun, hn⟩ := seekColumns_executes width hs ht (s.1, a) B hsize hok
  have hwidth : a (.inr width) = s.2 (.inr width) := by simp [a, hc]
  have hcur : a (.inr seekCursor) = (s.2 (.inr seekCursor)).tail := by simp [a]
  have hadd : ((s.2 (.inr seekCursor)).tail.drop (s.2 (.inr width)).length) =
      ((s.2 (.inr seekCursor)).drop ((s.2 (.inr width)).length + 1)) := by
    rw [← List.drop_one, List.drop_drop, Nat.add_comm]
  simp only [hwidth, hcur, hadd] at hrun
  have ha (xs : List (Cell m)) : accessBuffers a xs = accessBuffers s.2 xs := by
    funext k
    by_cases hk : k = .inr seekCursor
    · subst k
      simp [accessBuffers]
    by_cases hs' : k = .inr seekColumn
    · subst k
      have hn : (Sum.inr seekColumn : Register m) ≠ .inr seekCursor := by simp [scratch]
      simp [accessBuffers, hn]
    by_cases ht' : k = .inr seekTwins
    · subst k
      have hn : (Sum.inr seekTwins : Register m) ≠ .inr seekCursor := by simp [scratch]
      have hm : (Sum.inr seekTwins : Register m) ≠ .inr seekColumn := by simp [scratch]
      simp [accessBuffers, hn, hm]
    simp [accessBuffers, a, hk, hs', ht']
  rw [ha] at hrun
  exact ⟨1 + n, .seq (dropCursor_executes s) hrun, by omega⟩

private theorem seekRows_executes {m : Nat} (width idx : Work m)
    (hc : width ≠ seekCursor) (hs : width ≠ seekColumn) (ht : width ≠ seekTwins)
    (hw : width ≠ seekRow) (hi : idx ≠ seekRow) (hit : idx ≠ seekTwins)
    (s : State m) (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) (hok : s.1.ok = true) :
    let stride := (s.2 (.inr width)).length + 1
    ∃ t cost, Program.Executes (repeatCount idx seekRow (skipRowBody width)) s t cost ∧
      t.1 = {s.1 with top := none} ∧
      t.2 (.inr seekRow) = [] ∧
      t.2 (.inr seekCursor) = (s.2 (.inr seekCursor)).drop ((s.2 (.inr idx)).length * stride) ∧
      (∀ k, k ≠ .inr seekCursor → k ≠ .inr seekColumn → k ≠ .inr seekTwins →
        k ≠ .inr seekRow → t.2 k = s.2 k) ∧
      (∀ k, (t.2 k).length ≤ B) ∧
      cost ≤ 17 * B + 14 + (22 * B + 19) * B := by
  let stride := (s.2 (.inr width)).length + 1
  let inv := fun (j : Nat) (d : State m) =>
    {d.1 with top := none} = {s.1 with top := none} ∧
    d.2 (.inr seekCursor) = (s.2 (.inr seekCursor)).drop (j * stride) ∧
    (∀ k, k ≠ .inr seekCursor → k ≠ .inr seekColumn → k ≠ .inr seekTwins →
      k ≠ .inr seekRow → d.2 k = s.2 k) ∧
    (∀ k, (d.2 k).length ≤ B) ∧ d.1.top = (workContents d seekRow).head?
  have hrc : (Sum.inr seekCursor : Register m) ≠ .inr seekRow := by simp [scratch]
  have hrt : (Sum.inr seekRow : Register m) ≠ .inr seekTwins := by simp [scratch]
  have hrs : (Sum.inr seekRow : Register m) ≠ .inr seekColumn := by simp [scratch]
  have hct : (Sum.inr seekCursor : Register m) ≠ .inr seekTwins := by simp [scratch]
  have hstart : inv 0 (loopSeed idx seekRow s) := by
    refine ⟨rfl, ?_, ?_, ?_, rfl⟩
    · simp [loopSeed, peekSnapshot, copiedCounter, Instruction.step, hrc, hct]
    · intro k _ _ htk hrk
      simp [loopSeed, peekSnapshot, copiedCounter, Instruction.step, hrk, htk]
    · change ∀ k, (workPut (workPut s.2 seekRow (s.2 (.inr idx))) seekTwins [] k).length ≤ B
      exact workPut_bound _ _ _ _ (workPut_bound _ _ _ _ hB (hB (.inr idx))) (Nat.zero_le _)
  have hstep (j : Nat) (d : State m) (hd : inv j d) (ho : d.1.ok = true)
      (_ : 0 < (workContents d seekRow).length) :
      ∃ e c, Program.Executes (skipRowBody width) (dropSnapshot seekRow d) e c ∧
        inv (j + 1) (peekSnapshot seekRow e) ∧ e.1.ok = true ∧
        workContents e seekRow = (workContents d seekRow).tail ∧ c ≤ 22 * B + 15 := by
    let a := workPut d.2 seekRow (d.2 (.inr seekRow)).tail
    have ha : ∀ k, (a k).length ≤ B :=
      workPut_bound _ _ _ _ hd.2.2.2.1
        (by rw [List.length_tail]; exact (Nat.sub_le ..).trans (hd.2.2.2.1 (.inr seekRow)))
    obtain ⟨c, hrun, hcost⟩ := skipRowBody_executes width hc hs ht (d.1, a) B ha ho
    let x := (s.2 (.inr seekCursor)).drop ((j + 1) * stride)
    have heq : (a (.inr seekCursor)).drop ((a (.inr width)).length + 1) = x := by
      dsimp only [a]
      rw [workPut_other _ _ _ _ hrc, workPut_other _ _ _ _ (Sum.inr_injective.ne hw)]
      rw [hd.2.1, hd.2.2.1 _ (Sum.inr_injective.ne hc) (Sum.inr_injective.ne hs)
        (Sum.inr_injective.ne ht) (Sum.inr_injective.ne hw), List.drop_drop]
      simp only [x, Nat.add_mul, Nat.one_mul]
      rfl
    change Program.Executes (skipRowBody width) (dropSnapshot seekRow d)
      ({d.1 with top := none}, accessBuffers a ((a (.inr seekCursor)).drop
        ((a (.inr width)).length + 1))) c at hrun
    rw [heq] at hrun
    refine ⟨_, c, hrun, ⟨hd.1, ?_, ?_, ?_, rfl⟩, ho, ?_, hcost⟩
    · change accessBuffers a x (.inr seekCursor) = x
      exact accessBuffers_cell ..
    · intro k hck hsk htk hrk
      change accessBuffers a x k = s.2 k
      rw [accessBuffers_unchanged _ _ _ hck hsk htk]
      simpa only [a, workPut_other _ _ _ _ hrk] using hd.2.2.1 k hck hsk htk hrk
    · have hx : x.length ≤ B := by
        simp only [x, List.length_drop]
        exact (Nat.sub_le ..).trans (hB (.inr seekCursor))
      exact accessBuffers_bound a x B ha hx
    · change accessBuffers a x (.inr seekRow) = _
      rw [accessBuffers_unchanged _ _ _ hrc.symm hrs hrt]
      simp [a, workContents]
  obtain ⟨t, cost, hrun, hfin, htko, htnil, hcost⟩ :=
    repeatCount_indexed_exec idx seekRow (skipRowBody width) inv (22 * B + 15) hi hit
      (by simp [scratch]) hstep 0 s hstart hok
  have htop : t.1.top = none := hfin.2.2.2.2.trans (by rw [htnil]; rfl)
  have hctrl : t.1 = {s.1 with top := none} := by
    rw [← hfin.1, ← htop]
  have hcost' : cost ≤ 17 * B + 14 + (22 * B + 19) * B := by
    have ha := hB (.inr idx)
    have hb := hB (.inr seekRow)
    have hc' := hB (.inr (scratch .twins))
    have hmul := Nat.mul_le_mul_left (22 * B + 19) ha
    simp only [copyCost, workContents] at hcost
    have he : (22 * B + 15 + 4) = 22 * B + 19 := by omega
    rw [he] at hcost
    omega
  exact ⟨t, cost, hrun, hctrl, htnil, by simpa using hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hcost'⟩

private def matrixBuffers {m : Nat} (a : AccessStacks m) (xs : List (Cell m)) :
    AccessStacks m := workPut (accessBuffers a xs) seekRow []

private theorem matrixBuffers_unchanged {m : Nat} (a : AccessStacks m) (xs : List (Cell m))
    (k : Register m) (hc : k ≠ .inr seekCursor) (hs : k ≠ .inr seekColumn)
    (ht : k ≠ .inr seekTwins) (hr : k ≠ .inr seekRow) : matrixBuffers a xs k = a k := by
  simpa only [matrixBuffers, workPut_other _ _ _ _ hr] using
    accessBuffers_unchanged a xs k hc hs ht

private theorem matrixBuffers_cursor {m : Nat} (a : AccessStacks m) (xs : List (Cell m)) :
    matrixBuffers a xs (.inr seekCursor) = xs := by
  have hn : (Sum.inr seekCursor : Register m) ≠ .inr seekRow := by simp [scratch]
  simp [matrixBuffers, accessBuffers_cell, hn]

private theorem matrixBuffers_replaceCursor {m : Nat} (a : AccessStacks m)
    (xs ys : List (Cell m)) : workPut (matrixBuffers a xs) seekCursor ys = matrixBuffers a ys := by
  have hn : (Sum.inr seekRow : Register m) ≠ .inr seekCursor := by simp [scratch]
  simp only [matrixBuffers, accessBuffers, workPut]
  rw [Function.update_comm hn]
  simp only [Function.update_idem]

private theorem matrixAccess_executes {m : Nat} (src width i j : Work m) (coeff : Bool)
    (dst : Control m → Cell m → Control m)
    (hsc : src ≠ seekCursor) (hst : src ≠ seekTwins)
    (hwc : width ≠ seekCursor) (hws : width ≠ seekColumn) (hwt : width ≠ seekTwins)
    (hwr : width ≠ seekRow)
    (hic : i ≠ seekCursor) (hit : i ≠ seekTwins) (hir : i ≠ seekRow)
    (hjc : j ≠ seekCursor) (hjs : j ≠ seekColumn) (hjt : j ≠ seekTwins) (hjr : j ≠ seekRow)
    (s : State m) (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) (hok : s.1.ok = true) :
    let stride := (s.2 (.inr width)).length + 1
    let n := (s.2 (.inr i)).length * stride + (s.2 (.inr j)).length + coeff.toNat
    let result := ((s.2 (.inr src)).drop n).head?
    ∃ cost, Program.Executes (matrixAccess src width i j coeff dst) s
      ({fetchControl dst s.1 result with top := none}, matrixBuffers s.2 []) cost ∧
      cost ≤ 59 * B + 44 + (22 * B + 19) * B := by
  let matrix := s.2 (.inr src)
  let a := workPut (workPut s.2 seekCursor matrix) seekTwins []
  let sa : State m := ({s.1 with top := none}, a)
  let stride := (s.2 (.inr width)).length + 1
  let rowOffset := (s.2 (.inr i)).length * stride
  let colOffset := (s.2 (.inr j)).length
  let atColumn := matrix.drop (rowOffset + colOffset)
  let atCell := matrix.drop (rowOffset + colOffset + coeff.toNat)
  have hct : (Sum.inr seekCursor : Register m) ≠ .inr seekTwins := by simp [scratch]
  have hcr : (Sum.inr seekCursor : Register m) ≠ .inr seekRow := by simp [scratch]
  have hcs : (Sum.inr seekCursor : Register m) ≠ .inr seekColumn := by simp [scratch]
  have hrt : (Sum.inr seekRow : Register m) ≠ .inr seekTwins := by simp [scratch]
  have hrs : (Sum.inr seekRow : Register m) ≠ .inr seekColumn := by simp [scratch]
  have hst' : (Sum.inr seekColumn : Register m) ≠ .inr seekTwins := by simp [scratch]
  have hcopy := copyWork_executes src seekCursor hsc hst (by simp [scratch]) s
  have hb := hB (.inr src)
  have hbc := hB (.inr seekCursor)
  have hbt := hB (.inr (scratch .twins))
  have hA : ∀ k, (a k).length ≤ B :=
    workPut_bound _ _ _ _ (workPut_bound _ _ _ _ hB hb) (Nat.zero_le _)
  obtain ⟨t, nr, hrows, hc, hr, hcursor, hframe, htB, hnr⟩ :=
    seekRows_executes width i hwc hws hwt hwr hir hit sa B hA hok
  have hAcursor : a (.inr seekCursor) = matrix := by simp [a, hct]
  have hAwidth : a (.inr width) = s.2 (.inr width) := by simp [a, hwc, hwt]
  have hAi : a (.inr i) = s.2 (.inr i) := by simp [a, hic, hit]
  have htCursor : t.2 (.inr seekCursor) = matrix.drop rowOffset := by
    simpa only [sa, hAcursor, hAi, hAwidth, rowOffset, stride] using hcursor
  have htOk : t.1.ok = true := by
    rw [hc]
    exact hok
  obtain ⟨nc, hcols, hnc⟩ := seekColumns_executes j hjs hjt t B htB htOk
  have htj : t.2 (.inr j) = s.2 (.inr j) := by
    rw [hframe _ (Sum.inr_injective.ne hjc) (Sum.inr_injective.ne hjs)
      (Sum.inr_injective.ne hjt) (Sum.inr_injective.ne hjr)]
    simp [sa, a, hjc, hjt]
  have hcolsSuffix : (t.2 (.inr seekCursor)).drop (t.2 (.inr j)).length = atColumn := by
    rw [htCursor, htj, List.drop_drop]
  have hcolsBuffers : accessBuffers t.2 atColumn = matrixBuffers s.2 atColumn := by
    funext k
    by_cases hk : k = .inr seekCursor
    · subst k
      simp only [accessBuffers_cell, matrixBuffers_cursor]
    by_cases hs' : k = .inr seekColumn
    · subst k
      simp [matrixBuffers, accessBuffers, hcs.symm, hrs.symm]
    by_cases ht' : k = .inr seekTwins
    · subst k
      simp [matrixBuffers, accessBuffers, hct.symm, hst'.symm, hrt.symm]
    by_cases hr' : k = .inr seekRow
    · subst k
      rw [accessBuffers_unchanged _ _ _ hcr.symm hrs hrt]
      simp [matrixBuffers, hr]
    rw [accessBuffers_unchanged _ _ _ hk hs' ht', matrixBuffers_unchanged _ _ _ hk hs' ht' hr',
      hframe _ hk hs' ht' hr']
    simp [sa, a, hk, ht']
  rw [hcolsSuffix, hcolsBuffers, hc] at hcols
  let c : Control m := {s.1 with top := none}
  let before : State m := (c, matrixBuffers s.2 atColumn)
  let found : State m := (c, matrixBuffers s.2 atCell)
  have hskip : Program.Executes (if coeff then drop seekCursor else pass) before found 1 := by
    cases cf : coeff
    · have he : atCell = atColumn := by simp [atCell, atColumn, cf]
      simpa only [before, found, he, cf, Bool.false_eq_true, ite_false] using
        (show Program.Executes pass before before 1 from .atom _ _)
    · have he : atColumn.tail = atCell := by
        simp [atColumn, atCell, cf, ← List.drop_one, List.drop_drop]
      have hs' := dropCursor_executes before
      change Program.Executes (drop seekCursor) before
        (c, workPut (matrixBuffers s.2 atColumn) seekCursor
          (matrixBuffers s.2 atColumn (.inr seekCursor)).tail) 1 at hs'
      rw [matrixBuffers_cursor, he, matrixBuffers_replaceCursor] at hs'
      simpa only [found, cf, ite_true] using hs'
  let got := fetchControl dst s.1 atCell.head?
  have hfetch := fetch_executes dst found
  have hval : fetchControl dst found.1 (found.2 (.inr seekCursor)).head? = got := by
    have hxc := matrixBuffers_cursor s.2 atCell
    cases he : atCell.head? <;> simp [found, c, hxc, got, fetchControl, he]
  rw [hval] at hfetch
  have hclean := clearWork_executes seekCursor (got, found.2)
  change Program.Executes (clearWork seekCursor) (got, matrixBuffers s.2 atCell)
    ({got with top := none}, workPut (matrixBuffers s.2 atCell) seekCursor [])
    (3 * (matrixBuffers s.2 atCell (.inr seekCursor)).length + 2) at hclean
  rw [matrixBuffers_cursor, matrixBuffers_replaceCursor] at hclean
  let final : State m := ({got with top := none}, matrixBuffers s.2 [])
  have hpass : Program.Executes pass final final 1 := .atom _ _
  have hcell : atCell.length ≤ B := by
    simp only [atCell, List.length_drop]
    exact (Nat.sub_le ..).trans hb
  have hfull := Program.Executes.seq hcopy (.seq hrows
    (.seq hcols (.seq hskip (.seq hfetch (.seq hclean hpass)))))
  refine ⟨11 * (s.2 (.inr src)).length + 3 * (s.2 (.inr seekCursor)).length +
    3 * (s.2 (.inr (scratch .twins))).length + 9 +
      (nr + (nc + (1 + (3 + (3 * atCell.length + 2 + 1))))), ?_, ?_⟩
  · simpa only [matrixAccess, sequence, List.foldr_cons, List.foldr_nil, skipRowBody] using hfull
  · omega

private def clearedWork {m : Nat} (k : Work m) (s : State m) : State m :=
  ({s.1 with top := none}, Function.update s.2 (.inr k) [])

private def tickedWork {m : Nat} (k : Work m) (s : State m) : State m :=
  (.push (.inr k) (fun _ => 0) : Instruction (@Alphabet m) (Control m)).step s

private theorem forIndex_indexed_exec {m : Nat} (num idx snapshot : Work m) (body : Code m)
    (inv : Nat → State m → Prop) (bodyCost : Nat)
    (hne : num ≠ snapshot) (hnum : num ≠ scratch .twins) (hsnap : snapshot ≠ scratch .twins)
    (hni : num ≠ idx) (his : idx ≠ snapshot)
    (hbody : ∀ j d, inv j d → d.1.ok = true → (workContents d snapshot).length > 0 →
      ∃ e c, Program.Executes body (dropSnapshot snapshot d) e c ∧
        inv (j + 1) (peekSnapshot snapshot (tickedWork idx e)) ∧ e.1.ok = true ∧
        workContents e snapshot = (workContents d snapshot).tail ∧ c ≤ bodyCost)
    (s : State m) (hs : inv 0 (loopSeed num snapshot (clearedWork idx s))) (hok : s.1.ok = true) :
    ∃ t n, Program.Executes (forIndex num idx snapshot body) s t n ∧
      inv (workContents s num).length t ∧ t.1.ok = true ∧ workContents t snapshot = [] ∧
      n ≤ 3 * (workContents s idx).length + 2 +
        (copyCost num snapshot (clearedWork idx s) + (bodyCost + 5) * (workContents s num).length + 5) := by
  let start := clearedWork idx s
  have hstartNum : workContents start num = workContents s num := by
    exact Function.update_of_ne (Sum.inr_injective.ne hni) _ _
  have hstep : ∀ j d, inv j d → d.1.ok = true → (workContents d snapshot).length > 0 →
      ∃ e c, Program.Executes (.seq body (tick idx)) (dropSnapshot snapshot d) e c ∧
        inv (j + 1) (peekSnapshot snapshot e) ∧ e.1.ok = true ∧
        workContents e snapshot = (workContents d snapshot).tail ∧ c ≤ bodyCost + 1 := by
    intro j d hd hok hpos
    obtain ⟨e, c, hr, hi, ho, hkeep, hc⟩ := hbody j d hd hok hpos
    refine ⟨tickedWork idx e, c + 1, .seq hr (.atom _ _), hi, ho, ?_, Nat.add_le_add_right hc 1⟩
    change (Function.update e.2 (.inr idx) (0 :: workContents e idx)) (.inr snapshot) = _
    rw [Function.update_of_ne (Sum.inr_injective.ne his.symm)]
    exact hkeep
  obtain ⟨t, n, hr, ht, htok, htnil, hn⟩ :=
    repeatCount_indexed_exec num snapshot (.seq body (tick idx)) inv (bodyCost + 1)
      hne hnum hsnap hstep 0 start hs hok
  rw [hstartNum, Nat.zero_add] at ht
  rw [hstartNum, Nat.add_assoc] at hn
  exact ⟨t, 3 * (workContents s idx).length + 2 + n,
    .seq (clearWork_executes idx s) hr, ht, htok, htnil, Nat.add_le_add_left hn _⟩

/-- The zero column is run once before the countdown. The remaining columns
advance the unary index before each body execution. -/
private theorem forColumns_indexed_exec {m : Nat} (num idx snapshot : Work m) (body : Code m)
    (inv : Nat → State m → Prop) (bodyCost copyBound : Nat)
    (hne : num ≠ snapshot) (hnum : num ≠ scratch .twins) (hsnap : snapshot ≠ scratch .twins)
    (hbody : ∀ j d, inv j d → d.1.ok = true → (workContents d snapshot).length > 0 →
      ∃ e c, Program.Executes body (tickedWork idx (dropSnapshot snapshot d)) e c ∧
        inv (j + 1) (peekSnapshot snapshot e) ∧ e.1.ok = true ∧
        workContents e snapshot = (workContents d snapshot).tail ∧ c ≤ bodyCost)
    (s : State m)
    (hfirst : ∃ e c, Program.Executes body (clearedWork idx s) e c ∧ inv 1 (loopSeed num snapshot e) ∧
      e.1.ok = true ∧ workContents e num = workContents s num ∧ c ≤ bodyCost ∧
      copyCost num snapshot e ≤ copyBound) :
    ∃ t n, Program.Executes (forColumns num idx snapshot body) s t n ∧
      inv (1 + (workContents s num).length) t ∧ t.1.ok = true ∧ workContents t snapshot = [] ∧
      n ≤ 3 * (workContents s idx).length + 2 +
        (bodyCost + (copyBound + (bodyCost + 5) * (workContents s num).length + 6)) := by
  obtain ⟨e, c, hr, he, heok, henum, hc, hecost⟩ := hfirst
  have hstep : ∀ j d, inv j d → d.1.ok = true → (workContents d snapshot).length > 0 →
      ∃ e c, Program.Executes (.seq (tick idx) body) (dropSnapshot snapshot d) e c ∧
        inv (j + 1) (peekSnapshot snapshot e) ∧ e.1.ok = true ∧
        workContents e snapshot = (workContents d snapshot).tail ∧ c ≤ bodyCost + 1 := by
    intro j d hd hok hpos
    obtain ⟨q, i, hq, hqi, hqok, hkeep, hi⟩ := hbody j d hd hok hpos
    exact ⟨q, 1 + i, .seq (.atom _ _) hq, hqi, hqok, hkeep, by omega⟩
  obtain ⟨t, n, hloop, ht, htok, htnil, hn⟩ :=
    repeatCount_indexed_exec num snapshot (.seq (tick idx) body) inv (bodyCost + 1)
      hne hnum hsnap hstep 1 e he heok
  rw [henum] at ht
  rw [henum, Nat.add_assoc bodyCost 1 4] at hn
  simp only [show (1 : Nat) + 4 = 5 by decide] at hn
  refine ⟨t, 3 * (workContents s idx).length + 2 + (c + (n + 1)), ?_, ht, htok, htnil, ?_⟩
  · exact .seq (clearWork_executes idx s) (.seq hr (.seq hloop (.atom _ _)))
  · omega

/-- Copy the counter, execute the reader on its snapshot and clear the
snapshot, including when the item reader rejects. -/
private theorem repeatCount_reader_executes {m : Nat} {α : Type}
    (reader : Reader α) (pack : α → List (Cell m)) (dst num snapshot : Work m)
    (hds : dst ≠ snapshot) (hdt : dst ≠ scratch .twins)
    (hns : num ≠ snapshot) (hnt : num ≠ scratch .twins) (hst : snapshot ≠ scratch .twins)
    (body : Code m) (bodyCost : Nat) (inv : State m → Prop)
    (hdrop : ∀ s, inv s → inv (dropSnapshot snapshot s))
    (hpeek : ∀ s, inv s → inv (peekSnapshot snapshot s))
    (hbody : ∀ s, inv s → s.1.ok = true → ∃ t k,
      Program.Executes body s t k ∧ k ≤ bodyCost ∧ inv t ∧
      workContents t snapshot = workContents s snapshot ∧ StoreResult reader pack dst s t)
    (s : State m) (hseed : inv (loopSeed num snapshot s)) :
    ∃ t n, Program.Executes (repeatCount num snapshot body) s t n ∧
      n ≤ copyCost num snapshot s + (bodyCost + 7) * (workContents s num).length + 5 ∧
      workContents t snapshot = [] ∧
      (∃ f, inv f ∧ t = clearedWork snapshot f) ∧
      StoreResult (TimeModelSpec.readList reader (workContents s num).length)
        (List.flatMap pack) dst s t := by
  let e := copiedCounter num snapshot s
  let a := loopSeed num snapshot s
  have he : Program.Executes (copyWork num snapshot) s e (copyCost num snapshot s) :=
    copyWork_executes num snapshot hns hnt hst s
  have ha : Program.Executes (peekWork snapshot) e a 1 := .atom _ _
  have hnum : (workContents a snapshot).length = (workContents s num).length := by
    simp [a, loopSeed, e, copiedCounter, peekSnapshot, Instruction.step, workContents, hst]
  have hain : a.2 input = s.2 input := by
    simp [a, loopSeed, e, copiedCounter, peekSnapshot, Instruction.step, Function.update_of_ne]
  have hadst : workContents a dst = workContents s dst := by
    simp [a, loopSeed, e, copiedCounter, peekSnapshot, Instruction.step, workContents, hds, hdt]
  obtain ⟨f, k, hf, hk, hfinv, hfsize, hfin, hfok, hfgood⟩ :=
    readListLoop_executes reader pack dst snapshot hds body bodyCost inv
      hdrop hpeek hbody a hseed rfl
  let t := clearedWork snapshot f
  have hclear : Program.Executes (clearWork snapshot) f t
      (3 * (workContents f snapshot).length + 2) := clearWork_executes snapshot f
  have htin : t.2 input = f.2 input := by simp [t, clearedWork, Function.update_of_ne]
  have htdst : workContents t dst = workContents f dst := by
    simp [t, clearedWork, workContents, hds]
  have hcost : (bodyCost + 7) * (workContents s num).length =
      (bodyCost + 4) * (workContents s num).length + 3 * (workContents s num).length := by
    rw [show bodyCost + 7 = bodyCost + 4 + 3 by omega, Nat.add_mul]
  rw [hnum] at hk hfsize hfok hfgood
  refine ⟨t, copyCost num snapshot s + (1 + (k + (3 * (workContents f snapshot).length + 2 + 1))),
    .seq he (.seq ha (.seq hf (.seq hclear (.atom _ _)))), ?_, ?_, ⟨f, hfinv, rfl⟩, ?_⟩
  · rw [hcost]
    omega
  · simp [t, clearedWork, workContents]
  · refine ⟨by simpa only [htin, hain] using hfin, ?_, ?_⟩
    · change f.1.ok = _
      change _ = (s.1.ok && _) at hfok
      rwa [hain] at hfok
    · intro xs tail h hs
      obtain ⟨hread, hdst⟩ := hfgood xs tail (by rwa [hain]) hs
      exact ⟨htin.trans hread, by rw [htdst, hdst, hadst]⟩

private theorem storeScalar_untouched {m p : Nat} {dst : Work m} {s t : State m} {n : Nat}
    (h : Program.Executes (storeScalar p dst) s t n) (k : Register m)
    (hi : k ≠ input) (hd : k ≠ .inr dst) : t.2 k = s.2 k := by
  apply h.untouched
  simp [storeScalar, readSmall, sequence, Program.registers, Instruction.registers, set, getBit,
    test, pushWork, reject, require, pass, hi, hd]

/-- Read a sequence of scalar fields into the current reversed destination. -/
private theorem repeatScalars_executes {m : Nat} (p : Nat) (hp : p ≤ m + 7)
    (dst num snapshot : Work m) (hds : dst ≠ snapshot) (hdt : dst ≠ scratch .twins)
    (hns : num ≠ snapshot) (hnt : num ≠ scratch .twins) (hst : snapshot ≠ scratch .twins)
    (s : State m) :
    ∃ t k, Program.Executes (repeatCount num snapshot (storeScalar p dst)) s t k ∧
      k ≤ copyCost num snapshot s +
        (4 * (s.2 input).length + 16) * (workContents s num).length + 5 ∧
      workContents t snapshot = [] ∧ workContents t (scratch .twins) = [] ∧
      StoreResult (TimeModelSpec.readList (readScalar p) (workContents s num).length)
        (List.map cell) dst s t ∧
      ∀ k : Work m, k ≠ dst → k ≠ snapshot → k ≠ scratch .twins →
        workContents t k = workContents s k := by
  let twins : Work m := scratch .twins
  let L := (s.2 input).length
  let frame (d : State m) := ∀ k : Work m, k ≠ dst → k ≠ snapshot → k ≠ twins →
    workContents d k = workContents s k
  let inv (d : State m) := (d.2 input).length ≤ L ∧ workContents d twins = [] ∧ frame d
  have hinv : inv (loopSeed num snapshot s) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [L, loopSeed, copiedCounter, peekSnapshot, Instruction.step, Function.update_of_ne]
    · simp [twins, loopSeed, copiedCounter, peekSnapshot, Instruction.step, workContents]
    · intro k _ hk ht
      simp [twins, loopSeed, copiedCounter, peekSnapshot, Instruction.step, workContents, hk, ht]
  have hd : ∀ d, inv d → inv (dropSnapshot snapshot d) := by
    intro d h
    refine ⟨?_, ?_, ?_⟩
    · simpa [dropSnapshot, Instruction.step, Function.update_of_ne] using h.1
    · simpa [dropSnapshot, Instruction.step, workContents, twins, hst.symm] using h.2.1
    · intro k hkd hks hkt
      simpa [dropSnapshot, Instruction.step, workContents, hks] using h.2.2 k hkd hks hkt
  have hbody : ∀ d, inv d → d.1.ok = true → ∃ e c,
      Program.Executes (storeScalar p dst) d e c ∧ c ≤ 4 * L + 9 ∧ inv e ∧
      workContents e snapshot = workContents d snapshot ∧
      StoreResult (readScalar p) (fun x => [cell x]) dst d e := by
    intro d h _
    obtain ⟨e, c, he, hc, hle, hok, _, hgood⟩ := storeScalar_onWord p hp dst d
    have htwins := storeScalar_untouched he (.inr twins) (by simp [input])
      (Sum.inr_injective.ne hdt.symm)
    have hframe : frame e := fun k hkd hks hkt =>
      (storeScalar_untouched he (.inr k) (by simp [input]) (Sum.inr_injective.ne hkd)).trans
        (h.2.2 k hkd hks hkt)
    refine ⟨e, c, he, by have := h.1; dsimp [L] at *; omega,
      ⟨hle.trans h.1, htwins.trans h.2.1, hframe⟩, storeScalar_untouched he (.inr snapshot) (by simp [input]) (Sum.inr_injective.ne hds.symm),
      hle, hok, ?_⟩
    simpa only [List.reverse_singleton, List.singleton_append] using hgood
  obtain ⟨t, k, he, hc, hnil, ⟨f, hf, ht⟩, hresult⟩ :=
    repeatCount_reader_executes (readScalar p) (fun x => [cell x]) dst num snapshot
      hds hdt hns hnt hst (storeScalar p dst) (4 * L + 9) inv hd (fun _ h => h) hbody s hinv
  refine ⟨t, k, he, hc, hnil, ?_, ?_, ?_⟩
  · simpa [ht, clearedWork, workContents, hst.symm] using hf.2.1
  · have hpack : (List.flatMap (fun x : Nat => [cell x]) : List Nat → List (Cell m)) =
        List.map cell := by
      funext xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [List.flatMap_cons, ih]
    rwa [hpack] at hresult
  · intro key hd hs htwin
    simpa [ht, clearedWork, workContents, hs] using hf.2.2 key hd hs htwin

private def readDenseRow (p width : Nat) : Reader MatrixRow := fun w => do
  let (offset, rest) ← readScalar p w
  let (coeff, tail) ← TimeModelSpec.readList (readScalar p) width rest
  pure (⟨offset, coeff⟩, tail)

private def rowCells {m : Nat} (row : MatrixRow) : List (Cell m) :=
  cell row.constant :: row.coefficient.map cell

/-- The offset is read before exactly the number of coefficients given by
the width field. A short or out-of-range scalar makes the complete row fail. -/
private theorem readDenseRow_executes {m : Nat} (p : Nat) (hp : p ≤ m + 7)
    (dst width : Work m) (hds : dst ≠ scratch .colCount) (hdt : dst ≠ scratch .twins)
    (hws : width ≠ scratch .colCount) (hwt : width ≠ scratch .twins) (hwd : width ≠ dst)
    (s : State m) :
    ∃ t k, Program.Executes
      (.seq (storeScalar p dst) (repeatCount width (scratch .colCount) (storeScalar p dst))) s t k ∧
      k ≤ 4 * (s.2 input).length + 9 + copyCost width (scratch .colCount) s +
        (4 * (s.2 input).length + 16) * (workContents s width).length + 5 ∧
      workContents t (scratch .colCount) = [] ∧ workContents t (scratch .twins) = [] ∧
      StoreResult (readDenseRow p (workContents s width).length) rowCells dst s t ∧
      ∀ k : Work m, k ≠ dst → k ≠ scratch .colCount → k ≠ scratch .twins →
        workContents t k = workContents s k := by
  let snap : Work m := scratch .colCount
  let twins : Work m := scratch .twins
  obtain ⟨u, a, hu, ha, huin, huok, _, hugood⟩ := storeScalar_onWord p hp dst s
  have hwidth : workContents u width = workContents s width :=
    storeScalar_untouched hu (.inr width) (by simp [input]) (Sum.inr_injective.ne hwd)
  have hcopy : copyCost width snap u = copyCost width snap s := by
    have hcol := storeScalar_untouched hu (.inr snap) (by simp [input]) (Sum.inr_injective.ne hds.symm)
    have htw := storeScalar_untouched hu (.inr twins) (by simp [input]) (Sum.inr_injective.ne hdt.symm)
    change workContents u snap = workContents s snap at hcol
    change workContents u (scratch .twins) = workContents s (scratch .twins) at htw
    simp only [copyCost, hwidth, hcol, htw]
  obtain ⟨t, b, hb, hcost, hnil, htwins, ⟨htin, htok, htgood⟩, hframe⟩ :=
    repeatScalars_executes p hp dst width snap hds hdt hws hwt
      (by simp [snap, scratch]) u
  have hmul := Nat.mul_le_mul_right (workContents s width).length
    (show 4 * (u.2 input).length + 16 ≤ 4 * (s.2 input).length + 16 by omega)
  rw [hcopy, hwidth] at hcost
  change b ≤ copyCost width (scratch .colCount) s +
    (4 * (u.2 input).length + 16) * (workContents s width).length + 5 at hcost
  rw [hwidth] at htok htgood
  refine ⟨t, a + b, .seq hu hb, by omega, hnil, htwins, ⟨htin.trans huin, ?_, ?_⟩, ?_⟩
  · cases hsok : s.1.ok
    · simp [hsok] at huok
      simp [htok, huok, hsok]
    · cases hr : readScalar p (s.2 input) with
      | none =>
        simp [hr, hsok] at huok
        simp [htok, huok, readDenseRow, hr]
      | some pair =>
        obtain ⟨x, rest⟩ := pair
        rw [(hugood x rest hr hsok).1] at htok
        cases htail : TimeModelSpec.readList (readScalar p) (workContents s width).length rest <;>
          simp [htok, huok, hsok, readDenseRow, hr, htail]
  · intro row tail hr hsok
    cases hscalar : readScalar p (s.2 input) with
    | none => simp [readDenseRow, hscalar] at hr
    | some pair =>
      obtain ⟨x, rest⟩ := pair
      have hgood := hugood x rest hscalar hsok
      have hgoodOk : u.1.ok = true := by simp [huok, hsok, hscalar]
      cases hlist : TimeModelSpec.readList (readScalar p) (workContents s width).length rest with
      | none => simp [readDenseRow, hscalar, hlist] at hr
      | some pair =>
        obtain ⟨xs, last⟩ := pair
        simp [readDenseRow, hscalar, hlist] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨hin, hdst⟩ := htgood xs last (by rwa [hgood.1]) hgoodOk
        exact ⟨hin, by rw [hdst, hgood.2]; simp [rowCells, List.reverse_cons, List.append_assoc]⟩

  · intro k hkd hks hkt
    exact (hframe k hkd hks hkt).trans
      (storeScalar_untouched hu (.inr k) (by simp [input]) (Sum.inr_injective.ne hkd))

private def rectangleCost (B : Nat) : Nat :=
  20 * (17 * B + 14 + ((4 * B + 16) * B + 21 * B + 30) * B) + 25 * B + 17

/-- Read the dense block in row order. The cost counts both counter copies,
each offset and coefficient read, and the final reversal. The same bound
applies when the parser stops during a row. -/
private theorem readRectangle_executes {m : Nat} (p : Nat) (hp : p ≤ m + 7)
    (s : State m) (B : Nat) (hsize : ∀ k, (s.2 k).length ≤ B) :
    let height : Work m := field p .height
    let width : Work m := field p .width
    let dst : Work m := field p .matrix
    let reader := TimeModelSpec.readList (readDenseRow p (workContents s width).length)
      (workContents s height).length
    ∃ t n, Program.Executes (readRectangle p height width dst) s t n ∧
      n ≤ rectangleCost B ∧ (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && (reader (s.2 input)).isSome) ∧
      (∀ rows tail, reader (s.2 input) = some (rows, tail) → s.1.ok = true →
        t.2 input = tail ∧ workContents t dst =
          (workContents s dst).reverse ++ rows.flatMap rowCells) ∧
      ∀ k : Work m, k ≠ dst → k ≠ scratch .rowCount → k ≠ scratch .colCount →
        k ≠ scratch .twins → k ≠ scratch .cursor → workContents t k = workContents s k := by
  dsimp only
  let height : Work m := field p .height
  let width : Work m := field p .width
  let dst : Work m := field p .matrix
  let row : Work m := scratch .rowCount
  let col : Work m := scratch .colCount
  let twins : Work m := scratch .twins
  let cursor : Work m := scratch .cursor
  let body : Code m := .seq (storeScalar p dst) (repeatCount width col (storeScalar p dst))
  let bodyCost := (4 * B + 16) * B + 21 * B + 23
  have hdc : dst ≠ col := by simp [dst, col, field, scratch]
  have hdt : dst ≠ twins := by simp [dst, twins, field, scratch]
  have hdr : dst ≠ row := by simp [dst, row, field, scratch]
  have hct : col ≠ twins := by simp [col, twins, scratch]
  have hcr : col ≠ row := by simp [col, row, scratch]
  have hrt : row ≠ twins := by simp [row, twins, scratch]
  let frame (d : State m) := ∀ k : Work m, k ≠ dst → k ≠ row → k ≠ col → k ≠ twins →
    workContents d k = workContents s k
  let inv (d : State m) := (d.2 input).length ≤ B ∧ (workContents d col).length ≤ B ∧
    (workContents d twins).length ≤ B ∧ frame d
  have hseedFrame (k : Work m) (hk : k ≠ row) (ht : k ≠ twins) :
      workContents (loopSeed height row s) k = workContents s k := by
    change Function.update (Function.update s.2 (.inr row) (workContents s height))
      (.inr twins) [] (.inr k) = _
    rw [Function.update_of_ne (Sum.inr_injective.ne ht), Function.update_of_ne (Sum.inr_injective.ne hk)]
  have hseed : inv (loopSeed height row s) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [loopSeed, copiedCounter, peekSnapshot, Instruction.step, Function.update_of_ne] using hsize input
    · rw [hseedFrame col hcr hct]
      exact hsize (.inr col)
    · change (Function.update (Function.update s.2 (.inr row) (workContents s height))
        (.inr twins) [] (.inr twins)).length ≤ B
      rw [Function.update_self]
      exact Nat.zero_le B
    · intro k _ hk _ ht
      exact hseedFrame k hk ht
  have hdrop : ∀ d, inv d → inv (dropSnapshot row d) := by
    intro d h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [dropSnapshot, Instruction.step, Function.update_of_ne] using h.1
    · simpa [dropSnapshot, Instruction.step, workContents, hcr] using h.2.1
    · simpa [dropSnapshot, Instruction.step, workContents, hrt.symm] using h.2.2.1
    · intro k hkd hkr hkc hkt
      simpa [dropSnapshot, Instruction.step, workContents, hkr] using h.2.2.2 k hkd hkr hkc hkt
  have hbody : ∀ d, inv d → d.1.ok = true → ∃ e c,
      Program.Executes body d e c ∧ c ≤ bodyCost ∧ inv e ∧
      workContents e row = workContents d row ∧
      StoreResult (readDenseRow p (workContents s width).length) rowCells dst d e := by
    intro d hd _
    have hwd : width ≠ dst := by simp [width, dst, field]
    have hwc : width ≠ col := by simp [width, col, field, scratch]
    have hwt : width ≠ twins := by simp [width, twins, field, scratch]
    have hw := hd.2.2.2 width hwd (by simp [width, row, field, scratch]) hwc hwt
    have hwidth : (workContents d width).length ≤ B := by
      rw [hw]
      exact hsize (.inr width)
    obtain ⟨e, c, hr, hc, hcol, htw, hresult, hframe⟩ :=
      readDenseRow_executes p hp dst width hdc hdt hwc hwt hwd d
    have hin : (d.2 input).length ≤ B := hd.1
    have hdcol : (workContents d col).length ≤ B := hd.2.1
    have hdtwins : (workContents d twins).length ≤ B := hd.2.2.1
    have hmul : (4 * (d.2 input).length + 16) * (workContents d width).length ≤
        (4 * B + 16) * B := Nat.mul_le_mul (by omega) hwidth
    change c ≤ 4 * (d.2 input).length + 9 + copyCost width col d +
      (4 * (d.2 input).length + 16) * (workContents d width).length + 5 at hc
    rw [hw] at hresult
    refine ⟨e, c, hr, ?_, ⟨hresult.1.trans hin, ?_, ?_, ?_⟩, hframe row hdr.symm hcr.symm hrt, hresult⟩
    · unfold copyCost at hc
      change c ≤ (4 * B + 16) * B + 21 * B + 23
      change c ≤ 4 * (d.2 input).length + 9 +
        (11 * (workContents d width).length + 3 * (workContents d col).length +
          3 * (workContents d twins).length + 9) +
          (4 * (d.2 input).length + 16) * (workContents d width).length + 5 at hc
      omega
    · change workContents e col = [] at hcol
      simp [hcol]
    · change workContents e twins = [] at htw
      simp [htw]
    · intro k hkd hkr hkc hkt
      exact (hframe k hkd hkc hkt).trans (hd.2.2.2 k hkd hkr hkc hkt)
  obtain ⟨u, k, hu, hk, _, ⟨f, hf, huEq⟩, hresult⟩ :=
    repeatCount_reader_executes (readDenseRow p (workContents s width).length) rowCells
      dst height row hdr hdt (by simp [height, row, field, scratch])
      (by simp [height, twins, field, scratch]) hrt body bodyCost inv
      hdrop (fun _ h => h) hbody s hseed
  let limit := 17 * B + 14 + (bodyCost + 7) * B
  have hklimit : k ≤ limit := by
    have hmul := Nat.mul_le_mul_left (bodyCost + 7) (hsize (.inr height))
    have hheight := hsize (.inr height)
    have hrow := hsize (.inr row)
    have htw := hsize (.inr twins)
    change k ≤ (11 * (s.2 (.inr height)).length + 3 * (s.2 (.inr row)).length +
      3 * (s.2 (.inr twins)).length + 9) +
      (bodyCost + 7) * (s.2 (.inr height)).length + 5 at hk
    change k ≤ 17 * B + 14 + (bodyCost + 7) * B
    omega
  let t : State m := ({u.1 with top := none}, Function.update (Function.update
    (Function.update u.2 (.inr dst) (workContents u dst).reverse) (.inr twins) []) (.inr cursor) [])
  let reversal := 19 * (workContents u dst).length + 3 * (workContents u cursor).length +
    3 * (workContents u twins).length + 16
  have hrev : Program.Executes (restoreOrder dst) u t reversal :=
    restoreOrder_executes dst (by simp [dst, cursor, field, scratch]) hdt u
  have htinput : t.2 input = u.2 input := by
    simp [t, Function.update_of_ne]
  have huCursor : workContents u cursor = workContents s cursor := by
    have hd : cursor ≠ dst := by simp [cursor, dst, field, scratch]
    have hr : cursor ≠ row := by simp [cursor, row, scratch]
    have hc : cursor ≠ col := by simp [cursor, col, scratch]
    have ht : cursor ≠ twins := by simp [cursor, twins, scratch]
    simpa [huEq, clearedWork, workContents, hr] using hf.2.2.2 cursor hd hr hc ht
  have huTwins : (workContents u twins).length ≤ B := by
    simpa [huEq, clearedWork, workContents, hrt.symm] using hf.2.2.1
  have hcost : k + (reversal + 1) ≤ rectangleCost B := by
    have hdstLen := hu.stack_length_le (.inr dst)
    have hd := hsize (.inr dst)
    have hc := hsize (.inr cursor)
    change (workContents u dst).length ≤ (workContents s dst).length + k at hdstLen
    change (workContents s dst).length ≤ B at hd
    change (workContents s cursor).length ≤ B at hc
    have hcursorBound : (workContents u cursor).length ≤ B := huCursor ▸ hc
    change k ≤ 17 * B + 14 + ((4 * B + 16) * B + 21 * B + 30) * B at hklimit
    dsimp only [rectangleCost, reversal]
    omega
  refine ⟨t, k + (reversal + 1), .seq hu (.seq hrev (.atom _ _)), hcost,
    htinput ▸ hresult.1, hresult.2.1, ?_, ?_⟩
  · intro rows tail hread hok
    obtain ⟨huin, hudst⟩ := hresult.2.2 rows tail hread hok
    refine ⟨htinput.trans huin, ?_⟩
    have hdcursor : dst ≠ cursor := by simp [dst, cursor, field, scratch]
    change Function.update (Function.update (Function.update u.2 (.inr dst)
      (workContents u dst).reverse) (.inr twins) []) (.inr cursor) [] (.inr dst) = _
    rw [Function.update_of_ne (Sum.inr_injective.ne hdcursor), Function.update_of_ne (Sum.inr_injective.ne hdt),
      Function.update_self, hudst, List.reverse_append, List.reverse_reverse]
  · intro key hd hr hc ht huC
    change Function.update (Function.update (Function.update u.2 (.inr dst)
      (workContents u dst).reverse) (.inr twins) []) (.inr cursor) [] (.inr key) = _
    rw [Function.update_of_ne (Sum.inr_injective.ne huC), Function.update_of_ne (Sum.inr_injective.ne ht),
      Function.update_of_ne (Sum.inr_injective.ne hd), huEq]
    change Function.update f.2 (.inr row) [] (.inr key) = _
    rw [Function.update_of_ne (Sum.inr_injective.ne hr)]
    exact hf.2.2.2 key hd hr hc ht

private def visitCost (cost : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, B => (cost B + 3) + visitCost cost n (B + (cost B + 3))

private def readPresentBank {α : Type} (present : Nat → Bool) (read : Nat → Reader α)
    (p : Nat) : Reader (Option α) := fun w =>
  if present p then (read p w).map fun (x, rest) => (some x, rest) else some (none, w)

private def bankDataMatches {m : Nat} {α : Type} (stored : Nat → α → State m → Prop)
    (d : State m) : List Nat → List (Option α) → Prop :=
  List.Forall₂ fun p x => ∀ a, x = some a → stored p a d

/-- Execute one finite dictionary traversal, reading one record at every
present bank and skipping each absent bank. The budget for each next bank
is increased by the cost already charged to earlier banks. -/
private theorem visitBankReaders_executes {m : Nat} {α : Type}
    (keys : List Nat) (hkeys : keys.Nodup)
    (present : Nat → Bool) (read : Nat → Reader α) (body : Nat → Code m)
    (stored : Nat → α → State m → Prop) (cost : Nat → Nat)
    (preserved : State m → Prop)
    (hpeek : ∀ p s, preserved s → preserved (peekPresence p s))
    (hmarked : ∀ p ∈ keys, ∀ s, preserved s →
      (present p = true ↔ workContents s (field p .present) ≠ []))
    (hpeekStored : ∀ p q x s, stored q x s → stored q x (peekPresence p s))
    (hbody : ∀ p ∈ keys, ∀ s B, preserved s → (∀ k, (s.2 k).length ≤ B) → s.1.ok = true →
      ∃ t n, Program.Executes (body p) s t n ∧ n ≤ cost B ∧ preserved t ∧
        (t.2 input).length ≤ (s.2 input).length ∧ t.1.ok = (read p (s.2 input)).isSome ∧
        (∀ x tail, read p (s.2 input) = some (x, tail) → t.2 input = tail ∧ stored p x t) ∧
        (∀ q x, q ≠ p → stored q x s → stored q x t))
    (s : State m) (B : Nat) (hs : preserved s) (hsize : ∀ k, (s.2 k).length ≤ B) :
    ∃ t n, Program.Executes (sequence (keys.map fun p => ifPresent p (body p))) s t n ∧
      n ≤ visitCost cost keys.length B ∧ preserved t ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && (readBy (readPresentBank present read) keys (s.2 input)).isSome) ∧
      (∀ xs tail, readBy (readPresentBank present read) keys (s.2 input) = some (xs, tail) →
        s.1.ok = true → t.2 input = tail ∧ bankDataMatches stored t keys xs) ∧
      ∀ q x, q ∉ keys → stored q x s → stored q x t := by
  induction keys generalizing s B with
  | nil =>
    refine ⟨s, 1, .atom _ _, le_rfl, hs, le_rfl, by simp [readBy], ?_, fun _ _ _ h => h⟩
    intro xs tail h _
    simp [readBy] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, List.Forall₂.nil⟩
  | cons p ps ih =>
    have hpn : p ∉ ps := (List.nodup_cons.mp hkeys).1
    have hps : ps.Nodup := (List.nodup_cons.mp hkeys).2
    have hpm := hmarked p (by simp) s hs
    let u := peekPresence p s
    have hu : preserved u := hpeek p s hs
    have hone : ∃ d i, Program.Executes (ifPresent p (body p)) s d i ∧
        i ≤ cost B + 3 ∧ preserved d ∧ (d.2 input).length ≤ (s.2 input).length ∧
        d.1.ok = (s.1.ok && (readPresentBank present read p (s.2 input)).isSome) ∧
        (∀ x rest, readPresentBank present read p (s.2 input) = some (x, rest) → s.1.ok = true →
          d.2 input = rest ∧ ∀ a, x = some a → stored p a d) ∧
        (∀ q x, q ≠ p → stored q x s → stored q x d) := by
      cases hsok : s.1.ok
      · refine ⟨u, 3, ifPresent_skip_runs p (body p) s (.inl hsok), by omega, hu, le_rfl,
          ?_, ?_, fun q x _ h => hpeekStored p q x s h⟩
        · change s.1.ok = _
          simp [hsok]
        · simp [hsok]
      cases hp : present p
      · have hempty : workContents s (field p .present) = [] := by
          simpa [hp] using hpm
        refine ⟨u, 3, ifPresent_skip_runs p (body p) s (.inr hempty), by omega, hu, le_rfl,
          ?_, ?_, fun q x _ h => hpeekStored p q x s h⟩
        · change s.1.ok = _
          simp [hsok, readPresentBank, hp]
        · intro x rest h _
          simp [readPresentBank, hp] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, by simp⟩
      obtain ⟨d, i, hr, hi, hd, hdin, hdok, hdgood, hdframe⟩ :=
        hbody p (by simp) u B hu hsize hsok
      refine ⟨d, 1 + (i + 1), ifPresent_active_runs p (body p) hsok (hpm.mp hp) hr,
        by omega, hd, hdin, ?_, ?_, ?_⟩
      · change d.1.ok = (read p (s.2 input)).isSome at hdok
        simpa [readPresentBank, hp, hsok] using hdok
      · intro x rest he _
        cases hread : read p (s.2 input) with
        | none => simp [readPresentBank, hp, hread] at he
        | some pair =>
          obtain ⟨a, tail⟩ := pair
          simp [readPresentBank, hp, hread] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hin, hstored⟩ := hdgood a tail hread
          exact ⟨hin, fun b h => by cases h; exact hstored⟩
      · intro q x hq hx
        exact hdframe q x hq (hpeekStored p q x s hx)
    obtain ⟨d, i, hi, hiCost, hd, hdIn, hdOk, hdGood, hdFrame⟩ := hone
    have hdsize (k : Register m) : (d.2 k).length ≤ B + (cost B + 3) :=
      (hi.stack_length_le k).trans (Nat.add_le_add (hsize k) hiCost)
    obtain ⟨t, j, hj, hjCost, ht, htIn, htOk, htGood, htFrame⟩ :=
      ih hps (fun q hq => hmarked q (List.mem_cons_of_mem p hq))
        (fun q hq => hbody q (List.mem_cons_of_mem p hq))
        d (B + (cost B + 3)) hd hdsize
    refine ⟨t, i + j, .seq hi hj, ?_, ht, htIn.trans hdIn, ?_, ?_, ?_⟩
    · exact Nat.add_le_add hiCost hjCost
    · rw [htOk, hdOk]
      cases hsok : s.1.ok
      · simp [hsok]
      cases hread : readPresentBank present read p (s.2 input) with
      | none => simp [hread, readBy]
      | some pair =>
        obtain ⟨a, rest⟩ := pair
        rw [(hdGood a rest hread hsok).1]
        cases htail : readBy (readPresentBank present read) ps rest <;>
          simp [readBy, hread, htail, hsok]
    · intro xs tail hread hok
      cases hhead : readPresentBank present read p (s.2 input) with
      | none => simp [readBy, hhead] at hread
      | some pair =>
        obtain ⟨a, rest⟩ := pair
        cases htail : readBy (readPresentBank present read) ps rest with
        | none => simp [readBy, hhead, htail] at hread
        | some pair =>
          obtain ⟨ys, last⟩ := pair
          simp [readBy, hhead, htail] at hread
          obtain ⟨rfl, rfl⟩ := hread
          obtain ⟨hinput, hfirst⟩ := hdGood a rest hhead hok
          obtain ⟨houtput, hother⟩ := htGood ys last (by rwa [hinput]) (by simp [hdOk, hok, hhead])
          exact ⟨houtput, List.Forall₂.cons (fun x hx => htFrame p x hpn (hfirst x hx)) hother⟩
    · intro q x hq hx
      have h : q ≠ p ∧ q ∉ ps := by simpa only [List.mem_cons, not_or] using hq
      exact htFrame q x h.2 (hdFrame q x h.1 hx)

/-- A fixed number of bank visits with polynomial per-bank cost has a
polynomial total cost, including the growth budget from earlier visits. -/
private noncomputable def visitPolynomial (q : Polynomial Nat) : Nat → Polynomial Nat
  | 0 => 1
  | n + 1 => (q + 3) + (visitPolynomial q n).comp (Polynomial.X + (q + 3))

private theorem visitPolynomial_eval (q : Polynomial Nat) (n B : Nat) :
    (visitPolynomial q n).eval B = visitCost (fun x => q.eval x) n B := by
  induction n generalizing B with
  | zero => simp [visitPolynomial, visitCost]
  | succ n ih => simp [visitPolynomial, visitCost, Polynomial.eval_comp, ih]

private theorem getBit_runs {m : Nat} (c : Control m) (s : DenseStacks m) :
    Program.Executes getBit (c, s)
      ({c with bit := (s input).head?}, Function.update s input (s input).tail) 1 :=
  .atom _ _

private theorem putBit_runs {m : Nat} (b : Bool) (c : Control m) (s : DenseStacks m) :
    Program.Executes (putBit b) (c, s)
      (c, Function.update s reverseOutput (b :: s reverseOutput)) 1 :=
  .atom _ _

/-- Stage the normalized row in reverse, without changing either of the
external Boolean ports. The coefficient stack is initially in reverse order. -/
private theorem emitNormalized_runs {m : Nat} (p : Nat) (hp : p < m + 7)
    (k : Work m) (hc : k ≠ scratch .cursor) (ht : k ≠ scratch .twins)
    (c : Control m) (s : DenseStacks m)
    (hm : c.mark = !((s (.inr k)).all fun x => x.val == 0)) :
    ∃ t n, Program.Executes (emitNormalized p k) (c, s) t n ∧
      n ≤ (2 * (m + 7) + 25) * (s (.inr k)).length +
        3 * ((s (.inr (scratch .cursor))).length +
          (s (.inr (scratch .twins))).length) + 4 * (m + 7) + 26 ∧
      t.1.ok = c.ok ∧ t.2 input = s input ∧ t.2 output = s output ∧
      t.2 reverseOutput = (encodeRow (normalizeRow p c.rhs.val
        ((s (.inr k)).reverse.map Fin.val))).reverse ++ s reverseOutput := by
  have ha : (((s (.inr k)).reverse.map Fin.val).all (· == 0)) = !c.mark := by
    simp [hm, Function.comp_def]
  have hpin : (input : Register m) ≠ reverseOutput := bit_register_ne (by decide)
  have hpout : (output : Register m) ≠ reverseOutput := bit_register_ne (by decide)
  cases hmark : c.mark
  · let s₁ := Function.update s reverseOutput (false :: s reverseOutput)
    let bad := !(c.rhs.val == 0)
    let s₂ := Function.update s₁ reverseOutput (bad :: s₁ reverseOutput)
    have hr₀ := putBit_runs false c s
    have hr₁ : Program.Executes
        (.ite (fun x : Control m => x.rhs.val == 0) (putBit false) (putBit true))
        (c, s₁) (c, s₂) 2 := by
      cases h : c.rhs.val == 0
      · have hb : bad = true := by rw [show bad = !(c.rhs.val == 0) from rfl, h]; rfl
        exact .no h (by simpa only [s₂, hb] using putBit_runs true c s₁)
      · have hb : bad = false := by rw [show bad = !(c.rhs.val == 0) from rfl, h]; rfl
        exact .yes h (by simpa only [s₂, hb] using putBit_runs false c s₁)
    refine ⟨(c, s₂), 4, .no hmark (.seq hr₀ hr₁), by omega, rfl, ?_, ?_, ?_⟩
    · simp only [s₂, s₁, Function.update_of_ne hpin]
    · simp only [s₂, s₁, Function.update_of_ne hpout]
    · have hzero : (((s (.inr k)).reverse.map Fin.val).all (· == 0)) = true := by
        rw [ha, hmark]
        rfl
      rw [normalizeRow, hzero]
      cases hh : c.rhs.val == 0 <;>
        simp [s₂, s₁, hh, encodeRow, bad]
  · let s₁ := Function.update s reverseOutput (true :: s reverseOutput)
    let s₂ := Function.update s₁ reverseOutput
      ((TimeModelSpec.unary p).reverse ++ s₁ reverseOutput)
    let s₃ := Function.update s₂ reverseOutput
      ((TimeModelSpec.unary c.rhs.val).reverse ++ s₂ reverseOutput)
    let s₄ := Function.update (Function.update
      (Function.update s₃ (.inr k) (s₃ (.inr k)).reverse)
        (.inr (scratch .twins)) []) (.inr (scratch .cursor)) []
    let c₄ := {c with top := none}
    have hr₁ := putBit_runs true c s
    have hprime : (cell p : Cell m).val = p := Nat.mod_eq_of_lt hp
    obtain ⟨n₂, hr₂, hn₂⟩ := emitSmall_runs (fun _ => cell p) c s₁
    obtain ⟨n₃, hr₃, hn₃⟩ := emitSmall_runs (·.rhs) c s₂
    have hr₂' : Program.Executes (emitSmall fun _ => cell p) (c, s₁) (c, s₂) n₂ := by
      simpa only [hprime] using hr₂
    have hr₄ := restoreOrder_executes k hc ht (c, s₃)
    obtain ⟨c₅, n₅, hr₅, hok, hn₅⟩ := emitCoefficients_runs k c₄ s₄
    let s₅ := Function.update (Function.update s₄ reverseOutput
        (((s₄ (.inr k)).flatMap (fun a => TimeModelSpec.unary a.val)).reverse ++
          s₄ reverseOutput)) (.inr k) []
    have hcount : (s₄ (.inr k)).length = (s (.inr k)).length := by
      simp [s₄, s₃, s₂, s₁, hc, ht]
    have hrun : Program.Executes (emitNormalized p k) (c, s) (c₅, s₅) _ :=
      Program.Executes.yes hmark
      (.seq hr₁ (.seq hr₂' (.seq hr₃ (.seq hr₄
        (.seq hr₅ (.atom (.load id) (c₅, s₅)))))))
    refine ⟨(c₅, s₅), _, hrun, ?_, hok, ?_, ?_, ?_⟩
    · have hs₃ (l : Work m) : s₃ (.inr l) = s (.inr l) := by simp [s₃, s₂, s₁]
      change 1 + (n₂ + (n₃ + ((19 * (s₃ (.inr k)).length +
        3 * (s₃ (.inr (scratch .cursor))).length +
        3 * (s₃ (.inr (scratch .twins))).length + 16) + (n₅ + 1)))) + 1 ≤ _
      rw [hcount] at hn₅
      simp only [hs₃, Nat.mul_add, Nat.add_mul, Nat.add_assoc] at hn₅ ⊢
      omega
    · simp [s₅, s₄, s₃, s₂, s₁, hpin]
    · simp [s₅, s₄, s₃, s₂, s₁, hpout]
    · have hnonzero : (((s (.inr k)).reverse.map Fin.val).all (· == 0)) = false := by
        rw [ha, hmark]
        rfl
      rw [normalizeRow, hnonzero]
      simp [s₅, s₄, s₃, s₂, s₁, encodeRow,
        hc, ht, List.append_assoc]
      rw [← List.map_reverse, List.flatMap_map]

/-- A parsed payload consumes only its own fields and stages its result in
reverse. A reader failure is signaled in control, even on a partial field. -/
private def PayloadResult {m : Nat} (reader : Reader Word) (s t : State m) : Prop :=
  (t.2 input).length ≤ (s.2 input).length ∧
  t.1.ok = (s.1.ok && (reader (s.2 input)).isSome) ∧
  t.2 output = s.2 output ∧
  ∀ out tail, reader (s.2 input) = some (out, tail) → s.1.ok = true →
    t.2 input = tail ∧ t.2 reverseOutput = out.reverse ++ s.2 reverseOutput

private def constantPayload : Reader Word := fun w => do
  let (bad, rest) ← readBit w
  pure ([false, bad], rest)

/-- The flag branch has bounded cost on every input. The missing second
bit sets rejection, so its staged bits cannot be committed. -/
private theorem pullConstant_runs {m : Nat} (c : Control m) (s : DenseStacks m)
    (hbit : c.bit ≠ some true) :
    ∃ t, Program.Executes pullConstant (c, s) t 9 ∧
      PayloadResult (fun w => if c.bit == some false then constantPayload w else none)
        (c, s) t := by
  let c₀ := {c with ok := c.ok && c.bit == some false}
  let c₁ := {c₀ with bit := (s input).head?}
  let c₂ := {c₁ with ok := c₁.ok && c₁.bit.isSome}
  let s₁ := Function.update s input (s input).tail
  let s₂ := Function.update s₁ reverseOutput (false :: s₁ reverseOutput)
  let bad := c₂.bit == some true
  let s₃ := Function.update s₂ reverseOutput (bad :: s₂ reverseOutput)
  have hr₀ := require_runs (fun s => s.bit == some false) c s
  have hr₁ := getBit_runs c₀ s
  have hr₂ := require_runs (·.bit.isSome) c₁ s₁
  have hr₃ := putBit_runs false c₂ s₁
  have hr₄ : Program.Executes (.ite (fun s : Control m => s.bit == some true)
      (putBit true) (putBit false)) (c₂, s₂) (c₂, s₃) 2 := by
    cases h : bad
    · exact .no h (by simpa only [s₃, h] using putBit_runs false c₂ s₂)
    · exact .yes h (by simpa only [s₃, h] using putBit_runs true c₂ s₂)
  refine ⟨(c₂, s₃), .seq hr₀ (.seq hr₁ (.seq hr₂ (.seq hr₃ (.seq hr₄ (.atom _ _))))), ?_⟩
  have hio : (input : Register m) ≠ reverseOutput := bit_register_ne (by decide)
  have hoi : (output : Register m) ≠ input := bit_register_ne (by decide)
  have hoo : (output : Register m) ≠ reverseOutput := bit_register_ne (by decide)
  have hri : (reverseOutput : Register m) ≠ input := hio.symm
  have htail : s₃ input = (s input).tail := by
    simp only [s₃, s₂, s₁, Function.update_of_ne hio, Function.update_self]
  have hstage : s₃ reverseOutput = bad :: false :: s reverseOutput := by
    simp only [s₃, s₂, s₁, Function.update_self, Function.update_of_ne hri]
  refine ⟨by
    change (s₃ input).length ≤ (s input).length
    rw [htail]
    rw [List.length_tail]
    exact Nat.sub_le _ _, ?_, ?_, ?_⟩
  · cases hc : c.bit with
    | none => simp [c₂, c₁, c₀, hc]
    | some b =>
      cases b
      · cases hi : s input <;> simp [c₂, c₁, c₀, hc, hi, constantPayload, readBit]
      · exact (hbit hc).elim
  · simp only [s₃, s₂, s₁, Function.update_of_ne hoo, Function.update_of_ne hoi]
  · intro out tail hread hok
    change (if c.bit == some false then constantPayload (s input) else none) =
      some (out, tail) at hread
    split at hread
    · cases h : s input with
      | nil => simp [h, constantPayload, readBit] at hread
      | cons b bits =>
        simp only [h, constantPayload, readBit, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hread
        obtain ⟨rfl, rfl⟩ := hread
        exact ⟨by simp only [htail, h, List.tail_cons], by
          cases b <;> simp [hstage, bad, c₂, c₁, h]⟩
    · contradiction

private def linearDispatchPayload (m : Nat) (linear : Nat → Reader Word) : Reader Word :=
  fun w => do
    let (p, rest) ← readScalar m w
    if p ∈ allowedPrimes m then linear p rest else none

private theorem pullLinearDispatch_runs {m : Nat} (linear : Nat → Reader Word)
    (s : State m) (bound : Nat)
    (hlinear : ∀ p rest, p ∈ allowedPrimes m → s.1.ok = true →
      TimeModelSpec.readUnary (s.2 input) = some (p, rest) →
      let u : State m := ({s.1 with scalar := cell p, bit := some false},
        Function.update s.2 input rest)
      ∃ t n, Program.Executes (pullLinear m p) u t n ∧ n ≤ bound ∧
        PayloadResult (linear p) u t) :
    ∃ t n, Program.Executes (pullLinearDispatch m) s t n ∧
      n ≤ 4 * (s.2 input).length + bound + (allowedPrimes m).length + 8 ∧
      PayloadResult (linearDispatchPayload m linear) s t := by
  obtain ⟨u, k, hr, hk, hsize, huok, hgood, hframe⟩ :=
    readSmall_onWord m (by omega : m ≤ m + 7) s
  have hov : (output : Register m) ≠ input := bit_register_ne (by decide)
  have hrv : (reverseOutput : Register m) ≠ input := bit_register_ne (by decide)
  let bank := (allowedPrimes m).map fun p => (p, pullLinear m p)
  let sel : Code m := casesSmall (·.scalar) bank reject
  have hbank (p : Nat) :
      (bank.find? (fun (pair : Nat × Code m) => p == pair.1)).map Prod.snd =
        if p ∈ allowedPrimes m then some (pullLinear m p) else none := by
    cases h : (allowedPrimes m).find? (fun a => p == a) with
    | none =>
      have hnot : p ∉ allowedPrimes m := by
        intro hp
        have he := List.find?_eq_none.mp h p hp
        simpa using he
      simp [bank, List.find?_map, Function.comp_def, h, hnot]
    | some q =>
      have hqp : p = q := beq_iff_eq.mp (List.find?_some h)
      subst q
      have hp := List.mem_of_find?_eq_some h
      simp [bank, List.find?_map, Function.comp_def, h, hp]
  cases hok : u.1.ok
  · let passRun : Program.Executes pass u u 1 := .atom _ _
    have htest : Program.Executes (test (·.ok) sel) u u 2 := .no hok passRun
    refine ⟨u, k + 2, .seq hr htest, by omega, hsize, ?_, hframe _ hov, ?_⟩
    · rw [hok] at huok
      cases h : TimeModelSpec.readUnary (s.2 input) with
      | none => simp [linearDispatchPayload, readScalar, h, hok]
      | some a =>
        obtain ⟨p, rest⟩ := a
        by_cases hp : p < m
        · have hsfalse : s.1.ok = false := by simpa [h, hp] using huok.symm
          simp [hok, hsfalse]
        · simp [linearDispatchPayload, readScalar, h, hp, hok]
    · intro out rest hread hsok
      rw [hok] at huok
      have hcontr : s.1.ok && (linearDispatchPayload m linear (s.2 input)).isSome = false := by
        cases h : TimeModelSpec.readUnary (s.2 input) with
        | none => simp [linearDispatchPayload, readScalar, h, hsok]
        | some a =>
          obtain ⟨p, rest⟩ := a
          have hnp : ¬ p < m := by simpa [h, hsok] using huok.symm
          simp [linearDispatchPayload, readScalar, h, hnp, hsok]
      simp [hread, hsok] at hcontr
  · have hparsed : ∃ p rest, TimeModelSpec.readUnary (s.2 input) = some (p, rest) ∧
        p < m ∧ s.1.ok = true := by
      rw [hok] at huok
      cases h : TimeModelSpec.readUnary (s.2 input) with
      | none => simp [h] at huok
      | some a =>
        obtain ⟨p, rest⟩ := a
        simp only [h, Bool.and_eq_true, decide_eq_true_eq, eq_comm (a := true)] at huok
        exact ⟨p, rest, rfl, huok.2, huok.1⟩
    obtain ⟨p, rest, hp, hlt, hsok⟩ := hparsed
    have hu : u = ({s.1 with scalar := cell p, bit := some false},
        Function.update s.2 input rest) := hgood p rest hp hsok hlt
    have hval : u.1.scalar.val = p := by
      rw [hu]
      exact Nat.mod_eq_of_lt (by omega)
    have hdecode : linearDispatchPayload m linear (s.2 input) =
        if p ∈ allowedPrimes m then linear p rest else none := by
      simp [linearDispatchPayload, readScalar, hp, hlt]
    by_cases hmem : p ∈ allowedPrimes m
    · obtain ⟨t, n, hbody, hn, hin, hb, hout, hstep⟩ := hlinear p rest hmem hsok hp
      rw [← hu] at hbody hin hb hout hstep
      have hsel : Program.Executes
          ((bank.find? (fun pair => u.1.scalar.val == pair.1)).map Prod.snd |>.getD reject)
          u t n := by
        rw [hval, hbank, if_pos hmem]
        exact hbody
      obtain ⟨j, hj, hrun⟩ := casesSmall_runs (·.scalar) bank reject hsel
      have htest : Program.Executes (test (·.ok) sel) u t ((n + j) + 1) := .yes hok hrun
      have hj' : j ≤ (allowedPrimes m).length := by simpa [bank] using hj
      have huinput : u.2 input = rest := by simp [hu]
      rw [huinput, hok, Bool.true_and] at hb
      refine ⟨t, k + ((n + j) + 1), .seq hr htest, by omega,
        hin.trans hsize, ?_, hout.trans (hframe _ hov), ?_⟩
      · rw [hdecode, if_pos hmem, hsok, Bool.true_and]
        exact hb
      · intro out tail houtread _
        rw [hdecode, if_pos hmem] at houtread
        obtain ⟨htail, hrev⟩ := hstep out tail (by rwa [huinput]) hok
        exact ⟨htail, hrev.trans (by rw [hframe _ hrv])⟩
    · let t : State m := ({u.1 with ok := false}, u.2)
      have hsel : Program.Executes
          ((bank.find? (fun pair => u.1.scalar.val == pair.1)).map Prod.snd |>.getD reject)
          u t 1 := by
        rw [hval, hbank, if_neg hmem]
        exact .atom _ _
      obtain ⟨j, hj, hrun⟩ := casesSmall_runs (·.scalar) bank reject hsel
      have htest : Program.Executes (test (·.ok) sel) u t ((1 + j) + 1) := .yes hok hrun
      have hj' : j ≤ (allowedPrimes m).length := by simpa [bank] using hj
      refine ⟨t, k + ((1 + j) + 1), .seq hr htest, by omega,
        hsize, by simp [t, hdecode, hmem], hframe _ hov, ?_⟩
      intro out tail hread _
      rw [hdecode, if_neg hmem] at hread
      contradiction

private def pullCodePayload (m : Nat) (linear : Nat → Reader Word) : Reader Word
  | [] => none
  | false :: w => constantPayload w
  | true :: w => linearDispatchPayload m linear w

/-- Complete equation flag decoding and prime dispatch, conditional only on
the machine run for the selected prime's linear body. -/
private theorem pullCode_runs {m : Nat} (linear : Nat → Reader Word) (s : State m) (bound : Nat)
    (hlinear : ∀ w p rest, s.2 input = true :: w → p ∈ allowedPrimes m → s.1.ok = true →
      TimeModelSpec.readUnary w = some (p, rest) →
      let u : State m := ({s.1 with scalar := cell p, bit := some false},
        Function.update s.2 input rest)
      ∃ t n, Program.Executes (pullLinear m p) u t n ∧ n ≤ bound ∧
        PayloadResult (linear p) u t) :
    ∃ t n, Program.Executes (pullCode m) s t n ∧
      n ≤ 4 * (s.2 input).length + bound + (allowedPrimes m).length + 12 ∧
      PayloadResult (pullCodePayload m linear) s t := by
  rcases s with ⟨c, s⟩
  let u : State m := ({c with bit := (s input).head?}, Function.update s input (s input).tail)
  have hget : Program.Executes getBit (c, s) u 1 := getBit_runs c s
  have huin : u.2 input = (s input).tail := by
    change Function.update s input (s input).tail input = _
    exact Function.update_self _ _ _
  have hui : (u.2 input).length ≤ (s input).length := by
    rw [huin, List.length_tail]
    exact Nat.sub_le _ _
  have hov : (output : Register m) ≠ input := bit_register_ne (by decide)
  have hrv : (reverseOutput : Register m) ≠ input := bit_register_ne (by decide)
  have huo : u.2 output = s output := by simp [u, Function.update_of_ne hov]
  have hur : u.2 reverseOutput = s reverseOutput := by simp [u, Function.update_of_ne hrv]
  cases h : s input with
  | nil =>
    have hbit : u.1.bit = none := by simp [u, h]
    have hif : (u.1.bit == some true) = false := by simp [hbit]
    obtain ⟨t, hr, hin, hok, hout, _⟩ :=
      pullConstant_runs u.1 u.2 (by simp [hbit])
    refine ⟨t, 12, .seq hget (.seq (.no hif hr) (.atom _ _)), by omega,
      hin.trans hui, ?_, hout.trans huo, ?_⟩
    · simpa [hbit, pullCodePayload, h] using hok
    · simp [pullCodePayload, h]
  | cons b w =>
    have hb : u.1.bit = some b := by simp [u, h]
    have hw : u.2 input = w := by simp [huin, h]
    cases b
    · have hif : (u.1.bit == some true) = false := by simp [hb]
      obtain ⟨t, hr, hin, hok, hout, hrest⟩ :=
        pullConstant_runs u.1 u.2 (by simp [hb])
      refine ⟨t, 12, .seq hget (.seq (.no hif hr) (.atom _ _)), by omega,
        hin.trans hui, ?_, hout.trans huo, ?_⟩
      · simpa [pullCodePayload, h, hb, hw, u] using hok
      · intro out tail hread hc
        change pullCodePayload m linear (s input) = _ at hread
        rw [h] at hread
        obtain ⟨hread', hstage⟩ := hrest out tail (by simpa [hb, hw, pullCodePayload] using hread) hc
        exact ⟨hread', by rwa [hur] at hstage⟩
    · have hif : (u.1.bit == some true) = true := by simp [hb]
      have hbody : ∀ p rest, p ∈ allowedPrimes m → u.1.ok = true →
          TimeModelSpec.readUnary (u.2 input) = some (p, rest) →
          let v : State m := ({u.1 with scalar := cell p, bit := some false},
            Function.update u.2 input rest)
          ∃ t n, Program.Executes (pullLinear m p) v t n ∧ n ≤ bound ∧
            PayloadResult (linear p) v t := by
        intro p rest hp hc hread
        rw [hw] at hread
        simpa only [u, Function.update_idem] using hlinear w p rest h hp hc hread
      obtain ⟨t, n, hr, hn, hin, hok, hout, hrest⟩ :=
        pullLinearDispatch_runs linear u bound hbody
      refine ⟨t, 1 + (n + 1 + 1), .seq hget (.seq (.yes hif hr) (.atom _ _)),
        ?_, hin.trans hui, ?_, hout.trans huo, ?_⟩
      · change 1 + (n + 1 + 1) ≤ 4 * (s input).length + bound +
          (allowedPrimes m).length + 12
        omega
      · simpa [pullCodePayload, h, hw, u] using hok
      · intro out tail hread hc
        change pullCodePayload m linear (s input) = _ at hread
        rw [h] at hread
        obtain ⟨hread', hstage⟩ := hrest out tail (by simpa [hw, pullCodePayload] using hread) hc
        exact ⟨hread', by rwa [hur] at hstage⟩

private def pullLinearPayload (tables : List ScalarTable) (shape : Shape) (ins : List Nat)
    (M : Matrices) (p : Nat) : Reader Word := fun w => do
  let block ← shape.find? fun (q, _) => p == q
  let (rhs, tail) ← readScalar p w
  let (coeff, next) ← TimeModelSpec.readList (readScalar p) block.2 tail
  if coeff.all (· == 0) then none else do
    let out ← pullRowNumeric tables shape ins M (.linear p rhs coeff)
    pure (encodeRow out, next)

private theorem dictionary_none_of_not_allowed {m p : Nat} (hp : p ∉ allowedPrimes m) :
    dictionary (dictionaries m) p = none := by
  cases h : dictionary (dictionaries m) p with
  | none => rfl
  | some T =>
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have hval : q.val = p := beq_iff_eq.mp
      (List.find?_some (p := fun row : ScalarTable => row.prime == p) h)
    exact (hp (hval ▸ q.property)).elim

private theorem pullLinearPayload_missing {m p : Nat} (hp : p ∉ allowedPrimes m)
    (shape : Shape) (ins : List Nat) (M : Matrices) (w : Word) :
    pullLinearPayload (dictionaries m) shape ins M p w = none := by
  unfold pullLinearPayload
  set b := shape.find? _
  cases hb : b with
  | none => rfl
  | some pair =>
    cases hr : readScalar p w with
    | none => simp [hr]
    | some s =>
      obtain ⟨rhs, tail⟩ := s
      cases hc : TimeModelSpec.readList (readScalar p) pair.2 tail with
      | none => simp [hr, hc]
      | some s =>
        obtain ⟨coeff, next⟩ := s
        cases hz : coeff.all (· == 0) <;>
          simp [hr, hc, hz, pullRowNumeric, dictionary_none_of_not_allowed hp]

/-- The machine row parser uses the same scalar row codec as the word
reference, including rejection of the all-zero claimed linear row. -/
private theorem pullCodePayload_eq (m : Nat) (shape : Shape) (ins : List Nat)
    (M : Matrices) (w : Word) :
    pullCodePayload m (pullLinearPayload (dictionaries m) shape ins M) w =
      (do
        let (r, tail) ← readRow shape w
        let out ← pullRowNumeric (dictionaries m) shape ins M r
        pure (encodeRow out, tail)) := by
  cases w with
  | nil => rfl
  | cons b w =>
    cases b
    · cases w with
      | nil => rfl
      | cons b w => cases b <;> rfl
    · change linearDispatchPayload m (pullLinearPayload (dictionaries m) shape ins M) w = _
      cases h : TimeModelSpec.readUnary w with
      | none =>
        have hr : readScalar m w = none := by simp [readScalar, h]
        simp [linearDispatchPayload, hr, readRow, h]
      | some s =>
        obtain ⟨p, rest⟩ := s
        have he :
            (do
              let (r, tail) ← readRow shape (true :: w)
              let out ← pullRowNumeric (dictionaries m) shape ins M r
              pure (encodeRow out, tail)) =
              pullLinearPayload (dictionaries m) shape ins M p rest := by
          unfold pullLinearPayload
          cases hb : shape.find? (fun (q, _) => p == q) with
          | none => simp [readRow, h, hb]
          | some entry =>
            cases hr : readScalar p rest with
            | none => simp [readRow, h, hb, hr]
            | some s =>
              obtain ⟨rhs, tail⟩ := s
              cases hc : TimeModelSpec.readList (readScalar p) entry.2 tail with
              | none => simp [readRow, h, hb, hr, hc]
              | some s =>
                obtain ⟨coeff, next⟩ := s
                simp only [readRow, h, hb, hr, hc, Option.bind_eq_bind,
                  Option.bind_some, Option.pure_def]
                split <;> simp
        rw [he]
        by_cases hp : p ∈ allowedPrimes m
        · have hlt := (allowedPrime_spec.mp hp).1
          have hr : readScalar m w = some (p, rest) := by simp [readScalar, h, hlt]
          simp [linearDispatchPayload, hr, hp]
        · have hnone := pullLinearPayload_missing hp shape ins M rest
          by_cases hlt : p < m
          · have hr : readScalar m w = some (p, rest) := by simp [readScalar, h, hlt]
            simp [linearDispatchPayload, hr, hp, hnone]
          · have hr : readScalar m w = none := by simp [readScalar, h, hlt]
            simp [linearDispatchPayload, hr, hnone]

private theorem field_kind_ne {m p q : Nat} {k l : FieldStack} (h : k ≠ l) :
    (field p k : Work m) ≠ field q l := by
  intro he
  exact h (congrArg Prod.snd (Sum.inr.inj he))

private theorem field_prime_ne {m p q : Nat} {k l : FieldStack}
    (hp : p < m + 7) (hq : q < m + 7) (h : p ≠ q) :
    (field p k : Work m) ≠ field q l := by
  intro he
  have hv := congrArg (fun x : Cell m × FieldStack => x.1.val) (Sum.inr.inj he)
  change p % (m + 7) = q % (m + 7) at hv
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at hv
  exact h hv

private def markedBank {m : Nat} (s : State m) (p : Nat) : Bool :=
  !(workContents s (field p .present)).isEmpty

private def sameOtherBanks {m : Nat} (k : FieldStack) (s t : State m) : Prop :=
  ∀ p l, l ≠ k → workContents t (field p l) = workContents s (field p l)

private theorem markedBank_eq_iff {m : Nat} {s t : State m} {p : Nat} {k : FieldStack}
    (hframe : sameOtherBanks k s t) (hne : FieldStack.present ≠ k) :
    markedBank s p = true ↔ workContents t (field p .present) ≠ [] := by
  rw [hframe p .present hne]
  cases he : workContents s (field p .present) <;> simp [markedBank, he]

private theorem allowedPrimes_nodup (m : Nat) : (allowedPrimes m).Nodup := by
  unfold allowedPrimes
  exact List.Nodup.filter _ List.nodup_range

/-- Read the unary width of each listed prime, including listed primes
of output height zero. The width loop skips every absent bank. -/
private theorem readWidthBanks_executes {m : Nat} (s : State m) (B : Nat)
    (hsize : ∀ k, (s.2 k).length ≤ B) :
    let read := readBy (readPresentBank (markedBank s) (fun _ => TimeModelSpec.readUnary))
      (allowedPrimes m) (s.2 input)
    ∃ t n, Program.Executes (banks m fun p => readCount (field p .width)) s t n ∧
      n ≤ visitCost (fun x => 6 * x + 7) (allowedPrimes m).length B ∧
      sameOtherBanks .width s t ∧ (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && read.isSome) ∧
      (∀ xs tail, read = some (xs, tail) → s.1.ok = true →
        t.2 input = tail ∧ bankDataMatches (fun p a d =>
          p ∈ allowedPrimes m → workContents d (field p .width) = List.replicate a 0)
          t (allowedPrimes m) xs) := by
  let stored (p a : Nat) (d : State m) := p ∈ allowedPrimes m →
    workContents d (field p .width) = List.replicate a 0
  let reading : Nat → Reader Nat := fun _ => TimeModelSpec.readUnary
  have hstep : ∀ p ∈ allowedPrimes m, ∀ (d : State m) C, sameOtherBanks .width s d →
      (∀ k, (d.2 k).length ≤ C) → d.1.ok = true →
      ∃ t n, Program.Executes (readCount (field p .width)) d t n ∧ n ≤ 6 * C + 7 ∧
        sameOtherBanks .width s t ∧ (t.2 input).length ≤ (d.2 input).length ∧
        t.1.ok = (reading p (d.2 input)).isSome ∧
        (∀ x tail, reading p (d.2 input) = some (x, tail) → t.2 input = tail ∧ stored p x t) ∧
        (∀ q x, q ≠ p → stored q x d → stored q x t) := by
    intro p hp d C hf hd hok
    let dest : Work m := field p .width
    obtain ⟨t, n, hn, hcost, hsize', hok', hx, hframe⟩ := readCount_onWord dest d
    have hi := hd input
    have hdst := hd (.inr dest)
    refine ⟨t, n, hn, by omega, ?_, by omega, ?_, ?_, ?_⟩
    · intro q k hk
      exact (hframe (.inr (field q k)) (by simp [input])
        (Sum.inr_injective.ne (field_kind_ne hk))).trans (hf q k hk)
    · simpa [hok] using hok'
    · intro value tail hv
      rw [hx value tail hv]
      constructor
      · have hne : (input : Register m) ≠ .inr dest := by simp [input]
        change Function.update (Function.update d.2 input tail) (.inr dest)
          (List.replicate value 0) input = tail
        rw [Function.update_of_ne hne, Function.update_self]
      · intro _
        exact Function.update_self _ _ _
    · intro q x hqp hq hqmem
      have hq' : q < m + 7 := (allowedPrime_spec.mp hqmem).1.trans (by omega)
      have hp' : p < m + 7 := (allowedPrime_spec.mp hp).1.trans (by omega)
      exact (hframe (.inr (field q .width)) (by simp [input])
        (Sum.inr_injective.ne (field_prime_ne hq' hp' hqp))).trans (hq hqmem)
  obtain ⟨t, n, he, hn, hf, htin, htOk, htGood, _⟩ :=
    visitBankReaders_executes (allowedPrimes m) (allowedPrimes_nodup m) (markedBank s) reading
      (fun p => readCount (field p .width)) stored (fun x => 6 * x + 7) (sameOtherBanks .width s)
      (fun _ _ h => h) (fun _ _ _ h => markedBank_eq_iff h (by decide))
      (fun _ _ _ _ h => h) hstep s B (fun _ _ _ => rfl) hsize
  exact ⟨t, n, he, hn, hf, htin, htOk, htGood⟩

private def bankRectangleReader {m : Nat} (s : State m) (p : Nat) : Reader Block :=
  TimeModelSpec.readList (readDenseRow p (workContents s (field p .width)).length)
    (workContents s (field p .height)).length

private def bankRectangleCost (B : Nat) : Nat := 3 * B + 2 + rectangleCost B

/-- Read every present matrix block in dictionary order. Each materialized
bank contains its own rows, in input order with the offset first. -/
private theorem readMatrixBanks_executes {m : Nat} (s : State m) (B : Nat)
    (hsize : ∀ k, (s.2 k).length ≤ B) :
    let read := readBy (readPresentBank (markedBank s) (bankRectangleReader s))
      (allowedPrimes m) (s.2 input)
    ∃ t n, Program.Executes (banks m readBankRectangle) s t n ∧
      n ≤ visitCost bankRectangleCost (allowedPrimes m).length B ∧
      sameOtherBanks .matrix s t ∧ (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && read.isSome) ∧
      (∀ xs tail, read = some (xs, tail) → s.1.ok = true →
        t.2 input = tail ∧ bankDataMatches (fun p rows d =>
          p ∈ allowedPrimes m → workContents d (field p .matrix) = rows.flatMap rowCells)
          t (allowedPrimes m) xs) := by
  let stored (p : Nat) (rows : Block) (d : State m) := p ∈ allowedPrimes m →
    workContents d (field p .matrix) = rows.flatMap rowCells
  have hstep : ∀ p ∈ allowedPrimes m, ∀ (d : State m) C, sameOtherBanks .matrix s d →
      (∀ k, (d.2 k).length ≤ C) → d.1.ok = true →
      ∃ t n, Program.Executes (readBankRectangle p) d t n ∧ n ≤ bankRectangleCost C ∧
        sameOtherBanks .matrix s t ∧ (t.2 input).length ≤ (d.2 input).length ∧
        t.1.ok = (bankRectangleReader s p (d.2 input)).isSome ∧
        (∀ x tail, bankRectangleReader s p (d.2 input) = some (x, tail) → t.2 input = tail ∧
          stored p x t) ∧ (∀ q x, q ≠ p → stored q x d → stored q x t) := by
    intro p hp d C hf hd hok
    let dest : Work m := field p .matrix
    let u := clearedWork dest d
    let c := 3 * (workContents d dest).length + 2
    have hclear : Program.Executes (clearWork dest) d u c := clearWork_executes dest d
    have huIn : u.2 input = d.2 input := by simp [u, clearedWork, input]
    have huNil : workContents u dest = [] := Function.update_self _ _ _
    have huFrame (key : Work m) (hk : key ≠ dest) : workContents u key = workContents d key :=
      Function.update_of_ne (Sum.inr_injective.ne hk) _ _
    have huSize (k : Register m) : (u.2 k).length ≤ C := by
      by_cases he : k = .inr dest
      · subst k
        simp [u, clearedWork]
      · change (Function.update d.2 (.inr dest) [] k).length ≤ C
        rw [Function.update_of_ne he]
        exact hd k
    have huHeight : workContents u (field p .height) = workContents s (field p .height) :=
      (huFrame _ (field_kind_ne (by decide))).trans (hf p .height (by decide))
    have huWidth : workContents u (field p .width) = workContents s (field p .width) :=
      (huFrame _ (field_kind_ne (by decide))).trans (hf p .width (by decide))
    have hp' : p < m + 7 := (allowedPrime_spec.mp hp).1.trans (by omega)
    obtain ⟨t, n, he, hn, htIn, htOk, htGood, htFrame⟩ :=
      readRectangle_executes p hp'.le u C huSize
    change t.1.ok = (d.1.ok && (bankRectangleReader u p (u.2 input)).isSome) at htOk
    have hr : bankRectangleReader u p = bankRectangleReader s p := by
      simp only [bankRectangleReader, huHeight, huWidth]
    change ∀ rows tail, bankRectangleReader u p (u.2 input) = some (rows, tail) →
      u.1.ok = true → t.2 input = tail ∧ workContents t dest =
        (workContents u dest).reverse ++ rows.flatMap rowCells at htGood
    rw [hr, huIn] at htOk htGood
    refine ⟨t, c + n, .seq hclear he, ?_, ?_, htIn.trans (le_of_eq (congrArg List.length huIn)), ?_, ?_, ?_⟩
    · have hdst : (workContents d dest).length ≤ C := hd (.inr dest)
      dsimp only [c, bankRectangleCost]
      omega
    · intro q k hk
      have hne : (field q k : Work m) ≠ dest := field_kind_ne hk
      exact (htFrame _ hne (by simp [field, scratch]) (by simp [field, scratch])
        (by simp [field, scratch]) (by simp [field, scratch])).trans
        ((huFrame _ hne).trans (hf q k hk))
    · simpa [hok] using htOk
    · intro rows tail h
      obtain ⟨hin, hm⟩ := htGood rows tail h hok
      exact ⟨hin, fun _ => by simpa [huNil] using hm⟩
    · intro q rows hqp hq hqmem
      have hq' : q < m + 7 := (allowedPrime_spec.mp hqmem).1.trans (by omega)
      have hne : (field q .matrix : Work m) ≠ dest := field_prime_ne hq' hp' hqp
      exact (htFrame _ hne (by simp [field, scratch]) (by simp [field, scratch])
        (by simp [field, scratch]) (by simp [field, scratch])).trans
        ((huFrame _ hne).trans (hq hqmem))
  obtain ⟨t, n, he, hn, hf, htin, htOk, htGood, _⟩ :=
    visitBankReaders_executes (allowedPrimes m) (allowedPrimes_nodup m) (markedBank s)
      (bankRectangleReader s) readBankRectangle stored bankRectangleCost (sameOtherBanks .matrix s)
      (fun _ _ h => h) (fun _ _ _ h => markedBank_eq_iff h (by decide))
      (fun _ _ _ _ h => h) hstep s B (fun _ _ _ => rfl) hsize
  exact ⟨t, n, he, hn, hf, htin, htOk, htGood⟩

private def readHeaderEntry (m prev : Nat) : Reader (Nat × Nat) := fun w => do
  let (p, next) ← TimeModelSpec.readUnary w
  if prev < p ∧ p ∈ allowedPrimes m then
    let (height, tail) ← TimeModelSpec.readUnary next
    pure ((p, height), tail)
  else none

private theorem readHeaderEntry_facts {m prev p height : Nat} {w tail : Word}
    (h : readHeaderEntry m prev w = some ((p, height), tail)) :
    prev < p ∧ p ∈ allowedPrimes m ∧ tail.length ≤ w.length := by
  cases hu : TimeModelSpec.readUnary w with
  | none => simp [readHeaderEntry, hu] at h
  | some qnext =>
    obtain ⟨q, next⟩ := qnext
    by_cases hq : prev < q ∧ q ∈ allowedPrimes m
    · cases hn : TimeModelSpec.readUnary next with
      | none => simp [readHeaderEntry, hu, hq, hn] at h
      | some nt =>
        obtain ⟨n, rest⟩ := nt
        simp [readHeaderEntry, hu, hq, hn] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        have hu' := readUnary_length hu
        have hn' := readUnary_length hn
        exact ⟨hq.1, hq.2, by omega⟩
    · simp [readHeaderEntry, hu, hq] at h

private theorem present_ne_height {m : Nat} (p q : Nat) :
    (field p .present : Work m) ≠ field q .height := by
  intro e
  have e' := congrArg Prod.snd (Sum.inr.inj e)
  contradiction

private theorem field_ne_of_prime_ne {m p q : Nat} {f g : FieldStack}
    (hp : p < m) (hq : q < m) (hne : p ≠ q) :
    (field p f : Work m) ≠ field q g := by
  intro e
  have he := congrArg (fun a : Cell m × FieldStack => a.1.val) (Sum.inr.inj e)
  simp only [field, cell, Nat.mod_eq_of_lt (show p < m + 7 by omega),
    Nat.mod_eq_of_lt (show q < m + 7 by omega)] at he
  exact hne he

private theorem header_cases_find {m q : Nat} :
    (((allowedPrimes m).map (fun p => (p, @readHeaderCase m p))).find? fun i => q == i.1) =
      if q ∈ allowedPrimes m then some (q, @readHeaderCase m q) else none := by
  generalize allowedPrimes m = ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    by_cases e : q = p
    · subst p
      simp
    · have he : (q == p) = false := by simpa using e
      simpa only [List.map_cons, List.find?_cons, Prod.fst, he, List.mem_cons, e, false_or] using ih

private theorem readHeaderCase_onWord {m : Nat} (p : Nat) (s : State m) (B : Nat)
    (hB : ∀ k, (s.2 k).length ≤ B) :
    ∃ t l, Program.Executes (readHeaderCase p) s t l ∧ l ≤ 6 * B + 8 ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && (TimeModelSpec.readUnary (s.2 input)).isSome) ∧
      workContents t (field p .present) =
        0 :: workContents s (field p .present) ∧
      (∀ n rest, TimeModelSpec.readUnary (s.2 input) = some (n, rest) →
        t.2 input = rest ∧ t.1.prev = s.1.prev ∧ t.1.tag = s.1.tag ∧
          workContents t (field p .height) = List.replicate n 0) ∧
      (∀ k, k ≠ input → k ≠ .inr (field p .present) → k ≠ .inr (field p .height) →
        t.2 k = s.2 k) ∧
      ∀ k, (t.2 k).length ≤ B + 1 := by
  let s' : State m := (s.1, Function.update s.2 (.inr (field p .present))
    (0 :: workContents s (field p .present)))
  have hhp : (Sum.inr (field p .height) : Register m) ≠ .inr (field p .present) :=
    Sum.inr_injective.ne (present_ne_height p p).symm
  have hinput : s'.2 input = s.2 input := by simp [s']
  have hp : workContents s' (field p .present) = 0 :: workContents s (field p .present) := by
    simp [s', workContents]
  have hh : workContents s' (field p .height) = workContents s (field p .height) := by
    simp only [s', workContents, Function.update_of_ne hhp]
  have ht : Program.Executes (tick (field p .present)) s s' 1 := Program.Executes.atom _ _
  obtain ⟨t, l, he, hl, hsize, hok, hgood, hframe⟩ := readCount_onWord (field p .height) s'
  simp only [hinput, hh] at hl hsize hok hgood
  refine ⟨t, 1 + l, .seq ht he, ?_, by omega, hok, ?_, ?_, ?_, ?_⟩
  · have hi := hB input
    have hh : (workContents s (field p .height)).length ≤ B := hB (.inr (field p .height))
    omega
  · exact (hframe _ (by simp [input]) hhp.symm).trans hp
  · intro n rest hr
    rw [hgood n rest hr]
    simp [s', workContents, Function.update_of_ne (by simp [input] :
      (input : Register m) ≠ .inr (field p .height))]
  · intro k hki hkp hkh
    exact (hframe k hki hkh).trans (Function.update_of_ne hkp ..)
  · intro k
    by_cases hki : k = input
    · subst k
      exact Nat.le_trans (by omega : (t.2 input).length ≤ (s.2 input).length)
        ((hB input).trans (Nat.le_succ _))
    by_cases hkp : k = .inr (field p .present)
    · subst k
      rw [hframe _ hki hhp.symm]
      change (workContents s' (field p .present)).length ≤ B + 1
      rw [hp]
      exact Nat.succ_le_succ (hB (.inr (field p .present)))
    by_cases hkh : k = .inr (field p .height)
    · subst k
      exact Nat.le_trans (by omega : (t.2 (.inr (field p .height))).length ≤ (s.2 input).length)
        ((hB input).trans (Nat.le_succ _))
    rw [hframe _ hki hkh, show s'.2 k = s.2 k from Function.update_of_ne hkp ..]
    exact (hB k).trans (Nat.le_succ _)

private def readHeaderPrimeEntry (m prev : Nat) : Reader Nat := fun w => do
  let (p, next) ← TimeModelSpec.readUnary w
  if prev < p ∧ p < m then some (p, next) else none

private theorem readHeaderEntry_eq (m prev : Nat) (w : Word) :
    readHeaderEntry m prev w = (do
      let (p, next) ← readHeaderPrimeEntry m prev w
      if p ∈ allowedPrimes m then
        let (height, tail) ← TimeModelSpec.readUnary next
        pure ((p, height), tail)
      else none) := by
  cases hword : TimeModelSpec.readUnary w with
  | none => simp [readHeaderEntry, readHeaderPrimeEntry, hword]
  | some pn =>
    obtain ⟨p, next⟩ := pn
    by_cases hp : p ∈ allowedPrimes m
    · have hm := (allowedPrime_spec.mp hp).1
      by_cases he : prev < p <;> simp [readHeaderEntry, readHeaderPrimeEntry, hword, hp, hm, he]
    · by_cases he : prev < p ∧ p < m <;> simp [readHeaderEntry, readHeaderPrimeEntry, hword, hp, he]

private theorem readHeaderPrimeEntry_onWord {m : Nat} (s : State m) (hs : s.1.ok = true) :
    let decoded := readHeaderPrimeEntry m s.1.prev.val (s.2 input)
    ∃ t l, Program.Executes (.seq (readSmall m) (require fun c => c.prev.val < c.scalar.val)) s t l ∧
      l ≤ 4 * (s.2 input).length + 8 ∧
      (t.2 input).length ≤ (s.2 input).length ∧ t.1.ok = decoded.isSome ∧
      (∀ p rest, decoded = some (p, rest) → t.1.scalar.val = p ∧ t.2 input = rest ∧ t.1.tag = s.1.tag) ∧
      ∀ k, k ≠ input → t.2 k = s.2 k := by
  dsimp only
  obtain ⟨u, i, hrun, hcost, hsize, hok, hgood, hframe⟩ :=
    readSmall_onWord m (by omega) s
  let t : State m := ({u.1 with ok := u.1.ok && decide (u.1.prev.val < u.1.scalar.val)}, u.2)
  have hreq : Program.Executes (require fun c => c.prev.val < c.scalar.val) u t 2 := by
    simpa only [t, Prod.mk.eta] using
      require_runs (fun (c : Control m) => c.prev.val < c.scalar.val) u.1 u.2
  refine ⟨t, i + 2, .seq hrun hreq, by omega, hsize, ?_, ?_, hframe⟩
  · cases he : TimeModelSpec.readUnary (s.2 input) with
    | none =>
      have hue : u.1.ok = false := by simp [hok, he]
      simp [t, hue, readHeaderPrimeEntry, he]
    | some pn =>
      obtain ⟨p, next⟩ := pn
      by_cases hp : p < m
      · have hue := hgood p next he hs hp
        have hval : (cell p : Cell m).val = p := Nat.mod_eq_of_lt (by omega)
        simp only [t, hue]
        by_cases hlt : s.1.prev.val < p <;> simp [hs, hval, readHeaderPrimeEntry, he, hp, hlt]
      · have huo : u.1.ok = false := by simp [hok, he, hp]
        simp [t, huo, readHeaderPrimeEntry, he, hp]
  · intro p rest hp
    cases he : TimeModelSpec.readUnary (s.2 input) with
    | none => simp [readHeaderPrimeEntry, he] at hp
    | some pn =>
      obtain ⟨q, next⟩ := pn
      by_cases hq : s.1.prev.val < q ∧ q < m
      · simp [readHeaderPrimeEntry, he, hq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        have hue := hgood q next he hs hq.2
        have hval : (cell q : Cell m).val = q := Nat.mod_eq_of_lt (by omega)
        simp [t, hue, hval]
      · simp [readHeaderPrimeEntry, he, hq] at hp

private def HeaderUntouched {m : Nat} (k : Register m) : Prop :=
  k ≠ input ∧ ∀ p, k ≠ .inr (field p .present) ∧ k ≠ .inr (field p .height)

private theorem headerSnapshot_untouched (m : Nat) :
    HeaderUntouched (.inr (scratch .copyCount) : Register m) := by
  simp [HeaderUntouched, input, scratch, field]

private theorem readHeaderItem_onWord {m : Nat} (s : State m) (hs : s.1.ok = true) (B : Nat)
    (hB : ∀ k, (s.2 k).length ≤ B) :
    let decoded := readHeaderEntry m s.1.prev.val (s.2 input)
    ∃ t l, Program.Executes (readHeaderItem m) s t l ∧
      l ≤ 10 * B + (allowedPrimes m).length + 21 ∧
      (t.2 input).length ≤ (s.2 input).length ∧ t.1.ok = decoded.isSome ∧
      (∀ p height rest, decoded = some ((p, height), rest) →
        t.2 input = rest ∧ t.1.prev.val = p ∧ t.1.tag = s.1.tag ∧
        workContents t (field p .present) = 0 :: workContents s (field p .present) ∧
        workContents t (field p .height) = List.replicate height 0 ∧
        ∀ k, k ≠ input → k ≠ .inr (field p .present) → k ≠ .inr (field p .height) →
          t.2 k = s.2 k) ∧
      (∀ k, (t.2 k).length ≤ B + 1) ∧
      ∀ k, HeaderUntouched k → t.2 k = s.2 k := by
  dsimp only
  let bs : List (Nat × Code m) := (allowedPrimes m).map fun p => (p, @readHeaderCase m p)
  let branch : Code m := .seq (set fun (s : Control m) => {s with prev := s.scalar})
    (casesSmall (·.scalar) bs reject)
  have Hshape : readHeaderItem m =
      .seq (.seq (readSmall m) (require fun c => c.prev.val < c.scalar.val))
        (test (·.ok) branch) := rfl
  obtain ⟨u, i, hp, hi, hsize, hok, hgood, hframe⟩ := readHeaderPrimeEntry_onWord s hs
  have hbu : ∀ k, (u.2 k).length ≤ B := by
    intro k
    by_cases e : k = input
    · subst k
      exact hsize.trans (hB input)
    · rw [hframe k e]
      exact hB k
  rw [Hshape, readHeaderEntry_eq]
  cases hdecode : readHeaderPrimeEntry m s.1.prev.val (s.2 input) with
  | none =>
    have huo : u.1.ok = false := by simp [hok, hdecode]
    refine ⟨u, i + 2, .seq hp (.no huo (.atom _ _)), ?_, hsize, by simp [huo], ?_, ?_, ?_⟩
    · have hb := hB input
      omega
    · simp
    · intro k
      exact (hbu k).trans (Nat.le_succ _)
    · intro k h
      exact hframe k h.1
  | some pn =>
    obtain ⟨p, next⟩ := pn
    obtain ⟨huval, huinput, hutag⟩ := hgood p next hdecode
    have huo : u.1.ok = true := by simp [hok, hdecode]
    let u' : State m := ({u.1 with prev := u.1.scalar}, u.2)
    have hu'val : u'.1.scalar.val = p := huval
    have hu'prev : u'.1.prev.val = p := huval
    have hu'ok : u'.1.ok = true := huo
    have hu'in : u'.2 input = next := huinput
    have hrSet : Program.Executes (set fun (s : Control m) => {s with prev := s.scalar}) u u' 1 :=
      .atom _ _
    have hfind : bs.find? (fun i => u'.1.scalar.val == i.1) =
        if p ∈ allowedPrimes m then some (p, @readHeaderCase m p) else none := by
      rw [hu'val]
      exact header_cases_find
    by_cases hmem : p ∈ allowedPrimes m
    · obtain ⟨t, j, hcase, hj, htsize, htok, htpres, htgood, htframe, htB⟩ :=
        readHeaderCase_onWord p u' B hbu
      have hcode : Program.Executes ((bs.find? (fun v => u'.1.scalar.val == v.1)).map Prod.snd
          |>.getD reject) u' t j := by simpa [hfind, hmem] using hcase
      obtain ⟨k, hk, hcases⟩ := casesSmall_runs (·.scalar) bs reject hcode
      refine ⟨t, i + ((1 + (j + k)) + 1), .seq hp (.yes huo (.seq hrSet hcases)), ?_,
        htsize.trans hsize, ?_, ?_, htB, ?_⟩
      · have hB' := hB input
        have hk' : k ≤ (allowedPrimes m).length := by simpa [bs] using hk
        omega
      · rw [htok, hu'ok, hu'in]
        cases hr : TimeModelSpec.readUnary next <;> simp [hr, hmem]
      · intro q n tail h
        cases hr : TimeModelSpec.readUnary next with
        | none => simp [hr, hmem] at h
        | some nt =>
          obtain ⟨i, w⟩ := nt
          simp [hr, hmem] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          obtain ⟨htin, htprev, httag, htheight⟩ := htgood i w (by rwa [hu'in])
          have hframe' : ∀ k, k ≠ input → u'.2 k = s.2 k := hframe
          refine ⟨htin, (congrArg Fin.val htprev).trans hu'prev, httag.trans hutag, ?_, htheight, ?_⟩
          · rw [htpres, show workContents u' (field p .present) =
                workContents s (field p .present) from hframe' _ (by simp [input])]
          · intro k hki hkp hkh
            exact (htframe k hki hkp hkh).trans (hframe' k hki)
      · intro k hk
        exact (htframe k hk.1 (hk.2 p).1 (hk.2 p).2).trans (hframe k hk.1)
    · let t : State m := ({u'.1 with ok := false}, u'.2)
      have hcase : Program.Executes reject u' t 1 := .atom _ _
      have hcode : Program.Executes ((bs.find? (fun v => u'.1.scalar.val == v.1)).map Prod.snd
          |>.getD reject) u' t 1 := by simpa [hfind, hmem] using hcase
      obtain ⟨k, hk, hcases⟩ := casesSmall_runs (·.scalar) bs reject hcode
      refine ⟨t, i + ((1 + (1 + k)) + 1), .seq hp (.yes huo (.seq hrSet hcases)), ?_,
        hsize, by simp [hmem, t], ?_, ?_, ?_⟩
      · have hB' := hB input
        have hk' : k ≤ (allowedPrimes m).length := by simpa [bs] using hk
        omega
      · simp [hmem]
      · intro k
        exact (hbu k).trans (Nat.le_succ _)
      · intro k hk
        exact hframe k hk.1

private def readHeaderEntries (m : Nat) : Nat → Nat → Reader Shape
  | 0, _, w => some ([], w)
  | n + 1, prev, w => do
    let (head, next) ← readHeaderEntry m prev w
    let (xs, rest) ← readHeaderEntries m n head.1 next
    pure (head :: xs, rest)

private theorem readHeaderEntries_sorted {m n prev : Nat} {shape : Shape} {w tail : Word}
    (h : readHeaderEntries m n prev w = some (shape, tail)) :
    (shape.map Prod.fst).Pairwise (· < ·) ∧
      ∀ p ∈ shape.map Prod.fst, prev < p ∧ p ∈ allowedPrimes m := by
  induction n generalizing prev shape w tail with
  | zero =>
    simp [readHeaderEntries] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    cases he : readHeaderEntry m prev w with
    | none => simp [readHeaderEntries, he] at h
    | some xn =>
      obtain ⟨⟨p, h⟩, next⟩ := xn
      rename_i heq
      cases ht : readHeaderEntries m n p next with
      | none => simp [readHeaderEntries, he, ht] at heq
      | some st =>
        obtain ⟨xs, rest⟩ := st
        simp [readHeaderEntries, he, ht] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨hprev, hmem, _⟩ := readHeaderEntry_facts he
        obtain ⟨hsort, htail⟩ := ih ht
        refine ⟨?_, ?_⟩
        · exact List.pairwise_cons.mpr ⟨fun q hq => (htail q hq).1, hsort⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hprev, hmem⟩
          · exact ⟨hprev.trans (htail q hq).1, (htail q hq).2⟩

private def HeaderBankEffect {m : Nat} (s t : State m) (shape : Shape) : Prop :=
  ∀ p ∈ allowedPrimes m,
    match shape.find? (fun item => p == item.1) with
    | none =>
      workContents t (field p .present) = workContents s (field p .present) ∧
      workContents t (field p .height) = workContents s (field p .height)
    | some item =>
      workContents t (field p .present) = 0 :: workContents s (field p .present) ∧
      workContents t (field p .height) = List.replicate item.2 0

private theorem headerBankEffect_congr {m : Nat} {s t u v : State m} {shape : Shape}
    (h : HeaderBankEffect s t shape)
    (hs : ∀ p f, workContents u (field p f) = workContents s (field p f))
    (ht : ∀ p f, workContents v (field p f) = workContents t (field p f)) :
    HeaderBankEffect u v shape := by
  intro p hp
  specialize h p hp
  cases he : shape.find? (fun item => p == item.1) <;> simp only [he] at h ⊢ <;>
    simpa only [hs, ht] using h

private theorem headerBankEffect_cons {m p height : Nat} {s e t : State m} {xs : Shape}
    (hp : p ∈ allowedPrimes m) (hn : p ∉ xs.map Prod.fst)
    (he : workContents e (field p .present) = 0 :: workContents s (field p .present))
    (hh : workContents e (field p .height) = List.replicate height 0)
    (hframe : ∀ k, k ≠ input → k ≠ .inr (field p .present) → k ≠ .inr (field p .height) →
      e.2 k = s.2 k)
    (ht : HeaderBankEffect e t xs) :
    HeaderBankEffect s t ((p, height) :: xs) := by
  intro q hq
  specialize ht q hq
  by_cases hqp : q = p
  · subst q
    have hfind : xs.find? (fun item => p == item.1) = none := by
      apply List.find?_eq_none.mpr
      intro item hi he
      apply hn
      rw [beq_iff_eq.mp he]
      exact List.mem_map_of_mem hi
    simp only [hfind] at ht
    simp [List.find?_cons, ht.1, ht.2, he, hh]
  · have hlt := (allowedPrime_spec.mp hq).1
    have hplt := (allowedPrime_spec.mp hp).1
    have hne (f g : FieldStack) : (field q f : Work m) ≠ field p g :=
      field_ne_of_prime_ne hlt hplt hqp
    have hframe' (f : FieldStack) : workContents e (field q f) = workContents s (field q f) :=
      hframe _ (by simp [input]) (Sum.inr_injective.ne (hne f .present))
        (Sum.inr_injective.ne (hne f .height))
    have heq : (q == p) = false := by simpa using hqp
    cases hs : xs.find? (fun item => q == item.1) <;>
      simpa only [List.find?_cons, Prod.fst, heq, hs, ← hframe'] using ht

private theorem readHeaderLoop_onWord {m : Nat} (s : State m)
    (hTop : s.1.top = (workContents s (scratch .copyCount)).head?) (B : Nat)
    (hB : ∀ k, (s.2 k).length ≤ B) :
    let count := (workContents s (scratch .copyCount)).length
    let decoded := readHeaderEntries m count s.1.prev.val (s.2 input)
    ∃ t l, Program.Executes (.while (fun c => c.ok && c.top.isSome)
      (sequence [drop (scratch .copyCount), readHeaderItem m, peekWork (scratch .copyCount)])) s t l ∧
      l ≤ (10 * (B + count) + (allowedPrimes m).length + 25) * count + 1 ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && decoded.isSome) ∧
      (∀ shape rest, decoded = some (shape, rest) → s.1.ok = true →
        t.2 input = rest ∧ t.1.tag = s.1.tag ∧ HeaderBankEffect s t shape) ∧
      (∀ k, (t.2 k).length ≤ B + count) ∧
      ∀ k, HeaderUntouched k → k ≠ .inr (scratch .copyCount) → t.2 k = s.2 k := by
  dsimp only
  generalize hx : (workContents s (scratch .copyCount)).length = n
  induction n generalizing s B with
  | zero =>
    have hz := List.length_eq_zero_iff.mp hx
    have hg : (s.1.ok && s.1.top.isSome) = false := by simp [hTop, hz]
    refine ⟨s, 1, .stop hg, by simp, le_rfl, by simp [readHeaderEntries], ?_, by simpa using hB, ?_⟩
    · intro shape rest h _
      simp [readHeaderEntries] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, by simp [HeaderBankEffect]⟩
    · intros; rfl
  | succ n ih =>
    cases hOK : s.1.ok
    · refine ⟨s, 1, .stop (by simp [hOK]), by omega, le_rfl, by simp [hOK], ?_, ?_, ?_⟩
      · simp [hOK]
      · intro k
        exact (hB k).trans (by omega)
      · intros; rfl
    let snap : Work m := scratch .copyCount
    let d := dropSnapshot snap s
    have hSnapPos : (workContents s snap).length > 0 := by
      change 0 < (workContents s (scratch .copyCount)).length
      omega
    have hg : (s.1.ok && s.1.top.isSome) = true := by
      rw [hOK, hTop]
      cases hs : workContents s snap with
      | nil =>
        change (workContents s snap).length > 0 at hSnapPos
        simp [hs] at hSnapPos
      | cons x xs => rfl
    have hdi : d.2 input = s.2 input := by simp [d, dropSnapshot, Instruction.step]
    have hdB : ∀ k, (d.2 k).length ≤ B := by
      intro k
      by_cases h' : k = .inr snap
      · subst k
        have hs : (d.2 (.inr snap)).length ≤ (s.2 (.inr snap)).length := by
          simp [d, dropSnapshot, Instruction.step]
        exact hs.trans (hB _)
      · rw [show d.2 k = s.2 k from Function.update_of_ne h' ..]
        exact hB k
    obtain ⟨e, i, hre, hi, hei, heok, hegood, heB, heframe⟩ :=
      readHeaderItem_onWord d hOK B hdB
    let u := peekSnapshot snap e
    have huSnap : (workContents u snap).length = n := by
      change (workContents e snap).length = n
      rw [show workContents e snap = workContents d snap from
        heframe _ (headerSnapshot_untouched m)]
      simp [d, dropSnapshot, Instruction.step, snap, hx, workContents]
    have huB : ∀ k, (u.2 k).length ≤ B + 1 := heB
    obtain ⟨t, j, hrt, hj, hti, htok, htgood, htB, htframe⟩ :=
      ih u rfl (B + 1) huB huSnap
    have hstep : Program.Executes (sequence [drop snap, readHeaderItem m, peekWork snap])
        s u (1 + (i + (1 + 1))) :=
      .seq (.atom _ _) (.seq hre (.seq (.atom _ _) (.atom _ _)))
    have hreOk : e.1.ok = (readHeaderEntry m s.1.prev.val (s.2 input)).isSome := by
      simpa [d, dropSnapshot, Instruction.step] using heok
    have hti' : (t.2 input).length ≤ (s.2 input).length := by
      change (t.2 input).length ≤ (e.2 input).length at hti
      rw [hdi] at hei
      exact hti.trans hei
    have hprev : d.1.prev = s.1.prev := rfl
    have hOk : t.1.ok = (s.1.ok && (readHeaderEntries m (n + 1) s.1.prev.val (s.2 input)).isSome) := by
      cases hh : readHeaderEntry m s.1.prev.val (s.2 input) with
      | none => simp [htok, u, peekSnapshot, Instruction.step, hreOk, hOK, readHeaderEntries, hh]
      | some pp =>
        obtain ⟨⟨p, height⟩, next⟩ := pp
        obtain ⟨henext, heprev, _⟩ := hegood p height next (by rwa [hdi, hprev])
        have heOK : e.1.ok = true := by simp [hreOk, hh]
        have huprev : u.1.prev.val = p := heprev
        have hui : u.2 input = next := henext
        have huOK : u.1.ok = true := heOK
        rw [htok, huOK, huprev, hui, hOK]
        cases hres : readHeaderEntries m n p next <;> simp [readHeaderEntries, hh, hres]
    refine ⟨t, j + ((1 + (i + (1 + 1))) + 1), .more hg hstep hrt, ?_, hti', by simpa only [hOK] using hOk,
      ?_, ?_, ?_⟩
    · have hleft : B + 1 + n = B + (n + 1) := by omega
      rw [hleft] at hj
      rw [Nat.mul_succ]
      omega
    · intro shape rest hr _
      cases hh : readHeaderEntry m s.1.prev.val (s.2 input) with
      | none => simp [readHeaderEntries, hh] at hr
      | some pp =>
        obtain ⟨⟨p, height⟩, next⟩ := pp
        obtain ⟨henext, heprev, heTag, hePres, heHeight, hframe⟩ :=
          hegood p height next (by rwa [hdi, hprev])
        have huOK : u.1.ok = true := by
          change e.1.ok = true
          simp [hreOk, hh]
        have huprev : u.1.prev.val = p := heprev
        have hui : u.2 input = next := henext
        cases hr' : readHeaderEntries m n p next with
        | none => simp [readHeaderEntries, hh, hr'] at hr
        | some pp =>
          obtain ⟨xs, tail⟩ := pp
          simp [readHeaderEntries, hh, hr'] at hr
          obtain ⟨rfl, rfl⟩ := hr
          obtain ⟨htinput, htag, hbank⟩ := htgood xs tail (by rwa [huprev, hui]) huOK
          have hfs : ∀ q f, workContents d (field q f) = workContents s (field q f) := by
            intro q f
            have hn : (Sum.inr (field q f) : Register m) ≠ .inr snap := by simp [snap, field, scratch]
            change Function.update s.2 (.inr snap) (workContents s snap).tail (.inr (field q f)) = _
            rw [Function.update_of_ne hn]
          have hbank' : HeaderBankEffect e t xs :=
            headerBankEffect_congr hbank (fun _ _ => rfl) (fun _ _ => rfl)
          obtain ⟨_, hp, _⟩ := readHeaderEntry_facts hh
          have hnone : p ∉ xs.map Prod.fst := by
            intro h
            exact (Nat.lt_irrefl _) ((readHeaderEntries_sorted hr').2 p h).1
          have hfirst := headerBankEffect_cons hp hnone hePres heHeight hframe hbank'
          exact ⟨htinput, htag.trans heTag, headerBankEffect_congr hfirst (fun q f => (hfs q f).symm) (fun _ _ => rfl)⟩
    · intro k
      exact (htB k).trans (by omega)
    · intro k hk hks
      calc
        t.2 k = u.2 k := htframe k hk hks
        _ = d.2 k := heframe k hk
        _ = s.2 k := Function.update_of_ne hks ..

private theorem headerBankOrder {m n prev : Nat} {shape : Shape} {w tail : Word}
    (h : readHeaderEntries m n prev w = some (shape, tail)) :
    (allowedPrimes m).filter (fun p => decide (p ∈ shape.map Prod.fst)) = shape.map Prod.fst := by
  obtain ⟨hsort, hmem⟩ := readHeaderEntries_sorted h
  have hbase : (allowedPrimes m).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  apply (hbase.filter _).sortedLT.eq_of_mem_iff hsort.sortedLT
  intro p
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hp => ⟨(hmem p hp).2, hp⟩⟩

private def readDictionaryEntry (m : Nat) : Reader (Nat × Nat) := fun w => do
  let (p, next) ← TimeModelSpec.readUnary w
  let _ ← dictionary (dictionaries m) p
  let (n, tail) ← TimeModelSpec.readUnary next
  pure ((p, n), tail)

private theorem dictionary_isSome_iff {m p : Nat} :
    (dictionary (dictionaries m) p).isSome ↔ p ∈ allowedPrimes m := by
  rw [dictionary, List.find?_isSome]
  constructor
  · rintro ⟨r, hr, he⟩
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    have hq : q.val = p := beq_iff_eq.mp he
    exact hq ▸ q.property
  · intro hp
    let q : {x // x ∈ allowedPrimes m} := ⟨p, hp⟩
    refine ⟨makeScalarTable p (allowedPrime_spec.mp hp).2.1, ?_, ?_⟩
    · exact List.mem_map_of_mem (f := fun i => makeScalarTable i.val
        (allowedPrime_spec.mp i.property).2.1) (List.mem_attach _ q)
    · exact beq_self_eq_true _

private theorem readHeaderEntry_eq_some_iff {m prev : Nat} {x : Nat × Nat} {w tail : Word} :
    readHeaderEntry m prev w = some (x, tail) ↔
      readDictionaryEntry m w = some (x, tail) ∧ prev < x.1 := by
  cases he : TimeModelSpec.readUnary w with
  | none => simp [readHeaderEntry, readDictionaryEntry, he]
  | some pn =>
    obtain ⟨p, next⟩ := pn
    cases hd : dictionary (dictionaries m) p with
    | none =>
      have hm : p ∉ allowedPrimes m := fun h => by
        have hs := dictionary_isSome_iff.mpr h
        simp [hd] at hs
      simp [readHeaderEntry, readDictionaryEntry, he, hd, hm]
    | some T =>
      have hm : p ∈ allowedPrimes m := dictionary_isSome_iff.mp (by simp [hd])
      cases hn : TimeModelSpec.readUnary next with
      | none => by_cases hp : prev < p <;> simp [readHeaderEntry, readDictionaryEntry, he, hd, hm, hn, hp]
      | some nt =>
        obtain ⟨n, rest⟩ := nt
        by_cases hlt : prev < p
        · simp only [readHeaderEntry, readDictionaryEntry, he, hd, hm, hn, hlt, and_self,
            Option.bind_eq_bind, Option.bind_some, Prod.fst, Prod.snd, if_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
          constructor
          · intro h
            exact ⟨h, by simpa [← h.1] using hlt⟩
          · exact And.left
        · simp only [readHeaderEntry, readDictionaryEntry, he, hd, hm, hn, hlt, false_and,
            Option.bind_eq_bind, Option.bind_some, Prod.fst, Prod.snd, if_false, Option.pure_def, reduceCtorEq, Option.some.injEq, Prod.mk.injEq]
          exact ⟨False.elim, fun h => hlt (by simpa [← h.1.1] using h.2)⟩

private theorem readHeaderEntries_eq_some_iff {m n prev : Nat} {shape : Shape} {w tail : Word} :
    readHeaderEntries m n prev w = some (shape, tail) ↔
      TimeModelSpec.readList (readDictionaryEntry m) n w = some (shape, tail) ∧
        (shape.map Prod.fst).Pairwise (· < ·) ∧ ∀ p ∈ shape.map Prod.fst, prev < p := by
  induction n generalizing prev shape w tail with
  | zero =>
    simp only [readHeaderEntries, TimeModelSpec.readList, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp
    · exact And.left
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨hs, hsmall⟩ := readHeaderEntries_sorted h
      refine ⟨?_, hs, fun p hp => (hsmall p hp).1⟩
      simp only [readHeaderEntries, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨x, next⟩, he, ⟨ys, rest⟩, hy, hz⟩ := h
      have hd := (readHeaderEntry_eq_some_iff.mp he).1
      have hy' := (ih.mp hy).1
      simpa [TimeModelSpec.readList, hd, hy'] using hz
    · rintro ⟨hr, hs, hsmall⟩
      simp only [TimeModelSpec.readList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨x, next⟩, hd, ⟨ys, rest⟩, hy, hz⟩ := hr
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      have hprev : prev < x.1 := hsmall _ (by simp)
      have he := readHeaderEntry_eq_some_iff.mpr ⟨hd, hprev⟩
      have hys := List.pairwise_cons.mp hs
      have ht := ih.mpr ⟨hy, hys.2, hys.1⟩
      simp [readHeaderEntries, he, ht]

private def readHeaderWord (m prev : Nat) : Reader Shape := fun w => do
  let (n, tail) ← TimeModelSpec.readUnary w
  readHeaderEntries m n prev tail

private theorem dictionaryEntry_prime {m p n : Nat} {w tail : Word}
    (h : readDictionaryEntry m w = some ((p, n), tail)) : p.Prime := by
  simp only [readDictionaryEntry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨q, next⟩, hu, T, ht, ⟨dim, rest⟩, hn, hpair⟩ := h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hpair
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpair
  exact (dictionary_prime ht).1

private theorem readDictionaryList_primes {m n : Nat} {w tail : Word} {xs : Shape}
    (h : TimeModelSpec.readList (readDictionaryEntry m) n w = some (xs, tail)) :
    ∀ p ∈ xs.map Prod.fst, p.Prime := by
  induction n generalizing w tail xs with
  | zero =>
    simp [TimeModelSpec.readList] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    simp only [TimeModelSpec.readList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨⟨p, dim⟩, next⟩, he, ⟨as, rest⟩, ha, hout⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact dictionaryEntry_prime he
    · exact ih ha q hq

private theorem readHeaderWord_eq_readShape (m : Nat) (w : Word) :
    readHeaderWord m 0 w = readShape (dictionaries m) w := by
  cases h : TimeModelSpec.readUnary w with
  | none => simp [readHeaderWord, readShape, readCounted, h]
  | some nt =>
    obtain ⟨n, tail⟩ := nt
    have hdecode : readShape (dictionaries m) w = (do
        let (shape, rest) ← TimeModelSpec.readList (readDictionaryEntry m) n tail
        if (shape.map Prod.fst).Pairwise (· < ·) then some (shape, rest) else none) := by
      simp [readShape, readCounted, h]
      rfl
    rw [hdecode]
    simp only [readHeaderWord, h, Option.bind_eq_bind, Option.bind_some]
    cases hr : TimeModelSpec.readList (readDictionaryEntry m) n tail with
    | none =>
      cases he : readHeaderEntries m n 0 tail with
      | none => rfl
      | some p =>
        obtain ⟨xs, next⟩ := p
        have he' := (readHeaderEntries_eq_some_iff.mp he).1
        simp [hr] at he'
    | some xt =>
      obtain ⟨xs, rest⟩ := xt
      by_cases hs : (xs.map Prod.fst).Pairwise (· < ·)
      · have hp : ∀ p ∈ xs.map Prod.fst, 0 < p :=
          fun p hm => (readDictionaryList_primes hr p hm).pos
        have he := readHeaderEntries_eq_some_iff.mpr ⟨hr, hs, hp⟩
        simpa [hs] using he
      · simp only [Option.bind_some, hs, if_false]
        cases he : readHeaderEntries m n 0 tail with
        | none => rfl
        | some p =>
          obtain ⟨ys, next⟩ := p
          obtain ⟨hd, hy, _⟩ := readHeaderEntries_eq_some_iff.mp he
          rw [hr] at hd
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
          exact False.elim (hs hy)

private theorem readHeader_onWord {m : Nat} (s : State m) (hprev : s.1.prev.val = 0) (B : Nat)
    (hB : ∀ k, (s.2 k).length ≤ B) :
    let decoded := readShape (dictionaries m) (s.2 input)
    ∃ t l, Program.Executes (readHeader m) s t l ∧
      l ≤ (20 * B + (allowedPrimes m).length + 25) * B + 30 * B + 25 ∧
      (t.2 input).length ≤ (s.2 input).length ∧ t.1.ok = (s.1.ok && decoded.isSome) ∧
      (∀ shape rest, decoded = some (shape, rest) → s.1.ok = true →
        t.2 input = rest ∧ t.1.tag = s.1.tag ∧ HeaderBankEffect s t shape ∧
        (allowedPrimes m).filter (fun p => decide (p ∈ shape.map Prod.fst)) = shape.map Prod.fst) ∧
      (∀ k, (t.2 k).length ≤ 2 * B) ∧
      ∀ k, HeaderUntouched k → k ≠ .inr (scratch .count) →
        k ≠ .inr (scratch .copyCount) → k ≠ .inr (scratch .twins) →
        t.2 k = s.2 k := by
  dsimp only
  rw [← readHeaderWord_eq_readShape, ← hprev]
  let count : Work m := scratch .count
  let snap : Work m := scratch .copyCount
  let twins : Work m := scratch .twins
  obtain ⟨d, i, hri, hi, hdi, hdok, hdgood, hdframe⟩ := readCount_onWord count s
  have hcount : (workContents d count).length ≤ B := by
    have hb := hB input
    change (d.2 (.inr count)).length ≤ _
    omega
  have hdB : ∀ k, (d.2 k).length ≤ B := by
    intro k
    by_cases e : k = input
    · subst k
      have hb := hB input
      omega
    by_cases e' : k = .inr count
    · subst k
      exact hcount
    · rw [hdframe k e e']
      exact hB k
  let u := loopSeed count snap d
  have hcopy : Program.Executes (copyWork count snap) d (copiedCounter count snap d)
      (copyCost count snap d) :=
    copyWork_executes count snap (by simp [count, snap, scratch])
      (by simp [count, twins, scratch]) (by simp [snap, twins, scratch]) d
  have hpeek : Program.Executes (peekWork snap) (copiedCounter count snap d) u 1 := .atom _ _
  have hdiff : (Sum.inr snap : Register m) ≠ .inr twins := by simp [snap, twins, scratch]
  have huCount : workContents u snap = workContents d count := by
    simp [u, loopSeed, peekSnapshot, Instruction.step, copiedCounter, workContents,
      Function.update_of_ne hdiff, twins]
  have huframe (k : Register m) (hsnap : k ≠ .inr snap) (htwins : k ≠ .inr twins) :
      u.2 k = d.2 k := by
    simp [u, loopSeed, peekSnapshot, Instruction.step, copiedCounter,
      Function.update_of_ne hsnap, twins, Function.update_of_ne htwins]
  have huB : ∀ k : Register m, (u.2 k).length ≤ B := by
    intro k
    by_cases h : k = .inr snap
    · subst k
      change (workContents u snap).length ≤ _
      simpa only [huCount] using hcount
    by_cases h' : k = .inr twins
    · subst k
      simp [u, loopSeed, peekSnapshot, Instruction.step, copiedCounter, twins]
    · rw [huframe k h h']
      exact hdB k
  obtain ⟨v, j, hrv, hj, hvi, hvok, hvgood, hvB, hvframe⟩ := readHeaderLoop_onWord u rfl B huB
  let t := clearedWork snap v
  have hclear : Program.Executes (clearWork snap) v t (3 * (workContents v snap).length + 2) :=
    clearWork_executes snap v
  have hall : Program.Executes (readHeader m) s t
      (i + (((copyCost count snap d) + (1 + (j + ((3 * (workContents v snap).length + 2) + 1)))) + 1)) :=
    .seq hri (.seq (.seq hcopy (.seq hpeek (.seq hrv (.seq hclear (.atom _ _))))) (.atom _ _))
  have hui : u.2 input = d.2 input := huframe _ (by simp [input]) (by simp [input])
  have hti : t.2 input = v.2 input := by simp [t, clearedWork]
  have hword : (t.2 input).length ≤ (s.2 input).length := by
    rw [hui] at hvi
    rw [hti]
    omega
  have hufields (p : Nat) (f : FieldStack) : workContents u (field p f) = workContents d (field p f) :=
    huframe _ (by simp [snap, field, scratch]) (by simp [twins, field, scratch])
  have htfields (p : Nat) (f : FieldStack) : workContents t (field p f) = workContents v (field p f) := by
    simp [t, clearedWork, workContents, snap, scratch, field]
  have hdfields (p : Nat) (f : FieldStack) : workContents d (field p f) = workContents s (field p f) :=
    hdframe _ (by simp [input]) (by simp [count, scratch, field])
  have hgood : ∀ shape rest, readHeaderWord m s.1.prev.val (s.2 input) = some (shape, rest) →
      s.1.ok = true → t.2 input = rest ∧ t.1.tag = s.1.tag ∧ HeaderBankEffect s t shape ∧
      (allowedPrimes m).filter (fun p => decide (p ∈ shape.map Prod.fst)) = shape.map Prod.fst := by
    intro shape rest hread hOK
    simp only [readHeaderWord, Option.bind_eq_bind, Option.bind_eq_some_iff] at hread
    obtain ⟨⟨n, tail⟩, hread, hrest⟩ := hread
    have hdEq := hdgood n tail hread
    have huc : (workContents u snap).length = n := by
      rw [huCount, hdEq]
      simp [workContents]
    have huprev : u.1.prev.val = s.1.prev.val := by
      change d.1.prev.val = s.1.prev.val
      rw [hdEq]
    have huin : u.2 input = tail := by
      rw [hui, hdEq]
      simp [input]
    have huOK : u.1.ok = true := by change d.1.ok = true; simp [hdok, hOK, hread]
    change readHeaderEntries m n s.1.prev.val tail = some (shape, rest) at hrest
    obtain ⟨hinput,htag,hbank⟩ := hvgood shape rest (by rwa [huc, huprev, huin]) huOK
    refine ⟨hti.trans hinput, ?_, ?_, headerBankOrder hrest⟩
    · change v.1.tag = s.1.tag
      rw [htag]
      change d.1.tag = s.1.tag
      rw [hdEq]
    · exact headerBankEffect_congr hbank (fun p f => ((hufields p f).trans (hdfields p f)).symm) htfields
  refine ⟨t, _, hall, ?_, hword, ?_, hgood, ?_, ?_⟩
  · have hi' : i ≤ 6 * B + 7 := by
      have h₁ := hB input
      have h₂ := hB (.inr count)
      omega
    have hcopy' : copyCost count snap d ≤ 17 * B + 9 := by
      have h₁ := hdB (.inr snap)
      have h₂ := hdB (.inr (scratch .twins))
      have hc := hdB (.inr count)
      simp only [copyCost, workContents]
      omega
    have hsnap : (workContents u snap).length ≤ B := huB _
    have hvSnap : (workContents v snap).length ≤ 2 * B := by
      have h := hvB (.inr snap)
      change (workContents v snap).length ≤ B + (workContents u snap).length at h
      omega
    have hj' : j ≤ (20 * B + (allowedPrimes m).length + 25) * B + 1 := by
      change j ≤ (10 * (B + (workContents u snap).length) + (allowedPrimes m).length + 25) *
        (workContents u snap).length + 1 at hj
      refine hj.trans (Nat.add_le_add_right (Nat.mul_le_mul ?_ hsnap) _)
      omega
    omega
  · change v.1.ok = _
    rw [hvok, hui]
    change (d.1.ok && (readHeaderEntries m (workContents u snap).length d.1.prev.val (d.2 input)).isSome) =
      (s.1.ok && (readHeaderWord m s.1.prev.val (s.2 input)).isSome)
    rw [hdok]
    cases hr : TimeModelSpec.readUnary (s.2 input) with
    | none => simp [readHeaderWord, hr]
    | some nt =>
      obtain ⟨n, tail⟩ := nt
      have h := hdgood n tail hr
      rw [huCount, h]
      simp [workContents, readHeaderWord, hr, input]
  · intro k
    by_cases h : k = .inr snap
    · subst k
      simp [t, clearedWork]
    · rw [show t.2 k = v.2 k from Function.update_of_ne h ..]
      have hk := hvB k
      change (v.2 k).length ≤ B + (workContents u snap).length at hk
      have ht := huB (.inr snap)
      change (workContents u snap).length ≤ B at ht
      omega
  · intro k hk hc hs ht
    exact (show t.2 k = v.2 k from Function.update_of_ne hs ..).trans
      ((hvframe k hk hs).trans ((huframe k hs ht).trans (hdframe k hk.1 hc)))


private theorem headerBankEffect_present_iff {m p : Nat} {s t : State m} {shape : Shape}
    (h : HeaderBankEffect s t shape) (hp : p ∈ allowedPrimes m)
    (hempty : workContents s (field p .present) = []) :
    p ∈ shape.map Prod.fst ↔ workContents t (field p .present) ≠ [] := by
  have hs : (shape.find? (fun item => p == item.1)).isSome ↔ p ∈ shape.map Prod.fst := by
    rw [List.find?_isSome, List.mem_map]
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, (beq_iff_eq.mp he).symm⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, beq_iff_eq.mpr he.symm⟩
  specialize h p hp
  rw [← hs]
  cases he : shape.find? (fun item => p == item.1) <;> simp only [he] at h
  · simp [h.1, hempty]
  · simp [h.1]

private theorem headerBankEffect_height {m p : Nat} {s t : State m} {shape : Shape}
    {item : Nat × Nat} (hp : p ∈ allowedPrimes m) (h : HeaderBankEffect s t shape)
    (hi : shape.find? (fun item => p == item.1) = some item) :
    workContents t (field p .height) = List.replicate item.2 0 := by
  specialize h p hp
  simp only [hi] at h
  exact h.2

private def bankEntries {α : Type} (keys : List Nat) (values : List (Option α)) : List (Nat × α) :=
  (keys.zip values).filterMap fun (p, x) => x.map fun a => (p, a)

private def readKeyed {α : Type} (read : Nat → Reader α) (p : Nat) : Reader (Nat × α) :=
  fun w => (read p w).map fun (a, tail) => ((p, a), tail)

/-- The holes in the fixed bank list have no representation on the wire.
Removing those holes from a successful bank traversal gives the dense
record parser in the order of the active prime list. -/
private theorem readPresentBanks_filter {α : Type}
    (present : Nat → Bool) (read : Nat → Reader α) (keys : List Nat) (w : Word) :
    (readBy (readPresentBank present read) keys w).map
      (fun (xs, tail) => (bankEntries keys xs, tail)) =
      readBy (readKeyed read) (keys.filter present) w := by
  induction keys generalizing w with
  | nil => rfl
  | cons p ps ih =>
    cases hp : present p
    · cases htail : readBy (readPresentBank present read) ps w with
      | none => simpa [readBy, readPresentBank, hp, htail] using ih w
      | some pair =>
        obtain ⟨xs, tail⟩ := pair
        simpa [readBy, readPresentBank, hp, htail, bankEntries] using ih w
    · cases hr : read p w with
      | none => simp [readBy, readPresentBank, readKeyed, hp, hr]
      | some pair =>
        obtain ⟨a, rest⟩ := pair
        have h := ih rest
        cases htail : readBy (readPresentBank present read) ps rest with
        | none => simp [htail] at h; simp [readBy, readPresentBank, readKeyed, hp, hr, htail, ← h]
        | some pair =>
          obtain ⟨xs, tail⟩ := pair
          simp [htail] at h
          simp [readBy, readPresentBank, readKeyed, hp, hr, htail, ← h, bankEntries]

private theorem bankDataMatches_mem {m : Nat} {α : Type}
    {stored : Nat → α → State m → Prop} {d : State m} {ps : List Nat} {xs : List (Option α)}
    (h : bankDataMatches stored d ps xs) {p : Nat} {a : α} (ha : (p, a) ∈ bankEntries ps xs) :
    stored p a d := by
  induction h with
  | nil => simp [bankEntries] at ha
  | @cons q x qs ys hhead _ ih =>
    cases x with
    | none => exact ih (by simpa [bankEntries] using ha)
    | some b =>
      change (p, a) ∈ (q, b) :: bankEntries qs ys at ha
      rcases List.mem_cons.mp ha with he | ht
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact hhead a rfl
      · exact ih ht

private theorem markedBanks_header {m : Nat} {s t : State m} {shape : Shape}
    (h : HeaderBankEffect s t shape)
    (horder : (allowedPrimes m).filter (fun p => decide (p ∈ shape.map Prod.fst)) = shape.map Prod.fst)
    (hempty : ∀ p ∈ allowedPrimes m, workContents s (field p .present) = []) :
    (allowedPrimes m).filter (markedBank t) = shape.map Prod.fst := by
  rw [← horder]
  apply List.filter_congr
  intro p hp
  have hmark : markedBank t p = true ↔ workContents t (field p .present) ≠ [] :=
    markedBank_eq_iff (show sameOtherBanks .width t t from fun _ _ _ => rfl) (by decide)
  apply Bool.eq_iff_iff.mpr
  exact hmark.trans ((headerBankEffect_present_iff h hp (hempty p hp)).symm.trans
    (by simp))


private def entryBranch {m : Nat} (p : Nat) : Code m :=
  sequence [peekWork (field p .present), require (·.top.isSome),
    boundedIndex (field p .height) (scratch .inputRow),
    boundedIndex (field p .width) (scratch .inputCol),
    test (·.ok) (.seq
      (matrixAccess (field p .matrix) (field p .width) (scratch .inputRow)
        (scratch .inputCol) true captureAcc)
      (emitSmall (·.accum)))]

private def entryCell {m : Nat} (s : State m) (p i j : Nat) : Option (Cell m) :=
  let a := (s.2 (.inr (field p .width))).length
  let b := (s.2 (.inr (field p .height))).length
  if (s.2 (.inr (field p .present))).head?.isSome && decide (i < b) && decide (j < a) then
    (s.2 (.inr (field p .matrix)))[i * (a + 1) + j + 1]?
  else none

private theorem entryBranch_executes {m : Nat} (p : Nat) (s : State m)
    (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) :
    let i := (s.2 (.inr (scratch .inputRow))).length
    let j := (s.2 (.inr (scratch .inputCol))).length
    let entry := entryCell s p i j
    ∃ t cost, Program.Executes (entryBranch p) s t cost ∧
      cost ≤ 150 * B + 130 + (22 * B + 19) * B + 2 * (m + 7) ∧
      t.1.ok = (s.1.ok && entry.isSome) ∧ t.2 input = s.2 input ∧ t.2 output = s.2 output ∧
      (∀ x, entry = some x → s.1.ok = true →
        t.2 reverseOutput = (TimeModelSpec.unary x.val).reverse ++ s.2 reverseOutput) := by
  let a := (s.2 (.inr (field p .width))).length
  let b := (s.2 (.inr (field p .height))).length
  let i := (s.2 (.inr (scratch .inputRow))).length
  let j := (s.2 (.inr (scratch .inputCol))).length
  let prev := (s.2 (.inr (field p .present))).head?
  let c₁ : Control m := {s.1 with top := prev}
  let c₂ : Control m := {c₁ with ok := c₁.ok && c₁.top.isSome}
  let c₃ : Control m := {c₂ with top := none, ok := c₂.ok && decide (i < b)}
  let c₄ : Control m := {c₃ with top := none, ok := c₃.ok && decide (j < a)}
  let s₁ : State m := (c₁, s.2)
  let s₂ : State m := (c₂, s.2)
  let s₃ : State m := (c₃, accessBuffers s.2 [])
  let s₄ : State m := (c₄, accessBuffers s₃.2 [])
  have hp : Program.Executes (peekWork (field p .present)) s s₁ 1 := .atom _ _
  have hr : Program.Executes (require (·.top.isSome)) s₁ s₂ 2 := require_runs .. 
  have hsB₃ : ∀ k, (s₃.2 k).length ≤ B := accessBuffers_bound _ _ _ hB (Nat.zero_le _)
  have hsB₄ : ∀ k, (s₄.2 k).length ≤ B := accessBuffers_bound _ _ _ hsB₃ (Nat.zero_le _)
  have hBind₃ (k : Register m) (hc : k ≠ .inr seekCursor) (hs : k ≠ .inr seekColumn)
      (ht : k ≠ .inr seekTwins) : s₃.2 k = s.2 k :=
    accessBuffers_unchanged _ _ _ hc hs ht
  have hBind₄ (k : Register m) (hc : k ≠ .inr seekCursor) (hs : k ≠ .inr seekColumn)
      (ht : k ≠ .inr seekTwins) : s₄.2 k = s.2 k :=
    (accessBuffers_unchanged _ _ _ hc hs ht).trans (hBind₃ k hc hs ht)
  have hfinField (r : FieldStack) : s₄.2 (.inr (field p r)) = s.2 (.inr (field p r)) :=
    hBind₄ _ (by simp [field, scratch]) (by simp [field, scratch]) (by simp [field, scratch])
  have hfinRow : s₄.2 (.inr (scratch .inputRow)) = s.2 (.inr (scratch .inputRow)) :=
    hBind₄ _ (by simp [scratch]) (by simp [scratch]) (by simp [scratch])
  have hfinCol : s₄.2 (.inr (scratch .inputCol)) = s.2 (.inr (scratch .inputCol)) :=
    hBind₄ _ (by simp [scratch]) (by simp [scratch]) (by simp [scratch])
  have hfinBit (k : Fin 3) : s₄.2 (.inl k) = s.2 (.inl k) :=
    hBind₄ _ (by simp) (by simp) (by simp)
  obtain ⟨n₁, hb₁, hn₁⟩ := boundedIndex_executes (field p .height) (scratch .inputRow)
    (by simp [field, scratch]) (by simp [field, scratch])
    (by simp [scratch]) (by simp [scratch]) (by simp [scratch]) s₂ B hB
  obtain ⟨n₂, hb₂, hn₂⟩ := boundedIndex_executes (field p .width) (scratch .inputCol)
    (by simp [field, scratch]) (by simp [field, scratch])
    (by simp [scratch]) (by simp [scratch]) (by simp [scratch]) s₃ B hsB₃
  have heCol : s₃.2 (.inr (scratch .inputCol)) = s.2 (.inr (scratch .inputCol)) :=
    hBind₃ _ (by simp [scratch]) (by simp [scratch]) (by simp [scratch])
  have heWidth : s₃.2 (.inr (field p .width)) = s.2 (.inr (field p .width)) :=
    hBind₃ _ (by simp [field, scratch]) (by simp [field, scratch]) (by simp [field, scratch])
  rw [heCol, heWidth] at hb₂
  let x := (s.2 (.inr (field p .matrix)))[i * (a + 1) + j + 1]?
  let inRange : Bool := prev.isSome && decide (i < b) && decide (j < a)
  have hEntry : entryCell s p i j = if inRange then x else none := rfl
  have hOk : s₄.1.ok = (s.1.ok && inRange) := by
    show (((s.1.ok && prev.isSome) && decide (i < b)) && decide (j < a)) =
      (s.1.ok && inRange)
    simp only [inRange, Bool.and_assoc]
  cases he : s₄.1.ok
  · have hskip : Program.Executes (test (·.ok) (.seq
        (matrixAccess (field p .matrix) (field p .width) (scratch .inputRow)
          (scratch .inputCol) true captureAcc) (emitSmall (·.accum)))) s₄ s₄ 2 :=
      .no he (.atom _ _)
    have hrun := Program.Executes.seq hp (.seq hr (.seq hb₁ (.seq hb₂
      (.seq hskip (show Program.Executes pass s₄ s₄ 1 from .atom _ _)))))
    refine ⟨s₄, 1 + (2 + (n₁ + (n₂ + (2 + 1)))), ?_, by omega, ?_, hfinBit 0, hfinBit 1, ?_⟩
    · simpa only [entryBranch, sequence, List.foldr_cons, List.foldr_nil] using hrun
    · rw [he, hEntry]
      cases hs : s.1.ok
      · rfl
      · have hn : inRange = false := by simpa [hs, he] using hOk.symm
        simp [hn]
    · intro y hy hs
      have hn : inRange = false := by simpa [hs, he] using hOk.symm
      change entryCell s p i j = some y at hy
      rw [hEntry, hn] at hy
      simp at hy
  · have hrs : s.1.ok = true ∧ inRange = true := by
      exact Bool.and_eq_true_iff.mp (hOk.symm.trans he)
    obtain ⟨n₃, hm, hn₃⟩ := matrixAccess_executes (field p .matrix) (field p .width)
      (scratch .inputRow) (scratch .inputCol) true captureAcc
      (by simp [field, scratch]) (by simp [field, scratch])
      (by simp [field, scratch]) (by simp [field, scratch])
      (by simp [field, scratch]) (by simp [field, scratch])
      (by simp [scratch]) (by simp [scratch]) (by simp [scratch])
      (by simp [scratch]) (by simp [scratch]) (by simp [scratch]) (by simp [scratch])
      s₄ B hsB₄ he
    simp only [hfinField, hfinRow, hfinCol, List.head?_drop] at hm
    let cm := {fetchControl captureAcc s₄.1 x with top := none}
    let A := matrixBuffers s₄.2 []
    have hm' : Program.Executes
        (matrixAccess (field p .matrix) (field p .width) (scratch .inputRow)
          (scratch .inputCol) true captureAcc)
        s₄ (cm, A) n₃ := hm
    have hAbit (k : Fin 3) : A (.inl k) = s.2 (.inl k) :=
      (matrixBuffers_unchanged _ _ _ (by simp) (by simp) (by simp) (by simp)).trans (hfinBit k)
    obtain ⟨n₄, hem, hn₄⟩ := emitSmall_runs (·.accum) cm A
    let t : State m := (cm, Function.update A reverseOutput
      ((TimeModelSpec.unary cm.accum.val).reverse ++ A reverseOutput))
    have htest : Program.Executes (test (·.ok) (.seq
        (matrixAccess (field p .matrix) (field p .width) (scratch .inputRow)
          (scratch .inputCol) true captureAcc) (emitSmall (·.accum)))) s₄ t (n₃ + n₄ + 1) :=
      .yes he (.seq hm' hem)
    have hrun := Program.Executes.seq hp (.seq hr (.seq hb₁ (.seq hb₂
      (.seq htest (show Program.Executes pass t t 1 from .atom _ _)))))
    refine ⟨t, 1 + (2 + (n₁ + (n₂ + ((n₃ + n₄ + 1) + 1)))), ?_, by omega, ?_, ?_, ?_, ?_⟩
    · simpa only [entryBranch, sequence, List.foldr_cons, List.foldr_nil] using hrun
    · rw [hEntry, hrs.2]
      cases hx : x <;> simp [t, cm, fetchControl, hx, hrs.1, captureAcc, he]
    · simpa only [t, Function.update_of_ne (bit_register_ne (by decide : (0 : Fin 3) ≠ 2))] using
        hAbit 0
    · simpa only [t, Function.update_of_ne (bit_register_ne (by decide : (1 : Fin 3) ≠ 2))] using
        hAbit 1
    · intro y hy _
      change entryCell s p i j = some y at hy
      have hx : x = some y := by rwa [hEntry, ite_eq_left hrs.2] at hy
      have ho : A reverseOutput = s.2 reverseOutput := hAbit 2
      simp only [t, Function.update_self, ho, cm, fetchControl, hx, captureAcc]

private theorem flatMap_rectangle_getElem? {α β : Type} (rows : List α)
    (cells : α → List β) (width i j : Nat)
    (hwidth : ∀ row ∈ rows, (cells row).length = width)
    (hj : j < width) :
    (rows.flatMap cells)[i * width + j]? = (rows[i]?).bind fun row => (cells row)[j]? := by
  induction rows generalizing i with
  | nil => simp
  | cons r rows ih =>
    have hr : (cells r).length = width := hwidth r (by simp)
    have hrows : ∀ row ∈ rows, (cells row).length = width := by
      intro row hm
      exact hwidth row (List.mem_cons_of_mem _ hm)
    cases i with
    | zero =>
      simpa only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero,
        Option.bind_some] using
        (List.getElem?_append_left (l₁ := cells r) (l₂ := rows.flatMap cells) (i := j)
          (by rwa [hr]))
    | succ i =>
      simp only [List.flatMap_cons, List.getElem?_cons_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by rw [hr]; omega), hr]
      rw [show i * width + width + j - width = i * width + j by omega]
      exact ih i hrows

private theorem entryCell_of_block {m : Nat} (s : State m) (p a b i j : Nat)
    (M : Block)
    (hpresent : (s.2 (.inr (field p .present))).head?.isSome = true)
    (hheight : (s.2 (.inr (field p .height))).length = b)
    (hwidth : (s.2 (.inr (field p .width))).length = a)
    (hrows : M.length = b)
    (hcells : ∀ r ∈ M, r.coefficient.length = a)
    (hmat : s.2 (.inr (field p .matrix)) =
      M.flatMap (fun r => cell r.constant :: r.coefficient.map cell)) :
    entryCell s p i j = (M[i]?).bind (fun row => (row.coefficient[j]?).map cell) := by
  unfold entryCell
  rw [hheight, hwidth, hpresent, hmat]
  by_cases hi : i < b
  · by_cases hj : j < a
    · simp only [hi, hj, decide_true, Bool.and_true, ite_true]
      rw [Nat.add_assoc, flatMap_rectangle_getElem? _ _ (a + 1) i (j + 1)]
      · cases hm : M[i]? <;> simp
      · intro r hr
        simp [hcells r hr]
      · omega
    · simp only [hi, hj, decide_true, decide_false, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ite_false]
      cases hm : M[i]? with
      | none => rfl
      | some row =>
        have hmem : row ∈ M := List.mem_of_getElem? hm
        have hnone : row.coefficient[j]? = none := List.getElem?_eq_none (by rw [hcells row hmem]; omega)
        simp [hnone]
  · have hnone : M[i]? = none := List.getElem?_eq_none (by omega)
    simp [hi, hnone]

private def readEntryArguments (m : Nat) : Reader (Nat × Nat × Nat) := fun w => do
  let (p, w) ← TimeModelSpec.readUnary w
  if p < m then
    let (i, w) ← TimeModelSpec.readUnary w
    let (j, w) ← TimeModelSpec.readUnary w
    some ((p, i, j), w)
  else none

private def entryArgumentsCode (m : Nat) : Code m :=
  .seq (readSmall m) (.seq (set (fun s => { s with prev := s.scalar }))
    (.seq (readCount (scratch .inputRow)) (readCount (scratch .inputCol))))

private theorem entryArguments_executes {m : Nat} (s : State m)
    (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) :
    ∃ t cost, Program.Executes (entryArgumentsCode m) s t cost ∧
      cost ≤ 16 * B + 21 ∧
      (∀ k, (t.2 k).length ≤ B) ∧ (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && (readEntryArguments m (s.2 input)).isSome) ∧
      (∀ p i j tail, readEntryArguments m (s.2 input) = some ((p, i, j), tail) → s.1.ok = true →
        t.1.prev.val = p ∧ (t.2 (.inr (scratch .inputRow))).length = i ∧
          (t.2 (.inr (scratch .inputCol))).length = j ∧ t.2 input = tail) ∧
      ∀ k, k ≠ input → k ≠ .inr (scratch .inputRow) → k ≠ .inr (scratch .inputCol) →
        t.2 k = s.2 k := by
  let row : Work m := scratch .inputRow
  let col : Work m := scratch .inputCol
  obtain ⟨a, na, ha, hna, hai, hao, hag, haf⟩ := readSmall_onWord m (by omega) s
  let b : State m := ({a.1 with prev := a.1.scalar}, a.2)
  have hb : Program.Executes (set (fun s => { s with prev := s.scalar })) a b 1 := .atom _ _
  obtain ⟨c, nc, hc, hnc, hci, hco, hcg, hcf⟩ := readCount_onWord row b
  obtain ⟨d, nd, hd, hnd, hdi, hdo, hdg, hdf⟩ := readCount_onWord col c
  have hrowInput : (Sum.inr row : Register m) ≠ input := by simp
  have hcolInput : (Sum.inr col : Register m) ≠ input := by simp
  have hcolRow : (Sum.inr col : Register m) ≠ .inr row := by simp [row, col, scratch]
  have hBinput := hB input
  have hBr := hB (.inr row)
  have hBc := hB (.inr col)
  have hbInput : b.2 input = a.2 input := rfl
  have hbRow : b.2 (.inr row) = s.2 (.inr row) := haf _ hrowInput
  have hcCol : c.2 (.inr col) = s.2 (.inr col) :=
    (hcf _ hcolInput hcolRow).trans (haf _ hcolInput)
  rw [hbInput, hbRow] at hnc
  rw [hcCol] at hnd
  change (c.2 input).length + (c.2 (.inr row)).length ≤ (a.2 input).length at hci
  have hbound : ∀ k, (d.2 k).length ≤ B := by
    intro k
    by_cases hI : k = input
    · subst k
      omega
    by_cases hR : k = .inr row
    · subst k
      rw [hdf _ hrowInput hcolRow.symm]
      omega
    by_cases hC : k = .inr col
    · subst k
      omega
    rw [hdf k hI hC, hcf k hI hR]
    exact (congrArg List.length (haf k hI)).le.trans (hB k)
  have hframe (k : Register m) (hI : k ≠ input) (hR : k ≠ .inr row) (hC : k ≠ .inr col) :
      d.2 k = s.2 k :=
    (hdf k hI hC).trans ((hcf k hI hR).trans (haf k hI))
  have hrun : Program.Executes (entryArgumentsCode m) s d (na + (1 + (nc + nd))) :=
    .seq ha (.seq hb (.seq hc hd))
  refine ⟨d, _, hrun, by omega, hbound, by omega, ?_, ?_, hframe⟩
  · cases hs : s.1.ok
    · simp [hs] at hao ⊢
      have hbBad : b.1.ok = false := hao
      simp [hbBad] at hco
      simp [hco] at hdo
      exact hdo
    · cases h₁ : TimeModelSpec.readUnary (s.2 input) with
      | none =>
        have haBad : b.1.ok = false := by simpa [b, hs, h₁] using hao
        simp [haBad] at hco
        simpa [hco, readEntryArguments, h₁] using hdo
      | some arg =>
        obtain ⟨p, w⟩ := arg
        by_cases hp : p < m
        · have haExact := hag p w h₁ hs hp
          have haInput : a.2 input = w := by simp [haExact]
          have hbOk : b.1.ok = true := by simp [b, haExact, hs]
          rw [hbInput, haInput, hbOk] at hco
          cases h₂ : TimeModelSpec.readUnary w with
          | none =>
            have hcBad : c.1.ok = false := by simpa [h₂] using hco
            simpa [hcBad, readEntryArguments, h₁, hp, h₂] using hdo
          | some arg =>
            obtain ⟨i, w₂⟩ := arg
            have h₂' : TimeModelSpec.readUnary (b.2 input) = some (i, w₂) := by rw [hbInput, haInput, h₂]
            have hcExact := hcg i w₂ h₂'
            have hcInput : c.2 input = w₂ := by
              simp [hcExact]
            have hcOk : c.1.ok = true := by simpa [h₂] using hco
            rw [hcInput, hcOk] at hdo
            cases h₃ : TimeModelSpec.readUnary w₂ <;>
              simpa [readEntryArguments, hs, h₁, hp, h₂, h₃] using hdo
        · have haBad : b.1.ok = false := by simpa [b, hs, h₁, hp] using hao
          simp [haBad] at hco
          simpa [hco, readEntryArguments, h₁, hp] using hdo
  · intro p i j tail hargs hs
    simp only [readEntryArguments, Option.bind_eq_bind, Option.bind_eq_some_iff] at hargs
    obtain ⟨⟨q, w⟩, h₁, hargs⟩ := hargs
    by_cases hq : q < m
    · simp only [hq, ite_true, Option.bind_eq_some_iff] at hargs
      obtain ⟨⟨i₁, w₂⟩, h₂, ⟨j₁, w₃⟩, h₃, hfin⟩ := hargs
      have he : q = p ∧ i₁ = i ∧ j₁ = j ∧ w₃ = tail := by
        simpa only [Option.some.injEq, Prod.mk.injEq, and_assoc] using hfin
      obtain ⟨hp, hi, hj, htail⟩ := he
      subst q i₁ j₁ w₃
      have haExact := hag p w h₁ hs hq
      have haInput : a.2 input = w := by simp [haExact]
      have hbPrev : b.1.prev.val = p := by
        change a.1.scalar.val = p
        rw [haExact]
        exact Nat.mod_eq_of_lt (by omega)
      have h₂' : TimeModelSpec.readUnary (b.2 input) = some (i, w₂) := by rw [hbInput, haInput, h₂]
      have hcExact := hcg i w₂ h₂'
      have hcInput : c.2 input = w₂ := by
        simp [hcExact]
      have h₃' : TimeModelSpec.readUnary (c.2 input) = some (j, tail) := by rw [hcInput, h₃]
      have hdExact := hdg j tail h₃'
      refine ⟨?_, ?_, ?_, ?_⟩
      · change d.1.prev.val = p
        rw [hdExact, hcExact]
        exact hbPrev
      · rw [hdf _ hrowInput hcolRow.symm]
        simp [hcExact]
      · change (d.2 (.inr col)).length = j
        simp [hdExact]
      · simp [hdExact]
    · simp [hq] at hargs

private def allowedEntry {m : Nat} (s : State m) (p i j : Nat) : Option (Cell m) :=
  if p ∈ allowedPrimes m then entryCell s p i j else none

private theorem entryDispatch_executes {m : Nat} (s : State m)
    (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) :
    let p := s.1.prev.val
    let i := (s.2 (.inr (scratch .inputRow))).length
    let j := (s.2 (.inr (scratch .inputCol))).length
    let entry := allowedEntry s p i j
    ∃ t cost, Program.Executes (casesSmall (·.prev)
        ((allowedPrimes m).map fun p => (p, entryBranch p)) reject) s t cost ∧
      cost ≤ 150 * B + 130 + (22 * B + 19) * B + 2 * (m + 7) + m ∧
      t.1.ok = (s.1.ok && entry.isSome) ∧ t.2 input = s.2 input ∧ t.2 output = s.2 output ∧
      (∀ x, entry = some x → s.1.ok = true →
        t.2 reverseOutput = (TimeModelSpec.unary x.val).reverse ++ s.2 reverseOutput) := by
  let p := s.1.prev.val
  let bs := (allowedPrimes m).map fun q => (q, entryBranch (m := m) q)
  have hlen : bs.length ≤ m := by
    simp only [bs, List.length_map, allowedPrimes]
    exact (List.length_filter_le ..).trans (by simp)
  by_cases hp : p ∈ allowedPrimes m
  · have hp' : s.1.prev.val ∈ allowedPrimes m := hp
    have hfind : bs.find? (fun q => p == q.1) = some (p, entryBranch p) := by
      have hf : ((allowedPrimes m).find? (fun q => p == q)).isSome :=
        List.find?_isSome.mpr ⟨p, hp, beq_self_eq_true _⟩
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hf
      have he : p = q := beq_iff_eq.mp (List.find?_some hq)
      subst q
      simp [bs, hq]
    obtain ⟨t, n, hr, hn, hok, hi, ho, he⟩ := entryBranch_executes p s B hB
    have hselected : Program.Executes
        (((bs.find? (fun q => s.1.prev.val == q.1)).map Prod.snd).getD reject) s t n := by
      simpa only [show s.1.prev.val = p from rfl, hfind, Option.map_some, Option.getD_some] using hr
    obtain ⟨k, hk, hex⟩ := casesSmall_runs (·.prev) bs reject hselected
    exact ⟨t, _, hex, by omega, by simpa only [allowedEntry, ite_eq_left hp'] using hok, hi, ho,
      by simpa only [allowedEntry, ite_eq_left hp'] using he⟩
  · have hp' : s.1.prev.val ∉ allowedPrimes m := hp
    have hfind : bs.find? (fun q => p == q.1) = none := by
      apply List.find?_eq_none.mpr
      intro q hq
      obtain ⟨q', hq', he⟩ := List.mem_map.mp hq
      subst q
      have hne : p ≠ q' := fun he => hp (he.symm ▸ hq')
      simp [hne]
    let t : State m := ({s.1 with ok := false}, s.2)
    have hr : Program.Executes reject s t 1 := .atom _ _
    have hselected : Program.Executes
        (((bs.find? (fun q => s.1.prev.val == q.1)).map Prod.snd).getD reject) s t 1 := by
      simpa only [show s.1.prev.val = p from rfl, hfind, Option.map_none, Option.getD_none] using hr
    obtain ⟨k, hk, hex⟩ := casesSmall_runs (·.prev) bs reject hselected
    exact ⟨t, _, hex, by omega, by simp [allowedEntry, hp', t], rfl, rfl, by simp [allowedEntry, hp']⟩

private def readEntryCell {m : Nat} (s : State m) : Reader (Cell m) := fun w => do
  let ((p, i, j), w) ← readEntryArguments m w
  let x ← allowedEntry s p i j
  pure (x, w)

private theorem entryCode_executes {m : Nat} (s : State m)
    (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) :
    let parsed := readEntryCell s (s.2 input)
    ∃ t cost, Program.Executes (entryCode m) s t cost ∧
      cost ≤ 166 * B + 152 + (22 * B + 19) * B + 2 * (m + 7) + m ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && parsed.isSome) ∧ t.2 output = s.2 output ∧
      (∀ x tail, parsed = some (x, tail) → s.1.ok = true → t.2 input = tail ∧
        t.2 reverseOutput = (TimeModelSpec.unary x.val).reverse ++ s.2 reverseOutput) := by
  let bs := (allowedPrimes m).map fun p => (p, entryBranch (m := m) p)
  obtain ⟨d, nd, hparse, hnd, hdB, hdi, hdo, hdExact, hframe⟩ := entryArguments_executes s B hB
  obtain ⟨t, nt, hdispatch, hnt, hto, hti, htout, htExact⟩ := entryDispatch_executes d B hdB
  have heAllowed (p i j : Nat) : allowedEntry d p i j = allowedEntry s p i j := by
    have hfield (r : FieldStack) : d.2 (.inr (field p r)) = s.2 (.inr (field p r)) :=
      hframe _ (by simp) (by simp [field, scratch]) (by simp [field, scratch])
    simp only [allowedEntry, entryCell, hfield]
  have hout : d.2 output = s.2 output := hframe _ (bit_register_ne (by decide : (1 : Fin 3) ≠ 0))
    (by simp) (by simp)
  have hreverse : d.2 reverseOutput = s.2 reverseOutput :=
    hframe _ (bit_register_ne (by decide : (2 : Fin 3) ≠ 0)) (by simp) (by simp)
  have hrun : Program.Executes (entryCode m) s t (nd + (nt + 1)) := by
    have hlast : Program.Executes (.seq (casesSmall (·.prev) bs reject) pass) d t (nt + 1) :=
      .seq hdispatch (.atom _ _)
    cases hparse with
    | seq hp hr =>
      cases hr with
      | seq hprev hords =>
        cases hords with
        | seq hi hj =>
          have h := Program.Executes.seq hp (.seq hprev (.seq hi (.seq hj hlast)))
          simpa only [entryCode, entryBranch, bs, sequence, List.foldr_cons, List.foldr_nil,
            Nat.add_assoc] using h
  refine ⟨t, _, hrun, by omega, by rwa [hti], ?_, htout.trans hout, ?_⟩
  · cases hs : s.1.ok
    · simp [hs] at hdo ⊢
      simpa only [hdo, Bool.false_and] using hto
    · cases he : readEntryArguments m (s.2 input) with
      | none =>
        simp [hs, he] at hdo
        simpa [readEntryCell, he, hdo, hs] using hto
      | some decoded =>
        rcases decoded with ⟨⟨p, i, j⟩, rest⟩
        obtain ⟨hprev, hi, hj, _⟩ := hdExact p i j rest he hs
        rw [hprev, hi, hj, heAllowed] at hto
        cases hx : allowedEntry s p i j <;> simpa [readEntryCell, he, hs, hdo, hx] using hto
  · intro x tail hread hs
    simp only [readEntryCell, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hread
    obtain ⟨⟨⟨p, i, j⟩, rest⟩, hargs, y, hallowed, hfin⟩ := hread
    have hparts : y = x ∧ rest = tail := by
      simpa only [Option.some.injEq, Prod.mk.injEq] using hfin
    obtain ⟨hy, hr⟩ := hparts
    subst y rest
    obtain ⟨hprev, hi, hj, htail⟩ := hdExact p i j tail hargs hs
    have hdOk : d.1.ok = true := by simp [hdo, hs, hargs]
    have hcell : allowedEntry d d.1.prev.val (d.2 (.inr (scratch .inputRow))).length
        (d.2 (.inr (scratch .inputCol))).length = some x := by
      rw [hprev, hi, hj, heAllowed]
      exact hallowed
    exact ⟨hti.trans htail, by rw [htExact x hcell hdOk, hreverse]⟩


private theorem readList_properties {α : Type} (r : Reader α) (Q : α → Prop)
    (hQ : ∀ {w tail x}, r w = some (x, tail) → Q x) {n : Nat} {w tail : Word} {xs : List α}
    (h : TimeModelSpec.readList r n w = some (xs, tail)) :
    xs.length = n ∧ ∀ x ∈ xs, Q x := by
  induction n generalizing w tail xs with
  | zero =>
    simp [TimeModelSpec.readList] at h
    obtain ⟨hr, _⟩ := h
    subst xs
    simp
  | succ n ih =>
    cases hr : r w with
    | none => simp [TimeModelSpec.readList, hr] at h
    | some value =>
      obtain ⟨x, rest⟩ := value
      cases hs : TimeModelSpec.readList r n rest with
      | none => simp [TimeModelSpec.readList, hr, hs] at h
      | some value =>
        obtain ⟨ys, last⟩ := value
        simp [TimeModelSpec.readList, hr, hs] at h
        obtain ⟨he, _⟩ := h
        subst xs
        obtain ⟨hlen, hy⟩ := ih hs
        refine ⟨by simp [hlen], ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · simpa [hz] using hQ hr
        · exact hy z hz

private theorem readScalar_value_lt {p x : Nat} {w tail : Word}
    (h : readScalar p w = some (x, tail)) : x < p := by
  unfold readScalar at h
  cases he : TimeModelSpec.readUnary w with
  | none => simp [he] at h
  | some value =>
    obtain ⟨y, rest⟩ := value
    by_cases hy : y < p
    · simp [he, hy] at h
      obtain ⟨heq, _⟩ := h
      simpa [heq] using hy
    · simp [he, hy] at h

private theorem readDenseRow_properties {p width : Nat} {w tail : Word} {row : MatrixRow}
    (h : readDenseRow p width w = some (row, tail)) :
    row.coefficient.length = width ∧ ∀ x ∈ row.coefficient, x < p := by
  simp only [readDenseRow, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨⟨off, rest⟩, hoff, ⟨cs, last⟩, hcs, hfin⟩ := h
  have hp := readList_properties (readScalar p) (· < p) readScalar_value_lt hcs
  have he : (⟨off, cs⟩ : MatrixRow) = row := congrArg Prod.fst (Option.some.inj hfin)
  subst row
  exact hp

private theorem readDenseBlock_properties {p width height : Nat} {w tail : Word} {rows : Block}
    (h : TimeModelSpec.readList (readDenseRow p width) height w = some (rows, tail)) :
    rows.length = height ∧ ∀ row ∈ rows, row.coefficient.length = width ∧
      ∀ x ∈ row.coefficient, x < p :=
  readList_properties _ _ readDenseRow_properties h


private theorem readDenseRow_offset_lt {p width : Nat} {w tail : Word} {row : MatrixRow}
    (h : readDenseRow p width w = some (row, tail)) : row.constant < p := by
  simp only [readDenseRow, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨⟨off, rest⟩, hoff, ⟨cs, last⟩, _, hfin⟩ := h
  have he : (⟨off, cs⟩ : MatrixRow) = row := congrArg Prod.fst (Option.some.inj hfin)
  subst row
  exact readScalar_value_lt hoff

private theorem readDenseBlock_fullProperties {p width height : Nat} {w tail : Word} {rows : Block}
    (h : TimeModelSpec.readList (readDenseRow p width) height w = some (rows, tail)) :
    rows.length = height ∧ (∀ row ∈ rows, row.coefficient.length = width) ∧
      ∀ row ∈ rows, row.constant < p ∧ ∀ x ∈ row.coefficient, x < p := by
  have hconsume := readDenseBlock_properties h
  obtain ⟨_, hoff⟩ := readList_properties _ _ readDenseRow_offset_lt h
  exact ⟨hconsume.1, fun r hr => (hconsume.2 r hr).1,
    fun r hr => ⟨hoff r hr, (hconsume.2 r hr).2⟩⟩

private def entryBankIndex (shape : Shape) (p : Nat) : Option Nat :=
  (List.range shape.length).find? fun k => (item shape k).1 == p

private def entrySuffix (shape : Shape) (mat : Matrices) : Reader Word := fun w => do
  let (p, rest) ← TimeModelSpec.readUnary w
  let k ← entryBankIndex shape p
  let (i, rest) ← TimeModelSpec.readUnary rest
  let (j, rest) ← TimeModelSpec.readUnary rest
  let block ← mat[k]?
  let row ← block[i]?
  let a ← row.coefficient[j]?
  pure (TimeModelSpec.unary a, rest)

private theorem runEntry_suffix {shape : Shape} {w dimTail entryTail : Word} {ins : List Nat}
    {mat : Matrices} (hd : readDimensions shape w = some (ins, dimTail))
    (hm : readMatrices shape ins (shape.map Prod.snd) dimTail = some (mat, entryTail)) :
    runEntry shape w = entrySuffix shape mat entryTail := by
  simp only [runEntry, hd, hm, Option.bind_eq_bind, Option.bind_some, entrySuffix, entryBankIndex]

private def entryPayload {m : Nat} (s : State m) : Reader Word := fun w =>
  (readEntryCell s w).map fun (x, tail) => (TimeModelSpec.unary x.val, tail)

private theorem entryPayload_eq_suffix {m : Nat} (s : State m) (shape : Shape) (mat : Matrices)
    (hmissing : ∀ p ∈ allowedPrimes m, entryBankIndex shape p = none →
      workContents s (field p .present) = [])
    (hfound : ∀ p k, entryBankIndex shape p = some k →
      ∃ a b M, mat[k]? = some M ∧ p ∈ allowedPrimes m ∧
        workContents s (field p .present) ≠ [] ∧
        (workContents s (field p .width)).length = a ∧
        (workContents s (field p .height)).length = b ∧
        M.length = b ∧ (∀ row ∈ M, row.coefficient.length = a) ∧
        (∀ row ∈ M, ∀ x ∈ row.coefficient, x < m + 7) ∧
        workContents s (field p .matrix) = M.flatMap (fun r =>
          cell r.constant :: r.coefficient.map cell)) :
    entryPayload s = entrySuffix shape mat := by
  funext w
  cases he : TimeModelSpec.readUnary w with
  | none => simp [entryPayload, readEntryCell, readEntryArguments, entrySuffix, he]
  | some decoded =>
    obtain ⟨p, rest⟩ := decoded
    cases hbank : entryBankIndex shape p with
    | none =>
      have hn (i j : Nat) : allowedEntry s p i j = none := by
        by_cases hp : p ∈ allowedPrimes m
        · have hNil := hmissing p hp hbank
          simp only [workContents] at hNil
          simp [allowedEntry, entryCell, hp, hNil]
        · simp [allowedEntry, hp]
      by_cases hp : p < m
      · cases hi : TimeModelSpec.readUnary rest with
        | none =>
          simp [entryPayload, readEntryCell, readEntryArguments, entrySuffix, he, hbank, hi, hp]
        | some decoded =>
          obtain ⟨i, tail⟩ := decoded
          cases hj : TimeModelSpec.readUnary tail with
          | none =>
            simp [entryPayload, readEntryCell, readEntryArguments, entrySuffix, he, hbank, hi, hj, hp]
          | some decoded =>
            obtain ⟨j, tail⟩ := decoded
            simp [entryPayload, readEntryCell, readEntryArguments, entrySuffix, he, hbank, hi, hj, hp, hn]
      · simp [entryPayload, readEntryCell, readEntryArguments, entrySuffix, he, hbank, hp]
    | some k =>
      obtain ⟨a, b, M, hM, hp, hpresent, ha, hb, hl, hc, hval, hmat⟩ := hfound p k hbank
      have hlim : p < m := (allowedPrime_spec.mp hp).1
      have hmark : (s.2 (.inr (field p .present))).head?.isSome = true := by
        cases h : workContents s (field p .present) with
        | nil => exact (hpresent h).elim
        | cons x xs => change (workContents s (field p .present)).head?.isSome = true; simp [h]
      have hmem (i j : Nat) :
          allowedEntry s p i j = (M[i]?).bind (fun row => (row.coefficient[j]?).map cell) := by
        simp only [allowedEntry, ite_eq_left hp]
        exact entryCell_of_block s p a b i j M hmark hb ha hl hc hmat
      cases hi : TimeModelSpec.readUnary rest with
      | none =>
        simp [entryPayload, readEntryCell, readEntryArguments, entrySuffix, he, hbank, hi, hlim]
      | some decoded =>
        obtain ⟨i, tail⟩ := decoded
        cases hj : TimeModelSpec.readUnary tail with
        | none =>
          simp [entryPayload, readEntryCell, readEntryArguments, entrySuffix, he, hbank, hi, hj, hlim]
        | some decoded =>
          obtain ⟨j, tail⟩ := decoded
          cases hrow : M[i]? with
          | none =>
            simp [entryPayload, readEntryCell, readEntryArguments, entrySuffix, he, hbank, hi, hj,
              hlim, hmem, hM, hrow]
          | some row =>
            cases hh : row.coefficient[j]? with
            | none =>
              simp [entryPayload, readEntryCell, readEntryArguments, entrySuffix, he, hbank, hi, hj,
                hlim, hmem, hM, hrow, hh]
            | some x =>
              have hx : (cell (m := m) x).val = x :=
                Nat.mod_eq_of_lt (hval row (List.mem_of_getElem? hrow) x (List.mem_of_getElem? hh))
              simp [entryPayload, readEntryCell, readEntryArguments, entrySuffix, he, hbank, hi, hj,
                hlim, hmem, hM, hrow, hh, hx]

private theorem entryCode_payload_runs {m : Nat} (s : State m) (B : Nat)
    (hB : ∀ k, (s.2 k).length ≤ B) :
    ∃ t n, Program.Executes (entryCode m) s t n ∧
      n ≤ 166 * B + 152 + (22 * B + 19) * B + 2 * (m + 7) + m ∧
      PayloadResult (entryPayload s) s t := by
  obtain ⟨t, n, hr, hc, hi, ho, hout, hex⟩ := entryCode_executes s B hB
  refine ⟨t, n, hr, hc, hi, ?_, hout, ?_⟩
  · rw [ho]
    cases hv : readEntryCell s (s.2 input) <;> simp [entryPayload, hv]
  · intro payload tail hr' hok
    cases hv : readEntryCell s (s.2 input) with
    | none => simp [entryPayload, hv] at hr'
    | some value =>
      rcases value with ⟨x, rest⟩
      simp [entryPayload, hv] at hr'
      obtain ⟨hpay, hrest⟩ := hr'
      subst payload tail
      exact hex x rest hv hok


private theorem banks_preserveTag {m : Nat} (body : Nat → Code m)
    (hbody : ∀ p, Program.Preserves (fun s : State m => s.1.tag) (body p)) :
    Program.Preserves (fun s : State m => s.1.tag) (banks m body) := by
  unfold banks
  induction allowedPrimes m with
  | nil => simp [sequence, pass, set, Program.Preserves, Instruction.step]
  | cons p ps ih =>
    exact ⟨⟨fun _ => rfl, hbody p, fun _ => rfl⟩, ih⟩

private theorem readCount_preservesTag {m : Nat} (dst : Work m) :
    Program.Preserves (fun s : State m => s.1.tag) (readCount dst) := by
  simp [readCount, clearWork, Program.clearStack, sequence, Program.Preserves, Instruction.step,
    pass, reject, require, set, getBit, tick, pushWork]

private theorem readBankRectangle_preservesTag {m : Nat} (p : Nat) :
    Program.Preserves (fun s : State m => s.1.tag) (readBankRectangle p) := by
  simp [readBankRectangle, readRectangle, repeatCount, copyWork, restoreOrder, clearWork, moveWork,
    Program.clearStack, Program.transferStack, sequence, Program.Preserves, Instruction.step,
    pass, reject, require, test, storeScalar, readSmall, set, getBit, pushWork, popWork, drop, peekWork]

private def dotTemps {m : Nat} : List (Register m) :=
  [.inr (scratch .inner), .inr (scratch .innerCount), .inr seekCursor, .inr seekColumn,
    .inr seekTwins, .inr seekRow]

private def dotStep (T : ScalarTable) (a : Nat) (xy : Nat × Nat) : Nat :=
  T.add a (T.mul xy.1 xy.2)

private theorem dotBody_runs {m p B : Nat} (T : ScalarTable) (s : State m)
    (x y : Nat) (hB : ∀ k, (s.2 k).length ≤ B) (hok : s.1.ok = true)
    (hx : (workContents s (field p .vector))[(workContents s (scratch .inner)).length]? =
      some (cell x))
    (hy : (workContents s (field p .matrix))[
      (workContents s (scratch .inner)).length * ((workContents s (field p .width)).length + 1) +
        (workContents s (scratch .col)).length]? = some (cell y))
    (hxB : x < m + 7) (hyB : y < m + 7)
    (hn : dotStep T s.1.accum.val (x,y) < m + 7) :
    ∃ t n, Program.Executes (pullDotBody p T) s t n ∧
      n ≤ 101 * B + 75 + (22 * B + 19) * B ∧ t.1.ok = true ∧
      t.1.accum.val = dotStep T s.1.accum.val (x,y) ∧
      (∀ k, (t.2 k).length ≤ B) ∧
      (∀ k, k ∉ dotTemps (m := m) → t.2 k = s.2 k) ∧
      workContents t (scratch .inner) = workContents s (scratch .inner) ∧
      workContents t (scratch .innerCount) = workContents s (scratch .innerCount) ∧
      t.1.rhs = s.1.rhs ∧ t.1.mark = s.1.mark := by
  have hx' : ((workContents s (field p .vector)).drop
      (if s.1.ok then (workContents s (scratch .inner)).length else 0)).head? =
      some (cell x) := by
    simpa [hok, List.head?_drop] using hx
  obtain ⟨nx, hrx, hnx⟩ := listAccess_executes (field p .vector) (scratch .inner) captureLeft
    (by simp [field, scratch]) (by simp [field, scratch]) (by simp [scratch])
    (by simp [scratch]) (by simp [scratch]) s B hB
  rw [hx'] at hrx
  let a : State m := ({s.1 with top := none, left := cell x}, accessBuffers s.2 [])
  have hrx' : Program.Executes (listAccess (field p .vector) (scratch .inner) captureLeft) s a nx := hrx
  have ha (k : Register m) (hc : k ≠ .inr seekCursor) (hs : k ≠ .inr seekColumn)
      (ht : k ≠ .inr seekTwins) : a.2 k = s.2 k :=
    accessBuffers_unchanged _ _ _ hc hs ht
  have haB : ∀ k, (a.2 k).length ≤ B := accessBuffers_bound _ _ _ hB (Nat.zero_le _)
  have hai : workContents a (scratch .inner) = workContents s (scratch .inner) :=
    ha _ (by simp [scratch]) (by simp [scratch]) (by simp [scratch])
  have haj : workContents a (scratch .col) = workContents s (scratch .col) :=
    ha _ (by simp [scratch]) (by simp [scratch]) (by simp [scratch])
  have haw : workContents a (field p .width) = workContents s (field p .width) :=
    ha _ (by simp [field, scratch]) (by simp [field, scratch]) (by simp [field, scratch])
  have ham : workContents a (field p .matrix) = workContents s (field p .matrix) :=
    ha _ (by simp [field, scratch]) (by simp [field, scratch]) (by simp [field, scratch])
  have hy' : ((workContents a (field p .matrix)).drop
      ((workContents a (scratch .inner)).length *
        ((workContents a (field p .width)).length + 1) +
        (workContents a (scratch .col)).length + false.toNat)).head? = some (cell y) := by
    rw [List.head?_drop, hai, haj, haw, ham, Bool.toNat_false, Nat.add_zero]
    exact hy
  obtain ⟨ny, hry, hny⟩ := matrixAccess_executes
    (field p .matrix) (field p .width) (scratch .inner) (scratch .col) false captureRight
    (by simp [field, scratch]) (by simp [field, scratch]) (by simp [field, scratch])
    (by simp [field, scratch]) (by simp [field, scratch]) (by simp [field, scratch])
    (by simp [scratch]) (by simp [scratch]) (by simp [scratch]) (by simp [scratch])
    (by simp [scratch]) (by simp [scratch]) (by simp [scratch]) a B haB hok
  rw [hy'] at hry
  let b : State m := ({a.1 with top := none, right := cell y}, matrixBuffers a.2 [])
  have hry' : Program.Executes (matrixAccess (field p .matrix) (field p .width)
      (scratch .inner) (scratch .col) false captureRight) a b ny := hry
  let t : State m := ({b.1 with accum := cell (dotStep T s.1.accum.val (x,y))}, b.2)
  have h₀ : (cell x : Cell m).val = x := Nat.mod_eq_of_lt hxB
  have h₁ : (cell y : Cell m).val = y := Nat.mod_eq_of_lt hyB
  have ht : Program.Executes (accumulation T) b t 1 := by
    have he := Program.Executes.atom (.load (fun c : Control m =>
      {c with accum := cell (T.add c.accum.val (T.mul c.left.val c.right.val))})) b
    simpa [accumulation, set, Instruction.step, t, b, a, h₀, h₁, dotStep] using he
  have hrun : Program.Executes (pullDotBody p T) s t (nx + (ny + 2)) :=
    .seq hrx' (.seq hry' (.seq ht (.atom _ _)))
  have htb : ∀ k, (t.2 k).length ≤ B :=
    workPut_bound _ _ _ _ (accessBuffers_bound _ _ _ haB (Nat.zero_le _)) (Nat.zero_le _)
  have hframe (k : Register m) (hc : k ≠ .inr seekCursor) (hs : k ≠ .inr seekColumn)
      (ht : k ≠ .inr seekTwins) (hr : k ≠ .inr seekRow) : t.2 k = s.2 k :=
    (matrixBuffers_unchanged _ _ _ hc hs ht hr).trans (ha _ hc hs ht)
  refine ⟨t, _, hrun, by omega, hok, Nat.mod_eq_of_lt hn, htb, ?_,
    hframe _ (by simp [scratch]) (by simp [scratch]) (by simp [scratch])
      (by simp [scratch]),
    hframe _ (by simp [scratch]) (by simp [scratch]) (by simp [scratch])
      (by simp [scratch]), rfl, rfl⟩
  intro k hk
  simp only [dotTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  exact hframe k hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2

/-- Invariant for the offset or coefficient column dot product. The row
ordinal and iteration budget sum to the height, and the accumulator contains
the dot product of the completed prefix. -/
private structure DotInvariant {m : Nat} (B : Nat) (T : ScalarTable)
    (s : State m) (pairs : List (Nat × Nat)) (i : Nat) (d : State m) : Prop where
  bounded : ∀ k, (d.2 k).length ≤ B
  frame : ∀ k, k ∉ dotTemps (m := m) → d.2 k = s.2 k
  index : (workContents d (scratch .inner)).length = i
  balance : i + (workContents d (scratch .innerCount)).length = pairs.length
  accum : d.1.accum.val = (pairs.take i).foldl (dotStep T) 0
  rhs : d.1.rhs = s.1.rhs
  mark : d.1.mark = s.1.mark

private theorem pullDotColumn_runs {m p B : Nat} (T : ScalarTable) (s : State m)
    (pairs : List (Nat × Nat))
    (hB : ∀ k, (s.2 k).length ≤ B) (hok : s.1.ok = true)
    (hlen : (workContents s (field p .height)).length = pairs.length)
    (hlookup : ∀ i x y, pairs[i]? = some (x,y) →
      (workContents s (field p .vector))[i]? = some (cell x) ∧
      (workContents s (field p .matrix))[
        i * ((workContents s (field p .width)).length + 1) +
          (workContents s (scratch .col)).length]? = some (cell y) ∧
      x < m + 7 ∧ y < m + 7)
    (hsafe : ∀ a x y, a < m + 7 → x < m + 7 → y < m + 7 →
      dotStep T a (x,y) < m + 7) :
    ∃ t n, Program.Executes (pullDotColumn p T) s t n ∧
      n ≤ (101 * B + 80 + (22 * B + 19) * B) * pairs.length + 20 * B + 17 ∧
      t.1.ok = true ∧ DotInvariant B T s pairs pairs.length t := by
  let i : Work m := scratch .inner
  let sn : Work m := scratch .innerCount
  let height : Work m := field p .height
  let bodyCost := 101 * B + 75 + (22 * B + 19) * B
  let inv := DotInvariant B T s pairs
  have hiSn : (Sum.inr i : Register m) ≠ .inr sn := by simp [i, sn, scratch]
  have hiTw : (Sum.inr i : Register m) ≠ .inr (scratch .twins) := by simp [i, scratch]
  have hSnTw : (Sum.inr sn : Register m) ≠ .inr (scratch .twins) := by simp [sn, scratch]
  have hHI : (Sum.inr height : Register m) ≠ .inr i := by simp [height, i, field, scratch]
  let start : State m := ({s.1 with accum := 0}, s.2)
  let clear := clearedWork i start
  have hclearH : workContents clear height = workContents s height := by
    change Function.update s.2 (.inr i) [] (.inr height) = _
    exact Function.update_of_ne hHI [] s.2
  have hclearB : ∀ k, (clear.2 k).length ≤ B := workPut_bound _ _ _ _ hB (Nat.zero_le _)
  let seed := loopSeed height sn clear
  have hseedInv : inv 0 seed := by
    constructor
    · exact workPut_bound _ _ _ _
        (workPut_bound _ _ _ _ hclearB (hclearB (.inr height))) (Nat.zero_le _)
    · intro k hk
      have hi : k ≠ .inr i := fun h => hk (h ▸ by simp [dotTemps, i])
      have hs : k ≠ .inr sn := fun h => hk (h ▸ by simp [dotTemps, sn])
      have ht : k ≠ .inr (scratch .twins) := fun h => hk (h ▸ by simp [dotTemps])
      change Function.update (Function.update (Function.update s.2 (.inr i) [])
        (.inr sn) (workContents clear height)) (.inr (scratch .twins)) [] k = _
      simp only [Function.update_of_ne hi, Function.update_of_ne hs, Function.update_of_ne ht]
    · change (Function.update (Function.update (Function.update s.2 (.inr i) [])
        (.inr sn) (workContents clear height)) (.inr (scratch .twins)) [] (.inr i)).length = _
      simp only [Function.update_of_ne hiTw, Function.update_of_ne hiSn, Function.update_self,
        List.length_nil]
    · change 0 + (Function.update (Function.update (Function.update s.2 (.inr i) [])
        (.inr sn) (workContents clear height)) (.inr (scratch .twins)) [] (.inr sn)).length = _
      simp only [Nat.zero_add, Function.update_of_ne hSnTw, Function.update_self, hclearH]
      exact hlen
    · rfl
    · rfl
    · rfl
  have hstep : ∀ j d, inv j d → d.1.ok = true →
      (workContents d sn).length > 0 →
      ∃ e n, Program.Executes (pullDotBody p T) (dropSnapshot sn d) e n ∧
        inv (j + 1) (peekSnapshot sn (tickedWork i e)) ∧ e.1.ok = true ∧
        workContents e sn = (workContents d sn).tail ∧ n ≤ bodyCost := by
    intro j d hd hdo hpos
    have hj : j < pairs.length := by
      have he := hd.balance
      change j + (workContents d sn).length = pairs.length at he
      omega
    generalize hxy : pairs[j] = xy
    obtain ⟨x,y⟩ := xy
    have hpair : pairs[j]? = some (x,y) := by
      rw [List.getElem?_eq_getElem hj, hxy]
    obtain ⟨hx, hy, hxB, hyB⟩ := hlookup j x y hpair
    let u := dropSnapshot sn d
    have hu (k : Register m) (h : k ≠ .inr sn) : u.2 k = d.2 k := Function.update_of_ne h _ _
    have hus : workContents u sn = (workContents d sn).tail := by
      change Function.update d.2 (.inr sn) (workContents d sn).tail (.inr sn) = _
      exact Function.update_self _ _ _
    have hui : (workContents u i).length = j := by
      change (u.2 (.inr i)).length = _
      rw [hu _ hiSn]
      exact hd.index
    have huB : ∀ k, (u.2 k).length ≤ B := by
      have he := hd.bounded (.inr sn)
      exact workPut_bound _ _ _ _ hd.bounded (by rw [List.length_tail]; omega)
    have hframe (k : Register m) (h : k ∉ dotTemps (m := m)) : u.2 k = s.2 k :=
      (hu k (fun e => h (e ▸ by simp [dotTemps, sn]))).trans (hd.frame k h)
    have hvec : (workContents u (field p .vector))[(workContents u i).length]? = some (cell x) := by
      rw [hui]
      change (u.2 (.inr (field p .vector)))[j]? = _
      rw [hframe _ (by simp [dotTemps, field, scratch])]
      exact hx
    have hmat : (workContents u (field p .matrix))[
        (workContents u i).length * ((workContents u (field p .width)).length + 1) +
          (workContents u (scratch .col)).length]? = some (cell y) := by
      rw [hui]
      change (u.2 (.inr (field p .matrix)))[j * ((u.2 (.inr (field p .width))).length + 1) +
        (u.2 (.inr (scratch .col))).length]? = _
      rw [hframe (.inr (field p .matrix)) (by simp [dotTemps, field, scratch]),
        hframe (.inr (field p .width)) (by simp [dotTemps, field, scratch]),
        hframe (.inr (scratch .col)) (by simp [dotTemps, scratch])]
      exact hy
    obtain ⟨e, n, he, hn, heo, ha, heb, hef, hei, hes, her, hem⟩ :=
      dotBody_runs T u x y huB hdo hvec hmat hxB hyB
        (hsafe _ _ _ u.1.accum.isLt hxB hyB)
    have hcount : workContents e sn = (workContents d sn).tail := hes.trans hus
    refine ⟨e, n, he, ?_, heo, hcount, hn⟩
    let next := peekSnapshot sn (tickedWork i e)
    change inv (j + 1) next
    have hnext : ∀ k, k ≠ .inr i → next.2 k = e.2 k := by
      intro k hk
      exact Function.update_of_ne hk _ _
    have hnexti : workContents next i = 0 :: workContents e i := by
      change Function.update e.2 (.inr i) (0 :: workContents e i) (.inr i) = _
      exact Function.update_self _ _ _
    have hnextsz : (workContents next i).length = j + 1 := by
      rw [hnexti, List.length_cons, hei, hui]
    constructor
    · intro k
      by_cases hk : k = .inr i
      · subst k
        change (workContents next i).length ≤ B
        rw [hnextsz]
        exact (Nat.succ_le_of_lt hj).trans (hlen.symm ▸ hB (.inr height))
      · rw [hnext k hk]
        exact heb k
    · intro k hk
      rw [hnext k (fun h => hk (h ▸ by simp [dotTemps, i])), hef k hk, hframe k hk]
    · exact hnextsz
    · have hs := hd.balance
      change j + (workContents d sn).length = _ at hs
      change j + 1 + (next.2 (.inr sn)).length = _
      rw [hnext _ hiSn.symm, ← show workContents e sn = e.2 (.inr sn) from rfl,
        hcount, List.length_tail]
      omega
    · change e.1.accum.val = _
      rw [ha, List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons,
        List.foldl_nil, hxy]
      change dotStep T d.1.accum.val (x,y) = _
      rw [hd.accum]
    · exact her.trans hd.rhs
    · exact hem.trans hd.mark
  obtain ⟨t, n, ht, hinv, ho, hsn, hn⟩ := forIndex_indexed_exec height i sn
    (pullDotBody p T) inv bodyCost
    (by simp [height, sn, field, scratch]) (by simp [height, field, scratch])
    (by simp [sn, scratch]) (by simp [height, i, field, scratch])
    (by simp [i, sn, scratch]) hstep start hseedInv hok
  change inv (workContents s height).length t at hinv
  rw [hlen] at hinv
  refine ⟨t, 1 + n, .seq (.atom _ _) ht, ?_, ho, hinv⟩
  have hcopy : copyCost height sn clear ≤ 17 * B + 9 := by
    have hh := hclearB (.inr height)
    have hs := hclearB (.inr sn)
    have hw := hclearB (.inr (scratch .twins))
    change (workContents clear height).length ≤ B at hh
    change (workContents clear sn).length ≤ B at hs
    change (workContents clear (scratch .twins)).length ≤ B at hw
    dsimp only [copyCost]
    omega
  have hi : (workContents start i).length ≤ B := hB (.inr i)
  change n ≤ 3 * (workContents start i).length + 2 +
    (copyCost height sn clear + (bodyCost + 5) * (workContents s height).length + 5) at hn
  rw [hlen] at hn
  have he : bodyCost + 5 = 101 * B + 80 + (22 * B + 19) * B := by dsimp [bodyCost]; omega
  rw [he] at hn
  omega

private theorem scalarLookup_lt {p : Nat} (hp : p.Prime) (op : ScalarOp) (a b : Nat) :
    ((((List.finRange p).map fun x => (List.finRange p).map fun y =>
      @scalarEntry p ⟨hp⟩ op x y)[a]?).getD [])[b]?.getD 0 < p := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases ha : a < p
  · by_cases hb : b < p
    · have hentry := ZMod.val_lt (op.eval (a : ZMod p) (b : ZMod p))
      simpa [ha, hb, scalarEntry] using hentry
    · simpa [ha, hb] using hp.pos
  · simpa [ha] using hp.pos

private theorem scalarTable_add_lt {p : Nat} (hp : p.Prime) (a b : Nat) :
    (makeScalarTable p hp).add a b < p :=
  scalarLookup_lt hp .add a b

private theorem scalarTable_sub_lt {p : Nat} (hp : p.Prime) (a b : Nat) :
    (makeScalarTable p hp).sub a b < p :=
  scalarLookup_lt hp .sub a b

private def rawMatrixCell (r : MatrixRow) : Nat → Nat
  | 0 => r.constant
  | j + 1 => item r.coefficient j

/-- Interpret a concrete matrix bank with the offset in raw column zero.
The chosen column is allowed to be the offset of a zero-width block. -/
private theorem pullDotColumn_block_runs {m p B a b j : Nat} (hp : p.Prime) (hpm : p < m)
    (s : State m) (M : Block) (f : List Nat) (hB : ∀ k, (s.2 k).length ≤ B)
    (hok : s.1.ok = true) (hj : j ≤ a)
    (hheight : (workContents s (field p .height)).length = b)
    (hwidth : (workContents s (field p .width)).length = a)
    (hcol : (workContents s (scratch .col)).length = j)
    (hM : M.length = b) (hf : f.length = b)
    (hvec : workContents s (field p .vector) = f.map cell)
    (hmat : workContents s (field p .matrix) =
      M.flatMap (fun r => cell r.constant :: r.coefficient.map cell))
    (hshape : ∀ r ∈ M, r.coefficient.length = a)
    (hvalues : ∀ r ∈ M, r.constant < p ∧ ∀ v ∈ r.coefficient, v < p)
    (hfvalues : ∀ v ∈ f, v < p) :
    ∃ t n, Program.Executes (pullDotColumn p (makeScalarTable p hp)) s t n ∧
      n ≤ (101 * B + 80 + (22 * B + 19) * B) * b + 20 * B + 17 ∧
      t.1.ok = true ∧
      t.1.accum.val = dot (makeScalarTable p hp) f (M.map (fun r => rawMatrixCell r j)) ∧
      t.1.rhs = s.1.rhs ∧ t.1.mark = s.1.mark ∧
      (∀ k, (t.2 k).length ≤ B) ∧
      (∀ k, k ∉ dotTemps (m := m) → t.2 k = s.2 k) := by
  let pairs := f.zip (M.map (fun r => rawMatrixCell r j))
  have hplen : pairs.length = b := by simp [pairs, hM, hf]
  have hpheight : (workContents s (field p .height)).length = pairs.length :=
    hheight.trans hplen.symm
  have hlookup : ∀ i x y, pairs[i]? = some (x,y) →
      (workContents s (field p .vector))[i]? = some (cell x) ∧
      (workContents s (field p .matrix))[
        i * ((workContents s (field p .width)).length + 1) +
          (workContents s (scratch .col)).length]? = some (cell y) ∧
      x < m + 7 ∧ y < m + 7 := by
    intro i x y hxy
    have hib : i < b := by
      have hi := (List.getElem?_eq_some_iff.mp hxy).choose
      rwa [hplen] at hi
    have hif : i < f.length := by rwa [hf]
    have hiM : i < M.length := by rwa [hM]
    have hip : i < pairs.length := by rwa [hplen]
    have hpair : (f[i], rawMatrixCell M[i] j) = (x,y) := by
      rw [List.getElem?_eq_getElem hip] at hxy
      simpa [pairs] using Option.some.inj hxy
    obtain ⟨hx, hy⟩ := Prod.mk.inj hpair
    have hvec' : (workContents s (field p .vector))[i]? = some (cell x) := by
      rw [hvec, List.getElem?_map, List.getElem?_eq_getElem hif, Option.map_some, hx]
    have hin : M[i] ∈ M := List.getElem_mem _
    have hxfb : x < m + 7 := (hx ▸ hfvalues f[i] (List.getElem_mem _)).trans (by omega)
    have hmraw : (workContents s (field p .matrix))[
        i * ((workContents s (field p .width)).length + 1) +
          (workContents s (scratch .col)).length]? = some (cell y) := by
      rw [hwidth, hcol, hmat, flatMap_rectangle_getElem? _ _ (a+1) i j,
        List.getElem?_eq_getElem hiM, Option.bind_some, ← hy]
      · cases j with
        | zero => rfl
        | succ j =>
          have hj' : j < M[i].coefficient.length := by rw [hshape _ hin]; omega
          simp [rawMatrixCell, item, List.getElem?_eq_getElem hj']
      · intro r hr
        simp [hshape r hr]
      · omega
    have hyb : y < m + 7 := by
      rw [← hy]
      cases j with
      | zero => exact (hvalues _ hin).1.trans (by omega)
      | succ j =>
        have hj' : j < M[i].coefficient.length := by rw [hshape _ hin]; omega
        rw [rawMatrixCell, item, List.getElem?_eq_getElem hj', Option.getD_some]
        exact ((hvalues _ hin).2 _ (List.getElem_mem _)).trans (by omega)
    exact ⟨hvec', hmraw, hxfb, hyb⟩
  have hsafe : ∀ a x y, a < m + 7 → x < m + 7 → y < m + 7 →
      dotStep (makeScalarTable p hp) a (x,y) < m + 7 := by
    intro a x y _ _ _
    exact (scalarTable_add_lt hp _ _).trans (by omega)
  obtain ⟨t, n, hr, hn, hgood, hi⟩ :=
    pullDotColumn_runs (p := p) (makeScalarTable p hp) s pairs hB hok hpheight hlookup hsafe
  have ha : t.1.accum.val = dot (makeScalarTable p hp) f
      (M.map (fun r => rawMatrixCell r j)) := by
    rw [hi.accum, List.take_length]
    unfold dot
    rfl
  rw [hplen] at hn
  exact ⟨t, n, hr, hn, hgood, ha, hi.rhs, hi.mark, hi.bounded, hi.frame⟩

private def readMatrixPrefix (m : Nat) : Reader (Shape × List Nat × Matrices) := fun w => do
  let (shape, rest) ← readShape (dictionaries m) w
  let (ins, rest) ← readDimensions shape rest
  let (M, rest) ← readMatrices shape ins (shape.map Prod.snd) rest
  pure ((shape, ins, M), rest)

private def MatrixCache {m : Nat} (shape : Shape) (ins : List Nat) (M : Matrices) (s : State m) : Prop :=
  (∀ p, p ∈ shape.map Prod.fst → p ∈ allowedPrimes m) ∧
  (∀ p ∈ allowedPrimes m, workContents s (field p .present) ≠ [] ↔ p ∈ shape.map Prod.fst) ∧
  ins.length = shape.length ∧ M.length = shape.length ∧
  ∀ (idx p a b : Nat) (rows : Block), shape[idx]? = some (p, b) → ins[idx]? = some a → M[idx]? = some rows →
    (workContents s (field p .width)).length = a ∧
    (workContents s (field p .height)).length = b ∧
    rows.length = b ∧ (∀ row ∈ rows, row.coefficient.length = a) ∧
    (∀ row ∈ rows, row.constant < p ∧ ∀ x ∈ row.coefficient, x < p) ∧
    workContents s (field p .matrix) = rows.flatMap rowCells

private theorem readKeyed_results {α : Type} (read : Nat → Reader α) (keys : List Nat) (w : Word) :
    readBy (readKeyed read) keys w =
      (readBy read keys w).map (fun (xs, tail) => (keys.zip xs, tail)) := by
  induction keys generalizing w with
  | nil => rfl
  | cons p ps ih =>
    cases h : read p w with
    | none => simp [readBy, readKeyed, h]
    | some pair =>
      obtain ⟨x, mid⟩ := pair
      rw [show readBy (readKeyed read) (p :: ps) w =
          (readBy (readKeyed read) ps mid).map (fun (xs, tail) => ((p, x) :: xs, tail)) by
        simp [readBy, readKeyed, h, Option.map_eq_bind]]
      rw [ih]
      cases hrest : readBy read ps mid <;> simp [readBy, h, hrest]

private theorem shapeFind_of_mem {shape : Shape} {p b : Nat}
    (h : (shape.map Prod.fst).Nodup) (hp : (p, b) ∈ shape) :
    shape.find? (fun item => p == item.1) = some (p, b) := by
  induction shape with
  | nil => simp at hp
  | cons x xs ih =>
    obtain ⟨q, n⟩ := x
    have htail : (xs.map Prod.fst).Nodup := (List.nodup_cons.mp h).2
    rcases List.mem_cons.mp hp with hhead | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
      simp
    · have hne : p ≠ q := by
        intro he
        subst q
        exact (List.nodup_cons.mp h).1 (List.mem_map.mpr ⟨(p, b), hm, rfl⟩)
      simp [List.find?_cons, hne, ih htail hm]

private theorem rectangleReaders_readMatrices {m : Nat} (s : State m) (shape : Shape)
    (ins : List Nat) (hlen : ins.length = shape.length)
    (hwidth : ∀ p a, (p, a) ∈ (shape.map Prod.fst).zip ins →
      (workContents s (field p .width)).length = a)
    (hheight : ∀ p b, (p, b) ∈ shape → (workContents s (field p .height)).length = b) (w : Word) :
    readBy (bankRectangleReader s) (shape.map Prod.fst) w =
      readMatrices shape ins (shape.map Prod.snd) w := by
  induction shape generalizing ins w with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, b⟩ := x
    cases ins with
    | nil => simp at hlen
    | cons a as =>
      have hwa := hwidth p a (by simp)
      have hhb := hheight p b (by simp)
      have htail := ih as
        (by simpa using hlen)
        (fun q c hc => hwidth q c (by simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]; exact .inr hc))
        (fun q c hc => hheight q c (List.mem_cons_of_mem _ hc))
      have hhead : bankRectangleReader s p = TimeModelSpec.readList (readDenseRow p a) b := by
        simp [bankRectangleReader, hwa, hhb]
      simp only [List.map_cons, List.zip_cons_cons, readMatrices, readBy, hhead, htail,
        readDenseRow]
      rfl

private theorem readMatrices_at {shape : Shape} {ins : List Nat} {w tail : Word} {M : Matrices}
    (hlen : ins.length = shape.length)
    (h : readMatrices shape ins (shape.map Prod.snd) w = some (M, tail)) :
    M.length = shape.length ∧
      ∀ (idx p a b : Nat) (rows : Block), shape[idx]? = some (p, b) → ins[idx]? = some a →
        M[idx]? = some rows → ∃ x y, TimeModelSpec.readList (readDenseRow p a) b x = some (rows, y) := by
  induction shape generalizing ins w tail M with
  | nil =>
    simp [readMatrices, readBy] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons item items ih =>
    obtain ⟨q, n⟩ := item
    cases ins with
    | nil => simp at hlen
    | cons c cs =>
      change (do
        let (block, rest) ← TimeModelSpec.readList (readDenseRow q c) n w
        let (blocks, end') ← readMatrices items cs (items.map Prod.snd) rest
        some (block :: blocks, end')) = some (M, tail) at h
      cases hhead : TimeModelSpec.readList (readDenseRow q c) n w with
      | none => simp [hhead] at h
      | some pair =>
        obtain ⟨block, next⟩ := pair
        cases htail : readMatrices items cs (items.map Prod.snd) next with
        | none => simp [hhead, htail] at h
        | some pair =>
          obtain ⟨blocks, last⟩ := pair
          simp [hhead, htail] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hm, hf⟩ := ih (by simpa using hlen) htail
          constructor
          · simp [hm]
          · intro idx p a b rows hp ha hr
            cases idx with
            | zero =>
              simp at hp ha hr
              obtain ⟨rfl, rfl⟩ := hp
              subst a rows
              exact ⟨w, next, hhead⟩
            | succ j => exact hf j p a b rows hp ha hr

private theorem visitPorts_untouched {m : Nat} (k : Fin 3) (hk : k ≠ 0)
    (body : Nat → Code m) (hbody : ∀ p, (.inl k : Register m) ∉ (body p).registers) :
    (.inl k : Register m) ∉ (banks m body).registers := by
  unfold banks
  induction allowedPrimes m with
  | nil => simp [sequence, pass, set, Program.registers, Instruction.registers]
  | cons p ps ih =>
    change (.inl k : Register m) ∉
      (ifPresent p (body p)).registers ++ (sequence (ps.map (fun p => ifPresent p (body p)))).registers
    simp only [List.mem_append, not_or]
    exact ⟨by simp [ifPresent, peekWork, test, pass, set, Program.registers, Instruction.registers, hbody p], ih⟩

private theorem widthPorts_untouched {m : Nat} (k : Fin 3) (hk : k ≠ 0) :
    (.inl k : Register m) ∉ (banks m (fun p => readCount (field p .width))).registers := by
  apply visitPorts_untouched k hk
  intro p
  simp [readCount, clearWork, Program.clearStack, sequence, Program.registers, Instruction.registers,
    pass, reject, require, set, getBit, tick, pushWork, input, hk]

private theorem matrixPorts_untouched {m : Nat} (k : Fin 3) (hk : k ≠ 0) :
    (.inl k : Register m) ∉ (banks m readBankRectangle).registers := by
  apply visitPorts_untouched k hk
  intro p
  simp [readBankRectangle, readRectangle, repeatCount, copyWork, restoreOrder, clearWork, moveWork,
    Program.clearStack, Program.transferStack, sequence, Program.registers, Instruction.registers,
    pass, reject, require, test, storeScalar, readSmall, set, getBit, pushWork, popWork, drop, peekWork,
    input, hk]

private noncomputable def headerPolynomial (m : Nat) : Polynomial Nat :=
  (20 * Polynomial.X + Polynomial.C (allowedPrimes m).length + 25) * Polynomial.X +
    30 * Polynomial.X + 25

private noncomputable def widthPolynomial (m : Nat) : Polynomial Nat :=
  visitPolynomial (6 * Polynomial.X + 7) (allowedPrimes m).length

private noncomputable def rectanglePolynomial : Polynomial Nat :=
  3 * Polynomial.X + 2 + (20 * (17 * Polynomial.X + 14 +
    ((4 * Polynomial.X + 16) * Polynomial.X + 21 * Polynomial.X + 30) * Polynomial.X) +
    25 * Polynomial.X + 17)

private noncomputable def matrixPolynomial (m : Nat) : Polynomial Nat :=
  visitPolynomial rectanglePolynomial (allowedPrimes m).length

private noncomputable def prefixPolynomial (m : Nat) : Polynomial Nat :=
  let h := headerPolynomial m
  let w := (widthPolynomial m).comp (2 * Polynomial.X)
  let a := (matrixPolynomial m).comp (2 * Polynomial.X + w)
  h + w + a + 1

private theorem rectanglePolynomial_eval (B : Nat) :
    rectanglePolynomial.eval B = bankRectangleCost B := by
  simp [rectanglePolynomial, bankRectangleCost, rectangleCost]

/-- The shared input prefix reads the header, unary widths and dense blocks
before either operation accesses its operands. The bound applies to partial
and malformed prefixes as well as complete blocks. -/
private theorem readMatrixPrefix_executes {m : Nat} (s : State m) (B : Nat)
    (hok : s.1.ok = true) (hprev : s.1.prev.val = 0)
    (hempty : ∀ k, k ≠ input → s.2 k = []) (hin : (s.2 input).length ≤ B) :
    ∃ t n, Program.Executes (readMatrixPrefixCode m) s t n ∧
      n ≤ (prefixPolynomial m).eval B ∧
      t.1.ok = (readMatrixPrefix m (s.2 input)).isSome ∧ t.2 output = [] ∧
      ∀ shape ins M rest, readMatrixPrefix m (s.2 input) = some ((shape, ins, M), rest) →
        t.2 input = rest ∧ t.1.tag = s.1.tag ∧ t.2 reverseOutput = [] ∧ MatrixCache shape ins M t := by
  have hs (k : Register m) : (s.2 k).length ≤ B := by
    by_cases h : k = input
    · subst k
      exact hin
    · rw [hempty k h]
      exact Nat.zero_le _
  obtain ⟨d, i, hr, hi, _, hdOk, hdGood, hdSize, hdFrame⟩ := readHeader_onWord s hprev B hs
  obtain ⟨u, j, hw, hj, huFrame, _, huOk, huGood⟩ := readWidthBanks_executes d (2 * B) hdSize
  let W := (widthPolynomial m).eval (2 * B)
  have hwidthBound : j ≤ W := by
    simpa [W, widthPolynomial, visitPolynomial_eval] using hj
  have huSize (k : Register m) : (u.2 k).length ≤ 2 * B + W :=
    (hw.stack_length_le k).trans (Nat.add_le_add (hdSize k) hwidthBound)
  obtain ⟨t, l, hm, hl, htFrame, _, htOk, htGood⟩ := readMatrixBanks_executes u (2 * B + W) huSize
  have hmatBound : l ≤ (matrixPolynomial m).eval (2 * B + W) := by
    simpa [matrixPolynomial, visitPolynomial_eval, rectanglePolynomial_eval] using hl
  have htime : i + (j + (l + 1)) ≤ (prefixPolynomial m).eval B := by
    have hheader : i ≤ (headerPolynomial m).eval B := by simpa [headerPolynomial] using hi
    simp only [prefixPolynomial, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    change i + (j + (l + 1)) ≤
      (headerPolynomial m).eval B + W + (matrixPolynomial m).eval (2 * B + W) + 1
    omega
  have hport (k : Fin 3) (hk : k ≠ 0) : t.2 (.inl k) = [] := by
    have hd := hdFrame (.inl k) (by simp [HeaderUntouched, input, hk]) (by simp) (by simp) (by simp)
    exact (hm.untouched (matrixPorts_untouched k hk)).trans
      ((hw.untouched (widthPorts_untouched k hk)).trans
        (hd.trans (hempty _ (by simp [input, hk]))))
  refine ⟨t, i + (j + (l + 1)), .seq hr (.seq hw (.seq hm (.atom _ _))), htime, ?_⟩
  suffices h : (t.1.ok = (readMatrixPrefix m (s.2 input)).isSome) ∧
      (∀ shape ins M rest, readMatrixPrefix m (s.2 input) = some ((shape, ins, M), rest) →
        t.2 input = rest ∧ t.1.tag = s.1.tag ∧ t.2 reverseOutput = [] ∧ MatrixCache shape ins M t) from
    ⟨h.1, hport 1 (by decide), h.2⟩
  let H := readShape (dictionaries m) (s.2 input)
  have hdOk' : d.1.ok = H.isSome := by simpa [H, hok] using hdOk
  rcases hH : H with _ | ⟨shape, rest⟩
  · have hdNo : d.1.ok = false := by simp [hdOk', hH]
    change readShape (dictionaries m) (s.2 input) = none at hH
    have huNo : u.1.ok = false := by simpa [hdNo] using huOk
    have htNo : t.1.ok = false := by simpa [huNo] using htOk
    have hprefix : readMatrixPrefix m (s.2 input) = none := by simp [readMatrixPrefix, hH]
    simp [htNo, hprefix]
  obtain ⟨hdIn, hdTag, hheader, horder⟩ := hdGood shape rest hH hok
  have hdYes : d.1.ok = true := by simp [hdOk', hH]
  change readShape (dictionaries m) (s.2 input) = some (shape, rest) at hH
  have hmark p (hp : p ∈ allowedPrimes m) :
      workContents d (field p .present) ≠ [] ↔ p ∈ shape.map Prod.fst :=
    (headerBankEffect_present_iff hheader hp (hempty _ (by simp [input]))).symm
  have hmarked : (allowedPrimes m).filter (markedBank d) = shape.map Prod.fst :=
    markedBanks_header hheader horder (fun _ _ => hempty _ (by simp [input]))
  have hallowed (p : Nat) (hp : p ∈ shape.map Prod.fst) : p ∈ allowedPrimes m := by
    rw [← hmarked] at hp
    exact (List.mem_filter.mp hp).1
  have hprimeNodup : (shape.map Prod.fst).Nodup := by
    rw [← hmarked]
    exact (allowedPrimes_nodup m).filter _
  let wid := readBy (readPresentBank (markedBank d) (fun _ => TimeModelSpec.readUnary))
    (allowedPrimes m) (d.2 input)
  have hwEq : wid.map (fun (xs, tail) => (bankEntries (allowedPrimes m) xs, tail)) =
      (readDimensions shape rest).map (fun (xs, tail) => ((shape.map Prod.fst).zip xs, tail)) := by
    dsimp only [wid]
    rw [readPresentBanks_filter, hmarked, hdIn, readKeyed_results, readBy_const]
    simp [readDimensions]
  change u.1.ok = (d.1.ok && wid.isSome) at huOk
  change ∀ xs tail, wid = some (xs, tail) → d.1.ok = true →
    u.2 input = tail ∧ bankDataMatches _ u (allowedPrimes m) xs at huGood
  cases hwD : readDimensions shape rest with
  | none =>
    have hwNone : wid = none := by cases hv : wid <;> simp [hv, hwD] at hwEq ⊢
    have huNo : u.1.ok = false := by simpa [hwNone] using huOk
    have htNo : t.1.ok = false := by simpa [huNo] using htOk
    have hprefix : readMatrixPrefix m (s.2 input) = none := by simp [readMatrixPrefix, hH, hwD]
    simp [htNo, hprefix]
  | some pair =>
    obtain ⟨ins, middle⟩ := pair
    have hlen : ins.length = shape.length := by
      have h := readList_properties TimeModelSpec.readUnary (fun _ => True) (fun _ => trivial) hwD
      exact h.1
    obtain ⟨xs, hxs, hwEntries⟩ : ∃ xs, wid = some (xs, middle) ∧
        bankEntries (allowedPrimes m) xs = (shape.map Prod.fst).zip ins := by
      cases hv : wid with
      | none => simp [hv, hwD] at hwEq
      | some pair =>
        obtain ⟨xs, next⟩ := pair
        simp [hv, hwD] at hwEq
        obtain ⟨he, rfl⟩ := hwEq
        exact ⟨xs, rfl, he⟩
    obtain ⟨huIn, huWidths⟩ := huGood xs middle hxs hdYes
    have huYes : u.1.ok = true := by simp [huOk, hdYes, hxs]
    have hwidth (p a : Nat) (hpa : (p, a) ∈ (shape.map Prod.fst).zip ins) :
        (workContents u (field p .width)).length = a := by
      have hp : p ∈ shape.map Prod.fst := List.of_mem_zip hpa |>.1
      have hx := bankDataMatches_mem huWidths (hwEntries ▸ hpa)
      rw [hx (hallowed p hp), List.length_replicate]
    have hheight (p b : Nat) (hpb : (p, b) ∈ shape) :
        (workContents u (field p .height)).length = b := by
      have hp := hallowed p (List.mem_map.mpr ⟨(p,b), hpb, rfl⟩)
      rw [huFrame p .height (by decide),
        headerBankEffect_height hp hheader (shapeFind_of_mem hprimeNodup hpb), List.length_replicate]
    have humark : markedBank u = markedBank d := by
      funext p
      simp only [markedBank, huFrame p .present (by decide)]
    let matrix := readBy (readPresentBank (markedBank u) (bankRectangleReader u))
      (allowedPrimes m) (u.2 input)
    have hmatrixEq : matrix.map (fun (ys, tail) => (bankEntries (allowedPrimes m) ys, tail)) =
        (readMatrices shape ins (shape.map Prod.snd) middle).map
          (fun (blocks, tail) => ((shape.map Prod.fst).zip blocks, tail)) := by
      dsimp only [matrix]
      rw [readPresentBanks_filter, humark, hmarked, huIn, readKeyed_results,
        rectangleReaders_readMatrices u shape ins hlen hwidth hheight]
    change t.1.ok = (u.1.ok && matrix.isSome) at htOk
    change ∀ ys tail, matrix = some (ys, tail) → u.1.ok = true →
      t.2 input = tail ∧ bankDataMatches _ t (allowedPrimes m) ys at htGood
    cases hmat : readMatrices shape ins (shape.map Prod.snd) middle with
    | none =>
      have hnone : matrix = none := by cases he : matrix <;> simp [he, hmat] at hmatrixEq ⊢
      have htNo : t.1.ok = false := by simpa [hnone, huYes] using htOk
      have hprefix : readMatrixPrefix m (s.2 input) = none :=
        by simp [readMatrixPrefix, hH, hwD, hmat]
      simp [htNo, hprefix]
    | some pair =>
      obtain ⟨M, last⟩ := pair
      obtain ⟨ys, hys, hmEntries⟩ : ∃ ys, matrix = some (ys, last) ∧
          bankEntries (allowedPrimes m) ys = (shape.map Prod.fst).zip M := by
        cases hv : matrix with
        | none => simp [hv, hmat] at hmatrixEq
        | some pair =>
          obtain ⟨ys, next⟩ := pair
          simp [hv, hmat] at hmatrixEq
          obtain ⟨he, rfl⟩ := hmatrixEq
          exact ⟨ys, rfl, he⟩
      obtain ⟨htIn, htBanks⟩ := htGood ys last hys huYes
      have htYes : t.1.ok = true := by simp [htOk, huYes, hys]
      have hprefix : readMatrixPrefix m (s.2 input) = some ((shape, ins, M), last) :=
        by simp [readMatrixPrefix, hH, hwD, hmat]
      refine ⟨by simp [htYes, hprefix], ?_⟩
      intro a ns mats tail h
      rw [hprefix] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
      have htTag := hm.preserved (fun d => d.1.tag) (banks_preserveTag _ readBankRectangle_preservesTag)
      have huTag := hw.preserved (fun d => d.1.tag) (banks_preserveTag _ fun _ => readCount_preservesTag _)
      have hmarkT (p : Nat) (hp : p ∈ allowedPrimes m) :
          workContents t (field p .present) ≠ [] ↔ p ∈ shape.map Prod.fst := by
        rw [htFrame p .present (by decide), huFrame p .present (by decide), hmark p hp]
      obtain ⟨hMlen, hMparse⟩ := readMatrices_at hlen hmat
      refine ⟨htIn, htTag.trans (huTag.trans hdTag), hport 2 (by decide),
        hallowed, hmarkT, hlen, hMlen, ?_⟩
      intro idx p a b rows hshape ha hb
      have hp : (shape.map Prod.fst)[idx]? = some p := by simp [hshape]
      have hpShape := List.mem_of_getElem? hshape
      have hpAllowed := hallowed p (List.mem_of_getElem? hp)
      have hwMem : (p, a) ∈ (shape.map Prod.fst).zip ins :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hp, ha⟩)
      have hmMem : (p, rows) ∈ (shape.map Prod.fst).zip M :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hp, hb⟩)
      have hh := hheight p b hpShape
      have hw := hwidth p a hwMem
      obtain ⟨x, y, hxy⟩ := hMparse idx p a b rows hshape ha hb
      obtain ⟨hlength, hwidths, hrows⟩ := readDenseBlock_fullProperties hxy
      have hstore := bankDataMatches_mem htBanks (hmEntries ▸ hmMem)
      refine ⟨by rwa [htFrame p .width (by decide)], by rwa [htFrame p .height (by decide)],
        hlength, hwidths, hrows, hstore hpAllowed⟩


private def supportedTag (tag : Nat) : Prop := tag ∈ ([1, 5] : List Nat)

local instance (tag : Nat) : Decidable (supportedTag tag) :=
  inferInstanceAs (Decidable (tag ∈ ([1, 5] : List Nat)))

private def readSupportedTag : Reader Nat := fun w => do
  let (tag, rest) ← TimeModelSpec.readUnary w
  if supportedTag tag then some (tag, rest) else none

private def pullSuffix (m : Nat) (shape : Shape) (ins : List Nat) (M : Matrices) : Reader Word := fun w => do
  let (row, rest) ← readRow shape w
  let out ← pullRowNumeric (dictionaries m) shape ins M row
  pure (encodeRow out, rest)

private def operationSuffix (m tag : Nat) (shape : Shape) (ins : List Nat) (M : Matrices) : Reader Word :=
  if tag = 1 then entrySuffix shape M else pullSuffix m shape ins M

private def operationCode (m tag : Nat) : Code m :=
  if tag = 1 then entryCode m else pullCode m

private theorem dispatch_unsupported {m tag : Nat} {shape : Shape} (h : ¬ supportedTag tag) :
    dispatch (dictionaries m) shape tag = fun _ => none := by
  unfold dispatch
  split
  · exact False.elim (h (by simp [supportedTag]))
  · exact False.elim (h (by simp [supportedTag]))
  · rfl

private theorem supportedTag_cases {tag : Nat} (h : supportedTag tag) :
    tag = 1 ∨ tag = 5 := by
  simpa [supportedTag] using h

private theorem runWordOption_prefix (m : Nat) (w : Word) :
    runWordOption m w = (do
      let (tag, start) ← readSupportedTag w
      let ((shape, ins, M), rest) ← readMatrixPrefix m start
      let (out, tail) ← operationSuffix m tag shape ins M rest
      if tail.isEmpty then some (true :: out) else none) := by
  cases hu : TimeModelSpec.readUnary w with
  | none => simp [runWordOption, readSupportedTag, hu]
  | some entry =>
    obtain ⟨tag, rest⟩ := entry
    by_cases ht : supportedTag tag
    · rcases supportedTag_cases ht with rfl | rfl
      · simp only [runWordOption, readSupportedTag, hu, ht, readMatrixPrefix, dispatch, runEntry,
          operationSuffix, entrySuffix, entryBankIndex, if_true, Option.bind_eq_bind, Option.bind_some,
          Option.bind_assoc, Option.pure_def]
      · simp only [runWordOption, readSupportedTag, hu, ht, readMatrixPrefix, dispatch, runPull,
          operationSuffix, pullSuffix, if_true, Option.bind_eq_bind, Option.bind_some,
          Option.bind_assoc, Option.pure_def, show (5 : Nat) ≠ 1 from by decide, if_false]
    · cases hr : readShape (dictionaries m) rest <;>
        simp [runWordOption, readSupportedTag, hu, ht, hr, dispatch_unsupported ht]

private theorem readSupportedTag_runs (m : Nat) (w : Word) :
    ∃ u v s n, Program.Executes (readSmall 6) (initialData m w) u n ∧
      Program.Executes (set (fun c => {c with tag := c.scalar})) u v 1 ∧
      Program.Executes (require (fun c => [1, 5].contains c.tag.val)) v s 2 ∧
      n ≤ 4 * w.length + 6 ∧ (s.2 input).length ≤ w.length ∧
      s.1.ok = (readSupportedTag w).isSome ∧
      (∀ k, k ≠ input → s.2 k = []) ∧
      (∀ tag rest, readSupportedTag w = some (tag, rest) →
        s.2 input = rest ∧ s.1.tag.val = tag ∧ s.1.prev.val = 0 ∧ supportedTag tag) := by
  let start := initialData m w
  have hinput : start.2 input = w := initialData_input m w
  have hok : start.1.ok = true := rfl
  obtain ⟨u, n, hu, hcost, hsize, ha, hgood, hframe⟩ :=
    readSmall_onWord 6 (by omega : 6 ≤ m + 7) start
  rw [hinput] at hcost hsize ha hgood
  let c := {u.1 with tag := u.1.scalar}
  let accept : Control m → Bool := fun x => [1, 5].contains x.tag.val
  let v : State m := (c, u.2)
  let s : State m := ({c with ok := c.ok && accept c}, u.2)
  have hsv : Program.Executes (set (fun c => {c with tag := c.scalar})) u v 1 := .atom _ _
  have hvs : Program.Executes (require accept) v s 2 := require_runs accept c u.2
  have hsOK : s.1.ok = (readSupportedTag w).isSome := by
    cases h : TimeModelSpec.readUnary w with
    | none => simp [s, c, ha, readSupportedTag, h]
    | some result =>
      obtain ⟨tag, tail⟩ := result
      by_cases hlt : tag < 6
      · have hv : c.tag.val = tag := by
          change u.1.scalar.val = tag
          rw [hgood tag tail h hok hlt]
          exact Nat.mod_eq_of_lt (by omega)
        have huOK : u.1.ok = true := by simp [ha, hok, h, hlt]
        have haccept : accept c = decide (supportedTag tag) := by simp [accept, hv, supportedTag]
        change (u.1.ok && accept c) = _
        by_cases ht : supportedTag tag <;> simp [huOK, haccept, ht, readSupportedTag, h]
      · have ht : ¬ supportedTag tag := by
          intro hm
          rcases supportedTag_cases hm with rfl | rfl <;> omega
        simp [s, c, ha, h, hlt, ht, readSupportedTag]
  refine ⟨u, v, s, n, hu, hsv, hvs, hcost, hsize, hsOK, ?_, ?_⟩
  · intro k hki
    exact (hframe k hki).trans (initialData_noninput m w k hki)
  · intro tag rest hr
    cases h : TimeModelSpec.readUnary w with
    | none => simp [readSupportedTag, h] at hr
    | some result =>
      obtain ⟨j, tail⟩ := result
      by_cases hj : supportedTag j
      · simp [readSupportedTag, h, hj] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hlt : j < 6 := by rcases supportedTag_cases hj with rfl | rfl <;> omega
        have hue := hgood j tail h hok hlt
        simp [s, c, hue, Nat.mod_eq_of_lt (show j < m + 7 by omega), cell, hj, start, initialData_control]
      · simp [readSupportedTag, h, hj] at hr

private theorem operation_dispatch_runs {m tag : Nat} (htag : supportedTag tag)
    {s t : State m} (hval : s.1.tag.val = tag) {n : Nat}
    (h : Program.Executes (operationCode m tag) s t n) :
    ∃ k, k ≤ 2 ∧ Program.Executes
      (casesSmall (·.tag) [(1, entryCode m), (5, pullCode m)] reject) s t (n + k) := by
  have hr :
      Program.Executes
        ((([(1, entryCode m), (5, pullCode m)] : List (Nat × Code m)).find?
          (fun i => s.1.tag.val == i.1)).map Prod.snd |>.getD reject) s t n := by
    rcases supportedTag_cases htag with rfl | rfl <;>
      simpa [hval, operationCode] using h
  exact casesSmall_runs (·.tag) [(1, entryCode m), (5, pullCode m)] reject hr

private theorem preCommit_pipeline (m : Nat) (prefixBound operationBound : Polynomial Nat)
    (matrixState : Shape → List Nat → Matrices → State m → Prop)
    (hprefix : ∀ (s : State m) (B : Nat), s.1.ok = true → s.1.prev.val = 0 →
      (∀ k, k ≠ input → s.2 k = []) → (s.2 input).length ≤ B →
      ∃ t n, Program.Executes (readMatrixPrefixCode m) s t n ∧ n ≤ prefixBound.eval B ∧
        t.1.ok = (readMatrixPrefix m (s.2 input)).isSome ∧ t.2 output = [] ∧
        (∀ shape ins M rest, readMatrixPrefix m (s.2 input) = some ((shape, ins, M), rest) →
          t.2 input = rest ∧ t.1.tag = s.1.tag ∧ t.2 reverseOutput = [] ∧ matrixState shape ins M t))
    (hoperation : ∀ (tag : Nat) (shape : Shape) (ins : List Nat) (M : Matrices)
        (s : State m) (B : Nat), supportedTag tag →
        s.1.ok = true → s.2 output = [] → s.2 reverseOutput = [] →
        matrixState shape ins M s → (∀ k, (s.2 k).length ≤ B) →
      ∃ t n, Program.Executes (operationCode m tag) s t n ∧ n ≤ operationBound.eval B ∧
        t.1.ok = (operationSuffix m tag shape ins M (s.2 input)).isSome ∧ t.2 output = [] ∧
        (∀ payload tail, operationSuffix m tag shape ins M (s.2 input) = some (payload, tail) →
          t.2 input = tail ∧ t.2 reverseOutput = payload.reverse)) :
    HasPortMachine (runWord m) := by
  let bound : Polynomial Nat := 4 * Polynomial.X + 15 + prefixBound +
    operationBound.comp (Polynomial.X + prefixBound)
  apply densePolyTime_of_body m bound
  intro w
  have hbound :
      bound.eval w.length = 4 * w.length + 15 + prefixBound.eval w.length +
        operationBound.eval (w.length + prefixBound.eval w.length) := by
    simp [bound, Polynomial.eval_comp]
  obtain ⟨u, v, s, i, hread, hset, hrequire, hi, hsize, hok, hframe, hgood⟩ :=
    readSupportedTag_runs m w
  have houtput : s.2 output = [] := hframe _ (bit_register_ne (by decide : (1 : Fin 3) ≠ 0))
  cases htag : readSupportedTag w with
  | none =>
    have hOK : s.1.ok = false := by simp [hok, htag]
    have hskip (p : Code m) : Program.Executes (test (·.ok) p) s s 2 :=
      .no hOK (.atom _ _)
    have hr : Program.Executes (preCommit m) (initialData m w) s (i + 8) :=
      .seq hread (.seq hset (.seq hrequire (.seq (hskip _) (.seq (hskip _) (.atom _ _)))))
    refine ⟨s, i + 8, hr, by rw [hbound]; omega, ?_⟩
    simp [commitWord, hOK, houtput, runWord, runWordOption_prefix, htag]
  | some record =>
    obtain ⟨tag, start⟩ := record
    obtain ⟨hsin, hsval, hprev, htagLegal⟩ := hgood tag start htag
    have hsOK : s.1.ok = true := by simp [hok, htag]
    obtain ⟨t, j, hfront, hj, htOK, htOutput, htgood⟩ :=
      hprefix s w.length hsOK hprev hframe hsize
    have hsize' (k : Register m) : (t.2 k).length ≤ w.length + prefixBound.eval w.length := by
      apply (hfront.stack_length_le k).trans
      refine Nat.add_le_add ?_ hj
      by_cases he : k = input
      · subst k
        exact hsize
      · rw [hframe k he]
        exact Nat.zero_le _
    rw [hsin] at htOK htgood
    cases hmatrix : readMatrixPrefix m start with
    | none =>
      have hOK : t.1.ok = false := by simp [htOK, hmatrix]
      have hskip (p : Code m) : Program.Executes (test (·.ok) p) t t 2 :=
        .no hOK (.atom _ _)
      have he :
          Program.Executes (preCommit m) (initialData m w) t (i + (1 + (2 + ((j + 1) + (2 + 1))))) :=
        .seq hread (.seq hset (.seq hrequire (.seq (.yes hsOK hfront) (.seq (hskip _) (.atom _ _)))))
      refine ⟨t, _, he, by rw [hbound]; omega, ?_⟩
      simp [commitWord, hOK, htOutput, runWord, runWordOption_prefix, htag, hmatrix]
    | some pair =>
      obtain ⟨⟨shape, ins, M⟩, rest⟩ := pair
      obtain ⟨htIn, htTag, htStage, htState⟩ := htgood shape ins M rest hmatrix
      have htOK' : t.1.ok = true := by simp [htOK, hmatrix]
      obtain ⟨d, k, hd, hk, hdOK, hdOutput, hdgood⟩ :=
        hoperation tag shape ins M t (w.length + prefixBound.eval w.length) htagLegal
          htOK' htOutput htStage htState hsize'
      obtain ⟨l, hl, hdispatch⟩ := operation_dispatch_runs htagLegal
        (show t.1.tag.val = tag by rw [htTag, hsval]) hd
      have hrun : Program.Executes (preCommit m) (initialData m w) d
          (i + (1 + (2 + ((j + 1) + (((k + l) + 1) + 1))))) :=
        .seq hread
          (.seq hset (.seq hrequire (.seq (.yes hsOK hfront) (.seq (.yes htOK' hdispatch) (.atom _ _)))))
      refine ⟨d, _, hrun, by rw [hbound]; omega, ?_⟩
      rw [htIn] at hdOK hdgood
      cases hres : operationSuffix m tag shape ins M rest with
      | none =>
        have hOK : d.1.ok = false := by simp [hdOK, hres]
        simp [commitWord, hOK, hdOutput, runWord, runWordOption_prefix, htag, hmatrix, hres]
      | some pair =>
        obtain ⟨payload, tail⟩ := pair
        obtain ⟨hdin, hdStage⟩ := hdgood payload tail hres
        have hOK : d.1.ok = true := by simp [hdOK, hres]
        cases tail <;>
          simp [commitWord, hOK, hdOutput, hdin, hdStage, runWord, runWordOption_prefix,
            htag, hmatrix, hres]

private theorem entryBankIndex_some {shape : Shape} {p k : Nat}
    (hk : entryBankIndex shape p = some k) :
    ∃ h : k < shape.length, shape[k].1 = p := by
  have hlt : k < shape.length := List.mem_range.mp (List.mem_of_find?_eq_some hk)
  have hkey : (item shape k).1 = p :=
    beq_iff_eq.mp (List.find?_some (p := fun k => (item shape k).1 == p) hk)
  refine ⟨hlt, ?_⟩
  simpa only [item, List.getElem?_eq_getElem hlt, Option.getD_some] using hkey

private theorem entryBankIndex_none {shape : Shape} {p : Nat}
    (hk : entryBankIndex shape p = none) : p ∉ shape.map Prod.fst := by
  intro hm
  obtain ⟨item₀, hmem, he⟩ := List.mem_map.mp hm
  obtain ⟨i, hget⟩ := List.get_of_mem hmem
  have hfalse := List.find?_eq_none.mp hk i.val (List.mem_range.mpr i.isLt)
  change ¬ ((item shape i.val).1 == p) = true at hfalse
  have hkey : (item shape i.val).1 = p := by
    change shape[i.val]'i.isLt = item₀ at hget
    simp only [item, List.getElem?_eq_getElem i.isLt, Option.getD_some, hget]
    exact he
  exact hfalse (beq_iff_eq.mpr hkey)

private theorem entryPayload_eq_cached {m : Nat} (s : State m) (shape : Shape)
    (ins : List Nat) (mat : Matrices) (hc : MatrixCache shape ins mat s) :
    entryPayload s = entrySuffix shape mat := by
  obtain ⟨hdomain, hmem, hlenIns, hlenMat, hdata⟩ := hc
  apply entryPayload_eq_suffix
  · intro p hp hn
    by_contra hne
    exact entryBankIndex_none hn ((hmem p hp).mp hne)
  · intro p k hk
    obtain ⟨hlt, hp⟩ := entryBankIndex_some hk
    have hkI : k < ins.length := by omega
    have hkM : k < mat.length := by omega
    let a := ins[k]'hkI
    let b := (shape[k]'hlt).2
    let M := mat[k]'hkM
    have hh : shape[k]? = some (p, b) := by
      rw [List.getElem?_eq_getElem hlt]
      exact congrArg some (Prod.ext hp rfl)
    have hi : ins[k]? = some a := List.getElem?_eq_getElem hkI
    have hm : mat[k]? = some M := List.getElem?_eq_getElem hkM
    have hps : p ∈ shape.map Prod.fst := by
      rw [← hp]
      exact List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩
    have hallow := hdomain p hps
    obtain ⟨hwa, hhb, hlen, hw, hv, hmat⟩ := hdata k p a b M hh hi hm
    have hscalar : ∀ row ∈ M, ∀ x ∈ row.coefficient, x < m + 7 := by
      intro row hrow x hx
      exact ((hv row hrow).2 x hx).trans ((allowedPrime_spec.mp hallow).1.trans (by omega))
    exact ⟨a, b, M, hm, hallow, (hmem p hallow).mpr hps, hwa, hhb, hlen, hw, hscalar, hmat⟩

private theorem entryCode_cached_runs {m : Nat} (s : State m) (shape : Shape)
    (ins : List Nat) (mat : Matrices) (hc : MatrixCache shape ins mat s)
    (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) :
    ∃ t n, Program.Executes (entryCode m) s t n ∧
      n ≤ 166 * B + 152 + (22 * B + 19) * B + 2 * (m + 7) + m ∧
      PayloadResult (entrySuffix shape mat) s t := by
  simpa only [entryPayload_eq_cached s shape ins mat hc] using entryCode_payload_runs s B hB


private def coefficientTemps {m : Nat} : List (Register m) :=
  [.inr (scratch .col), .inr (scratch .colCount), .inr (scratch .coefficients)] ++ dotTemps

private structure CoefficientInvariant {m : Nat} (B a : Nat) (s : State m)
    (f : Nat → Nat) (j : Nat) (d : State m) : Prop where
  bounded : ∀ k, (d.2 k).length ≤ B
  frame : ∀ k, k ∉ coefficientTemps (m := m) → d.2 k = s.2 k
  index : (workContents d (scratch .col)).length = j
  balance : j + (workContents d (scratch .colCount)).length = a
  coefficients : workContents d (scratch .coefficients) = ((List.range j).map (cell ∘ f)).reverse
  mark : d.1.mark = !((workContents d (scratch .coefficients)).all fun x => x.val == 0)
  rhs : d.1.rhs = s.1.rhs

/-- Accumulate each coefficient in reverse, using the output height to run
each dot product and the input width to count the new coefficients. -/
private theorem pullCoefficients_runs {m p B a : Nat} (T : ScalarTable) (s : State m)
    (f : Nat → Nat) (bound : Nat) (hB : ∀ k, (s.2 k).length ≤ B)
    (hok : s.1.ok = true)
    (hwidth : (workContents s (field p .width)).length = a)
    (hcol : workContents s (scratch .col) = [])
    (hcoeff : workContents s (scratch .coefficients) = []) (hmark : s.1.mark = false)
    (hdot : ∀ j < a, ∀ d : State m, (∀ k, (d.2 k).length ≤ B) → d.1.ok = true →
      (∀ k, k ∉ coefficientTemps (m := m) → d.2 k = s.2 k) →
      (workContents d (scratch .col)).length = j + 1 →
      ∃ t n, Program.Executes (pullDotColumn p T) d t n ∧ n ≤ bound ∧ t.1.ok = true ∧
        t.1.accum.val = f j ∧ t.1.rhs = d.1.rhs ∧ t.1.mark = d.1.mark ∧
        (∀ k, (t.2 k).length ≤ B) ∧ (∀ k, k ∉ dotTemps (m := m) → t.2 k = d.2 k)) :
    ∃ t n, Program.Executes (pullCoefficients p T) s t n ∧
      n ≤ (bound + 8) * a + 17 * B + 14 ∧ t.1.ok = true ∧
      CoefficientInvariant B a s f a t := by
  let idx : Work m := scratch .col
  let snap : Work m := scratch .colCount
  let res : Work m := scratch .coefficients
  let wid : Work m := field p .width
  let inv := CoefficientInvariant B a s f
  have hwB : a ≤ B := hwidth ▸ hB (.inr wid)
  have hiS : (Sum.inr idx : Register m) ≠ .inr snap := by simp [idx, snap, scratch]
  have hrS : (Sum.inr res : Register m) ≠ .inr snap := by simp [res, snap, scratch]
  have hiR : (Sum.inr idx : Register m) ≠ .inr res := by simp [idx, res, scratch]
  have hsT : (Sum.inr snap : Register m) ≠ .inr (scratch .twins) := by simp [snap, scratch]
  have hiT : (Sum.inr idx : Register m) ≠ .inr (scratch .twins) := by simp [idx, scratch]
  have hrT : (Sum.inr res : Register m) ≠ .inr (scratch .twins) := by simp [res, scratch]
  have hiD : (Sum.inr idx : Register m) ∉ dotTemps := by simp [idx, scratch, dotTemps]
  have hsD : (Sum.inr snap : Register m) ∉ dotTemps := by simp [snap, scratch, dotTemps]
  have hrD : (Sum.inr res : Register m) ∉ dotTemps := by simp [res, scratch, dotTemps]
  have hframe (k : Register m) (hk : k ∉ coefficientTemps (m := m)) :
      k ≠ .inr idx ∧ k ≠ .inr snap ∧ k ≠ .inr res ∧ k ∉ dotTemps := by
    simpa only [coefficientTemps, idx, snap, res, List.cons_append, List.nil_append,
      List.mem_cons, not_or] using hk
  let seed := loopSeed wid snap s
  have hseedI : workContents seed idx = [] := by
    change Function.update (Function.update s.2 (.inr snap) (workContents s wid))
      (.inr (scratch .twins)) [] (.inr idx) = _
    simp only [Function.update_of_ne hiT, Function.update_of_ne hiS]
    exact hcol
  have hseedR : workContents seed res = [] := by
    change Function.update (Function.update s.2 (.inr snap) (workContents s wid))
      (.inr (scratch .twins)) [] (.inr res) = _
    simp only [Function.update_of_ne hrT, Function.update_of_ne hrS]
    exact hcoeff
  have hseed : inv 0 seed := by
    constructor
    · exact workPut_bound _ _ _ _ (workPut_bound _ _ _ _ hB (hB (.inr wid))) (Nat.zero_le _)
    · intro k hk
      have hkt : k ≠ .inr (scratch .twins) :=
        fun he => (hframe k hk).2.2.2 (he ▸ by simp [dotTemps])
      change Function.update (Function.update s.2 (.inr snap) (workContents s wid))
        (.inr (scratch .twins)) [] k = _
      simp only [Function.update_of_ne hkt, Function.update_of_ne (hframe k hk).2.1]
    · rw [hseedI]; rfl
    · change 0 + (Function.update (Function.update s.2 (.inr snap) (workContents s wid))
        (.inr (scratch .twins)) [] (.inr snap)).length = _
      simp only [Nat.zero_add, Function.update_of_ne hsT, Function.update_self]
      exact hwidth
    · rw [hseedR]; rfl
    · change s.1.mark = !((workContents seed res).all _)
      simp [hseedR, hmark]
    · rfl
  have hstep : ∀ j d, inv j d → d.1.ok = true → (workContents d snap).length > 0 →
      ∃ e c, Program.Executes (pullCoeffBody p T) (dropSnapshot snap d) e c ∧
        inv (j + 1) (peekSnapshot snap e) ∧ e.1.ok = true ∧
        workContents e snap = (workContents d snap).tail ∧ c ≤ bound + 4 := by
    intro j d hd hdo hlen
    have hcount := hd.balance
    change j + (workContents d snap).length = a at hcount
    have hja : j < a := by omega
    have hnextB : j + 1 ≤ B := (Nat.succ_le_of_lt hja).trans hwB
    let dropD := dropSnapshot snap d
    let u := tickedWork idx dropD
    have hu (k : Register m) (hi : k ≠ .inr idx) (hs : k ≠ .inr snap) :
        u.2 k = d.2 k := by
      change Function.update (Function.update d.2 (.inr snap) (workContents d snap).tail)
        (.inr idx) (0 :: workContents dropD idx) k = _
      simp only [Function.update_of_ne hi, Function.update_of_ne hs]
    have hui : (workContents u idx).length = j + 1 := by
      change (Function.update (Function.update d.2 (.inr snap) (workContents d snap).tail)
        (.inr idx) (0 :: workContents dropD idx) (.inr idx)).length = _
      have hi := hd.index
      change (d.2 (.inr idx)).length = _ at hi
      simp only [Function.update_self, List.length_cons, dropD, dropSnapshot, Instruction.step,
        workContents, Function.update_of_ne hiS, hi]
    have hus : workContents u snap = (workContents d snap).tail := by
      change Function.update (Function.update d.2 (.inr snap) (workContents d snap).tail)
        (.inr idx) (0 :: workContents dropD idx) (.inr snap) = _
      simp only [Function.update_of_ne hiS.symm, Function.update_self]
    have huB : ∀ k, (u.2 k).length ≤ B := by
      intro k
      by_cases hi : k = .inr idx
      · subst k
        change (workContents u idx).length ≤ B
        rwa [hui]
      by_cases hs : k = .inr snap
      · subst k
        change (workContents u snap).length ≤ B
        rw [hus, List.length_tail]
        exact (Nat.sub_le _ _).trans (hd.bounded (.inr snap))
      rw [hu k hi hs]
      exact hd.bounded k
    have huF (k : Register m) (hk : k ∉ coefficientTemps (m := m)) : u.2 k = s.2 k :=
      (hu k (hframe k hk).1 (hframe k hk).2.1).trans (hd.frame k hk)
    obtain ⟨v, n, hv, hn, hvo, hva, hvr, hvm, hvB, hvF⟩ := hdot j hja u huB hdo huF hui
    let pushed := Function.update v.2 (.inr res) (v.1.accum :: workContents v res)
    let e : State m := ({v.1 with mark := v.1.mark || v.1.accum.val != 0}, pushed)
    let next := peekSnapshot snap e
    have hr : Program.Executes (pullCoeffBody p T) dropD e (1 + (n + 3)) :=
      .seq (.atom _ _) (.seq hv (.seq (.atom _ _) (.seq (.atom _ _) (.atom _ _))))
    have hkeep (k : Register m) (hk : k ≠ .inr res) : next.2 k = v.2 k :=
      Function.update_of_ne hk _ _
    have hres : workContents next res = v.1.accum :: workContents d res := by
      change pushed (.inr res) = _
      simp only [pushed, Function.update_self]
      change _ :: v.2 (.inr res) = _ :: d.2 (.inr res)
      rw [hvF _ hrD, hu _ hiR.symm hrS]
    have hnewStack : workContents next res = ((List.range (j+1)).map (cell ∘ f)).reverse := by
      rw [hres, List.range_succ, List.map_append, List.reverse_append, ← hd.coefficients]
      have hx : v.1.accum = cell (f j) := by
        apply Fin.ext
        rw [hva]
        exact (Nat.mod_eq_of_lt (hva ▸ v.1.accum.isLt)).symm
      simp [hx, res]
    have hnextI : (workContents next idx).length = j+1 := by
      change (next.2 (.inr idx)).length = _
      rw [hkeep _ hiR, hvF _ hiD]
      exact hui
    have hnextS : workContents next snap = (workContents d snap).tail := by
      change next.2 (.inr snap) = _
      rw [hkeep _ hrS.symm, hvF _ hsD]
      exact hus
    refine ⟨e, _, hr, ?_, hvo, hnextS, by omega⟩
    constructor
    · intro k
      by_cases hk : k = .inr res
      · subst k
        change (workContents next res).length ≤ B
        rw [hnewStack, List.length_reverse, List.length_map, List.length_range]
        exact hnextB
      · rw [hkeep _ hk]
        exact hvB k
    · intro k hk
      rw [hkeep _ (hframe k hk).2.2.1, hvF _ (hframe k hk).2.2.2, huF k hk]
    · exact hnextI
    · rw [hnextS, List.length_tail]
      omega
    · exact hnewStack
    · change (v.1.mark || (v.1.accum.val != 0)) =
        !((workContents next res).all (fun x => x.val == 0))
      rw [hvm]
      change (d.1.mark || (v.1.accum.val != 0)) = _
      rw [hd.mark, hres, List.all_cons]
      simp only [bne, Bool.not_and]
      exact Bool.or_comm _ _
    · exact hvr.trans hd.rhs
  obtain ⟨t, n, hr, hi, ht, _, hn⟩ := repeatCount_indexed_exec wid snap
    (pullCoeffBody p T) inv (bound + 4)
    (by simp [wid, snap, field, scratch]) (by simp [wid, field, scratch])
    (by simp [snap, scratch]) hstep 0 s hseed hok
  rw [Nat.zero_add, hwidth] at hi
  refine ⟨t, n, hr, ?_, ht, hi⟩
  rw [hwidth, Nat.add_assoc bound 4 4] at hn
  simp only [show (4 : Nat) + 4 = 8 by decide] at hn
  have hCopy : copyCost wid snap s ≤ 17 * B + 9 := by
    have h₁ := hB (.inr wid)
    have h₂ := hB (.inr snap)
    have h₃ := hB (.inr (scratch .twins))
    change (workContents s wid).length ≤ B at h₁
    change (workContents s snap).length ≤ B at h₂
    change (workContents s (scratch .twins)).length ≤ B at h₃
    dsimp only [copyCost]
    omega
  omega

private theorem dot_lt {p : Nat} (hp : p.Prime) (xs ys : List Nat) :
    dot (makeScalarTable p hp) xs ys < p := by
  have hfold (pairs : List (Nat × Nat)) (a : Nat) (ha : a < p) :
      pairs.foldl (dotStep (makeScalarTable p hp)) a < p := by
    induction pairs generalizing a with
    | nil => exact ha
    | cons xy ps ih => exact ih _ (scalarTable_add_lt hp _ _)
  exact hfold _ 0 hp.pos

/-- The bank contains the dense matrix and the linear row in the order
consumed by the arithmetic routines. -/
private structure PullBank {m : Nat} (p a b : Nat) (M : Block)
    (f : List Nat) (s : State m) : Prop where
  height : (workContents s (field p .height)).length = b
  width : (workContents s (field p .width)).length = a
  vector : workContents s (field p .vector) = f.map cell
  matrix : workContents s (field p .matrix) =
    M.flatMap (fun r => cell r.constant :: r.coefficient.map cell)

private theorem PullBank.of_frame {m p a b : Nat} {M : Block} {f : List Nat} {s t : State m}
    (hs : PullBank p a b M f s)
    (h : ∀ k : FieldStack, workContents t (field p k) = workContents s (field p k)) :
    PullBank p a b M f t where
  height := by rw [h]; exact hs.height
  width := by rw [h]; exact hs.width
  vector := (h _).trans hs.vector
  matrix := (h _).trans hs.matrix

private def pullDotCost (B b : Nat) : Nat :=
  (101 * B + 80 + (22 * B + 19) * B) * b + 20 * B + 17

private def pullComputeCost (m B a b : Nat) : Nat :=
  (pullDotCost B b + 8) * (a + 1) + (2 * (m + 7) + 51) * B + 4 * (m + 7) + 44

/-- A successful arithmetic branch writes exactly the offset-adjusted,
normalized affine equation. This includes the all-zero coefficient case. -/
private theorem pullCompute_runs {m p B a b : Nat} (hp : p.Prime) (hpm : p < m)
    (M : Block) (f : List Nat) (s : State m) (hB : ∀ k, (s.2 k).length ≤ B)
    (hok : s.1.ok = true) (hbank : PullBank p a b M f s)
    (hcoeff : workContents s (scratch .coefficients) = [])
    (hM : M.length = b) (hf : f.length = b)
    (hshape : ∀ r ∈ M, r.coefficient.length = a)
    (hvalues : ∀ r ∈ M, r.constant < p ∧ ∀ v ∈ r.coefficient, v < p)
    (hfvalues : ∀ v ∈ f, v < p) :
    ∃ t n, Program.Executes (pullCompute p (makeScalarTable p hp)) s t n ∧
      n ≤ pullComputeCost m B a b ∧ t.1.ok = true ∧
      t.2 input = s.2 input ∧ t.2 output = s.2 output ∧
      t.2 reverseOutput = (encodeRow (pullBlock (makeScalarTable p hp) a M s.1.rhs.val f)).reverse ++
        s.2 reverseOutput ∧
      (∀ k, (t.2 k).length ≤ B + pullComputeCost m B a b) := by
  let T := makeScalarTable p hp
  let idx : Work m := scratch .col
  let res : Work m := scratch .coefficients
  let start := clearedWork idx s
  have hsB : ∀ k, (start.2 k).length ≤ B := workPut_bound _ _ _ _ hB (Nat.zero_le _)
  have hsF (k : Register m) (hk : k ≠ .inr idx) : start.2 k = s.2 k := by
    change Function.update s.2 (.inr idx) [] k = _
    exact Function.update_of_ne hk [] s.2
  have hsidx : workContents start idx = [] := by
    change Function.update s.2 (.inr idx) [] (.inr idx) = _
    exact Function.update_self _ _ _
  have hsBank : PullBank p a b M f start :=
    hbank.of_frame (fun k => hsF _ (by simp [field, idx, scratch]))
  obtain ⟨u, n₀, hu, hn₀, huo, hua, hur, _, huB, huF⟩ :=
    pullDotColumn_block_runs (B := B) (a := a) (b := b) (j := 0) hp hpm start M f hsB hok
      (Nat.zero_le _) hsBank.height hsBank.width
      (by rw [show scratch .col = idx from rfl, hsidx]; rfl) hM hf
      hsBank.vector hsBank.matrix hshape hvalues hfvalues
  let rhs := T.sub s.1.rhs.val (dot T f (M.map MatrixRow.constant))
  let v : State m := ({u.1 with rhs := cell rhs, mark := false}, u.2)
  have hv : Program.Executes (subtractOffset T) u v 1 := by
    have hr : u.1.rhs = s.1.rhs := hur
    have ha : u.1.accum.val = dot T f (M.map MatrixRow.constant) := hua
    have hrhs : rhs = T.sub u.1.rhs.val u.1.accum.val := by rw [hr, ha]
    change Program.Executes (set _) u ( {u.1 with rhs := cell rhs, mark := false}, u.2) 1
    rw [hrhs]
    exact .atom _ _
  have hvF (k : Register m) (hk : k ∉ coefficientTemps (m := m)) : v.2 k = s.2 k := by
    have hdk : k ∉ dotTemps (m := m) := fun h => hk (List.mem_append_right _ h)
    have hki : k ≠ .inr idx := fun h => hk (h ▸ by simp [coefficientTemps, idx])
    exact (huF _ hdk).trans (hsF _ hki)
  have hvBank : PullBank p a b M f v :=
    hbank.of_frame (fun k => hvF _ (by simp [coefficientTemps, dotTemps, field, scratch]))
  have hvIdx : workContents v idx = [] := by
    change u.2 (.inr idx) = _
    rw [huF _ (by simp [dotTemps, idx, scratch])]
    exact hsidx
  have hvRes : workContents v res = [] := by
    change u.2 (.inr res) = _
    rw [huF _ (by simp [dotTemps, res, scratch]), hsF _ (by simp [res, idx, scratch])]
    exact hcoeff
  let g := fun j => dot T f (M.map fun r => item r.coefficient j)
  have hg : ∀ j < a, ∀ d : State m, (∀ k, (d.2 k).length ≤ B) → d.1.ok = true →
      (∀ k, k ∉ coefficientTemps (m := m) → d.2 k = v.2 k) →
      (workContents d (scratch .col)).length = j + 1 →
      ∃ t n, Program.Executes (pullDotColumn p T) d t n ∧ n ≤ pullDotCost B b ∧
        t.1.ok = true ∧ t.1.accum.val = g j ∧ t.1.rhs = d.1.rhs ∧ t.1.mark = d.1.mark ∧
        (∀ k, (t.2 k).length ≤ B) ∧ (∀ k, k ∉ dotTemps (m := m) → t.2 k = d.2 k) := by
    intro j hj d hdB hdo hdF hdJ
    have hdBank : PullBank p a b M f d :=
      hvBank.of_frame (fun k => hdF _ (by simp [coefficientTemps, dotTemps, field, scratch]))
    exact pullDotColumn_block_runs hp hpm d M f hdB hdo
      (Nat.succ_le_of_lt hj) hdBank.height hdBank.width hdJ hM hf
      hdBank.vector hdBank.matrix hshape hvalues hfvalues
  obtain ⟨w, n₁, hw, hn₁, hwo, hwI⟩ :=
    pullCoefficients_runs (p := p) T v g (pullDotCost B b) huB huo hvBank.width hvIdx hvRes rfl hg
  obtain ⟨t, n₂, ht, hn₂, hto, hti, htout, htrev⟩ := emitNormalized_runs p
    (by omega : p < m + 7) res (by simp [res, scratch]) (by simp [res, scratch])
    w.1 w.2 hwI.mark
  have hloop : Program.Executes (pullCompute p T) s t
      ((3 * (workContents s idx).length + 2) + (n₀ + (1 + (n₁ + (n₂ + 1))))) :=
    .seq (clearWork_executes idx s) (.seq hu (.seq hv (.seq hw (.seq ht (.atom _ _)))))
  have hfinF (k : Register m) (hk : k ∉ coefficientTemps (m := m)) : w.2 k = s.2 k :=
    (hwI.frame k hk).trans (hvF k hk)
  have hstack : ((workContents w res).reverse.map Fin.val) = (List.range a).map g := by
    rw [hwI.coefficients, List.reverse_reverse, List.map_map]
    apply List.map_congr_left
    intro j _
    exact Nat.mod_eq_of_lt ((dot_lt hp _ _).trans (by omega))
  have hRhs : w.1.rhs.val = rhs := by
    rw [hwI.rhs]
    exact Nat.mod_eq_of_lt ((scalarTable_sub_lt hp _ _).trans (by omega))
  have hprime : T.prime = p := rfl
  have hWord : (encodeRow (normalizeRow p w.1.rhs.val
        ((workContents w res).reverse.map Fin.val))).reverse ++ w.2 reverseOutput =
      (encodeRow (pullBlock T a M s.1.rhs.val f)).reverse ++ s.2 reverseOutput := by
    rw [hstack, hRhs, hfinF _ (by simp [coefficientTemps, dotTemps, reverseOutput])]
    unfold pullBlock
    rw [hprime]
  have hwLen : (workContents w res).length = a := by
    rw [hwI.coefficients, List.length_reverse, List.length_map, List.length_range]
  have haB : a ≤ B := hbank.width ▸ hB (.inr (field p .width))
  have hn₀' : n₀ ≤ pullDotCost B b := hn₀
  have hn₂' : n₂ ≤ (2 * (m + 7) + 25) * B + 6 * B + 4 * (m + 7) + 26 := by
    change n₂ ≤ _ at hn₂
    rw [show (w.2 (.inr res)).length = a from hwLen] at hn₂
    have ha := Nat.mul_le_mul_left (2 * (m + 7) + 25) haB
    have hc := hwI.bounded (.inr (scratch .cursor))
    have htw := hwI.bounded (.inr (scratch .twins))
    omega
  have hsIdxBound : (workContents s idx).length ≤ B := hB (.inr idx)
  have hcost : ((3 * (workContents s idx).length + 2) + (n₀ + (1 + (n₁ + (n₂ + 1))))) ≤
      pullComputeCost m B a b := by
    rw [pullComputeCost, Nat.mul_succ]
    rw [show 2 * (m + 7) + 51 = (2 * (m + 7) + 25) + 26 by omega]
    simp only [Nat.add_mul, Nat.mul_add] at hn₁ hn₂' ⊢
    omega
  refine ⟨t, _, hloop, hcost, hto.trans hwo,
    hti.trans (hfinF _ (by simp [coefficientTemps, dotTemps, input])),
    htout.trans (hfinF _ (by simp [coefficientTemps, dotTemps, output])),
    htrev.trans hWord, ?_⟩
  intro k
  exact (hloop.stack_length_le k).trans (Nat.add_le_add (hB k) hcost)

private theorem pullComputeCost_le {m B a b : Nat} (ha : a ≤ B) (hb : b ≤ B) :
    pullComputeCost m B a b ≤ pullComputeCost m B B B := by
  simp only [pullComputeCost, pullDotCost]
  gcongr


private noncomputable def entryOperationBound (m : Nat) : Polynomial Nat :=
  166 * Polynomial.X + 152 + (22 * Polynomial.X + 19) * Polynomial.X +
    2 * Polynomial.C (m + 7) + Polynomial.C m

private theorem entryOperationBound_eval (m B : Nat) :
    (entryOperationBound m).eval B =
      166 * B + 152 + (22 * B + 19) * B + 2 * (m + 7) + m := by
  simp [entryOperationBound]

private theorem operation_cache_runs (m : Nat) (pullBound : Polynomial Nat)
    (hPull : ∀ (shape : Shape) (ins : List Nat) (M : Matrices) (s : State m) (B : Nat),
      s.1.ok = true → MatrixCache shape ins M s → (∀ k, (s.2 k).length ≤ B) →
      ∃ t n, Program.Executes (pullCode m) s t n ∧ n ≤ pullBound.eval B ∧
      PayloadResult (pullSuffix m shape ins M) s t)
    (tag : Nat) (shape : Shape) (ins : List Nat) (M : Matrices)
    (s : State m) (B : Nat) (htag : supportedTag tag)
    (hok : s.1.ok = true) (ho : s.2 output = []) (hr : s.2 reverseOutput = [])
    (hc : MatrixCache shape ins M s) (hB : ∀ k, (s.2 k).length ≤ B) :
    ∃ t n, Program.Executes (operationCode m tag) s t n ∧
      n ≤ (entryOperationBound m + pullBound).eval B ∧
      t.1.ok = (operationSuffix m tag shape ins M (s.2 input)).isSome ∧ t.2 output = [] ∧
      (∀ payload tail, operationSuffix m tag shape ins M (s.2 input) = some (payload, tail) →
        t.2 input = tail ∧ t.2 reverseOutput = payload.reverse) := by
  have hoperation : ∃ t n, Program.Executes (operationCode m tag) s t n ∧
      n ≤ (entryOperationBound m + pullBound).eval B ∧
      PayloadResult (operationSuffix m tag shape ins M) s t := by
    rcases supportedTag_cases htag with rfl | rfl
    · obtain ⟨t, n, hn, hcost, he⟩ := entryCode_cached_runs s shape ins M hc B hB
      simp only [operationCode, operationSuffix, ↓reduceIte]
      refine ⟨t, n, hn, ?_, he⟩
      rw [Polynomial.eval_add, entryOperationBound_eval]
      omega
    · obtain ⟨t, n, hn, hcost, he⟩ := hPull shape ins M s B hok hc hB
      simp only [operationCode, operationSuffix, show (5 : Nat) ≠ 1 from by decide, ite_false]
      refine ⟨t, n, hn, ?_, he⟩
      rw [Polynomial.eval_add]
      omega
  obtain ⟨t, n, hrun, hcost, _, hOk, hOutput, hgood⟩ := hoperation
  refine ⟨t, n, hrun, hcost, by simpa only [hok, Bool.true_and] using hOk, hOutput.trans ho, ?_⟩
  intro payload tail h
  obtain ⟨hin, hrev⟩ := hgood payload tail h hok
  exact ⟨hin, by rwa [hr, List.append_nil] at hrev⟩

private theorem matrixCache_of_work_eq {m : Nat} {s t : State m}
    {shape : Shape} {ins : List Nat} {M : Matrices} (h : MatrixCache shape ins M s)
    (hwork : ∀ k : Work m, workContents t k = workContents s k) : MatrixCache shape ins M t := by
  obtain ⟨ha, hm, hi, hM, hd⟩ := h
  refine ⟨ha, ?_, hi, hM, ?_⟩
  · intro p hp
    rw [hwork]
    exact hm p hp
  · intro idx p a b rows hshape hwidth hblock
    rw [hwork, hwork, hwork]
    exact hd idx p a b rows hshape hwidth hblock

private def LinearRuns (m : Nat) (bound : Polynomial Nat) : Prop :=
  ∀ (shape : Shape) (ins : List Nat) (M : Matrices) (s : State m) (B p : Nat),
    p ∈ allowedPrimes m → s.1.ok = true → MatrixCache shape ins M s →
    (∀ k, (s.2 k).length ≤ B) →
    ∃ t n, Program.Executes (pullLinear m p) s t n ∧ n ≤ bound.eval B ∧
      PayloadResult (pullLinearPayload (dictionaries m) shape ins M p) s t

private theorem pullCode_cached_runs (m : Nat) (linearBound : Polynomial Nat)
    (hLinear : LinearRuns m linearBound)
    (shape : Shape) (ins : List Nat) (M : Matrices) (s : State m) (B : Nat)
    (_ : s.1.ok = true) (hc : MatrixCache shape ins M s) (hB : ∀ k, (s.2 k).length ≤ B) :
    ∃ t n, Program.Executes (pullCode m) s t n ∧
      n ≤ (4 * Polynomial.X + linearBound + Polynomial.C ((allowedPrimes m).length + 12)).eval B ∧
      PayloadResult (pullSuffix m shape ins M) s t := by
  have hbody : ∀ w p rest, s.2 input = true :: w → p ∈ allowedPrimes m → s.1.ok = true →
      TimeModelSpec.readUnary w = some (p, rest) →
      let u : State m := ({s.1 with scalar := cell p, bit := some false},
        Function.update s.2 input rest)
      ∃ t n, Program.Executes (pullLinear m p) u t n ∧ n ≤ linearBound.eval B ∧
        PayloadResult (pullLinearPayload (dictionaries m) shape ins M p) u t := by
    intro w p rest hin hp hok hprime
    dsimp only
    let u : State m := ({s.1 with scalar := cell p, bit := some false},
      Function.update s.2 input rest)
    have hwork (k : Work m) : workContents u k = workContents s k := by
      simp [u, workContents, input]
    have hsize (k : Register m) : (u.2 k).length ≤ B := by
      by_cases h : k = input
      · subst k
        have hlen := readUnary_length hprime
        have hs := hB input
        rw [hin, List.length_cons] at hs
        change (Function.update s.2 input rest input).length ≤ B
        rw [Function.update_self]
        omega
      · change (Function.update s.2 input rest k).length ≤ B
        rw [Function.update_of_ne h]
        exact hB k
    exact hLinear shape ins M u B p hp hok (matrixCache_of_work_eq hc hwork) hsize
  obtain ⟨t, n, hr, hn, hres⟩ := pullCode_runs
    (pullLinearPayload (dictionaries m) shape ins M) s (linearBound.eval B) hbody
  have hEq : pullCodePayload m (pullLinearPayload (dictionaries m) shape ins M) =
      pullSuffix m shape ins M := funext (pullCodePayload_eq m shape ins M)
  refine ⟨t, n, hr, ?_, hEq ▸ hres⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_C]
  have hs := hB input
  omega

/-- Combine the prefix and branch proofs with canonical cleanup and TM2 lowering. -/
private theorem portRuns_of_linearRuns (m : Nat) (bound : Polynomial Nat)
    (h : LinearRuns m bound) : HasPortMachine (runWord m) :=
  preCommit_pipeline m (prefixPolynomial m)
    (entryOperationBound m + (4 * Polynomial.X + bound + Polynomial.C ((allowedPrimes m).length + 12)))
    MatrixCache (fun s B => readMatrixPrefix_executes s B)
    (operation_cache_runs m _ (pullCode_cached_runs m bound h))

private noncomputable def pullComputePolynomial (m : Nat) : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  let dot := (101 * X + 80 + (22 * X + 19) * X) * X + 20 * X + 17
  (dot + 8) * (X + 1) + Polynomial.C (2 * (m + 7) + 51) * X +
    Polynomial.C (4 * (m + 7) + 44)

private theorem pullComputePolynomial_eval (m B : Nat) :
    (pullComputePolynomial m).eval B = pullComputeCost m B B B := by
  simp [pullComputePolynomial, pullComputeCost, pullDotCost, Nat.add_assoc]

private theorem findShape_from_index (shape : Shape) (p : Nat) :
    shape.find? (fun (q, _) => p == q) = (entryBankIndex shape p).map (item shape) := by
  have he : (List.range shape.length).map (item shape) = shape := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [item, List.getElem?_eq_getElem hj]
  calc
    _ = ((List.range shape.length).map (item shape)).find? (fun q => p == q.1) := by rw [he]
    _ = _ := by
      rw [List.find?_map]
      unfold entryBankIndex
      congr 1
      apply congrArg (fun g => (List.range shape.length).find? g)
      funext i
      change (p == (item shape i).1) = ((item shape i).1 == p)
      by_cases h : p = (item shape i).1 <;> simp [h, eq_comm]

/-- Decode the RHS and the row of the selected prime. Linear inputs must
have at least one nonzero coefficient. -/
private def pullInputFields (p b : Nat) : Reader (Nat × List Nat) := fun w => do
  let (rhs, tail) ← readScalar p w
  let (coeff, next) ← TimeModelSpec.readList (readScalar p) b tail
  if coeff.all (· == 0) then none else some ((rhs, coeff), next)

private theorem pullLinearPayload_absent {m p : Nat} {shape : Shape}
    (ins : List Nat) (M : Matrices) (h : entryBankIndex shape p = none) (w : Word) :
    pullLinearPayload (dictionaries m) shape ins M p w = none := by
  simp [pullLinearPayload, findShape_from_index, h]

private theorem pullLinearPayload_present {m p k a b : Nat} {shape : Shape}
    {ins : List Nat} {M : Matrices} {block : Block} {T : ScalarTable}
    (h : entryBankIndex shape p = some k) (hs : shape[k]? = some (p,b))
    (hw : ins[k]? = some a) (hm : M[k]? = some block) (hT : dictionary (dictionaries m) p = some T)
    (w : Word) :
    pullLinearPayload (dictionaries m) shape ins M p w =
      (pullInputFields p b w).map (fun ((rhs, coeff), next) =>
        (encodeRow (pullBlock T a block rhs coeff), next)) := by
  have hf : shape.find? (fun (q, _) => p == q) = some (p,b) := by
    rw [findShape_from_index, h, Option.map_some, item, hs, Option.getD_some]
  have hrow (rhs : Nat) (coeff : List Nat) :
      pullRowNumeric (dictionaries m) shape ins M (.linear p rhs coeff) =
        some (pullBlock T a block rhs coeff) := by
    have hidx := h
    unfold entryBankIndex at hidx
    simp only [pullRowNumeric, hT, hidx, hw, hm, Option.bind_eq_bind, Option.bind_some]
    rfl
  simp only [pullLinearPayload, hf, pullInputFields, Option.bind_eq_bind, Option.bind_some]
  cases hr : readScalar p w with
  | none => rfl
  | some a =>
    obtain ⟨rhs, tail⟩ := a
    simp only [Option.bind_some]
    cases hs : TimeModelSpec.readList (readScalar p) b tail with
    | none => rfl
    | some a =>
      obtain ⟨coeff, next⟩ := a
      simp only [Option.bind_some]
      split <;> simp [hrow]

private theorem pullLinearPayload_cache {m p : Nat} (hp : p ∈ allowedPrimes m)
    (s : State m) (shape : Shape) (ins : List Nat) (M : Matrices) (hc : MatrixCache shape ins M s) :
    (workContents s (field p .present) = [] ∧
      ∀ w, pullLinearPayload (dictionaries m) shape ins M p w = none) ∨
    ∃ (a b : Nat) (rows : Block), workContents s (field p .present) ≠ [] ∧
      (workContents s (field p .width)).length = a ∧
      (workContents s (field p .height)).length = b ∧
      rows.length = b ∧ (∀ row ∈ rows, row.coefficient.length = a) ∧
      (∀ row ∈ rows, row.constant < p ∧ ∀ x ∈ row.coefficient, x < p) ∧
      workContents s (field p .matrix) = rows.flatMap rowCells ∧
      ∀ w, pullLinearPayload (dictionaries m) shape ins M p w =
        (pullInputFields p b w).map (fun ((rhs, coeff), next) =>
          (encodeRow (pullBlock (makeScalarTable p (allowedPrime_spec.mp hp).2.1) a rows rhs coeff),
            next)) := by
  obtain ⟨_, hmark, hlen, hlenM, hdata⟩ := hc
  cases hidx : entryBankIndex shape p with
  | none =>
    refine Or.inl ⟨?_, pullLinearPayload_absent ins M hidx⟩
    by_contra hm
    exact entryBankIndex_none hidx ((hmark p hp).mp hm)
  | some k =>
    obtain ⟨hk, he⟩ := entryBankIndex_some hidx
    have hia : k < ins.length := by omega
    have hiM : k < M.length := by omega
    let a := ins[k]'hia
    let b := (shape[k]'hk).2
    let rows := M[k]'hiM
    have hshape : shape[k]? = some (p, b) := by
      rw [List.getElem?_eq_getElem hk]
      exact congrArg some (Prod.ext he rfl)
    have hins : ins[k]? = some a := List.getElem?_eq_getElem hia
    have hmat : M[k]? = some rows := List.getElem?_eq_getElem hiM
    have hmem : p ∈ shape.map Prod.fst :=
      List.mem_map.mpr ⟨(p, b), List.mem_of_getElem? hshape, rfl⟩
    obtain ⟨hwa, hhb, hrows, hcoeff, hscalar, hstore⟩ := hdata k p a b rows hshape hins hmat
    have hpFacts := allowedPrime_spec.mp hp
    have hpTwo := hpFacts.2.1.two_le
    have hm : 3 ≤ m := by omega
    have htable := dictionary_found hm hpFacts.2.1 hpFacts.2.2
    exact Or.inr ⟨a, b, rows, (hmark p hp).mpr hmem, hwa, hhb, hrows, hcoeff, hscalar,
      hstore, pullLinearPayload_present hidx hshape hins hmat htable⟩


private def vectorWordCost (m B : Nat) : Nat :=
  (4 * (m + 7) + 100) * B + 64 + 30 * ((4 * B + 14) * B + 1)

private noncomputable def vectorWordPolynomial (m : Nat) : Polynomial Nat :=
  Polynomial.C (4 * (m + 7) + 100) * Polynomial.X + 64 +
    30 * ((4 * Polynomial.X + 14) * Polynomial.X + 1)

private theorem vectorWordPolynomial_eval (m B : Nat) :
    (vectorWordPolynomial m).eval B = vectorWordCost m B := by
  simp [vectorWordPolynomial, vectorWordCost]

private theorem readVector_parse {p n : Nat} {xs : List Nat} {w tail : Word}
    (h : TimeModelSpec.readList (readScalar p) n w = some (xs, tail)) :
    xs.length = n ∧ (∀ x ∈ xs, x < p) ∧ w = xs.flatMap TimeModelSpec.unary ++ tail := by
  induction n generalizing w tail xs with
  | zero =>
    simp [TimeModelSpec.readList] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    cases hraw : TimeModelSpec.readUnary w with
    | none => simp [TimeModelSpec.readList, readScalar, hraw] at h
    | some pair =>
      obtain ⟨x, rest⟩ := pair
      by_cases hlt : x < p
      · cases ht : TimeModelSpec.readList (readScalar p) n rest with
        | none => simp [TimeModelSpec.readList, readScalar, hraw, hlt, ht] at h
        | some pack =>
          obtain ⟨ys, next⟩ := pack
          have hscalar : readScalar p w = some (x, rest) := by simp [readScalar, hraw, hlt]
          simp [TimeModelSpec.readList, hscalar, ht] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hlen, hylt, hrest⟩ := ih ht
          exact ⟨by simp [hlen], by simpa using ⟨hlt, hylt⟩,
            by rw [readUnary_exact.mp hraw, List.flatMap_cons, List.append_assoc, ← hrest]⟩
      · simp [TimeModelSpec.readList, readScalar, hraw, hlt] at h

private theorem execution_final_eq {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {p : Program Γ σ} {s t u : Data Γ σ} {n k : Nat}
    (h : Program.Executes p s t n) (h' : Program.Executes p s u k) : t = u := by
  induction h generalizing u k with
  | atom _ _ =>
    cases h'
    rfl
  | seq ha hb iha ihb =>
    cases h' with
    | seq ha' hb' =>
      cases iha ha'
      exact ihb hb'
  | yes hg ha ih =>
    cases h' with
    | yes _ ha' => exact ih ha'
    | no hno _ => simp [hg] at hno
  | no hg hb ih =>
    cases h' with
    | yes hyes _ => simp [hg] at hyes
    | no _ hb' => exact ih hb'
  | stop hg =>
    cases h' with
    | stop _ => rfl
    | more hyes _ _ => simp [hg] at hyes
  | more hg ha hb iha ihb =>
    cases h' with
    | stop hno => simp [hg] at hno
    | more _ ha' hb' =>
      cases iha ha'
      exact ihb hb'

private theorem readVector_hasRun {m : Nat} (p : Nat) (hlimit : p ≤ m + 7)
    (width dst : Work m) (hw : width ≠ scratch .colCount) (hwt : width ≠ scratch .twins)
    (hds : dst ≠ scratch .colCount) (hdc : dst ≠ scratch .cursor)
    (hdt : dst ≠ scratch .twins) (s : State m) (B : Nat)
    (hB : ∀ k, (s.2 k).length ≤ B) :
    ∃ t k, Program.Executes (readVector p width dst) s t k ∧ k ≤ vectorWordCost m B ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && (TimeModelSpec.readList (readScalar p)
        (workContents s width).length (s.2 input)).isSome) ∧
      (width ≠ dst → width ≠ scratch .cursor → workContents t width = workContents s width) := by
  let snap : Work m := scratch .colCount
  let twins : Work m := scratch .twins
  let cursor : Work m := scratch .cursor
  have hst : snap ≠ twins := by simp [snap, twins, scratch]
  let a : State m := ({s.1 with mark := false}, s.2)
  let c := loopSeed width snap a
  have hcopy := copyWork_executes width snap hw hwt hst a
  have hcopycost : copyCost width snap a ≤ 17 * B + 9 := by
    have h1 := hB (.inr width)
    have h2 := hB (.inr snap)
    have h3 := hB (.inr (scratch .twins))
    simp only [copyCost, a, workContents]
    omega
  have hpeek : Program.Executes (peekWork snap) (copiedCounter width snap a) c 1 := .atom _ _
  have hcsnap : workContents c snap = workContents s width := by
    have h : (Sum.inr snap : Register m) ≠ .inr twins := Sum.inr_injective.ne hst
    simp [c, loopSeed, a, workContents, copiedCounter, peekSnapshot, Instruction.step,
      Function.update_of_ne h, twins]
  have hcin : c.2 input = s.2 input := by simp [c, loopSeed, a, copiedCounter, peekSnapshot, Instruction.step]
  have hcB (k : Register m) : (c.2 k).length ≤ B := by
    by_cases hs : k = Sum.inr snap
    · subst k
      change (workContents c snap).length ≤ B
      rw [hcsnap]
      exact hB _
    by_cases ht : k = Sum.inr twins
    · subst k
      simp [c, loopSeed, a, copiedCounter, peekSnapshot, Instruction.step, twins]
    · simpa [c, loopSeed, a, copiedCounter, peekSnapshot, Instruction.step, twins,
        Function.update_of_ne hs, Function.update_of_ne ht] using hB k
  obtain ⟨d, l, hloop, hl, hdin, hdok⟩ := vectorLoop_onWord p hlimit snap dst hds c rfl
  rw [hcsnap, hcin] at hl hdok
  let C := (4 * B + 14) * B + 1
  have hcostL : l ≤ C := by
    exact hl.trans (Nat.add_le_add_right (Nat.mul_le_mul
      (by have hh := hB input; omega) (hB (.inr width))) _)
  have hdB (k : Register m) : (d.2 k).length ≤ B + C :=
    (hloop.stack_length_le k).trans (Nat.add_le_add (hcB k) hcostL)
  let e := clearedWork snap d
  have hclear := clearWork_executes snap d
  have heB (k : Register m) : (e.2 k).length ≤ B + C := by
    by_cases hs : k = .inr snap
    · subst k
      simp [e, clearedWork]
    · simpa [e, clearedWork, Function.update_of_ne hs] using hdB k
  let t : State m := ({e.1 with top := none}, Function.update (Function.update
    (Function.update e.2 (.inr dst) (workContents e dst).reverse) (.inr twins) []) (.inr cursor) [])
  have hrestore := restoreOrder_executes dst hdc hdt e
  let k := 1 + ((copyCost width snap a + (1 + (l + (3 * (workContents d snap).length + 2 + 1)))) +
    (19 * (workContents e dst).length + 3 * (workContents e cursor).length +
      3 * (workContents e twins).length + 16 + 1))
  have hrun : Program.Executes (readVector p width dst) s t k :=
    .seq (.atom _ _) (.seq (.seq hcopy (.seq hpeek (.seq hloop (.seq hclear (.atom _ _)))))
      (.seq hrestore (.atom _ _)))
  refine ⟨t, k, hrun, ?_, ?_, hdok, ?_⟩
  · have h1 : (workContents d snap).length ≤ B + C := hdB _
    have h2 : (workContents e dst).length ≤ B + C := heB _
    have h3 : (workContents e cursor).length ≤ B + C := heB _
    have h4 : (workContents e twins).length ≤ B + C := heB _
    change k ≤ (4 * (m + 7) + 100) * B + 64 + 30 * C
    rw [Nat.add_mul]
    dsimp only [k]
    omega
  · have hti : t.2 input = d.2 input := by simp [t, e, clearedWork]
    simpa only [hti, hcin] using hdin

  · intro hwd hwc
    have hloopWidth : workContents d width = workContents c width := by
      apply hloop.untouched
      simp [Program.registers, Instruction.registers, sequence, drop, popWork, peekWork,
        vectorBody, storeScalar, readSmall, set, getBit, test, reject, require, pass, pushWork,
        snap, hw, hwd]
    have hcWidth : workContents c width = workContents s width := by
      simp [c, loopSeed, a, workContents, copiedCounter, peekSnapshot, Instruction.step,
        Function.update_of_ne (Sum.inr_injective.ne hw), Function.update_of_ne (Sum.inr_injective.ne hwt),
        snap]
    dsimp only [t, e, clearedWork, workContents]
    rw [Function.update_of_ne (Sum.inr_injective.ne hwc),
      Function.update_of_ne (Sum.inr_injective.ne hwt),
      Function.update_of_ne (Sum.inr_injective.ne hwd),
      Function.update_of_ne (Sum.inr_injective.ne hw)]
    exact hloopWidth.trans hcWidth

private theorem readVector_onWord {m : Nat} (p : Nat) (hlimit : p ≤ m + 7)
    (width dst : Work m) (hw : width ≠ scratch .colCount) (hwt : width ≠ scratch .twins)
    (hds : dst ≠ scratch .colCount) (hdc : dst ≠ scratch .cursor)
    (hdt : dst ≠ scratch .twins) (s : State m) (B : Nat)
    (hB : ∀ k, (s.2 k).length ≤ B) :
    let parsed := TimeModelSpec.readList (readScalar p) (workContents s width).length (s.2 input)
    ∃ t k, Program.Executes (readVector p width dst) s t k ∧ k ≤ vectorWordCost m B ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (s.1.ok && parsed.isSome) ∧
      t.1.rhs = s.1.rhs ∧
      (∀ xs tail, parsed = some (xs, tail) → s.1.ok = true → t.2 input = tail ∧
        t.1.mark = xs.any (· != 0) ∧ workContents t dst = (workContents s dst).reverse ++ xs.map cell) ∧
      (∀ k, k ≠ input → k ≠ .inr dst → k ≠ .inr width →
        k ≠ .inr (scratch .colCount) → k ≠ .inr (scratch .cursor) → k ≠ .inr (scratch .twins) →
        t.2 k = s.2 k) ∧
      (width ≠ dst → width ≠ scratch .cursor → workContents t width = workContents s width) := by
  dsimp only
  have hRhs : Program.Preserves (fun st : State m => st.1.rhs) (readVector p width dst) := by
    simp [readVector, repeatCount, copyWork, restoreOrder, clearWork, moveWork, Program.clearStack,
      Program.transferStack, sequence, Program.Preserves, Instruction.step, pass, reject, require,
      test, storeScalar, readSmall, set, getBit, pushWork, popWork, drop, peekWork]
  have frame {t : State m} {k : Nat} (he : Program.Executes (readVector p width dst) s t k) :
      ∀ q, q ≠ input → q ≠ .inr dst → q ≠ .inr width →
        q ≠ .inr (scratch .colCount) → q ≠ .inr (scratch .cursor) → q ≠ .inr (scratch .twins) →
        t.2 q = s.2 q := by
    intro q hi hd hw hs hc ht
    apply he.untouched
    simp [readVector, repeatCount, copyWork, restoreOrder, clearWork, moveWork, Program.clearStack,
      Program.transferStack, sequence, Program.registers, Instruction.registers, pass, reject, require,
      test, storeScalar, readSmall, set, getBit, pushWork, popWork, drop, peekWork, hi, hd, hw, hs, hc, ht]
  obtain ⟨t, k, he, hc, hi, hOK, hWidth⟩ := readVector_hasRun p hlimit width dst hw hwt hds hdc hdt s B hB
  refine ⟨t, k, he, hc, hi, hOK, he.preserved _ hRhs, ?_, frame he, hWidth⟩
  intro xs tail hparse hok
  obtain ⟨hlen, hx, hwrd⟩ := readVector_parse hparse
  obtain ⟨v, l, hr, _, _, hmark, hinput, hout⟩ := readVector_executes p hlimit width dst
    hw hwt hds hdc hdt xs tail s hx hok hwrd hlen.symm
  rw [execution_final_eq he hr]
  exact ⟨hinput, hmark, hout⟩

private def pullReadCost (m B : Nat) := 7 * B + vectorWordCost m B + 15

private theorem pullReadFields_runs {m p : Nat} (hp : p ≤ m + 7) (s : State m)
    (B : Nat) (hB : ∀ k, (s.2 k).length ≤ B) (hok : s.1.ok = true) :
    let present := (workContents s (field p .present)).head?.isSome
    let count := (workContents s (field p .height)).length
    ∃ t n, Program.Executes (pullReadFields p) s t n ∧ n ≤ pullReadCost m B ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      t.1.ok = (present && (pullInputFields p count (s.2 input)).isSome) ∧
      t.2 output = s.2 output ∧ t.2 reverseOutput = s.2 reverseOutput ∧
      (∀ k : FieldStack, k ≠ .vector → workContents t (field p k) = workContents s (field p k)) ∧
      ∀ rhs f tail, pullInputFields p count (s.2 input) = some ((rhs, f), tail) → present = true →
        t.2 input = tail ∧ t.1.rhs.val = rhs ∧ workContents t (field p .vector) = f.map cell ∧
        f.length = count ∧ ∀ x ∈ f, x < p := by
  dsimp only
  let g : Work m := field p .vector
  let wid : Work m := field p .height
  let a := peekPresence p s
  let b : State m := ({a.1 with ok := a.1.ok && a.1.top.isSome}, a.2)
  have ha : Program.Executes (peekWork (field p .present)) s a 1 := .atom _ _
  have hb : Program.Executes (require (·.top.isSome)) a b 2 := require_runs _ _ _
  have hbOk : b.1.ok = (workContents s (field p .present)).head?.isSome := by
    change (s.1.ok && (workContents s (field p .present)).head?.isSome) = _
    rw [hok, Bool.true_and]
  obtain ⟨c, nc, hc, hnc, hci, hcOk, hcGood, hcFrame⟩ := readSmall_onWord p hp b
  let d : State m := ({c.1 with rhs := c.1.scalar}, c.2)
  let e := clearedWork g d
  have hd : Program.Executes (set (fun s => {s with rhs := s.scalar})) c d 1 := .atom _ _
  have he := clearWork_executes g d
  have heEmpty : workContents e g = [] := by
    change Function.update d.2 (.inr g) [] (.inr g) = _
    exact Function.update_self _ _ _
  have heF (k : Register m) (hk : k ≠ .inr g) : e.2 k = c.2 k := by
    change Function.update c.2 (.inr g) [] k = _
    exact Function.update_of_ne hk [] c.2
  have heS (k : Register m) (hi : k ≠ input) (hg : k ≠ .inr g) : e.2 k = s.2 k :=
    (heF k hg).trans (hcFrame k hi)
  have heB (k : Register m) : (e.2 k).length ≤ B := by
    by_cases hk : k = input
    · subst k
      rw [heF _ (by simp [input])]
      exact hci.trans (hB input)
    by_cases hg : k = .inr g
    · subst k
      change (workContents e g).length ≤ B
      simp [heEmpty]
    rw [heS k hk hg]
    exact hB k
  have heWidth : workContents e wid = workContents s wid := by
    apply heS
    · simp [input]
    · simp [wid, g, field]
  have hci' : (c.2 input).length ≤ (s.2 input).length := hci
  have heIn : e.2 input = c.2 input := heF _ (by simp [input])
  obtain ⟨u, nu, hu, hnu, hui, huOk, huRhs, huGood, huFrame, huWidth⟩ :=
    readVector_onWord p hp wid g
      (by simp [wid, field, scratch]) (by simp [wid, field, scratch])
      (by simp [g, field, scratch]) (by simp [g, field, scratch])
      (by simp [g, field, scratch]) e B heB
  let t : State m := ({u.1 with ok := u.1.ok && u.1.mark}, u.2)
  have ht : Program.Executes (require (·.mark)) u t 2 := require_runs _ _ _
  let time := 1 + (2 + (nc + (1 + ((3 * (workContents d g).length + 2) + (nu + (2 + 1))))))
  have hrun : Program.Executes (pullReadFields p) s t time :=
    .seq ha (.seq hb (.seq hc (.seq hd (.seq he (.seq hu (.seq ht (.atom _ _)))))))
  have hdg : (workContents d g).length ≤ B := by
    change (c.2 (.inr g)).length ≤ B
    rw [hcFrame _ (by simp [input])]
    exact hB _
  have hnc' : nc ≤ 4 * B + 6 := by
    have hbB : (b.2 input).length ≤ B := hB input
    omega
  have hcPort (j : Fin 3) (hj : j ≠ 0) : t.2 (.inl j) = s.2 (.inl j) := by
    change u.2 (.inl j) = _
    rw [huFrame _ (bit_register_ne hj) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact heS _ (bit_register_ne hj) (by simp)
  have hframe (k : FieldStack) (hk : k ≠ .vector) :
      workContents t (field p k) = workContents s (field p k) := by
    change u.2 (.inr (field p k)) = _
    by_cases hi : k = .height
    · subst k
      exact (huWidth (by simp [wid, g, field]) (by simp [wid, field, scratch])).trans heWidth
    rw [huFrame _ (by simp [input]) (by simp [g, field, hk]) (by simp [wid, field, hi])
      (by simp [field, scratch]) (by simp [field, scratch]) (by simp [field, scratch])]
    exact heS _ (by simp [input]) (by simp [g, field, hk])
  have hmeaning (rhs : Nat) (r : Word)
      (hread : readScalar p (s.2 input) = some (rhs, r))
      (hpres : (workContents s (field p .present)).head?.isSome = true) :
      e.1.ok = true ∧ e.2 input = r ∧ e.1.rhs.val = rhs := by
    have hsmall : TimeModelSpec.readUnary (b.2 input) = some (rhs,r) ∧ rhs < p := by
      change readScalar p (b.2 input) = some (rhs,r) at hread
      unfold readScalar at hread
      cases hd : TimeModelSpec.readUnary (b.2 input) with
      | none => simp [hd] at hread
      | some v =>
        obtain ⟨v, bits⟩ := v
        by_cases hv : v < p
        · simp [hd, hv] at hread
          obtain ⟨rfl, rfl⟩ := hread
          exact ⟨rfl, hv⟩
        · simp [hd, hv] at hread
    have hcValue := hcGood rhs r hsmall.1 (hbOk.trans hpres) hsmall.2
    obtain ⟨hdec, hlt⟩ := hsmall
    refine ⟨?_, ?_, ?_⟩
    · change c.1.ok = true
      rw [hcValue]
      exact hbOk.trans hpres
    · rw [heIn, hcValue]
      change (Function.update b.2 input r) input = r
      exact Function.update_self input r b.2
    · change c.1.scalar.val = rhs
      rw [hcValue]
      exact Nat.mod_eq_of_lt (hlt.trans_le hp)
  have hCFailed (hbad : readScalar p (s.2 input) = none) : e.1.ok = false := by
    change c.1.ok = false
    change readScalar p (b.2 input) = none at hbad
    cases hdec : TimeModelSpec.readUnary (b.2 input) with
    | none => simp [hcOk, hdec]
    | some pair =>
      obtain ⟨x,r⟩ := pair
      have hlt : ¬ x < p := by simpa [readScalar, hdec] using hbad
      simp [hcOk, hdec, hlt]
  refine ⟨t, time, hrun, ?_, hui.trans (heIn.symm ▸ hci'), ?_,
    hcPort 1 (by decide), hcPort 2 (by decide), hframe, ?_⟩
  · dsimp only [time, pullReadCost]
    omega
  · cases hpres : (workContents s (field p .present)).head?.isSome
    · have hbad : e.1.ok = false := by
        change c.1.ok = false
        simp [hcOk, hbOk, hpres]
      simp [t, huOk, hbad, hpres]
    · cases hr : readScalar p (s.2 input) with
      | none => simp [t, huOk, hCFailed hr, pullInputFields, hr, hpres]
      | some pair =>
        obtain ⟨rhs, r⟩ := pair
        obtain ⟨heOk, heInput, _⟩ := hmeaning rhs r hr hpres
        rw [heInput, heWidth] at huOk huGood
        cases hf : TimeModelSpec.readList (readScalar p) (workContents s wid).length r with
        | none => simp [t, huOk, hf, heOk, pullInputFields, hr, hpres, wid] at *
        | some pair =>
          obtain ⟨f, tail⟩ := pair
          have hm := (huGood f tail hf heOk).2.1
          have hf' : TimeModelSpec.readList (readScalar p)
              (workContents s (field p .height)).length r = some (f,tail) := hf
          rw [List.any_eq_not_all_not] at hm
          have hm' : u.1.mark = !(f.all (· == 0)) := by simpa only [bne, Bool.not_not] using hm
          simp only [t, huOk, heOk, hf, Option.isSome_some, Bool.true_and, hm',
            pullInputFields, hr, hf', Option.bind_eq_bind, Option.bind_some]
          cases hz : f.all (· == 0) <;>
            simp only [hz, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
              ite_true, Option.isSome_none, Option.isSome_some]
  · intro rhs f tail hf hpres
    unfold pullInputFields at hf
    cases hread : readScalar p (s.2 input) with
    | none => simp [hread] at hf
    | some pair =>
      obtain ⟨rhs', r⟩ := pair
      cases hvec : TimeModelSpec.readList (readScalar p) (workContents s wid).length r with
      | none =>
        have hnone : TimeModelSpec.readList (readScalar p)
            (workContents s (field p .height)).length r = none := hvec
        simp [hread, hnone] at hf
      | some pair =>
        obtain ⟨f', tail'⟩ := pair
        have hvec' : TimeModelSpec.readList (readScalar p)
            (workContents s (field p .height)).length r = some (f',tail') := hvec
        simp only [hread, hvec', Option.bind_eq_bind, Option.bind_some] at hf
        split at hf
        · contradiction
        · simp only [Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨⟨rfl,rfl⟩, rfl⟩ := hf
          obtain ⟨heo, hei, hR⟩ := hmeaning rhs' r hread hpres
          rw [hei, heWidth] at huGood
          obtain ⟨hui, _, hug⟩ := huGood f' tail' hvec heo
          obtain ⟨hflen, hvals⟩ := readList_properties (readScalar p) (· < p)
            (fun h => readScalar_value_lt h) hvec
          refine ⟨hui, ?_, ?_, hflen, hvals⟩
          · change u.1.rhs.val = rhs'
            rw [huRhs]
            exact hR
          · change workContents u g = _
            rw [hug, heEmpty]
            rfl

private def pullLinearStackBound (m B : Nat) := B + pullReadCost m B

private def pullLinearCost (m B : Nat) :=
  let C := pullLinearStackBound m B
  pullReadCost m B + 3 * C + 3 + pullComputeCost m C C C

private theorem pullLinear_cached_runs {m : Nat} (hm : 3 ≤ m)
    (shape : Shape) (ins : List Nat) (M : Matrices) (s : State m) (B p : Nat)
    (hp : p ∈ allowedPrimes m) (hok : s.1.ok = true)
    (hc : MatrixCache shape ins M s) (hB : ∀ k, (s.2 k).length ≤ B) :
    ∃ t n, Program.Executes (pullLinear m p) s t n ∧ n ≤ pullLinearCost m B ∧
      PayloadResult (pullLinearPayload (dictionaries m) shape ins M p) s t := by
  obtain ⟨hpm, hprime, hdvd⟩ := allowedPrime_spec.mp hp
  let T := makeScalarTable p hprime
  let res : Work m := scratch .coefficients
  let C := pullLinearStackBound m B
  have hcode : pullLinear m p = .seq (pullReadFields p)
      (test (·.ok) (.seq (clearWork res) (pullCompute p T))) := by
    unfold pullLinear tableCode
    rw [dictionary_found hm hprime hdvd]
  obtain ⟨u, n, hu, hn, hui, huo, huOut, huRev, huF, huGood⟩ :=
    pullReadFields_runs (p := p) (by omega) s B hB hok
  have huB (k : Register m) : (u.2 k).length ≤ C :=
    (hu.stack_length_le k).trans (Nat.add_le_add (hB k) hn)
  have hfailed (hno : u.1.ok = false)
      (hparse : pullLinearPayload (dictionaries m) shape ins M p (s.2 input) = none) :
      ∃ t time, Program.Executes (pullLinear m p) s t time ∧ time ≤ pullLinearCost m B ∧
        PayloadResult (pullLinearPayload (dictionaries m) shape ins M p) s t := by
    refine ⟨u, n + 2, ?_, ?_, hui, ?_, huOut, ?_⟩
    · rw [hcode]
      exact .seq hu (.no hno (.atom _ _))
    · dsimp only [pullLinearCost]
      omega
    · simp [hno, hparse]
    · simp [hparse]
  rcases pullLinearPayload_cache hp s shape ins M hc with
    ⟨hab, heq⟩ | ⟨a, b, rows, hpres, hwidth, hheight, hrows, hshape, hvalues, hmat, heq⟩
  · have hno : u.1.ok = false := by simp [huo, hab]
    exact hfailed hno (heq _)
  · have hpres'' : (workContents s (field p .present)).head?.isSome = true := by
      cases h : workContents s (field p .present) with
      | nil => exact (hpres h).elim
      | cons x xs => simp [h]
    rw [hheight, hpres'', Bool.true_and] at huo
    have huRead := huGood
    rw [hheight] at huRead
    cases hread : pullInputFields p b (s.2 input) with
    | none =>
      exact hfailed (by simp [huo, hread]) (by simp [heq, hread])
    | some tuple =>
      obtain ⟨⟨rhs, f⟩, tail⟩ := tuple
      have huOk : u.1.ok = true := by simp [huo, hread]
      obtain ⟨huInput, huRhs, huVector, hflen, hfvalues⟩ := huRead rhs f tail hread hpres''
      let v := clearedWork res u
      have hv := clearWork_executes res u
      have hvF (k : Register m) (hk : k ≠ .inr res) : v.2 k = u.2 k := by
        change Function.update u.2 (.inr res) [] k = _
        exact Function.update_of_ne hk [] u.2
      have hvB : ∀ k, (v.2 k).length ≤ C := workPut_bound _ _ _ _ huB (Nat.zero_le _)
      have hvField (k : FieldStack) : workContents v (field p k) = workContents u (field p k) :=
        hvF _ (by simp [field, res, scratch])
      have hvBank : PullBank p a b rows f v := by
        constructor
        · rw [hvField, huF .height (by decide), hheight]
        · rw [hvField, huF .width (by decide), hwidth]
        · rw [hvField, huVector]
        · rw [hvField, huF .matrix (by decide), hmat]
          rfl
      have hvEmpty : workContents v res = [] := by
        change Function.update u.2 (.inr res) [] (.inr res) = _
        exact Function.update_self _ _ _
      obtain ⟨t, k, ht, hk, htOk, htIn, htOut, htRev, htB⟩ :=
        pullCompute_runs hprime hpm rows f v hvB huOk hvBank hvEmpty hrows hflen hshape hvalues hfvalues
      have hwC : a ≤ C := hvBank.width ▸ hvB (.inr (field p .width))
      have hhC : b ≤ C := hvBank.height ▸ hvB (.inr (field p .height))
      have hk' := hk.trans (pullComputeCost_le (m := m) hwC hhC)
      let time := n + ((3 * (workContents u res).length + 2 + k) + 1)
      have hrun : Program.Executes (pullLinear m p) s t time := by
        rw [hcode]
        exact .seq hu (.yes huOk (.seq hv ht))
      have hTail : t.2 input = tail :=
        htIn.trans ((hvF _ (by simp [input])).trans huInput)
      have hod : (workContents u res).length ≤ C := huB (.inr res)
      have hparsed :
          pullLinearPayload (dictionaries m) shape ins M p (s.2 input) =
            some (encodeRow (pullBlock T a rows rhs f), tail) := by
        simp [heq, hread, T]
      refine ⟨t, time, hrun, ?_, ?_, ?_, htOut.trans ((hvF _ (by simp [output])).trans huOut), ?_⟩
      · dsimp only [time, pullLinearCost]
        change n + ((3 * (workContents u res).length + 2 + k) + 1) ≤
          pullReadCost m B + 3 * C + 3 + pullComputeCost m C C C
        omega
      · rw [htIn, hvF _ (by simp [input])]
        exact hui
      · simp [hparsed, htOk, hok]
      · intro out tail' hh _
        rw [hparsed] at hh
        obtain ⟨rfl, rfl⟩ := Option.some.inj hh
        refine ⟨hTail, ?_⟩
        rw [htRev, hvF _ (by simp [reverseOutput]), huRev]
        change (encodeRow (pullBlock T a rows u.1.rhs.val f)).reverse ++ s.2 reverseOutput = _
        rw [huRhs]

private noncomputable def linearInputPolynomial (m : Nat) : Polynomial Nat :=
  7 * Polynomial.X + vectorWordPolynomial m + 15

private theorem linearInputPolynomial_eval (m B : Nat) :
    (linearInputPolynomial m).eval B = pullReadCost m B := by
  simp [linearInputPolynomial, vectorWordPolynomial_eval, pullReadCost]

private noncomputable def linearWordPolynomial (m : Nat) : Polynomial Nat :=
  let prep := linearInputPolynomial m
  let next := Polynomial.X + prep
  prep + 3 * next + 3 + (pullComputePolynomial m).comp next

private theorem linearWordPolynomial_eval (m B : Nat) :
    (linearWordPolynomial m).eval B = pullLinearCost m B := by
  simp [linearWordPolynomial, Polynomial.eval_comp, linearInputPolynomial_eval,
    pullComputePolynomial_eval, pullLinearCost, pullLinearStackBound]

private theorem linearWord_runs (m : Nat) (hm : 3 ≤ m) : LinearRuns m (linearWordPolynomial m) := by
  intro shape ins M s B p hp hok hcache hB
  rw [linearWordPolynomial_eval]
  exact pullLinear_cached_runs hm shape ins M s B p hp hok hcache hB

end Machine

/-- Dense coefficient access and affine row pullback have a finite-alphabet
Boolean-port TM2 with polynomial time and exact output on every word. -/
theorem wordSubroutine : WordSubroutine := by
  intro m hm
  exact ⟨runWord m, Machine.portRuns_of_linearRuns m (Machine.linearWordPolynomial m)
    (Machine.linearWord_runs m hm), runWord_correct m hm⟩

end TopicsUA.CSP.Runtime.DenseMatrixEntryPullWords
