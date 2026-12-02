import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.DenseMatrixEvalComposeWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.DenseMatrixEvalComposeWords

open DenseMatrixEvalComposeWordsSpec Affine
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
abbrev Point := List (List Nat)
structure MatrixRow where
  constant : Nat
  coefficient : List Nat

abbrev Block := List MatrixRow
abbrev Matrices := List Block

private inductive ScalarOp
  | add | mul

private def ScalarOp.eval {p : Nat} (op : ScalarOp) (a b : ZMod p) : ZMod p :=
  match op with
  | .add => a + b
  | .mul => a * b

structure ScalarTable where
  prime : Nat
  add : Nat → Nat → Nat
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
  let mul := rows .mul
  let read := fun (table : List (List Nat)) a b =>
    ((table[a]?).getD [])[b]?.getD 0
  ⟨p, read add, read mul⟩

private def dictionaries (m : Nat) : List ScalarTable :=
  (allowedPrimes m).attach.map fun p =>
    makeScalarTable p.val (allowedPrime_spec.mp p.property).2.1

private def dictionary (tables : List ScalarTable) (p : Nat) : Option ScalarTable :=
  tables.find? fun r => r.prime == p

private def item {α : Type} [Inhabited α] (xs : List α) (i : Nat) : α :=
  xs[i]?.getD default

private def dot (T : ScalarTable) (a b : List Nat) : Nat :=
  (a.zip b).foldl (fun acc (x, y) => T.add acc (T.mul x y)) 0

def evalBlock (T : ScalarTable) (M : Block) (v : List Nat) : List Nat :=
  M.map fun row => T.add row.constant (dot T row.coefficient v)

def composeBlock (T : ScalarTable) (inputs : Nat) (M N : Block) : Block :=
  let offsets := N.map MatrixRow.constant
  let columns := (List.range inputs).map fun j => N.map fun row => item row.coefficient j
  M.map fun row =>
    ⟨T.add row.constant (dot T row.coefficient offsets),
      columns.map (dot T row.coefficient)⟩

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

private theorem evalBlock_length (T : ScalarTable) (M : Block) (x : List Nat) :
    (evalBlock T M x).length = M.length := by
  simp [evalBlock]

/-- Composition always has the new input width. There is no expression
or pointer to an earlier matrix in any row. -/
theorem composeBlock_shape (T : ScalarTable) (a : Nat) (M N : Block) :
    (composeBlock T a M N).length = M.length ∧
      ∀ row ∈ composeBlock T a M N, row.coefficient.length = a := by
  constructor
  · simp [composeBlock]
  · intro row h
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    simp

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

private def readPoint (shape : Shape) : Reader Point :=
  readBy (fun (p, n) => TimeModelSpec.readList (readScalar p) n) shape

private def readDimensions (shape : Shape) : Reader (List Nat) :=
  TimeModelSpec.readList TimeModelSpec.readUnary shape.length

private def readMatrices (shape : Shape) (input output : List Nat) : Reader Matrices :=
  readBy (fun ((p, _), a, b) =>
    TimeModelSpec.readList (fun w => do
      let (c, rest) ← readScalar p w
      let (xs, tail) ← TimeModelSpec.readList (readScalar p) a rest
      pure (⟨c, xs⟩, tail)) b) (shape.zip (input.zip output))

private def encodePoint (x : Point) : Word :=
  x.flatMap (List.flatMap TimeModelSpec.unary)

private def encodeMatrices (M : Matrices) : Word :=
  M.flatMap (List.flatMap fun row =>
    TimeModelSpec.unary row.constant ++ row.coefficient.flatMap TimeModelSpec.unary)

private def runEval (tables : List ScalarTable) (shape : Shape) : Reader Word := fun w => do
  let (ins, rest) ← readDimensions shape w
  let (M, rest) ← readMatrices shape ins (shape.map Prod.snd) rest
  let (x, rest) ← readPoint (shape.zipWith (fun (p, _) n => (p, n)) ins) rest
  let y ← (shape.zip (M.zip x)).mapM fun ((p, _), block, v) => do
    let T ← dictionary tables p
    pure (evalBlock T block v)
  pure (encodePoint y, rest)

private def runCompose (tables : List ScalarTable) (shape : Shape) : Reader Word := fun w => do
  let (ins, rest) ← readDimensions shape w
  let (mid, rest) ← readDimensions shape rest
  let (M, rest) ← readMatrices shape mid (shape.map Prod.snd) rest
  let (N, rest) ← readMatrices shape ins mid rest
  let out ← (shape.zip (ins.zip (M.zip N))).mapM fun ((p, _), a, Mb, Nb) => do
    let T ← dictionary tables p
    pure (composeBlock T a Mb Nb)
  pure (encodeMatrices out, rest)

private def dispatch (tables : List ScalarTable) (shape : Shape) : Nat → Reader Word
  | 2 => runEval tables shape
  | 3 => runCompose tables shape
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

private theorem evalBlock_rep {p a b : Nat} (hp : p.Prime) (M : Matrix (ZMod p) a b)
    (x : Fin a → ZMod p) :
    evalBlock (makeScalarTable p hp) (matrixRows M) (residues x) = residues (M.eval x) := by
  simp only [evalBlock, matrixRows, List.map_ofFn, Function.comp_def, residues]
  apply congrArg List.ofFn
  funext i
  change (makeScalarTable p hp).add (M.offset i).val
    (dot (makeScalarTable p hp) (residues (M.coeff i)) (residues x)) = (M.eval x i).val
  rw [dot_residues, scalar_add]
  rfl

private theorem range_ofFn (n : Nat) : List.range n = List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem <;> simp

/-- The finite-residue matrix code computes the same materialized matrix
as the typed affine composition. -/
private theorem composeBlock_rep {p a b c : Nat} (hp : p.Prime)
    (M : Matrix (ZMod p) b c) (N : Matrix (ZMod p) a b) :
    composeBlock (makeScalarTable p hp) a (matrixRows M) (matrixRows N) =
      matrixRows (M.compose N) := by
  simp only [composeBlock, matrixRows, range_ofFn a, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext i
  simp only [item_residues]
  change MatrixRow.mk ((makeScalarTable p hp).add (M.offset i).val
    (dot (makeScalarTable p hp) (residues (M.coeff i)) (residues N.offset)))
      (List.ofFn fun j : Fin a =>
        dot (makeScalarTable p hp) (residues (M.coeff i)) (residues fun k => N.coeff k j)) =
    MatrixRow.mk ((M.compose N).offset i).val (residues ((M.compose N).coeff i))
  congr 1
  · rw [dot_residues, scalar_add]
    rfl
  · unfold residues
    apply congrArg List.ofFn
    funext j
    change dot _ (residues (M.coeff i)) (residues (fun k => N.coeff k j)) = _
    rw [dot_residues]
    rfl

/-- A left fold of table products, with the row offset as its seed when
computing an affine value. -/
private def foldProducts (T : ScalarTable) (a : Nat) (xy : List (Nat × Nat)) : Nat :=
  xy.foldl (fun acc (x, y) => T.add acc (T.mul x y)) a

private theorem foldProducts_rep {p : Nat} (hp : p.Prime) {a : Nat} (ha : a < p)
    {xy : List (Nat × Nat)} (hxy : ∀ r ∈ xy, r.1 < p ∧ r.2 < p) :
    foldProducts (makeScalarTable p hp) a xy =
      ((a : ZMod p) + (xy.map fun (x, y) => (x : ZMod p) * y).sum).val := by
  let _ : Fact p.Prime := ⟨hp⟩
  let xs := xy.map (fun (x, y) => ((x : ZMod p), (y : ZMod p)))
  have hxs : (xs.map fun (x, y) => (x.val, y.val)) = xy := by
    simp only [xs, List.map_map]
    conv_rhs => rw [← List.map_id (l := xy)]
    apply List.map_congr_left
    intro r hr
    have h := hxy r hr
    cases r
    simp [Function.comp_def, ZMod.val_natCast_of_lt h.1, ZMod.val_natCast_of_lt h.2]
  have h := scalar_fold hp (a : ZMod p) xs
  rw [ZMod.val_natCast_of_lt ha, hxs] at h
  simpa [foldProducts, xs, Function.comp_def] using h

private theorem foldProducts_lt {p : Nat} (hp : p.Prime) {a : Nat} (ha : a < p)
    {xy : List (Nat × Nat)} (hxy : ∀ r ∈ xy, r.1 < p ∧ r.2 < p) :
    foldProducts (makeScalarTable p hp) a xy < p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [foldProducts_rep hp ha hxy]
  exact ZMod.val_lt _

private theorem foldProducts_add_dot {p : Nat} (hp : p.Prime) {a : Nat} (ha : a < p)
    {xs ys : List Nat} (hx : ∀ x ∈ xs, x < p) (hy : ∀ y ∈ ys, y < p) :
    foldProducts (makeScalarTable p hp) a (xs.zip ys) =
      (makeScalarTable p hp).add a (dot (makeScalarTable p hp) xs ys) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hxy : ∀ r ∈ xs.zip ys, r.1 < p ∧ r.2 < p := by
    rintro ⟨x, y⟩ hr
    obtain ⟨hmx, hmy⟩ := List.of_mem_zip hr
    exact ⟨hx _ hmx, hy _ hmy⟩
  change foldProducts _ a _ = (makeScalarTable p hp).add a (foldProducts _ 0 _)
  rw [foldProducts_rep hp ha hxy, foldProducts_rep hp hp.pos hxy]
  simp only [Nat.cast_zero, zero_add]
  conv_rhs => rw [← ZMod.val_natCast_of_lt ha, scalar_add]

private theorem foldProducts_append {T : ScalarTable} (a : Nat) (xs ys : List (Nat × Nat)) :
    foldProducts T a (xs ++ ys) = foldProducts T (foldProducts T a xs) ys := by
  simp only [foldProducts, List.foldl_append]

private theorem foldProducts_range_succ (T : ScalarTable) (a k : Nat) (f : Nat → Nat × Nat) :
    foldProducts T a ((List.range (k + 1)).map f) =
      T.add (foldProducts T a ((List.range k).map f)) (T.mul (f k).1 (f k).2) := by
  rw [List.range_succ, List.map_append, foldProducts_append]
  rfl

private theorem foldProducts_range_lt {p : Nat} (hp : p.Prime) {a k : Nat} (ha : a < p)
    (f : Nat → Nat × Nat) (hf : ∀ i < k, (f i).1 < p ∧ (f i).2 < p) :
    foldProducts (makeScalarTable p hp) a ((List.range k).map f) < p := by
  apply foldProducts_lt hp ha
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact hf i (List.mem_range.mp hi)

private theorem range_items_eq_zip (xs ys : List Nat) (hLen : xs.length = ys.length) :
    (List.range xs.length).map (fun i => (item xs i, item ys i)) = xs.zip ys := by
  apply List.ext_getElem
  · simp [hLen]
  · intro i hi₁ _
    have hx : i < xs.length := by simpa using hi₁
    have hy : i < ys.length := hLen ▸ hx
    simp [item, hx, hy]

/-- A flat stream of fixed-width rows stores cell `j` of row `i` at
linear ordinal `i * width + j`. -/
private theorem flatMap_getElem?_rectangular {α β : Type*}
    (rows : List α) (entries : α → List β) (width i j : Nat)
    (hwidth : ∀ row ∈ rows, (entries row).length = width)
    (hi : i < rows.length) (hj : j < width) :
    (rows.flatMap entries)[i * width + j]? = (entries rows[i])[j]? := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    have hr : (entries row).length = width := hwidth _ List.mem_cons_self
    have hrest : ∀ r ∈ rows, (entries r).length = width :=
      fun r hm => hwidth r (List.mem_cons_of_mem _ hm)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      exact List.getElem?_append_left (hr ▸ hj)
    | succ i =>
      have hi' : i < rows.length := by simpa using hi
      have hskip : (entries row).length ≤ (i + 1) * width + j := by
        rw [hr, Nat.add_mul, Nat.one_mul]
        omega
      rw [List.flatMap_cons, List.getElem?_append_right hskip, hr,
        show (i + 1) * width + j - width = i * width + j by
          rw [Nat.add_mul, Nat.one_mul]
          omega]
      exact ih i hrest hi'

private theorem matrixRows_flat_getElem? {p a b : Nat} (M : Matrix (ZMod p) a b)
    (i : Fin b) {j : Nat} (hj : j < a + 1) :
    ((matrixRows M).flatMap (fun r => r.constant :: r.coefficient))[i.val * (a + 1) + j]? =
      ((M.offset i).val :: residues (M.coeff i))[j]? := by
  have hheight : i.val < (matrixRows M).length := by simpa [matrixRows]
  have hwidth (r : MatrixRow) (hr : r ∈ matrixRows M) :
      (r.constant :: r.coefficient).length = a + 1 := by
    obtain ⟨row, rfl⟩ := List.mem_ofFn.mp hr
    simp [residues]
  rw [flatMap_getElem?_rectangular (matrixRows M) _ _ _ _ hwidth hheight hj]
  simp [matrixRows]

end Representation

section RoundTrip

private abbrev primeOrder (P : PrimeSpace) : List P.primes :=
  (Finset.univ : Finset P.primes).sort

private def shapeOf (P : PrimeSpace) (n : Dimensions P) : Shape :=
  (primeOrder P).map fun p => (p.val, n p)

private def pointOf {P : PrimeSpace} {n : Dimensions P} (x : Vector P n) : Point :=
  (primeOrder P).map fun p => residues (x p)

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

private theorem encodePoint_of {P : PrimeSpace} {n : Dimensions P} (x : Vector P n) :
    encodePoint (pointOf x) = encodeVector x := by
  simp only [encodePoint, pointOf, encodeVector, List.flatMap_map, residues]
  apply congrArg (fun f => (primeOrder P).flatMap f)
  funext p
  exact flatMap_ofFn _ _

private theorem readPoint_prefix {P : PrimeSpace} {n : Dimensions P}
    (x : Vector P n) (w : Word) :
    readPoint (shapeOf P n) (encodeVector x ++ w) = some (pointOf x, w) := by
  rw [← encodePoint_of]
  simp only [readPoint, shapeOf, encodePoint, pointOf, List.flatMap_map]
  exact readBy_map_prefix _ _ _ _ _ (fun p _ tail => readResidues_prefix (x p) tail) w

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

private theorem evalMapped {P : PrimeSpace} {a : Dimensions P} {m : Nat} (hm : 3 ≤ m)
    (hp : ∀ p : P.primes, p.val ∣ m - 1)
    (ps : List P.primes) (M : Dense P a P.dimension) (x : Vector P a) :
    (ps.map (fun p => ((p.val, P.dimension p), matrixRows (M p), residues (x p)))).mapM
      (fun r => (dictionary (dictionaries m) r.1.1).bind fun T =>
        some (evalBlock T r.2.1 r.2.2)) =
      some (ps.map fun p => residues ((M p).eval (x p))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def,
      dictionary_found hm (P.isPrime p.val p.property) (hp p), Option.bind_some,
      evalBlock_rep, ih]

theorem evalWord_agreement {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (hp : ∀ p : P.primes, p.val ∣ m - 1) (a : Dimensions P)
    (M : Dense P a P.dimension) (x : Vector P a) :
    runWord m (Request.eval P a M x).encode = (Request.eval P a M x).result := by
  simp only [runWord, runWordOption, dispatch, Request.encode, Request.result, List.append_assoc, readUnary_prefix,
    Option.bind_eq_bind, Option.bind_some]
  rw [readShape_prefix hm P hp]
  simp only [Option.bind_eq_bind, Option.bind_some, runEval]
  rw [readDimensions_prefix, show (shapeOf P P.dimension).map Prod.snd =
    (primeOrder P).map P.dimension by simp [shapeOf, List.map_map, Function.comp_def]]
  simp only [Option.bind_some]
  rw [readMatrices_prefix]
  simp only [Option.bind_some]
  have hs : (shapeOf P P.dimension).zipWith (fun (p, _) n => (p, n)) ((primeOrder P).map a) =
      shapeOf P a := by
    simp only [shapeOf, List.zipWith_map, List.zipWith_self]
  rw [hs, show encodeVector x = encodeVector x ++ [] by simp, readPoint_prefix]
  simp only [Option.bind_some, Option.pure_def, shapeOf, matricesOf, pointOf, List.zip_map']
  rw [evalMapped hm hp]
  simp only [Option.bind_some, List.isEmpty_nil, ite_true, Option.getD_some, List.cons.injEq, true_and]
  exact encodePoint_of (fun p => (M p).eval (x p))

private theorem composeMapped {P : PrimeSpace} {a b : Dimensions P} {m : Nat} (hm : 3 ≤ m)
    (hp : ∀ p : P.primes, p.val ∣ m - 1)
    (ps : List P.primes) (M : Dense P b P.dimension) (N : Dense P a b) :
    (ps.map (fun p => ((p.val, P.dimension p), a p, matrixRows (M p), matrixRows (N p)))).mapM
      (fun r => (dictionary (dictionaries m) r.1.1).bind fun T =>
        some (composeBlock T r.2.1 r.2.2.1 r.2.2.2)) =
      some (ps.map fun p => matrixRows ((M p).compose (N p))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def,
      dictionary_found hm (P.isPrime p.val p.property) (hp p), Option.bind_some,
      composeBlock_rep, ih]

theorem composeWord_agreement {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (hp : ∀ p : P.primes, p.val ∣ m - 1) (a b : Dimensions P)
    (M : Dense P b P.dimension) (N : Dense P a b) :
    runWord m (Request.compose P a b M N).encode = (Request.compose P a b M N).result := by
  simp only [runWord, runWordOption, dispatch, Request.encode, Request.result, List.append_assoc, readUnary_prefix,
    Option.bind_eq_bind, Option.bind_some]
  rw [readShape_prefix hm P hp]
  simp only [Option.bind_eq_bind, Option.bind_some, runCompose]
  rw [readDimensions_prefix]
  simp only [Option.bind_some]
  rw [readDimensions_prefix]
  simp only [Option.bind_some]
  rw [show (shapeOf P P.dimension).map Prod.snd = (primeOrder P).map P.dimension by
    simp [shapeOf, List.map_map, Function.comp_def], readMatrices_prefix]
  simp only [Option.bind_some]
  rw [show encodeDense N = encodeDense N ++ [] by simp, readMatrices_prefix]
  simp only [Option.bind_some, Option.pure_def, shapeOf, matricesOf, List.zip_map']
  rw [composeMapped hm hp]
  simp only [Option.bind_some, List.isEmpty_nil, ite_true, Option.getD_some, List.cons.injEq, true_and]
  exact encodeMatrices_of (fun p => (M p).compose (N p))

/-- The executable word kernels agree with the typed affine specification. -/
theorem runWord_agreement {m : Nat} (hm : 3 ≤ m) (r : Request)
    (hp : ∀ p ∈ r.space, p ∣ m - 1) : runWord m r.encode = r.result := by
  cases r with
  | eval P a M x => exact evalWord_agreement hm (fun q => hp _ q.property) a M x
  | compose P a b M N => exact composeWord_agreement hm (fun q => hp _ q.property) a b M N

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
  rw [ite_eq_left hsort] at hs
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

private theorem readPoint_exact {P : PrimeSpace} {n : Dimensions P} {w rest : Word}
    {xs : Point} (h : readPoint (shapeOf P n) w = some (xs, rest)) :
    ∃ x : Vector P n, xs = pointOf x ∧ w = encodeVector x ++ rest := by
  simp only [readPoint, shapeOf, readBy_map, Function.comp_def] at h
  have hcarry := readBy_fields (γ := fun p : P.primes => Fin (n p) → P.Scalar p)
    (fun p => readList (readScalar p.val) (n p)) (fun _ => residues)
    (fun _ x => (residues x).flatMap unary) (fun _ _ _ _ => readResidues_exact)
    (fun _ _ => 0) (Finset.sort_nodup (Finset.univ : Finset P.primes) (· ≤ ·)) h
  obtain ⟨x, hx, hw⟩ := hcarry
  refine ⟨x, hx, hw.trans ?_⟩
  rw [← encodePoint_of x]
  simp only [encodePoint, pointOf, List.flatMap_map, Function.comp_def]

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

private theorem shape_dimensions (P : PrimeSpace) :
    (shapeOf P P.dimension).map Prod.snd = (primeOrder P).map P.dimension := by
  simp [shapeOf, List.map_map, Function.comp_def]

private theorem shape_zip_dimensions (P : PrimeSpace) (a : Dimensions P) :
    (shapeOf P P.dimension).zipWith (fun (p, _) n => (p, n)) ((primeOrder P).map a) =
      shapeOf P a := by
  simp only [shapeOf, List.zipWith_map, List.zipWith_self]

private theorem eval_exact {m : Nat} {P : PrimeSpace} {w out : Word}
    (h : runEval (dictionaries m) (shapeOf P P.dimension) w = some (out, [])) :
    ∃ (a : Dimensions P) (M : Dense P a P.dimension) (x : Vector P a),
      w = encodeDimensions P a ++ encodeDense M ++ encodeVector x := by
  simp only [runEval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ins, dTail⟩, hd, ⟨mat, mTail⟩, hm, ⟨xs, xTail⟩, hx, y, hy, hf⟩ := h
  obtain ⟨a, rfl, he₁⟩ := readDimensions_exact hd
  rw [shape_dimensions] at hm
  obtain ⟨M, _, he₂⟩ := readMatrices_exact (b := P.dimension) hm
  rw [shape_zip_dimensions] at hx
  obtain ⟨x, _, he₃⟩ := readPoint_exact hx
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  have hEnd : xTail = [] := hf.2
  change dTail = _ at he₂
  change mTail = _ at he₃
  refine ⟨a, M, x, ?_⟩
  simp only [he₁, he₂, he₃, hEnd, List.append_nil, List.append_assoc]

private theorem compose_exact {m : Nat} {P : PrimeSpace} {w out : Word}
    (h : runCompose (dictionaries m) (shapeOf P P.dimension) w = some (out, [])) :
    ∃ (a b : Dimensions P) (M : Dense P b P.dimension) (N : Dense P a b),
      w = encodeDimensions P a ++ encodeDimensions P b ++ encodeDense M ++ encodeDense N := by
  simp only [runCompose, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ins, aTail⟩, ha, ⟨mid, bTail⟩, hb, ⟨u, mTail⟩, hm, ⟨v, nTail⟩, hn, y, hy, hf⟩ := h
  obtain ⟨a, rfl, he₁⟩ := readDimensions_exact ha
  obtain ⟨b, rfl, he₂⟩ := readDimensions_exact hb
  rw [shape_dimensions] at hm
  obtain ⟨M, _, he₃⟩ := readMatrices_exact (b := P.dimension) hm
  obtain ⟨N, _, he₄⟩ := readMatrices_exact (a := a) (b := b) hn
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  change aTail = _ at he₂
  change bTail = _ at he₃
  change mTail = _ at he₄
  have hEnd : nTail = [] := hf.2
  refine ⟨a, b, M, N, ?_⟩
  simp only [he₁, he₂, he₃, he₄, hEnd, List.append_nil, List.append_assoc]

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
    · obtain ⟨a, M, x, rfl⟩ := eval_exact ho
      exact ⟨.eval P a M x, hP, by simp only [Request.encode, List.append_assoc]⟩
    · obtain ⟨a, b, M, N, rfl⟩ := compose_exact ho
      exact ⟨.compose P a b M N, hP, by simp only [Request.encode, List.append_assoc]⟩
    · contradiction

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

private theorem length_le_flatMap_length {α β : Type*} (f : α → List β)
    {ls : List α} {a : α} (ha : a ∈ ls) : (f a).length ≤ (ls.flatMap f).length := by
  induction ls with
  | nil => simp at ha
  | cons b ls ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with he | hmem
    · subst b
      exact Nat.le_add_right _ _
    · exact (ih hmem).trans (Nat.le_add_left _ _)

private theorem width_le_encodeDimensions (P : PrimeSpace) (a : Dimensions P) (p : P.primes) :
    a p ≤ (encodeDimensions P a).length := by
  have hmem : p ∈ primeOrder P := by simp [primeOrder]
  have h := length_le_flatMap_length (fun q => TimeModelSpec.unary (a q)) hmem
  simp only [TimeModelSpec.unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, Nat.zero_add] at h
  exact (Nat.le_succ _).trans h

private theorem height_le_encodeSpace (P : PrimeSpace) (p : P.primes) :
    P.dimension p ≤ (encodeSpace P).length := by
  have hmem : p ∈ primeOrder P := by simp [primeOrder]
  have h := length_le_flatMap_length
    (fun q : P.primes => TimeModelSpec.unary q.val ++ TimeModelSpec.unary (P.dimension q)) hmem
  unfold primeOrder at h
  unfold encodeSpace encodeList
  simp only [TimeModelSpec.unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, Nat.zero_add] at h ⊢
  omega

/-- The complete result word for composition is quadratically bounded in
the length of its request. Unary dimension fields give the bounds even
when the middle space is zero-dimensional. -/
theorem composeResult_length : ComposeResultLength := by
  intro m hm P a b M N
  intro r hp
  let n := r.encode.length
  change (true :: encodeDense (fun p => (M p).compose (N p))).length ≤
    1 + P.primes.card * (n * ((n + 1) * m))
  have ha (p : P.primes) : a p ≤ n := by
    apply (width_le_encodeDimensions P a p).trans
    simp only [n, r, Request.encode, List.length_append]
    omega
  have hb (p : P.primes) : P.dimension p ≤ n := by
    apply (height_le_encodeSpace P p).trans
    simp only [n, r, Request.encode, List.length_append]
    omega
  have hp' (p : P.primes) : p.val ≤ m := by
    have h := Nat.le_of_dvd (by omega : 0 < m - 1) (hp p.val p.property)
    omega
  simpa only [List.length_cons, Nat.add_comm 1] using Nat.add_le_add_right
    (encodeDense_length (fun p => (M p).compose (N p)) n m hp' ha hb) 1

private theorem readList_output_forall {α : Type} (read : Reader α) (P : α → Prop)
    (step : ∀ {w rest x}, read w = some (x, rest) → P x)
    {n : Nat} {w rest : Word} {xs : List α}
    (h : TimeModelSpec.readList read n w = some (xs, rest)) : ∀ x ∈ xs, P x := by
  induction n generalizing w rest xs with
  | zero =>
    simp only [TimeModelSpec.readList, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp
  | succ n ih =>
    simp only [TimeModelSpec.readList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, mid⟩, hx, ⟨xs, tail⟩, hxs, h⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact step hx
    · exact ih hxs _ hy

private theorem readShape_keys {m : Nat} {w rest : Word} {shape : Shape}
    (h : readShape (dictionaries m) w = some (shape, rest)) :
    (shape.map Prod.fst).Pairwise (· < ·) ∧
      ∀ p ∈ shape.map Prod.fst, p ∈ allowedPrimes m := by
  unfold readShape readCounted at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨raw, tail⟩, ⟨⟨n, body⟩, _, hr⟩, hs⟩ := h
  change (if (raw.map Prod.fst).Pairwise (· < ·) then some (raw, tail) else none) =
    some (shape, rest) at hs
  split at hs
  · rename_i hsorted
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    refine ⟨hsorted, ?_⟩
    intro p hp
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hp
    clear hp
    revert r hmem
    apply readList_output_forall _ (fun r : Nat × Nat => r.1 ∈ allowedPrimes m) _ hr
    intro _ _ _ hstep
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨⟨p, next⟩, _, T, hT, ⟨d, tail⟩, _, hrow, _⟩ := hstep
    rw [← hrow]
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hT)
    have hp := List.find?_some (p := fun row : ScalarTable => row.prime == p) hT
    have he : q.val = p := beq_iff_eq.mp hp
    exact he ▸ q.property
  · contradiction

/-- Filtering the ascending dictionary by present keys retains the input order. -/
private theorem readShape_bank_order {m : Nat} {w rest : Word} {shape : Shape}
    (h : readShape (dictionaries m) w = some (shape, rest)) :
    (allowedPrimes m).filter (fun p => (shape.map Prod.fst).contains p) =
      shape.map Prod.fst := by
  obtain ⟨hsort, hkeys⟩ := readShape_keys h
  have hal : (allowedPrimes m).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  apply (hal.filter _).sortedLT.eq_of_mem_iff hsort.sortedLT
  intro p
  simp only [List.mem_filter, List.contains_iff_mem]
  exact ⟨And.right, fun hp => ⟨hkeys p hp, hp⟩⟩

private theorem readShape_height_le {m : Nat} {w rest : Word} {shape : Shape}
    (h : readShape (dictionaries m) w = some (shape, rest)) :
    ∀ r ∈ shape, r.2 ≤ w.length := by
  obtain ⟨P, _, rfl, hw⟩ := readShape_exact h
  intro r hr
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
  rw [hw, List.length_append]
  exact (height_le_encodeSpace P p).trans (Nat.le_add_right _ _)

private theorem readUnaryList_size {n : Nat} {w rest : Word} {xs : List Nat}
    (h : TimeModelSpec.readList TimeModelSpec.readUnary n w = some (xs, rest)) :
    xs.length = n ∧ rest.length ≤ w.length ∧ ∀ x ∈ xs, x + rest.length ≤ w.length := by
  induction n generalizing w rest xs with
  | zero =>
    simp only [TimeModelSpec.readList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    simp only [TimeModelSpec.readList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, mid⟩, hx, ⟨xs, tail⟩, hxs, h⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, htail, hfields⟩ := ih hxs
    dsimp only [Prod.snd] at htail hfields
    have hxsize := readUnary_length hx
    refine ⟨congrArg Nat.succ hlen, by omega, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have hylen := hfields y hy
      omega

private theorem readDimensions_size {shape : Shape} {w rest : Word} {xs : List Nat}
    (h : readDimensions shape w = some (xs, rest)) :
    xs.length = shape.length ∧ rest.length ≤ w.length ∧ ∀ x ∈ xs, x + rest.length ≤ w.length :=
  readUnaryList_size h

private theorem readScalar_numeric_exact {p a : Nat} {w rest : Word}
    (h : readScalar p w = some (a, rest)) :
    a < p ∧ w = TimeModelSpec.unary a ++ rest := by
  unfold readScalar at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨value, tail⟩, hv, h⟩ := h
  split at h
  · rename_i hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hp, readUnary_exact.mp hv⟩
  · contradiction

private theorem readList_numeric_exact {α : Type} (read : Reader α) (P : α → Prop)
    (encode : α → Word)
    (field : ∀ {w rest a}, read w = some (a, rest) → P a ∧ w = encode a ++ rest)
    {n : Nat} {w rest : Word} {xs : List α}
    (h : TimeModelSpec.readList read n w = some (xs, rest)) :
    xs.length = n ∧ (∀ x ∈ xs, P x) ∧ w = xs.flatMap encode ++ rest := by
  induction n generalizing w rest xs with
  | zero =>
    simp only [TimeModelSpec.readList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    simp only [TimeModelSpec.readList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, mid⟩, ha, ⟨xs, tail⟩, hxs, h⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hna, hwa⟩ := field ha
    obtain ⟨hlen, hvalid, hwxs⟩ := ih hxs
    change mid = _ at hwxs
    refine ⟨congrArg Nat.succ hlen, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hna
      · exact hvalid _ hy
    · simp only [List.flatMap_cons, hwa, hwxs, List.append_assoc]

private theorem readBy_numeric_exact {α β : Type} (read : α → Reader β) (P : α → β → Prop)
    (encode : β → Word)
    (field : ∀ a {w rest b}, read a w = some (b, rest) → P a b ∧ w = encode b ++ rest)
    {keys : List α} {w rest : Word} {xs : List β}
    (h : readBy read keys w = some (xs, rest)) :
    List.Forall₂ P keys xs ∧ w = xs.flatMap encode ++ rest := by
  induction keys generalizing w rest xs with
  | nil =>
    simp only [readBy, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.nil, rfl⟩
  | cons a keys ih =>
    simp only [readBy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, mid⟩, hb, ⟨xs, tail⟩, hxs, h⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hvalid, hwb⟩ := field a hb
    obtain ⟨hall, hwt⟩ := ih hxs
    change mid = _ at hwt
    exact ⟨.cons hvalid hall, by simp only [List.flatMap_cons, hwb, hwt, List.append_assoc]⟩

private theorem readScalarList_numeric_exact {p n : Nat} {w rest : Word} {xs : List Nat}
    (h : TimeModelSpec.readList (readScalar p) n w = some (xs, rest)) :
    xs.length = n ∧ (∀ x ∈ xs, x < p) ∧ w = xs.flatMap TimeModelSpec.unary ++ rest :=
  readList_numeric_exact (readScalar p) (· < p) TimeModelSpec.unary readScalar_numeric_exact h

private theorem readPoint_numeric_exact {shape : Shape} {w rest : Word} {vs : Point}
    (h : readPoint shape w = some (vs, rest)) :
    List.Forall₂ (fun (p, n) xs => xs.length = n ∧ ∀ x ∈ xs, x < p) shape vs ∧
      w = encodePoint vs ++ rest := by
  exact readBy_numeric_exact _ _ _ (by
    rintro ⟨p, n⟩ w rest xs hx
    obtain ⟨hlen, hvalid, hw⟩ := readScalarList_numeric_exact hx
    exact ⟨⟨hlen, hvalid⟩, hw⟩) h

private def numericRowReader (p width : Nat) : Reader MatrixRow := fun w => do
  let (c, rest) ← readScalar p w
  let (xs, tail) ← TimeModelSpec.readList (readScalar p) width rest
  pure (⟨c, xs⟩, tail)

private def encodeNumericRow (r : MatrixRow) : Word :=
  TimeModelSpec.unary r.constant ++ r.coefficient.flatMap TimeModelSpec.unary

private theorem readNumericRow_exact {p a : Nat} {w rest : Word} {r : MatrixRow}
    (h : numericRowReader p a w = some (r, rest)) :
    (r.coefficient.length = a ∧ ∀ x ∈ r.constant :: r.coefficient, x < p) ∧
      w = encodeNumericRow r ++ rest := by
  simp only [numericRowReader, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨c, mid⟩, hc, ⟨xs, tail⟩, hxs, h⟩ := h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hclt, hw⟩ := readScalar_numeric_exact hc
  obtain ⟨hlen, hxslt, htail⟩ := readScalarList_numeric_exact hxs
  change mid = _ at htail
  refine ⟨⟨hlen, ?_⟩, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hclt
    · exact hxslt _ hy
  · simp only [hw, htail, encodeNumericRow, List.append_assoc]

private theorem readNumericBlock_exact {p a b : Nat} {w rest : Word} {M : Block}
    (h : TimeModelSpec.readList (numericRowReader p a) b w = some (M, rest)) :
    M.length = b ∧ (∀ r ∈ M, r.coefficient.length = a ∧ ∀ x ∈ r.constant :: r.coefficient, x < p) ∧
      w = M.flatMap encodeNumericRow ++ rest :=
  readList_numeric_exact _ _ _ readNumericRow_exact h

private theorem readMatrices_numeric_exact
    {shape : Shape} {ins outs : List Nat} {w rest : Word} {Ms : Matrices}
    (h : readMatrices shape ins outs w = some (Ms, rest)) :
    List.Forall₂ (fun ((p, _), a, b) M =>
      M.length = b ∧ ∀ r ∈ M, r.coefficient.length = a ∧ ∀ x ∈ r.constant :: r.coefficient, x < p)
      (shape.zip (ins.zip outs)) Ms ∧ w = encodeMatrices Ms ++ rest := by
  exact readBy_numeric_exact _ _ _ (by
    rintro ⟨⟨p, _⟩, a, b⟩ w rest M hM
    obtain ⟨hlen, hvalid, hw⟩ := readNumericBlock_exact hM
    exact ⟨⟨hlen, hvalid⟩, hw⟩) h

private theorem scalarFields_length_le (xs : List Nat) :
    xs.length ≤ (xs.flatMap TimeModelSpec.unary).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [TimeModelSpec.unary, List.flatMap_cons, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil, Nat.zero_add] at *
    omega

private theorem readPoint_numeric_size {shape : Shape} {w rest : Word} {vs : Point}
    (h : readPoint shape w = some (vs, rest)) :
    vs.flatten.length + rest.length ≤ w.length := by
  have henc := (readPoint_numeric_exact h).2
  rw [henc, List.length_append, encodePoint]
  have he : vs.flatten.flatMap TimeModelSpec.unary = vs.flatMap (List.flatMap TimeModelSpec.unary) := by
    simpa only [List.flatMap_id, id_eq] using
      (List.flatMap_assoc (l := vs) (f := id) (g := TimeModelSpec.unary))
  rw [← he]
  exact Nat.add_le_add_right (scalarFields_length_le _) _

private theorem readMatrices_numeric_size
    {shape : Shape} {ins outs : List Nat} {w rest : Word} {Ms : Matrices}
    (h : readMatrices shape ins outs w = some (Ms, rest)) :
    (Ms.flatMap (List.flatMap fun r => r.constant :: r.coefficient)).length + rest.length ≤
      w.length := by
  have henc := (readMatrices_numeric_exact h).2
  rw [henc, List.length_append, encodeMatrices]
  have he : (Ms.flatMap (List.flatMap fun r => r.constant :: r.coefficient)).flatMap
      TimeModelSpec.unary = Ms.flatMap (List.flatMap fun r =>
        TimeModelSpec.unary r.constant ++ r.coefficient.flatMap TimeModelSpec.unary) := by
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro M hM
    rw [List.flatMap_assoc]
    rfl
  rw [← he]
  exact Nat.add_le_add_right (scalarFields_length_le _) _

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

namespace StackProgram

variable {K σ : Type} {Γ : K → Type} {α : Type}

private def Instruction.KeepsControl (f : σ → α) : Instruction Γ σ → Prop
  | .push _ _ => True
  | .pop _ g | .peek _ g => ∀ c a, f (g c a) = f c
  | .load g => ∀ c, f (g c) = f c

private def Program.KeepsControl (f : σ → α) : Program Γ σ → Prop
  | .atom a => a.KeepsControl f
  | .seq a b | .ite _ a b => a.KeepsControl f ∧ b.KeepsControl f
  | .while _ a => a.KeepsControl f

private theorem Program.Executes.control_eq [DecidableEq K]
    {f : σ → α} {a : Program Γ σ} {s t : Data Γ σ} {n : Nat}
    (h : Program.Executes a s t n) (hf : a.KeepsControl f) :
    f t.1 = f s.1 := by
  induction h with
  | atom a s =>
    cases a with
    | push => rfl
    | pop k _ => exact hf s.1 (s.2 k).head?
    | peek k _ => exact hf s.1 (s.2 k).head?
    | load _ => exact hf s.1
  | seq _ _ ih₁ ih₂ => exact (ih₂ hf.2).trans (ih₁ hf.1)
  | yes _ _ ih => exact ih hf.1
  | no _ _ ih => exact ih hf.2
  | stop => rfl
  | more _ _ _ ih₁ ih₂ => exact (ih₂ hf).trans (ih₁ hf)

end StackProgram

namespace Machine

open StackProgram

/-- Each possible prime of the fixed template has a separate group of stacks.
This permits input blocks to be visited in their encoded ascending order. -/
inductive FieldStack
  | present | height | width | middle | matrix | second | vector
  deriving DecidableEq

inductive Scratch
  | count | row | col | inner
  | copyCount | rowCount | colCount | innerCount | seekRow | seekCol
  | cursor | twins
  deriving DecidableEq

private def fieldStacks : List FieldStack :=
  [.present, .height, .width, .middle, .matrix, .second, .vector]

private def scratchStacks : List Scratch :=
  [.count, .row, .col, .inner, .copyCount, .rowCount, .colCount,
    .innerCount, .seekRow, .seekCol, .cursor, .twins]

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
  PortAlphabet (fun _ => Cell m)

private instance alphabetFinite {m : Nat} (k : Register m) : Fintype (Alphabet k) := by
  cases k <;> exact inferInstanceAs (Fintype _)

private structure Control (m : Nat) where
  ok : Bool := true
  bit : Option Bool := none
  top : Option (Cell m) := none
  scalar : Cell m := 0
  tag : Cell m := 0
  prev : Cell m := 0
  accum : Cell m := 0
  left : Cell m := 0
  right : Cell m := 0

private instance controlFinite (m : Nat) : Fintype (Control m) :=
  Fintype.ofEquiv
    (Bool × Option Bool × Option (Cell m) × Cell m × Cell m × Cell m ×
      Cell m × Cell m × Cell m)
    { toFun := fun (ok, bit, top, scalar, tag, prev, accum, left, right) =>
        ⟨ok, bit, top, scalar, tag, prev, accum, left, right⟩
      invFun := fun s =>
        (s.ok, s.bit, s.top, s.scalar, s.tag, s.prev, s.accum, s.left, s.right)
      left_inv := by rintro ⟨_, _, _, _, _, _, _, _, _⟩; rfl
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

private def enterBank {m : Nat} (p : Nat) : Code m :=
  sequence [set (fun s => { s with prev := cell p }),
    tick (field p .present), readCount (field p .height)]

private def readHeaderField (m : Nat) : Code m :=
  sequence [readSmall m, require (fun s => s.prev.val < s.scalar.val),
    test (·.ok) (casesSmall (·.scalar)
      ((allowedPrimes m).map fun p => (p, enterBank p)) reject)]

private def readHeader (m : Nat) : Code m :=
  let count := scratch .count
  sequence [readCount count, repeatCount count (scratch .copyCount) (readHeaderField m)]

private def banks (m : Nat) (body : Nat → Code m) : Code m :=
  sequence ((allowedPrimes m).map fun p => ifPresent p (body p))

private def storeScalar {m : Nat} (p : Nat) (dst : Work m) : Code m :=
  sequence [readSmall p, test (·.ok) (pushWork dst (·.scalar))]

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

private def readRectangle {m : Nat} (p : Nat) (height width dst : Work m) : Code m :=
  sequence [repeatCount height (scratch .rowCount)
    (.seq (storeScalar p dst) (repeatCount width (scratch .colCount) (storeScalar p dst))),
    restoreOrder dst]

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

private def readPlainVector {m : Nat} (p : Nat) (width dst : Work m) : Code m :=
  .seq (repeatCount width (scratch .colCount) (storeScalar p dst)) (restoreOrder dst)

private def readRectangleBank {m : Nat} (p : Nat) (heightKind widthKind target : FieldStack) : Code m :=
  .seq (clearWork (field p target))
    (readRectangle p (field p heightKind) (field p widthKind) (field p target))

private def readVectorBank {m : Nat} (p : Nat) (widthKind target : FieldStack) : Code m :=
  .seq (clearWork (field p target)) (readPlainVector p (field p widthKind) (field p target))

private def resetScratch {m : Nat} : Code m :=
  sequence ((scratchStacks.map scratch).map clearWork)

private def finishKernel {m : Nat} (load calculate : Code m) : Code m :=
  .seq load (test (·.ok) (.seq resetScratch calculate))

private def evalArithmetic (m : Nat) : Code m :=
  banks m fun p => tableCode m p fun T =>
      let i := scratch .row
      let k := scratch .inner
      let mat := field p .matrix
      let a := field p .width
      forIndex (field p .height) i (scratch .rowCount)
        (sequence [clearWork k, matrixAccess mat a i k false captureAcc,
          forIndex a k (scratch .innerCount)
            (sequence [matrixAccess mat a i k true captureLeft,
              listAccess (field p .vector) k captureRight, accumulation T]),
          emitSmall (·.accum)])

private def composeArithmetic (m : Nat) : Code m :=
  banks m fun p => tableCode m p fun T =>
      let i := scratch .row
      let j := scratch .col
      let k := scratch .inner
      let mat := field p .matrix
      let a := field p .width
      let b := field p .middle
      forIndex (field p .height) i (scratch .rowCount)
        (forColumns a j (scratch .colCount)
          (sequence [peekWork j, .ite (·.top.isSome) zeroAcc
              (matrixAccess mat b i j false captureAcc),
            forIndex b k (scratch .innerCount)
              (sequence [matrixAccess mat b i k true captureLeft,
                matrixAccess (field p .second) a k j false captureRight, accumulation T]),
            emitSmall (·.accum)]))

private def evalCode (m : Nat) : Code m :=
  finishKernel (banks m fun p => readVectorBank p .width .vector) (evalArithmetic m)

private def composeCode (m : Nat) : Code m :=
  finishKernel (banks m fun p => readRectangleBank p .middle .width .second) (composeArithmetic m)

private def flushOutput {m : Nat} : Code m :=
  .seq (Program.transferStack reverseOutput output
    (fun s b => { s with bit := b }) (·.bit.isSome) (fun s => s.bit.getD false))
    (.atom (.push output (fun _ => true)))

private def commitPrefix {m : Nat} : Code m :=
  sequence [peekBit 0, require (fun s => s.bit.isNone), test (·.ok) flushOutput]

private def cleanup {m : Nat} : Code m :=
  .seq (clearBits 0) (.seq (clearBits 2) (sequence ((workStacks m).map clearWork)))

private def commit {m : Nat} : Code m := .seq commitPrefix cleanup

private def supportedTag {m : Nat} (c : Control m) : Bool :=
  [2, 3].contains c.tag.val

private def tagCode (m : Nat) : Code m :=
  .seq (readSmall 6) (.seq (set (fun c => { c with tag := c.scalar })) (require supportedTag))

private def matrixInputs (m : Nat) : Code m :=
  .seq (banks m (fun p => readCount (field p .width)))
    (.ite (fun s => s.tag.val == 3)
      (.seq (banks m fun p => readCount (field p .middle))
        (banks m fun p => readRectangleBank p .height .middle .matrix))
      (banks m fun p => readRectangleBank p .height .width .matrix))

private def afterHeader (m : Nat) : Code m :=
  .seq (test (·.ok) (matrixInputs m))
    (test (·.ok) (casesSmall (·.tag) [(2, evalCode m), (3, composeCode m)] reject))

/-- The polynomial-time kernels keep every unbounded quantity on a stack. -/
private def preCommit (m : Nat) : Code m :=
  .seq (tagCode m) (.seq (test (·.ok) (readHeader m)) (afterHeader m))

private def program (m : Nat) : Code m := .seq (preCommit m) commit

/-- Finite-alphabet TM2 obtained by lowering the two kernels to pushes, pops,
peeks, and guards on finite control. -/
noncomputable def denseMachine (m : Nat) : Turing.FinTM2 :=
  let p := program m
  letI : Fintype p.Label := p.labelFinite
  portMachine (Work m) (fun _ => Cell m) (Option p.Label) (Control m)
    (some p.start) {} (fun
      | none => .load (fun _ => {}) .halt
      | some q => p.code some none q)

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
private theorem denseMachine_runs (m : Nat) (bound : Polynomial Nat)
    (runs : ∀ w : Word, ∃ n d, n ≤ bound.eval w.length ∧
      (program m).Executes (initialData m w) d n ∧ d.2 = outputStacks m (runWord m w)) :
    ∀ w : Word, Nonempty (Turing.TM2OutputsInTime (denseMachine m) w
      (some (runWord m w)) ((bound + 1).eval w.length)) := by
  intro w
  obtain ⟨n, d, hn, hrun, hd⟩ := runs w
  obtain ⟨hr⟩ := denseOutputs hrun hd
  exact ⟨⟨hr.toEvalsTo, by
    simpa only [Polynomial.eval_add, Polynomial.eval_one] using
      hr.steps_le_m.trans (Nat.add_le_add_right hn 1)⟩⟩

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
private theorem denseRuns_of_preCommit (m : Nat) (bound : Polynomial Nat)
    (runs : ∀ w : Word, ∃ d n, (preCommit m).Executes (initialData m w) d n ∧
      n ≤ bound.eval w.length ∧
      (∀ k, k ≠ output → (d.2 k).length ≤ bound.eval w.length) ∧
      commitWord d.1 d.2 = runWord m w) :
    ∃ time : Polynomial Nat, ∀ w : Word,
      Nonempty (Turing.TM2OutputsInTime (denseMachine m) w
        (some (runWord m w)) (time.eval w.length)) := by
  let finalBound : Polynomial Nat :=
    5 * bound + 8 + (Polynomial.C (2 + (workStacks m).length) * (3 * bound + 2) + 1)
  refine ⟨bound + finalBound + 1, denseMachine_runs m (bound + finalBound) ?_⟩
  intro w
  obtain ⟨⟨c, s⟩, n, hn, hcost, hsize, hword⟩ := runs w
  obtain ⟨d, k, hk, hkcost, hclean⟩ := commit_runs c s (bound.eval w.length) hsize
  rw [hword] at hclean
  refine ⟨n + k, d, ?_, .seq hn hk, hclean⟩
  simpa only [finalBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_one] using Nat.add_le_add hcost hkcost

private theorem initialData_input (m : Nat) (w : Word) :
    (initialData m w).2 input = w := rfl

private theorem initialData_noninput (m : Nat) (w : Word) (k : Register m) (hk : k ≠ input) :
    (initialData m w).2 k = [] := by
  change (if h : k = input then _ else []) = []
  rw [dite_eq_right hk]

/-- The stack bound needed by the wrapper follows from the input size and
the time spent inside the body. -/
private theorem denseRuns_of_body (m : Nat) (bound : Polynomial Nat)
    (runs : ∀ w : Word, ∃ d n, (preCommit m).Executes (initialData m w) d n ∧
      n ≤ bound.eval w.length ∧ commitWord d.1 d.2 = runWord m w) :
    ∃ time : Polynomial Nat, ∀ w : Word,
      Nonempty (Turing.TM2OutputsInTime (denseMachine m) w
        (some (runWord m w)) (time.eval w.length)) := by
  apply denseRuns_of_preCommit m (Polynomial.X + bound)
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

/-- Transfer the reference proofs and structured-machine runs to the public
raw-port specification. -/
private theorem wordSubroutine_of_body
    (runs : ∀ m : Nat, 3 ≤ m → ∃ bound : Polynomial Nat, ∀ w : Word, ∃ d n,
      (preCommit m).Executes (initialData m w) d n ∧
      n ≤ bound.eval w.length ∧ commitWord d.1 d.2 = runWord m w) :
    WordSubroutine := by
  intro m hm
  obtain ⟨bound, hbody⟩ := runs m hm
  obtain ⟨time, htime⟩ := denseRuns_of_body m bound hbody
  let p := program m
  letI : Fintype p.Label := p.labelFinite
  refine ⟨Work m, inferInstance, inferInstance, fun _ => Cell m, fun _ => inferInstance,
    Option p.Label, Control m, inferInstance, inferInstance, some p.start, {},
    (fun | none => .load (fun _ => {}) .halt | some q => p.code some none q),
    time, runWord m, htime, ?_, ?_⟩
  · intro r hr
    exact runWord_agreement hm r hr
  · intro w hw
    exact runWord_rejects hw

/-- Unsupported or truncated tags leave the output empty, and still take a
bounded run through the same dispatcher and cleanup code. -/
theorem denseMachine_invalidTag (m : Nat) (w : Word)
    (invalid : ¬ ∃ tag tail, TimeModelSpec.readUnary w = some (tag, tail) ∧
      tag ∈ ([2, 3] : List Nat)) :
    Nonempty (Turing.TM2OutputsInTime (denseMachine m) w (some [])
      (9 * w.length + 25 + (2 + (workStacks m).length) * (3 * w.length + 2))) := by
  let start := initialData m w
  have hinput : start.2 input = w := initialData_input m w
  have hok : start.1.ok = true := rfl
  obtain ⟨t, k, hr, hcost, hsize, ha, hgood, hframe⟩ :=
    readSmall_onWord 6 (by omega : 6 ≤ m + 7) start
  rw [hinput] at hcost hsize ha hgood
  let c := { t.1 with tag := t.1.scalar }
  let supported : Control m → Bool := fun s => [2, 3].contains s.tag.val
  have hno : (c.ok && supported c) = false := by
    cases h : TimeModelSpec.readUnary w with
    | none =>
      rw [h] at ha
      simp [c, ha]
    | some v =>
      obtain ⟨tag, tail⟩ := v
      by_cases hlim : tag < 6
      · have htag : tag ∉ ([2, 3] : List Nat) := fun hmem =>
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
  have hpre : Program.Executes (preCommit m) start r (k + 9) := by
    have htag : Program.Executes (tagCode m) start r (k + (1 + 2)) :=
      .seq hr (.seq hset hreq)
    rw [show k + 9 = (k + (1 + 2)) + (2 + (2 + 2)) by omega]
    exact .seq htag (.seq (htest _) (.seq (htest _) (htest _)))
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

private def readOrderedField (m previous : Nat) : Reader (Nat × Nat) := fun w => do
  let (p, next) ← TimeModelSpec.readUnary w
  if previous < p ∧ p ∈ allowedPrimes m then do
    let (height, tail) ← TimeModelSpec.readUnary next
    pure ((p, height), tail)
  else none

private def enteredBank {m : Nat} (p : Nat) (s : State m) : State m :=
  ({ s.1 with prev := cell p }, Function.update s.2 (.inr (field p .present))
    (0 :: workContents s (field p .present)))

private theorem enterBank_onWord {m : Nat} (p : Nat) (s : State m) :
    let w := s.2 input
    let h := field (m := m) p .height
    let d := enteredBank p s
    ∃ t n, Program.Executes (enterBank p) s t n ∧
      n ≤ 3 * (workContents s h).length + 3 * w.length + 10 ∧
      (t.2 input).length + (workContents t h).length ≤ w.length ∧
      t.1.ok = (s.1.ok && (TimeModelSpec.readUnary w).isSome) ∧
      (∀ height rest, TimeModelSpec.readUnary w = some (height, rest) →
        t = ({ d.1 with top := none, bit := some false },
          Function.update (Function.update d.2 input rest) (.inr h) (List.replicate height 0))) ∧
      ∀ k, k ≠ input → k ≠ .inr h → k ≠ .inr (field p .present) → t.2 k = s.2 k := by
  dsimp only
  let d := enteredBank p s
  let h := field (m := m) p .height
  have hi : d.2 input = s.2 input := by
    simp [d, enteredBank, Function.update_of_ne]
  have hh : workContents d h = workContents s h := by
    have hk : (Sum.inr h : Register m) ≠ .inr (field p .present) := by
      simp [h, field]
    exact Function.update_of_ne hk _ _
  obtain ⟨t, k, hr, hc, hsize, hok, hgood, hkeep⟩ := readCount_onWord h d
  refine ⟨t, 1 + (1 + (k + 1)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .seq (.atom _ _) (.seq (.atom _ _) (.seq hr (.atom _ _)))
  · change 1 + (1 + (k + 1)) ≤ 3 * (workContents s h).length + 3 * (s.2 input).length + 10
    rw [hi] at hc
    change k ≤ 3 * (workContents d h).length + 3 * (s.2 input).length + 7 at hc
    rw [hh] at hc
    omega
  · simpa only [hi] using hsize
  · have he : d.1.ok = s.1.ok := rfl
    simpa only [hi, he] using hok
  · simpa only [hi] using hgood
  · intro k hki hkh hkp
    rw [hkeep k hki hkh]
    exact Function.update_of_ne hkp _ _

private theorem selectedBank {m : Nat} (p : Nat) (keys : List Nat) :
    (((keys.map (fun q => (q, enterBank (m := m) q))).find? (fun x => p == x.1)).map
      Prod.snd).getD reject = if p ∈ keys then enterBank p else reject := by
  induction keys with
  | nil => rfl
  | cons q qs ih =>
    by_cases hpq : p = q
    · subst q
      simp
    · have hne : (p == q) = false := by simp [hpq]
      simpa only [List.map_cons, List.find?_cons, hne, List.mem_cons, hpq, false_or] using ih

private theorem dictionary_isSome_iff {m p : Nat} :
    (dictionary (dictionaries m) p).isSome ↔ p ∈ allowedPrimes m := by
  unfold dictionary dictionaries
  rw [List.find?_isSome]
  constructor
  · rintro ⟨t, ht, htp⟩
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
    have he : q.val = p := beq_iff_eq.mp htp
    exact he ▸ q.property
  · intro hp
    let q : {p : Nat // p ∈ allowedPrimes m} := ⟨p, hp⟩
    exact ⟨_, List.mem_map_of_mem (List.mem_attach _ q), by simp [makeScalarTable, q]⟩

private def headerPrefix {m : Nat} (s : State m) (p : Nat) (rest : Word) : State m :=
  ({ s.1 with scalar := cell p, bit := some false }, Function.update s.2 input rest)

private theorem headerPrefix_run {m : Nat} (s : State m) (hs : s.1.ok = true) :
    ∃ t n, Program.Executes
      (.seq (readSmall m) (require (fun c => c.prev.val < c.scalar.val))) s t n ∧
      n ≤ 4 * (s.2 input).length + 8 ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      (∀ k, k ≠ input → t.2 k = s.2 k) ∧
      ((t.1.ok = true) ↔ ∃ p rest, TimeModelSpec.readUnary (s.2 input) = some (p, rest) ∧
        p < m ∧ s.1.prev.val < p) ∧
      ∀ p rest, TimeModelSpec.readUnary (s.2 input) = some (p, rest) →
        p < m → s.1.prev.val < p → t = headerPrefix s p rest := by
  obtain ⟨u, n, hread, hcost, hsize, huk, hgood, hframe⟩ :=
    readSmall_onWord m (by omega) s
  let b : Control m → Bool := fun c => c.prev.val < c.scalar.val
  let t : State m := ({ u.1 with ok := u.1.ok && b u.1 }, u.2)
  have hrun := Program.Executes.seq hread (require_runs b u.1 u.2)
  refine ⟨t, n + 2, hrun, by omega, hsize, hframe, ?_, ?_⟩
  · cases h : TimeModelSpec.readUnary (s.2 input) with
    | none =>
      have hfalse : u.1.ok = false := by simp [h] at huk; exact huk
      simp [t, hfalse]
    | some out =>
      obtain ⟨p, rest⟩ := out
      by_cases hp : p < m
      · have hu := hgood p rest h hs hp
        have hval : (cell (m := m) p).val = p := Nat.mod_eq_of_lt (by omega)
        have hv : (s.1.prev < cell p) ↔ s.1.prev.val < p := by
          change (s.1.prev.val < (cell (m := m) p).val) ↔ _
          rw [hval]
        simp [t, b, hu, hs, hp, hv]
      · have hfalse : u.1.ok = false := by simp [h, hp] at huk; exact huk
        simp [t, hfalse, hp]
  · intro p rest hp hlim hlt
    have hu := hgood p rest hp hs hlim
    have hval : (cell (m := m) p).val = p := Nat.mod_eq_of_lt (by omega)
    have hv : s.1.prev < cell p := by
      change s.1.prev.val < (cell (m := m) p).val
      rwa [hval]
    simp [t, b, hu, headerPrefix, hs, hv]

private theorem readHeaderField_onWord {m B : Nat} (s : State m) (hs : s.1.ok = true)
    (hi : (s.2 input).length ≤ B)
    (hh : ∀ p ∈ allowedPrimes m, (workContents s (field p .height)).length ≤ B) :
    ∃ t n, Program.Executes (readHeaderField m) s t n ∧
      n ≤ 10 * B + (allowedPrimes m).length + 20 ∧
      (t.2 input).length ≤ (s.2 input).length ∧
      (∀ p ∈ allowedPrimes m, (workContents t (field p .height)).length ≤ B) ∧
      (∀ k, k ≠ input →
        (∀ p ∈ allowedPrimes m, k ≠ .inr (field p .present) ∧ k ≠ .inr (field p .height)) →
        t.2 k = s.2 k) ∧
      t.1.ok = (readOrderedField m s.1.prev.val (s.2 input)).isSome ∧
      (∀ p height rest, readOrderedField m s.1.prev.val (s.2 input) = some ((p, height), rest) →
        ∃ next, TimeModelSpec.readUnary (s.2 input) = some (p, next) ∧
          t.1.prev = cell p ∧ t.1.tag = s.1.tag ∧
          t.2 = Function.update
            (Function.update (enteredBank p (headerPrefix s p next)).2 input rest)
            (.inr (field p .height)) (List.replicate height 0)) := by
  obtain ⟨u, n, hr, hn, hui, huframe, hguard, hugood⟩ := headerPrefix_run s hs
  let bank : List (Nat × Code m) := (allowedPrimes m).map fun p => (p, enterBank p)
  let suffix : Code m := casesSmall (·.scalar) bank reject
  have join {t : State m} {k : Nat} (run : Program.Executes (test (·.ok) suffix) u t k) :
      Program.Executes (readHeaderField m) s t (n + (k + 1)) := by
    cases hr with
    | seq h₁ h₂ =>
      simpa only [readHeaderField, sequence, List.foldr_cons, List.foldr_nil, bank, suffix,
        Nat.add_assoc] using Program.Executes.seq h₁
          (.seq h₂ (.seq run (show Program.Executes pass t t 1 from .atom _ _)))
  by_cases huo : u.1.ok = true
  · obtain ⟨p, next, hup, hpm, hlt⟩ := hguard.mp huo
    have hue := hugood p next hup hpm hlt
    have hnext : u.2 input = next := by rw [hue]; simp [headerPrefix]
    have hval : u.1.scalar.val = p := by
      rw [hue]
      exact Nat.mod_eq_of_lt (by omega)
    have hsuffix : readOrderedField m s.1.prev.val (s.2 input) =
        if p ∈ allowedPrimes m then
          (TimeModelSpec.readUnary next).map (fun (h, rest) => ((p, h), rest))
        else none := by
      unfold readOrderedField
      rw [hup]
      cases hd : TimeModelSpec.readUnary next <;> simp [hlt, hd]
    by_cases hpmem : p ∈ allowedPrimes m
    · rw [ite_eq_left hpmem] at hsuffix
      obtain ⟨t, k, ht, hk, hti, hto, htgood, htframe⟩ := enterBank_onWord p u
      have hselected : Program.Executes
          (((bank.find? (fun x => u.1.scalar.val == x.1)).map Prod.snd).getD reject)
          u t k := by
        rw [hval]
        simpa only [bank, selectedBank, ite_eq_left hpmem] using ht
      obtain ⟨cost, hcost, hcases⟩ := casesSmall_runs (·.scalar) bank reject hselected
      have hrun : Program.Executes (test (·.ok) suffix) u t (k + cost + 1) :=
        .yes huo hcases
      have hkH : workContents u (field p .height) = workContents s (field p .height) :=
        huframe _ (by exact Sum.inr_ne_inl)
      have hcost' : cost ≤ (allowedPrimes m).length := by simpa [bank] using hcost
      change k ≤ 3 * (workContents u (field p .height)).length + 3 * (u.2 input).length + 10 at hk
      rw [hkH] at hk
      have hhP := hh p hpmem
      have hui' := hui.trans hi
      refine ⟨t, _, join hrun, by omega, (Nat.le_add_right _ _ |>.trans hti).trans hui,
        ?_, ?_, ?_, ?_⟩
      · intro q hq
        by_cases he : (field (m := m) q .height) = field p .height
        · rw [he]
          exact (Nat.le_add_left _ _ |>.trans hti).trans hui'
        · have hneq : (Sum.inr (field (m := m) q .height) : Register m) ≠
              .inr (field p .present) := by simp [field]
          rw [show workContents t (field q .height) = workContents u (field q .height) from
              htframe _ Sum.inr_ne_inl (Sum.inr_injective.ne he) hneq,
            show workContents u (field q .height) = workContents s (field q .height) from
              huframe _ Sum.inr_ne_inl]
          exact hh q hq
      · intro key hin hwork
        rw [htframe key hin (hwork p hpmem).2 (hwork p hpmem).1]
        exact huframe key hin
      · rw [hsuffix, hto, huo, hnext]
        cases TimeModelSpec.readUnary next <;> rfl
      · intro q height rest h
        rw [hsuffix] at h
        cases hnxt : TimeModelSpec.readUnary next with
        | none => simp [hnxt] at h
        | some result =>
          obtain ⟨a, tail⟩ := result
          simp [hnxt] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          have ht' := htgood a tail (hnext ▸ hnxt)
          rw [hue] at ht'
          refine ⟨next, hup, ?_, ?_, ?_⟩ <;> rw [ht'] <;> rfl
    · rw [ite_eq_right hpmem] at hsuffix
      let t : State m := ({ u.1 with ok := false }, u.2)
      have hselected : Program.Executes
          (((bank.find? (fun x => u.1.scalar.val == x.1)).map Prod.snd).getD reject)
          u t 1 := by
        rw [hval]
        simpa only [t, bank, selectedBank, ite_eq_right hpmem] using
          (show Program.Executes reject u t 1 from .atom _ _)
      obtain ⟨cost, hcost, hcases⟩ := casesSmall_runs (·.scalar) bank reject hselected
      have hrun : Program.Executes (test (·.ok) suffix) u t (1 + cost + 1) :=
        .yes huo hcases
      have hcost' : cost ≤ (allowedPrimes m).length := by simpa [bank] using hcost
      refine ⟨t, _, join hrun, by omega, hui, ?_, fun k hk _ => huframe k hk,
        by simp [t, hsuffix], by simp [hsuffix]⟩
      intro q hq
      exact (congrArg List.length (huframe _ (by exact Sum.inr_ne_inl))).le.trans (hh q hq)
  · have hFalse : u.1.ok = false := Bool.eq_false_of_not_eq_true huo
    have hsuffix : readOrderedField m s.1.prev.val (s.2 input) = none := by
      unfold readOrderedField
      cases hu : TimeModelSpec.readUnary (s.2 input) with
      | none => rfl
      | some out =>
        obtain ⟨p, rest⟩ := out
        have hlt : ¬ (s.1.prev.val < p ∧ p ∈ allowedPrimes m) := by
          intro ⟨hprev, hmem⟩
          exact huo (hguard.mpr ⟨p, rest, hu, (allowedPrime_spec.mp hmem).1, hprev⟩)
        simp [hu, hlt]
    have hrun : Program.Executes (test (·.ok) suffix) u u 2 := .no hFalse (.atom _ _)
    refine ⟨u, _, join hrun, by omega, hui, ?_, fun k hk _ => huframe k hk,
      by simp [hFalse, hsuffix], by simp [hsuffix]⟩
    intro q hq
    exact (congrArg List.length (huframe _ (by exact Sum.inr_ne_inl))).le.trans (hh q hq)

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

private abbrev accessCursor {m : Nat} : Work m := scratch .cursor
private abbrev accessTwins {m : Nat} : Work m := scratch .twins
private abbrev accessRows {m : Nat} : Work m := scratch .seekRow
private abbrev accessCols {m : Nat} : Work m := scratch .seekCol

private theorem scratch_ne {m : Nat} {i j : Scratch} (h : i ≠ j) :
    (scratch i : Work m) ≠ scratch j := Sum.inl_injective.ne h

private def replaceWork {m : Nat} (s : State m) (k : Work m) (xs : List (Cell m)) :
    State m :=
  (s.1, Function.update s.2 (.inr k) xs)

@[simp] private theorem replaceWork_same {m : Nat} (s : State m) (k : Work m)
    (xs : List (Cell m)) : workContents (replaceWork s k xs) k = xs := by
  exact Function.update_self (Sum.inr k : Register m) xs s.2

@[simp] private theorem replaceWork_other {m : Nat} (s : State m) {i k : Work m}
    (h : i ≠ k) (xs : List (Cell m)) : workContents (replaceWork s k xs) i = workContents s i :=
  Function.update_of_ne (Sum.inr_injective.ne h) _ _

private theorem replaceWork_replace {m : Nat} (s : State m) (k : Work m)
    (xs ys : List (Cell m)) :
    replaceWork (replaceWork s k xs) k ys = replaceWork s k ys := by
  simp [replaceWork]

private def clearTop {m : Nat} (s : State m) : State m :=
  ({s.1 with top := none}, s.2)

private theorem clearTop_replaceWork {m : Nat} (s : State m) (k : Work m)
    (xs : List (Cell m)) : clearTop (replaceWork s k xs) = replaceWork (clearTop s) k xs := rfl

private theorem copyToCursor_executes {m : Nat} (src : Work m) (s : State m)
    (hsrc : src ≠ accessCursor) (hsrt : src ≠ accessTwins)
    (hcursor : workContents s accessCursor = []) (htwins : workContents s accessTwins = []) :
    Program.Executes (copyWork src accessCursor) s
      (replaceWork (clearTop s) accessCursor (workContents s src))
      (11 * (workContents s src).length + 9) := by
  have hr := copyWork_executes src accessCursor hsrc hsrt (scratch_ne (by decide)) s
  have ht : Function.update (Function.update s.2 (.inr accessCursor) (workContents s src))
      (.inr accessTwins) [] = Function.update s.2 (.inr accessCursor) (workContents s src) := by
    apply (Function.update_eq_self_iff (f := Function.update s.2 (.inr accessCursor)
      (workContents s src))).mpr
    rw [Function.update_of_ne (Sum.inr_injective.ne (scratch_ne (by decide : Scratch.twins ≠ .cursor)))]
    exact htwins.symm
  simpa [replaceWork, clearTop, ht, hcursor, htwins] using hr

private theorem repeatSeek_executes {m : Nat} (num snap : Work m) (s : State m)
    (hns : num ≠ snap) (hnt : num ≠ accessTwins) (hst : snap ≠ accessTwins)
    (hcs : accessCursor ≠ snap) (hkeep : s.1.ok = true)
    (hs : workContents s snap = []) (ht : workContents s accessTwins = []) :
    ∃ n, Program.Executes (repeatCount num snap (drop accessCursor)) s
      (replaceWork (clearTop s) accessCursor
        ((workContents s accessCursor).drop (workContents s num).length)) n ∧
      n ≤ 16 * (workContents s num).length + 14 := by
  obtain ⟨n, hr, hn⟩ := repeatDrop_executes num snap accessCursor hns hnt hst hcs
    (scratch_ne (by decide)) s
  simp only [hkeep, ite_true, hs, ht, List.length_nil, Nat.mul_zero,
    Nat.add_zero] at hr hn
  have ht' : Function.update s.2 (.inr accessTwins) [] = s.2 :=
    (Function.update_eq_self_iff (f := s.2)).mpr ht.symm
  have hs' : Function.update s.2 (.inr snap) [] = s.2 :=
    (Function.update_eq_self_iff (f := s.2)).mpr hs.symm
  exact ⟨n, by simpa [replaceWork, clearTop, ht', hs', hkeep] using hr, hn⟩

private theorem fetchCell_executes {m : Nat} (dst : Control m → Cell m → Control m)
    (s : State m) (v : Cell m) (hv : (workContents s accessCursor).head? = some v) :
    Program.Executes (fetch dst) s (dst {s.1 with top := some v} v, s.2) 3 := by
  let peeked : State m := ({s.1 with top := some v}, s.2)
  have hp : Program.Executes (peekWork accessCursor) s peeked 1 := by
    have hp := Program.Executes.atom (.peek (.inr accessCursor)
      (fun c a => {c with top := a}) : Instruction (@Alphabet m) (Control m)) s
    simpa [Instruction.step, hv, peeked, peekWork] using hp
  exact .seq hp (.yes rfl (.atom _ _))

private theorem clearAccessCursor_executes {m : Nat} (s : State m) :
    Program.Executes (clearWork accessCursor) s
      (replaceWork (clearTop s) accessCursor [])
      (3 * (workContents s accessCursor).length + 2) :=
  clearWork_executes accessCursor s

private theorem listAccess_executes {m : Nat} (src idx : Work m)
    (dst : Control m → Cell m → Control m) (s : State m) (v : Cell m)
    (hsc : src ≠ accessCursor) (hst : src ≠ accessTwins)
    (hic : idx ≠ accessCursor) (his : idx ≠ accessCols) (hit : idx ≠ accessTwins)
    (hok : s.1.ok = true)
    (hcursor : workContents s accessCursor = []) (htwins : workContents s accessTwins = [])
    (hcols : workContents s accessCols = [])
    (hv : (workContents s src)[(workContents s idx).length]? = some v) :
    ∃ n, Program.Executes (listAccess src idx dst) s
      ({dst {s.1 with top := some v} v with top := none}, s.2) n ∧
      n ≤ 14 * (workContents s src).length + 16 * (workContents s idx).length + 29 := by
  let afterCopy := replaceWork (clearTop s) accessCursor (workContents s src)
  have hcopy := copyToCursor_executes src s hsc hst hcursor htwins
  have hi : workContents afterCopy idx = workContents s idx := by
    simp [afterCopy, hic, clearTop]
  have hc : workContents afterCopy accessCursor = workContents s src := by simp [afterCopy]
  have hs : workContents afterCopy accessCols = [] := by
    simpa [afterCopy, scratch_ne (m := m) (by decide : Scratch.seekCol ≠ .cursor), clearTop] using hcols
  have ht : workContents afterCopy accessTwins = [] := by
    simpa [afterCopy, scratch_ne (m := m) (by decide : Scratch.twins ≠ .cursor), clearTop] using htwins
  obtain ⟨n, hseek, hn⟩ := repeatSeek_executes idx accessCols afterCopy his hit
    (scratch_ne (by decide)) (scratch_ne (by decide)) hok hs ht
  rw [hi, hc] at hseek
  rw [hi] at hn
  let tail := (workContents s src).drop (workContents s idx).length
  let seeked := replaceWork (clearTop s) accessCursor tail
  have hseeked : replaceWork (clearTop afterCopy) accessCursor tail = seeked := by
    simp only [afterCopy, seeked, clearTop_replaceWork, replaceWork_replace]
    rfl
  change Program.Executes _ _ (replaceWork (clearTop afterCopy) accessCursor tail) _ at hseek
  rw [hseeked] at hseek
  have hhead : (workContents seeked accessCursor).head? = some v := by
    simpa [seeked, tail, List.head?_drop] using hv
  have hfetch := fetchCell_executes dst seeked v hhead
  let fetched : State m := (dst {s.1 with top := some v} v, seeked.2)
  change Program.Executes _ seeked fetched 3 at hfetch
  have hclear := clearAccessCursor_executes fetched
  have hkeep : replaceWork (clearTop fetched) accessCursor [] =
      ({dst {s.1 with top := some v} v with top := none}, s.2) := by
    simp only [fetched, seeked, replaceWork, clearTop, Function.update_idem]
    rw [show Function.update s.2 (.inr accessCursor) [] = s.2 from
      (Function.update_eq_self_iff (f := s.2)).mpr hcursor.symm]
  rw [hkeep] at hclear
  have hlen : (workContents fetched accessCursor).length ≤ (workContents s src).length := by
    change (workContents seeked accessCursor).length ≤ _
    simp [seeked, tail, List.length_drop]
  let result : State m := ({dst {s.1 with top := some v} v with top := none}, s.2)
  have hpass : Program.Executes pass result result 1 := Program.Executes.atom _ _
  refine ⟨_, .seq hcopy (.seq hseek (.seq hfetch (.seq hclear hpass))), ?_⟩
  omega

private theorem rowSeek_executes {m : Nat} (row width : Work m) (s : State m)
    (hir : row ≠ accessRows) (hit : row ≠ accessTwins)
    (hwc : width ≠ accessCursor) (hwr : width ≠ accessRows)
    (hws : width ≠ accessCols) (hwt : width ≠ accessTwins)
    (hok : s.1.ok = true)
    (hrows : workContents s accessRows = [])
    (hcols : workContents s accessCols = []) (htwins : workContents s accessTwins = []) :
    ∃ n, Program.Executes
      (repeatCount row accessRows (.seq (drop accessCursor)
        (repeatCount width accessCols (drop accessCursor)))) s
      (replaceWork (clearTop s) accessCursor ((workContents s accessCursor).drop
        ((workContents s row).length * ((workContents s width).length + 1)))) n ∧
      n ≤ (workContents s row).length * (16 * (workContents s width).length + 30) + 14 := by
  let stride := (workContents s width).length + 1
  let inv (j : Nat) (d : State m) :=
    workContents d accessCursor = (workContents s accessCursor).drop (j * stride) ∧
    (∀ k, k ≠ (.inr accessCursor : Register m) → k ≠ .inr accessRows → d.2 k = s.2 k) ∧
    d.1 = {s.1 with top := (workContents d accessRows).head?}
  have hcr := scratch_ne (m := m) (by decide : Scratch.cursor ≠ .seekRow)
  have hst := scratch_ne (m := m) (by decide : Scratch.seekCol ≠ .twins)
  have hrt := scratch_ne (m := m) (by decide : Scratch.seekRow ≠ .twins)
  have hcs := scratch_ne (m := m) (by decide : Scratch.cursor ≠ .seekCol)
  have hsr := scratch_ne (m := m) (by decide : Scratch.seekCol ≠ .seekRow)
  have hct := scratch_ne (m := m) (by decide : Scratch.cursor ≠ .twins)
  have hseed : inv 0 (loopSeed row accessRows s) := by
    refine ⟨?_, ?_, rfl⟩
    · simp [loopSeed, peekSnapshot, Instruction.step, copiedCounter, workContents,
        Function.update_of_ne (Sum.inr_injective.ne hct),
        Function.update_of_ne (Sum.inr_injective.ne hcr)]
    · intro x hxc hxr
      by_cases hxt : x = .inr accessTwins
      · subst x
        simp [loopSeed, peekSnapshot, Instruction.step, copiedCounter, htwins]
      · simp [loopSeed, peekSnapshot, Instruction.step, copiedCounter,
          Function.update_of_ne hxr, Function.update_of_ne hxt]
  let body : Code m := .seq (drop accessCursor) (repeatCount width accessCols (drop accessCursor))
  let cost := 16 * (workContents s width).length + 15
  have hstep : ∀ j d, inv j d → d.1.ok = true → (workContents d accessRows).length > 0 →
      ∃ e c, Program.Executes body (dropSnapshot accessRows d) e c ∧
        inv (j + 1) (peekSnapshot accessRows e) ∧ e.1.ok = true ∧
        workContents e accessRows = (workContents d accessRows).tail ∧ c ≤ cost := by
    intro j d hd hdok _
    rcases hd with ⟨hcursor, hframe, hctrl⟩
    let d' := replaceWork d accessRows (workContents d accessRows).tail
    let u := replaceWork d' accessCursor (workContents d' accessCursor).tail
    have hdrop : Program.Executes (drop accessCursor) (dropSnapshot accessRows d) u 1 :=
      Program.Executes.atom _ _
    have hframe' (k : Register m) (hkc : k ≠ .inr accessCursor) (hkr : k ≠ .inr accessRows) :
        u.2 k = s.2 k := by
      change Function.update (Function.update d.2 (.inr accessRows) _) (.inr accessCursor) _ k = _
      rw [Function.update_of_ne hkc, Function.update_of_ne hkr, hframe k hkc hkr]
    have hwidth : workContents u width = workContents s width :=
      hframe' (.inr width) (Sum.inr_injective.ne hwc) (Sum.inr_injective.ne hwr)
    have ht : workContents u accessTwins = [] :=
      (hframe' (.inr accessTwins) (Sum.inr_injective.ne hct.symm)
        (Sum.inr_injective.ne hrt.symm)).trans htwins
    have hc : workContents u accessCols = [] :=
      (hframe' (.inr accessCols) (Sum.inr_injective.ne hcs.symm)
        (Sum.inr_injective.ne hsr)).trans hcols
    obtain ⟨n, hn, hcost⟩ := repeatSeek_executes width accessCols u hws hwt hst hcs hdok hc ht
    rw [hwidth] at hn hcost
    let e := replaceWork (clearTop u) accessCursor
      ((workContents u accessCursor).drop (workContents s width).length)
    refine ⟨e, 1 + n, .seq hdrop hn, ⟨?_, ?_, ?_⟩, hdok, ?_, ?_⟩
    · change workContents e accessCursor = _
      have hcur : workContents u accessCursor =
          ((workContents s accessCursor).drop (j * stride)).tail := by
        simp [u, d', hcr, hcursor]
      rw [replaceWork_same, hcur, ← List.drop_one, List.drop_drop, List.drop_drop]
      congr 1
      rw [Nat.succ_mul]
      dsimp [stride]
      omega
    · intro k hkc hkr
      change Function.update u.2 (.inr accessCursor) _ k = _
      rw [Function.update_of_ne hkc, hframe' k hkc hkr]
    · change { e.1 with top := (workContents e accessRows).head? } =
        { s.1 with top := (workContents e accessRows).head? }
      change { {d.1 with top := none} with top := (workContents e accessRows).head? } = _
      rw [hctrl]
    · change (Function.update u.2 (.inr accessCursor)
        ((workContents u accessCursor).drop (workContents s width).length)) (.inr accessRows) = _
      rw [Function.update_of_ne (Sum.inr_injective.ne hcr.symm)]
      change workContents u accessRows = _
      rw [show u = replaceWork d' accessCursor (workContents d' accessCursor).tail from rfl,
        replaceWork_other _ hcr.symm]
      exact replaceWork_same _ _ _
    · dsimp only [cost]
      omega
  obtain ⟨t, n, hr, hinv, _, hempty, hcost⟩ :=
    repeatCount_indexed_exec row accessRows body inv cost hir hit hrt hstep 0 s hseed hok
  simp only [Nat.zero_add] at hinv
  rcases hinv with ⟨hcur, hframe, hcontrol⟩
  have ht : t = replaceWork (clearTop s) accessCursor
      ((workContents s accessCursor).drop ((workContents s row).length * stride)) := by
    apply Prod.ext
    · change t.1 = {s.1 with top := none}
      simp only [hempty, List.head?_nil] at hcontrol
      exact hcontrol
    · funext k
      by_cases hkc : k = .inr accessCursor
      · subst k
        exact hcur.trans (replaceWork_same _ _ _).symm
      · rw [show (replaceWork (clearTop s) accessCursor _).2 k =
            s.2 k from Function.update_of_ne hkc _ _]
        by_cases hkr : k = .inr accessRows
        · subst k
          exact hempty.trans hrows.symm
        · exact hframe k hkc hkr
  rw [ht] at hr
  simp only [copyCost, hrows, htwins, List.length_nil, Nat.mul_zero, Nat.add_zero] at hcost
  refine ⟨n, hr, hcost.trans ?_⟩
  dsimp only [cost]
  have he : (16 * (workContents s width).length + 15 + 4) *
      (workContents s row).length = (16 * (workContents s width).length + 19) *
      (workContents s row).length := by
    congr 1
  rw [he, Nat.mul_comm (workContents s row).length, Nat.add_mul, Nat.add_mul]
  omega

/-- A seek leaves the stored matrix and every unary index available to the next
seek. It charges copying the whole flat matrix and each row and column advance. -/
private theorem matrixAccess_executes {m : Nat} (src width i j : Work m) (coeff : Bool)
    (dst : Control m → Cell m → Control m) (s : State m) (v : Cell m)
    (hsc : src ≠ accessCursor) (hst : src ≠ accessTwins)
    (hwc : width ≠ accessCursor) (hwr : width ≠ accessRows)
    (hws : width ≠ accessCols) (hwt : width ≠ accessTwins)
    (hic : i ≠ accessCursor) (hir : i ≠ accessRows) (hit : i ≠ accessTwins)
    (hjc : j ≠ accessCursor) (hjs : j ≠ accessCols) (hjt : j ≠ accessTwins)
    (hok : s.1.ok = true)
    (hcursor : workContents s accessCursor = []) (htwins : workContents s accessTwins = [])
    (hrows : workContents s accessRows = []) (hcols : workContents s accessCols = [])
    (hv : (workContents s src)[(workContents s i).length * ((workContents s width).length + 1) +
        (workContents s j).length + (if coeff then 1 else 0)]? = some v) :
    ∃ n, Program.Executes (matrixAccess src width i j coeff dst) s
      ({dst {s.1 with top := some v} v with top := none}, s.2) n ∧
      n ≤ 14 * (workContents s src).length +
        (workContents s i).length * (16 * (workContents s width).length + 30) +
        16 * (workContents s j).length + 44 := by
  let orig := workContents s src
  let skippedRows := (workContents s i).length * ((workContents s width).length + 1)
  let skippedCols := (workContents s j).length
  let skippedCoeff := if coeff then 1 else 0
  let after (n : Nat) := replaceWork (clearTop s) accessCursor (orig.drop n)
  have hout (n : Nat) (k : Work m) (hk : k ≠ accessCursor) :
      workContents (after n) k = workContents s k := replaceWork_other _ hk _
  have htop (n : Nat) : (after n).1.ok = true := hok
  have hcols' (n : Nat) : workContents (after n) accessCols = [] :=
    (hout n _ (scratch_ne (by decide))).trans hcols
  have htwins' (n : Nat) : workContents (after n) accessTwins = [] :=
    (hout n _ (scratch_ne (by decide))).trans htwins
  have hcursor' (n : Nat) : workContents (after n) accessCursor = orig.drop n :=
    replaceWork_same _ _ _
  have hreplace (n k : Nat) :
      replaceWork (clearTop (after n)) accessCursor ((orig.drop n).drop k) = after (n + k) := by
    simp only [after, clearTop_replaceWork, replaceWork_replace, List.drop_drop]
    rfl
  have hcopy : Program.Executes (copyWork src accessCursor) s (after 0)
      (11 * orig.length + 9) := by
    simpa only [after, List.drop_zero] using copyToCursor_executes src s hsc hst hcursor htwins
  have hrows' : workContents (after 0) accessRows = [] :=
    (hout 0 _ (scratch_ne (by decide))).trans hrows
  obtain ⟨r, hrow, hrcost⟩ := rowSeek_executes i width (after 0) hir hit hwc hwr hws hwt
    (htop 0) hrows' (hcols' 0) (htwins' 0)
  rw [hout 0 i hic, hout 0 width hwc, hcursor' 0] at hrow
  rw [hout 0 i hic, hout 0 width hwc] at hrcost
  change Program.Executes _ _ (replaceWork (clearTop (after 0)) accessCursor
    ((orig.drop 0).drop skippedRows)) _ at hrow
  rw [hreplace, Nat.zero_add] at hrow
  obtain ⟨c, hcol, hccost⟩ := repeatSeek_executes j accessCols (after skippedRows) hjs hjt
    (scratch_ne (by decide)) (scratch_ne (by decide)) (htop skippedRows)
    (hcols' skippedRows) (htwins' skippedRows)
  rw [hout skippedRows j hjc, hcursor' skippedRows, hreplace] at hcol
  rw [hout skippedRows j hjc] at hccost
  let skipped := skippedRows + skippedCols
  change Program.Executes _ (after skippedRows) (after skipped) _ at hcol
  have hoff : Program.Executes (if coeff then drop accessCursor else pass)
      (after skipped) (after (skipped + skippedCoeff)) 1 := by
    cases coeff
    · simpa only [Bool.false_eq_true, ite_false, skippedCoeff, Nat.add_zero] using
        (show Program.Executes pass (after skipped) (after skipped) 1 from .atom _ _)
    · have ha : Program.Executes (drop accessCursor) (after skipped)
          (replaceWork (after skipped) accessCursor (workContents (after skipped) accessCursor).tail) 1 :=
        Program.Executes.atom _ _
      rw [hcursor', ← List.drop_one, ← show clearTop (after skipped) = after skipped from rfl,
        hreplace] at ha
      exact ha
  have hhead : (workContents (after (skipped + skippedCoeff)) accessCursor).head? = some v := by
    rw [hcursor', List.head?_drop]
    exact hv
  let fetched : State m := (dst {s.1 with top := some v} v, (after (skipped + skippedCoeff)).2)
  have hfetch : Program.Executes (fetch dst) (after (skipped + skippedCoeff)) fetched 3 :=
    fetchCell_executes dst _ v hhead
  let result : State m := ({dst {s.1 with top := some v} v with top := none}, s.2)
  have hclear := clearAccessCursor_executes fetched
  have hkeep : replaceWork (clearTop fetched) accessCursor [] = result := by
    simp only [fetched, after, replaceWork, clearTop, Function.update_idem, result]
    rw [show Function.update s.2 (.inr accessCursor) [] = s.2 from
      (Function.update_eq_self_iff (f := s.2)).mpr hcursor.symm]
  rw [hkeep] at hclear
  have hlen : (workContents fetched accessCursor).length ≤ orig.length := by
    change (workContents (after (skipped + skippedCoeff)) accessCursor).length ≤ _
    rw [hcursor', List.length_drop]
    exact Nat.sub_le _ _
  have hpass : Program.Executes pass result result 1 := Program.Executes.atom _ _
  refine ⟨_, .seq hcopy (.seq hrow (.seq hcol (.seq hoff (.seq hfetch (.seq hclear hpass))))), ?_⟩
  dsimp only [orig] at hlen ⊢
  omega

/-- Effect of a reader that pushes the decoded fields, in reading order,
onto a work stack. The length bounds also cover rejected records. -/
private structure ReaderRun {m : Nat} {α : Type} (parse : Reader α)
    (dst : Work m) (encode : α → List (Cell m)) (growth : Nat) (s t : State m) : Prop where
  ok : t.1.ok = (s.1.ok && (parse (s.2 input)).isSome)
  inputLength : (t.2 input).length ≤ (s.2 input).length
  dstLength : (workContents t dst).length ≤ (workContents s dst).length + growth
  decode : ∀ a rest, parse (s.2 input) = some (a, rest) → s.1.ok = true →
    t.2 input = rest ∧ workContents t dst = (encode a).reverse ++ workContents s dst

private theorem storeScalar_readerRun {m : Nat} (p : Nat) (hp : p ≤ m + 7)
    (dst : Work m) (s : State m) :
    ∃ t k, Program.Executes (storeScalar p dst) s t k ∧
      k ≤ 4 * (s.2 input).length + 9 ∧
      ReaderRun (readScalar p) dst (fun a => [cell a]) 1 s t := by
  obtain ⟨t, k, hr, hc, hi, ho, hd, hgood⟩ := storeScalar_onWord p hp dst s
  exact ⟨t, k, hr, hc, ⟨ho, hi, hd, by simpa using hgood⟩⟩

private theorem dropSnapshot_work {m : Nat} {snapshot k : Work m} (h : k ≠ snapshot) (s : State m) :
    workContents (dropSnapshot snapshot s) k = workContents s k :=
  Function.update_of_ne (Sum.inr_injective.ne h) _ _

private theorem repeatLoop_reader_exec {m : Nat} {α : Type} (snapshot dst : Work m)
    (body : Code m) (parse : Reader α) (encode : α → List (Cell m))
    (growth cost : Nat) (inv : State m → Prop)
    (hne : dst ≠ snapshot)
    (invDrop : ∀ s, inv s → inv (dropSnapshot snapshot s))
    (invPeek : ∀ s, inv s → inv (peekSnapshot snapshot s))
    (step : ∀ s, inv s → s.1.ok = true →
      ∃ t k, Program.Executes body s t k ∧ k ≤ cost ∧ inv t ∧
        ReaderRun parse dst encode growth s t ∧
        workContents t snapshot = workContents s snapshot)
    (s : State m) (hs : inv s) (htop : s.1.top = (workContents s snapshot).head?) :
    let n := (workContents s snapshot).length
    ∃ t k, Program.Executes
      (.while (fun c => c.ok && c.top.isSome)
        (sequence [drop snapshot, body, peekWork snapshot])) s t k ∧
      k ≤ (cost + 4) * n + 1 ∧ inv t ∧ (workContents t snapshot).length ≤ n ∧
      ReaderRun (TimeModelSpec.readList parse n) dst (·.flatMap encode) (growth * n) s t := by
  dsimp only
  generalize hn : (workContents s snapshot).length = n
  induction n generalizing s with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp hn
    have hg : (s.1.ok && s.1.top.isSome) = false := by simp [htop, hnil]
    exact ⟨s, 1, .stop hg, by simp, hs, by omega,
      ⟨by simp [TimeModelSpec.readList], le_rfl, by simp,
        by
          intro a rest h _
          obtain ⟨rfl, rfl⟩ : [] = a ∧ s.2 input = rest := Option.some.inj h |> Prod.mk.inj
          simp⟩⟩
  | succ n ih =>
    cases hok : s.1.ok
    · exact ⟨s, 1, .stop (by simp [hok]), Nat.le_add_left _ _, hs, by omega,
        ⟨by simp [hok], le_rfl, Nat.le_add_right _ _, by simp [hok]⟩⟩
    have hg : (s.1.ok && s.1.top.isSome) = true := by
      rw [hok, htop]
      cases hh : workContents s snapshot with
      | nil => simp [hh] at hn
      | cons => rfl
    let d := dropSnapshot snapshot s
    have hdi : d.2 input = s.2 input := by simp [d, dropSnapshot, Instruction.step]
    have hdo : d.1.ok = s.1.ok := rfl
    have hdd : workContents d dst = workContents s dst := dropSnapshot_work hne s
    obtain ⟨e, j, hr, hj, hei, hed, hkeep⟩ := step d (invDrop s hs) hok
    let u := peekSnapshot snapshot e
    have heTop : u.1.top = (workContents u snapshot).head? := rfl
    have hu : (workContents u snapshot).length = n := by
      change (workContents e snapshot).length = n
      rw [hkeep]
      change (Function.update s.2 (.inr snapshot) ((workContents s snapshot).tail)
        (.inr snapshot)).length = n
      simp only [Function.update_self, List.length_tail, hn, Nat.succ_sub_one]
    have hbody : Program.Executes (sequence [drop snapshot, body, peekWork snapshot])
        s u (1 + (j + (1 + 1))) := .seq (.atom _ _) (.seq hr (.seq (.atom _ _) (.atom _ _)))
    obtain ⟨t, k, ht, hk, hti, hts, htd⟩ := ih u (invPeek e hei) heTop hu
    have hui : u.2 input = e.2 input := rfl
    have hud : workContents u dst = workContents e dst := rfl
    have huo : u.1.ok = e.1.ok := rfl
    refine ⟨t, k + ((1 + (j + (1 + 1))) + 1), .more hg hbody ht, ?_, hti, by omega, ?_⟩
    · rw [Nat.mul_succ]
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [htd.ok, huo, hed.ok, hdi, hdo]
      change ((s.1.ok && (parse (s.2 input)).isSome) &&
          (TimeModelSpec.readList parse n (u.2 input)).isSome) =
        (s.1.ok && (TimeModelSpec.readList parse (n + 1) (s.2 input)).isSome)
      cases hread : parse (s.2 input) with
      | none => simp [TimeModelSpec.readList, hread]
      | some v =>
        obtain ⟨a, rest⟩ := v
        have hread' : parse (d.2 input) = some (a, rest) := hdi ▸ hread
        have hrest : u.2 input = rest := (hed.decode a rest hread' hok).1
        cases hnext : TimeModelSpec.readList parse n rest <;>
          simp [TimeModelSpec.readList, hread, hrest, hnext]
    · exact htd.inputLength.trans (by simpa only [hui, hdi] using hed.inputLength)
    · have h₁ := htd.dstLength
      have h₂ := hed.dstLength
      rw [hud] at h₁
      rw [hdd] at h₂
      rw [Nat.mul_succ]
      omega
    · intro vals rest hread _
      cases ha : parse (s.2 input) with
      | none => simp [TimeModelSpec.readList, ha] at hread
      | some v =>
        obtain ⟨a, mid⟩ := v
        have ha' : parse (d.2 input) = some (a, mid) := hdi ▸ ha
        obtain ⟨hmid, hstored⟩ := hed.decode a mid ha' hok
        have huok : u.1.ok = true := by
          rw [huo, hed.ok, hdo, hok, ha']
          rfl
        have hmid' : u.2 input = mid := hmid
        cases hb : TimeModelSpec.readList parse n mid with
        | none => simp [TimeModelSpec.readList, ha, hb] at hread
        | some v =>
          obtain ⟨as, tail⟩ := v
          simp [TimeModelSpec.readList, ha, hb] at hread
          obtain ⟨rfl, rfl⟩ := hread
          obtain ⟨hi, hd⟩ := htd.decode as tail (hmid' ▸ hb) huok
          refine ⟨hi, ?_⟩
          rw [hud, hstored, hdd] at hd
          simpa only [List.flatMap_cons, List.reverse_append, List.append_assoc] using hd

private theorem clearedWork_work {m : Nat} {clear k : Work m} (h : k ≠ clear) (s : State m) :
    workContents (clearedWork clear s) k = workContents s k :=
  Function.update_of_ne (Sum.inr_injective.ne h) _ _

private theorem clearedWork_input {m : Nat} (clear : Work m) (s : State m) :
    (clearedWork clear s).2 input = s.2 input :=
  by simp [clearedWork, Function.update_of_ne]

private theorem loopSeed_input {m : Nat} (num snapshot : Work m) (s : State m) :
    (loopSeed num snapshot s).2 input = s.2 input := by
  simp [loopSeed, peekSnapshot, copiedCounter, Instruction.step, Function.update_of_ne]

private theorem loopSeed_work {m : Nat} {num snapshot k : Work m} (hk : k ≠ snapshot)
    (hkt : k ≠ scratch .twins) (s : State m) :
    workContents (loopSeed num snapshot s) k = workContents s k := by
  have h₁ : (Sum.inr k : Register m) ≠ .inr snapshot := Sum.inr_injective.ne hk
  have h₂ : (Sum.inr k : Register m) ≠ .inr (scratch .twins) := Sum.inr_injective.ne hkt
  simp only [loopSeed, peekSnapshot, Instruction.step, copiedCounter, workContents,
    Function.update_of_ne h₁, Function.update_of_ne h₂]

private theorem loopSeed_snapshot {m : Nat} {num snapshot : Work m}
    (h : snapshot ≠ scratch .twins) (s : State m) :
    workContents (loopSeed num snapshot s) snapshot = workContents s num := by
  have h₁ : (Sum.inr snapshot : Register m) ≠ .inr (scratch .twins) := Sum.inr_injective.ne h
  simp only [loopSeed, peekSnapshot, Instruction.step, copiedCounter, workContents,
    Function.update_of_ne h₁, Function.update_self]

/-- A counted stack reader has the same success and materialized contents as
the pure counted reader, even if its physical snapshot must be cleared
after a partial iteration. -/
private theorem repeatCount_reader_exec {m : Nat} {α : Type} (num snapshot dst : Work m)
    (body : Code m) (parse : Reader α) (encode : α → List (Cell m)) (growth cost : Nat)
    (inv : State m → Prop)
    (hns : num ≠ snapshot) (hnt : num ≠ scratch .twins) (hst : snapshot ≠ scratch .twins)
    (hds : dst ≠ snapshot) (hdt : dst ≠ scratch .twins)
    (invDrop : ∀ s, inv s → inv (dropSnapshot snapshot s))
    (invPeek : ∀ s, inv s → inv (peekSnapshot snapshot s))
    (invClear : ∀ s, inv s → inv (clearedWork snapshot s))
    (step : ∀ s, inv s → s.1.ok = true →
      ∃ t k, Program.Executes body s t k ∧ k ≤ cost ∧ inv t ∧
        ReaderRun parse dst encode growth s t ∧
        workContents t snapshot = workContents s snapshot)
    (s : State m) (hs : inv (loopSeed num snapshot s)) :
    let n := (workContents s num).length
    ∃ t k, Program.Executes (repeatCount num snapshot body) s t k ∧
      k ≤ copyCost num snapshot s + (cost + 7) * n + 5 ∧ inv t ∧
      workContents t snapshot = [] ∧
      ReaderRun (TimeModelSpec.readList parse n) dst (·.flatMap encode) (growth * n) s t := by
  dsimp only
  let init := loopSeed num snapshot s
  obtain ⟨u, k, hu, hcost, hui, hus, hrun⟩ :=
    repeatLoop_reader_exec snapshot dst body parse encode growth cost inv
      hds invDrop invPeek step init hs rfl
  have hin : init.2 input = s.2 input := loopSeed_input num snapshot s
  have hdst : workContents init dst = workContents s dst := loopSeed_work hds hdt s
  have hlen : (workContents init snapshot).length = (workContents s num).length := by
    rw [show workContents init snapshot = workContents s num from loopSeed_snapshot hst s]
  rw [hlen] at hcost hus hrun
  let t := clearedWork snapshot u
  have ht : Program.Executes (clearWork snapshot) u t
      (3 * (workContents u snapshot).length + 2) := clearWork_executes snapshot u
  have hti : t.2 input = u.2 input := clearedWork_input snapshot u
  have htd : workContents t dst = workContents u dst := clearedWork_work hds u
  refine ⟨t, copyCost num snapshot s + (1 + (k + ((3 * (workContents u snapshot).length + 2) + 1))),
    .seq (copyWork_executes num snapshot hns hnt hst s)
      (.seq (.atom _ _) (.seq hu (.seq ht (.atom _ _)))), ?_,
    invClear u hui, Function.update_self _ _ _, ?_⟩
  · rw [show cost + 7 = cost + 4 + 3 by omega, Nat.add_mul]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · change u.1.ok = _
    simpa only [hin, show init.1.ok = s.1.ok from rfl] using hrun.ok
  · simpa only [hti, hin] using hrun.inputLength
  · simpa only [htd, hdst] using hrun.dstLength
  · intro a rest ha hok
    have ha' : TimeModelSpec.readList parse (workContents s num).length (init.2 input) =
        some (a, rest) := hin ▸ ha
    have hgood := hrun.decode a rest ha' hok
    simpa only [hti, htd, hdst] using hgood

private theorem storeScalar_preserves_work {m p k : Nat} {dst read : Work m} {s t : State m}
    (hr : Program.Executes (storeScalar p dst) s t k) (hne : read ≠ dst) :
    workContents t read = workContents s read := by
  apply hr.untouched
  simp [storeScalar, readSmall, sequence, Program.registers, Instruction.registers, set, getBit,
    test, pushWork, reject, require, pass, hne]

private theorem repeatScalars_runs {m : Nat} (p : Nat) (hp : p ≤ m + 7)
    (width dst : Work m) (hw : width ≠ scratch .colCount) (hwt : width ≠ scratch .twins)
    (hd : dst ≠ scratch .colCount) (hdt : dst ≠ scratch .twins)
    (hwd : width ≠ dst) (B : Nat) (s : State m) (hs : (s.2 input).length ≤ B) :
    ∃ t k, Program.Executes (repeatCount width (scratch .colCount) (storeScalar p dst)) s t k ∧
      k ≤ copyCost width (scratch .colCount) s + (4 * B + 16) * (workContents s width).length + 5 ∧
      workContents t (scratch .colCount) = [] ∧ workContents t (scratch .twins) = [] ∧
      workContents t width = workContents s width ∧
      ReaderRun (TimeModelSpec.readList (readScalar p) (workContents s width).length)
        dst (List.map cell) (workContents s width).length s t := by
  let snap : Work m := scratch .colCount
  let twins : Work m := scratch .twins
  have hst : snap ≠ twins := by simp [snap, twins, scratch]
  let inv := fun t : State m => (t.2 input).length ≤ B ∧
    workContents t twins = [] ∧ workContents t width = workContents s width
  have step (a : State m) (ha : inv a) (_ : a.1.ok = true) :
      ∃ t c, Program.Executes (storeScalar p dst) a t c ∧ c ≤ 4 * B + 9 ∧ inv t ∧
        ReaderRun (readScalar p) dst (fun x => [cell x]) 1 a t ∧
        workContents t snap = workContents a snap := by
    obtain ⟨t, c, hr, hc, he⟩ := storeScalar_readerRun p hp dst a
    have frame : workContents t snap = workContents a snap := storeScalar_preserves_work hr hd.symm
    dsimp only [inv] at ha
    refine ⟨t, c, hr, by have := ha.1; omega, ⟨he.inputLength.trans ha.1, ?_, ?_⟩, he, frame⟩
    · exact (storeScalar_preserves_work hr hdt.symm).trans ha.2.1
    · exact (storeScalar_preserves_work hr hwd).trans ha.2.2
  have hcopy : inv (loopSeed width snap s) := by
    refine ⟨by simpa only [loopSeed_input] using hs, ?_, loopSeed_work hw hwt s⟩
    simp [loopSeed, copiedCounter, peekSnapshot, Instruction.step, twins, workContents]
  have hdrop (t : State m) (ht : inv t) : inv (dropSnapshot snap t) := by
    refine ⟨?_, (dropSnapshot_work hst.symm t).trans ht.2.1, (dropSnapshot_work hw t).trans ht.2.2⟩
    simpa [dropSnapshot, Instruction.step, Function.update_of_ne] using ht.1
  have hclear (t : State m) (ht : inv t) : inv (clearedWork snap t) := by
    refine ⟨?_, (clearedWork_work hst.symm t).trans ht.2.1, (clearedWork_work hw t).trans ht.2.2⟩
    simpa only [clearedWork_input] using ht.1
  obtain ⟨t, k, hr, hc, hti, hnil, h⟩ :=
    repeatCount_reader_exec width snap dst (storeScalar p dst) (readScalar p) (fun x => [cell x])
      1 (4 * B + 9) inv hw hwt hst hd hdt hdrop
      (fun _ h => h) hclear step s hcopy
  have hFlatten (xs : List Nat) : xs.flatMap (fun x => [cell (m := m) x]) = xs.map cell :=
    by induction xs <;> simp_all
  simp only [Nat.one_mul, hFlatten, show 4 * B + 9 + 7 = 4 * B + 16 by omega] at h hc
  exact ⟨t, k, hr, hc, hnil, hti.2.1, hti.2.2, h⟩

private def rectangleRowReader (p width : Nat) : Reader MatrixRow := fun w => do
  let (c, rest) ← readScalar p w
  let (xs, tail) ← TimeModelSpec.readList (readScalar p) width rest
  pure (⟨c, xs⟩, tail)

private def rectangleRowCells {m : Nat} (r : MatrixRow) : List (Cell m) :=
  cell r.constant :: r.coefficient.map cell

private theorem repeatScalars_preserves_work {m p k : Nat} {width dst read : Work m}
    {s t : State m}
    (hr : Program.Executes (repeatCount width (scratch .colCount) (storeScalar p dst)) s t k)
    (hnw : read ≠ width) (hnd : read ≠ dst) (hns : read ≠ scratch .colCount)
    (hnt : read ≠ scratch .twins) : workContents t read = workContents s read := by
  apply hr.untouched
  simp [repeatCount, copyWork, clearWork, moveWork, Program.transferStack, Program.clearStack,
    storeScalar, readSmall, sequence, Program.registers, Instruction.registers, set, getBit,
    test, pushWork, reject, require, pass, drop, popWork, peekWork, hnw, hnd, hns, hnt]

private theorem rectangleRow_runs {m : Nat} (p : Nat) (hp : p ≤ m + 7)
    (width dst : Work m) (hw : width ≠ scratch .colCount) (hwt : width ≠ scratch .twins)
    (hd : dst ≠ scratch .colCount) (hdt : dst ≠ scratch .twins) (hwd : width ≠ dst)
    (B W : Nat) (s : State m) (hs : (s.2 input).length ≤ B)
    (hsnap : (workContents s (scratch .colCount)).length ≤ B)
    (htwin : (workContents s (scratch .twins)).length ≤ B)
    (hwidth : (workContents s width).length = W) :
    ∃ t k, Program.Executes (.seq (storeScalar p dst)
        (repeatCount width (scratch .colCount) (storeScalar p dst))) s t k ∧
      k ≤ (4 * B + 27) * W + 10 * B + 23 ∧
      workContents t (scratch .colCount) = [] ∧ workContents t (scratch .twins) = [] ∧
      workContents t width = workContents s width ∧
      ReaderRun (rectangleRowReader p W) dst rectangleRowCells (W + 1) s t := by
  obtain ⟨e, j, he, hj, hread⟩ := storeScalar_readerRun p hp dst s
  have hes : (e.2 input).length ≤ B := hread.inputLength.trans hs
  have hew := storeScalar_preserves_work he hwd
  have hesnap := storeScalar_preserves_work he hd.symm
  have hetwin := storeScalar_preserves_work he hdt.symm
  obtain ⟨t, k, ht, hk, htnil, htnil', htw, hnext⟩ :=
    repeatScalars_runs p hp width dst hw hwt hd hdt hwd B e hes
  rw [hew, hwidth] at hnext
  refine ⟨t, j + k, .seq he ht, ?_, htnil, htnil', htw.trans hew, ?_⟩
  · rw [copyCost, hew, hwidth, hesnap, hetwin] at hk
    rw [show 4 * B + 27 = (4 * B + 16) + 11 by omega, Nat.add_mul]
    omega
  refine ⟨?_, hnext.inputLength.trans hread.inputLength, ?_, ?_⟩
  · rw [hnext.ok, hread.ok]
    by_cases hok : s.1.ok = true
    · cases ha : readScalar p (s.2 input) with
      | none => simp [rectangleRowReader, hok, ha]
      | some v =>
        obtain ⟨a, rest⟩ := v
        have hmid := (hread.decode a rest ha hok).1
        cases hb : TimeModelSpec.readList (readScalar p) W rest <;>
          simp [rectangleRowReader, hok, ha, hmid, hb]
    · have hfalse : s.1.ok = false := Bool.eq_false_of_not_eq_true hok
      simp [hfalse]
  · have d₁ := hread.dstLength
    have d₂ := hnext.dstLength
    omega
  · intro row rest hd hok
    cases ha : readScalar p (s.2 input) with
    | none => simp [rectangleRowReader, ha] at hd
    | some v =>
      obtain ⟨a, middle⟩ := v
      obtain ⟨hm, hdst⟩ := hread.decode a middle ha hok
      have heok : e.1.ok = true := by rw [hread.ok, hok, ha]; rfl
      cases hb : TimeModelSpec.readList (readScalar p) W middle with
      | none => simp [rectangleRowReader, ha, hb] at hd
      | some v =>
        obtain ⟨as, tail⟩ := v
        simp [rectangleRowReader, ha, hb] at hd
        obtain ⟨rfl, rfl⟩ := hd
        obtain ⟨hin, hout⟩ := hnext.decode as tail (hm ▸ hb) heok
        exact ⟨hin, by simpa [rectangleRowCells, hdst, List.reverse_cons, List.append_assoc] using hout⟩

private theorem rectangleRow_preserves_work {m p k : Nat} {width dst read : Work m}
    {s t : State m}
    (hr : Program.Executes (.seq (storeScalar p dst)
      (repeatCount width (scratch .colCount) (storeScalar p dst))) s t k)
    (hnw : read ≠ width) (hnd : read ≠ dst) (hns : read ≠ scratch .colCount)
    (hnt : read ≠ scratch .twins) : workContents t read = workContents s read := by
  cases hr with
  | seq h₁ h₂ =>
    exact (repeatScalars_preserves_work h₂ hnw hnd hns hnt).trans
      (storeScalar_preserves_work h₁ hnd)

private def restoredState {m : Nat} (dst : Work m) (s : State m) : State m :=
  ({s.1 with top := none}, Function.update (Function.update
    (Function.update s.2 (.inr dst) (workContents s dst).reverse)
    (.inr (scratch .twins)) []) (.inr (scratch .cursor)) [])

private def restoreCost {m : Nat} (dst : Work m) (s : State m) : Nat :=
  19 * (workContents s dst).length + 3 * (workContents s (scratch .cursor)).length +
    3 * (workContents s (scratch .twins)).length + 16

private theorem restoredState_work {m : Nat} {dst read : Work m} (hd : read ≠ dst)
    (ht : read ≠ scratch .twins) (hc : read ≠ scratch .cursor) (s : State m) :
    workContents (restoredState dst s) read = workContents s read := by
  have h₁ : (Sum.inr read : Register m) ≠ .inr dst := Sum.inr_injective.ne hd
  have h₂ : (Sum.inr read : Register m) ≠ .inr (scratch .twins) := Sum.inr_injective.ne ht
  have h₃ : (Sum.inr read : Register m) ≠ .inr (scratch .cursor) := Sum.inr_injective.ne hc
  simp only [restoredState, workContents, Function.update_of_ne h₁, Function.update_of_ne h₂,
    Function.update_of_ne h₃]

/-- A counted reader followed by order restoration materializes exactly the
specified cells in input order while charging the restore on failed reads too. -/
private structure RestoredReaderRun {m : Nat} {α : Type} (parse : Reader α)
    (dst : Work m) (encode : α → List (Cell m)) (growth : Nat) (s t : State m) : Prop where
  ok : t.1.ok = (s.1.ok && (parse (s.2 input)).isSome)
  inputLength : (t.2 input).length ≤ (s.2 input).length
  dstLength : (workContents t dst).length ≤ (workContents s dst).length + growth
  decode : ∀ a rest, parse (s.2 input) = some (a, rest) → s.1.ok = true →
    t.2 input = rest ∧ workContents t dst = (workContents s dst).reverse ++ encode a

private theorem ReaderRun.restored {m : Nat} {α : Type} {parse : Reader α}
    {dst : Work m} {encode : α → List (Cell m)} {growth : Nat} {s t : State m}
    (h : ReaderRun parse dst encode growth s t)
    (hdc : dst ≠ scratch .cursor) (hdt : dst ≠ scratch .twins) :
    RestoredReaderRun parse dst encode growth s (restoredState dst t) := by
  have hti : (restoredState dst t).2 input = t.2 input := by
    simp [restoredState, Function.update_of_ne]
  have htd : workContents (restoredState dst t) dst = (workContents t dst).reverse := by
    have h₁ : (Sum.inr dst : Register m) ≠ .inr (scratch .twins) := Sum.inr_injective.ne hdt
    have h₂ : (Sum.inr dst : Register m) ≠ .inr (scratch .cursor) := Sum.inr_injective.ne hdc
    simp only [restoredState, workContents, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_self]
  refine ⟨h.ok, by simpa only [hti] using h.inputLength,
    by simpa only [htd, List.length_reverse] using h.dstLength, ?_⟩
  intro a rest ha hs
  obtain ⟨hi, hd⟩ := h.decode a rest ha hs
  exact ⟨hti.trans hi, by rw [htd, hd, List.reverse_append, List.reverse_reverse]⟩

private theorem readRectangle_runs {m : Nat} (p : Nat) (hp : p ≤ m + 7)
    (height width dst : Work m)
    (hhs : height ≠ scratch .rowCount) (hht : height ≠ scratch .twins)
    (hhc : height ≠ scratch .colCount) (hhcur : height ≠ scratch .cursor)
    (hws : width ≠ scratch .rowCount) (hwt : width ≠ scratch .twins)
    (hwc : width ≠ scratch .colCount) (hwcur : width ≠ scratch .cursor)
    (hds : dst ≠ scratch .rowCount) (hdt : dst ≠ scratch .twins)
    (hdc : dst ≠ scratch .colCount) (hdcur : dst ≠ scratch .cursor)
    (hwd : width ≠ dst) (hhd : height ≠ dst) (hhw : height ≠ width)
    (B : Nat) (s : State m) (hi : (s.2 input).length ≤ B)
    (hcol : (workContents s (scratch .colCount)).length ≤ B) :
    let H := (workContents s height).length
    let W := (workContents s width).length
    ∃ t k, Program.Executes (readRectangle p height width dst) s t k ∧
      k ≤ copyCost height (scratch .rowCount) s + ((4 * B + 27) * W + 10 * B + 30) * H + 5 +
        (19 * ((workContents s dst).length + (W + 1) * H) +
          3 * (workContents s (scratch .cursor)).length + 3 * B + 16) + 1 ∧
      workContents t height = workContents s height ∧
      workContents t width = workContents s width ∧
      workContents t (scratch .rowCount) = [] ∧
      (workContents t (scratch .colCount)).length ≤ B ∧
      workContents t (scratch .twins) = [] ∧ workContents t (scratch .cursor) = [] ∧
      RestoredReaderRun
        (TimeModelSpec.readList (rectangleRowReader p W) H)
        dst (·.flatMap rectangleRowCells) ((W + 1) * H) s t := by
  dsimp only
  let H := (workContents s height).length
  let W := (workContents s width).length
  let row : Work m := scratch .rowCount
  let col : Work m := scratch .colCount
  let twins : Work m := scratch .twins
  let cursor : Work m := scratch .cursor
  let body : Code m := .seq (storeScalar p dst) (repeatCount width col (storeScalar p dst))
  let cost := (4 * B + 27) * W + 10 * B + 23
  let inv := fun t : State m => (t.2 input).length ≤ B ∧
    (workContents t col).length ≤ B ∧ (workContents t twins).length ≤ B ∧
    workContents t width = workContents s width ∧ workContents t height = workContents s height ∧
    workContents t cursor = workContents s cursor
  have hcr : col ≠ row := by simp [col, row, scratch]
  have hct : col ≠ twins := by simp [col, twins, scratch]
  have htr : twins ≠ row := by simp [twins, row, scratch]
  have hcurs : cursor ≠ row := by simp [cursor, row, scratch]
  have hcurt : cursor ≠ twins := by simp [cursor, twins, scratch]
  have hcurc : cursor ≠ col := by simp [cursor, col, scratch]
  have step (a : State m) (ha : inv a) (_ : a.1.ok = true) :
      ∃ t k, Program.Executes body a t k ∧ k ≤ cost ∧ inv t ∧
        ReaderRun (rectangleRowReader p W) dst rectangleRowCells (W + 1) a t ∧
        workContents t row = workContents a row := by
    rcases ha with ⟨hai, hac, hat, haw, hah, hacur⟩
    obtain ⟨t, k, hr, hk, htcol, httwins, htw, hrun⟩ :=
      rectangleRow_runs p hp width dst hwc hwt hdc hdt hwd B W a hai hac hat (by rw [haw])
    have hframe : workContents t row = workContents a row :=
      rectangleRow_preserves_work hr hws.symm hds.symm hcr.symm htr.symm
    refine ⟨t, k, hr, hk, ⟨hrun.inputLength.trans hai, ?_, ?_, htw.trans haw, ?_, ?_⟩, hrun, hframe⟩
    · simp [col, htcol]
    · simp [twins, httwins]
    · exact (rectangleRow_preserves_work hr hhw hhd hhc hht).trans hah
    · exact (rectangleRow_preserves_work hr hwcur.symm hdcur.symm hcurc hcurt).trans hacur
  have hcopy : inv (loopSeed height row s) := by
    refine ⟨by simpa only [loopSeed_input] using hi, ?_, ?_, loopSeed_work hws hwt s,
      loopSeed_work hhs hht s, loopSeed_work hcurs hcurt s⟩
    · simpa only [loopSeed_work hcr hct] using hcol
    · simp [loopSeed, copiedCounter, peekSnapshot, Instruction.step, twins, workContents]
  have hdrop (t : State m) (ht : inv t) : inv (dropSnapshot row t) := by
    rcases ht with ⟨hti, htc, htt, htw, hth, htcur⟩
    refine ⟨?_, ?_, ?_, (dropSnapshot_work hws t).trans htw, (dropSnapshot_work hhs t).trans hth,
      (dropSnapshot_work hcurs t).trans htcur⟩
    · simpa [dropSnapshot, Instruction.step, Function.update_of_ne] using hti
    · simpa only [dropSnapshot_work hcr] using htc
    · simpa only [dropSnapshot_work htr] using htt
  have hclear (t : State m) (ht : inv t) : inv (clearedWork row t) := by
    rcases ht with ⟨hti, htc, htt, htw, hth, htcur⟩
    refine ⟨?_, ?_, ?_, (clearedWork_work hws t).trans htw, (clearedWork_work hhs t).trans hth,
      (clearedWork_work hcurs t).trans htcur⟩
    · simpa only [clearedWork_input] using hti
    · simpa only [clearedWork_work hcr] using htc
    · simpa only [clearedWork_work htr] using htt
  obtain ⟨u, j, hu, hj, hui, hrow, hrun⟩ :=
    repeatCount_reader_exec height row dst body (rectangleRowReader p W) rectangleRowCells
      (W + 1) cost inv hhs hht htr.symm hds hdt hdrop
      (fun _ h => h) hclear step s hcopy
  rcases hui with ⟨hui, huc, hut, huw, huh, hucur⟩
  let t := restoredState dst u
  have hrest : Program.Executes (restoreOrder dst) u t (restoreCost dst u) :=
    restoreOrder_executes dst hdcur hdt u
  refine ⟨t, j + (restoreCost dst u + 1), .seq hu (.seq hrest (.atom _ _)), ?_,
    (restoredState_work hhd hht hhcur u).trans huh,
    (restoredState_work hwd hwt hwcur u).trans huw,
    (restoredState_work hds.symm htr.symm hcurs.symm u).trans hrow, ?_, ?_, ?_,
    hrun.restored hdcur hdt⟩
  · have hlen := hrun.dstLength
    change j + (restoreCost dst u + 1) ≤
      copyCost height row s + ((4 * B + 27) * W + 10 * B + 30) * H + 5 +
        (19 * ((workContents s dst).length + (W + 1) * H) +
          3 * (workContents s cursor).length + 3 * B + 16) + 1
    have hcost : cost + 7 = (4 * B + 27) * W + 10 * B + 30 := rfl
    rw [hcost] at hj
    change (_ : Nat) ≤ (workContents s dst).length + (W + 1) * H at hlen
    change _ ≤ copyCost height row s + ((4 * B + 27) * W + 10 * B + 30) * H + 5 at hj
    change (workContents u (scratch .twins)).length ≤ B at hut
    change workContents u (scratch .cursor) = workContents s (scratch .cursor) at hucur
    change j + (restoreCost dst u + 1) ≤
      copyCost height row s + ((4 * B + 27) * W + 10 * B + 30) * H + 5 +
        (19 * ((workContents s dst).length + (W + 1) * H) +
          3 * (workContents s (scratch .cursor)).length + 3 * B + 16) + 1
    simp only [restoreCost, hucur]
    omega
  · change (workContents (restoredState dst u) col).length ≤ B
    rwa [restoredState_work hdc.symm hct hcurc.symm]
  · simp [t, restoredState, workContents, Function.update_of_ne, scratch]
  · simp [t, restoredState, workContents]

private theorem readPlainVector_runs {m : Nat} (p : Nat) (hp : p ≤ m + 7)
    (width dst : Work m) (hwc : width ≠ scratch .colCount) (hwt : width ≠ scratch .twins)
    (hwcur : width ≠ scratch .cursor)
    (hdc : dst ≠ scratch .colCount) (hdt : dst ≠ scratch .twins)
    (hdcur : dst ≠ scratch .cursor) (hwd : width ≠ dst)
    (B : Nat) (s : State m) (hi : (s.2 input).length ≤ B) :
    let W := (workContents s width).length
    ∃ t k, Program.Executes (readPlainVector p width dst) s t k ∧
      k ≤ copyCost width (scratch .colCount) s + (4 * B + 16) * W + 5 +
        (19 * ((workContents s dst).length + W) + 3 * (workContents s (scratch .cursor)).length + 16) ∧
      workContents t width = workContents s width ∧
      workContents t (scratch .colCount) = [] ∧
      workContents t (scratch .twins) = [] ∧ workContents t (scratch .cursor) = [] ∧
      RestoredReaderRun (TimeModelSpec.readList (readScalar p) W) dst (List.map cell) W s t := by
  dsimp only
  let col : Work m := scratch .colCount
  let twins : Work m := scratch .twins
  let cursor : Work m := scratch .cursor
  have hcurc : cursor ≠ col := by simp [cursor, col, scratch]
  have hcurt : cursor ≠ twins := by simp [cursor, twins, scratch]
  have hct : col ≠ twins := by simp [col, twins, scratch]
  obtain ⟨u, j, hu, hj, huc, hut, huw, hrun⟩ :=
    repeatScalars_runs p hp width dst hwc hwt hdc hdt hwd B s hi
  let t := restoredState dst u
  have hrestore : Program.Executes (restoreOrder dst) u t (restoreCost dst u) :=
    restoreOrder_executes dst hdcur hdt u
  have hucur : workContents u (scratch .cursor) = workContents s (scratch .cursor) :=
    repeatScalars_preserves_work hu hwcur.symm hdcur.symm hcurc hcurt
  refine ⟨t, j + restoreCost dst u, .seq hu hrestore, ?_,
    (restoredState_work hwd hwt hwcur u).trans huw,
    (restoredState_work hdc.symm hct hcurc.symm u).trans huc, ?_, ?_,
    hrun.restored hdcur hdt⟩
  · have hlen := hrun.dstLength
    simp only [restoreCost, hucur, hut, List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  · simp [t, restoredState, workContents, Function.update_of_ne, scratch]
  · simp [t, restoredState, workContents]

private def readOrderedFields (m : Nat) (previous : Nat) : Nat → Reader Shape
  | 0 => fun w => some ([], w)
  | n + 1 => fun w => do
    let (h, next) ← readOrderedField m previous w
    let (hs, rest) ← readOrderedFields m h.1 n next
    pure (h :: hs, rest)

private def readRawShapeField (m : Nat) : Reader (Nat × Nat) := fun w => do
  let (p, next) ← TimeModelSpec.readUnary w
  let _ ← dictionary (dictionaries m) p
  let (height, rest) ← TimeModelSpec.readUnary next
  pure ((p, height), rest)

private theorem readOrderedField_eq (m previous : Nat) (w : Word) :
    readOrderedField m previous w = (do
      let (h, rest) ← readRawShapeField m w
      if previous < h.1 then some (h, rest) else none) := by
  cases hu : TimeModelSpec.readUnary w with
  | none => simp [readOrderedField, readRawShapeField, hu]
  | some out =>
    obtain ⟨p, next⟩ := out
    have hd := @dictionary_isSome_iff m p
    cases htable : dictionary (dictionaries m) p with
    | none =>
      simp [htable] at hd
      simp [readOrderedField, readRawShapeField, hu, htable, hd]
    | some T =>
      simp [htable] at hd
      by_cases hp : previous < p <;> cases hnext : TimeModelSpec.readUnary next <;>
        simp [readOrderedField, readRawShapeField, hu, htable, hd, hp, hnext, Option.pure_def]

private theorem pairwise_prime_insert (previous : Nat) (h : Nat × Nat) (hs : Shape) :
    (previous :: (h :: hs).map Prod.fst).Pairwise (· < ·) ↔
      previous < h.1 ∧ (h.1 :: hs.map Prod.fst).Pairwise (· < ·) := by
  rw [List.map_cons, List.pairwise_cons]
  constructor
  · exact fun h => ⟨h.1 _ List.mem_cons_self, h.2⟩
  · rintro ⟨hprev, htail⟩
    refine ⟨?_, htail⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hprev
    · exact hprev.trans ((List.pairwise_cons.mp htail).1 q hq)

private theorem readOrderedFields_eq (m previous n : Nat) (w : Word) :
    readOrderedFields m previous n w = (do
      let (hs, rest) ← TimeModelSpec.readList (readRawShapeField m) n w
      if (previous :: hs.map Prod.fst).Pairwise (· < ·) then some (hs, rest) else none) := by
  induction n generalizing previous w with
  | zero => simp [readOrderedFields, TimeModelSpec.readList]
  | succ n ih =>
    simp only [readOrderedFields, readOrderedField_eq, TimeModelSpec.readList]
    cases hread : readRawShapeField m w with
    | none => simp
    | some r =>
      obtain ⟨h, next⟩ := r
      by_cases hp : previous < h.1
      · cases hreadTail : TimeModelSpec.readList (readRawShapeField m) n next with
        | none => simp [hp, ih, hreadTail]
        | some r =>
          obtain ⟨hs, rest⟩ := r
          simp only [Option.bind_eq_bind, Option.bind_some, hp, ite_true, ih, hreadTail,
            Option.pure_def, pairwise_prime_insert, true_and]
          split <;> simp_all
      · cases hreadTail : TimeModelSpec.readList (readRawShapeField m) n next with
        | none => simp [hp, hreadTail]
        | some r =>
          obtain ⟨hs, rest⟩ := r
          simp only [Option.bind_eq_bind, Option.bind_some, hp, ite_false, hreadTail,
            Option.pure_def, pairwise_prime_insert, false_and, Option.bind_none]

private theorem readRawShapeField_pos {m : Nat} {w rest : Word} {r : Nat × Nat}
    (h : readRawShapeField m w = some (r, rest)) : 0 < r.1 := by
  unfold readRawShapeField at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨p, next⟩, _, T, ht, ⟨height, tail⟩, _, hrow, _⟩ := h
  rw [← hrow]
  have hp := dictionary_isSome_iff.mp (by rw [ht]; rfl)
  exact (allowedPrime_spec.mp hp).2.1.pos

/-- The same header parser can check the ordering as it reads each field. -/
private theorem readShape_eq_readOrderedFields (m : Nat) (w : Word) :
    readShape (dictionaries m) w = (do
      let (count, rest) ← TimeModelSpec.readUnary w
      readOrderedFields m 0 count rest) := by
  unfold readShape readCounted
  simp only [Option.bind_eq_bind, Option.bind_assoc]
  change (do
    let (count, rest) ← TimeModelSpec.readUnary w
    let (shape, next) ← TimeModelSpec.readList (readRawShapeField m) count rest
    if (shape.map Prod.fst).Pairwise (· < ·) then some (shape, next) else none) = _
  cases hu : TimeModelSpec.readUnary w with
  | none => simp
  | some r =>
    obtain ⟨count, rest⟩ := r
    simp only [Option.bind_eq_bind, Option.bind_some, readOrderedFields_eq]
    cases hraw : TimeModelSpec.readList (readRawShapeField m) count rest with
    | none => simp
    | some r =>
      obtain ⟨shape, next⟩ := r
      have hposFields := readList_output_forall (readRawShapeField m) (fun h => 0 < h.1)
        (fun h => readRawShapeField_pos h) hraw
      have hpos : ∀ p ∈ shape.map Prod.fst, 0 < p := by
        intro p hp
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
        exact hposFields h hh
      simp only [Option.bind_some, List.pairwise_cons]
      simp only [and_iff_right hpos]

private theorem readOrderedField_mem {m previous p height : Nat} {w rest : Word}
    (h : readOrderedField m previous w = some ((p, height), rest)) :
    p ∈ allowedPrimes m := by
  cases hread : TimeModelSpec.readUnary w with
  | none => simp [readOrderedField, hread] at h
  | some out =>
    obtain ⟨q, next⟩ := out
    by_cases hq : previous < q ∧ q ∈ allowedPrimes m
    · cases hn : TimeModelSpec.readUnary next with
      | none => simp [readOrderedField, hread, hq, hn] at h
      | some out =>
        obtain ⟨n, tail⟩ := out
        simp [readOrderedField, hread, hq, hn] at h
        exact h.1.1 ▸ hq.2
    · simp [readOrderedField, hread, hq] at h

private abbrev BankStacks (m : Nat) := (Cell m × FieldStack) → List (Cell m)

private abbrev bankContents {m : Nat} (s : State m) : BankStacks m :=
  fun key => workContents s (.inr key)

private def recordBank {m : Nat} (banks : BankStacks m) (r : Nat × Nat) : BankStacks m :=
  let present := (cell r.1, FieldStack.present)
  let height := (cell r.1, FieldStack.height)
  Function.update (Function.update banks present (0 :: banks present))
    height (List.replicate r.2 0)

private structure HeaderRun {m : Nat} (parsed : Option (Shape × Word)) (s t : State m) : Prop where
  ok : t.1.ok = (s.1.ok && parsed.isSome)
  inputLength : (t.2 input).length ≤ (s.2 input).length
  bitFrame : ∀ i : Fin 3, i ≠ 0 → t.2 (.inl i) = s.2 (.inl i)
  decode : ∀ shape rest, parsed = some (shape, rest) → s.1.ok = true →
    t.2 input = rest ∧ t.1.tag = s.1.tag ∧ bankContents t = shape.foldl recordBank (bankContents s)

private theorem readHeaderField_decode {m : Nat} {s t : State m} {p height : Nat} {rest : Word}
    (frame : ∃ next, TimeModelSpec.readUnary (s.2 input) = some (p, next) ∧
          t.1.prev = cell p ∧ t.1.tag = s.1.tag ∧
          t.2 = Function.update
            (Function.update (enteredBank p (headerPrefix s p next)).2 input rest)
            (.inr (field p .height)) (List.replicate height 0)) :
    t.2 input = rest ∧ t.1.prev = cell p ∧ t.1.tag = s.1.tag ∧
      bankContents t = recordBank (bankContents s) (p, height) := by
  obtain ⟨next, _, hprev, htag, ht⟩ := frame
  refine ⟨?_, hprev, htag, ?_⟩
  · simp [ht, Function.update_of_ne]
  · funext key
    let hkey : Cell m × FieldStack := (cell p, .height)
    let pkey : Cell m × FieldStack := (cell p, .present)
    have hk : (Sum.inr (Sum.inr key) : Register m) ≠ input := Sum.inr_ne_inl
    change t.2 (.inr (.inr key)) = recordBank (bankContents s) (p, height) key
    rw [ht]
    by_cases h : key = hkey
    · subst key
      simp [hkey, field, recordBank]
    by_cases hp : key = pkey
    · subst key
      have he : (Sum.inr (Sum.inr pkey) : Register m) ≠ .inr (.inr hkey) :=
        Sum.inr_injective.ne (Sum.inr_injective.ne h)
      simp [hkey, pkey, field, recordBank, enteredBank, headerPrefix, workContents,
        Function.update_of_ne hk, Function.update_of_ne he]
    · have he : (Sum.inr (Sum.inr key) : Register m) ≠ .inr (.inr hkey) :=
        Sum.inr_injective.ne (Sum.inr_injective.ne h)
      have he' : (Sum.inr (Sum.inr key) : Register m) ≠ .inr (.inr pkey) :=
        Sum.inr_injective.ne (Sum.inr_injective.ne hp)
      simp only [hkey, pkey] at h hp he he'
      simp only [field, Function.update_of_ne he, Function.update_of_ne hk,
        enteredBank, Function.update_of_ne he', headerPrefix, recordBank,
        Function.update_of_ne h, Function.update_of_ne hp]

private abbrev headerSnapshot {m : Nat} : Work m := scratch .copyCount

private theorem readHeaderLoop_runs {m B : Nat} (s : State m)
    (hi : (s.2 input).length ≤ B)
    (hh : ∀ p ∈ allowedPrimes m, (workContents s (field p .height)).length ≤ B)
    (htop : s.1.top = (workContents s headerSnapshot).head?) :
    let len := (workContents s headerSnapshot).length
    ∃ t k, Program.Executes (.while (fun c => c.ok && c.top.isSome)
      (sequence [drop headerSnapshot, readHeaderField m, peekWork headerSnapshot])) s t k ∧
      k ≤ (10 * B + (allowedPrimes m).length + 24) * len + 1 ∧
      (workContents t headerSnapshot).length ≤ len ∧
      (∀ p ∈ allowedPrimes m, (workContents t (field p .height)).length ≤ B) ∧
      HeaderRun (readOrderedFields m s.1.prev.val len (s.2 input)) s t := by
  let snap : Work m := headerSnapshot
  dsimp only
  generalize hn : (workContents s headerSnapshot).length = len
  induction len generalizing s with
  | zero =>
    have hsnap : workContents s snap = [] := List.length_eq_zero_iff.mp hn
    have hg : (s.1.ok && s.1.top.isSome) = false := by simp [htop, hsnap, snap]
    refine ⟨s, 1, .stop hg, by simp, hn.le, hh,
      ⟨by simp [readOrderedFields], le_rfl, fun _ _ => rfl, ?_⟩⟩
    intro shape rest h _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl, rfl⟩
  | succ len ih =>
    cases hs : s.1.ok
    · refine ⟨s, 1, .stop (by simp [hs]), by omega, hn.le, hh,
        ⟨by simp [hs], le_rfl, fun _ _ => rfl, by simp [hs]⟩⟩
    have hg : (s.1.ok && s.1.top.isSome) = true := by
      rw [hs, htop]
      cases h : workContents s headerSnapshot with
      | nil => simp [h] at hn
      | cons => rfl
    let d := dropSnapshot snap s
    have hdok : d.1.ok = true := hs
    have hdprev : d.1.prev = s.1.prev := rfl
    have hdtag : d.1.tag = s.1.tag := rfl
    have hbits (i : Fin 3) : d.2 (.inl i) = s.2 (.inl i) := by
      change (Function.update s.2 (.inr snap) (workContents s snap).tail) (.inl i) =
        s.2 (.inl i)
      exact Function.update_of_ne (by exact Sum.inl_ne_inr) _ _
    have hdb : bankContents d = bankContents s := by
      funext key
      exact dropSnapshot_work Sum.inr_ne_inl s
    have hdbound : ∀ p ∈ allowedPrimes m, (workContents d (field p .height)).length ≤ B := by
      intro p hp
      have he : workContents d (field p .height) = workContents s (field p .height) :=
        congrFun hdb (cell p, .height)
      simpa only [he] using hh p hp
    have hdi : d.2 input = s.2 input := hbits 0
    obtain ⟨e, j, hj, hjc, hji, hhd, hframe, hjo, hjdec⟩ :=
      readHeaderField_onWord (B := B) d hdok (by rw [hdi]; exact hi) hdbound
    have hkeep : workContents e snap = workContents d snap := by
      apply hframe _ Sum.inr_ne_inl
      intro p _
      exact ⟨Sum.inr_injective.ne Sum.inl_ne_inr, Sum.inr_injective.ne Sum.inl_ne_inr⟩
    let u := peekSnapshot snap e
    have hun : (workContents u headerSnapshot).length = len := by
      change (workContents e snap).length = len
      rw [hkeep]
      change (Function.update s.2 (.inr snap) (workContents s snap).tail (.inr snap)).length = len
      simp only [Function.update_self, List.length_tail]
      change (workContents s headerSnapshot).length - 1 = len
      omega
    have hui : (u.2 input).length ≤ B := by
      exact hji.trans (hdi ▸ hi)
    obtain ⟨t, k, hk, hkc, hns, hht, hrun⟩ := ih u hui hhd rfl hun
    have hbody : Program.Executes (sequence [drop snap, readHeaderField m, peekWork snap])
        s u (1 + (j + (1 + 1))) := .seq (.atom _ _) (.seq hj (.seq (.atom _ _) (.atom _ _)))
    have hjp : e.1.ok = (readOrderedField m s.1.prev.val (s.2 input)).isSome := by
      simpa only [hdi, hdprev] using hjo
    have hstep {p height : Nat} {rest : Word}
        (h : readOrderedField m s.1.prev.val (s.2 input) = some ((p, height), rest)) :
        u.2 input = rest ∧ u.1.prev = cell p ∧ u.1.tag = s.1.tag ∧
          bankContents u = recordBank (bankContents s) (p, height) := by
      have he := readHeaderField_decode (hjdec p height rest (by simpa only [hdi, hdprev] using h))
      change e.2 input = rest ∧ e.1.prev = cell p ∧ e.1.tag = s.1.tag ∧
        bankContents e = recordBank (bankContents s) (p, height)
      simpa only [hdb, hdtag] using he
    refine ⟨t, k + ((1 + (j + (1 + 1))) + 1), .more hg hbody hk, ?_, by omega, hht,
      ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [Nat.mul_succ]
      omega
    · rw [hrun.ok, show u.1.ok = e.1.ok from rfl, hjp, hs]
      cases h : readOrderedField m s.1.prev.val (s.2 input) with
      | none => simp [readOrderedFields, h]
      | some out =>
        obtain ⟨⟨p, height⟩, rest⟩ := out
        obtain ⟨hi', hp, _, _⟩ := hstep h
        have hlt := (allowedPrime_spec.mp (readOrderedField_mem h)).1
        have hp' : u.1.prev.val = p := by
          rw [hp]
          exact Nat.mod_eq_of_lt (by omega)
        cases htail : readOrderedFields m p len rest <;>
          simp [readOrderedFields, h, hi', hp', htail]
    · apply hrun.inputLength.trans
      change (e.2 input).length ≤ (s.2 input).length
      simpa only [hdi] using hji
    · intro i hi'
      rw [hrun.bitFrame i hi']
      have hine : (Sum.inl i : Register m) ≠ input := Sum.inl_injective.ne hi'
      have ht' : e.2 (.inl i) = d.2 (.inl i) :=
        hframe _ hine (fun _ _ => ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩)
      exact ht'.trans (hbits i)
    · intro shape rest h _
      simp only [readOrderedFields, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨⟨p, height⟩, next⟩, hp, ⟨rows, tail⟩, htail, he⟩ := h
      obtain ⟨rfl, rfl⟩ : (p, height) :: rows = shape ∧ tail = rest :=
        Prod.mk.inj (Option.some.inj he)
      obtain ⟨hin, huv, htag, hwork⟩ := hstep hp
      have hpLt := (allowedPrime_spec.mp (readOrderedField_mem hp)).1
      have hp' : u.1.prev.val = p := by
        rw [huv]
        exact Nat.mod_eq_of_lt (by omega)
      have hok : u.1.ok = true := by
        change e.1.ok = true
        simp [hjp, hp]
      obtain ⟨hout, htag', hwork'⟩ := hrun.decode rows tail
        (by simpa only [hin, hp'] using htail) hok
      exact ⟨hout, htag'.trans htag, by simpa only [hwork, List.foldl_cons] using hwork'⟩

private theorem repeatHeader_runs {m B : Nat} (s : State m)
    (hi : (s.2 input).length ≤ B)
    (hh : ∀ p ∈ allowedPrimes m, (workContents s (field p .height)).length ≤ B) :
    let num := scratch (m := m) .count
    let n := (workContents s num).length
    ∃ t k, Program.Executes (repeatCount num headerSnapshot (readHeaderField m)) s t k ∧
      k ≤ copyCost num headerSnapshot s + (10 * B + (allowedPrimes m).length + 27) * n + 5 ∧
      HeaderRun (readOrderedFields m s.1.prev.val n (s.2 input)) s t := by
  let num : Work m := scratch .count
  let snap : Work m := headerSnapshot
  let twins : Work m := scratch .twins
  let d := loopSeed num snap s
  have hns : num ≠ snap := scratch_ne (by decide : Scratch.count ≠ .copyCount)
  have hnt : num ≠ twins := scratch_ne (by decide : Scratch.count ≠ .twins)
  have hst : snap ≠ twins := scratch_ne (by decide : Scratch.copyCount ≠ .twins)
  have hdi : d.2 input = s.2 input := loopSeed_input num snap s
  have hdwork : bankContents d = bankContents s := by
    funext key
    exact loopSeed_work Sum.inr_ne_inl Sum.inr_ne_inl s
  have hdheight : ∀ p ∈ allowedPrimes m, (workContents d (field p .height)).length ≤ B := by
    intro p hp
    have he : workContents d (field p .height) = workContents s (field p .height) :=
      congrFun hdwork (cell p, .height)
    rw [he]
    exact hh p hp
  obtain ⟨e, k, he, hk, hef, _, hrun⟩ :=
    readHeaderLoop_runs (B := B) d (by rwa [hdi]) hdheight rfl
  have hdlen : (workContents d headerSnapshot).length = (workContents s num).length := by
    have h : workContents d snap = workContents s num := loopSeed_snapshot hst s
    rw [h]
  rw [hdlen] at hk hef hrun
  let t := clearedWork snap e
  have hcopy : Program.Executes (copyWork num snap) s (copiedCounter num snap s)
      (copyCost num snap s) := copyWork_executes num snap hns hnt hst s
  have hclear : Program.Executes (clearWork snap) e t (3 * (workContents e snap).length + 2) :=
    clearWork_executes snap e
  refine ⟨t, copyCost num snap s + (1 + (k + ((3 * (workContents e snap).length + 2) + 1))),
    .seq hcopy (.seq (.atom _ _) (.seq he (.seq hclear (.atom _ _)))), ?_, ?_⟩
  · change _ ≤ copyCost num snap s + (10 * B + (allowedPrimes m).length + 27) *
      (workContents s num).length + 5
    rw [show 10 * B + (allowedPrimes m).length + 27 =
      (10 * B + (allowedPrimes m).length + 24) + 3 by omega, Nat.add_mul]
    change (workContents e snap).length ≤ (workContents s num).length at hef
    omega
  have hti : t.2 input = e.2 input := clearedWork_input snap e
  have htag : (t.1.tag = e.1.tag) ∧ (d.1.tag = s.1.tag) := ⟨rfl, rfl⟩
  have hbalance : bankContents t = bankContents e := by
    funext key
    exact clearedWork_work Sum.inr_ne_inl e
  have hprev : d.1.prev.val = s.1.prev.val := rfl
  have hok : d.1.ok = s.1.ok := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change e.1.ok = _
    simpa only [hprev, hdi, hok] using hrun.ok
  · simpa only [hti, hdi] using hrun.inputLength
  · intro i hi'
    have hte : t.2 (.inl i) = e.2 (.inl i) := by
      change (Function.update e.2 (.inr snap) []) (.inl i) = e.2 (.inl i)
      exact Function.update_of_ne (by exact Sum.inl_ne_inr) _ _
    have hds : d.2 (.inl i) = s.2 (.inl i) := by
      change Function.update (Function.update s.2 (.inr snap) (workContents s num))
        (.inr twins) [] (.inl i) = s.2 (.inl i)
      rw [Function.update_of_ne (by exact Sum.inl_ne_inr),
        Function.update_of_ne (by exact Sum.inl_ne_inr)]
    exact hte.trans ((hrun.bitFrame i hi').trans hds)
  · intro shape rest h hstart
    have he' := hrun.decode shape rest (by simpa only [hprev, hdi] using h)
      (by simpa only [hok] using hstart)
    exact ⟨hti.trans he'.1, htag.1.trans (he'.2.1.trans htag.2),
      by simpa only [hbalance, hdwork] using he'.2.2⟩

/-- The header parser interprets the entire counted prime/height prefix on
arbitrary input, charging a partially read record and a cleared snapshot. -/
private theorem readHeader_runs {m B : Nat} (s : State m)
    (hprevious : s.1.prev.val = 0)
    (hi : (s.2 input).length ≤ B)
    (hh : ∀ p ∈ allowedPrimes m, (workContents s (field p .height)).length ≤ B)
    (hcount : (workContents s (scratch .count)).length ≤ B)
    (hsnap : (workContents s headerSnapshot).length ≤ B)
    (htwins : (workContents s (scratch .twins)).length ≤ B) :
    ∃ t k, Program.Executes (readHeader m) s t k ∧
      k ≤ (10 * B + (allowedPrimes m).length + 50) * B + 22 ∧
      HeaderRun (readShape (dictionaries m) (s.2 input)) s t := by
  let num : Work m := scratch .count
  let snap : Work m := headerSnapshot
  let twins : Work m := scratch .twins
  obtain ⟨d, n, hd, hn, hlen, ho, hdecode, hkeep⟩ := readCount_onWord num s
  have hn' : n ≤ 3 * (workContents s num).length + 3 * (s.2 input).length + 7 := hn
  have hlen' : (d.2 input).length + (workContents d num).length ≤ (s.2 input).length := hlen
  have hsnap' : (workContents d snap).length ≤ B := by
    change (d.2 (.inr snap)).length ≤ B
    rw [hkeep _ Sum.inr_ne_inl (Sum.inr_injective.ne (scratch_ne
      (by decide : Scratch.copyCount ≠ .count)))]
    exact hsnap
  have htwins' : (workContents d twins).length ≤ B := by
    change (d.2 (.inr twins)).length ≤ B
    rw [hkeep _ Sum.inr_ne_inl (Sum.inr_injective.ne (scratch_ne
      (by decide : Scratch.twins ≠ .count)))]
    exact htwins
  have hbank : bankContents d = bankContents s := by
    funext key
    apply hkeep _ Sum.inr_ne_inl
    exact Sum.inr_injective.ne Sum.inr_ne_inl
  have hdh : ∀ p ∈ allowedPrimes m, (workContents d (field p .height)).length ≤ B := by
    intro p hp
    have h := congrFun hbank (cell p, .height)
    change workContents d (field p .height) = workContents s (field p .height) at h
    rw [h]
    exact hh p hp
  have hdi : (d.2 input).length ≤ (s.2 input).length := by omega
  obtain ⟨t, k, ht, hk, hrun⟩ := repeatHeader_runs d (hdi.trans hi) hdh
  refine ⟨t, n + (k + 1), .seq hd (.seq ht (.atom _ _)), ?_, ?_⟩
  · have hb : (workContents d num).length ≤ B := by omega
    have hcount' : (workContents s num).length ≤ B := hcount
    dsimp only [copyCost] at hk
    have hbound := Nat.mul_le_mul_left (10 * B + (allowedPrimes m).length + 27) hb
    have hcoeff : (10 * B + (allowedPrimes m).length + 50) * B =
        (10 * B + (allowedPrimes m).length + 27) * B + 23 * B := by
      rw [show 10 * B + (allowedPrimes m).length + 50 =
        (10 * B + (allowedPrimes m).length + 27) + 23 by omega, Nat.add_mul]
    rw [hcoeff]
    change k ≤ (11 * (workContents d num).length + 3 * (workContents d snap).length +
      3 * (workContents d twins).length + 9) +
      (10 * B + (allowedPrimes m).length + 27) * (workContents d num).length + 5 at hk
    omega
  have hbits (i : Fin 3) (hi' : i ≠ 0) : d.2 (.inl i) = s.2 (.inl i) :=
    hkeep _ (Sum.inl_injective.ne hi') Sum.inl_ne_inr
  refine ⟨?_, hrun.inputLength.trans hdi, fun i hi' =>
    (hrun.bitFrame i hi').trans (hbits i hi'), ?_⟩
  · rw [hrun.ok, ho, readShape_eq_readOrderedFields]
    cases h : TimeModelSpec.readUnary (s.2 input) with
    | none => simp
    | some v =>
      obtain ⟨count, rest⟩ := v
      have hstate := hdecode count rest h
      have hlen₁ : (workContents d (scratch .count)).length = count := by
        simp [hstate, workContents, num]
      have hlen₂ : d.2 input = rest := by simp [hstate, Function.update_of_ne]
      have hprev : d.1.prev.val = 0 := by rw [hstate]; exact hprevious
      simp [hlen₁, hlen₂, hprev]
  · intro rows rest h hstart
    rw [readShape_eq_readOrderedFields] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨count, next⟩, hcount', htail⟩ := h
    have hstate := hdecode count next hcount'
    have hlen₁ : (workContents d (scratch .count)).length = count := by simp [hstate, workContents, num]
    have hlen₂ : d.2 input = next := by simp [hstate, Function.update_of_ne]
    have hprev : d.1.prev.val = 0 := by rw [hstate]; exact hprevious
    have htag : d.1.tag = s.1.tag := by rw [hstate]
    have hdok : d.1.ok = true := by simp [ho, hcount', hstart]
    obtain ⟨hi', htag', hwork⟩ := hrun.decode rows rest
      (by simpa only [hlen₁, hlen₂, hprev] using htail) hdok
    exact ⟨hi', htag'.trans htag, by simpa only [hbank] using hwork⟩

private theorem cell_ne_of_allowed {m p q : Nat} (hp : p ∈ allowedPrimes m)
    (hq : q ∈ allowedPrimes m) (h : p ≠ q) : (cell (m := m) p) ≠ cell q := by
  have hp' := (allowedPrime_spec.mp hp).1
  have hq' := (allowedPrime_spec.mp hq).1
  intro e
  have e' := congrArg Fin.val e
  exact h (by simpa only [cell, Nat.mod_eq_of_lt (show p < m + 7 by omega),
    Nat.mod_eq_of_lt (show q < m + 7 by omega)] using e')

private theorem recordBank_other {m p : Nat} (banks : BankStacks m) (r : Nat × Nat)
    (hp : p ∈ allowedPrimes m) (hr : r.1 ∈ allowedPrimes m) (hne : p ≠ r.1)
    (f : FieldStack) : recordBank banks r (cell p, f) = banks (cell p, f) := by
  have hw := cell_ne_of_allowed hp hr hne
  have h₁ : ((cell p, f) : Cell m × FieldStack) ≠ (cell r.1, .height) :=
    fun e => hw (congrArg Prod.fst e)
  have h₂ : ((cell p, f) : Cell m × FieldStack) ≠ (cell r.1, .present) :=
    fun e => hw (congrArg Prod.fst e)
  simp only [recordBank, Function.update_of_ne h₁, Function.update_of_ne h₂]

private theorem foldl_recordBank_other {m p : Nat} (shape : Shape) (banks : BankStacks m)
    (hp : p ∈ allowedPrimes m) (hkeys : ∀ r ∈ shape, r.1 ∈ allowedPrimes m)
    (hnot : p ∉ shape.map Prod.fst) (f : FieldStack) :
    (shape.foldl recordBank banks) (cell p, f) = banks (cell p, f) := by
  induction shape generalizing banks with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hnot
    rw [List.foldl_cons, ih (recordBank banks r)
      (fun r hr => hkeys r (List.mem_cons_of_mem _ hr)) hnot.2]
    exact recordBank_other banks r hp (hkeys r List.mem_cons_self) hnot.1 f

private theorem foldl_recordBank_at {m : Nat} (shape : Shape) (banks : BankStacks m)
    (hkeys : ∀ r ∈ shape, r.1 ∈ allowedPrimes m)
    (hnd : (shape.map Prod.fst).Nodup) {r : Nat × Nat} (hr : r ∈ shape) :
    (shape.foldl recordBank banks) (cell r.1, .present) ≠ [] ∧
      (shape.foldl recordBank banks) (cell r.1, .height) = List.replicate r.2 0 := by
  induction shape generalizing banks with
  | nil => simp at hr
  | cons a as ih =>
    rw [List.foldl_cons]
    have hkeys' (r : Nat × Nat) (hr : r ∈ as) : r.1 ∈ allowedPrimes m :=
      hkeys r (List.mem_cons_of_mem _ hr)
    have hnd' := List.nodup_cons.mp (show (a.1 :: as.map Prod.fst).Nodup from hnd)
    rcases List.mem_cons.mp hr with rfl | hr'
    · have hp := hkeys r List.mem_cons_self
      constructor
      · rw [foldl_recordBank_other as (recordBank banks r) hp hkeys' hnd'.1]
        simp [recordBank]
      · rw [foldl_recordBank_other as (recordBank banks r) hp hkeys' hnd'.1]
        simp [recordBank]
    · exact ih (recordBank banks a) hkeys' hnd'.2 hr'

/-- On a successful header read, the supported prime banks carry exactly its
listed keys and unary heights, including zero heights. -/
private theorem header_marks {m : Nat} {s t : State m} {shape : Shape} {rest : Word}
    (h : readShape (dictionaries m) (s.2 input) = some (shape, rest))
    (run : HeaderRun (readShape (dictionaries m) (s.2 input)) s t)
    (hok : s.1.ok = true)
    (empty : ∀ p ∈ allowedPrimes m, workContents s (field p .present) = []) :
    (∀ p ∈ allowedPrimes m, ((shape.map Prod.fst).contains p = true ↔
      workContents t (field p .present) ≠ [])) ∧
    (∀ r ∈ shape, workContents t (field r.1 .height) = List.replicate r.2 0) := by
  obtain ⟨order, hkeys⟩ := readShape_keys h
  obtain ⟨_, _, hw⟩ := run.decode shape rest h hok
  have hkeys' (r : Nat × Nat) (hr : r ∈ shape) : r.1 ∈ allowedPrimes m :=
    hkeys _ (List.mem_map_of_mem hr)
  have hnd : (shape.map Prod.fst).Nodup := order.imp fun h => (Nat.ne_of_lt h)
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [List.contains_iff_mem]
    change (p ∈ shape.map Prod.fst ↔ bankContents t (cell p, .present) ≠ [])
    rw [hw]
    constructor
    · intro hmem
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
      exact (foldl_recordBank_at shape (bankContents s) hkeys' hnd hr).1
    · intro hne
      by_contra hnot
      rw [foldl_recordBank_other shape (bankContents s) hp hkeys' hnot] at hne
      exact hne (empty p hp)
  · intro r hr
    change bankContents t (cell r.1, .height) = _
    rw [hw]
    exact (foldl_recordBank_at shape (bankContents s) hkeys' hnd hr).2

private abbrev dotIndex {m : Nat} : Work m := scratch .inner
private abbrev dotSnapshot {m : Nat} : Work m := scratch .innerCount

private def DotFrame {m : Nat} (s d : State m) : Prop :=
  ∀ k : Register m, k ≠ .inr dotIndex → k ≠ .inr dotSnapshot → d.2 k = s.2 k

/-- Execute one accumulation for every index of a shared-width pair. The input
accesses supply finite cells and leave all counters untouched. This loop also
covers a zero-width block, where its accumulator returns the seed. -/
private theorem dotLoop_executes {m : Nat} (T : ScalarTable) (num : Work m)
    (loadLeft loadRight : Code m) (left right : Nat → Cell m) (leftCost rightCost : Nat)
    (s : State m) (hok : s.1.ok = true)
    (hnum : num ≠ dotIndex) (hsnap : num ≠ dotSnapshot) (htwin : num ≠ accessTwins)
    (hs : workContents s dotSnapshot = []) (ht : workContents s accessTwins = [])
    (hleft : ∀ k (d : State m), k < (workContents s num).length →
      (workContents d dotIndex).length = k → d.1.ok = true → DotFrame s d →
      ∃ n, Program.Executes loadLeft d ({d.1 with top := none, left := left k}, d.2) n ∧
        n ≤ leftCost)
    (hright : ∀ k (d : State m), k < (workContents s num).length →
      (workContents d dotIndex).length = k → d.1.ok = true → DotFrame s d →
      ∃ n, Program.Executes loadRight d ({d.1 with top := none, right := right k}, d.2) n ∧
        n ≤ rightCost)
    (hbounded : ∀ k ≤ (workContents s num).length,
      foldProducts T s.1.accum.val ((List.range k).map (fun i => ((left i).val, (right i).val))) <
        m + 7) :
    ∃ t n, Program.Executes
      (forIndex num dotIndex dotSnapshot (sequence [loadLeft, loadRight, accumulation T])) s t n ∧
      t.1.ok = true ∧
      t.1.accum.val = foldProducts T s.1.accum.val
        ((List.range (workContents s num).length).map (fun i => ((left i).val, (right i).val))) ∧
      (workContents t dotIndex).length = (workContents s num).length ∧
      (∀ r : Register m, r ≠ .inr dotIndex → t.2 r = s.2 r) ∧
      n ≤ 3 * (workContents s dotIndex).length + 2 +
        (11 * (workContents s num).length + 9 +
          (leftCost + rightCost + 7) * (workContents s num).length + 5) := by
  let count := (workContents s num).length
  let foldAt (k : Nat) := foldProducts T s.1.accum.val
    ((List.range k).map (fun i => ((left i).val, (right i).val)))
  let inv (k : Nat) (d : State m) :=
    (workContents d dotIndex).length = k ∧
    k + (workContents d dotSnapshot).length = count ∧ d.1.accum.val = foldAt k ∧
    DotFrame s d
  let seed := loopSeed num dotSnapshot (clearedWork dotIndex s)
  have his := scratch_ne (m := m) (by decide : Scratch.inner ≠ .innerCount)
  have hit := scratch_ne (m := m) (by decide : Scratch.inner ≠ .twins)
  have hst := scratch_ne (m := m) (by decide : Scratch.innerCount ≠ .twins)
  have hi' : workContents seed dotIndex = [] := by
    simp [seed, loopSeed, peekSnapshot, Instruction.step, copiedCounter, clearedWork, workContents,
      Function.update_of_ne (Sum.inr_injective.ne hit),
      Function.update_of_ne (Sum.inr_injective.ne his)]
  have hs' : workContents seed dotSnapshot = workContents s num := by
    simp [seed, loopSeed, peekSnapshot, Instruction.step, copiedCounter, clearedWork, workContents,
      Function.update_of_ne (Sum.inr_injective.ne hst), Function.update_of_ne (Sum.inr_injective.ne hnum)]
  have hseed : inv 0 seed := by
    refine ⟨by simp [hi'], by simp [hs', count], rfl, ?_⟩
    intro r hir hsr
    by_cases hrt : r = .inr accessTwins
    · subst r
      simp [seed, loopSeed, peekSnapshot, Instruction.step, copiedCounter, ht]
    · simp [seed, loopSeed, peekSnapshot, Instruction.step, copiedCounter, clearedWork,
        Function.update_of_ne hir, Function.update_of_ne hsr, Function.update_of_ne hrt]
  let body := sequence [loadLeft, loadRight, accumulation T]
  let cost := leftCost + rightCost + 2
  have hstep : ∀ k d, inv k d → d.1.ok = true → 0 < (workContents d dotSnapshot).length →
      ∃ e c, Program.Executes body (dropSnapshot dotSnapshot d) e c ∧
        inv (k + 1) (peekSnapshot dotSnapshot (tickedWork dotIndex e)) ∧ e.1.ok = true ∧
        workContents e dotSnapshot = (workContents d dotSnapshot).tail ∧ c ≤ cost := by
    intro k d hd hdok hpos
    rcases hd with ⟨hlen, hcount, hfold, hframe⟩
    let a := dropSnapshot dotSnapshot d
    have hlta : k < count := by omega
    have ha : (workContents a dotIndex).length = k := by
      change (Function.update d.2 (.inr dotSnapshot) (workContents d dotSnapshot).tail (.inr dotIndex)).length = _
      rw [Function.update_of_ne (Sum.inr_injective.ne his)]
      exact hlen
    have hfa : DotFrame s a := by
      intro r hir hsr
      change Function.update d.2 (.inr dotSnapshot) (workContents d dotSnapshot).tail r = _
      rw [Function.update_of_ne hsr, hframe r hir hsr]
    obtain ⟨i, hi, hci⟩ := hleft k a hlta ha hdok hfa
    let b : State m := ({a.1 with top := none, left := left k}, a.2)
    obtain ⟨j, hj, hcj⟩ := hright k b hlta ha hdok hfa
    let c : State m := ({b.1 with top := none, right := right k}, b.2)
    let e : State m := ({c.1 with accum := cell (T.add c.1.accum.val
      (T.mul c.1.left.val c.1.right.val))}, c.2)
    have hacc : Program.Executes (accumulation T) c e 1 := .atom _ _
    have hpass : Program.Executes pass e e 1 := .atom _ _
    have hrun : Program.Executes body a e (i + (j + (1 + 1))) :=
      .seq hi (.seq hj (.seq hacc hpass))
    have hlenE : (workContents e dotIndex).length = k := ha
    have hsnapE : workContents e dotSnapshot = (workContents d dotSnapshot).tail := by
      change Function.update d.2 (.inr dotSnapshot) (workContents d dotSnapshot).tail
        (.inr dotSnapshot) = _
      exact Function.update_self (Sum.inr (dotSnapshot : Work m) : Register m)
        (workContents d dotSnapshot).tail d.2
    refine ⟨e, _, hrun, ⟨?_, ?_, ?_, ?_⟩, hdok, hsnapE, ?_⟩
    · change (Function.update e.2 (.inr dotIndex)
        (0 :: workContents e dotIndex) (.inr dotIndex)).length = _
      rw [Function.update_self, List.length_cons, hlenE]
    · change k + 1 + (Function.update e.2 (.inr dotIndex)
        (0 :: workContents e dotIndex) (.inr dotSnapshot)).length = _
      rw [Function.update_of_ne (Sum.inr_injective.ne his.symm),
        ← show workContents e dotSnapshot = e.2 (.inr dotSnapshot) from rfl,
        hsnapE, List.length_tail]
      omega
    · change (cell (T.add d.1.accum.val (T.mul (left k).val (right k).val)) : Cell m).val =
        foldAt (k + 1)
      have hp : foldAt (k + 1) =
          T.add (foldAt k) (T.mul (left k).val (right k).val) :=
        foldProducts_range_succ T s.1.accum.val k _
      rw [hfold, ← hp]
      exact Nat.mod_eq_of_lt (hbounded _ (by omega))
    · intro k hik hsk
      change Function.update a.2 (.inr dotIndex) (0 :: workContents e dotIndex) k = _
      rw [Function.update_of_ne hik, hfa _ hik hsk]
    · dsimp only [cost]
      omega
  obtain ⟨t, n, hrun, hinv, htgood, htempty, htime⟩ :=
    forIndex_indexed_exec num dotIndex dotSnapshot body inv cost
      hsnap htwin hst hnum his hstep s hseed hok
  rcases hinv with ⟨hi, _, hfold, hframe⟩
  refine ⟨t, n, hrun, htgood, hfold, hi, ?_, ?_⟩
  · intro k hki
    by_cases hk : k = .inr dotSnapshot
    · subst k
      exact htempty.trans hs.symm
    · exact hframe k hki hk
  · have hcs : workContents (clearedWork dotIndex s) dotSnapshot = [] :=
      (Function.update_of_ne (Sum.inr_injective.ne his.symm) [] s.2).trans hs
    have hct : workContents (clearedWork dotIndex s) accessTwins = [] :=
      (Function.update_of_ne (Sum.inr_injective.ne hit.symm) [] s.2).trans ht
    have hcn : workContents (clearedWork dotIndex s) num = workContents s num := by
      change Function.update s.2 (.inr dotIndex) [] (.inr num) = _
      exact Function.update_of_ne (Sum.inr_injective.ne hnum) [] s.2
    simp only [copyCost, hcn, hcs, hct, List.length_nil, Nat.mul_zero, Nat.add_zero] at htime
    simpa only [cost, Nat.add_assoc (leftCost + rightCost) 2 5] using htime

private def matrixNumerals (r : MatrixRow) : List Nat :=
  r.constant :: r.coefficient

private def matrixNumeral (M : Block) (i j : Nat) : Nat :=
  item (matrixNumerals (M[i]?.getD ⟨0, []⟩)) j

private def ResiduatedMatrix (p width : Nat) (M : Block) : Prop :=
  ∀ r ∈ M, r.coefficient.length = width ∧ ∀ x ∈ matrixNumerals r, x < p

private theorem matrixNumeral_lt {p width : Nat} {M : Block}
    (hM : ResiduatedMatrix p width M) {i j : Nat} (hi : i < M.length) (hj : j < width + 1) :
    matrixNumeral M i j < p := by
  have hr := hM M[i] (List.getElem_mem _)
  have hj' : j < (matrixNumerals M[i]).length := by
    simpa [matrixNumerals, hr.1] using hj
  simp only [matrixNumeral, item, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem?_eq_getElem hj']
  exact hr.2 _ (List.getElem_mem _)

private theorem flatCells_getElem? {m p width : Nat} {M : Block}
    (hM : ResiduatedMatrix p width M) {i j : Nat} (hi : i < M.length) (hj : j < width + 1) :
    (M.flatMap (rectangleRowCells (m := m)))[i * (width + 1) + j]? =
      some (cell (matrixNumeral M i j)) := by
  have hw (r : MatrixRow) (hr : r ∈ M) : (rectangleRowCells (m := m) r).length = width + 1 := by
    simp [rectangleRowCells, (hM r hr).1]
  rw [flatMap_getElem?_rectangular _ _ _ _ _ hw hi hj]
  have hj' : j < (matrixNumerals M[i]).length := by
    simpa [matrixNumerals, (hM M[i] (List.getElem_mem _)).1] using hj
  change ((matrixNumerals M[i]).map (cell (m := m)))[j]? = _
  simp [matrixNumeral, item, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj']

private def SeekScratchEmpty {m : Nat} (s : State m) : Prop :=
  workContents s accessCursor = [] ∧ workContents s accessTwins = [] ∧
    workContents s accessRows = [] ∧ workContents s accessCols = []

private theorem field_ne_scratch {m p : Nat} {f : FieldStack} {k : Scratch} :
    (field p f : Work m) ≠ scratch k := by
  simp [field, scratch]

private def matrixSeekBound (size : Nat) : Nat :=
  14 * size + size * (16 * size + 30) + 16 * size + 44

private def listSeekBound (size : Nat) : Nat :=
  30 * size + 29

private theorem matrixSeekCost_le (rows cols entries size : Nat)
    (hr : rows ≤ size) (hc : cols ≤ size) (he : entries ≤ size) :
    14 * entries + rows * (16 * size + 30) + 16 * cols + 44 ≤ matrixSeekBound size := by
  have hm := Nat.mul_le_mul_right (16 * size + 30) hr
  dsimp only [matrixSeekBound]
  omega

private theorem matrixBankAccess_executes {m : Nat} (p : Nat) (src widthField : FieldStack)
    (rowIndex colIndex : Scratch) (coeff : Bool)
    (dst : Control m → Cell m → Control m) (s : State m) (M : Block)
    (i j a bound : Nat) (hM : ResiduatedMatrix p a M)
    (hrc : rowIndex ≠ .cursor) (hrr : rowIndex ≠ .seekRow) (hrt : rowIndex ≠ .twins)
    (hcc : colIndex ≠ .cursor) (hcs : colIndex ≠ .seekCol) (hct : colIndex ≠ .twins)
    (hok : s.1.ok = true) (hseek : SeekScratchEmpty s)
    (hshape : workContents s (field p src) = M.flatMap rectangleRowCells)
    (hw : (workContents s (field p widthField)).length = a)
    (hr : (workContents s (scratch rowIndex)).length = i)
    (hc : (workContents s (scratch colIndex)).length = j)
    (hi : i < M.length) (hj : j + (if coeff then 1 else 0) < a + 1)
    (hentry : (workContents s (field p src)).length ≤ bound)
    (haB : a ≤ bound) (hiB : i ≤ bound) (hjB : j ≤ bound) :
    let val := cell (m := m) (matrixNumeral M i (j + (if coeff then 1 else 0)))
    ∃ n, Program.Executes
      (matrixAccess (field p src) (field p widthField) (scratch rowIndex) (scratch colIndex) coeff dst) s
      ({dst {s.1 with top := some val} val with top := none}, s.2) n ∧
      n ≤ matrixSeekBound bound := by
  dsimp only
  have he : (workContents s (field p src))[(workContents s (scratch rowIndex)).length *
      ((workContents s (field p widthField)).length + 1) +
      (workContents s (scratch colIndex)).length + (if coeff then 1 else 0)]? =
      some (cell (matrixNumeral M i (j + (if coeff then 1 else 0)))) := by
    rw [hshape, hr, hw, hc, Nat.add_assoc]
    exact flatCells_getElem? hM hi hj
  obtain ⟨n, hn, hcost⟩ := matrixAccess_executes (field p src) (field p widthField)
    (scratch rowIndex) (scratch colIndex) coeff dst s _ field_ne_scratch field_ne_scratch
    field_ne_scratch field_ne_scratch field_ne_scratch field_ne_scratch
    (scratch_ne hrc) (scratch_ne hrr) (scratch_ne hrt) (scratch_ne hcc) (scratch_ne hcs)
    (scratch_ne hct) hok hseek.1 hseek.2.1 hseek.2.2.1 hseek.2.2.2 he
  rw [hw, hr, hc] at hcost
  have hm : i * (16 * a + 30) ≤ i * (16 * bound + 30) :=
    Nat.mul_le_mul_left i (by omega)
  exact ⟨n, hn, hcost.trans (le_trans (by omega) (matrixSeekCost_le _ _ _ _ hiB hjB hentry))⟩

private theorem vectorBankAccess_executes {m : Nat} (p : Nat) (s : State m) (xs : List Nat)
    (idx : Nat) (dst : Control m → Cell m → Control m) (bound : Nat)
    (hok : s.1.ok = true) (hseek : SeekScratchEmpty s)
    (hx : workContents s (field p .vector) = xs.map cell)
    (hi : (workContents s dotIndex).length = idx) (hidx : idx < xs.length)
    (hentries : xs.length ≤ bound) :
    let val := cell (m := m) (item xs idx)
    ∃ n, Program.Executes
      (listAccess (field p .vector) dotIndex dst) s
      ({dst {s.1 with top := some val} val with top := none}, s.2) n ∧ n ≤ listSeekBound bound := by
  dsimp only
  have he : (workContents s (field p .vector))[(workContents s dotIndex).length]? =
      some (cell (item xs idx)) := by
    simp [hx, hi, item, List.getElem?_eq_getElem hidx]
  obtain ⟨n, hn, hcost⟩ := listAccess_executes (field p .vector) dotIndex dst s _
    field_ne_scratch field_ne_scratch (scratch_ne (by decide)) (scratch_ne (by decide))
    (scratch_ne (by decide)) hok hseek.1 hseek.2.1 hseek.2.2.2 he
  rw [hi, hx, List.length_map] at hcost
  exact ⟨n, hn, by dsimp only [listSeekBound]; omega⟩

private theorem DotFrame.work {m : Nat} {s d : State m} (h : DotFrame s d) {k : Work m}
    (hi : k ≠ dotIndex) (hs : k ≠ dotSnapshot) : workContents d k = workContents s k :=
  h (.inr k) (Sum.inr_injective.ne hi) (Sum.inr_injective.ne hs)

private theorem DotFrame.seekEmpty {m : Nat} {s d : State m} (h : DotFrame s d)
    (hs : SeekScratchEmpty s) : SeekScratchEmpty d :=
  ⟨(h.work (scratch_ne (by decide)) (scratch_ne (by decide))).trans hs.1,
    (h.work (scratch_ne (by decide)) (scratch_ne (by decide))).trans hs.2.1,
    (h.work (scratch_ne (by decide)) (scratch_ne (by decide))).trans hs.2.2.1,
    (h.work (scratch_ne (by decide)) (scratch_ne (by decide))).trans hs.2.2.2⟩

private theorem matrixNumeral_zero {M : Block} {i : Nat} (hi : i < M.length) :
    matrixNumeral M i 0 = M[i].constant := by
  simp [matrixNumeral, matrixNumerals, item, List.getElem?_eq_getElem hi]

private theorem matrixNumeral_succ {M : Block} {i k : Nat} (hi : i < M.length) :
    matrixNumeral M i (k + 1) = item M[i].coefficient k := by
  simp [matrixNumeral, matrixNumerals, item, List.getElem?_eq_getElem hi]

private theorem cell_val_of_lt {m x : Nat} (h : x < m + 7) : (cell (m := m) x).val = x :=
  Nat.mod_eq_of_lt h

private def evalDotCode {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  forIndex (field p .width) dotIndex dotSnapshot
    (sequence [matrixAccess (field p .matrix) (field p .width) (scratch .row)
        dotIndex true captureLeft,
      listAccess (field p .vector) dotIndex captureRight, accumulation T])

private def evalDotBound (bound : Nat) : Nat :=
  3 * bound + 2 + (11 * bound + 9 + (matrixSeekBound bound + listSeekBound bound + 7) * bound + 5)

private theorem evalDot_executes {m p : Nat} (hp : p.Prime) (hpm : p ≤ m + 7)
    (M : Block) (xs : List Nat) (i bound : Nat) (hi : i < M.length)
    (s : State m) (hok : s.1.ok = true) (hseed : s.1.accum.val < p)
    (hseek : SeekScratchEmpty s) (hsnap : workContents s dotSnapshot = [])
    (hM : ResiduatedMatrix p xs.length M) (hx : ∀ x ∈ xs, x < p)
    (hmat : workContents s (field p .matrix) = M.flatMap rectangleRowCells)
    (hxs : workContents s (field p .vector) = xs.map cell)
    (hwidth : (workContents s (field p .width)).length = xs.length)
    (hrow : (workContents s (scratch .row)).length = i)
    (hmatB : (workContents s (field p .matrix)).length ≤ bound)
    (hwB : xs.length ≤ bound) (hiB : i ≤ bound)
    (hdotB : (workContents s dotIndex).length ≤ bound) :
    ∃ t n, Program.Executes (evalDotCode p (makeScalarTable p hp)) s t n ∧
      t.1.ok = true ∧
      t.1.accum.val = (makeScalarTable p hp).add s.1.accum.val
        (dot (makeScalarTable p hp) M[i].coefficient xs) ∧
      (workContents t dotIndex).length = xs.length ∧
      (∀ r : Register m, r ≠ .inr dotIndex → t.2 r = s.2 r) ∧ n ≤ evalDotBound bound := by
  let T := makeScalarTable p hp
  let a := xs.length
  let vLeft (k : Nat) := cell (m := m) (item M[i].coefficient k)
  let vRight (k : Nat) := cell (m := m) (item xs k)
  have hrowMixed := hM M[i] (List.getElem_mem _)
  have hLeft (k : Nat) (hk : k < a) : (vLeft k).val = item M[i].coefficient k ∧ (vLeft k).val < p := by
    have hh := matrixNumeral_lt hM hi (j := k + 1) (by omega)
    rw [matrixNumeral_succ hi] at hh
    exact ⟨cell_val_of_lt (hh.trans_le hpm), by
      dsimp only [vLeft]
      rw [cell_val_of_lt (hh.trans_le hpm)]
      exact hh⟩
  have hRight (k : Nat) (hk : k < a) : (vRight k).val = item xs k ∧ (vRight k).val < p := by
    have hh : item xs k < p := by
      rw [item, List.getElem?_eq_getElem hk, Option.getD_some]
      exact hx _ (List.getElem_mem _)
    exact ⟨cell_val_of_lt (hh.trans_le hpm), by
      dsimp only [vRight]
      rw [cell_val_of_lt (hh.trans_le hpm)]
      exact hh⟩
  have hLeftRun (k : Nat) (d : State m) (hk : k < (workContents s (field p .width)).length)
      (hd : (workContents d dotIndex).length = k) (ho : d.1.ok = true) (hf : DotFrame s d) :
      ∃ n, Program.Executes
        (matrixAccess (field p .matrix) (field p .width) (scratch .row) dotIndex true captureLeft)
          d ({d.1 with top := none, left := vLeft k}, d.2) n ∧ n ≤ matrixSeekBound bound := by
    rw [hwidth] at hk
    have hmat' := hf.work (k := field p .matrix) field_ne_scratch field_ne_scratch
    have hw' := hf.work (k := field p .width) field_ne_scratch field_ne_scratch
    have hr' := hf.work (k := scratch .row) (scratch_ne (by decide)) (scratch_ne (by decide))
    obtain ⟨n, hn, hcost⟩ := matrixBankAccess_executes p .matrix .width .row .inner
      true captureLeft d M i k a bound hM (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho (hf.seekEmpty hseek)
      (hmat'.trans hmat) ((congrArg List.length hw').trans hwidth)
      ((congrArg List.length hr').trans hrow) hd hi (by simp; omega)
      ((congrArg List.length hmat').trans_le hmatB) hwB hiB (by omega)
    refine ⟨n, ?_, hcost⟩
    simpa only [captureLeft, ite_true, Nat.add_zero, matrixNumeral_succ hi, vLeft] using hn
  have hRightRun (k : Nat) (d : State m) (hk : k < (workContents s (field p .width)).length)
      (hd : (workContents d dotIndex).length = k) (ho : d.1.ok = true) (hf : DotFrame s d) :
      ∃ n, Program.Executes (listAccess (field p .vector) dotIndex captureRight)
        d ({d.1 with top := none, right := vRight k}, d.2) n ∧ n ≤ listSeekBound bound := by
    rw [hwidth] at hk
    obtain ⟨n, hn, hcost⟩ := vectorBankAccess_executes p d xs k captureRight bound ho
      (hf.seekEmpty hseek) ((hf.work field_ne_scratch field_ne_scratch).trans hxs) hd hk hwB
    exact ⟨n, hn, hcost⟩
  have hbounded (k : Nat) (hk : k ≤ (workContents s (field p .width)).length) :
      foldProducts T s.1.accum.val ((List.range k).map (fun j => ((vLeft j).val, (vRight j).val))) <
        m + 7 := by
    rw [hwidth] at hk
    exact (foldProducts_range_lt hp hseed _ fun j hj =>
      ⟨(hLeft j (hj.trans_le hk)).2, (hRight j (hj.trans_le hk)).2⟩).trans_le hpm
  obtain ⟨t, n, hrun, hgood, hacc, hi', hframe, hcost⟩ :=
    dotLoop_executes T (field p .width) _ _ vLeft vRight _ _ s hok
      field_ne_scratch field_ne_scratch field_ne_scratch hsnap hseek.2.1 hLeftRun hRightRun hbounded
  rw [hwidth] at hacc hi' hcost
  have hlist : ((List.range a).map fun j => ((vLeft j).val, (vRight j).val)) =
      M[i].coefficient.zip xs := by
    rw [← range_items_eq_zip _ _ hrowMixed.1, hrowMixed.1]
    exact List.map_congr_left (fun j hj => Prod.ext
      (hLeft j (List.mem_range.mp hj)).1 (hRight j (List.mem_range.mp hj)).1)
  have hcoeff (x : Nat) (h : x ∈ M[i].coefficient) : x < p :=
    hrowMixed.2 x (by simp [matrixNumerals, h])
  rw [show xs.length = a from rfl, hlist, foldProducts_add_dot hp hseed hcoeff hx] at hacc
  refine ⟨t, n, hrun, hgood, hacc, hi', hframe, hcost.trans ?_⟩
  have hm := Nat.mul_le_mul_left (matrixSeekBound bound + listSeekBound bound + 7) hwB
  dsimp only [evalDotBound]
  omega

private def evalRowCode {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  sequence [clearWork dotIndex,
    matrixAccess (field p .matrix) (field p .width) (scratch .row) dotIndex false captureAcc,
    evalDotCode p T, emitSmall (·.accum)]

private def evalRowBound (m bound : Nat) : Nat :=
  3 * bound + 2 + matrixSeekBound bound + evalDotBound bound + (2 * (m + 7) + 1) + 1

private theorem evalRow_executes {m p : Nat} (hp : p.Prime) (hpm : p ≤ m + 7)
    (M : Block) (xs : List Nat) (i bound : Nat) (hi : i < M.length)
    (s : State m) (hok : s.1.ok = true)
    (hseek : SeekScratchEmpty s) (hsnap : workContents s dotSnapshot = [])
    (hM : ResiduatedMatrix p xs.length M) (hx : ∀ x ∈ xs, x < p)
    (hmat : workContents s (field p .matrix) = M.flatMap rectangleRowCells)
    (hxs : workContents s (field p .vector) = xs.map cell)
    (hwidth : (workContents s (field p .width)).length = xs.length)
    (hrow : (workContents s (scratch .row)).length = i)
    (hmatB : (workContents s (field p .matrix)).length ≤ bound)
    (hwB : xs.length ≤ bound) (hiB : i ≤ bound)
    (hdotB : (workContents s dotIndex).length ≤ bound) :
    let result := (makeScalarTable p hp).add M[i].constant
      (dot (makeScalarTable p hp) M[i].coefficient xs)
    ∃ t n, Program.Executes (evalRowCode p (makeScalarTable p hp)) s t n ∧ t.1.ok = true ∧
      t.2 reverseOutput = (TimeModelSpec.unary result).reverse ++ s.2 reverseOutput ∧
      (workContents t dotIndex).length = xs.length ∧
      (∀ r : Register m, r ≠ .inr dotIndex → r ≠ reverseOutput → t.2 r = s.2 r) ∧
      n ≤ evalRowBound m bound := by
  dsimp only
  let a := clearedWork dotIndex s
  have ha (k : Register m) (hk : k ≠ .inr dotIndex) : a.2 k = s.2 k := by
    change Function.update s.2 (.inr dotIndex) [] k = _
    exact Function.update_of_ne hk [] s.2
  have ha' (k : Work m) (hk : k ≠ dotIndex) : workContents a k = workContents s k :=
    ha _ (Sum.inr_injective.ne hk)
  have hindex : workContents a dotIndex = [] := by
    change Function.update s.2 (.inr dotIndex) [] (.inr dotIndex) = _
    exact Function.update_self (Sum.inr (dotIndex : Work m) : Register m) [] s.2
  have hseekA : SeekScratchEmpty a := (show DotFrame s a from fun k hk _ => ha k hk).seekEmpty hseek
  have hconst : M[i].constant < p := (hM M[i] (List.getElem_mem _)).2 _ (by simp [matrixNumerals])
  obtain ⟨k, hoff, hcost⟩ := matrixBankAccess_executes p .matrix .width .row .inner false
    captureAcc a M i 0 xs.length bound hM (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hok hseekA
    ((ha' _ field_ne_scratch).trans hmat)
    ((congrArg List.length (ha' _ field_ne_scratch)).trans hwidth)
    ((congrArg List.length (ha' _ (scratch_ne (by decide)))).trans hrow)
    (by rw [hindex]; rfl) hi (by simp)
    ((congrArg List.length (ha' _ field_ne_scratch)).trans_le hmatB) hwB hiB (Nat.zero_le _)
  let b : State m := ({a.1 with top := none, accum := cell M[i].constant}, a.2)
  have hoff' : Program.Executes
      (matrixAccess (field p .matrix) (field p .width) (scratch .row) dotIndex false captureAcc)
      a b k := by simpa only [captureAcc, Bool.false_eq_true, ite_false, Nat.zero_add,
        matrixNumeral_zero hi, b] using hoff
  obtain ⟨d, l, hdot, hgood, hac, hidx, hf, hcost'⟩ := evalDot_executes hp hpm M xs i bound hi
    b hok (by simpa only [b, cell_val_of_lt (hconst.trans_le hpm)] using hconst)
    hseekA ((ha' _ (scratch_ne (by decide))).trans hsnap) hM hx
    ((ha' _ field_ne_scratch).trans hmat)
    ((ha' _ field_ne_scratch).trans hxs)
    ((congrArg List.length (ha' _ field_ne_scratch)).trans hwidth)
    ((congrArg List.length (ha' _ (scratch_ne (by decide)))).trans hrow)
    ((congrArg List.length (ha' _ field_ne_scratch)).trans_le hmatB) hwB hiB
    (by change (workContents a dotIndex).length ≤ _; simp [hindex])
  have hac' : d.1.accum.val = (makeScalarTable p hp).add M[i].constant
      (dot (makeScalarTable p hp) M[i].coefficient xs) := by
    simpa only [b, cell_val_of_lt (hconst.trans_le hpm)] using hac
  obtain ⟨j, hemit, hj⟩ := emitSmall_runs (·.accum) d.1 d.2
  let t : State m := (d.1, Function.update d.2 reverseOutput
    ((TimeModelSpec.unary d.1.accum.val).reverse ++ d.2 reverseOutput))
  have hj' : Program.Executes (emitSmall (·.accum)) d t j := hemit
  have hpass : Program.Executes pass t t 1 := .atom _ _
  have htframe (r : Register m) (hr : r ≠ reverseOutput) : t.2 r = d.2 r :=
    Function.update_of_ne hr _ _
  have hin : (Sum.inr (dotIndex : Work m) : Register m) ≠ reverseOutput := by
    simp [dotIndex, reverseOutput]
  have hnr : (reverseOutput : Register m) ≠ .inr dotIndex := hin.symm
  refine ⟨t, _, .seq (clearWork_executes dotIndex s) (.seq hoff' (.seq hdot (.seq hj' hpass))),
    hgood, ?_, ?_, ?_, ?_⟩
  · change Function.update d.2 reverseOutput
      ((TimeModelSpec.unary d.1.accum.val).reverse ++ d.2 reverseOutput) reverseOutput = _
    rw [Function.update_self, hac', hf _ hnr]
    exact congrArg (fun z => _ ++ z) (ha _ hnr)
  · change (t.2 (.inr dotIndex)).length = _
    rw [htframe _ hin]
    exact hidx
  · intro r hri hro
    exact (htframe r hro).trans ((hf r hri).trans (ha r hri))
  · change 3 * (workContents s dotIndex).length + 2 + (k + (l + (j + 1))) ≤ _
    dsimp only [evalRowBound]
    omega

private abbrev outputRowIndex {m : Nat} : Work m := scratch .row
private abbrev outputRowSnapshot {m : Nat} : Work m := scratch .rowCount
private abbrev outputColIndex {m : Nat} : Work m := scratch .col

private def OutputBankFrame {m : Nat} (s d : State m) : Prop :=
  ∀ k : Register m, k ≠ .inr outputRowIndex → k ≠ .inr outputRowSnapshot →
    k ≠ .inr dotIndex → k ≠ .inr outputColIndex → k ≠ reverseOutput → d.2 k = s.2 k

private theorem OutputBankFrame.field {m p : Nat} {s d : State m} (h : OutputBankFrame s d)
    (k : FieldStack) : workContents d (field p k) = workContents s (field p k) :=
  h _ (Sum.inr_injective.ne field_ne_scratch) (Sum.inr_injective.ne field_ne_scratch)
    (Sum.inr_injective.ne field_ne_scratch) (Sum.inr_injective.ne field_ne_scratch) (by simp)

private theorem OutputBankFrame.scratch {m : Nat} {s d : State m} (h : OutputBankFrame s d)
    {k : Scratch} (hr : k ≠ .row) (hs : k ≠ .rowCount) (hi : k ≠ .inner) (hc : k ≠ .col) :
    workContents d (scratch k) = workContents s (scratch k) :=
  h _ (Sum.inr_injective.ne (scratch_ne hr)) (Sum.inr_injective.ne (scratch_ne hs))
    (Sum.inr_injective.ne (scratch_ne hi)) (Sum.inr_injective.ne (scratch_ne hc)) (by simp)

private theorem OutputBankFrame.seekEmpty {m : Nat} {s d : State m} (h : OutputBankFrame s d)
    (hs : SeekScratchEmpty s) : SeekScratchEmpty d :=
  ⟨(h.scratch (by decide) (by decide) (by decide) (by decide)).trans hs.1,
    (h.scratch (by decide) (by decide) (by decide) (by decide)).trans hs.2.1,
    (h.scratch (by decide) (by decide) (by decide) (by decide)).trans hs.2.2.1,
    (h.scratch (by decide) (by decide) (by decide) (by decide)).trans hs.2.2.2⟩

private def emitRowsBound (rowCost bound : Nat) : Nat :=
  3 * bound + 2 + (11 * bound + 9 + (rowCost + 5) * bound + 5)

/-- Run row code in ascending row order. The payload is stored in reverse on
the pending output stack, and the row snapshot is empty again after traversal. -/
private theorem emitRows_executes {m p : Nat} (rowCode : Code m) (words : List Word)
    (rowCost bound : Nat) (s : State m) (hok : s.1.ok = true)
    (hheight : (workContents s (field p .height)).length = words.length)
    (hsize : words.length ≤ bound) (hrowBound : (workContents s outputRowIndex).length ≤ bound)
    (hinnerBound : (workContents s dotIndex).length ≤ bound)
    (hcolBound : (workContents s outputColIndex).length ≤ bound)
    (hrows : workContents s outputRowSnapshot = []) (htwins : workContents s accessTwins = [])
    (hstep : ∀ k (hk : k < words.length) (d : State m), d.1.ok = true →
      (workContents d outputRowIndex).length = k → OutputBankFrame s d →
      (workContents d dotIndex).length ≤ bound → (workContents d outputColIndex).length ≤ bound →
      ∃ e c, Program.Executes rowCode d e c ∧ e.1.ok = true ∧
        e.2 reverseOutput = (words[k]).reverse ++ d.2 reverseOutput ∧
        (workContents e dotIndex).length ≤ bound ∧ (workContents e outputColIndex).length ≤ bound ∧
        (∀ r : Register m, r ≠ .inr dotIndex → r ≠ .inr outputColIndex →
          r ≠ reverseOutput → e.2 r = d.2 r) ∧ c ≤ rowCost) :
    ∃ t n, Program.Executes
      (forIndex (field p .height) outputRowIndex outputRowSnapshot rowCode) s t n ∧
      t.1.ok = true ∧ t.2 reverseOutput = words.flatten.reverse ++ s.2 reverseOutput ∧
      (workContents t outputRowIndex).length = words.length ∧
      (workContents t dotIndex).length ≤ bound ∧ (workContents t outputColIndex).length ≤ bound ∧
      (∀ r : Register m, r ≠ .inr outputRowIndex → r ≠ .inr dotIndex →
        r ≠ .inr outputColIndex → r ≠ reverseOutput → t.2 r = s.2 r) ∧
      n ≤ emitRowsBound rowCost bound := by
  let height : Work m := field p .height
  let a := clearedWork outputRowIndex s
  let start := loopSeed height outputRowSnapshot a
  let inv (k : Nat) (d : State m) :=
    (workContents d outputRowIndex).length = k ∧
    k + (workContents d outputRowSnapshot).length = words.length ∧
    d.2 reverseOutput = (words.take k).flatten.reverse ++ s.2 reverseOutput ∧
    (workContents d dotIndex).length ≤ bound ∧ (workContents d outputColIndex).length ≤ bound ∧
    OutputBankFrame s d
  let row : Register m := .inr outputRowIndex
  let snap : Register m := .inr outputRowSnapshot
  let twins : Register m := .inr accessTwins
  let inner : Register m := .inr dotIndex
  let col : Register m := .inr outputColIndex
  have hR (r : Register m) (hr : r ≠ row) (hs : r ≠ snap) (ht : r ≠ twins) :
      start.2 r = s.2 r := by
    change Function.update (Function.update (Function.update s.2 row []) snap
      (workContents a height)) twins [] r = _
    rw [Function.update_of_ne ht, Function.update_of_ne hs, Function.update_of_ne hr]
  have hrt : row ≠ twins := Sum.inr_injective.ne (scratch_ne (by decide))
  have hrs : row ≠ snap := Sum.inr_injective.ne (scratch_ne (by decide))
  have hst : snap ≠ twins := Sum.inr_injective.ne (scratch_ne (by decide))
  have hiR : inner ≠ row := Sum.inr_injective.ne (scratch_ne (by decide))
  have hiS : inner ≠ snap := Sum.inr_injective.ne (scratch_ne (by decide))
  have hiT : inner ≠ twins := Sum.inr_injective.ne (scratch_ne (by decide))
  have hcR : col ≠ row := Sum.inr_injective.ne (scratch_ne (by decide))
  have hcS : col ≠ snap := Sum.inr_injective.ne (scratch_ne (by decide))
  have hcT : col ≠ twins := Sum.inr_injective.ne (scratch_ne (by decide))
  have hOr : (reverseOutput : Register m) ≠ row := by simp [row, reverseOutput]
  have hOs : (reverseOutput : Register m) ≠ snap := by simp [snap, reverseOutput]
  have hOt : (reverseOutput : Register m) ≠ twins := by simp [twins, reverseOutput]
  have hOi : (reverseOutput : Register m) ≠ inner := by simp [inner, reverseOutput]
  have hOc : (reverseOutput : Register m) ≠ col := by simp [col, reverseOutput]
  have hva (r : Register m) (hr : r ≠ row) : a.2 r = s.2 r := by
    change Function.update s.2 row [] r = _
    rw [Function.update_of_ne hr]
  have hAH : workContents a height = workContents s height :=
    hva _ (Sum.inr_injective.ne field_ne_scratch)
  have hseed : inv 0 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (Function.update (Function.update (Function.update s.2 row []) snap
        (workContents a height)) twins [] row).length = 0
      rw [Function.update_of_ne hrt, Function.update_of_ne hrs, Function.update_self]
      rfl
    · change 0 + (Function.update (Function.update (Function.update s.2 row []) snap
        (workContents a height)) twins [] snap).length = _
      rw [Function.update_of_ne hst, Function.update_self, hAH, hheight, Nat.zero_add]
    · simpa only [List.take_zero, List.flatten_nil, List.reverse_nil, List.nil_append] using
        hR _ hOr hOs hOt
    · change (start.2 inner).length ≤ _
      rw [hR inner hiR hiS hiT]
      exact hinnerBound
    · change (start.2 col).length ≤ _
      rw [hR col hcR hcS hcT]
      exact hcolBound
    · intro r hr hs _ _ _
      by_cases ht : r = twins
      · subst r
        change Function.update (Function.update (Function.update s.2 row []) snap
          (workContents a height)) twins [] twins = _
        rw [Function.update_self]
        exact htwins.symm
      · exact hR r hr hs ht
  have hnext : ∀ k d, inv k d → d.1.ok = true → 0 < (workContents d outputRowSnapshot).length →
      ∃ e c, Program.Executes rowCode (dropSnapshot outputRowSnapshot d) e c ∧
        inv (k + 1) (peekSnapshot outputRowSnapshot (tickedWork outputRowIndex e)) ∧ e.1.ok = true ∧
        workContents e outputRowSnapshot = (workContents d outputRowSnapshot).tail ∧ c ≤ rowCost := by
    intro k d hd hdok hpos
    rcases hd with ⟨hdl, hdl', hdo, hdi, hdc, hdf⟩
    let b := dropSnapshot outputRowSnapshot d
    have hb (r : Register m) (hr : r ≠ snap) : b.2 r = d.2 r := by
      change Function.update d.2 snap (workContents d outputRowSnapshot).tail r = _
      rw [Function.update_of_ne hr]
    have hbl : (workContents b outputRowIndex).length = k := by
      change (b.2 row).length = _
      rw [hb row hrs]
      exact hdl
    have hbi : (workContents b dotIndex).length ≤ bound := by
      change (b.2 inner).length ≤ _
      rw [hb inner hiS]
      exact hdi
    have hbc : (workContents b outputColIndex).length ≤ bound := by
      change (b.2 col).length ≤ _
      rw [hb col hcS]
      exact hdc
    have hbf : OutputBankFrame s b := fun r hr hs hi hc ho =>
      (hb r hs).trans (hdf r hr hs hi hc ho)
    obtain ⟨e, c, he, heo, hew, hei, hec, hef, hcost⟩ :=
      hstep k (by omega) b hdok hbl hbf hbi hbc
    have hes : workContents e outputRowSnapshot = (workContents d outputRowSnapshot).tail := by
      change e.2 snap = _
      rw [hef _ hiS.symm hcS.symm hOs.symm]
      change Function.update d.2 snap (workContents d outputRowSnapshot).tail snap = _
      rw [Function.update_self]
    let after := peekSnapshot outputRowSnapshot (tickedWork outputRowIndex e)
    have hap (r : Register m) (hr : r ≠ row) : after.2 r = e.2 r := by
      change Function.update e.2 row (0 :: workContents e outputRowIndex) r = _
      rw [Function.update_of_ne hr]
    refine ⟨e, c, he, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, heo, hes, hcost⟩
    · change (Function.update e.2 row (0 :: workContents e outputRowIndex) row).length = _
      rw [Function.update_self, List.length_cons]
      have her : (workContents e outputRowIndex).length = k :=
        congrArg List.length (hef _ hiR.symm hcR.symm hOr.symm) |>.trans hbl
      rw [her]
    · change k + 1 + (after.2 snap).length = _
      rw [hap snap hrs.symm, ← show workContents e outputRowSnapshot = e.2 snap from rfl, hes,
        List.length_tail]
      omega
    · change after.2 reverseOutput = _
      have hk : k < words.length := by omega
      rw [hap _ hOr, hew, hb _ hOs, hdo, List.take_succ_eq_append_getElem hk, List.flatten_append,
        List.flatten_singleton, List.reverse_append, List.append_assoc]
    · change (after.2 inner).length ≤ _
      rw [hap inner hiR]
      exact hei
    · change (after.2 col).length ≤ _
      rw [hap col hcR]
      exact hec
    · intro r hr hs hi hc ho
      exact (hap r hr).trans ((hef r hi hc ho).trans (hbf r hr hs hi hc ho))
  obtain ⟨t, n, he, hti, hto, htEmpty, hcost⟩ :=
    forIndex_indexed_exec height outputRowIndex outputRowSnapshot rowCode inv rowCost
      field_ne_scratch field_ne_scratch (scratch_ne (by decide))
      field_ne_scratch (scratch_ne (by decide)) hnext s hseed hok
  rw [show height = field p .height from rfl, hheight] at hti hcost
  rcases hti with ⟨htl, _, htw, hti, htc, htf⟩
  refine ⟨t, n, he, hto, ?_, htl, hti, htc, ?_, hcost.trans ?_⟩
  · simpa only [List.take_length] using htw
  · intro r hr hi hc ho
    by_cases hs : r = snap
    · subst r
      exact htEmpty.trans hrows.symm
    · exact htf _ hr hs hi hc ho
  · have haS : workContents a outputRowSnapshot = [] := (hva snap hrs.symm).trans hrows
    have haT : workContents a accessTwins = [] := (hva twins hrt.symm).trans htwins
    dsimp only [emitRowsBound]
    have hm := Nat.mul_le_mul_left (rowCost + 5) hsize
    change 3 * (workContents s outputRowIndex).length + 2 +
      (copyCost height outputRowSnapshot a + (rowCost + 5) * words.length + 5) ≤ _
    rw [copyCost, hAH, hheight, haS, haT]
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega

private def computeEvalBank {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  forIndex (field p .height) outputRowIndex outputRowSnapshot (evalRowCode p T)

private theorem evalBank_executes {m p : Nat} (hp : p.Prime) (hpm : p ≤ m + 7)
    (M : Block) (xs : List Nat) (bound : Nat)
    (s : State m) (hok : s.1.ok = true)
    (hseek : SeekScratchEmpty s) (hsnap : workContents s dotSnapshot = [])
    (hrows : workContents s outputRowSnapshot = [])
    (hM : ResiduatedMatrix p xs.length M) (hx : ∀ x ∈ xs, x < p)
    (hmat : workContents s (field p .matrix) = M.flatMap rectangleRowCells)
    (hxs : workContents s (field p .vector) = xs.map cell)
    (hwidth : (workContents s (field p .width)).length = xs.length)
    (hheight : (workContents s (field p .height)).length = M.length)
    (hmatB : (workContents s (field p .matrix)).length ≤ bound)
    (hwB : xs.length ≤ bound) (hhB : M.length ≤ bound)
    (hrowB : (workContents s outputRowIndex).length ≤ bound)
    (hdotB : (workContents s dotIndex).length ≤ bound)
    (hcolB : (workContents s outputColIndex).length ≤ bound) :
    let out := evalBlock (makeScalarTable p hp) M xs
    ∃ t n, Program.Executes (computeEvalBank p (makeScalarTable p hp)) s t n ∧
      t.1.ok = true ∧ t.2 reverseOutput = (out.flatMap TimeModelSpec.unary).reverse ++ s.2 reverseOutput ∧
      (workContents t outputRowIndex).length = M.length ∧
      (workContents t dotIndex).length ≤ bound ∧ (workContents t outputColIndex).length ≤ bound ∧
      (∀ r : Register m, r ≠ .inr outputRowIndex → r ≠ .inr dotIndex →
        r ≠ .inr outputColIndex → r ≠ reverseOutput → t.2 r = s.2 r) ∧
      n ≤ emitRowsBound (evalRowBound m bound) bound := by
  let T := makeScalarTable p hp
  let words := (evalBlock T M xs).map TimeModelSpec.unary
  have hlen : words.length = M.length := by simp [words, evalBlock]
  have hstep (k : Nat) (hk : k < words.length) (d : State m) (ho : d.1.ok = true)
      (hr : (workContents d outputRowIndex).length = k) (hf : OutputBankFrame s d)
      (hdi : (workContents d dotIndex).length ≤ bound) (hdc : (workContents d outputColIndex).length ≤ bound) :
      ∃ e c, Program.Executes (evalRowCode p T) d e c ∧ e.1.ok = true ∧
        e.2 reverseOutput = (words[k]).reverse ++ d.2 reverseOutput ∧
        (workContents e dotIndex).length ≤ bound ∧ (workContents e outputColIndex).length ≤ bound ∧
        (∀ r : Register m, r ≠ .inr dotIndex → r ≠ .inr outputColIndex →
          r ≠ reverseOutput → e.2 r = d.2 r) ∧ c ≤ evalRowBound m bound := by
    have hi : k < M.length := hk.trans_eq hlen
    have hm := hf.field (p := p) .matrix
    have hv := hf.field (p := p) .vector
    have hw := hf.field (p := p) .width
    have hs := hf.scratch (k := .innerCount) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨e, n, he, heo, hew, hei, hef, hcost⟩ := evalRow_executes hp hpm M xs k bound hi
      d ho (hf.seekEmpty hseek) (hs.trans hsnap) hM hx (hm.trans hmat) (hv.trans hxs)
      ((congrArg List.length hw).trans hwidth) hr ((congrArg List.length hm).trans_le hmatB)
      hwB (hi.le.trans hhB) hdi
    have hout : words[k] = TimeModelSpec.unary
        (T.add M[k].constant (dot T M[k].coefficient xs)) := by simp [words, evalBlock]
    refine ⟨e, n, he, heo, ?_, hei.trans_le hwB, ?_, fun r hi _ ho => hef r hi ho, hcost⟩
    · rw [hout]
      exact hew
    · have ho : (Sum.inr (outputColIndex : Work m) : Register m) ≠ reverseOutput := by simp
      change (e.2 (.inr outputColIndex)).length ≤ _
      rw [hef _ (Sum.inr_injective.ne (scratch_ne (by decide))) ho]
      exact hdc
  obtain ⟨t, n, hr, ho, hwords, hrow, hinner, hcol, hf, hcost⟩ :=
    emitRows_executes (p := p) (evalRowCode p T) words (evalRowBound m bound) bound s hok
      (hheight.trans hlen.symm) (hlen.trans_le hhB) hrowB hdotB hcolB hrows hseek.2.1 hstep
  rw [hlen] at hrow
  exact ⟨t, n, hr, ho, hwords, hrow, hinner, hcol, hf, hcost⟩

private def matrixColumn (M : Block) (j : Nat) : List Nat :=
  M.map fun r => item (matrixNumerals r) j

private theorem matrixColumn_item {M : Block} {i : Nat} (hi : i < M.length) (j : Nat) :
    item (matrixColumn M j) i = matrixNumeral M i j := by
  simp [item, matrixColumn, matrixNumeral, List.getElem?_eq_getElem hi]

private def composeDotCode {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  forIndex (field p .middle) dotIndex dotSnapshot
    (sequence [matrixAccess (field p .matrix) (field p .middle) outputRowIndex
        dotIndex true captureLeft,
      matrixAccess (field p .second) (field p .width) dotIndex outputColIndex false captureRight,
      accumulation T])

private def composeDotBound (bound : Nat) : Nat :=
  3 * bound + 2 + (11 * bound + 9 + (matrixSeekBound bound + matrixSeekBound bound + 7) * bound + 5)

private theorem composeDot_executes {m p : Nat} (hp : p.Prime) (hpm : p ≤ m + 7)
    (M N : Block) (width i j bound : Nat) (hi : i < M.length) (hj : j < width + 1)
    (s : State m) (hok : s.1.ok = true) (hseed : s.1.accum.val < p)
    (hseek : SeekScratchEmpty s) (hsnap : workContents s dotSnapshot = [])
    (hM : ResiduatedMatrix p N.length M) (hN : ResiduatedMatrix p width N)
    (hmat : workContents s (field p .matrix) = M.flatMap rectangleRowCells)
    (hsecond : workContents s (field p .second) = N.flatMap rectangleRowCells)
    (hwidth : (workContents s (field p .width)).length = width)
    (hmiddle : (workContents s (field p .middle)).length = N.length)
    (hrow : (workContents s outputRowIndex).length = i)
    (hcol : (workContents s outputColIndex).length = j)
    (hmatB : (workContents s (field p .matrix)).length ≤ bound)
    (hsecondB : (workContents s (field p .second)).length ≤ bound)
    (hwB : width ≤ bound) (hmB : N.length ≤ bound) (hiB : i ≤ bound)
    (hdotB : (workContents s dotIndex).length ≤ bound) :
    ∃ t n, Program.Executes (composeDotCode p (makeScalarTable p hp)) s t n ∧
      t.1.ok = true ∧ t.1.accum.val = foldProducts (makeScalarTable p hp)
        s.1.accum.val (M[i].coefficient.zip (matrixColumn N j)) ∧
      (workContents t dotIndex).length = N.length ∧
      (∀ r : Register m, r ≠ .inr dotIndex → t.2 r = s.2 r) ∧ n ≤ composeDotBound bound := by
  let T := makeScalarTable p hp
  let a := N.length
  let vLeft (k : Nat) := cell (m := m) (item M[i].coefficient k)
  let vRight (k : Nat) := cell (m := m) (matrixNumeral N k j)
  have hrowMixed := hM M[i] (List.getElem_mem _)
  have hLeft (k : Nat) (hk : k < a) : (vLeft k).val = item M[i].coefficient k ∧ (vLeft k).val < p := by
    have hh := matrixNumeral_lt hM hi (j := k + 1) (by omega)
    rw [matrixNumeral_succ hi] at hh
    exact ⟨cell_val_of_lt (hh.trans_le hpm), by
      dsimp only [vLeft]
      rw [cell_val_of_lt (hh.trans_le hpm)]
      exact hh⟩
  have hRight (k : Nat) (hk : k < a) :
      (vRight k).val = item (matrixColumn N j) k ∧ (vRight k).val < p := by
    have hh := matrixNumeral_lt hN hk hj
    have hv : (vRight k).val = matrixNumeral N k j := cell_val_of_lt (hh.trans_le hpm)
    exact ⟨hv.trans (matrixColumn_item hk j).symm, hv ▸ hh⟩
  have hLeftRun (k : Nat) (d : State m) (hk : k < (workContents s (field p .middle)).length)
      (hd : (workContents d dotIndex).length = k) (ho : d.1.ok = true) (hf : DotFrame s d) :
      ∃ n, Program.Executes
        (matrixAccess (field p .matrix) (field p .middle) outputRowIndex dotIndex true captureLeft)
          d ({d.1 with top := none, left := vLeft k}, d.2) n ∧ n ≤ matrixSeekBound bound := by
    rw [hmiddle] at hk
    have hmat' := hf.work (k := field p .matrix) field_ne_scratch field_ne_scratch
    have hw' := hf.work (k := field p .middle) field_ne_scratch field_ne_scratch
    have hr' := hf.work (k := outputRowIndex) (scratch_ne (by decide)) (scratch_ne (by decide))
    obtain ⟨n, hn, hcost⟩ := matrixBankAccess_executes p .matrix .middle .row .inner
      true captureLeft d M i k a bound hM (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho (hf.seekEmpty hseek)
      (hmat'.trans hmat) ((congrArg List.length hw').trans hmiddle)
      ((congrArg List.length hr').trans hrow) hd hi (by simp; omega)
      ((congrArg List.length hmat').trans_le hmatB) hmB hiB (by omega)
    exact ⟨n, by simpa only [captureLeft, ite_true, matrixNumeral_succ hi, vLeft] using hn, hcost⟩
  have hRightRun (k : Nat) (d : State m) (hk : k < (workContents s (field p .middle)).length)
      (hd : (workContents d dotIndex).length = k) (ho : d.1.ok = true) (hf : DotFrame s d) :
      ∃ n, Program.Executes
        (matrixAccess (field p .second) (field p .width) dotIndex outputColIndex false captureRight)
        d ({d.1 with top := none, right := vRight k}, d.2) n ∧ n ≤ matrixSeekBound bound := by
    rw [hmiddle] at hk
    have hmat' := hf.work (k := field p .second) field_ne_scratch field_ne_scratch
    have hw' := hf.work (k := field p .width) field_ne_scratch field_ne_scratch
    have hc' := hf.work (k := outputColIndex) (scratch_ne (by decide)) (scratch_ne (by decide))
    obtain ⟨n, hn, hcost⟩ := matrixBankAccess_executes p .second .width .inner .col
      false captureRight d N k j width bound hN (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho (hf.seekEmpty hseek)
      (hmat'.trans hsecond) ((congrArg List.length hw').trans hwidth)
      hd ((congrArg List.length hc').trans hcol) hk (by simpa using hj)
      ((congrArg List.length hmat').trans_le hsecondB) hwB (by omega) (by omega)
    exact ⟨n, by simpa only [captureRight, Bool.false_eq_true, ite_false, Nat.add_zero, vRight] using hn, hcost⟩
  have hbounded (k : Nat) (hk : k ≤ (workContents s (field p .middle)).length) :
      foldProducts T s.1.accum.val ((List.range k).map (fun j => ((vLeft j).val, (vRight j).val))) <
        m + 7 := by
    rw [hmiddle] at hk
    exact (foldProducts_range_lt hp hseed _ fun j hj =>
      ⟨(hLeft j (hj.trans_le hk)).2, (hRight j (hj.trans_le hk)).2⟩).trans_le hpm
  obtain ⟨t, n, hrun, hgood, hacc, hi', hframe, hcost⟩ :=
    dotLoop_executes T (field p .middle) _ _ vLeft vRight _ _ s hok
      field_ne_scratch field_ne_scratch field_ne_scratch hsnap hseek.2.1 hLeftRun hRightRun hbounded
  rw [hmiddle] at hacc hi' hcost
  have hlen : M[i].coefficient.length = (matrixColumn N j).length := by simp [matrixColumn, hrowMixed.1]
  have hlist : ((List.range a).map fun k => ((vLeft k).val, (vRight k).val)) =
      M[i].coefficient.zip (matrixColumn N j) := by
    rw [← range_items_eq_zip _ _ hlen, hrowMixed.1]
    exact List.map_congr_left (fun k hk => Prod.ext
      (hLeft k (List.mem_range.mp hk)).1 (hRight k (List.mem_range.mp hk)).1)
  rw [show N.length = a from rfl, hlist] at hacc
  refine ⟨t, n, hrun, hgood, hacc, hi', hframe, hcost.trans ?_⟩
  have hm := Nat.mul_le_mul_left (matrixSeekBound bound + matrixSeekBound bound + 7) hmB
  dsimp only [composeDotBound]
  omega

private theorem matrixColumn_zero (N : Block) : matrixColumn N 0 = N.map MatrixRow.constant := by
  simp [matrixColumn, matrixNumerals, item]

private theorem matrixColumn_succ (N : Block) (j : Nat) :
    matrixColumn N (j + 1) = N.map (fun row => item row.coefficient j) := by
  simp [matrixColumn, matrixNumerals, item]

private theorem composeNumeral_zero (T : ScalarTable) (M N : Block) (width i : Nat)
    (hi : i < M.length) :
    matrixNumeral (composeBlock T width M N) i 0 =
      T.add M[i].constant (dot T M[i].coefficient (matrixColumn N 0)) := by
  have hi' : i < (composeBlock T width M N).length := by simpa [composeBlock] using hi
  rw [matrixNumeral_zero hi', matrixColumn_zero]
  simp [composeBlock]

private theorem composeNumeral_succ (T : ScalarTable) (M N : Block) (width i j : Nat)
    (hi : i < M.length) (hj : j < width) :
    matrixNumeral (composeBlock T width M N) i (j + 1) =
      dot T M[i].coefficient (matrixColumn N (j + 1)) := by
  have hi' : i < (composeBlock T width M N).length := by simpa [composeBlock] using hi
  rw [matrixNumeral_succ hi', matrixColumn_succ]
  have hj' : j < (List.range width).length := by simpa using hj
  simp [composeBlock, item, List.getElem?_eq_getElem hj']

private def composeColCode {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  sequence [peekWork outputColIndex, .ite (·.top.isSome) zeroAcc
      (matrixAccess (field p .matrix) (field p .middle) outputRowIndex outputColIndex false captureAcc),
    composeDotCode p T, emitSmall (·.accum)]

private def composeColBound (m bound : Nat) : Nat :=
  matrixSeekBound bound + composeDotBound bound + (2 * (m + 7) + 1) + 3

private theorem composeCol_executes {m p : Nat} (hp : p.Prime) (hpm : p ≤ m + 7)
    (M N : Block) (width i j bound : Nat) (hi : i < M.length) (hj : j < width + 1)
    (s : State m) (hok : s.1.ok = true)
    (hseek : SeekScratchEmpty s) (hsnap : workContents s dotSnapshot = [])
    (hM : ResiduatedMatrix p N.length M) (hN : ResiduatedMatrix p width N)
    (hmat : workContents s (field p .matrix) = M.flatMap rectangleRowCells)
    (hsecond : workContents s (field p .second) = N.flatMap rectangleRowCells)
    (hwidth : (workContents s (field p .width)).length = width)
    (hmiddle : (workContents s (field p .middle)).length = N.length)
    (hrow : (workContents s outputRowIndex).length = i)
    (hcol : (workContents s outputColIndex).length = j)
    (hmatB : (workContents s (field p .matrix)).length ≤ bound)
    (hsecondB : (workContents s (field p .second)).length ≤ bound)
    (hwB : width ≤ bound) (hmB : N.length ≤ bound) (hiB : i ≤ bound)
    (hdotB : (workContents s dotIndex).length ≤ bound) :
    ∃ t n, Program.Executes (composeColCode p (makeScalarTable p hp)) s t n ∧
      t.1.ok = true ∧ t.2 reverseOutput = (TimeModelSpec.unary
        (matrixNumeral (composeBlock (makeScalarTable p hp) width M N) i j)).reverse ++
        s.2 reverseOutput ∧
      (workContents t dotIndex).length = N.length ∧
      (∀ r : Register m, r ≠ .inr dotIndex → r ≠ reverseOutput → t.2 r = s.2 r) ∧
      n ≤ composeColBound m bound := by
  let T := makeScalarTable p hp
  let a := peekSnapshot outputColIndex s
  let seed := if j = 0 then M[i].constant else 0
  let acc : Code m := .ite (·.top.isSome) zeroAcc
    (matrixAccess (field p .matrix) (field p .middle) outputRowIndex outputColIndex false captureAcc)
  have hpRun : Program.Executes (peekWork outputColIndex) s a 1 := .atom _ _
  have hseedB : seed < p := by
    dsimp only [seed]
    split
    · exact (hM M[i] (List.getElem_mem _)).2 _ (by simp [matrixNumerals])
    · exact hp.pos
  have hacc : ∃ b c, Program.Executes acc a b c ∧ b.1.ok = true ∧ b.2 = s.2 ∧
      b.1.accum.val = seed ∧ c ≤ matrixSeekBound bound + 1 := by
    by_cases hz : j = 0
    · have hsz : workContents s outputColIndex = [] := List.length_eq_zero_iff.mp (hcol.trans hz)
      have hguard : a.1.top.isSome = false := by
        change (workContents s outputColIndex).head?.isSome = false
        rw [hsz]
        rfl
      obtain ⟨n, hn, hcost⟩ := matrixBankAccess_executes p .matrix .middle .row .col false
        captureAcc a M i j N.length bound hM (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hok hseek hmat hmiddle hrow hcol hi
        (by simp [hz]) hmatB hmB hiB (by omega)
      refine ⟨_, n + 1, .no hguard hn, hok, rfl, ?_, by omega⟩
      change (cell (m := m) (matrixNumeral M i (j + (if false then 1 else 0)))).val = seed
      simpa only [hz, Bool.false_eq_true, ite_false, Nat.zero_add, matrixNumeral_zero hi, seed, ite_true]
        using cell_val_of_lt (m := m) (x := M[i].constant) (by simpa [seed, hz] using hseedB.trans_le hpm)
    · have hguard : a.1.top.isSome = true := by
        change (workContents s outputColIndex).head?.isSome = true
        cases hs : workContents s outputColIndex with
        | nil => exact (hz (hcol.symm.trans (by simp [hs]))).elim
        | cons _ _ => rfl
      let b : State m := ({a.1 with accum := 0}, a.2)
      have hzero : Program.Executes zeroAcc a b 1 := .atom _ _
      refine ⟨b, 2, .yes hguard hzero, hok, rfl, ?_, ?_⟩
      · simp [b, seed, hz]
      · dsimp only [matrixSeekBound]
        omega
  obtain ⟨b, c, hb, hbo, hbs, hba, hbc⟩ := hacc
  have hbank (k : Work m) : workContents b k = workContents s k :=
    congrFun hbs (.inr k)
  have hseed' : b.1.accum.val < p := hba ▸ hseedB
  have hseek' : SeekScratchEmpty b := by
    simpa [SeekScratchEmpty, ← hbank] using hseek
  obtain ⟨d, l, hdot, hdo, hdacc, hdi, hdf, hdc⟩ := composeDot_executes hp hpm M N width i j
    bound hi hj b hbo hseed' hseek' ((hbank _).trans hsnap) hM hN ((hbank _).trans hmat)
    ((hbank _).trans hsecond) ((congrArg List.length (hbank _)).trans hwidth)
    ((congrArg List.length (hbank _)).trans hmiddle) ((congrArg List.length (hbank _)).trans hrow)
    ((congrArg List.length (hbank _)).trans hcol) ((congrArg List.length (hbank _)).trans_le hmatB)
    ((congrArg List.length (hbank _)).trans_le hsecondB)
    hwB hmB hiB ((congrArg List.length (hbank _)).trans_le hdotB)
  have hval : d.1.accum.val = matrixNumeral (composeBlock T width M N) i j := by
    rw [hdacc, hba]
    cases j with
    | zero =>
      rw [composeNumeral_zero _ _ _ _ _ hi]
      have hcoeff (x : Nat) (hx : x ∈ M[i].coefficient) : x < p :=
        (hM M[i] (List.getElem_mem _)).2 x (by simp [matrixNumerals, hx])
      have hcol (x : Nat) (hx : x ∈ matrixColumn N 0) : x < p := by
        rw [matrixColumn_zero] at hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact (hN r hr).2 _ (by simp [matrixNumerals])
      exact foldProducts_add_dot hp hseedB hcoeff hcol
    | succ j =>
      rw [composeNumeral_succ _ _ _ _ _ _ hi (by omega)]
      rfl
  obtain ⟨k, hemit, hkc⟩ := emitSmall_runs (·.accum) d.1 d.2
  let t : State m := (d.1, Function.update d.2 reverseOutput
    ((TimeModelSpec.unary d.1.accum.val).reverse ++ d.2 reverseOutput))
  have hemit' : Program.Executes (emitSmall (·.accum)) d t k := hemit
  have hpass : Program.Executes pass t t 1 := .atom _ _
  have hIo : (Sum.inr (dotIndex : Work m) : Register m) ≠ reverseOutput := by simp
  have ho (r : Register m) (hr : r ≠ reverseOutput) : t.2 r = d.2 r :=
    Function.update_of_ne hr _ _
  refine ⟨t, _, .seq hpRun (.seq hb (.seq hdot (.seq hemit' hpass))), hdo, ?_, ?_, ?_, ?_⟩
  · change Function.update d.2 reverseOutput
      ((TimeModelSpec.unary d.1.accum.val).reverse ++ d.2 reverseOutput) reverseOutput = _
    rw [Function.update_self, hval, hdf _ hIo.symm, hbs]
  · change (t.2 (.inr dotIndex)).length = _
    rw [ho _ hIo]
    exact hdi
  · intro r hi ho'
    exact (ho r ho').trans ((hdf r hi).trans (congrFun hbs r))
  · dsimp only [composeColBound]
    omega

private abbrev outputColSnapshot {m : Nat} : Work m := scratch .colCount

private def OutputColumnFrame {m : Nat} (s d : State m) : Prop :=
  ∀ k : Register m, k ≠ .inr outputColIndex → k ≠ .inr outputColSnapshot →
    k ≠ .inr dotIndex → k ≠ reverseOutput → d.2 k = s.2 k

private theorem OutputColumnFrame.field {m p : Nat} {s d : State m} (h : OutputColumnFrame s d)
    (k : FieldStack) : workContents d (field p k) = workContents s (field p k) :=
  h _ (Sum.inr_injective.ne field_ne_scratch) (Sum.inr_injective.ne field_ne_scratch)
    (Sum.inr_injective.ne field_ne_scratch) (by simp)

private theorem OutputColumnFrame.scratch {m : Nat} {s d : State m} (h : OutputColumnFrame s d)
    {k : Scratch} (hc : k ≠ .col) (hs : k ≠ .colCount) (hi : k ≠ .inner) :
    workContents d (scratch k) = workContents s (scratch k) :=
  h _ (Sum.inr_injective.ne (scratch_ne hc)) (Sum.inr_injective.ne (scratch_ne hs))
    (Sum.inr_injective.ne (scratch_ne hi)) (by simp)

private theorem OutputColumnFrame.seekEmpty {m : Nat} {s d : State m} (h : OutputColumnFrame s d)
    (hs : SeekScratchEmpty s) : SeekScratchEmpty d :=
  ⟨(h.scratch (by decide) (by decide) (by decide)).trans hs.1,
    (h.scratch (by decide) (by decide) (by decide)).trans hs.2.1,
    (h.scratch (by decide) (by decide) (by decide)).trans hs.2.2.1,
    (h.scratch (by decide) (by decide) (by decide)).trans hs.2.2.2⟩

private def emitColsBound (colCost bound : Nat) : Nat :=
  3 * bound + 2 + (colCost + (11 * bound + 9 + (colCost + 5) * bound + 6))

/-- The column scan runs an offset step before iterating the ordinary
coefficients. Thus an empty new domain still emits one cell per output row. -/
private theorem emitColumns_executes {m p : Nat} (colCode : Code m)
    (words : List Word) (width colCost bound : Nat) (s : State m) (hok : s.1.ok = true)
    (hwidth : (workContents s (field p .width)).length = width)
    (hwords : words.length = width + 1) (hsize : width ≤ bound)
    (hinnerBound : (workContents s dotIndex).length ≤ bound)
    (hcolBound : (workContents s outputColIndex).length ≤ bound)
    (hcols : workContents s outputColSnapshot = []) (htwins : workContents s accessTwins = [])
    (hstep : ∀ k (hk : k < words.length) (d : State m), d.1.ok = true →
      (workContents d outputColIndex).length = k → OutputColumnFrame s d →
      (workContents d dotIndex).length ≤ bound →
      ∃ e c, Program.Executes colCode d e c ∧ e.1.ok = true ∧
        e.2 reverseOutput = (words[k]).reverse ++ d.2 reverseOutput ∧
        (workContents e dotIndex).length ≤ bound ∧
        (∀ r : Register m, r ≠ .inr dotIndex → r ≠ reverseOutput → e.2 r = d.2 r) ∧ c ≤ colCost) :
    ∃ t n, Program.Executes
      (forColumns (field p .width) outputColIndex outputColSnapshot colCode) s t n ∧
      t.1.ok = true ∧ t.2 reverseOutput = words.flatten.reverse ++ s.2 reverseOutput ∧
      (workContents t outputColIndex).length = width ∧
      (workContents t dotIndex).length ≤ bound ∧
      (∀ r : Register m, r ≠ .inr dotIndex →
        r ≠ .inr outputColIndex → r ≠ reverseOutput → t.2 r = s.2 r) ∧
      n ≤ emitColsBound colCost bound := by
  let num : Work m := field p .width
  let col : Register m := .inr outputColIndex
  let snp : Register m := .inr outputColSnapshot
  let twin : Register m := .inr accessTwins
  let inner : Register m := .inr dotIndex
  let inv (k : Nat) (d : State m) :=
    (workContents d outputColIndex).length + 1 = k ∧
    k + (workContents d outputColSnapshot).length = words.length ∧
    d.2 reverseOutput = (words.take k).flatten.reverse ++ s.2 reverseOutput ∧
    (workContents d dotIndex).length ≤ bound ∧ OutputColumnFrame s d
  have hcs : col ≠ snp := Sum.inr_injective.ne (scratch_ne (by decide))
  have hct : col ≠ twin := Sum.inr_injective.ne (scratch_ne (by decide))
  have hst : snp ≠ twin := Sum.inr_injective.ne (scratch_ne (by decide))
  have hic : inner ≠ col := Sum.inr_injective.ne (scratch_ne (by decide))
  have his : inner ≠ snp := Sum.inr_injective.ne (scratch_ne (by decide))
  have hit : inner ≠ twin := Sum.inr_injective.ne (scratch_ne (by decide))
  have hoc : (reverseOutput : Register m) ≠ col := by simp [col, reverseOutput]
  have hos : (reverseOutput : Register m) ≠ snp := by simp [snp, reverseOutput]
  have hot : (reverseOutput : Register m) ≠ twin := by simp [twin, reverseOutput]
  let a := clearedWork outputColIndex s
  have hA (r : Register m) (hr : r ≠ col) : a.2 r = s.2 r := by
    change Function.update s.2 col [] r = _
    rw [Function.update_of_ne hr]
  have hAidx : (workContents a outputColIndex).length = 0 := by
    change (Function.update s.2 col [] col).length = _
    rw [Function.update_self]
    rfl
  have hAi : (workContents a dotIndex).length ≤ bound := by
    change (a.2 inner).length ≤ _
    rw [hA inner hic]
    exact hinnerBound
  have hfirst : ∃ e c, Program.Executes colCode a e c ∧ inv 1 (loopSeed num outputColSnapshot e) ∧
      e.1.ok = true ∧ workContents e num = workContents s num ∧ c ≤ colCost ∧
      copyCost num outputColSnapshot e ≤ 11 * bound + 9 := by
    have hzero : 0 < words.length := by omega
    obtain ⟨e, c, he, heo, hew, hei, hef, hcost⟩ :=
      hstep 0 hzero a hok hAidx (fun r hr _ _ _ => hA r hr) hAi
    let start := loopSeed num outputColSnapshot e
    have heNum : workContents e num = workContents s num := by
      exact (hef _ (Sum.inr_injective.ne field_ne_scratch) (by simp)).trans
        (hA _ (Sum.inr_injective.ne field_ne_scratch))
    have heSnap : workContents e outputColSnapshot = [] :=
      ((hef snp his.symm hos.symm).trans (hA snp hcs.symm)).trans hcols
    have heTwin : workContents e accessTwins = [] :=
      ((hef twin hit.symm hot.symm).trans (hA twin hct.symm)).trans htwins
    have hStart (r : Register m) (hrS : r ≠ snp) (hrT : r ≠ twin) :
        start.2 r = e.2 r := by
      change Function.update (Function.update e.2 snp (workContents e num)) twin [] r = _
      rw [Function.update_of_ne hrT, Function.update_of_ne hrS]
    refine ⟨e, c, he, ⟨?_, ?_, ?_, ?_, ?_⟩, heo, heNum, hcost, ?_⟩
    · change (start.2 col).length + 1 = _
      rw [hStart col hcs hct, hef col hic.symm hoc.symm]
      exact congrArg (· + 1) hAidx
    · change 1 + (Function.update (Function.update e.2 snp (workContents e num)) twin [] snp).length = _
      rw [Function.update_of_ne hst, Function.update_self, heNum, hwidth, hwords, Nat.add_comm]
    · rw [hStart _ hos hot, hew, hA _ hoc, List.take_succ_eq_append_getElem hzero]
      simp
    · change (start.2 inner).length ≤ bound
      rw [hStart inner his hit]
      exact hei
    · intro r hc hs hi ho'
      by_cases ht : r = twin
      · subst r
        change Function.update (Function.update e.2 snp (workContents e num)) twin [] twin = _
        rw [Function.update_self]
        exact htwins.symm
      · exact (hStart r hs ht).trans ((hef r hi ho').trans (hA r hc))
    · simp [copyCost, heSnap, heTwin, heNum, num, hwidth, hsize]
  have hnext : ∀ k d, inv k d → d.1.ok = true → 0 < (workContents d outputColSnapshot).length →
      ∃ e c, Program.Executes colCode (tickedWork outputColIndex (dropSnapshot outputColSnapshot d)) e c ∧
        inv (k + 1) (peekSnapshot outputColSnapshot e) ∧ e.1.ok = true ∧
        workContents e outputColSnapshot = (workContents d outputColSnapshot).tail ∧ c ≤ colCost := by
    intro k d hd hdok hpos
    rcases hd with ⟨hdl, hdl', hdo, hdi, hdf⟩
    let d' := dropSnapshot outputColSnapshot d
    let b := tickedWork outputColIndex d'
    have hD (r : Register m) (hr : r ≠ snp) : d'.2 r = d.2 r := by
      change Function.update d.2 snp (workContents d outputColSnapshot).tail r = _
      rw [Function.update_of_ne hr]
    have hB (r : Register m) (hr : r ≠ col) : b.2 r = d'.2 r := by
      change Function.update d'.2 col (0 :: workContents d' outputColIndex) r = _
      rw [Function.update_of_ne hr]
    have hbl : (workContents b outputColIndex).length = k := by
      change (Function.update d'.2 col (0 :: workContents d' outputColIndex) col).length = _
      rw [Function.update_self, List.length_cons]
      change (d'.2 col).length + 1 = _
      rw [hD col hcs]
      exact hdl
    have hbi : (workContents b dotIndex).length ≤ bound := by
      change (b.2 inner).length ≤ _
      rw [hB inner hic, hD inner his]
      exact hdi
    have hbf : OutputColumnFrame s b := fun r hr hs hi ho' =>
      (hB r hr).trans ((hD r hs).trans (hdf r hr hs hi ho'))
    have hk : k < words.length := by omega
    obtain ⟨e, c, he, heo, hew, hei, hef, hcost⟩ := hstep k hk b hdok hbl hbf hbi
    have hes : workContents e outputColSnapshot = (workContents d outputColSnapshot).tail := by
      change e.2 snp = _
      rw [hef snp his.symm hos.symm, hB snp hcs.symm]
      change Function.update d.2 snp (workContents d outputColSnapshot).tail snp = _
      rw [Function.update_self]
    refine ⟨e, c, he, ⟨?_, ?_, ?_, hei, ?_⟩, heo, hes, hcost⟩
    · change (e.2 col).length + 1 = _
      rw [hef col hic.symm hoc.symm]
      exact congrArg (· + 1) hbl
    · change k + 1 + (workContents e outputColSnapshot).length = _
      rw [hes, List.length_tail]
      omega
    · change e.2 reverseOutput = _
      rw [hew, hB _ hoc, hD _ hos, hdo, List.take_succ_eq_append_getElem hk, List.flatten_append,
        List.flatten_singleton, List.reverse_append, List.append_assoc]
    · intro r hr hs hi ho'
      exact (hef r hi ho').trans (hbf r hr hs hi ho')
  obtain ⟨t, n, he, hti, hto, htEmpty, hcost⟩ :=
    forColumns_indexed_exec num outputColIndex outputColSnapshot colCode inv colCost (11 * bound + 9)
      field_ne_scratch field_ne_scratch (scratch_ne (by decide)) hnext s hfirst
  rw [show num = field p .width from rfl, hwidth] at hti hcost
  rcases hti with ⟨htl, _, htw, hti, htf⟩
  refine ⟨t, n, he, hto, ?_, by omega, hti, ?_, hcost.trans ?_⟩
  · rw [Nat.add_comm, ← hwords, List.take_length] at htw
    exact htw
  · intro r hi hc ho'
    by_cases hs : r = snp
    · subst r
      exact htEmpty.trans hcols.symm
    · exact htf _ hc hs hi ho'
  · dsimp only [emitColsBound]
    have hm := Nat.mul_le_mul_left (colCost + 5) hsize
    omega

private def composeRowCode {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  forColumns (field p .width) outputColIndex outputColSnapshot (composeColCode p T)

private theorem composeRow_executes {m p : Nat} (hp : p.Prime) (hpm : p ≤ m + 7)
    (M N : Block) (width i bound : Nat) (hi : i < M.length)
    (s : State m) (hok : s.1.ok = true)
    (hseek : SeekScratchEmpty s) (hsnap : workContents s dotSnapshot = [])
    (hcols : workContents s outputColSnapshot = [])
    (hM : ResiduatedMatrix p N.length M) (hN : ResiduatedMatrix p width N)
    (hmat : workContents s (field p .matrix) = M.flatMap rectangleRowCells)
    (hsecond : workContents s (field p .second) = N.flatMap rectangleRowCells)
    (hwidth : (workContents s (field p .width)).length = width)
    (hmiddle : (workContents s (field p .middle)).length = N.length)
    (hrow : (workContents s outputRowIndex).length = i)
    (hmatB : (workContents s (field p .matrix)).length ≤ bound)
    (hsecondB : (workContents s (field p .second)).length ≤ bound)
    (hwB : width ≤ bound) (hmB : N.length ≤ bound) (hiB : i ≤ bound)
    (hdotB : (workContents s dotIndex).length ≤ bound)
    (hcolB : (workContents s outputColIndex).length ≤ bound) :
    let out := composeBlock (makeScalarTable p hp) width M N
    let r := out[i]'(by simpa [out, composeBlock] using hi)
    ∃ t n, Program.Executes (composeRowCode p (makeScalarTable p hp)) s t n ∧
      t.1.ok = true ∧
      t.2 reverseOutput = ((matrixNumerals r).flatMap TimeModelSpec.unary).reverse ++ s.2 reverseOutput ∧
      (workContents t outputColIndex).length = width ∧ (workContents t dotIndex).length ≤ bound ∧
      (∀ r : Register m, r ≠ .inr dotIndex → r ≠ .inr outputColIndex →
        r ≠ reverseOutput → t.2 r = s.2 r) ∧
      n ≤ emitColsBound (composeColBound m bound) bound := by
  dsimp only
  let T := makeScalarTable p hp
  let out := composeBlock T width M N
  have hout : i < out.length := by simpa [out, composeBlock] using hi
  let words := (matrixNumerals out[i]).map TimeModelSpec.unary
  have hlen : words.length = width + 1 := by
    have hcoeff := (composeBlock_shape T width M N).2 out[i] (List.getElem_mem _)
    simp [words, matrixNumerals, hcoeff]
  have hstep (k : Nat) (hk : k < words.length) (d : State m) (ho : d.1.ok = true)
      (hc : (workContents d outputColIndex).length = k) (hf : OutputColumnFrame s d)
      (hdi : (workContents d dotIndex).length ≤ bound) :
      ∃ e n, Program.Executes (composeColCode p T) d e n ∧ e.1.ok = true ∧
        e.2 reverseOutput = (words[k]).reverse ++ d.2 reverseOutput ∧
        (workContents e dotIndex).length ≤ bound ∧
        (∀ r : Register m, r ≠ .inr dotIndex → r ≠ reverseOutput → e.2 r = d.2 r) ∧
        n ≤ composeColBound m bound := by
    have hj : k < width + 1 := hk.trans_eq hlen
    have hmat' := hf.field (p := p) .matrix
    have hsecond' := hf.field (p := p) .second
    have hw := hf.field (p := p) .width
    have hm := hf.field (p := p) .middle
    have hs := hf.scratch (k := .innerCount) (by decide) (by decide) (by decide)
    have hr := hf.scratch (k := .row) (by decide) (by decide) (by decide)
    obtain ⟨e, n, he, heo, hew, hei, hef, hcost⟩ := composeCol_executes hp hpm M N width i k bound
      hi hj d ho (hf.seekEmpty hseek) (hs.trans hsnap) hM hN (hmat'.trans hmat) (hsecond'.trans hsecond)
      ((congrArg List.length hw).trans hwidth) ((congrArg List.length hm).trans hmiddle)
      ((congrArg List.length hr).trans hrow) hc ((congrArg List.length hmat').trans_le hmatB)
      ((congrArg List.length hsecond').trans_le hsecondB) hwB hmB hiB hdi
    have hk' : k < (matrixNumerals out[i]).length := by simpa [words] using hk
    have hword : words[k] = TimeModelSpec.unary (matrixNumeral out i k) := by
      simp [words, matrixNumeral, item, List.getElem?_eq_getElem hout, List.getElem?_eq_getElem hk']
    exact ⟨e, n, he, heo, by rw [hword]; exact hew, hei.trans_le hmB, hef, hcost⟩
  exact emitColumns_executes (p := p) (composeColCode p T) words width (composeColBound m bound)
    bound s hok hwidth hlen hwB hdotB hcolB hcols hseek.2.1 hstep

private def computeComposeBank {m : Nat} (p : Nat) (T : ScalarTable) : Code m :=
  forIndex (field p .height) outputRowIndex outputRowSnapshot (composeRowCode p T)

private theorem composeBank_executes {m p : Nat} (hp : p.Prime) (hpm : p ≤ m + 7)
    (M N : Block) (width bound : Nat)
    (s : State m) (hok : s.1.ok = true)
    (hseek : SeekScratchEmpty s) (hsnap : workContents s dotSnapshot = [])
    (hrows : workContents s outputRowSnapshot = []) (hcols : workContents s outputColSnapshot = [])
    (hM : ResiduatedMatrix p N.length M) (hN : ResiduatedMatrix p width N)
    (hmat : workContents s (field p .matrix) = M.flatMap rectangleRowCells)
    (hsecond : workContents s (field p .second) = N.flatMap rectangleRowCells)
    (hwidth : (workContents s (field p .width)).length = width)
    (hmiddle : (workContents s (field p .middle)).length = N.length)
    (hheight : (workContents s (field p .height)).length = M.length)
    (hmatB : (workContents s (field p .matrix)).length ≤ bound)
    (hsecondB : (workContents s (field p .second)).length ≤ bound)
    (hwB : width ≤ bound) (hmB : N.length ≤ bound) (hhB : M.length ≤ bound)
    (hrowB : (workContents s outputRowIndex).length ≤ bound)
    (hdotB : (workContents s dotIndex).length ≤ bound)
    (hcolB : (workContents s outputColIndex).length ≤ bound) :
    let out := composeBlock (makeScalarTable p hp) width M N
    ∃ t n, Program.Executes (computeComposeBank p (makeScalarTable p hp)) s t n ∧
      t.1.ok = true ∧ t.2 reverseOutput =
        (out.flatMap (fun r => (matrixNumerals r).flatMap TimeModelSpec.unary)).reverse ++ s.2 reverseOutput ∧
      (workContents t outputRowIndex).length = M.length ∧
      (workContents t dotIndex).length ≤ bound ∧ (workContents t outputColIndex).length ≤ bound ∧
      (∀ r : Register m, r ≠ .inr outputRowIndex → r ≠ .inr dotIndex →
        r ≠ .inr outputColIndex → r ≠ reverseOutput → t.2 r = s.2 r) ∧
      n ≤ emitRowsBound (emitColsBound (composeColBound m bound) bound) bound := by
  dsimp only
  let T := makeScalarTable p hp
  let out := composeBlock T width M N
  let words := out.map (fun r => (matrixNumerals r).flatMap TimeModelSpec.unary)
  let rowCost := emitColsBound (composeColBound m bound) bound
  have hlen : words.length = M.length := by simp [words, out, composeBlock]
  have hstep (k : Nat) (hk : k < words.length) (d : State m) (ho : d.1.ok = true)
      (hr : (workContents d outputRowIndex).length = k) (hf : OutputBankFrame s d)
      (hdi : (workContents d dotIndex).length ≤ bound) (hdc : (workContents d outputColIndex).length ≤ bound) :
      ∃ e c, Program.Executes (composeRowCode p T) d e c ∧ e.1.ok = true ∧
        e.2 reverseOutput = (words[k]).reverse ++ d.2 reverseOutput ∧
        (workContents e dotIndex).length ≤ bound ∧ (workContents e outputColIndex).length ≤ bound ∧
        (∀ r : Register m, r ≠ .inr dotIndex → r ≠ .inr outputColIndex →
          r ≠ reverseOutput → e.2 r = d.2 r) ∧ c ≤ rowCost := by
    have hi : k < M.length := hk.trans_eq hlen
    have hmat' := hf.field (p := p) .matrix
    have hsecond' := hf.field (p := p) .second
    have hw := hf.field (p := p) .width
    have hm := hf.field (p := p) .middle
    have hs := hf.scratch (k := .innerCount) (by decide) (by decide) (by decide) (by decide)
    have hc := hf.scratch (k := .colCount) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨e, n, he, heo, hew, hec, hei, hef, hcost⟩ := composeRow_executes hp hpm M N width k
      bound hi d ho (hf.seekEmpty hseek) (hs.trans hsnap) (hc.trans hcols) hM hN
      (hmat'.trans hmat) (hsecond'.trans hsecond) ((congrArg List.length hw).trans hwidth)
      ((congrArg List.length hm).trans hmiddle) hr ((congrArg List.length hmat').trans_le hmatB)
      ((congrArg List.length hsecond').trans_le hsecondB) hwB hmB (hi.le.trans hhB) hdi hdc
    exact ⟨e, n, he, heo, by simpa only [words, List.getElem_map] using hew,
      hei, hec.trans_le hwB, hef, hcost⟩
  obtain ⟨t, n, hr, ho, hwords, hrow, hinner, hcol, hf, hcost⟩ :=
    emitRows_executes (p := p) (composeRowCode p T) words rowCost bound s hok
      (hheight.trans hlen.symm) (hlen.trans_le hhB) hrowB hdotB hcolB hrows hseek.2.1 hstep
  rw [hlen] at hrow
  exact ⟨t, n, hr, ho, hwords, hrow, hinner, hcol, hf, hcost⟩

private structure BankReaderRun {m : Nat} {α : Type}
    (keys : List Nat) (present : Nat → Bool) (parse : Nat → Reader α)
    (store : Nat → α → State m → Prop) (s t : State m) : Prop where
  ok : t.1.ok = (s.1.ok && (readBy parse (keys.filter present) (s.2 input)).isSome)
  decode : ∀ as rest, readBy parse (keys.filter present) (s.2 input) = some (as, rest) →
    s.1.ok = true → t.2 input = rest ∧
      List.Forall₂ (fun p a => store p a t) (keys.filter present) as
  frame : ∀ q a, q ∉ keys.filter present → store q a s → store q a t

/-- Traverse the supported prime keys and read one payload per present bank.
Earlier payloads survive later bank operations and absent banks are skipped. -/
private theorem bankSequence_reader_exec {m : Nat} {α : Type} (keys : List Nat) (hkeys : keys.Nodup)
    (body : Nat → Code m) (present : Nat → Bool) (parse : Nat → Reader α)
    (store : Nat → α → State m → Prop) (inv : State m → Prop) (cost : Nat)
    (present_iff : ∀ p ∈ keys, ∀ s, inv s →
      (present p = true ↔ workContents s (field p .present) ≠ []))
    (invPeek : ∀ p s, inv s → inv (peekPresence p s))
    (storePeek : ∀ p q a s, store q a s → store q a (peekPresence p s))
    (step : ∀ p ∈ keys, ∀ s, inv s → s.1.ok = true →
      ∃ t k, Program.Executes (body p) s t k ∧ k ≤ cost ∧ inv t ∧
        t.1.ok = (parse p (s.2 input)).isSome ∧
        (∀ a rest, parse p (s.2 input) = some (a, rest) →
          t.2 input = rest ∧ store p a t) ∧
        (∀ q a, q ≠ p → store q a s → store q a t))
    (s : State m) (hs : inv s) :
    ∃ t k, Program.Executes (sequence (keys.map fun p => ifPresent p (body p))) s t k ∧
      k ≤ (cost + 3) * keys.length + 1 ∧ inv t ∧ BankReaderRun keys present parse store s t := by
  induction keys generalizing s with
  | nil =>
    refine ⟨s, 1, .atom _ _, by simp, hs, ⟨by simp [readBy], ?_, ?_⟩⟩
    · intro as rest hread _
      simp [readBy] at hread
      obtain ⟨rfl, rfl⟩ := hread
      exact ⟨rfl, .nil⟩
    · intro q a _ h
      exact h
  | cons p ps ih =>
    obtain ⟨hps, hnodup⟩ := List.nodup_cons.mp hkeys
    let u := peekPresence p s
    have hUi : inv u := invPeek p s hs
    have hUok : u.1.ok = s.1.ok := rfl
    have hUin : u.2 input = s.2 input := rfl
    have next := ih hnodup (fun q h => present_iff q (List.mem_cons_of_mem _ h))
      (fun q h => step q (List.mem_cons_of_mem _ h))
    by_cases hPresent : present p = true
    · have hfilter : (p :: ps).filter present = p :: ps.filter present := by simp [hPresent]
      by_cases hok : s.1.ok = true
      · obtain ⟨d, j, hd, hj, hdi, hdok, hdread, hdframe⟩ :=
          step p (List.mem_cons_self) u hUi hok
        have hfirst := ifPresent_active_runs p (body p) hok ((present_iff p List.mem_cons_self s hs).mp hPresent) hd
        obtain ⟨t, k, ht, hk, hti, hr⟩ := next d hdi
        refine ⟨t, (1 + (j + 1)) + k, .seq hfirst ht, ?_, hti, ⟨?_, ?_, ?_⟩⟩
        · rw [List.length_cons, Nat.mul_succ]
          omega
        · rw [hfilter, hr.ok, hdok, hUin, hok]
          cases hread : parse p (s.2 input) with
          | none => simp [readBy, hread]
          | some v =>
            obtain ⟨a, rest⟩ := v
            have hrest := (hdread a rest (hUin ▸ hread)).1
            cases hnext : readBy parse (ps.filter present) rest <;>
              simp [readBy, hread, hrest, hnext]
        · intro vs rest hread _
          rw [hfilter] at hread ⊢
          cases hfirstRead : parse p (s.2 input) with
          | none => simp [readBy, hfirstRead] at hread
          | some v =>
            obtain ⟨a, nextWord⟩ := v
            have hread' : parse p (u.2 input) = some (a, nextWord) := hUin ▸ hfirstRead
            obtain ⟨hdin, hds⟩ := hdread a nextWord hread'
            have hdtrue : d.1.ok = true := by rw [hdok, hread']; rfl
            cases htail : readBy parse (ps.filter present) nextWord with
            | none => simp [readBy, hfirstRead, htail] at hread
            | some v =>
              obtain ⟨as, tail⟩ := v
              simp [readBy, hfirstRead, htail] at hread
              obtain ⟨rfl, rfl⟩ := hread
              obtain ⟨htin, htstore⟩ := hr.decode as tail (hdin ▸ htail) hdtrue
              have hnot : p ∉ ps.filter present := fun h => hps (List.mem_filter.mp h).1
              exact ⟨htin, .cons (hr.frame p a hnot hds) htstore⟩
        · intro q a hq ha
          rw [hfilter] at hq
          exact hr.frame q a (fun h => hq (List.mem_cons_of_mem _ h))
            (hdframe q a (fun h => hq (h ▸ List.mem_cons_self)) (storePeek p q a s ha))
      · have hok' := Bool.eq_false_of_not_eq_true hok
        have hskip := ifPresent_skip_runs p (body p) s (.inl hok')
        obtain ⟨t, k, ht, hk, hti, hr⟩ := next u hUi
        refine ⟨t, 3 + k, .seq hskip ht, ?_, hti, ⟨?_, ?_, ?_⟩⟩
        · rw [List.length_cons, Nat.mul_succ]
          omega
        · simp [hr.ok, hUok, hok']
        · simp [hok']
        · intro q a hq ha
          rw [hfilter] at hq
          exact hr.frame q a (fun h => hq (List.mem_cons_of_mem _ h)) (storePeek p q a s ha)
    · have hn : present p = false := Bool.eq_false_of_not_eq_true hPresent
      have hfilter : (p :: ps).filter present = ps.filter present := by simp [hn]
      have hnil : workContents s (field p .present) = [] :=
        Classical.not_not.mp (fun h => hPresent ((present_iff p List.mem_cons_self s hs).mpr h))
      have hskip := ifPresent_skip_runs p (body p) s (.inr hnil)
      obtain ⟨t, k, ht, hk, hti, hr⟩ := next u hUi
      refine ⟨t, 3 + k, .seq hskip ht, ?_, hti, ⟨?_, ?_, ?_⟩⟩
      · rw [List.length_cons, Nat.mul_succ]
        omega
      · simpa only [hfilter, hUok, hUin] using hr.ok
      · simpa only [hfilter, hUok, hUin] using hr.decode
      · intro q a hq ha
        rw [hfilter] at hq
        exact hr.frame q a hq (storePeek p q a s ha)

private theorem banks_reader_exec {m : Nat} {α : Type} {body : Nat → Code m}
    {present : Nat → Bool} {parse : Nat → Reader α} {store : Nat → α → State m → Prop}
    {inv : State m → Prop} {cost : Nat}
    (present_iff : ∀ p ∈ allowedPrimes m, ∀ s, inv s →
      (present p = true ↔ workContents s (field p .present) ≠ []))
    (invPeek : ∀ p s, inv s → inv (peekPresence p s))
    (storePeek : ∀ p q a s, store q a s → store q a (peekPresence p s))
    (step : ∀ p ∈ allowedPrimes m, ∀ s, inv s → s.1.ok = true →
      ∃ t k, Program.Executes (body p) s t k ∧ k ≤ cost ∧ inv t ∧
        t.1.ok = (parse p (s.2 input)).isSome ∧
        (∀ a rest, parse p (s.2 input) = some (a, rest) →
          t.2 input = rest ∧ store p a t) ∧
        (∀ q a, q ≠ p → store q a s → store q a t))
    (s : State m) (hs : inv s) :
    ∃ t k, Program.Executes (banks m body) s t k ∧
      k ≤ (cost + 3) * (allowedPrimes m).length + 1 ∧
      inv t ∧ BankReaderRun (allowedPrimes m) present parse store s t :=
  bankSequence_reader_exec (allowedPrimes m)
    (by unfold allowedPrimes; exact List.Nodup.filter _ List.nodup_range)
    body present parse store inv cost present_iff invPeek storePeek step s hs

private theorem field_ne_stack {m p q : Nat} {x y : FieldStack} (h : x ≠ y) :
    (field (m := m) p x) ≠ field q y := by
  intro e
  exact h (congrArg Prod.snd (Sum.inr.inj e))

private theorem field_ne_prime {m p q : Nat} {x y : FieldStack}
    (hp : p ∈ allowedPrimes m) (hq : q ∈ allowedPrimes m) (hne : p ≠ q) :
    (field (m := m) p x) ≠ field q y := by
  intro h
  have hc : (cell (m := m) p : Nat) = cell (m := m) q :=
    congrArg (fun z : Cell m × FieldStack => z.1.val) (Sum.inr.inj h)
  have hp' : p < m + 7 := by have := (allowedPrime_spec.mp hp).1; omega
  have hq' : q < m + 7 := by have := (allowedPrime_spec.mp hq).1; omega
  exact hne (by simpa [cell, Nat.mod_eq_of_lt hp', Nat.mod_eq_of_lt hq'] using hc)

/-- Read unary dimensions in the exact encoded prime order and retain the
other field banks for the next phase. Unsuccessful records leave the state rejected. -/
private theorem readDimensionBanks_runs (m : Nat) (target : FieldStack)
    (hTarget : target ≠ .present) (shape : Shape)
    (horder : (allowedPrimes m).filter (fun p => (shape.map Prod.fst).contains p) = shape.map Prod.fst)
    (B : Nat) (s : State m)
    (hin : (s.2 input).length ≤ B)
    (hsize : ∀ p ∈ allowedPrimes m, (workContents s (field p target)).length ≤ B)
    (hmark : ∀ p ∈ allowedPrimes m,
      (shape.map Prod.fst).contains p = true ↔ workContents s (field p .present) ≠ []) :
    ∃ t k, Program.Executes (banks m (fun p => readCount (field p target))) s t k ∧
      k ≤ (6 * B + 10) * (allowedPrimes m).length + 1 ∧
      (t.2 input).length ≤ B ∧
      (∀ p ∈ allowedPrimes m, (workContents t (field p target)).length ≤ B) ∧
      t.1.tag = s.1.tag ∧
      (∀ k, k ≠ input →
        (∀ p ∈ allowedPrimes m, k ≠ .inr (field p target)) → t.2 k = s.2 k) ∧
      t.1.ok = (s.1.ok && (readDimensions shape (s.2 input)).isSome) ∧
      (∀ dims rest, readDimensions shape (s.2 input) = some (dims, rest) → s.1.ok = true →
        t.2 input = rest ∧
        List.Forall₂ (fun r a =>
          workContents t (field r.1 target) = List.replicate a 0) shape dims) := by
  let present := fun p => (shape.map Prod.fst).contains p
  let store := fun p a (t : State m) =>
    p ∈ allowedPrimes m ∧ workContents t (field p target) = List.replicate a 0
  let inv := fun t : State m => (t.2 input).length ≤ B ∧
    (∀ p ∈ allowedPrimes m, (workContents t (field p target)).length ≤ B) ∧
    t.1.tag = s.1.tag ∧
    ∀ k, k ≠ input → (∀ p ∈ allowedPrimes m, k ≠ .inr (field p target)) → t.2 k = s.2 k
  have hkey (p : Nat) : (.inr (field p .present) : Register m) ≠ input := by simp
  have present_iff (p : Nat) (hp : p ∈ allowedPrimes m) (u : State m) (hu : inv u) :
      present p = true ↔ workContents u (field p .present) ≠ [] := by
    change _ ↔ u.2 (.inr (field p .present)) ≠ []
    rw [hu.2.2.2 _ (hkey p) (fun q _ => Sum.inr_injective.ne (field_ne_stack hTarget.symm))]
    exact hmark p hp
  have step (p : Nat) (hp : p ∈ allowedPrimes m) (u : State m)
      (hu : inv u) (hok : u.1.ok = true) :
      ∃ t k, Program.Executes (readCount (field p target)) u t k ∧ k ≤ 6 * B + 7 ∧ inv t ∧
        t.1.ok = (TimeModelSpec.readUnary (u.2 input)).isSome ∧
        (∀ a rest, TimeModelSpec.readUnary (u.2 input) = some (a, rest) →
          t.2 input = rest ∧ store p a t) ∧
        (∀ q a, q ≠ p → store q a u → store q a t) := by
    obtain ⟨t, k, hr, hk, hlen, htok, hgood, hframe⟩ := readCount_onWord (field p target) u
    have huc : (u.2 (.inr (field p target))).length ≤ B := hu.2.1 p hp
    have hui := hu.1
    have htTag : t.1.tag = u.1.tag := by
      apply hr.control_eq
      simp [readCount, clearWork, Program.clearStack, sequence, getBit, require, pass,
        tick, pushWork, reject, set, Program.KeepsControl, Instruction.KeepsControl]
    have hother (q : Nat) (hq : q ∈ allowedPrimes m) (hqp : q ≠ p) :
        workContents t (field q target) = workContents u (field q target) :=
      hframe _ (by simp) (Sum.inr_injective.ne (field_ne_prime hq hp hqp))
    refine ⟨t, k, hr, by omega, ⟨by omega, ?_, htTag.trans hu.2.2.1, ?_⟩, ?_, ?_, ?_⟩
    · intro q hq
      by_cases hqp : q = p
      · subst q
        change (t.2 (.inr (field p target))).length ≤ B
        omega
      · rw [hother q hq hqp]
        exact hu.2.1 q hq
    · intro j hj hno
      rw [hframe j hj (hno p hp)]
      exact hu.2.2.2 j hj hno
    · simpa [hok] using htok
    · intro a rest hread
      rw [hgood a rest hread]
      refine ⟨?_, hp, ?_⟩
      · simp [Function.update_of_ne]
      · simp [workContents]
    · intro q a hqp hq
      exact ⟨hq.1, (hother q hq.1 hqp).trans hq.2⟩
  obtain ⟨t, k, hr, hc, ht, hrun⟩ := banks_reader_exec (cost := 6 * B + 7)
    present_iff (fun _ _ h => h) (fun _ _ _ _ h => h) step s ⟨hin, hsize, rfl, fun _ _ _ => rfl⟩
  have parse_shape (w : Word) :
      readBy (fun _ => TimeModelSpec.readUnary) ((allowedPrimes m).filter present) w =
        readDimensions shape w := by
    change (allowedPrimes m).filter present = shape.map Prod.fst at horder
    rw [horder, readBy_const, List.length_map]
    rfl
  have htc : k ≤ (6 * B + 10) * (allowedPrimes m).length + 1 := hc
  refine ⟨t, k, hr, htc, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, ?_, ?_⟩
  · simpa only [parse_shape] using hrun.ok
  · intro dims rest hread hsok
    obtain ⟨hrest, hstore⟩ := hrun.decode dims rest ((parse_shape _).trans hread) hsok
    change List.Forall₂ (fun p a => store p a t) ((allowedPrimes m).filter present) dims at hstore
    rw [horder] at hstore
    have hstore' := List.forall₂_map_left_iff.mp hstore
    exact ⟨hrest, hstore'.imp (fun _ _ h => h.2)⟩

private theorem readScalar_lt {p n : Nat} {w rest : Word}
    (h : readScalar p w = some (n, rest)) : n < p := by
  cases hu : TimeModelSpec.readUnary w with
  | none => simp [readScalar, hu] at h
  | some v =>
    obtain ⟨a, r⟩ := v
    by_cases ha : a < p
    · simp [readScalar, hu, ha] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ha
    · simp [readScalar, hu, ha] at h

private theorem countedReader_shape {α : Type} (parse : Reader α) (P : α → Prop)
    (hparse : ∀ {w a rest}, parse w = some (a, rest) → P a)
    {n : Nat} {w rest : Word} {as : List α}
    (h : TimeModelSpec.readList parse n w = some (as, rest)) :
    as.length = n ∧ ∀ a ∈ as, P a := by
  induction n generalizing w as rest with
  | zero =>
    simp [TimeModelSpec.readList] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    cases ha : parse w with
    | none => simp [TimeModelSpec.readList, ha] at h
    | some v =>
      obtain ⟨a, mid⟩ := v
      cases hb : TimeModelSpec.readList parse n mid with
      | none => simp [TimeModelSpec.readList, ha, hb] at h
      | some v =>
        obtain ⟨bs, tail⟩ := v
        simp [TimeModelSpec.readList, ha, hb] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl, hp⟩ := ih hb
        simpa [hl, hparse ha] using hp

private theorem readScalars_shape {p n : Nat} {w rest : Word} {xs : List Nat}
    (h : TimeModelSpec.readList (readScalar p) n w = some (xs, rest)) :
    xs.length = n ∧ ∀ a ∈ xs, a < p :=
  countedReader_shape (readScalar p) (· < p) readScalar_lt h

private theorem rectangleRows_shape {p h k : Nat} {w rest : Word} {rows : List MatrixRow}
    (hr : TimeModelSpec.readList (rectangleRowReader p k) h w = some (rows, rest)) :
    rows.length = h ∧ ∀ r ∈ rows, r.constant < p ∧
      r.coefficient.length = k ∧ ∀ a ∈ r.coefficient, a < p := by
  apply countedReader_shape (rectangleRowReader p k)
    (fun r => r.constant < p ∧ r.coefficient.length = k ∧ ∀ a ∈ r.coefficient, a < p) _ hr
  intro w r rest h
  cases hc : readScalar p w with
  | none => simp [rectangleRowReader, hc] at h
  | some v =>
    obtain ⟨c, mid⟩ := v
    cases hs : TimeModelSpec.readList (readScalar p) k mid with
    | none => simp [rectangleRowReader, hc, hs] at h
    | some v =>
      obtain ⟨xs, tail⟩ := v
      simp [rectangleRowReader, hc, hs] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨readScalar_lt hc, readScalars_shape hs⟩

private def payloadScratch : List Scratch := [.rowCount, .colCount, .twins, .cursor]

private structure PayloadBounds {m : Nat} (target : FieldStack) (B cap : Nat)
    (s : State m) : Prop where
  inputLen : (s.2 input).length ≤ B
  scratchLen : ∀ r ∈ payloadScratch, (workContents s (scratch r)).length ≤ B
  fieldLen : ∀ p ∈ allowedPrimes m, (workContents s (field p target)).length ≤ cap

private def PayloadFrame {m : Nat} (target : FieldStack) (s t : State m) : Prop :=
  ∀ k, k ≠ input → (∀ p ∈ allowedPrimes m, k ≠ .inr (field p target)) →
    (∀ r ∈ payloadScratch, k ≠ .inr (scratch r)) → t.2 k = s.2 k

private structure PayloadStep {m : Nat} {α : Type} (p : Nat) (target : FieldStack)
    (B cap : Nat) (parse : Reader α) (encode : α → List (Cell m)) (s t : State m) : Prop where
  inputLen : (t.2 input).length ≤ B
  scratchLen : ∀ r ∈ payloadScratch, (workContents t (scratch r)).length ≤ B
  fieldLen : (workContents t (field p target)).length ≤ cap
  tag : t.1.tag = s.1.tag
  frame : ∀ k, k ≠ input → k ≠ .inr (field p target) →
    (∀ r ∈ payloadScratch, k ≠ .inr (scratch r)) → t.2 k = s.2 k
  ok : t.1.ok = (s.1.ok && (parse (s.2 input)).isSome)
  decode : ∀ a rest, parse (s.2 input) = some (a, rest) → s.1.ok = true →
    t.2 input = rest ∧ workContents t (field p target) = encode a

private theorem payloadBanks_runs {m : Nat} {α : Type} (target : FieldStack)
    (hTarget : target ≠ .present) (shape : Shape)
    (horder : (allowedPrimes m).filter (fun p => (shape.map Prod.fst).contains p) = shape.map Prod.fst)
    (body : Nat → Code m) (parse : Nat → Reader α)
    (encode : Nat → α → List (Cell m)) (B cap T : Nat) (s : State m)
    (hb : PayloadBounds target B cap s)
    (hmark : ∀ p ∈ allowedPrimes m,
      (shape.map Prod.fst).contains p = true ↔ workContents s (field p .present) ≠ [])
    (bodyRun : ∀ p ∈ allowedPrimes m, ∀ u, PayloadBounds target B cap u →
      PayloadFrame target s u → u.1.ok = true →
      ∃ t k, Program.Executes (body p) u t k ∧ k ≤ T ∧
        PayloadStep p target B cap (parse p) (encode p) u t) :
    ∃ t k, Program.Executes (banks m body) s t k ∧
      k ≤ (T + 3) * (allowedPrimes m).length + 1 ∧
      PayloadBounds target B cap t ∧ PayloadFrame target s t ∧ t.1.tag = s.1.tag ∧
      t.1.ok = (s.1.ok && (readBy parse (shape.map Prod.fst) (s.2 input)).isSome) ∧
      (∀ as rest, readBy parse (shape.map Prod.fst) (s.2 input) = some (as, rest) →
        s.1.ok = true → t.2 input = rest ∧
        List.Forall₂ (fun r a => workContents t (field r.1 target) = encode r.1 a) shape as) := by
  let present := fun p => (shape.map Prod.fst).contains p
  let store := fun p a (t : State m) =>
    p ∈ allowedPrimes m ∧ workContents t (field p target) = encode p a
  let inv := fun t : State m =>
    PayloadBounds target B cap t ∧ PayloadFrame target s t ∧ t.1.tag = s.1.tag
  have present_iff (p : Nat) (hp : p ∈ allowedPrimes m) (t : State m) (ht : inv t) :
      present p = true ↔ workContents t (field p .present) ≠ [] := by
    change _ ↔ t.2 (.inr (field p .present)) ≠ []
    rw [ht.2.1 _ (by simp) (fun q _ => Sum.inr_injective.ne (field_ne_stack hTarget.symm)) (by
      intro r _
      simp [field, scratch])]
    exact hmark p hp
  have step (p : Nat) (hp : p ∈ allowedPrimes m) (u : State m)
      (hu : inv u) (hok : u.1.ok = true) :
      ∃ t k, Program.Executes (body p) u t k ∧ k ≤ T ∧ inv t ∧
        t.1.ok = (parse p (u.2 input)).isSome ∧
        (∀ a rest, parse p (u.2 input) = some (a, rest) → t.2 input = rest ∧ store p a t) ∧
        (∀ q a, q ≠ p → store q a u → store q a t) := by
    obtain ⟨t, k, hr, hk, he⟩ := bodyRun p hp u hu.1 hu.2.1 hok
    have hother (q : Nat) (hq : q ∈ allowedPrimes m) (hqp : q ≠ p) :
        workContents t (field q target) = workContents u (field q target) :=
      he.frame _ (by simp) (Sum.inr_injective.ne (field_ne_prime hq hp hqp)) (by
        intro r _
        simp [field, scratch])
    refine ⟨t, k, hr, hk, ⟨⟨he.inputLen, he.scratchLen, ?_⟩, ?_, he.tag.trans hu.2.2⟩,
      by simpa [hok] using he.ok, ?_, ?_⟩
    · intro q hq
      by_cases hqp : q = p
      · subst q
        exact he.fieldLen
      · rw [hother q hq hqp]
        exact hu.1.fieldLen q hq
    · intro x hi hno hScratch
      exact (he.frame x hi (hno p hp) hScratch).trans (hu.2.1 x hi hno hScratch)
    · intro a rest hd
      obtain ⟨hi, heq⟩ := he.decode a rest hd hok
      exact ⟨hi, hp, heq⟩
    · intro q a hqp hq
      exact ⟨hq.1, (hother q hq.1 hqp).trans hq.2⟩
  obtain ⟨t, k, hr, hk, ht, he⟩ := banks_reader_exec present_iff
    (fun _ _ h => ⟨⟨h.1.inputLen, h.1.scratchLen, h.1.fieldLen⟩, h.2.1, h.2.2⟩)
    (fun _ _ _ _ h => h) step s ⟨hb, fun _ _ _ _ => rfl, rfl⟩
  change (allowedPrimes m).filter present = shape.map Prod.fst at horder
  refine ⟨t, k, hr, hk, ht.1, ht.2.1, ht.2.2, ?_, ?_⟩
  · simpa only [horder] using he.ok
  · intro as rest hd hok
    have hd' : readBy parse ((allowedPrimes m).filter present) (s.2 input) = some (as, rest) := by
      rwa [horder]
    obtain ⟨hi, hs⟩ := he.decode as rest hd' hok
    rw [horder] at hs
    exact ⟨hi, (List.forall₂_map_left_iff.mp hs).imp (fun _ _ h => h.2)⟩

private theorem payloadFrame_dimension {m p : Nat} {target kind : FieldStack}
    {s t : State m} (h : PayloadFrame target s t) (hne : kind ≠ target) :
    workContents t (field p kind) = workContents s (field p kind) :=
  h _ (by simp) (fun _ _ => Sum.inr_injective.ne (field_ne_stack hne)) (by
    intro r _
    simp [field, scratch])

private def rectangleBankCost (B cap : Nat) : Nat :=
  (3 * cap + 2) + (17 * B + 9) +
    (((4 * B + 27) * B + 10 * B + 30) * B + 5) +
    (19 * ((B + 1) * B) + 6 * B + 16) + 1

private theorem readRectangleBank_runs {m : Nat} (p : Nat) (hp : p ∈ allowedPrimes m)
    (heightKind widthKind target : FieldStack)
    (hhw : heightKind ≠ widthKind) (hht : heightKind ≠ target) (hwt : widthKind ≠ target)
    (B cap : Nat) (hcap : (B + 1) * B ≤ cap) (s : State m)
    (hb : PayloadBounds target B cap s)
    (hH : (workContents s (field p heightKind)).length ≤ B)
    (hW : (workContents s (field p widthKind)).length ≤ B) :
    let H := (workContents s (field p heightKind)).length
    let W := (workContents s (field p widthKind)).length
    ∃ t k, Program.Executes (readRectangleBank p heightKind widthKind target) s t k ∧
      k ≤ rectangleBankCost B cap ∧
      PayloadStep p target B cap
        (TimeModelSpec.readList (rectangleRowReader p W) H)
        (·.flatMap rectangleRowCells) s t := by
  dsimp only
  let h := field (m := m) p heightKind
  let w := field (m := m) p widthKind
  let dst := field (m := m) p target
  let u := clearedWork dst s
  have hclear := clearWork_executes dst s
  have huin : u.2 input = s.2 input := clearedWork_input dst s
  have huh : workContents u h = workContents s h := clearedWork_work (field_ne_stack hht) s
  have huw : workContents u w = workContents s w := clearedWork_work (field_ne_stack hwt) s
  have hud : workContents u dst = [] := by simp [u, clearedWork, workContents]
  have hs (r : Scratch) : workContents u (scratch r) = workContents s (scratch r) :=
    clearedWork_work field_ne_scratch.symm s
  have hprime : p ≤ m + 7 := by have := (allowedPrime_spec.mp hp).1; omega
  obtain ⟨t, j, ht, hj, htH, htW, htr, htc, htt, htcur, he⟩ :=
    readRectangle_runs p hprime h w dst field_ne_scratch field_ne_scratch field_ne_scratch
      field_ne_scratch field_ne_scratch field_ne_scratch field_ne_scratch field_ne_scratch
      field_ne_scratch field_ne_scratch field_ne_scratch field_ne_scratch
      (field_ne_stack hwt) (field_ne_stack hht) (field_ne_stack hhw) B u
      (by simpa [huin] using hb.inputLen) (by rw [hs]; exact hb.scratchLen _ (by simp [payloadScratch]))
  rw [huh, huw] at he
  refine ⟨t, (3 * (workContents s dst).length + 2) + j, .seq hclear ht, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hlen := hb.fieldLen p hp
    have hrow := hb.scratchLen .rowCount (by simp [payloadScratch])
    have htwins := hb.scratchLen .twins (by simp [payloadScratch])
    have hcursor := hb.scratchLen .cursor (by simp [payloadScratch])
    change (workContents s dst).length ≤ cap at hlen
    change (workContents s h).length ≤ B at hH
    have h₁ : ((4 * B + 27) * (workContents s w).length + 10 * B + 30) *
        (workContents s h).length ≤ (((4 * B + 27) * B + 10 * B + 30) * B) := by
      gcongr
    have h₂ : ((workContents s w).length + 1) * (workContents s h).length ≤ (B + 1) * B := by
      gcongr
    simp only [copyCost, huh, huw, hs, hud, List.length_nil, Nat.zero_add] at hj
    dsimp only [rectangleBankCost]
    omega
  · have hi := he.inputLength
    rw [huin] at hi
    exact hi.trans hb.inputLen
  · intro r hr
    simp [payloadScratch] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [htr]
    · exact htc
    · simp [htt]
    · simp [htcur]
  · have hd := he.dstLength
    rw [hud, List.length_nil, Nat.zero_add] at hd
    have hs : ((workContents s w).length + 1) * (workContents s h).length ≤ (B + 1) * B := by
      gcongr
    exact hd.trans (hs.trans hcap)
  · change t.1.tag = u.1.tag
    apply ht.control_eq
    simp [readRectangle, storeScalar, readSmall, repeatCount, restoreOrder, copyWork,
      clearWork, moveWork, Program.clearStack, Program.transferStack, peekWork, drop, popWork,
      pushWork, sequence, getBit, require, pass, reject, test, set, Program.KeepsControl,
      Instruction.KeepsControl]
  · intro x hxi hxd hxs
    change x ≠ .inr dst at hxd
    by_cases hxh : x = .inr h
    · subst x
      exact htH.trans huh
    by_cases hxw : x = .inr w
    · subst x
      exact htW.trans huw
    have hframe : t.2 x = u.2 x := by
      apply ht.untouched
      simp [readRectangle, storeScalar, readSmall, repeatCount, restoreOrder, copyWork,
        clearWork, moveWork, Program.clearStack, Program.transferStack, peekWork, drop, popWork,
        pushWork, sequence, getBit, require, pass, reject, test, set, Program.registers,
        Instruction.registers, hxi, hxd, hxh, hxw,
        hxs .rowCount (by simp [payloadScratch]), hxs .colCount (by simp [payloadScratch]),
        hxs .cursor (by simp [payloadScratch]), hxs .twins (by simp [payloadScratch])]
    exact hframe.trans (Function.update_of_ne hxd _ _)
  · simpa only [huin, show u.1.ok = s.1.ok from rfl] using he.ok
  · intro a rest hd hok
    obtain ⟨hi, hs⟩ := he.decode a rest (huin ▸ hd) hok
    exact ⟨hi, by simpa only [hud, List.reverse_nil, List.nil_append] using hs⟩

/-- Materialize one dense rectangle per present bank, with exact row and
coefficient order and charged scratch reuse on rejected input. -/
private theorem readRectangleBanks_runs (m : Nat) (heightKind widthKind target : FieldStack)
    (hhw : heightKind ≠ widthKind) (hht : heightKind ≠ target) (hwt : widthKind ≠ target)
    (hTarget : target ≠ .present) (shape : Shape)
    (horder : (allowedPrimes m).filter (fun p => (shape.map Prod.fst).contains p) = shape.map Prod.fst)
    (B cap : Nat) (hcap : (B + 1) * B ≤ cap) (s : State m)
    (hb : PayloadBounds target B cap s)
    (hmark : ∀ p ∈ allowedPrimes m,
      (shape.map Prod.fst).contains p = true ↔ workContents s (field p .present) ≠ [])
    (hH : ∀ p ∈ allowedPrimes m, (workContents s (field p heightKind)).length ≤ B)
    (hW : ∀ p ∈ allowedPrimes m, (workContents s (field p widthKind)).length ≤ B) :
    let parse := fun p =>
      TimeModelSpec.readList (rectangleRowReader p (workContents s (field p widthKind)).length)
        (workContents s (field p heightKind)).length
    ∃ t k, Program.Executes (banks m (fun p => readRectangleBank p heightKind widthKind target)) s t k ∧
      k ≤ (rectangleBankCost B cap + 3) * (allowedPrimes m).length + 1 ∧
      PayloadBounds target B cap t ∧ PayloadFrame target s t ∧ t.1.tag = s.1.tag ∧
      t.1.ok = (s.1.ok && (readBy parse (shape.map Prod.fst) (s.2 input)).isSome) ∧
      (∀ rows rest, readBy parse (shape.map Prod.fst) (s.2 input) = some (rows, rest) →
        s.1.ok = true → t.2 input = rest ∧
        List.Forall₂ (fun r block => workContents t (field r.1 target) =
          block.flatMap rectangleRowCells) shape rows) := by
  dsimp only
  apply payloadBanks_runs (α := List MatrixRow) target hTarget shape horder
    (fun p => readRectangleBank p heightKind widthKind target)
    (fun p => TimeModelSpec.readList (rectangleRowReader p (workContents s (field p widthKind)).length)
      (workContents s (field p heightKind)).length) (fun _ xs => xs.flatMap rectangleRowCells)
    B cap (rectangleBankCost B cap) s hb hmark
  intro p hp u hbu hfr _
  have hph := payloadFrame_dimension (p := p) hfr hht
  have hpw := payloadFrame_dimension (p := p) hfr hwt
  obtain ⟨t, k, hr, hk, he⟩ := readRectangleBank_runs p hp heightKind widthKind target hhw hht hwt B cap
    hcap u hbu (by rw [hph]; exact hH p hp) (by rw [hpw]; exact hW p hp)
  rw [hph, hpw] at he
  exact ⟨t, k, hr, hk, he⟩

private def vectorBankCost (B cap : Nat) : Nat :=
  (3 * cap + 2) + (17 * B + 9) + (4 * B + 16) * B + 5 + (22 * B + 16)

private theorem readVectorBank_runs {m : Nat} (p : Nat) (hp : p ∈ allowedPrimes m)
    (widthKind target : FieldStack) (hwt : widthKind ≠ target)
    (B cap : Nat) (hcap : B ≤ cap) (s : State m)
    (hb : PayloadBounds target B cap s)
    (hW : (workContents s (field p widthKind)).length ≤ B) :
    let W := (workContents s (field p widthKind)).length
    ∃ t k, Program.Executes (readVectorBank p widthKind target) s t k ∧
      k ≤ vectorBankCost B cap ∧
      PayloadStep p target B cap (TimeModelSpec.readList (readScalar p) W) (List.map cell) s t := by
  dsimp only
  let w := field (m := m) p widthKind
  let dst := field (m := m) p target
  let u := clearedWork dst s
  have hclear := clearWork_executes dst s
  have huin : u.2 input = s.2 input := clearedWork_input dst s
  have huw : workContents u w = workContents s w := clearedWork_work (field_ne_stack hwt) s
  have hud : workContents u dst = [] := by simp [u, clearedWork, workContents]
  have hs (r : Scratch) : workContents u (scratch r) = workContents s (scratch r) :=
    clearedWork_work field_ne_scratch.symm s
  have hprime : p ≤ m + 7 := by have := (allowedPrime_spec.mp hp).1; omega
  obtain ⟨t, j, ht, hj, htW, htc, htt, htcur, he⟩ :=
    readPlainVector_runs p hprime w dst field_ne_scratch field_ne_scratch field_ne_scratch
      field_ne_scratch field_ne_scratch field_ne_scratch (field_ne_stack hwt) B u
      (by simpa [huin] using hb.inputLen)
  rw [huw] at he
  have hFrame (x : Register m) (hxi : x ≠ input) (hxd : x ≠ .inr dst)
      (hxc : x ≠ .inr (scratch .colCount)) (hxt : x ≠ .inr (scratch .twins))
      (hxcur : x ≠ .inr (scratch .cursor)) : t.2 x = s.2 x := by
    by_cases hxw : x = .inr w
    · subst x
      exact htW.trans huw
    have hframe : t.2 x = u.2 x := by
      apply ht.untouched
      simp [readPlainVector, storeScalar, readSmall, repeatCount, restoreOrder, copyWork,
        clearWork, moveWork, Program.clearStack, Program.transferStack, peekWork, drop, popWork,
        pushWork, sequence, getBit, require, pass, reject, test, set, Program.registers,
        Instruction.registers, hxi, hxd, hxw, hxc, hxt, hxcur]
    exact hframe.trans (Function.update_of_ne hxd _ _)
  refine ⟨t, (3 * (workContents s dst).length + 2) + j, .seq hclear ht, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hlen := hb.fieldLen p hp
    have hcol := hb.scratchLen .colCount (by simp [payloadScratch])
    have htwins := hb.scratchLen .twins (by simp [payloadScratch])
    have hcursor := hb.scratchLen .cursor (by simp [payloadScratch])
    change (workContents s dst).length ≤ cap at hlen
    change (workContents s w).length ≤ B at hW
    have h₁ : (4 * B + 16) * (workContents s w).length ≤ (4 * B + 16) * B :=
      Nat.mul_le_mul_left _ hW
    simp only [copyCost, huw, hs, hud, List.length_nil, Nat.zero_add] at hj
    dsimp only [vectorBankCost]
    omega
  · have hi := he.inputLength
    rw [huin] at hi
    exact hi.trans hb.inputLen
  · intro r hr
    simp [payloadScratch] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have hr := hFrame (.inr (scratch .rowCount)) (by simp)
        (Sum.inr_injective.ne field_ne_scratch.symm) (by simp [scratch])
        (by simp [scratch]) (by simp [scratch])
      change workContents t (scratch .rowCount) = workContents s (scratch .rowCount) at hr
      rw [hr]
      exact hb.scratchLen _ (by simp [payloadScratch])
    · simp [htc]
    · simp [htt]
    · simp [htcur]
  · have hd := he.dstLength
    rw [hud, List.length_nil, Nat.zero_add] at hd
    exact hd.trans (hW.trans hcap)
  · change t.1.tag = u.1.tag
    apply ht.control_eq
    simp [readPlainVector, storeScalar, readSmall, repeatCount, restoreOrder, copyWork,
      clearWork, moveWork, Program.clearStack, Program.transferStack, peekWork, drop, popWork,
      pushWork, sequence, getBit, require, pass, reject, test, set, Program.KeepsControl,
      Instruction.KeepsControl]
  · intro x hi hd hx
    exact hFrame x hi hd (hx _ (by simp [payloadScratch])) (hx _ (by simp [payloadScratch]))
      (hx _ (by simp [payloadScratch]))
  · simpa only [huin, show u.1.ok = s.1.ok from rfl] using he.ok
  · intro a rest hd hok
    obtain ⟨hi, hs⟩ := he.decode a rest (huin ▸ hd) hok
    exact ⟨hi, by simpa only [hud, List.reverse_nil, List.nil_append] using hs⟩

private theorem readVectorBanks_runs (m : Nat) (widthKind target : FieldStack)
    (hwt : widthKind ≠ target) (hTarget : target ≠ .present) (shape : Shape)
    (horder : (allowedPrimes m).filter (fun p => (shape.map Prod.fst).contains p) = shape.map Prod.fst)
    (B cap : Nat) (hcap : B ≤ cap) (s : State m)
    (hb : PayloadBounds target B cap s)
    (hmark : ∀ p ∈ allowedPrimes m,
      (shape.map Prod.fst).contains p = true ↔ workContents s (field p .present) ≠ [])
    (hW : ∀ p ∈ allowedPrimes m, (workContents s (field p widthKind)).length ≤ B) :
    let parse := fun p =>
      TimeModelSpec.readList (readScalar p) (workContents s (field p widthKind)).length
    ∃ t k, Program.Executes (banks m (fun p => readVectorBank p widthKind target)) s t k ∧
      k ≤ (vectorBankCost B cap + 3) * (allowedPrimes m).length + 1 ∧
      PayloadBounds target B cap t ∧ PayloadFrame target s t ∧ t.1.tag = s.1.tag ∧
      t.1.ok = (s.1.ok && (readBy parse (shape.map Prod.fst) (s.2 input)).isSome) ∧
      (∀ xs rest, readBy parse (shape.map Prod.fst) (s.2 input) = some (xs, rest) →
        s.1.ok = true → t.2 input = rest ∧
        List.Forall₂ (fun r block => workContents t (field r.1 target) = block.map cell) shape xs) := by
  dsimp only
  apply payloadBanks_runs target hTarget shape horder _ _ (fun _ => List.map cell)
    B cap (vectorBankCost B cap) s hb hmark
  intro p hp u hbu hfr _
  have hpw := payloadFrame_dimension (p := p) hfr hwt
  obtain ⟨t, k, hr, hk, he⟩ := readVectorBank_runs p hp widthKind target hwt B cap
    hcap u hbu (by rw [hpw]; exact hW p hp)
  rw [hpw] at he
  exact ⟨t, k, hr, hk, he⟩

private theorem readBy_shape_dimensions {α : Type}
    (parse : Nat → Nat → Nat → Reader α) (dimA dimB : Nat → Nat)
    {shape : Shape} {as bs : List Nat}
    (ha : List.Forall₂ (fun r a => dimA r.1 = a) shape as)
    (hb : List.Forall₂ (fun r b => dimB r.1 = b) shape bs) (w : Word) :
    readBy (fun p => parse p (dimA p) (dimB p)) (shape.map Prod.fst) w =
      readBy (fun ((p, _), a, b) => parse p a b) (shape.zip (as.zip bs)) w := by
  induction ha generalizing bs w with
  | nil => cases hb; rfl
  | @cons r a rs as hea hta ih =>
    cases hb with
    | @cons _ b _ bs heb htb =>
      simp only [List.map_cons, List.zip_cons_cons, readBy, hea, heb]
      simp only [ih htb]

private theorem readBy_shape_dimension {α : Type}
    (parse : Nat → Nat → Reader α) (dim : Nat → Nat)
    {shape : Shape} {ns : List Nat}
    (h : List.Forall₂ (fun r n => dim r.1 = n) shape ns) (w : Word) :
    readBy (fun p => parse p (dim p)) (shape.map Prod.fst) w =
      readBy (fun (r, a) => parse r.1 a) (shape.zip ns) w := by
  induction h generalizing w with
  | nil => rfl
  | @cons r a rs as hea _ ih =>
    simp only [List.map_cons, List.zip_cons_cons, readBy, hea, ih]

private theorem readMatrices_bank_lengths (inWidth outHeight : Nat → Nat)
    {shape : Shape} {as bs : List Nat}
    (ha : List.Forall₂ (fun r a => inWidth r.1 = a) shape as)
    (hb : List.Forall₂ (fun r b => outHeight r.1 = b) shape bs) (w : Word) :
    readBy (fun p => TimeModelSpec.readList (rectangleRowReader p (inWidth p)) (outHeight p))
      (shape.map Prod.fst) w = readMatrices shape as bs w :=
  readBy_shape_dimensions (fun p a b => TimeModelSpec.readList (rectangleRowReader p a) b)
    inWidth outHeight ha hb w

private theorem readPoint_bank_lengths (inWidth : Nat → Nat)
    {shape : Shape} {as : List Nat}
    (ha : List.Forall₂ (fun r a => inWidth r.1 = a) shape as) (w : Word) :
    readBy (fun p => TimeModelSpec.readList (readScalar p) (inWidth p)) (shape.map Prod.fst) w =
      readPoint (shape.zipWith (fun (p, _) n => (p, n)) as) w := by
  induction ha generalizing w with
  | nil => rfl
  | @cons r a rs as hr _ ih =>
    rcases r with ⟨p, h⟩
    unfold readPoint at ih ⊢
    simp only [List.map_cons, List.zipWith_cons_cons, readBy, hr, ih]

private def middleReader (tag : Nat) (shape : Shape) : Reader (List Nat) :=
  if tag = 3 then readDimensions shape else fun w => some ([], w)

private def readMatrixInputs (tag : Nat) (shape : Shape) : Reader (List Nat × List Nat × Matrices) :=
  fun w => do
    let (ins, rest) ← readDimensions shape w
    let (mid, rest) ← middleReader tag shape rest
    let (M, tail) ← readMatrices shape (if tag = 3 then mid else ins) (shape.map Prod.snd) rest
    pure ((ins, mid, M), tail)

private def dimensionBanksCost (m B : Nat) : Nat :=
  (6 * B + 10) * (allowedPrimes m).length + 1

private def matrixInputsCost (m B : Nat) : Nat :=
  dimensionBanksCost m B + (dimensionBanksCost m B + 1) +
    ((rectangleBankCost B ((B + 1) * B) + 3) * (allowedPrimes m).length + 1 + 1) + 1

private def DimensionsStored {m : Nat} (kind : FieldStack) (shape : Shape)
    (dims : List Nat) (s : State m) : Prop :=
  List.Forall₂ (fun r a => workContents s (field r.1 kind) = List.replicate a 0) shape dims

private theorem DimensionsStored.lengths {m : Nat} {kind : FieldStack} {shape : Shape}
    {dims : List Nat} {s : State m} (h : DimensionsStored kind shape dims s) :
    List.Forall₂ (fun r a => (workContents s (field r.1 kind)).length = a) shape dims :=
  h.imp (by intro r a hr; simp [hr])

private theorem DimensionsStored.of_frame {m : Nat} {kind : FieldStack} {shape : Shape}
    {dims : List Nat} {s t : State m} (h : DimensionsStored kind shape dims s)
    (frame : ∀ p, workContents t (field p kind) = workContents s (field p kind)) :
    DimensionsStored kind shape dims t := h.imp (fun r _ he => (frame r.1).trans he)

private def DimensionFrame {m : Nat} (kind : FieldStack) (s t : State m) : Prop :=
  ∀ k, k ≠ input → (∀ p ∈ allowedPrimes m, k ≠ .inr (field p kind)) → t.2 k = s.2 k

private theorem DimensionFrame.field {m p : Nat} {kind other : FieldStack} {s t : State m}
    (h : DimensionFrame kind s t) (hne : other ≠ kind) :
    workContents t (field p other) = workContents s (field p other) :=
  h _ (by simp) (fun _ _ => Sum.inr_injective.ne (field_ne_stack hne))

private theorem dimensionFrame_stack_le {m B : Nat} {kind : FieldStack} {s t : State m}
    (hsize : ∀ k, (s.2 k).length ≤ B)
    (hin : (t.2 input).length ≤ B)
    (hfield : ∀ p ∈ allowedPrimes m, (workContents t (field p kind)).length ≤ B)
    (hframe : DimensionFrame kind s t) (k : Register m) : (t.2 k).length ≤ B := by
  by_cases hk : k = input
  · exact hk ▸ hin
  by_cases ht : ∃ p ∈ allowedPrimes m, k = .inr (field p kind)
  · obtain ⟨p, hp, rfl⟩ := ht
    exact hfield p hp
  rw [hframe k hk (fun p hp h => ht ⟨p, hp, h⟩)]
  exact hsize k

private theorem readMiddleBanks_runs (m tag : Nat) (shape : Shape)
    (horder : (allowedPrimes m).filter (fun p => (shape.map Prod.fst).contains p) = shape.map Prod.fst)
    (B : Nat) (s : State m)
    (hb : ∀ k, (s.2 k).length ≤ B)
    (hmark : ∀ p ∈ allowedPrimes m,
      (shape.map Prod.fst).contains p = true ↔ workContents s (field p .present) ≠ []) :
    ∃ t k, (if tag = 3 then
      Program.Executes (banks m (fun p => readCount (field p .middle))) s t k
      else t = s ∧ k = 0) ∧ k ≤ dimensionBanksCost m B ∧
      (∀ k, (t.2 k).length ≤ B) ∧ t.1.tag = s.1.tag ∧ DimensionFrame .middle s t ∧
      t.1.ok = (s.1.ok && (middleReader tag shape (s.2 input)).isSome) ∧
      (∀ dims rest, middleReader tag shape (s.2 input) = some (dims, rest) → s.1.ok = true →
        t.2 input = rest ∧ (tag = 3 → DimensionsStored .middle shape dims t)) := by
  by_cases h : tag = 3
  · obtain ⟨t, k, hr, hk, hi, hf, ht, hframe, ho, hd⟩ :=
      readDimensionBanks_runs m .middle (by decide) shape horder B s (hb _) (fun p _ => hb _) hmark
    refine ⟨t, k, by simpa only [ite_eq_left h] using hr, hk,
      dimensionFrame_stack_le hb hi hf hframe, ht, hframe, ?_, ?_⟩
    · simpa [middleReader, h] using ho
    · intro dims rest hd' hok
      have hh : readDimensions shape (s.2 input) = some (dims, rest) := by
        simpa [middleReader, h] using hd'
      exact ⟨(hd dims rest hh hok).1, fun _ => (hd dims rest hh hok).2⟩
  · refine ⟨s, 0, by simp [h], Nat.zero_le _, hb, rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · simp [middleReader, h]
    · intro dims rest hh _
      simp [middleReader, h] at hh
      exact ⟨hh.2, fun hh => (h hh).elim⟩

private def MatrixInputFrame {m : Nat} (s t : State m) : Prop :=
  ∀ k, k ≠ input → (∀ r ∈ payloadScratch, k ≠ .inr (scratch r)) →
    (∀ p ∈ allowedPrimes m, k ≠ .inr (field p .width) ∧ k ≠ .inr (field p .middle) ∧
      k ≠ .inr (field p .matrix)) → t.2 k = s.2 k

private structure MatrixInputsRun {m : Nat} (tag : Nat) (shape : Shape) (B : Nat)
    (s t : State m) : Prop where
  ok : t.1.ok = (s.1.ok && (readMatrixInputs tag shape (s.2 input)).isSome)
  tagEq : t.1.tag = s.1.tag
  inputLen : (t.2 input).length ≤ B
  scratchLen : ∀ r ∈ payloadScratch, (workContents t (scratch r)).length ≤ B
  stackLen : ∀ k, (t.2 k).length ≤ (B + 1) * B
  frame : MatrixInputFrame s t
  decode : ∀ ins mid M rest, readMatrixInputs tag shape (s.2 input) = some ((ins, mid, M), rest) →
    s.1.ok = true → t.2 input = rest ∧ DimensionsStored .width shape ins t ∧
      (tag = 3 → DimensionsStored .middle shape mid t) ∧
      List.Forall₂ (fun r block => workContents t (field r.1 .matrix) =
        block.flatMap rectangleRowCells) shape M

private theorem matrixInputs_runs (m tag : Nat) (shape : Shape)
    (B : Nat) (s : State m) (htag : s.1.tag.val = tag)
    (hsize : ∀ k, (s.2 k).length ≤ B)
    (hmark : ∀ p ∈ allowedPrimes m,
      (shape.map Prod.fst).contains p = true ↔ workContents s (field p .present) ≠ [])
    (horder : (allowedPrimes m).filter (fun p => (shape.map Prod.fst).contains p) = shape.map Prod.fst)
    (hheights : ∀ r ∈ shape, workContents s (field r.1 .height) = List.replicate r.2 0) :
    ∃ t k, Program.Executes (matrixInputs m) s t k ∧
      k ≤ matrixInputsCost m B ∧ MatrixInputsRun tag shape B s t := by
  let cap := (B + 1) * B
  have hcap : B ≤ cap := Nat.le_mul_of_pos_left B (by omega : 0 < B + 1)
  obtain ⟨d, k, hd, hk, hdi, hdf, hdt, hframeD, hdo, hdecodeD⟩ :=
    readDimensionBanks_runs m .width (by decide) shape horder B s (hsize _)
      (fun _ _ => hsize _) hmark
  have hframeD' : DimensionFrame .width s d := hframeD
  have hsizeD := dimensionFrame_stack_le hsize hdi hdf hframeD'
  have hmarkD (p : Nat) (hp : p ∈ allowedPrimes m) :
      (shape.map Prod.fst).contains p = true ↔ workContents d (field p .present) ≠ [] := by
    rw [hframeD'.field (p := p) (by decide : FieldStack.present ≠ .width)]
    exact hmark p hp
  have htagD : d.1.tag.val = tag := by rw [hdt, htag]
  obtain ⟨e, l, he, hl, hsizeE, het, hframeE, heo, hdecodeE⟩ :=
    readMiddleBanks_runs m tag shape horder B d hsizeD hmarkD
  have hmarkE (p : Nat) (hp : p ∈ allowedPrimes m) :
      (shape.map Prod.fst).contains p = true ↔ workContents e (field p .present) ≠ [] := by
    rw [hframeE.field (p := p) (by decide : FieldStack.present ≠ .middle)]
    exact hmarkD p hp
  have hheightE (r : Nat × Nat) (hr : r ∈ shape) :
      workContents e (field r.1 .height) = List.replicate r.2 0 := by
    rw [hframeE.field (p := r.1) (by decide : FieldStack.height ≠ .middle),
      hframeD'.field (p := r.1) (by decide : FieldStack.height ≠ .width)]
    exact hheights r hr
  have hheightList :
      List.Forall₂ (fun r b => (workContents e (field r.1 .height)).length = b)
        shape (shape.map Prod.snd) := by
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro r hr
    simp [hheightE r hr]
  let kind := if tag = 3 then FieldStack.middle else FieldStack.width
  have hHk : FieldStack.height ≠ kind := by unfold kind; split <;> decide
  have hMk : kind ≠ FieldStack.matrix := by unfold kind; split <;> decide
  obtain ⟨t, n, hr, hn, hb, hf, htt, hto, hdecodeT⟩ :=
    readRectangleBanks_runs m .height kind .matrix hHk (by decide) hMk (by decide)
      shape horder B cap le_rfl e
      ⟨hsizeE _, fun _ _ => hsizeE _, fun _ _ => (hsizeE _).trans hcap⟩
      hmarkE (fun _ _ => hsizeE _) (fun _ _ => hsizeE _)
  let parse := fun p => TimeModelSpec.readList
    (rectangleRowReader p (workContents e (field p kind)).length)
    (workContents e (field p .height)).length
  have hRect : Program.Executes (.ite (fun c => c.tag.val == 3)
      (.seq (banks m (fun p => readCount (field p .middle)))
        (banks m (fun p => readRectangleBank p .height .middle .matrix)))
      (banks m (fun p => readRectangleBank p .height .width .matrix))) d t (l + n + 1) := by
    by_cases h : tag = 3
    · have hm : Program.Executes (banks m (fun p => readCount (field p .middle))) d e l := by
        simpa only [ite_eq_left h] using he
      exact .yes (by simp [htagD, h]) (.seq hm (by simpa [kind, h] using hr))
    · have heq : e = d ∧ l = 0 := by simpa only [ite_eq_right h] using he
      rcases heq with ⟨rfl, rfl⟩
      simpa only [Nat.zero_add] using
        (Program.Executes.no (g := fun c : Control m => c.tag.val == 3)
          (a := .seq (banks m (fun p => readCount (field p .middle)))
            (banks m (fun p => readRectangleBank p .height .middle .matrix)))
          (by simp [htagD, h])
          (show Program.Executes (banks m (fun p => readRectangleBank p .height .width .matrix)) e t n
            from by simpa [kind, h] using hr))
  have hdata (ins mid : List Nat) (rest last : Word) (hsok : s.1.ok = true)
      (hw : readDimensions shape (s.2 input) = some (ins, rest))
      (hm : middleReader tag shape rest = some (mid, last)) :
      e.1.ok = true ∧ e.2 input = last ∧ DimensionsStored .width shape ins e ∧
      (tag = 3 → DimensionsStored .middle shape mid e) ∧
      ∀ w, readBy parse (shape.map Prod.fst) w =
        readMatrices shape (if tag = 3 then mid else ins) (shape.map Prod.snd) w := by
    have hdok : d.1.ok = true := by rw [hdo, hw, hsok]; rfl
    obtain ⟨hdir, hdwidth⟩ := hdecodeD ins rest hw hsok
    have hm' : middleReader tag shape (d.2 input) = some (mid, last) := hdir ▸ hm
    have heok : e.1.ok = true := by rw [heo, hdok, hm']; rfl
    obtain ⟨heir, hmid⟩ := hdecodeE mid last hm' hdok
    have hwidth : DimensionsStored .width shape ins e :=
      DimensionsStored.of_frame hdwidth (fun _ => hframeE.field (by decide))
    refine ⟨heok, heir, hwidth, hmid, ?_⟩
    intro w
    apply readMatrices_bank_lengths _ _ _ hheightList
    by_cases h : tag = 3
    · simpa [kind, h] using (hmid h).lengths
    · simpa [kind, h] using hwidth.lengths
  have hframeT : MatrixInputFrame s t := by
    intro x hxi hxs htargets
    exact (hf x hxi (fun p hp => (htargets p hp).2.2) hxs).trans
      ((hframeE x hxi (fun p hp => (htargets p hp).2.1)).trans
        (hframeD x hxi (fun p hp => (htargets p hp).1)))
  refine ⟨t, k + (l + n + 1), .seq hd hRect, ?_, ⟨?_, ?_, hb.inputLen, hb.scratchLen, ?_, hframeT, ?_⟩⟩
  · change k ≤ dimensionBanksCost m B at hk
    change n ≤ (rectangleBankCost B cap + 3) * (allowedPrimes m).length + 1 at hn
    change _ ≤ dimensionBanksCost m B + (dimensionBanksCost m B + 1) +
      ((rectangleBankCost B cap + 3) * (allowedPrimes m).length + 1 + 1) + 1
    omega
  · by_cases hsok : s.1.ok = true
    · cases hdims : readDimensions shape (s.2 input) with
      | none =>
        have hfalse : d.1.ok = false := by simp [hdo, hdims]
        simp [hto, heo, hfalse, readMatrixInputs, hdims]
      | some pair =>
        obtain ⟨ins, rest⟩ := pair
        have hrest := (hdecodeD ins rest hdims hsok).1
        cases hm : middleReader tag shape rest with
        | none =>
          have hefalse : e.1.ok = false := by simp [heo, hrest, hm]
          simp [hto, hefalse, readMatrixInputs, hdims, hm]
        | some pair =>
          obtain ⟨mid, last⟩ := pair
          obtain ⟨heok, hlast, _, _, hagree⟩ := hdata ins mid rest last hsok hdims hm
          change t.1.ok = _
          rw [hto, heok, hlast, hsok]
          change (true && (readBy parse (shape.map Prod.fst) last).isSome) = _
          rw [hagree]
          cases hr' : readMatrices shape (if tag = 3 then mid else ins) (shape.map Prod.snd) last <;>
            simp [readMatrixInputs, hdims, hm, hr']
    · have hfalse := Bool.eq_false_of_not_eq_true hsok
      simp [hto, heo, hdo, hfalse]
  · exact htt.trans (het.trans hdt)
  · intro x
    by_cases hxi : x = input
    · subst x
      exact hb.inputLen.trans hcap
    by_cases hxd : ∃ p ∈ allowedPrimes m, x = .inr (field p .matrix)
    · obtain ⟨p, hp, rfl⟩ := hxd
      exact hb.fieldLen p hp
    by_cases hxs : ∃ r ∈ payloadScratch, x = .inr (scratch r)
    · obtain ⟨r, hr, rfl⟩ := hxs
      exact (hb.scratchLen r hr).trans hcap
    rw [hf x hxi (fun p hp hx => hxd ⟨p, hp, hx⟩) (fun r hr hx => hxs ⟨r, hr, hx⟩)]
    exact (hsizeE x).trans hcap
  · intro ins mid M tail hread hsok
    simp only [readMatrixInputs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hread
    obtain ⟨⟨a, rest⟩, ha, ⟨b, last⟩, hmid, ⟨rows, tail'⟩, hM, heq⟩ := hread
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨⟨haeq, hbeq, hMeq⟩, hteq⟩ := heq
    subst a b rows tail'
    obtain ⟨heok, hlast, hwidth, hmiddle, hagree⟩ := hdata ins mid rest last hsok ha hmid
    have hparse : readBy parse (shape.map Prod.fst) (e.2 input) = some (M, tail) := by
      rw [hlast, hagree]
      exact hM
    obtain ⟨hin, hstore⟩ := hdecodeT M tail hparse heok
    exact ⟨hin, hwidth.of_frame (fun _ => payloadFrame_dimension hf (by decide)),
      fun ht => (hmiddle ht).of_frame (fun _ => payloadFrame_dimension hf (by decide)), hstore⟩

private theorem readBy_shape_values {α : Type} (parse : Nat → Reader α) (P : Nat → α → Prop)
    (step : ∀ p w a rest, parse p w = some (a, rest) → P p a)
    {shape : Shape} {as : List α} {w rest : Word}
    (h : readBy parse (shape.map Prod.fst) w = some (as, rest)) :
    List.Forall₂ (fun r a => P r.1 a) shape as := by
  induction shape generalizing w as rest with
  | nil =>
    simp [readBy] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil
  | cons r rs ih =>
    cases ha : parse r.1 w with
    | none => simp [readBy, ha] at h
    | some v =>
      obtain ⟨a, mid⟩ := v
      cases hb : readBy parse (rs.map Prod.fst) mid with
      | none => simp [readBy, ha, hb] at h
      | some v =>
        obtain ⟨xs, tail⟩ := v
        simp [readBy, ha, hb] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .cons (step _ _ _ _ ha) (ih hb)

private theorem rectangleRows_residuated {p h k : Nat} {w rest : Word} {rows : Block}
    (hr : TimeModelSpec.readList (rectangleRowReader p k) h w = some (rows, rest)) :
    rows.length = h ∧ ResiduatedMatrix p k rows := by
  obtain ⟨hlen, hall⟩ := rectangleRows_shape hr
  refine ⟨hlen, ?_⟩
  intro r hr
  obtain ⟨hc, hw, hrs⟩ := hall r hr
  refine ⟨hw, ?_⟩
  intro a ha
  simp only [matrixNumerals, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact hc
  · exact hrs _ ha

private def MatrixStored {m : Nat} (heightKind widthKind target : FieldStack)
    (shape : Shape) (blocks : Matrices) (s : State m) : Prop :=
  List.Forall₂ (fun r M => workContents s (field r.1 target) = M.flatMap rectangleRowCells ∧
    (workContents s (field r.1 heightKind)).length = M.length ∧
    ResiduatedMatrix r.1 (workContents s (field r.1 widthKind)).length M) shape blocks

private theorem MatrixStored.of_frame {m : Nat} {heightKind widthKind target : FieldStack}
    {shape : Shape} {blocks : Matrices} {s t : State m}
    (h : MatrixStored heightKind widthKind target shape blocks s)
    (hheight : ∀ p, workContents t (field p heightKind) = workContents s (field p heightKind))
    (hwidth : ∀ p, workContents t (field p widthKind) = workContents s (field p widthKind))
    (hmat : ∀ p, workContents t (field p target) = workContents s (field p target)) :
    MatrixStored heightKind widthKind target shape blocks t :=
  h.imp (fun r _ hm => ⟨(hmat r.1).trans hm.1,
    (congrArg List.length (hheight r.1)).trans hm.2.1,
    by simpa only [hwidth r.1] using hm.2.2⟩)

private theorem matrixStored_of_readBy {m : Nat} {heightKind widthKind target : FieldStack}
    {shape : Shape} {blocks : Matrices} {s t : State m} {w rest : Word}
    (h : readBy (fun p => TimeModelSpec.readList
        (rectangleRowReader p (workContents s (field p widthKind)).length)
        (workContents s (field p heightKind)).length) (shape.map Prod.fst) w = some (blocks, rest))
    (hstored : List.Forall₂ (fun r M =>
      workContents t (field r.1 target) = M.flatMap rectangleRowCells) shape blocks)
    (hheight : ∀ p, workContents t (field p heightKind) = workContents s (field p heightKind))
    (hwidth : ∀ p, workContents t (field p widthKind) = workContents s (field p widthKind)) :
    MatrixStored heightKind widthKind target shape blocks t := by
  have hshape := readBy_shape_values _
    (fun p rows => rows.length = (workContents s (field p heightKind)).length ∧
      ResiduatedMatrix p (workContents s (field p widthKind)).length rows)
    (fun _ _ _ _ hr => rectangleRows_residuated hr) h
  exact List.Forall₂.mp (fun r _ hgeom hmat =>
    ⟨hmat, (congrArg List.length (hheight r.1)).trans hgeom.1.symm,
      by simpa only [hwidth r.1] using hgeom.2⟩) hshape hstored

private theorem MatrixInputFrame.field {m p : Nat} {kind : FieldStack} {s t : State m}
    (h : MatrixInputFrame s t) (hw : kind ≠ .width) (hm : kind ≠ .middle) (hM : kind ≠ .matrix) :
    workContents t (field p kind) = workContents s (field p kind) :=
  h _ (by simp) (fun _ _ => Sum.inr_injective.ne field_ne_scratch) (fun _ _ =>
    ⟨Sum.inr_injective.ne (field_ne_stack hw), Sum.inr_injective.ne (field_ne_stack hm),
      Sum.inr_injective.ne (field_ne_stack hM)⟩)

private theorem MatrixInputFrame.bit {m : Nat} {i : Fin 3} {s t : State m}
    (h : MatrixInputFrame s t) (hi : i ≠ 0) : t.2 (.inl i) = s.2 (.inl i) :=
  h _ (Sum.inl_injective.ne hi) (fun _ _ => by simp) (fun _ _ => by simp)

private theorem MatrixInputsRun.matrixStored {m tag B : Nat} {shape : Shape}
    {s t : State m} {ins mid : List Nat} {M : Matrices} {rest : Word}
    (h : MatrixInputsRun tag shape B s t)
    (hd : readMatrixInputs tag shape (s.2 input) = some ((ins, mid, M), rest))
    (hok : s.1.ok = true)
    (hheight : ∀ r ∈ shape, workContents s (field r.1 .height) = List.replicate r.2 0) :
    MatrixStored .height (if tag = 3 then .middle else .width) .matrix shape M t := by
  let widthKind := if tag = 3 then FieldStack.middle else .width
  obtain ⟨_, hins, hmidd, hMt⟩ := h.decode ins mid M rest hd hok
  have hheight' : List.Forall₂ (fun r b => (workContents t (field r.1 .height)).length = b)
      shape (shape.map Prod.snd) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro r hr
    rw [h.frame.field (p := r.1) (by decide : FieldStack.height ≠ .width) (by decide) (by decide),
      hheight r hr, List.length_replicate]
  have hw : List.Forall₂ (fun r a => (workContents t (field r.1 widthKind)).length = a)
      shape (if tag = 3 then mid else ins) := by
    by_cases ht : tag = 3
    · simpa [widthKind, ht] using (hmidd ht).lengths
    · simpa [widthKind, ht] using hins.lengths
  simp only [readMatrixInputs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
  obtain ⟨⟨a, _⟩, _, ⟨b, last⟩, _, ⟨block, tail⟩, hparse, heq⟩ := hd
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨⟨ha, hb, hc⟩, hf⟩ := heq
  subst a b block tail
  have hread := (readMatrices_bank_lengths (fun p => (workContents t (field p widthKind)).length)
    (fun p => (workContents t (field p .height)).length) hw hheight' last).trans hparse
  exact matrixStored_of_readBy hread hMt (fun _ => rfl) (fun _ => rfl)

private def readTag (w : Word) : Option (Nat × Word) := do
  let (tag, rest) ← TimeModelSpec.readUnary w
  if tag = 2 ∨ tag = 3 then some (tag, rest) else none

private theorem readTag_runs (m : Nat) (w : Word) :
    ∃ s n, Program.Executes (tagCode m) (initialData m w) s n ∧
      n ≤ 4 * w.length + 9 ∧
      (s.2 input).length ≤ w.length ∧
      (∀ k, k ≠ input → s.2 k = []) ∧
      s.1.ok = (readTag w).isSome ∧
      (∀ tag rest, readTag w = some (tag, rest) →
        s.1.tag.val = tag ∧ s.1.prev.val = 0 ∧ s.2 input = rest) := by
  let start := initialData m w
  have hinput : start.2 input = w := initialData_input m w
  have hstart : start.1.ok = true := rfl
  obtain ⟨u, n, hr, hn, hsize, hok, hgood, hframe⟩ := readSmall_onWord 6 (by omega) start
  rw [hinput] at hn hsize hok hgood
  let c := { u.1 with tag := u.1.scalar }
  let s : State m := ({ c with ok := c.ok && supportedTag c }, u.2)
  have htag : Program.Executes (tagCode m) start s (n + (1 + 2)) :=
    .seq hr (.seq (.atom _ _) (require_runs supportedTag c u.2))
  refine ⟨s, _, htag, by omega, hsize, fun k hk =>
    (hframe k hk).trans (initialData_noninput m w k hk), ?_, ?_⟩
  · cases he : TimeModelSpec.readUnary w with
    | none =>
      rw [he] at hok
      simp [s, c, readTag, he, hok]
    | some out =>
      obtain ⟨tag, rest⟩ := out
      by_cases hlim : tag < 6
      · have hu := hgood tag rest he rfl hlim
        have hval : (cell (m := m) tag).val = tag := Nat.mod_eq_of_lt (by omega)
        by_cases ha : tag = 2 ∨ tag = 3
        · have hm : tag ∈ ([2, 3] : List Nat) := by simpa using ha
          simp [s, c, readTag, supportedTag, he, hu, hval, ha, hm, hstart]
        · obtain ⟨h2, h3⟩ := not_or.mp ha
          simp [s, c, readTag, supportedTag, he, hu, hval, h2, h3]
      · have h2 : tag ≠ 2 := by omega
        have h3 : tag ≠ 3 := by omega
        rw [he] at hok
        simp [s, c, hok, hlim, readTag, he, h2, h3]
  · intro tag rest h
    cases he : TimeModelSpec.readUnary w with
    | none => simp [readTag, he] at h
    | some out =>
      obtain ⟨a, r⟩ := out
      by_cases ha : a = 2 ∨ a = 3
      · have hlim : a < 6 := by omega
        simp [readTag, he, ha] at h
        obtain ⟨rfl, rfl⟩ := h
        have hu := hgood a r he rfl hlim
        refine ⟨?_, ?_, ?_⟩
        · change u.1.scalar.val = a
          rw [hu]
          exact Nat.mod_eq_of_lt (by omega)
        · change u.1.prev.val = 0
          rw [hu]
          rfl
        · change u.2 input = r
          rw [hu]
          exact Function.update_self (input : Register m) r start.2
      · simp [readTag, he, ha] at h

private def readerResult (read : Reader Word) (w : Word) : Word :=
  (do
    let (answer, rest) ← read w
    if rest.isEmpty then some (true :: answer) else none : Option Word).getD []

private theorem runWord_readTag (m : Nat) (w : Word) :
    runWord m w = match readTag w with
      | none => []
      | some (tag, rest) => readerResult (fun x => do
          let (shape, next) ← readShape (dictionaries m) x
          dispatch (dictionaries m) shape tag next) rest := by
  unfold runWord runWordOption readTag readerResult
  cases h : TimeModelSpec.readUnary w with
  | none => rfl
  | some out =>
    obtain ⟨tag, rest⟩ := out
    by_cases ht : tag = 2 ∨ tag = 3
    · simp [ht, Option.bind_assoc]
    · obtain ⟨h2, h3⟩ := not_or.mp ht
      have hdispatch (s : Shape) (w : Word) : dispatch (dictionaries m) s tag w = none := by
        unfold dispatch
        split <;> first | contradiction | rfl
      cases hs : readShape (dictionaries m) rest <;>
        simp [ht, hdispatch]

private theorem afterHeader_rejected {m : Nat} (s : State m) (h : s.1.ok = false) :
    Program.Executes (afterHeader m) s s (2 + 2) :=
  .seq (.no h (.atom _ _)) (.no h (.atom _ _))

private noncomputable def headerWorkBound (m : Nat) : Polynomial Nat :=
  Polynomial.C 4 * Polynomial.X + 14 +
    (Polynomial.C 10 * Polynomial.X + Polynomial.C ((allowedPrimes m).length + 50)) *
      Polynomial.X + 22

/-- Reduce the full program to the phase after a valid tag and header.
The prefix proof accounts for rejected tags, partial headers, and the
case of no present banks. -/
private theorem preCommit_of_header (m : Nat) (remaining : Polynomial Nat)
    (loaded : ∀ (w : Word) (tag : Nat) (shape : Shape) (rest : Word) (s : State m),
      tag ∈ ([2, 3] : List Nat) → s.1.tag.val = tag → s.1.ok = true → s.2 input = rest →
      s.2 output = [] → s.2 reverseOutput = [] →
      (∀ p ∈ allowedPrimes m, (shape.map Prod.fst).contains p = true ↔
        workContents s (field p .present) ≠ []) →
      (allowedPrimes m).filter (fun p => (shape.map Prod.fst).contains p) = shape.map Prod.fst →
      (∀ r ∈ shape, workContents s (field r.1 .height) = List.replicate r.2 0) →
      (∀ k, (s.2 k).length ≤ (Polynomial.X + headerWorkBound m).eval w.length) →
      ∃ t k, Program.Executes (afterHeader m) s t k ∧
        k ≤ remaining.eval w.length ∧
        commitWord t.1 t.2 = readerResult (dispatch (dictionaries m) shape tag) rest) :
    ∀ w : Word, ∃ t k, Program.Executes (preCommit m) (initialData m w) t k ∧
      k ≤ (headerWorkBound m + remaining + 1).eval w.length ∧
      commitWord t.1 t.2 = runWord m w := by
  intro w
  let start := initialData m w
  let B := w.length
  let H := (10 * B + (allowedPrimes m).length + 50) * B + 22
  have heval : (headerWorkBound m).eval w.length = 4 * B + 14 + H := by
    simp [headerWorkBound, H, B, Nat.add_assoc]
  obtain ⟨s, k, htag, hk, his, hsframe, hso, hstag⟩ := readTag_runs m w
  have houtput : s.2 output = [] := hsframe _ (bit_register_ne (by decide))
  cases hreadTag : readTag w with
  | none =>
    have hfalse : s.1.ok = false := by simpa only [hreadTag, Option.isSome_none, Option.isSome_some] using hso
    have hskip : Program.Executes (test (·.ok) (readHeader m)) s s 2 :=
      .no hfalse (.atom _ _)
    refine ⟨s, k + (2 + (2 + 2)), .seq htag (.seq hskip (afterHeader_rejected s hfalse)), ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_one, heval]
      change k + (2 + (2 + 2)) ≤ 4 * B + 14 + H + remaining.eval w.length + 1
      have : 22 ≤ H := by dsimp [H]; omega
      omega
    · rw [runWord_readTag, hreadTag]
      simp [commitWord, hfalse, houtput]
  | some tagParsed =>
    obtain ⟨tag, raw⟩ := tagParsed
    obtain ⟨hstag, hsPrev, hsraw⟩ := hstag tag raw hreadTag
    have htagmem : tag ∈ ([2, 3] : List Nat) := by
      unfold readTag at hreadTag
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hreadTag
      obtain ⟨⟨a, tail⟩, _, hresult⟩ := hreadTag
      by_cases ha : a = 2 ∨ a = 3
      · have hv := (Prod.mk.inj (Option.some.inj
          (by simpa only [ite_eq_left ha] using hresult : some (a, tail) = some (tag, raw)))).1
        simpa using hv ▸ ha
      · simp [ha] at hresult
    have hsok : s.1.ok = true := by simpa only [hreadTag, Option.isSome_none, Option.isSome_some] using hso
    have hwork (key : Work m) : workContents s key = [] := hsframe _ Sum.inr_ne_inl
    obtain ⟨d, n, hr, hn, hheader⟩ := readHeader_runs (B := B) s hsPrev his
      (by intro p _; simp [hwork]) (by simp [hwork]) (by simp [hwork]) (by simp [hwork])
    have hhead : Program.Executes (test (·.ok) (readHeader m)) s d (n + 1) := .yes hsok hr
    have dOut : d.2 output = [] := (hheader.bitFrame 1 (by decide)).trans houtput
    have dRev : d.2 reverseOutput = [] := (hheader.bitFrame 2 (by decide)).trans
      (hsframe _ (bit_register_ne (by decide)))
    have hbudget (key : Register m) :
        (d.2 key).length ≤ (Polynomial.X + headerWorkBound m).eval w.length := by
      have hj : (s.2 key).length ≤ B := by
        by_cases he : key = input
        · subst key
          exact his
        · simp [hsframe key he]
      have hb := (hr.stack_length_le key).trans (Nat.add_le_add hj hn)
      simp only [Polynomial.eval_add, Polynomial.eval_X, heval]
      change _ ≤ B + (4 * B + 14 + H)
      exact hb.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)
    rw [runWord_readTag, hreadTag]
    cases hp : readShape (dictionaries m) (s.2 input) with
    | none =>
      have hfalse : d.1.ok = false := by simpa [hp] using hheader.ok
      have hresult : readerResult (fun x => do
          let (shape, next) ← readShape (dictionaries m) x
          dispatch (dictionaries m) shape tag next) raw = [] := by
        simp [readerResult, ← hsraw, hp]
      refine ⟨d, k + ((n + 1) + (2 + 2)),
        .seq htag (.seq hhead (afterHeader_rejected d hfalse)), ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_one, heval]
        change k + ((n + 1) + (2 + 2)) ≤ 4 * B + 14 + H + remaining.eval w.length + 1
        change k ≤ 4 * B + 9 at hk
        exact Nat.le_trans (Nat.add_le_add hk (Nat.add_le_add (Nat.add_le_add_right hn 1)
          (le_refl 4))) (by omega)
      · simp only [commitWord, hfalse, Bool.false_and, Bool.false_eq_true, ite_false, dOut]
        exact hresult.symm
    | some parsed =>
      obtain ⟨shape, rest⟩ := parsed
      obtain ⟨hdin, hdtag, _⟩ := hheader.decode shape rest hp hsok
      obtain ⟨hmark, hheight⟩ := header_marks hp hheader hsok (fun p _ => hwork (field p .present))
      have horder := readShape_bank_order hp
      have hdok : d.1.ok = true := by simpa [hp, hsok] using hheader.ok
      obtain ⟨t, c, ht, hc, hout⟩ :=
        loaded w tag shape rest d htagmem ((congrArg Fin.val hdtag).trans hstag)
          hdok hdin dOut dRev hmark horder hheight hbudget
      refine ⟨t, k + ((n + 1) + c), .seq htag (.seq hhead ht), ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_one, heval]
        change k + ((n + 1) + c) ≤ 4 * B + 14 + H + remaining.eval w.length + 1
        change k ≤ 4 * B + 9 at hk
        omega
      · simpa [readerResult, ← hsraw, hp] using hout

private structure ScratchReset {m : Nat} (s t : State m) : Prop where
  ok : t.1.ok = s.1.ok
  bits : ∀ i : Fin 3, t.2 (.inl i) = s.2 (.inl i)
  bank : ∀ p f, workContents t (field p f) = workContents s (field p f)
  empty : ∀ r : Scratch, workContents t (scratch r) = []

private def resetScratchCost (cap : Nat) : Nat :=
  scratchStacks.length * (3 * cap + 2) + 1

private theorem resetScratch_runs {m cap : Nat} (s : State m)
    (hSize : ∀ k : Register m, (s.2 k).length ≤ cap) :
    ∃ t n, Program.Executes resetScratch s t n ∧ n ≤ resetScratchCost cap ∧
      ScratchReset s t := by
  obtain ⟨c, stk, n, hr, hn, hbits, hwork⟩ :=
    clearWorkSequence_runs (scratchStacks.map scratch) s.1 s.2 cap (fun j => hSize (.inr j))
  let t : State m := (c, stk)
  refine ⟨t, n, hr, by simpa [resetScratchCost] using hn, ⟨?_, hbits, ?_, ?_⟩⟩
  · apply hr.control_eq
    have hclear (k : Work m) :
        (clearWork k).KeepsControl (fun c : Control m => c.ok) := by
      simp [clearWork, Program.clearStack, Program.KeepsControl, Instruction.KeepsControl]
    generalize scratchStacks.map (scratch (m := m)) = ks
    change (sequence (ks.map clearWork)).KeepsControl _
    induction ks with
    | nil => simp [sequence, pass, set, Program.KeepsControl, Instruction.KeepsControl]
    | cons k ks ih =>
      exact ⟨hclear k, ih⟩
  · intro p f
    have hnot : field (m := m) p f ∉ scratchStacks.map scratch := by
      simp [List.mem_map, field, scratch]
    change stk (.inr (field p f)) = _
    rw [hwork, ite_eq_right hnot]
  · intro r
    have hmem : r ∈ scratchStacks := by cases r <;> simp [scratchStacks]
    change stk (.inr (scratch r)) = []
    rw [hwork, ite_eq_left (List.mem_map_of_mem hmem)]

private theorem PayloadFrame.bits {m : Nat} {target : FieldStack} {s t : State m}
    (h : PayloadFrame target s t) (i : Fin 3) (hi : i ≠ 0) : t.2 (.inl i) = s.2 (.inl i) :=
  h _ (Sum.inl_injective.ne hi) (fun _ _ => Sum.inl_ne_inr) (fun _ _ => Sum.inl_ne_inr)

private theorem PayloadFrame.mark {m : Nat} {target : FieldStack} {s t : State m}
    (h : PayloadFrame target s t) (hne : target ≠ .present) {shape : Shape}
    (hmark : ∀ p ∈ allowedPrimes m,
      (shape.map Prod.fst).contains p = true ↔ workContents s (field p .present) ≠ []) :
    ∀ p ∈ allowedPrimes m,
      (shape.map Prod.fst).contains p = true ↔ workContents t (field p .present) ≠ [] := by
  intro p hp
  rw [payloadFrame_dimension h hne.symm]
  exact hmark p hp

private theorem PayloadBounds.of_size {m B cap : Nat} (s : State m) (target : FieldStack)
    (hs : ∀ k : Register m, (s.2 k).length ≤ B) (hb : B ≤ cap) :
    PayloadBounds target B cap s :=
  ⟨hs input, fun k _ => hs (.inr (scratch k)), fun p _ => (hs (.inr (field p target))).trans hb⟩

private theorem PayloadBounds.size_of_frame {m B cap : Nat} {target : FieldStack}
    {s t : State m} (hb : B ≤ cap) (hs : ∀ k : Register m, (s.2 k).length ≤ cap)
    (ht : PayloadBounds target B cap t) (frame : PayloadFrame target s t) :
    ∀ k : Register m, (t.2 k).length ≤ cap := by
  intro k
  by_cases hi : k = input
  · subst k
    exact ht.inputLen.trans hb
  by_cases hd : ∃ p ∈ allowedPrimes m, k = .inr (field p target)
  · obtain ⟨p, hp, rfl⟩ := hd
    exact ht.fieldLen p hp
  by_cases hc : ∃ r ∈ payloadScratch, k = .inr (scratch r)
  · obtain ⟨r, hr, rfl⟩ := hc
    exact (ht.scratchLen r hr).trans hb
  rw [frame k hi (fun p hp he => hd ⟨p, hp, he⟩) (fun r hr he => hc ⟨r, hr, he⟩)]
  exact hs k

/-- A payload read either rejects without calculating, or clears scratch and
runs the calculation. Publication still requires complete input consumption. -/
private theorem finishKernel_runs {m : Nat} {α : Type} (load calculate : Code m)
    (parse : Reader α) (encode : α → Word) {s d : State m} {n cap bound : Nat}
    (hload : Program.Executes load s d n)
    (hok : d.1.ok = (parse (s.2 input)).isSome)
    (hout : d.2 output = [])
    (hsize : ∀ k : Register m, (d.2 k).length ≤ cap)
    (compute : ∀ record rest, parse (s.2 input) = some (record, rest) →
      ∀ e : State m, ScratchReset d e →
        ∃ t c, Program.Executes calculate e t c ∧ c ≤ bound ∧
          t.1.ok = true ∧ t.2 output = [] ∧ t.2 input = rest ∧
          t.2 reverseOutput = (encode record).reverse) :
    ∃ t k, Program.Executes (finishKernel load calculate) s t k ∧
      k ≤ n + (resetScratchCost cap + bound + 2) ∧
      commitWord t.1 t.2 = readerResult (fun w => (parse w).map
        (fun (record, rest) => (encode record, rest))) (s.2 input) := by
  cases h : parse (s.2 input) with
  | none =>
    have hdok : d.1.ok = false := by simpa [h] using hok
    have hskip : Program.Executes (test (·.ok) (.seq resetScratch calculate)) d d 2 :=
      .no hdok (.atom _ _)
    exact ⟨d, n + 2, .seq hload hskip, by omega, by simp [commitWord, readerResult, hdok, hout, h]⟩
  | some value =>
    obtain ⟨record, rest⟩ := value
    have hdok : d.1.ok = true := by simpa [h] using hok
    obtain ⟨e, k, hr, hk, he⟩ := resetScratch_runs d hsize
    obtain ⟨t, c, hc, hcost, ht, hto, hti, htr⟩ := compute record rest h e he
    refine ⟨t, n + (k + c + 1), .seq hload (.yes hdok (.seq hr hc)), by omega, ?_⟩
    by_cases hempty : rest = [] <;> simp [commitWord, readerResult, h, ht, hto, hti, htr, hempty]

/-- An exact one-variable polynomial for a cost expression in the input size. -/
private def PolynomialCost (f : Nat → Nat) : Prop :=
  ∃ p : Polynomial Nat, ∀ x, p.eval x = f x

private theorem PolynomialCost.constant (c : Nat) : PolynomialCost (fun _ => c) :=
  ⟨Polynomial.C c, fun _ => Polynomial.eval_C⟩

private theorem PolynomialCost.variable : PolynomialCost id :=
  ⟨Polynomial.X, fun _ => Polynomial.eval_X⟩

private theorem PolynomialCost.add {f g : Nat → Nat} (hf : PolynomialCost f)
    (hg : PolynomialCost g) : PolynomialCost (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by rw [Polynomial.eval_add, hp, hq]⟩

private theorem PolynomialCost.mul {f g : Nat → Nat} (hf : PolynomialCost f)
    (hg : PolynomialCost g) : PolynomialCost (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x => by rw [Polynomial.eval_mul, hp, hq]⟩

private theorem PolynomialCost.of_poly (p : Polynomial Nat) : PolynomialCost p.eval :=
  ⟨p, fun _ => rfl⟩

private theorem PolynomialCost.bankTraversal (m : Nat) {cost : Nat → Nat}
    (hc : PolynomialCost cost) :
    PolynomialCost (fun x => (cost x + 3) * (allowedPrimes m).length + 1) :=
  (hc.add (constant _)).mul (constant _) |>.add (constant _)

private theorem PolynomialCost.rectangleB (m : Nat) {budget capacity : Nat → Nat}
    (hbudget : PolynomialCost budget) (hcapacity : PolynomialCost capacity) :
    PolynomialCost (fun x => (rectangleBankCost (budget x) (capacity x) + 3) *
      (allowedPrimes m).length + 1) := by
  apply bankTraversal m
  unfold rectangleBankCost
  repeat first | exact hbudget | exact hcapacity | apply constant | apply add | apply mul

private theorem PolynomialCost.vectorB (m : Nat) {budget capacity : Nat → Nat}
    (hbudget : PolynomialCost budget) (hcapacity : PolynomialCost capacity) :
    PolynomialCost (fun x => (vectorBankCost (budget x) (capacity x) + 3) *
      (allowedPrimes m).length + 1) := by
  apply bankTraversal m
  unfold vectorBankCost
  repeat first | exact hbudget | exact hcapacity | apply constant | apply add | apply mul

private theorem PolynomialCost.dimensionB (m : Nat) {budget : Nat → Nat}
    (hbudget : PolynomialCost budget) :
    PolynomialCost (fun x => (6 * budget x + 10) * (allowedPrimes m).length + 1) := by
  repeat first | exact hbudget | apply constant | apply add | apply mul

private theorem PolynomialCost.reset {capacity : Nat → Nat}
    (hcapacity : PolynomialCost capacity) : PolynomialCost (fun x => resetScratchCost (capacity x)) := by
  unfold resetScratchCost
  repeat first | exact hcapacity | apply constant | apply add | apply mul

private theorem PolynomialCost.evalB (m : Nat) {budget : Nat → Nat}
    (hbudget : PolynomialCost budget) :
    PolynomialCost (fun x => (emitRowsBound (evalRowBound m (budget x)) (budget x) + 3) *
      (allowedPrimes m).length + 1) := by
  apply bankTraversal m
  unfold emitRowsBound evalRowBound evalDotBound matrixSeekBound listSeekBound
  repeat first | exact hbudget | apply constant | apply add | apply mul

private theorem PolynomialCost.composeB (m : Nat) {budget : Nat → Nat}
    (hbudget : PolynomialCost budget) :
    PolynomialCost (fun x =>
      (emitRowsBound (emitColsBound (composeColBound m (budget x)) (budget x)) (budget x) + 3) *
        (allowedPrimes m).length + 1) := by
  apply bankTraversal m
  unfold emitRowsBound emitColsBound composeColBound composeDotBound matrixSeekBound
  repeat first | exact hbudget | apply constant | apply add | apply mul

private theorem PolynomialCost.matrixInputs (m : Nat) {budget : Nat → Nat}
    (hbudget : PolynomialCost budget) : PolynomialCost (fun x => matrixInputsCost m (budget x)) := by
  unfold matrixInputsCost dimensionBanksCost rectangleBankCost
  repeat first | exact hbudget | apply constant | apply add | apply mul

private theorem List.Forall₂.exists_lookup {α β : Type*} [DecidableEq α] [Inhabited β]
    {P : α → β → Prop} {keys : List α} {values : List β}
    (h : List.Forall₂ P keys values) (hn : keys.Nodup) :
    ∃ f : α → β, keys.map f = values ∧ ∀ key ∈ keys, P key (f key) := by
  induction h with
  | nil => exact ⟨fun _ => default, rfl, by simp⟩
  | @cons key val keys vals hok _ ih =>
    obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨f, hmap, hP⟩ := ih hn
    have hne (key' : α) (hm : key' ∈ keys) : key' ≠ key := fun h => hnot (h ▸ hm)
    refine ⟨Function.update f key val, ?_, ?_⟩
    · simp only [List.map_cons, Function.update_self, List.cons.injEq, true_and]
      rw [← hmap]
      exact List.map_congr_left (fun a ha => Function.update_of_ne (hne a ha) val f)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa only [Function.update_self] using hok
      · rw [Function.update_of_ne (hne a ha)]
        exact hP a ha

/-- Traverse the present banks once in dictionary order, writing each
bank's word by pushing its bits onto the pending output stack. -/
private theorem banks_emit_executes {m : Nat} (body : Nat → Code m)
    (present : Nat → Bool) (word : Nat → Word) (inv : State m → Prop) (cost : Nat)
    (mark : ∀ p ∈ allowedPrimes m, ∀ t, inv t →
      (present p = true ↔ workContents t (field p .present) ≠ []))
    (peek : ∀ p t, inv t → inv (peekPresence p t))
    (step : ∀ p ∈ allowedPrimes m, present p = true → ∀ t, inv t → t.1.ok = true →
      ∃ u n, Program.Executes (body p) t u n ∧ inv u ∧ u.1.ok = true ∧
        u.2 reverseOutput = (word p).reverse ++ t.2 reverseOutput ∧ n ≤ cost)
    (s : State m) (hs : inv s) (hok : s.1.ok = true) :
    ∃ t n, Program.Executes (banks m body) s t n ∧ inv t ∧ t.1.ok = true ∧
      t.2 reverseOutput =
        (((allowedPrimes m).filter present).flatMap word).reverse ++ s.2 reverseOutput ∧
      n ≤ (cost + 3) * (allowedPrimes m).length + 1 := by
  let progress := fun (done : List Nat) (t : State m) => inv t ∧ t.1.ok = true ∧
    t.2 reverseOutput = ((done.filter present).flatMap word).reverse ++ s.2 reverseOutput
  have one (done : List Nat) (p : Nat) (hp : p ∈ allowedPrimes m) (d : State m)
      (hd : progress done d) :
      ∃ t n, Program.Executes (ifPresent p (body p)) d t n ∧ progress (done ++ [p]) t ∧
        n ≤ cost + 3 := by
    let u := peekPresence p d
    have hu : inv u := peek p d hd.1
    have huo : u.1.ok = true := hd.2.1
    cases hPresent : present p with
    | false =>
      have hnil : workContents d (field p .present) = [] := by
        by_contra hne
        simpa [hPresent] using (mark p hp d hd.1).2 hne
      have hr := ifPresent_skip_runs p (body p) d (.inr hnil)
      have hword : u.2 reverseOutput =
          (((done ++ [p]).filter present).flatMap word).reverse ++ s.2 reverseOutput := by
        change d.2 reverseOutput = _
        simpa [List.filter_append, hPresent] using hd.2.2
      exact ⟨u, 3, hr, ⟨hu, huo, hword⟩, Nat.le_add_left _ _⟩
    | true =>
      obtain ⟨t, n, ht, hti, hto, hword, hcost⟩ := step p hp hPresent u hu huo
      have hr := ifPresent_active_runs p (body p) hd.2.1 ((mark p hp d hd.1).1 hPresent) ht
      refine ⟨t, 1 + (n + 1), hr, ⟨hti, hto, ?_⟩, by omega⟩
      change t.2 reverseOutput = _
      change t.2 reverseOutput = (word p).reverse ++ d.2 reverseOutput at hword
      rw [hword, hd.2.2]
      simp [List.filter_append, hPresent, List.flatMap_append, List.reverse_append,
        List.append_assoc]
  obtain ⟨t, n, hrun, ht, hc⟩ := banks_runs body progress (cost + 3) one s
    ⟨hs, hok, by simp⟩
  exact ⟨t, n, hrun, ht.1, ht.2.1, ht.2.2, hc⟩

private def OutputBanksInvariant {m : Nat} (bound : Nat) (s d : State m) : Prop :=
  OutputBankFrame s d ∧ workContents d outputRowSnapshot = workContents s outputRowSnapshot ∧
    (workContents d outputRowIndex).length ≤ bound ∧
    (workContents d dotIndex).length ≤ bound ∧ (workContents d outputColIndex).length ≤ bound

/-- Successfully populated bank registers for evaluation. Dimensions and
scalar tapes are explicitly materialized. -/
private structure EvalBankInput {m : Nat} (p bound : Nat) (s : State m)
    (M : Block) (xs : List Nat) : Prop where
  matrixValid : ResiduatedMatrix p xs.length M
  vectorValid : ∀ x ∈ xs, x < p
  matrixContents : workContents s (field p .matrix) = M.flatMap rectangleRowCells
  vectorContents : workContents s (field p .vector) = xs.map cell
  width : (workContents s (field p .width)).length = xs.length
  height : (workContents s (field p .height)).length = M.length
  matrixBound : (workContents s (field p .matrix)).length ≤ bound
  widthBound : xs.length ≤ bound
  heightBound : M.length ≤ bound

private def evalBankValues (m p : Nat) (M : Block) (xs : List Nat) : List Nat :=
  ((dictionary (dictionaries m) p).map (fun T => evalBlock T M xs)).getD []

private def evalBankWord (m p : Nat) (M : Block) (xs : List Nat) : Word :=
  (evalBankValues m p M xs).flatMap TimeModelSpec.unary

private theorem evalBanks_executes {m : Nat} (hm : 3 ≤ m) (bound : Nat)
    (present : Nat → Bool) (Ms : Nat → Block) (xs : Nat → List Nat)
    (s : State m) (hok : s.1.ok = true)
    (hmark : ∀ p ∈ allowedPrimes m, present p = true ↔ workContents s (field p .present) ≠ [])
    (hseek : SeekScratchEmpty s)
    (hsnap : workContents s dotSnapshot = [])
    (hrows : workContents s outputRowSnapshot = [])
    (hrow : (workContents s outputRowIndex).length ≤ bound)
    (hdot : (workContents s dotIndex).length ≤ bound)
    (hcol : (workContents s outputColIndex).length ≤ bound)
    (hbank : ∀ p ∈ allowedPrimes m, present p = true → EvalBankInput p bound s (Ms p) (xs p)) :
    ∃ t n, Program.Executes (banks m (fun p => tableCode m p (computeEvalBank p))) s t n ∧
      OutputBanksInvariant bound s t ∧ t.1.ok = true ∧
      t.2 reverseOutput =
        (((allowedPrimes m).filter present).flatMap (fun p => evalBankWord m p (Ms p) (xs p))).reverse ++
          s.2 reverseOutput ∧
      n ≤ (emitRowsBound (evalRowBound m bound) bound + 3) * (allowedPrimes m).length + 1 := by
  apply banks_emit_executes (inv := OutputBanksInvariant bound s)
  · intro p hp d hd
    rw [hd.1.field (p := p) .present]
    exact hmark p hp
  · intro p d hd
    exact hd
  · intro p hp hpresent d hd hdo
    obtain ⟨hframe, hrowsEq, hrs, hds, hcs⟩ := hd
    let S := hbank p hp hpresent
    have hp' := allowedPrime_spec.mp hp
    have hpM : p ≤ m + 7 := by omega
    have htab := dictionary_found hm hp'.2.1 hp'.2.2
    have hsnapD : workContents d dotSnapshot = [] :=
      (hframe.scratch (k := .innerCount) (by decide) (by decide) (by decide) (by decide)).trans hsnap
    have hrowsD : workContents d outputRowSnapshot = [] :=
      hrowsEq.trans hrows
    obtain ⟨t, n, hrun, hto, hword, hrowT, hdotT, hcolT, hstackT, hcost⟩ :=
      evalBank_executes hp'.2.1 hpM (Ms p) (xs p) bound d hdo (hframe.seekEmpty hseek)
        hsnapD hrowsD S.matrixValid S.vectorValid
        ((hframe.field .matrix).trans S.matrixContents)
        ((hframe.field .vector).trans S.vectorContents)
        ((congrArg List.length (hframe.field (p := p) .width)).trans S.width)
        ((congrArg List.length (hframe.field (p := p) .height)).trans S.height)
        ((congrArg List.length (hframe.field (p := p) .matrix)).trans_le S.matrixBound)
        S.widthBound S.heightBound hrs hds hcs
    have hframeT : OutputBankFrame s t := fun k hr hs hi hc ho =>
      (hstackT k hr hi hc ho).trans (hframe k hr hs hi hc ho)
    have hrowsT : workContents t outputRowSnapshot = workContents s outputRowSnapshot :=
      (hstackT (.inr outputRowSnapshot)
        (Sum.inr_injective.ne (scratch_ne (by decide)))
        (Sum.inr_injective.ne (scratch_ne (by decide)))
        (Sum.inr_injective.ne (scratch_ne (by decide))) (by simp)).trans hrowsEq
    refine ⟨t, n, ?_, ⟨hframeT, hrowsT, hrowT.trans_le S.heightBound, hdotT, hcolT⟩,
      hto, ?_, hcost⟩
    · simpa only [tableCode, htab] using hrun
    · simpa only [evalBankWord, evalBankValues, htab, Option.map_some, Option.getD_some] using hword
  · exact ⟨fun _ _ _ _ _ _ => rfl, rfl, hrow, hdot, hcol⟩
  · exact hok

private theorem evalBankValues_of_fields (m : Nat) (shape : Shape)
    (M : Nat → Block) (x : Nat → List Nat)
    (hkeys : ∀ p ∈ shape.map Prod.fst, p ∈ allowedPrimes m) :
    (shape.zip ((shape.map (M ∘ Prod.fst)).zip (shape.map (x ∘ Prod.fst)))).mapM
      (fun ((p, _), block, v) => do
        let T ← dictionary (dictionaries m) p
        pure (evalBlock T block v)) =
      some (shape.map fun r => evalBankValues m r.1 (M r.1) (x r.1)) := by
  induction shape with
  | nil => rfl
  | cons r rs ih =>
    have hmem := hkeys r.1 (List.mem_cons_self (a := r.1) (l := rs.map Prod.fst))
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (dictionary_isSome_iff.mpr hmem)
    have htail := ih (fun p hp => hkeys p (List.mem_cons_of_mem _ hp))
    simp only [Option.bind_eq_bind, Option.pure_def, Function.comp_def, evalBankValues] at htail
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, Function.comp_def,
      Option.bind_eq_bind, Option.pure_def, hT, Option.bind_some, htail,
      evalBankValues, Option.map_some, Option.getD_some]

private theorem encodeEvalBankValues (m : Nat) (shape : Shape)
    (M : Nat → Block) (x : Nat → List Nat) :
    encodePoint (shape.map fun r => evalBankValues m r.1 (M r.1) (x r.1)) =
      (shape.map Prod.fst).flatMap (fun p => evalBankWord m p (M p) (x p)) := by
  simp [encodePoint, evalBankWord, List.flatMap_map, Function.comp_def]

private theorem forall₂_conjunction {α β : Type*} {P Q : α → β → Prop}
    {xs : List α} {ys : List β} (hp : List.Forall₂ P xs ys) (hq : List.Forall₂ Q xs ys) :
    List.Forall₂ (fun x y => P x y ∧ Q x y) xs ys := by
  induction hp with
  | nil => exact .nil
  | cons hp _ ih =>
    cases hq with
    | cons hq htail => exact .cons ⟨hp, hq⟩ (ih htail)

private theorem OutputBankFrame.bits {m : Nat} {s t : State m} (frame : OutputBankFrame s t)
    (i : Fin 3) (hi : i ≠ 2) : t.2 (.inl i) = s.2 (.inl i) :=
  frame _ Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr (Sum.inl_injective.ne hi)

private theorem ScratchReset.seekEmpty {m : Nat} {s t : State m} (h : ScratchReset s t) :
    SeekScratchEmpty t := ⟨h.empty _, h.empty _, h.empty _, h.empty _⟩

private def evalPayload (m : Nat) (shape : Shape) (Ms : Matrices) (xs : Point) : Option Word :=
  let ys : Option Point := (shape.zip (Ms.zip xs)).mapM
    (fun ((p, _), block, v) => do
      let T ← dictionary (dictionaries m) p
      pure (evalBlock T block v))
  ys.map encodePoint

private def readEvalOperand (m : Nat) (shape : Shape) (ins : List Nat) (Ms : Matrices) :
    Reader Word := fun w => do
  let (xs, rest) ← readPoint (shape.zipWith (fun (p, _) n => (p, n)) ins) w
  let out ← evalPayload m shape Ms xs
  pure (out, rest)

private def evalOutputCost (m B : Nat) : Nat :=
  ((vectorBankCost B B + 3) * (allowedPrimes m).length + 1) +
    (resetScratchCost B + ((emitRowsBound (evalRowBound m B) B + 3) *
      (allowedPrimes m).length + 1) + 2)

private theorem evalCode_runs {m : Nat} (hm : 3 ≤ m) (B : Nat) (shape : Shape)
    (ins : List Nat) (matrices : Matrices) (s : State m) (hok : s.1.ok = true)
    (hsize : ∀ k : Register m, (s.2 k).length ≤ B)
    (hout : s.2 output = []) (hrev : s.2 reverseOutput = [])
    (hmark : ∀ p ∈ allowedPrimes m,
      (shape.map Prod.fst).contains p = true ↔ workContents s (field p .present) ≠ [])
    (horder : (allowedPrimes m).filter (fun p => (shape.map Prod.fst).contains p) = shape.map Prod.fst)
    (hwidth : DimensionsStored .width shape ins s)
    (hmat : MatrixStored .height .width .matrix shape matrices s) :
    ∃ t n, Program.Executes (evalCode m) s t n ∧ n ≤ evalOutputCost m B ∧
      commitWord t.1 t.2 = readerResult (readEvalOperand m shape ins matrices) (s.2 input) := by
  let keys := shape.map Prod.fst
  let present := fun p => keys.contains p
  let width := fun p => (workContents s (field p .width)).length
  let raw p := TimeModelSpec.readList (readScalar p) (width p)
  let parse := readBy raw keys
  let load := banks m fun p => readVectorBank p .width .vector
  have hkeys : ∀ p ∈ keys, p ∈ allowedPrimes m := by
    intro p hp
    change p ∈ shape.map Prod.fst at hp
    rw [← horder] at hp
    exact (List.mem_filter.mp hp).1
  have hnd : keys.Nodup := by
    change (shape.map Prod.fst).Nodup
    rw [← horder]
    exact (List.pairwise_lt_range.filter _ |>.imp Nat.ne_of_lt |>.filter _)
  have hmatKeys : List.Forall₂ (fun p M =>
      workContents s (field p .matrix) = M.flatMap rectangleRowCells ∧
      (workContents s (field p .height)).length = M.length ∧ ResiduatedMatrix p (width p) M)
      keys matrices := List.forall₂_map_left_iff.mpr hmat
  obtain ⟨M, hMmap, hM⟩ := List.Forall₂.exists_lookup hmatKeys hnd
  obtain ⟨d, n, hload, hn, hb, hframe, _, hdok, hdecode⟩ :=
    readVectorBanks_runs m .width .vector (by decide) (by decide) shape horder
      B B le_rfl s (PayloadBounds.of_size s .vector hsize le_rfl) hmark (fun p _ => hsize _)
  have hdSize := PayloadBounds.size_of_frame le_rfl hsize hb hframe
  have hOut : d.2 output = [] := (hframe.bits 1 (by decide)).trans hout
  have hRev : d.2 reverseOutput = [] := (hframe.bits 2 (by decide)).trans hrev
  have hok' : d.1.ok = (parse (s.2 input)).isSome := by simpa only [hok, Bool.true_and] using hdok
  have align (w : Word) : parse w =
      readPoint (shape.zipWith (fun (p, _) n => (p, n)) ins) w :=
    readPoint_bank_lengths width hwidth.lengths w
  have vector_data (xs : Point) (rest : Word) (hx : parse (s.2 input) = some (xs, rest)) :
      ∃ v : Nat → List Nat, keys.map v = xs ∧ d.2 input = rest ∧
        ∀ p ∈ keys, width p = (v p).length ∧ (∀ x ∈ v p, x < p) ∧
          workContents d (field p .vector) = (v p).map cell := by
    obtain ⟨hin, hstore⟩ := hdecode xs rest hx hok
    obtain ⟨valid, _⟩ := readBy_numeric_exact raw
      (fun p xs => width p = xs.length ∧ ∀ x ∈ xs, x < p)
      (List.flatMap TimeModelSpec.unary) (by
        intro p w tail vs hv
        obtain ⟨hlen, hvalid, hw⟩ := readScalarList_numeric_exact hv
        exact ⟨⟨hlen.symm, hvalid⟩, hw⟩) hx
    have hvecKeys : List.Forall₂ (fun p vs =>
        workContents d (field p .vector) = vs.map cell) keys xs :=
      List.forall₂_map_left_iff.mpr hstore
    have hc : List.Forall₂ (fun p vs => width p = vs.length ∧ (∀ x ∈ vs, x < p) ∧
        workContents d (field p .vector) = vs.map cell) keys xs :=
      (forall₂_conjunction valid hvecKeys).imp (fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
    obtain ⟨f, hf, hv⟩ := List.Forall₂.exists_lookup hc hnd
    exact ⟨f, hf, hin, hv⟩
  have hPayload (xs : Point) (v : Nat → List Nat) (hv : keys.map v = xs) :
      evalPayload m shape matrices xs = some (keys.flatMap (fun p => evalBankWord m p (M p) (v p))) := by
    rw [← hMmap, ← hv]
    have hvalues := evalBankValues_of_fields m shape M v hkeys
    change _ = some ((shape.map Prod.fst).flatMap _)
    simp only [keys, List.map_map]
    unfold evalPayload
    rw [hvalues, Option.map_some, encodeEvalBankValues]
  let bound := (emitRowsBound (evalRowBound m B) B + 3) * (allowedPrimes m).length + 1
  have compute (xs : Point) (rest : Word) (hx : parse (s.2 input) = some (xs, rest))
      (e : State m) (he : ScratchReset d e) :
      ∃ t c, Program.Executes (evalArithmetic m) e t c ∧ c ≤ bound ∧ t.1.ok = true ∧
        t.2 output = [] ∧ t.2 input = rest ∧
        t.2 reverseOutput = ((evalPayload m shape matrices xs).getD []).reverse := by
    obtain ⟨v, hv, hvin, hV⟩ := vector_data xs rest hx
    have heok : e.1.ok = true := by simp [he.ok, hok', hx]
    have ef (p : Nat) (f : FieldStack) (hf : f ≠ .vector) :
        workContents e (field p f) = workContents s (field p f) :=
      (he.bank p f).trans (payloadFrame_dimension hframe hf)
    have emark (p : Nat) (hp : p ∈ allowedPrimes m) :
        present p = true ↔ workContents e (field p .present) ≠ [] := by
      rw [ef p .present (by decide)]
      exact hmark p hp
    have ebank (p : Nat) (_ : p ∈ allowedPrimes m) (hp : present p = true) :
        EvalBankInput p B e (M p) (v p) := by
      have hp' : p ∈ keys := List.contains_iff_mem.mp hp
      obtain ⟨hmCells, hmHeight, hmValid⟩ := hM p hp'
      obtain ⟨hvWidth, hvValid, hvCells⟩ := hV p hp'
      have hwLen := (congrArg List.length (ef p .width (by decide))).trans hvWidth
      have hhLen := (congrArg List.length (ef p .height (by decide))).trans hmHeight
      refine ⟨by simpa only [← hvWidth] using hmValid, hvValid,
        (ef p .matrix (by decide)).trans hmCells, (he.bank p .vector).trans hvCells,
        hwLen, hhLen, ?_, ?_, ?_⟩
      · rw [ef p .matrix (by decide)]
        exact hsize _
      · exact hvWidth ▸ hsize (.inr (field p .width))
      · exact hmHeight ▸ hsize (.inr (field p .height))
    obtain ⟨t, c, hrun, htf, hto, htr, hc⟩ := evalBanks_executes hm B present M v e heok emark
      he.seekEmpty (he.empty .innerCount) (he.empty .rowCount)
      (by simp [he.empty .row]) (by simp [he.empty .inner]) (by simp [he.empty .col]) ebank
    refine ⟨t, c, hrun, hc, hto, ?_, ?_, ?_⟩
    · exact (htf.1.bits 1 (by decide)).trans ((he.bits 1).trans hOut)
    · exact (htf.1.bits 0 (by decide)).trans ((he.bits 0).trans hvin)
    · rw [htr, hPayload xs v hv, Option.getD_some, (he.bits 2).trans hRev, List.append_nil]
      rw [show (allowedPrimes m).filter present = keys from horder]
  obtain ⟨t, k, ht, hk, result⟩ := finishKernel_runs load (evalArithmetic m)
    parse (fun xs => (evalPayload m shape matrices xs).getD []) hload hok' hOut hdSize compute
  refine ⟨t, k, ht, hk.trans (Nat.add_le_add_right hn _), ?_⟩
  rw [result]
  unfold readerResult
  cases hx : parse (s.2 input) with
  | none =>
    have hnone : readPoint (shape.zipWith (fun (p, _) n => (p, n)) ins) (s.2 input) = none :=
      (align _).symm.trans hx
    simp [hx, readEvalOperand, hnone]
  | some val =>
    obtain ⟨xs, rest⟩ := val
    obtain ⟨v, hv, _, _⟩ := vector_data xs rest hx
    have hsome : readPoint (shape.zipWith (fun (p, _) n => (p, n)) ins) (s.2 input) =
        some (xs, rest) := (align _).symm.trans hx
    simp [hx, readEvalOperand, hsome, hPayload xs v hv]

private structure ComposeBankInput {m : Nat} (p bound : Nat) (s : State m)
    (M N : Block) (width : Nat) : Prop where
  matrixValid : ResiduatedMatrix p N.length M
  secondValid : ResiduatedMatrix p width N
  matrixContents : workContents s (field p .matrix) = M.flatMap rectangleRowCells
  secondContents : workContents s (field p .second) = N.flatMap rectangleRowCells
  widthEq : (workContents s (field p .width)).length = width
  middle : (workContents s (field p .middle)).length = N.length
  height : (workContents s (field p .height)).length = M.length
  matrixBound : (workContents s (field p .matrix)).length ≤ bound
  secondBound : (workContents s (field p .second)).length ≤ bound
  widthBound : width ≤ bound
  middleBound : N.length ≤ bound
  heightBound : M.length ≤ bound

private def composeBankMatrix (m p width : Nat) (M N : Block) : Block :=
  ((dictionary (dictionaries m) p).map (fun T => composeBlock T width M N)).getD []

private def composeBankWord (m p width : Nat) (M N : Block) : Word :=
  (composeBankMatrix m p width M N).flatMap (fun r => (matrixNumerals r).flatMap TimeModelSpec.unary)

private theorem composeBanks_executes {m : Nat} (hm : 3 ≤ m) (bound : Nat)
    (present : Nat → Bool) (Ms Ns : Nat → Block) (width : Nat → Nat)
    (s : State m) (hok : s.1.ok = true)
    (hmark : ∀ p ∈ allowedPrimes m, present p = true ↔ workContents s (field p .present) ≠ [])
    (hseek : SeekScratchEmpty s)
    (hsnap : workContents s dotSnapshot = [])
    (hrows : workContents s outputRowSnapshot = [])
    (hcols : workContents s outputColSnapshot = [])
    (hrow : (workContents s outputRowIndex).length ≤ bound)
    (hdot : (workContents s dotIndex).length ≤ bound)
    (hcol : (workContents s outputColIndex).length ≤ bound)
    (hbank : ∀ p ∈ allowedPrimes m, present p = true →
      ComposeBankInput p bound s (Ms p) (Ns p) (width p)) :
    ∃ t n, Program.Executes (banks m (fun p => tableCode m p (computeComposeBank p))) s t n ∧
      OutputBanksInvariant bound s t ∧ t.1.ok = true ∧
      t.2 reverseOutput =
        (((allowedPrimes m).filter present).flatMap
          (fun p => composeBankWord m p (width p) (Ms p) (Ns p))).reverse ++ s.2 reverseOutput ∧
      n ≤ (emitRowsBound (emitColsBound (composeColBound m bound) bound) bound + 3) *
        (allowedPrimes m).length + 1 := by
  apply banks_emit_executes (inv := OutputBanksInvariant bound s)
  · intro p hp d hd
    rw [hd.1.field (p := p) .present]
    exact hmark p hp
  · intro p d hd
    exact hd
  · intro p hp hpresent d hd hdo
    obtain ⟨hframe, hrowsEq, hrs, hds, hcs⟩ := hd
    let S := hbank p hp hpresent
    have hp' := allowedPrime_spec.mp hp
    have hpM : p ≤ m + 7 := by omega
    have htab := dictionary_found hm hp'.2.1 hp'.2.2
    have hsnapD : workContents d dotSnapshot = [] :=
      (hframe.scratch (k := .innerCount) (by decide) (by decide) (by decide) (by decide)).trans hsnap
    have hcolsD : workContents d outputColSnapshot = [] :=
      (hframe.scratch (k := .colCount) (by decide) (by decide) (by decide) (by decide)).trans hcols
    obtain ⟨t, n, hrun, hto, hword, hrowT, hdotT, hcolT, hstackT, hcost⟩ :=
      composeBank_executes hp'.2.1 hpM (Ms p) (Ns p) (width p) bound d hdo
        (hframe.seekEmpty hseek) hsnapD (hrowsEq.trans hrows) hcolsD S.matrixValid S.secondValid
        ((hframe.field .matrix).trans S.matrixContents)
        ((hframe.field .second).trans S.secondContents)
        ((congrArg List.length (hframe.field (p := p) .width)).trans S.widthEq)
        ((congrArg List.length (hframe.field (p := p) .middle)).trans S.middle)
        ((congrArg List.length (hframe.field (p := p) .height)).trans S.height)
        ((congrArg List.length (hframe.field (p := p) .matrix)).trans_le S.matrixBound)
        ((congrArg List.length (hframe.field (p := p) .second)).trans_le S.secondBound)
        S.widthBound S.middleBound S.heightBound hrs hds hcs
    have hframeT : OutputBankFrame s t := fun k hr hs hi hc ho =>
      (hstackT k hr hi hc ho).trans (hframe k hr hs hi hc ho)
    have hrowsT : workContents t outputRowSnapshot = workContents s outputRowSnapshot :=
      (hstackT (.inr outputRowSnapshot)
        (Sum.inr_injective.ne (scratch_ne (by decide)))
        (Sum.inr_injective.ne (scratch_ne (by decide)))
        (Sum.inr_injective.ne (scratch_ne (by decide))) (by simp)).trans hrowsEq
    refine ⟨t, n, ?_, ⟨hframeT, hrowsT, hrowT.trans_le S.heightBound, hdotT, hcolT⟩,
      hto, ?_, hcost⟩
    · simpa only [tableCode, htab] using hrun
    · simpa only [composeBankWord, composeBankMatrix, htab, Option.map_some, Option.getD_some] using hword
  · exact ⟨fun _ _ _ _ _ _ => rfl, rfl, hrow, hdot, hcol⟩
  · exact hok

private theorem composeBankMatrix_of_fields (m : Nat) (shape : Shape)
    (width : Nat → Nat) (M N : Nat → Block)
    (hkeys : ∀ p ∈ shape.map Prod.fst, p ∈ allowedPrimes m) :
    (shape.zip ((shape.map (width ∘ Prod.fst)).zip
      ((shape.map (M ∘ Prod.fst)).zip (shape.map (N ∘ Prod.fst))))).mapM
      (fun ((p, _), a, Mb, Nb) => do
        let T ← dictionary (dictionaries m) p
        pure (composeBlock T a Mb Nb)) =
      some (shape.map fun r => composeBankMatrix m r.1 (width r.1) (M r.1) (N r.1)) := by
  induction shape with
  | nil => rfl
  | cons r rs ih =>
    have hmem := hkeys r.1 (List.mem_cons_self (a := r.1) (l := rs.map Prod.fst))
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (dictionary_isSome_iff.mpr hmem)
    have htail := ih (fun p hp => hkeys p (List.mem_cons_of_mem _ hp))
    simp only [Option.bind_eq_bind, Option.pure_def, Function.comp_def, composeBankMatrix] at htail
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, Function.comp_def,
      Option.bind_eq_bind, Option.pure_def, hT, Option.bind_some, htail,
      composeBankMatrix, Option.map_some, Option.getD_some]

private theorem encodeComposeBankMatrix (m : Nat) (shape : Shape)
    (width : Nat → Nat) (M N : Nat → Block) :
    encodeMatrices (shape.map fun r => composeBankMatrix m r.1 (width r.1) (M r.1) (N r.1)) =
      (shape.map Prod.fst).flatMap (fun p => composeBankWord m p (width p) (M p) (N p)) := by
  simp only [encodeMatrices, composeBankWord, matrixNumerals, List.flatMap_map, List.flatMap_cons]

private theorem composeArithmetic_banks (m : Nat) :
    composeArithmetic m = banks m (fun p => tableCode m p (computeComposeBank p)) := rfl

private def composePayload (m : Nat) (shape : Shape) (ins : List Nat)
    (matrices second : Matrices) : Option Word :=
  let blocks : Option Matrices := (shape.zip (ins.zip (matrices.zip second))).mapM
    (fun ((p, _), a, M, N) => do
      let T ← dictionary (dictionaries m) p
      pure (composeBlock T a M N))
  blocks.map encodeMatrices

private def composeRemainder (m : Nat) (shape : Shape) (ins mid : List Nat)
    (matrices : Matrices) : Reader Word := fun w => do
  let (second, rest) ← readMatrices shape ins mid w
  let payload ← composePayload m shape ins matrices second
  pure (payload, rest)

private def composeKernelCost (m B : Nat) : Nat :=
  let cap := (B + 1) * B
  ((rectangleBankCost B cap + 3) * (allowedPrimes m).length + 1) +
    (resetScratchCost cap + ((emitRowsBound (emitColsBound (composeColBound m cap) cap) cap + 3) *
      (allowedPrimes m).length + 1) + 2)

private theorem MatrixStored.lookup {m : Nat} {heightKind widthKind target : FieldStack}
    {shape : Shape} {blocks : Matrices} {s : State m}
    (h : MatrixStored heightKind widthKind target shape blocks s)
    (hn : (shape.map Prod.fst).Nodup) :
    ∃ M : Nat → Block, (shape.map Prod.fst).map M = blocks ∧
      ∀ p ∈ shape.map Prod.fst,
        workContents s (field p target) = (M p).flatMap rectangleRowCells ∧
        (workContents s (field p heightKind)).length = (M p).length ∧
        ResiduatedMatrix p (workContents s (field p widthKind)).length (M p) := by
  have hkeys : List.Forall₂ (fun p M =>
      workContents s (field p target) = M.flatMap rectangleRowCells ∧
      (workContents s (field p heightKind)).length = M.length ∧
      ResiduatedMatrix p (workContents s (field p widthKind)).length M)
      (shape.map Prod.fst) blocks := List.forall₂_map_left_iff.mpr h
  exact List.Forall₂.exists_lookup hkeys hn

private theorem composeCode_runs {m : Nat} (hm : 3 ≤ m) (B : Nat) (shape : Shape)
    (ins mid : List Nat) (matrices : Matrices) (s : State m) (hok : s.1.ok = true)
    (hsize : ∀ k : Register m, (s.2 k).length ≤ B)
    (hout : s.2 output = []) (hrev : s.2 reverseOutput = [])
    (hmark : ∀ p ∈ allowedPrimes m,
      (shape.map Prod.fst).contains p = true ↔ workContents s (field p .present) ≠ [])
    (horder : (allowedPrimes m).filter (fun p => (shape.map Prod.fst).contains p) = shape.map Prod.fst)
    (hwidth : DimensionsStored .width shape ins s)
    (hmiddle : DimensionsStored .middle shape mid s)
    (hmat : MatrixStored .height .middle .matrix shape matrices s) :
    ∃ t n, Program.Executes (composeCode m) s t n ∧ n ≤ composeKernelCost m B ∧
      commitWord t.1 t.2 = readerResult (composeRemainder m shape ins mid matrices) (s.2 input) := by
  let cap := (B + 1) * B
  let keys := shape.map Prod.fst
  let present := fun p => keys.contains p
  let width := fun p => (workContents s (field p .width)).length
  let middle := fun p => (workContents s (field p .middle)).length
  let raw p := TimeModelSpec.readList (rectangleRowReader p (width p)) (middle p)
  let parse := readBy raw keys
  let load := banks m fun p => readRectangleBank p .middle .width .second
  have hcap : B ≤ cap := Nat.le_mul_of_pos_left B (by omega : 0 < B + 1)
  have hkeys : ∀ p ∈ keys, p ∈ allowedPrimes m := by
    intro p hp
    change p ∈ shape.map Prod.fst at hp
    rw [← horder] at hp
    exact (List.mem_filter.mp hp).1
  have hnd : keys.Nodup := by
    change (shape.map Prod.fst).Nodup
    rw [← horder]
    exact (List.pairwise_lt_range.filter _ |>.imp Nat.ne_of_lt |>.filter _)
  have hWidthMap : keys.map width = ins := by
    rw [← List.forall₂_eq_eq_eq]
    have hs : List.Forall₂ (fun p a => width p = a) keys ins := List.forall₂_map_left_iff.mpr hwidth.lengths
    exact List.forall₂_map_left_iff.mpr hs
  obtain ⟨M, hMmap, hM⟩ := hmat.lookup hnd
  obtain ⟨d, n, hload, hn, hb, hframe, _, hdok, hdecode⟩ :=
    readRectangleBanks_runs m .middle .width .second (by decide) (by decide) (by decide) (by decide)
      shape horder B cap le_rfl s (PayloadBounds.of_size s .second hsize hcap)
      hmark (fun p _ => hsize _) (fun p _ => hsize _)
  have hdSize := PayloadBounds.size_of_frame hcap (fun k => (hsize k).trans hcap) hb hframe
  have hOut : d.2 output = [] := (hframe.bits 1 (by decide)).trans hout
  have hRev : d.2 reverseOutput = [] := (hframe.bits 2 (by decide)).trans hrev
  have hok' : d.1.ok = (parse (s.2 input)).isSome := by simpa only [hok, Bool.true_and] using hdok
  have align (w : Word) : parse w = readMatrices shape ins mid w :=
    readMatrices_bank_lengths width middle hwidth.lengths hmiddle.lengths w
  have dfield (p : Nat) (f : FieldStack) (hf : f ≠ .second) :
      workContents d (field p f) = workContents s (field p f) :=
    payloadFrame_dimension hframe hf
  have second_data (Ns : Matrices) (rest : Word) (hx : parse (s.2 input) = some (Ns, rest)) :
      ∃ N : Nat → Block, keys.map N = Ns ∧ d.2 input = rest ∧
        ∀ p ∈ keys, workContents d (field p .second) = (N p).flatMap rectangleRowCells ∧
          middle p = (N p).length ∧ ResiduatedMatrix p (width p) (N p) := by
    obtain ⟨hIn, hStore⟩ := hdecode Ns rest hx hok
    have hNS : MatrixStored .middle .width .second shape Ns d :=
      matrixStored_of_readBy hx hStore (fun p => dfield p .middle (by decide))
        (fun p => dfield p .width (by decide))
    obtain ⟨N, hNmap, hN⟩ := hNS.lookup hnd
    refine ⟨N, hNmap, hIn, ?_⟩
    intro p hp
    obtain ⟨hCells, hMiddle, hValid⟩ := hN p hp
    rw [dfield p .middle (by decide)] at hMiddle
    rw [dfield p .width (by decide)] at hValid
    exact ⟨hCells, hMiddle, hValid⟩
  have hPayload (Ns : Matrices) (N : Nat → Block) (hN : keys.map N = Ns) :
      composePayload m shape ins matrices Ns =
        some (keys.flatMap (fun p => composeBankWord m p (width p) (M p) (N p))) := by
    rw [← hWidthMap, ← hMmap, ← hN]
    have hmapped := composeBankMatrix_of_fields m shape width M N hkeys
    change _ = some ((shape.map Prod.fst).flatMap _)
    simp only [keys, List.map_map] at *
    unfold composePayload
    rw [hmapped, Option.map_some, encodeComposeBankMatrix]
  let bound := (emitRowsBound (emitColsBound (composeColBound m cap) cap) cap + 3) *
    (allowedPrimes m).length + 1
  have compute (Ns : Matrices) (rest : Word) (hx : parse (s.2 input) = some (Ns, rest))
      (e : State m) (he : ScratchReset d e) :
      ∃ t c, Program.Executes (composeArithmetic m) e t c ∧ c ≤ bound ∧ t.1.ok = true ∧
        t.2 output = [] ∧ t.2 input = rest ∧
        t.2 reverseOutput = ((composePayload m shape ins matrices Ns).getD []).reverse := by
    obtain ⟨N, hNmap, hIn, hN⟩ := second_data Ns rest hx
    have heok : e.1.ok = true := by simp [he.ok, hok', hx]
    have ef (p : Nat) (f : FieldStack) (hf : f ≠ .second) :
        workContents e (field p f) = workContents s (field p f) :=
      (he.bank p f).trans (dfield p f hf)
    have emark (p : Nat) (hp : p ∈ allowedPrimes m) :
        present p = true ↔ workContents e (field p .present) ≠ [] := by
      rw [ef p .present (by decide)]
      exact hmark p hp
    have ebank (p : Nat) (ha : p ∈ allowedPrimes m) (hp : present p = true) :
        ComposeBankInput p cap e (M p) (N p) (width p) := by
      have hp' : p ∈ keys := List.contains_iff_mem.mp hp
      obtain ⟨hMCells, hMHeight, hMValid⟩ := hM p hp'
      obtain ⟨hNCells, hNHeight, hNValid⟩ := hN p hp'
      refine ⟨by simpa only [← hNHeight] using hMValid, hNValid,
        (ef p .matrix (by decide)).trans hMCells, (he.bank p .second).trans hNCells,
        congrArg List.length (ef p .width (by decide)),
        (congrArg List.length (ef p .middle (by decide))).trans hNHeight,
        (congrArg List.length (ef p .height (by decide))).trans hMHeight, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ef p .matrix (by decide)]
        exact (hsize (.inr (field p .matrix))).trans hcap
      · rw [he.bank p .second]
        exact hb.fieldLen p ha
      · exact (hsize (.inr (field p .width))).trans hcap
      · exact hNHeight ▸ (hsize (.inr (field p .middle))).trans hcap
      · exact hMHeight ▸ (hsize (.inr (field p .height))).trans hcap
    obtain ⟨t, c, hrun, htf, hto, htr, hc⟩ := composeBanks_executes hm cap present M N width e heok
      emark he.seekEmpty (he.empty .innerCount) (he.empty .rowCount) (he.empty .colCount)
      (by simp [he.empty .row]) (by simp [he.empty .inner]) (by simp [he.empty .col]) ebank
    refine ⟨t, c, ?_, hc, hto, ?_, ?_, ?_⟩
    · simpa only [composeArithmetic_banks] using hrun
    · exact (htf.1.bits 1 (by decide)).trans ((he.bits 1).trans hOut)
    · exact (htf.1.bits 0 (by decide)).trans ((he.bits 0).trans hIn)
    · rw [htr, hPayload Ns N hNmap, Option.getD_some, (he.bits 2).trans hRev, List.append_nil]
      rw [show (allowedPrimes m).filter present = keys from horder]
  obtain ⟨t, k, ht, hk, result⟩ := finishKernel_runs load (composeArithmetic m)
    parse (fun Ns => (composePayload m shape ins matrices Ns).getD []) hload hok' hOut hdSize compute
  refine ⟨t, k, ht, hk.trans (Nat.add_le_add_right hn _), ?_⟩
  rw [result]
  unfold readerResult
  cases hx : parse (s.2 input) with
  | none =>
    have hnone : readMatrices shape ins mid (s.2 input) = none := (align _).symm.trans hx
    simp [hx, composeRemainder, hnone]
  | some val =>
    obtain ⟨Ns, rest⟩ := val
    obtain ⟨N, hNmap, _, _⟩ := second_data Ns rest hx
    have hsome : readMatrices shape ins mid (s.2 input) = some (Ns, rest) := (align _).symm.trans hx
    simp [hx, composeRemainder, hsome, hPayload Ns N hNmap]

private theorem PolynomialCost.composeKernel (m : Nat) {budget : Nat → Nat}
    (hbudget : PolynomialCost budget) :
    PolynomialCost (fun x => composeKernelCost m (budget x)) := by
  have hcap : PolynomialCost (fun x => (budget x + 1) * budget x) :=
    (hbudget.add (constant 1)).mul hbudget
  exact (rectangleB m hbudget hcap).add ((reset hcap).add (composeB m hcap) |>.add (constant 2))

private theorem runEval_after_matrixInputs (m : Nat) (shape : Shape) (w : Word) :
    runEval (dictionaries m) shape w = (do
      let ((ins, _, Ms), rest) ← readMatrixInputs 2 shape w
      readEvalOperand m shape ins Ms rest) := by
  simp only [runEval, readMatrixInputs, middleReader, show (2 : Nat) ≠ 3 by decide,
    ite_false, readEvalOperand, evalPayload, Option.bind_eq_bind, Option.pure_def,
    Option.bind_assoc, Option.bind_some, Option.map_eq_bind, Function.comp_def]

private theorem runCompose_after_matrixInputs (m : Nat) (shape : Shape) (w : Word) :
    runCompose (dictionaries m) shape w = (do
      let ((ins, mid, M), rest) ← readMatrixInputs 3 shape w
      composeRemainder m shape ins mid M rest) := by
  simp only [runCompose, readMatrixInputs, middleReader, ite_eq_left, composeRemainder,
    composePayload, Option.bind_eq_bind, Option.pure_def, Option.bind_assoc,
    Option.bind_some, Option.map_eq_bind, Function.comp_def]

private theorem dispatch_factor (m tag : Nat) (shape : Shape)
    (htag : tag ∈ ([2, 3] : List Nat)) (w : Word) :
    dispatch (dictionaries m) shape tag w = (do
      let ((ins, mid, M), rest) ← readMatrixInputs tag shape w
      if tag = 3 then composeRemainder m shape ins mid M rest
      else readEvalOperand m shape ins M rest) := by
  have h : tag = 2 ∨ tag = 3 := by simpa using htag
  rcases h with rfl | rfl
  · simpa [dispatch] using runEval_after_matrixInputs m shape w
  · simpa [dispatch] using runCompose_after_matrixInputs m shape w

private def afterHeaderCost (m B : Nat) : Nat :=
  let cap := (B + 1) * B
  matrixInputsCost m B + (evalOutputCost m cap + composeKernelCost m cap + 4)

private theorem afterHeader_runs {m : Nat} (hm : 3 ≤ m) (B tag : Nat) (shape : Shape)
    (s : State m) (htag : tag ∈ ([2, 3] : List Nat)) (hvalue : s.1.tag.val = tag)
    (hok : s.1.ok = true) (hout : s.2 output = []) (hrev : s.2 reverseOutput = [])
    (hmark : ∀ p ∈ allowedPrimes m, (shape.map Prod.fst).contains p = true ↔
      workContents s (field p .present) ≠ [])
    (horder : (allowedPrimes m).filter (fun p => (shape.map Prod.fst).contains p) = shape.map Prod.fst)
    (hheight : ∀ r ∈ shape, workContents s (field r.1 .height) = List.replicate r.2 0)
    (hsize : ∀ k, (s.2 k).length ≤ B) :
    ∃ t k, Program.Executes (afterHeader m) s t k ∧ k ≤ afterHeaderCost m B ∧
      commitWord t.1 t.2 = readerResult (dispatch (dictionaries m) shape tag) (s.2 input) := by
  let cap := (B + 1) * B
  let body : Code m := casesSmall (·.tag) [(2, evalCode m), (3, composeCode m)] reject
  obtain ⟨d, n, hr, hn, hd⟩ := matrixInputs_runs m tag shape B s hvalue hsize hmark horder hheight
  have hrun : Program.Executes (test (·.ok) (matrixInputs m)) s d (n + 1) := .yes hok hr
  have hdOut : d.2 output = [] := (hd.frame.bit (i := 1) (by decide)).trans hout
  have hdRev : d.2 reverseOutput = [] := (hd.frame.bit (i := 2) (by decide)).trans hrev
  have htagD : d.1.tag.val = tag := (congrArg Fin.val hd.tagEq).trans hvalue
  have hdmark (p : Nat) (hp : p ∈ allowedPrimes m) :
      (shape.map Prod.fst).contains p = true ↔ workContents d (field p .present) ≠ [] := by
    rw [hd.frame.field (by decide : FieldStack.present ≠ .width) (by decide) (by decide)]
    exact hmark p hp
  have hdispatch := dispatch_factor m tag shape htag (s.2 input)
  cases hparse : readMatrixInputs tag shape (s.2 input) with
  | none =>
    have hfalse : d.1.ok = false := by simp [hd.ok, hparse]
    have hskip : Program.Executes (test (·.ok) body) d d 2 :=
      .no hfalse (.atom _ _)
    refine ⟨d, n + 1 + 2, .seq hrun hskip, ?_, ?_⟩
    · change n + 1 + 2 ≤ matrixInputsCost m B + (evalOutputCost m cap + composeKernelCost m cap + 4)
      omega
    · simp [commitWord, readerResult, hfalse, hdOut, hdispatch, hparse]
  | some profile =>
    obtain ⟨⟨ins, mid, M⟩, rest⟩ := profile
    obtain ⟨hdin, hWidth, hMiddle, _⟩ := hd.decode ins mid M rest hparse hok
    have hM := hd.matrixStored hparse hok hheight
    have hdok : d.1.ok = true := by simp [hd.ok, hparse, hok]
    have hc : tag = 2 ∨ tag = 3 := by simpa using htag
    rcases hc with rfl | rfl
    · have hm' : MatrixStored .height .width .matrix shape M d := by simpa using hM
      obtain ⟨t, k, ht, hk, hresult⟩ := evalCode_runs hm cap shape ins M d hdok hd.stackLen
        hdOut hdRev hdmark horder hWidth hm'
      have hbdy : Program.Executes body d t (k + 1) := by
        exact .yes (by simp [htagD]) ht
      have hstep : Program.Executes (test (·.ok) body) d t (k + 1 + 1) :=
        .yes hdok hbdy
      refine ⟨t, n + 1 + (k + 1 + 1), .seq hrun hstep, ?_, ?_⟩
      · change n + 1 + (k + 1 + 1) ≤ matrixInputsCost m B +
          (evalOutputCost m cap + composeKernelCost m cap + 4)
        omega
      · rw [hresult, hdin]
        simp [readerResult, hdispatch, hparse]
    · have hm' : MatrixStored .height .middle .matrix shape M d := by simpa using hM
      obtain ⟨t, k, ht, hk, hresult⟩ := composeCode_runs hm cap shape ins mid M d
        hdok hd.stackLen hdOut hdRev hdmark horder hWidth (hMiddle rfl) hm'
      have hbdy : Program.Executes body d t (k + 1 + 1) := by
        exact .no (by simp [htagD]) (.yes (by simp [htagD]) ht)
      have hstep : Program.Executes (test (·.ok) body) d t (k + 1 + 1 + 1) :=
        .yes hdok hbdy
      refine ⟨t, n + 1 + (k + 1 + 1 + 1), .seq hrun hstep, ?_, ?_⟩
      · change n + 1 + (k + 1 + 1 + 1) ≤ matrixInputsCost m B +
          (evalOutputCost m cap + composeKernelCost m cap + 4)
        omega
      · rw [hresult, hdin]
        simp [readerResult, hdispatch, hparse]

private theorem PolynomialCost.cap {budget : Nat → Nat} (hb : PolynomialCost budget) :
    PolynomialCost (fun x => (budget x + 1) * budget x) :=
  (hb.add (constant _)).mul hb

private theorem PolynomialCost.evalOutput {budget : Nat → Nat} (m : Nat) (hb : PolynomialCost budget) :
    PolynomialCost (fun x => evalOutputCost m (budget x)) :=
  (PolynomialCost.vectorB m hb hb).add
    ((hb.reset.add (hb.evalB m)).add (constant _))

private theorem PolynomialCost.composeOutput {budget : Nat → Nat} (m : Nat) (hb : PolynomialCost budget) :
    PolynomialCost (fun x => composeKernelCost m (budget x)) :=
  (PolynomialCost.rectangleB m hb hb.cap).add
    ((hb.cap.reset.add (hb.cap.composeB m)).add (constant _))

private theorem PolynomialCost.afterHeader {budget : Nat → Nat} (m : Nat) (hb : PolynomialCost budget) :
    PolynomialCost (fun x => afterHeaderCost m (budget x)) :=
  (hb.matrixInputs m).add ((hb.cap.evalOutput m).add (hb.cap.composeOutput m) |>.add (constant _))

private theorem body_executes (m : Nat) (hm : 3 ≤ m) :
    ∃ bound : Polynomial Nat, ∀ w : Word, ∃ d n,
      (preCommit m).Executes (initialData m w) d n ∧
      n ≤ bound.eval w.length ∧ commitWord d.1 d.2 = runWord m w := by
  let B : Polynomial Nat := Polynomial.X + headerWorkBound m
  obtain ⟨cost, heval⟩ := (PolynomialCost.of_poly B).afterHeader m
  refine ⟨headerWorkBound m + cost + 1, preCommit_of_header m cost ?_⟩
  intro w tag shape rest s htag hval hok hin hout hrev hmark horder hh hsize
  obtain ⟨t, n, hstep, hn, hw⟩ :=
    afterHeader_runs hm (B.eval w.length) tag shape s htag hval hok hout hrev hmark horder hh hsize
  refine ⟨t, n, hstep, ?_, ?_⟩
  · rw [heval]
    exact hn
  · simpa only [hin] using hw

end Machine

/-- The dense affine word kernels halt with their exact raw Boolean output
within a polynomial bound depending only on the designated arity. -/
theorem wordSubroutine : WordSubroutine :=
  Machine.wordSubroutine_of_body Machine.body_executes

end TopicsUA.CSP.Runtime.DenseMatrixEvalComposeWords
