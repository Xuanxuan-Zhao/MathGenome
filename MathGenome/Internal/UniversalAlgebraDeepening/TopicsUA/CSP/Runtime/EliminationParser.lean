import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.EliminationParser
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.EliminationParser

open Affine Affine.LiftingQueriesSpec
open EliminationParserSpec (encodeSpace encodeEquation encodeInput encodeCommand encodeCommands)
open TimeModelSpec (unary readUnary readList readTuple readIndex)

open private readUnary_exact readList_length readList_exact readTuple_exact readIndex_exact
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open scoped BigOperators

private theorem linear_expansion {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) :
    (∑ i, x i • Pi.single i (1 : K)) = x := by
  funext j
  simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.sum_apply,
    Finset.sum_pi_single, Finset.mem_univ, ite_true]

abbrev Shape := List (Nat × Nat)

def shapeOf (P : PrimeSpace) : Shape :=
  (Finset.univ : Finset P.primes).sort.map fun p => (p.val, P.dimension p)

def ValidShape (m : Nat) (s : Shape) : Prop :=
  (s.map Prod.fst).Pairwise (· < ·) ∧
    ∀ b ∈ s, b.1.Prime ∧ b.1 ∣ m - 1

instance (m : Nat) (s : Shape) : Decidable (ValidShape m s) := by
  unfold ValidShape
  infer_instance

private theorem shapeOf_valid (m : Nat) (P : PrimeSpace) (h : ∀ p ∈ P.primes, p ∣ m - 1) :
    ValidShape m (shapeOf P) := by
  constructor
  · unfold shapeOf
    rw [List.map_map, List.pairwise_map]
    exact (Finset.sortedLT_sort (Finset.univ : Finset P.primes)).pairwise
  · simp only [shapeOf, List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and,
      forall_exists_index]
    rintro b p rfl
    exact ⟨P.isPrime p.val p.property, h p.val p.property⟩

def spaceOf {m : Nat} (s : Shape) (h : ValidShape m s) : PrimeSpace where
  primes := (s.map Prod.fst).toFinset
  isPrime p hp := by
    obtain ⟨b, hb, hbp⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact hbp ▸ (h.2 b hb).1
  dimension p := (s.lookup p.val).getD 0

theorem spaceOf_allowed {m : Nat} {s : Shape} (h : ValidShape m s) :
    ∀ p ∈ (spaceOf s h).primes, p ∣ m - 1 := by
  intro p hp
  obtain ⟨b, hb, hbp⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact hbp ▸ (h.2 b hb).2

private theorem lookup_of_mem {s : Shape} (hs : (s.map Prod.fst).Nodup) {b : Nat × Nat}
    (hb : b ∈ s) : s.lookup b.1 = some b.2 := by
  induction s with
  | nil => simp at hb
  | cons a s ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.lookup_cons_self
    · have ha : a.1 ∉ s.map Prod.fst := (List.nodup_cons.mp hs).1
      have hba : b.1 ≠ a.1 := fun e => ha (e ▸ List.mem_map_of_mem hb)
      simp [List.lookup, beq_eq_false_iff_ne.mpr hba, ih (List.nodup_cons.mp hs).2 hb]

private theorem map_shape_primes (P : PrimeSpace) :
    (shapeOf P).map Prod.fst = P.primes.sort := by
  let f : P.primes ↪ Nat := ⟨Subtype.val, Subtype.val_injective⟩
  have hf : StrictMonoOn f (Finset.univ : Finset P.primes) := fun _ _ _ _ h => h
  have hm : (Finset.univ : Finset P.primes).map f = P.primes := by
    ext n
    simp [f]
  unfold shapeOf
  rw [List.map_map]
  change ((Finset.univ : Finset P.primes).sort.map f) = _
  rw [hf.map_finsetSort, hm]

private theorem primeSpace_eq (P Q : PrimeSpace) (h : P.primes = Q.primes)
    (hd : ∀ p : P.primes, P.dimension p = Q.dimension ⟨p.val, h ▸ p.property⟩) : P = Q := by
  cases P
  cases Q
  cases h
  congr
  exact funext hd

theorem spaceOf_shapeOf {m : Nat} {P : PrimeSpace} (h : ValidShape m (shapeOf P)) :
    spaceOf (shapeOf P) h = P := by
  have hp : (spaceOf (shapeOf P) h).primes = P.primes := by
    simp [spaceOf, map_shape_primes, Finset.sort_toFinset]
  apply primeSpace_eq _ _ hp
  intro p
  let q : P.primes := ⟨p.val, hp ▸ p.property⟩
  have hmem : (q.val, P.dimension q) ∈ shapeOf P := List.mem_map.mpr ⟨q, by simp, rfl⟩
  change ((shapeOf P).lookup q.val).getD 0 = P.dimension q
  rw [lookup_of_mem (h.1.imp Nat.ne_of_lt) hmem]
  rfl

theorem shapeOf_spaceOf {m : Nat} {s : Shape} (h : ValidShape m s) :
    shapeOf (spaceOf s h) = s := by
  have hkeys : (shapeOf (spaceOf s h)).map Prod.fst = s.map Prod.fst := by
    rw [map_shape_primes]
    exact (List.toFinset_sort (· ≤ ·) (h.1.imp Nat.ne_of_lt)).mpr (h.1.imp Nat.le_of_lt)
  apply List.ext_getElem
  · simpa only [List.length_map] using congrArg List.length hkeys
  · intro i hi hj
    have hkey := congrArg (fun xs : List Nat => xs[i]?) hkeys
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.map_some] at hkey
    have hk : ((shapeOf (spaceOf s h))[i]).1 = s[i].1 := Option.some.inj hkey
    have hlookup := lookup_of_mem (h.1.imp Nat.ne_of_lt) (List.getElem_mem hj)
    have hd (b : Nat × Nat) (hb : b ∈ shapeOf (spaceOf s h)) :
        b.2 = (s.lookup b.1).getD 0 := by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      rfl
    exact Prod.ext hk (by rw [hd _ (List.getElem_mem hi), hk, hlookup]; rfl)

private def writeBlock (b : Nat × Nat) : Word :=
  unary b.1 ++ unary b.2

private def readBlock (w : Word) : Option ((Nat × Nat) × Word) := do
  let (p, rest) ← readUnary w
  let (n, tail) ← readUnary rest
  return ((p, n), tail)

private theorem readBlock_exact {w : Word} {b : Nat × Nat} {tail : Word} :
    readBlock w = some (b, tail) ↔ w = writeBlock b ++ tail := by
  obtain ⟨p, n⟩ := b
  constructor
  · intro hc
    simp only [readBlock, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨⟨a, rest⟩, ha, ⟨d, suffix⟩, hd, ⟨rfl, rfl⟩, rfl⟩ := hc
    change readUnary rest = some (d, suffix) at hd
    change w = writeBlock (a, d) ++ suffix
    rw [readUnary_exact.mp ha, readUnary_exact.mp hd, writeBlock, List.append_assoc]
  · rintro rfl
    simp [readBlock, writeBlock, List.append_assoc, readUnary_exact.mpr rfl]

private def writeShape (s : Shape) : Word :=
  unary s.length ++ s.flatMap writeBlock

private def readShape (w : Word) : Option (Shape × Word) := do
  let (n, rest) ← readUnary w
  readList readBlock n rest

private theorem readShape_exact {w tail : Word} {s : Shape} :
    readShape w = some (s, tail) ↔ w = writeShape s ++ tail := by
  constructor
  · intro hc
    simp only [readShape, bind, Option.bind_eq_some_iff] at hc
    obtain ⟨⟨n, rest⟩, hn, hs⟩ := hc
    have he : s.length = n := readList_length readBlock hs
    subst n
    rw [readUnary_exact.mp hn, (readList_exact (@readBlock_exact) s rest tail).mp hs,
      writeShape, List.append_assoc]
  · rintro rfl
    simp only [writeShape, List.append_assoc, readShape]
    rw [show readUnary (unary s.length ++ (s.flatMap writeBlock ++ tail)) =
      some (s.length, s.flatMap writeBlock ++ tail) from readUnary_exact.mpr rfl]
    exact (readList_exact (@readBlock_exact) s _ _).mpr rfl

theorem writeShape_shapeOf (P : PrimeSpace) : writeShape (shapeOf P) = encodeSpace P := by
  simp [shapeOf, writeShape, writeBlock, encodeSpace, List.flatMap_map]

private theorem rowFunctional_single {P : PrimeSpace} (p : P.primes) (a : P.Block p)
    (i : Fin (P.dimension p)) : rowFunctional p a (Pi.single i 1) = a i := by
  change ∑ j, a j * (Pi.single i 1 : P.Block p) j = a i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem rowFunctional_units {P : PrimeSpace} (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) :
    rowFunctional p (fun i => f (Pi.single i 1)) = f := by
  apply LinearMap.ext
  intro x
  change (∑ i, f (Pi.single i 1) * x i) = f x
  conv_rhs => rw [← linear_expansion x, map_sum]
  simp [map_smul, smul_eq_mul, mul_comm]

private theorem exists_nonzero_unit {P : PrimeSpace} {p : P.primes}
    {f : P.Block p →ₗ[P.Scalar p] P.Scalar p} (hf : f ≠ 0) :
    ∃ i, f (Pi.single i 1) ≠ 0 := by
  by_contra! h
  apply hf
  rw [← rowFunctional_units p f]
  ext x
  simp [rowFunctional, h]

private def readScalar {p : Nat} [NeZero p] (w : Word) : Option (ZMod p × Word) := do
  let (a, rest) ← readIndex p w
  return ((a.val : ZMod p), rest)

private theorem readScalar_exact {p : Nat} [NeZero p] {w tail : Word} {a : ZMod p} :
    readScalar w = some (a, tail) ↔ w = unary a.val ++ tail := by
  constructor
  · intro h
    obtain ⟨⟨b, rest⟩, hb, e⟩ := Option.bind_eq_some_iff.mp h
    have he : (b.val : ZMod p) = a ∧ rest = tail := by simpa using e
    have hv : b.val = a.val := by
      have hh := congrArg ZMod.val he.1
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] using hh
    rw [readIndex_exact.mp hb, hv, he.2]
  · intro h
    let b : Fin p := ⟨a.val, ZMod.val_lt a⟩
    have hb : readIndex p w = some (b, tail) := readIndex_exact.mpr h
    simp [readScalar, hb, b]

private def readScalarFor (P : PrimeSpace) (p : P.primes) :
    Word → Option (P.Scalar p × Word) :=
  @readScalar p.val (P.scalarNeZero p)

private def readLinear (P : PrimeSpace) (w : Word) : Option (Equation P × Word) := do
  let (p, rest) ← readUnary w
  if h : p ∈ P.primes then
    let q : P.primes := ⟨p, h⟩
    let (rhs, mid) ← readScalarFor P q rest
    let (a, tail) ← readTuple (readScalarFor P q) (P.dimension q) mid
    if ha : ∃ i, a i ≠ 0 then
      have hn : rowFunctional q a ≠ 0 := by
        obtain ⟨i, hi⟩ := ha
        intro hz
        apply hi
        rw [← rowFunctional_single q a i, hz, LinearMap.zero_apply]
      return (Equation.linear q (rowFunctional q a) hn rhs, tail)
    else none
  else none

def readEquation (P : PrimeSpace) : Word → Option (Equation P × Word)
  | false :: false :: w => some (.identity, w)
  | false :: true :: w => some (.contradiction, w)
  | true :: w => readLinear P w
  | _ => none

private theorem readEquation_encode {P : PrimeSpace} (e : Equation P) (tail : Word) :
    readEquation P (encodeEquation e ++ tail) = some (e, tail) := by
  cases e with
  | identity => rfl
  | contradiction => rfl
  | linear p f hf rhs =>
    let a : P.Block p := fun i => f (Pi.single i 1)
    let bits : Word := (List.finRange (P.dimension p)).flatMap fun i => unary (a i).val
    have hbits : bits = (List.ofFn a).flatMap (fun x => unary x.val) := by
      simp [bits, List.ofFn_eq_map, List.flatMap_map]
    have hp := (readUnary_exact (n := p.val) (rest := unary rhs.val ++ (bits ++ tail))).mpr rfl
    have hr : readScalarFor P p (unary rhs.val ++ (bits ++ tail)) = some (rhs, bits ++ tail) :=
      readScalar_exact.mpr rfl
    have ht : readTuple (readScalarFor P p) (P.dimension p) (bits ++ tail) =
        some (a, tail) :=
      (readTuple_exact (read := readScalarFor P p)
        (fun {_ _ _} => @readScalar_exact p.val (P.scalarNeZero p) _ _ _)
        a (bits ++ tail) tail).mpr (congrArg (· ++ tail) hbits)
    have ha : ∃ i, a i ≠ 0 := exists_nonzero_unit hf
    change readLinear P (unary p.val ++ unary rhs.val ++ bits ++ tail) = _
    simp only [List.append_assoc, readLinear, hp, bind, Option.bind_some]
    simp [p.property, hr, ht, ha, a, rowFunctional_units]

private theorem readLinear_sound (P : PrimeSpace) {w tail : Word} {e : Equation P}
    (h : readLinear P w = some (e, tail)) : true :: w = encodeEquation e ++ tail := by
  unfold readLinear at h
  cases hu : readUnary w with
  | none => simp [hu] at h
  | some result =>
    rcases result with ⟨p, rest⟩
    simp only [hu, bind, Option.bind_some] at h
    split at h
    next hp =>
      let q : P.primes := ⟨p, hp⟩
      cases hr : readScalarFor P q rest with
      | none =>
        dsimp only [q] at hr
        simp [hr] at h
      | some result =>
        rcases result with ⟨rhs, mid⟩
        have hr' := hr
        dsimp only [q] at hr'
        simp only [hr', Option.bind_some] at h
        cases ht : readTuple (readScalarFor P q) (P.dimension q) mid with
        | none =>
          dsimp only [q] at ht
          simp [ht] at h
        | some result =>
          rcases result with ⟨a, finish⟩
          have ht' := ht
          dsimp only [q] at ht'
          simp only [ht', Option.bind_some] at h
          split at h
          next ha =>
            simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hc := (readTuple_exact (read := readScalarFor P q)
              (fun {_ _ _} => @readScalar_exact q.val (P.scalarNeZero q) _ _ _)
              a mid finish).mp ht
            simp [encodeEquation, rowFunctional_single, readUnary_exact.mp hu,
              (@readScalar_exact q.val (P.scalarNeZero q) _ _ _).mp hr, hc, List.ofFn_eq_map, List.flatMap_map, List.append_assoc, q]
          next => contradiction
    next => contradiction

theorem readEquation_exact {P : PrimeSpace} {w : Word} {e : Equation P} {tail : Word} :
    readEquation P w = some (e, tail) ↔ w = encodeEquation e ++ tail := by
  refine ⟨?_, fun h => h ▸ readEquation_encode e tail⟩
  cases w with
  | nil => simp [readEquation]
  | cons b w =>
    cases b
    · cases w with
      | nil => simp [readEquation]
      | cons c w =>
        cases c <;> simp [readEquation] <;> rintro rfl rfl <;> rfl
    · exact readLinear_sound P

private def writeRows {P : PrimeSpace} (rows : List (Equation P)) : Word :=
  unary rows.length ++ rows.flatMap encodeEquation

private def readRows (P : PrimeSpace) (w : Word) : Option (List (Equation P) × Word) := do
  let (n, rest) ← readUnary w
  readList (readEquation P) n rest

private theorem readRows_exact {P : PrimeSpace} {w tail : Word} {rows : List (Equation P)} :
    readRows P w = some (rows, tail) ↔ w = writeRows rows ++ tail := by
  constructor
  · intro hc
    simp only [readRows, bind, Option.bind_eq_some_iff] at hc
    obtain ⟨⟨n, rest⟩, hn, hs⟩ := hc
    have he : rows.length = n := readList_length (readEquation P) hs
    subst n
    rw [readUnary_exact.mp hn, (readList_exact (@readEquation_exact P) rows rest tail).mp hs,
      writeRows, List.append_assoc]
  · rintro rfl
    simp only [writeRows, List.append_assoc, readRows, bind]
    rw [show readUnary (unary rows.length ++ (rows.flatMap encodeEquation ++ tail)) =
      some (rows.length, rows.flatMap encodeEquation ++ tail) from readUnary_exact.mpr rfl]
    exact (readList_exact (@readEquation_exact P) rows _ _).mpr rfl

structure Input (m : Nat) where
  space : PrimeSpace
  allowed : ∀ p ∈ space.primes, p ∣ m - 1
  equations : List (Equation space)

private def finishInput (m : Nat) (s : Shape) (rest : Word) : Option (Input m) :=
  if h : ValidShape m s then
    let P := spaceOf s h
    match readRows P rest with
    | some (rows, []) => some ⟨P, spaceOf_allowed h, rows⟩
    | _ => none
  else none

def decode (m : Nat) (w : Word) : Option (Input m) := do
  let (tag, rest) ← readUnary w
  if tag = 4 then
    let (s, tail) ← readShape rest
    finishInput m s tail
  else none

theorem decode_encode {m : Nat} (r : Input m) :
    decode m (encodeInput r.space r.equations) = some r := by
  obtain ⟨P, hp, rows⟩ := r
  have hs : readShape (encodeSpace P ++ writeRows rows) =
      some (shapeOf P, writeRows rows) := readShape_exact.mpr (by rw [writeShape_shapeOf])
  have hu : readUnary (encodeInput P rows) = some (4, encodeSpace P ++ writeRows rows) := by
    apply readUnary_exact.mpr
    simp only [encodeInput, writeRows, List.append_assoc]
  unfold decode
  simp only [bind, hu, Option.bind_some, hs]
  have hv := shapeOf_valid m P hp
  unfold finishInput
  rw [dite_eq_left hv]
  let Q := spaceOf (shapeOf P) hv
  have hQ : Q = P := spaceOf_shapeOf hv
  have hparse {Q : PrimeSpace} (ha : ∀ p ∈ Q.primes, p ∣ m - 1) (he : Q = P) :
      (match readRows Q (writeRows rows) with
      | some (rs, []) => some (⟨Q, ha, rs⟩ : Input m)
      | _ => none) = some ⟨P, hp, rows⟩ := by
    subst Q
    rw [show readRows P (writeRows rows) = some (rows, []) from
      readRows_exact.mpr (by simp)]
  exact hparse (spaceOf_allowed hv) hQ

theorem decode_sound {m : Nat} {w : Word} {r : Input m} (h : decode m w = some r) :
    encodeInput r.space r.equations = w := by
  simp only [decode, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨tag, rest⟩, ht, h⟩ := h
  split at h
  next he =>
    change tag = 4 at he
    subst tag
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨s, tail⟩, hs, he⟩ := h
    unfold finishInput at he
    split at he
    next hv =>
      dsimp only at he
      split at he
      next rows hr =>
        injection he with er
        subst r
        have he' := readRows_exact.mp hr
        simp only [List.append_nil] at he'
        have hw : encodeSpace (spaceOf s hv) = writeShape s :=
          (writeShape_shapeOf _).symm.trans (congrArg writeShape (shapeOf_spaceOf hv))
        change encodeInput (spaceOf s hv) rows = w
        rw [readUnary_exact.mp ht, readShape_exact.mp hs, he']
        simp only [encodeInput, writeRows, hw, List.append_assoc]
      next => contradiction
    next => contradiction
  next => contradiction

theorem decode_none_iff {m : Nat} (w : Word) :
    decode m w = none ↔ ¬ ∃ (P : PrimeSpace) (rows : List (Equation P)),
      (∀ p ∈ P.primes, p ∣ m - 1) ∧ encodeInput P rows = w := by
  constructor
  · rintro h ⟨P, rows, hm, rfl⟩
    rw [decode_encode (⟨P, hm, rows⟩ : Input m)] at h
    contradiction
  · intro h
    cases e : decode m w with
    | none => rfl
    | some r => exact False.elim (h ⟨r.space, r.equations, r.allowed, decode_sound e⟩)

namespace Control

open Turing.TM2 (Stmt Cfg stepAux step)
open Turing.TM2.Stmt

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

abbrev Store (Γ : K → Type) (σ : Type) := σ × ((k : K) → List (Γ k))

def config {L : Type} (pc : Option L) (s : Store Γ σ) : Cfg Γ L σ :=
  ⟨pc, s.1, s.2⟩

abbrev Runs {L : Type} (p : L → Stmt Γ L σ) (a b : Cfg Γ L σ) (t : Nat) : Prop :=
  Nonempty (StateTransition.EvalsToInTime (step p) a (some b) t)

theorem Runs.one {L : Type} {p : L → Stmt Γ L σ} {a b : Cfg Γ L σ}
    (h : step p a = some b) : Runs p a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem Runs.trans {L : Type} {p : L → Stmt Γ L σ} {a b c : Cfg Γ L σ}
    {m n : Nat} (h : Runs p a b m) (h' : Runs p b c n) : Runs p a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h h'⟩

theorem Runs.weaken {L : Type} {p : L → Stmt Γ L σ} {a b : Cfg Γ L σ}
    {m n : Nat} (h : Runs p a b m) (hn : m ≤ n) : Runs p a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hn⟩⟩

/-- Rewrite gotos and replace the local halt by an optional return address. -/
def relocate {L J : Type} (f : L → J) (ret : Option J) :
    Stmt Γ L σ → Stmt Γ J σ
  | .push k g q => .push k g (relocate f ret q)
  | .peek k g q => .peek k g (relocate f ret q)
  | .pop k g q => .pop k g (relocate f ret q)
  | .load g q => .load g (relocate f ret q)
  | .branch g q r => .branch g (relocate f ret q) (relocate f ret r)
  | .goto g => .goto (f ∘ g)
  | .halt => ret.elim .halt (fun r => .goto fun _ => r)

def relocateCfg {L J : Type} (f : L → J) (ret : Option J)
    (s : Cfg Γ L σ) : Cfg Γ J σ :=
  ⟨(s.l.map f).or ret, s.var, s.stk⟩

private theorem relocate_aux {L J : Type} (f : L → J) (ret : Option J)
    (q : Stmt Γ L σ) (v : σ) (s : (k : K) → List (Γ k)) :
    stepAux (relocate f ret q) v s = relocateCfg f ret (stepAux q v s) := by
  induction q generalizing v s with
  | push k g q ih => exact ih _ _
  | peek k g q ih => exact ih _ _
  | pop k g q ih => exact ih _ _
  | load g q ih => exact ih _ _
  | branch g q r ihq ihr =>
    simp only [relocate, stepAux]
    cases g v with
    | false => exact ihr _ _
    | true => exact ihq _ _
  | goto g => rfl
  | halt => cases ret <;> rfl

private theorem relocate_step {L J : Type} (f : L → J) (ret : Option J)
    (p : L → Stmt Γ L σ) (q : J → Stmt Γ J σ)
    (hq : ∀ l, q (f l) = relocate f ret (p l)) {a b : Cfg Γ L σ}
    (h : step p a = some b) :
    step q (relocateCfg f ret a) = some (relocateCfg f ret b) := by
  rcases a with ⟨l, v, s⟩
  cases l with
  | none => simp at h
  | some l =>
    simp only [step, Option.some.injEq] at h
    subst b
    simp [relocateCfg, step, hq, relocate_aux]

private theorem iterate_none {A : Type} (f : A → Option A) (n : Nat) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rwa [Function.iterate_succ_apply]

private theorem relocate_iterate {L J : Type} (f : L → J) (ret : Option J)
    (p : L → Stmt Γ L σ) (q : J → Stmt Γ J σ)
    (hq : ∀ l, q (f l) = relocate f ret (p l)) (n : Nat) {a b : Cfg Γ L σ}
    (h : (flip bind (step p))^[n] (some a) = some b) :
    (flip bind (step q))^[n] (some (relocateCfg f ret a)) = some (relocateCfg f ret b) := by
  induction n generalizing a with
  | zero =>
    have e : a = b := Option.some.inj h
    subst b
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind (step p))^[n] (step p a) = _ at h
    change (flip bind (step q))^[n] (step q (relocateCfg f ret a)) = _
    cases hs : step p a with
    | none => rw [hs, iterate_none] at h; contradiction
    | some c =>
      rw [hs] at h
      rw [relocate_step f ret p q hq hs]
      exact ih h

theorem Runs.relocate {L J : Type} (f : L → J) (ret : Option J)
    {p : L → Stmt Γ L σ} {q : J → Stmt Γ J σ}
    (hq : ∀ l, q (f l) = Control.relocate f ret (p l)) {a b : Cfg Γ L σ} {n : Nat}
    (h : Runs p a b n) : Runs q (relocateCfg f ret a) (relocateCfg f ret b) n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨⟨h.steps, relocate_iterate f ret p q hq h.steps h.evals_in_steps⟩, h.steps_le_m⟩⟩

/-- Code with a finite set of local labels and one entry point. -/
structure Procedure (Γ : K → Type) (σ : Type) where
  Label : Type
  [fintype : Fintype Label]
  entry : Label
  code : Label → Stmt Γ Label σ

attribute [instance] Procedure.fintype

namespace Procedure

def Runs (p : Procedure Γ σ) (x y : Store Γ σ) (t : Nat) : Prop :=
  Control.Runs p.code (config (some p.entry) x) (config none y) t

/-- Execute a single straight-line statement that cannot jump to another label. -/
def atom (q : Stmt Γ Empty σ) : Procedure Γ σ where
  Label := Unit
  entry := ()
  code _ := relocate Empty.elim none q

theorem atom_runs (q : Stmt Γ Empty σ) {x y : Store Γ σ}
    (h : stepAux q x.1 x.2 = config none y) : (atom q).Runs x y 1 := by
  apply Control.Runs.one
  simp only [config, atom, step]
  rw [relocate_aux, h]
  rfl

/-- Thread the first halt to the entry of the second procedure. -/
def seq (p q : Procedure Γ σ) : Procedure Γ σ where
  Label := p.Label ⊕ q.Label
  entry := .inl p.entry
  code
    | .inl l => relocate Sum.inl (some (.inr q.entry)) (p.code l)
    | .inr l => relocate Sum.inr none (q.code l)

theorem seq_runs {p q : Procedure Γ σ} {x y z : Store Γ σ} {m n : Nat}
    (hp : p.Runs x y m) (hq : q.Runs y z n) : (seq p q).Runs x z (m + n) := by
  have a := Control.Runs.relocate Sum.inl (some (Sum.inr q.entry))
    (q := (seq p q).code) (fun _ => rfl) hp
  have b := Control.Runs.relocate Sum.inr none (q := (seq p q).code) (fun _ => rfl) hq
  exact a.trans b

/-- The guard is evaluated on finite registers. A straight-line instruction
or a previous iteration can load the register using a fixed number of peeks. -/
def loop (guard : σ → Bool) (p : Procedure Γ σ) : Procedure Γ σ where
  Label := Option p.Label
  entry := none
  code
    | none => branch guard (goto fun _ => some p.entry) halt
    | some l => relocate some (some none) (p.code l)

private theorem while_iteration {guard : σ → Bool} {p : Procedure Γ σ}
    {x y : Store Γ σ} {t : Nat} (hg : guard x.1 = true) (h : p.Runs x y t) :
    Control.Runs (loop guard p).code (config (some none) x) (config (some none) y) (1 + t) := by
  have hs : step (loop guard p).code (config (some none) x) =
      some (config (some (some p.entry)) x) := by simp [loop, config, hg]
  exact (Control.Runs.one hs).trans
    (Control.Runs.relocate some (some none) (q := (loop guard p).code) (fun _ => rfl) h)

private theorem while_finish {guard : σ → Bool} {p : Procedure Γ σ}
    {x : Store Γ σ} (hg : guard x.1 = false) :
    (loop guard p).Runs x x 1 := by
  apply Control.Runs.one
  simp [loop, config, hg]

/-- Iterate along an invariant expressed by a chain of stores, counting
every guard transition and charging the given budget for each body run. -/
theorem while_runs {guard : σ → Bool} {p : Procedure Γ σ}
    (x : Nat → Store Γ σ) (n budget : Nat) (stop : guard (x 0).1 = false)
    (body : ∀ i < n, guard (x (i + 1)).1 = true ∧ p.Runs (x (i + 1)) (x i) budget) :
    (loop guard p).Runs (x n) (x 0) ((budget + 1) * n + 1) := by
  induction n with
  | zero => simpa using while_finish (p := p) stop
  | succ n ih =>
    obtain ⟨hg, hb⟩ := body n (Nat.lt_succ_self n)
    have hi := while_iteration hg hb
    have hr := ih (fun i hi => body i (Nat.lt_succ_of_lt hi))
    have hh := hi.trans hr
    change (loop guard p).Runs (x (n + 1)) (x 0) (1 + budget + ((budget + 1) * n + 1)) at hh
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh

/-- Choose between two procedures using the current finite registers. -/
def choose (test : σ → Bool) (p q : Procedure Γ σ) : Procedure Γ σ where
  Label := Option (p.Label ⊕ q.Label)
  entry := none
  code
    | none => branch test (goto fun _ => some (.inl p.entry))
        (goto fun _ => some (.inr q.entry))
    | some (.inl l) => relocate (some ∘ Sum.inl) none (p.code l)
    | some (.inr l) => relocate (some ∘ Sum.inr) none (q.code l)

theorem choose_true {test : σ → Bool} {p q : Procedure Γ σ} {x y : Store Γ σ} {n : Nat}
    (ht : test x.1 = true) (hp : p.Runs x y n) : (choose test p q).Runs x y (1 + n) := by
  have h := Control.Runs.relocate (some ∘ Sum.inl) none (q := (choose test p q).code)
    (fun _ => rfl) hp
  apply Control.Runs.trans _ h
  apply Control.Runs.one
  simp [choose, relocateCfg, config, ht]

theorem choose_false {test : σ → Bool} {p q : Procedure Γ σ} {x y : Store Γ σ} {n : Nat}
    (ht : test x.1 = false) (hq : q.Runs x y n) : (choose test p q).Runs x y (1 + n) := by
  have h := Control.Runs.relocate (some ∘ Sum.inr) none (q := (choose test p q).code)
    (fun _ => rfl) hq
  apply Control.Runs.trans _ h
  apply Control.Runs.one
  simp [choose, relocateCfg, config, ht]

/-- Execute a fixed finite list of procedures with the same store layout. -/
def sequence : List (Procedure Γ σ) → Procedure Γ σ
  | [] => atom halt
  | p :: ps => seq p (sequence ps)

/-- An exact store relation for the fixed control program. -/
inductive Chain : List (Procedure Γ σ) → Store Γ σ → Store Γ σ → Nat → Prop
  | nil (x : Store Γ σ) : Chain [] x x 0
  | cons {p ps x y z t u} : p.Runs x y t → Chain ps y z u → Chain (p :: ps) x z (t + u)

theorem sequence_runs {ps : List (Procedure Γ σ)} {x y : Store Γ σ} {t : Nat}
    (h : Chain ps x y t) : (sequence ps).Runs x y (t + 1) := by
  induction h with
  | nil =>
    exact atom_runs halt rfl
  | cons hp _ ih =>
    exact (seq_runs hp ih).weaken (Nat.add_assoc _ _ _).symm.le

end Procedure

namespace StackOps

/-- Drain one stack while preserving the surrounding registers and stacks. -/
def clear (k : K) : Procedure Γ (σ × Bool) where
  Label := Unit
  entry := ()
  code _ :=
    pop k (fun v o => (v.1, o.isSome))
      (branch Prod.snd (goto fun _ => ()) halt)

private def clearCfg (k : K) (pc : Option Unit) (v : σ) (b : Bool)
    (s : (k : K) → List (Γ k)) (xs : List (Γ k)) : Cfg Γ Unit (σ × Bool) :=
  ⟨pc, (v, b), Function.update s k xs⟩

theorem clear_runs (k : K) (v : σ) (b : Bool) (s : (k : K) → List (Γ k)) :
    (clear k).Runs ((v, b), s) ((v, false), Function.update s k []) ((s k).length + 1) := by
  suffices h : ∀ (xs : List (Γ k)) (b : Bool), Control.Runs (clear k).code
      (clearCfg k (some ()) v b s xs) (clearCfg k none v false s []) (xs.length + 1) by
    simpa [Procedure.Runs, clearCfg, config, clear] using h (s k) b
  intro xs b
  induction xs generalizing b with
  | nil => exact Control.Runs.one (by simp [clearCfg, clear, Function.update_idem])
  | cons x xs ih =>
    have hstep : step (clear k).code (clearCfg k (some ()) v b s (x :: xs)) =
        some (clearCfg k (some ()) v true s xs) := by
      simp [clearCfg, clear, Function.update_idem]
    exact ((Control.Runs.one hstep).trans (ih true)).weaken (by simp; omega)

/-- Pop a source stack one symbol at a time, translating each symbol and
pushing it onto a distinct destination stack. -/
def transfer (i j : K) (f : Γ i → Γ j) (fallback : Γ i) :
    Procedure Γ (σ × Option (Γ i)) where
  Label := Unit
  entry := ()
  code _ :=
    pop i (fun v o => (v.1, o))
      (branch (Option.isSome ∘ Prod.snd)
        (push j (fun v => f (v.2.getD fallback)) (goto fun _ => ())) halt)

private def transferCfg (i j : K) (pc : Option Unit) (v : σ) (b : Option (Γ i))
    (s : (k : K) → List (Γ k)) (xs : List (Γ i)) (ys : List (Γ j)) :
    Cfg Γ Unit (σ × Option (Γ i)) :=
  ⟨pc, (v, b), Function.update (Function.update s j ys) i xs⟩

theorem transfer_runs (i j : K) (hij : i ≠ j) (f : Γ i → Γ j) (fallback : Γ i)
    (v : σ) (b : Option (Γ i)) (s : (k : K) → List (Γ k)) :
    (transfer i j f fallback).Runs ((v, b), s)
      ((v, none), Function.update (Function.update s j (((s i).map f).reverse ++ s j)) i [])
      ((s i).length + 1) := by
  suffices h : ∀ (xs : List (Γ i)) (ys : List (Γ j)) (b : Option (Γ i)),
      Control.Runs (transfer i j f fallback).code
        (transferCfg i j (some ()) v b s xs ys)
        (transferCfg i j none v none s [] ((xs.map f).reverse ++ ys)) (xs.length + 1) by
    simpa [Procedure.Runs, transferCfg, config, transfer] using h (s i) (s j) b
  intro xs ys b
  induction xs generalizing ys b with
  | nil => exact Control.Runs.one (by simp [transferCfg, transfer, Function.update_idem])
  | cons x xs ih =>
    have hstep : step (transfer i j f fallback).code (transferCfg i j (some ()) v b s (x :: xs) ys) =
        some (transferCfg i j (some ()) v (some x) s xs (f x :: ys)) := by
      simp only [transferCfg, transfer, step, stepAux, Function.update_self, List.head?_cons,
        Option.isSome_some, Function.comp_apply, Bool.cond_true, List.tail_cons,
        Function.update_idem, Option.getD_some, Function.update_of_ne (Ne.symm hij)]
      rw [Function.update_comm hij, Function.update_idem]
    have hr := (Control.Runs.one hstep).trans (ih (f x :: ys) (some x))
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact hr.weaken (by simp; omega)

end StackOps
end Control

namespace TypedCall

open Turing.TM2 (Stmt Cfg stepAux step)

variable {K L A B σ τ ρ : Type} {Γ : K → Type} {Δ : L → Type}
variable (tape : K ↪ L) (symbol : ∀ k, Γ k ≃ Δ (tape k))
variable (regs : τ ≃ σ × ρ) (label : A → B) (ret : Option B)

/-- Use corresponding stacks in the caller, translating symbols and
updating only the subroutine's finite registers. -/
def relocate : Stmt Γ A σ → Stmt Δ B τ
  | .push k f q => .push (tape k) (fun v => symbol k (f (regs v).1))
      (relocate q)
  | .peek k f q => .peek (tape k)
      (fun v o => regs.symm (f (regs v).1 (o.map (symbol k).symm), (regs v).2)) (relocate q)
  | .pop k f q => .pop (tape k)
      (fun v o => regs.symm (f (regs v).1 (o.map (symbol k).symm), (regs v).2)) (relocate q)
  | .load f q => .load (fun v => regs.symm (f (regs v).1, (regs v).2)) (relocate q)
  | .branch f q r => .branch (f ∘ Prod.fst ∘ regs) (relocate q) (relocate r)
  | .goto f => .goto (label ∘ f ∘ Prod.fst ∘ regs)
  | .halt => ret.elim .halt (fun p => .goto fun _ => p)

/-- The private stacks hold the encoded local contents. All other stacks
and the caller's extra registers have their original values. -/
structure Matches (frame : (j : L) → List (Δ j)) (extra : ρ)
    (small : Cfg Γ A σ) (large : Cfg Δ B τ) : Prop where
  pc : large.l = (small.l.map label).or ret
  registers : regs large.var = (small.var, extra)
  privateStacks : ∀ k, large.stk (tape k) = (small.stk k).map (symbol k)
  publicStacks : ∀ j, (∀ k, tape k ≠ j) → large.stk j = frame j

variable [DecidableEq K] [DecidableEq L]

private theorem update_private {s : (k : K) → List (Γ k)} {t : (j : L) → List (Δ j)}
    (h : ∀ k, t (tape k) = (s k).map (symbol k)) (k : K) (w : List (Γ k)) :
    ∀ i, Function.update t (tape k) (w.map (symbol k)) (tape i) =
      (Function.update s k w i).map (symbol i) := by
  intro i
  by_cases he : i = k
  · subst i
    simp
  · rw [Function.update_of_ne (fun e => he (tape.injective e)), Function.update_of_ne he, h]

omit [DecidableEq K] in
private theorem update_public {frame t : (j : L) → List (Δ j)}
    (h : ∀ j, (∀ i, tape i ≠ j) → t j = frame j) (k : K) (w : List (Δ (tape k))) :
    ∀ j, (∀ i, tape i ≠ j) → Function.update t (tape k) w j = frame j := by
  intro j hj
  rw [Function.update_of_ne (Ne.symm (hj k)), h j hj]

private theorem decode_head {X Y : Type} (e : X ≃ Y) (xs : List X) :
    ((xs.map e).head?).map e.symm = xs.head? := by
  cases xs <;> simp

theorem stepAux_matches (q : Stmt Γ A σ) (frame t : (j : L) → List (Δ j))
    (s : (k : K) → List (Γ k)) (extra : ρ) (v : σ)
    (hs : ∀ k, t (tape k) = (s k).map (symbol k))
    (ht : ∀ j, (∀ k, tape k ≠ j) → t j = frame j) :
    Matches tape symbol regs label ret frame extra (stepAux q v s)
      (stepAux (relocate tape symbol regs label ret q) (regs.symm (v, extra)) t) := by
  induction q generalizing t s v with
  | push k f q ih =>
    simp only [relocate, stepAux, Equiv.apply_symm_apply, hs k]
    exact ih _ _ _ (update_private tape symbol hs k (f v :: s k)) (update_public tape ht k _)
  | peek k f q ih =>
    simp only [relocate, stepAux, Equiv.apply_symm_apply, hs k, decode_head]
    exact ih _ _ _ hs ht
  | pop k f q ih =>
    simp only [relocate, stepAux, Equiv.apply_symm_apply, hs k, decode_head, ← List.map_tail]
    exact ih _ _ _ (update_private tape symbol hs k (s k).tail) (update_public tape ht k _)
  | load f q ih =>
    simp only [relocate, stepAux, Equiv.apply_symm_apply]
    exact ih _ _ _ hs ht
  | branch f q r ihq ihr =>
    simp only [relocate, stepAux, Function.comp_apply, Equiv.apply_symm_apply]
    cases f v with
    | false => exact ihr _ _ _ hs ht
    | true => exact ihq _ _ _ hs ht
  | goto f =>
    exact ⟨by simp [relocate, Function.comp_def], regs.apply_symm_apply _, hs, ht⟩
  | halt =>
    cases ret <;> exact ⟨rfl, regs.apply_symm_apply _, hs, ht⟩

theorem step_matches (p : A → Stmt Γ A σ) (q : B → Stmt Δ B τ)
    (hq : ∀ l, q (label l) = relocate tape symbol regs label ret (p l))
    {frame : (j : L) → List (Δ j)} {extra : ρ} {a b : Cfg Γ A σ} {a' : Cfg Δ B τ}
    (h : Matches tape symbol regs label ret frame extra a a')
    (hs : step p a = some b) :
    ∃ b', step q a' = some b' ∧ Matches tape symbol regs label ret frame extra b b' := by
  rcases a with ⟨pc, v, s⟩
  rcases a' with ⟨pc', v', t⟩
  cases pc with
  | none => simp at hs
  | some pc =>
    have hp : pc' = some (label pc) := h.pc
    have hv : v' = regs.symm (v, extra) := regs.eq_symm_apply.mpr h.registers
    subst pc' v'
    simp only [step, Option.some.injEq] at hs
    subst b
    refine ⟨_, ?_, stepAux_matches tape symbol regs label ret _ _ _ _ _ _ h.privateStacks h.publicStacks⟩
    simp only [step, hq]

private theorem iterate_none {X : Type} (f : X → Option X) (n : Nat) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rwa [Function.iterate_succ_apply]

private theorem iterate_matches (p : A → Stmt Γ A σ) (q : B → Stmt Δ B τ)
    (hq : ∀ l, q (label l) = relocate tape symbol regs label ret (p l)) (n : Nat)
    {frame : (j : L) → List (Δ j)} {extra : ρ} {a b : Cfg Γ A σ} {a' : Cfg Δ B τ}
    (h : Matches tape symbol regs label ret frame extra a a')
    (hr : (flip bind (step p))^[n] (some a) = some b) :
    ∃ b', (flip bind (step q))^[n] (some a') = some b' ∧
      Matches tape symbol regs label ret frame extra b b' := by
  induction n generalizing a a' with
  | zero =>
    have he : a = b := Option.some.inj hr
    subst b
    exact ⟨a', rfl, h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hr ⊢
    change (flip bind (step p))^[n] (step p a) = _ at hr
    cases hs : step p a with
    | none => rw [hs, iterate_none] at hr; contradiction
    | some c =>
      rw [hs] at hr
      obtain ⟨c', hc', hm⟩ := step_matches tape symbol regs label ret p q hq h hs
      change ∃ b', (flip bind (step q))^[n] (step q a') = some b' ∧ _
      rw [hc']
      exact ih hm hr

theorem runs (p : A → Stmt Γ A σ) (q : B → Stmt Δ B τ)
    (hq : ∀ l, q (label l) = relocate tape symbol regs label ret (p l))
    {frame : (j : L) → List (Δ j)} {extra : ρ} {a b : Cfg Γ A σ} {a' : Cfg Δ B τ} {n : Nat}
    (h : Matches tape symbol regs label ret frame extra a a')
    (hr : Nonempty (StateTransition.EvalsToInTime (step p) a (some b) n)) :
    ∃ b', Matches tape symbol regs label ret frame extra b b' ∧
      Nonempty (StateTransition.EvalsToInTime (step q) a' (some b') n) := by
  obtain ⟨hr⟩ := hr
  obtain ⟨b', hb', hm⟩ := iterate_matches tape symbol regs label ret p q hq hr.steps h hr.evals_in_steps
  exact ⟨b', hm, ⟨⟨⟨hr.steps, hb'⟩, hr.steps_le_m⟩⟩⟩

/-- Insert a local store into a larger one, leaving all the other stacks
in the caller's frame. This is a description of configurations. -/
noncomputable def install (frame : (j : L) → List (Δ j)) (s : (k : K) → List (Γ k))
    (j : L) : List (Δ j) := by
  classical
  exact if h : ∃ k, tape k = j then h.choose_spec ▸ (s h.choose).map (symbol h.choose)
    else frame j

omit [DecidableEq K] [DecidableEq L] in
@[simp] theorem install_on (frame : (j : L) → List (Δ j)) (s : (k : K) → List (Γ k)) (k : K) :
    install tape symbol frame s (tape k) = (s k).map (symbol k) := by
  classical
  have h : ∃ i, tape i = tape k := ⟨k, rfl⟩
  unfold install
  rw [dite_eq_left h]
  have aux (i : K) (hi : tape i = tape k) :
      hi ▸ (s i).map (symbol i) = (s k).map (symbol k) := by
    have he : i = k := tape.injective hi
    subst i
    rfl
  exact aux h.choose h.choose_spec

omit [DecidableEq K] [DecidableEq L] in
theorem install_off (frame : (j : L) → List (Δ j)) (s : (k : K) → List (Γ k)) {j : L}
    (h : ∀ k, tape k ≠ j) :
    install tape symbol frame s j = frame j := by
  classical
  unfold install
  rw [dite_eq_right (fun ⟨k, hk⟩ => h k hk)]

omit [DecidableEq K] [DecidableEq L] in
theorem install_same (frame : (j : L) → List (Δ j)) (s : (k : K) → List (Γ k))
    (h : ∀ k, frame (tape k) = (s k).map (symbol k)) :
    install tape symbol frame s = frame := by
  funext j
  by_cases hj : ∃ k, tape k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [install_on, h]
  · exact install_off tape symbol frame s (fun k hk => hj ⟨k, hk⟩)

/-- A lifted procedure can be used in the same sequence or loop as the
caller. Its finite labels are the original procedure's labels. -/
def procedure (p : Control.Procedure Γ σ) : Control.Procedure Δ τ where
  Label := p.Label
  entry := p.entry
  code l := relocate tape symbol regs id none (p.code l)

omit [DecidableEq K] [DecidableEq L] in
private theorem relocate_exists_unique (frame : (j : L) → List (Δ j)) (extra : ρ)
    {p : Control.Procedure Γ σ} {q : Control.Procedure Δ τ} (f : p.Label → q.Label) (ret : Option q.Label)
    (small : Cfg Γ p.Label σ) (large : Cfg Δ q.Label τ)
    (h : Matches tape symbol regs f ret frame extra small large) :
    large = ⟨(small.l.map f).or ret, regs.symm (small.var, extra),
      install tape symbol frame small.stk⟩ := by
  have hs : large.stk = install tape symbol frame small.stk := by
    funext j
    by_cases hj : ∃ k, tape k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [install_on, h.privateStacks]
    · rw [install_off _ _ _ _ (fun k hk => hj ⟨k, hk⟩),
        h.publicStacks _ (fun k hk => hj ⟨k, hk⟩)]
  cases large
  simp only [Cfg.mk.injEq]
  exact ⟨h.pc, regs.eq_symm_apply.mpr h.registers, hs⟩

/-- Executing the lifted procedure has the same time bound and preserves the
caller's larger frame. -/
theorem procedure_runs (p : Control.Procedure Γ σ) (frame : (j : L) → List (Δ j))
    (extra : ρ) {a b : Control.Store Γ σ} {n : Nat} (h : p.Runs a b n) :
    (procedure tape symbol regs p).Runs
      (regs.symm (a.1, extra), install tape symbol frame a.2)
      (regs.symm (b.1, extra), install tape symbol frame b.2) n := by
  let q := procedure tape symbol regs p
  let a' : Cfg Δ q.Label τ := Control.config (some q.entry)
    (regs.symm (a.1, extra), install tape symbol frame a.2)
  have hm : Matches tape symbol regs id none frame extra
      (Control.config (some p.entry) a) a' := by
    exact ⟨rfl, regs.apply_symm_apply _, install_on tape symbol frame a.2,
      fun _ hk => install_off tape symbol frame a.2 hk⟩
  obtain ⟨b', hb, hrun⟩ := runs tape symbol regs id none p.code q.code (fun _ => rfl) hm h
  have he := relocate_exists_unique tape symbol regs frame extra (p := p) (q := q) id none _ _ hb
  subst b'
  exact hrun

end TypedCall

namespace CountedLoop

open Control (Procedure Store config Runs relocate relocateCfg)
open Turing.TM2 (step)
open Turing.TM2.Stmt

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

/-- Pop the finite-state input to one iteration from the counter tape.
The body returns to the same test, and the zero counter returns to the caller. -/
def procedure (k : K) (observe : σ → Option (Γ k) → σ) (present : σ → Bool)
    (body : Procedure Γ σ) : Procedure Γ σ where
  Label := Option body.Label
  entry := none
  code
    | none => pop k observe (branch present (goto fun _ => some body.entry) halt)
    | some l => relocate some (some none) (body.code l)

def advance (k : K) (observe : σ → Option (Γ k) → σ) (s : Store Γ σ) : Store Γ σ :=
  (observe s.1 (s.2 k).head?, Function.update s.2 k (s.2 k).tail)

theorem oneIteration (k : K) (observe : σ → Option (Γ k) → σ) (present : σ → Bool)
    (body : Procedure Γ σ) {x y : Store Γ σ} {b : Nat}
    (hpresent : present (advance k observe x).1 = true)
    (hbody : body.Runs (advance k observe x) y b) :
    Runs (procedure k observe present body).code (config (some none) x)
      (config (some none) y) (1 + b) := by
  have hs : step (procedure k observe present body).code (config (some none) x) =
      some (config (some (some body.entry)) (advance k observe x)) := by
    simp [procedure, config, advance, show present (observe x.1 (x.2 k).head?) = true from hpresent]
  have hb := Runs.relocate some (some none) (q := (procedure k observe present body).code)
    (fun _ => rfl) hbody
  exact (Runs.one hs).trans hb

theorem stop (k : K) (observe : σ → Option (Γ k) → σ) (present : σ → Bool)
    (body : Procedure Γ σ) (x : Store Γ σ)
    (h : present (advance k observe x).1 = false) :
    (procedure k observe present body).Runs x (advance k observe x) 1 := by
  apply Runs.one
  simp [procedure, config, advance, show present (observe x.1 (x.2 k).head?) = false from h]

/-- A counted iteration needs only a uniform bound for each body run.
The states are indexed by the number of remaining counter cells. -/
theorem runs (k : K) (observe : σ → Option (Γ k) → σ) (present : σ → Bool)
    (hcheck : ∀ v o, present (observe v o) = o.isSome) (body : Procedure Γ σ)
    (x : Nat → Store Γ σ) (n budget : Nat) (hcount : ∀ i, i ≤ n → ((x i).2 k).length = i)
    (hbody : ∀ i < n, body.Runs (advance k observe (x (i + 1))) (x i) budget) :
    (procedure k observe present body).Runs (x n) (advance k observe (x 0))
      ((budget + 1) * n + 1) := by
  induction n with
  | zero =>
    have hn : (x 0).2 k = [] := List.length_eq_zero_iff.mp (hcount 0 le_rfl)
    simpa using stop k observe present body (x 0) (by simp [advance, hcheck, hn])
  | succ n ih =>
    have hn : (x (n + 1)).2 k ≠ [] := by
      intro h
      have hc := hcount (n + 1) le_rfl
      rw [h, List.length_nil] at hc
      omega
    have hfirst : present (advance k observe (x (n + 1))).1 = true := by
      rw [show (advance k observe (x (n + 1))).1 =
        observe (x (n + 1)).1 ((x (n + 1)).2 k).head? from rfl, hcheck]
      cases he : (x (n + 1)).2 k with
      | nil => exact False.elim (hn he)
      | cons _ _ => rfl
    have hstep := oneIteration k observe present body hfirst (hbody n (Nat.lt_succ_self n))
    have hrest := ih (fun i hi => hcount i (Nat.le_succ_of_le hi))
      (fun i hi => hbody i (Nat.lt_succ_of_lt hi))
    have hr := hstep.trans hrest
    change (procedure k observe present body).Runs (x (n + 1)) (advance k observe (x 0))
      (1 + budget + ((budget + 1) * n + 1)) at hr
    simpa [Nat.mul_succ, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hr

end CountedLoop
namespace Control.Procedure

variable {K σ I : Type} {Γ : K → Type} [DecidableEq K] [DecidableEq I]

/-- A finite dispatch table. Its keys and procedures are fixed before the
machine runs. The key may designate one of the stored prime blocks. -/
def dispatch (key : σ → Option I) (body : I → Procedure Γ σ)
    (fallback : Procedure Γ σ) : List I → Procedure Γ σ
  | [] => fallback
  | i :: is => choose (fun v => decide (key v = some i)) (body i)
      (dispatch key body fallback is)

theorem dispatch_runs {key : σ → Option I} {body : I → Procedure Γ σ}
    {fallback : Procedure Γ σ} {x y : Store Γ σ} {i : I} {n : Nat} (is : List I)
    (hkey : key x.1 = some i) (hi : i ∈ is) (hr : (body i).Runs x y n) :
    (dispatch key body fallback is).Runs x y (is.length + n) := by
  induction is with
  | nil => simp at hi
  | cons j js ih =>
    by_cases hj : i = j
    · subst j
      have hb : decide (key x.1 = some i) = true := by simp [hkey]
      have h := choose_true (test := fun v => decide (key v = some i)) (q := dispatch key body fallback js) hb hr
      exact h.weaken (by simp only [List.length_cons]; omega)
    · have hi' : i ∈ js := (List.mem_cons.mp hi).resolve_left hj
      have hb : decide (key x.1 = some j) = false := by simp [hkey, hj]
      have h := choose_false (test := fun v => decide (key v = some j)) (p := body j) hb (ih hi')
      exact h.weaken (by simp only [List.length_cons]; omega)

theorem dispatch_fallback_runs {key : σ → Option I} {body : I → Procedure Γ σ}
    {fallback : Procedure Γ σ} {x y : Store Γ σ} {n : Nat} (is : List I)
    (hkey : ∀ i ∈ is, key x.1 ≠ some i) (hr : fallback.Runs x y n) :
    (dispatch key body fallback is).Runs x y (is.length + n) := by
  induction is with
  | nil => simpa [dispatch] using hr
  | cons i is ih =>
    have hb : decide (key x.1 = some i) = false := by simp [hkey i List.mem_cons_self]
    have h := choose_false (test := fun v => decide (key v = some i)) (p := body i) hb (ih (fun j hj => hkey j (List.mem_cons_of_mem _ hj)))
    have he : 1 + (is.length + n) = (i :: is).length + n := by
      simp only [List.length_cons]
      omega
    exact he ▸ h

end Control.Procedure
namespace TypedCall

variable {K σ ρ : Type} {Γ : K → Type} [DecidableEq K]

private def fixedSymbol (k : K) : Γ k ≃ Γ ((Function.Embedding.refl K) k) :=
  Equiv.refl _

omit [DecidableEq K] in
@[simp] theorem install_refl (s t : (k : K) → List (Γ k)) :
    install (Function.Embedding.refl K) fixedSymbol s t = t := by
  funext k
  have h := install_on (Function.Embedding.refl K) fixedSymbol s t k
  change install (Function.Embedding.refl K) fixedSymbol s t k = (t k).map id at h
  simpa only [List.map_id_fun, id_eq] using h

/-- Run code using selected registers and leave the remaining registers intact. -/
def overlay {τ : Type} (regs : τ ≃ σ × ρ) (p : Control.Procedure Γ σ) :
    Control.Procedure Γ τ :=
  procedure (Function.Embedding.refl K) fixedSymbol regs p

theorem overlay_runs {τ : Type} (regs : τ ≃ σ × ρ) (extra : ρ)
    (p : Control.Procedure Γ σ) {x y : Control.Store Γ σ} {n : Nat} (h : p.Runs x y n) :
    (overlay regs p).Runs (regs.symm (x.1, extra), x.2) (regs.symm (y.1, extra), y.2) n := by
  simpa only [overlay, install_refl] using
    procedure_runs (Function.Embedding.refl K) fixedSymbol regs p x.2 extra h

end TypedCall

namespace Control

open Turing.TM2.Stmt

variable {K σ : Type} [DecidableEq K] {Γ : K → Type}

/-- Inspect the input stack without consuming its first symbol. -/
def peekEOF (input : K) (record : σ → Bool → σ) : Procedure Γ σ :=
  Procedure.atom (peek input (fun v x => record v x.isNone) halt)

theorem peekEOF_runs (input : K) (record : σ → Bool → σ) (v : σ)
    (s : (k : K) → List (Γ k)) :
    (peekEOF input record).Runs (v, s) (record v (s input).head?.isNone, s) 1 :=
  Procedure.atom_runs _ rfl

/-- Replace the finite registers in a single transition. -/
def setRegisters (out : σ) : Procedure Γ σ :=
  Procedure.atom (load (fun _ => out) halt)

theorem setRegisters_runs (out v : σ) (s : (k : K) → List (Γ k)) :
    (setRegisters out).Runs (v, s) (out, s) 1 :=
  Procedure.atom_runs _ rfl

end Control

namespace Cleanup

open Control
open Turing.TM2.Stmt

variable {K σ : Type} [DecidableEq K] {Γ : K → Type}

abbrev Tapes (Γ : K → Type) := (k : K) → List (Γ k)

def erased (ks : List K) (s : Tapes Γ) : Tapes Γ :=
  fun k => if k ∈ ks then [] else s k

private theorem erased_nil (s : Tapes Γ) : erased [] s = s := by
  funext k
  simp [erased]

private theorem erased_step (k : K) (ks : List K) (s : Tapes Γ) :
    erased ks (Function.update s k []) = erased (k :: ks) s := by
  funext j
  by_cases hj : j ∈ ks
  · simp [erased, hj]
  · by_cases h : j = k
    · subst j; simp [erased]
    · simp [erased, hj, h]

def time (ks : List K) (s : Tapes Γ) : Nat :=
  (ks.map (fun k => (s k).length + 1)).sum + 2

private theorem clearChain (ks : List K) (hn : ks.Nodup)
    (v : σ) (b : Bool) (s : Tapes Γ) :
    Procedure.Chain (ks.map (StackOps.clear (Γ := Γ) (σ := σ)))
      ((v, b), s) ((v, if ks.isEmpty then b else false), erased ks s)
      ((ks.map fun k => (s k).length + 1).sum) := by
  induction ks generalizing s b with
  | nil =>
    simpa only [List.map_nil, List.isEmpty_nil, ite_true, erased_nil, List.sum_nil] using
      Procedure.Chain.nil ((v, b), s)
  | cons k ks ih =>
    obtain ⟨hnk, hks⟩ := List.nodup_cons.mp hn
    have ha := StackOps.clear_runs k v b s
    have hb := ih hks false (Function.update s k [])
    have he : ks.map (fun j => (Function.update s k [] j).length + 1) =
        ks.map (fun j => (s j).length + 1) := by
      apply List.map_congr_left
      intro j hj
      have hne : j ≠ k := by
        intro h
        exact hnk (h ▸ hj)
      rw [Function.update_of_ne hne]
    rw [he, erased_step] at hb
    simpa only [List.map_cons, List.sum_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      ite_self] using Procedure.Chain.cons ha hb

/-- Clear the designated stacks and return with fixed finite registers. -/
def clearKeys (keys : List K) (out : σ × Bool) : Procedure Γ (σ × Bool) :=
  (Procedure.sequence (keys.map StackOps.clear)).seq (setRegisters out)

theorem clearKeys_runs (keys : List K) (hn : keys.Nodup) (out : σ × Bool)
    (v : σ) (b : Bool) (s : Tapes Γ) :
    (clearKeys keys out).Runs ((v, b), s) (out, erased keys s) (time keys s) := by
  have h := Procedure.seq_runs (Procedure.sequence_runs (clearChain keys hn v b s))
    (setRegisters_runs out (v, if keys.isEmpty then b else false) (erased keys s))
  have ht : (keys.map (fun k => (s k).length + 1)).sum + 1 + 1 = time keys s := by
    simp [time, Nat.add_assoc]
  rw [ht] at h
  exact h

theorem erased_apply (ks : List K) (s : Tapes Γ) (k : K) :
    erased ks s k = if k ∈ ks then [] else s k := rfl

@[simp] theorem erased_apply_mem (ks : List K) (s : Tapes Γ) {k : K} (hk : k ∈ ks) :
    erased ks s k = [] := by simp [erased_apply, hk]

@[simp] theorem erased_apply_notMem (ks : List K) (s : Tapes Γ) {k : K} (hk : k ∉ ks) :
    erased ks s k = s k := by simp [erased_apply, hk]

theorem erased_all (ks : List K) (s : Tapes Γ) (hall : ∀ k, k ∈ ks) :
    erased ks s = fun _ => [] := by
  funext k
  simp [hall]

omit [DecidableEq K] in
theorem time_le (keys : List K) (s : Tapes Γ) (B : Nat)
    (h : ∀ k ∈ keys, (s k).length ≤ B) :
    time keys s ≤ keys.length * (B + 1) + 2 := by
  unfold time
  apply Nat.add_le_add_right
  induction keys with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h k List.mem_cons_self
    have hb := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    omega

end Cleanup
namespace TapeGrowth

open Turing.TM2

variable {K L σ : Type} {Γ : K → Type}

/-- Upper bound on the number of pushes within one TM2 statement. -/
def pushBudget : Stmt Γ L σ → Nat
  | .push _ _ q => pushBudget q + 1
  | .peek _ _ q => pushBudget q
  | .pop _ _ q => pushBudget q
  | .load _ q => pushBudget q
  | .branch _ q r => max (pushBudget q) (pushBudget r)
  | .goto _ | .halt => 0

variable [DecidableEq K]

theorem length_stepAux (q : Stmt Γ L σ) (v : σ) (s : ∀ k, List (Γ k)) (k : K) :
    ((stepAux q v s).stk k).length ≤ (s k).length + pushBudget q := by
  induction q generalizing s v with
  | push j f q ih =>
    simp only [stepAux, pushBudget]
    apply (ih _ _).trans
    by_cases h : k = j
    · subst j
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | peek j f q ih => exact ih _ _
  | pop j f q ih =>
    simp only [stepAux, pushBudget]
    apply (ih _ _).trans
    apply Nat.add_le_add_right
    by_cases h : k = j
    · subst j
      simp only [Function.update_self]
      simp
    · rw [Function.update_of_ne h]
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
    cases h : f v
    · simp only [stepAux, h, pushBudget]
      exact (ihr _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [stepAux, h, pushBudget]
      exact (ihq _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [pushBudget]
  | halt => simp [pushBudget]

theorem length_step (p : L → Stmt Γ L σ) (B : Nat) (hp : ∀ l, pushBudget (p l) ≤ B)
    {a b : Cfg Γ L σ} (hs : step p a = some b) (k : K) :
    (b.stk k).length ≤ (a.stk k).length + B := by
  rcases a with ⟨l, v, s⟩
  cases l with
  | none => simp at hs
  | some l =>
    simp only [step, Option.some.injEq] at hs
    subst b
    exact (length_stepAux (p l) v s k).trans (Nat.add_le_add_left (hp l) _)

private theorem iterate_empty {α : Type} (f : α → Option α) (n : Nat) :
    (flip bind f)^[n] (none : Option α) = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

theorem length_run (p : L → Stmt Γ L σ) (B : Nat) (hp : ∀ l, pushBudget (p l) ≤ B)
    {a b : Cfg Γ L σ} {n : Nat} (h : StateTransition.EvalsToInTime (step p) a (some b) n)
    (k : K) : (b.stk k).length ≤ (a.stk k).length + h.steps * B := by
  have aux (t : Nat) {a b : Cfg Γ L σ}
      (ht : (flip bind (step p))^[t] (some a) = some b) :
      (b.stk k).length ≤ (a.stk k).length + t * B := by
    induction t generalizing a with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht
      subst b
      simp
    | succ t ih =>
      rw [Function.iterate_succ_apply] at ht
      change (flip bind (step p))^[t] (step p a) = _ at ht
      cases hs : step p a with
      | none => rw [hs, iterate_empty] at ht; contradiction
      | some c =>
        rw [hs] at ht
        have hc := length_step p B hp hs k
        have hb := ih ht
        rw [Nat.succ_mul]
        omega
  exact aux h.steps h.evals_in_steps

/-- Every finite label set bounds the number of pushes in any transition. -/
def machineBudget [Fintype L] (p : L → Stmt Γ L σ) : Nat :=
  Finset.univ.sup (fun l => pushBudget (p l))

/-- One stack gains at most a constant number of cells per TM2 transition.
In particular, a time bound on a parser also bounds its leftover junk on
rejection, allowing a separate certified cleanup. -/
theorem length_run_of_time [Fintype L] (p : L → Stmt Γ L σ)
    {a b : Cfg Γ L σ} {n : Nat} (h : StateTransition.EvalsToInTime (step p) a (some b) n)
    (k : K) : (b.stk k).length ≤ (a.stk k).length + n * machineBudget p := by
  apply (length_run p (machineBudget p) (fun l => Finset.le_sup (f := fun i => pushBudget (p i))
    (Finset.mem_univ l)) h k).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _

end TapeGrowth
namespace UnaryScan

open TimeModelSpec (unary readUnary)
open private readUnary_exact unary_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

inductive Stack
  | input | counter
  deriving DecidableEq

instance : Fintype Stack := ⟨{.input, .counter}, by intro k; cases k <;> simp⟩

abbrev Stmt := Turing.TM2.Stmt (fun _ : Stack => Bool) Unit (Option Bool)
abbrev Cfg := Turing.TM2.Cfg (fun _ : Stack => Bool) Unit (Option Bool)

open Turing.TM2.Stmt

def program (_ : Unit) : Stmt :=
  pop .input (fun _ b => b) <|
    branch (fun b => b == some true)
      (push .counter (fun _ => true) (goto fun _ => ())) halt

def tapes (input counter : Word) : Stack → Word
  | .input => input
  | .counter => counter

@[simp] private theorem tapes_input (w c : Word) : tapes w c .input = w := rfl
@[simp] private theorem tapes_counter (w c : Word) : tapes w c .counter = c := rfl

@[simp] private theorem set_input (w c v : Word) :
    Function.update (tapes w c) Stack.input v = tapes v c := by
  funext k
  cases k <;> rfl

@[simp] private theorem set_counter (w c v : Word) :
    Function.update (tapes w c) Stack.counter v = tapes w v := by
  funext k
  cases k <;> rfl

private def start (status : Option Bool) (w : Word) (n : Nat) : Cfg :=
  ⟨some (), status, tapes w (List.replicate n true)⟩

private def stop (status : Option Bool) (w : Word) (n : Nat) : Cfg :=
  ⟨none, status, tapes w (List.replicate n true)⟩

private theorem accepted_run (k n : Nat) (tail : Word) (status : Option Bool) :
    Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step program)
      (start status (unary k ++ tail) n) (some (stop (some false) tail (k + n))) (k + 1)) := by
  induction k generalizing n status with
  | zero =>
    refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
    change Turing.TM2.step program (start status (unary 0 ++ tail) n) =
      some (stop (some false) tail (0 + n))
    simp [program, unary, start, stop]
  | succ k ih =>
    have hs : StateTransition.EvalsToInTime (Turing.TM2.step program)
        (start status (unary (k + 1) ++ tail) n)
        (some (start (some true) (unary k ++ tail) (n + 1))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      change Turing.TM2.step program (start status (unary (k + 1) ++ tail) n) =
        some (start (some true) (unary k ++ tail) (n + 1))
      simp [program, unary, start, List.replicate_succ]
    obtain ⟨hr⟩ := ih (n + 1) (some true)
    have he : k + (n + 1) = k + 1 + n := by omega
    rw [he] at hr
    exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hs hr⟩

private theorem allTrue_of_failed {w : Word} (h : readUnary w = none) :
    w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp [readUnary] at h
    · have hr : readUnary w = none := by
        cases hs : readUnary w
        · rfl
        · simp [readUnary, hs] at h
      simpa only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] using ih hr

private theorem rejected_run (k n : Nat) (status : Option Bool) :
    Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step program)
      (start status (List.replicate k true) n) (some (stop none [] (k + n))) (k + 1)) := by
  induction k generalizing n status with
  | zero =>
    refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
    change Turing.TM2.step program (start status (List.replicate 0 true) n) =
      some (stop none [] (0 + n))
    simp [program, start, stop]
  | succ k ih =>
    have hs : StateTransition.EvalsToInTime (Turing.TM2.step program)
        (start status (List.replicate (k + 1) true) n)
        (some (start (some true) (List.replicate k true) (n + 1))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      change Turing.TM2.step program (start status (List.replicate (k + 1) true) n) =
        some (start (some true) (List.replicate k true) (n + 1))
      simp [program, start, List.replicate_succ]
    obtain ⟨hr⟩ := ih (n + 1) (some true)
    have he : k + (n + 1) = k + 1 + n := by omega
    rw [he] at hr
    exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hs hr⟩

/-- Read one unary field into an initially empty counter. The transition
after the terminator distinguishes a complete field from end of input. -/
theorem runs (w : Word) :
    Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step program)
      ⟨some (), none, tapes w []⟩
      (some (match readUnary w with
        | none => ⟨none, none, tapes [] (List.replicate w.length true)⟩
        | some (n, tail) => ⟨none, some false, tapes tail (List.replicate n true)⟩))
      (w.length + 1)) := by
  cases h : readUnary w with
  | none =>
    change Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step program)
      (start none w 0) (some (stop none [] w.length)) (w.length + 1))
    have hr := rejected_run w.length 0 none
    simpa only [Nat.add_zero, ← allTrue_of_failed h] using hr
  | some value =>
    obtain ⟨n, tail⟩ := value
    change Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step program)
      (start none w 0) (some (stop (some false) tail n)) (w.length + 1))
    have hw := readUnary_exact.mp h
    obtain ⟨hr⟩ := accepted_run n 0 tail none
    rw [← hw, Nat.add_zero] at hr
    refine ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans ?_⟩⟩
    rw [hw, List.length_append, unary_length]
    omega


def procedure : Control.Procedure (fun _ : Stack => Bool) (Option Bool) where
  Label := Unit
  entry := ()
  code := program

theorem procedure_runs (w : Word) :
    procedure.Runs (none, tapes w [])
      (match readUnary w with
        | none => (none, tapes [] (List.replicate w.length true))
        | some (n, tail) => (some false, tapes tail (List.replicate n true))) (w.length + 1) := by
  cases h : readUnary w with
  | none => simpa only [h, Control.Procedure.Runs, procedure, Control.config] using runs w
  | some out =>
    rcases out with ⟨n, tail⟩
    simpa only [h, Control.Procedure.Runs, procedure, Control.config] using runs w

end UnaryScan
namespace ScalarCells

/-- The dictionary index lies in finite control. For fixed m there is a
separate table for every allowed prime, including primes of empty blocks. -/
def PrimeCode (m : Nat) := {p : Fin m // p.val.Prime ∧ p.val ∣ m - 1}

instance (m : Nat) : Fintype (PrimeCode m) :=
  inferInstanceAs (Fintype {p : Fin m // p.val.Prime ∧ p.val ∣ m - 1})

def readPrime (m p : Nat) : Option (PrimeCode m) :=
  if h : p < m then
    if hp : p.Prime ∧ p ∣ m - 1 then some ⟨⟨p, h⟩, hp⟩ else none
  else none

theorem readPrime_exact {m p : Nat} (hm : 3 ≤ m) :
    (readPrime m p).isSome ↔ p.Prime ∧ p ∣ m - 1 := by
  unfold readPrime
  split
  · split <;> simp_all [Option.isSome]
  · next h =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hp
    have := Nat.le_of_dvd (by omega : 0 < m - 1) hp.2
    omega

def encodeScalar {m : Nat} (p : PrimeCode m) (a : ZMod p.val.val) : Fin m := by
  haveI : NeZero p.val.val := ⟨p.property.1.ne_zero⟩
  exact ⟨a.val, (ZMod.val_lt a).trans p.val.isLt⟩

end ScalarCells

namespace BoundedUnary

variable {K Λ : Type} [DecidableEq K]

abbrev Stmt (K Λ : Type) := Turing.TM2.Stmt (fun _ : K => Bool) Λ (Option Bool)
abbrev Cfg (K Λ : Type) := Turing.TM2.Cfg (fun _ : K => Bool) Λ (Option Bool)

open Turing.TM2.Stmt

/-- Scan one unary field in finite control. Values outside the fixed range
branch to rejection as soon as the bound is reached. -/
def program {bound : Nat} (input : K) (again valid : Fin bound → Λ) (invalid : Λ)
    (n : Fin bound) : Stmt K Λ :=
  pop input (fun _ b => b)
    (branch (· == some true)
      (if h : n.val + 1 < bound then goto fun _ => again ⟨n.val + 1, h⟩ else goto fun _ => invalid)
      (goto fun b => if b == some false then valid n else invalid))

def readFrom {bound : Nat} (n : Fin bound) : Word → Option (Fin bound × Word)
  | [] => none
  | false :: w => some (n, w)
  | true :: w =>
    if h : n.val + 1 < bound then readFrom ⟨n.val + 1, h⟩ w else none

theorem readFrom_eq {bound : Nat} (n : Fin bound) (w : Word) :
    readFrom n w = (readUnary w).bind fun (k, tail) =>
      if h : n.val + k < bound then some (⟨n.val + k, h⟩, tail) else none := by
  induction w generalizing n with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp [readFrom, readUnary, n.isLt]
    · cases hr : readUnary w with
      | none =>
        by_cases h : n.val + 1 < bound
        · simp [readFrom, readUnary, hr, h, ih]
        · simp [readFrom, readUnary, hr, h]
      | some x =>
        obtain ⟨k, tail⟩ := x
        by_cases h : n.val + 1 < bound
        · have he : n.val + 1 + k = n.val + (k + 1) := by omega
          simp [readFrom, readUnary, h, ih, hr, he]
        · have h' : ¬ n.val + (k + 1) < bound := by omega
          simp [readFrom, readUnary, h, hr, h']

theorem readFrom_zero {bound : Nat} (h : 0 < bound) (w : Word) :
    readFrom ⟨0, h⟩ w = readIndex bound w := by
  rw [readFrom_eq]
  simp [readIndex, bind, pure]

theorem readFrom_finZero (bound : Nat) (w : Word) :
    readFrom (0 : Fin (bound + 1)) w = readIndex (bound + 1) w :=
  (congrArg (fun n => readFrom n w) (show (0 : Fin (bound + 1)) =
    ⟨0, Nat.zero_lt_succ bound⟩ from Fin.ext (by simp))).trans
    (readFrom_zero (Nat.zero_lt_succ bound) w)

abbrev Runs {C : Type} (step : C → Option C) (a b : C) (t : Nat) :=
  Nonempty (StateTransition.EvalsToInTime step a (some b) t)

theorem one {C : Type} {step : C → Option C} {a b : C} (h : step a = some b) :
    Runs step a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem append {C : Type} {step : C → Option C} {a b c : C} {s t U : Nat}
    (ha : Runs step a b s) (hb : Runs step b c t) (h : s + t ≤ U) :
    Runs step a c U := by
  obtain ⟨a'⟩ := ha
  obtain ⟨b'⟩ := hb
  let r := StateTransition.EvalsToInTime.trans step s t a b _ a' b'
  exact ⟨⟨r.toEvalsTo, r.steps_le_m.trans (by omega)⟩⟩

def atLabel (input : K) (frame : K → Word) (l : Λ) (status : Option Bool) (w : Word) : Cfg K Λ :=
  ⟨some l, status, Function.update frame input w⟩

variable {bound : Nat} (prog : Λ → Stmt K Λ) (input : K)
  (again valid : Fin bound → Λ) (invalid : Λ)
  (hprog : ∀ n, prog (again n) = program input again valid invalid n)

include hprog

private theorem step_empty (frame : K → Word) (n : Fin bound) (status : Option Bool) :
    Turing.TM2.step prog (atLabel input frame (again n) status []) =
      some (atLabel input frame invalid none []) := by
  simp [atLabel, hprog, program, Function.update_idem]

private theorem step_delimiter (frame : K → Word) (n : Fin bound) (status : Option Bool)
    (w : Word) :
    Turing.TM2.step prog (atLabel input frame (again n) status (false :: w)) =
      some (atLabel input frame (valid n) (some false) w) := by
  simp [atLabel, hprog, program, Function.update_idem]

private theorem step_tick (frame : K → Word) (n : Fin bound) (status : Option Bool)
    (w : Word) (hn : n.val + 1 < bound) :
    Turing.TM2.step prog (atLabel input frame (again n) status (true :: w)) =
      some (atLabel input frame (again ⟨n.val + 1, hn⟩) (some true) w) := by
  simp [atLabel, hprog, program, Function.update_idem, hn]

private theorem step_overflow (frame : K → Word) (n : Fin bound) (status : Option Bool)
    (w : Word) (hn : ¬ n.val + 1 < bound) :
    Turing.TM2.step prog (atLabel input frame (again n) status (true :: w)) =
      some (atLabel input frame invalid (some true) w) := by
  simp [atLabel, hprog, program, Function.update_idem, hn]

/-- A field scan can run inside an arbitrary caller that provides its continuation
labels. It changes only the input stack and reports a malformed field even on
truncated input. -/
theorem runs (frame : K → Word) (n : Fin bound) (status : Option Bool) (w : Word) :
    match readFrom n w with
    | some (a, tail) =>
      tail.length ≤ w.length ∧
        Runs (Turing.TM2.step prog) (atLabel input frame (again n) status w)
          (atLabel input frame (valid a) (some false) tail) (w.length + 1)
    | none =>
      ∃ status' tail, tail.length ≤ w.length ∧
        Runs (Turing.TM2.step prog) (atLabel input frame (again n) status w)
          (atLabel input frame invalid status' tail) (w.length + 1) := by
  induction w generalizing n status with
  | nil =>
    exact ⟨none, [], le_rfl, one (step_empty prog input again valid invalid hprog frame n status)⟩
  | cons b w ih =>
    cases b
    · refine ⟨by simp, ?_⟩
      obtain ⟨r⟩ := one (step_delimiter prog input again valid invalid hprog frame n status w)
      exact ⟨⟨r.toEvalsTo, r.steps_le_m.trans (by simp)⟩⟩
    · by_cases h : n.val + 1 < bound
      · let k : Fin bound := ⟨n.val + 1, h⟩
        have hs := one (step_tick prog input again valid invalid hprog frame n status w h)
        have hi := ih k (some true)
        simp only [readFrom, dite_eq_left h]
        cases hr : readFrom k w with
        | none =>
          rw [hr] at hi
          obtain ⟨v, tail, hl, ht⟩ := hi
          exact ⟨v, tail, by simp; omega, append hs ht (by simp; omega)⟩
        | some r =>
          obtain ⟨a, tail⟩ := r
          rw [hr] at hi
          exact ⟨by simp; omega, append hs hi.2 (by simp; omega)⟩
      · simp only [readFrom, dite_eq_right h]
        refine ⟨some true, w, by simp, ?_⟩
        obtain ⟨r⟩ := one (step_overflow prog input again valid invalid hprog frame n status w h)
        exact ⟨⟨r.toEvalsTo, r.steps_le_m.trans (by simp)⟩⟩

end BoundedUnary

namespace ShapeScan

open BoundedUnary (Runs atLabel one append)
open Turing.TM2.Stmt

/-- The input has key `none`. For a present prime the corresponding private
stack holds a false presence marker followed by its dimension in unary.
An absent prime has an empty stack even when some other dimension is zero. -/
abbrev Stack (m : Nat) := Option (Fin m)

inductive Label (m : Nat)
  | tag (n : Fin 5) | tagDone (n : Fin 5)
  | count (n : Fin (m + 1)) | countDone (n : Fin (m + 1))
  | block (n last : Fin (m + 1))
  | prime (n last p : Fin (m + 1)) | primeDone (n last p : Fin (m + 1))
  | dimension (n : Fin (m + 1)) (p : Fin m)
  | invalid
  deriving DecidableEq, Fintype

abbrev Stmt (m : Nat) := BoundedUnary.Stmt (Stack m) (Label m)
abbrev Cfg (m : Nat) := BoundedUnary.Cfg (Stack m) (Label m)

private def down {m : Nat} (n : Fin (m + 1)) : Fin (m + 1) :=
  ⟨n.val - 1, (Nat.sub_le ..).trans_lt n.isLt⟩

private def liftPrime {m : Nat} (p : Fin m) : Fin (m + 1) :=
  p.castSucc

private def jump {m : Nat} (l : Label m) : Stmt m := goto fun _ => l

private def reject {m : Nat} : Stmt m := load (fun _ => none) halt

def program {m : Nat} : Label m → Stmt m
  | .tag n => BoundedUnary.program none .tag .tagDone .invalid n
  | .tagDone n => if n.val = 4 then jump (.count 0) else jump .invalid
  | .count n => BoundedUnary.program none .count .countDone .invalid n
  | .countDone n => jump (.block n 0)
  | .block n last =>
    if n.val = 0 then load (fun _ => some false) halt else jump (.prime n last 0)
  | .prime n last p =>
    BoundedUnary.program none (.prime n last) (.primeDone n last) .invalid p
  | .primeDone n last p =>
    match ScalarCells.readPrime m p.val with
    | some q =>
      if last.val < q.val.val then jump (.dimension (down n) q.val) else jump .invalid
    | none => jump .invalid
  | .dimension n p =>
    pop none (fun _ b => b)
      (branch (· == some true)
        (push (some p) (fun _ => true) (jump (.dimension n p)))
        (branch (· == some false)
          (push (some p) (fun _ => false) (jump (.block n (liftPrime p))))
          (jump .invalid)))
  | .invalid => reject

def start {m : Nat} (w : Word) : Cfg m :=
  atLabel none (fun _ => []) (.tag 0) none w

private abbrev step {m : Nat} := Turing.TM2.step (program (m := m))

private def atPhase {m : Nat} := atLabel (Λ := Label m) (none : Stack m)

def result {m : Nat} (valid : Bool) (frame : Stack m → Word) (w : Word) : Cfg m :=
  ⟨none, if valid then some false else none, Function.update frame none w⟩

private def storeDim {m : Nat} (frame : Stack m → Word) (p : Fin m) (d : Nat) : Stack m → Word :=
  Function.update frame (some p) (false :: (List.replicate d true ++ frame (some p)))

private theorem storeDim_zero {m : Nat} (frame : Stack m → Word) (p : Fin m) :
    storeDim frame p 0 = Function.update frame (some p) (false :: frame (some p)) := rfl

private theorem storeDim_incr {m : Nat} (frame : Stack m → Word) (p : Fin m) (d : Nat) :
    storeDim (Function.update frame (some p) (true :: frame (some p))) p d =
      storeDim frame p (d + 1) := by
  simp only [storeDim, Function.update_self, Function.update_idem, List.replicate_add, List.replicate_one,
    List.append_assoc, List.singleton_append]

private theorem dimension_runs {m : Nat} (n : Fin (m + 1)) (p : Fin m)
    (frame : Stack m → Word) (status : Option Bool) (w : Word) :
    match readUnary w with
    | some (d, tail) =>
      tail.length ≤ w.length ∧
        Runs step (atPhase frame (.dimension n p) status w)
          (atPhase (storeDim frame p d) (.block n (liftPrime p)) (some false) tail) (w.length + 1)
    | none =>
      ∃ frame' : Stack m → Word,
        Runs step (atPhase frame (.dimension n p) status w)
          (atPhase frame' .invalid none []) (w.length + 1) := by
  induction w generalizing frame status with
  | nil =>
    refine ⟨frame, one ?_⟩
    simp [atPhase, atLabel, program, jump, Function.update_idem]
  | cons b w ih =>
    cases b
    · refine ⟨by simp, ?_⟩
      have hs : step (atPhase frame (.dimension n p) status (false :: w)) =
          some (atPhase (storeDim frame p 0) (.block n (liftPrime p)) (some false) w) := by
        simp [atPhase, atLabel, program, jump, storeDim_zero]
        exact Function.update_comm (Option.some_ne_none _).symm _ _ _
      obtain ⟨h⟩ := one hs
      exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (by simp)⟩⟩
    · let frame₁ := Function.update frame (some p) (true :: frame (some p))
      have hs : step (atPhase frame (.dimension n p) status (true :: w)) =
          some (atPhase frame₁ (.dimension n p) (some true) w) := by
        simp [atPhase, atLabel, program, jump, frame₁]
        exact Function.update_comm (Option.some_ne_none _).symm _ _ _
      have hi := ih frame₁ (some true)
      cases hr : readUnary w with
      | none =>
        simp only [hr, readUnary, Option.map_none] at hi ⊢
        obtain ⟨frame', hi⟩ := hi
        exact ⟨frame', append (one hs) hi (by simp; omega)⟩
      | some a =>
        obtain ⟨d, tail⟩ := a
        simp only [hr] at hi
        simp only [readUnary, hr, Option.map_some]
        have hf : storeDim frame₁ p d = storeDim frame p (d + 1) := storeDim_incr frame p d
        rw [hf] at hi
        exact ⟨by simp; omega, append (one hs) hi.2 (by simp; omega)⟩


private def readBlocks (m : Nat) (last : Nat) : Nat → Word → Option (Shape × Word)
  | 0, w => some ([], w)
  | n + 1, w => do
    let (a, rest) ← readIndex (m + 1) w
    let p ← ScalarCells.readPrime m a.val
    if last < p.val.val then
      let (d, tail) ← readUnary rest
      let (blocks, suffix) ← readBlocks m p.val.val n tail
      return ((p.val.val, d) :: blocks, suffix)
    else none

private def storeBlock {m : Nat} (frame : Stack m → Word) (b : Nat × Nat) :
    Stack m → Word :=
  if h : b.1 < m then storeDim frame ⟨b.1, h⟩ b.2 else frame

def storeShape {m : Nat} (frame : Stack m → Word) (s : Shape) : Stack m → Word :=
  s.foldl storeBlock frame

private theorem reject_runs {m : Nat} (frame : Stack m → Word) (v : Option Bool) (w : Word) :
    Runs step (atPhase frame .invalid v w) (result false frame w) 1 :=
  one (by simp [atPhase, atLabel, program, reject, result])

def Parsed {m : Nat} (initial : Cfg m) (frame : Stack m → Word)
    (parse : Option (Shape × Word)) (t : Nat) : Prop :=
  match parse with
  | some (shape, tail) => Runs step initial (result true (storeShape frame shape) tail) t
  | none => ∃ frame' tail, Runs step initial (result false frame' tail) t

private theorem Parsed.prepend {m : Nat} {a b : Cfg m} {frame : Stack m → Word}
    {parse : Option (Shape × Word)} {s t U : Nat}
    (h₁ : Runs step a b s) (h₂ : Parsed b frame parse t) (h : s + t ≤ U) :
    Parsed a frame parse U := by
  cases parse with
  | none =>
    obtain ⟨frame', tail, hr⟩ := h₂
    exact ⟨frame', tail, append h₁ hr h⟩
  | some answer => exact append h₁ h₂ h

private theorem blocks_runs {m : Nat} (N n : Nat) (hn : n < m + 1) (last : Fin (m + 1))
    (frame : Stack m → Word) (v : Option Bool) (w : Word) (hl : w.length ≤ N) :
    Parsed (atPhase frame (.block ⟨n, hn⟩ last) v w) frame
      (readBlocks m last.val n w) ((n + 1) * (2 * N + 4)) := by
  induction n generalizing last frame v w with
  | zero =>
    have h : step (atPhase frame (.block ⟨0, hn⟩ last) v w) = some (result true frame w) := by
      simp [atPhase, atLabel, program, result]
    obtain ⟨h⟩ := one h
    exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩⟩
  | succ n ih =>
    let remaining : Fin (m + 1) := ⟨n + 1, hn⟩
    let budget := (n + 1) * (2 * N + 4)
    have hbudget : (n + 1 + 1) * (2 * N + 4) = budget + (2 * N + 4) := Nat.succ_mul ..
    have hblock : Runs step (atPhase frame (.block remaining last) v w)
        (atPhase frame (.prime remaining last 0) v w) 1 :=
      one (by simp [remaining, atPhase, atLabel, program, jump])
    have hp := BoundedUnary.runs program none (.prime remaining last)
      (.primeDone remaining last) .invalid (fun a => rfl) frame 0 v w
    rw [BoundedUnary.readFrom_finZero] at hp
    change Parsed (atPhase frame (.block remaining last) v w) frame _
      ((n + 1 + 1) * (2 * N + 4))
    rw [hbudget]
    cases hread : readIndex (m + 1) w with
    | none =>
      rw [hread] at hp
      obtain ⟨v', tail, _, hp⟩ := hp
      simp only [readBlocks, hread, bind, Option.bind_none]
      exact ⟨frame, tail, append hblock (append hp (reject_runs frame v' tail)
        (show w.length + 1 + 1 ≤ w.length + 2 by omega)) (by omega)⟩
    | some pair =>
      obtain ⟨a, rest⟩ := pair
      rw [hread] at hp
      obtain ⟨hrest, hscan⟩ := hp
      have hprefix : Runs step (atPhase frame (.block remaining last) v w)
          (atPhase frame (.primeDone remaining last a) (some false) rest) (w.length + 2) :=
        append hblock hscan (by omega)
      cases hprime : ScalarCells.readPrime m a.val with
      | none =>
        have hbad : Runs step (atPhase frame (.primeDone remaining last a) (some false) rest)
            (atPhase frame .invalid (some false) rest) 1 :=
          one (by simp [atPhase, atLabel, program, jump, hprime])
        simp only [readBlocks, hread, bind, Option.bind_some, hprime, Option.bind_none]
        exact ⟨frame, rest, append hprefix (append hbad (reject_runs frame (some false) rest)
          (show 1 + 1 ≤ 2 by omega)) (by omega)⟩
      | some p =>
        by_cases horder : last.val < p.val.val
        · have h' : n < m + 1 := by omega
          have hdown : down remaining = (⟨n, h'⟩ : Fin (m + 1)) := by
            apply Fin.ext
            simp [down, remaining]
          have hdim : Runs step (atPhase frame (.primeDone remaining last a) (some false) rest)
              (atPhase frame (.dimension ⟨n, h'⟩ p.val) (some false) rest) 1 :=
            one (by simp [atPhase, atLabel, program, jump, hprime, horder, hdown])
          have hprefix' : Runs step (atPhase frame (.block remaining last) v w)
              (atPhase frame (.dimension ⟨n, h'⟩ p.val) (some false) rest) (w.length + 3) :=
            append hprefix hdim (by omega)
          have hdimscan := dimension_runs ⟨n, h'⟩ p.val frame (some false) rest
          cases hd : readUnary rest with
          | none =>
            rw [hd] at hdimscan
            obtain ⟨frame', hr⟩ := hdimscan
            simp only [readBlocks, hread, bind, Option.bind_some, hprime, ite_eq_left horder,
              hd, Option.bind_none]
            exact ⟨frame', [], append hprefix' (append hr (reject_runs frame' none [])
              (show rest.length + 1 + 1 ≤ rest.length + 2 by omega))
              (by
                have hb : 4 ≤ budget := by
                  change 4 ≤ (n + 1) * (2 * N + 4)
                  rw [Nat.succ_mul]
                  omega
                omega)⟩
          | some dt =>
            obtain ⟨d, tail⟩ := dt
            rw [hd] at hdimscan
            obtain ⟨htail, hrun⟩ := hdimscan
            have hfold := ih h' (liftPrime p.val) (storeDim frame p.val d) (some false) tail
              (htail.trans (hrest.trans hl))
            have hprefix'' : Runs step (atPhase frame (.block remaining last) v w)
                (atPhase (storeDim frame p.val d) (.block ⟨n, h'⟩ (liftPrime p.val))
                  (some false) tail) (2 * N + 4) :=
              append hprefix' hrun (by omega)
            have hr := Parsed.prepend hprefix'' hfold (show 2 * N + 4 + budget ≤ _ by
              exact (Nat.add_comm _ _).le)
            simp only [readBlocks, hread, bind, Option.bind_some, hprime, ite_eq_left horder, hd]
            cases hrec : readBlocks m p.val.val n tail with
            | none =>
              simp only [liftPrime, Fin.val_castSucc, hrec] at hr
              exact hr
            | some pair =>
              obtain ⟨shape, suffix⟩ := pair
              simp only [liftPrime, Fin.val_castSucc, hrec] at hr
              simpa [Parsed, storeShape, storeBlock, p.val.isLt, pure] using hr
        · have hbad : Runs step (atPhase frame (.primeDone remaining last a) (some false) rest)
            (atPhase frame .invalid (some false) rest) 1 :=
            one (by simp [atPhase, atLabel, program, jump, hprime, horder])
          simp only [readBlocks, hread, bind, Option.bind_some, hprime, ite_eq_right horder]
          exact ⟨frame, rest, append hprefix (append hbad (reject_runs frame (some false) rest)
            (show 1 + 1 ≤ 2 by omega)) (by omega)⟩


def readHeader (m : Nat) (w : Word) : Option (Shape × Word) := do
  let (tag, rest) ← readIndex 5 w
  if tag.val = 4 then
    let (count, tail) ← readIndex (m + 1) rest
    readBlocks m 0 count.val tail
  else none

/-- The header reader leaves the equation count and remaining word untouched.
Its bound is linear in the bit length for each fixed modulus. -/
theorem runs (m : Nat) (w : Word) :
    Parsed (start (m := m) w) (fun _ => []) (readHeader m w) ((m + 2) * (2 * w.length + 4)) := by
  let frame : Stack m → Word := fun _ => []
  let budget := 2 * w.length + 4
  have htag := BoundedUnary.runs program none .tag .tagDone .invalid (fun _ => rfl) frame 0 none w
  have hz : BoundedUnary.readFrom (0 : Fin 5) w = readIndex 5 w :=
    BoundedUnary.readFrom_finZero 4 w
  rw [hz] at htag
  have hbudget : (m + 2) * budget = (m + 1) * budget + budget := Nat.succ_mul ..
  change Parsed (start w) frame (readHeader m w) ((m + 2) * budget)
  rw [hbudget]
  have hw : w.length + 2 ≤ budget := by dsimp [budget]; omega
  cases hread : readIndex 5 w with
  | none =>
    rw [hread] at htag
    obtain ⟨v, tail, _, htag⟩ := htag
    simp only [readHeader, hread, bind, Option.bind_none]
    exact ⟨frame, tail, append htag (reject_runs frame v tail) (by omega)⟩
  | some tagRest =>
    obtain ⟨tag, rest⟩ := tagRest
    rw [hread] at htag
    obtain ⟨hrest, htag⟩ := htag
    by_cases ht : tag.val = 4
    · have hd : Runs step (atPhase frame (.tagDone tag) (some false) rest)
          (atPhase frame (.count 0) (some false) rest) 1 :=
        one (by simp [atPhase, atLabel, program, ht, jump])
      have hprefix : Runs step (start w) (atPhase frame (.count 0) (some false) rest) (w.length + 2) :=
        append htag hd (by omega)
      have hc := BoundedUnary.runs program none .count .countDone .invalid (fun _ => rfl)
        frame 0 (some false) rest
      rw [BoundedUnary.readFrom_finZero] at hc
      simp only [readHeader, hread, bind, Option.bind_some, ite_eq_left ht]
      cases hcount : readIndex (m + 1) rest with
      | none =>
        rw [hcount] at hc
        obtain ⟨v, tail, _, hc⟩ := hc
        simp only [Option.bind_none]
        have hfail : Runs step (atPhase frame (.count 0) (some false) rest)
            (result false frame tail) (rest.length + 2) :=
          append hc (reject_runs frame v tail) (by omega)
        exact ⟨frame, tail, append hprefix hfail (by dsimp [budget]; omega)⟩
      | some countTail =>
        obtain ⟨count, tail⟩ := countTail
        rw [hcount] at hc
        obtain ⟨htail, hc⟩ := hc
        simp only [Option.bind_some]
        have hd : Runs step (atPhase frame (.countDone count) (some false) tail)
            (atPhase frame (.block count 0) (some false) tail) 1 :=
          one (by simp [atPhase, atLabel, program, jump])
        have hcounts : Runs step (atPhase frame (.count 0) (some false) rest)
            (atPhase frame (.block count 0) (some false) tail) (rest.length + 2) :=
          append hc hd (by omega)
        have hprefix' : Runs step (start w) (atPhase frame (.block count 0) (some false) tail) budget :=
          append hprefix hcounts (by dsimp [budget]; omega)
        have hblocks := blocks_runs w.length count.val count.isLt 0 frame (some false) tail
          (htail.trans hrest)
        have hle : (count.val + 1) * budget ≤ (m + 1) * budget :=
          Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_of_lt_succ count.isLt))
        exact Parsed.prepend hprefix' hblocks (by
          change budget + (count.val + 1) * budget ≤ _
          omega)
    · have hd : Runs step (atPhase frame (.tagDone tag) (some false) rest)
          (atPhase frame .invalid (some false) rest) 1 :=
        one (by simp [atPhase, atLabel, program, ht, jump])
      simp only [readHeader, hread, bind, Option.bind_some, ite_eq_right ht]
      exact ⟨frame, rest, append htag (append hd (reject_runs frame (some false) rest)
        (show 1 + 1 ≤ 2 by omega)) (by dsimp [budget]; omega)⟩


private theorem readPrime_val {m a : Nat} {p : ScalarCells.PrimeCode m}
    (hp : ScalarCells.readPrime m a = some p) : p.val.val = a := by
  unfold ScalarCells.readPrime at hp
  split at hp
  · split at hp
    · injection hp with h
      rw [← h]
    · contradiction
  · contradiction

private theorem readPrime_exists {m a : Nat} (hm : 3 ≤ m) (ha : a.Prime ∧ a ∣ m - 1) :
    ∃ p, ScalarCells.readPrime m a = some p := by
  have h := (ScalarCells.readPrime_exact hm).mpr ha
  cases hp : ScalarCells.readPrime m a with
  | none => simp [hp] at h
  | some p => exact ⟨p, rfl⟩

private theorem validShape_cons {m : Nat} {b : Nat × Nat} {s : Shape} :
    ValidShape m (b :: s) ↔
      (b.1.Prime ∧ b.1 ∣ m - 1) ∧ ValidShape m s ∧ ∀ a ∈ s, b.1 < a.1 := by
  constructor
  · intro h
    have hp := List.pairwise_cons.mp h.1
    exact ⟨h.2 b (List.mem_cons_self ..), ⟨hp.2, fun a ha => h.2 a (List.mem_cons_of_mem _ ha)⟩,
      fun a ha => hp.1 _ (List.mem_map_of_mem ha)⟩
  · rintro ⟨hp, hs, hl⟩
    refine ⟨List.pairwise_cons.mpr ⟨?_, hs.1⟩, ?_⟩
    · intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact hl c hc
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact hp
      · exact hs.2 a h

private theorem readBlocks_sound {m n last : Nat} {w tail : Word} {s : Shape}
    (h : readBlocks m last n w = some (s, tail)) :
    s.length = n ∧ w = s.flatMap writeBlock ++ tail ∧
      ValidShape m s ∧ ∀ b ∈ s, last < b.1 := by
  induction n generalizing s last w tail with
  | zero =>
    simp only [readBlocks, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ValidShape]
  | succ n ih =>
    simp only [readBlocks, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, rest⟩, ha, p, hp, h⟩ := h
    by_cases hlt : last < p.val.val
    · simp only [ite_eq_left hlt, Option.bind_eq_some_iff, pure, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨⟨d, mid⟩, hd, ⟨shape, suffix⟩, hs, rfl, rfl⟩ := h
      obtain ⟨hn, hw, hvs, hprev⟩ := ih hs
      have he : p.val.val = a.val := readPrime_val hp
      refine ⟨by simp [hn], ?_, validShape_cons.mpr ⟨p.property, hvs, hprev⟩, ?_⟩
      · change mid = shape.flatMap writeBlock ++ suffix at hw
        change w = ((p.val.val, d) :: shape).flatMap writeBlock ++ suffix
        rw [readIndex_exact.mp ha, readUnary_exact.mp hd, hw, ← he]
        simp [writeBlock, List.append_assoc]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hlt
        · exact hlt.trans (hprev b hb)
    · simp [hlt] at h

private theorem readBlocks_complete {m : Nat} (hm : 3 ≤ m) {s : Shape} {last : Nat}
    (hv : ValidShape m s) (hprev : ∀ b ∈ s, last < b.1) (tail : Word) :
    readBlocks m last s.length (s.flatMap writeBlock ++ tail) = some (s, tail) := by
  induction s generalizing last with
  | nil => rfl
  | cons b s ih =>
    obtain ⟨p, d⟩ := b
    obtain ⟨hp, hs, horder⟩ := validShape_cons.mp hv
    obtain ⟨q, hq⟩ := readPrime_exists hm hp
    have hval : q.val.val = p := readPrime_val hq
    let a : Fin (m + 1) := liftPrime q.val
    let suffix := s.flatMap writeBlock ++ tail
    have ha : readIndex (m + 1) (unary p ++ (unary d ++ suffix)) =
        some (a, unary d ++ suffix) := readIndex_exact.mpr (by simp [a, liftPrime, hval])
    have hd : readUnary (unary d ++ suffix) = some (d, suffix) := readUnary_exact.mpr rfl
    have hlt : last < p := hprev (p, d) (List.mem_cons_self ..)
    have ht : readBlocks m p s.length suffix = some (s, tail) := ih hs horder
    simp only [List.length_cons, List.flatMap_cons, writeBlock, List.append_assoc]
    change readBlocks m last (s.length + 1) (unary p ++ (unary d ++ suffix)) = _
    simp only [readBlocks, bind, ha, Option.bind_some, show a.val = p from hval, hq,
      hval, ite_eq_left hlt, hd, ht, pure]

private theorem shape_length_le {m : Nat} (hm : 3 ≤ m) {s : Shape} (hv : ValidShape m s) :
    s.length ≤ m := by
  have hn : (s.map Prod.fst).Nodup := hv.1.imp Nat.ne_of_lt
  have hs : (s.map Prod.fst).toFinset ⊆ Finset.range m := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have h := Nat.le_of_dvd (by omega : 0 < m - 1) (hv.2 b hb).2
    exact Finset.mem_range.mpr (by omega)
  have hcard := Finset.card_le_card hs
  rwa [List.toFinset_card_of_nodup hn, List.length_map, Finset.card_range] at hcard

private theorem readHeader_sound {m : Nat} {w tail : Word} {s : Shape}
    (h : readHeader m w = some (s, tail)) :
    ValidShape m s ∧ w = unary 4 ++ writeShape s ++ tail := by
  simp only [readHeader, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨tag, rest⟩, ht, h⟩ := h
  by_cases htag : tag.val = 4
  · simp only [ite_eq_left htag, Option.bind_eq_some_iff] at h
    obtain ⟨⟨count, mid⟩, hc, hs⟩ := h
    obtain ⟨hn, hw, hv, _⟩ := readBlocks_sound hs
    refine ⟨hv, ?_⟩
    change s.length = count.val at hn
    change mid = s.flatMap writeBlock ++ tail at hw
    rw [readIndex_exact.mp ht, htag, readIndex_exact.mp hc, hw, ← hn]
    simp [writeShape, List.append_assoc]
  · simp [htag] at h

private theorem readHeader_complete {m : Nat} (hm : 3 ≤ m) {s : Shape}
    (hv : ValidShape m s) (tail : Word) :
    readHeader m (unary 4 ++ writeShape s ++ tail) = some (s, tail) := by
  let a : Fin (m + 1) := ⟨s.length, Nat.lt_succ_of_le (shape_length_le hm hv)⟩
  let suffix := s.flatMap writeBlock ++ tail
  have htag : readIndex 5 (unary 4 ++ (unary s.length ++ suffix)) =
      some (⟨4, by omega⟩, unary s.length ++ suffix) := readIndex_exact.mpr rfl
  have hc : readIndex (m + 1) (unary s.length ++ suffix) = some (a, suffix) := readIndex_exact.mpr rfl
  have hp : ∀ b ∈ s, 0 < b.1 := fun b hb => (hv.2 b hb).1.pos
  have hs : readBlocks m 0 a.val suffix = some (s, tail) := readBlocks_complete hm hv hp tail
  simp only [writeShape, List.append_assoc]
  change readHeader m (unary 4 ++ (unary s.length ++ suffix)) = _
  simp [readHeader, htag, hc, hs]

/-- The machine's header recognizer accepts exactly the prescribed tagged
shape prefix with increasing allowed primes and can leave any equation suffix. -/
theorem readHeader_exact {m : Nat} (hm : 3 ≤ m) {w tail : Word} {s : Shape} :
    readHeader m w = some (s, tail) ↔ ValidShape m s ∧ w = unary 4 ++ writeShape s ++ tail :=
  ⟨readHeader_sound, fun ⟨hv, hw⟩ => hw ▸ readHeader_complete hm hv tail⟩


theorem readHeader_agrees {m : Nat} (hm : 3 ≤ m) (w : Word) :
    readHeader m w = (readUnary w).bind fun (tag, rest) =>
      if tag = 4 then (readShape rest).bind fun (s, tail) =>
        if ValidShape m s then some (s, tail) else none
      else none := by
  apply Option.ext
  rintro ⟨s, tail⟩
  rw [readHeader_exact hm]
  constructor
  · rintro ⟨hv, rfl⟩
    have ht : readUnary (unary 4 ++ writeShape s ++ tail) = some (4, writeShape s ++ tail) :=
      readUnary_exact.mpr (by rw [List.append_assoc])
    have hs : readShape (writeShape s ++ tail) = some (s, tail) := readShape_exact.mpr rfl
    rw [ht]
    simp [hs, hv]
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨tag, rest⟩, hs, h⟩ := h
    change (if tag = 4 then (readShape rest).bind fun (s, tail) =>
      if ValidShape m s then some (s, tail) else none
      else none) = some (s, tail) at h
    by_cases ht : tag = 4
    · simp only [ite_eq_left ht, Option.bind_eq_some_iff] at h
      obtain ⟨⟨s', tail'⟩, hh, h⟩ := h
      change (if ValidShape m s' then some (s', tail') else none) = some (s, tail) at h
      by_cases hv : ValidShape m s'
      · simp only [ite_eq_left hv, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hv, by rw [readUnary_exact.mp hs, ht, readShape_exact.mp hh, List.append_assoc]⟩
      · simp [hv] at h
    · simp [ht] at h

private theorem storeBlock_ne {m : Nat} {p : Fin m} {b : Nat × Nat}
    (h : b.1 ≠ p.val) (frame : Stack m → Word) :
    storeBlock frame b (some p) = frame (some p) := by
  unfold storeBlock
  split
  · apply Function.update_of_ne
    intro hc
    exact h (congrArg Fin.val (Option.some.inj hc)).symm
  · rfl

private theorem storeBlock_at {m : Nat} (frame : Stack m → Word) (p : Fin m) (d : Nat) :
    storeBlock frame (p.val, d) (some p) =
      false :: (List.replicate d true ++ frame (some p)) := by
  simp [storeBlock, storeDim, p.isLt]

/-- The stack for a prime absent from the shape is preserved. -/
theorem storeShape_absent {m : Nat} {s : Shape} (p : Fin m)
    (ha : p.val ∉ s.map Prod.fst) (frame : Stack m → Word) :
    storeShape frame s (some p) = frame (some p) := by
  induction s generalizing frame with
  | nil => rfl
  | cons b s ih =>
    have hne : b.1 ≠ p.val := fun h => ha (h ▸ List.mem_cons_self ..)
    have hrest : p.val ∉ s.map Prod.fst := fun h => ha (List.mem_cons_of_mem _ h)
    change storeShape (storeBlock frame b) s (some p) = frame (some p)
    rw [ih hrest, storeBlock_ne hne]

/-- A present prime has a marker even when its dimension is zero. -/
theorem storeShape_present {m : Nat} {s : Shape} (hv : ValidShape m s)
    (p : Fin m) (d : Nat) (hp : (p.val, d) ∈ s) (frame : Stack m → Word) :
    storeShape frame s (some p) = false :: (List.replicate d true ++ frame (some p)) := by
  induction s generalizing frame with
  | nil => simp at hp
  | cons b s ih =>
    obtain ⟨_, hs, ho⟩ := validShape_cons.mp hv
    change storeShape (storeBlock frame b) s (some p) = _
    rcases List.mem_cons.mp hp with rfl | hm
    · have ha : p.val ∉ s.map Prod.fst := by
        intro h
        obtain ⟨a, ha, he⟩ := List.mem_map.mp h
        exact (Nat.ne_of_lt (ho a ha)) he.symm
      rw [storeShape_absent p ha, storeBlock_at]
    · have hne : b.1 ≠ p.val := Nat.ne_of_lt (ho (p.val, d) hm)
      rw [ih hs hm, storeBlock_ne hne]


/-- The suffix of any accepted header is part of the original word. -/
theorem suffix_length_le {m : Nat} (hm : 3 ≤ m) {w tail : Word} {s : Shape}
    (h : readHeader m w = some (s, tail)) : tail.length ≤ w.length := by
  rw [(readHeader_exact hm).mp h |>.2]
  simp only [List.length_append]
  omega

/-- The typed encoder gives an accepted header with the rows left for the caller. -/
theorem readHeader_encodeSpace {m : Nat} (hm : 3 ≤ m) (P : PrimeSpace)
    (hP : ∀ p ∈ P.primes, p ∣ m - 1) (tail : Word) :
    readHeader m (unary 4 ++ encodeSpace P ++ tail) = some (shapeOf P, tail) := by
  apply (readHeader_exact hm).mpr
  exact ⟨shapeOf_valid m P hP, by rw [writeShape_shapeOf]⟩

/-- Each stack in the validated header frame records presence and dimension
for exactly the prime of that slot. -/
theorem storeShape_shapeOf {m : Nat} (P : PrimeSpace)
    (hP : ∀ p ∈ P.primes, p ∣ m - 1) (p : Fin m) :
    storeShape (fun _ => []) (shapeOf P) (some p) =
      if h : p.val ∈ P.primes then
        false :: List.replicate (P.dimension ⟨p.val, h⟩) true
      else [] := by
  by_cases h : p.val ∈ P.primes
  · let q : P.primes := ⟨p.val, h⟩
    have hmem : (p.val, P.dimension q) ∈ shapeOf P :=
      List.mem_map.mpr ⟨q, by simp, rfl⟩
    simpa [q, h] using storeShape_present (shapeOf_valid m P hP) p
      (P.dimension q) hmem (fun _ => [])
  · have ha : p.val ∉ (shapeOf P).map Prod.fst := by
      simpa [map_shape_primes] using h
    simpa [h] using storeShape_absent p ha (fun _ => [])

/-- The header subroutine runs on a typed prefix in time linear in the original
length for each fixed arity. -/
theorem runs_encodeSpace {m : Nat} (hm : 3 ≤ m) (P : PrimeSpace)
    (hP : ∀ p ∈ P.primes, p ∣ m - 1) (tail : Word) :
    let w := unary 4 ++ encodeSpace P ++ tail
    Runs (Turing.TM2.step (program (m := m))) (start w)
      (result true (storeShape (fun _ => []) (shapeOf P)) tail)
      ((m + 2) * (2 * w.length + 4)) := by
  simpa only [readHeader_encodeSpace hm P hP tail, Parsed] using
    runs m (unary 4 ++ encodeSpace P ++ tail)

/-- The finite header routine can be incorporated into the parser's larger stack frame. -/
def procedure (m : Nat) : Control.Procedure (fun _ : Stack m => Bool) (Option Bool) where
  Label := Label m
  entry := .tag 0
  code := program

theorem procedure_runs (m : Nat) (w : Word) :
    match readHeader m w with
    | none => ∃ frame' tail,
        (procedure m).Runs ((start (m := m) w).var, (start (m := m) w).stk)
          ((result false frame' tail).var, (result false frame' tail).stk)
          ((m + 2) * (2 * w.length + 4))
    | some (shape, tail) =>
        let c := result true (storeShape (fun _ => []) shape) tail
        (procedure m).Runs ((start (m := m) w).var, (start (m := m) w).stk) (c.var, c.stk)
          ((m + 2) * (2 * w.length + 4)) := by
  have h := runs m w
  cases hr : readHeader m w with
  | none =>
    rw [hr] at h
    exact h
  | some ans =>
    rcases ans with ⟨shape, tail⟩
    rw [hr] at h
    exact h

end ShapeScan
/-- The executable header scanner can replace the semantic header decoder. -/
theorem decode_via_header {m : Nat} (hm : 3 ≤ m) (w : Word) :
    decode m w = (ShapeScan.readHeader m w).bind fun (s, tail) => finishInput m s tail := by
  rw [ShapeScan.readHeader_agrees hm]
  unfold decode
  cases hu : readUnary w with
  | none => rfl
  | some u =>
    rcases u with ⟨tag, rest⟩
    simp only [bind, Option.bind_some]
    by_cases ht : tag = 4
    · simp only [ite_eq_left ht]
      cases hs : readShape rest with
      | none => rfl
      | some a =>
        rcases a with ⟨shape, tail⟩
        simp only [Option.bind_some]
        by_cases hv : ValidShape m shape
        · simp [hv]
        · simp [hv, finishInput]
    · simp [ht]

/-- The counted equation reader used with a header consumes its original encoding exactly. -/
theorem readEquation_list_exact {P : PrimeSpace} {rows : List (Equation P)}
    {n : Nat} {w tail : Word} :
    readList (readEquation P) n w = some (rows, tail) ↔
      rows.length = n ∧ w = rows.flatMap encodeEquation ++ tail := by
  constructor
  · intro h
    have hn := readList_length (readEquation P) h
    subst n
    exact ⟨rfl, (readList_exact (@readEquation_exact P) rows w tail).mp h⟩
  · rintro ⟨rfl, hw⟩
    exact (readList_exact (@readEquation_exact P) rows w tail).mpr hw

/-- An accepted header and a successful read of every counted row through EOF
reconstruct the input as a typed block and equation record. -/
theorem header_rows_sound {m : Nat} (hm : 3 ≤ m) {w rest bits : Word} {s : Shape}
    (hv : ValidShape m s) {n : Nat} {rows : List (Equation (spaceOf s hv))}
    (hheader : ShapeScan.readHeader m w = some (s, rest))
    (hcount : readUnary rest = some (n, bits))
    (hrows : readList (readEquation (spaceOf s hv)) n bits = some (rows, [])) :
    encodeInput (spaceOf s hv) rows = w := by
  have hword := ((ShapeScan.readHeader_exact hm).mp hheader).2
  have ⟨hlen, hbits⟩ := readEquation_list_exact.mp hrows
  have hs : writeShape s = encodeSpace (spaceOf s hv) := by
    rw [← writeShape_shapeOf, shapeOf_spaceOf hv]
  rw [hword, hs, readUnary_exact.mp hcount, hbits, ← hlen]
  simp only [encodeInput, List.append_nil, List.append_assoc]

theorem header_rows_wellFormed {m : Nat} (hm : 3 ≤ m) (w : Word) :
    EliminationParserSpec.WellFormed m w ↔
      ∃ (s : Shape) (hv : ValidShape m s) (rest : Word) (rows : List (Equation (spaceOf s hv))),
        ShapeScan.readHeader m w = some (s, rest) ∧
          readRows (spaceOf s hv) rest = some (rows, []) := by
  constructor
  · rintro ⟨P, rows, ha, rfl⟩
    let hv := shapeOf_valid m P ha
    let rest := writeRows rows
    have hheader := ShapeScan.readHeader_encodeSpace hm P ha rest
    have hspace := spaceOf_shapeOf hv
    have hread {Q : PrimeSpace} (hQ : Q = P) :
        ∃ rs : List (Equation Q), readRows Q rest = some (rs, []) := by
      subst Q
      exact ⟨rows, readRows_exact.mpr (List.append_nil _).symm⟩
    obtain ⟨rs, hrs⟩ := hread hspace
    refine ⟨shapeOf P, hv, rest, rs, ?_, hrs⟩
    simpa only [encodeInput, writeRows, rest, List.append_assoc] using hheader
  · rintro ⟨s, hv, rest, rows, hh, hr⟩
    have hw := ((ShapeScan.readHeader_exact hm).mp hh).2
    have hrest := readRows_exact.mp hr
    rw [List.append_nil] at hrest
    have hs : writeShape s = encodeSpace (spaceOf s hv) := by
      rw [← writeShape_shapeOf, shapeOf_spaceOf hv]
    refine ⟨spaceOf s hv, rows, spaceOf_allowed hv, ?_⟩
    rw [hw, hs, hrest]
    simp only [writeRows, encodeInput, List.append_assoc]

/-- A typed input leaves the exact counted row suffix at the header return. -/
theorem header_count_encode {m : Nat} (hm : 3 ≤ m) (P : PrimeSpace)
    (ha : ∀ p ∈ P.primes, p ∣ m - 1) (rows : List (Equation P)) :
    let bits := rows.flatMap encodeEquation
    let tail := unary rows.length ++ bits
    ShapeScan.readHeader m (encodeInput P rows) = some (shapeOf P, tail) ∧
      readUnary tail = some (rows.length, bits) ∧
      readList (readEquation P) rows.length bits = some (rows, []) := by
  dsimp only
  refine ⟨?_, readUnary_exact.mpr rfl, readEquation_list_exact.mpr ⟨rfl, by simp⟩⟩
  simpa only [encodeInput, List.append_assoc] using
    ShapeScan.readHeader_encodeSpace hm P ha (unary rows.length ++ rows.flatMap encodeEquation)
private theorem length_le_length_flatMap_of_mem {α β : Type} {a : α}
    {items : List α} (f : α → List β) (ha : a ∈ items) :
    (f a).length ≤ (items.flatMap f).length := by
  induction items with
  | nil => simp at ha
  | cons b items ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_add_right _ _
    · exact (ih ha).trans (Nat.le_add_left _ _)

private theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

private theorem length_le_unaryFields {α : Type} (items : List α) (value : α → Nat) :
    items.length ≤ (items.flatMap fun i => unary (value i)).length := by
  induction items with
  | nil => simp
  | cons a items ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, unary_length]
    omega

/-- A dimension is bounded by the bit length of the header containing it. -/
theorem dimension_le_encodeSpace (P : PrimeSpace) (p : P.primes) :
    P.dimension p ≤ (encodeSpace P).length := by
  let ps := (Finset.univ : Finset P.primes).sort
  let block := fun q : P.primes => unary q.val ++ unary (P.dimension q)
  have hp : p ∈ ps := by simp [ps]
  have hsize := length_le_length_flatMap_of_mem block hp
  have hd : P.dimension p ≤ (block p).length := by
    simp only [block, List.length_append, unary_length]
    omega
  change P.dimension p ≤ (unary ps.length ++ ps.flatMap block).length
  rw [List.length_append]
  exact (hd.trans hsize).trans (Nat.le_add_left _ _)

/-- Each command token is charged to one or more bits of its encoded equation. -/
theorem encodeCommand_length_le {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (e : Equation P) :
    (encodeCommand m hm allowed e).length ≤ (encodeEquation e).length := by
  cases e with
  | identity => exact Nat.le_succ 1
  | contradiction => exact Nat.le_succ 1
  | linear p f hf rhs =>
    have h := length_le_unaryFields (List.finRange (P.dimension p))
      (fun i => (f (Pi.single i 1)).val)
    simp only [encodeCommand, encodeEquation, List.length_cons, List.length_append,
      List.length_map, List.length_nil]
    have hp : 1 ≤ (unary p.val).length := by simp
    omega

theorem encodeCommands_length_le {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (rows : List (Equation P)) :
    (encodeCommands m hm allowed rows).length ≤ (rows.flatMap (@encodeEquation P)).length := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons e rows ih =>
    simp only [encodeCommands, List.flatMap_cons, List.length_append] at ih ⊢
    exact Nat.add_le_add (encodeCommand_length_le hm allowed e) ih

theorem encodingBounds : EliminationParserSpec.EncodingBounds := by
  intro m hm
  refine ⟨Polynomial.X, ?_⟩
  intro P rows allowed
  simp only [Polynomial.eval_X]
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hp := dimension_le_encodeSpace P p
    simp only [encodeInput, List.length_append]
    omega
  · simp only [encodeInput, List.length_append, unary_length]
    omega
  · have h := encodeCommands_length_le hm allowed rows
    simp only [encodeInput, List.length_append]
    omega
/-- A recognized header contains every bit needed to write any one of its
dimension tapes, including the presence marker. -/
theorem header_dimension_tape_length_le {m : Nat} (hm : 3 ≤ m)
    {w tail : Word} {s : Shape} (hr : ShapeScan.readHeader m w = some (s, tail))
    (p : Fin m) : (ShapeScan.storeShape (fun _ => []) s (some p)).length ≤ w.length := by
  obtain ⟨hs, he⟩ := (ShapeScan.readHeader_exact hm).mp hr
  by_cases h : p.val ∈ s.map Prod.fst
  · obtain ⟨⟨q, d⟩, hqd, hq⟩ := List.mem_map.mp h
    change q = p.val at hq
    subst q
    rw [ShapeScan.storeShape_present hs p d hqd]
    have hl := length_le_length_flatMap_of_mem writeBlock hqd
    rw [he]
    simp only [writeShape, writeBlock, List.length_cons, List.append_nil, List.length_append,
      List.length_replicate, unary_length] at hl ⊢
    omega
  · rw [ShapeScan.storeShape_absent p h]
    exact Nat.zero_le _
namespace RowFields

open BoundedUnary (Runs append one)

inductive Stack
  | input | dimension | used | reverseCells | cells
  deriving DecidableEq

instance : Fintype Stack := ⟨{.input, .dimension, .used, .reverseCells, .cells},
  by intro k; cases k <;> simp⟩

abbrev Alphabet (m : Nat) : Stack → Type
  | .input | .dimension | .used => Bool
  | .reverseCells | .cells => Fin m

instance (m : Nat) (k : Stack) : Fintype (Alphabet m k) := by
  cases k <;> exact inferInstance

inductive Label (p : Nat)
  | rhs (n : Fin p) | rhsDone (n : Fin p)
  | next
  | coef (n : Fin p) | coefDone (n : Fin p)
  | finish | restore | reverseCells | invalid
  deriving DecidableEq, Fintype

structure Registers (m : Nat) where
  bit : Option Bool
  rhs : Option (Fin m)
  nonzero : Bool
  cell : Option (Fin m)
  deriving Fintype

abbrev Stmt (m p : Nat) := Turing.TM2.Stmt (Alphabet m) (Label p) (Registers m)
abbrev Cfg (m p : Nat) := Turing.TM2.Cfg (Alphabet m) (Label p) (Registers m)

open Turing.TM2.Stmt

/-- The format's unary scalars are bounded by the selected prime. Their
single-cell alphabet is uniformly finite for all primes dividing `m - 1`. -/
def cellCode {m : Nat} (p : ScalarCells.PrimeCode m) (a : Fin p.val.val) : Fin m :=
  ⟨a.val, a.isLt.trans p.val.isLt⟩

private def clean {m : Nat} (rhs : Option (Fin m)) (nz : Bool) : Registers m :=
  ⟨none, rhs, nz, none⟩

private def jump {m p : Nat} (l : Label p) : Stmt m p := goto fun _ => l

private def scan {m p : Nat} (again valid : Fin p → Label p) (a : Fin p) : Stmt m p :=
  pop .input (fun r b => {r with bit := b})
    (branch (fun r => r.bit == some true)
      (if h : a.val + 1 < p then jump (again ⟨a.val + 1, h⟩) else jump .invalid)
      (goto fun r => if r.bit == some false then valid a else .invalid))

private def zero {m : Nat} (p : ScalarCells.PrimeCode m) : Fin p.val.val :=
  ⟨0, p.property.1.pos⟩

def program {m : Nat} (p : ScalarCells.PrimeCode m) : Label p.val.val → Stmt m p.val.val
  | .rhs a => scan .rhs .rhsDone a
  | .rhsDone a => load (fun _ => clean (some (cellCode p a)) false) (jump .next)
  | .next => pop .dimension (fun r b => {r with bit := b})
    (branch (fun r => r.bit == some true)
      (push .used (fun _ => true) (jump (.coef (zero p))))
      (jump .finish))
  | .coef a => scan .coef .coefDone a
  | .coefDone a => push .reverseCells (fun _ => cellCode p a)
    (load (fun r => {r with nonzero := r.nonzero || decide (a.val ≠ 0)}) (jump .next))
  | .finish => branch Registers.nonzero (jump .restore) (jump .invalid)
  | .restore => pop .used (fun r b => {r with bit := b})
    (branch (fun r => r.bit.isSome)
      (push .dimension (fun _ => true) (jump .restore))
      (jump .reverseCells))
  | .reverseCells => pop .reverseCells (fun r x => {r with cell := x})
    (branch (fun r => r.cell.isSome)
      (push .cells (fun r => r.cell.getD (cellCode p (zero p))) (jump .reverseCells))
      (load (fun r => clean r.rhs true) halt))
  | .invalid => load (fun _ => clean none false) halt

structure Frame (m : Nat) where
  input : Word
  dimension : Word
  used : Word
  reverseCells : List (Fin m)
  cells : List (Fin m)

def Frame.tapes {m : Nat} (s : Frame m) : ∀ k, List (Alphabet m k)
  | .input => s.input
  | .dimension => s.dimension
  | .used => s.used
  | .reverseCells => s.reverseCells
  | .cells => s.cells

@[simp] private theorem tape_input {m : Nat} (s : Frame m) :
    s.tapes .input = s.input := rfl
@[simp] private theorem tape_dimension {m : Nat} (s : Frame m) :
    s.tapes .dimension = s.dimension := rfl
@[simp] private theorem tape_used {m : Nat} (s : Frame m) :
    s.tapes .used = s.used := rfl
@[simp] private theorem tape_reverseCells {m : Nat} (s : Frame m) :
    s.tapes .reverseCells = s.reverseCells := rfl
@[simp] private theorem tape_cells {m : Nat} (s : Frame m) :
    s.tapes .cells = s.cells := rfl

@[simp] private theorem update_input {m : Nat} (s : Frame m) (w : Word) :
    Function.update s.tapes .input w = {s with input := w}.tapes := by
  funext k
  cases k <;> rfl
@[simp] private theorem update_dimension {m : Nat} (s : Frame m) (w : Word) :
    Function.update s.tapes .dimension w = {s with dimension := w}.tapes := by
  funext k
  cases k <;> rfl
@[simp] private theorem update_used {m : Nat} (s : Frame m) (w : Word) :
    Function.update s.tapes .used w = {s with used := w}.tapes := by
  funext k
  cases k <;> rfl
@[simp] private theorem update_reverseCells {m : Nat} (s : Frame m) (xs : List (Fin m)) :
    Function.update s.tapes .reverseCells xs = {s with reverseCells := xs}.tapes := by
  funext k
  cases k <;> rfl
@[simp] private theorem update_cells {m : Nat} (s : Frame m) (xs : List (Fin m)) :
    Function.update s.tapes .cells xs = {s with cells := xs}.tapes := by
  funext k
  cases k <;> rfl

private def cfg {m p : Nat} (label : Option (Label p)) (r : Registers m) (s : Frame m) : Cfg m p :=
  ⟨label, r, s.tapes⟩

private abbrev atLabel {m p : Nat} (label : Label p) := cfg (m := m) (some label)

private abbrev step {m : Nat} (p : ScalarCells.PrimeCode m) := Turing.TM2.step (program p)

private theorem readIndex_zero {m : Nat} (p : ScalarCells.PrimeCode m) (w : Word) :
    BoundedUnary.readFrom (zero p) w = readIndex p.val.val w :=
  BoundedUnary.readFrom_zero p.property.1.pos w

private theorem scan_runs {m : Nat} (p : ScalarCells.PrimeCode m)
    (again valid : Fin p.val.val → Label p.val.val)
    (hprog : ∀ a, program p (again a) = scan again valid a)
    (a : Fin p.val.val) (r : Registers m) (f : Frame m) (w : Word) :
    match BoundedUnary.readFrom a w with
    | some (x, tail) =>
      tail.length ≤ w.length ∧ Runs (step p)
        (atLabel (again a) r {f with input := w})
        (atLabel (valid x) {r with bit := some false} {f with input := tail}) (w.length + 1)
    | none =>
      ∃ b tail, tail.length ≤ w.length ∧ Runs (step p)
        (atLabel (again a) r {f with input := w})
        (atLabel .invalid {r with bit := b} {f with input := tail}) (w.length + 1) := by
  induction w generalizing a r with
  | nil =>
    exact ⟨none, [], le_rfl, one (by simp [cfg, hprog, scan])⟩
  | cons b w ih =>
    cases b
    · refine ⟨by simp, ?_⟩
      have hs : step p (atLabel (again a) r {f with input := false :: w}) =
          some (atLabel (valid a) {r with bit := some false} {f with input := w}) := by
        simp [cfg, hprog, scan]
      obtain ⟨hr⟩ := one hs
      exact ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans (by simp)⟩⟩
    · by_cases h : a.val + 1 < p.val.val
      · let a' : Fin p.val.val := ⟨a.val + 1, h⟩
        have hs : step p (atLabel (again a) r {f with input := true :: w}) =
            some (atLabel (again a') {r with bit := some true} {f with input := w}) := by
          simp [cfg, hprog, scan, h, a', jump]
        have hi := ih a' {r with bit := some true}
        simp only [BoundedUnary.readFrom, dite_eq_left h]
        cases he : BoundedUnary.readFrom a' w with
        | none =>
          rw [he] at hi
          obtain ⟨bit, tail, htail, hr⟩ := hi
          exact ⟨bit, tail, by simp; omega, append (one hs) hr (by simp; omega)⟩
        | some answer =>
          obtain ⟨x, tail⟩ := answer
          rw [he] at hi
          obtain ⟨htail, hr⟩ := hi
          exact ⟨by simp; omega, append (one hs) hr (by simp; omega)⟩
      · simp only [BoundedUnary.readFrom, dite_eq_right h]
        have hs : step p (atLabel (again a) r {f with input := true :: w}) =
            some (atLabel .invalid {r with bit := some true} {f with input := w}) := by
          simp [cfg, hprog, scan, h, jump]
        obtain ⟨hr⟩ := one hs
        exact ⟨some true, w, by simp, ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans (by simp)⟩⟩⟩


private def loopFrame {m : Nat} (w : Word) (d u : Nat) (rev out : List (Fin m)) : Frame m :=
  ⟨w, List.replicate d true, List.replicate u true, rev, out⟩

private def nonzeroCoefficients {p : Nat} (xs : List (Fin p)) : Bool :=
  xs.any fun a => decide (a.val ≠ 0)

private def CoeffResult {m : Nat} (p : ScalarCells.PrimeCode m)
    (initial : Cfg m p.val.val) (d u : Nat) (r : Registers m) (rev out : List (Fin m))
    (parsed : Option (List (Fin p.val.val) × Word)) (budget : Nat) : Prop :=
  match parsed with
  | some (xs, tail) => Runs (step p) initial
    (atLabel .finish {r with bit := none, nonzero := r.nonzero || nonzeroCoefficients xs}
      (loopFrame tail 0 (d + u) (xs.reverse.map (cellCode p) ++ rev) out)) budget
  | none => ∃ r' f', Runs (step p) initial (atLabel .invalid r' f') budget

private theorem coeff_runs {m : Nat} (p : ScalarCells.PrimeCode m)
    (N d u : Nat) (r : Registers m) (w : Word) (rev out : List (Fin m)) (hN : w.length ≤ N) :
    CoeffResult p (atLabel .next r (loopFrame w d u rev out)) d u r rev out
      (TimeModelSpec.readList (readIndex p.val.val) d w) ((d + 1) * (N + 4)) := by
  induction d generalizing u r w rev with
  | zero =>
    have hs : step p (atLabel .next r (loopFrame w 0 u rev out)) =
        some (atLabel .finish {r with bit := none} (loopFrame w 0 u rev out)) := by
      simp [cfg, program, jump, loopFrame]
    obtain ⟨h⟩ := one hs
    simp only [TimeModelSpec.readList, CoeffResult, Nat.zero_add, List.reverse_nil, List.map_nil,
      List.nil_append, nonzeroCoefficients, List.any_nil, Bool.or_false, Nat.one_mul]
    exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩⟩
  | succ d ih =>
    let start := atLabel (m := m) (p := p.val.val) .next r (loopFrame w (d + 1) u rev out)
    let active : Registers m := {r with bit := some true}
    let f := loopFrame w d (u + 1) rev out
    let budget := (d + 1) * (N + 4)
    have hbudget : (d + 1 + 1) * (N + 4) = budget + (N + 4) := Nat.succ_mul ..
    have hpop : Runs (step p) start (atLabel (.coef (zero p)) active f) 1 :=
      one (by simp [start, active, f, cfg, program, jump, loopFrame, List.replicate_succ])
    have hscan := scan_runs p .coef .coefDone (fun _ => rfl) (zero p) active f w
    rw [readIndex_zero] at hscan
    change CoeffResult p start _ _ _ _ _ _ ((d + 1 + 1) * (N + 4))
    rw [hbudget]
    cases ha : readIndex p.val.val w with
    | none =>
      rw [ha] at hscan
      obtain ⟨b, tail, _, hscan⟩ := hscan
      simp only [TimeModelSpec.readList, bind, ha, Option.bind_none]
      exact ⟨{active with bit := b}, {f with input := tail}, append hpop hscan (by omega)⟩
    | some pair =>
      obtain ⟨a, tail⟩ := pair
      rw [ha] at hscan
      obtain ⟨htail, hscan⟩ := hscan
      let r' : Registers m := {r with bit := some false, nonzero := r.nonzero || decide (a.val ≠ 0)}
      let rev' := cellCode p a :: rev
      have hload : Runs (step p) (atLabel (.coefDone a) {active with bit := some false}
          {f with input := tail}) (atLabel .next r' (loopFrame tail d (u + 1) rev' out)) 1 :=
        one (by simp [cfg, program, jump, active, f, r', rev', loopFrame])
      have hprefix : Runs (step p) start (atLabel .next r' (loopFrame tail d (u + 1) rev' out))
          (N + 4) := append hpop (append hscan hload (show w.length + 1 + 1 ≤ w.length + 2 by omega))
            (by omega)
      have hi := ih (u + 1) r' tail rev' (htail.trans hN)
      cases hcs : TimeModelSpec.readList (readIndex p.val.val) d tail with
      | none =>
        rw [hcs] at hi
        obtain ⟨rf, ff, hr⟩ := hi
        simp only [TimeModelSpec.readList, bind, ha, hcs, Option.bind_some, Option.bind_none]
        exact ⟨rf, ff, append hprefix hr (show N + 4 + budget ≤ budget + (N + 4) by omega)⟩
      | some pair =>
        obtain ⟨xs, rest⟩ := pair
        simp only [hcs, CoeffResult] at hi
        simp only [TimeModelSpec.readList, bind, ha, hcs, Option.bind_some, pure, CoeffResult]
        have hr := append hprefix hi (show N + 4 + budget ≤ budget + (N + 4) by omega)
        have he : d + (u + 1) = d + 1 + u := by omega
        simpa [he, loopFrame, r', rev', nonzeroCoefficients, List.reverse_cons,
          List.map_append, List.append_assoc, Bool.or_assoc] using hr

private theorem restore_runs {m : Nat} (p : ScalarCells.PrimeCode m) (d u : Nat)
    (r : Registers m) (w : Word) (rev out : List (Fin m)) :
    Runs (step p) (atLabel .restore r (loopFrame w d u rev out))
      (atLabel .reverseCells {r with bit := none} (loopFrame w (u + d) 0 rev out)) (u + 1) := by
  induction u generalizing d r with
  | zero =>
    exact one (by simp [cfg, program, jump, loopFrame])
  | succ u ih =>
    have hs : step p (atLabel .restore r (loopFrame w d (u + 1) rev out)) =
        some (atLabel .restore {r with bit := some true} (loopFrame w (d + 1) u rev out)) := by
      simp [cfg, program, jump, loopFrame, List.replicate_succ]
    have he : u + (d + 1) = u + 1 + d := by omega
    have hi := ih (d + 1) {r with bit := some true}
    exact append (one hs) (he ▸ hi) (by omega)

private theorem reverse_runs {m : Nat} (p : ScalarCells.PrimeCode m) (d : Nat)
    (r : Registers m) (w : Word) (rev out : List (Fin m)) :
    Runs (step p) (atLabel .reverseCells r (loopFrame w d 0 rev out))
      (cfg none (clean r.rhs true) (loopFrame w d 0 [] (rev.reverse ++ out))) (rev.length + 1) := by
  induction rev generalizing r out with
  | nil =>
    exact one (by simp [cfg, program, clean, loopFrame])
  | cons a rev ih =>
    have hs : step p (atLabel .reverseCells r (loopFrame w d 0 (a :: rev) out)) =
        some (atLabel .reverseCells {r with cell := some a} (loopFrame w d 0 rev (a :: out))) := by
      simp [cfg, program, jump, loopFrame]
    have hi := ih {r with cell := some a} (a :: out)
    have h := append (one hs) hi (show 1 + (rev.length + 1) ≤ (a :: rev).length + 1 by simp; omega)
    simpa [List.reverse_cons, List.append_assoc] using h


def readFields {m : Nat} (p : ScalarCells.PrimeCode m) (d : Nat) (w : Word) :
    Option (Fin p.val.val × List (Fin p.val.val) × Word) := do
  let (rhs, rest) ← readIndex p.val.val w
  let (xs, tail) ← TimeModelSpec.readList (readIndex p.val.val) d rest
  if nonzeroCoefficients xs then some (rhs, xs, tail) else none

def start {m : Nat} (p : ScalarCells.PrimeCode m) (d : Nat) (w : Word) : Cfg m p.val.val :=
  atLabel (.rhs (zero p)) (clean none false) (loopFrame w d 0 [] [])

def success {m : Nat} (p : ScalarCells.PrimeCode m) (d : Nat) (rhs : Fin p.val.val)
    (xs : List (Fin p.val.val)) (tail : Word) : Cfg m p.val.val :=
  cfg none (clean (some (cellCode p rhs)) true) (loopFrame tail d 0 [] (xs.map (cellCode p)))

def rejected {m q : Nat} (f : Frame m) : Cfg m q := cfg none (clean none false) f

private theorem invalid_step {m : Nat} (p : ScalarCells.PrimeCode m)
    (r : Registers m) (f : Frame m) :
    Runs (step p) (atLabel .invalid r f) (rejected f) 1 :=
  one (by simp [cfg, rejected, program])

/-- Parse the right-hand side and exactly the supplied number of coefficients.
On success the dimension tape is restored, the coefficients are in ascending
order, and both scratch tapes are empty. On failure the halt register reports
rejection even if some fields have already been consumed. -/
theorem runs {m : Nat} (p : ScalarCells.PrimeCode m) (d : Nat) (w : Word) :
    let budget := (d + 1) * (w.length + 4) + w.length + 2 * d + 6
    match readFields p d w with
    | some (rhs, xs, tail) =>
      Runs (step p) (start p d w) (success p d rhs xs tail) budget
    | none => ∃ f, Runs (step p) (start p d w) (rejected f) budget := by
  let f : Frame m := loopFrame w d 0 [] []
  let r : Registers m := clean none false
  let budget := (d + 1) * (w.length + 4) + w.length + 2 * d + 6
  have hscan := scan_runs p .rhs .rhsDone (fun _ => rfl) (zero p) r f w
  rw [readIndex_zero] at hscan
  change (match readFields p d w with
    | some (rhs, xs, tail) => Runs (step p) (start p d w) (success p d rhs xs tail) budget
    | none => ∃ f, Runs (step p) (start p d w) (rejected f) budget)
  cases hrhs : readIndex p.val.val w with
  | none =>
    rw [hrhs] at hscan
    obtain ⟨b, tail, _, hs⟩ := hscan
    simp only [readFields, bind, hrhs, Option.bind_none]
    exact ⟨{f with input := tail}, append hs (invalid_step p {r with bit := b} _)
      (by dsimp [budget]; omega)⟩
  | some pair =>
    obtain ⟨rhs, rest⟩ := pair
    rw [hrhs] at hscan
    obtain ⟨hrest, hscan⟩ := hscan
    let r' := clean (some (cellCode p rhs)) false
    have hr : Runs (step p) (atLabel (.rhsDone rhs) {r with bit := some false} {f with input := rest})
        (atLabel .next r' (loopFrame rest d 0 [] [])) 1 :=
      one (by simp [cfg, program, jump, loopFrame, f, r'])
    have hprefix : Runs (step p) (start p d w) (atLabel .next r' (loopFrame rest d 0 [] []))
        (w.length + 2) := append hscan hr (by omega)
    have hcs := coeff_runs p w.length d 0 r' rest [] [] hrest
    simp only [readFields, bind, hrhs, Option.bind_some]
    cases hread : TimeModelSpec.readList (readIndex p.val.val) d rest with
    | none =>
      simp only [hread, Option.bind_none, CoeffResult] at hcs ⊢
      obtain ⟨ra, fa, ha⟩ := hcs
      exact ⟨fa, append hprefix
        (append ha (invalid_step p ra fa) (show (d + 1) * (w.length + 4) + 1 ≤ _ from le_rfl))
        (by dsimp [budget]; omega)⟩
    | some pair =>
      obtain ⟨xs, tail⟩ := pair
      have hlen : xs.length = d := readList_length (readIndex p.val.val) hread
      simp only [hread, CoeffResult, Nat.add_zero, List.append_nil, r', clean, Bool.false_or] at hcs
      simp only [Option.bind_some]
      by_cases hnz : nonzeroCoefficients xs
      · simp only [ite_eq_left hnz]
        let fs := loopFrame (m := m) tail 0 d (xs.reverse.map (cellCode p)) []
        let rs := clean (some (cellCode p rhs)) true
        rw [show nonzeroCoefficients xs = true from hnz] at hcs
        have hf : Runs (step p) (atLabel .finish rs fs) (atLabel .restore rs fs) 1 :=
          one (by simp [cfg, program, jump, rs, clean])
        have hrest := restore_runs p 0 d rs tail (xs.reverse.map (cellCode p)) []
        simp only [Nat.add_zero] at hrest
        have hrev := reverse_runs p d rs tail (xs.reverse.map (cellCode p)) []
        have hm : (xs.reverse.map (cellCode p)).reverse = xs.map (cellCode p) := by simp
        simp only [List.length_map, List.length_reverse, hlen, hm, List.append_nil, rs, clean] at hrev
        have hfin : Runs (step p) (atLabel .finish rs fs) (success p d rhs xs tail) (2 * d + 3) :=
          append hf (append hrest hrev (show d + 1 + (d + 1) ≤ 2 * d + 2 by omega)) (by omega)
        have ht : Runs (step p) (start p d w) (atLabel .finish rs fs)
            ((d + 1) * (w.length + 4) + w.length + 2) :=
          append hprefix hcs (by omega)
        exact append ht hfin (by dsimp [budget]; omega)
      · simp only [ite_eq_right hnz]
        let fs := loopFrame (m := m) tail 0 d (xs.reverse.map (cellCode p)) []
        let rs := clean (some (cellCode p rhs)) false
        have hz : nonzeroCoefficients xs = false := Bool.eq_false_iff.mpr hnz
        rw [hz] at hcs
        have hf : Runs (step p) (atLabel .finish rs fs) (atLabel .invalid rs fs) 1 :=
          one (by simp [cfg, program, jump, rs, clean])
        have ht : Runs (step p) (start p d w) (atLabel .finish rs fs)
            ((d + 1) * (w.length + 4) + w.length + 2) :=
          append hprefix hcs (by omega)
        exact ⟨fs, append ht (append hf (invalid_step p rs fs) (show 1 + 1 ≤ 2 by omega))
          (by dsimp [budget]; omega)⟩


theorem cellCode_eq_encodeScalar {m : Nat} (p : ScalarCells.PrimeCode m) (a : Fin p.val.val) :
    cellCode p a = ScalarCells.encodeScalar p (a.val : ZMod p.val.val) := by
  have : NeZero p.val.val := ⟨p.property.1.ne_zero⟩
  apply Fin.ext
  simp [cellCode, ScalarCells.encodeScalar, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]

theorem readFields_exact {m : Nat} (p : ScalarCells.PrimeCode m) {d : Nat} {w tail : Word}
    {rhs : Fin p.val.val} {xs : List (Fin p.val.val)} :
    readFields p d w = some (rhs, xs, tail) ↔
      xs.length = d ∧ (∃ a ∈ xs, a.val ≠ 0) ∧
        w = unary rhs.val ++ xs.flatMap (fun a => unary a.val) ++ tail := by
  constructor
  · intro h
    simp only [readFields, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, rest⟩, hb, ⟨ys, suffix⟩, hys, h⟩ := h
    by_cases nz : nonzeroCoefficients ys
    · change (if nonzeroCoefficients ys then some (b, ys, suffix) else none) = _ at h
      simp only [ite_eq_left nz, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      change TimeModelSpec.readList (readIndex p.val.val) d rest = some (ys, suffix) at hys
      have hlen := readList_length _ hys
      refine ⟨hlen, by simpa [nonzeroCoefficients] using nz, ?_⟩
      have he := (readList_exact (fun {_ _ _} => readIndex_exact (n := p.val.val)) ys rest suffix).mp
        (hlen.symm ▸ hys)
      rw [readIndex_exact.mp hb, he, List.append_assoc]
    · simp [nz] at h
  · rintro ⟨hlen, hnz, rfl⟩
    have hread : readIndex p.val.val (unary rhs.val ++ (xs.flatMap (fun a => unary a.val) ++ tail)) =
        some (rhs, xs.flatMap (fun a => unary a.val) ++ tail) := readIndex_exact.mpr rfl
    have hxs : TimeModelSpec.readList (readIndex p.val.val) d
        (xs.flatMap (fun a => unary a.val) ++ tail) = some (xs, tail) :=
      hlen ▸ (readList_exact (fun {_ _ _} => readIndex_exact) xs _ tail).mpr rfl
    have hnz' : nonzeroCoefficients xs := by simpa [nonzeroCoefficients] using hnz
    simp [readFields, List.append_assoc, hread, hxs, hnz']

end RowFields

namespace RowFlag

/-- A two-bit constant row or a one-bit tag for a linear row. -/
inductive Kind
  | identity | contradiction | linear
  deriving DecidableEq

instance : Fintype Kind :=
  ⟨{.identity, .contradiction, .linear}, by intro k; cases k <;> simp⟩

def read : Word → Option (Kind × Word)
  | true :: tail => some (.linear, tail)
  | false :: false :: tail => some (.identity, tail)
  | false :: true :: tail => some (.contradiction, tail)
  | _ => none

abbrev Stmt := Turing.TM2.Stmt (fun _ : Unit => Bool) Unit (Option Kind)
abbrev Cfg := Turing.TM2.Cfg (fun _ : Unit => Bool) Unit (Option Kind)

open Turing.TM2.Stmt

def program (_ : Unit) : Stmt :=
  pop () (fun _ b => if b == some true then some .linear else none)
    (branch Option.isSome halt
      (pop () (fun _ b => b.map fun b => if b then .contradiction else .identity) halt))

theorem runs (w : Word) :
    BoundedUnary.Runs (Turing.TM2.step program)
      (⟨some (), none, fun _ => w⟩ : Cfg)
      (match read w with
        | some (kind, tail) => ⟨none, some kind, fun _ => tail⟩
        | none => ⟨none, none, fun _ => []⟩) 1 := by
  have hup (w w' : Word) :
      Function.update (fun _ : Unit => w) () w' = fun _ => w' := by
    funext key
    cases key
    rfl
  cases w with
  | nil => exact BoundedUnary.one (by simp [read, program])
  | cons b w =>
    cases b
    · cases w with
      | nil => exact BoundedUnary.one (by simp [read, program, hup])
      | cons c w => cases c <;> exact BoundedUnary.one (by simp [read, program, hup])
    · exact BoundedUnary.one (by simp [read, program, hup])

end RowFlag

namespace PrimeScan

open BoundedUnary (Runs append one atLabel)
open Turing.TM2.Stmt

inductive Label (m : Nat)
  | scan (n : Fin (m + 1))
  | check (n : Fin (m + 1))
  | accepted (p : ScalarCells.PrimeCode m)
  | rejected
  deriving Fintype

abbrev Stack := ShapeScan.Stack
abbrev Stmt (m : Nat) := BoundedUnary.Stmt (Stack m) (Label m)
abbrev Cfg (m : Nat) := BoundedUnary.Cfg (Stack m) (Label m)

def program {m : Nat} : Label m → Stmt m
  | .scan n => BoundedUnary.program none .scan .check .rejected n
  | .check n =>
    match ScalarCells.readPrime m n.val with
    | none => goto fun _ => .rejected
    | some p =>
      peek (some p.val) (fun _ b => b)
        (goto fun b => if b == some false then .accepted p else .rejected)
  | .accepted _ => halt
  | .rejected => halt

def read {m : Nat} (frame : Stack m → Word) (w : Word) :
    Option (ScalarCells.PrimeCode m × Word) := do
  let (n, tail) ← readIndex (m + 1) w
  let p ← ScalarCells.readPrime m n.val
  if (frame (some p.val)).head? = some false then some (p, tail) else none

/-- Read a row's prime from the bounded dictionary and check that its shape
stack is marked present. The continuation label holds the selected prime. -/
theorem runs {m : Nat} (frame : Stack m → Word) (status : Option Bool) (w : Word) :
    match read frame w with
    | some (p, tail) => tail.length ≤ w.length ∧ Runs (Turing.TM2.step program)
      (atLabel (none : Stack m) frame (.scan 0) status w)
      (atLabel none frame (.accepted p) (some false) tail) (w.length + 2)
    | none => ∃ status' tail, tail.length ≤ w.length ∧ Runs (Turing.TM2.step program)
      (atLabel (none : Stack m) frame (.scan 0) status w)
      (atLabel none frame .rejected status' tail) (w.length + 2) := by
  have h := BoundedUnary.runs program (none : Stack m) .scan .check .rejected
    (fun _ => rfl) frame 0 status w
  rw [BoundedUnary.readFrom_finZero] at h
  cases hr : readIndex (m + 1) w with
  | none =>
    rw [hr] at h
    simp only [read, bind, hr, Option.bind_none]
    obtain ⟨v, tail, hlen, ⟨run⟩⟩ := h
    exact ⟨v, tail, hlen, ⟨⟨run.toEvalsTo, run.steps_le_m.trans (by omega)⟩⟩⟩
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    rw [hr] at h
    obtain ⟨hrest, hscan⟩ := h
    simp only [read, bind, hr, Option.bind_some]
    cases hp : ScalarCells.readPrime m n.val with
    | none =>
      simp only [Option.bind_none]
      have hc : Runs (Turing.TM2.step program)
          (atLabel (none : Stack m) frame (.check n) (some false) tail)
          (atLabel none frame .rejected (some false) tail) 1 :=
        one (by simp [atLabel, program, hp])
      exact ⟨some false, tail, hrest, append hscan hc (by omega)⟩
    | some p =>
      simp only [Option.bind_some]
      by_cases ht : (frame (some p.val)).head? = some false
      · simp only [ite_eq_left ht]
        have hc : Runs (Turing.TM2.step program)
            (atLabel (none : Stack m) frame (.check n) (some false) tail)
            (atLabel none frame (.accepted p) (some false) tail) 1 :=
          one (by simp [atLabel, program, hp, ht])
        exact ⟨hrest, append hscan hc (by omega)⟩
      · simp only [ite_eq_right ht]
        have hc : Runs (Turing.TM2.step program)
            (atLabel (none : Stack m) frame (.check n) (some false) tail)
            (atLabel none frame .rejected (frame (some p.val)).head? tail) 1 :=
          one (by simp [atLabel, program, hp, ht])
        exact ⟨_, tail, hrest, append hscan hc (by omega)⟩

theorem frame_marks_present {m : Nat} {shape : Shape} (hv : ValidShape m shape) (p : Fin m) :
    ((ShapeScan.storeShape (fun _ => []) shape) (some p)).head? = some false ↔
      p.val ∈ shape.map Prod.fst := by
  constructor
  · intro h
    by_contra hn
    rw [ShapeScan.storeShape_absent p hn] at h
    contradiction
  · intro h
    obtain ⟨⟨q, d⟩, hq, he⟩ := List.mem_map.mp h
    change q = p.val at he
    subst q
    rw [ShapeScan.storeShape_present hv p d hq]
    rfl

private theorem readPrime_self {m : Nat} (p : ScalarCells.PrimeCode m) :
    ScalarCells.readPrime m p.val.val = some p := by
  simp [ScalarCells.readPrime, p.val.isLt, p.property, Fin.eta]
  rfl

/-- A successful parse consumes exactly the unary encoding of a prime that
actually occurs in the shape. Empty blocks remain valid prime choices here. -/
theorem read_exact {m : Nat} {shape : Shape} (hv : ValidShape m shape)
    (p : ScalarCells.PrimeCode m) {w tail : Word} :
    read (ShapeScan.storeShape (fun _ => []) shape) w = some (p, tail) ↔
      p.val.val ∈ shape.map Prod.fst ∧ w = unary p.val.val ++ tail := by
  constructor
  · intro h
    simp only [read, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨n, rest⟩, hn, q, hq, h⟩ := h
    have he : q.val.val = n.val := by
      unfold ScalarCells.readPrime at hq
      split at hq
      · split at hq
        · injection hq with hq'
          rw [← hq']
        · contradiction
      · contradiction
    by_cases ht : ((ShapeScan.storeShape (fun _ => []) shape) (some q.val)).head? = some false
    · change (if ((ShapeScan.storeShape (fun _ => []) shape) (some q.val)).head? = some false
        then some (q, rest) else none) = _ at h
      simp only [ite_eq_left ht, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨(frame_marks_present hv q.val).mp ht, he ▸ readIndex_exact.mp hn⟩
    · simp [ht] at h
  · rintro ⟨hp, rfl⟩
    let n : Fin (m + 1) := p.val.castSucc
    have hn : readIndex (m + 1) (unary p.val.val ++ tail) = some (n, tail) :=
      readIndex_exact.mpr rfl
    have ht := (frame_marks_present hv p.val).mpr hp
    simp [read, hn, n, readPrime_self, ht]

end PrimeScan

namespace DimensionCopy

open BoundedUnary (Runs append one)

inductive Stack
  | source | counter | moved
  deriving DecidableEq

instance : Fintype Stack := ⟨{.source, .counter, .moved}, by intro k; cases k <;> simp⟩

inductive Label
  | start | copy | restore
  deriving DecidableEq

instance : Fintype Label := ⟨{.start, .copy, .restore}, by intro k; cases k <;> simp⟩

abbrev Stmt := BoundedUnary.Stmt Stack Label
abbrev Cfg := BoundedUnary.Cfg Stack Label

open Turing.TM2.Stmt

def program : Label → Stmt
  | .start => pop .source (fun _ b => b) (goto fun _ => .copy)
  | .copy => pop .source (fun _ b => b)
    (branch Option.isSome
      (push .counter (fun _ => true) (push .moved (fun _ => true) (goto fun _ => .copy)))
      (goto fun _ => .restore))
  | .restore => pop .moved (fun _ b => b)
    (branch Option.isSome
      (push .source (fun _ => true) (goto fun _ => .restore))
      (push .source (fun _ => false) halt))

def tapes (s c r : Word) : Stack → Word
  | .source => s
  | .counter => c
  | .moved => r

@[simp] private theorem tape_source (s c r : Word) : tapes s c r .source = s := rfl
@[simp] private theorem tape_counter (s c r : Word) : tapes s c r .counter = c := rfl
@[simp] private theorem tape_moved (s c r : Word) : tapes s c r .moved = r := rfl

@[simp] private theorem update_source (s c r w : Word) :
    Function.update (tapes s c r) Stack.source w = tapes w c r := by
  funext k
  cases k <;> rfl
@[simp] private theorem update_counter (s c r w : Word) :
    Function.update (tapes s c r) Stack.counter w = tapes s w r := by
  funext k
  cases k <;> rfl
@[simp] private theorem update_moved (s c r w : Word) :
    Function.update (tapes s c r) Stack.moved w = tapes s c w := by
  funext k
  cases k <;> rfl

private abbrev repeatTrue (n : Nat) : Word := List.replicate n true

private def cfg (l : Option Label) (b : Option Bool) (s : Word) (c r : Nat) : Cfg :=
  ⟨l, b, tapes s (repeatTrue c) (repeatTrue r)⟩

private abbrev step := Turing.TM2.step program

private theorem restore_runs (s c r : Nat) (b : Option Bool) :
    Runs step (cfg (some .restore) b (repeatTrue s) c r)
      (cfg none none (false :: repeatTrue (r + s)) c 0) (r + 1) := by
  induction r generalizing s b with
  | zero => exact one (by simp [cfg, program])
  | succ r ih =>
    have hs : step (cfg (some .restore) b (repeatTrue s) c (r + 1)) =
        some (cfg (some .restore) (some true) (repeatTrue (s + 1)) c r) := by
      simp [cfg, program, List.replicate_succ]
    have he : r + (s + 1) = r + 1 + s := by omega
    exact append (one hs) (he ▸ ih (s + 1) (some true)) (by omega)

private theorem copy_runs (s c r : Nat) (b : Option Bool) :
    Runs step (cfg (some .copy) b (repeatTrue s) c r)
      (cfg (some .restore) none [] (s + c) (s + r)) (s + 1) := by
  induction s generalizing c r b with
  | zero => exact one (by simp [cfg, program])
  | succ s ih =>
    have hs : step (cfg (some .copy) b (repeatTrue (s + 1)) c r) =
        some (cfg (some .copy) (some true) (repeatTrue s) (c + 1) (r + 1)) := by
      simp [cfg, program, List.replicate_succ]
    have hc : s + (c + 1) = s + 1 + c := by omega
    have hr : s + (r + 1) = s + 1 + r := by omega
    exact append (one hs) (hc ▸ hr ▸ ih (c + 1) (r + 1) (some true)) (by omega)

/-- Copy the length of a present prime block to a bare unary counter.
The original presence marker and dimension return to the source tape. -/
theorem runs (d : Nat) (b : Option Bool) :
    Runs step (⟨some .start, b, tapes (false :: repeatTrue d) [] []⟩ : Cfg)
      ⟨none, none, tapes (false :: repeatTrue d) (repeatTrue d) []⟩ (2 * d + 3) := by
  have h : step (cfg (some .start) b (false :: repeatTrue d) 0 0) =
      some (cfg (some .copy) (some false) (repeatTrue d) 0 0) := by
    simp [cfg, program]
  have hc := copy_runs d 0 0 (some false)
  simp only [Nat.add_zero] at hc
  have hr := restore_runs 0 d d none
  simp only [Nat.add_zero] at hr
  exact append (one h) (append hc hr (show d + 1 + (d + 1) ≤ 2 * d + 2 by omega)) (by omega)

end DimensionCopy

namespace RowCodec

/-- A parsed equation as a prime and its serialized scalar cells. The
number of cells comes from the corresponding block in the header. -/
inductive Record (m : Nat)
  | identity | contradiction
  | linear (p : ScalarCells.PrimeCode m) (rhs : Fin p.val.val) (coefficients : List (Fin p.val.val))

def read {m : Nat} (s : Shape) (w : Word) : Option (Record m × Word) := do
  let (kind, tail) ← RowFlag.read w
  match kind with
  | .identity => some (.identity, tail)
  | .contradiction => some (.contradiction, tail)
  | .linear =>
    let (p, rest) ← PrimeScan.read (ShapeScan.storeShape (fun _ => []) s) tail
    let (rhs, xs, tail) ← RowFields.readFields p ((s.lookup p.val.val).getD 0) rest
    return (.linear p rhs xs, tail)

private def codeOf {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (hallowed : ∀ p ∈ P.primes, p ∣ m - 1) (p : P.primes) : ScalarCells.PrimeCode m :=
  ⟨⟨p.val, by
      have := Nat.le_of_dvd (by omega : 0 < m - 1) (hallowed p.val p.property)
      omega⟩, P.isPrime _ p.property, hallowed _ p.property⟩

private def residue {P : PrimeSpace} (p : P.primes) (a : P.Scalar p) : Fin p.val :=
  ⟨a.val, @ZMod.val_lt p.val (P.scalarNeZero p) a⟩

def recordOf {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (hallowed : ∀ p ∈ P.primes, p ∣ m - 1) : Equation P → Record m
  | .identity => .identity
  | .contradiction => .contradiction
  | .linear p f _ rhs => .linear (codeOf hm hallowed p) (residue p rhs)
    (List.ofFn fun i : Fin (P.dimension p) => residue p (f (Pi.single i 1)))

private theorem lookup_shapeOf {P : PrimeSpace} (p : P.primes) :
    (shapeOf P).lookup p.val = some (P.dimension p) := by
  have hpr : ((shapeOf P).map Prod.fst).Nodup := by
    rw [map_shape_primes]
    exact Finset.sort_nodup _ _
  apply lookup_of_mem (b := (p.val, P.dimension p)) hpr
  exact List.mem_map.mpr ⟨p, by simp, rfl⟩

private theorem mem_shapeOf {P : PrimeSpace} {p : Nat} :
    p ∈ (shapeOf P).map Prod.fst ↔ p ∈ P.primes := by
  rw [map_shape_primes, Finset.mem_sort]

theorem read_encodeEquation {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (ha : ∀ p ∈ P.primes, p ∣ m - 1) (e : Equation P) (tail : Word) :
    read (shapeOf P) (encodeEquation e ++ tail) = some (recordOf hm ha e, tail) := by
  cases e with
  | identity => rfl
  | contradiction => rfl
  | linear p f hf rhs =>
    let q := codeOf hm ha p
    let xs := List.ofFn fun i : Fin (P.dimension p) => residue p (f (Pi.single i 1))
    let bits := unary rhs.val ++ xs.flatMap (fun a => unary a.val) ++ tail
    have hprime : PrimeScan.read (ShapeScan.storeShape (fun _ => []) (shapeOf P))
        (unary p.val ++ bits) = some (q, bits) := by
      apply (PrimeScan.read_exact (shapeOf_valid m P ha) q).mpr
      exact ⟨mem_shapeOf.mpr p.property, rfl⟩
    have hfields : RowFields.readFields q (P.dimension p) bits =
        some (residue p rhs, xs, tail) := by
      apply (RowFields.readFields_exact q).mpr
      obtain ⟨i, hi⟩ := exists_nonzero_unit hf
      refine ⟨List.length_ofFn, ⟨residue p (f (Pi.single i 1)), List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩, rfl⟩
      exact fun h => hi ((ZMod.val_eq_zero _).mp h)
    have hbits : encodeEquation (.linear p f hf rhs) ++ tail = true :: (unary p.val ++ bits) := by
      simp [encodeEquation, bits, xs, List.ofFn_eq_map, List.flatMap_map, residue, List.append_assoc]
    rw [hbits]
    simp only [read, RowFlag.read, bind, Option.bind_some, hprime, pure, recordOf]
    have hlookup : (shapeOf P).lookup q.val.val = some (P.dimension p) := lookup_shapeOf p
    simp only [hlookup, Option.getD_some, hfields]
    rfl

private theorem ofFn_cast_get {α : Type} {n : Nat} (xs : List α) (h : xs.length = n) :
    List.ofFn (fun i : Fin n => xs.get (Fin.cast h.symm i)) = xs := by
  subst n
  exact List.ofFn_get xs

private theorem val_cast {m : Nat} {P : PrimeSpace} (p : P.primes) (q : ScalarCells.PrimeCode m)
    (he : p.val = q.val.val) (a : Fin q.val.val) :
    (a.val : P.Scalar p).val = a.val := by
  have := P.scalarNeZero p
  have ha : a.val < p.val := by rw [he]; exact a.isLt
  exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt ha)

private theorem read_sound {m : Nat} {P : PrimeSpace} (ha : ∀ p ∈ P.primes, p ∣ m - 1)
    {w tail : Word} {r : Record m} (h : read (shapeOf P) w = some (r, tail)) :
    ∃ e : Equation P, w = encodeEquation e ++ tail := by
  have hv := shapeOf_valid m P ha
  simp only [read, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨kind, rest⟩, hkind, h⟩ := h
  cases w with
  | nil => simp [RowFlag.read] at hkind
  | cons b w =>
    cases b
    · cases w with
      | nil => simp [RowFlag.read] at hkind
      | cons c w =>
        cases c
        · simp only [RowFlag.read, Option.some.injEq, Prod.mk.injEq] at hkind
          obtain ⟨rfl, rfl⟩ := hkind
          change some ((.identity : Record m), w) = some (r, tail) at h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.identity, rfl⟩
        · simp only [RowFlag.read, Option.some.injEq, Prod.mk.injEq] at hkind
          obtain ⟨rfl, rfl⟩ := hkind
          change some ((.contradiction : Record m), w) = some (r, tail) at h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.contradiction, rfl⟩
    · simp only [RowFlag.read, Option.some.injEq, Prod.mk.injEq] at hkind
      obtain ⟨rfl, rfl⟩ := hkind
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq, pure] at h
      obtain ⟨⟨q, fields⟩, hq, ⟨rhs, xs, last⟩, hfields, _, rfl⟩ := h
      obtain ⟨hqmem, rfl⟩ := (PrimeScan.read_exact hv q).mp hq
      let p : P.primes := ⟨q.val.val, mem_shapeOf.mp hqmem⟩
      have hlookup : (shapeOf P).lookup q.val.val = some (P.dimension p) := lookup_shapeOf p
      change RowFields.readFields q (((shapeOf P).lookup q.val.val).getD 0) fields =
        some (rhs, xs, last) at hfields
      simp only [hlookup, Option.getD_some] at hfields
      obtain ⟨hlen, hsome, hbits⟩ := (RowFields.readFields_exact q).mp hfields
      let vals : Fin (P.dimension p) → Fin q.val.val := fun i => xs.get (Fin.cast hlen.symm i)
      have hvals : List.ofFn vals = xs := ofFn_cast_get xs hlen
      let as : P.Block p := fun i => (vals i).val
      have hcoe (i : Fin (P.dimension p)) : (as i).val = (vals i).val := val_cast p q rfl _
      obtain ⟨a, ha, hnz⟩ := hsome
      have ha' : a ∈ List.ofFn vals := hvals ▸ ha
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp ha'
      have hnzas : as i ≠ 0 := by
        intro hz
        apply hnz
        rw [← hi, ← hcoe, hz, ZMod.val_zero]
      have hnonzero : rowFunctional p as ≠ 0 := by
        intro hz
        apply hnzas
        rw [← rowFunctional_single p as i, hz, LinearMap.zero_apply]
      let e : Equation P := .linear p (rowFunctional p as) hnonzero (rhs.val : P.Scalar p)
      refine ⟨e, ?_⟩
      have hrow : (List.finRange (P.dimension p)).flatMap
          (fun i => unary ((rowFunctional p as) (Pi.single i 1)).val) =
          xs.flatMap (fun a => unary a.val) := by
        have h := congrArg (fun ys : List (Fin q.val.val) => ys.flatMap (fun a => unary a.val)) hvals
        simpa [List.ofFn_eq_map, List.flatMap_map, rowFunctional_single, hcoe] using h
      rw [hbits]
      simp only [e, encodeEquation, hrow, val_cast p q rfl rhs, List.cons_append, List.append_assoc]
      rfl

/-- The machine-oriented parser retains exactly the flag, prime, right-hand
side and unit coefficients of the shared typed equation parser. -/
theorem read_agrees {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (ha : ∀ p ∈ P.primes, p ∣ m - 1) (w : Word) :
    read (shapeOf P) w = (readEquation P w).map (fun (e, tail) => (recordOf hm ha e, tail)) := by
  cases h : readEquation P w with
  | none =>
    simp only [Option.map_none]
    cases hr : read (shapeOf P) w with
    | none => rfl
    | some pair =>
      obtain ⟨r, tail⟩ := pair
      obtain ⟨e, he⟩ := read_sound ha hr
      rw [readEquation_exact.mpr he] at h
      contradiction
  | some value =>
    obtain ⟨e, tail⟩ := value
    rw [readEquation_exact.mp h]
    exact read_encodeEquation hm ha e tail

end RowCodec
namespace LiveCall

open Turing.TM2 (Cfg Stmt step stepAux)

variable {K L A B σ τ ρ : Type} {Γ : K → Type} {Δ : L → Type}
variable [DecidableEq K] [DecidableEq L]
variable (tape : K ↪ L) (symbol : ∀ k, Γ k ≃ Δ (tape k))
variable (regs : τ ≃ σ × ρ) (label : A → B)

private theorem step_matches (p : A → Stmt Γ A σ) (q : B → Stmt Δ B τ)
    (hq : ∀ l, ∃ ret, q (label l) = TypedCall.relocate tape symbol regs label ret (p l))
    {frame : (j : L) → List (Δ j)} {extra : ρ} {a b : Cfg Γ A σ} {a' : Cfg Δ B τ}
    (h : TypedCall.Matches tape symbol regs label none frame extra a a')
    (hs : step p a = some b) (hLive : b.l.isSome) :
    ∃ b', step q a' = some b' ∧ TypedCall.Matches tape symbol regs label none frame extra b b' := by
  rcases a with ⟨pc, v, s⟩
  rcases a' with ⟨pc', v', t⟩
  cases pc with
  | none => simp at hs
  | some pc =>
    have hp : pc' = some (label pc) := h.pc
    have hv : v' = regs.symm (v, extra) := regs.eq_symm_apply.mpr h.registers
    subst pc' v'
    simp only [step, Option.some.injEq] at hs
    subst b
    obtain ⟨ret, hq'⟩ := hq pc
    let b' := stepAux (TypedCall.relocate tape symbol regs label ret (p pc)) (regs.symm (v, extra)) t
    have hm : TypedCall.Matches tape symbol regs label ret frame extra (stepAux (p pc) v s) b' :=
      TypedCall.stepAux_matches tape symbol regs label ret (p pc) frame t s extra v
        h.privateStacks h.publicStacks
    refine ⟨b', by simp only [step, hq', b'], ?_, hm.registers, hm.privateStacks, hm.publicStacks⟩
    cases hl : (stepAux (p pc) v s).l with
    | none => simp [hl] at hLive
    | some l => simpa only [hl, Option.map_some, Option.some_or] using hm.pc

private theorem none_iterate {C : Type} (f : C → Option C) (n : Nat) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rwa [Function.iterate_succ_apply]

private theorem live_initial {K A σ : Type} {Γ : K → Type} [DecidableEq K]
    (p : A → Stmt Γ A σ) {a b : Cfg Γ A σ} (n : Nat)
    (hr : (flip bind (step p))^[n] (some a) = some b) (hb : b.l.isSome) :
    a.l.isSome := by
  cases ha : a.l with
  | some => simp
  | none =>
    cases n with
    | zero =>
      have he : a = b := Option.some.inj hr
      simp [← he, ha] at hb
    | succ n =>
      rw [Function.iterate_succ_apply] at hr
      change (flip bind (step p))^[n] (step p a) = some b at hr
      have hs : step p a = none := by cases a; simp_all
      rw [hs, none_iterate] at hr
      contradiction

private theorem lift_iterate (p : A → Stmt Γ A σ) (q : B → Stmt Δ B τ)
    (hq : ∀ l, ∃ ret, q (label l) = TypedCall.relocate tape symbol regs label ret (p l)) (n : Nat)
    {frame : (j : L) → List (Δ j)} {extra : ρ} {a b : Cfg Γ A σ} {a' : Cfg Δ B τ}
    (h : TypedCall.Matches tape symbol regs label none frame extra a a')
    (hr : (flip bind (step p))^[n] (some a) = some b) (hb : b.l.isSome) :
    ∃ b', (flip bind (step q))^[n] (some a') = some b' ∧
      TypedCall.Matches tape symbol regs label none frame extra b b' := by
  induction n generalizing a a' with
  | zero =>
    have he : a = b := Option.some.inj hr
    subst b
    exact ⟨a', rfl, h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hr
    change (flip bind (step p))^[n] (step p a) = some b at hr
    cases hs : step p a with
    | none =>
      rw [hs, none_iterate] at hr
      contradiction
    | some c =>
      rw [hs] at hr
      obtain ⟨c', hc', hmatch⟩ := step_matches tape symbol regs label p q hq h hs
        (live_initial p n hr hb)
      obtain ⟨b', hb', hm⟩ := ih hmatch hr
      refine ⟨b', ?_, hm⟩
      rw [Function.iterate_succ_apply]
      change (flip bind (step q))^[n] (step q a') = some b'
      rwa [hc']

/-- At a local continuation label, callers may choose a return address
depending on that label. No halt instruction is reached by this prefix. -/
theorem runs (p : A → Stmt Γ A σ) (q : B → Stmt Δ B τ)
    (hq : ∀ l, ∃ ret, q (label l) = TypedCall.relocate tape symbol regs label ret (p l))
    {frame : (j : L) → List (Δ j)} {extra : ρ} {a b : Cfg Γ A σ} {a' : Cfg Δ B τ} {n : Nat}
    (h : TypedCall.Matches tape symbol regs label none frame extra a a')
    (hr : BoundedUnary.Runs (step p) a b n) (hb : b.l.isSome) :
    ∃ b', TypedCall.Matches tape symbol regs label none frame extra b b' ∧
      BoundedUnary.Runs (step q) a' b' n := by
  obtain ⟨hr⟩ := hr
  obtain ⟨b', hb', hm⟩ := lift_iterate tape symbol regs label p q hq hr.steps h hr.evals_in_steps hb
  exact ⟨b', hm, ⟨⟨⟨hr.steps, hb'⟩, hr.steps_le_m⟩⟩⟩

end LiveCall

namespace PrimeScan

open Control (Procedure config)
open Turing.TM2.Stmt
open BoundedUnary (atLabel)

abbrev SelectedRegisters (m : Nat) := Option Bool × Option (ScalarCells.PrimeCode m)

private def selectedSymbol {m : Nat} (k : Stack m) :
    Bool ≃ (fun _ : Stack m => Bool) ((Function.Embedding.refl (Stack m)) k) :=
  Equiv.refl _

private def selectedResult {m : Nat} : Label m → Option (ScalarCells.PrimeCode m)
  | .accepted p => some p
  | _ => none

private def selectedCode {m : Nat} :
    (Label m ⊕ Option (ScalarCells.PrimeCode m)) →
      Turing.TM2.Stmt (fun _ : Stack m => Bool) (Label m ⊕ Option (ScalarCells.PrimeCode m))
        (SelectedRegisters m)
  | .inl l =>
    TypedCall.relocate (Function.Embedding.refl (Stack m)) selectedSymbol
      (Equiv.refl (SelectedRegisters m)) Sum.inl (some (.inr (selectedResult l))) (program l)
  | .inr r => load (fun v => (v.1, r)) halt

/-- Read a unary prime key and write its validated value to finite control. -/
def selected (m : Nat) : Procedure (fun _ : Stack m => Bool) (SelectedRegisters m) where
  Label := Label m ⊕ Option (ScalarCells.PrimeCode m)
  entry := .inl (.scan 0)
  code := selectedCode

private theorem selected_prefix {m : Nat} (frame : Stack m → Word) (w tail : Word)
    (v v' : Option Bool) (initial : Option (ScalarCells.PrimeCode m)) (l : Label m)
    {n : Nat}
    (hr : Control.Runs program (atLabel none frame (.scan 0) v w)
      (atLabel none frame l v' tail) n) :
    Control.Runs (selected m).code
      (config (some (selected m).entry) ((v, initial), Function.update frame none w))
      (config (some (.inl l)) ((v', initial), Function.update frame none tail)) n := by
  have hin : TypedCall.Matches (Function.Embedding.refl (Stack m)) selectedSymbol
      (Equiv.refl (SelectedRegisters m)) Sum.inl none frame initial
      (atLabel none frame (.scan 0) v w)
      (config (some (selected m).entry) ((v, initial), Function.update frame none w)) :=
    ⟨rfl, rfl,
      (fun k => by simp [selectedSymbol, config, atLabel]),
      (fun k h => False.elim (h k rfl))⟩
  obtain ⟨b, hb, hrun⟩ := LiveCall.runs (Function.Embedding.refl (Stack m)) selectedSymbol
    (Equiv.refl (SelectedRegisters m)) Sum.inl program (selected m).code
    (fun j => ⟨some (.inr (selectedResult j)), rfl⟩) hin hr (by rfl)
  have he : b = config (some (.inl l)) ((v', initial), Function.update frame none tail) := by
    rcases b with ⟨label, regs, tapes⟩
    simp only [config, Turing.TM2.Cfg.mk.injEq]
    refine ⟨hb.pc, hb.registers, ?_⟩
    funext k
    simpa [selectedSymbol, atLabel] using hb.privateStacks k
  exact he ▸ hrun

private theorem selected_finish {m : Nat} (frame : Stack m → Word) (tail : Word)
    (status : Option Bool) (initial : Option (ScalarCells.PrimeCode m)) (l : Label m)
    (h : program l = halt) :
    Control.Runs (selected m).code
      (config (some (.inl l)) ((status, initial), Function.update frame none tail))
      (config none ((status, selectedResult l), Function.update frame none tail)) 2 := by
  have hstep : Turing.TM2.step (selected m).code
      (config (some (.inl l)) ((status, initial), Function.update frame none tail)) =
      some (config (some (.inr (selectedResult l)))
        ((status, initial), Function.update frame none tail)) := by
    simp [selected, selectedCode, h, TypedCall.relocate, config]
  have hret : Turing.TM2.step (selected m).code
      (config (some (.inr (selectedResult l))) ((status, initial), Function.update frame none tail)) =
      some (config none ((status, selectedResult l), Function.update frame none tail)) := rfl
  exact (Control.Runs.one hstep).trans (Control.Runs.one hret)

theorem selected_runs {m : Nat} (frame : Stack m → Word) (v : Option Bool)
    (initial : Option (ScalarCells.PrimeCode m)) (w : Word) :
    match read frame w with
    | some (p, tail) =>
      tail.length ≤ w.length ∧
        (selected m).Runs ((v, initial), Function.update frame none w)
          ((some false, some p), Function.update frame none tail) (w.length + 4)
    | none =>
      ∃ status tail, tail.length ≤ w.length ∧
        (selected m).Runs ((v, initial), Function.update frame none w)
          ((status, none), Function.update frame none tail) (w.length + 4) := by
  have h := runs frame v w
  cases hr : read frame w with
  | none =>
    rw [hr] at h
    obtain ⟨status, tail, hlen, hrun⟩ := h
    have hpre := selected_prefix frame w tail v status initial .rejected hrun
    have hfin := selected_finish frame tail status initial .rejected (by rfl)
    exact ⟨status, tail, hlen, (hpre.trans hfin).weaken (by omega)⟩
  | some out =>
    obtain ⟨p, tail⟩ := out
    rw [hr] at h
    obtain ⟨hlen, hrun⟩ := h
    have hpre := selected_prefix frame w tail v (some false) initial (.accepted p) hrun
    have hfin := selected_finish frame tail (some false) initial (.accepted p) (by rfl)
    exact ⟨hlen, (hpre.trans hfin).weaken (by omega)⟩

end PrimeScan

namespace Rows

open Control (Procedure Store config setRegisters setRegisters_runs)
open Control.Procedure
open Turing.TM2.Stmt
open EliminationParserSpec (Command)

inductive Stack (m : Nat)
  | input | header (p : Fin m) | count | dimension | moved | used
  | reverseCells | cells | accum
  deriving DecidableEq, Fintype

abbrev Alphabet (m : Nat) : Stack m → Type
  | .reverseCells | .cells => Fin m
  | .accum => Command m
  | _ => Bool

instance (m : Nat) (k : Stack m) : Fintype (Alphabet m k) := by
  cases k <;> exact inferInstance

structure Registers (m : Nat) where
  ok : Bool
  bit : Option Bool
  flag : Option RowFlag.Kind
  prime : Option (ScalarCells.PrimeCode m)
  fields : RowFields.Registers m
  deriving Fintype

def initial (m : Nat) : Registers m :=
  ⟨true, none, none, none, ⟨none, none, false, none⟩⟩

def failed (m : Nat) : Registers m :=
  { initial m with ok := false }

abbrev Frame (m : Nat) := (k : Stack m) → List (Alphabet m k)

abbrev Proc (m : Nat) := Procedure (Alphabet m) (Registers m)

def frame {m : Nat} (s : Shape) (n : Nat) (w : Word) (acc : List (Command m)) : Frame m
  | .input => w
  | .header p => ShapeScan.storeShape (fun _ => []) s (some p)
  | .count => List.replicate n true
  | .accum => acc
  | .dimension | .moved | .used | .reverseCells | .cells => []

@[simp] private theorem frame_input {m n : Nat} {s : Shape} {w w' : Word}
    {acc : List (Command m)} :
    Function.update (frame s n w acc) Stack.input w' = frame s n w' acc := by
  funext k
  cases k <;> rfl

@[simp] private theorem frame_accum {m n : Nat} {s : Shape} {w : Word}
    {acc acc' : List (Command m)} :
    Function.update (frame s n w acc) Stack.accum acc' = frame s n w acc' := by
  funext k
  cases k <;> rfl

@[simp] private theorem frame_count {m n n' : Nat} {s : Shape} {w : Word}
    {acc : List (Command m)} :
    Function.update (frame s n w acc) Stack.count (List.replicate n' true) =
      frame s n' w acc := by
  funext k
  cases k <;> rfl

private abbrev headerTape {m : Nat} : ShapeScan.Stack m ↪ Stack m where
  toFun := fun k => k.elim .input .header
  inj' := by rintro (_ | p) (_ | q) h <;> simp_all

private def headerSymbol {m : Nat} (k : ShapeScan.Stack m) :
    Bool ≃ Alphabet m (headerTape k) := by
  cases k <;> exact Equiv.refl _

private def registersFlag {m : Nat} :
    Registers m ≃ Option RowFlag.Kind ×
      (Bool × Option Bool × Option (ScalarCells.PrimeCode m) × RowFields.Registers m) where
  toFun r := (r.flag, r.ok, r.bit, r.prime, r.fields)
  invFun r := ⟨r.2.1, r.2.2.1, r.1, r.2.2.2.1, r.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def registersBit {m : Nat} :
    Registers m ≃ Option Bool ×
      (Bool × Option RowFlag.Kind × Option (ScalarCells.PrimeCode m) × RowFields.Registers m) where
  toFun r := (r.bit, r.ok, r.flag, r.prime, r.fields)
  invFun r := ⟨r.2.1, r.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def registersFields {m : Nat} :
    Registers m ≃ RowFields.Registers m ×
      (Bool × Option Bool × Option RowFlag.Kind × Option (ScalarCells.PrimeCode m)) where
  toFun r := (r.fields, r.ok, r.bit, r.flag, r.prime)
  invFun r := ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, r.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def registersCell {m : Nat} :
    Registers m ≃ Option (Fin m) ×
      (Bool × Option Bool × Option RowFlag.Kind × Option (ScalarCells.PrimeCode m) ×
        Option Bool × Option (Fin m) × Bool) where
  toFun r := (r.fields.cell, r.ok, r.bit, r.flag, r.prime,
    r.fields.bit, r.fields.rhs, r.fields.nonzero)
  invFun r := ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1,
    ⟨r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2, r.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def registersOK {m : Nat} :
    Registers m ≃ Bool ×
      (Option Bool × Option RowFlag.Kind × Option (ScalarCells.PrimeCode m) × RowFields.Registers m) where
  toFun r := (r.ok, r.bit, r.flag, r.prime, r.fields)
  invFun r := ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev flagTape (m : Nat) : Unit ↪ Stack m :=
  ⟨fun _ => .input, fun _ _ _ => Subsingleton.elim _ _⟩

private def flagSymbol (m : Nat) (k : Unit) : Bool ≃ Alphabet m (flagTape m k) :=
  Equiv.refl Bool

private def flagLocal : Procedure (fun _ : Unit => Bool) (Option RowFlag.Kind) :=
  ⟨Unit, (), RowFlag.program⟩

private def flag (m : Nat) : Proc m :=
  TypedCall.procedure (flagTape m) (flagSymbol m) registersFlag flagLocal

private theorem install_flag {m n : Nat} {s : Shape} {w w' : Word} {acc : List (Command m)} :
    TypedCall.install (flagTape m) (flagSymbol m)
      (frame s n w acc) (fun _ => w') = frame s n w' acc := by
  funext k
  cases k
  case input =>
    change TypedCall.install (flagTape m) (flagSymbol m)
      (frame s n w acc) (fun _ => w') (flagTape m ()) = _
    rw [TypedCall.install_on]
    simp [frame, flagSymbol, Equiv.coe_refl, List.map_id_fun]
  all_goals rw [TypedCall.install_off _ _ _ _ (by rintro ⟨⟩; simp [flagTape])]; rfl

private theorem flag_runs {m n : Nat} (s : Shape) (w : Word) (acc : List (Command m)) :
    match RowFlag.read w with
    | some (k, tail) =>
      (flag m).Runs (initial m, frame s n w acc)
        ({ initial m with flag := some k }, frame s n tail acc) 1
    | none =>
      (flag m).Runs (initial m, frame s n w acc) (initial m, frame s n [] acc) 1 := by
  have h := RowFlag.runs w
  cases he : RowFlag.read w with
  | none =>
    rw [he] at h
    have hr : flagLocal.Runs (none, fun _ => w) (none, fun _ => []) 1 := h
    have hh := TypedCall.procedure_runs (flagTape m)
      (flagSymbol m) registersFlag flagLocal (frame s n w acc)
      ((registersFlag (initial m)).2) hr
    simp only [install_flag] at hh
    exact hh
  | some x =>
    rcases x with ⟨k, tail⟩
    rw [he] at h
    have hr : flagLocal.Runs (none, fun _ => w) (some k, fun _ => tail) 1 := h
    have hh := TypedCall.procedure_runs (flagTape m)
      (flagSymbol m) registersFlag flagLocal (frame s n w acc)
      ((registersFlag (initial m)).2) hr
    simp only [install_flag] at hh
    exact hh

def _root_.TopicsUA.CSP.Runtime.EliminationParser.RowCodec.Record.commands {m : Nat} :
    RowCodec.Record m → List (Command m)
  | .identity => [.identity]
  | .contradiction => [.contradiction]
  | .linear p rhs xs => .linear p.val (RowFields.cellCode p rhs) ::
    xs.map (fun a => .coefficient (RowFields.cellCode p a)) ++ [.endRow]

theorem _root_.TopicsUA.CSP.Runtime.EliminationParser.RowCodec.recordOf_commands
    {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace} (ha : ∀ p ∈ P.primes, p ∣ m - 1) (r : Equation P) :
    (RowCodec.recordOf hm ha r).commands = EliminationParserSpec.encodeCommand m hm ha r := by
  cases r with
  | identity => rfl
  | contradiction => rfl
  | linear p f hf rhs =>
    simp [RowCodec.recordOf, RowCodec.Record.commands, EliminationParserSpec.encodeCommand,
      RowCodec.codeOf, RowCodec.residue, RowFields.cellCode, List.ofFn_eq_map, List.map_map,
      Function.comp_def]


private def workFrame {m : Nat} (s : Shape) (n : Nat) (acc : List (Command m))
    (f : RowFields.Frame m) : Frame m
  | .input => f.input
  | .header p => ShapeScan.storeShape (fun _ => []) s (some p)
  | .count => List.replicate n true
  | .dimension => f.dimension
  | .moved => []
  | .used => f.used
  | .reverseCells => f.reverseCells
  | .cells => f.cells
  | .accum => acc

private theorem workFrame_empty {m n : Nat} {s : Shape} {w : Word} {acc : List (Command m)} :
    workFrame s n acc ⟨w, [], [], [], []⟩ = frame s n w acc := by
  funext k
  cases k <;> rfl

private abbrev dimensionTape {m : Nat} (p : Fin m) : DimensionCopy.Stack ↪ Stack m where
  toFun
    | .source => .header p
    | .counter => .dimension
    | .moved => .moved
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

private def dimensionSymbol {m : Nat} (p : Fin m) (k : DimensionCopy.Stack) :
    Bool ≃ Alphabet m (dimensionTape p k) := by
  cases k <;> exact Equiv.refl _

private def dimensionLocal :
    Procedure (fun _ : DimensionCopy.Stack => Bool) (Option Bool) :=
  ⟨DimensionCopy.Label, .start, DimensionCopy.program⟩

private def dimension {m : Nat} (p : Fin m) : Proc m :=
  TypedCall.procedure (dimensionTape p) (dimensionSymbol p) registersBit dimensionLocal

private theorem install_dimension {m n : Nat} {s : Shape} {w : Word} {acc : List (Command m)}
    (p : Fin m) (d : Word) :
    TypedCall.install (dimensionTape p) (dimensionSymbol p)
      (frame s n w acc) (DimensionCopy.tapes (frame s n w acc (.header p)) d []) =
        workFrame s n acc ⟨w, d, [], [], []⟩ := by
  funext k
  cases k
  case dimension =>
    change TypedCall.install (dimensionTape p) (dimensionSymbol p)
      (frame s n w acc) _ (dimensionTape p .counter) = _
    rw [TypedCall.install_on]
    simp [dimensionSymbol, DimensionCopy.tapes, workFrame, Equiv.coe_refl, List.map_id_fun]
  case moved =>
    change TypedCall.install (dimensionTape p) (dimensionSymbol p)
      (frame s n w acc) _ (dimensionTape p .moved) = _
    rw [TypedCall.install_on]
    rfl
  case header q =>
    by_cases hq : q = p
    · subst q
      change TypedCall.install (dimensionTape p) (dimensionSymbol p)
        (frame s n w acc) _ (dimensionTape p .source) = _
      rw [TypedCall.install_on]
      simp [dimensionSymbol, DimensionCopy.tapes, workFrame, frame, Equiv.coe_refl, List.map_id_fun]
    · have h : ∀ k, dimensionTape p k ≠ Stack.header q := by
        intro k
        cases k
        · change Stack.header p ≠ Stack.header q
          simpa using Ne.symm hq
        · nofun
        · nofun
      rw [TypedCall.install_off _ _ _ _ h]
      rfl
  all_goals
    rw [TypedCall.install_off _ _ _ _ (by intro k; cases k <;> simp [dimensionTape])]
    rfl

private theorem dimension_runs {m n d : Nat} {s : Shape} {w : Word} {acc : List (Command m)}
    (r : Registers m) (p : Fin m)
    (hp : frame s n w acc (.header p) = false :: List.replicate d true) :
    (dimension p).Runs (r, frame s n w acc)
      ({ r with bit := none }, workFrame s n acc ⟨w, List.replicate d true, [], [], []⟩)
      (2 * d + 3) := by
  have h : dimensionLocal.Runs
      (r.bit, DimensionCopy.tapes (frame s n w acc (.header p)) [] [])
      (none, DimensionCopy.tapes (frame s n w acc (.header p)) (List.replicate d true) [])
      (2 * d + 3) := by
    rw [hp]
    exact DimensionCopy.runs d r.bit
  have hh := TypedCall.procedure_runs (dimensionTape p) (dimensionSymbol p) registersBit
    dimensionLocal (frame s n w acc) ((registersBit r).2) h
  simp only [install_dimension, workFrame_empty] at hh
  exact hh

private abbrev fieldsTape (m : Nat) : RowFields.Stack ↪ Stack m where
  toFun
    | .input => .input
    | .dimension => .dimension
    | .used => .used
    | .reverseCells => .reverseCells
    | .cells => .cells
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

private def fieldsSymbol (m : Nat) (k : RowFields.Stack) :
    RowFields.Alphabet m k ≃ Alphabet m (fieldsTape m k) := by
  cases k <;> exact Equiv.refl _

private def fieldsLocal {m : Nat} (p : ScalarCells.PrimeCode m) :
    Procedure (RowFields.Alphabet m) (RowFields.Registers m) :=
  ⟨RowFields.Label p.val.val, .rhs (RowFields.zero p), RowFields.program p⟩

private def fields {m : Nat} (p : ScalarCells.PrimeCode m) : Proc m :=
  TypedCall.procedure (fieldsTape m) (fieldsSymbol m) registersFields (fieldsLocal p)

private theorem install_fields {m n : Nat} {s : Shape} {w : Word} {acc : List (Command m)}
    (f : RowFields.Frame m) :
    TypedCall.install (fieldsTape m) (fieldsSymbol m) (frame s n w acc) f.tapes =
      workFrame s n acc f := by
  funext k
  cases k
  case input =>
    change TypedCall.install (fieldsTape m) (fieldsSymbol m) (frame s n w acc) f.tapes
      (fieldsTape m .input) = _
    rw [TypedCall.install_on]
    simp [fieldsSymbol, RowFields.Frame.tapes, workFrame, Equiv.coe_refl, List.map_id_fun]
  case dimension =>
    change TypedCall.install (fieldsTape m) (fieldsSymbol m) (frame s n w acc) f.tapes
      (fieldsTape m .dimension) = _
    rw [TypedCall.install_on]
    simp [fieldsSymbol, RowFields.Frame.tapes, workFrame, Equiv.coe_refl, List.map_id_fun]
  case used =>
    change TypedCall.install (fieldsTape m) (fieldsSymbol m) (frame s n w acc) f.tapes
      (fieldsTape m .used) = _
    rw [TypedCall.install_on]
    simp [fieldsSymbol, RowFields.Frame.tapes, workFrame, Equiv.coe_refl, List.map_id_fun]
  case reverseCells =>
    change TypedCall.install (fieldsTape m) (fieldsSymbol m) (frame s n w acc) f.tapes
      (fieldsTape m .reverseCells) = _
    rw [TypedCall.install_on]
    simp [fieldsSymbol, RowFields.Frame.tapes, workFrame, Equiv.coe_refl, List.map_id_fun]
  case cells =>
    change TypedCall.install (fieldsTape m) (fieldsSymbol m) (frame s n w acc) f.tapes
      (fieldsTape m .cells) = _
    rw [TypedCall.install_on]
    simp [fieldsSymbol, RowFields.Frame.tapes, workFrame, Equiv.coe_refl, List.map_id_fun]
  all_goals
    rw [TypedCall.install_off _ _ _ _ (by intro k; cases k <;> simp [fieldsTape])]
    rfl

private abbrev fieldsBudget (d l : Nat) := (d + 1) * (l + 4) + l + 2 * d + 6

private theorem fields_runs {m n d : Nat} (s : Shape) (w : Word) (acc : List (Command m))
    (r : Registers m) (p : ScalarCells.PrimeCode m) (hr : r.fields = RowFields.clean none false) :
    let start := (r, workFrame s n acc ⟨w, List.replicate d true, [], [], []⟩)
    match RowFields.readFields p d w with
    | some (rhs, xs, tail) =>
        (fields p).Runs start ({ r with fields := RowFields.clean (some (RowFields.cellCode p rhs)) true },
          workFrame s n acc ⟨tail, List.replicate d true, [], [], xs.map (RowFields.cellCode p)⟩)
          (fieldsBudget d w.length)
    | none => ∃ f, (fields p).Runs start (r, workFrame s n acc f) (fieldsBudget d w.length) := by
  have h := RowFields.runs p d w
  let extra := (registersFields r).2
  cases hread : RowFields.readFields p d w with
  | none =>
    simp only [hread] at h
    obtain ⟨f, hf⟩ := h
    have hh : (fieldsLocal p).Runs ((RowFields.start p d w).var, (RowFields.start p d w).stk)
        ((RowFields.rejected (q := p.val.val) f).var, f.tapes) (fieldsBudget d w.length) := hf
    refine ⟨f, ?_⟩
    have hstart : registersFields.symm ((RowFields.start p d w).var, extra) = r := by
      change registersFields.symm (RowFields.clean none false, extra) = r
      rw [← hr]
      exact (registersFields : Registers m ≃ _).symm_apply_apply r
    have hend : registersFields.symm ((RowFields.rejected (q := p.val.val) f).var, extra) = r := hstart
    have hh₁ := TypedCall.procedure_runs (fieldsTape m) (fieldsSymbol m) registersFields
      (fieldsLocal p) (frame s n w acc) extra hh
    rw [hstart, hend] at hh₁
    simp only [RowFields.start, RowFields.atLabel, RowFields.cfg, RowFields.loopFrame,
      install_fields] at hh₁
    exact hh₁
  | some pair =>
    rcases pair with ⟨rhs, xs, tail⟩
    simp only [hread] at h
    have hh : (fieldsLocal p).Runs ((RowFields.start p d w).var, (RowFields.start p d w).stk)
        ((RowFields.success p d rhs xs tail).var, (RowFields.success p d rhs xs tail).stk)
        (fieldsBudget d w.length) := h
    have hstart : registersFields.symm ((RowFields.start p d w).var, extra) = r := by
      change registersFields.symm (RowFields.clean none false, extra) = r
      rw [← hr]
      exact (registersFields : Registers m ≃ _).symm_apply_apply r
    have hh' := TypedCall.procedure_runs (fieldsTape m) (fieldsSymbol m) registersFields
      (fieldsLocal p) (frame s n w acc) extra hh
    rw [hstart] at hh'
    simp only [RowFields.start, RowFields.atLabel, RowFields.cfg, RowFields.loopFrame,
      RowFields.success, install_fields] at hh'
    exact hh'

private def emit {m : Nat} (c : Command m) : Proc m :=
  atom (push .accum (fun _ => c) (load (fun _ => initial m) halt))

private theorem emit_runs {m n : Nat} (s : Shape) (w : Word) (acc : List (Command m))
    (r : Registers m) (c : Command m) :
    (emit c).Runs (r, frame s n w acc) (initial m, frame s n w (c :: acc)) 1 := by
  apply atom_runs
  simp [Turing.TM2.stepAux, config, show frame s n w acc Stack.accum = acc from rfl]


private def emitLinearHeader {m : Nat} (p : ScalarCells.PrimeCode m) : Proc m :=
  atom (push .accum (fun r => .linear p.val (r.fields.rhs.getD p.val)) halt)

private def dimensionRegs (m : Nat) :=
  ((registersOK (m := m)).trans (Equiv.prodComm _ _)).trans (Equiv.prodUnique _ Unit).symm

private def cellRegs (m : Nat) :=
  ((registersCell (m := m)).trans (Equiv.prodComm _ _)).trans (Equiv.prodUnique _ Unit).symm

private def clearDimension (m : Nat) : Proc m :=
  TypedCall.overlay (dimensionRegs m) (Control.StackOps.clear (Γ := Alphabet m) .dimension)

private def transferCells {m : Nat} (p : ScalarCells.PrimeCode m) : Proc m :=
  TypedCall.overlay (cellRegs m)
    (Control.StackOps.transfer (Γ := Alphabet m) .cells .accum Command.coefficient p.val)

private def finishLinear {m : Nat} (p : ScalarCells.PrimeCode m) : Proc m :=
  (clearDimension m).seq ((emitLinearHeader p).seq ((transferCells p).seq (emit .endRow)))

private theorem finishLinear_runs {m n d : Nat} (s : Shape) (tail : Word) (acc : List (Command m))
    (r : Registers m) (p : ScalarCells.PrimeCode m) (rhs : Fin p.val.val)
    (xs : List (Fin p.val.val)) (hr : r.fields = RowFields.clean (some (RowFields.cellCode p rhs)) true) :
    (finishLinear p).Runs
      (r, workFrame s n acc ⟨tail, List.replicate d true, [], [], xs.map (RowFields.cellCode p)⟩)
      (initial m, frame s n tail ((RowCodec.Record.linear p rhs xs).commands.reverse ++ acc))
      (d + xs.length + 4) := by
  let f : RowFields.Frame m := ⟨tail, List.replicate d true, [], [], xs.map (RowFields.cellCode p)⟩
  let g := { f with dimension := [] }
  let r' := {r with ok := false}
  let head : Command m := .linear p.val (RowFields.cellCode p rhs)
  let acc' := head :: acc
  have h₁ : (clearDimension m).Runs (r, workFrame s n acc f)
      (r', workFrame s n acc g) (d + 1) := by
    have hup : Function.update (workFrame s n acc f) Stack.dimension [] =
        workFrame s n acc g := by funext k; cases k <;> rfl
    have hh := TypedCall.overlay_runs (dimensionRegs m) ()
      (Control.StackOps.clear (Γ := Alphabet m) .dimension)
      (Control.StackOps.clear_runs (Γ := Alphabet m) .dimension ((registersOK r).2) r.ok
        (workFrame s n acc f))
    change (clearDimension m).Runs (r, workFrame s n acc f)
      (r', Function.update (workFrame s n acc f) Stack.dimension [])
      ((workFrame s n acc f Stack.dimension).length + 1) at hh
    simpa only [hup, show (workFrame s n acc f Stack.dimension).length = d by simp [workFrame, f]]
      using hh
  have h₂ : (emitLinearHeader p).Runs (r', workFrame s n acc g)
      (r', workFrame s n acc' g) 1 := by
    have hup : Function.update (workFrame s n acc g) Stack.accum acc' =
        workFrame s n acc' g := by funext k; cases k <;> rfl
    apply atom_runs
    have hrhs : r'.fields.rhs.getD p.val = RowFields.cellCode p rhs := by
      simp [r', hr, RowFields.clean]
    change config none (r', Function.update (workFrame s n acc g) Stack.accum
      (Command.linear p.val (r'.fields.rhs.getD p.val) :: workFrame s n acc g Stack.accum)) =
      config none (r', workFrame s n acc' g)
    rw [hrhs, show workFrame s n acc g Stack.accum = acc from rfl]
    exact congrArg (fun t => config none (r', t)) hup
  let acc'' := (xs.map (fun a => Command.coefficient (RowFields.cellCode p a))).reverse ++ acc'
  have h₃ : (transferCells p).Runs (r', workFrame s n acc' g)
      (r', frame s n tail acc'') (xs.length + 1) := by
    have hup : Function.update
        (Function.update (workFrame s n acc' g) Stack.accum acc'') Stack.cells [] =
          frame s n tail acc'' := by funext k; cases k <;> rfl
    have hc : r'.fields.cell = none := by simp [r', hr, RowFields.clean]
    have hr' : { r' with fields := { r'.fields with cell := none } } = r' := by
      rw [← hc]
    have hh := TypedCall.overlay_runs (cellRegs m) ()
      (Control.StackOps.transfer (Γ := Alphabet m) .cells .accum Command.coefficient p.val)
      (Control.StackOps.transfer_runs (Γ := Alphabet m) .cells .accum (by nofun)
        Command.coefficient p.val ((registersCell r').2) r'.fields.cell (workFrame s n acc' g))
    change (transferCells p).Runs (r', workFrame s n acc' g)
      ({ r' with fields := { r'.fields with cell := none } },
        Function.update (Function.update (workFrame s n acc' g) Stack.accum
          ((((xs.map (RowFields.cellCode p)).map Command.coefficient).reverse) ++ acc')) Stack.cells [])
      ((xs.map (RowFields.cellCode p)).length + 1) at hh
    have hacc : (((xs.map (RowFields.cellCode p)).map Command.coefficient).reverse) ++ acc' = acc'' := by
      simp [acc'', List.map_map, Function.comp_def]
    simpa only [hr', hacc, hup, List.length_map] using hh
  have h₄ := emit_runs s tail acc'' r' Command.endRow (n := n)
  have h := seq_runs h₁ (seq_runs h₂ (seq_runs h₃ h₄))
  simpa [finishLinear, RowCodec.Record.commands, List.reverse_append, List.reverse_cons,
    List.append_assoc, acc'', acc', head, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h


private def registersPrime {m : Nat} :
    Registers m ≃ PrimeScan.SelectedRegisters m ×
      (Bool × Option RowFlag.Kind × RowFields.Registers m) where
  toFun r := ((r.bit, r.prime), r.ok, r.flag, r.fields)
  invFun r := ⟨r.2.1, r.1.1, r.2.2.1, r.1.2, r.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def selectPrime (m : Nat) : Proc m :=
  TypedCall.procedure headerTape headerSymbol registersPrime (PrimeScan.selected m)

private theorem install_header {m n : Nat} {s : Shape} {w tail : Word}
    {acc : List (Command m)} :
    TypedCall.install headerTape headerSymbol (frame s n w acc)
      (Function.update (ShapeScan.storeShape (fun _ => []) s) none tail) =
        frame s n tail acc := by
  funext k
  cases k
  case input =>
    change TypedCall.install headerTape headerSymbol (frame s n w acc) _
      (headerTape (none : ShapeScan.Stack m)) = _
    rw [TypedCall.install_on]
    simp [headerSymbol, frame]
    exact List.map_id _
  case header p =>
    change TypedCall.install headerTape headerSymbol (frame s n w acc) _
      (headerTape (some p)) = _
    rw [TypedCall.install_on]
    simp [headerSymbol, frame]
    exact List.map_id _
  all_goals
    rw [TypedCall.install_off _ _ _ _ (by rintro (_ | p) <;> nofun)]
    rfl

private theorem selectPrime_runs {m n : Nat} (s : Shape) (w : Word)
    (acc : List (Command m)) (r : Registers m) :
    match PrimeScan.read (ShapeScan.storeShape (fun _ => []) s) w with
    | some (p, tail) =>
      tail.length ≤ w.length ∧
        (selectPrime m).Runs (r, frame s n w acc)
          ({ r with bit := some false, prime := some p }, frame s n tail acc) (w.length + 4)
    | none =>
      ∃ status tail, tail.length ≤ w.length ∧
        (selectPrime m).Runs (r, frame s n w acc)
          ({ r with bit := status, prime := none }, frame s n tail acc) (w.length + 4) := by
  let h := ShapeScan.storeShape (m := m) (fun _ => []) s
  have hr := PrimeScan.selected_runs h r.bit r.prime w
  change match PrimeScan.read h w with
    | some (p, tail) => _
    | none => _
  cases he : PrimeScan.read h w with
  | some pair =>
    rcases pair with ⟨p, tail⟩
    rw [he] at hr
    obtain ⟨hlen, hrun⟩ := hr
    refine ⟨hlen, ?_⟩
    have hh := TypedCall.procedure_runs headerTape headerSymbol registersPrime (PrimeScan.selected m)
      (frame s n w acc) ((registersPrime r).2) hrun
    dsimp only [h] at hh
    simp only [install_header] at hh
    exact hh
  | none =>
    rw [he] at hr
    obtain ⟨status, tail, hlen, hrun⟩ := hr
    refine ⟨status, tail, hlen, ?_⟩
    have hh := TypedCall.procedure_runs headerTape headerSymbol registersPrime (PrimeScan.selected m)
      (frame s n w acc) ((registersPrime r).2) hrun
    dsimp only [h] at hh
    simp only [install_header] at hh
    exact hh

private theorem flag_suffix_le {kind : RowFlag.Kind} {w tail : Word}
    (h : RowFlag.read w = some (kind, tail)) : tail.length ≤ w.length := by
  cases w with
  | nil => simp [RowFlag.read] at h
  | cons b w =>
    cases b
    · cases w with
      | nil => simp [RowFlag.read] at h
      | cons c w =>
        cases c <;> simp [RowFlag.read] at h <;> obtain ⟨_, rfl⟩ := h <;> simp <;> omega
    · simp [RowFlag.read] at h
      obtain ⟨_, rfl⟩ := h
      simp

private def reject (m : Nat) : Proc m :=
  setRegisters (failed m)

private def primeKeys (m : Nat) : List (ScalarCells.PrimeCode m) :=
  (List.finRange m).filterMap fun p => ScalarCells.readPrime m p.val

private theorem mem_primeKeys {m : Nat} (p : ScalarCells.PrimeCode m) : p ∈ primeKeys m := by
  refine List.mem_filterMap.mpr ⟨p.val, List.mem_finRange _, ?_⟩
  exact PrimeScan.readPrime_self p

private theorem primeKeys_length_le (m : Nat) : (primeKeys m).length ≤ m := by
  simpa only [primeKeys, List.length_finRange] using
    List.length_filterMap_le (l := List.finRange m) (f := fun p => ScalarCells.readPrime m p.val)

end Rows

namespace RowCodec

theorem readList_agrees {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (ha : ∀ p ∈ P.primes, p ∣ m - 1) (n : Nat) (w : Word) :
    readList (read (m := m) (shapeOf P)) n w =
      (readList (readEquation P) n w).map
        (fun (rows, tail) => (rows.map (recordOf hm ha), tail)) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [readList, read_agrees hm ha]
    cases he : readEquation P w with
    | none => rfl
    | some e =>
      obtain ⟨e, tail⟩ := e
      simp only [Option.map_some, bind, Option.bind_some, ih]
      cases readList (readEquation P) n tail <;> rfl

theorem commands_records {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (ha : ∀ p ∈ P.primes, p ∣ m - 1) (rows : List (Equation P)) :
    (rows.map (recordOf hm ha)).flatMap Record.commands =
      EliminationParserSpec.encodeCommands m hm ha rows := by
  simp [EliminationParserSpec.encodeCommands, List.flatMap_map, recordOf_commands]

end RowCodec

namespace Rows

open Control (Store setRegisters setRegisters_runs)
open Control.Procedure
open EliminationParserSpec (Command)

private def readsLinear {m : Nat} (s : Shape) (w : Word) : Option (RowCodec.Record m × Word) := do
  let (p, rest) ← PrimeScan.read (ShapeScan.storeShape (fun _ => []) s) w
  let (rhs, xs, tail) ← RowFields.readFields p ((s.lookup p.val.val).getD 0) rest
  return (.linear p rhs xs, tail)

private def Outcome {m : Nat} (p : Proc m) (start : Store (Alphabet m) (Registers m))
    (s : Shape) (n : Nat) (acc : List (Command m)) (result : Option (RowCodec.Record m × Word))
    (len budget : Nat) : Prop :=
  match result with
  | some (record, tail) => tail.length ≤ len ∧
      p.Runs start (initial m, frame s n tail (record.commands.reverse ++ acc)) budget
  | none => ∃ f, p.Runs start (failed m, f) budget

private def linear {m : Nat} (p : ScalarCells.PrimeCode m) : Proc m :=
  (dimension p.val).seq ((fields p).seq
    (choose (fun r => r.fields.nonzero) (finishLinear p) (reject m)))

private theorem fieldsBudget_mono {d w N : Nat} (hd : d ≤ N) (hw : w ≤ N) :
    fieldsBudget d w ≤ fieldsBudget N N := by
  have h := Nat.mul_le_mul (Nat.add_le_add_right hd 1) (Nat.add_le_add_right hw 4)
  dsimp only [fieldsBudget] at *
  omega

private abbrev linearBudget (N : Nat) := fieldsBudget N N + 4 * N + 8

private theorem linear_runs {m n d N : Nat} (s : Shape) (w : Word) (acc : List (Command m))
    (r : Registers m) (p : ScalarCells.PrimeCode m)
    (hr : r.fields = RowFields.clean none false)
    (hp : frame s n w acc (.header p.val) = false :: List.replicate d true)
    (hd : d ≤ N) (hw : w.length ≤ N) :
    Outcome (linear p) (r, frame s n w acc) s n acc
      ((RowFields.readFields p d w).map fun (rhs, xs, tail) => (.linear p rhs xs, tail))
      w.length (linearBudget N) := by
  let r' := {r with bit := none}
  have hdim := dimension_runs r p.val hp
  have hfields := fields_runs (n := n) (d := d) s w acc r' p hr
  have hbound := fieldsBudget_mono hd hw
  cases hread : RowFields.readFields p d w with
  | none =>
    simp only [hread] at hfields
    obtain ⟨f, hfields⟩ := hfields
    have hfailed := setRegisters_runs (failed m) r' (workFrame s n acc f)
    have hchoose := choose_false (test := fun r => r.fields.nonzero) (p := finishLinear p)
      (show r'.fields.nonzero = false from congrArg RowFields.Registers.nonzero hr) hfailed
    refine ⟨_, (seq_runs hdim (seq_runs hfields hchoose)).weaken ?_⟩
    dsimp only [linearBudget]
    omega
  | some out =>
    obtain ⟨rhs, xs, tail⟩ := out
    simp only [hread] at hfields
    obtain ⟨hlen, _, hbits⟩ := (RowFields.readFields_exact p).mp hread
    have htail : tail.length ≤ w.length := by simp only [hbits, List.length_append]; omega
    let r'' := { r' with fields := RowFields.clean (some (RowFields.cellCode p rhs)) true }
    have hfinal := finishLinear_runs (n := n) (d := d) s tail acc r'' p rhs xs rfl
    have hchoose := choose_true (test := fun r => r.fields.nonzero) (q := reject m)
      (show r''.fields.nonzero = true from rfl) hfinal
    refine ⟨htail, (seq_runs hdim (seq_runs hfields hchoose)).weaken ?_⟩
    dsimp only [linearBudget]
    omega

private instance primeCodeDecidableEq (m : Nat) : DecidableEq (ScalarCells.PrimeCode m) :=
  inferInstanceAs (DecidableEq {p : Fin m // p.val.Prime ∧ p.val ∣ m - 1})

private def dispatchPrime (m : Nat) : Proc m :=
  dispatch (fun r => r.prime) linear (reject m) (primeKeys m)

private def linearRow (m : Nat) : Proc m :=
  (selectPrime m).seq (dispatchPrime m)

private abbrev linearRowBudget (m N : Nat) := linearBudget N + N + m + 5

private theorem linearRow_runs {m n N : Nat} (s : Shape) (w : Word) (acc : List (Command m))
    (r : Registers m) (hv : ValidShape m s)
    (hd : ∀ b ∈ s, b.2 ≤ N) (hw : w.length ≤ N)
    (hr : r.fields = RowFields.clean none false) :
    Outcome (linearRow m) (r, frame s n w acc) s n acc (readsLinear s w)
      w.length (linearRowBudget m N) := by
  have hh := selectPrime_runs (n := n) s w acc r
  have hkeys := primeKeys_length_le m
  cases hp : PrimeScan.read (m := m) (ShapeScan.storeShape (fun _ => []) s) w with
  | none =>
    simp only [hp] at hh
    obtain ⟨status, tail, _, hrun⟩ := hh
    let r' := {r with bit := status, prime := none}
    have hr' := setRegisters_runs (failed m) r' (frame s n tail acc)
    have hfall := dispatch_fallback_runs (key := fun r => r.prime) (body := linear)
      (primeKeys m) (fun _ _ => by simp [r']) hr'
    have hfull := seq_runs hrun hfall
    simp only [readsLinear, bind, hp, Option.bind_none, Outcome]
    refine ⟨_, hfull.weaken ?_⟩
    dsimp only [linearRowBudget]
    omega
  | some out =>
    obtain ⟨p, rest⟩ := out
    simp only [hp] at hh
    obtain ⟨hlen, hrun⟩ := hh
    obtain ⟨hmem, _⟩ := (PrimeScan.read_exact hv p).mp hp
    obtain ⟨⟨q, d⟩, hb, he⟩ := List.mem_map.mp hmem
    change q = p.val.val at he
    subst q
    let r' := {r with bit := some false, prime := some p}
    have hp' : frame s n rest acc (.header p.val) = false :: List.replicate d true := by
      change ShapeScan.storeShape (fun _ => []) s (some p.val) = _
      rw [ShapeScan.storeShape_present hv p.val d hb]
      simp
    have hlookup := lookup_of_mem (hv.1.imp Nat.ne_of_lt) hb
    have hlin := linear_runs (N := N) s rest acc r' p hr hp' (hd _ hb) (hlen.trans hw)
    simp only [readsLinear, bind, hp, Option.bind_some, hlookup, Option.getD_some]
    cases hf : RowFields.readFields p d rest with
    | none =>
      simp only [hf, Option.bind_none, Option.map_none, Outcome] at hlin ⊢
      obtain ⟨f, hlin⟩ := hlin
      have hdispatch := dispatch_runs (key := fun r => r.prime) (fallback := reject m)
        (primeKeys m) (show r'.prime = some p from rfl) (mem_primeKeys p) hlin
      refine ⟨f, (seq_runs hrun hdispatch).weaken ?_⟩
      dsimp only [linearRowBudget]
      omega
    | some out =>
      obtain ⟨rhs, xs, tail⟩ := out
      simp only [hf, Option.bind_some, Option.map_some, pure, Outcome] at hlin ⊢
      obtain ⟨hlt, hlin⟩ := hlin
      have hdispatch := dispatch_runs (key := fun r => r.prime) (fallback := reject m)
        (primeKeys m) (show r'.prime = some p from rfl) (mem_primeKeys p) hlin
      refine ⟨hlt.trans hlen, (seq_runs hrun hdispatch).weaken ?_⟩
      dsimp only [linearRowBudget]
      omega

private def flags : List RowFlag.Kind := [.identity, .contradiction, .linear]

private def processFlag {m : Nat} : RowFlag.Kind → Proc m
  | .identity => emit .identity
  | .contradiction => emit .contradiction
  | .linear => linearRow m

private def row (m : Nat) : Proc m :=
  (setRegisters (initial m)).seq ((flag m).seq
    (dispatch (fun r => r.flag) processFlag (reject m) flags))

def rowBudget (m N : Nat) : Nat := (N + 1) * (N + 4) + 8 * N + m + 24

private theorem row_runs {m n N : Nat} (s : Shape) (w : Word) (acc : List (Command m))
    (r : Registers m) (hv : ValidShape m s) (hd : ∀ b ∈ s, b.2 ≤ N) (hw : w.length ≤ N) :
    Outcome (row m) (r, frame s n w acc) s n acc (RowCodec.read s w) w.length (rowBudget m N) := by
  have hreset := setRegisters_runs (initial m) r (frame s n w acc)
  have hflag := flag_runs (n := n) s w acc
  cases hf : RowFlag.read w with
  | none =>
    simp only [hf] at hflag
    have hre := setRegisters_runs (failed m) (initial m) (frame s n [] acc)
    have hfall := dispatch_fallback_runs (key := fun r => r.flag) (body := processFlag)
      flags (fun _ _ => by simp [initial]) hre
    simp only [RowCodec.read, bind, hf, Option.bind_none, Outcome]
    refine ⟨_, (seq_runs hreset (seq_runs hflag hfall)).weaken ?_⟩
    simp [rowBudget, flags]
  | some out =>
    obtain ⟨kind, tail⟩ := out
    have hlen := flag_suffix_le hf
    simp only [hf] at hflag
    let r' := { initial m with flag := some kind }
    have hfinish {y : Store (Alphabet m) (Registers m)} {t : Nat}
        (h : (processFlag kind).Runs (r', frame s n tail acc) y t)
        (ht : t ≤ linearRowBudget m N) :
        (row m).Runs (r, frame s n w acc) y (rowBudget m N) := by
      have hin : kind ∈ flags := by cases kind <;> simp [flags]
      have hdis := dispatch_runs (key := fun r => r.flag) (fallback := reject m)
        flags (show r'.flag = some kind from rfl) hin h
      have hstep := seq_runs hreset (seq_runs hflag hdis)
      apply hstep.weaken
      simp only [flags, List.length_cons, List.length_nil, rowBudget]
      dsimp only [linearRowBudget, linearBudget, fieldsBudget] at ht
      omega
    simp only [RowCodec.read, bind, hf, Option.bind_some]
    cases kind with
    | identity =>
      exact ⟨hlen, hfinish (emit_runs (n := n) s tail acc r' .identity) (by dsimp [linearRowBudget]; omega)⟩
    | contradiction =>
      exact ⟨hlen, hfinish (emit_runs (n := n) s tail acc r' .contradiction) (by dsimp [linearRowBudget]; omega)⟩
    | linear =>
      have hl := linearRow_runs (N := N) (n := n) s tail acc r' hv hd (hlen.trans hw) rfl
      change Outcome (row m) (r, frame s n w acc) s n acc (readsLinear s tail) w.length (rowBudget m N)
      cases hh : readsLinear (m := m) s tail with
      | none =>
        simp only [hh, Outcome] at hl
        obtain ⟨f, hr⟩ := hl
        exact ⟨f, hfinish hr le_rfl⟩
      | some out =>
        obtain ⟨_record, _tail⟩ := out
        simp only [hh, Outcome] at hl
        exact ⟨hl.1.trans hlen, hfinish hl.2 le_rfl⟩

end Rows
namespace Rows

open Control (config)
open EliminationParserSpec (Command)
open TimeModelSpec (readList)

private def observeCounter {m : Nat} (r : Registers m) (b : Option Bool) : Registers m :=
  { r with bit := b }

private def continueRows {m : Nat} (r : Registers m) : Bool := r.ok && r.bit.isSome

/-- Read exactly the counted rows, stopping early only on a malformed row. -/
def procedure (m : Nat) : Proc m :=
  CountedLoop.procedure .count observeCounter continueRows (row m)

private theorem advance_zero {m : Nat} (s : Shape) (w : Word) (acc : List (Command m)) :
    CountedLoop.advance Stack.count observeCounter (initial m, frame s 0 w acc) =
      (initial m, frame s 0 w acc) := by
  simp only [CountedLoop.advance, observeCounter, initial, frame]
  change (initial m, Function.update (frame s 0 w acc) Stack.count (List.replicate 0 true)) =
    (initial m, frame s 0 w acc)
  rw [frame_count]

private theorem advance_succ {m : Nat} (s : Shape) (n : Nat) (w : Word)
    (acc : List (Command m)) :
    CountedLoop.advance Stack.count observeCounter (initial m, frame s (n + 1) w acc) =
      ({initial m with bit := some true}, frame s n w acc) := by
  change ({initial m with bit := (List.replicate (n + 1) true).head?},
      Function.update (frame s (n + 1) w acc) Stack.count (List.replicate (n + 1) true).tail) = _
  simp only [List.replicate_succ, List.head?_cons, List.tail_cons]
  rw [frame_count]

private theorem stop_after_error {m : Nat} (f : Frame m) :
    ∃ r g, r.ok = false ∧ (procedure m).Runs (failed m, f) (r, g) 1 := by
  have h : continueRows (CountedLoop.advance Stack.count observeCounter (failed m, f)).1 =
      false := rfl
  let out := CountedLoop.advance Stack.count observeCounter (failed m, f)
  refine ⟨out.1, out.2, rfl, ?_⟩
  simpa only [procedure] using
    CountedLoop.stop Stack.count observeCounter continueRows (row m) (failed m, f) h

/-- The command accumulator contains the parsed rows in reverse order. Each
row consumes a counter cell, including identity and contradiction flags. -/
theorem runs {m N : Nat} (s : Shape) (n : Nat) (w : Word) (acc : List (Command m))
    (hv : ValidShape m s) (hd : ∀ b ∈ s, b.2 ≤ N) (hw : w.length ≤ N) :
    match readList (RowCodec.read (m := m) s) n w with
    | none => ∃ r f, r.ok = false ∧
        (procedure m).Runs (initial m, frame s n w acc) (r, f) ((rowBudget m N + 1) * n + 1)
    | some (records, tail) =>
        (procedure m).Runs (initial m, frame s n w acc)
          (initial m, frame s 0 tail ((records.flatMap RowCodec.Record.commands).reverse ++ acc))
          ((rowBudget m N + 1) * n + 1) := by
  induction n generalizing w acc with
  | zero =>
    have h : continueRows (CountedLoop.advance Stack.count observeCounter
        (initial m, frame s 0 w acc)).1 = false := by rw [advance_zero]; rfl
    have hrun := CountedLoop.stop Stack.count observeCounter continueRows (row m)
      (initial m, frame s 0 w acc) h
    simpa only [procedure, readList, advance_zero, List.flatMap_nil, List.reverse_nil, List.nil_append,
      Nat.mul_zero, Nat.zero_add] using hrun
  | succ n ih =>
    let start := (initial m, frame s (n + 1) w acc)
    let middle := ({initial m with bit := some true}, frame s n w acc)
    have hadv : CountedLoop.advance Stack.count observeCounter start = middle :=
      advance_succ s n w acc
    have htest : continueRows (CountedLoop.advance Stack.count observeCounter start).1 = true := by
      rw [hadv]
      rfl
    have hstep {stop : Control.Store (Alphabet m) (Registers m)}
        (hrow : (row m).Runs middle stop (rowBudget m N)) :
        Control.Runs (procedure m).code (config (some none) start)
          (config (some none) stop) (1 + rowBudget m N) := by
      simpa only [procedure] using
        CountedLoop.oneIteration Stack.count observeCounter continueRows (row m)
          (x := start) htest (hadv.symm ▸ hrow)
    have hrow := row_runs (m := m) (n := n) (N := N) s w acc middle.1 hv hd hw
    simp only [readList]
    cases hread : RowCodec.read (m := m) s w with
    | none =>
      simp only [hread, Outcome] at hrow
      obtain ⟨f, hr⟩ := hrow
      obtain ⟨r, g, hfailed, hstop⟩ := stop_after_error f
      have hr' := (hstep hr).trans hstop
      refine ⟨r, g, hfailed, hr'.weaken ?_⟩
      rw [Nat.mul_succ]
      omega
    | some out =>
      obtain ⟨record, tail⟩ := out
      simp only [hread, Outcome] at hrow
      obtain ⟨hlen, hrow⟩ := hrow
      have hrest := ih tail (record.commands.reverse ++ acc) (hlen.trans hw)
      simp only [bind, Option.bind_some]
      cases hnext : readList (RowCodec.read (m := m) s) n tail with
      | none =>
        rw [hnext] at hrest
        obtain ⟨r, f, hfailed, hrest⟩ := hrest
        refine ⟨r, f, hfailed, ((hstep hrow).trans hrest).weaken ?_⟩
        rw [Nat.mul_succ]
        omega
      | some out =>
        obtain ⟨records, suffix⟩ := out
        rw [hnext] at hrest
        have hr := ((hstep hrow).trans hrest).weaken (show
          1 + rowBudget m N + ((rowBudget m N + 1) * n + 1) ≤
            (rowBudget m N + 1) * (n + 1) + 1 by rw [Nat.mul_succ]; omega)
        simpa only [bind, Option.bind_some, pure, List.flatMap_cons, List.reverse_append,
          List.append_assoc, Control.Procedure.Runs, procedure, CountedLoop.procedure, start] using hr

end Rows
namespace Rows

open Polynomial

/-- Polynomial for a single row, using the input length to bound both the
remaining bit word and the selected block's dimension. -/
noncomputable def rowPolynomial (m : Nat) : Polynomial Nat :=
  (X + C 1) * (X + C 4) + C 8 * X + C m + C 24

@[simp] theorem rowPolynomial_eval (m N : Nat) :
    (rowPolynomial m).eval N = rowBudget m N := by
  simp [rowPolynomial, rowBudget]

/-- At most one row iteration can be started per cell of the input count. -/
noncomputable def rowsPolynomial (m : Nat) : Polynomial Nat :=
  (rowPolynomial m + C 1) * X + C 1

@[simp] theorem rowsPolynomial_eval (m N : Nat) :
    (rowsPolynomial m).eval N = (rowBudget m N + 1) * N + 1 := by
  simp [rowsPolynomial]

end Rows
namespace Finish

open Control

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]
variable (reverse command : K)

abbrev Registers := (σ × Option (Γ reverse)) × Bool

/-- Replace the staged command stream by the same symbols in reading order. -/
def outputTapes (symbol : Γ reverse ≃ Γ command) (s : Cleanup.Tapes Γ) : Cleanup.Tapes Γ :=
  Function.update (Function.update s command (((s reverse).map symbol).reverse)) reverse []

@[simp] theorem outputTapes_reverse (symbol : Γ reverse ≃ Γ command) (s : Cleanup.Tapes Γ) :
    outputTapes reverse command symbol s reverse = [] := by
  simp [outputTapes]

@[simp] theorem outputTapes_command (h : reverse ≠ command) (symbol : Γ reverse ≃ Γ command)
    (s : Cleanup.Tapes Γ) :
    outputTapes reverse command symbol s command = ((s reverse).map symbol).reverse := by
  simp [outputTapes, Function.update_of_ne (Ne.symm h)]

theorem outputTapes_other (symbol : Γ reverse ≃ Γ command) (s : Cleanup.Tapes Γ) {k : K}
    (hr : k ≠ reverse) (hc : k ≠ command) :
    outputTapes reverse command symbol s k = s k := by
  simp [outputTapes, Function.update_of_ne hr, Function.update_of_ne hc]

variable {reverse command}

private def accept (symbol : Γ reverse ≃ Γ command) (fallback : Γ reverse)
    (accepted : Registers (σ := σ) (Γ := Γ) reverse) : Procedure Γ (Registers (σ := σ) (Γ := Γ) reverse) :=
  (TypedCall.overlay (Equiv.refl _) (StackOps.transfer reverse command symbol fallback)).seq
    (setRegisters accepted)

/-- Commit the staged command stream at success, or erase all stacks at failure. -/
def procedure (symbol : Γ reverse ≃ Γ command) (fallback : Γ reverse)
    (keys : List K) (test : Registers (σ := σ) (Γ := Γ) reverse → Bool)
    (accepted rejected : Registers (σ := σ) (Γ := Γ) reverse) :
    Procedure Γ (Registers (σ := σ) (Γ := Γ) reverse) :=
  Procedure.choose test (accept symbol fallback accepted) (Cleanup.clearKeys keys rejected)

theorem accept_runs (h : reverse ≠ command)
    (symbol : Γ reverse ≃ Γ command) (fallback : Γ reverse)
    (keys : List K) (test : Registers (σ := σ) (Γ := Γ) reverse → Bool)
    (accepted rejected v : Registers (σ := σ) (Γ := Γ) reverse) (s : Cleanup.Tapes Γ)
    (hc : s command = []) (ht : test v = true) :
    (procedure symbol fallback keys test accepted rejected).Runs
      (v, s) (accepted, outputTapes reverse command symbol s) ((s reverse).length + 3) := by
  have hreverse := StackOps.transfer_runs reverse command h symbol fallback v.1.1 v.1.2 s
  rw [hc, List.append_nil] at hreverse
  have hop := TypedCall.overlay_runs (Equiv.refl (Registers (σ := σ) (Γ := Γ) reverse)) v.2 _ hreverse
  have hop' : (TypedCall.overlay (Equiv.refl _) (StackOps.transfer reverse command symbol fallback)).Runs
      (v, s) (((v.1.1, none), v.2), outputTapes reverse command symbol s)
      ((s reverse).length + 1) := hop
  have haccept := Procedure.seq_runs hop'
    (setRegisters_runs accepted ((v.1.1, none), v.2) (outputTapes reverse command symbol s))
  have hchoose := Procedure.choose_true (q := Cleanup.clearKeys keys rejected) ht haccept
  exact hchoose.weaken (by omega)

theorem reject_runs (symbol : Γ reverse ≃ Γ command) (fallback : Γ reverse)
    (keys : List K) (hn : keys.Nodup) (hall : ∀ k, k ∈ keys)
    (test : Registers (σ := σ) (Γ := Γ) reverse → Bool)
    (accepted rejected v : Registers (σ := σ) (Γ := Γ) reverse) (s : Cleanup.Tapes Γ)
    (ht : test v = false) :
    (procedure symbol fallback keys test accepted rejected).Runs
      (v, s) (rejected, fun _ => []) (Cleanup.time keys s + 1) := by
  have hclear := Cleanup.clearKeys_runs keys hn rejected v.1 v.2 s
  rw [Cleanup.erased_all keys s hall] at hclear
  have hchoose := Procedure.choose_false (p := accept symbol fallback accepted) ht hclear
  exact hchoose.weaken (by omega)

variable (p : Procedure Γ (Registers (σ := σ) (Γ := Γ) reverse))

/-- A common budget for either terminal branch, charged to the original stack
length bound and the actual core trace. -/
def budget (keys : List K) (N n : Nat) : Nat :=
  n + (keys.length + 1) * (N + n * TapeGrowth.machineBudget p.code + 1) + 3

theorem length_after_core {x y : Store Γ (Registers (σ := σ) (Γ := Γ) reverse)} {n N : Nat}
    (hr : p.Runs x y n) (hx : ∀ k, (x.2 k).length ≤ N) (k : K) :
    (y.2 k).length ≤ N + n * TapeGrowth.machineBudget p.code := by
  obtain ⟨hr⟩ := hr
  have h := TapeGrowth.length_run_of_time _ hr k
  exact h.trans (Nat.add_le_add_right (hx k) _)

theorem seq_accept_runs (h : reverse ≠ command)
    (symbol : Γ reverse ≃ Γ command) (fallback : Γ reverse)
    (keys : List K) (test : Registers (σ := σ) (Γ := Γ) reverse → Bool)
    (accepted rejected : Registers (σ := σ) (Γ := Γ) reverse)
    {x y : Store Γ (Registers (σ := σ) (Γ := Γ) reverse)} {n N : Nat}
    (hr : p.Runs x y n) (hx : ∀ k, (x.2 k).length ≤ N)
    (hc : y.2 command = []) (ht : test y.1 = true) :
    (p.seq (procedure symbol fallback keys test accepted rejected)).Runs
      x (accepted, outputTapes reverse command symbol y.2) (budget p keys N n) := by
  have hfinish := accept_runs h symbol fallback keys test accepted rejected y.1 y.2 hc ht
  have hlength := length_after_core p hr hx reverse
  have hb := Nat.le_mul_of_pos_left (m := N + n * TapeGrowth.machineBudget p.code + 1)
    (n := keys.length + 1) (Nat.zero_lt_succ _)
  apply (Procedure.seq_runs hr hfinish).weaken
  unfold budget
  omega

theorem seq_reject_runs (symbol : Γ reverse ≃ Γ command) (fallback : Γ reverse)
    (keys : List K) (hn : keys.Nodup) (hall : ∀ k, k ∈ keys)
    (test : Registers (σ := σ) (Γ := Γ) reverse → Bool)
    (accepted rejected : Registers (σ := σ) (Γ := Γ) reverse)
    {x y : Store Γ (Registers (σ := σ) (Γ := Γ) reverse)} {n N : Nat}
    (hr : p.Runs x y n) (hx : ∀ k, (x.2 k).length ≤ N) (ht : test y.1 = false) :
    (p.seq (procedure symbol fallback keys test accepted rejected)).Runs
      x (rejected, fun _ => []) (budget p keys N n) := by
  have hfinish := reject_runs symbol fallback keys hn hall test accepted rejected y.1 y.2 ht
  have hlength := Cleanup.time_le keys y.2 _ (fun k _ => length_after_core p hr hx k)
  have hb := Nat.mul_le_mul_right (N + n * TapeGrowth.machineBudget p.code + 1)
    (show keys.length ≤ keys.length + 1 by omega)
  apply (Procedure.seq_runs hr hfinish).weaken
  unfold budget
  omega

end Finish
namespace Finish

open Polynomial

variable {K σ : Type} {Γ : K → Type} {reverse : K}

/-- Charge cleanup for the longest stack that can arise within the certified
core time. The number of stacks and the push budget per transition are fixed. -/
noncomputable def polynomial (p : Control.Procedure Γ (Registers (σ := σ) (Γ := Γ) reverse))
    (keys : List K) (core : Polynomial Nat) : Polynomial Nat :=
  core + C (keys.length + 1) * (X + core * C (TapeGrowth.machineBudget p.code) + C 1) + C 3

@[simp] theorem polynomial_eval (p : Control.Procedure Γ (Registers (σ := σ) (Γ := Γ) reverse))
    (keys : List K) (core : Polynomial Nat) (N : Nat) :
    (polynomial p keys core).eval N = budget p keys N (core.eval N) := by
  simp [polynomial, budget]

/-- Combine the header scan, unary row count, counted row loop, and fixed
control instructions in the parser core. -/
noncomputable def corePolynomial (m overhead : Nat) (rowTime : Polynomial Nat) : Polynomial Nat :=
  C (m + 2) * (C 2 * X + C 4) + (X + C 1) + rowTime + C overhead

@[simp] theorem corePolynomial_eval (m overhead N : Nat) (rowTime : Polynomial Nat) :
    (corePolynomial m overhead rowTime).eval N =
      (m + 2) * (2 * N + 4) + (N + 1) + rowTime.eval N + overhead := by
  simp [corePolynomial]

end Finish
namespace ParserMachine

open Control
open EliminationParserSpec (Command Routine encodeHeader encodeCommand encodeCommands WellFormed)

abbrev Stack (m : Nat) := Rows.Stack m ⊕ Unit

abbrev Alphabet (m : Nat) : Stack m → Type
  | .inl k => Rows.Alphabet m k
  | .inr () => Command m

abbrev Registers (m : Nat) := ((Rows.Registers m × Option Bool) × Option (Command m)) × Bool
abbrev Tapes (m : Nat) := (k : Stack m) → List (Alphabet m k)

def input {m : Nat} : Stack m := .inl .input
def header {m : Nat} (p : Fin m) : Stack m := .inl (.header p)
def count {m : Nat} : Stack m := .inl .count
def accum {m : Nat} : Stack m := .inl .accum
def command {m : Nat} : Stack m := .inr ()

@[instance_reducible] def alphabetFinite (m : Nat) (k : Stack m) : Fintype (Alphabet m k) := by
  cases k with
  | inl k =>
    exact inferInstanceAs (Fintype (Rows.Alphabet m k))
  | inr k => exact inferInstanceAs (Fintype (Command m))

def initial (m : Nat) : Registers m := (((Rows.initial m, none), none), false)
def accepted (m : Nat) : Registers m := (((Rows.initial m, none), none), true)
def rejected (m : Nat) : Registers m := initial m

def extend {m : Nat} (s : Rows.Frame m) : Tapes m
  | .inl k => s k
  | .inr _ => []

def initialTapes (m : Nat) (w : Word) : Tapes m := extend fun
  | .input => w
  | .header _ | .count | .dimension | .moved | .used
  | .reverseCells | .cells | .accum => []

private def headerStack (m : Nat) : ShapeScan.Stack m ↪ Stack m where
  toFun
    | none => input
    | some p => header p
  inj' := by intro a b h; cases a <;> cases b <;> simp_all [input, header]

private def headerSymbols (m : Nat) (k : ShapeScan.Stack m) :
    Bool ≃ Alphabet m (headerStack m k) := by
  cases k <;> exact Equiv.refl Bool

private def scanRegs (m : Nat) :
    Registers m ≃ Option Bool × ((Rows.Registers m × Option (Command m)) × Bool) where
  toFun v := (v.1.1.2, (v.1.1.1, v.1.2), v.2)
  invFun v := (((v.2.1.1, v.1), v.2.1.2), v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def scanHeader (m : Nat) : Procedure (Alphabet m) (Registers m) :=
  TypedCall.procedure (headerStack m) (headerSymbols m) (scanRegs m) (ShapeScan.procedure m)

private def countStack (m : Nat) : UnaryScan.Stack ↪ Stack m where
  toFun
    | .input => input
    | .counter => count
  inj' := by intro a b h; cases a <;> cases b <;> simp_all [input, count]

private def countSymbols (m : Nat) (k : UnaryScan.Stack) :
    Bool ≃ Alphabet m (countStack m k) := by
  cases k <;> exact Equiv.refl Bool

def scanCount (m : Nat) : Procedure (Alphabet m) (Registers m) :=
  TypedCall.procedure (countStack m) (countSymbols m) (scanRegs m) UnaryScan.procedure

private def rowRegs (m : Nat) :
    Registers m ≃ Rows.Registers m × ((Option Bool × Option (Command m)) × Bool) where
  toFun v := (v.1.1.1, (v.1.1.2, v.1.2), v.2)
  invFun v := (((v.1, v.2.1.1), v.2.1.2), v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def rowsStack (m : Nat) : Rows.Stack m ↪ Stack m :=
  ⟨Sum.inl, Sum.inl_injective⟩

private def rowsSymbols (m : Nat) (k : Rows.Stack m) :
    Rows.Alphabet m k ≃ Alphabet m (rowsStack m k) := Equiv.refl _

def scanRows (m : Nat) : Procedure (Alphabet m) (Registers m) :=
  TypedCall.procedure (rowsStack m) (rowsSymbols m) (rowRegs m) (Rows.procedure m)

def recordEOF {m : Nat} (v : Registers m) (b : Bool) : Registers m := (v.1, b)

def checkEOF (m : Nat) : Procedure (Alphabet m) (Registers m) :=
  peekEOF input recordEOF

def skip (m : Nat) : Procedure (Alphabet m) (Registers m) :=
  Procedure.atom .halt

def checkRows (m : Nat) : Procedure (Alphabet m) (Registers m) :=
  (scanRows m).seq (Procedure.choose (fun v => v.1.1.1.ok) (checkEOF m) (skip m))

def checkCount (m : Nat) : Procedure (Alphabet m) (Registers m) :=
  (scanCount m).seq (Procedure.choose (fun v => v.1.1.2.isSome) (checkRows m) (skip m))

def core (m : Nat) : Procedure (Alphabet m) (Registers m) :=
  (scanHeader m).seq (Procedure.choose (fun v => v.1.1.2.isSome)
    ((setRegisters (initial m)).seq (checkCount m)) (skip m))

def keys (m : Nat) : List (Stack m) :=
  [input, count, .inl .dimension, .inl .moved, .inl .used, .inl .reverseCells,
    .inl .cells, accum, command] ++ (List.finRange m).map header

theorem keys_nodup (m : Nat) : (keys m).Nodup := by
  unfold keys
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · simp [input, count, accum, command]
  · exact (List.nodup_finRange m).map (fun _ _ h => Rows.Stack.header.inj (Sum.inl.inj h))
  · rintro k hk j hj rfl
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hj
    simp [input, count, accum, command, header] at hk

theorem keys_mem (m : Nat) (k : Stack m) : k ∈ keys m := by
  rcases k with k | ⟨⟩
  · cases k <;> simp [keys, input, count, accum, command, header]
  · simp [keys, command]

def finish (m : Nat) : Procedure (Alphabet m) (Registers m) :=
  Finish.procedure (reverse := accum) (command := command) (Equiv.refl (Command m)) .identity
    (keys m) Prod.snd (accepted m) (rejected m)

def procedure (m : Nat) : Procedure (Alphabet m) (Registers m) :=
  (core m).seq (finish m)

def machine (m : Nat) : Turing.FinTM2 where
  K := Stack m
  k₀ := input
  k₁ := command
  Γ := Alphabet m
  Λ := (procedure m).Label
  main := (procedure m).entry
  σ := Registers m
  initialState := initial m
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := (procedure m).code

def routine (m : Nat) : Routine m where
  tm := machine m
  alphabetFinite k := alphabetFinite m k
  inputAlphabet := Equiv.refl Bool
  headerKey := ⟨header, fun _ _ h => Rows.Stack.header.inj (Sum.inl.inj h)⟩
  headerAlphabet _ := Equiv.refl Bool
  commandAlphabet := Equiv.refl (Command m)
  input_ne_command := Sum.inl_ne_inr
  header_ne_input p := by
    change (Sum.inl (Rows.Stack.header p) : Stack m) ≠ Sum.inl Rows.Stack.input
    simp
  header_ne_command _ := Sum.inl_ne_inr
  acceptState := accepted m
  rejectState := rejected m
  accept_ne_reject := by
    intro h
    have hflag : true = false := congrArg Prod.snd h
    contradiction

theorem start_eq (m : Nat) (w : Word) :
    (routine m).start w = (show (routine m).tm.Cfg from
      Control.config (some (procedure m).entry) (initial m, initialTapes m w)) := by
  change Turing.initList (machine m) (w.map (Equiv.refl Bool)) = _
  simp only [Equiv.coe_refl, Turing.initList, config]
  refine Turing.TM2.Cfg.mk.injEq .. |>.mpr ⟨rfl, rfl, ?_⟩
  funext k
  rcases k with k | k
  · cases k <;> simp [machine, input, initialTapes, extend]
    rfl
  · cases k
    simp [machine, input, initialTapes, extend]

private theorem skip_runs (m : Nat) (v : Registers m) (s : Tapes m) :
    (skip m).Runs (v, s) (v, s) 1 :=
  Procedure.atom_runs _ rfl

private theorem header_install_start (m : Nat) (w : Word) :
    TypedCall.install (headerStack m) (headerSymbols m) (fun _ => [])
      (ShapeScan.start w).stk = initialTapes m w := by
  funext k
  rcases k with k | k
  · cases k with
    | input =>
      change TypedCall.install (headerStack m) (headerSymbols m) (fun _ => []) ((ShapeScan.start w).stk) (headerStack m none) = w
      rw [TypedCall.install_on]
      simp [headerSymbols, ShapeScan.start, BoundedUnary.atLabel]
      exact List.map_id _
    | header p =>
      change TypedCall.install (headerStack m) (headerSymbols m) (fun _ => []) ((ShapeScan.start w).stk) (headerStack m (some p)) = []
      rw [TypedCall.install_on]
      simp [headerSymbols, ShapeScan.start, BoundedUnary.atLabel]
    | _ =>
      apply TypedCall.install_off
      intro q
      cases q <;> simp [headerStack, input, header]
  · apply TypedCall.install_off
    intro q
    cases q <;> simp [headerStack, input, header]

private theorem header_install_success (m : Nat) (s : Shape) (w : Word) :
    TypedCall.install (headerStack m) (headerSymbols m) (fun _ => [])
      (ShapeScan.result true (ShapeScan.storeShape (fun _ => []) s) w).stk =
        extend (Rows.frame s 0 w []) := by
  funext k
  rcases k with k | k
  · cases k with
    | input =>
      change TypedCall.install (headerStack m) (headerSymbols m) (fun _ => []) ((ShapeScan.result true (ShapeScan.storeShape (fun _ => []) s) w).stk) (headerStack m none) = w
      rw [TypedCall.install_on]
      simp [headerSymbols, ShapeScan.result]
      exact List.map_id _
    | header p =>
      change TypedCall.install (headerStack m) (headerSymbols m) (fun _ => []) ((ShapeScan.result true (ShapeScan.storeShape (fun _ => []) s) w).stk) (headerStack m (some p)) =
        ShapeScan.storeShape (fun _ => []) s (some p)
      rw [TypedCall.install_on]
      simp [headerSymbols, ShapeScan.result]
      exact List.map_id _
    | _ =>
      apply TypedCall.install_off
      intro q
      cases q <;> simp [headerStack, input, header]
  · apply TypedCall.install_off
    intro q
    cases q <;> simp [headerStack, input, header]

end ParserMachine
namespace ParserMachine

open Control
open EliminationParserSpec (Command)

/-- Run the header recognizer inside the parser frame. -/
theorem scanHeader_runs (m : Nat) (w : Word) :
    match ShapeScan.readHeader m w with
    | none =>
        ∃ tapes, (scanHeader m).Runs (initial m, initialTapes m w)
          (initial m, tapes) ((m + 2) * (2 * w.length + 4))
    | some (shape, tail) =>
        (scanHeader m).Runs (initial m, initialTapes m w)
          ((((Rows.initial m, some false), none), false), extend (Rows.frame shape 0 tail []))
          ((m + 2) * (2 * w.length + 4)) := by
  let extra : (Rows.Registers m × Option (Command m)) × Bool :=
    ((Rows.initial m, none), false)
  have h := ShapeScan.procedure_runs m w
  cases hh : ShapeScan.readHeader m w with
  | none =>
    rw [hh] at h
    obtain ⟨frame, tail, h⟩ := h
    have hr := TypedCall.procedure_runs (headerStack m) (headerSymbols m) (scanRegs m)
      (ShapeScan.procedure m) (fun _ => []) extra h
    rw [header_install_start] at hr
    exact ⟨_, hr⟩
  | some answer =>
    obtain ⟨shape, tail⟩ := answer
    rw [hh] at h
    have hr := TypedCall.procedure_runs (headerStack m) (headerSymbols m) (scanRegs m)
      (ShapeScan.procedure m) (fun _ => []) extra h
    rw [header_install_start, header_install_success] at hr
    exact hr

private theorem count_install {m : Nat} (s : Shape) (w tail : Word) (n : Nat) :
    TypedCall.install (countStack m) (countSymbols m) (extend (Rows.frame s 0 w []))
      (UnaryScan.tapes tail (List.replicate n true)) = extend (Rows.frame s n tail []) := by
  funext k
  rcases k with k | k
  · cases k with
    | input =>
      change TypedCall.install (countStack m) (countSymbols m) _
        _ (countStack m .input) = _
      rw [TypedCall.install_on]
      change tail.map id = tail
      exact List.map_id tail
    | count =>
      change TypedCall.install (countStack m) (countSymbols m) _
        _ (countStack m .counter) = _
      rw [TypedCall.install_on]
      change (List.replicate n true).map id = List.replicate n true
      exact List.map_id _
    | _ =>
      rw [TypedCall.install_off]
      · rfl
      · intro j
        cases j <;> simp [countStack, input, count]
  · rw [TypedCall.install_off]
    · rfl
    · intro j
      cases j <;> simp [countStack, input, count]

/-- Scan the number of rows, preserving the header tapes and staging the
unary count for the counted loop. -/
theorem scanCount_runs {m : Nat} (s : Shape) (w : Word) :
    match readUnary w with
    | none =>
        (scanCount m).Runs (initial m, extend (Rows.frame s 0 w []))
          (initial m, extend (Rows.frame s w.length [] [])) (w.length + 1)
    | some (n, tail) =>
        (scanCount m).Runs (initial m, extend (Rows.frame s 0 w []))
          ((((Rows.initial m, some false), none), false), extend (Rows.frame s n tail []))
          (w.length + 1) := by
  let extra : (Rows.Registers m × Option (Command m)) × Bool :=
    ((Rows.initial m, none), false)
  have hinput : TypedCall.install (countStack m) (countSymbols m)
      (extend (Rows.frame s 0 w [])) (UnaryScan.tapes w []) =
      extend (Rows.frame s 0 w []) := count_install s w w 0
  have h := UnaryScan.procedure_runs w
  cases hp : readUnary w with
  | none =>
    rw [hp] at h
    have hr := TypedCall.procedure_runs (countStack m) (countSymbols m) (scanRegs m)
      UnaryScan.procedure (extend (Rows.frame s 0 w [])) extra h
    simp only [hinput, count_install] at hr
    exact hr
  | some answer =>
    obtain ⟨n, tail⟩ := answer
    rw [hp] at h
    have hr := TypedCall.procedure_runs (countStack m) (countSymbols m) (scanRegs m)
      UnaryScan.procedure (extend (Rows.frame s 0 w [])) extra h
    simp only [hinput, count_install] at hr
    exact hr

end ParserMachine
namespace ParserMachine

open Control
open EliminationParserSpec (Command Routine encodeHeader encodeCommands WellFormed)

private theorem install_rows (m : Nat) (s : Rows.Frame m) :
    TypedCall.install (rowsStack m) (rowsSymbols m) (fun _ => []) s = extend s := by
  funext k
  cases k with
  | inl k =>
    change TypedCall.install (rowsStack m) (rowsSymbols m) (fun _ => []) s (rowsStack m k) = s k
    rw [TypedCall.install_on]
    exact List.map_id _
  | inr k =>
    apply TypedCall.install_off
    intro i
    exact Sum.inl_ne_inr

private def withScan {m : Nat} (r : Rows.Registers m) : Registers m :=
  (((r, some false), none), false)

private theorem liftRows {m t : Nat} {s s' : Rows.Frame m} {r : Rows.Registers m}
    (h : (Rows.procedure m).Runs (Rows.initial m, s) (r, s') t) :
    (scanRows m).Runs (withScan (Rows.initial m), extend s) (withScan r, extend s') t := by
  have hr := TypedCall.procedure_runs (rowsStack m) (rowsSymbols m) (rowRegs m)
    (Rows.procedure m) (fun _ => []) ((some false, none), false) h
  rw [install_rows, install_rows] at hr
  exact hr

private theorem header_reject {m : Nat} {w : Word}
    (hh : ShapeScan.readHeader m w = none) :
    ∃ v : Registers m, ∃ s : Tapes m, v.2 = false ∧
      (core m).Runs (initial m, initialTapes m w) (v, s)
        (((m + 2) * (2 * w.length + 4)) + 2) := by
  have h := scanHeader_runs m w
  rw [hh] at h
  obtain ⟨tapes, h⟩ := h
  refine ⟨initial m, tapes, rfl, ?_⟩
  exact Procedure.seq_runs h (Procedure.choose_false rfl (skip_runs m _ _))

private theorem prefix_header {m t : Nat} {w tail : Word} {shape : Shape}
    {out : Store (Alphabet m) (Registers m)}
    (hh : ShapeScan.readHeader m w = some (shape, tail))
    (hc : (checkCount m).Runs (initial m, extend (Rows.frame shape 0 tail [])) out t) :
    (core m).Runs (initial m, initialTapes m w) out
      (((m + 2) * (2 * w.length + 4)) + (1 + (1 + t))) := by
  have hs := scanHeader_runs m w
  rw [hh] at hs
  have hnext := Procedure.seq_runs (setRegisters_runs (initial m) (withScan (Rows.initial m)) _) hc
  exact Procedure.seq_runs hs (Procedure.choose_true rfl hnext)

private theorem count_reject {m : Nat} {w : Word} {shape : Shape}
    (hc : readUnary w = none) :
    (checkCount m).Runs (initial m, extend (Rows.frame shape 0 w []))
      (initial m, extend (Rows.frame shape w.length [] [])) (w.length + 1 + 2) := by
  have hs := scanCount_runs (m := m) shape w
  rw [hc] at hs
  exact Procedure.seq_runs hs (Procedure.choose_false rfl (skip_runs m _ _))

private theorem prefix_count {m t n : Nat} {w tail : Word} {shape : Shape}
    {out : Store (Alphabet m) (Registers m)}
    (hc : readUnary w = some (n, tail))
    (hr : (checkRows m).Runs (withScan (Rows.initial m), extend (Rows.frame shape n tail [])) out t) :
    (checkCount m).Runs (initial m, extend (Rows.frame shape 0 w [])) out
      (w.length + 1 + (1 + t)) := by
  have hs := scanCount_runs (m := m) shape w
  rw [hc] at hs
  exact Procedure.seq_runs hs (Procedure.choose_true rfl hr)

private theorem rows_reject {m t : Nat} {s s' : Rows.Frame m} {r : Rows.Registers m}
    (h : (Rows.procedure m).Runs (Rows.initial m, s) (r, s') t)
    (hr : r.ok = false) :
    (checkRows m).Runs (withScan (Rows.initial m), extend s) (withScan r, extend s') (t + 2) := by
  have hskip := Procedure.choose_false (test := fun v : Registers m => v.1.1.1.ok) (p := checkEOF m)
    (show (withScan r).1.1.1.ok = false from hr) (skip_runs m (withScan r) (extend s'))
  exact Procedure.seq_runs (liftRows h) hskip

private theorem rows_eof {m t n : Nat} {s : Rows.Frame m} {shape : Shape} {tail : Word}
    {commands : List (Command m)} {r : Rows.Registers m}
    (h : (Rows.procedure m).Runs (Rows.initial m, s) (r, Rows.frame shape n tail commands) t)
    (hr : r.ok = true) :
    (checkRows m).Runs (withScan (Rows.initial m), extend s)
      (recordEOF (withScan r) tail.head?.isNone, extend (Rows.frame shape n tail commands))
      (t + 2) := by
  have he := peekEOF_runs (Γ := Alphabet m) input recordEOF (withScan r)
    (extend (Rows.frame shape n tail commands))
  have hcheck := Procedure.choose_true (test := fun v : Registers m => v.1.1.1.ok) (q := skip m)
    (show (withScan r).1.1.1.ok = true from hr) he
  exact Procedure.seq_runs (liftRows h) hcheck

private theorem initial_length (m : Nat) (w : Word) :
    ∀ k, (initialTapes m w k).length ≤ w.length := by
  rintro (k | ⟨⟩)
  · cases k <;> simp [initialTapes, extend]
  · simp [initialTapes, extend]

private theorem terminal_good {m : Nat} (hm : 3 ≤ m) (P : Affine.PrimeSpace)
    (ha : ∀ p ∈ P.primes, p ∣ m - 1) (rows : List (Affine.Equation P)) :
    let s := extend (Rows.frame (shapeOf P) 0 [] (encodeCommands m hm ha rows).reverse)
    let tapes := Finish.outputTapes accum command (Equiv.refl (Command m)) s
    (routine m).Accepted hm P ha rows (Control.config none (accepted m, tapes)) := by
  let s : Tapes m := extend (Rows.frame (shapeOf P) 0 [] (encodeCommands m hm ha rows).reverse)
  let e := Equiv.refl (Command m)
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · change Finish.outputTapes (Γ := Alphabet m) accum command e s command =
      (encodeCommands m hm ha rows).map id
    rw [Finish.outputTapes_command accum command Sum.inl_ne_inr e s]
    change (((encodeCommands m hm ha rows).reverse.map id).reverse) =
      (encodeCommands m hm ha rows).map id
    simp
  · intro p
    change Finish.outputTapes (Γ := Alphabet m) accum command e s (header p) =
      (encodeHeader P p).map id
    rw [Finish.outputTapes_other accum command e s (by simp [header, accum]) (by simp [header, command])]
    simpa only [s, extend, header, Rows.frame, List.map_id, encodeHeader] using
      ShapeScan.storeShape_shapeOf P ha p
  · intro k hk hheader
    change k ≠ command at hk
    change ∀ p, k ≠ header p at hheader
    change Finish.outputTapes (Γ := Alphabet m) accum command e s k = []
    by_cases h : k = accum
    · subst k; exact Finish.outputTapes_reverse accum command e s
    · rw [Finish.outputTapes_other accum command e s h hk]
      rcases k with k | ⟨⟩
      · cases k with
        | input | count | dimension | moved | used | reverseCells | cells => rfl
        | header p => exact (hheader p rfl).elim
        | accum => exact (h rfl).elim
      · exact (hk rfl).elim

end ParserMachine
namespace ParserMachine

open Control
open EliminationParserSpec (Command Routine encodeInput encodeCommands WellFormed)

/-- Turn the verified core trace into the callable parser contract, including
the success reversal, rejection cleanup, and a common polynomial budget. -/
theorem correct_of_core (m : Nat) (hm : 3 ≤ m) (q : Polynomial Nat)
    (good : ∀ (P : Affine.PrimeSpace) (rows : List (Affine.Equation P))
      (allowed : ∀ p ∈ P.primes, p ∣ m - 1),
      let w := encodeInput P rows
      ∃ v : Registers m, v.2 = true ∧
        (core m).Runs (initial m, initialTapes m w)
          (v, extend (Rows.frame (shapeOf P) 0 [] (encodeCommands m hm allowed rows).reverse))
          (q.eval w.length))
    (bad : ∀ w : Word, ¬ WellFormed m w → ∃ (v : Registers m) (s : Tapes m), v.2 = false ∧
      (core m).Runs (initial m, initialTapes m w) (v, s) (q.eval w.length)) :
    (routine m).Correct hm := by
  refine ⟨Finish.polynomial (Γ := Alphabet m) (reverse := accum)
    (σ := Rows.Registers m × Option Bool) (core m) (keys m) q, ?_, ?_⟩
  · intro P rows allowed
    let w := encodeInput P rows
    let s := extend (Rows.frame (shapeOf P) 0 [] (encodeCommands m hm allowed rows).reverse)
    let symbol : Alphabet m (accum : Stack m) ≃ Alphabet m command := Equiv.refl (Command m)
    let out := Finish.outputTapes accum command symbol s
    obtain ⟨v, hv, hr⟩ := good P rows allowed
    have h := Finish.seq_accept_runs (core m) (reverse := accum) (command := command)
      Sum.inl_ne_inr symbol Command.identity (keys m) Prod.snd (accepted m) (rejected m)
      hr (initial_length m w) (show s command = [] from rfl) hv
    refine ⟨Control.config none (accepted m, out), terminal_good hm P allowed rows, ?_⟩
    rw [start_eq]
    change (procedure m).Runs (initial m, initialTapes m w) (accepted m, out)
      ((Finish.polynomial (Γ := Alphabet m) (reverse := accum)
        (σ := Rows.Registers m × Option Bool) (core m) (keys m) q).eval w.length)
    have ht := Finish.polynomial_eval (Γ := Alphabet m) (reverse := accum)
      (σ := Rows.Registers m × Option Bool) (core m) (keys m) q w.length
    exact ht.symm ▸ h
  · intro w hw
    obtain ⟨v, s, hv, hr⟩ := bad w hw
    let symbol : Alphabet m (accum : Stack m) ≃ Alphabet m command := Equiv.refl (Command m)
    have h := Finish.seq_reject_runs (core m) (reverse := accum) (command := command)
      symbol Command.identity (keys m) (keys_nodup m) (keys_mem m)
      Prod.snd (accepted m) (rejected m) hr (initial_length m w) hv
    refine ⟨Control.config none (rejected m, fun _ => []), ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
    rw [start_eq]
    change (procedure m).Runs (initial m, initialTapes m w) (rejected m, fun _ => [])
      ((Finish.polynomial (Γ := Alphabet m) (reverse := accum)
        (σ := Rows.Registers m × Option Bool) (core m) (keys m) q).eval w.length)
    have ht := Finish.polynomial_eval (Γ := Alphabet m) (reverse := accum)
      (σ := Rows.Registers m × Option Bool) (core m) (keys m) q w.length
    exact ht.symm ▸ h

end ParserMachine
namespace ParserMachine

open Affine
open Control
open EliminationParserSpec (Command Routine encodeHeader encodeCommands WellFormed)

private noncomputable def corePolynomial (m : Nat) : Polynomial Nat :=
  Finish.corePolynomial m 8 (Rows.rowsPolynomial m)

private theorem corePolynomial_eval (m N : Nat) :
    (corePolynomial m).eval N =
      (m + 2) * (2 * N + 4) + (N + 1) + ((Rows.rowBudget m N + 1) * N + 1) + 8 := by
  simp [corePolynomial, Finish.corePolynomial_eval, Rows.rowsPolynomial_eval]

private theorem dimension_bound {m : Nat} (hm : 3 ≤ m)
    {w tail : Word} {s : Shape} (hh : ShapeScan.readHeader m w = some (s, tail))
    (hv : ValidShape m s) : ∀ b ∈ s, b.2 ≤ w.length := by
  intro b hb
  have hlt : b.1 < m :=
    lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < m - 1) (hv.2 b hb).2) (by omega)
  let p : Fin m := ⟨b.1, hlt⟩
  have hp := header_dimension_tape_length_le hm hh p
  rw [ShapeScan.storeShape_present hv p b.2 hb] at hp
  simpa using (show b.2 ≤ (false :: (List.replicate b.2 true ++ [])).length from by simp) |>.trans hp

private theorem readCount_bounds {w bits : Word} {n : Nat} (h : readUnary w = some (n, bits)) :
    n ≤ w.length ∧ bits.length ≤ w.length := by
  rw [readUnary_exact.mp h]
  simp [unary]
  omega

private theorem core_after_rows {m : Nat} (hm : 3 ≤ m)
    {w tail bits : Word} {s : Shape} {n : Nat}
    {out : Store (Alphabet m) (Registers m)}
    (hh : ShapeScan.readHeader m w = some (s, tail))
    (hc : readUnary tail = some (n, bits))
    (hr : (checkRows m).Runs (withScan (Rows.initial m), extend (Rows.frame s n bits [])) out
      ((Rows.rowBudget m w.length + 1) * n + 1 + 2)) :
    (core m).Runs (initial m, initialTapes m w) out ((corePolynomial m).eval w.length) := by
  have := prefix_header hh (prefix_count hc hr)
  have ht := ShapeScan.suffix_length_le hm hh
  have hn := (readCount_bounds hc).1.trans ht
  have hmono := Nat.mul_le_mul_left (Rows.rowBudget m w.length + 1) hn
  apply this.weaken
  rw [corePolynomial_eval]
  omega

private theorem core_good (m : Nat) (hm : 3 ≤ m) (P : PrimeSpace) (rows : List (Equation P))
    (ha : ∀ p ∈ P.primes, p ∣ m - 1) :
    let w := encodeInput P rows
    ∃ v : Registers m, v.2 = true ∧
      (core m).Runs (initial m, initialTapes m w)
        (v, extend (Rows.frame (shapeOf P) 0 [] (encodeCommands m hm ha rows).reverse))
        ((corePolynomial m).eval w.length) := by
  let w := encodeInput P rows
  let bits := rows.flatMap encodeEquation
  let tail := unary rows.length ++ bits
  have ⟨hh, hc, hr⟩ := header_count_encode hm P ha rows
  have hh' : ShapeScan.readHeader m w = some (shapeOf P, tail) := hh
  have hc' : readUnary tail = some (rows.length, bits) := hc
  have hv := shapeOf_valid m P ha
  have hd := dimension_bound hm hh' hv
  have hb : bits.length ≤ w.length := (readCount_bounds hc').2.trans
    (ShapeScan.suffix_length_le hm hh')
  have hread := RowCodec.readList_agrees hm ha rows.length bits
  rw [hr] at hread
  have hrows := Rows.runs (shapeOf P) rows.length bits [] hv hd hb
  rw [hread] at hrows
  simp only [Option.map_some, List.append_nil, RowCodec.commands_records hm ha] at hrows
  refine ⟨recordEOF (withScan (Rows.initial m)) true, rfl, ?_⟩
  exact core_after_rows hm hh' hc' (rows_eof hrows rfl)

private theorem core_bad (m : Nat) (hm : 3 ≤ m) (w : Word)
    (hw : ¬ WellFormed m w) :
    ∃ (v : Registers m) (s : Tapes m), v.2 = false ∧
      (core m).Runs (initial m, initialTapes m w) (v, s)
        ((corePolynomial m).eval w.length) := by
  cases hh : ShapeScan.readHeader m w with
  | none =>
    obtain ⟨v, s, hv, hr⟩ := header_reject hh
    refine ⟨v, s, hv, hr.weaken ?_⟩
    rw [corePolynomial_eval]
    omega
  | some h =>
    obtain ⟨shape, tail⟩ := h
    have hv := ((ShapeScan.readHeader_exact hm).mp hh).1
    have ht := ShapeScan.suffix_length_le hm hh
    cases hc : readUnary tail with
    | none =>
      have hr := prefix_header hh (count_reject (w := tail) (shape := shape) hc)
      refine ⟨initial m, _, rfl, hr.weaken ?_⟩
      rw [corePolynomial_eval]
      omega
    | some y =>
      obtain ⟨n, bits⟩ := y
      have hd := dimension_bound hm hh hv
      have hb := (readCount_bounds hc).2.trans ht
      have hrows := Rows.runs shape n bits [] hv hd hb
      cases hr : readList (RowCodec.read (m := m) shape) n bits with
      | none =>
        rw [hr] at hrows
        obtain ⟨r, s, hy, hrun⟩ := hrows
        exact ⟨withScan r, extend s, rfl, core_after_rows hm hh hc (rows_reject hrun hy)⟩
      | some z =>
        obtain ⟨records, rest⟩ := z
        rw [hr] at hrows
        cases rest with
        | nil =>
          have hsame := RowCodec.readList_agrees hm (spaceOf_allowed hv) n bits
          rw [shapeOf_spaceOf hv, hr] at hsame
          cases he : readList (readEquation (spaceOf shape hv)) n bits with
          | none => simp [he] at hsame
          | some z =>
            obtain ⟨rows, tail⟩ := z
            have hz : ([] : Word) = tail := by
              rw [he] at hsame
              exact congrArg Prod.snd (Option.some.inj hsame)
            subst tail
            exact (hw ⟨spaceOf shape hv, rows, spaceOf_allowed hv,
              header_rows_sound hm hv hh hc he⟩).elim
        | cons b rest =>
          have hs := rows_eof (tail := b :: rest) hrows rfl
          exact ⟨recordEOF (withScan (Rows.initial m)) false,
            extend (Rows.frame shape 0 (b :: rest) ((records.flatMap RowCodec.Record.commands).reverse ++ [])),
            rfl, core_after_rows hm hh hc hs⟩

/-- The callable parser halts with the specified tapes and registers within a
single polynomial in the input length, on valid and malformed words alike. -/
theorem routine_correct (m : Nat) (hm : 3 ≤ m) : (routine m).Correct hm :=
  correct_of_core m hm (corePolynomial m) (core_good m hm) (core_bad m hm)

end ParserMachine

abbrev encodeSpace := EliminationParserSpec.encodeSpace
abbrev encodeEquation := @EliminationParserSpec.encodeEquation
abbrev encodeInput := EliminationParserSpec.encodeInput
abbrev encodeHeader := @EliminationParserSpec.encodeHeader
abbrev encodeCommand := @EliminationParserSpec.encodeCommand
abbrev encodeCommands := @EliminationParserSpec.encodeCommands

theorem parserCorrect : EliminationParserSpec.ParserCorrect := by
  intro m hm
  exact ⟨ParserMachine.routine m, ParserMachine.routine_correct m hm⟩

end TopicsUA.CSP.Runtime.EliminationParser
