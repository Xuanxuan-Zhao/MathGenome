import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ScopedFieldWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AffineLiftingQueries
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedInitialWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedOwnerMaskWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.UnaryWordDispatcher
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.ScopedFieldWords

open ScopedFieldWordsSpec Affine Affine.BasicSpec Affine.LiftingQueriesSpec UniversalAlgebra
open TimeModelSpec (unary readUnary readIndex readTuple readList)

universe u v

theorem initialAgreement : InitialAgreement.{u,v} := by
  intro m V _ _ D _ _ A Q P tables
  simp [initialEquations, initialRows, List.flatMap_map]

private theorem updated_quotient {m : Nat} {V : Type v} [DecidableEq V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (B x)) (y z : V) (a : D y) (h : z = y) :
    Function.update (0 : ∀ t, (Q t).space.Point) y (quotientMap (Q y) a) z =
      quotientMap (Q z) (h.symm ▸ a) := by
  subst z
  exact Function.update_self _ _ _

theorem masksAgreement : MasksAgreement.{u,v} := by
  intro m V _ _ D _ _ B Q P s x n order values
  dsimp only
  intro i
  simp only [masks, List.map_map]
  apply List.map_congr_left
  intro a _
  apply Bool.decide_congr
  simp only [scalarCaps, Finset.mem_filter, Finset.mem_univ, true_and]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro j
  let c : P.space.Coordinate := ⟨p, (selectIndex P.space.toPrimeSpace s p j).val⟩
  change (order.symm (P.coordinates c).1 = i →
      P.coordinateIso (Function.update (0 : ∀ y, (Q y).space.Point) (order i)
          (quotientMap (Q (order i)) a)) c.1 c.2 = x p j) ↔
    (if h : (P.coordinates c).1 = order i then
      ZMod.ringEquivCongr (P.prime_eq c)
        (quotientMap (Q (P.coordinates c).1) (h.symm ▸ a)
          (P.coordinates c).2.1 (P.coordinates c).2.2) = x p j
    else True)
  rw [Equiv.symm_apply_eq]
  by_cases h : (P.coordinates c).1 = order i
  · simp only [h, true_implies, dite_eq_left, P.apply_coordinate,
      updated_quotient Q _ _ a h]
  · simp [h]

theorem fullMasksAgreement : FullMasksAgreement.{u,v} := by
  intro m V _ _ D _ _ B F P x n order values
  dsimp only
  intro i
  simp only [masks, List.map_map]
  apply List.map_congr_left
  intro a _
  apply Bool.decide_congr
  simp only [fibers, Finset.mem_filter, Finset.mem_univ, true_and]
  let z := F.parametrization x
  let u : ∀ v, (F.quotients v).space.Point :=
    Function.update (0 : ∀ v, (F.quotients v).space.Point) (order i)
      (quotientMap (F.quotients (order i)) a)
  change (∀ p (j : Fin ((projectionSpace P.space.toPrimeSpace Finset.univ).dimension p)),
    let c : P.space.Coordinate := ⟨p, (selectIndex P.space.toPrimeSpace Finset.univ p j).val⟩
    order.symm (P.coordinates c).1 = i →
      P.coordinateIso u c.1 c.2 = P.coordinateIso z c.1 c.2) ↔
    quotientMap (F.quotients (order i)) a = z (order i)
  have hpoint (c : P.space.Coordinate) :
      P.coordinateIso u c.1 c.2 = P.coordinateIso z c.1 c.2 ↔
        u (P.coordinates c).1 (P.coordinates c).2.1 (P.coordinates c).2.2 =
          z (P.coordinates c).1 (P.coordinates c).2.1 (P.coordinates c).2.2 := by
    rw [P.apply_coordinate u c, P.apply_coordinate z c]
    exact (ZMod.ringEquivCongr (P.prime_eq c)).injective.eq_iff
  constructor
  · intro h
    funext q k
    let c := P.coordinates.symm ⟨order i, q, k⟩
    have hmem : c.2 ∈ blockCoordinates P.space.toPrimeSpace Finset.univ c.1 := by
      simp [blockCoordinates]
    let j := (selectIndex P.space.toPrimeSpace Finset.univ c.1).symm ⟨c.2, hmem⟩
    have hj : (selectIndex P.space.toPrimeSpace Finset.univ c.1 j).val = c.2 :=
      congrArg Subtype.val ((selectIndex P.space.toPrimeSpace Finset.univ c.1).apply_symm_apply _)
    have h' := h c.1 j
    dsimp only at h'
    simp only [hj] at h'
    have howner : order.symm (P.coordinates c).1 = i := by simp [c]
    have hx := (hpoint c).mp (h' howner)
    have he := congrArg
      (fun d : Σ y : V, (F.quotients y).space.Coordinate =>
        u d.1 d.2.1 d.2.2 = z d.1 d.2.1 d.2.2)
      (P.coordinates.apply_symm_apply ⟨order i, q, k⟩)
    simpa [u, Function.update_self] using Eq.mp he hx
  · intro h p j
    let c : P.space.Coordinate := ⟨p, (selectIndex P.space.toPrimeSpace Finset.univ p j).val⟩
    change order.symm (P.coordinates c).1 = i → _
    intro howner
    apply (hpoint c).mpr
    rw [Equiv.symm_apply_eq] at howner
    have hu : u (P.coordinates c).1 = z (P.coordinates c).1 := by
      rw [howner]
      simpa [u] using h
    exact congrFun (congrFun hu _) _

theorem scopeBound : ScopeBound.{v} := by
  intro m V _ G P s b hb
  let e₀ : ↥(scopeCoordinates P s) ≃ {d : (Σ x : V, (G x).Coordinate) // d.1 ∈ s} :=
    Equiv.subtypeEquiv P.coordinates (fun c => by simp [scopeCoordinates])
  let e := e₀.trans (Equiv.subtypeSigmaEquiv (fun x : V => (G x).Coordinate) (· ∈ s))
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : s, b := Finset.sum_le_sum (fun x _ => hb x.val x.property)
    _ = s.card * b := by simp

open private readUnary_exact readList_exact readList_length readIndex_exact readTuple_exact
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private abbrev Reader (α : Type) := Word → Option (α × Word)

private def readCounted {α : Type} (reader : Reader α) : Reader (List α) := fun w => do
  let (n, rest) ← readUnary w
  readList reader n rest

private theorem readCounted_exact {α : Type} {read : Reader α} {write : α → Word}
    (hread : ∀ {w a rest}, read w = some (a, rest) ↔ w = write a ++ rest)
    {w rest : Word} {as : List α} :
    readCounted read w = some (as, rest) ↔ w = encodeList write as ++ rest := by
  constructor
  · intro h
    unfold readCounted at h
    cases hu : readUnary w with
    | none => simp [hu] at h
    | some v =>
      obtain ⟨n, mid⟩ := v
      have hr : readList read n mid = some (as, rest) := by simpa [hu] using h
      have hn := readList_length read hr
      subst n
      rw [readUnary_exact.mp hu, (readList_exact @hread as mid rest).mp hr]
      exact (List.append_assoc _ _ _).symm
  · rintro rfl
    have hu : readUnary (encodeList write as ++ rest) =
        some (as.length, as.flatMap write ++ rest) := by
      apply readUnary_exact.mpr
      simp [encodeList, List.append_assoc]
    simpa [readCounted, hu] using
      (readList_exact @hread as (as.flatMap write ++ rest) rest).mpr rfl

private def readBit : Reader Bool
  | [] => none
  | b :: rest => some (b, rest)

private theorem readBit_exact {w rest : Word} {b : Bool} :
    readBit w = some (b, rest) ↔ w = [b] ++ rest := by
  cases w <;> simp [readBit]

private def readResidue (p : Nat) [NeZero p] : Reader (ZMod p) := fun w => do
  let (a, rest) ← readIndex p w
  pure ((a.val : ZMod p), rest)

private theorem readResidue_exact {p : Nat} [NeZero p] {w rest : Word} {a : ZMod p} :
    readResidue p w = some (a, rest) ↔ w = unary a.val ++ rest := by
  constructor
  · intro h
    unfold readResidue at h
    cases hi : readIndex p w with
    | none => simp [hi] at h
    | some v =>
      obtain ⟨i, tail⟩ := v
      simp [hi] at h
      rcases h with ⟨rfl, rfl⟩
      rw [ZMod.val_natCast_of_lt i.isLt]
      exact readIndex_exact.mp hi
  · intro h
    let i : Fin p := ⟨a.val, ZMod.val_lt a⟩
    have hi : readIndex p w = some (i, rest) := readIndex_exact.mpr h
    simp [readResidue, hi, i]


private def fieldTail {α : Type} (a : α) (as : List α)
    (β : α → Type) (f : (c : {x // x ∈ a :: as}) → β c) :
    (c : {x // x ∈ as}) → β c :=
  fun c => f ⟨c, List.mem_cons_of_mem _ c.property⟩

private def fieldCons {α : Type} [DecidableEq α] {β : α → Type}
    {a : α} {as : List α} (b : β a) (f : (c : {x // x ∈ as}) → β c) :
    (c : {x // x ∈ a :: as}) → β c :=
  fun c => if h : c.val = a then h.symm ▸ b
    else f ⟨c.val, (List.mem_cons.mp c.property).resolve_left h⟩

private theorem fieldCons_head {α : Type} [DecidableEq α] {β : α → Type}
    {a : α} {as : List α} (b : β a) (f : (c : {x // x ∈ as}) → β c) :
    fieldCons b f ⟨a, List.mem_cons_self⟩ = b := by simp [fieldCons]

private theorem fieldCons_tail {α : Type} [DecidableEq α] {β : α → Type}
    {a : α} {as : List α} (ha : a ∉ as) (b : β a) (f : (c : {x // x ∈ as}) → β c) :
    fieldTail a as β (fieldCons b f) = f := by
  funext c
  have h : c.val ≠ a := fun he => ha (he ▸ c.property)
  simp [fieldTail, fieldCons, h]

private theorem fieldCons_split {α : Type} [DecidableEq α] {β : α → Type}
    {a : α} {as : List α} (f : (c : {x // x ∈ a :: as}) → β c) :
    fieldCons (f ⟨a, List.mem_cons_self⟩) (fieldTail a as β f) = f := by
  funext c
  obtain ⟨c, hc⟩ := c
  by_cases h : c = a
  · subst c
    simp [fieldCons]
  · simp [fieldCons, fieldTail, h]

private def readFields {α : Type} [DecidableEq α] {β : α → Type}
    (read : (a : α) → Reader (β a)) :
    (keys : List α) → Reader ((c : {x // x ∈ keys}) → β c)
  | [], w => some (fun c => False.elim (List.not_mem_nil c.property), w)
  | a :: as, w => do
    let (b, mid) ← read a w
    let (bs, tail) ← readFields read as mid
    pure (fieldCons b bs, tail)

private theorem readFields_exact {α : Type} [DecidableEq α] {β : α → Type}
    {read : (a : α) → Reader (β a)} {write : (a : α) → β a → Word}
    (hread : ∀ (a : α) {w b tail}, read a w = some (b, tail) ↔ w = write a b ++ tail)
    {keys : List α} (hkeys : keys.Nodup)
    (f : (c : {x // x ∈ keys}) → β c) {w tail : Word} :
    readFields read keys w = some (f, tail) ↔
      w = keys.attach.flatMap (fun a => write a.val (f a)) ++ tail := by
  induction keys generalizing w with
  | nil =>
    have hf : (fun c : {x // x ∈ ([] : List α)} =>
        False.elim (List.not_mem_nil c.property) : (c : {x // x ∈ ([] : List α)}) → β c) = f :=
      funext fun c => False.elim (List.not_mem_nil c.property)
    simp [readFields, hf]
  | cons a as ih =>
    have hnd := List.nodup_cons.mp hkeys
    let b := f ⟨a, List.mem_cons_self⟩
    let bs := fieldTail a as β f
    have encode_cons :
        (a :: as).attach.flatMap (fun c => write c.val (f c)) =
          write a b ++ as.attach.flatMap (fun c => write c.val (bs c)) := by
      rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      rfl
    rw [encode_cons, List.append_assoc]
    constructor
    · intro h
      cases hh : read a w with
      | none => simp [readFields, hh] at h
      | some ab =>
        obtain ⟨c, mid⟩ := ab
        cases ht : readFields read as mid with
        | none => simp [readFields, hh, ht] at h
        | some ts =>
          obtain ⟨cs, last⟩ := ts
          simp [readFields, hh, ht] at h
          obtain ⟨hf, rfl⟩ := h
          have hb : c = b := by
            rw [← fieldCons_head c cs]
            exact congrFun hf _
          have hbs : cs = bs := by
            rw [← fieldCons_tail hnd.1 c cs, hf]
          subst c cs
          rw [(hread a).mp hh, (ih hnd.2 bs).mp ht]
    · intro h
      let mid := as.attach.flatMap (fun c => write c.val (bs c)) ++ tail
      have hh : read a w = some (b, mid) := (hread a).mpr h
      have ht : readFields read as mid = some (bs, tail) := (ih hnd.2 bs).mpr rfl
      simp [readFields, hh, ht, b, bs, fieldCons_split]

private def readAll {α : Type} [DecidableEq α] {β : α → Type}
    (read : (a : α) → Reader (β a)) (keys : List α) (complete : ∀ a, a ∈ keys) :
    Reader ((a : α) → β a) := fun w => do
  let (f, tail) ← readFields read keys w
  pure ((fun a => f ⟨a, complete a⟩), tail)

private theorem readAll_exact {α : Type} [DecidableEq α] {β : α → Type}
    {read : (a : α) → Reader (β a)} {write : (a : α) → β a → Word}
    (hread : ∀ (a : α) {w b tail}, read a w = some (b, tail) ↔ w = write a b ++ tail)
    {keys : List α} (hkeys : keys.Nodup) (hc : ∀ a, a ∈ keys)
    {f : (a : α) → β a} {w tail : Word} :
    readAll read keys hc w = some (f, tail) ↔
      w = keys.flatMap (fun a => write a (f a)) ++ tail := by
  have he : keys.attach.flatMap (fun a => write a.val (f a.val)) =
      keys.flatMap (fun a => write a (f a)) := by
    rw [← List.flatMap_map (f := Subtype.val) (g := fun a => write a (f a)),
      List.attach_map_subtype_val]
  rw [← he, ← readFields_exact @hread hkeys (fun a => f a.val)]
  unfold readAll
  cases h : readFields read keys w with
  | none => simp
  | some r =>
    obtain ⟨g, rest⟩ := r
    simp only [bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq]
    change ((fun a => g ⟨a, hc a⟩) = f ∧ rest = tail) ↔
      (g = (fun a : {x // x ∈ keys} => f a.val) ∧ rest = tail)
    exact and_congr ⟨fun e => funext fun a => congrFun e a.val,
      fun e => funext fun a => congrFun e ⟨a, hc a⟩⟩ Iff.rfl


private abbrev primeOrder (P : PrimeSpace) := (Finset.univ : Finset P.primes).sort

private theorem coordinates_complete (P : PrimeSpace) (c : P.Coordinate) :
    c ∈ MembershipQuerySpec.coordinates P := by
  obtain ⟨p, i⟩ := c
  exact List.mem_flatMap.mpr ⟨p, by simp, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩

private theorem coordinates_nodup (P : PrimeSpace) :
    (MembershipQuerySpec.coordinates P).Nodup :=
  List.Nodup.sigma (Finset.sort_nodup _ _) (fun p => List.nodup_finRange (P.dimension p))

private def readPoint (P : PrimeSpace) : Reader P.Point :=
  readAll (fun p : P.primes => readTuple (readResidue p.val) (P.dimension p))
    (primeOrder P) (fun _ => by simp)

private theorem readPoint_exact {P : PrimeSpace} {w tail : Word} {x : P.Point} :
    readPoint P w = some (x, tail) ↔ w = encodeVector x ++ tail := by
  unfold readPoint encodeVector
  apply readAll_exact (β := P.Block)
    (read := fun p => readTuple (readResidue p.val) (P.dimension p))
    (write := fun p b => (List.finRange (P.dimension p)).flatMap fun i => unary (b i).val)
    (hkeys := Finset.sort_nodup (Finset.univ : Finset P.primes) (· ≤ ·))
  intro p w a tail
  simpa only [List.ofFn_eq_map, List.flatMap_map, Function.comp_def] using
    (readTuple_exact (fun {_ _ _} => readResidue_exact) a w tail)

private def readOwners (P : PrimeSpace) (n : Nat) : Reader (P.Coordinate → Fin n) :=
  readAll (fun _ => readIndex n) (MembershipQuerySpec.coordinates P) (coordinates_complete P)

private def encodeOwners {P : PrimeSpace} {n : Nat} (owner : P.Coordinate → Fin n) : Word :=
  (MembershipQuerySpec.coordinates P).flatMap fun c => unary (owner c).val

private theorem readOwners_exact {P : PrimeSpace} {n : Nat} {w tail : Word}
    {owner : P.Coordinate → Fin n} :
    readOwners P n w = some (owner, tail) ↔ w = encodeOwners owner ++ tail :=
  readAll_exact (fun _ {_ _ _} => readIndex_exact) (coordinates_nodup P) (coordinates_complete P)

private def readSelection (P : PrimeSpace) : Reader (Finset P.Coordinate) := fun w => do
  let (bits, tail) ← readAll (fun _ => readBit)
    (MembershipQuerySpec.coordinates P) (coordinates_complete P) w
  pure (Finset.univ.filter fun c => bits c = true, tail)

private theorem readSelection_exact {P : PrimeSpace} {w tail : Word} {s : Finset P.Coordinate} :
    readSelection P w = some (s, tail) ↔ w = encodeSelected P s ++ tail := by
  let read := readAll (fun _ => readBit)
    (MembershipQuerySpec.coordinates P) (coordinates_complete P)
  have he := fun (bits : P.Coordinate → Bool) (t : Word) =>
    @readAll_exact _ _ _ _ (fun _ b => [b]) (fun _ {_ _ _} => readBit_exact) _
      (coordinates_nodup P) (coordinates_complete P) bits w t
  have flatMap_bits (bits : P.Coordinate → Bool) :
      (MembershipQuerySpec.coordinates P).flatMap (fun c => [bits c]) =
        (MembershipQuerySpec.coordinates P).map bits :=
    List.flatMap_pure_eq_map bits _
  have henc (bits : P.Coordinate → Bool) :
      encodeSelected P (Finset.univ.filter fun c => bits c = true) =
        (MembershipQuerySpec.coordinates P).flatMap (fun c => [bits c]) := by
    simp only [encodeSelected, flatMap_bits, Finset.mem_filter, Finset.mem_univ,
      true_and, Bool.decide_eq_true]
  change (read w >>= fun (bits, t) => some (Finset.univ.filter fun c => bits c = true, t)) =
    some (s, tail) ↔ _
  constructor
  · intro h
    obtain ⟨⟨bits, t⟩, hb, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
    exact (he bits t).mp hb |>.trans (by rw [henc])
  · intro h
    let bits : P.Coordinate → Bool := fun c => decide (c ∈ s)
    refine Option.bind_eq_some_iff.mpr ⟨(bits, tail), (he bits tail).mpr ?_, ?_⟩
    · simpa [bits, encodeSelected, flatMap_bits] using h
    · simp [bits]

private def shape (P : PrimeSpace) : List (Nat × Nat) :=
  (primeOrder P).map fun p => (p.val, P.dimension p)

private def readShapeEntry : Reader (Nat × Nat) := fun w => do
  let (p, mid) ← readUnary w
  let (d, tail) ← readUnary mid
  pure ((p, d), tail)

private def encodeShapeEntry (r : Nat × Nat) : Word := unary r.1 ++ unary r.2

private theorem readShapeEntry_exact {w tail : Word} {r : Nat × Nat} :
    readShapeEntry w = some (r, tail) ↔ w = encodeShapeEntry r ++ tail := by
  obtain ⟨p, d⟩ := r
  simp only [readShapeEntry, encodeShapeEntry, bind, Option.bind_eq_some_iff,
    List.append_assoc]
  constructor
  · rintro ⟨⟨q, mid⟩, hq, ⟨e, fin⟩, he, h⟩
    change some ((q, e), fin) = some ((p, d), tail) at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    change readUnary mid = some (e, fin) at he
    rw [readUnary_exact.mp hq, readUnary_exact.mp he]
  · intro h
    exact ⟨(p, unary d ++ tail), readUnary_exact.mpr h,
      (d, tail), readUnary_exact.mpr rfl, rfl⟩

private theorem encodeSpace_shape (P : PrimeSpace) :
    encodeSpace P = encodeList encodeShapeEntry (shape P) := by
  simp only [encodeSpace, encodeList, shape, List.length_map, List.flatMap_map]
  rfl

private def shapePrimes (ds : List (Nat × Nat)) : Finset Nat := (ds.map Prod.fst).toFinset

private def shapeDimension (ds : List (Nat × Nat)) (p : Nat) : Nat :=
  ((ds.find? fun r => r.1 == p).map Prod.snd).getD 0

private theorem shapePrimes_shape (P : PrimeSpace) : shapePrimes (shape P) = P.primes := by
  ext p
  simp [shapePrimes, shape]

private theorem shapeDimension_shape (P : PrimeSpace) (p : P.primes) :
    shapeDimension (shape P) p.val = P.dimension p := by
  let row := (p.val, P.dimension p)
  have hm : row ∈ shape P := List.mem_map.mpr ⟨p, by simp, rfl⟩
  have hs : ((shape P).find? fun r => r.1 == p.val).isSome :=
    List.find?_isSome.mpr ⟨row, hm, by simp [row]⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  have hb := List.find?_some (p := fun (r : Nat × Nat) => r.1 == p.val) hr
  have hval : r.1 = p.val := beq_iff_eq.mp hb
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hr)
  have he : q = p := Subtype.ext hval
  subst q
  simp [shapeDimension, hr]

private def spaceFromShape (ds : List (Nat × Nat))
    (h : ∀ p ∈ shapePrimes ds, Nat.Prime p) : PrimeSpace :=
  ⟨shapePrimes ds, h, fun p => shapeDimension ds p.val⟩

private theorem spaceFromShape_shape (P : PrimeSpace) (h) :
    spaceFromShape (shape P) h = P := by
  have he := shapePrimes_shape P
  have hd : ∀ p : P.primes, shapeDimension (shape P) p.val = P.dimension p :=
    shapeDimension_shape P
  cases P with
  | mk primes isPrime dim =>
    unfold spaceFromShape
    simp only at he hd
    generalize hshape : shape ⟨primes, isPrime, dim⟩ = ds at h he hd ⊢
    cases he
    congr 1
    exact funext hd

private def readSpace (m : Nat) : Reader PrimeSpace := fun w => do
  let (ds, tail) ← readCounted readShapeEntry w
  if h : ∀ p ∈ shapePrimes ds, Nat.Prime p ∧ (shapeDimension ds p ≠ 0 → p ∣ m - 1) then
    let P := spaceFromShape ds fun p hp => (h p hp).1
    if shape P = ds then some (P, tail) else none
  else none

private theorem readSpace_exact {m : Nat} {P : PrimeSpace} {w tail : Word} :
    readSpace m w = some (P, tail) ↔
      (∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1) ∧ w = encodeSpace P ++ tail := by
  constructor
  · intro h
    unfold readSpace at h
    obtain ⟨⟨ds, rest⟩, hr, hb⟩ := Option.bind_eq_some_iff.mp h
    by_cases hd : ∀ p ∈ shapePrimes ds, Nat.Prime p ∧ (shapeDimension ds p ≠ 0 → p ∣ m - 1)
    · simp only [dite_eq_left hd] at hb
      let Q := spaceFromShape ds fun p hp => (hd p hp).1
      change (if shape Q = ds then some (Q, rest) else none) = some (P, tail) at hb
      by_cases he : shape Q = ds
      · simp only [ite_eq_left he, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨hP, rfl⟩ := hb
        subst P
        refine ⟨fun p hp => (hd p.val p.property).2 hp, ?_⟩
        rw [encodeSpace_shape, he]
        exact (readCounted_exact (fun {_ _ _} => readShapeEntry_exact)).mp hr
      · simp [he] at hb
    · simp [hd] at hb
  · rintro ⟨hd, rfl⟩
    have hr : readCounted readShapeEntry (encodeSpace P ++ tail) = some (shape P, tail) :=
      (readCounted_exact (fun {_ _ _} => readShapeEntry_exact)).mpr (by rw [encodeSpace_shape])
    have hp : ∀ p ∈ shapePrimes (shape P),
        Nat.Prime p ∧ (shapeDimension (shape P) p ≠ 0 → p ∣ m - 1) := by
      rw [shapePrimes_shape]
      intro p h
      exact ⟨P.isPrime p h, fun hn =>
        hd ⟨p, h⟩ (fun he => hn ((shapeDimension_shape P ⟨p, h⟩).trans he))⟩
    simp only [readSpace, hr, bind, Option.bind_some, dite_eq_left hp,
      spaceFromShape_shape, ite_true]


private def readers {α : Type} {β : α → Type}
    (first : Reader α) (next : (a : α) → Reader (β a)) : Reader (Sigma β) := fun w => do
  let (a, mid) ← first w
  let (b, tail) ← next a mid
  pure (⟨a, b⟩, tail)

private theorem readers_exact {α : Type} {β : α → Type}
    {first : Reader α} {next : (a : α) → Reader (β a)}
    {write : α → Word} {writeNext : (a : α) → β a → Word}
    (hf : ∀ {w a tail}, first w = some (a, tail) ↔ w = write a ++ tail)
    (hn : ∀ a {w b tail}, next a w = some (b, tail) ↔ w = writeNext a b ++ tail)
    {a : α} {b : β a} {w tail : Word} :
    readers first next w = some (⟨a, b⟩, tail) ↔
      w = write a ++ (writeNext a b ++ tail) := by
  change (first w >>= fun (x, t) => next x t >>= fun (y, s) =>
    some ((⟨x, y⟩ : Sigma β), s)) = some ((⟨a, b⟩ : Sigma β), tail) ↔ _
  constructor
  · intro h
    obtain ⟨⟨x, t⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨y, s⟩, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hxy, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    cases hxy
    rw [hf.mp hx, (hn _).mp hy]
  · intro h
    let t := writeNext a b ++ tail
    exact Option.bind_eq_some_iff.mpr ⟨(a, t), hf.mpr h,
      Option.bind_eq_some_iff.mpr ⟨(b, tail), (hn a).mpr rfl, rfl⟩⟩

private def checkedReader {α : Type} (r : Reader α) (ok : α → Prop) [DecidablePred ok] :
    Reader {a // ok a} := fun w => do
  let (a, tail) ← r w
  if h : ok a then some (⟨a, h⟩, tail) else none

private theorem checkedReader_exact {α : Type} {r : Reader α} {ok : α → Prop}
    [DecidablePred ok] {write : α → Word}
    (hr : ∀ {w a tail}, r w = some (a, tail) ↔ w = write a ++ tail)
    {a : {a // ok a}} {w tail : Word} :
    checkedReader r ok w = some (a, tail) ↔ w = write a.val ++ tail := by
  change (r w >>= fun (b, t) => if h : ok b then some (⟨b, h⟩, t) else none) =
    some (a, tail) ↔ _
  constructor
  · intro h
    obtain ⟨⟨b, t⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hc : ok b
    · simp only [dite_eq_left hc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hr.mp hb
    · simp [hc] at h
  · intro h
    exact Option.bind_eq_some_iff.mpr ⟨(a.val, tail), hr.mpr h, by simp [a.property]⟩

private def readScopeEntry (P : PrimeSpace) (k : Nat) :
    Reader (Σ s : {s : Finset P.Coordinate // s.card ≤ k},
      List (projectionSpace P s.val).Point) :=
  readers (checkedReader (readSelection P) fun s => s.card ≤ k)
    (fun s => readCounted (readPoint (projectionSpace P s.val)))

private def writeScopeEntry {P : PrimeSpace} (t : ScopeRows P) : Word :=
  encodeSelected P t.selected ++ encodeList (fun r => encodeVector r) t.rows

private theorem readScopeEntry_exact {P : PrimeSpace} {k : Nat}
    {t : (Σ s : {s : Finset P.Coordinate // s.card ≤ k}, List (projectionSpace P s.val).Point)}
    {w tail : Word} :
    readScopeEntry P k w = some (t, tail) ↔ w = writeScopeEntry ⟨t.1.val, t.2⟩ ++ tail := by
  obtain ⟨s, rows⟩ := t
  simpa only [readScopeEntry, writeScopeEntry, List.append_assoc] using
    readers_exact (first := checkedReader (readSelection P) fun s => s.card ≤ k)
      (next := fun s => readCounted (readPoint (projectionSpace P s.val)))
      (write := fun s => encodeSelected P s.val)
      (writeNext := fun _ => encodeList (fun x => encodeVector x))
      (checkedReader_exact (fun {_ _ _} => readSelection_exact))
      (fun _ {_ _ _} => readCounted_exact (fun {_ _ _} => readPoint_exact))
      (a := s) (b := rows) (w := w) (tail := tail)

private def eraseBound {P : PrimeSpace} {k : Nat}
    (t : Σ s : {s : Finset P.Coordinate // s.card ≤ k}, List (projectionSpace P s.val).Point) :
    ScopeRows P := ⟨t.1.val, t.2⟩

private def readScopes (P : PrimeSpace) (k : Nat) : Reader (List (ScopeRows P)) := fun w => do
  let (ts, tail) ← readCounted (readScopeEntry P k) w
  pure (ts.map eraseBound, tail)

private theorem readScopes_exact {P : PrimeSpace} {k : Nat}
    {ts : List (ScopeRows P)} {w tail : Word} :
    readScopes P k w = some (ts, tail) ↔
      (∀ t ∈ ts, t.selected.card ≤ k) ∧ w = encodeList writeScopeEntry ts ++ tail := by
  constructor
  · intro h
    change (readCounted (readScopeEntry P k) w >>= fun (xs, t) =>
      some (xs.map eraseBound, t)) = some (ts, tail) at h
    obtain ⟨⟨xs, t⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
      exact x.1.property
    · rw [(readCounted_exact (fun {_ _ _} => readScopeEntry_exact)).mp hx]
      simp [encodeList, List.flatMap_map, eraseBound]
  · rintro ⟨hv, h⟩
    let xs := ts.attach.map fun t =>
      (⟨⟨t.val.selected, hv t.val t.property⟩, t.val.rows⟩ :
        Σ s : {s : Finset P.Coordinate // s.card ≤ k}, List (projectionSpace P s.val).Point)
    have hxs : xs.map eraseBound = ts := by
      simp [xs, List.map_map, eraseBound, Function.comp_def]
    have hx : readCounted (readScopeEntry P k) w = some (xs, tail) := by
      apply (readCounted_exact (read := readScopeEntry P k) (write := writeScopeEntry ∘ eraseBound)
        (fun {_ _ _} => readScopeEntry_exact)).mpr
      simpa only [← hxs, encodeList, List.length_map, List.flatMap_map, Function.comp_def] using h
    simp [readScopes, hx, hxs]

private def readSelect (P : PrimeSpace) : Reader (Σ _ : Finset P.Coordinate, P.Point) :=
  readers (readSelection P) (fun _ => readPoint P)

private theorem readSelect_exact {P : PrimeSpace} {s : Finset P.Coordinate} {x : P.Point}
    {w tail : Word} :
    readSelect P w = some (⟨s, x⟩, tail) ↔ w = encodeSelected P s ++ (encodeVector x ++ tail) :=
  readers_exact (fun {_ _ _} => readSelection_exact) (fun _ {_ _ _} => readPoint_exact)

private def readValues (P : PrimeSpace) (n : Nat) : Reader (Fin n → List P.Point) :=
  readTuple (readCounted (readPoint P)) n

private def encodeValues {P : PrimeSpace} {n : Nat} (x : Fin n → List P.Point) : Word :=
  (List.finRange n).flatMap fun i => encodeList (fun y => encodeVector y) (x i)

private theorem readValues_exact {P : PrimeSpace} {n : Nat} {a : Fin n → List P.Point}
    {w tail : Word} :
    readValues P n w = some (a, tail) ↔ w = encodeValues a ++ tail := by
  simpa only [readValues, encodeValues, List.ofFn_eq_map, List.flatMap_map, Function.comp_def] using
    readTuple_exact (fun {_ _ _} => readCounted_exact (fun {_ _ _} => readPoint_exact)) a w tail

private def readMasks (P : PrimeSpace) :
    Reader (Σ n : Nat, Σ _ : P.Coordinate → Fin n, Σ _ : Fin n → List P.Point,
      Σ s : Finset P.Coordinate, (projectionSpace P s).Point) :=
  readers readUnary fun n =>
    readers (readOwners P n) fun _ =>
      readers (readValues P n) fun _ =>
        readers (readSelection P) fun s => readPoint (projectionSpace P s)

private theorem readMasks_exact {P : PrimeSpace} {n : Nat} {owner : P.Coordinate → Fin n}
    {values : Fin n → List P.Point} {s : Finset P.Coordinate} {x : (projectionSpace P s).Point}
    {w tail : Word} :
    readMasks P w = some (⟨n, owner, values, s, x⟩, tail) ↔
      w = unary n ++ (encodeOwners owner ++ (encodeValues values ++
        (encodeSelected P s ++ (encodeVector x ++ tail)))) := by
  unfold readMasks
  have h₁ (s : Finset P.Coordinate) {y : (projectionSpace P s).Point} {w t : Word} :=
    readers_exact (first := readSelection P) (next := fun s => readPoint (projectionSpace P s))
      (write := encodeSelected P) (writeNext := fun _ y => encodeVector y)
      (fun {_ _ _} => readSelection_exact) (fun _ {_ _ _} => readPoint_exact)
      (a := s) (b := y) (w := w) (tail := t)
  have h₂ (n : Nat) (values : Fin n → List P.Point)
      (b : Σ s : Finset P.Coordinate, (projectionSpace P s).Point) {w t : Word} := by
    exact readers_exact (first := readValues P n)
      (next := fun _ => readers (readSelection P) fun s => readPoint (projectionSpace P s))
      (write := encodeValues) (writeNext := fun _ b => encodeSelected P b.1 ++ encodeVector b.2)
      (fun {_ _ _} => readValues_exact)
      (fun _ {w b t} => by simpa [List.append_assoc] using h₁ b.1 (y := b.2) (w := w) (t := t))
      (a := values) (b := b) (w := w) (tail := t)
  have h₃ (n : Nat) (owner : P.Coordinate → Fin n)
      (b : Σ _ : Fin n → List P.Point, Σ s : Finset P.Coordinate, (projectionSpace P s).Point)
      {w t : Word} := by
    exact readers_exact (first := readOwners P n)
      (next := fun _ => readers (readValues P n) fun _ =>
        readers (readSelection P) fun s => readPoint (projectionSpace P s))
      (write := encodeOwners)
      (writeNext := fun _ b => encodeValues b.1 ++ encodeSelected P b.2.1 ++ encodeVector b.2.2)
      (fun {_ _ _} => readOwners_exact)
      (fun _ {w b t} => by simpa [List.append_assoc] using h₂ n b.1 b.2 (w := w) (t := t))
      (a := owner) (b := b) (w := w) (tail := t)
  have h := readers_exact (first := readUnary)
    (next := fun n => readers (readOwners P n) fun _ => readers (readValues P n) fun _ =>
      readers (readSelection P) fun s => readPoint (projectionSpace P s))
    (write := unary)
    (writeNext := fun _ b => encodeOwners b.1 ++ encodeValues b.2.1 ++
      encodeSelected P b.2.2.1 ++ encodeVector b.2.2.2)
    (fun {_ _ _} => readUnary_exact)
    (fun n {w b t} => by simpa [List.append_assoc] using h₃ n b.1 b.2 (w := w) (t := t))
    (a := n) (b := ⟨owner, values, s, x⟩) (w := w) (tail := tail)
  simpa [List.append_assoc] using h


private inductive Tag
  | scopes | select | masks | seeds

private def Tag.code : Tag → Nat
  | .scopes => 6
  | .select => 7
  | .masks => 8
  | .seeds => 9

private def tagFromCode (n : Nat) : Option Tag :=
  if n = 6 then some .scopes else
  if n = 7 then some .select else
  if n = 8 then some .masks else
  if n = 9 then some .seeds else none

private theorem tagFromCode_exact {n : Nat} {tag : Tag} :
    tagFromCode n = some tag ↔ n = tag.code := by
  by_cases h6 : n = 6 <;> by_cases h7 : n = 7 <;> by_cases h8 : n = 8 <;>
    by_cases h9 : n = 9 <;> cases tag <;> simp_all [tagFromCode, Tag.code]

private def readTag : Reader Tag := fun w => do
  let (n, tail) ← readUnary w
  let tag ← tagFromCode n
  pure (tag, tail)

private theorem readTag_exact {w tail : Word} {tag : Tag} :
    readTag w = some (tag, tail) ↔ w = unary tag.code ++ tail := by
  change (readUnary w >>= fun (n, t) =>
    tagFromCode n >>= fun tag => some (tag, t)) = some (tag, tail) ↔ _
  constructor
  · intro h
    obtain ⟨⟨n, t⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tag', ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [readUnary_exact.mp hn, tagFromCode_exact.mp ht]
  · intro h
    exact Option.bind_eq_some_iff.mpr ⟨(tag.code, tail), readUnary_exact.mpr h,
      Option.bind_eq_some_iff.mpr ⟨tag, tagFromCode_exact.mpr rfl, rfl⟩⟩

private def requestTag : Request → Tag
  | .scopeRows .. => .scopes
  | .select .. => .select
  | .masks .. => .masks
  | .seeds .. => .seeds

private def payload : Request → Word
  | .scopeRows _ ts => encodeList writeScopeEntry ts
  | .select P s x => encodeSelected P s ++ encodeVector x
  | .masks P n owner values s x =>
    unary n ++ encodeOwners owner ++ encodeValues values ++ encodeSelected P s ++ encodeVector x
  | .seeds _ => []

private theorem encode_payload (r : Request) :
    r.encode = unary (requestTag r).code ++ encodeSpace r.space ++ payload r := by
  cases r <;> simp [Request.encode, requestTag, Tag.code, Request.space, payload,
    encodeOwners, encodeValues, List.append_assoc]
  rfl

private def readBody (k : Nat) (P : PrimeSpace) : Tag → Reader Request
  | .scopes => fun w => do
    let (ts, tail) ← readScopes P k w
    pure (.scopeRows P ts, tail)
  | .select => fun w => do
    let (a, tail) ← readSelect P w
    pure (.select P a.1 a.2, tail)
  | .masks => fun w => do
    let (a, tail) ← readMasks P w
    pure (.masks P a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2, tail)
  | .seeds => fun w => some (.seeds P, w)

private theorem readBody_sound {k : Nat} {P : PrimeSpace} {tag : Tag}
    {r : Request} {w tail : Word} (h : readBody k P tag w = some (r, tail)) :
    r.space = P ∧ requestTag r = tag ∧ r.boundedScope k ∧ w = payload r ++ tail := by
  cases tag
  case scopes =>
    change (readScopes P k w >>= fun (ts, t) =>
      some (Request.scopeRows P ts, t)) = some (r, tail) at h
    obtain ⟨⟨ts, t⟩, hts, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    exact ⟨rfl, rfl, readScopes_exact.mp hts⟩
  case select =>
    change (readSelect P w >>= fun (a, t) =>
      some (Request.select P a.1 a.2, t)) = some (r, tail) at h
    obtain ⟨⟨⟨s, x⟩, t⟩, hx, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    exact ⟨rfl, rfl, trivial, by simpa [payload, List.append_assoc] using readSelect_exact.mp hx⟩
  case masks =>
    change (readMasks P w >>= fun (a, t) =>
      some (Request.masks P a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2, t)) = some (r, tail) at h
    obtain ⟨⟨⟨n, owner, values, s, x⟩, t⟩, hx, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    exact ⟨rfl, rfl, trivial, by simpa [payload, List.append_assoc] using readMasks_exact.mp hx⟩
  case seeds =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl, trivial, rfl⟩

private theorem readBody_encode {k : Nat} (r : Request) (hr : r.boundedScope k) (tail : Word) :
    readBody k r.space (requestTag r) (payload r ++ tail) = some (r, tail) := by
  cases r
  case scopeRows P ts =>
    have h : readScopes P k (encodeList writeScopeEntry ts ++ tail) = some (ts, tail) :=
      readScopes_exact.mpr ⟨hr, rfl⟩
    simp [readBody, Request.space, requestTag, payload, h]
  case select P s x =>
    have h : readSelect P ((encodeSelected P s ++ encodeVector x) ++ tail) =
        some (⟨s, x⟩, tail) := readSelect_exact.mpr (List.append_assoc _ _ _)
    change (readSelect P ((encodeSelected P s ++ encodeVector x) ++ tail) >>= fun (a, t) =>
      some (Request.select P a.1 a.2, t)) = _
    rw [h]
    rfl
  case masks P n owner values s x =>
    have h : readMasks P ((payload (.masks P n owner values s x)) ++ tail) =
        some (⟨n, owner, values, s, x⟩, tail) :=
      readMasks_exact.mpr (by simp [payload, List.append_assoc])
    change (readMasks P (payload (.masks P n owner values s x) ++ tail) >>= fun (a, t) =>
      some (Request.masks P a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2, t)) = _
    rw [h]
    rfl
  case seeds =>
    rfl

private def readRequest (m k : Nat) : Reader Request := fun w => do
  let (tag, afterTag) ← readTag w
  let (P, body) ← readSpace m afterTag
  readBody k P tag body

private theorem readRequest_exact {m k : Nat} (hm : 3 ≤ m) {r : Request} {w tail : Word} :
    readRequest m k w = some (r, tail) ↔ r.valid m k ∧ w = r.encode ++ tail := by
  change (readTag w >>= fun (tag, a) => readSpace m a >>= fun (P, b) =>
    readBody k P tag b) = some (r, tail) ↔ _
  constructor
  · intro h
    obtain ⟨⟨tag, a⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨P, b⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl, hk, he⟩ := readBody_sound h
    obtain ⟨hp, he'⟩ := readSpace_exact.mp hb
    exact ⟨⟨⟨hm, hp⟩, hk⟩, by
      rw [readTag_exact.mp ha, he', he, encode_payload]
      simp only [List.append_assoc]⟩
  · rintro ⟨hr, rfl⟩
    let b := payload r ++ tail
    let a := encodeSpace r.space ++ b
    have ha : readTag (r.encode ++ tail) = some (requestTag r, a) := readTag_exact.mpr (by
      rw [encode_payload]
      simp [a, b, List.append_assoc])
    have hb : readSpace m a = some (r.space, b) := readSpace_exact.mpr ⟨hr.1.2, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨(requestTag r, a), ha, Option.bind_eq_some_iff.mpr
      ⟨(r.space, b), hb, readBody_encode r hr.2 tail⟩⟩

/-- Decode a complete record. A remaining suffix invalidates a record. -/
def decode (m k : Nat) (w : Word) : Option Request :=
  match readRequest m k w with
  | some (r, []) => some r
  | _ => none

theorem decode_exact {m k : Nat} (hm : 3 ≤ m) {r : Request} {w : Word} :
    decode m k w = some r ↔ r.valid m k ∧ w = r.encode := by
  have h :
      decode m k w = some r ↔ readRequest m k w = some (r, []) := by
    unfold decode
    cases readRequest m k w with
    | none => simp
    | some v =>
      obtain ⟨s, tail⟩ := v
      cases tail <;> simp
  rw [h, readRequest_exact hm, List.append_nil]

/-- A value-level reference evaluator used in the machine agreement proofs. -/
def runReference (m k : Nat) (w : Word) : Word :=
  ((decode m k w).map Request.result).getD []

theorem runReference_valid {m k : Nat} (hm : 3 ≤ m) {r : Request} (hr : r.valid m k) :
    runReference m k r.encode = r.result := by
  simp [runReference, decode_exact hm |>.mpr ⟨hr, rfl⟩]

theorem runReference_malformed {m k : Nat} (hm : 3 ≤ m) {w : Word}
    (h : ¬∃ r : Request, r.valid m k ∧ r.encode = w) : runReference m k w = [] := by
  cases he : decode m k w with
  | none => simp [runReference, he]
  | some r =>
    obtain ⟨hv, hw⟩ := (decode_exact hm).mp he
    exact False.elim (h ⟨r, hv, hw.symm⟩)


section CoordinateScans

private theorem encodeVector_flat {P : PrimeSpace} (x : P.Point) :
    encodeVector x = (MembershipQuerySpec.coordinates P).flatMap (fun c => unary (x c.1 c.2).val) := by
  simp [encodeVector, MembershipQuerySpec.coordinates, List.flatMap_assoc, List.flatMap_map]

private theorem sorted_block {P : PrimeSpace} (s : Finset P.Coordinate) (p : P.primes) :
    (blockCoordinates P s p).sort =
      (List.finRange (P.dimension p)).filter fun i => decide ((⟨p, i⟩ : P.Coordinate) ∈ s) := by
  apply (blockCoordinates P s p).sortedLT_sort.eq_of_mem_iff
    (((List.sortedLT_finRange (P.dimension p)).pairwise.sublist (List.filter_sublist)).sortedLT)
  simp [blockCoordinates]

private def ambientCoordinate {P : PrimeSpace} (s : Finset P.Coordinate) :
    (projectionSpace P s).Coordinate → P.Coordinate :=
  fun c => ⟨c.1, (selectIndex P s c.1 c.2).val⟩

private theorem ambientCoordinate_sort {P : PrimeSpace} (s : Finset P.Coordinate) :
    (MembershipQuerySpec.coordinates (projectionSpace P s)).map (ambientCoordinate s) =
      (MembershipQuerySpec.coordinates P).filter fun c => decide (c ∈ s) := by
  simp only [MembershipQuerySpec.coordinates, List.map_flatMap, List.filter_flatMap]
  apply List.flatMap_congr
  intro p _
  rw [List.map_map, List.filter_map]
  change ((List.finRange (blockCoordinates P s p).card).map fun i =>
     (⟨p, (blockCoordinates P s p).orderEmbOfFin rfl i⟩ : P.Coordinate)) =
     ((List.finRange (P.dimension p)).filter fun i =>
       decide ((⟨p, i⟩ : P.Coordinate) ∈ s)).map (fun i => ⟨p, i⟩)
  rw [← sorted_block s p, ← Finset.listMap_orderEmbOfFin_finRange _ rfl, List.map_map]
  rfl

/-- Project the encoded scalar records by a stable filter in the ambient order. -/
theorem encodeProject_eq_filter {P : PrimeSpace} (s : Finset P.Coordinate) (x : P.Point) :
    encodeVector (project s x) =
      ((MembershipQuerySpec.coordinates P).filter fun c => decide (c ∈ s)).flatMap
        (fun c => unary (x c.1 c.2).val) := by
  rw [← ambientCoordinate_sort, List.flatMap_map, encodeVector_flat]
  rfl

end CoordinateScans


namespace SeedWriter

/-- The encoding of one unit vector, with the dimensions strictly before
and strictly after its nonzero coordinate. -/
def unitWord (left right : Nat) : Word :=
  List.replicate left false ++ [true, false] ++ List.replicate right false

/-- The first `left` unit rows, each having `left + right` scalar positions. -/
def unitRows : Nat → Nat → Word
  | 0, _ => []
  | a + 1, b => unitRows a (b + 1) ++ unitWord a b

/-- A success bit, followed by the count, zero row, and sorted unit rows. -/
def seedWord (d : Nat) : Word :=
  true :: (unary (d + 1) ++ List.replicate d false ++ unitRows d 0)

private inductive Stack
  | left | right | scratch | output
  deriving DecidableEq

private inductive Phase
  | choose | emitRight | restoreRight | emitLeft | restoreLeft | emitZero | count
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.left, .right, .scratch, .output}, by intro k; cases k <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.choose, .emitRight, .restoreRight, .emitLeft, .restoreLeft, .emitZero, .count},
    by intro p; cases p <;> simp⟩

private abbrev Stmt := Turing.TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)
private abbrev Cfg := Turing.TM2.Cfg (fun _ : Stack => Bool) Phase (Option Bool)

open Turing.TM2.Stmt

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def write (k : Stack) (b : Bool) (next : Stmt) : Stmt := push k (fun _ => b) next
private def take (k : Stack) (yes no : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome yes no)

private def seedProgram : Phase → Stmt
  | .choose => take .left (jump .emitRight) (jump .emitZero)
  | .emitRight =>
    take .right (write .scratch false (write .output false (jump .emitRight)))
      (jump .restoreRight)
  | .restoreRight =>
    take .scratch (write .right false (jump .restoreRight))
      (write .output false (write .output true (write .right false (jump .emitLeft))))
  | .emitLeft =>
    take .left (write .scratch false (write .output false (jump .emitLeft)))
      (jump .restoreLeft)
  | .restoreLeft =>
    take .scratch (write .left false (jump .restoreLeft)) (jump .choose)
  | .emitZero =>
    take .right (write .scratch false (write .output false (jump .emitZero)))
      (write .output false (write .output true (jump .count)))
  | .count =>
    take .scratch (write .output true (jump .count))
      (write .output true (load (fun _ => none) halt))

private abbrev seedMachine : Turing.FinTM2 where
  K := Stack
  k₀ := .left
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .choose
  σ := Option Bool
  initialState := none
  m := seedProgram

private def stackContents (a b t out : Word) : Stack → Word
  | .left => a
  | .right => b
  | .scratch => t
  | .output => out

@[simp] private theorem update_left (a b t o w : Word) :
    Function.update (stackContents a b t o) Stack.left w = stackContents w b t o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_right (a b t o w : Word) :
    Function.update (stackContents a b t o) Stack.right w = stackContents a w t o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_scratch (a b t o w : Word) :
    Function.update (stackContents a b t o) Stack.scratch w = stackContents a b w o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (a b t o w : Word) :
    Function.update (stackContents a b t o) Stack.output w = stackContents a b t w := by
  funext k
  cases k <;> rfl

@[simp] private theorem contents_left (a b t o : Word) : stackContents a b t o .left = a := rfl
@[simp] private theorem contents_right (a b t o : Word) : stackContents a b t o .right = b := rfl
@[simp] private theorem contents_scratch (a b t o : Word) : stackContents a b t o .scratch = t := rfl
@[simp] private theorem contents_output (a b t o : Word) : stackContents a b t o .output = o := rfl

private def counters (a b t : Nat) (out : Word) : Stack → Word :=
  stackContents (List.replicate a false) (List.replicate b false) (List.replicate t false) out

private def config (p : Option Phase) (a b t : Nat) (out : Word) : Cfg :=
  ⟨p, none, counters a b t out⟩

private abbrev step := Turing.TM2.step seedProgram

private abbrev Runs (x y : Cfg) (t : Nat) : Prop :=
  Nonempty (StateTransition.EvalsToInTime step x (some y) t)

private theorem one {x y : Cfg} (h : step x = some y) : Runs x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem compose {a b c : Cfg} {m n : Nat}
    (h : Runs a b m) (h' : Runs b c n) : Runs a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans step _ _ _ _ _ h h'⟩

private theorem weaken {a b : Cfg} {m n : Nat} (h : Runs a b m) (hmn : m ≤ n) :
    Runs a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩⟩

private theorem next {a b c : Cfg} {n m : Nat} (h : step a = some b) (hr : Runs b c n)
    (hb : 1 + n ≤ m) : Runs a c m :=
  weaken (compose (one h) hr) hb

local macro "seed_step" : tactic =>
  `(tactic| simp [step, config, seedProgram, take, jump, write, counters, List.replicate_succ])

private theorem emitRight_run (a b t : Nat) (out : Word) :
    Runs (config (some .emitRight) a b t out)
      (config (some .restoreRight) a 0 (b + t) (List.replicate b false ++ out)) (b + 1) := by
  induction b generalizing t out with
  | zero =>
    simp only [Nat.zero_add, List.replicate_zero, List.nil_append]
    exact one (by seed_step)
  | succ b ih =>
    apply next (b := config (some .emitRight) a b (t + 1) (false :: out))
    · seed_step
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.replicate_succ',
        List.append_assoc] using ih (t + 1) (false :: out)
    · omega

private theorem restoreRight_run (a b t : Nat) (out : Word) :
    Runs (config (some .restoreRight) a b t out)
      (config (some .emitLeft) a (t + b + 1) 0 ([true, false] ++ out)) (t + 1) := by
  induction t generalizing b with
  | zero =>
    simp only [Nat.zero_add]
    exact one (by seed_step)
  | succ t ih =>
    apply next (b := config (some .restoreRight) a (b + 1) t out)
    · seed_step
    · convert ih (b + 1) using 2
      omega
    · omega

private theorem emitLeft_run (a b t : Nat) (out : Word) :
    Runs (config (some .emitLeft) a b t out)
      (config (some .restoreLeft) 0 b (a + t) (List.replicate a false ++ out)) (a + 1) := by
  induction a generalizing t out with
  | zero =>
    simp only [Nat.zero_add, List.replicate_zero, List.nil_append]
    exact one (by seed_step)
  | succ a ih =>
    apply next (b := config (some .emitLeft) a b (t + 1) (false :: out))
    · seed_step
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.replicate_succ',
        List.append_assoc] using ih (t + 1) (false :: out)
    · omega

private theorem restoreLeft_run (a b t : Nat) (out : Word) :
    Runs (config (some .restoreLeft) a b t out)
      (config (some .choose) (t + a) b 0 out) (t + 1) := by
  induction t generalizing a with
  | zero =>
    simp only [Nat.zero_add]
    exact one (by seed_step)
  | succ t ih =>
    apply next (b := config (some .restoreLeft) (a + 1) b t out)
    · seed_step
    · convert ih (a + 1) using 2
      omega
    · omega

private theorem emitZero_run (b t : Nat) (out : Word) :
    Runs (config (some .emitZero) 0 b t out)
      (config (some .count) 0 0 (b + t) ([true, false] ++ List.replicate b false ++ out)) (b + 1) := by
  induction b generalizing t out with
  | zero =>
    simp only [Nat.zero_add, List.replicate_zero, List.append_nil]
    exact one (by seed_step)
  | succ b ih =>
    apply next (b := config (some .emitZero) 0 b (t + 1) (false :: out))
    · seed_step
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.replicate_succ',
        List.append_assoc] using ih (t + 1) (false :: out)
    · omega

private theorem count_run (t : Nat) (out : Word) :
    Runs (config (some .count) 0 0 t out)
      (config none 0 0 0 (true :: (List.replicate t true ++ out))) (t + 1) := by
  induction t generalizing out with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    exact one (by seed_step)
  | succ t ih =>
    apply next (b := config (some .count) 0 0 t (true :: out))
    · seed_step
    · simpa [List.replicate_succ', List.append_assoc] using ih (true :: out)
    · omega

private theorem writeUnit_run (a b : Nat) (out : Word) :
    Runs (config (some .choose) (a + 1) b 0 out)
      (config (some .choose) a (b + 1) 0 (unitWord a b ++ out)) (2 * a + 2 * b + 5) := by
  have h₁ : Runs (config (some .choose) (a + 1) b 0 out)
      (config (some .emitRight) a b 0 out) 1 := one (by seed_step)
  let right := List.replicate b false ++ out
  have h₂ := compose h₁ (emitRight_run a b 0 out)
  have h₃ := compose (by simpa [right] using h₂) (restoreRight_run a 0 b right)
  let unit := [true, false] ++ right
  have h₄ := compose (by simpa [unit] using h₃) (emitLeft_run a (b + 1) 0 unit)
  have h₅ := compose (by simpa using h₄)
    (restoreLeft_run 0 (b + 1) a (List.replicate a false ++ unit))
  apply weaken
  · simpa [unitWord, unit, right, List.append_assoc] using h₅
  · omega

private theorem finish_run (d : Nat) (out : Word) :
    Runs (config (some .choose) 0 d 0 out)
      (config none 0 0 0 (true :: (unary (d + 1) ++ List.replicate d false ++ out))) (2 * d + 3) := by
  have h₁ : Runs (config (some .choose) 0 d 0 out)
      (config (some .emitZero) 0 d 0 out) 1 := one (by seed_step)
  have h₂ := compose h₁ (emitZero_run d 0 out)
  have h₃ := compose (by simpa using h₂)
    (count_run d ([true, false] ++ List.replicate d false ++ out))
  apply weaken
  · simpa [unary, List.replicate_succ', List.append_assoc] using h₃
  · omega

private theorem writeRows_run (a b : Nat) (out : Word) :
    Runs (config (some .choose) a b 0 out)
      (config none 0 0 0 (true :: (unary (a + b + 1) ++
        List.replicate (a + b) false ++ unitRows a b ++ out)))
      ((a + 1) * (2 * (a + b) + 4)) := by
  induction a generalizing b out with
  | zero =>
    apply weaken (by simpa [unitRows, List.append_assoc] using finish_run b out)
    simp
  | succ a ih =>
    have h := compose (writeUnit_run a b out) (ih (b + 1) (unitWord a b ++ out))
    rw [show a + (b + 1) = a + 1 + b by omega] at h
    apply weaken
    · simpa [unitRows, List.append_assoc] using h
    · simp only [Nat.add_mul]
      omega

private theorem seed_init (d : Nat) :
    Turing.initList seedMachine (List.replicate d false) = config (some .choose) d 0 0 [] := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem seed_halt (w : Word) :
    Turing.haltList seedMachine w = config none 0 0 0 w := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

/-- Charging every stack transition, the output writer takes quadratic time
in the tally of scalar coordinates. The machine starts with only that tally. -/
theorem seedWord_polyTime :
    TimeModelSpec.polyTime (fun d : Nat => List.replicate d false) id seedWord := by
  let X : Polynomial Nat := Polynomial.X
  let bound := (X + 1) * (2 * X + 4)
  let tm : Turing.TM2ComputableInPolyTime (fun d : Nat => List.replicate d false) id seedWord := {
    tm := seedMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := bound
    outputsFun := fun d => by
      change StateTransition.EvalsToInTime seedMachine.step
        (Turing.initList seedMachine ((List.replicate d false).map id))
        (some (Turing.haltList seedMachine ((seedWord d).map id)))
        (bound.eval ((List.replicate d false).length))
      simp only [List.map_id_fun, id_eq, List.length_replicate]
      rw [seed_init, seed_halt]
      apply Classical.choice
      change Runs (config (some .choose) d 0 0 []) (config none 0 0 0 (seedWord d)) (bound.eval d)
      simpa [seedWord, X, bound] using writeRows_run d 0 []
  }
  exact ⟨tm, ⟨fun _ => inferInstanceAs (Fintype Bool)⟩⟩

end SeedWriter


section SeedEncoding

open SeedWriter

private theorem encodeZero {P : PrimeSpace} :
    encodeVector (0 : P.Point) = List.replicate (MembershipQuerySpec.coordinates P).length false := by
  simp only [encodeVector_flat, Pi.zero_apply, ZMod.val_zero]
  change (MembershipQuerySpec.coordinates P).flatMap (fun _ => [false]) = _
  exact (List.flatMap_pure_eq_map (fun _ => false) _).trans List.map_const' 

private theorem unitValue {P : PrimeSpace} (c a : P.Coordinate) :
    (unit P c a.1 a.2).val = if a = c then 1 else 0 := by
  obtain ⟨p, i⟩ := c
  obtain ⟨q, j⟩ := a
  by_cases h : q = p
  · subst q
    have hp : p.val ≠ 1 := (P.isPrime p.val p.property).ne_one
    by_cases hij : j = i <;> simp [unit, hij, ZMod.val_one'' hp]
  · have hn : (⟨q, j⟩ : P.Coordinate) ≠ ⟨p, i⟩ := fun he => h (congrArg Sigma.fst he)
    rw [ite_eq_right hn]
    let w : P.Point := Pi.single p (Pi.single i 1)
    change (w q j).val = 0
    have hz : w q = 0 := Pi.single_eq_of_ne (M := P.Block) h _
    simp [hz]

private theorem encodeUnit {P : PrimeSpace} (c : P.Coordinate) :
    encodeVector (unit P c) = (MembershipQuerySpec.coordinates P).flatMap
      (fun a => if a = c then [true, false] else [false]) := by
  rw [encodeVector_flat]
  apply List.flatMap_congr
  intro a _
  rw [unitValue]
  by_cases h : a = c <;> simp [h, unary]

private theorem unitAt {α : Type} [DecidableEq α] (xs : List α) (hn : xs.Nodup)
    (i : Fin xs.length) :
    xs.flatMap (fun a => if a = xs[i.val] then [true, false] else [false]) =
      unitWord i.val (xs.length - (i.val + 1)) := by
  induction xs with
  | nil => exact i.elim0
  | cons a xs ih =>
    have hd := List.nodup_cons.mp hn
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.getElem_cons_zero, List.flatMap_cons, ite_true,
        unitWord, List.replicate_zero, List.nil_append, List.length_cons,
        Nat.add_sub_cancel]
      congr 1
      have he : xs.flatMap (fun b => if b = a then [true, false] else [false]) =
          xs.flatMap (fun _ => [false]) := by
        apply List.flatMap_congr
        intro b hb
        simp [show b ≠ a from fun h => hd.1 (h ▸ hb)]
      exact he.trans ((List.flatMap_pure_eq_map (fun _ => false) _).trans List.map_const')
    | succ i =>
      have he : a ≠ xs[i.val] := fun h => hd.1 (h ▸ List.getElem_mem _)
      simp only [Fin.val_succ, List.getElem_cons_succ, List.flatMap_cons, ite_eq_right he,
        ih hd.2 i, unitWord, List.replicate_succ, List.cons_append, List.nil_append,
        List.length_cons]
      rw [show xs.length + 1 - (i.val + 1 + 1) = xs.length - (i.val + 1) by omega]

private theorem unitRows_flatMap (a b : Nat) :
    unitRows a b = (List.finRange a).flatMap fun i => unitWord i.val (a + b - (i.val + 1)) := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    rw [unitRows, ih (b + 1), List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    simp only [List.flatMap_singleton, Fin.val_castSucc, Fin.val_last]
    have h : a + (b + 1) = a + 1 + b := by omega
    rw [h, show a + 1 + b - (a + 1) = b by omega]

/-- The seed writer uses the same zero/unit order as the shared query program. -/
theorem seedsResult (P : PrimeSpace) :
    (Request.seeds P).result = seedWord (MembershipQuerySpec.coordinates P).length := by
  let cs := MembershipQuerySpec.coordinates P
  change (true :: encodeList (fun x => encodeVector x) (0 :: cs.map (unit P))) = _
  simp only [seedWord, encodeList, List.length_cons, List.length_map, List.flatMap_cons,
    encodeZero, List.flatMap_map, List.append_assoc, List.cons.injEq, true_and]
  congr 2
  change cs.flatMap (fun c => encodeVector (unit P c)) = unitRows cs.length 0
  rw [unitRows_flatMap, Nat.add_zero]
  conv_lhs => rw [← List.map_getElem_finRange cs, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [encodeUnit]
  exact unitAt cs (coordinates_nodup P) i

end SeedEncoding

namespace StackProgram

/-- Basic constant-time actions. A move preserves the top bit and reverses
the direction of a stream when repeated. -/
private inductive Action (K : Type)
  | skip | push (stack : K) (bit : Bool) | pop (stack : K)
  | move (source dest : K)

private inductive Code (K : Type)
  | action (a : Action K)
  | seq (a b : Code K)
  | test (k : K) (accept : Option Bool → Bool) (yes no : Code K)
  | loop (k : K) (accept : Option Bool → Bool) (body : Code K)

variable {K : Type} [DecidableEq K]

private abbrev Store (K : Type) := K → Word
private abbrev Stmt (K Λ : Type) := Turing.TM2.Stmt (fun _ : K => Bool) Λ (Option Bool)
private abbrev Config (K Λ : Type) := Turing.TM2.Cfg (fun _ : K => Bool) Λ (Option Bool)

open Turing.TM2.Stmt

private def Action.perform : Action K → Store K → Store K
  | .skip, s => s
  | .push k b, s => Function.update s k (b :: s k)
  | .pop k, s => Function.update s k (s k).tail
  | .move k j, s =>
    match s k with
    | [] => s
    | b :: rest =>
      let next := Function.update s k rest
      Function.update next j (b :: next j)

private def jump {Λ : Type} (dest : Λ) : Stmt K Λ :=
  load (fun _ => none) (goto fun _ => dest)

private def Action.compile {Λ : Type} (dest : Λ) : Action K → Stmt K Λ
  | .skip => jump dest
  | .push k b => Turing.TM2.Stmt.push k (fun _ => b) (jump dest)
  | .pop k => Turing.TM2.Stmt.pop k (fun _ _ => none) (jump dest)
  | .move k j => Turing.TM2.Stmt.pop k (fun _ b => b)
    (branch Option.isSome (Turing.TM2.Stmt.push j (fun b => b.getD false) (jump dest)) (jump dest))

private def atLabel {Λ : Type} (l : Λ) (s : Store K) : Config K Λ := ⟨some l, none, s⟩

private theorem Action.compile_perform {Λ : Type} (dest : Λ) (a : Action K) (s : Store K) :
    Turing.TM2.stepAux (a.compile dest) none s = atLabel dest (a.perform s) := by
  cases a with
  | skip | push | pop => rfl
  | move k j =>
    cases h : s k with
    | nil =>
      have he : Function.update s k [] = s := by rw [← h, Function.update_eq_self]
      simp [Action.compile, Action.perform, atLabel, h, he, jump]
    | cons b tail => simp [Action.compile, Action.perform, atLabel, h, jump]

private def Code.Label : Code K → Type
  | .action _ => Unit
  | .seq a b => a.Label ⊕ b.Label
  | .test _ _ a b => Option (a.Label ⊕ b.Label)
  | .loop _ _ body => Option body.Label

@[instance_reducible] private def Code.finiteLabels : (c : Code K) → Fintype c.Label
  | .action _ => inferInstanceAs (Fintype Unit)
  | .seq a b =>
    letI := a.finiteLabels
    letI := b.finiteLabels
    inferInstanceAs (Fintype (a.Label ⊕ b.Label))
  | .test _ _ a b =>
    letI := a.finiteLabels
    letI := b.finiteLabels
    inferInstanceAs (Fintype (Option (a.Label ⊕ b.Label)))
  | .loop _ _ body =>
    letI := body.finiteLabels
    inferInstanceAs (Fintype (Option body.Label))

private def Code.entry : (c : Code K) → c.Label
  | .action _ => ()
  | .seq a _ => Sum.inl a.entry
  | .test .. | .loop .. => none

private def Code.instruction {Λ : Type} :
    (c : Code K) → (c.Label → Λ) → Λ → c.Label → Stmt K Λ
  | .action a, _, done, _ => a.compile done
  | .seq a b, loc, _, .inl l =>
    a.instruction (loc ∘ Sum.inl) (loc (.inr b.entry)) l
  | .seq _ b, loc, done, .inr l =>
    b.instruction (loc ∘ Sum.inr) done l
  | .test k f a b, loc, _, none =>
    peek k (fun _ bit => bit)
      (branch f (jump (loc (some (.inl a.entry)))) (jump (loc (some (.inr b.entry)))))
  | .test _ _ a _, loc, done, some (.inl l) =>
    a.instruction (fun i => loc (some (.inl i))) done l
  | .test _ _ _ b, loc, done, some (.inr l) =>
    b.instruction (fun i => loc (some (.inr i))) done l
  | .loop k f body, loc, done, none =>
    peek k (fun _ bit => bit) (branch f (jump (loc (some body.entry))) (jump done))
  | .loop _ _ body, loc, _, some l =>
    body.instruction (loc ∘ some) (loc none) l

/-- Store semantics with the exact number of compiled transitions before
the continuation label is reached. Each test, including a loop exit, costs
one transition. -/
private inductive Code.Runs : Code K → Store K → Store K → Nat → Prop
  | action (a : Action K) (s : Store K) : Runs (.action a) s (a.perform s) 1
  | seq {a b : Code K} {s t u : Store K} {m n : Nat} :
    Runs a s t m → Runs b t u n → Runs (.seq a b) s u (m + n)
  | yes {k : K} {f : Option Bool → Bool} {a b : Code K} {s t : Store K} {n : Nat} :
    f (s k).head? = true → Runs a s t n → Runs (.test k f a b) s t (1 + n)
  | no {k : K} {f : Option Bool → Bool} {a b : Code K} {s t : Store K} {n : Nat} :
    f (s k).head? = false → Runs b s t n → Runs (.test k f a b) s t (1 + n)
  | stop {k : K} {f : Option Bool → Bool} {body : Code K} {s : Store K} :
    f (s k).head? = false → Runs (.loop k f body) s s 1
  | again {k : K} {f : Option Bool → Bool} {body : Code K} {s t u : Store K} {m n : Nat} :
    f (s k).head? = true → Runs body s t m → Runs (.loop k f body) t u n →
      Runs (.loop k f body) s u (1 + m + n)

private abbrev Reaches {Λ : Type} (program : Λ → Stmt K Λ) (x y : Config K Λ) (n : Nat) :=
  Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step program) x (some y) n)

private theorem reaches_one {Λ : Type} {program : Λ → Stmt K Λ} {x y : Config K Λ}
    (h : Turing.TM2.step program x = some y) : Reaches program x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem reaches_seq {Λ : Type} {program : Λ → Stmt K Λ} {x y z : Config K Λ}
    {m n : Nat} (h : Reaches program x y m) (j : Reaches program y z n) :
    Reaches program x z (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨j⟩ := j
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans (Turing.TM2.step program) _ _ _ _ _ h j⟩

private theorem Code.Runs.sound {Λ : Type} {c : Code K} {s t : Store K} {n : Nat}
    (h : c.Runs s t n) (program : Λ → Stmt K Λ) (loc : c.Label → Λ) (done : Λ)
    (cover : ∀ l, program (loc l) = c.instruction loc done l) :
    Reaches program (atLabel (loc c.entry) s) (atLabel done t) n := by
  induction h generalizing done with
  | action a s =>
    apply reaches_one
    simp only [atLabel, Turing.TM2.step, cover, Code.instruction]
    rw [Action.compile_perform]
    rfl
  | @seq a b s t u m n h₁ h₂ ih₁ ih₂ =>
    exact reaches_seq
      (ih₁ (loc ∘ Sum.inl) (loc (.inr b.entry)) (fun l => cover (.inl l)))
      (ih₂ (loc ∘ Sum.inr) done (fun l => cover (.inr l)))
  | @yes k f a b s t n he hr ih =>
    apply reaches_seq _ (ih (fun l => loc (some (.inl l))) done (fun l => cover (some (.inl l))))
    apply reaches_one
    simp [atLabel, Code.entry, Code.instruction, cover none, he, jump]
  | @no k f a b s t n he hr ih =>
    apply reaches_seq _ (ih (fun l => loc (some (.inr l))) done (fun l => cover (some (.inr l))))
    apply reaches_one
    simp [atLabel, Code.entry, Code.instruction, cover none, he, jump]
  | stop he =>
    apply reaches_one
    simp [atLabel, Code.entry, Code.instruction, cover none, he, jump]
  | @again k f body s t u m n he hb hr ihb ihr =>
    have hh := ihb (loc ∘ some) (loc none) (fun l => cover (some l))
    refine reaches_seq (reaches_seq ?_ hh) (ihr loc done cover)
    apply reaches_one
    simp [atLabel, Code.entry, Code.instruction, cover none, he, jump]
    rfl

private def Code.wholeProgram (c : Code K) : Option c.Label → Stmt K (Option c.Label)
  | none => halt
  | some l => c.instruction some none l

private def Code.machine [Fintype K] (c : Code K) (input output : K) : Turing.FinTM2 :=
  letI := c.finiteLabels
  { K := K
    k₀ := input
    k₁ := output
    Γ _ := Bool
    Λ := Option c.Label
    main := some c.entry
    σ := Option Bool
    initialState := none
    m := c.wholeProgram }

private def only (k : K) (w : Word) : Store K := fun j => if j = k then w else []

private theorem machine_init [Fintype K] (c : Code K) (input output : K) (w : Word) :
    Turing.initList (c.machine input output) w = atLabel (some c.entry) (only input w) := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1

private theorem machine_halt [Fintype K] (c : Code K) (input output : K) (w : Word) :
    Turing.haltList (c.machine input output) w =
      (⟨none, none, only output w⟩ : Config K (Option c.Label)) := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1

/-- Turn stack runs with a uniform length bound into the required finite
alphabet, canonical halting TM2 certificate. -/
private theorem Code.polyTime [Fintype K] {α β : Type} (c : Code K) (input output : K)
    (encoded : α → Word) (result : β → Word) (f : α → β) (bound : Polynomial Nat)
    (runs : ∀ a, ∃ n, n + 1 ≤ bound.eval (encoded a).length ∧
      c.Runs (only input (encoded a)) (only output (result (f a))) n) :
    TimeModelSpec.polyTime encoded result f := by
  let tm : Turing.TM2ComputableInPolyTime encoded result f := {
    tm := c.machine input output
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := bound
    outputsFun := fun a => by
      change Turing.TM2OutputsInTime (c.machine input output) ((encoded a).map id)
        (some ((result (f a)).map id)) (bound.eval (encoded a).length)
      simp only [List.map_id_fun]
      exact Classical.choice (by
        obtain ⟨n, hbound, hrun⟩ := runs a
        have hs := hrun.sound c.wholeProgram some none (fun _ => rfl)
        have hl : Reaches c.wholeProgram (atLabel none (only output (result (f a))))
            ⟨none, none, only output (result (f a))⟩ 1 := reaches_one rfl
        obtain ⟨h⟩ := reaches_seq hs hl
        unfold Turing.TM2OutputsInTime
        simp only [Option.map_some]
        exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hbound⟩⟩)
  }
  have hf : Nonempty (∀ k, Fintype ((c.machine input output).Γ k)) := by
    change Nonempty (K → Fintype Bool)
    exact ⟨fun _ => inferInstance⟩
  exact ⟨tm, hf⟩


/-- Move the true prefix from the input stack to a unary tally. -/
private def scanOnes (input tally : K) : Code K :=
  .loop input (· == some true) (.action (.move input tally))

private theorem scanOnes_run (input tally : K) (hne : input ≠ tally)
    (s : Store K) (n : Nat) (tail : Word) (hstop : tail.head? ≠ some true) :
    (scanOnes input tally).Runs (Function.update s input (List.replicate n true ++ tail))
      (Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally))
      (2 * n + 1) := by
  induction n generalizing s with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add]
    have he : Function.update (Function.update s input tail) tally (s tally) =
        Function.update s input tail := by
      apply Function.update_eq_self_iff.mpr
      simp [Function.update_of_ne hne.symm]
    rw [he]
    apply Code.Runs.stop
    simp [hstop]
  | succ n ih =>
    let w := List.replicate n true ++ tail
    let u := Function.update s tally (true :: s tally)
    have hstep : (Action.move input tally).perform (Function.update s input
        (List.replicate (n + 1) true ++ tail)) = Function.update u input w := by
      simp only [Action.perform, Function.update_self, List.replicate_succ,
        List.cons_append, Function.update_idem]
      simp only [Function.update_of_ne hne.symm]
      rw [Function.update_comm hne]
    have hfirst := Code.Runs.action (Action.move input tally)
      (Function.update s input (List.replicate (n + 1) true ++ tail))
    rw [hstep] at hfirst
    have hnext := ih u
    have hout :
        Function.update (Function.update u input tail) tally (List.replicate n true ++ u tally) =
          Function.update (Function.update s input tail) tally
            (List.replicate (n + 1) true ++ s tally) := by
      funext j
      by_cases hj : j = tally
      · subst j
        simp [u, List.replicate_succ', List.append_assoc]
      · by_cases hi : j = input
        · subst j
          simp [u, Function.update_of_ne hne]
        · simp [u, Function.update_of_ne hj, Function.update_of_ne hi]
    rw [hout] at hnext
    have h := Code.Runs.again (k := input) (f := (· == some true)) (by
      simp [List.replicate_succ]) hfirst hnext
    have ht : 1 + 1 + (2 * n + 1) = 2 * (n + 1) + 1 := by omega
    rw [ht] at h
    exact h

private def readUnaryCode (input tally status : K) : Code K :=
  .seq (scanOnes input tally)
    (.test input Option.isSome
      (.seq (.action (.pop input)) (.action (.push status true)))
      (.action (.push status false)))

private theorem readUnaryCode_some (input tally status : K) (hit : input ≠ tally)
    (his : input ≠ status) (hts : tally ≠ status)
    (s : Store K) (n : Nat) (tail : Word) :
    (readUnaryCode input tally status).Runs (Function.update s input (unary n ++ tail))
      (Function.update (Function.update (Function.update s input tail) tally
        (List.replicate n true ++ s tally)) status (true :: s status))
      (2 * n + 4) := by
  let u := Function.update (Function.update s input (false :: tail)) tally
    (List.replicate n true ++ s tally)
  have hs := scanOnes_run input tally hit s n (false :: tail) (by simp)
  have he : Function.update u input ((u input).tail) =
      Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally) := by
    dsimp [u]
    rw [Function.update_of_ne hit, Function.update_self, List.tail_cons,
      Function.update_comm hit.symm, Function.update_idem, Function.update_comm hit]
  have hp : (Action.pop input).perform u =
      Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally) := he
  have hpop := Code.Runs.action (Action.pop input) u
  rw [hp] at hpop
  have hpush := Code.Runs.action (Action.push status true)
    (Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally))
  simp only [Action.perform, Function.update_of_ne hts.symm, Function.update_of_ne his.symm] at hpush
  have ht : (u input).head?.isSome = true := by simp [u, Function.update_of_ne hit]
  have hr := Code.Runs.seq hs (Code.Runs.yes (b := .action (.push status false))
    ht (Code.Runs.seq hpop hpush))
  simpa [readUnaryCode, unary, List.append_assoc, Nat.add_assoc, u] using hr

private theorem readUnaryCode_none (input tally status : K) (hit : input ≠ tally)
    (his : input ≠ status) (hts : tally ≠ status)
    (s : Store K) (n : Nat) :
    (readUnaryCode input tally status).Runs (Function.update s input (List.replicate n true))
      (Function.update (Function.update (Function.update s input []) tally
        (List.replicate n true ++ s tally)) status (false :: s status))
      (2 * n + 3) := by
  let u := Function.update (Function.update s input []) tally (List.replicate n true ++ s tally)
  have hs := scanOnes_run input tally hit s n [] (by simp)
  have ht : (u input).head?.isSome = false := by simp [u, Function.update_of_ne hit]
  have hpush := Code.Runs.action (Action.push status false) u
  simp only [Action.perform, u, Function.update_of_ne hts.symm, Function.update_of_ne his.symm] at hpush
  have hr := Code.Runs.seq hs (Code.Runs.no
    (a := .seq (.action (.pop input)) (.action (.push status true))) ht hpush)
  simpa [readUnaryCode, Nat.add_assoc, u] using hr

/-- Remove all bits from one stack. -/
private def clearStack (k : K) : Code K :=
  .loop k Option.isSome (.action (.pop k))

private theorem clearStack_run (k : K) (s : Store K) :
    (clearStack k).Runs s (Function.update s k []) (2 * (s k).length + 1) := by
  have run (w : Word) (s : Store K) :
      (clearStack k).Runs (Function.update s k w) (Function.update s k [])
        (2 * w.length + 1) := by
    induction w with
    | nil =>
      simpa [clearStack] using (Code.Runs.stop (body := .action (.pop k))
        (k := k) (f := Option.isSome) (s := Function.update s k []) (by simp))
    | cons b w ih =>
      have hpop := Code.Runs.action (.pop k) (Function.update s k (b :: w))
      simp only [Action.perform, Function.update_self, List.tail_cons, Function.update_idem] at hpop
      have hr := Code.Runs.again (k := k) (f := Option.isSome) (by simp) hpop ih
      convert hr using 1 <;> first | rfl | (simp [List.length_cons] <;> omega) | omega
  simpa using run (s k) s

/-- Transfer a stack onto another one, reversing the transferred prefix. -/
private def moveStack (source dest : K) : Code K :=
  .loop source Option.isSome (.action (.move source dest))

private theorem moveStack_run (source dest : K) (hne : source ≠ dest) (s : Store K) :
    (moveStack source dest).Runs s
      (Function.update (Function.update s source []) dest ((s source).reverse ++ s dest))
      (2 * (s source).length + 1) := by
  have run (w : Word) (s : Store K) :
      (moveStack source dest).Runs (Function.update s source w)
        (Function.update (Function.update s source []) dest (w.reverse ++ s dest))
        (2 * w.length + 1) := by
    induction w generalizing s with
    | nil =>
      have hs : Function.update (Function.update s source []) dest ([] ++ s dest) =
          Function.update s source [] := by
        rw [List.nil_append, ← Function.update_of_ne hne.symm _ s, Function.update_eq_self]
      simp only [List.reverse_nil, hs, List.length_nil, Nat.mul_zero, Nat.zero_add]
      exact Code.Runs.stop (by simp)
    | cons b w ih =>
      let t := Function.update s dest (b :: s dest)
      have hmove := Code.Runs.action (.move source dest) (Function.update s source (b :: w))
      simp only [Action.perform, Function.update_self, Function.update_idem,
        Function.update_of_ne hne.symm] at hmove
      rw [Function.update_comm hne] at hmove
      have ho : Function.update (Function.update t source []) dest (w.reverse ++ t dest) =
          Function.update (Function.update s source []) dest ((b :: w).reverse ++ s dest) := by
        have htd : t dest = b :: s dest := by simp [t]
        rw [htd, List.reverse_cons, List.append_assoc]
        simp only [List.singleton_append, t]
        rw [Function.update_comm hne.symm _ [] s, Function.update_idem]
      have hr := Code.Runs.again (k := source) (f := Option.isSome) (by simp) hmove (ih t)
      rw [ho] at hr
      convert hr using 1 <;> first | rfl | (simp [List.length_cons] <;> omega) | omega
  have hr := run (s source) s
  rw [Function.update_eq_self] at hr
  exact hr

/-- Copy the source prefix to two distinct stacks in reverse order and clear
the source. This is also the second pass of an order-preserving copy. -/
private def duplicateStack (source left right : K) : Code K :=
  .loop source Option.isSome
    (.seq (.test source (· == some true) (.action (.push left true))
      (.action (.push left false))) (.action (.move source right)))

private theorem duplicateStack_run (source left right : K)
    (hsl : source ≠ left) (hsr : source ≠ right) (hlr : left ≠ right) (s : Store K) :
    (duplicateStack source left right).Runs s
      (Function.update (Function.update (Function.update s source []) left
        ((s source).reverse ++ s left)) right ((s source).reverse ++ s right))
      (4 * (s source).length + 1) := by
  have run (w : Word) (s : Store K) :
      (duplicateStack source left right).Runs (Function.update s source w)
        (Function.update (Function.update (Function.update s source []) left
          (w.reverse ++ s left)) right (w.reverse ++ s right))
        (4 * w.length + 1) := by
    induction w generalizing s with
    | nil =>
      have hleft : Function.update s source [] left = s left := Function.update_of_ne hsl.symm _ _
      have hright : Function.update s source [] right = s right := Function.update_of_ne hsr.symm _ _
      simp only [List.reverse_nil, List.nil_append, ← hleft, ← hright, Function.update_eq_self,
        List.length_nil, Nat.mul_zero, Nat.zero_add]
      exact Code.Runs.stop (by simp)
    | cons b w ih =>
      let t := Function.update (Function.update s left (b :: s left)) right (b :: s right)
      let u := Function.update s source (b :: w)
      let v := Function.update u left (b :: s left)
      have hp : (Code.test source (· == some true) (.action (.push left true))
          (.action (.push left false))).Runs u v 2 := by
        have hpush := Code.Runs.action (.push left b) u
        have huv : u left = s left := Function.update_of_ne hsl.symm _ _
        simp only [Action.perform, huv] at hpush
        cases b with
        | false => exact Code.Runs.no (by simp [u]) hpush
        | true => exact Code.Runs.yes (by simp [u]) hpush
      have hm := Code.Runs.action (.move source right) v
      have hmv : (Action.move source right).perform v = Function.update t source w := by
        simp only [Action.perform, v, u, t, Function.update_of_ne hsl, Function.update_self,
          Function.update_idem, Function.update_of_ne hsr.symm, Function.update_of_ne hlr.symm]
        funext j
        by_cases h : j = source
        · subst j
          simp [hsr, hsl]
        · by_cases h' : j = left
          · subst j
            simp [hlr, h, hsl]
          · by_cases h'' : j = right
            · subst j
              simp [h, h', hsr, hlr]
            · simp [h, h', h'']
      rw [hmv] at hm
      have ho :
          Function.update (Function.update (Function.update t source []) left
            (w.reverse ++ t left)) right (w.reverse ++ t right) =
          Function.update (Function.update (Function.update s source []) left
            ((b :: w).reverse ++ s left)) right ((b :: w).reverse ++ s right) := by
        have htl : t left = b :: s left := by simp [t, hlr]
        have htr : t right = b :: s right := by simp [t]
        rw [htl, htr, List.reverse_cons]
        simp only [List.append_assoc, List.singleton_append, t]
        funext j
        by_cases h : j = source
        · subst j
          simp [hsr, hsl]
        · by_cases h' : j = left
          · subst j
            simp [hlr, h, hsl]
          · by_cases h'' : j = right
            · subst j
              simp [h, h', hsr, hlr]
            · simp [h, h', h'']
      have hr := Code.Runs.again (k := source) (f := Option.isSome) (by simp [u])
        (Code.Runs.seq hp hm) (ih t)
      rw [ho] at hr
      convert hr using 1 <;> first | rfl | (simp [List.length_cons] <;> omega) | omega
  have hr := run (s source) s
  rw [Function.update_eq_self] at hr
  exact hr

/-- Copy a word onto another stack in its existing order, preserving the
source and leaving the scratch stack empty. -/
private def copyStack (source dest scratch : K) : Code K :=
  .seq (moveStack source scratch) (duplicateStack scratch source dest)

private theorem copyStack_run (source dest scratch : K)
    (hsd : source ≠ dest) (hss : source ≠ scratch) (hds : dest ≠ scratch) (s : Store K)
    (hempty : s scratch = []) :
    (copyStack source dest scratch).Runs s
      (Function.update s dest (s source ++ s dest)) (6 * (s source).length + 2) := by
  let t := Function.update (Function.update s source []) scratch ((s source).reverse ++ s scratch)
  have hfirst := moveStack_run source scratch hss s
  have hsecond := duplicateStack_run scratch source dest hss.symm hds.symm hsd t
  have hts : t scratch = (s source).reverse := by simp [t, hempty]
  have hsrc : t source = [] := by simp [t, hss]
  have hdest : t dest = s dest := by simp [t, hds, hsd.symm]
  rw [hts, hsrc, hdest, List.reverse_reverse, List.append_nil, List.length_reverse] at hsecond
  have hrest : Function.update (Function.update t scratch []) source (s source) = s := by
    funext j
    by_cases hj : j = source
    · subst j
      simp
    · by_cases hj' : j = scratch
      · subst j
        simp [hempty, hss.symm]
      · simp [t, hj, hj']
  rw [hrest] at hsecond
  have hr := Code.Runs.seq hfirst hsecond
  convert hr using 1 <;> first | rfl | omega

/-- Pop one true token before each iteration. The first non-true bit is
retained, so the counter may be followed by another record. -/
private def repeatOnes (k : K) (body : Code K) : Code K :=
  .loop k (· == some true) (.seq (.action (.pop k)) body)

private theorem repeatOnes_run (k : K) (body : Code K) (n B : Nat)
    (tail : Word) (htail : tail.head? ≠ some true) (s : Nat → Store K)
    (hbody : ∀ j < n, ∃ steps ≤ B,
      body.Runs (Function.update (s (j + 1)) k (List.replicate j true ++ tail))
        (Function.update (s j) k (List.replicate j true ++ tail)) steps) :
    ∃ steps ≤ (B + 2) * n + 1,
      (repeatOnes k body).Runs
        (Function.update (s n) k (List.replicate n true ++ tail))
        (Function.update (s 0) k tail) steps := by
  induction n with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    simp only [List.replicate_zero, List.nil_append]
    exact Code.Runs.stop (by simp [htail])
  | succ n ih =>
    obtain ⟨i, hi, hfirst⟩ := hbody n (Nat.lt_succ_self n)
    obtain ⟨j, hj, hrest⟩ := ih (fun k hk => hbody k (by omega))
    have hpop := Code.Runs.action (.pop k)
      (Function.update (s (n + 1)) k (List.replicate (n + 1) true ++ tail))
    simp only [Action.perform, Function.update_self, List.replicate_succ,
      List.cons_append, List.tail_cons, Function.update_idem] at hpop
    refine ⟨1 + (1 + i) + j, ?_, Code.Runs.again ?_ (Code.Runs.seq hpop hfirst) hrest⟩
    · rw [Nat.mul_succ]
      omega
    · simp [List.replicate_succ]


/-- Cancel one token from each tally while both are nonempty. The temporary
guard avoids destroying a residual tally. -/
private def cancelLoop (left right guard : K) : Code K :=
  .loop guard (· == some true)
    (.test left Option.isSome
      (.test right Option.isSome
        (.seq (.action (.pop left)) (.action (.pop right))) (.action (.pop guard)))
      (.action (.pop guard)))

private def cancelOnes (left right guard : K) : Code K :=
  .seq (.action (.push guard true)) (cancelLoop left right guard)

private def tallyPair (s : Store K) (left right : K) (a b : Nat) : Store K :=
  Function.update (Function.update s left (List.replicate a true)) right (List.replicate b true)

private theorem cancelOnes_run (left right guard : K)
    (hlr : left ≠ right) (hlg : left ≠ guard) (hrg : right ≠ guard)
    (s : Store K) (hg : (s guard).head? ≠ some true) (a b : Nat) :
    ∃ steps ≤ 5 * min a b + 6,
      (cancelOnes left right guard).Runs (tallyPair s left right a b)
        (tallyPair s left right (a - b) (b - a)) steps := by
  let pair := tallyPair s left right
  let start := fun a b => Function.update (pair a b) guard (true :: s guard)
  have hleft (a b : Nat) : start a b left = List.replicate a true := by
    simp [start, pair, tallyPair, hlr, hlg]
  have hright (a b : Nat) : start a b right = List.replicate b true := by
    simp [start, pair, tallyPair, hrg]
  have hguard (a b : Nat) : pair a b guard = s guard := by
    simp [pair, tallyPair, hlg.symm, hrg.symm]
  have hguardTop (a b : Nat) : ((start a b guard).head? == some true) = true := by simp [start]
  have hpopGuard (a b : Nat) : (Action.pop guard).perform (start a b) = pair a b := by
    simp [Action.perform, start, ← hguard a b, Function.update_eq_self]
  have hstop (a b : Nat) : (cancelLoop left right guard).Runs (pair a b) (pair a b) 1 :=
    Code.Runs.stop (by simp [hguard, hg])
  have hloop (a b : Nat) : ∃ steps ≤ 5 * min a b + 5,
      (cancelLoop left right guard).Runs (start a b)
        (pair (a - b) (b - a)) steps := by
    induction a generalizing b with
    | zero =>
      have hp := Code.Runs.action (.pop guard) (start 0 b)
      rw [hpopGuard] at hp
      have htest := Code.Runs.no (f := Option.isSome) (k := left)
        (a := .test right Option.isSome (.seq (.action (.pop left)) (.action (.pop right)))
          (.action (.pop guard))) (by simp [hleft]) hp
      have h := Code.Runs.again (hguardTop 0 b) htest (hstop 0 b)
      exact ⟨4, by simp, by simpa [cancelLoop] using h⟩
    | succ a ih =>
      cases b with
      | zero =>
        have hp := Code.Runs.action (.pop guard) (start (a + 1) 0)
        rw [hpopGuard] at hp
        have htest := Code.Runs.no (f := Option.isSome) (k := right)
          (a := .seq (.action (.pop left)) (.action (.pop right))) (by simp [hright]) hp
        have htest' := Code.Runs.yes (f := Option.isSome) (k := left)
          (b := .action (.pop guard)) (by simp [hleft, List.replicate_succ]) htest
        have h := Code.Runs.again (hguardTop (a+1) 0) htest' (hstop (a + 1) 0)
        exact ⟨5, by simp, by simpa [cancelLoop] using h⟩
      | succ b =>
        let middle := Function.update (start (a + 1) (b + 1)) left (List.replicate a true)
        have hp := Code.Runs.action (.pop left) (start (a + 1) (b + 1))
        simp only [Action.perform, hleft, List.replicate_succ, List.tail_cons] at hp
        have hp' := Code.Runs.action (.pop right) middle
        have hm : middle right = List.replicate (b + 1) true := by
          simp [middle, hlr.symm, hright]
        simp only [Action.perform, hm, List.replicate_succ, List.tail_cons] at hp'
        have he : Function.update middle right (List.replicate b true) = start a b := by
          funext j
          by_cases hj : j = left
          · subst j
            simp [middle, hlr, hleft]
          · by_cases hj' : j = right
            · subst j
              simp [hright]
            · by_cases hj'' : j = guard
              · subst j
                simp [middle, hlg.symm, hrg.symm, start]
              · simp [middle, hj, hj', hj'', start, pair, tallyPair]
        rw [he] at hp'
        have htest := Code.Runs.yes (f := Option.isSome) (k := right)
          (b := .action (.pop guard)) (by simp [hright, List.replicate_succ])
            (Code.Runs.seq hp hp')
        have htest' := Code.Runs.yes (f := Option.isSome) (k := left)
          (b := .action (.pop guard)) (by simp [hleft, List.replicate_succ]) htest
        obtain ⟨t, ht, hrest⟩ := ih b
        have h := Code.Runs.again (hguardTop (a + 1) (b + 1)) htest' hrest
        refine ⟨5 + t, ?_, ?_⟩
        · rw [Nat.succ_min_succ]
          omega
        · simpa [cancelLoop] using h
  have hp := Code.Runs.action (.push guard true) (pair a b)
  simp only [Action.perform, hguard] at hp
  obtain ⟨steps, hsteps, hrun⟩ := hloop a b
  exact ⟨1 + steps, by omega, Code.Runs.seq hp hrun⟩


/-- Parse one unary field. An unterminated field marks the error stack;
a terminated field leaves it unchanged. -/
private def readUnaryInto (input tally error : K) : Code K :=
  .seq (scanOnes input tally)
    (.test input Option.isSome (.action (.pop input)) (.action (.push error true)))

private theorem readUnaryInto_some (input tally error : K) (hit : input ≠ tally)
    (s : Store K) (n : Nat) (tail : Word) :
    (readUnaryInto input tally error).Runs (Function.update s input (unary n ++ tail))
      (Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally))
      (2 * n + 3) := by
  let u := Function.update (Function.update s input (false :: tail)) tally
    (List.replicate n true ++ s tally)
  have hs := scanOnes_run input tally hit s n (false :: tail) (by simp)
  have he : Function.update u input ((u input).tail) =
      Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally) := by
    dsimp [u]
    rw [Function.update_of_ne hit, Function.update_self, List.tail_cons,
      Function.update_comm hit.symm, Function.update_idem, Function.update_comm hit]
  have hp := Code.Runs.action (.pop input) u
  change Code.Runs (.action (.pop input)) u (Function.update u input ((u input).tail)) 1 at hp
  rw [he] at hp
  have ht : (u input).head?.isSome = true := by simp [u, Function.update_of_ne hit]
  have hr := Code.Runs.seq hs (Code.Runs.yes (b := .action (.push error true)) ht hp)
  simpa [readUnaryInto, unary, List.append_assoc, Nat.add_assoc, u] using hr

private theorem readUnaryInto_none (input tally error : K) (hit : input ≠ tally)
    (hie : input ≠ error) (hte : tally ≠ error) (s : Store K) (n : Nat) :
    (readUnaryInto input tally error).Runs (Function.update s input (List.replicate n true))
      (Function.update (Function.update (Function.update s input []) tally
        (List.replicate n true ++ s tally)) error (true :: s error))
      (2 * n + 3) := by
  let u := Function.update (Function.update s input []) tally (List.replicate n true ++ s tally)
  have hs := scanOnes_run input tally hit s n [] (by simp)
  have ht : (u input).head?.isSome = false := by simp [u, Function.update_of_ne hit]
  have hp := Code.Runs.action (.push error true) u
  simp only [Action.perform, u, Function.update_of_ne hte.symm, Function.update_of_ne hie.symm] at hp
  have hr := Code.Runs.seq hs (Code.Runs.no (a := .action (.pop input)) ht hp)
  simpa [readUnaryInto, Nat.add_assoc, u] using hr

private theorem readUnary_none_iff (w : Word) :
    readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
    cases b
    · simp [readUnary, List.replicate_succ]
    · simp [readUnary, List.replicate_succ, ih]

/-- Parse a prime/dimension pair and run the supplied handler only once
both fields are delimited. Scratch tallies are cleared if parsing fails. -/
private def readPairWith (input prime dim error : K) (after : Code K) : Code K :=
  .seq (readUnaryInto input prime error)
    (.test error Option.isSome (clearStack prime)
      (.seq (readUnaryInto input dim error)
        (.test error Option.isSome (.seq (clearStack prime) (clearStack dim)) after)))

private def pairFields (s : Store K) (input prime dim : K) (p d : Nat) (tail : Word) : Store K :=
  Function.update (Function.update (Function.update s input tail) prime (List.replicate p true))
    dim (List.replicate d true)

private theorem readPairWith_some (input prime dim error : K) (after : Code K)
    (hip : input ≠ prime) (hid : input ≠ dim) (hie : input ≠ error)
    (hpd : prime ≠ dim) (hpe : prime ≠ error) (hde : dim ≠ error)
    (s t : Store K) (hp : s prime = []) (hd : s dim = []) (he : s error = [])
    (p d : Nat) (tail : Word) (steps : Nat)
    (hr : after.Runs (pairFields s input prime dim p d tail) t steps) :
    (readPairWith input prime dim error after).Runs
      (Function.update s input (unary p ++ unary d ++ tail)) t (2 * (p + d) + 8 + steps) := by
  let u := Function.update (Function.update s input (unary d ++ tail)) prime (List.replicate p true)
  have h₁ := readUnaryInto_some input prime error hip s p (unary d ++ tail)
  rw [hp, List.append_nil] at h₁
  have hu : u dim = [] := by simp [u, hpd.symm, hid.symm, hd]
  have hui : u input = unary d ++ tail := by simp [u, hip]
  have h₂ := readUnaryInto_some input dim error hid u d tail
  rw [hu, List.append_nil, ← hui, Function.update_eq_self] at h₂
  have h₂out : Function.update (Function.update u input tail) dim (List.replicate d true) =
      pairFields s input prime dim p d tail := by
    simp only [u, pairFields]
    rw [Function.update_comm hip.symm, Function.update_idem]
  rw [h₂out] at h₂
  have herror₁ : (u error).head?.isSome = false := by simp [u, hpe.symm, hie.symm, he]
  have herror₂ : ((pairFields s input prime dim p d tail) error).head?.isSome = false := by
    simp [pairFields, hde.symm, hpe.symm, hie.symm, he]
  have h := Code.Runs.seq h₁
    (Code.Runs.no (a := clearStack prime) herror₁
      (Code.Runs.seq h₂ (Code.Runs.no (a := .seq (clearStack prime) (clearStack dim)) herror₂ hr)))
  have hcost : (2 * p + 3) + (1 + ((2 * d + 3) + (1 + steps))) =
      2 * (p + d) + 8 + steps := by omega
  rw [hcost] at h
  simpa [readPairWith, List.append_assoc] using h

private theorem readPairWith_none (input prime dim error : K) (after : Code K)
    (hip : input ≠ prime) (hid : input ≠ dim) (hie : input ≠ error)
    (hpd : prime ≠ dim) (hpe : prime ≠ error) (hde : dim ≠ error)
    (s : Store K) (hp : s prime = []) (hd : s dim = []) (he : s error = [])
    (hbad : readShapeEntry (s input) = none) :
    ∃ steps ≤ 4 * (s input).length + 11,
      (readPairWith input prime dim error after).Runs s
        (Function.update (Function.update s input []) error [true]) steps := by
  cases hread : readUnary (s input) with
  | none =>
    let n := (s input).length
    have hw : s input = List.replicate n true := (readUnary_none_iff _).mp hread
    let u := Function.update (Function.update (Function.update s input []) prime
      (List.replicate n true)) error [true]
    have hs := readUnaryInto_none input prime error hip hie hpe s n
    have hin : Function.update s input (List.replicate n true) = s := by
      rw [← hw, Function.update_eq_self]
    rw [hin, he, hp, List.append_nil] at hs
    have hc := clearStack_run prime u
    have hup : u prime = List.replicate n true := by simp [u, hpe]
    have hclean : Function.update u prime [] =
        Function.update (Function.update s input []) error [true] := by
      dsimp [u]
      rw [Function.update_comm hpe.symm, Function.update_idem]
      congr 1
      have hx : Function.update s input [] prime = [] := by simp [hip.symm, hp]
      calc
        Function.update (Function.update s input []) prime [] =
            Function.update (Function.update s input []) prime ((Function.update s input []) prime) :=
          congrArg (Function.update (Function.update s input []) prime) hx.symm
        _ = Function.update s input [] := Function.update_eq_self _ _
    rw [hup, List.length_replicate, hclean] at hc
    have ht : (u error).head?.isSome = true := by simp [u]
    have hr := Code.Runs.seq hs
      (Code.Runs.yes (b := .seq (readUnaryInto input dim error)
        (.test error Option.isSome (.seq (clearStack prime) (clearStack dim)) after)) ht hc)
    refine ⟨(2 * n + 3) + (1 + (2 * n + 1)), by dsimp [n]; omega, ?_⟩
    exact hr
  | some val =>
    obtain ⟨p, mid⟩ := val
    have hmid : readUnary mid = none := by
      cases h : readUnary mid with
      | none => rfl
      | some val =>
        obtain ⟨q, rest⟩ := val
        simp [readShapeEntry, hread, h] at hbad
    let d := mid.length
    have hword : s input = unary p ++ mid := readUnary_exact.mp hread
    have hshort : mid = List.replicate d true := (readUnary_none_iff _).mp hmid
    let u := Function.update (Function.update s input mid) prime (List.replicate p true)
    have hs := readUnaryInto_some input prime error hip s p mid
    rw [← hword, Function.update_eq_self, hp, List.append_nil] at hs
    have herror₁ : (u error).head?.isSome = false := by simp [u, hpe.symm, hie.symm, he]
    have hui : u input = List.replicate d true := by simp [u, hip, hshort]
    have hud : u dim = [] := by simp [u, hpd.symm, hid.symm, hd]
    have hue : u error = [] := by simp [u, hpe.symm, hie.symm, he]
    let v := Function.update (Function.update (Function.update u input []) dim
      (List.replicate d true)) error [true]
    have hj := readUnaryInto_none input dim error hid hie hde u d
    have hin : Function.update u input (List.replicate d true) = u := by
      rw [← hui, Function.update_eq_self]
    rw [hin, hud, List.append_nil, hue] at hj
    have hvp : v prime = List.replicate p true := by simp [v, u, hpe, hpd, hip.symm]
    have hve : (v error).head?.isSome = true := by simp [v]
    have hvd : (Function.update v prime []) dim = List.replicate d true := by
      simp [v, hpd.symm, hde]
    have hc₁ := clearStack_run prime v
    have hc₂ := clearStack_run dim (Function.update v prime [])
    have hclean : Function.update (Function.update v prime []) dim [] =
        Function.update (Function.update s input []) error [true] := by
      funext j
      by_cases hji : j = input
      · subst j
        simp [v, hip, hid, hie]
      · by_cases hjp : j = prime
        · subst j
          simp [hp, hpd, hpe, hip.symm]
        · by_cases hjd : j = dim
          · subst j
            simp [hd, hde, hid.symm]
          · by_cases hje : j = error
            · subst j
              simp [v, hpe.symm, hde.symm]
            · simp [v, u, hji, hjp, hjd, hje]
    rw [hvp, List.length_replicate] at hc₁
    rw [hvd, List.length_replicate, hclean] at hc₂
    have hr := Code.Runs.seq hs
      (Code.Runs.no (a := clearStack prime) herror₁
        (Code.Runs.seq hj (Code.Runs.yes (b := after) hve (Code.Runs.seq hc₁ hc₂))))
    refine ⟨(2 * p + 3) + (1 + ((2 * d + 3) + (1 + ((2 * p + 1) + (2 * d + 1))))),
      ?_, hr⟩
    have hlen : (s input).length = p + 1 + d := by simp [hword, unary, d, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]
    omega


/-- With a unary record count, charge one loop iteration for every record.
After an error the remaining iterations drain only the count. -/
private def repeatUnlessError (count error : K) (body : Code K) : Code K :=
  repeatOnes count (.test error Option.isSome (.action .skip) body)

private def iterateRecords (step : Store K → Store K) : Nat → Store K → Store K
  | 0, s => s
  | n + 1, s => iterateRecords step n (step s)

/-- A uniform callback estimate yields a bounded run on arbitrary words
satisfying the caller's initial invariant. The callback receives a read-only
view of the remaining count. -/
private theorem repeatUnlessError_run (count error : K) (hce : count ≠ error) (body : Code K)
    (step : Store K → Store K) (invariant : Store K → Prop) (B : Nat)
    (hnext : ∀ s, invariant s → invariant (step s))
    (hskip : ∀ s, invariant s → (s error).head?.isSome = true → step s = s)
    (hbody : ∀ s, invariant s → (s error).head?.isSome = false → ∀ tally : Word,
      ∃ steps ≤ B, body.Runs (Function.update s count tally)
        (Function.update (step s) count tally) steps)
    (n : Nat) (s : Store K) (hs : invariant s) :
    ∃ steps ≤ (B + 4) * n + 1,
      (repeatUnlessError count error body).Runs
        (Function.update s count (List.replicate n true))
        (Function.update (iterateRecords step n s) count []) steps := by
  induction n generalizing s with
  | zero =>
    exact ⟨1, by simp, Code.Runs.stop (by simp)⟩
  | succ n ih =>
    let tally := List.replicate n true
    let test := Code.test error Option.isSome (.action .skip) body
    have ht : ∃ steps ≤ B + 2,
        test.Runs (Function.update s count tally) (Function.update (step s) count tally) steps := by
      cases h : (s error).head?.isSome with
      | false =>
        obtain ⟨steps, hbound, hrun⟩ := hbody s hs h tally
        refine ⟨1 + steps, by omega, Code.Runs.no ?_ hrun⟩
        simpa [Function.update_of_ne hce.symm] using h
      | true =>
        refine ⟨2, by omega, ?_⟩
        rw [hskip s hs h]
        exact Code.Runs.yes (by simpa [Function.update_of_ne hce.symm] using h)
          (Code.Runs.action .skip _)
    obtain ⟨m, hm, hrun⟩ := ht
    obtain ⟨r, hr, hrest⟩ := ih (step s) (hnext s hs)
    have hp := Code.Runs.action (.pop count)
      (Function.update s count (List.replicate (n + 1) true))
    simp only [Action.perform, Function.update_self, List.replicate_succ, List.tail_cons,
      Function.update_idem] at hp
    refine ⟨1 + (1 + m) + r, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · exact Code.Runs.again (by simp [List.replicate_succ]) (Code.Runs.seq hp hrun) hrest

/-- The state change of a pair parser followed by a validation callback. -/
private def pairRecordStep (input prime dim error : K) (transform : Store K → Store K)
    (s : Store K) : Store K :=
  if (s error).head?.isSome then s else
    match readShapeEntry (s input) with
    | none => Function.update (Function.update s input []) error [true]
    | some ((p, d), tail) => transform (pairFields s input prime dim p d tail)

private theorem pairRecordStep_run (input prime dim error : K) (after : Code K)
    (hip : input ≠ prime) (hid : input ≠ dim) (hie : input ≠ error)
    (hpd : prime ≠ dim) (hpe : prime ≠ error) (hde : dim ≠ error)
    (transform : Store K → Store K) (B : Nat) (s : Store K)
    (hp : s prime = []) (hd : s dim = []) (he : (s error).head?.isSome = false)
    (hrun : ∀ p d tail, readShapeEntry (s input) = some ((p, d), tail) →
      let t := pairFields s input prime dim p d tail
      ∃ steps ≤ B, after.Runs t (transform t) steps) :
    ∃ steps ≤ 4 * (s input).length + 11 + B,
      (readPairWith input prime dim error after).Runs s
        (pairRecordStep input prime dim error transform s) steps := by
  have he' : s error = [] := by
    cases hw : s error with
    | nil => rfl
    | cons b tail => simp [hw] at he
  cases hread : readShapeEntry (s input) with
  | none =>
    obtain ⟨steps, hbound, hr⟩ := readPairWith_none input prime dim error after
      hip hid hie hpd hpe hde s hp hd he' hread
    exact ⟨steps, by omega, by simpa [pairRecordStep, he, hread] using hr⟩
  | some result =>
    obtain ⟨⟨p, d⟩, tail⟩ := result
    have hw : s input = unary p ++ unary d ++ tail := by
      simpa [encodeShapeEntry, List.append_assoc] using readShapeEntry_exact.mp hread
    have hlen : (s input).length = (p + 1) + (d + 1) + tail.length := by
      simpa [unary, List.length_append, List.length_replicate, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using congrArg List.length hw
    obtain ⟨steps, hbound, hr⟩ := hrun p d tail hread
    have h := readPairWith_some input prime dim error after hip hid hie hpd hpe hde
      s (transform (pairFields s input prime dim p d tail)) hp hd he' p d tail steps hr
    rw [← hw, Function.update_eq_self] at h
    exact ⟨2 * (p + d) + 8 + steps, by omega, by simpa [pairRecordStep, he, hread] using h⟩


/-- Consume a fixed prefix and mark the first mismatch. The unmatched tail
remains available to the cleanup pass. -/
private def checkPrefix (input error : K) : Word → Code K
  | [] => .action .skip
  | b :: tail => .test input (· == some b)
      (.seq (.action (.pop input)) (checkPrefix input error tail)) (.action (.push error true))

private def prefixResult : Word → Word → Word × Bool
  | [], w => (w, true)
  | _ :: _, [] => ([], false)
  | b :: bits, a :: w => if a = b then prefixResult bits w else (a :: w, false)

private theorem prefixResult_length (bits w : Word) :
    (prefixResult bits w).1.length ≤ w.length := by
  induction bits generalizing w with
  | nil => simp [prefixResult]
  | cons b bits ih =>
    cases w with
    | nil => simp [prefixResult]
    | cons a w =>
      by_cases h : a = b
      · exact (by simpa [prefixResult, h] using (ih w).trans (Nat.le_succ w.length))
      · simp [prefixResult, h]

private theorem prefixResult_valid {bits w : Word} :
    (prefixResult bits w).2 = true ↔ w = bits ++ (prefixResult bits w).1 := by
  induction bits generalizing w with
  | nil => simp [prefixResult]
  | cons b bits ih =>
    cases w with
    | nil => simp [prefixResult]
    | cons a w =>
      by_cases h : a = b
      · subst a
        simpa [prefixResult] using (ih (w := w))
      · simp [prefixResult, h]

private theorem prefixResult_append (bits tail : Word) :
    prefixResult bits (bits ++ tail) = (tail, true) := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simpa [prefixResult] using ih

private theorem checkPrefix_run (input error : K) (hie : input ≠ error)
    (bits : Word) (s : Store K) :
    let result := prefixResult bits (s input)
    ∃ steps ≤ 2 * bits.length + 1, (checkPrefix input error bits).Runs s
      (Function.update (Function.update s input result.1) error
        (if result.2 then s error else true :: s error)) steps := by
  induction bits generalizing s with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    simpa [prefixResult, Function.update_eq_self, checkPrefix, Action.perform] using
      Code.Runs.action (.skip : Action K) s
  | cons b bits ih =>
    have hfalse (hprefix : prefixResult (b :: bits) (s input) = (s input, false))
        (hguard : ((s input).head? == some b) = false) :
        ∃ steps ≤ 2 * (b :: bits).length + 1, (checkPrefix input error (b :: bits)).Runs s
          (Function.update (Function.update s input (prefixResult (b :: bits) (s input)).1) error
            (if (prefixResult (b :: bits) (s input)).2 then s error else true :: s error)) steps := by
      refine ⟨2, by simp; omega, ?_⟩
      rw [hprefix]
      simpa [Action.perform, checkPrefix, Function.update_eq_self] using
        Code.Runs.no (a := .seq (.action (.pop input)) (checkPrefix input error bits)) hguard
          (Code.Runs.action (.push error true) s)
    cases hs : s input with
    | nil => simpa only [hs] using hfalse (by simp [prefixResult, hs]) (by simp [hs])
    | cons a w =>
      by_cases hab : a = b
      · subst a
        let t := Function.update s input w
        have ht : t input = w := by simp [t]
        have he : t error = s error := by simp [t, hie.symm]
        obtain ⟨steps, hbound, hr⟩ := ih t
        rw [ht, he] at hr
        simp only [t, Function.update_idem] at hr
        have hp := Code.Runs.action (.pop input) s
        simp only [Action.perform, hs, List.tail_cons] at hp
        refine ⟨1 + (1 + steps), by simp; omega, ?_⟩
        simpa [checkPrefix, prefixResult, hs] using
          Code.Runs.yes (b := .action (.push error true)) (by simp [hs] :
            ((s input).head? == some b) = true) (Code.Runs.seq hp hr)
      · simpa only [hs] using hfalse (by simp [prefixResult, hs, hab]) (by simp [hs, hab])

/-- Clear the listed stacks, leaving every other stack unchanged. -/
private def clearKeys : List K → Code K
  | [] => .action .skip
  | k :: tail => .seq (clearStack k) (clearKeys tail)

private def withoutKeys (keys : List K) (s : Store K) : Store K :=
  fun k => if k ∈ keys then [] else s k

private theorem clearKeys_run (keys : List K) (s : Store K) (N : Nat)
    (hsize : ∀ k ∈ keys, (s k).length ≤ N) :
    ∃ steps ≤ (2 * N + 1) * keys.length + 1,
      (clearKeys keys).Runs s (withoutKeys keys s) steps := by
  induction keys generalizing s with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    have hw : withoutKeys ([] : List K) s = s := by funext j; simp [withoutKeys]
    rw [hw]
    exact Code.Runs.action .skip s
  | cons k keys ih =>
    let t := Function.update s k []
    have hfirst := clearStack_run k s
    obtain ⟨r, hr, hrest⟩ := ih t (fun j hj => by
      by_cases hjk : j = k
      · subst j
        simp [t]
      · simpa [t, hjk] using hsize j (List.mem_cons_of_mem k hj))
    have he : withoutKeys keys t = withoutKeys (k :: keys) s := by
      funext j
      by_cases h : j = k
      · subst j
        simp [withoutKeys, t]
      · simp [withoutKeys, t, h]
    rw [he] at hrest
    refine ⟨(2 * (s k).length + 1) + r, ?_, Code.Runs.seq hfirst hrest⟩
    have hk := hsize k List.mem_cons_self
    simp only [List.length_cons, Nat.mul_succ]
    omega

/-- Turn a tally into a stack of false bits, leaving the destination's
existing suffix in place. -/
private def transferZeros (source dest : K) : Code K :=
  .loop source Option.isSome (.seq (.action (.pop source)) (.action (.push dest false)))

private theorem transferZeros_run (source dest : K) (hne : source ≠ dest) (s : Store K) :
    (transferZeros source dest).Runs s
      (Function.update (Function.update s source []) dest
        (List.replicate (s source).length false ++ s dest))
      (3 * (s source).length + 1) := by
  have run (w : Word) (s : Store K) :
      (transferZeros source dest).Runs (Function.update s source w)
        (Function.update (Function.update s source []) dest
          (List.replicate w.length false ++ s dest))
        (3 * w.length + 1) := by
    induction w generalizing s with
    | nil =>
      have hrest : Function.update (Function.update s source []) dest (s dest) =
          Function.update s source [] := by
        rw [← Function.update_of_ne hne.symm _ s, Function.update_eq_self]
      simpa [transferZeros, hrest] using
        Code.Runs.stop (body := .seq (.action (.pop source)) (.action (.push dest false)))
          (f := Option.isSome) (s := Function.update s source ([] : Word)) (k := source) (by simp)
    | cons b w ih =>
      let t := Function.update s dest (false :: s dest)
      have hp := Code.Runs.action (.pop source) (Function.update s source (b :: w))
      simp only [Action.perform, Function.update_self, List.tail_cons, Function.update_idem] at hp
      have hp' := Code.Runs.action (.push dest false) (Function.update s source w)
      simp only [Action.perform, Function.update_of_ne hne.symm] at hp'
      rw [Function.update_comm hne] at hp'
      have hrest :
          Function.update (Function.update t source []) dest (List.replicate w.length false ++ t dest) =
          Function.update (Function.update s source []) dest
            (List.replicate (b :: w).length false ++ s dest) := by
        rw [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
        dsimp [t]
        rw [Function.update_self, Function.update_comm hne.symm _ [] s, Function.update_idem]
      have h := Code.Runs.again (k := source) (f := Option.isSome) (by simp)
        (Code.Runs.seq hp hp') (ih t)
      rw [hrest] at h
      convert h using 1 <;> first | rfl | (simp [List.length_cons] <;> omega) | omega
  simpa using run (s source) s

private def markedZeros (source dest : K) : Code K :=
  .seq (transferZeros source dest) (.action (.push dest false))

private theorem markedZeros_run (source dest : K) (hne : source ≠ dest) (s : Store K) :
    (markedZeros source dest).Runs s
      (Function.update (Function.update s source []) dest
        (false :: (List.replicate (s source).length false ++ s dest)))
      (3 * (s source).length + 2) := by
  have hf := transferZeros_run source dest hne s
  have hm := Code.Runs.action (.push dest false)
    (Function.update (Function.update s source []) dest
      (List.replicate (s source).length false ++ s dest))
  simp only [Action.perform, Function.update_self, Function.update_idem] at hm
  have hr := Code.Runs.seq hf hm
  exact hr

private def seedResult (input error total : K) (s : Store K) : Option Nat :=
  if (s error).head?.isSome then none else
    if (s input).head?.isSome then none else some (s total).length

private def markedDimension (d : Option Nat) : Word :=
  d.elim [] fun n => false :: List.replicate n false

/-- Finish a seed request. A parse failure or trailing suffix discards the
provisional count. A successful parse passes a marked tally to the writer. -/
private def finishSeed (input error total output : K) (keys : List K) : Code K :=
  .seq (.test error Option.isSome (.action .skip)
    (.test input Option.isSome (.action .skip) (markedZeros total output))) (clearKeys keys)

private theorem finishSeed_run (input error total output : K) (keys : List K)
    (hto : total ≠ output) (hkeys : ∀ k : K, k ∈ keys ↔ k ≠ output)
    (s : Store K) (hnil : s output = []) (N : Nat) (hsize : ∀ k, (s k).length ≤ N) :
    ∃ steps ≤ 3 * N + 5 + ((2 * N + 1) * keys.length + 1),
      (finishSeed input error total output keys).Runs s
        (only output (markedDimension (seedResult input error total s))) steps := by
  let body := Code.test error Option.isSome (.action .skip)
    (.test input Option.isSome (.action .skip) (markedZeros total output))
  have hbody : ∃ t steps, steps ≤ 3 * N + 5 ∧ body.Runs s t steps ∧
      (∀ k ≠ output, (t k).length ≤ N) ∧
      t output = markedDimension (seedResult input error total s) := by
    cases he : (s error).head?.isSome with
    | true =>
      refine ⟨s, 2, by omega, ?_, fun k _ => hsize k, by simp [seedResult, he, markedDimension, hnil]⟩
      exact Code.Runs.yes he (Code.Runs.action .skip s)
    | false =>
      cases hi : (s input).head?.isSome with
      | true =>
        refine ⟨s, 3, by omega, ?_, fun k _ => hsize k,
          by simp [seedResult, he, hi, markedDimension, hnil]⟩
        exact Code.Runs.no he (Code.Runs.yes hi (Code.Runs.action .skip s))
      | false =>
        let t := Function.update (Function.update s total []) output
          (false :: List.replicate (s total).length false)
        have hmove := markedZeros_run total output hto s
        rw [hnil, List.append_nil] at hmove
        have h := Code.Runs.no (a := .action .skip) he
          (Code.Runs.no (a := .action .skip) hi hmove)
        refine ⟨t, 1 + (1 + (3 * (s total).length + 2)), by have hf := hsize total; omega,
          h, ?_, by simp [t, seedResult, he, hi, markedDimension]⟩
        intro k hk
        by_cases hkt : k = total
        · subst k
          simp [t, hto]
        · simpa [t, hk, hkt] using hsize k
  obtain ⟨t, run, hrun, hr, hsize', hout⟩ := hbody
  obtain ⟨q, hq, hc⟩ := clearKeys_run keys t N (fun k hk => hsize' k ((hkeys k).mp hk))
  have hclean : withoutKeys keys t = only output (markedDimension (seedResult input error total s)) := by
    funext j
    by_cases hj : j = output
    · subst j
      simp [withoutKeys, only, hkeys, hout]
    · simp [withoutKeys, only, hkeys, hj]
  rw [hclean] at hc
  exact ⟨run + q, by omega, Code.Runs.seq hr hc⟩

private theorem only_update (k : K) (x y : Word) :
    Function.update (only k x) k y = only k y := by
  funext j
  by_cases h : j = k <;> simp [h, only]

private theorem only_other (k j : K) (x : Word) (hne : j ≠ k) : only k x j = [] := by
  simp [only, hne]

private theorem stackLength_update (s : Store K) (k : K) (w : Word) (B : Nat)
    (hs : ∀ j, (s j).length ≤ B) (hw : w.length ≤ B) :
    ∀ j, (Function.update s k w j).length ≤ B := by
  intro j
  by_cases hj : j = k
  · subst j
    simpa using hw
  · simpa [hj] using hs j

private theorem onlyLength (k : K) (w : Word) (B : Nat) (hw : w.length ≤ B) :
    ∀ j, (only k w j).length ≤ B := by
  intro j
  by_cases h : j = k <;> simp [only, h, hw]

private def seedDimensionOf (semantic : Nat → Word → Option Nat) (w : Word) : Option Nat :=
  let (tail, ok) := prefixResult (unary 9) w
  if ok then (readUnary tail).bind fun (n, rest) => semantic n rest else none

private def seedReadBody (input count error : K) (middle : Code K) : Code K :=
  .test error Option.isSome (.action .skip)
    (.seq (readUnaryInto input count error)
      (.test error Option.isSome (.action .skip) middle))

private def seedRead (input count error : K) (middle : Code K) : Code K :=
  .seq (checkPrefix input error (unary 9)) (seedReadBody input count error middle)

private theorem seedRead_run (input count error total output : K) (middle : Code K)
    (hic : input ≠ count) (hie : input ≠ error) (hce : count ≠ error)
    (hio : input ≠ output) (hco : count ≠ output) (heo : error ≠ output)
    (budget : Polynomial Nat) (semantic : Nat → Word → Option Nat)
    (hmid : ∀ n (w : Word) N, n + w.length ≤ N →
      ∃ t steps, steps ≤ budget.eval N ∧
        middle.Runs (Function.update (only input w) count (List.replicate n true)) t steps ∧
        seedResult input error total t = semantic n w ∧ t output = [] ∧
        (∀ k, (t k).length ≤ N + 1))
    (w : Word) : ∃ t steps, steps ≤ 2 * w.length + 27 + budget.eval w.length ∧
      (seedRead input count error middle).Runs (only input w) t steps ∧
      seedResult input error total t = seedDimensionOf semantic w ∧ t output = [] ∧
      (∀ k, (t k).length ≤ w.length + 1) := by
  let r := (prefixResult (unary 9) w).1
  let flag := (prefixResult (unary 9) w).2
  have hlen : r.length ≤ w.length := prefixResult_length _ _
  let start := only input w
  have hi : start input = w := by simp [start, only]
  have he : start error = [] := only_other _ _ _ hie.symm
  obtain ⟨p, hp, hprefix⟩ := checkPrefix_run input error hie (unary 9) start
  have hp' : p ≤ 21 := by simpa [unary] using hp
  simp only [hi, he, start, only_update] at hprefix
  change (checkPrefix input error (unary 9)).Runs start
    (Function.update (only input r) error (if flag then [] else [true])) p at hprefix
  let N := w.length
  cases hflag : flag with
  | false =>
    let t := Function.update (only input r) error [true]
    rw [hflag] at hprefix
    have herror : (t error).head?.isSome = true := by simp [t]
    have hbody : (seedReadBody input count error middle).Runs t t 2 :=
      Code.Runs.yes herror (Code.Runs.action .skip t)
    have hs : ∀ k, (t k).length ≤ N + 1 :=
      stackLength_update _ _ _ _ (onlyLength _ _ _ (by omega)) (by simp [N])
    refine ⟨t, p + 2, by omega, Code.Runs.seq hprefix hbody, ?_, ?_, hs⟩
    · change seedResult input error total t =
        (if flag then (readUnary r).bind (fun (n, rest) => semantic n rest) else none)
      simp [seedResult, herror, hflag]
    · simp [t, only, heo.symm, hio.symm]
  | true =>
    rw [hflag] at hprefix
    have hx : only input r error = [] := only_other _ _ _ hie.symm
    have hex : Function.update (only input r) error [] = only input r := by
      calc
        _ = Function.update (only input r) error (only input r error) :=
          congrArg (Function.update (only input r) error) hx.symm
        _ = _ := Function.update_eq_self _ _
    simp only [ite_true, hex] at hprefix
    have herror : ((only input r) error).head?.isSome = false := by simp [hx]
    have hpure : seedDimensionOf semantic w = (readUnary r).bind (fun (n, rest) => semantic n rest) := by
      change (if flag then (readUnary r).bind (fun (n, rest) => semantic n rest) else none) = _
      simp [hflag]
    cases hread : readUnary r with
    | none =>
      let b := r.length
      let t := Function.update (Function.update (only input []) count (List.replicate b true))
        error [true]
      have hw := (readUnary_none_iff r).mp hread
      have hstep := readUnaryInto_none input count error hic hie hce (only input r) b
      have hxcount : only input r count = [] := only_other _ _ _ hic.symm
      simp only [hx, hxcount, List.append_nil, only_update] at hstep
      rw [← hw] at hstep
      have hstep' : (readUnaryInto input count error).Runs (only input r) t (2 * b + 3) := by
        unfold t
        rw [← hw]
        exact hstep
      have ht : (t error).head?.isSome = true := by simp [t]
      have h := Code.Runs.no (a := .action .skip) herror
        (Code.Runs.seq hstep' (Code.Runs.yes (b := middle) ht (Code.Runs.action .skip t)))
      have hsize : ∀ k, (t k).length ≤ N + 1 :=
        stackLength_update _ _ _ _ (stackLength_update _ _ _ _
          (onlyLength _ _ _ (by simp [N])) (by simp [b, N]; omega)) (by simp [N])
      refine ⟨t, p + (1 + ((2 * b + 3) + 2)), by dsimp [b]; omega,
        Code.Runs.seq hprefix h, ?_, ?_, hsize⟩
      · simp [seedResult, ht, hread, hpure]
      · simp [t, only, heo.symm, hco.symm, hio.symm]
    | some value =>
      obtain ⟨n, rest⟩ := value
      have hw : r = unary n ++ rest := readUnary_exact.mp hread
      have hsize : n + rest.length ≤ N := by
        have h := hlen
        simp only [hw, unary, List.length_append, List.length_replicate, List.length_singleton] at h
        exact (by dsimp [N]; omega)
      let t₀ := Function.update (only input rest) count (List.replicate n true)
      have hstep := readUnaryInto_some input count error hic (only input r) n rest
      have hxcount : only input r count = [] := only_other _ _ _ hic.symm
      simp only [hxcount, List.append_nil, only_update, ← hw] at hstep
      obtain ⟨t, steps, hsteps, hrun, hsem, hnil, hbnd⟩ := hmid n rest N hsize
      have ht : (t₀ error).head?.isSome = false := by simp [t₀, only, hce.symm, hie.symm]
      have h := Code.Runs.no (a := .action .skip) herror
        (Code.Runs.seq hstep (Code.Runs.no (a := .action .skip) ht hrun))
      refine ⟨t, p + (1 + ((2 * n + 3) + (1 + steps))), by dsimp [N] at *; omega,
        Code.Runs.seq hprefix h, ?_, hnil, hbnd⟩
      simp [hpure, hread, hsem]

private def seedReader (input count error total output : K) (keys : List K) (middle : Code K) :
    Code K :=
  .seq (seedRead input count error middle) (finishSeed input error total output keys)

private noncomputable def seedReaderBudget (payload : Polynomial Nat) (keys : Nat) : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  2 * X + 27 + payload + (3 * (X + 1) + 5 + ((2 * (X + 1) + 1) * Polynomial.C keys + 1))

private theorem seedReader_run (input count error total output : K) (keys : List K)
    (middle : Code K) (hic : input ≠ count) (hie : input ≠ error) (hce : count ≠ error)
    (hio : input ≠ output) (hco : count ≠ output) (heo : error ≠ output) (hto : total ≠ output)
    (hkeys : ∀ k : K, k ∈ keys ↔ k ≠ output)
    (budget : Polynomial Nat) (semantic : Nat → Word → Option Nat)
    (hmid : ∀ n (w : Word) N, n + w.length ≤ N →
      ∃ t steps, steps ≤ budget.eval N ∧
        middle.Runs (Function.update (only input w) count (List.replicate n true)) t steps ∧
        seedResult input error total t = semantic n w ∧ t output = [] ∧
        (∀ k, (t k).length ≤ N + 1))
    (w : Word) : ∃ steps ≤ (seedReaderBudget budget keys.length).eval w.length,
      (seedReader input count error total output keys middle).Runs (only input w)
        (only output (markedDimension (seedDimensionOf semantic w))) steps := by
  obtain ⟨t, p, hp, hr, hsemantic, hempty, hsize⟩ := seedRead_run input count error total output middle
    hic hie hce hio hco heo budget semantic hmid w
  obtain ⟨q, hq, hout⟩ := finishSeed_run input error total output keys hto hkeys t hempty _ hsize
  rw [hsemantic] at hout
  refine ⟨p + q, ?_, Code.Runs.seq hr hout⟩
  simp only [seedReaderBudget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  omega


/-- Emit the prime label once per coordinate in a prime block. The aggregate
stream is accumulated in reverse order, so later blocks can be prepended
with no scan of the labels already written. -/
private def appendCoordinateLabels (prime remaining labels scratch : K) : Code K :=
  repeatOnes remaining (.seq (copyStack prime labels scratch) (.action (.push labels false)))

private theorem appendCoordinateLabels_run (prime remaining labels scratch : K)
    (hpr : prime ≠ remaining) (hpl : prime ≠ labels) (hps : prime ≠ scratch)
    (hrl : remaining ≠ labels) (hrs : remaining ≠ scratch) (hls : labels ≠ scratch)
    (s : Store K) (p d : Nat) (hp : s prime = List.replicate p true) (hs : s scratch = []) :
    ∃ steps ≤ (6 * p + 5) * d + 1,
      (appendCoordinateLabels prime remaining labels scratch).Runs
        (Function.update s remaining (List.replicate d true))
        (Function.update (Function.update s labels (((List.replicate d p).flatMap unary).reverse ++ s labels))
          remaining []) steps := by
  let block := fun n => ((List.replicate n p).flatMap unary).reverse
  have hblock (n : Nat) : block (n + 1) = false :: (List.replicate p true ++ block n) := by
    simp [block, List.replicate_succ', unary, List.flatMap_append, List.reverse_append]
  let states := fun j => Function.update s labels (block (d - j) ++ s labels)
  let body := Code.seq (copyStack prime labels scratch) (.action (.push labels false))
  have hrun (j : Nat) (hj : j < d) :
      ∃ steps ≤ 6 * p + 3,
        body.Runs (Function.update (states (j + 1)) remaining (List.replicate j true ++ []))
          (Function.update (states j) remaining (List.replicate j true ++ [])) steps := by
    let u := Function.update (states (j + 1)) remaining (List.replicate j true ++ [])
    have hup : u prime = List.replicate p true := by simp [u, states, hpr, hpl, hp]
    have hus : u scratch = [] := by simp [u, states, hrs.symm, hls.symm, hs]
    have hul : u labels = block (d - (j + 1)) ++ s labels := by simp [u, states, hrl.symm]
    have hc := copyStack_run prime labels scratch hpl hps hls u hus
    rw [hup, List.length_replicate, hul] at hc
    let v := Function.update u labels (List.replicate p true ++ (block (d - (j + 1)) ++ s labels))
    have hpush := Code.Runs.action (.push labels false) v
    simp only [Action.perform, v, Function.update_self, Function.update_idem] at hpush
    have he : Function.update u labels
        (false :: (List.replicate p true ++ (block (d - (j + 1)) ++ s labels))) =
        Function.update (states j) remaining (List.replicate j true ++ []) := by
      have hindex : d - j = d - (j + 1) + 1 := by omega
      unfold u states
      rw [hindex, hblock, List.cons_append, List.append_assoc]
      rw [Function.update_comm hrl, Function.update_idem]
    rw [he] at hpush
    have h := Code.Runs.seq hc hpush
    exact ⟨6 * p + 3, le_rfl, h⟩
  obtain ⟨steps, hsteps, hr⟩ := repeatOnes_run remaining body d (6 * p + 3) []
    (by simp) states hrun
  have hstart : states d = s := by simp [states, block, Function.update_eq_self]
  have hstop : states 0 = Function.update s labels
      (((List.replicate d p).flatMap unary).reverse ++ s labels) := by simp [states, block]
  rw [hstart, hstop, List.append_nil] at hr
  exact ⟨steps, hsteps, hr⟩

/-- Append one expanded block and preserve the original dimension tally so
the same pair can still be checked by the header validator. -/
private def expandEntryLabels (prime dim remaining labels scratch : K) : Code K :=
  .seq (copyStack dim remaining scratch) (appendCoordinateLabels prime remaining labels scratch)

private theorem expandEntryLabels_run (prime dim remaining labels scratch : K)
    (hpr : prime ≠ remaining) (hpl : prime ≠ labels) (hps : prime ≠ scratch)
    (hrl : remaining ≠ labels) (hrs : remaining ≠ scratch) (hls : labels ≠ scratch)
    (hdr : dim ≠ remaining) (hds : dim ≠ scratch)
    (s : Store K) (p d : Nat) (hp : s prime = List.replicate p true)
    (hd : s dim = List.replicate d true) (hr : s remaining = []) (hs : s scratch = []) :
    ∃ steps ≤ (6 * p + 5) * d + 6 * d + 3,
      (expandEntryLabels prime dim remaining labels scratch).Runs s
        (Function.update s labels (((List.replicate d p).flatMap unary).reverse ++ s labels))
        steps := by
  have hcopy := copyStack_run dim remaining scratch hdr hds hrs s hs
  rw [hd, hr, List.append_nil, List.length_replicate] at hcopy
  obtain ⟨steps, hsteps, hemit⟩ :=
    appendCoordinateLabels_run prime remaining labels scratch hpr hpl hps hrl hrs hls s p d hp hs
  let t := Function.update s labels (((List.replicate d p).flatMap unary).reverse ++ s labels)
  have ht : t remaining = [] := by simp [t, hrl, hr]
  have he : Function.update t remaining [] = t := by
    calc
      _ = Function.update t remaining (t remaining) := congrArg (Function.update t remaining) ht.symm
      _ = _ := Function.update_eq_self _ _
  change (appendCoordinateLabels prime remaining labels scratch).Runs _ (Function.update t remaining []) _ at hemit
  rw [he] at hemit
  exact ⟨(6 * d + 2) + steps, by omega, Code.Runs.seq hcopy hemit⟩

end StackProgram

section PrimeValidation

/-- Trial division for a unary prime label. The trial range is bounded by
the length of that label. Positive-dimensional labels are checked separately
against the fixed set of prime divisors of the arity minus one. -/
def trialPrime (p : Nat) : Bool :=
  (decide (2 ≤ p)) && (List.range p).all (fun q => decide (2 ≤ q → p % q ≠ 0))

theorem trialPrime_eq (p : Nat) : trialPrime p = decide p.Prime := by
  apply Bool.eq_iff_iff.mpr
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  rw [Nat.prime_def_lt']
  exact and_congr_right fun _ => forall_congr' fun q => by
    rw [Nat.dvd_iff_mod_eq_zero]
    tauto

end PrimeValidation

namespace StackProgram

/-- Scratch registers for trial division without a bound on zero-dimensional
prime labels. The input register is retained and the answer is a single bit. -/
private inductive PrimeRegister
  | value | trials | divisor | beads | countdown | scratch | answer
  deriving DecidableEq

private abbrev PrimeFrame := PrimeRegister → Word
private abbrev tally (n : Nat) : Word := List.replicate n true

variable {K : Type} [DecidableEq K]

section RegisterFrame

variable {R : Type} (reg : R → K) (hinj : Function.Injective reg) (base : Store K)

private noncomputable def withFrame (v : R → Word) : Store K := by
  classical
  exact fun j => if h : ∃ i, reg i = j then v (Classical.choose h) else base j

include hinj

omit [DecidableEq K] in
@[simp] private theorem withFrame_get (v : R → Word) (i : R) :
    withFrame reg base v (reg i) = v i := by
  classical
  have h : ∃ j, reg j = reg i := ⟨i, rfl⟩
  exact (dite_eq_left h).trans (congrArg v (hinj (Classical.choose_spec h)))

variable [DecidableEq R]

private theorem withFrame_update (v : R → Word) (i : R) (w : Word) :
    Function.update (withFrame reg base v) (reg i) w =
      withFrame reg base (Function.update v i w) := by
  funext j
  classical
  by_cases h : ∃ k, reg k = j
  · obtain ⟨k, rfl⟩ := h
    by_cases hki : k = i
    · subst k
      simp [withFrame_get reg hinj]
    · simp [Function.update_of_ne hki, Function.update_of_ne (hinj.ne hki),
        withFrame_get reg hinj]
  · have hj : j ≠ reg i := fun e => h ⟨i, e.symm⟩
    simp [Function.update_of_ne hj, withFrame, h]

omit [DecidableEq K] [DecidableEq R] in
private theorem withFrame_initial (v : R → Word)
    (hv : ∀ i, base (reg i) = v i) :
    withFrame reg base v = base := by
  funext j
  classical
  by_cases h : ∃ k, reg k = j
  · obtain ⟨k, rfl⟩ := h
    rw [withFrame_get reg hinj, hv]
  · simp [withFrame, h]

end RegisterFrame

section RegisterActions

variable {R : Type} [DecidableEq R] (reg : R → K) (hinj : Function.Injective reg) (base : Store K)

include hinj

private theorem framePush_run (v : R → Word) (i : R) (b : Bool) :
    (Code.action (.push (reg i) b)).Runs (withFrame reg base v)
      (withFrame reg base (Function.update v i (b :: v i))) 1 := by
  simpa only [Action.perform, withFrame_get reg hinj, withFrame_update reg hinj] using
    Code.Runs.action (.push (reg i) b) (withFrame reg base v)

private theorem framePop_run (v : R → Word) (i : R) :
    (Code.action (.pop (reg i))).Runs (withFrame reg base v)
      (withFrame reg base (Function.update v i (v i).tail)) 1 := by
  simpa only [Action.perform, withFrame_get reg hinj, withFrame_update reg hinj] using
    Code.Runs.action (.pop (reg i)) (withFrame reg base v)

private theorem frameClear_run (v : R → Word) (i : R) :
    (clearStack (reg i)).Runs (withFrame reg base v)
      (withFrame reg base (Function.update v i [])) (2 * (v i).length + 1) := by
  simpa only [withFrame_get reg hinj, withFrame_update reg hinj] using
    clearStack_run (reg i) (withFrame reg base v)

end RegisterActions

variable (reg : PrimeRegister → K) (hinj : Function.Injective reg) (base : Store K)

include hinj

private def modCountdown (q i : Nat) : Nat :=
  if i % q = 0 then 0 else q - i % q

omit [DecidableEq K] hinj in
private theorem modCountdown_lt {q : Nat} (hq : 0 < q) (i : Nat) :
    modCountdown q i < q := by
  unfold modCountdown
  split <;> omega

omit [DecidableEq K] hinj in
private theorem modCountdown_zero {q : Nat} (hq : 0 < q) (i : Nat) :
    modCountdown q i = 0 ↔ i % q = 0 := by
  have h := Nat.mod_lt i hq
  unfold modCountdown
  split <;> omega

omit [DecidableEq K] hinj in
private theorem modCountdown_succ {q : Nat} (hq : 2 ≤ q) (i : Nat) :
    modCountdown q (i + 1) =
      (if modCountdown q i = 0 then q else modCountdown q i) - 1 := by
  have hi : i % q < q := Nat.mod_lt _ (by omega)
  have hmod : (i + 1) % q = (i % q + 1) % q := by
    rw [Nat.add_mod i 1 q, Nat.mod_eq_of_lt (show 1 < q by omega)]
  by_cases he : i % q = 0
  · simp [modCountdown, hmod, he, Nat.mod_eq_of_lt (show 1 < q by omega)]
  · by_cases hs : i % q + 1 = q
    · simp only [modCountdown, hmod, hs, Nat.mod_self, ite_eq_right he]
      have hh : q - i % q = 1 := by omega
      simp [hh]
    · have ht : i % q + 1 < q := by omega
      simp only [modCountdown, hmod, Nat.mod_eq_of_lt ht, ite_eq_right he]
      have hu : q - i % q ≠ 0 := by omega
      simp [hu]
      omega

/-- Advance a cyclic unary countdown by one mark. An empty tally is refilled
from the divisor before the mark is removed. -/
private def countdownStep : Code K :=
  .seq (.test (reg .countdown) Option.isSome (.action .skip)
      (copyStack (reg .divisor) (reg .countdown) (reg .scratch)))
    (.action (.pop (reg .countdown)))

omit [DecidableEq K] hinj in
private theorem tally_tail (n : Nat) : (tally n).tail = tally (n - 1) := by
  cases n <;> simp [List.replicate_succ]

omit [DecidableEq K] hinj in
private theorem tally_head (n : Nat) : (tally n).head?.isSome = decide (n ≠ 0) := by
  cases n <;> simp [List.replicate_succ]

private theorem countdownStep_run (v : PrimeFrame) {q : Nat} (hq : 2 ≤ q) (i : Nat)
    (hv : v .divisor = tally q) (hs : v .scratch = [])
    (hc : v .countdown = tally (modCountdown q i)) :
    ∃ steps ≤ 6 * q + 4,
      (countdownStep reg).Runs (withFrame reg base v)
        (withFrame reg base
          (Function.update v .countdown (tally (modCountdown q (i + 1))))) steps := by
  let s := withFrame reg base v
  let d := modCountdown q i
  change v .countdown = tally d at hc
  have hg : (s (reg .countdown)).head?.isSome = decide (d ≠ 0) := by
    change ((withFrame reg base v) (reg .countdown)).head?.isSome = _
    rw [withFrame_get reg hinj, hc, tally_head]
  have hnext := modCountdown_succ hq i
  change modCountdown q (i + 1) = (if d = 0 then q else d) - 1 at hnext
  rw [hnext]
  by_cases hzero : d = 0
  · simp only [hzero, ite_eq_left]
    have hcopy := copyStack_run (reg .divisor) (reg .countdown) (reg .scratch)
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) s
      (by simp [s, withFrame_get reg hinj, hs])
    simp only [s, withFrame_get reg hinj, hv, hc, hzero, List.replicate_zero,
      List.append_nil, List.length_replicate, withFrame_update reg hinj] at hcopy
    have htest := Code.Runs.no (k := reg .countdown) (f := Option.isSome) (a := .action .skip) (by simpa [hzero] using hg) hcopy
    have hpop := Code.Runs.action (.pop (reg .countdown))
      (withFrame reg base (Function.update v .countdown (tally q)))
    simp only [Action.perform, withFrame_get reg hinj, Function.update_self,
      tally_tail, withFrame_update reg hinj, Function.update_idem] at hpop
    exact ⟨1 + (6 * q + 2) + 1, by omega, Code.Runs.seq htest hpop⟩
  · simp only [hzero]
    have htest := Code.Runs.yes (k := reg .countdown) (f := Option.isSome) (b := copyStack (reg .divisor) (reg .countdown) (reg .scratch))
      (by simpa [hzero] using hg) (Code.Runs.action .skip s)
    have hpop := Code.Runs.action (.pop (reg .countdown)) s
    simp only [s, Action.perform, withFrame_get reg hinj, hc, tally_tail,
      withFrame_update reg hinj] at hpop
    exact ⟨1 + 1 + 1, by omega, Code.Runs.seq htest hpop⟩

private def measureRemainder : Code K := repeatOnes (reg .beads) (countdownStep reg)

private theorem measureRemainder_run (v : PrimeFrame) {q : Nat} (hq : 2 ≤ q) (p : Nat)
    (hv : v .divisor = tally q) (hs : v .scratch = []) :
    ∃ steps ≤ (6 * q + 6) * p + 1,
      (measureRemainder reg).Runs
        (withFrame reg base (Function.update (Function.update v .countdown []) .beads (tally p)))
        (withFrame reg base (Function.update
          (Function.update v .countdown (tally (modCountdown q p))) .beads [])) steps := by
  let vj := fun j => Function.update v .countdown (tally (modCountdown q (p - j)))
  let sj := fun j => withFrame reg base (vj j)
  have body (j : Nat) (hj : j < p) : ∃ steps ≤ 6 * q + 4,
      (countdownStep reg).Runs (Function.update (sj (j + 1)) (reg .beads) (tally j ++ []))
        (Function.update (sj j) (reg .beads) (tally j ++ [])) steps := by
    let w := Function.update (vj (j + 1)) .beads (tally j)
    have hidx : p - (j + 1) + 1 = p - j := by omega
    obtain ⟨steps, hsteps, hrun⟩ :=
      countdownStep_run reg hinj base w hq (p - (j + 1))
        (by simpa [w, vj] using hv) (by simpa [w, vj] using hs) (by simp [w, vj])
    have hswap : Function.update w .countdown (tally (modCountdown q (p - j))) =
        Function.update (vj j) .beads (tally j) := by
      dsimp [w, vj]
      rw [Function.update_comm (by decide : PrimeRegister.beads ≠ .countdown),
        Function.update_idem]
    rw [hidx, hswap] at hrun
    exact ⟨steps, hsteps, by simpa [sj, List.append_nil, withFrame_update reg hinj, w] using hrun⟩
  obtain ⟨steps, hsteps, hrun⟩ :=
    repeatOnes_run (reg .beads) (countdownStep reg) p (6 * q + 4) [] (by simp) sj body
  exact ⟨steps, hsteps, by
    simpa [sj, vj, measureRemainder, List.append_nil, withFrame_update reg hinj,
      modCountdown] using hrun⟩


private theorem primeCopy_run (v : PrimeFrame) (i j : PrimeRegister)
    (hij : i ≠ j) (his : i ≠ .scratch) (hjs : j ≠ .scratch) (hs : v .scratch = []) :
    (copyStack (reg i) (reg j) (reg .scratch)).Runs (withFrame reg base v)
      (withFrame reg base (Function.update v j (v i ++ v j))) (6 * (v i).length + 2) := by
  simpa only [withFrame_get reg hinj, withFrame_update reg hinj] using
    copyStack_run (reg i) (reg j) (reg .scratch) (hinj.ne hij) (hinj.ne his) (hinj.ne hjs)
      (withFrame reg base v) (by rw [withFrame_get reg hinj, hs])

private def testDivisor : Code K :=
  .seq (copyStack (reg .value) (reg .beads) (reg .scratch)) (.seq (measureRemainder reg)
    (.test (reg .countdown) Option.isSome (clearStack (reg .countdown))
      (.seq (.action (.pop (reg .answer))) (.action (.push (reg .answer) false)))))

private def divisorCost (p q : Nat) : Nat := 6 * p + (6 * q + 6) * p + 2 * q + 6

private theorem testDivisor_run (v : PrimeFrame) {p q : Nat} (hq : 2 ≤ q) (ok : Bool)
    (hv : v .value = tally p) (hd : v .divisor = tally q)
    (hb : v .beads = []) (hc : v .countdown = []) (hs : v .scratch = [])
    (ho : v .answer = [ok]) :
    ∃ steps ≤ divisorCost p q,
      (testDivisor reg).Runs (withFrame reg base v)
        (withFrame reg base
          (Function.update v .answer [ok && decide (p % q ≠ 0)])) steps := by
  have hcopy := primeCopy_run reg hinj base v .value .beads
    (by decide) (by decide) (by decide) hs
  rw [hv, hb, List.append_nil, List.length_replicate] at hcopy
  obtain ⟨steps, ht, hrun⟩ := measureRemainder_run reg hinj base v hq p hd hs
  have hcId : Function.update v .countdown [] = v := Function.update_eq_self_iff.mpr hc.symm
  rw [hcId] at hrun
  let rem := modCountdown q p
  let w := Function.update v .countdown (tally rem)
  have hw : Function.update w .beads [] = w := by
    apply Function.update_eq_self_iff.mpr
    simpa [w] using hb.symm
  change (measureRemainder reg).Runs _ (withFrame reg base (Function.update w .beads [])) _ at hrun
  rw [hw] at hrun
  have hsq : 0 < q := by omega
  have hguard : ((withFrame reg base w) (reg .countdown)).head?.isSome = decide (rem ≠ 0) := by
    simp only [w, withFrame_get reg hinj, Function.update_self, tally_head]
  by_cases h : p % q = 0
  · have hr : rem = 0 := (modCountdown_zero hsq p).mpr h
    have he : w = v := by simp [w, hr, hcId]
    rw [he] at hrun hguard
    have hpop := framePop_run reg hinj base v .answer
    rw [ho, List.tail_cons] at hpop
    have hpush := framePush_run reg hinj base (Function.update v .answer []) .answer false
    simp only [Function.update_self, Function.update_idem] at hpush
    have hstop := Code.Runs.no (k := reg .countdown) (f := Option.isSome) (a := clearStack (reg .countdown))
      (by simpa [hr] using hguard) (Code.Runs.seq hpop hpush)
    refine ⟨6 * p + 2 + (steps + (1 + (1 + 1))), ?_, ?_⟩
    · unfold divisorCost
      omega
    · simpa [testDivisor, h] using Code.Runs.seq hcopy (Code.Runs.seq hrun hstop)
  · have hr : rem ≠ 0 := mt (modCountdown_zero hsq p).mp h
    have hclear := frameClear_run reg hinj base w .countdown
    simp only [w, Function.update_self, List.length_replicate, Function.update_idem, hcId] at hclear
    have hstop := Code.Runs.yes (k := reg .countdown) (f := Option.isSome)
      (b := .seq (.action (.pop (reg .answer))) (.action (.push (reg .answer) false)))
      (by simpa [hr] using hguard) (by simpa [w] using hclear)
    have hout : Function.update v .answer [ok && decide (p % q ≠ 0)] = v := by
      rw [decide_eq_true h, Bool.and_true]
      exact Function.update_eq_self_iff.mpr ho.symm
    refine ⟨6 * p + 2 + (steps + (1 + (2 * rem + 1))), ?_, ?_⟩
    · have hh := modCountdown_lt hsq p
      unfold divisorCost
      change rem < q at hh
      omega
    · rw [hout]
      exact Code.Runs.seq hcopy (Code.Runs.seq hrun hstop)


private def nondivisors (p : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => nondivisors p n && decide (p % (2 + n) ≠ 0)

omit [DecidableEq K] hinj in
private theorem nondivisors_true (p n : Nat) :
    nondivisors p n = true ↔ ∀ q, 2 ≤ q → q < 2 + n → p % q ≠ 0 := by
  induction n with
  | zero =>
    simp [nondivisors]
    intro q hq hlt
    omega
  | succ n ih =>
    rw [nondivisors, Bool.and_eq_true, ih, decide_eq_true_eq]
    constructor
    · rintro ⟨hprev, hlast⟩ q hlow hhigh
      by_cases hq : q = 2 + n
      · simpa [hq] using hlast
      · exact hprev q hlow (by omega)
    · intro h
      exact ⟨fun q hq hqn => h q hq (by omega), h (2 + n) (by omega) (by omega)⟩

omit [DecidableEq K] hinj in
private theorem nondivisors_prime (p : Nat) :
    (decide (2 ≤ p) && nondivisors p (p - 2)) = decide p.Prime := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, nondivisors_true, Nat.prime_def_lt']
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨hp, fun q hq hlt => Nat.dvd_iff_mod_eq_zero.not.mpr (hd q hq (by omega))⟩
  · rintro ⟨hp, hd⟩
    exact ⟨hp, fun q hq hlt => Nat.dvd_iff_mod_eq_zero.not.mp (hd q hq (by omega))⟩

private def allDivisors : Code K :=
  repeatOnes (reg .trials) (.seq (testDivisor reg) (.action (.push (reg .divisor) true)))

private def divisorLoopFrame (v : PrimeFrame) (p i : Nat) (ok : Bool) : PrimeFrame :=
  Function.update (Function.update v .divisor (tally (2 + i)))
    .answer [ok && nondivisors p i]

private theorem allDivisors_run (v : PrimeFrame) (p n : Nat) (ok : Bool)
    (hv : v .value = tally p) (hb : v .beads = []) (hc : v .countdown = [])
    (hs : v .scratch = []) :
    ∃ steps ≤ (divisorCost p (2 + n) + 3) * n + 1,
      (allDivisors reg).Runs
        (withFrame reg base (Function.update (divisorLoopFrame v p 0 ok) .trials (tally n)))
        (withFrame reg base (Function.update (divisorLoopFrame v p n ok) .trials [])) steps := by
  let vj := fun j => divisorLoopFrame v p (n - j) ok
  let sj := fun j => withFrame reg base (vj j)
  let B := divisorCost p (2 + n) + 1
  have body (j : Nat) (hj : j < n) : ∃ steps ≤ B,
      (Code.seq (testDivisor reg) (.action (.push (reg .divisor) true))).Runs
        (Function.update (sj (j + 1)) (reg .trials) (tally j ++ []))
        (Function.update (sj j) (reg .trials) (tally j ++ [])) steps := by
    let i := n - (j + 1)
    let w := Function.update (vj (j + 1)) .trials (tally j)
    have hi : n - j = i + 1 := by dsimp [i]; omega
    obtain ⟨steps, hcost, hrun⟩ :=
      testDivisor_run reg hinj base w (p := p) (q := 2 + i) (by omega)
        (ok && nondivisors p i)
        (by simpa [w, vj, divisorLoopFrame] using hv) (by simp [w, vj, divisorLoopFrame, i])
        (by simpa [w, vj, divisorLoopFrame] using hb)
        (by simpa [w, vj, divisorLoopFrame] using hc)
        (by simpa [w, vj, divisorLoopFrame] using hs) (by simp [w, vj, divisorLoopFrame, i])
    let u := Function.update w .answer [ok && nondivisors p i && decide (p % (2 + i) ≠ 0)]
    change (testDivisor reg).Runs _ (withFrame reg base u) _ at hrun
    have hpush := framePush_run reg hinj base u .divisor true
    have hu : u .divisor = tally (2 + i) := by simp [u, w, vj, divisorLoopFrame, i]
    rw [hu, ← List.replicate_succ] at hpush
    have hfin : Function.update u .divisor (tally ((2 + i) + 1)) =
        Function.update (vj j) .trials (tally j) := by
      dsimp [u, w, vj]
      rw [hi]
      funext k
      cases k <;> simp [divisorLoopFrame, nondivisors, i, Bool.and_assoc, Nat.add_assoc]
    rw [hfin] at hpush
    have hmono : divisorCost p (2 + i) ≤ divisorCost p (2 + n) := by
      unfold divisorCost
      have hle : 2 + i ≤ 2 + n := by dsimp [i]; omega
      have hmul := Nat.mul_le_mul_right p (show 6 * (2 + i) + 6 ≤ 6 * (2 + n) + 6 by omega)
      omega
    exact ⟨steps + 1, by dsimp [B]; omega, by
      simpa [sj, withFrame_update reg hinj, w] using Code.Runs.seq hrun hpush⟩
  obtain ⟨steps, hcost, hrun⟩ := repeatOnes_run (reg .trials) _ n B [] (by simp) sj body
  refine ⟨steps, ?_, ?_⟩
  · simpa [B, Nat.add_assoc] using hcost
  · simpa [allDivisors, sj, vj, withFrame_update reg hinj] using hrun

private def startDivisors : Code K :=
  .seq (copyStack (reg .value) (reg .trials) (reg .scratch))
    (.seq (.action (.pop (reg .trials)))
      (.test (reg .trials) Option.isSome
        (.seq (.action (.pop (reg .trials))) (.action (.push (reg .answer) true)))
        (.action (.push (reg .answer) false))))

private theorem startDivisors_run (v : PrimeFrame) (p : Nat)
    (hv : v .value = tally p) (ht : v .trials = []) (hs : v .scratch = []) (ha : v .answer = []) :
    ∃ steps ≤ 6 * p + 6,
      (startDivisors reg).Runs (withFrame reg base v)
        (withFrame reg base (Function.update
          (Function.update v .trials (tally (p - 2))) .answer [decide (2 ≤ p)])) steps := by
  have hcopy := primeCopy_run reg hinj base v .value .trials
    (by decide) (by decide) (by decide) hs
  rw [hv, ht, List.append_nil, List.length_replicate] at hcopy
  let v₁ := Function.update v .trials (tally p)
  let v₂ := Function.update v .trials (tally (p - 1))
  have hp := framePop_run reg hinj base v₁ .trials
  simp only [v₁, Function.update_self, tally_tail, Function.update_idem] at hp
  change (Code.action (.pop (reg .trials))).Runs _ (withFrame reg base v₂) _ at hp
  have hg : ((withFrame reg base v₂) (reg .trials)).head?.isSome =
      decide (p - 1 ≠ 0) := by
    simp only [withFrame_get reg hinj, v₂, Function.update_self, tally_head]
  by_cases hlarge : 2 ≤ p
  · have hne : p - 1 ≠ 0 := by omega
    have hpop := framePop_run reg hinj base v₂ .trials
    have hsub : p - 1 - 1 = p - 2 := by omega
    simp only [v₂, Function.update_self, tally_tail, Function.update_idem, hsub] at hpop
    have hpush := framePush_run reg hinj base
      (Function.update v .trials (tally (p - 2))) .answer true
    simp only [Function.update_of_ne (by decide : PrimeRegister.answer ≠ .trials), ha] at hpush
    have htest := Code.Runs.yes (k := reg .trials) (f := Option.isSome)
      (b := .action (.push (reg .answer) false))
      (by simpa [hne] using hg) (Code.Runs.seq hpop hpush)
    refine ⟨6 * p + 2 + (1 + (1 + (1 + 1))), by omega, ?_⟩
    simpa [startDivisors, hlarge] using Code.Runs.seq hcopy (Code.Runs.seq hp htest)
  · have hzero : p - 1 = p - 2 := by omega
    have hguard : p - 1 = 0 := by omega
    have hpush := framePush_run reg hinj base v₂ .answer false
    have hv₂ : v₂ .answer = [] := by simpa [v₂] using ha
    rw [hv₂] at hpush
    have htest := Code.Runs.no (k := reg .trials) (f := Option.isSome)
      (a := .seq (.action (.pop (reg .trials))) (.action (.push (reg .answer) true)))
      (by simpa [hguard] using hg) hpush
    refine ⟨6 * p + 2 + (1 + (1 + 1)), by omega, ?_⟩
    simpa [startDivisors, hlarge, hzero, v₂] using Code.Runs.seq hcopy (Code.Runs.seq hp htest)


/-- Trial division from 2 through the input prime label minus one. Every
trial counts the input marks once, cyclically reloading a unary divisor.
All scratch registers are returned empty. -/
private def primeCode : Code K :=
  .seq (startDivisors reg)
    (.seq (.action (.push (reg .divisor) true))
      (.seq (.action (.push (reg .divisor) true))
        (.seq (allDivisors reg) (clearStack (reg .divisor)))))

private def primeTimeBound (p : Nat) : Nat := (divisorCost p (p + 2) + 3) * p + 8 * p + 16

omit [DecidableEq K] hinj in
private theorem primeTimeBound_eq (p : Nat) :
    primeTimeBound p = 6 * p ^ 3 + 26 * p ^ 2 + 21 * p + 16 := by
  unfold primeTimeBound divisorCost
  ring

omit [DecidableEq K] hinj in
private theorem primeTimeBound_mono : Monotone primeTimeBound := by
  intro p q hpq
  rw [primeTimeBound_eq, primeTimeBound_eq]
  gcongr

private theorem primeCode_run (p : Nat) (hvalue : base (reg .value) = tally p)
    (hscratch : ∀ i ≠ .value, base (reg i) = []) :
    ∃ steps ≤ primeTimeBound p,
      (primeCode reg).Runs base (Function.update base (reg .answer) [decide p.Prime]) steps := by
  let v : PrimeFrame := fun | .value => tally p | _ => []
  let n := p - 2
  let ok : Bool := decide (2 ≤ p)
  let started := Function.update (Function.update v .trials (tally n)) .answer [ok]
  let one := Function.update started .divisor [true]
  let ready := Function.update (divisorLoopFrame v p 0 ok) .trials (tally n)
  let divided := Function.update (divisorLoopFrame v p n ok) .trials []
  have hb : withFrame reg base v = base := by
    apply withFrame_initial reg hinj
    intro i
    cases i
    · exact hvalue
    all_goals exact hscratch _ (by decide)
  obtain ⟨tstart, hstart, initial⟩ := startDivisors_run reg hinj base v p rfl rfl rfl rfl
  change (startDivisors reg).Runs (withFrame reg base v) (withFrame reg base started) _ at initial
  rw [hb] at initial
  have hpush₁ := framePush_run reg hinj base started .divisor true
  have hds : started .divisor = [] := by simp [started, v]
  rw [hds] at hpush₁
  change (Code.action (.push (reg .divisor) true)).Runs _ (withFrame reg base one) _ at hpush₁
  have hpush₂ := framePush_run reg hinj base one .divisor true
  have hone : one .divisor = [true] := Function.update_self _ _ _
  rw [hone] at hpush₂
  have hready : Function.update one .divisor [true, true] = ready := by
    funext i
    cases i <;> simp [one, started, ready, v, divisorLoopFrame, nondivisors, List.replicate_succ]
  rw [hready] at hpush₂
  obtain ⟨tloop, htloop, hloop⟩ := allDivisors_run reg hinj base v p n ok rfl rfl rfl rfl
  change (allDivisors reg).Runs (withFrame reg base ready) (withFrame reg base divided) _ at hloop
  have hclear := frameClear_run reg hinj base divided .divisor
  have hlen : (divided .divisor).length = 2 + n := by simp [divided, divisorLoopFrame]
  rw [hlen] at hclear
  have he : Function.update divided .divisor [] =
      Function.update v .answer [decide p.Prime] := by
    have hprime : (ok && nondivisors p n) = decide p.Prime := nondivisors_prime p
    funext i
    cases i <;> simp [divided, v, divisorLoopFrame, hprime]
  rw [he, ← withFrame_update reg hinj base v .answer, hb] at hclear
  refine ⟨tstart + (1 + (1 + (tloop + (2 * (2 + n) + 1)))), ?_,
    Code.Runs.seq initial (Code.Runs.seq hpush₁ (Code.Runs.seq hpush₂ (Code.Runs.seq hloop hclear)))⟩
  have hn : n ≤ p := by dsimp [n]; omega
  have hmono : divisorCost p (2 + n) ≤ divisorCost p (p + 2) := by
    unfold divisorCost
    have hmul := Nat.mul_le_mul_right p (show 6 * (2 + n) + 6 ≤ 6 * (p + 2) + 6 by omega)
    omega
  have hprod := Nat.mul_le_mul (Nat.add_le_add_right hmono 3) hn
  unfold primeTimeBound
  omega

end StackProgram

namespace StackProgram

variable {K : Type} [DecidableEq K]

/-- Read one raw selection bit for each unary mark. Missing bits are counted
on the error stack. The selected bits accumulate in reverse order. -/
private def collectMask (input count reverseMask error : K) : Code K :=
  repeatOnes count (.test input Option.isSome (.action (.move input reverseMask))
    (.action (.push error true)))

private def maskStore (input count reverseMask error : K) (s : Store K)
    (w mask errors : Word) (d : Nat) : Store K :=
  Function.update (Function.update (Function.update (Function.update s input w)
    reverseMask mask) error errors) count (List.replicate d true)

private theorem collectMask_run (input count reverseMask error : K)
    (hic : input ≠ count) (hir : input ≠ reverseMask) (hie : input ≠ error)
    (hcr : count ≠ reverseMask) (hce : count ≠ error) (hre : reverseMask ≠ error)
    (s : Store K) (w mask errors : Word) (d : Nat) :
    (collectMask input count reverseMask error).Runs
      (maskStore input count reverseMask error s w mask errors d)
      (maskStore input count reverseMask error s (w.drop d) ((w.take d).reverse ++ mask)
        (List.replicate (d - w.length) true ++ errors) 0) (4 * d + 1) := by
  induction d generalizing w mask errors with
  | zero =>
    simp only [collectMask, repeatOnes, Nat.mul_zero, Nat.zero_add, Nat.zero_sub,
      List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append, List.replicate_zero]
    apply Code.Runs.stop
    simp [maskStore]
  | succ d ih =>
    let t := maskStore input count reverseMask error s w mask errors d
    have hpop := Code.Runs.action (.pop count)
      (maskStore input count reverseMask error s w mask errors (d + 1))
    simp only [Action.perform, maskStore, Function.update_self, Function.update_idem,
      List.replicate_succ, List.tail_cons] at hpop
    have hg : ((maskStore input count reverseMask error s w mask errors (d + 1) count).head?
        == some true) = true := by simp [maskStore, List.replicate_succ]
    cases w with
    | nil =>
      have hcond : (t input).head?.isSome = false := by
        simp [t, maskStore, hic, hir, hie]
      have hpush := Code.Runs.action (.push error true) t
      have he : (Action.push error true).perform t =
          maskStore input count reverseMask error s [] mask (true :: errors) d := by
        have ht : t error = errors := by simp [t, maskStore, hce.symm]
        simp only [Action.perform, ht]
        simp only [t, maskStore]
        rw [Function.update_comm hce, Function.update_idem]
      rw [he] at hpush
      have hstep := Code.Runs.no (k := input) (f := Option.isSome)
        (a := .action (.move input reverseMask)) hcond hpush
      have hrest := ih [] mask (true :: errors)
      have hrun := Code.Runs.again (k := count) (f := (· == some true)) hg (Code.Runs.seq hpop hstep) hrest
      have hcost : 1 + (1 + (1 + 1)) + (4 * d + 1) = 4 * (d + 1) + 1 := by omega
      rw [hcost] at hrun
      simpa [collectMask, repeatOnes, List.replicate_succ', List.append_assoc] using hrun
    | cons b rest =>
      have hcond : (t input).head?.isSome = true := by simp [t, maskStore, hic, hir, hie]
      have hmove := Code.Runs.action (.move input reverseMask) t
      have he : (Action.move input reverseMask).perform t =
          maskStore input count reverseMask error s rest (b :: mask) errors d := by
        have ht : t input = b :: rest := by simp [t, maskStore, hic, hir, hie]
        have hm : (Function.update t input rest) reverseMask = mask := by
          simp [t, maskStore, hir.symm, hcr.symm, hre]
        simp only [Action.perform, ht, hm]
        simp only [t, maskStore]
        rw [Function.update_comm hic.symm, Function.update_comm hie.symm,
          Function.update_comm hir.symm, Function.update_idem]
        rw [Function.update_comm hcr, Function.update_comm hre.symm, Function.update_idem]
      rw [he] at hmove
      have hstep := Code.Runs.yes (k := input) (f := Option.isSome)
        (b := .action (.push error true)) hcond hmove
      have hrest := ih rest (b :: mask) errors
      have hrun := Code.Runs.again (k := count) (f := (· == some true)) hg (Code.Runs.seq hpop hstep) hrest
      have hcost : 1 + (1 + (1 + 1)) + (4 * d + 1) = 4 * (d + 1) + 1 := by omega
      rw [hcost] at hrun
      simpa [collectMask, repeatOnes, List.append_assoc] using hrun

/-- Extract a raw membership mask into its own stack in coordinate order. -/
private def copyMask (input count dest reverseMask error : K) : Code K :=
  .seq (collectMask input count reverseMask error) (moveStack reverseMask dest)

private theorem copyMask_run (input count dest reverseMask error : K)
    (hic : input ≠ count) (hir : input ≠ reverseMask) (hie : input ≠ error)
    (hcr : count ≠ reverseMask) (hce : count ≠ error) (hre : reverseMask ≠ error)
    (hid : input ≠ dest) (hcd : count ≠ dest) (hrd : reverseMask ≠ dest) (hed : error ≠ dest)
    (s : Store K) (d : Nat) (hcount : s count = List.replicate d true)
    (hrev : s reverseMask = []) (herr : s error = []) (hdest : s dest = []) :
    ∃ cost ≤ 6 * d + 2,
      (copyMask input count dest reverseMask error).Runs s
        (Function.update (Function.update (Function.update (Function.update s input
          ((s input).drop d)) count []) error (List.replicate (d - (s input).length) true))
          dest ((s input).take d)) cost := by
  let w := s input
  let missing := List.replicate (d - w.length) true
  let v := maskStore input count reverseMask error s (w.drop d) ((w.take d).reverse) missing 0
  have hscan := collectMask_run input count reverseMask error hic hir hie hcr hce hre s w [] [] d
  simp only [List.append_nil] at hscan
  change (collectMask input count reverseMask error).Runs
    (maskStore input count reverseMask error s w [] [] d) v (4 * d + 1) at hscan
  have hinit : maskStore input count reverseMask error s w [] [] d = s := by
    have hr : Function.update s reverseMask [] = s := Function.update_eq_self_iff.mpr hrev.symm
    have he : Function.update s error [] = s := Function.update_eq_self_iff.mpr herr.symm
    have hc : Function.update s count (List.replicate d true) = s :=
      Function.update_eq_self_iff.mpr hcount.symm
    rw [maskStore, Function.update_eq_self, hr, he, hc]
  rw [hinit] at hscan
  have hmove := moveStack_run reverseMask dest hrd v
  have hr : v reverseMask = (w.take d).reverse := by simp [v, maskStore, hcr.symm, hre]
  have hd : v dest = [] := by
    simp [v, maskStore, hid.symm, hcd.symm, hrd.symm, hed.symm, hdest]
  rw [hr, hd, List.length_reverse, List.reverse_reverse, List.append_nil] at hmove
  have hfin : Function.update v reverseMask [] =
      Function.update (Function.update (Function.update s input (w.drop d)) count []) error missing := by
    simp only [v, maskStore, List.replicate_zero]
    have hclean : Function.update (Function.update s input (w.drop d)) reverseMask [] =
        Function.update s input (w.drop d) :=
      Function.update_eq_self_iff.mpr (by simp [hir.symm, hrev])
    rw [Function.update_comm hcr, Function.update_comm hre.symm, Function.update_idem,
      hclean, Function.update_comm hce.symm]
  rw [hfin] at hmove
  refine ⟨(4 * d + 1) + (2 * (w.take d).length + 1), ?_, Code.Runs.seq hscan hmove⟩
  have ht : (w.take d).length ≤ d := by simp
  omega

end StackProgram

namespace StackProgram

variable {K : Type} [DecidableEq K]

private inductive ScalarRegister
  | input | labels | emitted | errors | val | prime | temporary
  deriving DecidableEq

private abbrev ScalarFrame := ScalarRegister → Word

private def scalarFrame (w labels emitted errors val prime temporary : Word) : ScalarFrame
  | .input => w
  | .labels => labels
  | .emitted => emitted
  | .errors => errors
  | .val => val
  | .prime => prime
  | .temporary => temporary

private theorem scalarFrame_update (w l o e v p f : Word) (r : ScalarRegister) (x : Word) :
    Function.update (scalarFrame w l o e v p f) r x =
      match r with
      | .input => scalarFrame x l o e v p f
      | .labels => scalarFrame w x o e v p f
      | .emitted => scalarFrame w l x e v p f
      | .errors => scalarFrame w l o x v p f
      | .val => scalarFrame w l o e x p f
      | .prime => scalarFrame w l o e v x f
      | .temporary => scalarFrame w l o e v p x := by
  cases r <;> funext j <;> cases j <;> rfl

variable (reg : ScalarRegister → K) (hinj : Function.Injective reg) (s : Store K)

include hinj

private theorem scalarRead_some (v : ScalarFrame) (a b : ScalarRegister)
    (hab : a ≠ b) (n : Nat) (w : Word) (ha : v a = unary n ++ w) :
    (readUnaryInto (reg a) (reg b) (reg .temporary)).Runs (withFrame reg s v)
      (withFrame reg s (Function.update (Function.update v a w) b (tally n ++ v b)))
      (2 * n + 3) := by
  have h := readUnaryInto_some (reg a) (reg b) (reg .temporary) (hinj.ne hab)
    (withFrame reg s v) n w
  simpa only [withFrame_update reg hinj, withFrame_get reg hinj, ← ha, Function.update_eq_self]
    using h

private theorem scalarRead_none (v : ScalarFrame) (a b : ScalarRegister)
    (hab : a ≠ b) (haf : a ≠ .temporary) (hbf : b ≠ .temporary)
    (n : Nat) (ha : v a = tally n) :
    (readUnaryInto (reg a) (reg b) (reg .temporary)).Runs (withFrame reg s v)
      (withFrame reg s (Function.update (Function.update (Function.update v a []) b
        (tally n ++ v b)) .temporary (true :: v .temporary))) (2 * n + 3) := by
  have h := readUnaryInto_none (reg a) (reg b) (reg .temporary) (hinj.ne hab)
    (hinj.ne haf) (hinj.ne hbf) (withFrame reg s v) n
  simpa only [withFrame_update reg hinj, withFrame_get reg hinj, ← ha, Function.update_eq_self]
    using h

private theorem scalarCopy_run (w l o e : Word) (n p : Nat) :
    (copyStack (reg .val) (reg .emitted) (reg .temporary)).Runs
      (withFrame reg s (scalarFrame w l o e (tally n) (tally p) []))
      (withFrame reg s (scalarFrame w l (tally n ++ o) e (tally n) (tally p) []))
      (6 * n + 2) := by
  let v := scalarFrame w l o e (tally n) (tally p) []
  have h := copyStack_run (reg .val) (reg .emitted) (reg .temporary)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (withFrame reg s v) (by simp [withFrame_get reg hinj, v, scalarFrame])
  simpa only [withFrame_get reg hinj, withFrame_update reg hinj, v, scalarFrame_update,
    scalarFrame, List.length_replicate] using h

private theorem scalarCancel_run (w l o e : Word) (n p : Nat) :
    ∃ t ≤ 5 * min n p + 6,
      (cancelOnes (reg .val) (reg .prime) (reg .temporary)).Runs
        (withFrame reg s (scalarFrame w l o e (tally n) (tally p) []))
        (withFrame reg s (scalarFrame w l o e (tally (n - p)) (tally (p - n)) [])) t := by
  let v := scalarFrame w l o e [] [] []
  obtain ⟨t, ht, h⟩ := cancelOnes_run (reg .val) (reg .prime) (reg .temporary)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (withFrame reg s v) (by simp [withFrame_get reg hinj, v, scalarFrame]) n p
  exact ⟨t, ht, by
    simpa only [tallyPair, v, withFrame_update reg hinj, scalarFrame_update] using h⟩

private def clearScalarTallies : Code K :=
  .seq (clearStack (reg .val)) (clearStack (reg .prime))

private theorem clearScalarTallies_run (w l o e : Word) (n p : Nat) :
    (clearScalarTallies reg).Runs
      (withFrame reg s (scalarFrame w l o e (tally n) (tally p) []))
      (withFrame reg s (scalarFrame w l o e [] [] [])) ((2 * n + 1) + (2 * p + 1)) := by
  have h₁ := frameClear_run reg hinj s (scalarFrame w l o e (tally n) (tally p) []) .val
  have h₂ := frameClear_run reg hinj s (scalarFrame w l o e [] (tally p) []) .prime
  simp only [scalarFrame_update, scalarFrame, List.length_replicate] at h₁ h₂
  exact Code.Runs.seq h₁ h₂

private def checkScalarBound : Code K :=
  .test (reg .prime) Option.isSome (.action .skip) (.action (.push (reg .errors) true))

private theorem checkScalarBound_run (w l o e : Word) (n p : Nat) :
    (checkScalarBound reg).Runs
      (withFrame reg s (scalarFrame w l o e (tally (n - p)) (tally (p - n)) []))
      (withFrame reg s (scalarFrame w l o (if n < p then e else true :: e)
        (tally (n - p)) (tally (p - n)) [])) 2 := by
  let v := scalarFrame w l o e (tally (n - p)) (tally (p - n)) []
  have h : ((withFrame reg s v) (reg .prime)).head?.isSome = decide (p - n ≠ 0) := by
    simp only [withFrame_get reg hinj, v, scalarFrame, tally_head]
  by_cases hp : n < p
  · have hn : p - n ≠ 0 := by omega
    simpa [checkScalarBound, hp, v, Action.perform] using
      Code.Runs.yes (k := reg .prime) (f := Option.isSome)
        (b := .action (.push (reg .errors) true)) (by simpa [hn] using h)
        (Code.Runs.action .skip (withFrame reg s v))
  · have hn : p - n = 0 := by omega
    have hpush := framePush_run reg hinj s v .errors true
    simp only [v, scalarFrame_update, scalarFrame] at hpush
    have ht : ((withFrame reg s v) (reg .prime)).head?.isSome = false := by
      rw [h, hn]
      decide
    have htest := Code.Runs.no (k := reg .prime) (f := Option.isSome)
      (a := .action .skip) ht hpush
    simpa only [checkScalarBound, v, ite_eq_right hp] using htest

private def emitAndCheck : Code K :=
  .seq (copyStack (reg .val) (reg .emitted) (reg .temporary))
    (.seq (.action (.push (reg .emitted) false))
      (.seq (cancelOnes (reg .val) (reg .prime) (reg .temporary))
        (.seq (checkScalarBound reg) (clearScalarTallies reg))))

private theorem emitAndCheck_run (w l o e : Word) (n p : Nat) :
    ∃ steps ≤ 13 * n + 2 * p + 13,
      (emitAndCheck reg).Runs (withFrame reg s (scalarFrame w l o e (tally n) (tally p) []))
        (withFrame reg s (scalarFrame w l ((unary n).reverse ++ o)
          (if n < p then e else true :: e) [] [] [])) steps := by
  let o' := (unary n).reverse ++ o
  have ho' : false :: (tally n ++ o) = o' := by
    simp [o', unary, List.reverse_append, List.reverse_replicate]
  have hcopy := scalarCopy_run reg hinj s w l o e n p
  have hpush := framePush_run reg hinj s
    (scalarFrame w l (tally n ++ o) e (tally n) (tally p) []) .emitted false
  simp only [scalarFrame_update, scalarFrame, ho'] at hpush
  obtain ⟨t, ht, hcancel⟩ := scalarCancel_run reg hinj s w l o' e n p
  have hcheck := checkScalarBound_run reg hinj s w l o' e n p
  have hclear := clearScalarTallies_run reg hinj s w l o'
    (if n < p then e else true :: e) (n - p) (p - n)
  refine ⟨6 * n + 2 + (1 + (t + (2 + ((2 * (n - p) + 1) + (2 * (p - n) + 1))))), ?_,
    Code.Runs.seq hcopy
      (Code.Runs.seq hpush (Code.Runs.seq hcancel (Code.Runs.seq hcheck hclear)))⟩
  have hmin := Nat.min_le_left n p
  omega

private def rejectUnterminatedScalar : Code K :=
  .seq (.action (.pop (reg .temporary)))
    (.seq (.action (.push (reg .errors) true)) (clearScalarTallies reg))

private theorem rejectUnterminatedScalar_run (l o e : Word) (n p : Nat) :
    (rejectUnterminatedScalar reg).Runs
      (withFrame reg s (scalarFrame [] l o e (tally n) (tally p) [true]))
      (withFrame reg s (scalarFrame [] l o (true :: e) [] [] []))
      (1 + (1 + ((2 * n + 1) + (2 * p + 1)))) := by
  have hp := framePop_run reg hinj s (scalarFrame [] l o e (tally n) (tally p) [true]) .temporary
  have he := framePush_run reg hinj s (scalarFrame [] l o e (tally n) (tally p) []) .errors true
  simp only [scalarFrame, scalarFrame_update, List.tail_cons] at hp he
  exact Code.Runs.seq hp (Code.Runs.seq he (clearScalarTallies_run reg hinj s [] l o (true :: e) n p))

private def validateScalar : Code K :=
  .seq (readUnaryInto (reg .labels) (reg .prime) (reg .temporary))
    (.seq (readUnaryInto (reg .input) (reg .val) (reg .temporary))
      (.test (reg .temporary) Option.isSome (rejectUnterminatedScalar reg) (emitAndCheck reg)))

private theorem validateScalar_some (w l o e : Word) (n p : Nat) :
    ∃ steps ≤ 15 * n + 4 * p + 20,
      (validateScalar reg).Runs
        (withFrame reg s (scalarFrame (unary n ++ w) (unary p ++ l) o e [] [] []))
        (withFrame reg s (scalarFrame w l ((unary n).reverse ++ o)
          (if n < p then e else true :: e) [] [] [])) steps := by
  have hprime := scalarRead_some reg hinj s
    (scalarFrame (unary n ++ w) (unary p ++ l) o e [] [] []) .labels .prime (by decide) p l rfl
  have hval := scalarRead_some reg hinj s
    (scalarFrame (unary n ++ w) l o e [] (tally p) []) .input .val (by decide) n w rfl
  simp only [scalarFrame, scalarFrame_update, List.append_nil] at hprime hval
  obtain ⟨t, ht, h⟩ := emitAndCheck_run reg hinj s w l o e n p
  have htest := Code.Runs.no (k := reg .temporary) (f := Option.isSome)
    (a := rejectUnterminatedScalar reg) (by simp [withFrame_get reg hinj, scalarFrame]) h
  exact ⟨2 * p + 3 + (2 * n + 3 + (1 + t)), by omega,
    Code.Runs.seq hprime (Code.Runs.seq hval htest)⟩

private theorem validateScalar_none (l o e : Word) (n p : Nat) :
    ∃ steps ≤ 15 * n + 4 * p + 20,
      (validateScalar reg).Runs
        (withFrame reg s (scalarFrame (tally n) (unary p ++ l) o e [] [] []))
        (withFrame reg s (scalarFrame [] l o (true :: e) [] [] [])) steps := by
  have hprime := scalarRead_some reg hinj s
    (scalarFrame (tally n) (unary p ++ l) o e [] [] []) .labels .prime (by decide) p l rfl
  have hval := scalarRead_none reg hinj s (scalarFrame (tally n) l o e [] (tally p) [])
    .input .val (by decide) (by decide) (by decide) n rfl
  simp only [scalarFrame, scalarFrame_update, List.append_nil] at hprime hval
  have htest := Code.Runs.yes (k := reg .temporary) (f := Option.isSome)
    (b := emitAndCheck reg) (by simp [withFrame_get reg hinj, scalarFrame])
    (rejectUnterminatedScalar_run reg hinj s l o e n p)
  exact ⟨2 * p + 3 + (2 * n + 3 + (1 + (1 + (1 + ((2 * n + 1) + (2 * p + 1)))))),
    by omega, Code.Runs.seq hprime (Code.Runs.seq hval htest)⟩


/-- The reference scan records the remaining input, parsed scalar cells in
input order and number of malformed or out-of-range cells. -/
private def scanScalars : List Nat → Word → Word × Word × Nat
  | [], w => (w, [], 0)
  | p :: ps, w =>
    match readUnary w with
    | none =>
      let (rest, parsed, errors) := scanScalars ps []
      (rest, parsed, errors + 1)
    | some (n, tail) =>
      let (rest, parsed, errors) := scanScalars ps tail
      (rest, unary n ++ parsed, errors + (if n < p then 0 else 1))

private def validateScalars : Code K :=
  .loop (reg .labels) Option.isSome (validateScalar reg)

private theorem validateScalars_run (ps : List Nat) (w emitted errors : Word) :
    ∃ steps ≤ 15 * w.length + 21 * (ps.flatMap unary).length + 1,
      (validateScalars reg).Runs
        (withFrame reg s (scalarFrame w (ps.flatMap unary) emitted errors [] [] []))
        (withFrame reg s (scalarFrame (scanScalars ps w).1 []
          ((scanScalars ps w).2.1.reverse ++ emitted)
          (tally (scanScalars ps w).2.2 ++ errors) [] [] [])) steps := by
  induction ps generalizing w emitted errors with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    simpa [validateScalars, scanScalars] using
      Code.Runs.stop (k := reg .labels) (f := Option.isSome) (body := validateScalar reg)
        (s := withFrame reg s (scalarFrame w [] emitted errors [] [] []))
        (by simp [withFrame_get reg hinj, scalarFrame])
  | cons p ps ih =>
    let labels := ps.flatMap unary
    have hg (w o e : Word) :
        ((withFrame reg s (scalarFrame w (unary p ++ labels) o e [] [] []))
            (reg .labels)).head?.isSome = true := by
      cases p <;> simp [withFrame_get reg hinj, scalarFrame, unary, List.replicate_succ]
    cases hread : readUnary w with
    | none =>
      have hw : w = tally w.length := (readUnary_none_iff _).mp hread
      obtain ⟨a, ha, h₁⟩ := validateScalar_none reg hinj s labels emitted errors w.length p
      have hw' : scalarFrame (tally w.length) (unary p ++ labels) emitted errors [] [] [] =
          scalarFrame w (unary p ++ labels) emitted errors [] [] [] :=
        congrArg (fun x => scalarFrame x (unary p ++ labels) emitted errors [] [] []) hw.symm
      rw [hw'] at h₁
      obtain ⟨b, hb, h₂⟩ := ih [] emitted (true :: errors)
      have h := Code.Runs.again (k := reg .labels) (f := Option.isSome)
        (hg w emitted errors) h₁ h₂
      refine ⟨1 + a + b, ?_, ?_⟩
      · simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hb
        simp only [List.flatMap_cons, List.length_append, unary, List.length_replicate, List.length_singleton]
        dsimp [labels] at *
        omega
      · simpa [validateScalars, scanScalars, hread, labels, List.replicate_succ', List.append_assoc]
          using h
    | some a =>
      obtain ⟨n, tail⟩ := a
      have hw : w = unary n ++ tail := readUnary_exact.mp hread
      obtain ⟨a, ha, h₁⟩ := validateScalar_some reg hinj s tail labels emitted errors n p
      rw [← hw] at h₁
      obtain ⟨b, hb, h₂⟩ :=
        ih tail ((unary n).reverse ++ emitted) (if n < p then errors else true :: errors)
      have h := Code.Runs.again (k := reg .labels) (f := Option.isSome)
        (hg w emitted errors) h₁ h₂
      refine ⟨1 + a + b, ?_, ?_⟩
      · rw [hw]
        simp only [List.flatMap_cons, List.length_append, unary, List.length_replicate, List.length_singleton]
        omega
      · by_cases hn : n < p <;>
          simpa [validateScalars, scanScalars, hread, labels, hn, List.replicate_succ',
            List.reverse_append, List.append_assoc] using h

omit [DecidableEq K] hinj in
private theorem scanScalars_exact (ps : List Nat) (w : Word) :
    (scanScalars ps w).2.2 = 0 ↔
      ∃ vals, List.Forall₂ (fun p n => n < p) ps vals ∧
        w = vals.flatMap unary ++ (scanScalars ps w).1 ∧
        (scanScalars ps w).2.1 = vals.flatMap unary := by
  induction ps generalizing w with
  | nil =>
    constructor
    · intro _
      exact ⟨[], .nil, by simp [scanScalars], rfl⟩
    · intro _
      rfl
  | cons p ps ih =>
    cases hread : readUnary w with
    | none =>
      constructor
      · simp [scanScalars, hread]
      · rintro ⟨vals, hv, hw, _⟩
        cases hv with
        | cons hlt hrest =>
          simp only [List.flatMap_cons, List.append_assoc] at hw
          have contradiction := hread.symm.trans (readUnary_exact.mpr hw)
          cases contradiction
    | some val =>
      obtain ⟨n, tail⟩ := val
      have hw : w = unary n ++ tail := readUnary_exact.mp hread
      constructor
      · intro h
        have he : (scanScalars ps tail).2.2 = 0 ∧ n < p := by
          simpa [scanScalars, hread, Nat.add_eq_zero_iff] using h
        obtain ⟨vals, hvals, htail, hout⟩ := (ih tail).mp he.1
        refine ⟨n :: vals, .cons he.2 hvals, ?_, ?_⟩
        · calc
            w = unary n ++ tail := hw
            _ = unary n ++ (vals.flatMap unary ++ (scanScalars ps tail).1) :=
              congrArg (unary n ++ ·) htail
            _ = _ := by simp only [scanScalars, hread, List.flatMap_cons, List.append_assoc]
        · simp [scanScalars, hread, hout]
      · rintro ⟨vals, hv, he, hout⟩
        obtain ⟨n', ns, hlt, hrel, rfl⟩ := List.forall₂_cons_left_iff.mp hv
        have hx : readUnary w = some (n', ns.flatMap unary ++ (scanScalars ps tail).1) := by
          apply readUnary_exact.mpr
          simpa [scanScalars, hread, List.append_assoc] using he
        have heq := Option.some.inj (hread.symm.trans hx)
        rcases Prod.mk.inj heq with ⟨hn, htail⟩
        subst n'
        have ho : (scanScalars ps tail).2.1 = ns.flatMap unary := by
          simpa [scanScalars, hread] using hout
        have hzero := (ih tail).mpr ⟨ns, hrel, htail, ho⟩
        simp [scanScalars, hread, hlt, hzero]


omit [DecidableEq K] hinj in
private theorem scanScalars_good {ps vals : List Nat}
    (h : List.Forall₂ (fun p n => n < p) ps vals) (tail : Word) :
    scanScalars ps (vals.flatMap unary ++ tail) = (tail, vals.flatMap unary, 0) := by
  induction h with
  | nil => rfl
  | @cons p n ps vals hlt hrest ih =>
    have he : readUnary (List.flatMap unary (n :: vals) ++ tail) =
        some (n, vals.flatMap unary ++ tail) := readUnary_exact.mpr
        (by simp [List.append_assoc])
    simp only [List.flatMap_cons, List.append_assoc] at he ⊢
    simp [scanScalars, he, hlt, ih]

private theorem validateScalars_store_run (ps : List Nat)
    (hlabels : s (reg .labels) = ps.flatMap unary)
    (hval : s (reg .val) = []) (hprime : s (reg .prime) = []) (htmp : s (reg .temporary) = []) :
    let w := s (reg .input)
    let data := scanScalars ps w
    ∃ steps ≤ 15 * w.length + 21 * (ps.flatMap unary).length + 1,
      (validateScalars reg).Runs s
        (Function.update
          (Function.update (Function.update (Function.update s (reg .input) data.1)
            (reg .labels) []) (reg .emitted) (data.2.1.reverse ++ s (reg .emitted)))
          (reg .errors) (tally data.2.2 ++ s (reg .errors))) steps := by
  let w := s (reg .input)
  let o := s (reg .emitted)
  let e := s (reg .errors)
  let data := scanScalars ps w
  let v := scalarFrame w (ps.flatMap unary) o e [] [] []
  have hi : withFrame reg s v = s := by
    apply withFrame_initial reg hinj
    intro j
    cases j
    · rfl
    · exact hlabels
    · rfl
    · rfl
    · exact hval
    · exact hprime
    · exact htmp
  obtain ⟨t, ht, h⟩ := validateScalars_run reg hinj s ps w o e
  change (validateScalars reg).Runs (withFrame reg s v)
    (withFrame reg s (scalarFrame data.1 [] (data.2.1.reverse ++ o) (tally data.2.2 ++ e) [] [] []))
    t at h
  rw [hi] at h
  have ho :
      Function.update
        (Function.update (Function.update (Function.update (withFrame reg s v)
          (reg .input) data.1) (reg .labels) []) (reg .emitted) (data.2.1.reverse ++ o))
        (reg .errors) (tally data.2.2 ++ e) =
      withFrame reg s (scalarFrame data.1 [] (data.2.1.reverse ++ o) (tally data.2.2 ++ e) [] [] []) := by
    simp only [withFrame_update reg hinj, v, scalarFrame_update]
  rw [hi] at ho
  exact ⟨t, ht, ho.symm ▸ h⟩

end StackProgram

section SizeBounds

open scoped BigOperators

theorem coordinateCount (P : PrimeSpace) :
    (MembershipQuerySpec.coordinates P).length = Fintype.card P.Coordinate := by
  have he : (MembershipQuerySpec.coordinates P).toFinset = Finset.univ := by
    ext c
    simp [coordinates_complete P c]
  rw [← List.toFinset_card_of_nodup (coordinates_nodup P), he, Finset.card_univ]

private theorem listSum_map_le {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp
    omega

theorem coordinateCount_le_spaceLength (P : PrimeSpace) :
    Fintype.card P.Coordinate ≤ (encodeSpace P).length := by
  rw [← coordinateCount]
  simp only [encodeSpace, encodeList, List.length_append, List.length_flatMap,
    MembershipQuerySpec.coordinates, List.length_map, List.length_finRange, unary,
    List.length_replicate, List.length_singleton]
  have he := listSum_map_le (primeOrder P)
    (f := P.dimension) (g := fun p => p.val + 1 + (P.dimension p + 1))
    (by intro p _; omega)
  exact he.trans (Nat.le_add_left _ _)

private theorem unaryLength (n : Nat) : (unary n).length = n + 1 := by simp [unary]

end SizeBounds

section NumericHeader

private abbrev Shape := List (Nat × Nat)

private def orderedShape (entries : Shape) : Bool :=
  (entries.zip entries.tail).all fun (a, b) => decide (a.1 < b.1)

private theorem orderedShape_eq_true (ds : Shape) :
    orderedShape ds = true ↔ ds.Pairwise (fun a b => a.1 < b.1) := by
  induction ds with
  | nil => simp [orderedShape]
  | cons a ds ih =>
    cases ds with
    | nil => simp [orderedShape]
    | cons b ds =>
      change (decide (a.1 < b.1) && orderedShape (b :: ds)) = true ↔ _
      rw [Bool.and_eq_true, decide_eq_true_eq, ih]
      conv_rhs => rw [List.pairwise_cons]
      refine and_congr_left ?_
      intro hrest
      rw [List.forall_mem_cons]
      exact ⟨fun h => ⟨h, fun c hc => lt_trans h (List.pairwise_cons.mp hrest |>.1 c hc)⟩,
        And.left⟩

private theorem shape_ordered (P : PrimeSpace) :
    (shape P).Pairwise (fun a b => a.1 < b.1) := by
  rw [shape, List.pairwise_map]
  exact ((Finset.univ : Finset P.primes).sortedLT_sort).pairwise

private theorem shapeDimension_of_mem {ds : Shape} {r : Nat × Nat}
    (hs : ds.Pairwise (fun a b => a.1 < b.1)) (hr : r ∈ ds) :
    shapeDimension ds r.1 = r.2 := by
  induction ds with
  | nil => simp at hr
  | cons a ds ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [shapeDimension]
    · have hne := Nat.ne_of_lt (ha r hr)
      simpa [shapeDimension, hne] using ih ht hr

private theorem shapeFromShape_ordered {ds : Shape}
    (hp : ∀ p ∈ shapePrimes ds, Nat.Prime p)
    (hs : ds.Pairwise (fun a b => a.1 < b.1)) :
    shape (spaceFromShape ds hp) = ds := by
  let Q := spaceFromShape ds hp
  let r : (Nat × Nat) → (Nat × Nat) → Prop := fun a b => a.1 < b.1
  let _ : Std.Irrefl r := ⟨fun a => Nat.lt_irrefl a.1⟩
  let _ : Std.Antisymm r := ⟨fun a b h₁ h₂ => False.elim (Nat.lt_asymm h₁ h₂)⟩
  apply List.Pairwise.eq_of_mem_iff (r := r) (shape_ordered Q) hs
  rintro ⟨p, d⟩
  constructor
  · intro h
    obtain ⟨q, _, hq⟩ := List.mem_map.mp h
    have hqp : q.val = p := congrArg Prod.fst hq
    have hqd : Q.dimension q = d := congrArg Prod.snd hq
    have hmem : p ∈ shapePrimes ds := hqp ▸ q.property
    obtain ⟨a, ha, hpa⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    have had := shapeDimension_of_mem hs ha
    have hab : a.2 = d := by
      change shapeDimension ds q.val = d at hqd
      rwa [hqp, ← hpa, had] at hqd
    have he : a = (p, d) := Prod.ext hpa hab
    exact he ▸ ha
  · intro h
    have hmem : p ∈ shapePrimes ds :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p, d), h, rfl⟩)
    let q : Q.primes := ⟨p, hmem⟩
    refine List.mem_map.mpr ⟨q, by simp, Prod.ext rfl ?_⟩
    exact shapeDimension_of_mem hs h

/-- Every header entry is validated, including the prime labels of empty
blocks. The divisibility check applies to the blocks that carry scalars. -/
private def checkShape (m : Nat) (ds : Shape) : Bool :=
  orderedShape ds && ds.all (fun (p, d) =>
    trialPrime p && (d == 0 || decide ((m - 1) % p = 0)))

private theorem checkShape_eq_true (m : Nat) (ds : Shape) :
    checkShape m ds = true ↔ ∃ P : PrimeSpace, shape P = ds ∧
      (∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1) := by
  simp only [checkShape, Bool.and_eq_true, orderedShape_eq_true, List.all_eq_true,
    trialPrime_eq, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hs, hv⟩
    have hp (p : Nat) (h : p ∈ shapePrimes ds) : p.Prime := by
      obtain ⟨a, ha, hpa⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      simpa [← hpa] using (hv a ha).1
    let P := spaceFromShape ds hp
    have he := shapeFromShape_ordered hp hs
    refine ⟨P, he, ?_⟩
    intro p hn
    have hr : (p.val, P.dimension p) ∈ ds := by
      rw [← he]
      exact List.mem_map.mpr ⟨p, by simp, rfl⟩
    exact (hv _ hr).2.resolve_left hn
  · rintro ⟨P, rfl, hd⟩
    refine ⟨shape_ordered P, ?_⟩
    intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨P.isPrime p.val p.property, or_iff_not_imp_left.mpr (hd p)⟩

private def readNumericSpace (m : Nat) : Reader Shape := fun w => do
  let (ds, tail) ← readCounted readShapeEntry w
  if checkShape m ds then some (ds, tail) else none

private theorem readNumericSpace_exact {m : Nat} {w tail : Word} {ds : Shape} :
    readNumericSpace m w = some (ds, tail) ↔
      ∃ P : PrimeSpace, shape P = ds ∧ readSpace m w = some (P, tail) := by
  have hraw {ls : Shape} {rest : Word} :
      readCounted readShapeEntry w = some (ls, rest) ↔
        w = encodeList encodeShapeEntry ls ++ rest :=
    readCounted_exact (fun {_ _ _} => readShapeEntry_exact)
  constructor
  · intro h
    unfold readNumericSpace at h
    obtain ⟨⟨ls, rest⟩, hraw', h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hb : checkShape m ls = true
    · simp only [hb, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨P, hP, hd⟩ := (checkShape_eq_true m ls).mp hb
      refine ⟨P, hP, readSpace_exact.mpr ⟨hd, ?_⟩⟩
      rw [encodeSpace_shape, hP]
      exact hraw.mp hraw'
    · simp [hb] at h
  · rintro ⟨P, rfl, h⟩
    obtain ⟨hd, hw⟩ := readSpace_exact.mp h
    have hb := (checkShape_eq_true m (shape P)).mpr ⟨P, rfl, hd⟩
    rw [encodeSpace_shape] at hw
    simp [readNumericSpace, hraw.mpr hw, hb]

private theorem shapeDimensionSum (P : PrimeSpace) :
    ((shape P).map Prod.snd).sum = Fintype.card P.Coordinate := by
  rw [← coordinateCount]
  simp only [shape, MembershipQuerySpec.coordinates, List.length_flatMap, List.map_map,
    List.length_map, List.length_finRange]
  rfl

/-- Input validation and dimension extraction for complete tag 9 words. -/
private def readSeedDimension (m : Nat) (w : Word) : Option Nat := do
  let (tag, rest) ← readUnary w
  if tag ≠ 9 then none
  else
    let (ds, tail) ← readNumericSpace m rest
    if tail.isEmpty then some (ds.map Prod.snd).sum else none

private theorem readSeedDimension_exact {m d : Nat} {w : Word} :
    readSeedDimension m w = some d ↔
      ∃ P : PrimeSpace, (∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1) ∧
        w = (Request.seeds P).encode ∧ Fintype.card P.Coordinate = d := by
  constructor
  · intro h
    unfold readSeedDimension at h
    obtain ⟨⟨tag, rest⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hn : tag = 9
    · subst tag
      simp only [ne_eq, not_true_eq_false, ite_false] at h
      obtain ⟨⟨ds, tail⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
      cases tail with
      | nil =>
        obtain ⟨P, rfl, hP⟩ := readNumericSpace_exact.mp hs
        obtain ⟨hd, hr⟩ := readSpace_exact.mp hP
        refine ⟨P, hd, ?_, ?_⟩
        · simp [Request.encode, readUnary_exact.mp ht, hr]
        · simpa [shapeDimensionSum] using h
      | cons a tail => simp at h
    · simp [hn] at h
  · rintro ⟨P, hd, rfl, rfl⟩
    have ht : readUnary (Request.seeds P).encode = some (9, encodeSpace P) :=
      readUnary_exact.mpr rfl
    have hs : readNumericSpace m (encodeSpace P) = some (shape P, []) :=
      readNumericSpace_exact.mpr ⟨P, rfl, readSpace_exact.mpr ⟨hd, by simp⟩⟩
    simp [readSeedDimension, ht, hs, shapeDimensionSum]

/-- The word-level seed result, including rejection of invalid tag 9 records. -/
def runSeeds (m : Nat) (w : Word) : Word :=
  ((readSeedDimension m w).map SeedWriter.seedWord).getD []

theorem runSeeds_valid {m : Nat} {P : PrimeSpace} (h : validArity P m) :
    runSeeds m (Request.seeds P).encode = (Request.seeds P).result := by
  have hd := readSeedDimension_exact.mpr ⟨P, h.2, rfl, rfl⟩
  simp only [runSeeds, hd, Option.map_some, Option.getD_some]
  simpa only [coordinateCount] using (seedsResult P).symm

theorem runSeeds_malformed {m : Nat} {w : Word}
    (h : ¬∃ P : PrimeSpace, (∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1) ∧
      w = (Request.seeds P).encode) :
    runSeeds m w = [] := by
  cases hd : readSeedDimension m w with
  | none => simp [runSeeds, hd]
  | some d =>
    obtain ⟨P, hp, he, _⟩ := readSeedDimension_exact.mp hd
    exact False.elim (h ⟨P, hp, he⟩)

end NumericHeader

namespace MachineSubroutine

open Turing.TM2 Turing.TM2.Stmt

private abbrev BooleanStmt (K L : Type) :=
  Stmt (fun _ : K => Bool) L (Option Bool)

private abbrev BooleanCfg (K L : Type) :=
  Cfg (fun _ : K => Bool) L (Option Bool)

variable {K J L L' : Type} [DecidableEq K] [DecidableEq J]

/-- Relabel the private machine's stacks and instructions and replace its
halt instruction with the caller's continuation. -/
private def embedStmt (stack : K ↪ J) (label : L → L') (exit : Option L') :
    BooleanStmt K L → BooleanStmt J L'
  | .push k f next => .push (stack k) f (embedStmt stack label exit next)
  | .pop k f next => .pop (stack k) f (embedStmt stack label exit next)
  | .peek k f next => .peek (stack k) f (embedStmt stack label exit next)
  | .load f next => .load f (embedStmt stack label exit next)
  | .branch f yes no =>
    .branch f (embedStmt stack label exit yes) (embedStmt stack label exit no)
  | .goto f => .goto (label ∘ f)
  | .halt => exit.elim .halt (fun dest => .goto fun _ => dest)

private noncomputable def embedStore (stack : K ↪ J) (outside : J → Word) (inside : K → Word) :
    J → Word := fun j => by
  classical
  exact if h : ∃ k, stack k = j then inside (Classical.choose h) else outside j

@[simp] private theorem embedStore_apply (stack : K ↪ J) (outside : J → Word)
    (inside : K → Word) (k : K) :
    embedStore stack outside inside (stack k) = inside k := by
  classical
  have hex : ∃ i, stack i = stack k := ⟨k, rfl⟩
  rw [embedStore, dite_eq_left hex, stack.injective (Classical.choose_spec hex)]

private theorem embedStore_update (stack : K ↪ J) (outside : J → Word)
    (inside : K → Word) (k : K) (w : Word) :
    embedStore stack outside (Function.update inside k w) =
      Function.update (embedStore stack outside inside) (stack k) w := by
  classical
  funext j
  by_cases h : ∃ i, stack i = j
  · obtain ⟨i, rfl⟩ := h
    simp only [embedStore_apply]
    by_cases hi : i = k
    · subst i
      simp
    · simp [Function.update_of_ne hi, Function.update_of_ne (fun he => hi (stack.injective he))]
  · have hne : j ≠ stack k := fun he => h ⟨k, he.symm⟩
    rw [Function.update_of_ne hne]
    simp [embedStore, h]

private noncomputable def embedConfig (stack : K ↪ J) (label : L → L') (exit : Option L')
    (outside : J → Word) (c : BooleanCfg K L) : BooleanCfg J L' :=
  ⟨c.l.elim exit (some ∘ label), c.var, embedStore stack outside c.stk⟩

private theorem embed_stepAux (stack : K ↪ J) (label : L → L') (exit : Option L')
    (outside : J → Word) (q : BooleanStmt K L) (b : Option Bool) (s : K → Word) :
    stepAux (embedStmt stack label exit q) b (embedStore stack outside s) =
      embedConfig stack label exit outside (stepAux q b s) := by
  induction q generalizing b s with
  | push k f next ih => simp only [embedStmt, stepAux, embedStore_apply, ← embedStore_update, ih]
  | peek k f next ih => simp only [embedStmt, stepAux, embedStore_apply, ih]
  | pop k f next ih => simp only [embedStmt, stepAux, embedStore_apply, ← embedStore_update, ih]
  | load f next ih => simp only [embedStmt, stepAux, ih]
  | branch f yes no ihYes ihNo => cases hf : f b <;> simp [embedStmt, hf, ihYes, ihNo]
  | goto f => rfl
  | halt => cases exit <;> rfl

private theorem embed_step (stack : K ↪ J) (label : L → L') (exit : Option L')
    (outside : J → Word) (p : L → BooleanStmt K L) (q : L' → BooleanStmt J L')
    (cover : ∀ l, q (label l) = embedStmt stack label exit (p l))
    {a b : BooleanCfg K L} (h : step p a = some b) :
    step q (embedConfig stack label exit outside a) =
      some (embedConfig stack label exit outside b) := by
  obtain ⟨l, v, s⟩ := a
  cases l with
  | none => simp at h
  | some l =>
    simp only [step, Option.some.injEq] at h
    subst b
    simp [embedConfig, cover, embed_stepAux]

private theorem embed_iterate {α β : Type} {f : α → Option α} {g : β → Option β}
    (lift : α → β) (hs : ∀ {a b}, f a = some b → g (lift a) = some (lift b))
    (n : Nat) {a b : α} (h : (flip bind f)^[n] (some a) = some b) :
    (flip bind g)^[n] (some (lift a)) = some (lift b) := by
  induction n generalizing a with
  | zero =>
    simpa only [Function.iterate_zero_apply, Option.some.injEq] using congrArg lift
      (Option.some.inj h)
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind f)^[n] (f a) = some b at h
    change (flip bind g)^[n] (g (lift a)) = some (lift b)
    cases he : f a with
    | none =>
      rw [he, Function.iterate_fixed (f := flip bind f) (x := none) rfl] at h
      simp at h
    | some a' =>
      rw [hs he]
      exact ih (by simpa [he] using h)

private def embed_runtime (stack : K ↪ J) (label : L → L') (exit : Option L')
    (outside : J → Word) (p : L → BooleanStmt K L) (q : L' → BooleanStmt J L')
    (cover : ∀ l, q (label l) = embedStmt stack label exit (p l))
    {a b : BooleanCfg K L} {t : Nat}
    (h : StateTransition.EvalsToInTime (step p) a (some b) t) :
    StateTransition.EvalsToInTime (step q) (embedConfig stack label exit outside a)
      (some (embedConfig stack label exit outside b)) t :=
  ⟨⟨h.steps, embed_iterate (embedConfig stack label exit outside)
    (embed_step stack label exit outside p q cover) _ h.evals_in_steps⟩, h.steps_le_m⟩

end MachineSubroutine

namespace SeedMachineComposition

open StackProgram MachineSubroutine SeedWriter

private abbrev SeedStacks (K : Type) := K ⊕ SeedWriter.Stack

private def seedStacks (K : Type) : SeedWriter.Stack ↪ SeedStacks K :=
  ⟨Sum.inr, Sum.inr_injective⟩

private def seedTally (d : Option Nat) : Word :=
  d.elim [] fun n => false :: List.replicate n false

private theorem readSeedDimension_le {m d : Nat} {w : Word}
    (h : readSeedDimension m w = some d) : d ≤ w.length := by
  obtain ⟨P, _, rfl, rfl⟩ := readSeedDimension_exact.mp h
  exact (coordinateCount_le_spaceLength P).trans (by simp [Request.encode])

private def program {K : Type} [DecidableEq K] (c : Code (SeedStacks K)) :
    c.Label ⊕ Option SeedWriter.Phase →
      StackProgram.Stmt (SeedStacks K) (c.Label ⊕ Option SeedWriter.Phase)
  | .inl l => c.instruction Sum.inl (.inr none) l
  | .inr none =>
    .pop (.inr .left) (fun _ b => b)
      (.branch Option.isSome (StackProgram.jump (.inr (some .choose))) (.load (fun _ => none) .halt))
  | .inr (some phase) =>
    embedStmt (seedStacks K) (fun l => .inr (some l)) none (seedProgram phase)

private def machine {K : Type} [DecidableEq K] [Fintype K] (c : Code (SeedStacks K))
    (input : K) : Turing.FinTM2 :=
  letI := c.finiteLabels
  { K := SeedStacks K
    k₀ := .inl input
    k₁ := .inr .output
    Γ _ := Bool
    Λ := c.Label ⊕ Option SeedWriter.Phase
    main := .inl c.entry
    σ := Option Bool
    initialState := none
    m := program c }

private theorem embedCounters {K : Type} [DecidableEq K]
    (l : Option SeedWriter.Phase) (d e f : Nat) (w : Word) :
    embedConfig (seedStacks K) (fun p => (Sum.inr (some p) : L ⊕ Option SeedWriter.Phase))
      none (fun _ => []) (config l d e f w) =
      (⟨l.map (fun p => .inr (some p)), none, Sum.elim (fun _ : K => []) (counters d e f w)⟩ :
        Config (SeedStacks K) (L ⊕ Option SeedWriter.Phase)) := by
  unfold embedConfig
  congr 1
  · cases l <;> rfl
  · funext k
    cases k with
    | inl a =>
      have he : ¬∃ b, seedStacks K b = Sum.inl a := by simp [seedStacks]
      simp [embedStore, he]
    | inr b =>
      exact embedStore_apply (seedStacks K) _ _ b

private theorem counters_input {K : Type} [DecidableEq K] (d : Nat) :
    Sum.elim (fun _ : K => []) (counters d 0 0 []) =
      only (.inr SeedWriter.Stack.left) (List.replicate d false) := by
  funext k
  rcases k with a | a
  · rfl
  · cases a <;> rfl

private theorem counters_output {K : Type} [DecidableEq K] (w : Word) :
    Sum.elim (fun _ : K => []) (counters 0 0 0 w) =
      only (.inr SeedWriter.Stack.output) w := by
  funext k
  rcases k with a | a
  · rfl
  · cases a <;> rfl

private theorem dispatch_none {K : Type} [DecidableEq K] (c : Code (SeedStacks K)) :
    Reaches (program c) (atLabel (.inr none) (only (.inr .left) []))
      ⟨none, none, only (.inr .output) []⟩ 1 := by
  apply reaches_one
  have he (k : SeedStacks K) : only k [] = fun _ => [] := by
    funext j
    simp [only]
  simp [Turing.TM2.step, atLabel, program, he, Function.update_eq_self]

private theorem dispatch_some {K : Type} [DecidableEq K] (c : Code (SeedStacks K)) (d : Nat) :
    Reaches (program c) (atLabel (.inr none) (only (.inr .left) (seedTally (some d))))
      (atLabel (.inr (some .choose)) (only (.inr .left) (List.replicate d false))) 1 := by
  apply reaches_one
  have he : Function.update (only (.inr .left) (false :: List.replicate d false) : Store (SeedStacks K))
      (.inr .left) (List.replicate d false) = only (.inr .left) (List.replicate d false) := by
    funext k
    by_cases hk : k = Sum.inr SeedWriter.Stack.left <;> simp [hk, only]
  simp [Turing.TM2.step, atLabel, program, seedTally, StackProgram.jump, only, ← he]

private theorem dispatch_run {K : Type} [DecidableEq K] (c : Code (SeedStacks K)) (d : Nat) :
    Reaches (program c) (atLabel (.inr (some .choose))
      (only (.inr .left) (List.replicate d false)))
      ⟨none, none, only (.inr .output) (seedWord d)⟩ ((d + 1) * (2 * d + 4)) := by
  have hs : SeedWriter.Runs (config (some .choose) d 0 0 [])
      (config none 0 0 0 (seedWord d)) ((d + 1) * (2 * d + 4)) := by
    simpa [seedWord] using writeRows_run d 0 []
  obtain ⟨hr⟩ := hs
  have h := embed_runtime (seedStacks K) (fun l => .inr (some l)) none (fun _ => [])
    seedProgram (program c) (fun _ => rfl) hr
  rw [embedCounters, embedCounters, counters_input, counters_output] at h
  exact ⟨h⟩

/-- If the parser prepares a marked coordinate tally and clears its working
stacks, the seed writer extends it to an actual polynomial-time word machine. -/
private theorem runSeeds_polyTime_of_parser {K : Type} [DecidableEq K] [Fintype K]
    (m : Nat) (c : Code (SeedStacks K)) (input : K) (budget : Polynomial Nat)
    (parse : ∀ w : Word, ∃ t ≤ budget.eval w.length,
      c.Runs (only (.inl input) w) (only (.inr .left) (seedTally (readSeedDimension m w))) t) :
    TimeModelSpec.polyTime id id (runSeeds m) := by
  let X : Polynomial Nat := Polynomial.X
  let bound := budget + 1 + (X + 1) * (2 * X + 4)
  have runs (w : Word) : Reaches (program c) (atLabel (.inl c.entry) (only (.inl input) w))
      ⟨none, none, only (.inr .output) (runSeeds m w)⟩ (bound.eval w.length) := by
    obtain ⟨t, ht, hc⟩ := parse w
    have h := hc.sound (program c) Sum.inl (.inr none) (fun _ => rfl)
    cases hd : readSeedDimension m w with
    | none =>
      rw [hd] at h
      have h' := reaches_seq h (dispatch_none c)
      obtain ⟨hs⟩ := h'
      have hb : t + 1 ≤ bound.eval w.length := by
        simp [bound, X]
        omega
      have he : runSeeds m w = [] := by simp [runSeeds, hd]
      rw [he]
      exact ⟨⟨hs.toEvalsTo, hs.steps_le_m.trans hb⟩⟩
    | some d =>
      rw [hd] at h
      have h' := reaches_seq (reaches_seq h (dispatch_some c d)) (dispatch_run c d)
      obtain ⟨hs⟩ := h'
      have hle := readSeedDimension_le hd
      have hb : t + 1 + (d + 1) * (2 * d + 4) ≤ bound.eval w.length := by
        simp [bound, X]
        gcongr
      have he : runSeeds m w = seedWord d := by simp [runSeeds, hd]
      rw [he]
      exact ⟨⟨hs.toEvalsTo, hs.steps_le_m.trans hb⟩⟩
  let tm : Turing.TM2ComputableInPolyTime id id (runSeeds m) := {
    tm := machine c input
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := bound
    outputsFun := fun w => by
      change Turing.TM2OutputsInTime (machine c input) (w.map id)
        (some ((runSeeds m w).map id)) (bound.eval w.length)
      simp only [List.map_id_fun]
      exact Classical.choice (runs w) }
  have hf : Nonempty (∀ k, Fintype ((machine c input).Γ k)) := by
    change Nonempty (SeedStacks K → Fintype Bool)
    exact ⟨fun _ => inferInstance⟩
  exact ⟨tm, hf⟩

end SeedMachineComposition

namespace StackProgram

/-- Dispatch on the length of a unary tally using a finite Boolean table.
A length beyond the end of the table has answer false. -/
private def tableTest {K : Type} (input output : K) : List Bool → Code K
  | [] => .seq (clearStack input) (.action (.push output false))
  | b :: bs => .test input Option.isSome
      (.seq (.action (.pop input)) (tableTest input output bs))
      (.action (.push output b))

private theorem tableTest_run {K : Type} [DecidableEq K] (input output : K)
    (hne : input ≠ output) (table : List Bool) (s : Store K) :
    ∃ steps ≤ 2 * (s input).length + 2, (tableTest input output table).Runs s
      (Function.update (Function.update s input []) output
        ((table[(s input).length]?.getD false) :: s output)) steps := by
  induction table generalizing s with
  | nil =>
    have hc := clearStack_run input s
    have hp := Code.Runs.action (.push output false) (Function.update s input [])
    simp only [Action.perform, Function.update_of_ne hne.symm] at hp
    refine ⟨(2 * (s input).length + 1) + 1, by omega, ?_⟩
    simpa [tableTest] using Code.Runs.seq hc hp
  | cons b bs ih =>
    cases hw : s input with
    | nil =>
      have ht : (s input).head?.isSome = false := by simp [hw]
      have he : Function.update s input [] = s := by rw [← hw, Function.update_eq_self]
      refine ⟨2, by simp [hw], ?_⟩
      simpa [tableTest, he, hw, Action.perform] using
        Code.Runs.no (a := .seq (.action (.pop input)) (tableTest input output bs)) ht
          (Code.Runs.action (.push output b) s)
    | cons v vs =>
      let u := Function.update s input vs
      have hu : u input = vs := by simp [u]
      have hy : u output = s output := by simp [u, Function.update_of_ne hne.symm]
      obtain ⟨n, hn, hr⟩ := ih u
      have ht : (s input).head?.isSome = true := by simp [hw]
      have hp := Code.Runs.action (.pop input) s
      simp only [Action.perform, hw, List.tail_cons] at hp
      change (Code.action (.pop input)).Runs s u 1 at hp
      rw [hu, hy] at hr
      have he : Function.update u input [] = Function.update s input [] := by
        simp [u, Function.update_idem]
      rw [he] at hr
      refine ⟨1 + (1 + n), by rw [hu] at hn; simp [hw]; omega, ?_⟩
      simpa [tableTest, hw] using Code.Runs.yes (b := .action (.push output b)) ht
        (Code.Runs.seq hp hr)

private def arityDivisors (m : Nat) : List Bool :=
  (List.range m).map fun p => decide (p ∣ m - 1)

private theorem arityDivisors_apply {m : Nat} (hm : 3 ≤ m) (p : Nat) :
    ((arityDivisors m)[p]?.getD false) = decide (p ∣ m - 1) := by
  by_cases h : p < m
  · simp [arityDivisors, List.getElem?_map, List.getElem?_range, h]
  · have hn : ¬p ∣ m - 1 := fun hdiv => h (by
      have hd := Nat.le_of_dvd (by omega) hdiv
      omega)
    simp [arityDivisors, List.getElem?_map, List.getElem?_range, h, hn]

end StackProgram

namespace StackProgram

private def discardOnes {K : Type} (input : K) : Code K :=
  .loop input (· == some true) (.action (.pop input))

private theorem discardOnes_run {K : Type} [DecidableEq K] (input : K)
    (s : Store K) (n : Nat) (tail : Word) (ht : tail.head? ≠ some true) :
    (discardOnes input).Runs (Function.update s input (List.replicate n true ++ tail))
      (Function.update s input tail) (2 * n + 1) := by
  induction n with
  | zero =>
    simpa [discardOnes] using
      (Code.Runs.stop (k := input) (f := (· == some true)) (body := .action (.pop input))
        (s := Function.update s input tail) (by simp [ht]))
  | succ n ih =>
    have hp := Code.Runs.action (.pop input)
      (Function.update s input (List.replicate (n + 1) true ++ tail))
    simp only [Action.perform, Function.update_self, List.replicate_succ,
      List.cons_append, List.tail_cons, Function.update_idem] at hp
    have hr := Code.Runs.again (k := input) (f := (· == some true))
      (by simp [List.replicate_succ]) hp ih
    simpa only [discardOnes, List.replicate_succ, List.cons_append, show 1 + 1 + (2 * n + 1) = 2 * (n + 1) + 1 by omega] using hr

private def takeCell {K : Type} (input out : K) (keep : Bool) : Code K :=
  if keep then .seq (scanOnes input out)
    (.seq (.action (.pop input)) (.action (.push out false)))
  else .seq (discardOnes input) (.action (.pop input))

private theorem takeCell_run {K : Type} [DecidableEq K] (input out : K)
    (hio : input ≠ out) (keep : Bool) (s : Store K) (n : Nat) (tail : Word) :
    ∃ steps ≤ 2 * n + 3, (takeCell input out keep).Runs
      (Function.update s input (unary n ++ tail))
      (Function.update (Function.update s input tail) out
        ((if keep then (unary n).reverse else []) ++ s out)) steps := by
  cases keep with
  | false =>
    have hs := discardOnes_run input s n (false :: tail) (by simp)
    have hp := Code.Runs.action (.pop input) (Function.update s input (false :: tail))
    simp only [Action.perform, Function.update_self, List.tail_cons, Function.update_idem] at hp
    have he : Function.update (Function.update s input tail) out (s out) =
        Function.update s input tail := by
      rw [← Function.update_of_ne hio.symm _ s, Function.update_eq_self]
    refine ⟨2 * n + 1 + 1, by omega, ?_⟩
    simpa [takeCell, unary, List.append_assoc, he] using Code.Runs.seq hs hp
  | true =>
    let u := Function.update (Function.update s input (false :: tail)) out
      (List.replicate n true ++ s out)
    have hs := scanOnes_run input out hio s n (false :: tail) (by simp)
    have hp := Code.Runs.action (.pop input) u
    have hu : (Action.pop input).perform u =
        Function.update (Function.update s input tail) out (List.replicate n true ++ s out) := by
      simp only [Action.perform, u, Function.update_of_ne hio, Function.update_self, List.tail_cons]
      rw [Function.update_comm hio.symm, Function.update_idem, Function.update_comm hio]
    rw [hu] at hp
    have hq := Code.Runs.action (.push out false)
      (Function.update (Function.update s input tail) out (List.replicate n true ++ s out))
    simp only [Action.perform, Function.update_self, Function.update_idem] at hq
    refine ⟨2 * n + 3, le_rfl, ?_⟩
    simpa [takeCell, u, unary, List.append_assoc, List.reverse_append, List.reverse_replicate,
      Nat.add_assoc] using Code.Runs.seq hs (Code.Runs.seq hp hq)

/-- Traverse the mask and the scalar records in their existing order. Kept
records are accumulated in reverse order for a final stack transfer. -/
private def selectCells {K : Type} (input mask out : K) : Code K :=
  .loop mask Option.isSome
    (.seq (.test mask (· == some true) (takeCell input out true) (takeCell input out false))
      (.action (.pop mask)))

private def selectedCells (xs : List (Bool × Nat)) : Word :=
  (xs.filter Prod.fst).flatMap (unary ∘ Prod.snd)

private theorem selectCells_run {K : Type} [DecidableEq K] (input mask out : K)
    (him : input ≠ mask) (hio : input ≠ out) (hmo : mask ≠ out)
    (xs : List (Bool × Nat)) (s : Store K) (tail : Word) :
    ∃ steps ≤ 2 * (xs.flatMap (unary ∘ Prod.snd)).length + 4 * xs.length + 1,
      (selectCells input mask out).Runs
        (Function.update (Function.update s input (xs.flatMap (unary ∘ Prod.snd) ++ tail))
          mask (xs.map Prod.fst))
        (Function.update (Function.update (Function.update s input tail) mask []) out
          ((selectedCells xs).reverse ++ s out)) steps := by
  induction xs generalizing s with
  | nil =>
    have he : Function.update (Function.update (Function.update s input tail) mask []) out
        (s out) = Function.update (Function.update s input tail) mask [] := by
      apply Function.update_eq_self_iff.mpr
      simp [Function.update_of_ne hmo.symm, Function.update_of_ne hio.symm]
    refine ⟨1, by simp, ?_⟩
    simpa [selectCells, selectedCells, he] using
      (Code.Runs.stop (k := mask) (f := Option.isSome)
        (body := .seq (.test mask (· == some true) (takeCell input out true)
          (takeCell input out false)) (.action (.pop mask)))
        (s := Function.update (Function.update s input tail) mask []) (by simp))
  | cons a xs ih =>
    obtain ⟨b, n⟩ := a
    let mid := xs.flatMap (unary ∘ Prod.snd) ++ tail
    let s₀ := Function.update s mask (b :: xs.map Prod.fst)
    let emitted := (if b then (unary n).reverse else []) ++ s out
    let s₁ := Function.update s out emitted
    let u := Function.update (Function.update s₀ input mid) out emitted
    obtain ⟨i, hi, hcell⟩ := takeCell_run input out hio b s₀ n mid
    have hs₀ : s₀ out = s out := by simp [s₀, Function.update_of_ne hmo.symm]
    rw [hs₀] at hcell
    have hstart : Function.update s₀ input (unary n ++ mid) =
        Function.update (Function.update s input
          (((b, n) :: xs).flatMap (unary ∘ Prod.snd) ++ tail)) mask
            (((b, n) :: xs).map Prod.fst) := by
      simp [s₀, mid, List.append_assoc, Function.update_comm him.symm]
    have hmask : u mask = b :: xs.map Prod.fst := by
      simp [u, s₀, Function.update_of_ne hmo, Function.update_of_ne him.symm]
    have hpop : (Action.pop mask).perform u =
        Function.update (Function.update s₁ input mid) mask (xs.map Prod.fst) := by
      simp only [Action.perform, hmask, List.tail_cons]
      funext k
      by_cases hm : k = mask
      · subst k
        simp
      · by_cases hi : k = input
        · subst k
          simp [u, him, hio]
        · by_cases ho : k = out
          · subst k
            simp [s₁, u, hmo.symm, hio.symm]
          · simp [u, s₀, s₁, hm, hi, ho]
    have ho : Function.update (Function.update (Function.update s₁ input tail) mask []) out
        ((selectedCells xs).reverse ++ s₁ out) =
        Function.update (Function.update (Function.update s input tail) mask []) out
          ((selectedCells ((b, n) :: xs)).reverse ++ s out) := by
      funext k
      by_cases hk : k = out
      · subst k
        cases b <;> simp [s₁, emitted, selectedCells, List.reverse_append, List.append_assoc]
      · by_cases hi : k = input
        · subst k
          simp [hio, him]
        · by_cases hm : k = mask
          · subst k
            simp [hmo]
          · simp [s₁, hk, hi, hm]
    have htest :
        (Code.test mask (· == some true) (takeCell input out true)
          (takeCell input out false)).Runs (Function.update s₀ input (unary n ++ mid)) u (1 + i) := by
      cases b
      · apply Code.Runs.no _ hcell
        simp [s₀, Function.update_of_ne him.symm]
      · apply Code.Runs.yes _ hcell
        simp [s₀, Function.update_of_ne him.symm]
    have hnext := Code.Runs.action (.pop mask) u
    rw [hpop] at hnext
    obtain ⟨j, hj, htail⟩ := ih s₁
    rw [ho] at htail
    have hnonempty : (Function.update s₀ input (unary n ++ mid) mask).head?.isSome = true := by
      simp [s₀, Function.update_of_ne him.symm]
    have hl := Code.Runs.again (k := mask) (f := Option.isSome) hnonempty
      (Code.Runs.seq htest hnext) htail
    rw [hstart] at hl
    refine ⟨1 + (1 + i + 1) + j, ?_, hl⟩
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Function.comp_apply,
      Prod.snd, unaryLength]
    omega

end StackProgram

namespace HeaderEntry

open StackProgram MachineSubroutine

private inductive EntryRegister
  | prime (slot : PrimeRegister)
  | dim | previous | total | error | work | allowed
  deriving DecidableEq

private instance : Fintype EntryRegister :=
  ⟨{.prime .value, .prime .trials, .prime .divisor, .prime .beads,
    .prime .countdown, .prime .scratch, .prime .answer, .dim, .previous,
    .total, .error, .work, .allowed}, by
      intro k
      cases k with
      | prime p => cases p <;> simp
      | _ => simp⟩

private def entryOK (m previous p d : Nat) : Bool :=
  decide (previous < p) && trialPrime p && (d == 0 || decide ((m - 1) % p = 0))

private def checkEntries (m : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | previous, (p, d) :: rest => entryOK m previous p d && checkEntries m p rest

private theorem checkEntries_spec (m previous : Nat) (ds : List (Nat × Nat)) :
    checkEntries m previous ds = true ↔
      ds.Pairwise (fun a b => a.1 < b.1) ∧ (∀ a ∈ ds, previous < a.1) ∧
      ∀ a ∈ ds, trialPrime a.1 = true ∧ (a.2 = 0 ∨ (m - 1) % a.1 = 0) := by
  induction ds generalizing previous with
  | nil => simp [checkEntries]
  | cons a ds ih =>
    obtain ⟨p, d⟩ := a
    simp only [checkEntries, entryOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq, ih, List.pairwise_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨⟨hprev, hp⟩, hd⟩, hsorted, hlt, ht⟩
      exact ⟨⟨hlt, hsorted⟩, ⟨hprev, fun a ha => hprev.trans (hlt a ha)⟩, ⟨hp, hd⟩, ht⟩
    · rintro ⟨⟨hlt, hsorted⟩, ⟨hprev, _⟩, ⟨hp, hd⟩, ht⟩
      exact ⟨⟨⟨hprev, hp⟩, hd⟩, hsorted, hlt, ht⟩

private theorem checkEntries_checkShape (m : Nat) (ds : List (Nat × Nat)) :
    checkEntries m 0 ds = checkShape m ds := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkEntries_spec, checkShape, Bool.and_eq_true, orderedShape_eq_true,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ ha =>
    (of_decide_eq_true (by simpa only [trialPrime_eq] using (h.2 _ ha).1) : Nat.Prime _).pos, h.2⟩⟩

private def checkGates {K : Type} (error : K) : List (K × (Option Bool → Bool)) → Code K
  | [] => .action .skip
  | (r, pass) :: xs => .test r pass (checkGates error xs) (.action (.push error true))

private theorem checkGates_run {K : Type} [DecidableEq K] (error : K) (s : Store K)
    (checks : List (K × (Option Bool → Bool))) :
    ∃ t ≤ checks.length + 1, (checkGates error checks).Runs s
      (if checks.all (fun (r, pass) => pass (s r).head?) then s
       else Function.update s error (true :: s error)) t := by
  induction checks with
  | nil => exact ⟨1, le_rfl, Code.Runs.action .skip s⟩
  | cons a xs ih =>
    obtain ⟨r, pass⟩ := a
    cases h : pass (s r).head?
    · refine ⟨2, by simp, ?_⟩
      simpa [checkGates, h, Action.perform] using
        Code.Runs.no (a := checkGates error xs) h (Code.Runs.action (.push error true) s)
    · obtain ⟨t, ht, hr⟩ := ih
      refine ⟨1 + t, by simp; omega, ?_⟩
      simpa only [checkGates, List.all_cons, h, Bool.true_and] using
        Code.Runs.yes (b := .action (.push error true)) h hr

private def primeSlots {K : Type} (reg : EntryRegister ↪ K) : PrimeRegister → K :=
  fun i => reg (.prime i)

private def divisibilityCode {K : Type} (reg : EntryRegister ↪ K) (m : Nat) : Code K :=
  .test (reg .dim) Option.isSome
    (.seq (copyStack (reg (.prime .value)) (reg (.prime .trials)) (reg (.prime .scratch)))
      (tableTest (reg (.prime .trials)) (reg .allowed) (arityDivisors m)))
    (.action (.push (reg .allowed) true))

private def orderCode {K : Type} (reg : EntryRegister ↪ K) : Code K :=
  .seq (copyStack (reg (.prime .value)) (reg .work) (reg (.prime .scratch)))
    (cancelOnes (reg .previous) (reg .work) (reg (.prime .scratch)))

private def entryGates {K : Type} (reg : EntryRegister ↪ K) : List (K × (Option Bool → Bool)) :=
  [(reg (.prime .answer), (· == some true)), (reg .allowed, (· == some true)),
    (reg .work, Option.isSome)]

private def cleanupEntry {K : Type} (reg : EntryRegister ↪ K) : Code K :=
  .seq (clearStack (reg (.prime .answer)))
    (.seq (clearStack (reg .allowed))
      (.seq (clearStack (reg .work))
        (.seq (clearStack (reg .previous))
          (.seq (moveStack (reg (.prime .value)) (reg .previous))
            (moveStack (reg .dim) (reg .total))))))

/-- Validate one prime/dimension record and accumulate its dimension.
Every prime is tested, including when the dimension is zero. -/
private def checkEntry {K : Type} (reg : EntryRegister ↪ K) (m : Nat) : Code K :=
  .seq (primeCode (primeSlots reg))
    (.seq (divisibilityCode reg m)
      (.seq (orderCode reg)
        (.seq (checkGates (reg .error) (entryGates reg)) (cleanupEntry reg))))


variable {K : Type} [DecidableEq K]

private theorem slot_ne (reg : EntryRegister ↪ K) {a b : EntryRegister} (h : a ≠ b) :
    reg a ≠ reg b := fun he => h (reg.injective he)

private abbrev Tally (n : Nat) : Word := List.replicate n true

private theorem divisibilityCode_run (reg : EntryRegister ↪ K) (s : Store K)
    {m n d : Nat} (hm : 3 ≤ m)
    (hv : s (reg (.prime .value)) = Tally n) (hd : s (reg .dim) = Tally d)
    (ht : s (reg (.prime .trials)) = [])
    (hs : s (reg (.prime .scratch)) = [])
    (ha : s (reg .allowed) = []) :
    ∃ t ≤ 8 * n + 5, (divisibilityCode reg m).Runs s
      (Function.update s (reg .allowed) [decide (d = 0 ∨ n ∣ m - 1)]) t := by
  cases d with
  | zero =>
    have hh : (s (reg .dim)).head?.isSome = false := by simp [hd]
    refine ⟨2, by omega, ?_⟩
    simpa [divisibilityCode, Action.perform, ha] using
      Code.Runs.no (a := .seq (copyStack (reg (.prime .value)) (reg (.prime .trials))
        (reg (.prime .scratch)))
        (tableTest (reg (.prime .trials)) (reg .allowed) (arityDivisors m))) hh
        (Code.Runs.action (.push (reg .allowed) true) s)
  | succ d =>
    let u := Function.update s (reg (.prime .trials)) (Tally n)
    have hc := copyStack_run (reg (.prime .value)) (reg (.prime .trials)) (reg (.prime .scratch))
      (slot_ne reg (by decide)) (slot_ne reg (by decide)) (slot_ne reg (by decide)) s hs
    rw [hv, ht, List.append_nil, List.length_replicate] at hc
    have hu : u (reg (.prime .trials)) = Tally n := by simp [u]
    have hue : u (reg .allowed) = [] := by
      simp [u, Function.update_of_ne (slot_ne reg (by decide : .allowed ≠ .prime .trials)), ha]
    obtain ⟨t, hb, hrun⟩ := tableTest_run (reg (.prime .trials)) (reg .allowed)
      (slot_ne reg (by decide)) (arityDivisors m) u
    rw [hu, List.length_replicate, arityDivisors_apply hm, hue] at hrun
    rw [hu, List.length_replicate] at hb
    have he : Function.update u (reg (.prime .trials)) [] = s := by
      dsimp [u]
      rw [Function.update_idem, ← ht, Function.update_eq_self]
    rw [he] at hrun
    have hh : (s (reg .dim)).head?.isSome = true := by simp [hd, List.replicate_succ]
    refine ⟨1 + (6 * n + 2 + t), by omega, ?_⟩
    simpa [divisibilityCode, u] using Code.Runs.yes
      (b := .action (.push (reg .allowed) true)) hh (Code.Runs.seq hc hrun)

private theorem orderCode_run (reg : EntryRegister ↪ K) (s : Store K)
    (p prev : Nat) (hv : s (reg (.prime .value)) = Tally p)
    (hp : s (reg .previous) = Tally prev) (hw : s (reg .work) = [])
    (hs : s (reg (.prime .scratch)) = []) :
    ∃ t ≤ 11 * p + 8, (orderCode reg).Runs s
      (tallyPair s (reg .previous) (reg .work) (prev - p) (p - prev)) t := by
  have hc := copyStack_run (reg (.prime .value)) (reg .work) (reg (.prime .scratch))
    (slot_ne reg (by decide)) (slot_ne reg (by decide)) (slot_ne reg (by decide)) s hs
  rw [hv, hw, List.append_nil, List.length_replicate] at hc
  have he : tallyPair s (reg .previous) (reg .work) prev p =
      Function.update s (reg .work) (Tally p) := by
    simp only [tallyPair, ← hp, Function.update_eq_self]
  obtain ⟨t, ht, hr⟩ := cancelOnes_run (reg .previous) (reg .work) (reg (.prime .scratch))
    (slot_ne reg (by decide)) (slot_ne reg (by decide)) (slot_ne reg (by decide))
    s (by simp [hs]) prev p
  rw [he] at hr
  refine ⟨6 * p + 2 + t, ?_, Code.Runs.seq hc hr⟩
  have hmin : min prev p ≤ p := min_le_right _ _
  omega

private def entryFrame (p d last count work : Nat) (answer allowed error : Word) :
    EntryRegister → Word
  | .prime .value => Tally p
  | .prime .answer => answer
  | .dim => Tally d
  | .previous => Tally last
  | .total => Tally count
  | .work => Tally work
  | .allowed => allowed
  | .error => error
  | _ => []

variable (reg : EntryRegister ↪ K) (base : Store K)

private noncomputable def entryStore (p d last count work : Nat) (answer allowed error : Word) :
    Store K := embedStore reg base (entryFrame p d last count work answer allowed error)

@[simp] private theorem entryStore_get (p d last count work : Nat) (answer allowed error : Word)
    (r : EntryRegister) :
    entryStore reg base p d last count work answer allowed error (reg r) =
      entryFrame p d last count work answer allowed error r :=
  embedStore_apply reg base _ r

private theorem clearAnswer (p d prev count work : Nat) (answer allowed error : Word) :
    (clearStack (reg (.prime .answer))).Runs
      (entryStore reg base p d prev count work answer allowed error)
      (entryStore reg base p d prev count work [] allowed error)
      (2 * answer.length + 1) := by
  simpa only [entryStore, embedStore_apply, entryFrame, ← embedStore_update,
    show Function.update (entryFrame p d prev count work answer allowed error)
      (.prime .answer) [] = entryFrame p d prev count work [] allowed error by
      funext r; cases r with
      | prime k => cases k <;> rfl
      | _ => rfl] using
    clearStack_run (reg (.prime .answer)) (entryStore reg base p d prev count work answer allowed error)

private theorem clearAllowed (p d prev count work : Nat) (allowed error : Word) :
    (clearStack (reg .allowed)).Runs
      (entryStore reg base p d prev count work [] allowed error)
      (entryStore reg base p d prev count work [] [] error)
      (2 * allowed.length + 1) := by
  simpa only [entryStore, embedStore_apply, entryFrame, ← embedStore_update,
    show Function.update (entryFrame p d prev count work [] allowed error)
      .allowed [] = entryFrame p d prev count work [] [] error by
      funext r; cases r with
      | prime k => cases k <;> rfl
      | _ => rfl] using
    clearStack_run (reg .allowed) (entryStore reg base p d prev count work [] allowed error)

private theorem clearWork (p d prev count work : Nat) (error : Word) :
    (clearStack (reg .work)).Runs
      (entryStore reg base p d prev count work [] [] error)
      (entryStore reg base p d prev count 0 [] [] error)
      (2 * work + 1) := by
  simpa only [entryStore, embedStore_apply, entryFrame, List.length_replicate, ← embedStore_update,
    show Function.update (entryFrame p d prev count work [] [] error)
      .work [] = entryFrame p d prev count 0 [] [] error by
      funext r; cases r with
      | prime k => cases k <;> rfl
      | _ => rfl] using
    clearStack_run (reg .work) (entryStore reg base p d prev count work [] [] error)

private theorem clearPrev (p d prev count : Nat) (error : Word) :
    (clearStack (reg .previous)).Runs
      (entryStore reg base p d prev count 0 [] [] error)
      (entryStore reg base p d 0 count 0 [] [] error)
      (2 * prev + 1) := by
  simpa only [entryStore, embedStore_apply, entryFrame, List.length_replicate, ← embedStore_update,
    show Function.update (entryFrame p d prev count 0 [] [] error)
      .previous [] = entryFrame p d 0 count 0 [] [] error by
      funext r; cases r with
      | prime k => cases k <;> rfl
      | _ => rfl] using
    clearStack_run (reg .previous) (entryStore reg base p d prev count 0 [] [] error)

private theorem advancePrime (p d count : Nat) (error : Word) :
    (moveStack (reg (.prime .value)) (reg .previous)).Runs
      (entryStore reg base p d 0 count 0 [] [] error)
      (entryStore reg base 0 d p count 0 [] [] error) (2 * p + 1) := by
  have hr := moveStack_run (reg (.prime .value)) (reg .previous) (slot_ne reg (by decide))
    (entryStore reg base p d 0 count 0 [] [] error)
  simp only [entryStore, embedStore_apply, entryFrame, List.reverse_replicate,
    List.length_replicate, List.replicate_zero, List.append_nil, ← embedStore_update] at hr
  have he : Function.update (Function.update (entryFrame p d 0 count 0 [] [] error)
      (.prime .value) []) .previous (Tally p) = entryFrame 0 d p count 0 [] [] error := by
    funext r
    cases r with
    | prime k => cases k <;> rfl
    | _ => rfl
  rw [he] at hr
  exact hr

private theorem advanceDimension (p d count : Nat) (error : Word) :
    (moveStack (reg .dim) (reg .total)).Runs
      (entryStore reg base 0 d p count 0 [] [] error)
      (entryStore reg base 0 0 p (d + count) 0 [] [] error) (2 * d + 1) := by
  have hr := moveStack_run (reg .dim) (reg .total) (slot_ne reg (by decide))
    (entryStore reg base 0 d p count 0 [] [] error)
  simp only [entryStore, embedStore_apply, entryFrame, List.reverse_replicate, List.length_replicate,
    ← List.replicate_add, ← embedStore_update] at hr
  have he : Function.update (Function.update (entryFrame 0 d p count 0 [] [] error)
      .dim []) .total (Tally (d + count)) = entryFrame 0 0 p (d + count) 0 [] [] error := by
    funext r
    cases r with
    | prime k => cases k <;> rfl
    | _ => rfl
  rw [he] at hr
  exact hr

private theorem cleanupEntry_run (p d prev count work : Nat) (a b : Bool) (error : Word) :
    ∃ t ≤ 2 * (prev + work + p + d) + 10, (cleanupEntry reg).Runs
      (entryStore reg base p d prev count work [a] [b] error)
      (entryStore reg base 0 0 p (d + count) 0 [] [] error) t := by
  refine ⟨3 + (3 + ((2 * work + 1) + ((2 * prev + 1) + ((2 * p + 1) + (2 * d + 1))))),
    by omega, ?_⟩
  exact Code.Runs.seq (clearAnswer reg base _ _ _ _ _ _ _ _)
    (Code.Runs.seq (clearAllowed reg base _ _ _ _ _ _ _)
      (Code.Runs.seq (clearWork reg base _ _ _ _ _ _)
        (Code.Runs.seq (clearPrev reg base _ _ _ _ _)
          (Code.Runs.seq (advancePrime reg base _ _ _ _) (advanceDimension reg base _ _ _ _)))))

private theorem checkEntry_run {m : Nat} (hm : 3 ≤ m) (p d prev n : Nat) :
    ∃ t ≤ primeTimeBound p + 30 * (p + d + prev) + 30, (checkEntry reg m).Runs
      (entryStore reg base p d prev n 0 [] [] [])
      (entryStore reg base 0 0 p (d + n) 0 [] [] (if entryOK m prev p d then [] else [true])) t := by
  let a : Bool := decide p.Prime
  let b : Bool := decide (d = 0 ∨ p ∣ m - 1)
  let err : Word := if entryOK m prev p d then [] else [true]
  let s₀ := entryStore reg base p d prev n 0 [] [] []
  let s₁ := entryStore reg base p d prev n 0 [a] [] []
  let s₂ := entryStore reg base p d prev n 0 [a] [b] []
  let s₃ := entryStore reg base p d (prev - p) n (p - prev) [a] [b] []
  let s₄ := entryStore reg base p d (prev - p) n (p - prev) [a] [b] err
  have hinj : Function.Injective (primeSlots reg) := by
    intro x y h
    exact EntryRegister.prime.inj (reg.injective h)
  obtain ⟨t₁, hb₁, h₁⟩ := primeCode_run (primeSlots reg) hinj s₀ p
    (by simp [primeSlots, s₀, entryFrame, tally]) (fun i hi => by
      cases i <;> simp_all [primeSlots, s₀, entryFrame])
  have e₁ : Function.update s₀ (primeSlots reg .answer) [decide p.Prime] = s₁ := by
    unfold s₀ s₁ primeSlots entryStore
    rw [← embedStore_update]
    congr 1
    funext r
    cases r with
    | prime k => cases k <;> rfl
    | _ => rfl
  rw [e₁] at h₁
  obtain ⟨t₂, hb₂, h₂⟩ := divisibilityCode_run reg s₁ hm (n := p) (d := d)
    (by simp [s₁, entryFrame]) (by simp [s₁, entryFrame])
    (by simp [s₁, entryFrame]) (by simp [s₁, entryFrame]) (by simp [s₁, entryFrame])
  have e₂ : Function.update s₁ (reg .allowed) [b] = s₂ := by
    unfold s₁ s₂ entryStore
    rw [← embedStore_update]
    congr 1
    funext r
    cases r with
    | prime k => cases k <;> rfl
    | _ => rfl
  rw [e₂] at h₂
  obtain ⟨t₃, hb₃, h₃⟩ := orderCode_run reg s₂ p prev
    (by simp [s₂, entryFrame]) (by simp [s₂, entryFrame])
    (by simp [s₂, entryFrame]) (by simp [s₂, entryFrame])
  have e₃ : tallyPair s₂ (reg .previous) (reg .work) (prev - p) (p - prev) = s₃ := by
    unfold s₂ s₃ tallyPair entryStore
    rw [← embedStore_update, ← embedStore_update]
    congr 1
    funext r
    cases r with
    | prime k => cases k <;> rfl
    | _ => rfl
  rw [e₃] at h₃
  obtain ⟨t₄, hb₄, h₄⟩ := checkGates_run (reg .error) s₃ (entryGates reg)
  have he₄ : ((entryGates reg).all fun (r, pass) => pass (s₃ r).head?) = entryOK m prev p d := by
    apply Bool.eq_iff_iff.mpr
    simp only [entryGates, List.all_cons, List.all_nil, Bool.and_true, s₃, entryStore_get,
      entryFrame, List.head?_cons, Option.some.injEq, beq_iff_eq, entryOK, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, a, b, trialPrime_eq, ← Nat.dvd_iff_mod_eq_zero,
      tally_head, decide_eq_true_eq, Nat.sub_ne_zero_iff_lt]
    tauto
  rw [he₄] at h₄
  have e₄ : (if entryOK m prev p d then s₃ else
      Function.update s₃ (reg .error) (true :: s₃ (reg .error))) = s₄ := by
    cases he : entryOK m prev p d
    · simp only [he, Bool.false_eq_true, ite_false, s₃, s₄, err, entryStore_get, entryFrame]
      unfold entryStore
      rw [← embedStore_update]
      congr 1
      funext r
      cases r with
      | prime k => cases k <;> rfl
      | _ => rfl
    · simp [he, s₃, s₄, err]
  rw [e₄] at h₄
  obtain ⟨t₅, hb₅, h₅⟩ := cleanupEntry_run reg base p d (prev - p) n (p - prev) a b err
  refine ⟨t₁ + (t₂ + (t₃ + (t₄ + t₅))), ?_, ?_⟩
  · simp only [entryGates, List.length_cons, List.length_nil] at hb₄
    omega
  · exact Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ (Code.Runs.seq h₄ h₅)))


private def seedPayload (m n : Nat) (w : Word) : Option Nat := do
  let (ds, tail) ← readList readShapeEntry n w
  if checkShape m ds && tail.isEmpty then some (ds.map Prod.snd).sum else none

private structure HeaderState where
  previous : Nat
  total : Nat
  remaining : Word
  ok : Bool

private def HeaderState.advance (m : Nat) (s : HeaderState) : HeaderState :=
  if s.ok then
    match readShapeEntry s.remaining with
    | none => {s with remaining := [], ok := false}
    | some ((p, d), tail) => ⟨p, d + s.total, tail, entryOK m s.previous p d⟩
  else s

private def HeaderState.after (m : Nat) : Nat → HeaderState → HeaderState
  | 0, s => s
  | n + 1, s => HeaderState.after m n (s.advance m)

private def HeaderState.result (s : HeaderState) : Option Nat :=
  if s.ok && s.remaining.isEmpty then some s.total else none

private theorem after_result (m n : Nat) (s : HeaderState) :
    (s.after m n).result = (if s.ok then do
      let (ds, tail) ← readList readShapeEntry n s.remaining
      if checkEntries m s.previous ds && tail.isEmpty then some ((ds.map Prod.snd).sum + s.total)
      else none
    else none) := by
  induction n generalizing s with
  | zero =>
    cases h : s.ok <;> simp [HeaderState.after, HeaderState.result, checkEntries, readList, h]
  | succ n ih =>
    change (HeaderState.after m n (s.advance m)).result = _
    rw [ih]
    cases h : s.ok
    · simp [HeaderState.advance, h]
    · cases he : readShapeEntry s.remaining with
      | none => simp [HeaderState.advance, h, he, readList]
      | some row =>
        obtain ⟨⟨p, d⟩, tail⟩ := row
        cases hb : entryOK m s.previous p d
        · cases hl : readList readShapeEntry n tail <;>
            simp [HeaderState.advance, readList, h, he, hb, hl, checkEntries]
        · cases hl : readList readShapeEntry n tail with
          | none => simp [HeaderState.advance, readList, h, he, hb, hl, checkEntries]
          | some result =>
            obtain ⟨ds, rest⟩ := result
            simp [HeaderState.advance, readList, h, he, hb, hl, checkEntries,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem after_result_initial (m n : Nat) (w : Word) :
    (HeaderState.after m n ⟨0, 0, w, true⟩).result = seedPayload m n w := by
  rw [after_result]
  simp [seedPayload, checkEntries_checkShape]

private def HeaderState.bounded (s : HeaderState) (N : Nat) : Prop :=
  s.previous ≤ N ∧ s.total + s.remaining.length ≤ N

private theorem advance_bounded (m N : Nat) (s : HeaderState) (hs : s.bounded N) :
    (s.advance m).bounded N := by
  cases h : s.ok
  · simpa [HeaderState.advance, h] using hs
  · unfold HeaderState.bounded at hs
    cases hp : readShapeEntry s.remaining with
    | none =>
      simp [HeaderState.advance, HeaderState.bounded, h, hp]
      omega
    | some r =>
      obtain ⟨⟨p, d⟩, tail⟩ := r
      have hlen := congrArg List.length (readShapeEntry_exact.mp hp)
      simp only [encodeShapeEntry, List.length_append, unaryLength] at hlen
      simp only [HeaderState.advance, HeaderState.bounded, h, ite_true, hp]
      omega

private theorem after_bounded (m n N : Nat) (s : HeaderState) (hs : s.bounded N) :
    (s.after m n).bounded N := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih _ (advance_bounded m N s hs)

private theorem embedStore_outside (reg : EntryRegister ↪ K) (base : Store K)
    (v : EntryRegister → Word) (r : K) (hr : ∀ i, reg i ≠ r) :
    embedStore reg base v r = base r := by
  classical
  simp [embedStore, show ¬ ∃ i, reg i = r by simpa using hr]

private theorem embedStore_update_outside (reg : EntryRegister ↪ K) (base : Store K)
    (v : EntryRegister → Word) (r : K) (hr : ∀ i, reg i ≠ r) (w : Word) :
    Function.update (embedStore reg base v) r w =
      embedStore reg (Function.update base r w) v := by
  classical
  funext j
  by_cases he : ∃ i, reg i = j
  · obtain ⟨i, rfl⟩ := he
    simp [hr i]
  · have hne (i : EntryRegister) : reg i ≠ j := fun hi => he ⟨i, hi⟩
    simp only [embedStore_outside reg _ _ j hne]
    by_cases hj : j = r <;> simp [Function.update_apply, hj,
      embedStore_outside reg base v j hne]

private def HeaderState.error (s : HeaderState) : Word :=
  if s.ok then [] else [true]

private noncomputable def headerStateStore (reg : EntryRegister ↪ K) (base : Store K)
    (input : K) (s : HeaderState) : Store K :=
  entryStore reg (Function.update base input s.remaining)
    0 0 s.previous s.total 0 [] [] s.error

private def readEntry {K : Type} (reg : EntryRegister ↪ K) (m : Nat) (input : K) : Code K :=
  readPairWith input (reg (.prime .value)) (reg .dim) (reg .error) (checkEntry reg m)

private theorem readEntry_run (reg : EntryRegister ↪ K) (base : Store K) (input : K)
    (hi : ∀ i, reg i ≠ input) {m : Nat} (hm : 3 ≤ m) (s : HeaderState) (hs : s.ok = true)
    (N : Nat) (hN : s.bounded N) :
    ∃ t ≤ primeTimeBound N + 120 * N + 50, (readEntry reg m input).Runs
      (headerStateStore reg base input s) (headerStateStore reg base input (s.advance m)) t := by
  let start := headerStateStore reg base input s
  let pk := reg (.prime .value)
  let dk := reg .dim
  let ek := reg .error
  have hip : input ≠ pk := (hi _).symm
  have hid : input ≠ dk := (hi _).symm
  have hie : input ≠ ek := (hi _).symm
  have hpd : pk ≠ dk := slot_ne reg (by decide)
  have hpe : pk ≠ ek := slot_ne reg (by decide)
  have hde : dk ≠ ek := slot_ne reg (by decide)
  have hin : start input = s.remaining := by
    simp [start, headerStateStore, entryStore, embedStore_outside reg _ _ input hi]
  have hpk : start pk = [] := by simp [start, headerStateStore, pk, entryFrame]
  have hdk : start dk = [] := by simp [start, headerStateStore, dk, entryFrame]
  have hek : start ek = [] := by
    simp [start, headerStateStore, ek, entryFrame, HeaderState.error, hs]
  have updateInput (tail : Word) :
      Function.update start input tail =
        entryStore reg (Function.update base input tail) 0 0 s.previous s.total 0 [] [] [] := by
    simp [start, headerStateStore, entryStore, embedStore_update_outside reg _ _ input hi,
      Function.update_idem, HeaderState.error, hs]
  cases hread : readShapeEntry s.remaining with
  | none =>
    obtain ⟨t, ht, hr⟩ := readPairWith_none input pk dk ek (checkEntry reg m) hip hid hie
      hpd hpe hde start hpk hdk hek (by simpa [hin] using hread)
    rw [hin] at ht
    rw [updateInput []] at hr
    have hresult :
        Function.update (entryStore reg (Function.update base input []) 0 0 s.previous
          s.total 0 [] [] []) ek [true] = headerStateStore reg base input (s.advance m) := by
      simp only [HeaderState.advance, hs, ite_true, hread, headerStateStore, HeaderState.error,
        Bool.false_eq_true, ite_false, entryStore, ek, ← embedStore_update]
      congr 1
      funext i
      cases i with
      | prime j => cases j <;> rfl
      | _ => rfl
    rw [hresult] at hr
    refine ⟨t, ?_, hr⟩
    unfold HeaderState.bounded at hN
    omega
  | some r =>
    obtain ⟨⟨p, d⟩, w⟩ := r
    let target := entryStore reg (Function.update base input w) 0 0 p (d + s.total) 0 [] []
      (if entryOK m s.previous p d then [] else [true])
    obtain ⟨t, ht, hr⟩ := checkEntry_run reg (Function.update base input w) hm p d s.previous s.total
    have hform : pairFields start input pk dk p d w =
        entryStore reg (Function.update base input w) p d s.previous s.total 0 [] [] [] := by
      unfold pairFields
      rw [updateInput w]
      simp only [entryStore, pk, dk, ← embedStore_update]
      congr 1
      funext i
      cases i with
      | prime j => cases j <;> rfl
      | _ => rfl
    rw [← hform] at hr
    have hword : start input = unary p ++ unary d ++ w := by
      rw [hin]
      simpa only [encodeShapeEntry, List.append_assoc] using readShapeEntry_exact.mp hread
    have hout := readPairWith_some input pk dk ek (checkEntry reg m) hip hid hie hpd hpe hde
      start target hpk hdk hek p d w t hr
    rw [← hword, Function.update_eq_self] at hout
    have htarget : target = headerStateStore reg base input (s.advance m) := by
      simp [target, headerStateStore, HeaderState.advance, hs, hread, HeaderState.error]
    rw [htarget] at hout
    refine ⟨2 * (p + d) + 8 + t, ?_, hout⟩
    unfold HeaderState.bounded at hN
    have hlen := congrArg List.length hword
    simp only [hin, List.length_append, unaryLength] at hlen
    have hprime := primeTimeBound_mono (show p ≤ N by omega)
    omega


private def readHeaderEntries (reg : EntryRegister ↪ K) (m : Nat) (input count : K) : Code K :=
  repeatUnlessError count (reg .error) (readEntry reg m input)

private theorem readHeaderEntries_run (reg : EntryRegister ↪ K) (base : Store K)
    (input count : K) (hic : input ≠ count)
    (hi : ∀ i, reg i ≠ input) (hc : ∀ i, reg i ≠ count)
    {m : Nat} (hm : 3 ≤ m) (n N : Nat) (s : HeaderState) (hN : s.bounded N) :
    ∃ t ≤ (primeTimeBound N + 120 * N + 54) * n + 1,
      (readHeaderEntries reg m input count).Runs
        (Function.update (headerStateStore reg base input s) count (Tally n))
        (Function.update (headerStateStore reg base input (s.after m n)) count []) t := by
  have updateCount (u : HeaderState) (w : Word) :
      Function.update (headerStateStore reg base input u) count w =
        headerStateStore reg (Function.update base count w) input u := by
    simp only [headerStateStore, entryStore, embedStore_update_outside reg _ _ count hc]
    rw [Function.update_comm hic]
  induction n generalizing s with
  | zero => exact ⟨1, by simp, Code.Runs.stop (by simp)⟩
  | succ n ih =>
    let u := headerStateStore reg base input s
    let v := headerStateStore reg base input (s.advance m)
    let tally := Tally n
    have herror : (Function.update u count tally (reg .error)).head?.isSome = !s.ok := by
      cases hs : s.ok <;>
        simp [u, headerStateStore, Function.update_of_ne (hc _), entryFrame, HeaderState.error, hs]
    have hbody : ∃ t ≤ primeTimeBound N + 120 * N + 52,
        (Code.test (reg .error) Option.isSome (.action .skip) (readEntry reg m input)).Runs
          (Function.update u count tally) (Function.update v count tally) t := by
      cases hs : s.ok
      · have hv : v = u := by simp [u, v, HeaderState.advance, hs]
        rw [hv]
        refine ⟨2, by omega, Code.Runs.yes ?_ (Code.Runs.action .skip _)⟩
        simp [herror, hs]
      · obtain ⟨t, ht, hr⟩ := readEntry_run reg (Function.update base count tally) input hi hm s hs N hN
        rw [← updateCount, ← updateCount] at hr
        refine ⟨1 + t, by omega, Code.Runs.no ?_ hr⟩
        simp [herror, hs]
    obtain ⟨a, ha, h₁⟩ := hbody
    obtain ⟨b, hb, h₂⟩ := ih (s.advance m) (advance_bounded m N s hN)
    have hp := Code.Runs.action (.pop count) (Function.update u count (Tally (n + 1)))
    simp only [Action.perform, Function.update_self, List.replicate_succ, List.tail_cons,
      Function.update_idem] at hp
    refine ⟨1 + (1 + a) + b, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · exact Code.Runs.again (by simp [List.replicate_succ]) (Code.Runs.seq hp h₁) h₂

private noncomputable def headerBudget : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  (6 * X ^ 3 + 26 * X ^ 2 + 141 * X + 70) * X + 1

private theorem readHeaderEntries_middle
    (reg : EntryRegister ↪ K) (input count output : K) (hic : input ≠ count) (hio : input ≠ output)
    (hi : ∀ i, reg i ≠ input) (hc : ∀ i, reg i ≠ count) (ho : ∀ i, reg i ≠ output)
    {m : Nat} (hm : 3 ≤ m) (n : Nat) (w : Word) (N : Nat) (hN : n + w.length ≤ N) :
    ∃ t steps, steps ≤ headerBudget.eval N ∧
      (readHeaderEntries reg m input count).Runs
        (Function.update (only input w) count (Tally n)) t steps ∧
      seedResult input (reg .error) (reg .total) t = seedPayload m n w ∧
      t output = [] ∧ (∀ k, (t k).length ≤ N + 1) := by
  let base : Store K := fun _ => []
  let start : HeaderState := ⟨0, 0, w, true⟩
  let done := start.after m n
  let t := Function.update (headerStateStore reg base input done) count []
  have hs : start.bounded N := by simp [start, HeaderState.bounded]; omega
  have hstart : headerStateStore reg base input start = only input w := by
    funext k
    by_cases he : ∃ i, reg i = k
    · obtain ⟨i, rfl⟩ := he
      simp only [headerStateStore, entryStore_get, start, HeaderState.error, ite_true, only,
        ite_eq_right (hi i)]
      cases i with
      | prime j => cases j <;> rfl
      | _ => rfl
    · have hne (i : EntryRegister) : reg i ≠ k := fun he' => he ⟨i, he'⟩
      simp [headerStateStore, entryStore, embedStore_outside reg _ _ k hne, base,
        Function.update_apply, only, start]
  obtain ⟨steps, hsteps, hr⟩ := readHeaderEntries_run reg base input count hic hi hc hm n N start hs
  rw [hstart] at hr
  have hdone := after_bounded m n N start hs
  change done.bounded N at hdone
  unfold HeaderState.bounded at hdone
  have hresult : seedResult input (reg .error) (reg .total) t = done.result := by
    have hin : t input = done.remaining := by
      simp [t, headerStateStore, entryStore, hic, embedStore_outside reg _ _ input hi]
    have he : t (reg .error) = done.error := by
      simp [t, headerStateStore, Function.update_of_ne (hc _), entryFrame]
    have ht : t (reg .total) = Tally done.total := by
      simp [t, headerStateStore, Function.update_of_ne (hc _), entryFrame]
    rw [seedResult, hin, he, ht, List.length_replicate, HeaderState.result]
    cases h : done.ok <;> cases hw : done.remaining <;> simp [HeaderState.error, h, hw]
  refine ⟨t, steps, ?_, hr, hresult.trans (after_result_initial m n w), ?_, ?_⟩
  · have hmultip := Nat.mul_le_mul_left (primeTimeBound N + 120 * N + 54) (show n ≤ N by omega)
    apply hsteps.trans (Nat.add_le_add_right hmultip 1) |>.trans_eq
    rw [primeTimeBound_eq]
    simp only [headerBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    ring
  · by_cases h : output = count
    · simp [t, h]
    · simp [t, h, headerStateStore, entryStore, embedStore_outside reg _ _ output ho, base,
        Function.update_of_ne hio.symm]
  · intro k
    by_cases hkc : k = count
    · simp [t, hkc]
    · rw [show t k = headerStateStore reg base input done k by simp [t, hkc]]
      by_cases he : ∃ i, reg i = k
      · obtain ⟨i, rfl⟩ := he
        simp only [headerStateStore, entryStore_get]
        cases i with
        | prime j => cases j <;> simp [entryFrame]
        | error => cases h : done.ok <;> simp [entryFrame, HeaderState.error, h]
        | _ => simp [entryFrame] <;> omega
      · have hne (i : EntryRegister) : reg i ≠ k := fun he' => he ⟨i, he'⟩
        by_cases he' : k = input
        · simp [he', headerStateStore, entryStore, embedStore_outside reg _ _ input hi]; omega
        · simp [headerStateStore, entryStore, embedStore_outside reg _ _ k hne, base, he']

end HeaderEntry

namespace SeedMachineComposition

open StackProgram

private theorem seedDimensionOf_seedPayload (m : Nat) (w : Word) :
    seedDimensionOf (HeaderEntry.seedPayload m) w = readSeedDimension m w := by
  let result := prefixResult (unary 9) w
  have hprefix : result.2 = true ↔ readUnary w = some (9, result.1) :=
    prefixResult_valid.trans readUnary_exact.symm
  change (if result.2 then (readUnary result.1).bind fun (n, tail) =>
    HeaderEntry.seedPayload m n tail else none) = _
  cases hflag : result.2 with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    unfold readSeedDimension
    cases ht : readUnary w with
    | none => rfl
    | some tag =>
      obtain ⟨p, tail⟩ := tag
      have hne : p ≠ 9 := by
        intro he
        subst p
        have heq := readUnary_exact.mp ht
        have hh : result = (tail, true) := by
          unfold result
          rw [heq, prefixResult_append]
        rw [hh] at hflag
        contradiction
      simp [ht, hne]
  | true =>
    have ht := hprefix.mp hflag
    simp only [ite_true, readSeedDimension, ht, bind, Option.bind_some, ne_eq, not_true_eq_false,
      ite_false, readNumericSpace, readCounted]
    cases hc : readUnary result.1 with
    | none => rfl
    | some value =>
      obtain ⟨n, tail⟩ := value
      simp only [Option.bind_some]
      unfold HeaderEntry.seedPayload
      cases hr : readList readShapeEntry n tail with
      | none => rfl
      | some entry =>
        obtain ⟨ds, rest⟩ := entry
        cases hv : checkShape m ds <;> simp [bind, hr, hv]

private noncomputable def seedCleanupKeys (K : Type) [DecidableEq K] [Fintype K] : List (SeedStacks K) :=
  (Finset.univ : Finset (SeedStacks K)).toList.filter (· != Sum.inr SeedWriter.Stack.left)

private theorem seedCleanupKeys_mem (K : Type) [DecidableEq K] [Fintype K] (k : SeedStacks K) :
    k ∈ seedCleanupKeys K ↔ k ≠ Sum.inr SeedWriter.Stack.left := by
  simp [seedCleanupKeys]

/-- A bounded header validator extends to a polynomial-time seed machine
with exact input validation and canonical output on every word. -/
private theorem runSeeds_polyTime_of_middle {K : Type} [DecidableEq K] [Fintype K]
    (m : Nat) (middle : Code (SeedStacks K)) (input count error total : K)
    (hic : input ≠ count) (hie : input ≠ error) (hce : count ≠ error)
    (budget : Polynomial Nat)
    (hmid : ∀ n (w : Word) N, n + w.length ≤ N →
      ∃ t steps, steps ≤ budget.eval N ∧
        middle.Runs (Function.update (only (.inl input) w) (.inl count) (List.replicate n true)) t
          steps ∧
        seedResult (.inl input) (.inl error) (.inl total) t = HeaderEntry.seedPayload m n w ∧
        t (.inr .left) = [] ∧ (∀ k, (t k).length ≤ N + 1)) :
    TimeModelSpec.polyTime id id (runSeeds m) := by
  let reader := seedReader (.inl input) (.inl count) (.inl error) (.inl total)
    (.inr .left) (seedCleanupKeys K) middle
  apply runSeeds_polyTime_of_parser m reader input (seedReaderBudget budget (seedCleanupKeys K).length)
  intro w
  have h := seedReader_run (.inl input) (.inl count) (.inl error) (.inl total)
    (.inr .left) (seedCleanupKeys K) middle (fun h => hic (Sum.inl_injective h))
    (fun h => hie (Sum.inl_injective h)) (fun h => hce (Sum.inl_injective h))
    (by simp) (by simp) (by simp) (by simp) (seedCleanupKeys_mem K)
    budget (HeaderEntry.seedPayload m) hmid w
  rw [seedDimensionOf_seedPayload] at h
  exact h

end SeedMachineComposition

section SeedSubroutine

open HeaderEntry SeedMachineComposition

private inductive SeedHeaderControl
  | input | count
  deriving DecidableEq

private instance : Fintype SeedHeaderControl :=
  ⟨{.input, .count}, by intro r; cases r <;> simp⟩

private abbrev SeedHeader := SeedHeaderControl ⊕ EntryRegister

private abbrev headerSlot (r : SeedHeaderControl) : SeedHeader := .inl r
private abbrev entrySlot (r : EntryRegister) : SeedHeader := .inr r

private def entryRegisters : EntryRegister ↪ SeedStacks SeedHeader :=
  ⟨fun r => .inl (entrySlot r), Sum.inl_injective.comp Sum.inr_injective⟩

/-- Tag 9, including complete header validation and cleanup, is computed by a
finite-alphabet machine in polynomial time on every bit word. -/
theorem runSeeds_polyTime {m : Nat} (hm : 3 ≤ m) :
    TimeModelSpec.polyTime id id (runSeeds m) := by
  let input := headerSlot .input
  let count := headerSlot .count
  let error := entrySlot .error
  let total := entrySlot .total
  let middle := readHeaderEntries entryRegisters m (.inl input) (.inl count)
  apply runSeeds_polyTime_of_middle m middle input count error total (by decide) (by decide)
    (by decide) headerBudget
  intro n w N hN
  exact readHeaderEntries_middle entryRegisters (.inl input) (.inl count) (.inr .left)
    (by decide) (by decide)
    (fun i h => by simpa [entryRegisters, input, headerSlot, entrySlot] using h)
    (fun i h => by simpa [entryRegisters, count, headerSlot, entrySlot] using h)
    (fun i h => by simpa [entryRegisters] using h) hm n w N hN

end SeedSubroutine

/-- The dedicated seed route agrees with the reference dispatcher on every
word with a tag 9 prefix, including malformed bodies. -/
theorem runSeeds_eq_reference {m k : Nat} (hm : 3 ≤ m) {w tail : Word}
    (htag : readUnary w = some (9, tail)) : runSeeds m w = runReference m k w := by
  cases hdec : decode m k w with
  | none =>
    have hb : ¬∃ P : PrimeSpace, (∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1) ∧
        w = (Request.seeds P).encode := by
      rintro ⟨P, hv, rfl⟩
      have hd := (decode_exact (m := m) (k := k) (r := Request.seeds P) (w := (Request.seeds P).encode) hm).mpr
        ⟨⟨⟨hm, hv⟩, trivial⟩, rfl⟩
      rw [hd] at hdec
      cases hdec
    rw [runSeeds_malformed hb]
    simp [runReference, hdec]
  | some r =>
    obtain ⟨hv, rfl⟩ := (decode_exact hm).mp hdec
    have h := congrArg (fun v => v.map Prod.fst) htag
    have hu : readUnary r.encode =
        some ((requestTag r).code, encodeSpace r.space ++ payload r) :=
      readUnary_exact.mpr (by rw [encode_payload, List.append_assoc])
    rw [hu] at h
    have he : (requestTag r).code = 9 := by simpa using h
    cases r with
    | scopeRows P tables => cases he
    | select P s x => cases he
    | masks P n owner values s x => cases he
    | seeds P =>
      simpa [runReference, hdec] using (runSeeds_valid (P := P) hv.1)

namespace HeaderEntry

open StackProgram MachineSubroutine

private def expandedShape (entries : List (Nat × Nat)) : List Nat :=
  entries.flatMap fun (p, d) => List.replicate d p

private abbrev reversedBlock (p d : Nat) : Word :=
  ((List.replicate d p).flatMap unary).reverse

private structure LabelledState where
  header : HeaderState
  labels : Word

private def LabelledState.advance (m : Nat) (s : LabelledState) : LabelledState :=
  ⟨s.header.advance m,
    if s.header.ok then
      match readShapeEntry s.header.remaining with
      | none => s.labels
      | some ((p, d), _) => reversedBlock p d ++ s.labels
    else s.labels⟩

private def LabelledState.after (m : Nat) : Nat → LabelledState → LabelledState
  | 0, s => s
  | n + 1, s => LabelledState.after m n (s.advance m)

private def LabelledState.bounded (s : LabelledState) (N : Nat) : Prop :=
  s.header.bounded N ∧ s.labels.length ≤ (N + 1) * s.header.total

private theorem advanceLabelled_bounded (m N : Nat) (s : LabelledState) (hs : s.bounded N) :
    (s.advance m).bounded N := by
  refine ⟨advance_bounded m N s.header hs.1, ?_⟩
  have hb := hs.2
  cases h : s.header.ok
  · simpa [LabelledState.advance, HeaderState.advance, h] using hb
  · cases hr : readShapeEntry s.header.remaining with
    | none => simpa [LabelledState.advance, HeaderState.advance, h, hr] using hb
    | some r =>
      obtain ⟨⟨p, d⟩, tail⟩ := r
      have hp : p ≤ N := by
        have hlen := congrArg List.length (readShapeEntry_exact.mp hr)
        have hN := hs.1.2
        simp only [encodeShapeEntry, List.length_append, unaryLength] at hlen
        omega
      have hl : (reversedBlock p d).length = d * (p + 1) := by
        simp [List.length_flatMap, unaryLength]
      simp only [LabelledState.advance, HeaderState.advance, h, ite_true, hr,
        List.length_append, hl]
      calc
        d * (p + 1) + s.labels.length ≤ (N + 1) * d + (N + 1) * s.header.total :=
          Nat.add_le_add (by rw [Nat.mul_comm d]; exact Nat.mul_le_mul_right d (by omega)) hb
        _ = _ := (Nat.mul_add _ _ _).symm

private theorem afterLabelled_bounded (m n N : Nat) (s : LabelledState) (hs : s.bounded N) :
    (s.after m n).bounded N := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih _ (advanceLabelled_bounded m N s hs)

private def LabelledState.result (s : LabelledState) : Option (Word × Nat × Word) :=
  if s.header.ok then some (s.labels, s.header.total, s.header.remaining) else none

private theorem labelledAfter_result (m n : Nat) (s : LabelledState) :
    (s.after m n).result = (if s.header.ok then do
      let (ds, tail) ← readList readShapeEntry n s.header.remaining
      if checkEntries m s.header.previous ds then
        some (((expandedShape ds).flatMap unary).reverse ++ s.labels, (ds.map Prod.snd).sum + s.header.total, tail)
      else none
    else none) := by
  induction n generalizing s with
  | zero =>
    cases h : s.header.ok <;>
      simp [LabelledState.after, LabelledState.result, checkEntries, readList, expandedShape, h]
  | succ n ih =>
    change (LabelledState.after m n (s.advance m)).result = _
    rw [ih]
    cases h : s.header.ok
    · simp [LabelledState.advance, HeaderState.advance, h]
    · cases he : readShapeEntry s.header.remaining with
      | none => simp [LabelledState.advance, HeaderState.advance, h, he, readList]
      | some row =>
        obtain ⟨⟨p, d⟩, tail⟩ := row
        cases hb : entryOK m s.header.previous p d
        · cases hl : readList readShapeEntry n tail <;>
            simp [LabelledState.advance, HeaderState.advance, readList, h, he, hb, hl, checkEntries]
        · cases hl : readList readShapeEntry n tail with
          | none => simp [LabelledState.advance, HeaderState.advance, readList, h, he, hb, hl, checkEntries]
          | some result =>
            obtain ⟨ds, rest⟩ := result
            simp [LabelledState.advance, HeaderState.advance, readList, h, he, hb, hl, checkEntries,
              expandedShape, List.flatMap_append, List.reverse_append, List.append_assoc,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private def labelPayload (m n : Nat) (w : Word) : Option (Word × Nat × Word) := do
  let (ds, tail) ← readList readShapeEntry n w
  if checkShape m ds then
    some (((expandedShape ds).flatMap unary).reverse, (ds.map Prod.snd).sum, tail)
  else none

private theorem labelledAfter_result_initial (m n : Nat) (w : Word) :
    (LabelledState.after m n ⟨⟨0, 0, w, true⟩, []⟩).result = labelPayload m n w := by
  rw [labelledAfter_result]
  simp [labelPayload, checkEntries_checkShape]

variable {K : Type} [DecidableEq K]

private noncomputable def labelStateStore (reg : EntryRegister ↪ K) (base : Store K)
    (input labels : K) (s : LabelledState) : Store K :=
  headerStateStore reg (Function.update base labels s.labels) input s.header

private def readLabelEntry (reg : EntryRegister ↪ K) (m : Nat) (input labels buffer : K) : Code K :=
  readPairWith input (reg (.prime .value)) (reg .dim) (reg .error)
    (.seq (expandEntryLabels (reg (.prime .value)) (reg .dim) buffer labels (reg (.prime .scratch)))
      (checkEntry reg m))

private theorem readLabelEntry_run (reg : EntryRegister ↪ K) (base : Store K)
    (input labels buffer : K) (hil : input ≠ labels) (hib : input ≠ buffer) (hlb : labels ≠ buffer)
    (hi : ∀ i, reg i ≠ input) (hl : ∀ i, reg i ≠ labels) (hb : ∀ i, reg i ≠ buffer)
    (hempty : base buffer = []) {m : Nat} (hm : 3 ≤ m) (s : LabelledState) (hs : s.header.ok = true)
    (N : Nat) (hN : s.header.bounded N) :
    ∃ t ≤ primeTimeBound N + (6 * N + 5) * N + 126 * N + 53,
      (readLabelEntry reg m input labels buffer).Runs
        (labelStateStore reg base input labels s)
        (labelStateStore reg base input labels (s.advance m)) t := by
  let framed := Function.update base labels s.labels
  let start := labelStateStore reg base input labels s
  let pk := reg (.prime .value)
  let dk := reg .dim
  let ek := reg .error
  let sk := reg (.prime .scratch)
  let expand := expandEntryLabels pk dk buffer labels sk
  let callback := Code.seq expand (checkEntry reg m)
  have hip : input ≠ pk := (hi _).symm
  have hid : input ≠ dk := (hi _).symm
  have hie : input ≠ ek := (hi _).symm
  have hpd : pk ≠ dk := slot_ne reg (by decide)
  have hpe : pk ≠ ek := slot_ne reg (by decide)
  have hde : dk ≠ ek := slot_ne reg (by decide)
  have hin : start input = s.header.remaining := by
    simp [start, labelStateStore, headerStateStore, entryStore, embedStore_outside reg _ _ input hi]
  have hpk : start pk = [] := by simp [start, labelStateStore, headerStateStore, pk, entryFrame]
  have hdk : start dk = [] := by simp [start, labelStateStore, headerStateStore, dk, entryFrame]
  have hek : start ek = [] := by
    simp [start, labelStateStore, headerStateStore, ek, entryFrame, HeaderState.error, hs]
  have updateInput (tail : Word) :
      Function.update start input tail =
        entryStore reg (Function.update framed input tail) 0 0 s.header.previous
          s.header.total 0 [] [] [] := by
    simp [start, labelStateStore, headerStateStore, entryStore, framed,
      embedStore_update_outside reg _ _ input hi, Function.update_idem, HeaderState.error, hs]
  cases hread : readShapeEntry s.header.remaining with
  | none =>
    obtain ⟨t, ht, hr⟩ := readPairWith_none input pk dk ek callback hip hid hie
      hpd hpe hde start hpk hdk hek (by simpa [hin] using hread)
    rw [hin] at ht
    rw [updateInput []] at hr
    have hresult :
        Function.update (entryStore reg (Function.update framed input []) 0 0 s.header.previous
          s.header.total 0 [] [] []) ek [true] =
        labelStateStore reg base input labels (s.advance m) := by
      simp only [LabelledState.advance, HeaderState.advance, hs, ite_true, hread, labelStateStore,
        headerStateStore, HeaderState.error, Bool.false_eq_true, ite_false, entryStore, framed,
        ek, ← embedStore_update]
      congr 1
      funext i
      cases i with
      | prime j => cases j <;> rfl
      | _ => rfl
    rw [hresult] at hr
    refine ⟨t, ?_, hr⟩
    unfold HeaderState.bounded at hN
    omega
  | some r =>
    obtain ⟨⟨p, d⟩, w⟩ := r
    let parsed := entryStore reg (Function.update framed input w) p d s.header.previous
      s.header.total 0 [] [] []
    let fresh := Function.update base labels (reversedBlock p d ++ s.labels)
    let written := entryStore reg (Function.update fresh input w) p d s.header.previous
      s.header.total 0 [] [] []
    have hform : pairFields start input pk dk p d w = parsed := by
      unfold pairFields
      rw [updateInput w]
      simp only [parsed, entryStore, pk, dk, ← embedStore_update]
      congr 1
      funext i
      cases i with
      | prime j => cases j <;> rfl
      | _ => rfl
    have hbuffer : parsed buffer = [] := by
      simp [parsed, entryStore, embedStore_outside reg _ _ buffer hb, framed, hib.symm,
        hlb.symm, hempty]
    have hlabels : parsed labels = s.labels := by
      simp [parsed, entryStore, embedStore_outside reg _ _ labels hl, framed, hil.symm]
    obtain ⟨q, hq, hwrite⟩ := expandEntryLabels_run pk dk buffer labels sk
      (hb _) (hl _) (slot_ne reg (by decide)) hlb.symm (hb _).symm (hl _).symm
      (hb _) (slot_ne reg (by decide)) parsed p d (by simp [parsed, pk, entryFrame])
      (by simp [parsed, dk, entryFrame]) hbuffer (by simp [parsed, sk, entryFrame])
    rw [hlabels] at hwrite
    have hwritten :
        Function.update parsed labels (reversedBlock p d ++ s.labels) = written := by
      simp only [parsed, written, entryStore, embedStore_update_outside reg _ _ labels hl]
      rw [Function.update_comm hil]
      dsimp [framed, fresh]
      rw [Function.update_idem]
    rw [hwritten] at hwrite
    let target := labelStateStore reg base input labels (s.advance m)
    obtain ⟨t, ht, hcheck⟩ := checkEntry_run reg (Function.update fresh input w) hm p d
      s.header.previous s.header.total
    have htarget : entryStore reg (Function.update fresh input w) 0 0 p (d + s.header.total)
        0 [] [] (if entryOK m s.header.previous p d then [] else [true]) = target := by
      simp [target, labelStateStore, headerStateStore, LabelledState.advance,
        HeaderState.advance, hs, hread, HeaderState.error, fresh]
    rw [htarget] at hcheck
    have hcallback : callback.Runs (pairFields start input pk dk p d w) target (q + t) := by
      rw [hform]
      exact Code.Runs.seq hwrite hcheck
    have hword : start input = unary p ++ unary d ++ w := by
      rw [hin]
      simpa only [encodeShapeEntry, List.append_assoc] using readShapeEntry_exact.mp hread
    have hout := readPairWith_some input pk dk ek callback hip hid hie hpd hpe hde
      start target hpk hdk hek p d w (q + t) hcallback
    rw [← hword, Function.update_eq_self] at hout
    refine ⟨2 * (p + d) + 8 + (q + t), ?_, hout⟩
    unfold HeaderState.bounded at hN
    have hlen := congrArg List.length hword
    simp only [hin, List.length_append, unaryLength] at hlen
    have hprime := primeTimeBound_mono (show p ≤ N by omega)
    have hcost : (6 * p + 5) * d ≤ (6 * N + 5) * N :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

private def readLabelEntries (reg : EntryRegister ↪ K) (m : Nat) (input count labels buffer : K) :
    Code K :=
  repeatUnlessError count (reg .error) (readLabelEntry reg m input labels buffer)

private theorem readLabelEntries_run (reg : EntryRegister ↪ K) (base : Store K)
    (input count labels buffer : K) (hic : input ≠ count) (hil : input ≠ labels)
    (hib : input ≠ buffer) (hcl : count ≠ labels) (hcb : count ≠ buffer) (hlb : labels ≠ buffer)
    (hi : ∀ i, reg i ≠ input) (hc : ∀ i, reg i ≠ count) (hl : ∀ i, reg i ≠ labels)
    (hb : ∀ i, reg i ≠ buffer) (hempty : base buffer = [])
    {m : Nat} (hm : 3 ≤ m) (n N : Nat) (s : LabelledState) (hN : s.header.bounded N) :
    ∃ t ≤ (primeTimeBound N + (6 * N + 5) * N + 126 * N + 57) * n + 1,
      (readLabelEntries reg m input count labels buffer).Runs
        (Function.update (labelStateStore reg base input labels s) count (Tally n))
        (Function.update (labelStateStore reg base input labels (s.after m n)) count []) t := by
  have updateCount (u : LabelledState) (w : Word) :
      Function.update (labelStateStore reg base input labels u) count w =
        labelStateStore reg (Function.update base count w) input labels u := by
    simp only [labelStateStore, headerStateStore, entryStore, embedStore_update_outside reg _ _ count hc]
    rw [Function.update_comm hic, Function.update_comm hcl.symm]
  induction n generalizing s with
  | zero => exact ⟨1, by simp, Code.Runs.stop (by simp)⟩
  | succ n ih =>
    let u := labelStateStore reg base input labels s
    let v := labelStateStore reg base input labels (s.advance m)
    let tally := Tally n
    have herror : (Function.update u count tally (reg .error)).head?.isSome = !s.header.ok := by
      cases hs : s.header.ok <;>
        simp [u, labelStateStore, headerStateStore, Function.update_of_ne (hc _), entryFrame,
          HeaderState.error, hs]
    have hbody : ∃ t ≤ primeTimeBound N + (6 * N + 5) * N + 126 * N + 55,
        (Code.test (reg .error) Option.isSome (.action .skip) (readLabelEntry reg m input labels buffer)).Runs
          (Function.update u count tally) (Function.update v count tally) t := by
      cases hs : s.header.ok
      · have hv : v = u := by simp [u, v, LabelledState.advance, HeaderState.advance, hs]
        rw [hv]
        refine ⟨2, by omega, Code.Runs.yes ?_ (Code.Runs.action .skip _)⟩
        simp [herror, hs]
      · obtain ⟨t, ht, hr⟩ := readLabelEntry_run reg (Function.update base count tally)
          input labels buffer hil hib hlb hi hl hb (by simp [hcb.symm, hempty]) hm s hs N hN
        rw [← updateCount, ← updateCount] at hr
        refine ⟨1 + t, by omega, Code.Runs.no ?_ hr⟩
        simp [herror, hs]
    obtain ⟨a, ha, h₁⟩ := hbody
    obtain ⟨b, hb, h₂⟩ := ih (s.advance m) (advance_bounded m N s.header hN)
    have hp := Code.Runs.action (.pop count) (Function.update u count (Tally (n + 1)))
    simp only [Action.perform, Function.update_self, List.replicate_succ, List.tail_cons,
      Function.update_idem] at hp
    refine ⟨1 + (1 + a) + b, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · exact Code.Runs.again (by simp [List.replicate_succ]) (Code.Runs.seq hp h₁) h₂

private noncomputable def labelBudget : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  (6 * X ^ 3 + 32 * X ^ 2 + 152 * X + 73) * X + 1

private def labelHeaderResult (input labels error total : K) (s : Store K) :
    Option (Word × Nat × Word) :=
  if (s error).isEmpty then some (s labels, (s total).length, s input) else none

private theorem readLabelEntries_middle (reg : EntryRegister ↪ K)
    (input count labels buffer : K) (hic : input ≠ count) (hil : input ≠ labels)
    (hib : input ≠ buffer) (hcl : count ≠ labels) (hcb : count ≠ buffer) (hlb : labels ≠ buffer)
    (hi : ∀ i, reg i ≠ input) (hc : ∀ i, reg i ≠ count) (hl : ∀ i, reg i ≠ labels)
    (hb : ∀ i, reg i ≠ buffer)
    {m : Nat} (hm : 3 ≤ m) (n : Nat) (w : Word) (N : Nat) (hN : n + w.length ≤ N) :
    ∃ t steps, steps ≤ labelBudget.eval N ∧
      (readLabelEntries reg m input count labels buffer).Runs
        (Function.update (only input w) count (Tally n)) t steps ∧
      labelHeaderResult input labels (reg .error) (reg .total) t = labelPayload m n w ∧
      t count = [] ∧ t buffer = [] ∧ t (reg .total) = Tally (t (reg .total)).length ∧
      (∀ k, (∀ i, reg i ≠ k) → k ≠ input → k ≠ labels → t k = []) ∧
      (∀ k, (t k).length ≤ (N + 1) * N + 1) := by
  let base : Store K := fun _ => []
  let start : LabelledState := ⟨⟨0, 0, w, true⟩, []⟩
  let done := start.after m n
  let t := Function.update (labelStateStore reg base input labels done) count []
  have hs : start.bounded N := by simp [start, LabelledState.bounded, HeaderState.bounded]; omega
  have hstart : labelStateStore reg base input labels start = only input w := by
    have hbase : Function.update base labels [] = base := Function.update_eq_self _ _
    funext k
    by_cases he : ∃ i, reg i = k
    · obtain ⟨i, rfl⟩ := he
      simp only [labelStateStore, headerStateStore, entryStore_get, start, HeaderState.error,
        ite_true, only, ite_eq_right (hi i)]
      cases i with
      | prime j => cases j <;> rfl
      | _ => rfl
    · have hne (i : EntryRegister) : reg i ≠ k := fun he' => he ⟨i, he'⟩
      simp [labelStateStore, headerStateStore, entryStore, embedStore_outside reg _ _ k hne, base,
        Function.update_apply, only, start]
  obtain ⟨steps, hsteps, hr⟩ := readLabelEntries_run reg base input count labels buffer
    hic hil hib hcl hcb hlb hi hc hl hb rfl hm n N start hs.1
  rw [hstart] at hr
  have hdone := afterLabelled_bounded m n N start hs
  change done.bounded N at hdone
  have hprev := hdone.1.1
  have hdim := hdone.1.2
  have hlabel := hdone.2
  have hins : t input = done.header.remaining := by
    simp [t, labelStateStore, headerStateStore, entryStore, hic, embedStore_outside reg _ _ input hi]
  have hlabels : t labels = done.labels := by
    simp [t, labelStateStore, headerStateStore, entryStore, hil.symm, hcl.symm,
      embedStore_outside reg _ _ labels hl]
  have herr : t (reg .error) = done.header.error := by
    simp [t, labelStateStore, headerStateStore, Function.update_of_ne (hc _), entryFrame]
  have htotal : t (reg .total) = Tally done.header.total := by
    simp [t, labelStateStore, headerStateStore, Function.update_of_ne (hc _), entryFrame]
  have hresult : labelHeaderResult input labels (reg .error) (reg .total) t = done.result := by
    rw [labelHeaderResult, hins, hlabels, herr, htotal, List.length_replicate, LabelledState.result]
    cases h : done.header.ok <;> simp [HeaderState.error, h]
  have hout (k : K) (hk : ∀ i, reg i ≠ k) (hki : k ≠ input) (hkl : k ≠ labels) : t k = [] := by
    by_cases hkc : k = count
    · simp [t, hkc]
    · simp [t, hkc, labelStateStore, headerStateStore, entryStore,
        embedStore_outside reg _ _ k hk, base, hki, hkl]
  refine ⟨t, steps, ?_, hr, hresult.trans (labelledAfter_result_initial m n w), by simp [t],
    hout buffer hb hib.symm hlb.symm, by simp [htotal], hout, ?_⟩
  · have hmultip := Nat.mul_le_mul_left (primeTimeBound N + (6 * N + 5) * N + 126 * N + 57)
      (show n ≤ N by omega)
    apply hsteps.trans (Nat.add_le_add_right hmultip 1) |>.trans_eq
    rw [primeTimeBound_eq]
    simp only [labelBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    ring
  · have hNle : N ≤ (N + 1) * N := by
      simpa using Nat.mul_le_mul_right N (show 1 ≤ N + 1 by omega)
    intro k
    by_cases hkc : k = count
    · simp [t, hkc]
    · by_cases hk : k = input
      · simp [hk, hins]
        omega
      · by_cases hkl : k = labels
        · have hh : (N + 1) * done.header.total ≤ (N + 1) * N :=
            Nat.mul_le_mul_left _ (by omega)
          simp [hkl, hlabels]
          omega
        · by_cases he : ∃ i, reg i = k
          · obtain ⟨i, rfl⟩ := he
            rw [show t (reg i) = labelStateStore reg base input labels done (reg i) by
              simp [t, Function.update_of_ne (hc i)]]
            simp only [labelStateStore, headerStateStore, entryStore_get]
            cases i with
            | prime j => cases j <;> simp [entryFrame]
            | error => cases h : done.header.ok <;> simp [entryFrame, HeaderState.error, h]
            | _ => simp [entryFrame] <;> omega
          · simp [hout k (fun i hi => he ⟨i, hi⟩) hk hkl]

end HeaderEntry

namespace SelectBody

open StackProgram

private def scalarLabels (P : PrimeSpace) : List Nat :=
  (MembershipQuerySpec.coordinates P).map fun c => c.1.val

private def numericSelect : List Bool → Word → Option (Word × Word)
  | [], w => some ([], w)
  | b :: bs, w => do
    let (n, tail) ← readUnary w
    let (result, rest) ← numericSelect bs tail
    return ((if b then unary n else []) ++ result, rest)

private theorem numericSelect_encode (bs : List Bool) (vs : List Nat)
    (hlen : bs.length = vs.length) (tail : Word) :
    numericSelect bs (vs.flatMap unary ++ tail) =
      some (selectedCells (bs.zip vs), tail) := by
  induction bs generalizing vs with
  | nil =>
    have h : vs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst vs
    rfl
  | cons b bs ih =>
    cases vs with
    | nil => simp at hlen
    | cons n vs =>
      have hl : bs.length = vs.length := by simpa using hlen
      have hu : readUnary (unary n ++ (vs.flatMap unary ++ tail)) =
          some (n, vs.flatMap unary ++ tail) := readUnary_exact.mpr rfl
      cases b <;> simp [numericSelect, List.append_assoc, hu, ih vs hl, selectedCells]

private def bodyResult (ps : List Nat) (w : Word) : Word :=
  if ps.length ≤ w.length then
    let data := scanScalars ps (w.drop ps.length)
    if data.2.2 = 0 ∧ data.1 = [] then
      match numericSelect (w.take ps.length) data.2.1 with
      | some (out, []) => true :: out
      | _ => []
    else []
  else []

private theorem selectedCells_map {α : Type} (cs : List α) (b : α → Bool) (n : α → Nat) :
    selectedCells ((cs.map b).zip (cs.map n)) = (cs.filter b).flatMap (unary ∘ n) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases hb : b c <;> simp [selectedCells] at ih ⊢ <;> simp [hb, ih]

private theorem coords_bounded (P : PrimeSpace) (x : P.Point) :
    List.Forall₂ (fun p n => n < p) (scalarLabels P)
      ((MembershipQuerySpec.coordinates P).map fun c => (x c.1 c.2).val) := by
  unfold scalarLabels
  generalize MembershipQuerySpec.coordinates P = cs
  induction cs with
  | nil => exact .nil
  | cons c cs ih => exact .cons (ZMod.val_lt (x c.1 c.2)) ih

private theorem bodyResult_valid {P : PrimeSpace} (selected : Finset P.Coordinate) (x : P.Point) :
    bodyResult (scalarLabels P) (encodeSelected P selected ++ encodeVector x) =
      true :: encodeVector (project selected x) := by
  let cs := MembershipQuerySpec.coordinates P
  let bs := cs.map fun c => decide (c ∈ selected)
  let vs := cs.map fun c => (x c.1 c.2).val
  have hl : (scalarLabels P).length = bs.length := by simp [scalarLabels, bs, cs]
  have hb : encodeSelected P selected = bs := rfl
  have hv : encodeVector x = vs.flatMap unary := by rw [encodeVector_flat, List.flatMap_map]
  rw [hb, hv]
  unfold bodyResult
  have hlen : (scalarLabels P).length ≤ (bs ++ vs.flatMap unary).length := by simp [hl]
  have htake : (bs ++ vs.flatMap unary).take (scalarLabels P).length = bs := by simp [hl]
  have hdrop : (bs ++ vs.flatMap unary).drop (scalarLabels P).length = vs.flatMap unary := by simp [hl]
  rw [ite_eq_left hlen, htake, hdrop]
  have hd := scanScalars_good (coords_bounded P x) []
  simp only [List.append_nil] at hd
  change scanScalars (scalarLabels P) (vs.flatMap unary) = _ at hd
  simp only [hd, and_self, ite_true]
  have ho := numericSelect_encode bs vs (by simp [bs, vs]) []
  simp only [List.append_nil] at ho
  rw [ho, selectedCells_map, encodeProject_eq_filter]
  rfl

private theorem scanScalars_lengths (ps : List Nat) (w : Word) :
    (scanScalars ps w).1.length + (scanScalars ps w).2.1.length ≤ w.length ∧
      (scanScalars ps w).2.2 ≤ ps.length := by
  induction ps generalizing w with
  | nil => simp [scanScalars]
  | cons p ps ih =>
    cases h : readUnary w with
    | none =>
      have hd := ih []
      simp only [List.length_nil] at hd
      simp only [scanScalars, h, List.length_cons]
      change ((scanScalars ps []).1.length + (scanScalars ps []).2.1.length ≤ w.length) ∧
        ((scanScalars ps []).2.2 + 1 ≤ ps.length + 1)
      omega
    | some val =>
      obtain ⟨n, tail⟩ := val
      have hw : w = unary n ++ tail := readUnary_exact.mp h
      have hd := ih tail
      simp only [scanScalars, h, List.length_append, List.length_cons]
      rw [hw, List.length_append]
      have hbool : (if n < p then 0 else 1) ≤ 1 := by split <;> decide
      change ((scanScalars ps tail).1.length + ((unary n).length +
        (scanScalars ps tail).2.1.length) ≤ (unary n).length + tail.length) ∧
        ((scanScalars ps tail).2.2 + (if n < p then 0 else 1) ≤ ps.length + 1)
      omega


private inductive Register
  | input | labels | count | mask | errors | parsed | work | val | prime | temp | output
  deriving DecidableEq

private instance : Fintype Register :=
  ⟨{.input,.labels,.count,.mask,.errors,.parsed,.work,.val,.prime,.temp,.output},
    by intro r; cases r <;> simp⟩

private def scalarSlots : ScalarRegister → Register
  | .input => .input
  | .labels => .labels
  | .errors => .errors
  | .emitted => .parsed
  | .prime => .prime
  | .val => .val
  | .temporary => .temp

private theorem scalarSlots_injective : Function.Injective scalarSlots := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private def cfg (w ls count mask errors parsed output : Word) : Store Register
  | .input => w
  | .labels => ls
  | .count => count
  | .mask => mask
  | .errors => errors
  | .parsed => parsed
  | .output => output
  | _ => []

private def inputState (ps : List Nat) (w : Word) : Store Register :=
  cfg w (ps.flatMap unary) (tally ps.length) [] [] [] []

private def emitSelect : Code Register :=
  .seq (moveStack .parsed .input)
    (.seq (selectCells .input .mask .parsed)
      (.seq (moveStack .parsed .output) (.action (.push .output true))))

private theorem flat_zip_nat (bs : List Bool) (vs : List Nat) (hl : bs.length = vs.length) :
    (bs.zip vs).flatMap (unary ∘ Prod.snd) = vs.flatMap unary := by
  induction bs generalizing vs with
  | nil =>
    have h : vs = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst vs
    rfl
  | cons b bs ih =>
    cases vs with
    | nil => simp at hl
    | cons n vs =>
      simp only [List.zip_cons_cons, List.flatMap_cons, Function.comp_apply,
        ih vs (by simpa using hl)]

private theorem flat_zip_bool (bs : List Bool) (vs : List Nat) (hl : bs.length = vs.length) :
    (bs.zip vs).map Prod.fst = bs := by
  induction bs generalizing vs with
  | nil => simp
  | cons b bs ih =>
    cases vs with
    | nil => simp at hl
    | cons n vs => simp [ih vs (by simpa using hl)]

private theorem selectedLength (xs : List (Bool × Nat)) :
    (selectedCells xs).length ≤ (xs.flatMap (unary ∘ Prod.snd)).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨b,n⟩ := x
    cases b <;> simp [selectedCells] at ih ⊢ <;> omega

private theorem emitSelect_run (bs : List Bool) (vs : List Nat)
    (hl : bs.length = vs.length) :
    ∃ time ≤ 6 * (vs.flatMap unary).length + 4 * bs.length + 4,
      emitSelect.Runs (cfg [] [] [] bs [] (vs.flatMap unary).reverse [])
        (only Register.output (true :: selectedCells (bs.zip vs))) time := by
  let orig := cfg [] [] [] bs [] (vs.flatMap unary).reverse []
  let moved := cfg (vs.flatMap unary) [] [] bs [] [] []
  have hmove := moveStack_run Register.parsed Register.input (by decide) orig
  have horig : orig .parsed = (vs.flatMap unary).reverse := rfl
  have hnil : orig .input = [] := rfl
  rw [horig, hnil, List.length_reverse, List.reverse_reverse, List.append_nil] at hmove
  have h₁ : Function.update (Function.update orig .parsed []) .input (vs.flatMap unary) = moved := by
    funext r
    cases r <;> rfl
  rw [h₁] at hmove
  obtain ⟨t, ht, hsel⟩ := selectCells_run Register.input Register.mask Register.parsed
    (by decide) (by decide) (by decide) (bs.zip vs) moved []
  rw [flat_zip_nat bs vs hl, flat_zip_bool bs vs hl, List.append_nil] at hsel
  have h₂ : Function.update (Function.update moved .input (vs.flatMap unary)) .mask bs = moved := by
    funext r
    cases r <;> rfl
  rw [h₂] at hsel
  let chosen := selectedCells (bs.zip vs)
  let middle := cfg [] [] [] [] [] chosen.reverse []
  have hmp : moved .parsed = [] := rfl
  rw [hmp, List.append_nil] at hsel
  have h₃ : Function.update (Function.update (Function.update moved .input []) .mask [])
      .parsed chosen.reverse = middle := by
    funext r
    cases r <;> rfl
  rw [h₃] at hsel
  have hm := moveStack_run Register.parsed Register.output (by decide) middle
  have hcp : middle .parsed = chosen.reverse := rfl
  have hco : middle .output = [] := rfl
  rw [hcp, hco, List.reverse_reverse, List.append_nil, List.length_reverse] at hm
  let last := cfg [] [] [] [] [] [] chosen
  have h₄ : Function.update (Function.update middle .parsed []) .output chosen = last := by
    funext r
    cases r <;> rfl
  rw [h₄] at hm
  have hp := Code.Runs.action (.push Register.output true) last
  have he : (Action.push Register.output true).perform last =
      only Register.output (true :: chosen) := by
    funext r
    cases r <;> rfl
  rw [he] at hp
  refine ⟨(2 * (vs.flatMap unary).length + 1) + (t + ((2 * chosen.length + 1) + 1)),
    ?_, Code.Runs.seq hmove (Code.Runs.seq hsel (Code.Runs.seq hm hp))⟩
  have hlen := selectedLength (bs.zip vs)
  rw [flat_zip_nat bs vs hl] at hlen ht
  have hzip : (bs.zip vs).length = bs.length := by simp [hl]
  rw [hzip] at ht
  dsimp [chosen]
  omega

private def rejectOrSelect : Code Register :=
  .test .errors Option.isSome (.action .skip)
    (.test .input Option.isSome (.action .skip) emitSelect)

private def clearBody : Code Register :=
  clearKeys [.input,.labels,.count,.mask,.errors,.parsed,.work,.val,.prime,.temp]

private def machineBody : Code Register :=
  .seq (copyMask .input .count .mask .work .errors)
    (.seq (validateScalars scalarSlots) (.seq rejectOrSelect clearBody))

private theorem bodyInputSize (ps : List Nat) : ps.length ≤ (ps.flatMap unary).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, unaryLength]
    omega

private theorem finishReject (w mask e parsed : Word) (fuel : Nat)
    (hs : w.length ≤ fuel) (hm : mask.length ≤ fuel) (he : e.length ≤ fuel)
    (hp : parsed.length ≤ fuel) (h : e ≠ [] ∨ w ≠ []) :
    ∃ time ≤ 3 + ((2 * fuel + 1) * 10 + 1),
      (Code.seq rejectOrSelect clearBody).Runs (cfg w [] [] mask e parsed [])
        (only Register.output []) time := by
  let a := cfg w [] [] mask e parsed []
  have hbad : ∃ t ≤ 3, rejectOrSelect.Runs a a t := by
    by_cases hnil : e = []
    · have hw : w ≠ [] := h.resolve_left (fun hne => hne hnil)
      have htest := Code.Runs.yes (k := Register.input) (f := Option.isSome) (b := emitSelect)
        (by simp [a, cfg, hw]) (Code.Runs.action .skip a)
      exact ⟨3, le_rfl, Code.Runs.no (by simp [a, cfg, hnil]) htest⟩
    · exact ⟨2, by decide, Code.Runs.yes (by simp [a,cfg,hnil]) (Code.Runs.action .skip a)⟩
  obtain ⟨t, ht, hstep⟩ := hbad
  let keys : List Register := [.input,.labels,.count,.mask,.errors,.parsed,.work,.val,.prime,.temp]
  obtain ⟨u, hu, hclean⟩ := clearKeys_run keys a fuel (by
    intro k _
    cases k <;> first | exact hs | exact hm | exact he | exact hp | simp [a,cfg])
  have hfinal : withoutKeys keys a = only Register.output [] := by
    funext k
    cases k <;> rfl
  rw [hfinal] at hclean
  exact ⟨t+u, by simp [keys] at hu; omega,
    Code.Runs.seq hstep hclean⟩


private theorem finishEmit (bs : List Bool) (vs : List Nat) (hl : bs.length = vs.length) :
    ∃ t ≤ 6 * (vs.flatMap unary).length + 4 * bs.length + 17,
      (Code.seq rejectOrSelect clearBody).Runs
        (cfg [] [] [] bs [] (vs.flatMap unary).reverse [])
        (only Register.output (true :: selectedCells (bs.zip vs))) t := by
  obtain ⟨t, ht, hem⟩ := emitSelect_run bs vs hl
  have hp := Code.Runs.no (k := Register.input) (f := Option.isSome) (a := .action .skip)
    (by rfl) hem
  have hq := Code.Runs.no (k := Register.errors) (f := Option.isSome) (a := .action .skip)
    (by rfl) hp
  let final := only Register.output (true :: selectedCells (bs.zip vs))
  let keys : List Register := [.input,.labels,.count,.mask,.errors,.parsed,.work,.val,.prime,.temp]
  obtain ⟨u, hu, hc⟩ := clearKeys_run keys final 0 (by
    intro k hk
    cases k <;> (first | rfl | simp [keys] at hk))
  have he : withoutKeys keys final = final := by
    funext r
    cases r <;> rfl
  rw [he] at hc
  exact ⟨1+(1+t)+u, by simp [keys] at hu; omega, Code.Runs.seq hq hc⟩

/-- Execute the tag 7 payload once the checked header has supplied the
number and ordered prime labels of its scalar coordinates. -/
private theorem machineBody_run (ps : List Nat) (w : Word) :
    ∃ t ≤ 80 * (w.length + (ps.flatMap unary).length) + 30,
      machineBody.Runs (inputState ps w) (only Register.output (bodyResult ps w)) t := by
  let ls := ps.flatMap unary
  let d := ps.length
  let m := w.take d
  let rest := w.drop d
  let miss := d - w.length
  let errs₁ := tally miss
  let data := scanScalars ps rest
  let parsed := data.2.1.reverse
  let errs := tally data.2.2 ++ errs₁
  let fuel := w.length + 2 * ls.length
  let stage := cfg rest ls [] m errs₁ [] []
  let finish := cfg data.1 [] [] m errs parsed []
  have hd : d ≤ ls.length := bodyInputSize ps
  have hm : m.length ≤ d := by simp [m]
  have hr : rest.length ≤ w.length := by simp [rest]
  have hdata := scanScalars_lengths ps rest
  change data.1.length + data.2.1.length ≤ rest.length ∧ data.2.2 ≤ d at hdata
  obtain ⟨a, ha, hmask⟩ :=
    copyMask_run Register.input Register.count Register.mask Register.work Register.errors
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (inputState ps w) d rfl rfl rfl rfl
  have hmask_out : Function.update
      (Function.update (Function.update (Function.update (inputState ps w) Register.input rest)
        Register.count []) Register.errors errs₁) Register.mask m = stage := by
    funext r
    cases r <;> rfl
  change (copyMask Register.input Register.count Register.mask Register.work Register.errors).Runs
    (inputState ps w) (Function.update
      (Function.update (Function.update (Function.update (inputState ps w) Register.input rest)
        Register.count []) Register.errors errs₁) Register.mask m) a at hmask
  rw [hmask_out] at hmask
  obtain ⟨b, hb, hscalar⟩ :=
    validateScalars_store_run scalarSlots scalarSlots_injective stage ps rfl rfl rfl rfl
  have hscalar_out : Function.update
      (Function.update (Function.update (Function.update stage Register.input data.1)
        Register.labels []) Register.parsed parsed) Register.errors errs = finish := by
    funext r
    cases r <;> rfl
  simp only [show stage (scalarSlots .emitted) = [] from rfl, List.append_nil] at hscalar
  change (validateScalars scalarSlots).Runs stage
    (Function.update (Function.update (Function.update (Function.update stage Register.input data.1)
      Register.labels []) Register.parsed parsed) Register.errors errs) b at hscalar
  rw [hscalar_out] at hscalar
  change b ≤ 15 * rest.length + 21 * ls.length + 1 at hb
  have hthird : ∃ t ≤ 21 * fuel + 17,
      (Code.seq rejectOrSelect clearBody).Runs finish
        (only Register.output (bodyResult ps w)) t := by
    by_cases hgood : d ≤ w.length ∧ data.2.2 = 0 ∧ data.1 = []
    · obtain ⟨vs, hvs, hw, he⟩ := (scanScalars_exact ps rest).mp hgood.2.1
      change data.2.1 = vs.flatMap unary at he
      have hml : m.length = vs.length := by
        simp [m, d, Nat.min_eq_left hgood.1, ← hvs.length_eq]
      obtain ⟨t, ht, hrun⟩ := finishEmit m vs hml
      have hs : finish = cfg [] [] [] m [] (vs.flatMap unary).reverse [] := by
        have hmiss : miss = 0 := Nat.sub_eq_zero_of_le hgood.1
        simp [finish, errs, errs₁, parsed, he, hmiss, hgood.2.1, hgood.2.2]
      have ho := numericSelect_encode m vs hml []
      simp only [List.append_nil] at ho
      have hresult : bodyResult ps w = true :: selectedCells (m.zip vs) := by
        change bodyResult ps w = _
        unfold bodyResult
        rw [ite_eq_left hgood.1]
        change (if data.2.2 = 0 ∧ data.1 = [] then _ else []) = _
        rw [ite_eq_left hgood.2, he, ho]
      rw [hs, hresult]
      refine ⟨t, ?_, hrun⟩
      have hp : (vs.flatMap unary).length ≤ w.length := by rw [← he]; omega
      dsimp [fuel]
      omega
    · have hn : errs ≠ [] ∨ data.1 ≠ [] := by
        by_contra h
        push Not at h
        have hz : data.2.2 + miss = 0 := by
          simpa [errs, errs₁] using congrArg List.length h.1
        apply hgood
        refine ⟨?_, by omega, h.2⟩
        dsimp [miss] at hz
        omega
      have hresult : bodyResult ps w = [] := by
        unfold bodyResult
        split
        · exact ite_eq_right (fun h => hgood ⟨by assumption, h⟩)
        · rfl
      obtain ⟨t, ht, hrun⟩ := finishReject data.1 m errs parsed fuel
        (by dsimp [fuel]; omega) (by dsimp [fuel]; omega)
        (by
          have he : errs.length = data.2.2 + miss := by simp [errs, errs₁]
          have hh : miss ≤ d := Nat.sub_le _ _
          rw [he]
          dsimp [fuel]
          omega)
        (by simp only [parsed, List.length_reverse]; dsimp [fuel]; omega) hn
      rw [hresult]
      exact ⟨t, by omega, hrun⟩
  obtain ⟨c, hc, hout⟩ := hthird
  refine ⟨a + (b+c), ?_, Code.Runs.seq hmask (Code.Runs.seq hscalar hout)⟩
  dsimp [fuel] at hc
  dsimp [ls] at *
  omega


private def atOrdinal {α β : Type} [DecidableEq α] (cs : List α) (vs : List β)
    (seed : β) (c : α) : β :=
  vs[cs.idxOf c]?.getD seed

private theorem map_atOrdinal {α β : Type} [DecidableEq α] {cs : List α} (hn : cs.Nodup)
    (vs : List β) (seed : β) (hl : cs.length = vs.length) :
    cs.map (atOrdinal cs vs seed) = vs := by
  apply List.ext_getElem (by simpa using hl)
  intro i hi hj
  have hc : i < cs.length := by simpa using hi
  rw [List.getElem_map]
  simp only [atOrdinal, hn.idxOf_getElem i hc, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem decodePoint {P : PrimeSpace} (vs : List Nat)
    (h : List.Forall₂ (fun p n => n < p) (scalarLabels P) vs) :
    ∃ x : P.Point, encodeVector x = vs.flatMap unary := by
  let cs := MembershipQuerySpec.coordinates P
  have hl : cs.length = vs.length := by simpa [cs, scalarLabels] using h.length_eq
  let a := atOrdinal cs vs 0
  have hb (c : P.Coordinate) : a c < c.1.val := by
    let i := cs.idxOf c
    have hc : i < cs.length := List.idxOf_lt_length_of_mem (coordinates_complete P c)
    have hv : i < vs.length := by rw [← hl]; exact hc
    have hp : i < (scalarLabels P).length := by simpa [scalarLabels, cs] using hc
    have he : (scalarLabels P)[i] = c.1.val := by
      change (cs.map (fun c => c.1.val))[i]'(by simpa using hc) = c.1.val
      rw [List.getElem_map, List.getElem_idxOf]
    have hr := h.get hp hv
    change vs[i] < (scalarLabels P)[i] at hr
    rw [he] at hr
    simpa [a, atOrdinal, List.getElem?_eq_getElem hv, i] using hr
  let x : P.Point := fun p i => (a ⟨p, i⟩ : ZMod p.val)
  refine ⟨x, ?_⟩
  rw [encodeVector_flat]
  have hx (c : P.Coordinate) : (x c.1 c.2).val = a c := ZMod.val_natCast_of_lt (hb c)
  simp only [hx]
  rw [← List.flatMap_map]
  change (cs.map a).flatMap unary = _
  rw [map_atOrdinal (coordinates_nodup P) vs 0 hl]

private theorem decodeSelection {P : PrimeSpace} (bs : List Bool)
    (hl : (scalarLabels P).length = bs.length) :
    ∃ selected : Finset P.Coordinate, encodeSelected P selected = bs := by
  let cs := MembershipQuerySpec.coordinates P
  let b := atOrdinal cs bs false
  let selected := Finset.univ.filter fun c : P.Coordinate => b c
  have hlen : cs.length = bs.length := by simpa [scalarLabels, cs] using hl
  have hb (c : P.Coordinate) : decide (c ∈ selected) = b c := by
    cases he : b c <;> simp [selected, he]
  refine ⟨selected, ?_⟩
  simp only [encodeSelected, hb]
  exact map_atOrdinal (coordinates_nodup P) bs false hlen

private theorem bodyResult_malformed {P : PrimeSpace} {w : Word}
    (h : ¬ ∃ (s : Finset P.Coordinate) (x : P.Point),
      w = encodeSelected P s ++ encodeVector x) :
    bodyResult (scalarLabels P) w = [] := by
  let ps := scalarLabels P
  let d := ps.length
  let data := scanScalars ps (w.drop d)
  by_cases hlen : d ≤ w.length
  · by_cases hvalid : data.2.2 = 0 ∧ data.1 = []
    · obtain ⟨vs, hvs, hw, _⟩ := (scanScalars_exact ps (w.drop d)).mp hvalid.1
      obtain ⟨x, hx⟩ := decodePoint vs hvs
      have hmask : d = (w.take d).length := by simp [Nat.min_eq_left hlen]
      obtain ⟨mask, hm⟩ := decodeSelection (w.take d) hmask
      exfalso
      apply h
      refine ⟨mask, x, ?_⟩
      change w.drop d = vs.flatMap unary ++ data.1 at hw
      rw [hvalid.2, List.append_nil] at hw
      rw [hm, hx, ← hw, List.take_append_drop]
    · unfold bodyResult
      rw [ite_eq_left hlen, ite_eq_right hvalid]
  · exact ite_eq_right hlen

end SelectBody


namespace SelectBody

open HeaderEntry

private theorem labels_shape (P : PrimeSpace) : expandedShape (shape P) = scalarLabels P := by
  simp only [expandedShape, shape, scalarLabels, MembershipQuerySpec.coordinates,
    List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro p _
  simp only [List.map_const', List.length_finRange]

/-- The counted header's coordinate labels and the unconsumed selection body. -/
private def selectPayload (m n : Nat) (w : Word) : Option (List Nat × Word) := do
  let (ds, tail) ← readList readShapeEntry n w
  if checkShape m ds then some (expandedShape ds, tail) else none

private theorem expandedShape_length (ds : Shape) :
    (expandedShape ds).length = (ds.map Prod.snd).sum := by
  simp [expandedShape, List.length_flatMap]

private theorem labelPayload_eq (m n : Nat) (w : Word) :
    labelPayload m n w = (selectPayload m n w).map (fun (ps, tail) =>
      ((ps.flatMap unary).reverse, ps.length, tail)) := by
  cases h : readList readShapeEntry n w with
  | none => simp [labelPayload, selectPayload, h]
  | some a =>
    obtain ⟨ds, tail⟩ := a
    by_cases ha : checkShape m ds = true <;>
      simp [labelPayload, selectPayload, h, ha, expandedShape_length]

private def readSelectPayload (m : Nat) (w : Word) : Option (List Nat × Word) := do
  let (tag, rest) ← readUnary w
  if tag = 7 then
    let (n, body) ← readUnary rest
    selectPayload m n body
  else none

private theorem readSelectPayload_eq (m : Nat) (w : Word) :
    readSelectPayload m w = (do
      let (tag, rest) ← readUnary w
      if tag = 7 then
        let (ds, tail) ← readNumericSpace m rest
        some (expandedShape ds, tail)
      else none) := by
  cases hu : readUnary w with
  | none => simp [readSelectPayload, hu]
  | some a =>
    obtain ⟨tag, rest⟩ := a
    by_cases ht : tag = 7
    · cases hn : readUnary rest with
      | none => simp [readSelectPayload, readNumericSpace, readCounted, hu, ht, hn]
      | some b =>
        obtain ⟨n, body⟩ := b
        cases hl : readList readShapeEntry n body with
        | none => simp [readSelectPayload, readNumericSpace, readCounted, selectPayload,
            hu, ht, hn, hl]
        | some c =>
          obtain ⟨ds, tail⟩ := c
          by_cases hc : checkShape m ds = true <;>
            simp [readSelectPayload, readNumericSpace, readCounted, selectPayload, hu, ht, hn, hl, hc]
    · simp [readSelectPayload, hu, ht]

/-- Validate a complete tag 7 record and encode the selected scalars. -/
def runSelect (m : Nat) (w : Word) : Word :=
  ((readSelectPayload m w).map (fun (ps, body) => bodyResult ps body)).getD []

private theorem runSelect_after_tag {m : Nat} {w rest : Word}
    (htag : readUnary w = some (7, rest)) :
    runSelect m w = ((readNumericSpace m rest).map (fun (ds, body) =>
      bodyResult (expandedShape ds) body)).getD [] := by
  rw [runSelect, readSelectPayload_eq]
  cases hn : readNumericSpace m rest with
  | none => simp [htag, hn]
  | some a => obtain ⟨ds, body⟩ := a; simp [htag, hn]

private theorem runSelect_valid {m : Nat} {P : PrimeSpace} (h : validArity P m)
    (s : Finset P.Coordinate) (x : P.Point) :
    runSelect m (Request.select P s x).encode = (Request.select P s x).result := by
  have ht : readUnary (Request.select P s x).encode =
      some (7, encodeSpace P ++ (encodeSelected P s ++ encodeVector x)) :=
    readUnary_exact.mpr (by simp [Request.encode, List.append_assoc])
  have hn : readNumericSpace m (encodeSpace P ++ (encodeSelected P s ++ encodeVector x)) =
      some (shape P, encodeSelected P s ++ encodeVector x) :=
    readNumericSpace_exact.mpr ⟨P, rfl, readSpace_exact.mpr ⟨h.2, rfl⟩⟩
  rw [runSelect_after_tag ht, hn]
  simpa only [Option.map_some, Option.getD_some, labels_shape, Request.result] using
    (bodyResult_valid s x)

private theorem runSelect_malformed {m : Nat} {w rest : Word}
    (htag : readUnary w = some (7, rest))
    (h : ¬∃ (P : PrimeSpace) (s : Finset P.Coordinate) (x : P.Point),
      (∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1) ∧ w = (Request.select P s x).encode) :
    runSelect m w = [] := by
  rw [runSelect_after_tag htag]
  cases hn : readNumericSpace m rest with
  | none => rfl
  | some a =>
    obtain ⟨ds, body⟩ := a
    obtain ⟨P, rfl, hs⟩ := readNumericSpace_exact.mp hn
    obtain ⟨hv, hrest⟩ := readSpace_exact.mp hs
    simp only [Option.map_some, Option.getD_some, labels_shape]
    apply bodyResult_malformed
    rintro ⟨s, x, hb⟩
    apply h
    refine ⟨P, s, x, hv, ?_⟩
    rw [readUnary_exact.mp htag, hrest, hb]
    simp [Request.encode, List.append_assoc]

/-- On the entire tag 7 route, the numeric evaluator agrees with the typed decoder. -/
theorem runSelect_eq_reference {m k : Nat} (hm : 3 ≤ m) {w tail : Word}
    (htag : readUnary w = some (7, tail)) : runSelect m w = runReference m k w := by
  cases hdec : decode m k w with
  | none =>
    have hb : ¬∃ (P : PrimeSpace) (s : Finset P.Coordinate) (x : P.Point),
        (∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1) ∧ w = (Request.select P s x).encode := by
      rintro ⟨P, s, x, hv, rfl⟩
      have hd := (decode_exact (m := m) (k := k) (r := Request.select P s x) hm).mpr
        ⟨⟨⟨hm, hv⟩, trivial⟩, rfl⟩
      rw [hd] at hdec
      cases hdec
    rw [runSelect_malformed htag hb]
    simp [runReference, hdec]
  | some r =>
    obtain ⟨hv, rfl⟩ := (decode_exact hm).mp hdec
    have h := congrArg (fun v => v.map Prod.fst) htag
    have hu : readUnary r.encode =
        some ((requestTag r).code, encodeSpace r.space ++ payload r) :=
      readUnary_exact.mpr (by rw [encode_payload, List.append_assoc])
    rw [hu] at h
    have he : (requestTag r).code = 7 := by simpa using h
    cases r with
    | scopeRows P tables => cases he
    | select P s x => simpa [runReference, hdec] using runSelect_valid (P := P) hv.1 s x
    | masks P n owner values s x => cases he
    | seeds P => cases he

end SelectBody

namespace SelectSubroutine

open StackProgram MachineSubroutine HeaderEntry SelectBody

private def liftAction {A B : Type} (e : A ↪ B) : Action A → Action B
  | .skip => .skip
  | .push k b => .push (e k) b
  | .pop k => .pop (e k)
  | .move a b => .move (e a) (e b)

private def liftCode {A B : Type} (e : A ↪ B) : Code A → Code B
  | .action a => .action (liftAction e a)
  | .seq a b => .seq (liftCode e a) (liftCode e b)
  | .test k f a b => .test (e k) f (liftCode e a) (liftCode e b)
  | .loop k f a => .loop (e k) f (liftCode e a)

private theorem liftCode_runs {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (base : Store B) {c : Code A} {s t : Store A} {n : Nat}
    (h : c.Runs s t n) :
    (liftCode e c).Runs (embedStore e base s) (embedStore e base t) n := by
  induction h with
  | action a s =>
    have hs : (liftAction e a).perform (embedStore e base s) =
        embedStore e base (a.perform s) := by
      cases a with
      | skip => rfl
      | push k b | pop k =>
        simp [liftAction, Action.perform, embedStore_update]
      | move src dst =>
        simp only [liftAction, Action.perform, embedStore_apply]
        cases h : s src with
        | nil => rfl
        | cons b tail =>
          simp only [← embedStore_update, embedStore_apply]
    rw [liftCode, ← hs]
    exact Code.Runs.action _ _
  | seq _ _ h₁ h₂ => exact Code.Runs.seq h₁ h₂
  | yes hg _ ih => exact Code.Runs.yes (by simpa only [embedStore_apply] using hg) ih
  | no hg _ ih => exact Code.Runs.no (by simpa only [embedStore_apply] using hg) ih
  | stop hg => exact Code.Runs.stop (by simpa only [embedStore_apply] using hg)
  | again hg _ _ hb ht => exact Code.Runs.again (by simpa only [embedStore_apply] using hg) hb ht

private abbrev Stacks := EntryRegister ⊕ (Unit ⊕ SelectBody.Register)

private def entryRegs : EntryRegister ↪ Stacks := ⟨Sum.inl, Sum.inl_injective⟩

private def bodyRegs : SelectBody.Register ↪ Stacks :=
  ⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩

private abbrev input : Stacks := bodyRegs .input
private abbrev count : Stacks := bodyRegs .count
private abbrev buffer : Stacks := bodyRegs .work
private abbrev output : Stacks := bodyRegs .output
private abbrev revLabels : Stacks := .inr (.inl ())
private abbrev err : Stacks := entryRegs .error
private abbrev total : Stacks := entryRegs .total

private theorem entry_ne_body (s : EntryRegister) (r : SelectBody.Register) :
    entryRegs s ≠ bodyRegs r := by intro h; cases h

private def readAfterTag (m : Nat) : Code Stacks :=
  .test err Option.isSome (.action .skip)
    (.seq (readUnaryInto input count err)
      (.test err Option.isSome (.action .skip)
        (readLabelEntries entryRegs m input count revLabels buffer)))

private def readHeader (m : Nat) : Code Stacks :=
  .seq (checkPrefix input err (unary 7)) (readAfterTag m)

private abbrev resultOf := labelHeaderResult input revLabels err total

private def headerStream (m : Nat) (w : Word) : Option (Word × Nat × Word) :=
  (readSelectPayload m w).map fun (ps, tail) => ((ps.flatMap unary).reverse, ps.length, tail)

private def room (n : Nat) : Nat := (n + 1) * n + 1

private theorem room_ge (n : Nat) : n ≤ room n := by
  unfold room
  have h : 1 * n ≤ (n + 1) * n := Nat.mul_le_mul_right n (by omega)
  omega

private def prepared (s : Store Stacks) : Prop :=
  s total = Tally (s total).length ∧
    ∀ r : SelectBody.Register, r ≠ .input → s (bodyRegs r) = []

private theorem readHeader_run {m : Nat} (hm : 3 ≤ m) (w : Word) :
    ∃ s t, t ≤ labelBudget.eval w.length + 2 * w.length + 24 ∧
      (readHeader m).Runs (only input w) s t ∧
      resultOf s = headerStream m w ∧
      (∀ k, (s k).length ≤ room w.length) ∧
      ((resultOf s).isSome = true → prepared s) := by
  let initial : Store Stacks := only input w
  let pr := prefixResult (unary 7) w
  have hpr : pr.1.length ≤ w.length := prefixResult_length _ _
  have hini : initial input = w := by simp [initial, only]
  have hine : initial err = [] := only_other _ _ _ (by decide)
  obtain ⟨a, ha, htag⟩ := checkPrefix_run input err (by decide) (unary 7) initial
  have ha' : a ≤ 17 := by simpa [unary] using ha
  simp only [hini, hine, initial, only_update] at htag
  change (checkPrefix input err (unary 7)).Runs initial
      (Function.update (only input pr.1) err (if pr.2 then [] else [true])) a at htag
  have hspace : w.length ≤ room w.length := room_ge _
  have hone : 1 ≤ room w.length := by simp [room]
  cases hguard : pr.2 with
  | false =>
    rw [hguard] at htag
    let s := Function.update (only input pr.1) err [true]
    have herror : (s err).head?.isSome = true := by simp [s]
    have hafter : (readAfterTag m).Runs s s 2 :=
      Code.Runs.yes herror (Code.Runs.action .skip s)
    have hout : resultOf s = none := by simp [labelHeaderResult, s]
    have hsem : headerStream m w = none := by
      unfold headerStream readSelectPayload
      cases hu : readUnary w with
      | none => rfl
      | some p =>
        obtain ⟨tag, rest⟩ := p
        have hne : tag ≠ 7 := by
          rintro rfl
          have hv : pr = (rest, true) := by
            dsimp [pr]
            rw [readUnary_exact.mp hu, prefixResult_append]
          rw [hv] at hguard
          contradiction
        simp [bind, hne]
    refine ⟨s, a + 2, by omega, Code.Runs.seq htag hafter, hout.trans hsem.symm, ?_, ?_⟩
    · exact stackLength_update _ _ _ _
        (onlyLength _ _ _ (hpr.trans hspace)) (by simpa using hone)
    · simp [hout]
  | true =>
    rw [hguard] at htag
    have ht : readUnary w = some (7, pr.1) :=
      readUnary_exact.mpr (prefixResult_valid.mp hguard)
    let afterPrefix : Store Stacks := only input pr.1
    have hp : afterPrefix err = [] := only_other _ _ _ (by decide)
    have hpc : afterPrefix count = [] := only_other _ _ _ (by decide)
    have hp' : (afterPrefix err).head?.isSome = false := by simp [hp]
    have hupdate : Function.update afterPrefix err [] = afterPrefix :=
      Function.update_eq_self_iff.mpr hp.symm
    simp only [ite_true] at htag
    change (checkPrefix input err (unary 7)).Runs initial
      (Function.update afterPrefix err []) a at htag
    rw [hupdate] at htag
    cases hc : readUnary pr.1 with
    | none =>
      let b := pr.1.length
      let sb : Store Stacks := Function.update (Function.update (only input []) count (Tally b)) err [true]
      have hw := (readUnary_none_iff pr.1).mp hc
      have hs := readUnaryInto_none input count err (by decide) (by decide) (by decide) afterPrefix b
      simp only [hp, hpc, List.append_nil, afterPrefix, only_update] at hs
      have hs' : (readUnaryInto input count err).Runs afterPrefix sb (2 * b + 3) := by
        change (readUnaryInto input count err).Runs (only input pr.1) sb (2 * b + 3)
        rw [hw]
        exact hs
      have hbe : (sb err).head?.isSome = true := by simp [sb]
      have hafter : (readAfterTag m).Runs afterPrefix sb (1 + ((2 * b + 3) + 2)) :=
        Code.Runs.no hp' (Code.Runs.seq hs' (Code.Runs.yes hbe (Code.Runs.action .skip sb)))
      have hout : resultOf sb = none := by simp [labelHeaderResult, sb]
      have hsem : headerStream m w = none := by simp [headerStream, readSelectPayload, ht, hc]
      refine ⟨sb, a + (1 + ((2 * b + 3) + 2)), ?_, Code.Runs.seq htag hafter,
        hout.trans hsem.symm, ?_, ?_⟩
      · change b ≤ w.length at hpr
        omega
      · exact stackLength_update _ _ _ _
          (stackLength_update _ _ _ _ (onlyLength _ _ _ (by simp))
            (by simpa [b] using hpr.trans hspace)) (by simpa using hone)
      · simp [hout]
    | some p =>
      obtain ⟨n, body⟩ := p
      have hw : pr.1 = unary n ++ body := readUnary_exact.mp hc
      have hb : n + body.length ≤ w.length := by
        rw [hw, List.length_append, unaryLength] at hpr
        omega
      let ready : Store Stacks := Function.update (only input body) count (Tally n)
      have hs := readUnaryInto_some input count err (by decide) afterPrefix n body
      simp only [hpc, List.append_nil, afterPrefix, only_update, ← hw] at hs
      change (readUnaryInto input count err).Runs afterPrefix ready (2 * n + 3) at hs
      have hready : (ready err).head?.isSome = false := by
        simp [ready, Function.update_of_ne (show err ≠ count by decide), only,
          show err ≠ input by decide]
      obtain ⟨final, t, htime, hrun, hr, _, _, htotal, hframe, hsize⟩ :=
        readLabelEntries_middle entryRegs input count revLabels buffer
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun r => entry_ne_body r .input) (fun r => entry_ne_body r .count)
          (fun _ h => by cases h) (fun r => entry_ne_body r .work)
          hm n body w.length hb
      have hafter : (readAfterTag m).Runs afterPrefix final (1 + ((2 * n + 3) + (1 + t))) :=
        Code.Runs.no hp' (Code.Runs.seq hs (Code.Runs.no hready hrun))
      have hsem : labelPayload m n body = headerStream m w := by
        simpa [headerStream, readSelectPayload, ht, hc] using labelPayload_eq m n body
      refine ⟨final, a + (1 + ((2 * n + 3) + (1 + t))), by omega,
        Code.Runs.seq htag hafter, hr.trans hsem, hsize, ?_⟩
      intro _
      refine ⟨htotal, fun r hne => hframe _ (fun i => entry_ne_body i r) ?_ ?_⟩
      · exact fun he => hne (bodyRegs.injective he)
      · intro he
        cases he

private noncomputable def allStacks : List Stacks := (Finset.univ : Finset Stacks).toList

private noncomputable def headerStacks : List Stacks :=
  allStacks.filter fun k =>
    match k with
    | .inl _ | .inr (.inl _) => true
    | .inr (.inr _) => false

private theorem allStacks_mem (r : Stacks) : r ∈ allStacks := by simp [allStacks]

private theorem headerStacks_entry (r : EntryRegister) : entryRegs r ∈ headerStacks := by
  simp [headerStacks, entryRegs, allStacks_mem]

private theorem headerStacks_labels : revLabels ∈ headerStacks := by
  simp [headerStacks, allStacks_mem]

private theorem headerStacks_body (r : SelectBody.Register) : bodyRegs r ∉ headerStacks := by
  simp [headerStacks, bodyRegs]

private noncomputable def prepare : Code Stacks :=
  .seq (moveStack revLabels (bodyRegs .labels))
    (.seq (moveStack total count) (clearKeys headerStacks))

private theorem embedStore_select {s : Store Stacks} {ps : List Nat} {w : Word}
    (h : s input = w) (hl : s (bodyRegs .labels) = ps.flatMap unary)
    (hc : s count = Tally ps.length)
    (he : ∀ r : SelectBody.Register, r ≠ .input → r ≠ .labels → r ≠ .count → s (bodyRegs r) = []) :
    withoutKeys headerStacks s = embedStore bodyRegs (fun _ => []) (inputState ps w) := by
  funext k
  cases k with
  | inl i =>
    have hn : ¬ ∃ r, bodyRegs r = entryRegs i := fun ⟨r, he⟩ => entry_ne_body i r he.symm
    change withoutKeys headerStacks s (entryRegs i) =
      embedStore bodyRegs (fun _ => []) (inputState ps w) (entryRegs i)
    simp [withoutKeys, headerStacks_entry, embedStore, hn]
  | inr k =>
    cases k with
    | inl u =>
      cases u
      have hn : ¬ ∃ r, bodyRegs r = revLabels := by
        rintro ⟨r, he⟩
        cases he
      change withoutKeys headerStacks s revLabels =
        embedStore bodyRegs (fun _ => []) (inputState ps w) revLabels
      simp [withoutKeys, headerStacks_labels, embedStore, hn]
    | inr r =>
      change withoutKeys headerStacks s (bodyRegs r) =
        embedStore bodyRegs (fun _ => []) (inputState ps w) (bodyRegs r)
      rw [embedStore_apply]
      simp only [withoutKeys, headerStacks_body, ite_false]
      cases r <;> first | exact h | exact hl | exact hc |
        apply he <;> decide

private theorem embedStore_output (w : Word) :
    embedStore bodyRegs (fun _ => []) (only SelectBody.Register.output w) = only output w := by
  funext k
  cases k with
  | inl i =>
    have hn : ¬ ∃ r, bodyRegs r = entryRegs i := fun ⟨r, he⟩ => entry_ne_body i r he.symm
    change embedStore bodyRegs (fun _ => []) (only SelectBody.Register.output w) (entryRegs i) =
      only output w (entryRegs i)
    simp only [embedStore, dite_eq_right hn, only, ite_eq_right (entry_ne_body i .output)]
  | inr k =>
    cases k with
    | inl u =>
      cases u
      have hn : ¬ ∃ r, bodyRegs r = revLabels := by
        rintro ⟨r, he⟩
        cases he
      change embedStore bodyRegs (fun _ => []) (only SelectBody.Register.output w) revLabels =
        only output w revLabels
      simp only [embedStore, dite_eq_right hn, only, ite_eq_right (show revLabels ≠ output by decide)]
    | inr r =>
      change embedStore bodyRegs (fun _ => []) (only SelectBody.Register.output w) (bodyRegs r) =
        only output w (bodyRegs r)
      rw [embedStore_apply]
      change (if r = SelectBody.Register.output then w else []) =
        (if bodyRegs r = bodyRegs .output then w else [])
      simp only [bodyRegs.injective.eq_iff]

private theorem prepare_run (s : Store Stacks) (ps : List Nat) (tail : Word) (B : Nat)
    (hb : ∀ r, (s r).length ≤ B) (hf : prepared s)
    (hr : resultOf s = some ((ps.flatMap unary).reverse, ps.length, tail)) :
    ∃ t ≤ 4 * B + 2 + ((2 * B + 1) * headerStacks.length + 1),
      prepare.Runs s (embedStore bodyRegs (fun _ => []) (inputState ps tail)) t := by
  have hx : s revLabels = (ps.flatMap unary).reverse ∧ (s total).length = ps.length ∧
      s input = tail := by
    change labelHeaderResult input revLabels err total s = _ at hr
    unfold labelHeaderResult at hr
    split at hr
    · simpa only [Option.some.injEq, Prod.mk.injEq] using hr
    · contradiction
  obtain ⟨hrev, hlen, hin⟩ := hx
  let labels := bodyRegs .labels
  let s₁ := Function.update (Function.update s revLabels []) labels (ps.flatMap unary)
  let s₂ := Function.update (Function.update s₁ total []) count (Tally ps.length)
  have hm := moveStack_run revLabels labels (by decide) s
  have hl : s labels = [] := hf.2 .labels (by decide)
  have hc : s₁ count = [] := by
    simp [s₁, labels, Function.update_of_ne (show count ≠ revLabels by decide), hf.2 .count (by decide)]
  have ht : s₁ total = Tally ps.length := by
    simpa [s₁, labels, Function.update_of_ne (show total ≠ bodyRegs .labels by decide),
      Function.update_of_ne (show total ≠ revLabels by decide), hlen] using hf.1
  rw [hrev, hl, List.reverse_reverse, List.append_nil] at hm
  change (moveStack revLabels labels).Runs s s₁ (2 * (ps.flatMap unary).reverse.length + 1) at hm
  have htally := moveStack_run total count (by decide) s₁
  rw [ht, hc, List.reverse_replicate, List.append_nil, List.length_replicate] at htally
  change (moveStack total count).Runs s₁ s₂ (2 * ps.length + 1) at htally
  have hL : (ps.flatMap unary).length ≤ B := by simpa [hrev] using hb revLabels
  have hD : ps.length ≤ B := by simpa [hlen] using hb total
  have hbounds : ∀ r, (s₂ r).length ≤ B :=
    stackLength_update _ _ _ _
      (stackLength_update _ _ _ _
        (stackLength_update _ _ _ _ (stackLength_update _ _ _ _ hb (by simp)) hL) (by simp))
      (by simpa using hD)
  obtain ⟨u, hu, hclean⟩ := clearKeys_run headerStacks s₂ B (fun k _ => hbounds k)
  have hget (r : SelectBody.Register) (ha : r ≠ .labels) (hc : r ≠ .count) :
      s₂ (bodyRegs r) = s (bodyRegs r) := by
    have hr : bodyRegs r ≠ revLabels := by intro h; cases h
    simp only [s₂, s₁, labels, Function.update_of_ne (fun h => hc (bodyRegs.injective h)),
      Function.update_of_ne (entry_ne_body .total r).symm,
      Function.update_of_ne (fun h => ha (bodyRegs.injective h)), Function.update_of_ne hr]
  have hc₂ : s₂ count = Tally ps.length := by simp [s₂]
  have hl₂ : s₂ labels = ps.flatMap unary := by
    simp [s₂, s₁, labels, Function.update_of_ne (show bodyRegs .labels ≠ total by decide)]
  have ho := embedStore_select ((hget .input (by decide) (by decide)).trans hin) hl₂ hc₂
    (fun r hi hl hc => (hget r hl hc).trans (hf.2 r hi))
  rw [ho] at hclean
  refine ⟨(2 * (ps.flatMap unary).reverse.length + 1) + ((2 * ps.length + 1) + u),
    ?_, Code.Runs.seq hm (Code.Runs.seq htally hclean)⟩
  simp only [List.length_reverse]
  omega

private noncomputable def finish : Code Stacks :=
  .test err Option.isSome (clearKeys allStacks) (.seq prepare (liftCode bodyRegs machineBody))

private theorem finish_run (m : Nat) (w : Word) (s : Store Stacks)
    (hsem : resultOf s = headerStream m w)
    (hbound : ∀ k, (s k).length ≤ room w.length)
    (hfr : (resultOf s).isSome = true → prepared s) :
    ∃ t ≤ 164 * room w.length + 34 +
      (2 * room w.length + 1) * (allStacks.length + headerStacks.length),
      finish.Runs s (only output (runSelect m w)) t := by
  let B := room w.length
  have hbound' : ∀ k, (s k).length ≤ B := hbound
  cases hp : readSelectPayload m w with
  | none =>
    have hr : resultOf s = none := by simpa [headerStream, hp] using hsem
    have he : (s err).head?.isSome = true := by
      change labelHeaderResult input revLabels err total s = _ at hr
      cases h : s err with
      | nil => simp [h, labelHeaderResult] at hr ⊢
      | cons b rest => simp [h, labelHeaderResult] at hr ⊢
    obtain ⟨t, ht, hclean⟩ := clearKeys_run allStacks s B (fun k _ => hbound' k)
    have hout : withoutKeys allStacks s = only output (runSelect m w) := by
      funext k
      simp [withoutKeys, allStacks_mem, only, runSelect, hp]
    rw [hout] at hclean
    refine ⟨1 + t, ?_, Code.Runs.yes he hclean⟩
    have hn := Nat.mul_le_mul_left (2 * B + 1)
      (Nat.le_add_right allStacks.length headerStacks.length)
    change _ ≤ 164 * B + 34 + (2 * B + 1) * (allStacks.length + headerStacks.length)
    omega
  | some a =>
    obtain ⟨ps, tail⟩ := a
    have hr : resultOf s = some ((ps.flatMap unary).reverse, ps.length, tail) := by
      simpa [headerStream, hp] using hsem
    have he : (s err).head?.isSome = false := by
      change labelHeaderResult input revLabels err total s = _ at hr
      cases h : s err with
      | nil => simp [h, labelHeaderResult] at hr ⊢
      | cons b rest => simp [h, labelHeaderResult] at hr ⊢
    have hsize : (ps.flatMap unary).length ≤ B ∧ tail.length ≤ B := by
      change labelHeaderResult input revLabels err total s = _ at hr
      unfold labelHeaderResult at hr
      split at hr
      · obtain ⟨h₁, _, h₂⟩ := by simpa only [Option.some.injEq, Prod.mk.injEq] using hr
        exact ⟨by simpa [h₁] using hbound' revLabels, by simpa [h₂] using hbound' input⟩
      · contradiction
    obtain ⟨q, hq, hprepare⟩ := prepare_run s ps tail B hbound' (hfr (by simp [hr])) hr
    obtain ⟨t, ht, hbody⟩ := machineBody_run ps tail
    have hc := liftCode_runs bodyRegs (fun _ => []) hbody
    rw [embedStore_output] at hc
    have hout : runSelect m w = bodyResult ps tail := by simp [runSelect, hp]
    rw [← hout] at hc
    refine ⟨1 + (q + t), ?_, Code.Runs.no he (Code.Runs.seq hprepare hc)⟩
    have hn := Nat.mul_le_mul_left (2 * B + 1)
      (Nat.le_add_left headerStacks.length allStacks.length)
    change _ ≤ 164 * B + 34 + (2 * B + 1) * (allStacks.length + headerStacks.length)
    omega

private noncomputable def selector (m : Nat) : Code Stacks := .seq (readHeader m) finish

private noncomputable def selectorBudget : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  let S := (X + 1) * X + 1
  labelBudget + 2 * X + 24 + (164 * S + 34 +
    (2 * S + 1) * Polynomial.C (allStacks.length + headerStacks.length)) + 1

/-- Parse and project tag 7 records in polynomial time on all input words. -/
theorem runSelect_polyTime {m : Nat} (hm : 3 ≤ m) :
    TimeModelSpec.polyTime id id (runSelect m) := by
  apply (selector m).polyTime input output id id (runSelect m) selectorBudget
  intro w
  obtain ⟨s, a, ha, hread, hsem, hb, hf⟩ := readHeader_run hm w
  obtain ⟨b, htime, hfinish⟩ := finish_run m w s hsem hb hf
  refine ⟨a + b, ?_, Code.Runs.seq hread hfinish⟩
  simp only [id, selectorBudget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_C]
  unfold room at htime
  omega

end SelectSubroutine

theorem SelectBody.runSelect_polyTime {m : Nat} (hm : 3 ≤ m) :
    TimeModelSpec.polyTime id id (SelectBody.runSelect m) :=
  SelectSubroutine.runSelect_polyTime hm


section ChildWordRoutines

private def toInitialRows {P : PrimeSpace} (T : ScopeRows P) :
    ScopedInitialWordsSpec.ScopeRows P :=
  ⟨T.selected, T.rows⟩

private def fromInitialRows {P : PrimeSpace} (T : ScopedInitialWordsSpec.ScopeRows P) :
    ScopeRows P :=
  ⟨T.selected, T.rows⟩

private theorem toInitialRows_valid {m k : Nat} {P : PrimeSpace} {ts : List (ScopeRows P)}
    (h : (Request.scopeRows P ts).valid m k) :
    ScopedInitialWordsSpec.valid m k P (ts.map toInitialRows) := by
  refine ⟨h.1, ?_⟩
  intro T hT
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
  exact h.2 S hS

private theorem fromInitialRows_valid {m k : Nat} {P : PrimeSpace}
    {ts : List (ScopedInitialWordsSpec.ScopeRows P)} (h : ScopedInitialWordsSpec.valid m k P ts) :
    (Request.scopeRows P (ts.map fromInitialRows)).valid m k := by
  refine ⟨h.1, ?_⟩
  intro T hT
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
  exact h.2 S hS

private theorem toInitialRows_encode {P : PrimeSpace} (ts : List (ScopeRows P)) :
    ScopedInitialWordsSpec.encodeRequest P (ts.map toInitialRows) =
      (Request.scopeRows P ts).encode := by
  simp only [ScopedInitialWordsSpec.encodeRequest, Request.encode, ScopedInitialWordsSpec.encodeList,
    encodeList, List.length_map, List.flatMap_map]
  rfl

private theorem fromInitialRows_encode {P : PrimeSpace} (ts : List (ScopedInitialWordsSpec.ScopeRows P)) :
    (Request.scopeRows P (ts.map fromInitialRows)).encode =
      ScopedInitialWordsSpec.encodeRequest P ts := by
  simp only [ScopedInitialWordsSpec.encodeRequest, Request.encode, ScopedInitialWordsSpec.encodeList,
    encodeList, List.length_map, List.flatMap_map]
  rfl

private theorem toInitialRows_result {P : PrimeSpace} (ts : List (ScopeRows P)) :
    ScopedInitialWordsSpec.encodeResult (ts.map toInitialRows) =
      (Request.scopeRows P ts).result := by
  simp only [ScopedInitialWordsSpec.encodeResult, Request.result,
    ScopedInitialWordsSpec.initialEquations, initialEquations, List.flatMap_map]
  rfl

private def fromOwnerMaskRequest (r : ScopedOwnerMaskWordsSpec.Request) : Request :=
  .masks r.space r.ownerCount r.owner r.values r.selected r.target

private theorem fromOwnerMaskRequest_valid {m k : Nat} {r : ScopedOwnerMaskWordsSpec.Request}
    (h : r.valid m) : (fromOwnerMaskRequest r).valid m k :=
  ⟨h, trivial⟩

private theorem fromOwnerMaskRequest_encode (r : ScopedOwnerMaskWordsSpec.Request) :
    (fromOwnerMaskRequest r).encode = r.encode := by
  simp only [fromOwnerMaskRequest, Request.encode, ScopedOwnerMaskWordsSpec.Request.encode,
    ScopedOwnerMaskWordsSpec.Request.encodeBody, List.append_assoc]
  rfl

private theorem fromOwnerMaskRequest_result (r : ScopedOwnerMaskWordsSpec.Request) :
    (fromOwnerMaskRequest r).result = r.result := rfl

private theorem requestTag_code_of_readUnary {r : Request} {n : Nat} {tail : Word}
    (htag : readUnary r.encode = some (n, tail)) : (requestTag r).code = n := by
  have h : readUnary r.encode =
      some ((requestTag r).code, encodeSpace r.space ++ payload r) :=
    readUnary_exact.mpr (by rw [encode_payload, List.append_assoc])
  exact congrArg Prod.fst (Option.some.inj (h.symm.trans htag))

/-- The independently certified initial-equation machine agrees with the combined codec
on every tag 6 word. -/
private theorem scopesRun_eq_reference {m k : Nat} (hm : 3 ≤ m) (run : Word → Word)
    (hvalid : ∀ (P : PrimeSpace) (ts : List (ScopedInitialWordsSpec.ScopeRows P)),
      ScopedInitialWordsSpec.valid m k P ts →
        run (ScopedInitialWordsSpec.encodeRequest P ts) = ScopedInitialWordsSpec.encodeResult ts)
    (hmalformed : ∀ w, (¬ ∃ (P : PrimeSpace) (ts : List (ScopedInitialWordsSpec.ScopeRows P)),
      ScopedInitialWordsSpec.valid m k P ts ∧ ScopedInitialWordsSpec.encodeRequest P ts = w) →
        run w = [])
    {w tail : Word} (htag : readUnary w = some (6, tail)) : run w = runReference m k w := by
  cases hdec : decode m k w with
  | none =>
    have hno : ¬ ∃ (P : PrimeSpace) (ts : List (ScopedInitialWordsSpec.ScopeRows P)),
        ScopedInitialWordsSpec.valid m k P ts ∧ ScopedInitialWordsSpec.encodeRequest P ts = w := by
      rintro ⟨P, ts, hv, he⟩
      have h := (decode_exact hm).mpr ⟨fromInitialRows_valid hv, he.symm.trans (fromInitialRows_encode ts).symm⟩
      rw [hdec] at h
      cases h
    simpa [runReference, hdec] using hmalformed w hno
  | some r =>
    obtain ⟨hv, he⟩ := (decode_exact hm).mp hdec
    subst w
    have h := requestTag_code_of_readUnary htag
    cases r with
    | scopeRows P ts =>
      rw [← toInitialRows_encode ts]
      rw [hvalid P (ts.map toInitialRows) (toInitialRows_valid hv), toInitialRows_result,
        toInitialRows_encode]
      simp [runReference, hdec]
    | select P s x => cases h
    | masks P n owner values s x => cases h
    | seeds P => cases h

/-- The independently certified owner-mask machine agrees with the combined codec
on every tag 8 word. -/
private theorem masksRun_eq_reference {m k : Nat} (hm : 3 ≤ m) (run : Word → Word)
    (hvalid : ∀ r : ScopedOwnerMaskWordsSpec.Request, r.valid m → run r.encode = r.result)
    (hmalformed : ∀ w, (¬ ∃ r : ScopedOwnerMaskWordsSpec.Request, r.valid m ∧ r.encode = w) →
      run w = [])
    {w tail : Word} (htag : readUnary w = some (8, tail)) : run w = runReference m k w := by
  cases hdec : decode m k w with
  | none =>
    have hno : ¬ ∃ r : ScopedOwnerMaskWordsSpec.Request, r.valid m ∧ r.encode = w := by
      rintro ⟨r, hv, he⟩
      have h := (decode_exact (k := k) hm).mpr
        ⟨fromOwnerMaskRequest_valid hv, he.symm.trans (fromOwnerMaskRequest_encode r).symm⟩
      rw [hdec] at h
      cases h
    simpa [runReference, hdec] using hmalformed w hno
  | some r =>
    obtain ⟨hv, he⟩ := (decode_exact hm).mp hdec
    subst w
    have h := requestTag_code_of_readUnary htag
    cases r with
    | scopeRows P ts => cases h
    | select P s x => cases h
    | masks P n owner values s x =>
      let req : ScopedOwnerMaskWordsSpec.Request := ⟨P, n, owner, values, s, x⟩
      change run (fromOwnerMaskRequest req).encode = _
      rw [fromOwnerMaskRequest_encode, hvalid req hv.1, ← fromOwnerMaskRequest_result]
      simp [runReference, hdec, req, fromOwnerMaskRequest]
    | seeds P => cases h

end ChildWordRoutines


private def scopedTags : List Nat := [6, 7, 8, 9]

private theorem scopedTags_nodup : scopedTags.Nodup := by decide

private def scopedBranch (scopes selection masks seeds : Word → Word) :
    Fin scopedTags.length → Word → Word := fun i =>
  match i.val with
  | 0 => scopes
  | 1 => selection
  | 2 => masks
  | _ => seeds

private theorem scopedBranch_polyTime (scopes selection masks seeds : Word → Word)
    (hs : TimeModelSpec.polyTime id id scopes) (hp : TimeModelSpec.polyTime id id selection)
    (hm : TimeModelSpec.polyTime id id masks) (hz : TimeModelSpec.polyTime id id seeds) :
    ∀ i, TimeModelSpec.polyTime id id (scopedBranch scopes selection masks seeds i) := by
  intro i
  have hb : i.val < 4 := i.isLt
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hi with hi | hi | hi | hi
  · simpa [scopedBranch, hi] using hs
  · simpa [scopedBranch, hi] using hp
  · simpa [scopedBranch, hi] using hm
  · simpa [scopedBranch, hi] using hz

private theorem encoded_readUnary (r : Request) :
    readUnary r.encode = some ((requestTag r).code, encodeSpace r.space ++ payload r) :=
  readUnary_exact.mpr (by rw [encode_payload, List.append_assoc])

private theorem encodedTag_mem (r : Request) : (requestTag r).code ∈ scopedTags := by
  cases r <;> simp [requestTag, Tag.code, scopedTags]

private theorem scopedReference_missing {m k : Nat} (hm : 3 ≤ m) {w : Word}
    (h : readUnary w = none) : runReference m k w = [] := by
  apply runReference_malformed hm
  rintro ⟨r, _, rfl⟩
  rw [encoded_readUnary r] at h
  cases h

private theorem scopedReference_unlisted {m k : Nat} (hm : 3 ≤ m) {w tail : Word} {tag : Nat}
    (h : readUnary w = some (tag, tail)) (ht : tag ∉ scopedTags) : runReference m k w = [] := by
  apply runReference_malformed hm
  rintro ⟨r, _, rfl⟩
  have he := congrArg (fun v => v.map Prod.fst) ((encoded_readUnary r).symm.trans h)
  have htag : (requestTag r).code = tag := by simpa using he
  exact ht (htag ▸ encodedTag_mem r)

private theorem scopedDispatch_eq_reference {m k : Nat} (hm : 3 ≤ m)
    (scopes selection masks seeds : Word → Word)
    (hs : ∀ {w tail}, readUnary w = some (6, tail) → scopes w = runReference m k w)
    (hp : ∀ {w tail}, readUnary w = some (7, tail) → selection w = runReference m k w)
    (hx : ∀ {w tail}, readUnary w = some (8, tail) → masks w = runReference m k w)
    (hz : ∀ {w tail}, readUnary w = some (9, tail) → seeds w = runReference m k w) :
    UnaryWordDispatcherSpec.dispatch scopedTags (scopedBranch scopes selection masks seeds) =
      runReference m k := by
  let branch := scopedBranch scopes selection masks seeds
  funext w
  change UnaryWordDispatcherSpec.dispatch scopedTags branch w = _
  cases hread : readUnary w with
  | none =>
    rw [unaryWordDispatch_of_missing branch w hread, scopedReference_missing hm hread]
  | some p =>
    obtain ⟨tag, tail⟩ := p
    by_cases ht : tag ∈ scopedTags
    · simp only [scopedTags, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · rw [unaryWordDispatch_of_tag scopedTags_nodup branch w tail ⟨0, by decide⟩ hread]
        exact hs hread
      · rw [unaryWordDispatch_of_tag scopedTags_nodup branch w tail ⟨1, by decide⟩ hread]
        exact hp hread
      · rw [unaryWordDispatch_of_tag scopedTags_nodup branch w tail ⟨2, by decide⟩ hread]
        exact hx hread
      · rw [unaryWordDispatch_of_tag scopedTags_nodup branch w tail ⟨3, by decide⟩ hread]
        exact hz hread
    · rw [unaryWordDispatch_of_unlisted branch w tail tag hread ht,
        scopedReference_unlisted hm hread ht]

private theorem scopedDispatch_polyTime {m k : Nat} (hm : 3 ≤ m)
    (scopes selection masks seeds : Word → Word)
    (hscopes : TimeModelSpec.polyTime id id scopes)
    (hselection : TimeModelSpec.polyTime id id selection)
    (hmasks : TimeModelSpec.polyTime id id masks)
    (hseeds : TimeModelSpec.polyTime id id seeds)
    (hs : ∀ {w tail}, readUnary w = some (6, tail) → scopes w = runReference m k w)
    (hp : ∀ {w tail}, readUnary w = some (7, tail) → selection w = runReference m k w)
    (hx : ∀ {w tail}, readUnary w = some (8, tail) → masks w = runReference m k w)
    (hz : ∀ {w tail}, readUnary w = some (9, tail) → seeds w = runReference m k w) :
    TimeModelSpec.polyTime id id (runReference m k) := by
  rw [← scopedDispatch_eq_reference hm scopes selection masks seeds hs hp hx hz]
  exact unaryWordDispatch_polyTime scopedTags scopedTags_nodup _
    (scopedBranch_polyTime scopes selection masks seeds hscopes hselection hmasks hseeds)


/-- The complete scoped word interface, including rejection of malformed requests. -/
theorem wordSubroutine : WordSubroutine := by
  intro m k hm
  obtain ⟨scopes, hscopes, hsvalid, hsmalformed⟩ := ScopedInitialWords.wordSubroutine m k hm
  obtain ⟨masks, hmasks, hmvalid, hmmalformed⟩ := ScopedOwnerMaskWords.wordSubroutine m hm
  refine ⟨runReference m k, ?_, fun _ => runReference_valid hm,
    fun _ => runReference_malformed hm⟩
  exact scopedDispatch_polyTime hm scopes (SelectBody.runSelect m) masks (runSeeds m)
    hscopes (SelectBody.runSelect_polyTime hm) hmasks (runSeeds_polyTime hm)
    (scopesRun_eq_reference hm scopes hsvalid hsmalformed) (SelectBody.runSelect_eq_reference hm)
    (masksRun_eq_reference hm masks hmvalid hmmalformed) (runSeeds_eq_reference hm)

end TopicsUA.CSP.Runtime.ScopedFieldWords
