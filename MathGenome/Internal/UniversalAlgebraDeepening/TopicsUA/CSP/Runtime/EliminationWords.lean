import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.EliminationWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.EliminationParser
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.EliminationBlockUpdate
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AffineLiftingQueries
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.EliminationWords

open Affine Affine.LiftingQueriesSpec
open EliminationWordsSpec
open TimeModelSpec (unary)

open private linear_expansion tabulateChart_eq blockExtend_project_apply
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AffineLiftingQueries

open EliminationParser (Input decode)

private theorem decode_encode {m : Nat} (r : Input m) :
    decode m (encodeInput r.space r.equations) = some r :=
  EliminationParser.decode_encode r

private theorem decode_sound {m : Nat} {w : Word} {r : Input m}
    (h : decode m w = some r) : encodeInput r.space r.equations = w :=
  EliminationParser.decode_sound h

private theorem decode_none_iff {m : Nat} (w : Word) :
    decode m w = none ↔ ¬ EliminationParserSpec.WellFormed m w :=
  EliminationParser.decode_none_iff w

private theorem rowFunctional_units {P : PrimeSpace} (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) :
    rowFunctional p (fun i => f (Pi.single i 1)) = f := by
  apply LinearMap.ext
  intro x
  change (∑ i, f (Pi.single i 1) * x i) = f x
  conv_rhs => rw [← linear_expansion x, map_sum]
  simp [map_smul, smul_eq_mul, mul_comm]

section Dense

/-- A dense chart indexed by ambient ordinals, with an explicit free mask.
Only columns whose mask bit is set occur in the result word. -/
@[ext] structure DenseChart (P : PrimeSpace) where
  free : Finset P.Coordinate
  offset : P.Point
  column (p : P.primes) : Fin (P.dimension p) → P.Block p

def denseOf {P : PrimeSpace} (C : Chart P) : DenseChart P :=
  ⟨C.free, C.base, fun p j =>
    C.linear p (blockProject P C.free p (Pi.single j 1))⟩

open private tabulateVector_eq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AffineLiftingQueries

private theorem sigma_payload_eq {ι : Type} {β : ι → Type} {x : Sigma β}
    {i : ι} {y : β i} (hp : x.1 = i) (h : x = ⟨i, y⟩) : hp ▸ x.2 = y := by
  cases h
  rfl

private def tabulateBlocks {P : PrimeSpace} (C : DenseChart P) :
    ∀ p : P.primes, P.Block p × (Fin (P.dimension p) → P.Block p) :=
  let primes : Finset P.primes := Finset.univ
  let order := primes.orderIsoOfFin rfl
  let entries : Fin primes.card → Σ p : P.primes, P.Block p × (Fin (P.dimension p) → P.Block p) :=
    tabulateVector fun i =>
      let p := (order i).val
      ⟨p, tabulateVector (C.offset p), tabulateVector fun j => tabulateVector (C.column p j)⟩
  fun p =>
    let q : primes := ⟨p, Finset.mem_univ p⟩
    let entry := entries (order.symm q)
    have he : entry.1 = p := by
      dsimp only [entry, entries]
      rw [tabulateVector_eq, order.apply_symm_apply]
    he ▸ entry.2

private theorem tabulateBlocks_eq {P : PrimeSpace} (C : DenseChart P) (p : P.primes) :
    tabulateBlocks C p = (C.offset p, C.column p) := by
  unfold tabulateBlocks
  dsimp only
  apply sigma_payload_eq
  simp only [tabulateVector_eq]
  let primes : Finset P.primes := Finset.univ
  let order := primes.orderIsoOfFin rfl
  let q : primes := ⟨p, Finset.mem_univ p⟩
  change (⟨(order (order.symm q)).val, (C.offset _, C.column _)⟩ :
    Σ p : P.primes, P.Block p × (Fin (P.dimension p) → P.Block p)) = _
  rw [order.apply_symm_apply]

private def tabulateDense {P : PrimeSpace} (C : DenseChart P) : DenseChart P :=
  let get := tabulateBlocks C
  ⟨C.free, fun p => (get p).1, fun p => (get p).2⟩

private theorem tabulateDense_eq {P : PrimeSpace} (C : DenseChart P) :
    tabulateDense C = C := by
  apply DenseChart.ext
  · rfl
  · funext p
    simp [tabulateDense, tabulateBlocks_eq]
  · funext p
    simp [tabulateDense, tabulateBlocks_eq]

private def initialDense (P : PrimeSpace) : DenseChart P :=
  tabulateDense ⟨Finset.univ, 0, fun _ j => Pi.single j 1⟩

private theorem denseOf_initial (P : PrimeSpace) : denseOf (initialChart P) = initialDense P := by
  unfold initialDense
  rw [tabulateDense_eq]
  unfold denseOf initialChart
  congr 1
  funext p j i
  exact blockExtend_project_apply (Pi.single j 1) (by simp [blockCoordinates])

private theorem blockProject_single {P : PrimeSpace} (s : Finset P.Coordinate) (p : P.primes)
    (i : Fin ((projectionSpace P s).dimension p)) :
    blockProject P s p (Pi.single (selectIndex P s p i).val 1) = Pi.single i 1 := by
  funext j
  change (Pi.single (selectIndex P s p i).val 1 : P.Block p) (selectIndex P s p j).val = _
  by_cases h : j = i
  · subst j
    simp
  · have h' : (selectIndex P s p j).val ≠ (selectIndex P s p i).val :=
      fun e => h ((selectIndex P s p).injective (Subtype.ext e))
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

private theorem blockProject_single_of_notMem {P : PrimeSpace} {s : Finset P.Coordinate}
    {p : P.primes} {i : Fin (P.dimension p)} (hi : (⟨p, i⟩ : P.Coordinate) ∉ s) :
    blockProject P s p (Pi.single i 1) = 0 := by
  funext j
  have hne : (selectIndex P s p j).val ≠ i := by
    intro e
    apply hi
    have hm := (selectIndex P s p j).property
    have hm' : (⟨p, (selectIndex P s p j).val⟩ : P.Coordinate) ∈ s :=
      (Finset.mem_filter.mp hm).2
    exact e ▸ hm'
  change (Pi.single i 1 : P.Block p) (selectIndex P s p j).val = _
  rw [Pi.single_eq_of_ne hne, Pi.zero_apply]

private theorem blockExtend_project_single {P : PrimeSpace} (s : Finset P.Coordinate)
    (p : P.primes) (i : Fin (P.dimension p)) :
    blockExtend P s p (blockProject P s p (Pi.single i 1)) =
      if (⟨p, i⟩ : P.Coordinate) ∈ s then Pi.single i 1 else 0 := by
  split
  next hi =>
    funext j
    by_cases hj : j ∈ blockCoordinates P s p
    · exact blockExtend_project_apply (Pi.single i 1) hj
    · have hne : j ≠ i := by
        intro he
        apply hj
        simp [blockCoordinates, he, hi]
      simp [blockExtend, hj, Pi.single_eq_of_ne hne]
  next hi =>
    rw [blockProject_single_of_notMem hi, map_zero]

def encodeDenseChart {P : PrimeSpace} (C : DenseChart P) : Word :=
  ((MembershipQuerySpec.coordinates P).map fun c => decide (c ∈ C.free)) ++
    (Finset.univ : Finset P.primes).sort.flatMap fun p =>
      (List.finRange (P.dimension p)).flatMap fun i =>
        unary (C.offset p i).val ++
          (blockCoordinates P C.free p).sort.flatMap fun j => unary (C.column p j i).val

theorem encodeDenseChart_denseOf {P : PrimeSpace} (C : Chart P) :
    encodeDenseChart (denseOf C) = encodeChart C := by
  unfold encodeDenseChart denseOf encodeChart
  congr 1
  apply List.flatMap_congr
  intro p _
  apply List.flatMap_congr
  intro i _
  congr 1
  rw [← Finset.listMap_orderEmbOfFin_finRange _ rfl, List.flatMap_map]
  congr 1
  funext j
  change unary (C.linear p (blockProject P C.free p (Pi.single (selectIndex P C.free p j).val 1)) i).val = _
  rw [blockProject_single]

/-- All reads use the old matrix until the replacement block is complete. -/
private def densifyPivot {P : PrimeSpace} (C : DenseChart P) (p : P.primes)
    (i : Fin (P.dimension p)) (g : Fin (P.dimension p) → P.Scalar p)
    (rhs : P.Scalar p) : DenseChart P :=
  let free := C.free.erase ⟨p, i⟩
  let v := C.column p i
  let inv := (g i)⁻¹
  let offset := Function.update C.offset p (C.offset p + (rhs * inv) • v)
  let col := Function.update C.column p (fun j =>
    if (⟨p, j⟩ : P.Coordinate) ∈ free then C.column p j - (g j * inv) • v else 0)
  tabulateDense ⟨free, offset, col⟩

/-- Dot product against the current offset and each stored column. The
old matrix is tabulated before reading any subsequent equation. -/
def denseStep {P : PrimeSpace} : Option (DenseChart P) → Equation P → Option (DenseChart P)
  | none, _ => none
  | some C, .identity => some C
  | some _, .contradiction => none
  | some C, .linear p f _ rhs =>
    let a := fun i => f (Pi.single i 1)
    let g := tabulateVector fun j => rowFunctional p a (C.column p j)
    let r := rhs - rowFunctional p a (C.offset p)
    match (blockCoordinates P C.free p).sort.find? (fun j => g j != 0) with
    | none => if r = 0 then some C else none
    | some i => some (densifyPivot C p i g r)

private theorem denseOf_pivot {P : PrimeSpace} (C : Chart P) (p : P.primes)
    (i : Fin (P.dimension p)) (g : P.Block p →ₗ[P.Scalar p] P.Scalar p)
    (r : P.Scalar p) :
    denseOf (pivotChart C i g r) =
      densifyPivot (denseOf C) p i (fun j => g (Pi.single j 1)) r := by
  unfold densifyPivot
  rw [tabulateDense_eq]
  let t := C.free.erase (⟨p, i⟩ : P.Coordinate)
  have hbase : (pivotChart C i g r).base =
      Function.update C.base p (C.base p + (r * (g (Pi.single i 1))⁻¹) •
        (denseOf C).column p i) := by
    funext q
    change C.base q + C.linear q (blockProject P C.free q
      (Pi.single p ((r / g (Pi.single i 1)) • Pi.single i 1) q)) = _
    by_cases h : q = p
    · subst q
      simp [denseOf, div_eq_mul_inv]
    · rw [Function.update_of_ne h, Pi.single_eq_of_ne h, map_zero, map_zero, add_zero]
  have hcol : (denseOf (pivotChart C i g r)).column =
      Function.update (denseOf C).column p (fun j =>
        if (⟨p, j⟩ : P.Coordinate) ∈ t then
          (denseOf C).column p j - (g (Pi.single j 1) * (g (Pi.single i 1))⁻¹) •
            (denseOf C).column p i
        else 0) := by
    funext q j
    let u : P.Block q := Pi.single j 1
    change C.linear q (blockProject P C.free q
        (pivotLinear C.free i g q (blockProject P t q u))) = _
    by_cases h : q = p
    · subst q
      rw [Function.update_self]
      simp only [pivotLinear, Function.update_self, LinearMap.sub_apply, LinearMap.smulRight_apply,
        LinearMap.comp_apply]
      have hw : blockExtend P (C.free.erase ⟨p, i⟩) p (blockProject P t p u) =
          if (⟨p, j⟩ : P.Coordinate) ∈ t then Pi.single j 1 else 0 :=
        blockExtend_project_single t p j
      rw [hw]
      split
      · simp [denseOf, smul_smul]
      · simp
    · rw [Function.update_of_ne h]
      simp only [pivotLinear, Function.update_of_ne h]
      have hm : (⟨q, j⟩ : P.Coordinate) ∈ t ↔ (⟨q, j⟩ : P.Coordinate) ∈ C.free := by
        simp [t, show (⟨q, j⟩ : P.Coordinate) ≠ ⟨p, i⟩ from fun e => h (congrArg Sigma.fst e)]
      change C.linear q (blockProject P C.free q (blockExtend P t q
        (blockProject P t q (Pi.single j 1)))) = _
      rw [blockExtend_project_single]
      by_cases hj : (⟨q, j⟩ : P.Coordinate) ∈ t
      · rw [ite_eq_left hj]
        rfl
      · rw [ite_eq_right hj, map_zero, map_zero]
        change 0 = C.linear q (blockProject P C.free q (Pi.single j 1))
        rw [blockProject_single_of_notMem (mt hm.mpr hj), map_zero]
  exact DenseChart.ext rfl hbase hcol

theorem denseStep_agrees {P : PrimeSpace} (state : Option (Chart P)) (e : Equation P) :
    denseStep (state.map denseOf) e = (eliminateRow state e).map denseOf := by
  cases state with
  | none => cases e <;> rfl
  | some C =>
    cases e with
    | identity => rfl
    | contradiction => rfl
    | linear p f hf rhs =>
      simp only [Option.map_some, denseStep, eliminateRow, tabulateVector_eq,
        rowFunctional_units]
      unfold findPivot
      let g := (f.comp (C.linear p)).comp (blockProject P C.free p)
      let r := rhs - f (C.base p)
      let pivot := (blockCoordinates P C.free p).sort.find? (fun j => g (Pi.single j 1) != 0)
      change (match pivot with
        | none => if r = 0 then some (denseOf C) else none
        | some i => some (densifyPivot (denseOf C) p i (fun j => g (Pi.single j 1)) r)) =
        (match pivot with
        | none => if r = 0 then some C else none
        | some i => some (pivotChart C i g r).tabulate).map denseOf
      cases pivot with
      | none => by_cases hr : r = 0 <;> simp [hr]
      | some i => rw [Option.map_some, tabulateChart_eq, denseOf_pivot]

def denseEliminate (P : PrimeSpace) (rows : List (Equation P)) : Option (DenseChart P) :=
  rows.foldl denseStep (some (initialDense P))

theorem denseEliminate_agrees (P : PrimeSpace) (rows : List (Equation P)) :
    denseEliminate P rows = (eliminate P rows).map denseOf := by
  unfold denseEliminate eliminate
  rw [← denseOf_initial]
  change rows.foldl denseStep ((some (initialChart P)).map denseOf) = _
  generalize (some (initialChart P)) = state
  induction rows generalizing state with
  | nil => rfl
  | cons e es ih => simp only [List.foldl_cons, denseStep_agrees, ih]

def runWord (m : Nat) (w : Word) : Word :=
  match decode m w with
  | none => []
  | some r => true :: (match denseEliminate r.space r.equations with
    | none => [false]
    | some C => true :: encodeDenseChart C)

theorem runWord_encode (m : Nat) (P : PrimeSpace) (rows : List (Equation P))
    (h : ∀ p ∈ P.primes, p ∣ m - 1) :
    runWord m (encodeInput P rows) = encodeResult P rows := by
  unfold runWord
  rw [decode_encode (⟨P, h, rows⟩ : Input m)]
  simp only [denseEliminate_agrees, encodeResult]
  cases eliminate P rows <;> simp [encodeDenseChart_denseOf]

theorem runWord_malformed (m : Nat) (w : Word)
    (h : ¬ ∃ (P : PrimeSpace) (rows : List (Equation P)),
      (∀ p ∈ P.primes, p ∣ m - 1) ∧ encodeInput P rows = w) :
    runWord m w = [] := by
  rw [runWord, (decode_none_iff w).mpr h]

/-- Storage word for a live chart. The dimensions are supplied separately
by the shape header. Dead columns remain allocated so their addresses never
move. The result serializer instead visits only live columns. -/
def encodeStoredChart {P : PrimeSpace} (C : DenseChart P) : Word :=
  ((MembershipQuerySpec.coordinates P).map fun c => decide (c ∈ C.free)) ++
    (Finset.univ : Finset P.primes).sort.flatMap fun p =>
      (List.finRange (P.dimension p)).flatMap fun i =>
        unary (C.offset p i).val ++
          (List.finRange (P.dimension p)).flatMap fun j => unary (C.column p j i).val

private theorem length_flatMap_le {α β : Type*} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ a ∈ xs, (f a).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hhead := h a List.mem_cons_self
    have htail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

private theorem length_le_flatMap_of_mem {α β : Type*} {xs : List α} {a : α}
    (f : α → List β) (ha : a ∈ xs) :
    (f a).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact (ih ha).trans (Nat.le_add_left ..)

@[simp] private theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

private theorem primeCount_le_encodeSpace (P : PrimeSpace) :
    (Finset.univ : Finset P.primes).sort.length ≤ (encodeSpace P).length := by
  simp only [encodeSpace, List.length_append, unary_length]
  omega

private theorem dimension_le_encodeSpace (P : PrimeSpace) (p : P.primes) :
    P.dimension p ≤ (encodeSpace P).length := by
  have h := length_le_flatMap_of_mem
    (fun (q : P.primes) => unary q.val ++ unary (P.dimension q))
    (xs := (Finset.univ : Finset P.primes).sort) (a := p) (by simp)
  simp [encodeSpace] at h ⊢
  omega

theorem storedChart_length_le {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (hp : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (N : Nat)
    (hN : (encodeSpace P).length ≤ N) :
    (encodeStoredChart C).length ≤ N * N + N * (N * (m + N * m)) := by
  have hd (p : P.primes) : P.dimension p ≤ N :=
    (dimension_le_encodeSpace P p).trans hN
  have hps := (primeCount_le_encodeSpace P).trans hN
  have hs (p : P.primes) (a : P.Scalar p) : (unary a.val).length ≤ m := by
    have hprime := Nat.le_of_dvd (by omega : 0 < m - 1) (hp p.val p.property)
    have hv := @ZMod.val_lt p.val (P.scalarNeZero p) a
    simp only [unary_length]
    omega
  have hmask : (MembershipQuerySpec.coordinates P).length ≤ N * N := by
    unfold MembershipQuerySpec.coordinates
    apply (length_flatMap_le _ _ N (fun p _ => ?_)).trans (Nat.mul_le_mul_right _ hps)
    rw [List.length_map, List.length_finRange]
    exact hd p
  have hrow (p : P.primes) (i : Fin (P.dimension p)) :
      (unary (C.offset p i).val ++
        (List.finRange (P.dimension p)).flatMap (fun j => unary (C.column p j i).val)).length ≤
          m + N * m := by
    rw [List.length_append]
    have hc := length_flatMap_le (List.finRange (P.dimension p))
      (fun j => unary (C.column p j i).val) m (fun j _ => hs p _)
    rw [List.length_finRange] at hc
    exact Nat.add_le_add (hs p _) (hc.trans (Nat.mul_le_mul_right _ (hd p)))
  have hb (p : P.primes) :
      ((List.finRange (P.dimension p)).flatMap fun i =>
        unary (C.offset p i).val ++
          (List.finRange (P.dimension p)).flatMap fun j => unary (C.column p j i).val).length ≤
          N * (m + N * m) := by
    apply (length_flatMap_le _ _ _ (fun i _ => hrow p i)).trans
    simpa only [List.length_finRange] using Nat.mul_le_mul_right (m + N * m) (hd p)
  unfold encodeStoredChart
  rw [List.length_append, List.length_map]
  refine Nat.add_le_add hmask ((length_flatMap_le _ _ _ (fun p _ => hb p)).trans ?_)
  exact Nat.mul_le_mul_right _ hps

theorem intermediateStorage_bound {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (hp : ∀ p ∈ P.primes, p ∣ m - 1) (rows processed : List (Equation P))
    (C : DenseChart P) (_ : denseEliminate P processed = some C) :
    let N := (encodeInput P rows).length
    (encodeStoredChart C).length ≤ N * N + N * (N * (m + N * m)) := by
  dsimp
  apply storedChart_length_le hm hp
  simp only [encodeInput, List.length_append, unary_length]
  omega

end Dense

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

private theorem oneIteration (k : K) (observe : σ → Option (Γ k) → σ) (present : σ → Bool)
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

private theorem stop (k : K) (observe : σ → Option (Γ k) → σ) (present : σ → Bool)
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

namespace Transpose

open Control (Runs)
open Turing.TM2 (step)
open Turing.TM2.Stmt

inductive Tape
  | columns | moved | reversed | output
  deriving DecidableEq

instance : Fintype Tape :=
  ⟨{.columns, .moved, .reversed, .output}, by intro k; cases k <;> simp⟩

inductive Label
  | round | head | tail | restore | clear | finish
  deriving DecidableEq

instance : Fintype Label :=
  ⟨{.round, .head, .tail, .restore, .clear, .finish}, by intro k; cases k <;> simp⟩

variable {A : Type}

abbrev Cell (A : Type) := Option A
abbrev Stmt (A : Type) := Turing.TM2.Stmt (fun _ : Tape => Cell A) Label (Option (Cell A))
abbrev Cfg (A : Type) := Turing.TM2.Cfg (fun _ : Tape => Cell A) Label (Option (Cell A))

private def jump (l : Label) : Stmt A := goto fun _ => l

private def move (source target : Tape) (next : Label) (done : Stmt A) : Stmt A :=
  pop source (fun _ x => x)
    (branch Option.isSome (push target (fun x => x.getD none) (jump next)) done)

/-- Pop the head of each column, save the remaining suffix including its
delimiter, and restore the shorter matrix before reading its next row. -/
def program : Label → Stmt A
  | .round =>
    peek .columns (fun _ x => x)
      (branch (fun x => (x.getD none).isSome) (jump .head) (jump .clear))
  | .head => move .columns .reversed .tail (jump .restore)
  | .tail =>
    pop .columns (fun _ x => x)
      (branch Option.isSome
        (push .moved (fun x => x.getD none)
          (branch (fun x => (x.getD none).isSome) (jump .tail) (jump .head)))
        (jump .restore))
  | .restore => move .moved .columns .restore (jump .round)
  | .clear => pop .columns (fun _ x => x) (branch Option.isSome (jump .clear) (jump .finish))
  | .finish => move .reversed .output .finish halt

def tapes (cols moved rev output : List (Cell A)) : Tape → List (Cell A)
  | .columns => cols
  | .moved => moved
  | .reversed => rev
  | .output => output

def cfg (l : Option Label) (v : Option (Cell A)) (c t r o : List (Cell A)) : Cfg A :=
  ⟨l, v, tapes c t r o⟩

@[simp] private theorem update_columns (c t r o w : List (Cell A)) :
    Function.update (tapes c t r o) Tape.columns w = tapes w t r o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_moved (c t r o w : List (Cell A)) :
    Function.update (tapes c t r o) Tape.moved w = tapes c w r o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_reversed (c t r o w : List (Cell A)) :
    Function.update (tapes c t r o) Tape.reversed w = tapes c t w o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (c t r o w : List (Cell A)) :
    Function.update (tapes c t r o) Tape.output w = tapes c t r w := by
  funext k
  cases k <;> rfl

local macro "transpose_step" : tactic => `(tactic| simp [cfg, program, move, jump, tapes])

def encodeColumn (xs : List A) : List (Cell A) := xs.map some ++ [none]

def encodeCols (xs : List (List A)) : List (Cell A) := xs.flatMap encodeColumn

private theorem finish_runs (r o : List (Cell A)) (v : Option (Cell A)) :
    Runs program (cfg (some .finish) v [] [] r o)
      (cfg none none [] [] [] (r.reverse ++ o)) (r.length + 1) := by
  induction r generalizing o v with
  | nil => exact Runs.one (by transpose_step)
  | cons x r ih =>
    have h : step program (cfg (some .finish) v [] [] (x :: r) o) =
        some (cfg (some .finish) (some x) [] [] r (x :: o)) := by transpose_step
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ((Runs.one h).trans (ih (x :: o) (some x))).weaken (by omega)

private theorem clear_runs (c r o : List (Cell A)) (v : Option (Cell A)) :
    Runs program (cfg (some .clear) v c [] r o)
      (cfg none none [] [] [] (r.reverse ++ o)) (c.length + r.length + 2) := by
  induction c generalizing v with
  | nil =>
    have h : step program (cfg (some .clear) v [] [] r o) =
        some (cfg (some .finish) none [] [] r o) := by transpose_step
    exact ((Runs.one h).trans (finish_runs r o none)).weaken (by simp; omega)
  | cons x c ih =>
    have h : step program (cfg (some .clear) v (x :: c) [] r o) =
        some (cfg (some .clear) (some x) c [] r o) := by transpose_step
    exact ((Runs.one h).trans (ih (some x))).weaken (by simp only [List.length_cons]; omega)

private theorem restore_runs (c t r o : List (Cell A)) (v : Option (Cell A)) :
    Runs program (cfg (some .restore) v c t r o)
      (cfg (some .round) none (t.reverse ++ c) [] r o) (t.length + 1) := by
  induction t generalizing c v with
  | nil => exact Runs.one (by transpose_step)
  | cons x t ih =>
    have h : step program (cfg (some .restore) v c (x :: t) r o) =
        some (cfg (some .restore) (some x) (x :: c) t r o) := by transpose_step
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ((Runs.one h).trans (ih (x :: c) (some x))).weaken (by omega)

private theorem tail_runs (xs : List A) (c t r o : List (Cell A)) (v : Option (Cell A)) :
    Runs program (cfg (some .tail) v (encodeColumn xs ++ c) t r o)
      (cfg (some .head) (some none) c ((encodeColumn xs).reverse ++ t) r o) (xs.length + 1) := by
  induction xs generalizing t v with
  | nil => exact Runs.one (by simp [cfg, program, jump, tapes, encodeColumn])
  | cons x xs ih =>
    have h : step program (cfg (some .tail) v (encodeColumn (x :: xs) ++ c) t r o) =
        some (cfg (some .tail) (some (some x)) (encodeColumn xs ++ c) (some x :: t) r o) := by
      simp [cfg, program, jump, tapes, encodeColumn]
    have hr := (Runs.one h).trans (ih (some x :: t) (some (some x)))
    simpa [encodeColumn, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using hr

private theorem head_runs (xs : List (A × List A)) (t r o : List (Cell A)) (v : Option (Cell A)) :
    Runs program (cfg (some .head) v (encodeCols (xs.map fun x => x.1 :: x.2)) t r o)
      (cfg (some .restore) none [] ((encodeCols (xs.map Prod.snd)).reverse ++ t)
        ((xs.map (some ∘ Prod.fst)).reverse ++ r) o)
      ((encodeCols (xs.map fun x => x.1 :: x.2)).length + 1) := by
  induction xs generalizing t r v with
  | nil => exact Runs.one (by simp [cfg, program, move, jump, tapes, encodeCols])
  | cons x xs ih =>
    rcases x with ⟨x, ys⟩
    let init := encodeCols (xs.map fun x => x.1 :: x.2)
    have hs : step program (cfg (some .head) v (encodeCols ((⟨x, ys⟩ :: xs).map
        fun x => x.1 :: x.2)) t r o) =
        some (cfg (some .tail) (some (some x)) (encodeColumn ys ++ init) t (some x :: r) o) := by
      simp [cfg, program, move, jump, tapes, encodeCols, encodeColumn, init]
    have hr := ((Runs.one hs).trans (tail_runs ys init t (some x :: r) o (some (some x)))).trans
      (ih ((encodeColumn ys).reverse ++ t) (some x :: r) (some none))
    simp only [List.map_cons, encodeCols, List.flatMap_cons, List.reverse_append, List.reverse_cons,
      List.append_assoc, List.singleton_append] at hr ⊢
    apply hr.weaken
    simp [encodeColumn]
    omega

/-- A round with nonempty columns consumes exactly the next row and
restores the remaining columns for the next round. -/
theorem round_runs (xs : List (A × List A)) (r o : List (Cell A)) (v : Option (Cell A))
    (hxs : xs ≠ []) :
    Runs program (cfg (some .round) v (encodeCols (xs.map fun x => x.1 :: x.2)) [] r o)
      (cfg (some .round) none (encodeCols (xs.map Prod.snd)) []
        ((xs.map (some ∘ Prod.fst)).reverse ++ r) o)
      ((encodeCols (xs.map fun x => x.1 :: x.2)).length +
        (encodeCols (xs.map Prod.snd)).length + 3) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have h : step program
        (cfg (some .round) v (encodeCols ((x :: xs).map fun x => x.1 :: x.2)) [] r o) =
        some (cfg (some .head) (some (some x.1)) (encodeCols ((x :: xs).map
          fun x => x.1 :: x.2)) [] r o) := by
      rcases x with ⟨x, ys⟩
      simp [cfg, program, jump, tapes, encodeCols, encodeColumn]
    have h₁ := head_runs (x :: xs) [] r o (some (some x.1))
    simp only [List.append_nil] at h₁
    have h₂ := restore_runs [] (encodeCols ((x :: xs).map Prod.snd)).reverse
      (((x :: xs).map (some ∘ Prod.fst)).reverse ++ r) o none
    simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at h₂
    exact (((Runs.one h).trans h₁).trans h₂).weaken (by omega)

def encodeColsFn {n : Nat} (cols : List (Fin n → A)) : List (Cell A) :=
  encodeCols (cols.map List.ofFn)

@[simp] theorem encodeColsFn_length {n : Nat} (cols : List (Fin n → A)) :
    (encodeColsFn cols).length = cols.length * (n + 1) := by
  induction cols with
  | nil => simp [encodeColsFn, encodeCols]
  | cons c cs ih =>
    simp [encodeColsFn, encodeCols, encodeColumn, Nat.succ_mul] at ih ⊢
    omega

def rowMajor {n : Nat} (cols : List (Fin n → A)) : List A :=
  (List.finRange n).flatMap fun i => cols.map (fun col => col i)

private theorem rowMajor_succ {n : Nat} (cols : List (Fin (n + 1) → A)) :
    rowMajor cols =
      cols.map (fun col => col 0) ++ rowMajor (cols.map (fun col => col ∘ Fin.succ)) := by
  simp [rowMajor, List.finRange_succ, List.flatMap_map, List.map_map, Function.comp_def]

private theorem zero_cols (cols : List (Fin 0 → A)) :
    encodeColsFn cols = List.replicate cols.length none := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    simpa [encodeColsFn, encodeCols, encodeColumn, List.ofFn_zero, List.replicate_succ] using
      congrArg (List.cons (none : Cell A)) ih

def cost : Nat → Nat → Nat
  | 0, k => k + 3
  | n + 1, k => ((2 * n + 3) * k + 3) + (cost n k + k)

theorem cost_le (n k : Nat) : cost n k ≤ (n + 1) * ((2 * n + 4) * (k + 1)) := by
  induction n with
  | zero =>
    simp [cost, Nat.mul_succ]
    omega
  | succ n ih =>
    have hbudget : ((2 * n + 4) * (k + 1)) ≤ ((2 * (n + 1) + 4) * (k + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hcost := ih.trans (Nat.mul_le_mul_left (n + 1) hbudget)
    rw [cost, Nat.succ_mul]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at hcost ⊢
    omega

/-- Convert a rectangular column-major record to row-major order. The
column tape is consumed and the resulting cells have no delimiters. -/
theorem runs {n : Nat} (cols : List (Fin n → A)) (r o : List (Cell A)) (v : Option (Cell A)) :
    Runs program (cfg (some .round) v (encodeColsFn cols) [] r o)
      (cfg none none [] [] [] (r.reverse ++ (rowMajor cols).map some ++ o))
      (cost n cols.length + r.length) := by
  induction n generalizing r v with
  | zero =>
    have h : step program (cfg (some .round) v (encodeColsFn cols) [] r o) =
        some (cfg (some .clear) ((encodeColsFn cols).head?) (encodeColsFn cols) [] r o) := by
      simp [cfg, program, jump, tapes, zero_cols]
      cases cols <;> rfl
    have hr := (Runs.one h).trans (clear_runs (encodeColsFn cols) r o _)
    simp only [rowMajor, List.finRange_zero, List.flatMap_nil, List.map_nil, List.append_nil]
    apply hr.weaken
    simp only [cost, encodeColsFn_length, Nat.zero_add, Nat.mul_one]
    omega
  | succ n ih =>
    by_cases he : cols = []
    · subst cols
      have h : step program (cfg (some .round) v [] [] r o) =
          some (cfg (some .clear) none [] [] r o) := by transpose_step
      have hr := (Runs.one h).trans (clear_runs [] r o none)
      have hc : 3 ≤ cost (n + 1) 0 := by simp [cost]
      simp only [List.length_nil] at hr
      have hb : 1 + (0 + r.length + 2) ≤ cost (n + 1) 0 + r.length := by omega
      have hnil : rowMajor ([] : List (Fin (n + 1) → A)) = [] :=
        List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
      simpa [hnil, encodeColsFn, encodeCols] using hr.weaken hb
    · let heads := cols.map fun f => (f 0, List.ofFn (f ∘ Fin.succ))
      let tails := cols.map fun f => f ∘ Fin.succ
      have ha : heads ≠ [] := by simpa [heads] using he
      have h₁ : heads.map (fun x => x.1 :: x.2) = cols.map List.ofFn := by
        simp [heads, List.map_map, List.ofFn_succ, Function.comp_def]
      have h₂ : heads.map Prod.snd = tails.map List.ofFn := by
        simp [heads, tails, List.map_map, Function.comp_def]
      have h₃ : (heads.map (some ∘ Prod.fst)) = (cols.map (fun f => f 0)).map some := by
        simp [heads, List.map_map, Function.comp_def]
      have hrun := round_runs heads r o v ha
      rw [h₁, h₂, h₃] at hrun
      change Runs program _ (cfg (some .round) none (encodeColsFn tails) []
        (((cols.map (fun f => f 0)).map some).reverse ++ r) o) _ at hrun
      have hrest := ih tails (((cols.map (fun f => f 0)).map some).reverse ++ r) none
      have hall := hrun.trans hrest
      have hsplit := rowMajor_succ cols
      rw [hsplit]
      simp only [List.map_append, List.reverse_append, List.reverse_reverse, List.append_assoc] at hall ⊢
      apply hall.weaken
      change (encodeColsFn cols).length + (encodeColsFn tails).length + 3 +
        (cost n tails.length + (((cols.map (fun f => f 0)).map some).reverse ++ r).length) ≤ _
      simp only [encodeColsFn_length, List.length_append, List.length_reverse, List.length_map, tails, cost]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm n cols.length]
      omega

end Transpose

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

namespace WordMachine

open Control

variable {K σ : Type} [DecidableEq K] {Γ : K → Type}

/-- A canonical configuration contains the encoded word on its designated
stack and empties on all other stacks. -/
def wordStore (key : K) (symbol : Γ key ≃ Bool) (initial : σ) (w : Word) : Store Γ σ :=
  (initial, fun k => if h : k = key then by rw [h]; exact w.map symbol.symm else [])

theorem wordStore_eq_update (key : K) (symbol : Γ key ≃ Bool) (initial : σ) (w : Word) :
    wordStore key symbol initial w =
      (initial, Function.update (fun _ => []) key (w.map symbol.symm)) := by
  unfold wordStore
  congr 1
  funext k
  by_cases hk : k = key
  · subst k
    simp
  · simp [hk]

variable [Fintype K] [Fintype σ]

def machine (p : Procedure Γ σ) (input output : K) [Fintype (Γ input)]
    (initial : σ) : Turing.FinTM2 where
  K := K
  k₀ := input
  k₁ := output
  Γ := Γ
  Λ := p.Label
  main := p.entry
  σ := σ
  initialState := initial
  m := p.code

private theorem start_eq (p : Procedure Γ σ) (input output : K) [Fintype (Γ input)]
    (e : Γ input ≃ Bool) (initial : σ) (w : Word) :
    Turing.initList (machine p input output initial) (w.map e.symm) =
      config (some p.entry) (wordStore input e initial w) := rfl

private theorem stop_eq (p : Procedure Γ σ) (input output : K) [Fintype (Γ input)]
    (e : Γ output ≃ Bool) (initial : σ) (w : Word) :
    Turing.haltList (machine p input output initial) (w.map e.symm) =
      config none (wordStore output e initial w) := rfl

/-- Bundle a checked finite procedure and its input-length bound using the
shared bit-word polynomial-time definition. -/
theorem polyTime_of_runs (p : Procedure Γ σ) (input output : K)
    (finiteAlphabet : ∀ k, Fintype (Γ k)) (initial : σ)
    (inputSymbol : Γ input ≃ Bool) (outputSymbol : Γ output ≃ Bool)
    (f : Word → Word) (time : Polynomial Nat)
    (h : ∀ w, p.Runs (wordStore input inputSymbol initial w)
      (wordStore output outputSymbol initial (f w)) (time.eval w.length)) :
    TimeModelSpec.polyTime id id f := by
  let : Fintype (Γ input) := finiteAlphabet input
  let tm := machine p input output initial
  let witness : Turing.TM2ComputableInPolyTime id id f := {
    tm := tm
    inputAlphabet := inputSymbol
    outputAlphabet := outputSymbol
    time := time
    outputsFun := fun w => by
      change StateTransition.EvalsToInTime (Turing.TM2.step p.code)
        (Turing.initList tm (w.map inputSymbol.symm))
        (some (Turing.haltList tm ((f w).map outputSymbol.symm))) (time.eval w.length)
      rw [start_eq p input output inputSymbol, stop_eq p input output outputSymbol]
      exact Classical.choice (h w)
  }
  exact ⟨witness, ⟨finiteAlphabet⟩⟩

end WordMachine

namespace IdentityBlock

open Control (Runs)
open Turing.TM2 (step stepAux)
open Turing.TM2.Stmt

inductive Stack
  | left | right | moved | mask | offset | matrix
  deriving DecidableEq

inductive Label
  | next | scanRight | backRight | scanLeft | backLeft
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.left, .right, .moved, .mask, .offset, .matrix}, by intro k; cases k <;> simp⟩

instance : Fintype Label :=
  ⟨{.next, .scanRight, .backRight, .scanLeft, .backLeft}, by intro k; cases k <;> simp⟩

variable {A : Type}

abbrev Stmt (A : Type) := Turing.TM2.Stmt (fun _ : Stack => A) Label (Option A)
abbrev Cfg (A : Type) := Turing.TM2.Cfg (fun _ : Stack => A) Label (Option A)

private def move (src dst : Stack) (fallback : A) (q r : Stmt A) : Stmt A :=
  pop src (fun _ a => a) (branch Option.isSome (push dst (fun a => a.getD fallback) q) r)

private def jump (pc : Label) : Stmt A := goto fun _ => pc

/-- Fill the dense identity block for a dimension supplied in unary.
The counters split the coordinates before and after the current diagonal
entry. Each pass restores its counter before the next column is started. -/
def program (zero one separator : A) : Label → Stmt A
  | .next =>
    pop .left (fun _ a => a)
      (branch Option.isSome
        (push .mask (fun _ => one) (push .offset (fun _ => zero)
          (push .matrix (fun _ => separator) (jump .scanRight)))) halt)
  | .scanRight =>
    move .right .moved one (push .matrix (fun _ => zero) (jump .scanRight)) (jump .backRight)
  | .backRight =>
    move .moved .right one (jump .backRight) (push .matrix (fun _ => one) (jump .scanLeft))
  | .scanLeft =>
    move .left .moved one (push .matrix (fun _ => zero) (jump .scanLeft)) (jump .backLeft)
  | .backLeft =>
    move .moved .left one (jump .backLeft) (push .right (fun _ => one) (jump .next))

def tapes (l r tmp mask offset matrix : List A) : Stack → List A
  | .left => l
  | .right => r
  | .moved => tmp
  | .mask => mask
  | .offset => offset
  | .matrix => matrix

def cfg (pc : Option Label) (v : Option A) (l r tmp mask offset matrix : List A) : Cfg A :=
  ⟨pc, v, tapes l r tmp mask offset matrix⟩

@[simp] private theorem update_left (l r t m o a x : List A) :
    Function.update (tapes l r t m o a) Stack.left x = tapes x r t m o a := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_right (l r t m o a x : List A) :
    Function.update (tapes l r t m o a) Stack.right x = tapes l x t m o a := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_moved (l r t m o a x : List A) :
    Function.update (tapes l r t m o a) Stack.moved x = tapes l r x m o a := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_mask (l r t m o a x : List A) :
    Function.update (tapes l r t m o a) Stack.mask x = tapes l r t x o a := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_offset (l r t m o a x : List A) :
    Function.update (tapes l r t m o a) Stack.offset x = tapes l r t m x a := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_matrix (l r t m o a x : List A) :
    Function.update (tapes l r t m o a) Stack.matrix x = tapes l r t m o x := by
  funext k
  cases k <;> rfl

local macro "block_step" : tactic => `(tactic|
  simp [cfg, program, move, jump, tapes])

variable (z o sep : A)

private theorem backRight_runs (t l r m b a : List A) (v : Option A) :
    Runs (program z o sep) (cfg (some .backRight) v l r t m b a)
      (cfg (some .scanLeft) none l (t.reverse ++ r) [] m b (o :: a)) (t.length + 1) := by
  induction t generalizing r v with
  | nil => exact Runs.one (by block_step)
  | cons x t ih =>
    have h : step (program z o sep) (cfg (some .backRight) v l r (x :: t) m b a) =
        some (cfg (some .backRight) (some x) l (x :: r) t m b a) := by block_step
    have h' := (Runs.one h).trans (ih (x :: r) (some x))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact h'.weaken (by omega)

private theorem right_runs (r t l m b a : List A) (v : Option A) :
    Runs (program z o sep) (cfg (some .scanRight) v l r t m b a)
      (cfg (some .scanLeft) none l (t.reverse ++ r) [] m b
        (o :: List.replicate r.length z ++ a)) (2 * r.length + t.length + 2) := by
  induction r generalizing t a v with
  | nil =>
    have h : step (program z o sep) (cfg (some .scanRight) v l [] t m b a) =
        some (cfg (some .backRight) none l [] t m b a) := by block_step
    simpa [Nat.add_comm, Nat.add_left_comm] using (Runs.one h).trans
      (backRight_runs z o sep t l [] m b a none)
  | cons x r ih =>
    have h : step (program z o sep) (cfg (some .scanRight) v l (x :: r) t m b a) =
        some (cfg (some .scanRight) (some x) l r (x :: t) m b (z :: a)) := by block_step
    have hr := (Runs.one h).trans (ih (x :: t) (z :: a) (some x))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] at hr
    simp only [List.length_cons, List.replicate_succ', List.cons_append, List.append_assoc]
    exact hr.weaken (by omega)

private theorem backLeft_runs (t l r m b a : List A) (v : Option A) :
    Runs (program z o sep) (cfg (some .backLeft) v l r t m b a)
      (cfg (some .next) none (t.reverse ++ l) (o :: r) [] m b a) (t.length + 1) := by
  induction t generalizing l v with
  | nil => exact Runs.one (by block_step)
  | cons x t ih =>
    have h : step (program z o sep) (cfg (some .backLeft) v l r (x :: t) m b a) =
        some (cfg (some .backLeft) (some x) (x :: l) r t m b a) := by block_step
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ((Runs.one h).trans (ih (x :: l) (some x))).weaken (by omega)

private theorem left_runs (l t r m b a : List A) (v : Option A) :
    Runs (program z o sep) (cfg (some .scanLeft) v l r t m b a)
      (cfg (some .next) none (t.reverse ++ l) (o :: r) [] m b
        (List.replicate l.length z ++ a)) (2 * l.length + t.length + 2) := by
  induction l generalizing t a v with
  | nil =>
    have h : step (program z o sep) (cfg (some .scanLeft) v [] r t m b a) =
        some (cfg (some .backLeft) none [] r t m b a) := by block_step
    simpa [Nat.add_comm, Nat.add_left_comm] using (Runs.one h).trans
      (backLeft_runs z o sep t [] r m b a none)
  | cons x l ih =>
    have h : step (program z o sep) (cfg (some .scanLeft) v (x :: l) r t m b a) =
        some (cfg (some .scanLeft) (some x) l r (x :: t) m b (z :: a)) := by block_step
    have hr := (Runs.one h).trans (ih (x :: t) (z :: a) (some x))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] at hr
    simp only [List.length_cons, List.replicate_succ', List.cons_append, List.append_assoc]
    exact hr.weaken (by omega)

private def column (i after : Nat) : List A :=
  List.replicate i z ++ o :: (List.replicate after z ++ [sep])

def cells (left right : Nat) : List A :=
  (List.range left).flatMap fun i => column z o sep i (left + right - (i + 1))

private theorem cells_succ (l r : Nat) :
    cells z o sep (l + 1) r = cells z o sep l (r + 1) ++ column z o sep l r := by
  unfold cells
  rw [List.range_succ, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show l + 1 + r = l + (r + 1) by omega, show l + (r + 1) - (l + 1) = r by omega]

private theorem all_runs (l r m b a : List A) (v : Option A) :
    Runs (program z o sep) (cfg (some .next) v l r [] m b a)
      (cfg none none [] (List.replicate l.length o ++ r) []
        (List.replicate l.length o ++ m) (List.replicate l.length z ++ b)
        (cells z o sep l.length r.length ++ a))
      ((2 * (l.length + r.length) + 5) * l.length + 1) := by
  induction l generalizing r m b a v with
  | nil => exact Runs.one (by block_step; rfl)
  | cons x l ih =>
    have h : step (program z o sep) (cfg (some .next) v (x :: l) r [] m b a) =
        some (cfg (some .scanRight) (some x) l r [] (o :: m) (z :: b) (sep :: a)) := by block_step
    have hr := right_runs z o sep r [] l (o :: m) (z :: b) (sep :: a) (some x)
    simp only [List.reverse_nil, List.nil_append] at hr
    have hl := left_runs z o sep l [] r (o :: m) (z :: b)
      (o :: List.replicate r.length z ++ sep :: a) none
    simp only [List.reverse_nil, List.nil_append] at hl
    have hRest := ih (o :: r) (o :: m) (z :: b)
      (List.replicate l.length z ++ (o :: List.replicate r.length z ++ sep :: a)) none
    have hAll := (((Runs.one h).trans hr).trans hl).trans hRest
    simp only [List.length_cons, cells_succ, List.replicate_succ',
      List.append_assoc, List.singleton_append, column] at hAll ⊢
    simp only [List.length_nil, List.cons_append, List.append_assoc] at hAll ⊢
    apply hAll.weaken
    rw [show l.length + 1 + r.length = l.length + (r.length + 1) by omega, Nat.mul_succ]
    omega

theorem runs (d : Nat) :
    Runs (program z o sep) (cfg (some .next) none (List.replicate d o) [] [] [] [] [])
      (cfg none none [] (List.replicate d o) [] (List.replicate d o) (List.replicate d z)
        (cells z o sep d 0)) ((2 * d + 5) * d + 1) := by
  simpa using all_runs z o sep (List.replicate d o) [] [] [] [] none

private theorem column_ofFn (d : Nat) (i : Fin d) :
    column z o sep i.val (d - (i.val + 1)) =
      List.ofFn (fun j : Fin d => if j = i then o else z) ++ [sep] := by
  suffices h : List.replicate i.val z ++ o :: List.replicate (d - (i.val + 1)) z =
      List.ofFn (fun j : Fin d => if j = i then o else z) by
    simp [column, ← h, List.append_assoc]
  have hd : i.val + 1 + (d - (i.val + 1)) = d := by omega
  apply List.ext_getElem
  · simp only [List.length_append, List.length_cons, List.length_replicate, List.length_ofFn]
    omega
  · intro j hj hj'
    simp only [List.getElem_ofFn]
    by_cases hbefore : j < i.val
    · rw [List.getElem_append_left (by simpa using hbefore), List.getElem_replicate,
        ite_eq_right (fun e => hbefore.ne (congrArg Fin.val e))]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hbefore)]
      simp only [List.length_replicate]
      by_cases hdiag : j = i.val
      · simp [hdiag]
      · rw [ite_eq_right (fun e => hdiag (congrArg Fin.val e))]
        obtain ⟨k, hk⟩ : ∃ k, j - i.val = k + 1 := ⟨j - (i.val + 1), by omega⟩
        simp [hk]

theorem cells_ofFn (d : Nat) :
    cells z o sep d 0 = (List.finRange d).flatMap fun i =>
      List.ofFn (fun j : Fin d => if j = i then o else z) ++ [sep] := by
  have hs : List.range d = (List.finRange d).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp
  unfold cells
  simp only [Nat.add_zero, hs, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  exact column_ofFn z o sep d i

open Affine Affine.LiftingQueriesSpec

/-- The initial tape stores the chart's ambient columns in increasing ordinal
order. Each column has every row, including its single diagonal entry. -/
theorem cells_initial {P : PrimeSpace} (p : P.primes) {A : Type}
    (encode : P.Scalar p → A) (sep : A) :
    cells (encode 0) (encode 1) sep (P.dimension p) 0 =
      (List.finRange (P.dimension p)).flatMap fun i =>
        List.ofFn (fun j => encode ((initialDense P).column p i j)) ++ [sep] := by
  rw [cells_ofFn]
  simp only [initialDense, tabulateDense_eq]
  apply List.flatMap_congr
  intro i _
  congr 2
  funext j
  by_cases h : j = i <;> simp [h]

end IdentityBlock

namespace ScalarCells

abbrev PrimeCode := EliminationBlockUpdate.ScalarCells.PrimeCode
abbrev encodeScalar := @EliminationBlockUpdate.ScalarCells.encodeScalar

end ScalarCells

namespace RankOne

def primeCodeOf {m : Nat} {P : PrimeSpace} (hm : 3 ≤ m)
    (p : P.primes) (hp : p.val ∣ m - 1) : ScalarCells.PrimeCode m :=
  ⟨⟨p.val, EliminationBlockSpec.prime_lt hm hp⟩, P.isPrime p.val p.property, hp⟩

end RankOne

namespace PivotScan

/-- Scanning a full ambient mask in ordinal order has the same pivot as
searching just the sorted coordinates retained by the chart. -/
theorem firstLive_eq_sorted {P : PrimeSpace} (free : Finset P.Coordinate)
    (p : P.primes) (g : Fin (P.dimension p) → P.Scalar p) :
    ((List.finRange (P.dimension p)).find? fun j =>
      decide ((⟨p, j⟩ : P.Coordinate) ∈ free) && (g j != 0)) =
    (blockCoordinates P free p).sort.find? (fun j => g j != 0) := by
  let mask (j : Fin (P.dimension p)) := decide ((⟨p, j⟩ : P.Coordinate) ∈ free)
  have hsort : (blockCoordinates P free p).sort = (List.finRange (P.dimension p)).filter mask := by
    apply (Finset.sortedLT_sort (blockCoordinates P free p)).eq_of_mem_iff
    · exact ((List.sortedLT_finRange (P.dimension p)).pairwise.filter _).sortedLT
    · intro j
      simp [mask, blockCoordinates, List.finRange]
  rw [hsort, List.find?_filter]
  rfl

end PivotScan

namespace PullColumns

abbrev encodeColumn := @EliminationBlockUpdate.PullColumns.encodeColumn

end PullColumns

namespace WordEmitter

/-- A mask or status bit is a literal. Residues are bounded by the fixed
template parameter and serialized in unary. -/
abbrev Token (m : Nat) := Bool ⊕ Fin m

def expand {m : Nat} : Token m → Word
  | .inl b => [b]
  | .inr s => unary s.val

def expandTokens {m : Nat} (w : List (Token m)) : Word := w.flatMap expand

@[simp] theorem expandTokens_append {m : Nat} (a b : List (Token m)) :
    expandTokens (a ++ b) = expandTokens a ++ expandTokens b :=
  List.flatMap_append

open Turing.TM2.Stmt

/-- Insert a fixed block in left-to-right order above the previous output.
This builds a finite statement from a block known from the control label. -/
def prepend {K Λ σ : Type} {Γ : K → Type} (k : K) :
    List (Γ k) → Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ Λ σ
  | [], q => q
  | b :: bs, q => prepend k bs (push k (fun _ => b) q)

theorem prepend_stepAux {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (k : K) (w : List (Γ k)) (q : Turing.TM2.Stmt Γ Λ σ) (v : σ)
    (S : (i : K) → List (Γ i)) :
    Turing.TM2.stepAux (prepend k w q) v S =
      Turing.TM2.stepAux q v (Function.update S k (w ++ S k)) := by
  induction w generalizing q with
  | nil => simp [prepend]
  | cons b bs ih =>
    simp only [prepend, ih, Turing.TM2.stepAux, Function.update_self, Function.update_idem]
    rfl

inductive Stack
  | tokens | output
  deriving DecidableEq

instance : Fintype Stack := ⟨{.tokens, .output}, by intro k; cases k <;> simp⟩

inductive Label (m : Nat)
  | next | emit (a : Token m)

instance (m : Nat) : Fintype (Label m) :=
  Fintype.ofEquiv (Option (Token m))
    { toFun := fun a => a.elim .next .emit
      invFun := fun l => match l with
        | .next => none
        | .emit a => some a
      left_inv := by intro a; cases a <;> rfl
      right_inv := by intro l; cases l <;> rfl }

abbrev Alphabet (m : Nat) : Stack → Type
  | .tokens => Token m
  | .output => Bool

abbrev Stmt (m : Nat) := Turing.TM2.Stmt (Alphabet m) (Label m) (Option (Token m))
abbrev Cfg (m : Nat) := Turing.TM2.Cfg (Alphabet m) (Label m) (Option (Token m))

variable {m : Nat}

def program : Label m → Stmt m
  | .next => pop .tokens (fun _ a => a) <|
      branch Option.isSome (goto fun a => .emit (a.getD (.inl false))) halt
  | .emit a => prepend .output (expand a) <|
      load (fun _ => none) (goto fun _ => .next)

def tapes (tokens : List (Token m)) (out : Word) :
    (k : Stack) → List (Alphabet m k)
  | .tokens => tokens
  | .output => out

@[simp] private theorem tapes_tokens (tokens : List (Token m)) (out : Word) :
    tapes tokens out .tokens = tokens := rfl

@[simp] private theorem tapes_output (tokens : List (Token m)) (out : Word) :
    tapes tokens out .output = out := rfl

@[simp] private theorem set_tokens (tokens : List (Token m)) (out : Word)
    (new : List (Token m)) :
    Function.update (tapes tokens out) Stack.tokens new = tapes new out := by
  funext k
  cases k <;> rfl

@[simp] private theorem set_output (tokens : List (Token m)) (out new : Word) :
    Function.update (tapes tokens out) Stack.output new = tapes tokens new := by
  funext k
  cases k <;> rfl

def cfg (l : Option (Label m)) (a : Option (Token m))
    (tokens : List (Token m)) (out : Word) : Cfg m :=
  ⟨l, a, tapes tokens out⟩

private abbrev Runs (a b : Cfg m) (n : Nat) :=
  StateTransition.EvalsToInTime (Turing.TM2.step program) a (some b) n

private def one {a b : Cfg m} (h : Turing.TM2.step program a = some b) :
    Runs a b 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

/-- Consume the stack in the order obtained by pushing each token as it is
produced. Each label emits a fixed block of at most m + 1 tape symbols. -/
theorem runs (rev : List (Token m)) (out : Word) :
    Nonempty (Runs (cfg (some .next) none rev out)
      (cfg none none [] (expandTokens rev.reverse ++ out)) (2 * rev.length + 1)) := by
  induction rev generalizing out with
  | nil =>
    apply Nonempty.intro
    apply one
    simp [cfg, program, Turing.TM2.stepAux, expandTokens]
  | cons a rev ih =>
    let mid := cfg (some (.emit a)) (some a) rev out
    let next := cfg (some .next) none rev (expand a ++ out)
    have hp : Runs (cfg (some .next) none (a :: rev) out) mid 1 :=
      one (by simp [mid, cfg, program, Turing.TM2.stepAux])
    have he : Runs mid next 1 :=
      one (by simp [mid, next, cfg, program, prepend_stepAux, Turing.TM2.stepAux])
    obtain ⟨hr⟩ := ih (expand a ++ out)
    have hpr := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hp he
    have hr := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hpr hr
    simpa [next, List.reverse_cons, expandTokens, ← List.append_assoc,
      Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using Nonempty.intro hr

def machine (m : Nat) : Turing.FinTM2 where
  K := Stack
  k₀ := .tokens
  k₁ := .output
  Γ := Alphabet m
  Λ := Label m
  main := .next
  σ := Option (Token m)
  initialState := none
  m := program

theorem outputs (rev : List (Token m)) :
    Nonempty (Turing.TM2OutputsInTime (machine m) rev
      (some (expandTokens rev.reverse)) (2 * rev.length + 1)) := by
  have hi : Turing.initList (machine m) rev = cfg (some .next) none rev [] := by
    change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  have ho : Turing.haltList (machine m) (expandTokens rev.reverse) =
      cfg none none [] (expandTokens rev.reverse) := by
    change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  change Nonempty (Runs (Turing.initList (machine m) rev)
    (Turing.haltList (machine m) (expandTokens rev.reverse)) (2 * rev.length + 1))
  rw [hi, ho]
  simpa only [List.append_nil] using runs rev []

private def scalarCode {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (p : P.primes)
    (a : P.Scalar p) : Fin m :=
  ⟨a.val, by
    have hv := @ZMod.val_lt p.val (P.scalarNeZero p) a
    have hp := Nat.le_of_dvd (by omega : 0 < m - 1) (allowed p.val p.property)
    omega⟩

private def residue {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (p : P.primes)
    (a : P.Scalar p) : Token m :=
  .inr (scalarCode hm allowed p a)

@[simp] private theorem expand_residue {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (p : P.primes) (a : P.Scalar p) :
    expand (residue hm allowed p a) = unary a.val := rfl

/-- Mask first, then the offset and live columns in ambient row order,
across all blocks in ascending prime order. -/
def chartTokens {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) : List (Token m) :=
  ((MembershipQuerySpec.coordinates P).map fun c => .inl (decide (c ∈ C.free))) ++
    (Finset.univ : Finset P.primes).sort.flatMap fun p =>
      (List.finRange (P.dimension p)).flatMap fun i =>
        residue hm allowed p (C.offset p i) ::
          (blockCoordinates P C.free p).sort.map
            (fun j => residue hm allowed p (C.column p j i))

theorem chartTokens_exact {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) :
    expandTokens (chartTokens hm allowed C) = encodeDenseChart C := by
  simp [chartTokens, expandTokens, expand.eq_1, encodeDenseChart, List.flatMap_map,
    List.flatMap_assoc, ← List.map_eq_flatMap]

theorem chartTokens_length_le {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P)
    (N : Nat) (hN : (encodeSpace P).length ≤ N) :
    (chartTokens hm allowed C).length ≤ N * N + N * (N * (N + 1)) := by
  have hd (p : P.primes) : P.dimension p ≤ N :=
    (dimension_le_encodeSpace P p).trans hN
  have hps := (primeCount_le_encodeSpace P).trans hN
  have hmask : (MembershipQuerySpec.coordinates P).length ≤ N * N := by
    unfold MembershipQuerySpec.coordinates
    apply (length_flatMap_le _ _ N (fun p _ => ?_)).trans (Nat.mul_le_mul_right _ hps)
    rw [List.length_map, List.length_finRange]
    exact hd p
  have hcols (p : P.primes) : (blockCoordinates P C.free p).sort.length ≤ N := by
    rw [Finset.length_sort]
    exact (Finset.card_le_univ _).trans (by simpa using hd p)
  unfold chartTokens
  rw [List.length_append, List.length_map]
  refine Nat.add_le_add hmask ((length_flatMap_le _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ hps))
  intro p _
  apply (length_flatMap_le _ _ (N + 1) (fun i _ => ?_)).trans
  · simpa only [List.length_finRange] using Nat.mul_le_mul_right (N + 1) (hd p)
  · simp only [List.length_cons, List.length_map]
    exact Nat.succ_le_succ (hcols p)

/-- The exact staged result. A failed parse has no status token. A valid
contradiction has a status token and an empty chart indicator. -/
def resultTokens (hm : 3 ≤ m) (r : Option (Input m)) : List (Token m) :=
  match r with
  | none => []
  | some r => .inl true :: (match denseEliminate r.space r.equations with
      | none => [.inl false]
      | some C => .inl true :: chartTokens hm r.allowed C)

theorem resultTokens_exact (hm : 3 ≤ m) (w : Word) :
    expandTokens (resultTokens hm (decode m w)) = runWord m w := by
  cases h : decode m w with
  | none => simp [runWord, h, resultTokens, expandTokens]
  | some r =>
    cases hC : denseEliminate r.space r.equations <;>
      simp [runWord, h, resultTokens, hC, expandTokens, expand.eq_1]
    apply chartTokens_exact

theorem resultTokens_length_le (hm : 3 ≤ m) (w : Word) :
    let N := w.length
    (resultTokens hm (decode m w)).length ≤ 2 + (N * N + N * (N * (N + 1))) := by
  dsimp
  cases h : decode m w with
  | none => simp [resultTokens]
  | some r =>
    have hN : (encodeSpace r.space).length ≤ w.length := by
      rw [← decode_sound h]
      simp only [encodeInput, List.length_append]
      omega
    cases hc : denseEliminate r.space r.equations with
    | none => simp [resultTokens, hc]
    | some C =>
      simp only [resultTokens, hc, List.length_cons]
      have hb := chartTokens_length_le hm r.allowed C w.length hN
      omega

/-- Once tokens have been collected, the serializer reaches the canonical
configuration for the exact result, including when the input was malformed. -/
theorem outputs_result (hm : 3 ≤ m) (w : Word) :
    let ts := resultTokens hm (decode m w)
    Nonempty (Turing.TM2OutputsInTime (machine m) ts.reverse
      (some (runWord m w)) (2 * ts.length + 1)) := by
  dsimp
  simpa [resultTokens_exact hm w] using outputs (resultTokens hm (decode m w)).reverse

noncomputable def emissionTime : Polynomial Nat :=
  2 * (2 + (Polynomial.X * Polynomial.X +
    Polynomial.X * (Polynomial.X * (Polynomial.X + 1)))) + 1

/-- This bounds only the emission phase, from the completed reversed tokens. -/
theorem outputs_result_in_input_time (hm : 3 ≤ m) (w : Word) :
    let ts := resultTokens hm (decode m w)
    Nonempty (Turing.TM2OutputsInTime (machine m) ts.reverse
      (some (runWord m w)) (emissionTime.eval w.length)) := by
  obtain ⟨hr⟩ := outputs_result hm w
  refine ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans ?_⟩⟩
  simpa [emissionTime] using Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (resultTokens_length_le hm w)) 1

namespace Collect

open Turing.TM2.Stmt

inductive Stack
  | mask | used | cells | tokens
  deriving DecidableEq

instance : Fintype Stack := ⟨{.mask, .used, .cells, .tokens}, by intro k; cases k <;> simp⟩

inductive Label
  | mask | maskRestore | row | scan | rowRestore
  deriving DecidableEq

instance : Fintype Label := ⟨{.mask, .maskRestore, .row, .scan, .rowRestore}, by
  intro l; cases l <;> simp⟩

abbrev Alphabet (m : Nat) : Stack → Type
  | .mask | .used => Bool
  | .cells => Fin m
  | .tokens => Token m

private abbrev Registers (m : Nat) := Option Bool × Option (Fin m)
abbrev Stmt (m : Nat) := Turing.TM2.Stmt (Alphabet m) Label (Registers m)
abbrev Cfg (m : Nat) := Turing.TM2.Cfg (Alphabet m) Label (Registers m)

variable {m : Nat}

private def clear (q : Stmt m) : Stmt m := load (fun _ => (none, none)) q
private def go (l : Label) : Stmt m := clear (goto fun _ => l)
private def done : Stmt m := clear halt
private def readBit (k : Stack) (h : Alphabet m k = Bool) (q : Stmt m) : Stmt m :=
  pop k (fun v b => (b.map (cast h), v.2)) q
private def readCell (q : Stmt m) : Stmt m :=
  pop .cells (fun v a => (v.1, a)) q
private def currentBit (v : Registers m) : Bool := v.1.getD false
private def currentCell [NeZero m] (v : Registers m) : Fin m := v.2.getD 0
private def putCell [NeZero m] (q : Stmt m) : Stmt m :=
  push .tokens (fun v => .inr (currentCell v)) q

private def restore (again : Label) (stop : Stmt m) : Stmt m :=
  readBit .used rfl <|
    branch (fun v => v.1.isSome) (push .mask currentBit (go again)) stop

/-- The mask pass and the cell pass are separate so every prime block's
mask can be emitted before any block's cells. Both passes restore the mask. -/
def program [NeZero m] : Label → Stmt m
  | .mask => readBit .mask rfl <|
      branch (fun v => v.1.isSome)
        (push .used currentBit (push .tokens (fun v => .inl (currentBit v)) (go .mask)))
        (go .maskRestore)
  | .maskRestore => restore .maskRestore done
  | .row => readCell <|
      branch (fun v => v.2.isSome) (putCell (go .scan)) done
  | .scan => readBit .mask rfl <|
      branch (fun v => v.1.isSome)
        (push .used currentBit <|
          readCell <| branch (fun v => v.2.isSome)
            (branch currentBit (putCell (go .scan)) (go .scan)) done)
        (go .rowRestore)
  | .rowRestore => restore .rowRestore (go .row)

def tapes (mask used : Word) (cells : List (Fin m)) (tokens : List (Token m)) :
    (k : Stack) → List (Alphabet m k)
  | .mask => mask
  | .used => used
  | .cells => cells
  | .tokens => tokens

private theorem tapes_mask (s u : Word) (cs : List (Fin m)) (ts : List (Token m)) :
    tapes s u cs ts .mask = s := rfl
private theorem tapes_used (s u : Word) (cs : List (Fin m)) (ts : List (Token m)) :
    tapes s u cs ts .used = u := rfl
private theorem tapes_cells (s u : Word) (cs : List (Fin m)) (ts : List (Token m)) :
    tapes s u cs ts .cells = cs := rfl
private theorem tapes_tokens (s u : Word) (cs : List (Fin m)) (ts : List (Token m)) :
    tapes s u cs ts .tokens = ts := rfl

private theorem set_mask (s u v : Word) (cs : List (Fin m)) (ts : List (Token m)) :
    Function.update (tapes s u cs ts) Stack.mask v = tapes v u cs ts := by
  funext k; cases k <;> rfl
private theorem set_used (s u v : Word) (cs : List (Fin m)) (ts : List (Token m)) :
    Function.update (tapes s u cs ts) Stack.used v = tapes s v cs ts := by
  funext k; cases k <;> rfl
private theorem set_cells (s u : Word) (cs v : List (Fin m)) (ts : List (Token m)) :
    Function.update (tapes s u cs ts) Stack.cells v = tapes s u v ts := by
  funext k; cases k <;> rfl
private theorem set_tokens (s u : Word) (cs : List (Fin m)) (ts v : List (Token m)) :
    Function.update (tapes s u cs ts) Stack.tokens v = tapes s u cs v := by
  funext k; cases k <;> rfl

attribute [local simp] tapes_mask tapes_used tapes_cells tapes_tokens
  set_mask set_used set_cells set_tokens

def cfg (l : Option Label) (s u : Word) (cs : List (Fin m)) (ts : List (Token m)) :
    Cfg m :=
  ⟨l, (none, none), tapes s u cs ts⟩

section

variable [NeZero m]

private abbrev Runs (a b : Cfg m) (n : Nat) :=
  Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step program) a (some b) n)

private theorem one {a b : Cfg m} (h : Turing.TM2.step program a = some b) :
    Runs a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg m} {n t : Nat} (h : Runs a b n) (j : Runs b c t) :
    Runs a c (n + t) := by
  obtain ⟨h⟩ := h
  obtain ⟨j⟩ := j
  exact ⟨Nat.add_comm t n ▸ StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h j⟩

private theorem next {a b c : Cfg m} {n : Nat} (h : Turing.TM2.step program a = some b)
    (hr : Runs b c n) : Runs a c (n + 1) :=
  Nat.add_comm 1 n ▸ thenRun (one h) hr

local macro "collect_step" : tactic => 
  `(tactic| simp [cfg, program, restore, readBit, readCell, putCell, currentBit,
    currentCell, go, done, clear, Turing.TM2.stepAux])

private theorem restore_mask_run (s u : Word) (cs : List (Fin m))
    (ts : List (Token m)) :
    Runs (cfg (some .maskRestore) s u cs ts)
      (cfg none (u.reverse ++ s) [] cs ts) (u.length + 1) := by
  induction u generalizing s with
  | nil => apply one; collect_step
  | cons b u ih =>
    have hr := ih (b :: s)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact next (b := cfg (some .maskRestore) (b :: s) u cs ts) (by collect_step) hr

private theorem restore_row_run (s u : Word) (cs : List (Fin m))
    (ts : List (Token m)) :
    Runs (cfg (some .rowRestore) s u cs ts)
      (cfg (some .row) (u.reverse ++ s) [] cs ts) (u.length + 1) := by
  induction u generalizing s with
  | nil => apply one; collect_step
  | cons b u ih =>
    have hr := ih (b :: s)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact next (b := cfg (some .rowRestore) (b :: s) u cs ts) (by collect_step) hr

private theorem mask_pass (s u : Word) (cs : List (Fin m))
    (ts : List (Token m)) :
    Runs (cfg (some .mask) s u cs ts)
      (cfg (some .maskRestore) [] (s.reverse ++ u) cs (s.reverse.map Sum.inl ++ ts))
      (s.length + 1) := by
  induction s generalizing u ts with
  | nil => apply one; collect_step
  | cons b s ih =>
    have hr := ih (b :: u) (Sum.inl b :: ts)
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, List.length_cons]
    exact next (b := cfg (some .mask) s (b :: u) cs (Sum.inl b :: ts)) (by collect_step) hr

theorem mask_runs (s : Word) (cs : List (Fin m)) (ts : List (Token m)) :
    Runs (cfg (some .mask) s [] cs ts)
      (cfg none s [] cs (s.reverse.map Sum.inl ++ ts)) (2 * s.length + 2) := by
  have hp := mask_pass s [] cs ts
  simp only [List.append_nil] at hp
  have hr := restore_mask_run [] s.reverse cs (s.reverse.map Sum.inl ++ ts)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hr
  simpa [Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using thenRun hp hr

/-- Select the live columns while preserving ambient ordinal order. -/
def liveCells : Word → List (Fin m) → List (Token m)
  | b :: bs, x :: xs =>
      if b then .inr x :: liveCells bs xs else liveCells bs xs
  | _, _ => []

private theorem scan_run (s u : Word) (row tail : List (Fin m))
    (h : row.length = s.length) (ts : List (Token m)) :
    Runs (cfg (some .scan) s u (row ++ tail) ts)
      (cfg (some .rowRestore) [] (s.reverse ++ u) tail
        ((liveCells s row).reverse ++ ts)) (s.length + 1) := by
  induction s generalizing u row ts with
  | nil =>
    have hr : row = [] := List.eq_nil_of_length_eq_zero h
    subst row
    apply one
    collect_step; simp [liveCells]
  | cons b s ih =>
    cases row with
    | nil => simp at h
    | cons a row =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases b
      · have hr := ih (false :: u) row h ts
        simp only [liveCells, Bool.false_eq_true, ite_false, List.reverse_cons, List.append_assoc,
          List.singleton_append, List.length_cons]
        exact next (b := cfg (some .scan) s (false :: u) (row ++ tail) ts) (by collect_step) hr
      · have hr := ih (true :: u) row h (Sum.inr a :: ts)
        simp only [liveCells, ite_true, List.reverse_cons, List.append_assoc,
          List.singleton_append, List.length_cons]
        exact next (b := cfg (some .scan) s (true :: u) (row ++ tail) (Sum.inr a :: ts))
          (by collect_step) hr

def encodeCells (rows : List (Fin m × List (Fin m))) : List (Fin m) :=
  rows.flatMap (fun (offset, row) => offset :: row)

def encodeRows (s : Word) (rows : List (Fin m × List (Fin m))) : List (Token m) :=
  rows.flatMap (fun (offset, row) => .inr offset :: liveCells s row)

/-- Traverse each row's contiguous offset and cells. The old mask is restored
after every row, so work in the inner scans is linear in stored cells. -/
theorem rows_runs (s : Word) (rows : List (Fin m × List (Fin m)))
    (h : ∀ row ∈ rows, row.2.length = s.length) (ts : List (Token m)) :
    Runs (cfg (some .row) s [] (encodeCells rows) ts)
      (cfg none s [] [] ((encodeRows s rows).reverse ++ ts))
      (rows.length * (2 * s.length + 3) + 1) := by
  induction rows generalizing ts with
  | nil =>
    simp only [encodeCells, encodeRows, List.flatMap_nil, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_mul, Nat.zero_add]
    apply one
    collect_step
  | cons row rows ih =>
    obtain ⟨offset, row⟩ := row
    let tail := encodeCells rows
    let used := s.reverse
    let withOffset := Sum.inr offset :: ts
    let withRow := (liveCells s row).reverse ++ withOffset
    have hrow : row.length = s.length := h _ List.mem_cons_self
    have htail : ∀ q ∈ rows, q.2.length = s.length :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hi := one (a := cfg (m := m) (some .row) s [] (offset :: (row ++ tail)) ts)
      (b := cfg (some .scan) s [] (row ++ tail) withOffset) (by dsimp [withOffset]; collect_step)
    have hs := scan_run s [] row tail hrow withOffset
    rw [List.append_nil] at hs
    have hr := restore_row_run [] used tail withRow
    simp only [used, List.reverse_reverse, List.append_nil, List.length_reverse] at hr
    have hh := thenRun (thenRun (thenRun hi hs) hr) (ih htail withRow)
    simp only [tail, withOffset, withRow] at hh
    rw [List.length_cons, Nat.succ_mul]
    convert hh using 1
    · simp only [encodeCells, List.flatMap_cons, List.cons_append]
    · simp only [encodeRows, List.flatMap_cons, List.reverse_append, List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · omega

end

private theorem liveCells_map {ι : Type} (xs : List ι) (keep : ι → Bool)
    (value : ι → Fin m) :
    liveCells (xs.map keep) (xs.map value) = (xs.filter keep).map (Sum.inr ∘ value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [liveCells, ih, h]

private theorem filter_ordinals {P : PrimeSpace} (C : DenseChart P) (p : P.primes) :
    ((List.finRange (P.dimension p)).filter fun j =>
      decide ((⟨p, j⟩ : P.Coordinate) ∈ C.free)) = (blockCoordinates P C.free p).sort := by
  let l := (List.finRange (P.dimension p)).filter fun j =>
    decide ((⟨p, j⟩ : P.Coordinate) ∈ C.free)
  have hnd : l.Nodup := (List.nodup_finRange _).filter _
  have hsorted : l.Pairwise (· ≤ ·) := by
    dsimp only [l]
    apply List.Pairwise.filter
    rw [← Fin.sort_univ]
    exact Finset.pairwise_sort _ _
  have heq : l.toFinset = blockCoordinates P C.free p := by
    ext j
    simp [l, blockCoordinates]
  change l = _
  rw [← heq, (List.toFinset_sort _ hnd).mpr hsorted]

/-- Physical row-major block of the current dense chart. -/
def blockRows {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (p : P.primes) :
    List (Fin m × List (Fin m)) :=
  (List.finRange (P.dimension p)).map fun i =>
    (scalarCode hm allowed p (C.offset p i),
      (List.finRange (P.dimension p)).map fun j => scalarCode hm allowed p (C.column p j i))

def blockMask {P : PrimeSpace} (C : DenseChart P) (p : P.primes) : Word :=
  (List.finRange (P.dimension p)).map fun j => decide ((⟨p, j⟩ : P.Coordinate) ∈ C.free)

theorem blockRows_exact {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (p : P.primes) :
    encodeRows (blockMask C p) (blockRows hm allowed C p) =
      (List.finRange (P.dimension p)).flatMap (fun i =>
        residue hm allowed p (C.offset p i) ::
          (blockCoordinates P C.free p).sort.map
            (fun j => residue hm allowed p (C.column p j i))) := by
  simp only [encodeRows, blockRows, List.flatMap_map, blockMask, liveCells_map,
    filter_ordinals, residue]
  rfl

theorem chartTokens_byBlocks {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) :
    chartTokens hm allowed C =
      (Finset.univ : Finset P.primes).sort.flatMap (fun p => (blockMask C p).map Sum.inl) ++
      (Finset.univ : Finset P.primes).sort.flatMap
        (fun p => encodeRows (blockMask C p) (blockRows hm allowed C p)) := by
  rw [chartTokens, MembershipQuerySpec.coordinates, List.map_flatMap]
  congr 1
  · simp only [blockMask, List.map_map]
    rfl
  · apply List.flatMap_congr
    intro p _
    exact (blockRows_exact hm allowed C p).symm

theorem typed_block_runs [NeZero m] {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (p : P.primes)
    (ts : List (Token m)) :
    Runs (cfg (some .row) (blockMask C p) [] (encodeCells (blockRows hm allowed C p)) ts)
      (cfg none (blockMask C p) [] []
        ((encodeRows (blockMask C p) (blockRows hm allowed C p)).reverse ++ ts))
      (P.dimension p * (2 * P.dimension p + 3) + 1) := by
  have h : ∀ row ∈ blockRows hm allowed C p, row.2.length = (blockMask C p).length := by
    intro row hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    simp [blockMask]
  have hr := rows_runs (blockMask C p) (blockRows hm allowed C p) h ts
  simpa only [blockMask, blockRows, List.length_map, List.length_finRange] using hr

end Collect

namespace CollectBlocks

open Control
open TypedCall

inductive Stack (m : Nat)
  | mask (p : Fin m) | cells (p : Fin m) | used | tokens | output
  deriving DecidableEq

instance (m : Nat) : Fintype (Stack m) :=
  Fintype.ofEquiv (Fin m ⊕ (Fin m ⊕ Fin 3)) {
    toFun := fun
      | .inl p => .mask p
      | .inr (.inl p) => .cells p
      | .inr (.inr p) => if p = 0 then .used else if p = 1 then .tokens else .output
    invFun := fun
      | .mask p => .inl p
      | .cells p => .inr (.inl p)
      | .used => .inr (.inr 0)
      | .tokens => .inr (.inr 1)
      | .output => .inr (.inr 2)
    left_inv := by
      intro x
      rcases x with p | p | p
      · rfl
      · rfl
      · fin_cases p <;> rfl
    right_inv := by intro x; cases x <;> rfl }

abbrev Alphabet (m : Nat) : Stack m → Type
  | .mask _ | .used | .output => Bool
  | .cells _ => Fin m
  | .tokens => Token m

abbrev Registers (m : Nat) := (Collect.Registers m × Option (Token m)) × Bool

variable {m : Nat}

abbrev Proc (m : Nat) := Procedure (Alphabet m) (Registers m)

def tapes (mask : Fin m → Word) (cells : Fin m → List (Fin m)) (ts : List (Token m))
    (out : Word) : (k : Stack m) → List (Alphabet m k)
  | .mask p => mask p
  | .cells p => cells p
  | .used => []
  | .tokens => ts
  | .output => out

def store (mask : Fin m → Word) (cells : Fin m → List (Fin m)) (ts : List (Token m))
    (out : Word) : Store (Alphabet m) (Registers m) :=
  ((((none, none), none), false), tapes mask cells ts out)

private def collector (p : Fin m) : Collect.Stack ↪ Stack m where
  toFun
    | .mask => .mask p
    | .used => .used
    | .cells => .cells p
    | .tokens => .tokens
  inj' := by intro i j h; cases i <;> cases j <;> simp_all

private def collectSymbols (p : Fin m) (k : Collect.Stack) :
    Collect.Alphabet m k ≃ Alphabet m (collector p k) := by
  cases k <;> apply Equiv.refl

private def collectRegisters :
    Registers m ≃ Collect.Registers m × (Option (Token m) × Bool) :=
  Equiv.prodAssoc _ _ _

private def emitter (m : Nat) : WordEmitter.Stack ↪ Stack m where
  toFun
    | .tokens => .tokens
    | .output => .output
  inj' := by intro i j h; cases i <;> cases j <;> simp_all

private def emitSymbols (m : Nat) (k : WordEmitter.Stack) :
    WordEmitter.Alphabet m k ≃ Alphabet m (emitter m k) := by
  cases k <;> apply Equiv.refl

private def emitRegisters :
    Registers m ≃ Option (Token m) × (Collect.Registers m × Bool) where
  toFun v := (v.1.2, v.1.1, v.2)
  invFun v := ((v.2.1, v.1), v.2.2)
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl

private theorem sameCfg {K L A B σ τ ρ : Type} {Γ : K → Type} {Δ : L → Type}
    (tape : K ↪ L) (symbol : ∀ k, Γ k ≃ Δ (tape k))
    (regs : τ ≃ σ × ρ) (label : A → B) (ret : Option B)
    {frame : (j : L) → List (Δ j)} {extra : ρ} {small : Turing.TM2.Cfg Γ A σ} {a b : Turing.TM2.Cfg Δ B τ}
    (ha : Matches tape symbol regs label ret frame extra small a)
    (hb : Matches tape symbol regs label ret frame extra small b) :
    a = b := by
  have ht : a.stk = b.stk := by
    funext k
    by_cases hk : ∃ j, tape j = k
    · obtain ⟨j, rfl⟩ := hk
      rw [ha.privateStacks j, hb.privateStacks j]
    · exact (ha.publicStacks k (fun j e => hk ⟨j, e⟩)).trans
        (hb.publicStacks k (fun j e => hk ⟨j, e⟩)).symm
  cases a; cases b
  congr 1
  · exact ha.pc.trans hb.pc.symm
  · exact regs.injective (ha.registers.trans hb.registers.symm)

def emitProc (m : Nat) : Proc m where
  Label := WordEmitter.Label m
  entry := .next
  code a := TypedCall.relocate (emitter m) (emitSymbols m) emitRegisters id none
    (WordEmitter.program a)

theorem emitProc_runs (mask : Fin m → Word) (cells : Fin m → List (Fin m))
    (ts : List (Token m)) (out : Word) :
    (emitProc m).Runs (store mask cells ts out)
      (store mask cells [] (expandTokens ts.reverse ++ out)) (2 * ts.length + 1) := by
  let a := config (some (WordEmitter.Label.next (m := m))) (store mask cells ts out)
  let b := config (none : Option (WordEmitter.Label m))
    (store mask cells [] (expandTokens ts.reverse ++ out))
  let frame := tapes mask cells ts out
  have ha : Matches (emitter m) (emitSymbols m) emitRegisters id none frame
      ((none, none), false) (WordEmitter.cfg (some .next) none ts out) a := by
    refine ⟨rfl, rfl, ?_, fun _ _ => rfl⟩
    intro k
    cases k with
    | tokens => change ts = ts.map id; simp
    | output => change out = out.map id; simp
  have hb : Matches (emitter m) (emitSymbols m) emitRegisters id none frame
      ((none, none), false) (WordEmitter.cfg none none [] (expandTokens ts.reverse ++ out)) b := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro k
      cases k with
      | tokens => rfl
      | output =>
        change expandTokens ts.reverse ++ out = (expandTokens ts.reverse ++ out).map id
        simp
    · intro k hk
      cases k
      · rfl
      · rfl
      · rfl
      · exact (hk .tokens rfl).elim
      · exact (hk .output rfl).elim
  obtain ⟨b', hm, hr⟩ := TypedCall.runs (emitter m) (emitSymbols m) emitRegisters id none
    WordEmitter.program (emitProc m).code (fun _ => rfl) ha (WordEmitter.runs ts out)
  rw [sameCfg (emitter m) (emitSymbols m) emitRegisters id none hm hb] at hr
  exact hr

variable [NeZero m]

def collectProc (p : Fin m) (entry : Collect.Label) : Proc m where
  Label := Collect.Label
  entry := entry
  code a := TypedCall.relocate (collector p) (collectSymbols p) collectRegisters id none
    (Collect.program a)

private theorem collectProc_runs (i : Fin m) (entry : Collect.Label)
    (mask : Fin m → Word) (cells : Fin m → List (Fin m)) (out : Word)
    (s' : Word) (c' : List (Fin m)) (ts ts' : List (Token m)) (n : Nat)
    (h : Control.Runs Collect.program (Collect.cfg (some entry) (mask i) [] (cells i) ts)
      (Collect.cfg none s' [] c' ts') n) :
    (collectProc i entry).Runs (store mask cells ts out)
      (store (Function.update mask i s') (Function.update cells i c') ts' out) n := by
  let a := config (some entry) (store mask cells ts out)
  let b := config (none : Option Collect.Label)
    (store (Function.update mask i s') (Function.update cells i c') ts' out)
  let frame := tapes mask cells ts out
  have ha : Matches (collector i) (collectSymbols i) collectRegisters id none frame
      (none, false) (Collect.cfg (some entry) (mask i) [] (cells i) ts) a := by
    refine ⟨rfl, rfl, ?_, fun _ _ => rfl⟩
    intro k
    cases k with
    | mask => change mask i = (mask i).map id; simp
    | used => rfl
    | cells => change cells i = (cells i).map id; simp
    | tokens => change ts = ts.map id; simp
  have hb : Matches (collector i) (collectSymbols i) collectRegisters id none frame
      (none, false) (Collect.cfg none s' [] c' ts') b := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro k
      cases k with
      | mask => change Function.update mask i s' i = s'.map id; simp
      | used => rfl
      | cells => change Function.update cells i c' i = c'.map id; simp
      | tokens => change ts' = ts'.map id; simp
    · intro k hk
      cases k with
      | mask p =>
        have ne : p ≠ i := fun h => hk .mask (h ▸ rfl)
        simp [b, config, store, tapes, frame, Function.update_of_ne ne]
      | cells p =>
        have ne : p ≠ i := fun h => hk .cells (h ▸ rfl)
        simp [b, config, store, tapes, frame, Function.update_of_ne ne]
      | used => exact (hk .used rfl).elim
      | tokens => exact (hk .tokens rfl).elim
      | output => rfl
  obtain ⟨b', hm, hr⟩ := TypedCall.runs (collector i) (collectSymbols i) collectRegisters id none
    Collect.program (collectProc i entry).code (fun _ => rfl) ha h
  rw [sameCfg (collector i) (collectSymbols i) collectRegisters id none hm hb] at hr
  exact hr

theorem collectMask_runs (i : Fin m) (mask : Fin m → Word) (cells : Fin m → List (Fin m))
    (ts : List (Token m)) (out : Word) :
    (collectProc i .mask).Runs (store mask cells ts out)
      (store mask cells (((mask i).map Sum.inl).reverse ++ ts) out)
      (2 * (mask i).length + 2) := by
  simpa only [Function.update_eq_self, List.map_reverse] using
    collectProc_runs i .mask mask cells out (mask i) (cells i) ts
      ((mask i).reverse.map Sum.inl ++ ts) _ (Collect.mask_runs (mask i) (cells i) ts)

def rowAndClear (i : Fin m) : Proc m :=
  Procedure.seq (collectProc i .row) (StackOps.clear (.mask i))

theorem rowAndClear_runs (i : Fin m) (mask : Fin m → Word) (cells : Fin m → List (Fin m))
    (rows : List (Fin m × List (Fin m))) (h : ∀ r ∈ rows, r.2.length = (mask i).length)
    (hc : cells i = Collect.encodeCells rows) (ts : List (Token m)) (out : Word) :
    (rowAndClear i).Runs (store mask cells ts out)
      (store (Function.update mask i []) (Function.update cells i [])
        ((Collect.encodeRows (mask i) rows).reverse ++ ts) out)
      (rows.length * (2 * (mask i).length + 3) + (mask i).length + 2) := by
  let ts' := (Collect.encodeRows (mask i) rows).reverse ++ ts
  have hrow := Collect.rows_runs (mask i) rows h ts
  rw [← hc] at hrow
  have ha := collectProc_runs i .row mask cells out (mask i) [] ts ts' _ hrow
  simp only [Function.update_eq_self] at ha
  let cell' := Function.update cells i []
  have hb := StackOps.clear_runs (σ := Collect.Registers m × Option (Token m)) (.mask i) ((none, none), none) false
    (tapes mask cell' ts' out)
  have ht : Function.update (tapes mask cell' ts' out) (.mask i) [] =
      tapes (Function.update mask i []) cell' ts' out := by
    funext k
    cases k with
    | mask p =>
      by_cases hp : p = i
      · subst p; simp [tapes]
      · have hp' : Stack.mask p ≠ Stack.mask i := fun e => hp (Stack.mask.inj e)
        simp [Function.update_of_ne hp', Function.update_of_ne hp, tapes]
    | cells p => rfl
    | used => rfl
    | tokens => rfl
    | output => rfl
  rw [ht] at hb
  have hr := Procedure.seq_runs ha hb
  have he : rows.length * (2 * (mask i).length + 3) + 1 + ((mask i).length + 1) =
      rows.length * (2 * (mask i).length + 3) + (mask i).length + 2 := by omega
  simpa only [rowAndClear, tapes, he, store, ts', cell'] using hr


def maskTokens (ps : List (Fin m)) (mask : Fin m → Word) : List (Token m) :=
  ps.flatMap fun i => (mask i).map Sum.inl

abbrev Rows (m : Nat) := List (Fin m × List (Fin m))

def rowTokens (ps : List (Fin m)) (mask : Fin m → Word) (rows : Fin m → Rows m) :
    List (Token m) :=
  ps.flatMap fun i => Collect.encodeRows (mask i) (rows i)

def maskTime (ps : List (Fin m)) (mask : Fin m → Word) : Nat :=
  (ps.map fun i => 2 * (mask i).length + 2).sum

def rowTime (ps : List (Fin m)) (mask : Fin m → Word) (rows : Fin m → Rows m) : Nat :=
  (ps.map fun i => (rows i).length * (2 * (mask i).length + 3) + (mask i).length + 2).sum

private theorem maskChain (ps : List (Fin m)) (mask : Fin m → Word)
    (cells : Fin m → List (Fin m)) (ts : List (Token m)) (out : Word) :
    Procedure.Chain (ps.map fun i => collectProc i .mask)
      (store mask cells ts out) (store mask cells ((maskTokens ps mask).reverse ++ ts) out)
      (maskTime ps mask) := by
  induction ps generalizing ts with
  | nil => exact Procedure.Chain.nil _
  | cons i ps ih =>
    simpa only [List.map_cons, maskTokens, List.flatMap_cons, List.reverse_append,
      List.append_assoc, maskTime, List.sum_cons] using
      Procedure.Chain.cons (collectMask_runs i mask cells ts out)
        (ih (((mask i).map Sum.inl).reverse ++ ts))

private def cleared {A : Type} (ps : List (Fin m)) (f : Fin m → List A) : Fin m → List A :=
  fun i => if i ∈ ps then [] else f i

omit [NeZero m] in
private theorem cleared_nil {A : Type} (f : Fin m → List A) : cleared [] f = f := by
  funext i
  simp [cleared]

omit [NeZero m] in
private theorem cleared_step {A : Type} (i : Fin m) (ps : List (Fin m))
    (f : Fin m → List A) :
    cleared ps (Function.update f i []) = cleared (i :: ps) f := by
  funext p
  by_cases h : p ∈ ps
  · simp [cleared, h]
  · by_cases hi : p = i
    · subst p; simp [cleared]
    · simp [cleared, h, hi]

private theorem rowChain (ps : List (Fin m)) (hn : ps.Nodup)
    (mask : Fin m → Word) (rows : Fin m → Rows m)
    (storedMask : Fin m → Word) (storedCells : Fin m → List (Fin m))
    (hmask : ∀ i ∈ ps, storedMask i = mask i)
    (hcell : ∀ i ∈ ps, storedCells i = Collect.encodeCells (rows i))
    (h : ∀ i ∈ ps, ∀ row ∈ rows i, row.2.length = (mask i).length)
    (ts : List (Token m)) (out : Word) :
    Procedure.Chain (ps.map rowAndClear)
      (store storedMask storedCells ts out)
      (store (cleared ps storedMask) (cleared ps storedCells)
        ((rowTokens ps mask rows).reverse ++ ts) out)
      (rowTime ps mask rows) := by
  induction ps generalizing storedMask storedCells ts with
  | nil =>
    simpa [cleared_nil, rowTokens, rowTime] using
      Procedure.Chain.nil (store storedMask storedCells ts out)
  | cons i ps ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp hn
    have hm := hmask i List.mem_cons_self
    have hc := hcell i List.mem_cons_self
    have ha := rowAndClear_runs i storedMask storedCells (rows i)
      (by simpa only [hm] using h i List.mem_cons_self) hc ts out
    rw [hm] at ha
    have ne : ∀ p ∈ ps, p ≠ i := fun p hp he => hne (he ▸ hp)
    have hb := ih hnd (Function.update storedMask i []) (Function.update storedCells i [])
      (fun p hp => by rw [Function.update_of_ne (ne p hp), hmask p (List.mem_cons_of_mem _ hp)])
      (fun p hp => by rw [Function.update_of_ne (ne p hp), hcell p (List.mem_cons_of_mem _ hp)])
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
      ((Collect.encodeRows (mask i) (rows i)).reverse ++ ts)
    simp only [cleared_step] at hb
    simpa only [List.map_cons, rowTokens, List.flatMap_cons, List.reverse_append, List.append_assoc,
      rowTime, List.sum_cons] using Procedure.Chain.cons ha hb

/-- Visit the fixed prime slots in increasing order twice, first to collect the entire
mask header, then to collect and clear the coefficient blocks. -/
def collectAll (m : Nat) [NeZero m] : Proc m :=
  Procedure.seq (Procedure.sequence ((List.finRange m).map fun i => collectProc i .mask))
    (Procedure.seq (Procedure.sequence ((List.finRange m).map rowAndClear)) (emitProc m))

def dataTokens (mask : Fin m → Word) (rows : Fin m → Rows m) : List (Token m) :=
  maskTokens (List.finRange m) mask ++ rowTokens (List.finRange m) mask rows

def totalTime (mask : Fin m → Word) (rows : Fin m → Rows m) (prefixLength : Nat) : Nat :=
  maskTime (List.finRange m) mask + 1 + (rowTime (List.finRange m) mask rows + 1) +
    (2 * ((dataTokens mask rows).length + prefixLength) + 1)

/-- All private tapes and registers are clear after serializing a chart.
A pre-staged header permits the two success bit tags to be delivered in order. -/
theorem collectAll_runs (mask : Fin m → Word) (rows : Fin m → Rows m)
    (h : ∀ i, ∀ row ∈ rows i, row.2.length = (mask i).length)
    (header : List (Token m)) (out : Word) :
    (collectAll m).Runs (store mask (fun i => Collect.encodeCells (rows i)) header.reverse out)
      (store (fun _ => []) (fun _ => []) [] (expandTokens (header ++ dataTokens mask rows) ++ out))
      (totalTime mask rows header.length) := by
  let ps := List.finRange m
  let ts := (maskTokens ps mask).reverse ++ header.reverse
  let rs := (rowTokens ps mask rows).reverse ++ ts
  let cells := fun i => Collect.encodeCells (rows i)
  have ha := Procedure.sequence_runs (maskChain ps mask cells header.reverse out)
  have hb := Procedure.sequence_runs (rowChain ps (List.nodup_finRange _) mask rows mask cells
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i _ => h i) ts out)
  have hclear {A : Type} (f : Fin m → List A) : cleared ps f = fun _ => [] := by
    funext i
    simp [cleared, ps]
  rw [hclear mask, hclear cells] at hb
  have hc := emitProc_runs (fun _ => []) (fun _ => []) rs out
  have e : rs = (header ++ dataTokens mask rows).reverse := by
    simp [rs, ts, ps, dataTokens, List.reverse_append, List.append_assoc]
  have hr := Procedure.seq_runs ha (Procedure.seq_runs hb hc)
  change (collectAll m).Runs _ _ _ at hr
  rw [e] at hr
  simpa [e, totalTime, ps, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr


private def slotMask {P : PrimeSpace} (C : DenseChart P) (i : Fin m) : Word :=
  if h : i.val ∈ P.primes then Collect.blockMask C ⟨i.val, h⟩ else []

private def slotRows {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (i : Fin m) : Rows m :=
  if h : i.val ∈ P.primes then Collect.blockRows hm allowed C ⟨i.val, h⟩ else []

private def primeSlot {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) : P.primes ↪ Fin m where
  toFun p := ⟨p.val, by
    have h := Nat.le_of_dvd (by omega : 0 < m - 1) (allowed p p.property)
    omega⟩
  inj' := by
    intro p q he
    exact Subtype.ext (congrArg Fin.val he)

omit [NeZero m] in
private theorem primeSlots_order {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) :
    ((List.finRange m).filter fun i => decide (i.val ∈ P.primes)) =
      ((Finset.univ : Finset P.primes).sort.map (primeSlot hm allowed)) := by
  let ps : Finset (Fin m) := Finset.univ.filter fun i => i.val ∈ P.primes
  let l := (List.finRange m).filter fun i => decide (i.val ∈ P.primes)
  have hnd : l.Nodup := (List.nodup_finRange _).filter _
  have hsorted : l.Pairwise (· ≤ ·) :=
    List.Pairwise.filter _ (List.sortedLT_finRange _).sortedLE.pairwise
  have hl : l.toFinset = ps := by
    ext i
    simp [l, ps]
  have he : (Finset.univ : Finset P.primes).map (primeSlot hm allowed) = ps := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, ps, Finset.mem_filter]
    constructor
    · rintro ⟨p, rfl⟩
      exact p.property
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  have hs := Finset.map_sort (primeSlot hm allowed) (Finset.univ : Finset P.primes)
    (· ≤ ·) (· ≤ ·) (by intros; rfl)
  change l = _
  rw [hs, he, ← hl, (List.toFinset_sort _ hnd).mpr hsorted]

private theorem flatMap_skip {A B : Type} (ps : List A) (ok : A → Bool) (f : A → List B)
    (h : ∀ i, ok i = false → f i = []) : (ps.filter ok).flatMap f = ps.flatMap f := by
  induction ps with
  | nil => rfl
  | cons i ps ih =>
    cases hi : ok i with
    | false => simp [hi, h i hi, ih]
    | true => simp [hi, ih]

omit [NeZero m] in
private theorem dataTokens_eq {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) :
    dataTokens (slotMask (m := m) C) (slotRows hm allowed C) = chartTokens hm allowed C := by
  let keep := fun i : Fin m => decide (i.val ∈ P.primes)
  let sm := slotMask (m := m) C
  let sr := slotRows hm allowed C
  let mk := fun i : Fin m => (sm i).map (Sum.inl : Bool → Token m)
  let rk := fun i : Fin m => Collect.encodeRows (sm i) (sr i)
  have hm' : ∀ i, keep i = false → mk i = [] := by
    intro i hi
    have hn : i.val ∉ P.primes := of_decide_eq_false hi
    simp [mk, sm, slotMask, hn]
  have hr' : ∀ i, keep i = false → rk i = [] := by
    intro i hi
    have hn : i.val ∉ P.primes := of_decide_eq_false hi
    simp [rk, sr, slotRows, hn, Collect.encodeRows]
  change (List.finRange m).flatMap mk ++ (List.finRange m).flatMap rk = _
  rw [← flatMap_skip _ keep _ hm', ← flatMap_skip _ keep _ hr']
  change ((List.finRange m).filter (fun i => decide (i.val ∈ P.primes))).flatMap mk ++ _ = _
  rw [primeSlots_order hm allowed, List.flatMap_map, List.flatMap_map,
    Collect.chartTokens_byBlocks]
  congr 1
  · apply List.flatMap_congr
    intro p _
    have hh : (primeSlot hm allowed p).val ∈ P.primes := p.property
    simp only [mk, sm, slotMask, dite_eq_left hh]
    rfl
  · apply List.flatMap_congr
    intro p _
    have hh : (primeSlot hm allowed p).val ∈ P.primes := p.property
    simp only [rk, sm, sr, slotMask, slotRows, dite_eq_left hh]
    rfl

/-- The complete last phase for a populated row-major dense chart. Absent
prime slots contribute no tokens, and present zero-dimensional blocks also
supply empty records. -/
theorem collectChart_runs {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) :
    (collectAll m).Runs
      (store (slotMask C) (fun i => Collect.encodeCells (slotRows hm allowed C i))
        [.inl true, .inl true] [])
      (store (fun _ => []) (fun _ => []) [] (true :: true :: encodeDenseChart C))
      (totalTime (slotMask C) (slotRows hm allowed C) 2) := by
  have h i : ∀ row ∈ slotRows hm allowed C i, row.2.length = (slotMask C i).length := by
    by_cases hp : i.val ∈ P.primes
    · simp only [slotMask, slotRows, dite_eq_left hp, Collect.blockRows]
      intro row hr
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
      simp [Collect.blockMask]
    · simp [slotRows, hp]
  have hr := collectAll_runs (slotMask C) (slotRows hm allowed C) h
    [.inl true, .inl true] []
  rw [dataTokens_eq hm allowed C] at hr
  have hh : expandTokens (.inl true :: .inl true :: chartTokens hm allowed C) =
      true :: true :: encodeDenseChart C := by
    change true :: true :: expandTokens (chartTokens hm allowed C) = _
    rw [chartTokens_exact]
  simpa only [List.cons_append, List.nil_append, List.append_nil, hh, List.reverse_cons,
    List.reverse_nil, List.singleton_append, List.length_cons, List.length_nil] using hr


omit [NeZero m] in
private theorem sumCosts {A : Type} (ps : List A) (cost : A → Nat) (B : Nat)
    (h : ∀ p ∈ ps, cost p ≤ B) : (ps.map cost).sum ≤ ps.length * B := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hp := h p List.mem_cons_self
    have hps := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    omega

/-- A bound in the original input bits for the entire chart output phase.
The number of traversed prime slots is the fixed template parameter. -/
noncomputable def chartOutputTime (m : Nat) : Polynomial Nat :=
  let X := (Polynomial.X : Polynomial Nat)
  Polynomial.C m * (2 * X + 2) + 1 +
    (Polynomial.C m * (X * (2 * X + 3) + X + 2) + 1) + emissionTime

omit [NeZero m] in
theorem totalTime_le {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P)
    (N : Nat) (hN : (encodeSpace P).length ≤ N) :
    totalTime (slotMask C) (slotRows hm allowed C) 2 ≤ (chartOutputTime m).eval N := by
  have hmask (i : Fin m) : (slotMask C i).length ≤ N := by
    by_cases hp : i.val ∈ P.primes
    · simp only [slotMask, dite_eq_left hp, Collect.blockMask, List.length_map, List.length_finRange]
      exact (dimension_le_encodeSpace P ⟨i.val, hp⟩).trans hN
    · simp [slotMask, hp]
  have hrows (i : Fin m) : (slotRows hm allowed C i).length ≤ N := by
    by_cases hp : i.val ∈ P.primes
    · simp only [slotRows, dite_eq_left hp, Collect.blockRows, List.length_map, List.length_finRange]
      exact (dimension_le_encodeSpace P ⟨i.val, hp⟩).trans hN
    · simp [slotRows, hp]
  have ha : maskTime (List.finRange m) (slotMask C) ≤ m * (2 * N + 2) := by
    unfold maskTime
    have hs := sumCosts (List.finRange m)
      (fun i => 2 * (slotMask C i).length + 2) (2 * N + 2)
      (fun i _ => by have := hmask i; omega)
    simpa only [List.length_finRange] using hs
  have hb : rowTime (List.finRange m) (slotMask C) (slotRows hm allowed C) ≤
      m * (N * (2 * N + 3) + N + 2) := by
    unfold rowTime
    have hs := sumCosts (List.finRange m)
      (fun i => (slotRows hm allowed C i).length * (2 * (slotMask C i).length + 3) +
        (slotMask C i).length + 2) (N * (2 * N + 3) + N + 2) (fun i _ => by
        have hi := hmask i
        have hj := Nat.mul_le_mul (hrows i) (by omega :
          2 * (slotMask C i).length + 3 ≤ 2 * N + 3)
        omega)
    simpa only [List.length_finRange] using hs
  have hc : (dataTokens (slotMask C) (slotRows hm allowed C)).length ≤
      N * N + N * (N * (N + 1)) := by
    rw [dataTokens_eq hm allowed C]
    exact chartTokens_length_le hm allowed C N hN
  simp only [totalTime, chartOutputTime, emissionTime, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
  omega

theorem collectChart_result_runs (hm : 3 ≤ m) (r : Input m) (C : DenseChart r.space)
    (hC : denseEliminate r.space r.equations = some C) :
    (collectAll m).Runs
      (store (slotMask C) (fun i => Collect.encodeCells (slotRows hm r.allowed C i))
        [.inl true, .inl true] [])
      (store (fun _ => []) (fun _ => []) [] (encodeResult r.space r.equations))
      ((chartOutputTime m).eval (encodeInput r.space r.equations).length) := by
  have hword := runWord_encode m r.space r.equations r.allowed
  simp only [runWord, decode_encode r, hC] at hword
  have hs : (encodeSpace r.space).length ≤ (encodeInput r.space r.equations).length := by
    simp only [encodeInput, List.length_append]
    omega
  have hr := collectChart_runs hm r.allowed C
  change Control.Runs _ _ _ _ at hr
  rw [← hword]
  exact hr.weaken (totalTime_le hm r.allowed C _ hs)

end CollectBlocks

end WordEmitter

namespace Transpose

open Affine Affine.LiftingQueriesSpec ScalarCells
open Control (Runs)

variable {m : Nat}

private def chartColumns {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (p : P.primes) :
    List (Fin (P.dimension p) → Fin m) :=
  (fun i => encodeScalar (RankOne.primeCodeOf hm p (allowed p.val p.property)) (C.offset p i)) ::
    List.ofFn (fun j i => encodeScalar (RankOne.primeCodeOf hm p (allowed p.val p.property))
      (C.column p j i))

private theorem encodeColsFn_chart {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (p : P.primes) :
    encodeColsFn (chartColumns hm allowed C p) =
      (List.ofFn (C.offset p) :: List.ofFn (fun j => List.ofFn (C.column p j))).flatMap
        (PullColumns.encodeColumn (RankOne.primeCodeOf hm p (allowed p.val p.property))) := by
  let code := RankOne.primeCodeOf hm p (allowed p.val p.property)
  have hcol (v : P.Block p) :
      encodeColumn (List.ofFn (fun i => encodeScalar code (v i))) =
        PullColumns.encodeColumn code (List.ofFn v) := by
    have h₁ : (List.ofFn (fun i => encodeScalar code (v i))).map some =
        List.ofFn (fun i => some (encodeScalar code (v i))) := List.map_ofFn
    have h₂ : (List.ofFn v).map (some ∘ encodeScalar code) =
        List.ofFn (fun i => some (encodeScalar code (v i))) := List.map_ofFn
    exact congrArg (fun xs => xs ++ [none]) (h₁.trans h₂.symm)
  change encodeColsFn (chartColumns hm allowed C p) =
    (List.ofFn (C.offset p) :: List.ofFn (fun j => List.ofFn (C.column p j))).flatMap
      (PullColumns.encodeColumn code)
  simp only [chartColumns, encodeColsFn, List.map_cons, List.map_ofFn, encodeCols, List.flatMap_cons]
  change encodeColumn (List.ofFn (fun i => encodeScalar code (C.offset p i))) ++ _ = _
  rw [hcol]
  congr 1
  rw [List.ofFn_eq_map, List.ofFn_eq_map (f := fun j => List.ofFn (C.column p j))]
  change ((List.finRange (P.dimension p)).map (fun j =>
      List.ofFn fun i => encodeScalar code (C.column p j i))).flatMap encodeColumn =
    ((List.finRange (P.dimension p)).map (fun j => List.ofFn (C.column p j))).flatMap
      (PullColumns.encodeColumn code)
  simp only [List.flatMap_map]
  calc
    _ = (List.finRange (P.dimension p)).flatMap
        (fun j => PullColumns.encodeColumn code (List.ofFn (C.column p j))) :=
      List.flatMap_congr (fun j _ => hcol (C.column p j))
    _ = _ := (List.flatMap_map
      (fun j => List.ofFn (C.column p j))
      (fun xs : List (P.Scalar p) => PullColumns.encodeColumn code xs)
      (List.finRange (P.dimension p))).symm

private theorem rowMajor_chart {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (p : P.primes) :
    rowMajor (chartColumns hm allowed C p) =
      WordEmitter.Collect.encodeCells (WordEmitter.Collect.blockRows hm allowed C p) := by
  simp only [rowMajor, chartColumns, WordEmitter.Collect.encodeCells,
    WordEmitter.Collect.blockRows, List.flatMap_map, List.map_cons, List.map_ofFn]
  apply List.flatMap_congr
  intro i _
  congr 1
  exact List.ofFn_eq_map

/-- Feed the offset-first state used by row elimination to the transpose
machine. Its output consists of the row serializer's cells wrapped in
the present tag of the column work alphabet. -/
theorem chart_runs {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (p : P.primes) :
    let d := P.dimension p
    let code := RankOne.primeCodeOf hm p (allowed p.val p.property)
    let input := (List.ofFn (C.offset p) :: List.ofFn (fun j => List.ofFn (C.column p j))).flatMap
      (PullColumns.encodeColumn code)
    let output := WordEmitter.Collect.encodeCells (WordEmitter.Collect.blockRows hm allowed C p)
    Runs program (cfg (some .round) none input [] [] [])
      (cfg none none [] [] [] (output.map some)) ((d + 1) * ((2 * d + 4) * (d + 2))) := by
  dsimp only
  have hr := runs (chartColumns hm allowed C p) [] [] none
  rw [encodeColsFn_chart, rowMajor_chart] at hr
  simp only [chartColumns, List.length_cons, List.length_ofFn, List.reverse_nil,
    List.nil_append, List.append_nil, List.length_nil, Nat.add_zero] at hr
  exact hr.weaken (cost_le _ _)

end Transpose

/-- The existing codec theorems reduce the assigned property to a canonical
polynomial-time TM2 run for the executable bit function. -/
theorem wordSubroutine_of_time
    (h : ∀ m, 3 ≤ m → TimeModelSpec.polyTime id id (runWord m)) :
    EliminationWordsSpec.WordSubroutine := by
  intro m hm
  exact ⟨runWord m, h m hm, runWord_encode m, runWord_malformed m⟩

namespace Cleanup

open Control
open Turing.TM2.Stmt

variable {K σ : Type} [DecidableEq K] {Γ : K → Type}

abbrev Tapes (Γ : K → Type) := (k : K) → List (Γ k)

private def erased (ks : List K) (s : Tapes Γ) : Tapes Γ :=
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

/-- Clear the work stacks, then write a fixed terminal word and reset the
finite control state. The word is a fixed part of the procedure. -/
def finish (keys : List K) (output : K) (write : Bool → Γ output)
    (initial : σ × Bool) (word : Word) : Procedure Γ (σ × Bool) :=
  Procedure.seq (Procedure.sequence (keys.map StackOps.clear))
    (Procedure.atom (load (fun _ => initial)
      (WordEmitter.prepend output (word.map write) halt)))

theorem finish_runs (keys : List K) (hn : keys.Nodup) (hall : ∀ k, k ∈ keys)
    (output : K) (write : Bool → Γ output) (initial : σ × Bool)
    (word : Word) (v : σ) (b : Bool) (s : Tapes Γ) :
    (finish keys output write initial word).Runs ((v, b), s)
      (initial, Function.update (fun _ => []) output (word.map write)) (time keys s) := by
  have hs : erased keys s = fun _ => [] := by
    funext k
    simp [erased, hall k]
  have hr := Procedure.sequence_runs (clearChain keys hn v b s)
  rw [hs] at hr
  have hw := Procedure.atom_runs
    (Γ := Γ) (σ := σ × Bool)
    (load (fun _ => initial) (WordEmitter.prepend output (word.map write) halt))
    (x := ((v, if keys.isEmpty then b else false), fun _ => []))
    (y := (initial, Function.update (fun _ => []) output (word.map write))) (by
      simp [WordEmitter.prepend_stepAux, config])
  have hz := Procedure.seq_runs hr hw
  convert hz using 1 <;> simp [time, finish, Nat.add_assoc]

/-- The failure flag distinguishes invalid syntax (no word) from a valid
inconsistent system (success tag followed by the false chart tag). -/
def failureWord (contradiction : Bool) : Word := if contradiction then [true, false] else []

theorem failure_runs (keys : List K) (hn : keys.Nodup) (hall : ∀ k, k ∈ keys)
    (output : K) (write : Bool → Γ output) (initial : σ × Bool)
    (contradiction : Bool) (v : σ) (b : Bool) (s : Tapes Γ) :
    (finish keys output write initial (failureWord contradiction)).Runs ((v, b), s)
      (initial, Function.update (fun _ => []) output ((failureWord contradiction).map write))
      (time keys s) :=
  finish_runs keys hn hall output write initial (failureWord contradiction) v b s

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

namespace Control.StackOps

variable {K σ : Type} [DecidableEq K] {Γ : K → Type}

private def swapRegisters (A B : Type) :
    ((σ × Option B) × Option A) ≃ (((σ × Option A) × Option B) × Unit) where
  toFun v := (((v.1.1, v.2), v.1.2), ())
  invFun v := ((v.1.1.1, v.1.2), v.1.1.2)
  left_inv := by intro v; rfl
  right_inv := by intro v; cases v.2; rfl

private def sameSymbol (k : K) : Γ k ≃ Γ ((Function.Embedding.refl K) k) :=
  Equiv.refl _

omit [DecidableEq K] in
private theorem install_refl (s t : (k : K) → List (Γ k)) :
    TypedCall.install (Function.Embedding.refl K) sameSymbol s t = t := by
  funext k
  have h := TypedCall.install_on (Function.Embedding.refl K) sameSymbol s t k
  change TypedCall.install (Function.Embedding.refl K) sameSymbol s t k = (t k).map id at h
  simpa only [List.map_id_fun, id_eq] using h

/-- Transfer through an initially empty temporary stack, preserving the
original order and converting one symbol at a time. -/
def transferForward (i t o : K) (f : Γ i → Γ o) (e : Γ t ≃ Γ o)
    (a : Γ i) (b : Γ t) : Procedure Γ ((σ × Option (Γ t)) × Option (Γ i)) :=
  (transfer i t (e.symm ∘ f) a).seq <|
    TypedCall.procedure (Function.Embedding.refl K) sameSymbol (swapRegisters _ _)
      (transfer t o e b)

theorem transferForward_runs (i t o : K) (hit : i ≠ t) (hio : i ≠ o) (hto : t ≠ o)
    (f : Γ i → Γ o) (e : Γ t ≃ Γ o) (a : Γ i) (b : Γ t)
    (v : σ) (x : Option (Γ t)) (y : Option (Γ i))
    (s : (k : K) → List (Γ k)) (clean : s t = []) :
    (transferForward i t o f e a b).Runs (((v, x), y), s)
      (((v, none), none), Function.update (Function.update s o ((s i).map f ++ s o)) i [])
      (2 * (s i).length + 2) := by
  let mid := Function.update (Function.update s t (((s i).map (e.symm ∘ f)).reverse)) i []
  have ha := transfer_runs i t hit (e.symm ∘ f) a (v, x) y s
  rw [clean, List.append_nil] at ha
  change (transfer i t (e.symm ∘ f) a).Runs _ (((v, x), none), mid) _ at ha
  have hb := transfer_runs t o hto e b (v, (none : Option (Γ i))) x mid
  have hl := TypedCall.procedure_runs (Function.Embedding.refl K) (sameSymbol (Γ := Γ))
    (swapRegisters (σ := σ) (Γ i) (Γ t)) (transfer t o e b) mid () hb
  simp only [install_refl] at hl
  have hm : mid t = ((s i).map (e.symm ∘ f)).reverse := by
    simp [mid, Function.update_of_ne (Ne.symm hit)]
  have ho : mid o = s o := by
    simp [mid, Function.update_of_ne (Ne.symm hio), Function.update_of_ne (Ne.symm hto)]
  have hl' := Procedure.seq_runs ha hl
  change (transferForward i t o f e a b).Runs _ (((v, none), none), _) _ at hl'
  have he : ((mid t).map e).reverse ++ mid o = (s i).map f ++ s o := by
    rw [hm, ho, List.map_reverse, List.reverse_reverse, List.map_map]
    simp [Function.comp_def]
  rw [he] at hl'
  have hh : Function.update (Function.update mid o ((s i).map f ++ s o)) t [] =
      Function.update (Function.update s o ((s i).map f ++ s o)) i [] := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [mid, Function.update_of_ne hit, Function.update_of_ne hio]
    · by_cases ht : k = t
      · subst k
        simp [clean, Function.update_of_ne (Ne.symm hit), Function.update_of_ne hto]
      · by_cases ho' : k = o
        · subst k
          simp [Function.update_of_ne (Ne.symm hto), Function.update_of_ne (Ne.symm hio)]
        · simp [mid, Function.update_of_ne hi, Function.update_of_ne ht, Function.update_of_ne ho']
  rw [hh] at hl'
  rw [hm, List.length_reverse, List.length_map] at hl'
  simpa only [Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl'


/-- Convert cells carrying a present tag into plain scalar cells. The
temporary tape is reusable and the scalar order is preserved. -/
def unpackCells (i t o : K) (source : Γ i ≃ Option (Γ o)) (work : Γ t ≃ Γ o)
    (zero : Γ o) : Procedure Γ ((σ × Option (Γ t)) × Option (Γ i)) :=
  transferForward i t o (fun a => (source a).getD zero) work (source.symm none) (work.symm zero)

theorem unpackCells_runs (i t o : K) (hit : i ≠ t) (hio : i ≠ o) (hto : t ≠ o)
    (source : Γ i ≃ Option (Γ o)) (work : Γ t ≃ Γ o) (zero : Γ o)
    (v : σ) (x : Option (Γ t)) (y : Option (Γ i)) (s : (k : K) → List (Γ k))
    (clean : s t = []) (cells : List (Γ o)) (hs : s i = cells.map (source.symm ∘ some)) :
    (unpackCells i t o source work zero).Runs (((v, x), y), s)
      (((v, none), none), Function.update (Function.update s o (cells ++ s o)) i [])
      (2 * cells.length + 2) := by
  have he : (s i).map (fun a => (source a).getD zero) = cells := by
    rw [hs, List.map_map]
    have hf : (fun a => (source a).getD zero) ∘ (source.symm ∘ some) = id := by
      funext a
      simp [Function.comp_apply]
    rw [hf, List.map_id_fun]
    rfl
  have hr := transferForward_runs i t o hit hio hto (fun a => (source a).getD zero) work
    (source.symm none) (work.symm zero) v x y s clean
  rw [he, hs, List.length_map] at hr
  exact hr

end Control.StackOps

namespace ParserCall

open Control
open EliminationParserSpec (Command)

abbrev Regs := EliminationParser.ParserMachine.Registers
abbrev Stacks := EliminationParser.ParserMachine.Stack
abbrev Alphabet := EliminationParser.ParserMachine.Alphabet
abbrev Tapes (m : Nat) := (k : Stacks m) → List (Alphabet m k)

def procedure (m : Nat) : Procedure (Alphabet m) (Regs m) where
  Label := (EliminationParser.ParserMachine.procedure m).Label
  entry := (EliminationParser.ParserMachine.procedure m).entry
  code := (EliminationParser.ParserMachine.procedure m).code

def parsedTapes {m : Nat} (P : PrimeSpace) (commands : List (Command m)) : Tapes m
  | .inl (.header p) => EliminationParserSpec.encodeHeader P p
  | .inr () => commands
  | _ => []

private theorem accepted_eq {m : Nat} (hm : 3 ≤ m) (P : PrimeSpace)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (rows : List (Equation P))
    {c : (EliminationParser.ParserMachine.routine m).tm.Cfg}
    (h : (EliminationParser.ParserMachine.routine m).Accepted hm P allowed rows c) :
    c = config none
      (EliminationParser.ParserMachine.accepted m,
        parsedTapes P (EliminationParserSpec.encodeCommands m hm allowed rows)) := by
  obtain ⟨hl, hv, hc, hh, he⟩ := h
  rcases c with ⟨l, v, tapes⟩
  change tapes (.inr ()) = (EliminationParserSpec.encodeCommands m hm allowed rows).map id at hc
  change ∀ p, tapes (.inl (.header p)) = (EliminationParserSpec.encodeHeader P p).map id at hh
  change ∀ k : Stacks m, k ≠ .inr () → (∀ p, k ≠ .inl (.header p)) → tapes k = [] at he
  refine Turing.TM2.Cfg.mk.injEq .. |>.mpr ⟨hl, hv, ?_⟩
  funext k
  rcases k with k | ⟨⟩
  · cases k with
    | header p => simpa [parsedTapes] using hh p
    | _ => exact he _ (by simp) (by simp)
  · simpa [parsedTapes] using hc

private theorem rejected_eq {m : Nat}
    {c : (EliminationParser.ParserMachine.routine m).tm.Cfg}
    (h : (EliminationParser.ParserMachine.routine m).Rejected c) :
    c = config none (EliminationParser.ParserMachine.rejected m, fun _ => []) := by
  obtain ⟨hl, hv, he⟩ := h
  rcases c with ⟨l, v, tapes⟩
  exact Turing.TM2.Cfg.mk.injEq .. |>.mpr ⟨hl, hv, funext he⟩

theorem runs (m : Nat) (hm : 3 ≤ m) :
    ∃ time : Polynomial Nat,
      (∀ (P : PrimeSpace) (rows : List (Equation P)) (allowed : ∀ p ∈ P.primes, p ∣ m - 1),
        let w := encodeInput P rows
        (procedure m).Runs
          (EliminationParser.ParserMachine.initial m, EliminationParser.ParserMachine.initialTapes m w)
          (EliminationParser.ParserMachine.accepted m,
            parsedTapes P (EliminationParserSpec.encodeCommands m hm allowed rows))
          (time.eval w.length)) ∧
      (∀ w : Word, ¬ EliminationParserSpec.WellFormed m w →
        (procedure m).Runs
          (EliminationParser.ParserMachine.initial m, EliminationParser.ParserMachine.initialTapes m w)
          (EliminationParser.ParserMachine.rejected m, fun _ => []) (time.eval w.length)) := by
  obtain ⟨time, yes, no⟩ := EliminationParser.ParserMachine.routine_correct m hm
  refine ⟨time, ?_, ?_⟩
  · intro P rows allowed
    obtain ⟨c, hc, hr⟩ := yes P rows allowed
    rw [EliminationParser.ParserMachine.start_eq, accepted_eq hm P allowed rows hc] at hr
    exact hr
  · intro w hw
    obtain ⟨c, hc, hr⟩ := no w hw
    rw [EliminationParser.ParserMachine.start_eq, rejected_eq hc] at hr
    exact hr

end ParserCall

namespace CountedLoop

open Control (Procedure Store config Runs)

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

/-- A prefix of the command loop, ending at its test label. -/
def Prefix (k : K) (observe : σ → Option (Γ k) → σ) (present : σ → Bool)
    (body : Procedure Γ σ) (x y : Store Γ σ) (t : Nat) : Prop :=
  Runs (procedure k observe present body).code (config (some none) x) (config (some none) y) t

theorem Prefix.refl (k : K) (observe : σ → Option (Γ k) → σ) (present : σ → Bool)
    (body : Procedure Γ σ) (x : Store Γ σ) : Prefix k observe present body x x 0 :=
  ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩

theorem Prefix.step {k : K} {observe : σ → Option (Γ k) → σ} {present : σ → Bool}
    {body : Procedure Γ σ} {x y : Store Γ σ} {t : Nat}
    (h : present (advance k observe x).1 = true)
    (hr : body.Runs (advance k observe x) y t) : Prefix k observe present body x y (1 + t) :=
  oneIteration k observe present body h hr

theorem Prefix.trans {k : K} {observe : σ → Option (Γ k) → σ} {present : σ → Bool}
    {body : Procedure Γ σ} {x y z : Store Γ σ} {u v : Nat}
    (h : Prefix k observe present body x y u) (g : Prefix k observe present body y z v) :
    Prefix k observe present body x z (u + v) := Control.Runs.trans h g

theorem Prefix.weaken {k : K} {observe : σ → Option (Γ k) → σ} {present : σ → Bool}
    {body : Procedure Γ σ} {x y : Store Γ σ} {u v : Nat}
    (h : Prefix k observe present body x y u) (huv : u ≤ v) :
    Prefix k observe present body x y v := Control.Runs.weaken h huv

theorem Prefix.finish {k : K} {observe : σ → Option (Γ k) → σ} {present : σ → Bool}
    {body : Procedure Γ σ} {x y : Store Γ σ} {t : Nat}
    (h : Prefix k observe present body x y t)
    (he : present (advance k observe y).1 = false) :
    (procedure k observe present body).Runs x (advance k observe y) (t + 1) :=
  Control.Runs.trans h (stop k observe present body y he)

end CountedLoop

namespace BlockMachine

open EliminationBlockSpec (Block Outcome dot firstPivot update matrixWord residue)
open scoped BigOperators

open private tabulateVector_eq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AffineLiftingQueries

variable {m : Nat} {P : PrimeSpace}

def chartBlock (C : DenseChart P) (p : P.primes) : Block p.val (P.dimension p) :=
  ⟨fun j => decide ((⟨p, j⟩ : P.Coordinate) ∈ C.free), C.offset p, C.column p⟩

def primeSlot (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1) : P.primes ↪ Fin m where
  toFun p := ⟨p.val, EliminationBlockSpec.prime_lt hm (allowed p p.property)⟩
  inj' := fun _ _ h => Subtype.ext (congrArg Fin.val h)

def primeCode (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (p : P.primes) :
    EliminationBlockUpdate.ScalarCells.PrimeCode m :=
  ⟨primeSlot hm allowed p, P.isPrime p.val p.property, allowed p p.property⟩

def encode (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (p : P.primes) :
    P.Scalar p → Fin m :=
  residue hm (P.isPrime p.val p.property) (allowed p p.property)

def slotMask (C : DenseChart P) (i : Fin m) : Word :=
  if h : i.val ∈ P.primes then List.ofFn (chartBlock C ⟨i.val, h⟩).free else []

def slotMatrix (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (i : Fin m) : List (Option (Fin m)) :=
  if h : i.val ∈ P.primes then
    matrixWord (encode hm allowed ⟨i.val, h⟩) (chartBlock C ⟨i.val, h⟩)
  else []

theorem slotMask_at (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (p : P.primes) :
    slotMask C (primeSlot hm allowed p) = List.ofFn (chartBlock C p).free := by
  exact dite_eq_left p.property

theorem slotMatrix_at (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (p : P.primes) :
    slotMatrix hm allowed C (primeSlot hm allowed p) =
      matrixWord (encode hm allowed p) (chartBlock C p) := by
  exact dite_eq_left p.property

def coefficients (p : P.primes) (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) : P.Block p :=
  fun i => f (Pi.single i 1)

def rowOutcome (C : DenseChart P) (p : P.primes) (f : P.Block p →ₗ[P.Scalar p] P.Scalar p)
    (rhs : P.Scalar p) : Outcome p.val (P.dimension p) :=
  update (chartBlock C p) (coefficients p f) rhs

/-- Update exactly one prime slot, including its free-coordinate mask. -/
def replaceBlock (C : DenseChart P) (p : P.primes) (B : Block p.val (P.dimension p)) :
    DenseChart P :=
  ⟨Finset.univ.filter fun q : P.Coordinate =>
      if h : q.1 = p then B.free (h ▸ q.2) = true else q ∈ C.free,
    Function.update C.offset p B.offset, Function.update C.column p B.column⟩

theorem replaceBlock_at (C : DenseChart P) (p : P.primes) (B : Block p.val (P.dimension p)) :
    chartBlock (replaceBlock C p B) p = B := by
  have hfree (j : Fin (P.dimension p)) :
      (chartBlock (replaceBlock C p B) p).free j = B.free j := by
    rw [Bool.eq_iff_iff]
    simp [chartBlock, replaceBlock]
  have hm : (fun j : Fin (P.dimension p) => decide ((⟨p, j⟩ : P.Coordinate) ∈
      (replaceBlock C p B).free)) = B.free := funext hfree
  cases B with
  | mk free offset column =>
    change Block.mk _ (Function.update C.offset p offset p)
      (Function.update C.column p column p) = _
    rw [Function.update_self, Function.update_self, hm]

theorem replaceBlock_off (C : DenseChart P) {p q : P.primes} (hpq : q ≠ p)
    (B : Block p.val (P.dimension p)) : chartBlock (replaceBlock C p B) q = chartBlock C q := by
  have hfree (j : Fin (P.dimension q)) :
      (chartBlock (replaceBlock C p B) q).free j = (chartBlock C q).free j := by
    rw [Bool.eq_iff_iff]
    simp [chartBlock, replaceBlock, hpq]
  have hm : (fun j : Fin (P.dimension q) => decide ((⟨q, j⟩ : P.Coordinate) ∈
      (replaceBlock C p B).free)) = (chartBlock C q).free := funext hfree
  change Block.mk _ (Function.update C.offset p B.offset q)
      (Function.update C.column p B.column q) = _
  rw [Function.update_of_ne hpq, Function.update_of_ne hpq, hm]
  rfl

theorem replaceBlock_self (C : DenseChart P) (p : P.primes) :
    replaceBlock C p (chartBlock C p) = C := by
  apply DenseChart.ext
  · ext q
    by_cases h : q.1 = p
    · rcases q with ⟨q, j⟩
      change q = p at h
      subst q
      simp [replaceBlock, chartBlock]
    · simp [replaceBlock, h]
  · funext q
    by_cases h : q = p
    · subst q
      simp [replaceBlock, chartBlock]
    · exact Function.update_of_ne h _ _
  · funext q
    by_cases h : q = p
    · subst q
      simp [replaceBlock, chartBlock]
    · exact Function.update_of_ne h _ _

theorem rowPivot (C : DenseChart P) (p : P.primes) (a : P.Block p) :
    firstPivot (chartBlock C p) a =
      (blockCoordinates P C.free p).sort.find? (fun j => rowFunctional p a (C.column p j) != 0) := by
  rw [EliminationBlockUpdate.Semantic.firstPivot_eq]
  exact PivotScan.firstLive_eq_sorted C.free p (fun j => rowFunctional p a (C.column p j))

theorem denseStep_linear (C : DenseChart P) (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (nonzero : f ≠ 0) (rhs : P.Scalar p) :
    denseStep (some C) (.linear p f nonzero rhs) =
      if (rowOutcome C p f rhs).inconsistent then none
      else some (replaceBlock C p (rowOutcome C p f rhs).block) := by
  let a := coefficients p f
  let g : Fin (P.dimension p) → P.Scalar p := fun j => rowFunctional p a (C.column p j)
  let r : P.Scalar p := rhs - rowFunctional p a (C.offset p)
  have hpiv := rowPivot C p a
  simp only [denseStep, tabulateVector_eq]
  change (match (blockCoordinates P C.free p).sort.find? (fun j => g j != 0) with
    | none => if r = 0 then some C else none
    | some j => some (densifyPivot C p j g r)) = _
  rw [← hpiv]
  cases h : firstPivot (chartBlock C p) a with
  | none =>
    have hu : rowOutcome C p f rhs = ⟨decide (r ≠ 0), chartBlock C p⟩ :=
      EliminationBlockUpdate.Semantic.update_none _ _ _ h
    rw [hu, replaceBlock_self]
    by_cases hr : r = 0 <;> simp [hr]
  | some j =>
    have hmask (q : Fin (P.dimension p)) :
        EliminationBlockSpec.erase (chartBlock C p).free j q = true ↔
          (⟨p, q⟩ : P.Coordinate) ∈ C.free.erase ⟨p, j⟩ := by
      simp [EliminationBlockSpec.erase, chartBlock, and_comm]
    have hu : (rowOutcome C p f rhs).inconsistent = false := by
      change (update (chartBlock C p) a rhs).inconsistent = false
      simp [update, h]
    simp only [hu, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    apply DenseChart.ext
    · simp only [densifyPivot, tabulateDense_eq, replaceBlock]
      ext x
      rcases x with ⟨q, k⟩
      by_cases he : q = p
      · subst q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte]
        change _ ↔ (update (chartBlock C p) a rhs).block.free k = true
        rw [update, h]
        exact (hmask k).symm
      · have hne : (⟨q, k⟩ : P.Coordinate) ≠ ⟨p, j⟩ := fun hh => he (congrArg Sigma.fst hh)
        simp [he, hne]
    · simp only [densifyPivot, tabulateDense_eq, replaceBlock]
      congr 1
      funext i
      change C.offset p i + (r * (g j)⁻¹) * C.column p j i =
        (update (chartBlock C p) a rhs).block.offset i
      rw [update, h]
      rfl
    · simp only [densifyPivot, tabulateDense_eq, replaceBlock]
      congr 1
      funext k i
      change _ = (update (chartBlock C p) a rhs).block.column k i
      rw [update, h]
      change _ = if EliminationBlockSpec.erase (chartBlock C p).free j k = true
        then C.column p k i - (g k / g j) * C.column p j i else 0
      simp only [hmask]
      split <;> rfl


theorem slotMask_replace (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (p : P.primes) (B : Block p.val (P.dimension p)) :
    slotMask (replaceBlock C p B) =
      Function.update (slotMask C) (primeSlot hm allowed p) (List.ofFn B.free) := by
  funext i
  by_cases hi : i = primeSlot hm allowed p
  · subst i
    rw [slotMask_at, replaceBlock_at, Function.update_self]
  · rw [Function.update_of_ne hi]
    by_cases hp : i.val ∈ P.primes
    · have hq : (⟨i.val, hp⟩ : P.primes) ≠ p := fun he =>
        hi (Fin.ext (congrArg Subtype.val he))
      simp only [slotMask, dite_eq_left hp, replaceBlock_off C hq]
    · simp only [slotMask, dite_eq_right hp]

theorem slotMatrix_replace (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (p : P.primes) (B : Block p.val (P.dimension p)) :
    slotMatrix hm allowed (replaceBlock C p B) =
      Function.update (slotMatrix hm allowed C) (primeSlot hm allowed p)
        (matrixWord (encode hm allowed p) B) := by
  funext i
  by_cases hi : i = primeSlot hm allowed p
  · subst i
    rw [slotMatrix_at, replaceBlock_at, Function.update_self]
  · rw [Function.update_of_ne hi]
    by_cases hp : i.val ∈ P.primes
    · have hq : (⟨i.val, hp⟩ : P.primes) ≠ p := fun he =>
        hi (Fin.ext (congrArg Subtype.val he))
      simp only [slotMatrix, dite_eq_left hp, replaceBlock_off C hq]
    · simp only [slotMatrix, dite_eq_right hp]

theorem slotMask_length_le (C : DenseChart P)
    (N : Nat) (hN : ∀ p : P.primes, P.dimension p ≤ N) (i : Fin m) :
    (slotMask C i).length ≤ N := by
  by_cases hi : i.val ∈ P.primes
  · simpa only [slotMask, dite_eq_left hi, List.length_ofFn] using hN ⟨i.val, hi⟩
  · simp [slotMask, hi]

theorem slotMatrix_length_le (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (N : Nat) (hN : ∀ p : P.primes, P.dimension p ≤ N) (i : Fin m) :
    (slotMatrix hm allowed C i).length ≤ (N + 1)^2 := by
  by_cases hi : i.val ∈ P.primes
  · simp only [slotMatrix, dite_eq_left hi, EliminationBlockUpdate.Semantic.matrixWord_length,
      pow_two]
    exact Nat.mul_le_mul (Nat.succ_le_succ (hN ⟨i.val, hi⟩)) (Nat.succ_le_succ (hN ⟨i.val, hi⟩))
  · simp [slotMatrix, hi]

theorem rowOutcome_inconsistent (C : DenseChart P) (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (rhs : P.Scalar p)
    (bad : (rowOutcome C p f rhs).inconsistent = true) :
    (rowOutcome C p f rhs).block = chartBlock C p := by
  unfold rowOutcome at *
  cases hs : firstPivot (chartBlock C p) (coefficients p f) with
  | none => simp [update, hs]
  | some j => simp [update, hs] at bad

theorem encodeCommand_linear (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (p : P.primes) (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (nonzero : f ≠ 0)
    (rhs : P.Scalar p) :
    EliminationParserSpec.encodeCommand m hm allowed (.linear p f nonzero rhs) =
      .linear (primeSlot hm allowed p) (encode hm allowed p rhs) ::
        ((List.ofFn (encode hm allowed p ∘ coefficients p f)).map
          EliminationParserSpec.Command.coefficient ++ [.endRow]) := by
  simp only [EliminationParserSpec.encodeCommand, List.ofFn_eq_map, List.map_map,
    Function.comp_def]
  rfl

open private complete complete_runs earlyRegs resetLate finalStore
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.EliminationBlockUpdate

abbrev kernel (q : EliminationBlockUpdate.ScalarCells.PrimeCode m) :=
  EliminationBlockUpdate.Assembly.kernel q

/-- Exact finite transition budget of the checked child, at its public endpoint. -/
theorem kernel_runs {d : Nat} (hm : 3 ≤ m)
    (q : EliminationBlockUpdate.ScalarCells.PrimeCode m) (B : Block q.val.val d)
    (a : Fin d → ZMod q.val.val) (rhs : ZMod q.val.val) :
    letI : Fact q.val.val.Prime := ⟨q.property.1⟩
    let repr := residue hm q.property.1 q.property.2
    Nonempty (StateTransition.EvalsToInTime (kernel q).step ((kernel q).input repr B a rhs)
      (some ((kernel q).output repr (update B a rhs))) (100 * (d + 1)^2)) := by
  let : Fact q.val.val.Prime := ⟨q.property.1⟩
  let repr := EliminationBlockUpdate.ScalarCells.encodeScalar q
  have hi : (kernel q).input repr B a rhs =
      EliminationBlockUpdate.Control.config (some (complete q).entry)
        (earlyRegs.symm ((EliminationBlockUpdate.EarlyStage.before q B a rhs).1, resetLate q),
          (EliminationBlockUpdate.EarlyStage.before q B a rhs).2) := by
    change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  have ho : (kernel q).output repr (update B a rhs) =
      EliminationBlockUpdate.Control.config none (finalStore q (update B a rhs)) := by
    change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  dsimp only
  erw [EliminationBlockUpdate.Semantic.residue_eq hm q, hi, ho]
  exact complete_runs q B a rhs

theorem chart_runs (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (p : P.primes) (f : P.Block p →ₗ[P.Scalar p] P.Scalar p)
    (rhs : P.Scalar p) :
    let K := kernel (primeCode hm allowed p)
    let repr := encode hm allowed p
    Nonempty (StateTransition.EvalsToInTime K.step (K.input repr (chartBlock C p) (coefficients p f) rhs)
      (some (K.output repr (rowOutcome C p f rhs))) (100 * (P.dimension p + 1)^2)) := by
  exact kernel_runs hm (primeCode hm allowed p) (chartBlock C p) (coefficients p f) rhs

end BlockMachine


namespace InitChart

open Control
open Turing.TM2 (step stepAux)
open Turing.TM2.Stmt
open Affine

variable {m : Nat}

/-- Each prime slot carries a header, a live-mask, and the identity routine's workspace. -/
inductive Cell
  | header | mask | core (k : IdentityBlock.Stack)
  deriving DecidableEq

instance : Fintype Cell :=
  Fintype.ofEquiv (Option (Option IdentityBlock.Stack)) {
    toFun
      | none => .header
      | some none => .mask
      | some (some k) => .core k
    invFun
      | .header => none
      | .mask => some none
      | .core k => some (some k)
    left_inv := by rintro (_ | (_ | _)) <;> rfl
    right_inv := by intro k; cases k <;> rfl }

abbrev Symbol (m : Nat) : Cell → Type
  | .header | .mask => Bool
  | .core _ => Option (Fin m)

abbrev Stack (m : Nat) := Fin m × Cell
abbrev Alphabet (m : Nat) (k : Stack m) := Symbol m k.2
abbrev Registers (m : Nat) := Option (Option (Fin m)) × Option Bool

instance (k : Stack m) : Fintype (Alphabet m k) := by
  rcases k with ⟨i, k⟩
  cases k <;> exact inferInstance

private inductive Phase
  | openHeader | copy | core (l : IdentityBlock.Label) | delimiter | offset | mask | drain
  deriving DecidableEq

private instance : Fintype Phase :=
  Fintype.ofEquiv (Option (Option (Option (Option (Option (Option IdentityBlock.Label)))))) {
    toFun
      | none => .openHeader
      | some none => .copy
      | some (some none) => .delimiter
      | some (some (some none)) => .offset
      | some (some (some (some none))) => .mask
      | some (some (some (some (some none)))) => .drain
      | some (some (some (some (some (some l))))) => .core l
    invFun
      | .openHeader => none
      | .copy => some none
      | .delimiter => some (some none)
      | .offset => some (some (some none))
      | .mask => some (some (some (some none)))
      | .drain => some (some (some (some (some none))))
      | .core l => some (some (some (some (some (some l)))))
    left_inv := by rintro (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> rfl
    right_inv := by intro l; cases l <;> rfl }

private abbrev LocalStmt (m : Nat) :=
  Turing.TM2.Stmt (Symbol m) Phase (Registers m)

private def coreKey : IdentityBlock.Stack ↪ Cell :=
  ⟨.core, by intro _ _ h; cases h; rfl⟩

private def coreSymbol (k : IdentityBlock.Stack) :
    Option (Fin m) ≃ Symbol m (coreKey k) := Equiv.refl _

private def jump (l : Phase) : LocalStmt m := goto fun _ => l

private def readHeaderBit (q : LocalStmt m) : LocalStmt m :=
  pop .header (fun v x => (v.1, x)) q

private def readCell (k : IdentityBlock.Stack) (q : LocalStmt m) : LocalStmt m :=
  pop (.core k) (fun v x => (x, v.2)) q

private def reset (q : LocalStmt m) : LocalStmt m := load (fun _ => (none, none)) q

private def code (z o : Fin m) : Phase → LocalStmt m
  | .openHeader => readHeaderBit (branch (fun v => v.2.isSome) (jump .copy) halt)
  | .copy =>
    readHeaderBit (branch (fun v => v.2.isSome)
      (push (.core .left) (fun _ => some o) (jump .copy))
      (jump (.core .next)))
  | .core l => TypedCall.relocate coreKey coreSymbol (Equiv.refl _) Phase.core (some .delimiter)
      (IdentityBlock.program (some z) (some o) none l)
  | .delimiter => push (.core .matrix) (fun _ => none) (jump .offset)
  | .offset =>
    readCell .offset (branch (fun v => v.1.isSome)
      (push (.core .matrix) (fun v => v.1.join) (jump .offset)) (jump .mask))
  | .mask =>
    readCell .mask (branch (fun v => v.1.isSome)
      (push .mask (fun _ => true) (jump .mask)) (jump .drain))
  | .drain =>
    readCell .right (branch (fun v => v.1.isSome) (jump .drain) (reset halt))

private def localProc (z o : Fin m) : Procedure (Symbol m) (Registers m) where
  Label := Phase
  entry := .openHeader
  code := code z o

private def frame (header mask : List Bool) (core : IdentityBlock.Stack → List (Option (Fin m))) :
    (k : Cell) → List (Symbol m k)
  | .header => header
  | .mask => mask
  | .core k => core k

private def tapes (h s : List Bool) (l r t a b c : List (Option (Fin m))) :
    (k : Cell) → List (Symbol m k) :=
  frame h s (IdentityBlock.tapes l r t a b c)

private def cfg (pc : Option Phase) (v : Registers m)
    (h s : List Bool) (l r t a b c : List (Option (Fin m))) :
    Turing.TM2.Cfg (Symbol m) Phase (Registers m) :=
  ⟨pc, v, tapes h s l r t a b c⟩
 
@[simp] private theorem tapes_header (h s : List Bool) (l r t a b c : List (Option (Fin m))) :
    tapes h s l r t a b c (.header) = h := rfl

@[simp] private theorem tapes_update_header (h s : List Bool)
    (l r t a b c : List (Option (Fin m))) (xs : List Bool) :
    Function.update (tapes h s l r t a b c) (.header) xs = tapes xs s l r t a b c := by
  funext k
  rcases k with _ | _ | k
  · rfl
  · rfl
  · cases k <;> rfl
 
@[simp] private theorem tapes_mask (h s : List Bool) (l r t a b c : List (Option (Fin m))) :
    tapes h s l r t a b c (.mask) = s := rfl

@[simp] private theorem tapes_update_mask (h s : List Bool)
    (l r t a b c : List (Option (Fin m))) (xs : List Bool) :
    Function.update (tapes h s l r t a b c) (.mask) xs = tapes h xs l r t a b c := by
  funext k
  rcases k with _ | _ | k
  · rfl
  · rfl
  · cases k <;> rfl
 
@[simp] private theorem tapes_left (h s : List Bool) (l r t a b c : List (Option (Fin m))) :
    tapes h s l r t a b c (.core .left) = l := rfl

@[simp] private theorem tapes_update_left (h s : List Bool)
    (l r t a b c : List (Option (Fin m))) (xs : List (Option (Fin m))) :
    Function.update (tapes h s l r t a b c) (.core .left) xs = tapes h s xs r t a b c := by
  funext k
  rcases k with _ | _ | k
  · rfl
  · rfl
  · cases k <;> rfl
 
@[simp] private theorem tapes_right (h s : List Bool) (l r t a b c : List (Option (Fin m))) :
    tapes h s l r t a b c (.core .right) = r := rfl

@[simp] private theorem tapes_update_right (h s : List Bool)
    (l r t a b c : List (Option (Fin m))) (xs : List (Option (Fin m))) :
    Function.update (tapes h s l r t a b c) (.core .right) xs = tapes h s l xs t a b c := by
  funext k
  rcases k with _ | _ | k
  · rfl
  · rfl
  · cases k <;> rfl
 
@[simp] private theorem tapes_maskCore (h s : List Bool) (l r t a b c : List (Option (Fin m))) :
    tapes h s l r t a b c (.core .mask) = a := rfl

@[simp] private theorem tapes_update_maskCore (h s : List Bool)
    (l r t a b c : List (Option (Fin m))) (xs : List (Option (Fin m))) :
    Function.update (tapes h s l r t a b c) (.core .mask) xs = tapes h s l r t xs b c := by
  funext k
  rcases k with _ | _ | k
  · rfl
  · rfl
  · cases k <;> rfl
 
@[simp] private theorem tapes_offset (h s : List Bool) (l r t a b c : List (Option (Fin m))) :
    tapes h s l r t a b c (.core .offset) = b := rfl

@[simp] private theorem tapes_update_offset (h s : List Bool)
    (l r t a b c : List (Option (Fin m))) (xs : List (Option (Fin m))) :
    Function.update (tapes h s l r t a b c) (.core .offset) xs = tapes h s l r t a xs c := by
  funext k
  rcases k with _ | _ | k
  · rfl
  · rfl
  · cases k <;> rfl
 
@[simp] private theorem tapes_matrix (h s : List Bool) (l r t a b c : List (Option (Fin m))) :
    tapes h s l r t a b c (.core .matrix) = c := rfl

@[simp] private theorem tapes_update_matrix (h s : List Bool)
    (l r t a b c : List (Option (Fin m))) (xs : List (Option (Fin m))) :
    Function.update (tapes h s l r t a b c) (.core .matrix) xs = tapes h s l r t a b xs := by
  funext k
  rcases k with _ | _ | k
  · rfl
  · rfl
  · cases k <;> rfl

local macro "init_step" : tactic => `(tactic|
  simp [cfg, code, readHeaderBit, readCell, reset, jump])

private theorem copy_runs (z o : Fin m) (n : Nat) (l : List (Option (Fin m))) (flag : Option Bool) :
    Runs (code z o)
      (cfg (some .copy) (none, flag) (List.replicate n true) [] l [] [] [] [] [])
      (cfg (some (.core .next)) (none, none) [] []
        (List.replicate n (some o) ++ l) [] [] [] [] []) (n + 1) := by
  induction n generalizing l flag with
  | zero => exact Runs.one (by init_step)
  | succ n ih =>
    have hs : step (code z o)
        (cfg (some .copy) (none, flag) (true :: List.replicate n true) [] l [] [] [] [] [])
        = some (cfg (some .copy) (none, some true) (List.replicate n true) []
          (some o :: l) [] [] [] [] []) := by init_step
    have hr := (Runs.one hs).trans (ih (some o :: l) (some true))
    rw [show List.replicate n (some o) ++ some o :: l =
        List.replicate (n + 1) (some o) ++ l by
      rw [List.replicate_succ', List.append_assoc]; rfl] at hr
    simpa only [List.replicate_succ,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hr

private theorem relocate_identity (z o : Fin m) (d : Nat) :
    Runs (code z o)
      (cfg (some (.core .next)) (none, none) [] []
        (List.replicate d (some o)) [] [] [] [] [])
      (cfg (some .delimiter) (none, none) [] []
        [] (List.replicate d (some o)) [] (List.replicate d (some o))
        (List.replicate d (some z)) (IdentityBlock.cells (some z) (some o) none d 0))
      ((2 * d + 5) * d + 1) := by
  let a := IdentityBlock.cfg (some .next) none (List.replicate d (some o)) [] [] [] [] []
  let b := IdentityBlock.cfg none none [] (List.replicate d (some o)) []
      (List.replicate d (some o)) (List.replicate d (some z)) (IdentityBlock.cells (some z) (some o) none d 0)
  let f := frame (m := m) [] [] (fun _ => [])
  let a' := cfg (some (.core .next)) (none, none) [] []
        (List.replicate d (some o)) [] [] [] [] []
  have hs : TypedCall.Matches coreKey coreSymbol (Equiv.refl _) Phase.core
      (some .delimiter) f (none : Option Bool) a a' := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro k
      change a.stk k = (a.stk k).map id
      simp
    · intro k hk
      cases k with
      | header | mask => rfl
      | core k => exact False.elim (hk k rfl)
  obtain ⟨b', hb', hr⟩ := TypedCall.runs coreKey coreSymbol (Equiv.refl _) Phase.core
      (some .delimiter) (IdentityBlock.program (some z) (some o) none) (code z o)
      (fun _ => rfl) hs (IdentityBlock.runs (some z) (some o) none d)
  have hcfg : b' = cfg (some .delimiter) (none, none) [] []
        [] (List.replicate d (some o)) [] (List.replicate d (some o))
        (List.replicate d (some z)) (IdentityBlock.cells (some z) (some o) none d 0) := by
    rcases b' with ⟨pc, v, t⟩
    simp only [cfg, Turing.TM2.Cfg.mk.injEq]
    refine ⟨hb'.pc, hb'.registers, ?_⟩
    funext k
    cases k with
    | header | mask =>
      exact hb'.publicStacks _ (by intro j; simp [coreKey])
    | core k =>
      have hk := hb'.privateStacks k
      change t (.core k) = (b.stk k).map id at hk
      simpa [b, IdentityBlock.cfg, tapes, frame] using hk
  simpa only [hcfg] using hr

private theorem offset_runs (z o : Fin m) (r a c : List (Option (Fin m)))
    (n : Nat) (v : Option (Option (Fin m))) :
    Runs (code z o)
      (cfg (some .offset) (v, none) [] [] [] r [] a (List.replicate n (some z)) c)
      (cfg (some .mask) (none, none) [] [] [] r [] a [] (List.replicate n (some z) ++ c))
      (n + 1) := by
  induction n generalizing c v with
  | zero => exact Runs.one (by init_step)
  | succ n ih =>
    have hs : step (code z o)
        (cfg (some .offset) (v, none) [] [] [] r [] a (some z :: List.replicate n (some z)) c)
        = some (cfg (some .offset) (some (some z), none) [] [] [] r [] a
          (List.replicate n (some z)) (some z :: c)) := by init_step
    have hr := (Runs.one hs).trans (ih (some z :: c) (some (some z)))
    rw [show List.replicate n (some z) ++ some z :: c =
        List.replicate (n + 1) (some z) ++ c by
      rw [List.replicate_succ', List.append_assoc]; rfl] at hr
    simpa only [List.replicate_succ,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hr

private theorem mask_runs (z o : Fin m) (r a c : List (Option (Fin m))) (s : List Bool)
    (v : Option (Option (Fin m))) :
    Runs (code z o) (cfg (some .mask) (v, none) [] s [] r [] a [] c)
      (cfg (some .drain) (none, none) [] (List.replicate a.length true ++ s)
        [] r [] [] [] c) (a.length + 1) := by
  induction a generalizing s v with
  | nil => exact Runs.one (by init_step)
  | cons a as ih =>
    have hs : step (code z o) (cfg (some .mask) (v, none) [] s [] r [] (a :: as) [] c)
        = some (cfg (some .mask) (some a, none) [] (true :: s) [] r [] as [] c) := by init_step
    have hr := (Runs.one hs).trans (ih (true :: s) (some a))
    rw [show List.replicate as.length true ++ true :: s =
        List.replicate (as.length + 1) true ++ s by
      rw [List.replicate_succ', List.append_assoc]; rfl] at hr
    simpa only [List.length_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hr

private theorem drain_runs (z o : Fin m) (r c : List (Option (Fin m))) (s : List Bool)
    (v : Option (Option (Fin m))) :
    Runs (code z o) (cfg (some .drain) (v, none) [] s [] r [] [] [] c)
      (cfg none (none, none) [] s [] [] [] [] [] c) (r.length + 1) := by
  induction r generalizing v with
  | nil => exact Runs.one (by init_step)
  | cons a as ih =>
    have hs : step (code z o) (cfg (some .drain) (v, none) [] s [] (a :: as) [] [] [] c)
        = some (cfg (some .drain) (some a, none) [] s [] as [] [] [] c) := by init_step
    have hr := (Runs.one hs).trans (ih (some a))
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hr

private def localStart (h : Word) : Control.Store (Symbol m) (Registers m) :=
  ((none, none), tapes h [] [] [] [] [] [] [])

private def localOutput (z o : Fin m) : Option Nat → Control.Store (Symbol m) (Registers m)
  | none => localStart []
  | some d => ((none, none), tapes [] (List.replicate d true) [] [] [] [] []
      (List.replicate d (some z) ++ none :: IdentityBlock.cells (some z) (some o) none d 0))

private def localTime (d : Nat) : Nat := (2 * d + 5) * d + 4 * d + 7

private theorem local_absent_runs (z o : Fin m) :
    (localProc z o).Runs (localStart []) (localStart []) 1 := by
  change Runs (code z o)
    (cfg (some .openHeader) (none, none) [] [] [] [] [] [] [] [])
    (cfg none (none, none) [] [] [] [] [] [] [] []) 1
  exact Runs.one (by init_step)

private theorem local_present_runs (z o : Fin m) (d : Nat) :
    (localProc z o).Runs (localStart (false :: List.replicate d true)) (localOutput z o (some d))
      (localTime d) := by
  let cells := IdentityBlock.cells (some z) (some o) none d 0
  let matrix := List.replicate d (some z) ++ none :: cells
  let count := List.replicate d (some o)
  have hpre : step (code z o)
      (cfg (some .openHeader) (none, none) (false :: List.replicate d true) [] [] [] [] [] [] [])
      = some (cfg (some .copy) (none, some false) (List.replicate d true) [] [] [] [] [] [] []) :=
    by init_step
  have hcopy := copy_runs z o d [] (some false)
  rw [List.append_nil] at hcopy
  have hd : step (code z o) (cfg (some .delimiter) (none, none) [] []
      [] count [] count (List.replicate d (some z)) cells) =
      some (cfg (some .offset) (none, none) [] []
      [] count [] count (List.replicate d (some z)) (none :: cells)) := by init_step
  have hmask := mask_runs z o count count matrix [] none
  have hdr := drain_runs z o count matrix (List.replicate d true) none
  simp only [count, List.length_replicate, List.append_nil] at hmask hdr
  have hr := (((((Runs.one hpre).trans hcopy).trans (relocate_identity z o d)).trans
    (Runs.one hd)).trans (offset_runs z o count count (none :: cells) d none)).trans
    (hmask.trans hdr)
  exact hr.weaken (by unfold localTime; omega)

private def zero (hm : 3 ≤ m) : Fin m := ⟨0, by omega⟩
private def one (hm : 3 ≤ m) : Fin m := ⟨1, by omega⟩

private def slotKey (p : Fin m) : Cell ↪ Stack m where
  toFun k := (p, k)
  inj' := fun _ _ h => congrArg Prod.snd h

private def slotSymbol (p : Fin m) (k : Cell) :
    Symbol m k ≃ Alphabet m (slotKey p k) := Equiv.refl _

private def slotRegs : Registers m ≃ Registers m × Unit where
  toFun v := (v, ())
  invFun v := v.1
  left_inv := by intro _; rfl
  right_inv := by intro v; cases v.2; rfl

private def slotProc (hm : 3 ≤ m) (p : Fin m) : Procedure (Alphabet m) (Registers m) :=
  TypedCall.procedure (slotKey p) (slotSymbol p) slotRegs (localProc (zero hm) (one hm))

def program (hm : 3 ≤ m) : Procedure (Alphabet m) (Registers m) :=
  Procedure.sequence ((List.finRange m).map (slotProc hm))

private def dimensionWord : Option Nat → Word
  | none => []
  | some d => false :: List.replicate d true

private def slots (hm : 3 ≤ m) (dim : Fin m → Option Nat) (finished : Fin m → Prop)
    [DecidablePred finished] : Store (Alphabet m) (Registers m) :=
  ((none, none), fun (i, k) =>
    if finished i then (localOutput (zero hm) (one hm) (dim i)).2 k
    else (localStart (dimensionWord (dim i))).2 k)

private theorem run_slot (hm : 3 ≤ m) (dim : Fin m → Option Nat) (done : List (Fin m))
    (p : Fin m) (hp : p ∉ done) (N : Nat) (hN : (dim p).getD 0 ≤ N) :
    (slotProc hm p).Runs (slots hm dim (· ∈ done)) (slots hm dim (· ∈ p :: done))
      (localTime N) := by
  let s := slots hm dim (· ∈ done)
  let t := slots hm dim (· ∈ p :: done)
  let a := localStart (m := m) (dimensionWord (dim p))
  let b := localOutput (zero hm) (one hm) (dim p)
  have hmono : localTime ((dim p).getD 0) ≤ localTime N := by
    unfold localTime
    gcongr
  have hlocal₀ : (localProc (zero hm) (one hm)).Runs a b (localTime ((dim p).getD 0)) := by
    cases hd : dim p with
    | none =>
      have h := local_absent_runs (zero hm) (one hm)
      simp only [a, b, hd, dimensionWord, localOutput, Option.getD_none]
      exact h.weaken (by decide)
    | some d =>
      simpa [a, b, hd, dimensionWord] using local_present_runs (zero hm) (one hm) d
  have hlocal : (localProc (zero hm) (one hm)).Runs a b (localTime N) :=
    Control.Runs.weaken hlocal₀ hmono
  have hr := TypedCall.procedure_runs (slotKey p) (slotSymbol p) (slotRegs (m := m))
    (localProc (zero hm) (one hm)) s.2 () hlocal
  have ha : TypedCall.install (slotKey p) (slotSymbol p) s.2 a.2 = s.2 := by
    apply TypedCall.install_same
    intro k
    change (if p ∈ done then b.2 k else a.2 k) = List.map id (a.2 k)
    simp [hp]
  have hb : TypedCall.install (slotKey p) (slotSymbol p) s.2 b.2 = t.2 := by
    funext k
    obtain ⟨i, k⟩ := k
    by_cases hi : i = p
    · subst i
      change TypedCall.install (slotKey p) (slotSymbol p) s.2 b.2 (slotKey p k) = _
      rw [TypedCall.install_on]
      change List.map id (b.2 k) = (if p ∈ p :: done then b.2 k else a.2 k)
      simp
    · rw [TypedCall.install_off _ _ _ _ (fun j h => hi ((congrArg Prod.fst h).symm))]
      simp [s, t, slots, hi]
  rw [ha, hb] at hr
  have hregs : b.1 = (none, none) := by unfold b; cases dim p <;> rfl
  rw [hregs] at hr
  exact hr

private theorem all_runs (hm : 3 ≤ m) (dim : Fin m → Option Nat) (N : Nat)
    (hN : ∀ p, (dim p).getD 0 ≤ N) (ps done : List (Fin m))
    (hdisjoint : ∀ p ∈ ps, p ∉ done) (hn : ps.Nodup) :
    Procedure.Chain (ps.map (slotProc hm)) (slots hm dim (· ∈ done))
      (slots hm dim (· ∈ ps.reverse ++ done)) (localTime N * ps.length) := by
  induction ps generalizing done with
  | nil => simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero, List.map_nil]
           exact .nil _
  | cons p ps ih =>
    obtain ⟨hp, hp'⟩ := List.nodup_cons.mp hn
    have hr := run_slot hm dim done p (hdisjoint p (by simp)) N (hN p)
    have htail := ih (p :: done) (by
      intro q hq
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hp (h ▸ hq), hdisjoint q (by simp [hq])⟩) hp'
    have hc := Procedure.Chain.cons hr htail
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      List.map_cons, Nat.mul_succ, Nat.add_comm] using hc

def start (P : PrimeSpace) (m : Nat) : Store (Alphabet m) (Registers m) :=
  ((none, none), fun (p, k) => match k with
    | .header => EliminationParserSpec.encodeHeader P p
    | .mask | .core _ => [])

def chartBlock {P : PrimeSpace} (C : DenseChart P) (p : P.primes) :
    EliminationBlockSpec.Block p.val (P.dimension p) :=
  ⟨fun j => decide ((⟨p, j⟩ : P.Coordinate) ∈ C.free), C.offset p, C.column p⟩

def chartSlot {P : PrimeSpace} (hm : 3 ≤ m) (C : DenseChart P)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (i : Fin m) :
    (k : Cell) → List (Symbol m k) :=
  fun k => if hp : i.val ∈ P.primes then
    let p : P.primes := ⟨i.val, hp⟩
    let scalar := EliminationBlockSpec.residue hm (P.isPrime p.val p.property)
      (allowed p.val p.property)
    match k with
    | .mask => List.ofFn (chartBlock C p).free
    | .core .matrix => EliminationBlockSpec.matrixWord scalar (chartBlock C p)
    | .header | .core _ => []
  else []

def output (hm : 3 ≤ m) (P : PrimeSpace) (allowed : ∀ p ∈ P.primes, p ∣ m - 1) :
    Store (Alphabet m) (Registers m) :=
  ((none, none), fun (i, k) => chartSlot hm (initialDense P) allowed i k)

private def dimensions (P : PrimeSpace) (m : Nat) (i : Fin m) : Option Nat :=
  if hp : i.val ∈ P.primes then some (P.dimension ⟨i.val, hp⟩) else none

private theorem slot_start (hm : 3 ≤ m) (P : PrimeSpace) :
    slots hm (dimensions P m) (· ∈ ([] : List (Fin m))) = start P m := by
  apply Prod.ext
  · rfl
  funext j
  obtain ⟨i, k⟩ := j
  cases k with
  | header => by_cases hp : i.val ∈ P.primes <;>
      simp [slots, localStart, tapes, frame, dimensions, dimensionWord, start,
        EliminationParserSpec.encodeHeader, hp]
  | mask => rfl
  | core k => cases k <;> rfl

private theorem mask_initial {P : PrimeSpace} (p : P.primes) :
    List.ofFn (chartBlock (initialDense P) p).free = List.replicate (P.dimension p) true := by
  simp [chartBlock, initialDense, tabulateDense_eq, List.ofFn_const]

private theorem matrix_initial {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (p : P.primes) :
    EliminationBlockSpec.matrixWord
        (EliminationBlockSpec.residue hm (P.isPrime p.val p.property) (allowed p.val p.property))
        (chartBlock (initialDense P) p) =
      List.replicate (P.dimension p) (some (zero hm)) ++
        none :: IdentityBlock.cells (some (zero hm)) (some (one hm)) none (P.dimension p) 0 := by
  let encode := EliminationBlockSpec.residue hm (P.isPrime p.val p.property) (allowed p.val p.property)
  have hz : encode 0 = zero hm := Fin.ext ZMod.val_zero
  have ho : encode 1 = one hm := Fin.ext (ZMod.val_one'' (P.isPrime p.val p.property).ne_one)
  have hc := IdentityBlock.cells_initial p (fun x => some (encode x)) (none : Option (Fin m))
  simp only [hz, ho] at hc
  change EliminationBlockSpec.matrixWord encode (chartBlock (initialDense P) p) = _
  rw [hc]
  unfold EliminationBlockSpec.matrixWord EliminationBlockSpec.columnWord
  change (List.ofFn (fun i => some (encode ((initialDense P).offset p i))) ++ [none]) ++
      (List.ofFn ((initialDense P).column p)).flatMap _ = _
  have hbase : (initialDense P).offset p = 0 := by simp [initialDense, tabulateDense_eq]
  rw [hbase, List.ofFn_eq_map (f := (initialDense P).column p)]
  simp [List.flatMap_map, List.ofFn_const, hz, List.append_assoc]

private theorem slot_output (hm : 3 ≤ m) (P : PrimeSpace) (allowed : ∀ p ∈ P.primes, p ∣ m - 1) :
    slots hm (dimensions P m) (· ∈ (List.finRange m).reverse ++ []) = output hm P allowed := by
  apply Prod.ext
  · rfl
  funext j
  obtain ⟨i, k⟩ := j
  have hi : i ∈ (List.finRange m).reverse ++ [] := by simp
  simp only [slots, output, hi, ite_true]
  by_cases hp : i.val ∈ P.primes
  · simp only [dimensions, hp, dite_eq_left, chartSlot, localOutput]
    cases k with
    | header => rfl
    | mask => exact (mask_initial ⟨i.val, hp⟩).symm
    | core k =>
      cases k <;> try rfl
      exact (matrix_initial hm allowed ⟨i.val, hp⟩).symm
  · cases k with
    | header | mask =>
      simp [dimensions, hp, chartSlot, localOutput, localStart, tapes, frame]
    | core k =>
      cases k <;> simp [dimensions, hp, chartSlot, localOutput, localStart, tapes, frame,
        IdentityBlock.tapes]

/-- Initialize each fixed-prime slot in time polynomial in a common bound on
the dimensions. A present zero-dimensional block keeps its empty offset column. -/
theorem runs (hm : 3 ≤ m) (P : PrimeSpace) (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (N : Nat)
    (hN : ∀ p : P.primes, P.dimension p ≤ N) :
    (program hm).Runs (start P m) (output hm P allowed)
      (((2 * N + 5) * N + 4 * N + 7) * m + 1) := by
  have hs := all_runs hm (dimensions P m) N (by
    intro i
    by_cases h : i.val ∈ P.primes
    · simpa [dimensions, h] using hN ⟨i.val, h⟩
    · simp [dimensions, h]) (List.finRange m) [] (by simp) (List.nodup_finRange m)
  rw [slot_start, slot_output hm P allowed, List.length_finRange] at hs
  exact Procedure.sequence_runs hs


/-- Every stored block has one offset vector and the original number of columns. -/
theorem chartSlot_size {P : PrimeSpace} (hm : 3 ≤ m) (C : DenseChart P)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (N : Nat)
    (hN : ∀ p : P.primes, P.dimension p ≤ N) (i : Fin m) (k : Cell) :
    (chartSlot hm C allowed i k).length ≤ (N + 1) * (N + 1) := by
  by_cases hi : i.val ∈ P.primes
  · let p : P.primes := ⟨i.val, hi⟩
    have hn := hN p
    cases k with
    | header => simp [chartSlot, hi]
    | mask =>
      simp only [chartSlot, hi, dite_eq_left, List.length_ofFn]
      change P.dimension ⟨i.val, hi⟩ ≤ (N + 1) * (N + 1)
      calc
        _ ≤ N + 1 := hn.trans (Nat.le_succ N)
        _ ≤ (N + 1) * (N + 1) := by
          exact Nat.le_mul_of_pos_right _ (by omega)
    | core k =>
      cases k <;> simp only [chartSlot, hi, dite_eq_left, List.length_nil, Nat.zero_le]
      rw [EliminationBlockUpdate.Semantic.matrixWord_length]
      gcongr
  · simp [chartSlot, hi]

noncomputable def timeBound (m : Nat) : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  ((2 * X + 5) * X + 4 * X + 7) * Polynomial.C m + 1

theorem timeBound_eval (m N : Nat) :
    (timeBound m).eval N = ((2 * N + 5) * N + 4 * N + 7) * m + 1 := by
  simp [timeBound]

end InitChart

namespace EmitChart

open Affine Affine.LiftingQueriesSpec Control
open Turing.TM2.Stmt
open WordEmitter (Token)

abbrev CollectStack := WordEmitter.CollectBlocks.Stack
abbrev CollectAlphabet := WordEmitter.CollectBlocks.Alphabet
abbrev CollectRegisters := WordEmitter.CollectBlocks.Registers

inductive Stack (m : Nat)
  | collect (k : CollectStack m)
  | matrix (i : Fin m)
  | moved | reversed | tagged | tmp
  deriving DecidableEq

instance (m : Nat) : Fintype (Stack m) :=
  Fintype.ofEquiv (CollectStack m ⊕ (Fin m ⊕ Fin 4)) {
    toFun := fun
      | .inl k => .collect k
      | .inr (.inl i) => .matrix i
      | .inr (.inr i) => if i = 0 then .moved else if i = 1 then .reversed
          else if i = 2 then .tagged else .tmp
    invFun := fun
      | .collect k => .inl k
      | .matrix i => .inr (.inl i)
      | .moved => .inr (.inr 0)
      | .reversed => .inr (.inr 1)
      | .tagged => .inr (.inr 2)
      | .tmp => .inr (.inr 3)
    left_inv := by
      rintro (k | (i | i))
      · rfl
      · rfl
      · fin_cases i <;> rfl
    right_inv := by intro k; cases k <;> rfl
  }

abbrev Alphabet (m : Nat) : Stack m → Type
  | .collect k => CollectAlphabet m k
  | .tmp => Fin m
  | _ => Option (Fin m)

instance (m : Nat) (k : Stack m) : Fintype (Alphabet m k) := by
  cases k with
  | collect k => cases k <;> exact inferInstance
  | _ => exact inferInstance

abbrev Registers (m : Nat) := (CollectRegisters m × Option (Fin m)) × Option (Option (Fin m))
abbrev Proc (m : Nat) := Procedure (Alphabet m) (Registers m)

variable {m : Nat}

def reset : Registers m := (((((none, none), none), false), none), none)

def tapes (mask : Fin m → Word) (matrix : Fin m → List (Option (Fin m)))
    (cells : Fin m → List (Fin m)) (tagged : List (Option (Fin m)))
    (tokens : List (Token m)) (out : Word) : ∀ k : Stack m, List (Alphabet m k)
  | .collect k => WordEmitter.CollectBlocks.tapes mask cells tokens out k
  | .matrix i => matrix i
  | .tagged => tagged
  | _ => []

def store (mask : Fin m → Word) (matrix : Fin m → List (Option (Fin m)))
    (cells : Fin m → List (Fin m)) (tagged : List (Option (Fin m)))
    (tokens : List (Token m)) (out : Word) : Store (Alphabet m) (Registers m) :=
  (reset, tapes mask matrix cells tagged tokens out)

abbrev slotMatrix := @BlockMachine.slotMatrix

def slotMask {P : PrimeSpace} (C : DenseChart P) (i : Fin m) : Word :=
  if h : i.val ∈ P.primes then WordEmitter.Collect.blockMask C ⟨i.val, h⟩ else []

theorem slotMask_eq {P : PrimeSpace} (C : DenseChart P) :
    (slotMask C : Fin m → Word) = BlockMachine.slotMask C := by
  funext i
  by_cases hi : i.val ∈ P.primes <;>
    simp [slotMask, BlockMachine.slotMask, WordEmitter.Collect.blockMask,
      BlockMachine.chartBlock, hi, List.ofFn_eq_map]

private def slotRows {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (i : Fin m) :
    WordEmitter.CollectBlocks.Rows m :=
  if h : i.val ∈ P.primes then WordEmitter.Collect.blockRows hm allowed C ⟨i.val, h⟩ else []

def slotCells {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (i : Fin m) : List (Fin m) :=
  WordEmitter.Collect.encodeCells (slotRows hm allowed C i)

def start {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) :
    Store (Alphabet m) (Registers m) :=
  store (slotMask C) (slotMatrix hm allowed C) (fun _ => []) [] [] []

def stop (out : Word) : Store (Alphabet m) (Registers m) :=
  store (fun _ => []) (fun _ => []) (fun _ => []) [] [] out

private def transTape (i : Fin m) : Transpose.Tape ↪ Stack m where
  toFun
    | .columns => .matrix i
    | .moved => .moved
    | .reversed => .reversed
    | .output => .tagged
  inj' := by intro k j h; cases k <;> cases j <;> simp_all

private def transSymbol (i : Fin m) (k : Transpose.Tape) :
    Option (Fin m) ≃ Alphabet m (transTape i k) := by cases k <;> exact Equiv.refl _

private def transRegs : Registers m ≃ Option (Option (Fin m)) ×
    (CollectRegisters m × Option (Fin m)) := Equiv.prodComm _ _

private def transSmall (m : Nat) : Procedure (fun _ : Transpose.Tape => Option (Fin m))
    (Option (Option (Fin m))) where
  Label := Transpose.Label
  entry := .round
  code := Transpose.program

def transpose (i : Fin m) : Proc m :=
  TypedCall.procedure (transTape i) (transSymbol i) transRegs (transSmall m)

private theorem install_trans (i : Fin m) (mask : Fin m → Word)
    (matrix : Fin m → List (Option (Fin m))) (cells : Fin m → List (Fin m))
    (x y z : List (Option (Fin m))) (tokens : List (Token m)) (out : Word) :
    TypedCall.install (transTape i) (transSymbol i) (tapes mask matrix cells z tokens out)
      (Transpose.tapes x [] [] y) = tapes mask (Function.update matrix i x) cells y tokens out := by
  funext k
  cases k with
  | collect k =>
    rw [TypedCall.install_off]
    · rfl
    · intro a; cases a <;> simp [transTape]
  | matrix j =>
    by_cases hj : j = i
    · subst j
      change TypedCall.install (transTape i) _ _ _ (transTape i .columns) = _
      rw [TypedCall.install_on]
      change x.map id = Function.update matrix i x i
      rw [Function.update_self, List.map_id]
    · rw [TypedCall.install_off]
      · simp [tapes, Function.update_of_ne hj]
      · intro a
        cases a
        · change Stack.matrix i ≠ Stack.matrix j
          simpa using Ne.symm hj
        · simp [transTape]
        · simp [transTape]
        · simp [transTape]
  | moved =>
    change TypedCall.install (transTape i) _ _ _ (transTape i .moved) = _
    rw [TypedCall.install_on]
    rfl
  | reversed =>
    change TypedCall.install (transTape i) _ _ _ (transTape i .reversed) = _
    rw [TypedCall.install_on]
    rfl
  | tagged =>
    change TypedCall.install (transTape i) _ _ _ (transTape i .output) = _
    rw [TypedCall.install_on]
    exact List.map_id _
  | tmp =>
    rw [TypedCall.install_off]
    · rfl
    · intro a; cases a <;> simp [transTape]

private theorem transpose_runs (i : Fin m) (mask : Fin m → Word)
    (matrix : Fin m → List (Option (Fin m))) (cells : Fin m → List (Fin m))
    (new : List (Fin m)) (n : Nat)
    (h : Runs Transpose.program (Transpose.cfg (some .round) none (matrix i) [] [] [])
      (Transpose.cfg none none [] [] [] (new.map some)) n) :
    (transpose i).Runs (store mask matrix cells [] [] [])
      (store mask (Function.update matrix i []) cells (new.map some) [] []) n := by
  have h' : (transSmall m).Runs (none, Transpose.tapes (matrix i) [] [] [])
      (none, Transpose.tapes [] [] [] (new.map some)) n := h
  have hl := TypedCall.procedure_runs (transTape i) (transSymbol i) transRegs (transSmall m)
    (tapes mask matrix cells [] [] []) (reset (m := m)).1 h'
  rw [install_trans, install_trans, Function.update_eq_self] at hl
  exact hl

def untag (i : Fin m) (zero : Fin m) : Proc m :=
  StackOps.unpackCells (Stack.tagged : Stack m) Stack.tmp (.collect (.cells i))
    (Equiv.refl _) (Equiv.refl _) zero

private theorem untag_runs (i : Fin m) (zero : Fin m) (mask : Fin m → Word)
    (matrix : Fin m → List (Option (Fin m))) (cells : Fin m → List (Fin m))
    (new : List (Fin m)) (hc : cells i = []) :
    (untag i zero).Runs (store mask matrix cells (new.map some) [] [])
      (store mask matrix (Function.update cells i new) [] [] []) (2 * new.length + 2) := by
  have hr := StackOps.unpackCells_runs (σ := CollectRegisters m)
    (Stack.tagged : Stack m) Stack.tmp (.collect (.cells i))
    (by simp) (by simp) (by simp) (Equiv.refl _) (Equiv.refl _) zero
    (reset (m := m)).1.1 none none (tapes mask matrix cells (new.map some) [] [])
    rfl new (by rfl)
  have he : Function.update (Function.update
      (tapes mask matrix cells (new.map some) [] []) (.collect (.cells i))
      (new ++ tapes mask matrix cells (new.map some) [] [] (.collect (.cells i)))) .tagged [] =
      tapes mask matrix (Function.update cells i new) [] [] [] := by
    change Function.update (Function.update
      (tapes mask matrix cells (new.map some) [] []) (.collect (.cells i))
      (new ++ cells i)) .tagged [] = _
    rw [hc, List.append_nil]
    funext k
    cases k with
    | collect k =>
      cases k with
      | cells j =>
        by_cases hj : j = i
        · subst j; simp [tapes, WordEmitter.CollectBlocks.tapes]
        · have hn : Stack.collect (.cells j) ≠ Stack.collect (.cells i) := by simpa using hj
          simp [tapes, WordEmitter.CollectBlocks.tapes, Function.update_of_ne hn,
            Function.update_of_ne hj]
      | _ => simp [tapes, WordEmitter.CollectBlocks.tapes, Function.update_of_ne]
    | _ => simp [tapes, Function.update_of_ne]
  rw [he] at hr
  exact hr

def transposeSlot (i : Fin m) (zero : Fin m) : Proc m :=
  (transpose i).seq (untag i zero)

private theorem matrix_eq_transpose {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (p : P.primes) :
    EliminationBlockSpec.matrixWord (EliminationBlockSpec.residue hm
      (P.isPrime p.val p.property) (allowed p.val p.property)) (BlockMachine.chartBlock C p) =
      (List.ofFn (C.offset p) :: List.ofFn (fun j => List.ofFn (C.column p j))).flatMap
        (PullColumns.encodeColumn (RankOne.primeCodeOf hm p (allowed p.val p.property))) := by
  let R := EliminationBlockSpec.residue hm (P.isPrime p.val p.property) (allowed p.val p.property)
  let code := RankOne.primeCodeOf hm p (allowed p.val p.property)
  have hc (v : P.Block p) : EliminationBlockSpec.columnWord R v =
      PullColumns.encodeColumn code (List.ofFn v) := by
    suffices h : (List.ofFn fun i => some (R (v i))) =
      (List.ofFn v).map (some ∘ ScalarCells.encodeScalar code) by
      exact congrArg (fun xs => xs ++ [none]) h
    exact (List.map_ofFn (f := v) (g := fun x : P.Scalar p =>
      some (ScalarCells.encodeScalar code x))).symm
  change EliminationBlockSpec.columnWord R (C.offset p) ++
      (List.ofFn (C.column p)).flatMap (EliminationBlockSpec.columnWord R) =
    PullColumns.encodeColumn code (List.ofFn (C.offset p)) ++
      (List.ofFn fun j => List.ofFn (C.column p j)).flatMap
        (fun xs : List (P.Scalar p) => PullColumns.encodeColumn code xs)
  rw [hc]
  congr 1
  calc
    _ = (List.ofFn (C.column p)).flatMap
        (fun v => PullColumns.encodeColumn code (List.ofFn v)) :=
      List.flatMap_congr (fun v _ => hc v)
    _ = ((List.ofFn (C.column p)).map (fun v : P.Block p => List.ofFn v)).flatMap
        (fun xs : List (P.Scalar p) => PullColumns.encodeColumn code xs) :=
      (List.flatMap_map (fun v : P.Block p => List.ofFn v)
        (fun xs : List (P.Scalar p) => PullColumns.encodeColumn code xs) _).symm
    _ = _ := congrArg (fun xs : List (List (P.Scalar p)) =>
      xs.flatMap (fun vs : List (P.Scalar p) => PullColumns.encodeColumn code vs)) List.map_ofFn

private theorem slotCells_length {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (p : P.primes) :
    (WordEmitter.Collect.encodeCells (WordEmitter.Collect.blockRows hm allowed C p)).length =
      (P.dimension p) * (P.dimension p + 1) := by
  unfold WordEmitter.Collect.encodeCells WordEmitter.Collect.blockRows
  rw [List.flatMap_map]
  have aux (xs : List (Fin (P.dimension p))) :
      (xs.flatMap (fun i => ((ScalarCells.encodeScalar (RankOne.primeCodeOf hm p
        (allowed p.val p.property)) (C.offset p i) ::
          (List.finRange (P.dimension p)).map fun j =>
            ScalarCells.encodeScalar (RankOne.primeCodeOf hm p (allowed p.val p.property))
              (C.column p j i)) : List (Fin m)))).length =
        xs.length * (P.dimension p + 1) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_map, List.length_finRange, ih, Nat.succ_mul]
      omega
  exact (aux _).trans (by simp [Nat.add_comm])

private theorem emptyTranspose :
    Runs (Transpose.program (A := Fin m)) (Transpose.cfg (some .round) none [] [] [] [])
      (Transpose.cfg none none [] [] [] ([] : List (Option (Fin m)))) 3 := by
  simpa [Transpose.encodeColsFn, Transpose.encodeCols, Transpose.rowMajor, Transpose.cost] using
    Transpose.runs ([] : List (Fin 0 → Fin m)) [] [] none

theorem transposeSlot_runs {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P)
    (i zero : Fin m) (mask : Fin m → Word)
    (matrix : Fin m → List (Option (Fin m))) (cells : Fin m → List (Fin m))
    (hmat : matrix i = slotMatrix hm allowed C i) (hc : cells i = [])
    (N : Nat) (hN : (encodeSpace P).length ≤ N) :
    (transposeSlot i zero).Runs (store mask matrix cells [] [] [])
      (store mask (Function.update matrix i []) (Function.update cells i (slotCells hm allowed C i))
        [] [] []) ((N + 1) * ((2 * N + 4) * (N + 2)) + (2 * (N * (N + 1)) + 2)) := by
  have bound' {t s : Nat} (d : Nat) (hd : d ≤ N)
      (ht : t ≤ (d + 1) * ((2 * d + 4) * (d + 2))) (hs : s ≤ 2 * (d * (d + 1)) + 2) :
      t + s ≤ (N + 1) * ((2 * N + 4) * (N + 2)) + (2 * (N * (N + 1)) + 2) := by
    exact Nat.add_le_add (ht.trans (by gcongr)) (hs.trans (by gcongr))
  by_cases hi : i.val ∈ P.primes
  · let p : P.primes := ⟨i.val, hi⟩
    let d := P.dimension p
    have hd : d ≤ N := (dimension_le_encodeSpace P p).trans hN
    have ht := Transpose.chart_runs hm allowed C p
    have hw : matrix i =
        (List.ofFn (C.offset p) :: List.ofFn (fun j => List.ofFn (C.column p j))).flatMap
          (PullColumns.encodeColumn (RankOne.primeCodeOf hm p (allowed p.val p.property))) :=
      calc
        matrix i = slotMatrix hm allowed C i := hmat
        _ = _ := by simpa only [BlockMachine.slotMatrix, dite_eq_left hi, p, BlockMachine.encode] using
          matrix_eq_transpose hm allowed C p
    dsimp only at ht
    have ht' : Runs Transpose.program (Transpose.cfg (some .round) none (matrix i) [] [] [])
        (Transpose.cfg none none [] [] []
          ((WordEmitter.Collect.encodeCells (WordEmitter.Collect.blockRows hm allowed C p)).map some))
        ((d + 1) * ((2 * d + 4) * (d + 2))) := by
      rw [hw]
      exact ht
    have hr := transpose_runs i mask matrix cells _ _ ht'
    have hu := untag_runs i zero mask (Function.update matrix i []) cells
      (WordEmitter.Collect.encodeCells (WordEmitter.Collect.blockRows hm allowed C p)) hc
    have h := Procedure.seq_runs hr hu
    have he : slotCells hm allowed C i =
        WordEmitter.Collect.encodeCells (WordEmitter.Collect.blockRows hm allowed C p) := by
      simp [slotCells, slotRows, hi, p]
    rw [← he] at h
    refine h.weaken (bound' d hd le_rfl ?_)
    rw [he, slotCells_length]
  · have hm' : matrix i = [] := hmat.trans (dite_eq_right hi)
    have he : slotCells hm allowed C i = [] := by
      simp [slotCells, slotRows, hi, WordEmitter.Collect.encodeCells]
    have ht : Runs Transpose.program (Transpose.cfg (some .round) none (matrix i) [] [] [])
        (Transpose.cfg none none [] [] [] (([] : List (Fin m)).map some)) 3 := by
      simpa [hm'] using (emptyTranspose (m := m))
    have h := Procedure.seq_runs (transpose_runs i mask matrix cells [] 3 ht)
      (untag_runs i zero mask (Function.update matrix i []) cells [] hc)
    rw [← he] at h
    refine h.weaken (bound' 0 (Nat.zero_le _) (by decide) ?_)
    simp [he]

def transTime (N : Nat) := (N + 1) * ((2 * N + 4) * (N + 2)) + (2 * (N * (N + 1)) + 2)

private def beforeMatrices {T : Type} (ps : List (Fin m)) (new : Fin m → List T) :=
  fun i => if i ∈ ps then new i else []

private def afterCells {T : Type} (ps : List (Fin m)) (new : Fin m → List T) :=
  fun i => if i ∈ ps then [] else new i

private theorem transChain {P : PrimeSpace} (hm : 3 ≤ m)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P)
    (zero : Fin m) (ps : List (Fin m)) (hn : ps.Nodup) (N : Nat)
    (hN : (encodeSpace P).length ≤ N) :
    Procedure.Chain (ps.map (fun i => transposeSlot i zero))
      (store (slotMask C) (beforeMatrices ps (slotMatrix hm allowed C))
        (afterCells ps (slotCells hm allowed C)) [] [] [])
      (store (slotMask C) (fun _ => []) (slotCells hm allowed C) [] [] [])
      (ps.length * transTime N) := by
  induction ps with
  | nil =>
    simp only [List.map_nil, List.length_nil, Nat.zero_mul]
    exact Procedure.Chain.nil _
  | cons i ps ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    have h := transposeSlot_runs hm allowed C i zero (slotMask C)
      (beforeMatrices (i :: ps) (slotMatrix hm allowed C))
      (afterCells (i :: ps) (slotCells hm allowed C))
      (by simp [beforeMatrices]) (by simp [afterCells]) N hN
    have hmat {T : Type} (v : Fin m → List T) :
        Function.update (beforeMatrices (i :: ps) v) i [] = beforeMatrices ps v := by
      funext j
      by_cases hj : j = i
      · subst j; simp [beforeMatrices, hi]
      · simp [beforeMatrices, List.mem_cons, hj]
    have hcell {T : Type} (v : Fin m → List T) :
        Function.update (afterCells (i :: ps) v) i (v i) = afterCells ps v := by
      funext j
      by_cases hj : j = i
      · subst j; simp [afterCells, hi]
      · simp [afterCells, List.mem_cons, hj]
    rw [hmat, hcell] at h
    simpa [List.length_cons, Nat.succ_mul, Nat.add_comm, transTime] using
      Procedure.Chain.cons h (ih hn)

private def collectTape (m : Nat) : CollectStack m ↪ Stack m where
  toFun := .collect
  inj' := by intro a b h; simpa using h

private def collectSymbol (m : Nat) (k : CollectStack m) :
    CollectAlphabet m k ≃ Alphabet m (collectTape m k) := Equiv.refl _

private def collectRegs : Registers m ≃ CollectRegisters m ×
    (Option (Fin m) × Option (Option (Fin m))) := Equiv.prodAssoc _ _ _

private theorem install_collect (mask : Fin m → Word) (cells : Fin m → List (Fin m))
    (tokens : List (Token m)) (out : Word) :
    TypedCall.install (collectTape m) (collectSymbol m)
      (tapes (fun _ => []) (fun _ => []) (fun _ => []) [] [] [])
      (WordEmitter.CollectBlocks.tapes mask cells tokens out) =
    tapes mask (fun _ => []) cells [] tokens out := by
  funext k
  cases k with
  | collect k =>
    change TypedCall.install (collectTape m) _ _ _ (collectTape m k) = _
    rw [TypedCall.install_on]
    change (_ : List (CollectAlphabet m k)).map id = _
    exact List.map_id _
  | _ =>
    rw [TypedCall.install_off]
    · rfl
    · intro a; simp [collectTape]

private def seed (m : Nat) : Proc m :=
  Procedure.atom (push (.collect .tokens) (fun _ => .inl true)
    (push (.collect .tokens) (fun _ => .inl true) halt))

private theorem seed_runs (mask : Fin m → Word) (cells : Fin m → List (Fin m)) :
    (seed m).Runs (store mask (fun _ => []) cells [] [] [])
      (store mask (fun _ => []) cells [] [.inl true, .inl true] []) 1 := by
  apply Procedure.atom_runs
  simp only [Turing.TM2.stepAux, config, store, Function.update_self, Function.update_idem]
  congr 1
  funext k
  by_cases hk : k = .collect .tokens
  · subst k; simp [tapes, WordEmitter.CollectBlocks.tapes]
  · rw [Function.update_of_ne hk]
    cases k with
    | collect k => cases k <;> first | rfl | simp at hk
    | _ => rfl

def proc (m : Nat) [NeZero m] : Proc m :=
  (Procedure.sequence ((List.finRange m).map fun i => transposeSlot i 0)).seq
    ((seed m).seq (TypedCall.procedure (collectTape m) (collectSymbol m) collectRegs
      (WordEmitter.CollectBlocks.collectAll m)))

noncomputable def timeBound (m : Nat) : Polynomial Nat :=
  let X := (Polynomial.X : Polynomial Nat)
  Polynomial.C m * ((X + 1) * ((2 * X + 4) * (X + 2)) + (2 * (X * (X + 1)) + 2)) + 2 +
    WordEmitter.CollectBlocks.chartOutputTime m

theorem runs {P : PrimeSpace} (hm : 3 ≤ m) [NeZero m]
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (N : Nat)
    (hN : (encodeSpace P).length ≤ N) :
    (proc m).Runs (start hm allowed C) (stop (true :: true :: encodeDenseChart C))
      ((timeBound m).eval N) := by
  let ps := List.finRange m
  have htrans := Procedure.sequence_runs (transChain hm allowed C 0 ps (List.nodup_finRange m) N hN)
  have hbefore : beforeMatrices ps (slotMatrix hm allowed C) = slotMatrix hm allowed C := by
    funext i
    simp [beforeMatrices, ps]
  have hafter : afterCells ps (slotCells hm allowed C) = fun _ => [] := by
    funext i
    simp [afterCells, ps]
  rw [hbefore, hafter, List.length_finRange] at htrans
  have hseed := seed_runs (slotMask C) (slotCells hm allowed C)
  have hraw := WordEmitter.CollectBlocks.collectChart_runs hm allowed C
  have hb := WordEmitter.CollectBlocks.totalTime_le hm allowed C N hN
  have hcollect := TypedCall.procedure_runs (collectTape m) (collectSymbol m) collectRegs
    (WordEmitter.CollectBlocks.collectAll m)
    (tapes (fun _ => []) (fun _ => []) (fun _ => []) [] [] [])
    ((none, none) : Option (Fin m) × Option (Option (Fin m))) (Control.Runs.weaken hraw hb)
  change Procedure.Runs _ ((reset : Registers m), TypedCall.install (collectTape m) (collectSymbol m)
    (tapes (fun _ => []) (fun _ => []) (fun _ => []) [] [] [])
    (WordEmitter.CollectBlocks.tapes (slotMask C) (slotCells hm allowed C)
      [.inl true, .inl true] []))
    ((reset : Registers m), TypedCall.install (collectTape m) (collectSymbol m)
    (tapes (fun _ => []) (fun _ => []) (fun _ => []) [] [] [])
    (WordEmitter.CollectBlocks.tapes (fun _ => []) (fun _ => []) []
      (true :: true :: encodeDenseChart C))) _ at hcollect
  rw [install_collect, install_collect] at hcollect
  have h := Procedure.seq_runs htrans (Procedure.seq_runs hseed hcollect)
  change (proc m).Runs _ _ _ at h
  unfold timeBound
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_X]
  convert h using 1 <;> first | rfl | (unfold transTime; omega)

theorem result_runs {P : PrimeSpace} (hm : 3 ≤ m) [NeZero m]
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (rows : List (Equation P)) (C : DenseChart P)
    (hC : denseEliminate P rows = some C) :
    (proc m).Runs (store (BlockMachine.slotMask C) (BlockMachine.slotMatrix hm allowed C)
      (fun _ => []) [] [] []) (stop (encodeResult P rows))
      ((timeBound m).eval (encodeInput P rows).length) := by
  have hchart := denseEliminate_agrees P rows
  rw [hC] at hchart
  have hencode : true :: true :: encodeDenseChart C = encodeResult P rows := by
    unfold encodeResult
    cases he : eliminate P rows with
    | none => rw [he] at hchart; contradiction
    | some D =>
      rw [he] at hchart
      rw [Option.some.inj hchart, encodeDenseChart_denseOf]
  have hN : (encodeSpace P).length ≤ (encodeInput P rows).length := by
    simp only [encodeInput, List.length_append]
    omega
  have h := runs hm allowed C _ hN
  unfold start at h
  rwa [slotMask_eq, hencode] at h

end EmitChart

namespace InitChart

open Affine

variable {m : Nat} {P : PrimeSpace}

theorem output_mask (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (i : Fin m) :
    (output hm P allowed).2 (i, .mask) = BlockMachine.slotMask (initialDense P) i := by
  change chartSlot hm (initialDense P) allowed i .mask = _
  rfl

theorem output_matrix (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (i : Fin m) :
    (output hm P allowed).2 (i, .core .matrix) = BlockMachine.slotMatrix hm allowed (initialDense P) i := by
  change chartSlot hm (initialDense P) allowed i (.core .matrix) = _
  rfl

theorem output_scratch (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (i : Fin m) (k : Cell) (hm' : k ≠ .mask) (hc : k ≠ .core .matrix) :
    (output hm P allowed).2 (i, k) = [] := by
  change chartSlot hm (initialDense P) allowed i k = _
  cases k with
  | mask => contradiction
  | header => simp [chartSlot]
  | core a =>
    cases a <;> first | contradiction | simp [chartSlot]

end InitChart

namespace RowMachine

open Control
open Turing.TM2.Stmt
open EliminationParserSpec (Command)
open EliminationBlockUpdate (Work WorkAlphabet)
open EliminationBlockUpdate.ScalarCells (PrimeCode)

local instance (m : Nat) : DecidableEq (PrimeCode m) :=
  inferInstanceAs (DecidableEq {p : Fin m // p.val.Prime ∧ p.val ∣ m - 1})

inductive Stack (m : Nat)
  | mask (p : Fin m)
  | matrix (p : Fin m)
  | commands | coefficients | reverse
  | work (k : Work)
  deriving DecidableEq

instance (m : Nat) : Fintype (Stack m) :=
  Fintype.ofSurjective
    (fun k : Fin m ⊕ Fin m ⊕ (Fin 3 ⊕ Work) => match k with
      | .inl i => .mask i
      | .inr (.inl i) => .matrix i
      | .inr (.inr (.inl i)) => if i = 0 then .commands else if i = 1 then .coefficients else .reverse
      | .inr (.inr (.inr k)) => .work k) (by
    intro k
    cases k with
    | mask i => exact ⟨.inl i, rfl⟩
    | matrix i => exact ⟨.inr (.inl i), rfl⟩
    | commands => exact ⟨.inr (.inr (.inl 0)), rfl⟩
    | coefficients => exact ⟨.inr (.inr (.inl 1)), rfl⟩
    | reverse => exact ⟨.inr (.inr (.inl 2)), rfl⟩
    | work k => exact ⟨.inr (.inr (.inr k)), rfl⟩)

abbrev Alphabet (m : Nat) : Stack m → Type
  | .mask _ => Bool
  | .matrix _ => Option (Fin m)
  | .commands => Command m
  | .coefficients | .reverse => Fin m
  | .work k => WorkAlphabet m k

instance (m : Nat) (k : Stack m) : Fintype (Alphabet m k) := by
  cases k <;> infer_instance

abbrev CoreRegs := EliminationBlockUpdate.Assembly.Registers
abbrev Context (m : Nat) := (Option (Command m) × Option (Fin m × Fin m)) × Bool
abbrev Registers (m : Nat) := (CoreRegs m × Context m) × Option (Fin m)
abbrev Tapes (m : Nat) := (k : Stack m) → List (Alphabet m k)
abbrev State (m : Nat) := Store (Alphabet m) (Registers m)
abbrev Proc (m : Nat) := Procedure (Alphabet m) (Registers m)

variable {m : Nat}

private noncomputable def baseline (hm : 3 ≤ m) : PrimeCode m :=
  let h := Nat.exists_prime_and_dvd (show m - 1 ≠ 1 by omega)
  ⟨⟨Classical.choose h, EliminationBlockSpec.prime_lt hm (Classical.choose_spec h).2⟩,
    Classical.choose_spec h⟩

noncomputable def coreReset (hm : 3 ≤ m) : CoreRegs m :=
  let p := baseline hm
  ((EliminationBlockUpdate.ScalarCells.encodeScalar p 0, false),
    (EliminationBlockUpdate.Assembly.kernel p).reset)

noncomputable def reset (hm : 3 ≤ m) (failed : Bool := false) : Registers m :=
  ((coreReset hm, ((none, none), failed)), none)

def tapes (masks : Fin m → Word) (matrices : Fin m → List (Option (Fin m)))
    (cmds : List (Command m)) (rev coeff : List (Fin m)) : Tapes m
  | .mask i => masks i
  | .matrix i => matrices i
  | .commands => cmds
  | .coefficients => coeff
  | .reverse => rev
  | .work _ => []

def observe (v : Registers m) (cmd : Option (Command m)) : Registers m :=
  ((v.1.1, ((cmd, v.1.2.1.2), v.1.2.2)), v.2)

def present (v : Registers m) : Bool := v.1.2.1.1.isSome

def failed (v : Registers m) : Bool := v.1.2.2

private def activePrime (v : Registers m) : Option (Fin m) :=
  v.1.2.1.2.map Prod.fst

private def clearCommand (v : Registers m) : Registers m := observe v none

private def advanceSimple (v : Registers m) : Registers m :=
  let core := v.1.1
  match v.1.2.1.1 with
  | some (.linear p rhs) => ((core, ((none, some (p, rhs)), failed v)), v.2)
  | some .contradiction => ((core, ((none, none), true)), v.2)
  | _ => clearCommand v

private def coefficient (v : Registers m) : Option (Fin m) :=
  match v.1.2.1.1 with
  | some (.coefficient a) => some a
  | _ => none

private def endRow (v : Registers m) : Bool :=
  match v.1.2.1.1 with
  | some .endRow => true
  | _ => false

private def simple (hm : 3 ≤ m) : Proc m :=
  let zero : Fin m := ⟨0, by omega⟩
  Procedure.atom <|
    branch failed (load clearCommand halt)
      (branch (fun v => (coefficient v).isSome)
        (push .reverse (fun v => (coefficient v).getD zero) (load clearCommand halt))
        (load advanceSimple halt))

private def kernelKeys (i : Fin m) : EliminationBlockSpec.Stack Work ↪ Stack m where
  toFun
    | .mask => .mask i
    | .matrix => .matrix i
    | .coefficients => .coefficients
    | .scratch k => .work k
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

private def kernelSymbols (i : Fin m) (k : EliminationBlockSpec.Stack Work) :
    EliminationBlockSpec.Alphabet m (WorkAlphabet m) k ≃ Alphabet m (kernelKeys i k) := by
  cases k <;> exact Equiv.refl _

private def kernelRegs :
    Registers m ≃ CoreRegs m × (Context m × Option (Fin m)) :=
  Equiv.prodAssoc _ _ _

def kernelProc (q : PrimeCode m) : Procedure (EliminationBlockSpec.Alphabet m (WorkAlphabet m)) (CoreRegs m) where
  Label := (EliminationBlockUpdate.Assembly.kernel q).Label
  entry := (EliminationBlockUpdate.Assembly.kernel q).entry
  code := (EliminationBlockUpdate.Assembly.kernel q).program

def runKernel (q : PrimeCode m) : Proc m :=
  TypedCall.procedure (kernelKeys q.val) (kernelSymbols q.val) kernelRegs (kernelProc q)

private def loadKernel (q : PrimeCode m) : Proc m :=
  Procedure.atom (load (fun v =>
    let rhs := (v.1.2.1.2.map Prod.snd).getD (EliminationBlockUpdate.ScalarCells.encodeScalar q 0)
    (((((rhs, false), (EliminationBlockUpdate.Assembly.kernel q).reset)), v.1.2), v.2)) halt)

private noncomputable def dispatchKernel (hm : 3 ≤ m) : Proc m :=
  let zero : Fin m := ⟨0, by omega⟩
  let call := fun (q : PrimeCode m) => (loadKernel q).seq ((runKernel q).seq
    (Procedure.atom (load (fun v => reset hm v.1.1.1.2) halt)))
  let prime (v : Registers m) : Option (PrimeCode m) := (activePrime v).bind fun i =>
    if h : i.val.Prime ∧ i.val ∣ m - 1 then some ⟨i, h⟩ else none
  (Control.StackOps.transfer (.reverse : Stack m) .coefficients id zero).seq
    (Procedure.dispatch prime call (Procedure.atom (load clearCommand halt)) Finset.univ.toList)

noncomputable def body (hm : 3 ≤ m) : Proc m :=
  Procedure.choose (fun v => !failed v && endRow v) (dispatchKernel hm) (simple hm)

noncomputable def procedure (hm : 3 ≤ m) : Proc m :=
  CountedLoop.procedure .commands observe present (body hm)

end RowMachine

namespace RowMachine

open Control
open Turing.TM2.Stmt
open EliminationParserSpec (Command)

variable {m : Nat}

noncomputable def phase (hm : 3 ≤ m) (masks : Fin m → Word)
    (matrices : Fin m → List (Option (Fin m))) (cmds : List (Command m))
    (rev : List (Fin m)) (request : Option (Fin m × Fin m)) (bad : Bool) : State m :=
  (((coreReset hm, ((none, request), bad)), none), tapes masks matrices cmds rev [])

@[simp] theorem update_commands (ms : Fin m → Word) (mat : Fin m → List (Option (Fin m)))
    (cs ds : List (Command m)) (rev coeff : List (Fin m)) :
    Function.update (tapes ms mat cs rev coeff) Stack.commands ds =
      tapes ms mat ds rev coeff := by
  funext k
  cases k <;> rfl

@[simp] theorem update_reverse (ms : Fin m → Word) (mat : Fin m → List (Option (Fin m)))
    (cs : List (Command m)) (rev rev' coeff : List (Fin m)) :
    Function.update (tapes ms mat cs rev coeff) Stack.reverse rev' =
      tapes ms mat cs rev' coeff := by
  funext k
  cases k <;> rfl

@[simp] theorem update_coefficients (ms : Fin m → Word) (mat : Fin m → List (Option (Fin m)))
    (cs : List (Command m)) (rev coeff coeff' : List (Fin m)) :
    Function.update (tapes ms mat cs rev coeff) Stack.coefficients coeff' =
      tapes ms mat cs rev coeff' := by
  funext k
  cases k <;> rfl

abbrev Prefix {m : Nat} (hm : 3 ≤ m) : State m → State m → Nat → Prop :=
  CountedLoop.Prefix .commands observe present (body hm)

private theorem present_advance_cons (v : Registers m)
    (ms : Fin m → Word) (mat : Fin m → List (Option (Fin m))) (cmd : Command m)
    (cs : List (Command m)) (rev coeff : List (Fin m)) :
    present (CountedLoop.advance (Stack.commands : Stack m) observe
      (v, tapes ms mat (cmd :: cs) rev coeff)).1 =
      true := rfl

private theorem dispatch_guard (hm : 3 ≤ m) (ms : Fin m → Word)
    (mat : Fin m → List (Option (Fin m))) (cmd : Command m)
    (cs : List (Command m)) (rev : List (Fin m)) (req : Option (Fin m × Fin m)) (bad : Bool) :
    (!failed (observe (phase hm ms mat cs rev req bad).1 (some cmd)) &&
      endRow (observe (phase hm ms mat cs rev req bad).1 (some cmd))) =
      (!bad && decide (cmd = .endRow)) := by
  cases cmd <;> rfl

private def requestAfter (cmd : Command m) (req : Option (Fin m × Fin m)) (bad : Bool) :
    Option (Fin m × Fin m) :=
  if bad then req else
    match cmd with
    | .linear p rhs => some (p, rhs)
    | .contradiction => none
    | _ => req

private def reverseAfter (cmd : Command m) (rev : List (Fin m)) (bad : Bool) :
    List (Fin m) :=
  if bad then rev else
    match cmd with
    | .coefficient a => a :: rev
    | _ => rev

private theorem prefix_simple (hm : 3 ≤ m) (ms : Fin m → Word)
    (mat : Fin m → List (Option (Fin m))) (cmd : Command m)
    (cs : List (Command m)) (rev : List (Fin m))
    (req : Option (Fin m × Fin m)) (bad : Bool)
    (h : (!bad && decide (cmd = .endRow)) = false) :
    Prefix hm (phase hm ms mat (cmd :: cs) rev req bad)
      (phase hm ms mat cs (reverseAfter cmd rev bad) (requestAfter cmd req bad)
        (bad || decide (cmd = .contradiction))) 3 := by
  have hp : present (CountedLoop.advance (Stack.commands : Stack m) observe
      (phase hm ms mat (cmd :: cs) rev req bad)).1 = true :=
    present_advance_cons (phase hm ms mat (cmd :: cs) rev req bad).1 ms mat cmd cs rev []
  refine CountedLoop.Prefix.step (body := body hm) (t := 2) hp ?_
  have hbody : (simple hm).Runs
      (observe (phase hm ms mat cs rev req bad).1 (some cmd), (phase hm ms mat cs rev req bad).2)
      (phase hm ms mat cs (reverseAfter cmd rev bad) (requestAfter cmd req bad)
        (bad || decide (cmd = .contradiction))) 1 := by
    apply Procedure.atom_runs
    cases bad <;> cases cmd <;> try rfl
    simp [phase, observe, config, failed, coefficient, clearCommand, reverseAfter, requestAfter]
    rfl
  have ht := Procedure.choose_false (p := dispatchKernel hm)
    (test := fun v : Registers m => !failed v && endRow v)
    ((dispatch_guard hm ms mat cmd cs rev req bad).trans h) hbody
  simpa only [CountedLoop.advance, phase, tapes, List.head?_cons, List.tail_cons,
    update_commands, body] using ht

theorem prefix_discard (hm : 3 ≤ m) (ms : Fin m → Word)
    (mat : Fin m → List (Option (Fin m))) (consumed rest : List (Command m)) :
    Prefix hm (phase hm ms mat (consumed ++ rest) [] none true)
      (phase hm ms mat rest [] none true) (3 * consumed.length) := by
  induction consumed with
  | nil => exact CountedLoop.Prefix.refl _ _ _ _ _
  | cons cmd tail ih =>
    have hc := prefix_simple hm ms mat cmd (tail ++ rest) [] none true rfl
    change Prefix hm (phase hm ms mat (cmd :: (tail ++ rest)) [] none true)
      (phase hm ms mat (tail ++ rest) [] none true) 3 at hc
    exact (hc.trans ih).weaken (by simp; omega)

theorem prefix_identity (hm : 3 ≤ m) (ms : Fin m → Word)
    (mat : Fin m → List (Option (Fin m))) (cs : List (Command m)) :
    Prefix hm (phase hm ms mat (.identity :: cs) [] none false)
      (phase hm ms mat cs [] none false) 3 :=
  prefix_simple hm ms mat .identity cs [] none false rfl

theorem prefix_contradiction (hm : 3 ≤ m) (ms : Fin m → Word)
    (mat : Fin m → List (Option (Fin m))) (cs : List (Command m)) :
    Prefix hm (phase hm ms mat (.contradiction :: cs) [] none false)
      (phase hm ms mat cs [] none true) 3 :=
  prefix_simple hm ms mat .contradiction cs [] none false rfl

theorem prefix_linear (hm : 3 ≤ m) (ms : Fin m → Word)
    (mat : Fin m → List (Option (Fin m))) (cs : List (Command m)) (p rhs : Fin m) :
    Prefix hm (phase hm ms mat (.linear p rhs :: cs) [] none false)
      (phase hm ms mat cs [] (some (p, rhs)) false) 3 :=
  prefix_simple hm ms mat (.linear p rhs) cs [] none false rfl

theorem prefix_coefficients (hm : 3 ≤ m) (ms : Fin m → Word)
    (mat : Fin m → List (Option (Fin m))) (a : List (Fin m)) (cs : List (Command m))
    (rev : List (Fin m)) (req : Option (Fin m × Fin m)) :
    Prefix hm (phase hm ms mat (a.map Command.coefficient ++ cs) rev req false)
      (phase hm ms mat cs (a.reverse ++ rev) req false) (3 * a.length) := by
  induction a generalizing rev with
  | nil => exact CountedLoop.Prefix.refl _ _ _ _ _
  | cons x xs ih =>
    have hc := prefix_simple hm ms mat (.coefficient x) (xs.map Command.coefficient ++ cs)
      rev req false rfl
    change Prefix hm (phase hm ms mat ((x :: xs).map Command.coefficient ++ cs) rev req false)
      (phase hm ms mat (xs.map Command.coefficient ++ cs) (x :: rev) req false) 3 at hc
    have hr := hc.trans (ih (x :: rev))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.mul_succ, Nat.add_comm] using hr

theorem prefix_finish (hm : 3 ≤ m) (ms : Fin m → Word)
    (mat : Fin m → List (Option (Fin m))) (bad : Bool) {x : State m} {n : Nat}
    (h : Prefix hm x (phase hm ms mat [] [] none bad) n) :
    (procedure hm).Runs x (phase hm ms mat [] [] none bad) (n + 1) := by
  have he : CountedLoop.advance (Stack.commands : Stack m) observe
      (phase hm ms mat [] [] none bad) = phase hm ms mat [] [] none bad := by
    change (_, Function.update (tapes ms mat [] [] []) Stack.commands []) = _
    rw [update_commands]
    rfl
  have hr := CountedLoop.Prefix.finish h (by rfl)
  rw [he] at hr
  exact hr

end RowMachine

namespace RowMachine

open Control
open EliminationParserSpec (Command)
open EliminationBlockUpdate (Work WorkAlphabet)
open EliminationBlockUpdate.ScalarCells (PrimeCode)
open BlockMachine (chartBlock primeSlot primeCode encode coefficients rowOutcome
  slotMask slotMatrix replaceBlock)

variable {m : Nat} {P : PrimeSpace}

theorem runKernel_chart_runs (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (rhs : P.Scalar p)
    (cmds : List (Command m)) (rev : List (Fin m)) (context : Context m)
    (cursor : Option (Fin m)) :
    let q := primeCode hm allowed p
    let K := BlockMachine.kernel q
    let out := rowOutcome C p f rhs
    let C' := replaceBlock C p out.block
    (runKernel q).Runs
      (((((encode hm allowed p rhs, false), K.reset), context), cursor),
        tapes (slotMask C) (slotMatrix hm allowed C) cmds rev
          (List.ofFn (encode hm allowed p ∘ coefficients p f)))
      (((((encode hm allowed p 0, out.inconsistent), K.reset), context), cursor),
        tapes (slotMask C') (slotMatrix hm allowed C') cmds rev [])
      (100 * (P.dimension p + 1)^2) := by
  let q := primeCode hm allowed p
  let K := BlockMachine.kernel q
  let key := primeSlot hm allowed p
  let out := rowOutcome C p f rhs
  let C' := replaceBlock C p out.block
  let repr := encode hm allowed p
  let inp := K.input repr (chartBlock C p) (coefficients p f) rhs
  let stop := K.output repr out
  let fr := tapes (slotMask C) (slotMatrix hm allowed C) cmds rev
    (List.ofFn (repr ∘ coefficients p f))
  let result := tapes (slotMask C') (slotMatrix hm allowed C') cmds rev []
  have hr : (kernelProc q).Runs (inp.var, inp.stk) (stop.var, stop.stk)
      (100 * (P.dimension p + 1)^2) := BlockMachine.chart_runs hm allowed C p f rhs
  have hs := TypedCall.procedure_runs (kernelKeys key) (kernelSymbols key) kernelRegs
    (kernelProc q) fr (context, cursor) hr
  have hi : TypedCall.install (kernelKeys key) (kernelSymbols key) fr inp.stk = fr := by
    apply TypedCall.install_same
    intro k
    cases k with
    | mask =>
      exact (BlockMachine.slotMask_at hm allowed C p).trans (List.map_id _).symm
    | matrix =>
      exact (BlockMachine.slotMatrix_at hm allowed C p).trans (List.map_id _).symm
    | coefficients => exact (List.map_id _).symm
    | scratch k => rfl
  have hfinish : TypedCall.install (kernelKeys key) (kernelSymbols key) fr stop.stk = result := by
    funext k
    by_cases hk : ∃ j, kernelKeys key j = k
    · obtain ⟨j, rfl⟩ := hk
      erw [TypedCall.install_on (kernelKeys key) (kernelSymbols key) fr stop.stk j]
      cases j with
      | mask =>
        exact (List.map_id _).trans ((BlockMachine.slotMask_at hm allowed C' p).trans
          (congrArg (fun B => List.ofFn B.free) (BlockMachine.replaceBlock_at C p out.block))).symm
      | matrix =>
        exact (List.map_id _).trans ((BlockMachine.slotMatrix_at hm allowed C' p).trans
          (congrArg (EliminationBlockSpec.matrixWord repr) (BlockMachine.replaceBlock_at C p out.block))).symm
      | coefficients => rfl
      | scratch j => rfl
    · erw [TypedCall.install_off (kernelKeys key) (kernelSymbols key) fr stop.stk
        (fun j h => hk ⟨j, h⟩)]
      cases k with
      | mask i =>
        have hn : i ≠ primeSlot hm allowed p := fun h => hk ⟨.mask, by cases h; rfl⟩
        change slotMask C i = slotMask C' i
        rw [BlockMachine.slotMask_replace hm allowed C p out.block, Function.update_of_ne hn]
      | matrix i =>
        have hn : i ≠ primeSlot hm allowed p := fun h => hk ⟨.matrix, by cases h; rfl⟩
        change slotMatrix hm allowed C i = slotMatrix hm allowed C' i
        rw [BlockMachine.slotMatrix_replace hm allowed C p out.block, Function.update_of_ne hn]
      | commands | reverse => rfl
      | coefficients => exact (hk ⟨.coefficients, rfl⟩).elim
      | work j => exact (hk ⟨.scratch j, rfl⟩).elim
  erw [hi, hfinish] at hs
  exact hs

end RowMachine

namespace RowMachine

open Control
open Turing.TM2.Stmt
open EliminationParserSpec (Command)
open EliminationBlockUpdate.ScalarCells (PrimeCode)
open BlockMachine (chartBlock primeSlot primeCode encode coefficients rowOutcome
  slotMask slotMatrix replaceBlock)

variable {m : Nat} {P : PrimeSpace}

local instance (m : Nat) : DecidableEq (PrimeCode m) :=
  inferInstanceAs (DecidableEq {p : Fin m // p.val.Prime ∧ p.val ∣ m - 1})

noncomputable def dispatchCost (m d : Nat) : Nat :=
  d + 3 + Fintype.card (PrimeCode m) + 100 * (d + 1)^2

theorem dispatchKernel_chart_runs (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (rhs : P.Scalar p)
    (cmds : List (Command m)) :
    let out := rowOutcome C p f rhs
    let C' := replaceBlock C p out.block
    let coeffs := List.ofFn (encode hm allowed p ∘ coefficients p f)
    let req := some (primeSlot hm allowed p, encode hm allowed p rhs)
    let x := phase hm (slotMask C) (slotMatrix hm allowed C) cmds coeffs.reverse req false
    (dispatchKernel hm).Runs (observe x.1 (some .endRow), x.2)
      (phase hm (slotMask C') (slotMatrix hm allowed C') cmds [] none out.inconsistent)
      (dispatchCost m (P.dimension p)) := by
  let q := primeCode hm allowed p
  let K := BlockMachine.kernel q
  let out := rowOutcome C p f rhs
  let C' := replaceBlock C p out.block
  let coeffs := List.ofFn (encode hm allowed p ∘ coefficients p f)
  let req := some (primeSlot hm allowed p, encode hm allowed p rhs)
  let context : Context m := ((some .endRow, req), false)
  let x := phase hm (slotMask C) (slotMatrix hm allowed C) cmds coeffs.reverse req false
  let zero : Fin m := ⟨0, by omega⟩
  let xv : Registers m := ((coreReset hm, context), none)
  let qtape := tapes (slotMask C) (slotMatrix hm allowed C) cmds [] coeffs
  let qv : Registers m := ((((encode hm allowed p rhs, false), K.reset), context), none)
  let rv : Registers m := ((((encode hm allowed p 0, out.inconsistent), K.reset), context), none)
  let rtape := tapes (slotMask C') (slotMatrix hm allowed C') cmds [] []
  let y := phase hm (slotMask C') (slotMatrix hm allowed C') cmds [] none out.inconsistent
  have htransfer : (Control.StackOps.transfer (.reverse : Stack m) .coefficients id zero).Runs
      (xv, x.2) (xv, qtape) (P.dimension p + 1) := by
    have hr := Control.StackOps.transfer_runs (.reverse : Stack m) .coefficients (by intro h; cases h)
      id zero (coreReset hm, context) none x.2
    simpa [x, xv, phase, tapes, qtape, coeffs] using hr
  have hload : (loadKernel q).Runs (xv, qtape) (qv, qtape) 1 := by
    exact Procedure.atom_runs _ rfl
  have hcore : (runKernel q).Runs (qv, qtape) (rv, rtape) (100 * (P.dimension p + 1)^2) :=
    runKernel_chart_runs hm allowed C p f rhs cmds [] context none
  let save : Proc m := Procedure.atom (load (fun v => reset hm v.1.1.1.2) halt)
  have hsave : save.Runs (rv, rtape) y 1 := Procedure.atom_runs _ rfl
  let call := fun (q : PrimeCode m) => (loadKernel q).seq ((runKernel q).seq save)
  have hcall : (call q).Runs (xv, qtape) y (1 + (100 * (P.dimension p + 1)^2 + 1)) :=
    Procedure.seq_runs hload (Procedure.seq_runs hcore hsave)
  let prime (v : Registers m) : Option (PrimeCode m) := (activePrime v).bind fun i =>
    if h : i.val.Prime ∧ i.val ∣ m - 1 then some ⟨i, h⟩ else none
  have hkey : prime xv = some q := by
    change (if h : p.val.Prime ∧ p.val ∣ m - 1 then some ⟨primeSlot hm allowed p, h⟩
      else (none : Option (PrimeCode m))) = some q
    exact dite_eq_left ⟨P.isPrime p.val p.property, allowed _ p.property⟩
  have hdispatch := Procedure.dispatch_runs
    (fallback := Procedure.atom (load clearCommand halt)) Finset.univ.toList hkey
      (Finset.mem_toList.mpr (Finset.mem_univ q)) hcall
  have h := Procedure.seq_runs htransfer hdispatch
  have ht : P.dimension p + 1 +
      ((Finset.univ : Finset (PrimeCode m)).toList.length +
        (1 + (100 * (P.dimension p + 1)^2 + 1))) = dispatchCost m (P.dimension p) := by
    simp [dispatchCost]
    omega
  rw [ht] at h
  exact h

theorem prefix_end (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (rhs : P.Scalar p)
    (cmds : List (Command m)) :
    let out := rowOutcome C p f rhs
    let C' := replaceBlock C p out.block
    let coeffs := List.ofFn (encode hm allowed p ∘ coefficients p f)
    let req := some (primeSlot hm allowed p, encode hm allowed p rhs)
    Prefix hm (phase hm (slotMask C) (slotMatrix hm allowed C) (.endRow :: cmds)
        coeffs.reverse req false)
      (phase hm (slotMask C') (slotMatrix hm allowed C') cmds [] none out.inconsistent)
      (dispatchCost m (P.dimension p) + 2) := by
  dsimp only
  let guard := fun v : Registers m => !failed v && endRow v
  have hd := dispatchKernel_chart_runs hm allowed C p f rhs cmds
  dsimp only at hd
  have hr := Procedure.choose_true (test := guard) (q := simple hm) rfl hd
  have hr' : (body hm).Runs _ _ _ := hr
  let coeffs := List.ofFn (encode hm allowed p ∘ coefficients p f)
  let req := some (primeSlot hm allowed p, encode hm allowed p rhs)
  let x := phase hm (slotMask C) (slotMatrix hm allowed C) (.endRow :: cmds) coeffs.reverse req false
  have hA := present_advance_cons x.1 (slotMask C) (slotMatrix hm allowed C)
    (.endRow : Command m) cmds coeffs.reverse []
  have hp := CountedLoop.Prefix.step (body := body hm) hA (by
    simpa only [CountedLoop.advance, x, req, coeffs, phase, tapes, List.head?_cons, List.tail_cons,
      update_commands] using hr')
  have he : 1 + (1 + dispatchCost m (P.dimension p)) = dispatchCost m (P.dimension p) + 2 := by omega
  exact he ▸ hp

end RowMachine


namespace RowMachine

open Control
open EliminationParserSpec (Command)
open EliminationBlockUpdate.ScalarCells (PrimeCode)
open BlockMachine (slotMask slotMatrix primeSlot encode coefficients rowOutcome replaceBlock)

variable {m : Nat} {P : PrimeSpace}

/-- One allowance for command decoding and a complete one-prime update. -/
noncomputable def rowBudget (m N : Nat) : Nat :=
  100 * (N + 1)^2 + 4 * (N + 1) + Fintype.card (PrimeCode m) + 15

noncomputable def rowTime (m : Nat) : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  (100 * (X + 1)^2 + 4 * (X + 1) + Polynomial.C (Fintype.card (PrimeCode m)) + 15) * X + 1

theorem rowTime_eval (m N : Nat) : (rowTime m).eval N = rowBudget m N * N + 1 := by
  simp [rowTime, rowBudget]

private def logicalChart (C : DenseChart P) (bad : Bool) : Option (DenseChart P) :=
  if bad then none else some C

/-- The exact row-boundary invariant. Stale chart data can stay in the
machine after inconsistency, but the failure register makes it inactive. -/
noncomputable def chartPhase (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (commands : List (Command m)) (bad : Bool) : State m :=
  phase hm (slotMask C) (slotMatrix hm allowed C) commands [] none bad

private theorem command_length_le (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (N : Nat) (hN : ∀ p : P.primes, P.dimension p ≤ N) (e : Equation P) :
    (EliminationParserSpec.encodeCommand m hm allowed e).length ≤ N + 2 := by
  cases e with
  | identity | contradiction => simp [EliminationParserSpec.encodeCommand]
  | linear p f nonzero rhs =>
    rw [BlockMachine.encodeCommand_linear]
    simp only [List.length_cons, List.length_append, List.length_ofFn, List.length_map,
      List.length_nil]
    have hd := hN p
    omega

private theorem prefix_row (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (N : Nat) (hN : ∀ p : P.primes, P.dimension p ≤ N)
    (C : DenseChart P) (bad : Bool) (e : Equation P) (rest : List (Command m)) :
    ∃ (C' : DenseChart P) (bad' : Bool),
      logicalChart C' bad' = denseStep (logicalChart C bad) e ∧
      Prefix hm (chartPhase hm allowed C (EliminationParserSpec.encodeCommand m hm allowed e ++ rest) bad)
        (chartPhase hm allowed C' rest bad') (rowBudget m N) := by
  cases bad with
  | true =>
    let cmds := EliminationParserSpec.encodeCommand m hm allowed e
    refine ⟨C, true, ?_, ?_⟩
    · cases e <;> rfl
    · apply (prefix_discard hm (slotMask C) (slotMatrix hm allowed C) cmds rest).weaken
      have hlen := command_length_le hm allowed N hN e
      change cmds.length ≤ N + 2 at hlen
      unfold rowBudget
      omega
  | false =>
    cases e with
    | identity =>
      refine ⟨C, false, rfl, ?_⟩
      exact (prefix_identity hm (slotMask C) (slotMatrix hm allowed C) rest).weaken
        (by unfold rowBudget; omega)
    | contradiction =>
      refine ⟨C, true, rfl, ?_⟩
      exact (prefix_contradiction hm (slotMask C) (slotMatrix hm allowed C) rest).weaken
        (by unfold rowBudget; omega)
    | linear p f hnz rhs =>
      let out := rowOutcome C p f rhs
      let C' := replaceBlock C p out.block
      let mat := slotMatrix hm allowed C
      let a := List.ofFn (encode hm allowed p ∘ coefficients p f)
      let q := primeSlot hm allowed p
      let r := encode hm allowed p rhs
      refine ⟨C', out.inconsistent, ?_, ?_⟩
      · exact (BlockMachine.denseStep_linear C p f hnz rhs).symm
      · unfold chartPhase
        rw [BlockMachine.encodeCommand_linear, List.cons_append, List.append_assoc,
          List.singleton_append]
        have hl := prefix_linear hm (slotMask C) mat (a.map Command.coefficient ++ .endRow :: rest) q r
        have hc := prefix_coefficients hm (slotMask C) mat a (.endRow :: rest) [] (some (q, r))
        rw [List.append_nil] at hc
        have he := prefix_end hm allowed C p f rhs rest
        have h := (hl.trans hc).trans he
        apply h.weaken
        have hd := hN p
        have hc : a.length = P.dimension p := List.length_ofFn
        have hsq : (P.dimension p + 1)^2 ≤ (N + 1)^2 :=
          Nat.pow_le_pow_left (Nat.succ_le_succ hd) _
        have hcost := Nat.mul_le_mul_left 100 hsq
        rw [hc]
        unfold rowBudget dispatchCost
        omega

private theorem prefix_rows (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (N : Nat) (hN : ∀ p : P.primes, P.dimension p ≤ N)
    (rows : List (Equation P)) (C : DenseChart P) (bad : Bool) (suffix : List (Command m)) :
    ∃ (C' : DenseChart P) (bad' : Bool),
      logicalChart C' bad' = rows.foldl denseStep (logicalChart C bad) ∧
      Prefix hm (chartPhase hm allowed C
          (EliminationParserSpec.encodeCommands m hm allowed rows ++ suffix) bad)
        (chartPhase hm allowed C' suffix bad') (rowBudget m N * rows.length) := by
  induction rows generalizing C bad with
  | nil =>
    refine ⟨C, bad, rfl, ?_⟩
    change Prefix hm _ _ 0
    exact CountedLoop.Prefix.refl (Stack.commands : Stack m) observe present (body hm)
      (chartPhase hm allowed C suffix bad)
  | cons row rows ih =>
    let rest := EliminationParserSpec.encodeCommands m hm allowed rows ++ suffix
    obtain ⟨M, b, hb, hr⟩ := prefix_row hm allowed N hN C bad row rest
    obtain ⟨D, fail, hf, ht⟩ := ih M b
    refine ⟨D, fail, ?_, ?_⟩
    · rw [List.foldl_cons, ← hb]
      exact hf
    · have he : EliminationParserSpec.encodeCommands m hm allowed (row :: rows) =
          EliminationParserSpec.encodeCommand m hm allowed row ++
            EliminationParserSpec.encodeCommands m hm allowed rows := rfl
      rw [he, List.append_assoc, List.length_cons, Nat.mul_succ]
      exact (hr.trans ht).weaken (Nat.add_comm _ _).le

/-- The complete counted command run, with exactly the shared dense fold
recorded at its terminal configuration. -/
theorem rows_runs (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (rows : List (Equation P)) (N : Nat)
    (hN : ∀ p : P.primes, P.dimension p ≤ N) :
    ∃ (C' : DenseChart P) (bad : Bool),
      (if bad then none else some C') = rows.foldl denseStep (some C) ∧
      (procedure hm).Runs (chartPhase hm allowed C (EliminationParserSpec.encodeCommands m hm allowed rows) false)
        (chartPhase hm allowed C' [] bad) (rowBudget m N * rows.length + 1) := by
  obtain ⟨C', bad, he, hr⟩ := prefix_rows hm allowed N hN rows C false []
  exact ⟨C', bad, he, prefix_finish hm (slotMask C') (slotMatrix hm allowed C') bad
    (by simpa only [List.append_nil, chartPhase] using hr)⟩


/-- Use the bit-length bound for both the dimensions and number of rows. -/
theorem rows_runs_bounded (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (rows : List (Equation P)) (N : Nat)
    (hN : ∀ p : P.primes, P.dimension p ≤ N) (hrows : rows.length ≤ N) :
    ∃ (C' : DenseChart P) (bad : Bool),
      (if bad then none else some C') = rows.foldl denseStep (some C) ∧
      (procedure hm).Runs (chartPhase hm allowed C (EliminationParserSpec.encodeCommands m hm allowed rows) false)
        (chartPhase hm allowed C' [] bad) ((rowTime m).eval N) := by
  obtain ⟨C', bad, he, hr⟩ := rows_runs hm allowed C rows N hN
  refine ⟨C', bad, he, hr.weaken ?_⟩
  rw [rowTime_eval]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hrows) 1

/-- At row boundaries, only chart cells and the unconsumed command suffix are live. -/
theorem chartPhase_stack_bound (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C : DenseChart P) (commands : List (Command m)) (bad : Bool) (N M : Nat)
    (hN : ∀ p : P.primes, P.dimension p ≤ N) (hcommands : commands.length ≤ M) (k : Stack m) :
    ((chartPhase hm allowed C commands bad).2 k).length ≤ max ((N + 1)^2) M := by
  cases k with
  | mask i =>
    have hb : N ≤ (N+1)^2 := by
      rw [pow_two]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact (BlockMachine.slotMask_length_le C N hN i).trans (hb.trans (le_max_left _ _))
  | matrix i =>
    exact (BlockMachine.slotMatrix_length_le hm allowed C N hN i).trans (le_max_left _ _)
  | commands => exact hcommands.trans (le_max_right _ _)
  | coefficients | reverse | work =>
    exact Nat.zero_le _

/-- After any complete row prefix the machine is at the loop test. Both
the stored chart and the remaining commands have input-length bounds. -/
theorem prefix_storage (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (processed remaining : List (Equation P)) :
    let N := (encodeInput P (processed ++ remaining)).length
    ∃ (C : DenseChart P) (bad : Bool),
      logicalChart C bad = denseEliminate P processed ∧
      Prefix hm
        (chartPhase hm allowed (initialDense P)
          (EliminationParserSpec.encodeCommands m hm allowed (processed ++ remaining)) false)
        (chartPhase hm allowed C (EliminationParserSpec.encodeCommands m hm allowed remaining) bad)
        (rowBudget m N * processed.length) ∧
      ∀ k, ((chartPhase hm allowed C
        (EliminationParserSpec.encodeCommands m hm allowed remaining) bad).2 k).length ≤ (N + 1)^2 := by
  dsimp only
  let N := (encodeInput P (processed ++ remaining)).length
  have hd (p : P.primes) : P.dimension p ≤ N := by
    have h : P.dimension p ≤ (encodeSpace P).length :=
      EliminationParser.dimension_le_encodeSpace P p
    simp only [N, encodeInput, List.length_append]
    omega
  have hc : (EliminationParserSpec.encodeCommands m hm allowed remaining).length ≤ N := by
    have h : _ ≤ (remaining.flatMap (@encodeEquation P)).length :=
      EliminationParser.encodeCommands_length_le hm allowed remaining
    simp only [N, encodeInput, List.flatMap_append, List.length_append]
    omega
  obtain ⟨C, bad, hC, hr⟩ := prefix_rows hm allowed N hd processed (initialDense P) false
    (EliminationParserSpec.encodeCommands m hm allowed remaining)
  refine ⟨C, bad, hC, ?_, ?_⟩
  · simpa only [EliminationParserSpec.encodeCommands, List.flatMap_append] using hr
  · intro k
    have hsize := chartPhase_stack_bound hm allowed C _ bad N N hd hc k
    have hn : N ≤ (N+1)^2 := by
      rw [pow_two]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact hsize.trans (max_le le_rfl hn)

end RowMachine

namespace Assembly

open Control
open Turing.TM2.Stmt
open Polynomial
open EliminationParser.ParserMachine (initial accepted rejected initialTapes)

abbrev Stack (m : Nat) := ParserCall.Stacks m ⊕
  (RowMachine.Stack m ⊕ (InitChart.Stack m ⊕ EmitChart.Stack m))

abbrev Alphabet (m : Nat) : Stack m → Type
  | .inl k => ParserCall.Alphabet m k
  | .inr (.inl k) => RowMachine.Alphabet m k
  | .inr (.inr (.inl k)) => InitChart.Alphabet m k
  | .inr (.inr (.inr k)) => EmitChart.Alphabet m k

instance (m : Nat) (k : Stack m) : Fintype (Alphabet m k) := by
  rcases k with k | k | k | k
  · exact EliminationParser.ParserMachine.alphabetFinite m k
  all_goals infer_instance

abbrev Registers (m : Nat) :=
  (ParserCall.Regs m × InitChart.Registers m × RowMachine.Registers m × EmitChart.Registers m) × Bool
abbrev Tapes (m : Nat) := (k : Stack m) → List (Alphabet m k)
abbrev Proc (m : Nat) := Procedure (Alphabet m) (Registers m)

variable {m : Nat}

abbrev parserKey (k : ParserCall.Stacks m) : Stack m := .inl k
abbrev rowKey (k : RowMachine.Stack m) : Stack m := .inr (.inl k)
abbrev initKey (k : InitChart.Stack m) : Stack m := .inr (.inr (.inl k))
abbrev emitKey (k : EmitChart.Stack m) : Stack m := .inr (.inr (.inr k))

abbrev input : Stack m := parserKey EliminationParser.ParserMachine.input
abbrev output : Stack m := emitKey (.collect .output)

def inputSymbol (m : Nat) : Alphabet m (input (m := m)) ≃ Bool := Equiv.refl Bool

private def parserKeys (m : Nat) : ParserCall.Stacks m ↪ Stack m :=
  ⟨parserKey, Sum.inl_injective⟩

private def rowKeys (m : Nat) : RowMachine.Stack m ↪ Stack m where
  toFun
    | .commands => parserKey EliminationParser.ParserMachine.command
    | k => rowKey k
  inj' := by intro a b h; cases a <;> cases b <;> simp_all [parserKey, rowKey]

private def initKeys (m : Nat) : InitChart.Stack m ↪ Stack m where
  toFun
    | (i, .header) => parserKey (EliminationParser.ParserMachine.header i)
    | (i, .mask) => rowKey (.mask i)
    | (i, .core .matrix) => rowKey (.matrix i)
    | k => initKey k
  inj' := by
    rintro ⟨i, _ | _ | a⟩ ⟨j, _ | _ | b⟩ h
    all_goals try cases a
    all_goals try cases b
    all_goals simp_all [parserKey, rowKey, initKey, EliminationParser.ParserMachine.header]

private def emitKeys (m : Nat) : EmitChart.Stack m ↪ Stack m where
  toFun
    | .collect (.mask i) => rowKey (.mask i)
    | .matrix i => rowKey (.matrix i)
    | k => emitKey k
  inj' := by
    rintro (a | i | _ | _ | _ | _) (b | j | _ | _ | _ | _) h
    all_goals try cases a
    all_goals try cases b
    all_goals simp_all [rowKey, emitKey]


private def parserAlphabet (k : ParserCall.Stacks m) :
    ParserCall.Alphabet m k ≃ Alphabet m (parserKeys m k) := Equiv.refl _

private def rowAlphabet (k : RowMachine.Stack m) :
    RowMachine.Alphabet m k ≃ Alphabet m (rowKeys m k) := by
  cases k <;> exact Equiv.refl _

private def initAlphabet (k : InitChart.Stack m) :
    InitChart.Alphabet m k ≃ Alphabet m (initKeys m k) := by
  rcases k with ⟨i, k⟩
  cases k with
  | core k => cases k <;> exact Equiv.refl _
  | _ => exact Equiv.refl _

private def emitAlphabet (k : EmitChart.Stack m) :
    EmitChart.Alphabet m k ≃ Alphabet m (emitKeys m k) := by
  cases k with
  | collect k => cases k <;> exact Equiv.refl _
  | _ => exact Equiv.refl _

private def parserRegs : Registers m ≃ ParserCall.Regs m ×
    ((InitChart.Registers m × RowMachine.Registers m × EmitChart.Registers m) × Bool) where
  toFun v := (v.1.1, v.1.2, v.2)
  invFun v := ((v.1, v.2.1), v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def initRegs : Registers m ≃ InitChart.Registers m ×
    ((ParserCall.Regs m × RowMachine.Registers m × EmitChart.Registers m) × Bool) where
  toFun v := (v.1.2.1, (v.1.1, v.1.2.2), v.2)
  invFun v := ((v.2.1.1, v.1, v.2.1.2), v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def rowRegs : Registers m ≃ RowMachine.Registers m ×
    ((ParserCall.Regs m × InitChart.Registers m × EmitChart.Registers m) × Bool) where
  toFun v := (v.1.2.2.1, (v.1.1, v.1.2.1, v.1.2.2.2), v.2)
  invFun v := ((v.2.1.1, v.2.1.2.1, v.1, v.2.1.2.2), v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def emitRegs : Registers m ≃ EmitChart.Registers m ×
    ((ParserCall.Regs m × InitChart.Registers m × RowMachine.Registers m) × Bool) where
  toFun v := (v.1.2.2.2, (v.1.1, v.1.2.1, v.1.2.2.1), v.2)
  invFun v := ((v.2.1.1, v.2.1.2.1, v.2.1.2.2, v.1), v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def parse (m : Nat) : Proc m :=
  TypedCall.procedure (parserKeys m) parserAlphabet parserRegs (ParserCall.procedure m)

def initializeChart (hm : 3 ≤ m) : Proc m :=
  TypedCall.procedure (initKeys m) initAlphabet initRegs (InitChart.program hm)

noncomputable def rows (hm : 3 ≤ m) : Proc m :=
  TypedCall.procedure (rowKeys m) rowAlphabet rowRegs (RowMachine.procedure hm)

def emit (m : Nat) [NeZero m] : Proc m :=
  TypedCall.procedure (emitKeys m) emitAlphabet emitRegs (EmitChart.proc m)

noncomputable def registers (hm : 3 ≤ m) (p : ParserCall.Regs m) (bad : Bool) : Registers m :=
  ((p, (none, none), RowMachine.reset hm bad, EmitChart.reset), false)

noncomputable def reset (hm : 3 ≤ m) : Registers m := registers hm (initial m) false

def frame (s : ParserCall.Tapes m) (mask : Fin m → Word)
    (matrix : Fin m → List (Option (Fin m))) (out : Word) : Tapes m
  | .inl k => s k
  | .inr (.inl (.mask i)) => mask i
  | .inr (.inl (.matrix i)) => matrix i
  | .inr (.inr (.inr (.collect .output))) => out
  | _ => []

def commandsOnly (cmds : List (EliminationParserSpec.Command m)) : ParserCall.Tapes m
  | .inr _ => cmds
  | _ => []

noncomputable def keys (m : Nat) : List (Stack m) := Finset.univ.toList

noncomputable def cleanFailure (hm : 3 ≤ m) : Proc m :=
  Cleanup.finish (keys m) output id (reset hm) [true, false]

noncomputable def finish (hm : 3 ≤ m) [NeZero m] : Proc m :=
  Procedure.choose (fun v => RowMachine.failed v.1.2.2.1) (cleanFailure hm)
    ((emit m).seq (Procedure.atom (load (fun _ => reset hm) halt)))

noncomputable def procedure (hm : 3 ≤ m) [NeZero m] : Proc m :=
  (parse m).seq (Procedure.choose (fun v => v.1.1.2)
    ((initializeChart hm).seq ((rows hm).seq (finish hm)))
    (Procedure.atom halt))

variable {K L : Type}
variable {Γ : K → Type} {Δ : L → Type}

private theorem install_eq (e : K ↪ L) (symbol : ∀ k, Γ k ≃ Δ (e k))
    (pre out : (j : L) → List (Δ j)) (small : (k : K) → List (Γ k))
    (on : ∀ k, (small k).map (symbol k) = out (e k))
    (off : ∀ j, (∀ k, e k ≠ j) → pre j = out j) :
    TypedCall.install e symbol pre small = out := by
  funext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := h
    exact (TypedCall.install_on e symbol pre small k).trans (on k)
  · exact (TypedCall.install_off e symbol pre small (fun k hk => h ⟨k, hk⟩)).trans
      (off j (fun k hk => h ⟨k, hk⟩))

end Assembly

namespace Assembly

open Control
open EliminationParser.ParserMachine (initial accepted rejected initialTapes)

variable {m : Nat}

private theorem parse_install (base s : ParserCall.Tapes m) :
    TypedCall.install (parserKeys m) parserAlphabet
      (frame base (fun _ => []) (fun _ => []) []) s =
        frame s (fun _ => []) (fun _ => []) [] := by
  apply install_eq
  · intro k
    exact List.map_id _
  · rintro (k | k | k | k) hk
    · exact (hk k rfl).elim
    · cases k <;> rfl
    · rfl
    · cases k with
      | collect k => cases k <;> rfl
      | _ => rfl

theorem parse_runs (hm : 3 ≤ m) (s t : ParserCall.Tapes m) (a b : ParserCall.Regs m) {n : Nat}
    (h : (ParserCall.procedure m).Runs (a, s) (b, t) n) :
    (parse m).Runs
      (registers hm a false, frame s (fun _ => []) (fun _ => []) [])
      (registers hm b false, frame t (fun _ => []) (fun _ => []) []) n := by
  have hr := TypedCall.procedure_runs (parserKeys m) parserAlphabet parserRegs
    (ParserCall.procedure m) (frame s (fun _ => []) (fun _ => []) [])
    (((none, none), RowMachine.reset hm, EmitChart.reset), false) h
  simpa only [parse, parse_install, parserRegs, registers, Equiv.coe_fn_symm_mk] using hr

theorem firstFrame (hm : 3 ≤ m) (w : Word) :
    WordMachine.wordStore input (inputSymbol m) (reset hm) w =
      (registers hm (initial m) false, frame (initialTapes m w) (fun _ => []) (fun _ => []) []) := by
  rw [WordMachine.wordStore_eq_update]
  apply Prod.ext
  · rfl
  funext k
  rcases k with (k | ⟨⟩) | k | k | k
  · cases k <;> simp [input, inputSymbol, parserKey, initialTapes, EliminationParser.ParserMachine.extend, frame,
      EliminationParser.ParserMachine.input]
    exact List.map_id _
  · simp [input, inputSymbol, parserKey, initialTapes, EliminationParser.ParserMachine.extend, frame,
      EliminationParser.ParserMachine.input]
  · cases k <;> simp [input, parserKey, EliminationParser.ParserMachine.input, frame]
  · simp [input, parserKey, EliminationParser.ParserMachine.input, frame]
  · cases k <;> simp [input, parserKey, EliminationParser.ParserMachine.input, frame]
    rename_i k
    cases k <;> rfl

private theorem init_install_start (P : PrimeSpace) (cmds : List (EliminationParserSpec.Command m)) :
    let s := frame (ParserCall.parsedTapes P cmds) (fun _ => []) (fun _ => []) []
    TypedCall.install (initKeys m) initAlphabet s (InitChart.start P m).2 = s := by
  dsimp only
  apply install_eq
  · rintro ⟨i, k⟩
    cases k with
    | core k => cases k <;> rfl
    | mask => rfl
    | header => exact List.map_id _
  · intro j _
    rfl

private theorem init_install_output (hm : 3 ≤ m) (P : PrimeSpace)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (cmds : List (EliminationParserSpec.Command m)) :
    TypedCall.install (initKeys m) initAlphabet
      (frame (ParserCall.parsedTapes P cmds) (fun _ => []) (fun _ => []) [])
      (InitChart.output hm P allowed).2 =
    frame (commandsOnly cmds) (BlockMachine.slotMask (initialDense P))
      (BlockMachine.slotMatrix hm allowed (initialDense P)) [] := by
  apply install_eq
  · rintro ⟨i, k⟩
    cases k with
    | mask =>
      change ((InitChart.output hm P allowed).2 (i, .mask)).map id =
        BlockMachine.slotMask (initialDense P) i
      rw [List.map_id, InitChart.output_mask]
    | header =>
      change ((InitChart.output hm P allowed).2 (i, .header)).map id = []
      rw [List.map_id, InitChart.output_scratch hm allowed i .header (by decide) (by decide)]
    | core k =>
      cases k with
      | matrix =>
        change ((InitChart.output hm P allowed).2 (i, .core .matrix)).map id =
          BlockMachine.slotMatrix hm allowed (initialDense P) i
        rw [List.map_id, InitChart.output_matrix]
      | _ =>
        change ((InitChart.output hm P allowed).2 (i, .core _)).map id = []
        rw [List.map_id, InitChart.output_scratch hm allowed i _ (by decide) (by decide)]
  · rintro ((k | ⟨⟩) | k | k | k) hk
    · cases k with
      | header i => exact (hk (i, .header) rfl).elim
      | _ => rfl
    · rfl
    · cases k with
      | mask i => exact (hk (i, .mask) rfl).elim
      | matrix i => exact (hk (i, .core .matrix) rfl).elim
      | _ => rfl
    · rfl
    · cases k with
      | collect k => cases k <;> rfl
      | _ => rfl

theorem init_runs (hm : 3 ≤ m) (P : PrimeSpace) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (cmds : List (EliminationParserSpec.Command m)) (N : Nat)
    (hd : ∀ p : P.primes, P.dimension p ≤ N) :
    (initializeChart hm).Runs
      (registers hm (accepted m) false,
        frame (ParserCall.parsedTapes P cmds) (fun _ => []) (fun _ => []) [])
      (registers hm (accepted m) false,
        frame (commandsOnly cmds) (BlockMachine.slotMask (initialDense P))
          (BlockMachine.slotMatrix hm allowed (initialDense P)) [])
      ((InitChart.timeBound m).eval N) := by
  have hr := TypedCall.procedure_runs (initKeys m) initAlphabet initRegs (InitChart.program hm)
    (frame (ParserCall.parsedTapes P cmds) (fun _ => []) (fun _ => []) [])
    ((accepted m, RowMachine.reset hm, EmitChart.reset), false)
    (InitChart.runs hm P allowed N hd)
  rw [init_install_start, init_install_output] at hr
  rw [InitChart.timeBound_eval]
  exact hr

end Assembly

namespace Assembly

open Control
open EliminationParserSpec (Command)

variable {m : Nat} {P : PrimeSpace}

private theorem install_rows_frame
    (masks masks' : Fin m → Word) (matrices matrices' : Fin m → List (Option (Fin m)))
    (cmds cmds' : List (Command m)) :
    TypedCall.install (rowKeys m) rowAlphabet
      (frame (commandsOnly cmds) masks matrices [])
      (RowMachine.tapes masks' matrices' cmds' [] []) =
      frame (commandsOnly cmds') masks' matrices' [] := by
  apply install_eq
  · intro k
    cases k with
    | mask i => exact List.map_id _
    | matrix i => exact List.map_id _
    | commands => exact List.map_id _
    | coefficients | reverse | work _ => rfl
  · intro k hk
    rcases k with k | k
    · rcases k with k | ⟨⟩
      · rfl
      · exact (hk .commands rfl).elim
    · rcases k with k | k
      · cases k with
        | mask i => exact (hk (.mask i) rfl).elim
        | matrix i => exact (hk (.matrix i) rfl).elim
        | commands | coefficients | reverse | work _ => rfl
      · rcases k with k | k
        · rfl
        · cases k with
          | collect c => cases c <;> rfl
          | _ => rfl

theorem rows_runs (hm : 3 ≤ m) (allowed : ∀ p ∈ P.primes, p ∣ m - 1)
    (C C' : DenseChart P) (cmds : List (Command m)) (bad : Bool) {t : Nat}
    (hr : (RowMachine.procedure hm).Runs
      (RowMachine.phase hm (BlockMachine.slotMask C) (BlockMachine.slotMatrix hm allowed C)
        cmds [] none false)
      (RowMachine.phase hm (BlockMachine.slotMask C') (BlockMachine.slotMatrix hm allowed C')
        [] [] none bad) t) :
    (rows hm).Runs
      (registers hm (EliminationParser.ParserMachine.accepted m) false,
        frame (commandsOnly cmds) (BlockMachine.slotMask C) (BlockMachine.slotMatrix hm allowed C) [])
      (registers hm (EliminationParser.ParserMachine.accepted m) bad,
        frame (fun _ => []) (BlockMachine.slotMask C') (BlockMachine.slotMatrix hm allowed C') []) t := by
  let pre := frame (commandsOnly cmds) (BlockMachine.slotMask C) (BlockMachine.slotMatrix hm allowed C) []
  have h := TypedCall.procedure_runs (rowKeys m) rowAlphabet rowRegs (RowMachine.procedure hm) pre
    ((EliminationParser.ParserMachine.accepted m, (none, none), EmitChart.reset), false) hr
  have he : commandsOnly (m := m) [] = fun _ => [] := by
    funext k
    cases k <;> rfl
  simpa only [rows, registers, RowMachine.phase, RowMachine.reset, rowRegs, Equiv.coe_fn_symm_mk,
    pre, Prod.fst, Prod.snd, install_rows_frame, he] using h

end Assembly


namespace Assembly

open Control Turing.TM2.Stmt

variable {m : Nat}

def outputSymbol (m : Nat) : Alphabet m (output (m := m)) ≃ Bool := Equiv.refl Bool

theorem frame_empty_output (w : Word) :
    frame (m := m) (fun _ => []) (fun _ => []) (fun _ => []) w =
      Function.update (fun k : Stack m => ([] : List (Alphabet m k))) (output (m := m)) (w.map (outputSymbol m).symm) := by
  funext k
  by_cases hk : k = output
  · subst k
    rw [Function.update_self]
    exact (List.map_id _).symm
  · rw [Function.update_of_ne hk]
    rcases k with k | k | k | k
    · rfl
    · cases k <;> rfl
    · rfl
    · cases k with
      | collect k => cases k <;> first | rfl | exact (hk rfl).elim
      | _ => rfl

private theorem install_emit (s : ParserCall.Tapes m) (ms newMask : Fin m → Word)
    (mat newMatrix : Fin m → List (Option (Fin m))) (oldOut out : Word) :
    TypedCall.install (emitKeys m) emitAlphabet (frame s ms mat oldOut)
      (EmitChart.store newMask newMatrix (fun _ => []) [] [] out).2 =
        frame s newMask newMatrix out := by
  apply install_eq
  · intro k
    cases k with
    | collect k =>
      cases k with
      | mask i => exact List.map_id _
      | output => exact List.map_id _
      | _ => rfl
    | matrix i => exact List.map_id _
    | _ => rfl
  · intro k off
    rcases k with k | k | k | k
    · rfl
    · cases k with
      | mask i => exact (off (.collect (.mask i)) rfl).elim
      | matrix i => exact (off (.matrix i) rfl).elim
      | _ => rfl
    · rfl
    · cases k with
      | collect k =>
        cases k with
        | output => exact (off (.collect .output) rfl).elim
        | _ => rfl
      | _ => rfl

private theorem finish_reset_runs (hm : 3 ≤ m) (s : Tapes m) (v : Registers m) :
    (Procedure.atom (Γ := Alphabet m) (load (fun _ => reset hm) halt)).Runs (v, s)
      (reset hm, s) 1 :=
  Procedure.atom_runs _ rfl

noncomputable def finishTime (m : Nat) : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  EmitChart.timeBound m + Polynomial.C (keys m).length * ((X + 1)^2 + 1) + 5

private theorem finishTime_eval (m N : Nat) :
    (finishTime m).eval N =
      (EmitChart.timeBound m).eval N + (keys m).length * ((N + 1)^2 + 1) + 5 := by
  simp [finishTime]

theorem finish_success_runs (hm : 3 ≤ m) [NeZero m] {P : PrimeSpace}
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (N : Nat)
    (hN : (encodeSpace P).length ≤ N) :
    (finish hm).Runs (registers hm (EliminationParser.ParserMachine.accepted m) false,
      frame (fun _ => []) (BlockMachine.slotMask C) (BlockMachine.slotMatrix hm allowed C) [])
      (WordMachine.wordStore output (outputSymbol m) (reset hm)
        (true :: true :: encodeDenseChart C)) ((finishTime m).eval N) := by
  let ps := EliminationParser.ParserMachine.accepted m
  let chartTapes : Tapes m := frame (fun _ => []) (BlockMachine.slotMask C) (BlockMachine.slotMatrix hm allowed C) []
  let w := true :: true :: encodeDenseChart C
  have hraw := EmitChart.runs hm allowed C N hN
  have hrun := TypedCall.procedure_runs (emitKeys m) emitAlphabet emitRegs (EmitChart.proc m)
    chartTapes ((ps, (none, none), RowMachine.reset hm false), false) hraw
  change (emit m).Runs
    (registers hm ps false, TypedCall.install (emitKeys m) emitAlphabet chartTapes
      (EmitChart.store (EmitChart.slotMask C) (BlockMachine.slotMatrix hm allowed C) (fun _ => []) [] [] []).2)
    (registers hm ps false, TypedCall.install (emitKeys m) emitAlphabet chartTapes
      (EmitChart.store (fun _ => []) (fun _ => []) (fun _ => []) [] [] w).2) _ at hrun
  unfold chartTapes at hrun
  rw [install_emit, install_emit, EmitChart.slotMask_eq] at hrun
  have hreset := finish_reset_runs hm
    (frame (m := m) (fun _ => []) (fun _ => []) (fun _ => []) w) (registers hm ps false)
  have hseq := Procedure.seq_runs hrun hreset
  have htest :
      RowMachine.failed
        (registers hm ps false, frame (fun _ => []) (BlockMachine.slotMask C)
          (BlockMachine.slotMatrix hm allowed C) []).1.1.2.2.1 = false := rfl
  have hfinish := Procedure.choose_false
    (test := fun v : Registers m => RowMachine.failed v.1.2.2.1)
    (p := cleanFailure hm) htest hseq
  change (finish hm).Runs _ _ _ at hfinish
  rw [frame_empty_output] at hfinish
  rw [WordMachine.wordStore_eq_update]
  apply hfinish.weaken
  rw [finishTime_eval]
  omega

theorem finish_failure_runs (hm : 3 ≤ m) [NeZero m] {P : PrimeSpace}
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (C : DenseChart P) (N : Nat)
    (hN : ∀ p : P.primes, P.dimension p ≤ N) :
    (finish hm).Runs (registers hm (EliminationParser.ParserMachine.accepted m) true,
      frame (fun _ => []) (BlockMachine.slotMask C) (BlockMachine.slotMatrix hm allowed C) [])
      (WordMachine.wordStore output (outputSymbol m) (reset hm) [true, false])
      ((finishTime m).eval N) := by
  let ps := EliminationParser.ParserMachine.accepted m
  let chartTapes : Tapes m := frame (fun _ => []) (BlockMachine.slotMask C) (BlockMachine.slotMatrix hm allowed C) []
  have hn : (keys m).Nodup := Finset.nodup_toList _
  have hall (k : Stack m) : k ∈ keys m := by simp [keys]
  have hrun := Cleanup.finish_runs (keys m) hn hall output id (reset hm) [true, false]
    (registers hm ps true).1 false chartTapes
  change (cleanFailure hm).Runs (registers hm ps true, chartTapes) _ _ at hrun
  have htest : RowMachine.failed (registers hm ps true, chartTapes).1.1.2.2.1 = true := rfl
  have hfinish := Procedure.choose_true
    (test := fun v : Registers m => RowMachine.failed v.1.2.2.1)
    (q := (emit m).seq (Procedure.atom (load (fun _ => reset hm) halt))) htest hrun
  change (finish hm).Runs _ _ _ at hfinish
  rw [WordMachine.wordStore_eq_update]
  change (finish hm).Runs (registers hm ps true, chartTapes)
    (reset hm, Function.update (fun k : Stack m => ([] : List (Alphabet m k))) (output (m := m)) ([true, false].map (outputSymbol m).symm)) _
  apply hfinish.weaken
  have hb : N ≤ (N + 1)^2 := by
    rw [pow_two]
    exact (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hl (k : Stack m) : (chartTapes k).length ≤ (N + 1)^2 := by
    rcases k with k | k | k | k
    · exact Nat.zero_le _
    · cases k with
      | mask i => exact (BlockMachine.slotMask_length_le C N hN i).trans hb
      | matrix i => exact BlockMachine.slotMatrix_length_le hm allowed C N hN i
      | _ => exact Nat.zero_le _
    · exact Nat.zero_le _
    · cases k with
      | collect k => cases k <;> exact Nat.zero_le _
      | _ => exact Nat.zero_le _
  have htime := Cleanup.time_le (keys m) chartTapes ((N + 1)^2) (fun k _ => hl k)
  rw [finishTime_eval]
  omega

end Assembly

namespace Assembly

open Control
open Polynomial
open EliminationParser.ParserMachine (initial accepted rejected initialTapes)

variable {m : Nat}

noncomputable def timeBound (m : Nat) (parseTime : Polynomial Nat) : Polynomial Nat :=
  parseTime + InitChart.timeBound m + RowMachine.rowTime m + finishTime m + 2

private theorem space_bound (P : PrimeSpace) (es : List (Equation P)) :
    (encodeSpace P).length ≤ (encodeInput P es).length := by
  simp only [encodeInput, List.length_append]
  omega

private theorem row_count_bound (P : PrimeSpace) (es : List (Equation P)) :
    es.length ≤ (encodeInput P es).length := by
  simp only [encodeInput, List.length_append, unary, List.length_replicate, List.length_singleton]
  omega

theorem complete_runs (hm : 3 ≤ m) [NeZero m] :
    ∃ q : Polynomial Nat, ∀ w,
      (procedure hm).Runs
        (WordMachine.wordStore input (inputSymbol m) (reset hm) w)
        (WordMachine.wordStore output (outputSymbol m) (reset hm) (runWord m w))
        (q.eval w.length) := by
  obtain ⟨parseTime, valid, invalid⟩ := ParserCall.runs m hm
  refine ⟨timeBound m parseTime, ?_⟩
  intro w
  rw [firstFrame]
  cases hd : decode m w with
  | none =>
    have hinvalid := (decode_none_iff w).mp hd
    have hp := parse_runs hm _ _ _ _ (invalid w hinvalid)
    rw [runWord, hd]
    let empty : Tapes m := frame (fun _ => []) (fun _ => []) (fun _ => []) []
    have he : WordMachine.wordStore output (outputSymbol m) (reset hm) [] =
        (reset hm, empty) := by
      unfold empty
      rw [WordMachine.wordStore_eq_update, frame_empty_output]
    rw [he]
    have hs : (Procedure.atom Turing.TM2.Stmt.halt).Runs (reset hm, empty)
        (reset hm, empty) 1 := Procedure.atom_runs _ rfl
    have hb := Procedure.choose_false
      (test := fun v : Registers m => v.1.1.2)
      (p := (initializeChart hm).seq ((rows hm).seq (finish hm))) (by rfl) hs
    have hr := Procedure.seq_runs hp hb
    apply hr.weaken
    simp only [timeBound, eval_add, eval_ofNat]
    omega
  | some r =>
    have he := decode_sound hd
    subst w
    let N := (encodeInput r.space r.equations).length
    let cmds := EliminationParserSpec.encodeCommands m hm r.allowed r.equations
    have hspace : (encodeSpace r.space).length ≤ N := space_bound r.space r.equations
    have hdim (p : r.space.primes) : r.space.dimension p ≤ N :=
      (EliminationParser.dimension_le_encodeSpace r.space p).trans hspace
    have hrows : r.equations.length ≤ N := row_count_bound r.space r.equations
    have hp := parse_runs hm _ _ _ _ (valid r.space r.equations r.allowed)
    have hi := init_runs hm r.space r.allowed cmds N hdim
    obtain ⟨chart, bad, hchart, hr⟩ := RowMachine.rows_runs_bounded hm r.allowed
      (initialDense r.space) r.equations N hdim hrows
    have hfold :
        denseEliminate r.space r.equations = if bad then none else some chart :=
      hchart.symm
    have hw : runWord m (encodeInput r.space r.equations) =
        if bad then [true, false] else true :: true :: encodeDenseChart chart := by
      rw [runWord, decode_encode r]
      change (true :: (match denseEliminate r.space r.equations with
        | none => [false] | some C => true :: encodeDenseChart C)) = _
      rw [hfold]
      cases bad <;> rfl
    have hf : (finish hm).Runs
        (registers hm (accepted m) bad,
          frame (fun _ => []) (BlockMachine.slotMask chart)
            (BlockMachine.slotMatrix hm r.allowed chart) [])
        (WordMachine.wordStore output (outputSymbol m) (reset hm)
          (runWord m (encodeInput r.space r.equations))) ((finishTime m).eval N) := by
      rw [hw]
      cases bad
      · exact finish_success_runs hm r.allowed chart N hspace
      · exact finish_failure_runs hm r.allowed chart N hdim
    have hl := rows_runs hm r.allowed (initialDense r.space) chart cmds bad hr
    have hc := Procedure.seq_runs hi (Procedure.seq_runs hl hf)
    have hb := Procedure.choose_true (test := fun v : Registers m => v.1.1.2)
      (q := Procedure.atom Turing.TM2.Stmt.halt) (by rfl) hc
    have hall := Procedure.seq_runs hp hb
    apply hall.weaken
    change _ ≤ (timeBound m parseTime).eval N
    simp only [timeBound, eval_add, eval_ofNat]
    dsimp only [N]
    omega

theorem wordTime (m : Nat) (hm : 3 ≤ m) : TimeModelSpec.polyTime id id (runWord m) := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨time, hr⟩ := complete_runs hm
  exact WordMachine.polyTime_of_runs (procedure hm) input output (fun k => inferInstance)
    (reset hm) (inputSymbol m) (outputSymbol m) (runWord m) time hr

end Assembly

theorem wordSubroutine : EliminationWordsSpec.WordSubroutine :=
  wordSubroutine_of_time Assembly.wordTime

end TopicsUA.CSP.Runtime.EliminationWords
