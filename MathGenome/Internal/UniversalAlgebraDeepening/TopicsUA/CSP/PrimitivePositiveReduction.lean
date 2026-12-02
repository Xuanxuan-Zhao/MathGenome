import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PrimitivePositiveReduction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.EqualityElimination
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PrimitivePositive
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.PrimitivePositiveReduction

universe u v w x

open TimeModelSpec (unary)
open PrimitivePositiveReductionSpec
open EqualityEliminationSpec (eliminate)

open Gadgets

namespace Gadgets

variable {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
variable (G : Gadgets L M d) (I : Instance M)

private theorem holds_iff {D : Template.{u, v} L} {r n : Nat}
    (φ : PPFormula L r) (put : Fin (r + φ.numExists) → Fin n) (a : Fin n → D.Carrier) :
    (∀ atom ∈ φ.atoms, atom.Holds D (a ∘ put)) ↔
      (∀ c ∈ relations φ put, a ∘ c.2 ∈ D.Rel c.1) ∧
      (∀ p ∈ equalities φ put, a p.1 = a p.2) := by
  constructor
  · intro h
    constructor
    · intro c hc
      obtain ⟨atom, ha, he⟩ := List.mem_filterMap.mp hc
      cases atom with
      | relation t =>
        simp only [Option.some.injEq] at he
        subst c
        exact h _ ha
      | equal => contradiction
    · intro p hp
      obtain ⟨atom, ha, he⟩ := List.mem_filterMap.mp hp
      cases atom with
      | relation => contradiction
      | equal i j =>
        simp only [Option.some.injEq] at he
        subst p
        exact h _ ha
  · rintro ⟨hr, he⟩ atom ha
    cases atom with
    | relation t => exact hr ⟨t.1, put ∘ t.2⟩ (List.mem_filterMap.mpr ⟨_, ha, rfl⟩)
    | equal i j => exact he (put i, put j) (List.mem_filterMap.mpr ⟨_, ha, rfl⟩)

private theorem assembly_iff {D : Template.{u, v} L} (a : Fin (G.numVars I) → D.Carrier) :
    (Specs.satisfies (G.assemble I).base D a ∧
      ∀ p ∈ (G.assemble I).equalities, a p.1 = a p.2) ↔
    (∀ i, ∀ atom ∈ G.domain.atoms, atom.Holds D (a ∘ G.domainSlot I i)) ∧
    (∀ (k : Fin I.constraints.length)
      (atom : PPAtom L (M.arity I.constraints[k].1 * d + (G.relation I.constraints[k].1).numExists)),
      atom ∈ (G.relation I.constraints[k].1).atoms →
        atom.Holds D (a ∘ G.relationSlot I k)) ∧
    (∀ k p, a (G.glue I k p).1 = a (G.glue I k p).2) := by
  constructor
  · rintro ⟨hr, he⟩
    refine ⟨fun i => (holds_iff _ _ _).mpr ⟨?_, ?_⟩,
      fun k => (holds_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro c hc
      exact hr c (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩))
    · intro p hp
      exact he p (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩))
    · intro c hc
      exact hr c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hc⟩))
    · intro p hp
      exact he p (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_append_left _ hp⟩))
    · intro k p
      exact he _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_append_right _ (List.mem_ofFn.mpr ⟨finProdFinEquiv p,
          congrArg (G.glue I k) (finProdFinEquiv.symm_apply_apply p)⟩)⟩))
  · rintro ⟨hd, hr, hg⟩
    constructor
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
        exact ((holds_iff _ _ _).mp (hd i)).1 c hi
      · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hc
        exact ((holds_iff _ _ _).mp (hr k)).1 c hk
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
        exact ((holds_iff _ _ _).mp (hd i)).2 p hi
      · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hp
        rcases List.mem_append.mp hk with hk | hk
        · exact ((holds_iff _ _ _).mp (hr k)).2 p hk
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hk
          exact hg k (finProdFinEquiv.symm j)

private theorem extend_assignments {D : Template.{u, v} L}
    (f : Fin I.numVars → Fin (d + G.domain.numExists) → D.Carrier)
    (g : (k : Fin I.constraints.length) →
      Fin (M.arity I.constraints[k].1 * d + (G.relation I.constraints[k].1).numExists) →
      D.Carrier) :
    ∃ a : Fin (G.numVars I) → D.Carrier,
      (∀ i, a ∘ G.domainSlot I i = f i) ∧ (∀ k, a ∘ G.relationSlot I k = g k) := by
  classical
  let defaultValue : D.Carrier := Classical.choice D.nonemptyCarrier
  let fill (o : Fin (I.numVars + I.constraints.length)) (j : Fin G.width) : D.Carrier :=
    Fin.addCases
      (fun i => if h : j.val < d + G.domain.numExists then f i ⟨j.val, h⟩ else defaultValue)
      (fun k => if h : j.val < M.arity I.constraints[k].1 * d +
          (G.relation I.constraints[k].1).numExists then g k ⟨j.val, h⟩ else defaultValue) o
  refine ⟨fun t => fill (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2, ?_, ?_⟩
  · intro i
    funext j
    change fill (finProdFinEquiv.symm (finProdFinEquiv _)).1
      (finProdFinEquiv.symm (finProdFinEquiv _)).2 = f i j
    rw [Equiv.symm_apply_apply]
    simp [fill, j.isLt]
  · intro k
    funext j
    change fill (finProdFinEquiv.symm (finProdFinEquiv _)).1
      (finProdFinEquiv.symm (finProdFinEquiv _)).2 = g k j
    rw [Equiv.symm_apply_apply]
    simp [fill]

private theorem satisfiable_iff {D : Template.{u, v} L} {E : Template.{w, x} M}
    (P : InterpretationData D E) (G : Gadgets L M P.dimension) (I : Instance M)
    (hSurj : Function.Surjective P.map)
    (hd : ∀ t, G.domain.Satisfies D t ↔ t ∈ P.domain)
    (hr : ∀ s t, (G.relation s).Satisfies D t ↔ t ∈ P.pullback (E.Rel s))
    : Specs.satisfiable (eliminate (G.assemble I)) D ↔ I.Satisfiable E := by
  rw [EqualityElimination.satisfiable_iff (G.assemble I) D]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨hDom, hRel, hGlue⟩ := (assembly_iff G I a).mp ha
    let block (i : Fin I.numVars) : Fin P.dimension → D.Carrier := a ∘ G.repSlot I i
    have hm (i : Fin I.numVars) : block i ∈ P.domain :=
      (hd (block i)).mp ⟨a ∘ G.domainSlot I i, rfl, hDom i⟩
    refine ⟨fun i => P.map ⟨block i, hm i⟩, ?_⟩
    intro c hc
    obtain ⟨k, hk⟩ := List.get_of_mem hc
    change I.constraints[k] = c at hk
    subst c
    let t := a ∘ G.relationSlot I k ∘ Fin.castAdd (G.relation I.constraints[k].1).numExists
    have ht : t ∈ P.pullback (E.Rel I.constraints[k].1) :=
      (hr _ t).mp ⟨a ∘ G.relationSlot I k, rfl, hRel k⟩
    obtain ⟨hmem, ht⟩ := ht
    have hb (i : Fin (M.arity I.constraints[k].1)) :
        (fun j => t (finProdFinEquiv (i, j))) = block (I.constraints[k].2 i) :=
      funext fun j => hGlue k (i, j)
    convert ht using 1
    funext i
    exact congrArg P.map (Subtype.ext (hb i).symm)
  · rintro ⟨a, ha⟩
    classical
    let repr (i : Fin I.numVars) : P.domain := Classical.choose (hSurj (a i))
    have hrepr (i : Fin I.numVars) : P.map (repr i) = a i :=
      Classical.choose_spec (hSurj (a i))
    have fexists (i : Fin I.numVars) := (hd (repr i).val).mpr (repr i).property
    let t (k : Fin I.constraints.length) (q : Fin (M.arity I.constraints[k].1 * P.dimension)) :
        D.Carrier :=
      (repr (I.constraints[k].2 (finProdFinEquiv.symm q).1)).val (finProdFinEquiv.symm q).2
    have ht (k : Fin I.constraints.length) (i : Fin (M.arity I.constraints[k].1)) :
        (fun j => t k (finProdFinEquiv (i, j))) = (repr (I.constraints[k].2 i)).val := by
      funext j
      simp only [t, Equiv.symm_apply_apply]
    have gexists (k : Fin I.constraints.length) : (G.relation I.constraints[k].1).Satisfies D (t k) := by
      apply (hr _ _).mpr
      have hmem (i : Fin (M.arity I.constraints[k].1)) :
          (fun j => t k (finProdFinEquiv (i, j))) ∈ P.domain := by
        rw [ht]
        exact (repr _).property
      refine ⟨hmem, ?_⟩
      have heq (i : Fin (M.arity I.constraints[k].1)) :
          P.map ⟨fun j => t k (finProdFinEquiv (i, j)), hmem i⟩ = a (I.constraints[k].2 i) :=
        (congrArg P.map (Subtype.ext (ht k i))).trans (hrepr _)
      change (fun i => P.map ⟨_, hmem i⟩) ∈ E.Rel I.constraints[k].1
      simp only [heq]
      exact ha _ (List.getElem_mem k.isLt)
    choose f hf hfH using fexists
    choose g hg hgH using gexists
    obtain ⟨b, hbD, hbR⟩ := extend_assignments G I f g
    refine ⟨b, (assembly_iff G I b).mpr ⟨?_, ?_, ?_⟩⟩
    · intro i
      rw [hbD]
      exact hfH i
    · intro k
      rw [hbR]
      exact hgH k
    · intro k p
      have hl := congrFun (hbR k) (Fin.castAdd _ (finProdFinEquiv p))
      have hh := congrFun (hbD (I.constraints[k].2 p.1)) (Fin.castAdd _ p.2)
      have hx := congrFun (hg k) (finProdFinEquiv p)
      have hy := congrFun (hf (I.constraints[k].2 p.1)) p.2
      change (b ∘ G.relationSlot I k) _ = (b ∘ G.domainSlot I (I.constraints[k].2 p.1)) _
      exact hl.trans (hx.trans ((congrFun (ht k p.1) p.2).trans (hy.symm.trans hh.symm)))

/-- Encode the assembly for the equality-elimination stage. An empty word
signals that decoding the source failed. -/
private noncomputable def assemblyWord (eD : SymbolEnumeration L) (eE : SymbolEnumeration M)
    (G : Gadgets L M d) (w : Word) : Word :=
  match decodeInstance eE w with
  | none => []
  | some I => EqualityEliminationSpec.encode eD (G.assemble I)

/-- Semantic reduction on all words. A failure to decode is represented by the
empty target word, which is rejected for every fixed target template. -/
private noncomputable def reduce (eD : SymbolEnumeration L) (eE : SymbolEnumeration M)
    (G : Gadgets L M d) (w : Word) : Word :=
  match decodeInstance eE w with
  | none => []
  | some I => encodeInstance eD (eliminate (G.assemble I))

private theorem reduce_correct {D : Template.{u, v} L} {E : Template.{w, x} M}
    (eD : SymbolEnumeration L) (eE : SymbolEnumeration M)
    (P : InterpretationData D E) (G : Gadgets L M P.dimension)
    (hSurj : Function.Surjective P.map)
    (hd : ∀ t, G.domain.Satisfies D t ↔ t ∈ P.domain)
    (hr : ∀ s t, (G.relation s).Satisfies D t ↔ t ∈ P.pullback (E.Rel s))
    (w : Word) :
    CspLanguage eE E w ↔ CspLanguage eD D (reduce eD eE G w) := by
  unfold reduce
  cases hw : decodeInstance eE w with
  | none => simp [CspLanguage, hw, TimeModelSpec.decodeInstance]
  | some J =>
    have h := satisfiable_iff P G J hSurj hd hr
    rw [cspLanguage_encode]
    change (∃ J', decodeInstance eE w = some J' ∧ J'.Satisfiable E) ↔
      Specs.satisfiable (eliminate (G.assemble J)) D
    rw [hw]
    simpa using h.symm

end Gadgets

section MachineComposition

open StackProgram
open scoped StackProgram
open private transform_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.EqualityElimination

private theorem step_length_le (op : Operation) (s : Memory) (k : Register) :
    (op.run s k).length ≤ (s k).length + 1 := by
  cases op with
  | push j b =>
    by_cases e : k = j <;> simp [Operation.run, e]
  | pop j =>
    by_cases e : k = j <;> simp [Operation.run, e]
    omega
  | move a b =>
    cases h : s a with
    | nil => simp [Operation.run, h]
    | cons x xs =>
      by_cases ha : k = a <;> by_cases hb : k = b <;>
        simp [Operation.run, h, Function.update_apply, ha, hb] <;> grind
  | copyTop a b =>
    cases h : s a with
    | nil => simp [Operation.run, h]
    | cons x xs =>
      by_cases e : k = b <;> simp [Operation.run, h, e]

private theorem execution_length_le {p : Program} {s t : Memory} {n : Nat}
    (h : Executes p s t n) (k : Register) : (t k).length ≤ (s k).length + n := by
  induction h with
  | operation op s => exact step_length_le op s k
  | seq _ _ h₁ h₂ => omega
  | yes _ _ ih | no _ _ ih => omega
  | done => omega
  | next _ _ _ h₁ h₂ => omega

private theorem eval_monotone (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x y h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial n a =>
    intro x y h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)

private def equalityProgram (arities : List Nat) : Program :=
  EqualityClassMachine.classStage ;;ₛ EqualityScopeMachine.program arities

private theorem equalityProgram_exec (arities : List Nat) :
    ∃ bound : Polynomial Nat,
      HasPolynomialExecution (equalityProgram arities)
        (EqualityWordSemanticsSpec.transform arities) bound := by
  obtain ⟨q, hq⟩ := EqualityScopeMachine.executes arities
  refine ⟨EqualityClassMachineSpec.timeBound + q, ?_⟩
  intro w
  obtain ⟨hrest, hcount, htable, hwidth, hrepr, hmem, _, _⟩ :=
    EqualityClassMachine.classStage_sizes w
  let p := EqualityWordSemanticsSpec.readPrefix w
  let xs := EqualityWordSemanticsSpec.labels p.numVars p.edges
  let rs := EqualityWordSemanticsSpec.representatives xs
  have hsize (x : Nat) (hx : x ∈ xs) : x ≤ w.length :=
    (hwidth x hx).le.trans (hcount ▸ htable)
  have hc := EqualityClassMachine.classStage_exec w
  have hs := hq w.length p.rest xs rs hrest htable (hrepr.trans htable)
    hsize (fun x hx => hsize x (hmem x hx))
  rw [Polynomial.eval_add]
  exact hc.seq hs

private theorem reduce_polyTime_of_assembly {L : Signature.{u}} {M : Signature.{w}}
    {d : Nat} (eD : SymbolEnumeration L) (eE : SymbolEnumeration M)
    (G : Gadgets L M d) (p : Program) (b : Polynomial Nat)
    (runAssembly : ∀ w, ExecutesWithin p (input w)
      (input (Gadgets.assemblyWord eD eE G w)) (b.eval w.length)) :
    PolyTime id id (Gadgets.reduce eD eE G) := by
  let arities := EqualityWordSemantics.arityTable eD
  obtain ⟨q, hq⟩ := equalityProgram_exec arities
  refine polyTime_of_execution
    (p ;;ₛ .branch (.nonempty source) (equalityProgram arities) (popBit source))
    (Gadgets.reduce eD eE G) (b + (Polynomial.C 2 + q.comp (Polynomial.X + b))) ?_
  intro w
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have ha := runAssembly w
  set a := Gadgets.assemblyWord eD eE G w with hdef
  have hlen : a.length ≤ w.length + b.eval w.length := by
    obtain ⟨t, ht, h⟩ := ha
    have hb : a.length ≤ w.length + t := by
      simpa [input, source] using execution_length_le h source
    omega
  change ExecutesWithin _ _ _ (b.eval w.length + (2 + q.eval (w.length + b.eval w.length)))
  refine ha.seq ?_
  cases hd : decodeInstance eE w with
  | none =>
    have he : a = [] := by simp [hdef, Gadgets.assemblyWord, hd]
    have hout : Gadgets.reduce eD eE G w = [] := by simp [Gadgets.reduce, hd]
    rw [he, hout]
    have h := popBit_exec source (input [])
    have htest : (Test.nonempty source).run (input []) = false := rfl
    have hpop : Executes (popBit source) (input []) (output []) 1 := by
      convert h using 1
      funext k
      simp [input, output, source, Function.update_apply]
    exact (ExecutesWithin.no htest hpop.within).weaken (by omega)
  | some I =>
    have he : a = EqualityEliminationSpec.encode eD (G.assemble I) := by
      simp [hdef, Gadgets.assemblyWord, hd]
    have hn : a ≠ [] := by
      rw [he]
      simp [EqualityEliminationSpec.encode, unary]
    have htest : (Test.nonempty source).run (input a) = true := by
      cases e : a with
      | nil => exact (hn e).elim
      | cons b bs => rfl
    have hout : EqualityWordSemanticsSpec.transform arities a =
        Gadgets.reduce eD eE G w := by
      rw [he]
      refine (transform_encode eD (G.assemble I)).trans ?_
      simp [Gadgets.reduce, hd]
    rw [← hout]
    have ht : q.eval a.length ≤ q.eval (w.length + b.eval w.length) := eval_monotone q hlen
    exact (ExecutesWithin.yes htest ((hq a).weaken ht)).weaken (by omega)

end MachineComposition

section AssemblyMachine

open StackProgram
open scoped StackProgram
open private takeNumber_form from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.UnaryStackPrograms
open private readUnary_encode readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private abbrev ones (n : Nat) : Word := List.replicate n true
private abbrev put := @Function.update Register (fun _ => Word) inferInstance
private abbrev invalid : Register := 26

/-- Read a unary field. A missing terminator sets the sticky error flag. -/
private def readField (dst : Register) : Program :=
  transfer (.bit source true) dst ;;ₛ
    .branch (.nonempty source) (popBit source) (pushBit invalid true)

private def readNumber (w : Word) : Nat × Word :=
  (TimeModelSpec.readUnary w).getD (w.length, [])

private theorem readField_exec (dst : Register) (hs : dst ≠ source)
    (s : Memory) :
    let r := TimeModelSpec.readUnary (s source)
    let (n, tail) := readNumber (s source)
    let t := put (put s source tail) dst (ones n ++ s dst)
    Executes (readField dst) s
      (if r.isSome then t else put t invalid (true :: t invalid)) (2 * n + 3) := by
  have transferOnes (n : Nat) (tail : Word)
      (h : s source = ones n ++ tail) (ht : tail.head? ≠ some true) :
      Executes (transfer (.bit source true) dst) s
        (put (put s source tail) dst (ones n ++ s dst)) (2 * n + 1) := by
    have hn : (Test.bit source true).accept tail.head? = false := by
      simpa [Test.accept, beq_eq_false_iff_ne] using ht
    simpa only [Test.reg, List.reverse_replicate, List.length_replicate] using
      transfer_exec (.bit source true) dst hs.symm s (ones n) tail h
        (fun b hb => by rw [(List.mem_replicate.mp hb).2]; rfl) hn
  generalize he : takeNumber (s source) = q
  obtain ⟨n, tail⟩ := q
  have h := takeNumber_form (s source)
  rw [he] at h
  rcases h with h | ⟨h, e⟩
  · change s source = unary n ++ tail at h
    have hr : TimeModelSpec.readUnary (s source) = some (n, tail) := by
      rw [h, readUnary_encode]
    have hpre : s source = ones n ++ false :: tail := by simpa [unary] using h
    have r := transferOnes n (false :: tail) hpre (by simp)
    let t := put (put s source (false :: tail)) dst (ones n ++ s dst)
    have ht : t source = false :: tail := by simp [t, Function.update_of_ne hs.symm]
    have hyes : (Test.nonempty source).run t = true := by
      simp [Test.run, Test.reg, Test.accept, ht]
    have hp := popBit_exec source t
    rw [ht, List.tail_cons] at hp
    have heq : put t source tail = put (put s source tail) dst (ones n ++ s dst) := by
      simp [t, Function.update_comm hs.symm, Function.update_idem]
    change Executes (popBit source) t (put t source tail) 1 at hp
    rw [heq] at hp
    simpa [hr, readField, readNumber, Nat.add_assoc] using r.seq (Executes.yes hyes hp)
  · change s source = ones n at h
    change tail = [] at e
    subst tail
    have hnil (m : Nat) : TimeModelSpec.readUnary (ones m) = none := by
      induction m with
      | zero => rfl
      | succ m ih => simp [List.replicate_succ, TimeModelSpec.readUnary, ih]
    have hr : TimeModelSpec.readUnary (s source) = none := by rw [h, hnil]
    have hlen : (s source).length = n := by simp [h]
    have r := transferOnes n [] (by simpa using h) (by simp)
    let t := put (put s source []) dst (ones n ++ s dst)
    have ht : t source = [] := by simp [t, Function.update_of_ne hs.symm]
    have hno : (Test.nonempty source).run t = false := by
      simp [Test.run, Test.reg, Test.accept, ht]
    simpa [hr, hlen, readField, readNumber, t, Nat.add_assoc] using
      r.seq (Executes.no hno (pushBit_exec invalid true t))

/-- Append a unary index with fixed local offset to a reversed output stream. -/
private def emitOffset (base dst : Register) (offset : Nat) : Program :=
  copy base dst ;;ₛ loadNat dst offset ;;ₛ pushBit dst false

private theorem emitOffset_exec {base dst : Register}
    (hbd : base ≠ dst) (hbc : base ≠ copyBuffer) (hdc : dst ≠ copyBuffer)
    (hds : dst ≠ skip) (s : Memory) (n offset : Nat)
    (hbase : s base = ones n) (hbuf : s copyBuffer = []) (hskip : s skip = []) :
    Executes (emitOffset base dst offset) s
      (put s dst ((unary (offset + n)).reverse ++ s dst))
      (5 * n + offset + 4) := by
  let t := put s dst (ones n ++ s dst)
  have r₁ : Executes (copy base dst) s t (5 * n + 2) := by
    simpa only [copy, t, hbase, List.length_replicate] using
      copyOnto_exec hbd hbc hdc s hbuf
  have ht : t skip = [] := by simpa only [t, Function.update_of_ne hds.symm] using hskip
  let u := put s dst (ones (offset + n) ++ s dst)
  have r₂ : Executes (loadNat dst offset) t u (offset + 1) := by
    simpa only [u, t, Function.update_self, Function.update_idem,
      List.replicate_add, List.append_assoc] using loadNat_exec dst hds offset t ht
  have r₃ : Executes (pushBit dst false) u
      (put s dst ((unary (offset + n)).reverse ++ s dst)) 1 := by
    simpa [u, unary] using pushBit_exec dst false u
  have hcost : 5 * n + 2 + (offset + 1 + 1) = 5 * n + offset + 4 := by omega
  simpa only [emitOffset, hcost] using r₁.seq (r₂.seq r₃)

private def counted (counter : Register) (body : Program) : Program :=
  .loop (.nonempty counter) (popBit counter ;;ₛ body)

private theorem counted_exec (counter : Register) (body : Program) (n cost : Nat)
    (state : Nat → Memory) (hc : ∀ i ≤ n, state i counter = ones i)
    (step : ∀ i < n, ExecutesWithin body
      (put (state (i + 1)) counter (ones i)) (state i) cost) :
    ExecutesWithin (counted counter body) (state n) (state 0) ((2 + cost) * n + 1) := by
  induction n with
  | zero =>
    have htest : (Test.nonempty counter).run (state 0) = false := by
      simp [Test.run, Test.reg, Test.accept, hc 0 (by omega)]
    exact (Executes.done htest : Executes (counted counter body) _ _ 1).within
  | succ n ih =>
    have htest : (Test.nonempty counter).run (state (n + 1)) = true := by
      simp [Test.run, Test.reg, Test.accept, hc (n + 1) (by omega), List.replicate_succ]
    have hp : Executes (popBit counter) (state (n + 1))
        (put (state (n + 1)) counter (ones n)) 1 := by
      simpa only [hc (n + 1) (by omega), List.replicate_succ, List.tail_cons] using
        popBit_exec counter (state (n + 1))
    have hbody := hp.within.seq (step n (by omega))
    have htail := ih (fun i h => hc i (by omega)) (fun i h => step i (by omega))
    have h := ExecutesWithin.next htest hbody htail
    have hcost : 1 + (1 + cost) + ((2 + cost) * n + 1) = (2 + cost) * (n + 1) + 1 := by
      rw [Nat.mul_succ]
      omega
    simpa only [counted, hcost] using h

private def dispatch (selector : Register) : List Program → Program
  | [] => clear selector ;;ₛ pushBit invalid true
  | p :: ps => .branch (.empty selector) p (popBit selector ;;ₛ dispatch selector ps)

private theorem dispatch_exec (selector : Register) (ps : List Program)
    (s : Memory) (j : Nat) (hs : s selector = ones j)
    (t : Memory) (cost : Nat)
    (h : match ps[j]? with
      | some p => ExecutesWithin p (put s selector []) t cost
      | none => t = put (put s selector []) invalid (true :: (put s selector []) invalid)) :
    ExecutesWithin (dispatch selector ps) s t (2 * j + cost + 3) := by
  induction ps generalizing s j with
  | nil =>
    simp only [List.getElem?_nil] at h
    subst t
    have hc : Executes (clear selector) s (put s selector []) (2 * j + 1) := by
      simpa only [hs, List.length_replicate] using clear_exec selector s
    exact (hc.within.seq (pushBit_exec invalid true _).within).weaken (by omega)
  | cons p ps ih =>
    cases j with
    | zero =>
      have ht : (Test.empty selector).run s = true := by
        simp [Test.run, Test.reg, Test.accept, hs]
      simp only [List.getElem?_cons_zero] at h
      have he : put s selector [] = s := update_empty s selector hs
      rw [he] at h
      exact (ExecutesWithin.yes ht h).weaken (by omega)
    | succ j =>
      let s' := put s selector (ones j)
      have hp : Executes (popBit selector) s s' 1 := by
        simpa only [s', hs, List.replicate_succ, List.tail_cons] using popBit_exec selector s
      have ht : (Test.empty selector).run s = false := by
        simp [Test.run, Test.reg, Test.accept, hs, List.replicate_succ]
      have h' := ih s' j (by simp [s']) (by
        simpa only [List.getElem?_cons_succ, s', Function.update_idem] using h)
      exact (ExecutesWithin.no ht (hp.within.seq h')).weaken (by omega)

private abbrev blockBase : Register := 27
private abbrev domainCount : Register := 28
private abbrev scaledIndex : Register := 29
private abbrev availableIndices : Register := 30
private abbrev outputRelationCount : Register := 31

private def programs (ps : List Program) : Program :=
  ps.foldr Program.seq noAction

private theorem programs_exec {α : Type*} (xs : List α)
    (code : α → Program) (effect : α → Memory → Memory)
    (cost : Nat) (P : Memory → Prop) (s : Memory)
    (hP : P s) (hskip : ∀ t, P t → t skip = [])
    (hstep : ∀ x ∈ xs, ∀ t, P t →
      P (effect x t) ∧ ExecutesWithin (code x) t (effect x t) cost) :
    P (xs.foldl (fun t x => effect x t) s) ∧
      ExecutesWithin (programs (xs.map code)) s
        (xs.foldl (fun t x => effect x t) s) (cost * xs.length + 1) := by
  induction xs generalizing s with
  | nil =>
    refine ⟨hP, ?_⟩
    have h := popBit_exec skip s
    rw [hskip s hP, List.tail_nil, update_empty s skip (hskip s hP)] at h
    simpa [programs] using h.within
  | cons x xs ih =>
    obtain ⟨ht, hx⟩ := hstep x List.mem_cons_self s hP
    obtain ⟨hf, hr⟩ := ih (effect x s) ht
      (fun y hy => hstep y (List.mem_cons_of_mem _ hy))
    refine ⟨hf, ?_⟩
    have h := hx.seq hr
    simpa only [programs, List.foldr_cons, List.map_cons, List.foldl_cons, List.length_cons,
      Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

private theorem clearPrograms_exec (ks : List Register) (s : Memory) (B : Nat)
    (hskip : s skip = []) (hsize : ∀ k, (s k).length ≤ B) :
    ExecutesWithin (programs (ks.map clear)) s (fun k => if k ∈ ks then [] else s k)
      ((2 * B + 1) * ks.length + 1) := by
  let P (t : Memory) := t skip = [] ∧ ∀ k, (t k).length ≤ B
  have h := (programs_exec ks clear (fun k t => put t k []) (2 * B + 1)
    P s ⟨hskip, hsize⟩ (fun _ ht => ht.1) (by
      intro k hk t ht
      refine ⟨⟨?_, ?_⟩, (clear_exec k t).within.weaken (by have := ht.2 k; omega)⟩
      · by_cases e : skip = k <;> simp [e, ht.1]
      · intro j
        by_cases e : j = k <;> simp [e, ht.2])).2
  have he (ks : List Register) (s : Memory) :
      ks.foldl (fun t k => put t k []) s = fun k => if k ∈ ks then [] else s k := by
    induction ks generalizing s with
    | nil => simp
    | cons k ks ih =>
      rw [List.foldl_cons, ih]
      funext j
      by_cases h₁ : j ∈ ks <;> by_cases h₂ : j = k <;>
        simp [h₁, h₂]
  exact he ks s ▸ h

private theorem emitOffsets_exec {base dst : Register}
    (hbd : base ≠ dst) (hbc : base ≠ copyBuffer) (hdc : dst ≠ copyBuffer)
    (hds : dst ≠ skip) (s : Memory) (n limit : Nat) (offsets : List Nat)
    (hbase : s base = ones n) (hbuf : s copyBuffer = []) (hskip : s skip = [])
    (hoff : ∀ i ∈ offsets, i ≤ limit) :
    ExecutesWithin (programs (offsets.map (emitOffset base dst))) s
      (put s dst ((offsets.flatMap (fun i => unary (i + n))).reverse ++ s dst))
      ((5 * n + limit + 4) * offsets.length + 1) := by
  let P (t : Memory) := t base = ones n ∧ t copyBuffer = [] ∧ t skip = []
  let f (i : Nat) (t : Memory) := put t dst ((unary (i + n)).reverse ++ t dst)
  have h := (programs_exec offsets (emitOffset base dst) f (5 * n + limit + 4)
    P s ⟨hbase, hbuf, hskip⟩ (fun _ ht => ht.2.2) (by
      intro i hi t ht
      refine ⟨⟨?_, ?_, ?_⟩, (emitOffset_exec hbd hbc hdc hds t n i
        ht.1 ht.2.1 ht.2.2).within.weaken (by have := hoff i hi; omega)⟩
      · simpa [f, Function.update_of_ne hbd] using ht.1
      · simpa [f, Function.update_of_ne hdc.symm] using ht.2.1
      · simpa [f, Function.update_of_ne hds.symm] using ht.2.2)).2
  have he (offsets : List Nat) (t : Memory) :
      offsets.foldl (fun t i => f i t) t =
        put t dst ((offsets.flatMap (fun i => unary (i + n))).reverse ++ t dst) := by
    induction offsets generalizing t with
    | nil => simp [Function.update_eq_self]
    | cons i is ih => simp [ih, f, List.reverse_append, List.append_assoc]
  exact he offsets s ▸ h

private def writeEdge (base₁ base₂ : Register) (i j : Nat) : Program :=
  emitOffset base₁ reverseEdges i ;;ₛ emitOffset base₂ reverseEdges j ;;ₛ pushBit edgeCount true

private theorem writeEdge_exec {base₁ base₂ : Register}
    (h₁ : base₁ ≠ reverseEdges) (h₂ : base₂ ≠ reverseEdges)
    (hb₁ : base₁ ≠ copyBuffer) (hb₂ : base₂ ≠ copyBuffer)
    (s : Memory) (n₁ n₂ i j : Nat)
    (hn₁ : s base₁ = ones n₁) (hn₂ : s base₂ = ones n₂)
    (hbuf : s copyBuffer = []) (hskip : s skip = []) :
    Executes (writeEdge base₁ base₂ i j) s
      (put (put s reverseEdges ((unary (i + n₁) ++ unary (j + n₂)).reverse ++ s reverseEdges))
        edgeCount (true :: s edgeCount)) (5 * n₁ + 5 * n₂ + i + j + 9) := by
  let t := put s reverseEdges ((unary (i + n₁)).reverse ++ s reverseEdges)
  have r₁ := emitOffset_exec h₁ hb₁ (by decide) (by decide) s n₁ i hn₁ hbuf hskip
  have ht : t base₂ = ones n₂ := by simpa [t, Function.update_of_ne h₂] using hn₂
  have htb : t copyBuffer = [] := by
    simpa only [t, Function.update_of_ne (by decide : copyBuffer ≠ reverseEdges)] using hbuf
  have hts : t skip = [] := by
    simpa only [t, Function.update_of_ne (by decide : skip ≠ reverseEdges)] using hskip
  have r₂ := emitOffset_exec h₂ hb₂ (by decide) (by decide) t n₂ j ht htb hts
  let u := put t reverseEdges ((unary (j + n₂)).reverse ++ t reverseEdges)
  have r₃ := pushBit_exec edgeCount true u
  have ht' : u edgeCount = s edgeCount := by
    simp only [u, t, Function.update_of_ne (by decide : edgeCount ≠ reverseEdges)]
  have hu : u = put s reverseEdges
      ((unary (i + n₁) ++ unary (j + n₂)).reverse ++ s reverseEdges) := by
    simp [u, t, List.reverse_append, List.append_assoc]
  have hcost : (5 * n₁ + i + 4) + ((5 * n₂ + j + 4) + 1) =
      5 * n₁ + 5 * n₂ + i + j + 9 := by omega
  rw [ht'] at r₃
  simpa only [writeEdge, hcost, hu] using r₁.seq (r₂.seq r₃)

private def writeAtom {L : Signature.{u}} (eD : SymbolEnumeration L) {n : Nat}
    (atom : PPAtom L n) : Program :=
  match atom with
  | .equal i j => writeEdge blockBase blockBase i.val j.val
  | .relation c =>
    loadNat reverseResult (eD c.1).val ;;ₛ pushBit reverseResult false ;;ₛ
      programs ((List.ofFn c.2).map fun i => emitOffset blockBase reverseResult i.val) ;;ₛ
      pushBit outputRelationCount true

private def atomEffect {L : Signature.{u}} (eD : SymbolEnumeration L) {n : Nat}
    (base : Nat) (atom : PPAtom L n) (s : Memory) : Memory :=
  match atom with
  | .equal i j =>
    put (put s reverseEdges
      ((unary (i.val + base) ++ unary (j.val + base)).reverse ++ s reverseEdges))
      edgeCount (true :: s edgeCount)
  | .relation c =>
    put (put s reverseResult
      ((unary (eD c.1).val ++ (List.ofFn c.2).flatMap
        (fun i => unary (i.val + base))).reverse ++ s reverseResult))
      outputRelationCount (true :: s outputRelationCount)

private def atomCost (L : Signature.{u}) (B n : Nat) : Nat :=
  10 * B + 2 * n + Fintype.card L.Symbol + 10 + (5 * B + n + 4) * maxArity L

private theorem writeAtom_exec {L : Signature.{u}} (eD : SymbolEnumeration L) {n : Nat}
    (a : PPAtom L n) (s : Memory) (base B : Nat)
    (hbase : s blockBase = ones base) (hb : base ≤ B)
    (hbuf : s copyBuffer = []) (hskip : s skip = []) :
    ExecutesWithin (writeAtom eD a) s (atomEffect eD base a s) (atomCost L B n) := by
  cases a with
  | equal i j =>
    refine (writeEdge_exec (by decide) (by decide) (by decide) (by decide)
      s base base i.val j.val hbase hbase hbuf hskip).within.weaken ?_
    have hi := i.isLt
    have hj := j.isLt
    unfold atomCost
    omega
  | relation c =>
    let l := (eD c.1).val
    let t := put s reverseResult (ones l ++ s reverseResult)
    let u := put s reverseResult ((unary l).reverse ++ s reverseResult)
    have h₁ := loadNat_exec reverseResult (by decide) l s hskip
    have h₂ : Executes (pushBit reverseResult false) t u 1 := by
      simpa [t, u, unary] using pushBit_exec reverseResult false t
    let is := (List.ofFn c.2).map Fin.val
    have hi (i : Nat) (h : i ∈ is) : i ≤ n := by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      exact j.isLt.le
    have h₃ := emitOffsets_exec (base := blockBase) (dst := reverseResult)
      (by decide) (by decide) (by decide) (by decide) u base n is
      (by simpa only [u, Function.update_of_ne (by decide : blockBase ≠ reverseResult)] using hbase)
      (by simpa only [u, Function.update_of_ne (by decide : copyBuffer ≠ reverseResult)] using hbuf)
      (by simpa only [u, Function.update_of_ne (by decide : skip ≠ reverseResult)] using hskip) hi
    let v := put u reverseResult ((is.flatMap (fun i => unary (i + base))).reverse ++ u reverseResult)
    have h₄ := pushBit_exec outputRelationCount true v
    have hvc : v outputRelationCount = s outputRelationCount := by
      simp only [v, u, Function.update_of_ne (by decide : outputRelationCount ≠ reverseResult)]
    rw [hvc] at h₄
    have hv : v = put s reverseResult
        ((unary l ++ (List.ofFn c.2).flatMap (fun i => unary (i.val + base))).reverse ++
          s reverseResult) := by
      simp only [v, u, is, List.flatMap_map, List.reverse_append, List.append_assoc,
        Function.update_self, Function.update_idem]
    have hrun := h₁.within.seq (h₂.within.seq (h₃.seq h₄.within))
    have hlen : is.length ≤ maxArity L := by
      simpa only [is, List.length_map, List.length_ofFn, TimeModelSpec.maxArity] using
        (Finset.le_sup (f := L.arity) (Finset.mem_univ c.1))
    have hmul := Nat.mul_le_mul (show 5 * base + n + 4 ≤ 5 * B + n + 4 by omega) hlen
    have hl := (eD c.1).isLt
    have htime : l + 1 + (1 + (((5 * base + n + 4) * is.length + 1) + 1)) ≤ atomCost L B n := by
      unfold atomCost
      dsimp only [l]
      omega
    simpa [writeAtom, atomEffect, is, List.map_map, Function.comp_def, hv, l] using hrun.weaken htime

/-- Read an index and multiply it by the constant block width. In the same
scan, remove one marker from the copied variable count per index marker. -/
private def scanIndex (width : Nat) : Program :=
  readField lookupIndex ;;ₛ copy varCount availableIndices ;;ₛ
  counted lookupIndex (popBit availableIndices ;;ₛ loadNat scaledIndex width) ;;ₛ
  .branch (.empty availableIndices) (pushBit invalid true) noAction ;;ₛ
  clear availableIndices

private theorem scaleIndex_exec (width i n : Nat) (s : Memory)
    (hi : s lookupIndex = ones i) (hn : s availableIndices = ones n)
    (hbase : s scaledIndex = []) (hs : s skip = []) :
    ExecutesWithin (counted lookupIndex (popBit availableIndices ;;ₛ loadNat scaledIndex width)) s
      (put (put (put s lookupIndex []) availableIndices (ones (n - i)))
        scaledIndex (ones (width * i))) ((width + 4) * i + 1) := by
  let f (k : Nat) := put (put (put s lookupIndex (ones k)) availableIndices
    (ones (n - (i - k)))) scaledIndex (ones (width * (i - k)))
  have hcounter (k : Nat) (_ : k ≤ i) : f k lookupIndex = ones k := by
    simp (disch := decide) [f, Function.update_of_ne]
  have hf : f i = s := by
    simp only [f, Nat.sub_self, Nat.sub_zero, Nat.mul_zero, List.replicate_zero,
      ← hi, ← hn, ← hbase, Function.update_eq_self]
  have hstep (k : Nat) (hk : k < i) :
      ExecutesWithin (popBit availableIndices ;;ₛ loadNat scaledIndex width)
        (put (f (k + 1)) lookupIndex (ones k)) (f k) (width + 2) := by
    let t := put (f (k + 1)) lookupIndex (ones k)
    let u := put t availableIndices (ones (n - (i - k)))
    have hcount : t availableIndices = ones (n - (i - (k + 1))) := by
      simp (disch := decide) [t, f, Function.update_of_ne]
    have hsub : n - (i - (k + 1)) - 1 = n - (i - k) := by omega
    have h₁ : Executes (popBit availableIndices) t u 1 := by
      simpa only [u, hcount, List.tail_replicate, hsub] using popBit_exec availableIndices t
    have hskip : u skip = [] := by simp (disch := decide) [u, t, f, Function.update_of_ne, hs]
    have h₂ := loadNat_exec scaledIndex (by decide) width u hskip
    have hm : width + width * (i - (k + 1)) = width * (i - k) := by
      conv => rhs; rw [show i - k = (i - (k + 1)) + 1 by omega, Nat.mul_succ, Nat.add_comm]
    have he : put u scaledIndex (ones width ++ u scaledIndex) = f k := by
      have hub : u scaledIndex = ones (width * (i - (k + 1))) := by
        simp (disch := decide) [u, t, f, Function.update_of_ne]
      rw [hub, ← List.replicate_add, hm]
      funext r
      by_cases hb : r = scaledIndex
      · simp [hb, f]
      by_cases ha : r = availableIndices
      · subst r
        simp (disch := decide) [u, f, Function.update_of_ne]
      by_cases hr : r = lookupIndex
      · subst r
        simp (disch := decide) [u, t, f, Function.update_of_ne]
      simp [u, t, f, hb, ha, hr]
    change Executes _ u (put u scaledIndex (ones width ++ u scaledIndex)) _ at h₂
    rw [he] at h₂
    exact (h₁.within.seq h₂.within).weaken (by omega)
  have h := counted_exec lookupIndex _ i (width + 2) f hcounter hstep
  simpa [hf, f, show 2 + (width + 2) = width + 4 by omega] using h

private theorem scanIndex_exec (width n : Nat) (s : Memory)
    (hn : s varCount = ones n) (hi : s lookupIndex = [])
    (ha : s availableIndices = []) (hb : s scaledIndex = [])
    (hc : s copyBuffer = []) (hs : s skip = []) :
    let r := TimeModelSpec.readUnary (s source)
    let (i, rest) := readNumber (s source)
    ∃ t, ExecutesWithin (scanIndex width) s t ((width + 6) * i + 7 * n + 12) ∧
      t source = rest ∧ t scaledIndex = ones (width * i) ∧
      t lookupIndex = [] ∧ t availableIndices = [] ∧
      (t invalid = [] ↔ s invalid = [] ∧ r.isSome = true ∧ i < n) ∧
      ∀ k, k ∉ [source, scaledIndex, invalid, lookupIndex, availableIndices] → t k = s k := by
  have hr := readField_exec lookupIndex (by decide) s
  generalize he : readNumber (s source) = q at hr ⊢
  obtain ⟨i, rest⟩ := q
  dsimp only at hr ⊢
  let r := TimeModelSpec.readUnary (s source)
  let p := put (put s source rest) lookupIndex (ones i)
  let t := if r.isSome then p else put p invalid (true :: p invalid)
  have h₁ : Executes (readField lookupIndex) s t (2 * i + 3) := by
    simpa only [p, t, hi, List.append_nil] using hr
  have ht (k : Register) (hh : k ≠ source) (hl : k ≠ lookupIndex) (hv : k ≠ invalid) :
      t k = s k := by
    unfold t
    split <;> simp [p, hh, hl, hv]
  have hti : t lookupIndex = ones i := by
    unfold t
    split <;> simp (disch := decide) [p, Function.update_of_ne]
  have hts : t source = rest := by
    unfold t
    split <;> simp (disch := decide) [p, Function.update_of_ne]
  have htv : t invalid = [] ↔ s invalid = [] ∧ r.isSome = true := by
    unfold t
    split <;> simp (disch := decide) [p, Function.update_of_ne, *]
  let u := put t availableIndices (ones n)
  have h₂ : Executes (copy varCount availableIndices) t u (5 * n + 2) := by
    have hn' := (ht varCount (by decide) (by decide) (by decide)).trans hn
    have ha' := (ht availableIndices (by decide) (by decide) (by decide)).trans ha
    have hc' := (ht copyBuffer (by decide) (by decide) (by decide)).trans hc
    simpa only [copy, u, hn', ha', List.length_replicate, List.append_nil] using
      copyOnto_exec (src := varCount) (dst := availableIndices)
        (by decide) (by decide) (by decide) t hc'
  let v := put (put (put u lookupIndex []) availableIndices (ones (n - i)))
    scaledIndex (ones (width * i))
  have h₃ : ExecutesWithin (counted lookupIndex (popBit availableIndices ;;ₛ loadNat scaledIndex width))
      u v ((width + 4) * i + 1) :=
    scaleIndex_exec width i n u
      (by simpa only [u, Function.update_of_ne (by decide : lookupIndex ≠ availableIndices)] using hti)
      (by simp [u])
      (by simpa only [u, Function.update_of_ne (by decide : scaledIndex ≠ availableIndices)] using
        (ht scaledIndex (by decide) (by decide) (by decide)).trans hb)
      (by simpa only [u, Function.update_of_ne (by decide : skip ≠ availableIndices)] using
        (ht skip (by decide) (by decide) (by decide)).trans hs)
  have hv (k : Register) (ha : k ≠ availableIndices) (hl : k ≠ lookupIndex) (hb : k ≠ scaledIndex) :
      v k = t k := by simp [v, u, ha, hl, hb]
  have hcount : v availableIndices = ones (n - i) := by
    simp (disch := decide) [v, Function.update_of_ne]
  let z := if i < n then v else put v invalid (true :: v invalid)
  have h₄ : Executes (.branch (.empty availableIndices) (pushBit invalid true) noAction) v z 2 := by
    by_cases h : i < n
    · have hnz : n - i ≠ 0 := by omega
      have htest : (Test.empty availableIndices).run v = false := by
        simp [Test.run, Test.reg, Test.accept, hcount, hnz]
      have hskip : v skip = [] := (hv skip (by decide) (by decide) (by decide)).trans
        ((ht skip (by decide) (by decide) (by decide)).trans hs)
      have hnop := popBit_exec skip v
      rw [hskip, List.tail_nil, update_empty v skip hskip] at hnop
      simpa only [z, ite_eq_left h] using Executes.no htest hnop
    · have hz : n - i = 0 := by omega
      have htest : (Test.empty availableIndices).run v = true := by
        simp [Test.run, Test.reg, Test.accept, hcount, hz]
      simpa only [z, ite_eq_right h] using Executes.yes htest (pushBit_exec invalid true v)
  let out := put z availableIndices []
  have hz (k : Register) (h : k ≠ invalid) : z k = v k := by
    unfold z
    split <;> simp [h]
  have h₅ : Executes (clear availableIndices) z out (2 * (n - i) + 1) := by
    simpa only [out, hz availableIndices (by decide), hcount, List.length_replicate] using
      clear_exec availableIndices z
  refine ⟨out, ?_, ?_, ?_, ?_, by simp [out], ?_, ?_⟩
  · have hcost : (width + 4) * i + 2 * i = (width + 6) * i := by rw [← Nat.add_mul]
    refine (h₁.within.seq (h₂.within.seq (h₃.seq (h₄.within.seq h₅.within)))).weaken ?_
    omega
  · simpa only [out, Function.update_of_ne (by decide : source ≠ availableIndices),
      hz source (by decide), hv source (by decide) (by decide) (by decide)] using hts
  · simp (disch := decide) [out, hz scaledIndex (by decide), v, Function.update_of_ne]
  · simp (disch := decide) [out, hz lookupIndex (by decide), v, Function.update_of_ne]
  · have hvi := hv invalid (by decide) (by decide) (by decide)
    by_cases h : i < n
    · simpa [out, z, h, hvi, Function.update_of_ne (by decide : invalid ≠ availableIndices)]
        using htv
    · simp [out, z, h, Function.update_of_ne (by decide : invalid ≠ availableIndices)]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rcases hk with ⟨hs, hb, hv', hi, ha⟩
    simpa only [out, Function.update_of_ne ha, hz k hv', hv k ha hi hb] using ht k hs hi hv'

private def writeGlue (width d i : Nat) : Program :=
  scanIndex width ;;ₛ
  programs ((List.range d).map fun j => writeEdge blockBase scaledIndex (j + d * i) j) ;;ₛ
  clear scaledIndex

open EqualityWordSemanticsSpec (Edge Scope edgeWord scopeWord numberedScope)

private def appendRecords (es : List Edge) (cs : List Scope) (s : Memory) : Memory :=
  put (put (put (put s reverseEdges ((es.flatMap edgeWord).reverse ++ s reverseEdges))
    edgeCount (ones es.length ++ s edgeCount)) reverseResult ((cs.flatMap scopeWord).reverse ++ s reverseResult))
    outputRelationCount (ones cs.length ++ s outputRelationCount)

private theorem appendRecords_frame (es : List Edge) (cs : List Scope) (s : Memory)
    (r : Register) (h : r ∉ [reverseEdges, edgeCount, reverseResult, outputRelationCount]) :
    appendRecords es cs s r = s r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp [appendRecords, h₁, h₂, h₃, h₄]

private theorem appendRecords_nil (s : Memory) : appendRecords [] [] s = s := by
  simp [appendRecords, Function.update_eq_self]

private theorem appendRecords_append (es fs : List Edge) (cs ds : List Scope) (s : Memory) :
    appendRecords (es ++ fs) (cs ++ ds) s = appendRecords fs ds (appendRecords es cs s) := by
  funext r
  by_cases h₁ : r = reverseEdges
  · subst r
    simp (disch := decide) [appendRecords, Function.update_of_ne, List.reverse_append, List.append_assoc]
  by_cases h₂ : r = edgeCount
  · subst r
    simp (disch := decide) only [appendRecords, Function.update_self, Function.update_of_ne,
      List.length_append]
    simp only [ones, Nat.add_comm es.length fs.length, List.replicate_add, List.append_assoc]
  by_cases h₃ : r = reverseResult
  · subst r
    simp (disch := decide) [appendRecords, Function.update_of_ne, List.reverse_append, List.append_assoc]
  by_cases h₄ : r = outputRelationCount
  · subst r
    simp (disch := decide) only [appendRecords, Function.update_self, Function.update_of_ne,
      List.length_append]
    simp only [ones, Nat.add_comm cs.length ds.length, List.replicate_add, List.append_assoc]
  simp [appendRecords, h₁, h₂, h₃, h₄]

private def atomEdges {L : Signature.{u}} {n : Nat} (b : Nat) :
    PPAtom L n → List Edge
  | .equal i j => [(i.val + b, j.val + b)]
  | .relation _ => []

private def atomScopes {L : Signature.{u}} {n : Nat} (eD : SymbolEnumeration L) (b : Nat) :
    PPAtom L n → List Scope
  | .equal _ _ => []
  | .relation c => [((eD c.1).val, (List.ofFn c.2).map (fun i => i.val + b))]

private theorem atomEffect_eq {L : Signature.{u}} (eD : SymbolEnumeration L) {n : Nat}
    (b : Nat) (a : PPAtom L n) (s : Memory) :
    atomEffect eD b a s = appendRecords (atomEdges b a) (atomScopes eD b a) s := by
  cases a with
  | equal i j =>
    funext k
    by_cases h₁ : k = reverseResult
    · subst k
      simp (disch := decide) [atomEffect, atomEdges, atomScopes, appendRecords, Function.update_of_ne]
    by_cases h₂ : k = outputRelationCount
    · subst k
      simp (disch := decide) [atomEffect, atomEdges, atomScopes, appendRecords, Function.update_of_ne]
    simp [atomEffect, atomEdges, atomScopes, appendRecords, edgeWord, h₁, h₂]
  | relation c =>
    simp only [atomEffect, atomEdges, atomScopes, appendRecords, List.flatMap_nil,
      scopeWord, EqualityWordSemanticsSpec.numerals, List.length_nil, List.replicate_zero,
      List.nil_append, List.reverse_nil, Function.update_eq_self, List.flatMap_cons,
      List.append_nil, List.flatMap_map, List.length_cons,
      List.replicate_succ]
    rfl


private theorem writeAtoms_exec {L : Signature.{u}} (eD : SymbolEnumeration L) {n : Nat}
    (as : List (PPAtom L n)) (s : Memory) (b B : Nat)
    (hbase : s blockBase = ones b) (hb : b ≤ B)
    (hbuf : s copyBuffer = []) (hskip : s skip = []) :
    ExecutesWithin (programs (as.map (writeAtom eD))) s
      (appendRecords (as.flatMap (atomEdges b)) (as.flatMap (atomScopes eD b)) s)
      (atomCost L B n * as.length + 1) := by
  let P (t : Memory) := t blockBase = ones b ∧ t copyBuffer = [] ∧ t skip = []
  have h := (programs_exec as (writeAtom eD) (fun a t =>
    appendRecords (atomEdges b a) (atomScopes eD b a) t) (atomCost L B n) P s
    ⟨hbase, hbuf, hskip⟩ (fun _ h => h.2.2) (by
      intro a _ t ht
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · exact (appendRecords_frame _ _ _ _ (by decide)).trans ht.1
      · exact (appendRecords_frame _ _ _ _ (by decide)).trans ht.2.1
      · exact (appendRecords_frame _ _ _ _ (by decide)).trans ht.2.2
      · simpa only [atomEffect_eq] using writeAtom_exec eD a t b B ht.1 hb ht.2.1 ht.2.2)).2
  have he (xs : List (PPAtom L n)) (t : Memory) :
      xs.foldl (fun t a => appendRecords (atomEdges b a) (atomScopes eD b a) t) t =
        appendRecords (xs.flatMap (atomEdges b)) (xs.flatMap (atomScopes eD b)) t := by
    induction xs generalizing t with
    | nil => simp [appendRecords_nil]
    | cons a as ih => simp only [List.foldl_cons, List.flatMap_cons, ih, appendRecords_append]
  exact he as s ▸ h

private def glueEdges (width d b coord i : Nat) : List Edge :=
  (List.range d).map fun j => (j + d * coord + b, j + width * i)

private theorem emitGlue_exec (width d coord i b B : Nat) (s : Memory)
    (hb : s blockBase = ones b) (hB : b ≤ B) (hi : s scaledIndex = ones (width * i))
    (hbuf : s copyBuffer = []) (hskip : s skip = []) :
    ExecutesWithin
      (programs ((List.range d).map fun j => writeEdge blockBase scaledIndex (j + d * coord) j))
      s (appendRecords (glueEdges width d b coord i) [] s)
      ((5 * B + 5 * (width * i) + 2 * d + d * coord + 9) * d + 1) := by
  let P (t : Memory) :=
    t blockBase = ones b ∧ t scaledIndex = ones (width * i) ∧ t copyBuffer = [] ∧ t skip = []
  let f (j : Nat) (t : Memory) :=
    appendRecords [(j + d * coord + b, j + width * i)] [] t
  let cost := 5 * B + 5 * (width * i) + 2 * d + d * coord + 9
  have h := (programs_exec (List.range d)
    (fun j => writeEdge blockBase scaledIndex (j + d * coord) j) f cost P s
    ⟨hb, hi, hbuf, hskip⟩ (fun _ ht => ht.2.2.2) (by
      intro j hj t ht
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact (appendRecords_frame _ _ _ _ (by decide)).trans ht.1
      · exact (appendRecords_frame _ _ _ _ (by decide)).trans ht.2.1
      · exact (appendRecords_frame _ _ _ _ (by decide)).trans ht.2.2.1
      · exact (appendRecords_frame _ _ _ _ (by decide)).trans ht.2.2.2
      have hrun := writeEdge_exec (by decide) (by decide) (by decide) (by decide)
        t b (width * i) (j + d * coord) j ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
      have hnorm : f j t = put (put t reverseEdges
          ((unary (j + d * coord + b) ++ unary (j + width * i)).reverse ++ t reverseEdges))
          edgeCount (true :: t edgeCount) := by
        funext k
        by_cases h₁ : k = reverseResult
        · subst k
          simp (disch := decide) [f, appendRecords, Function.update_of_ne]
        by_cases h₂ : k = outputRelationCount
        · subst k
          simp (disch := decide) [f, appendRecords, Function.update_of_ne]
        simp [f, appendRecords, edgeWord, h₁, h₂]
      rw [hnorm]
      have hj' : j < d := List.mem_range.mp hj
      exact hrun.within.weaken (by dsimp [cost]; omega))).2
  have he (xs : List Nat) (t : Memory) : xs.foldl (fun t j => f j t) t =
      appendRecords (xs.map fun j => (j + d * coord + b, j + width * i)) [] t := by
    induction xs generalizing t with
    | nil => simp [appendRecords_nil]
    | cons j js ih =>
      change (js.foldl (fun t j => f j t) (f j t)) =
        appendRecords ([(j + d * coord + b, j + width * i)] ++
          js.map (fun j => (j + d * coord + b, j + width * i))) ([] ++ []) t
      rw [ih, appendRecords_append]
  rw [he, List.length_range] at h
  exact h

private theorem readNumber_length (w : Word) :
    (readNumber w).1 + (readNumber w).2.length ≤ w.length := by
  unfold readNumber
  rw [← takeNumber_eq_readUnary]
  exact takeNumber_length w

private def glueCost (width d coord B : Nat) : Nat :=
  (width + 6) * B + 7 * B + 2 * (width * B) + 13 +
    ((5 * (width * (B + B)) + 5 * (width * B) + 2 * d + d * coord + 9) * d + 1)

private theorem writeGlue_exec (width d coord n b B : Nat) (s : Memory)
    (hn : s varCount = ones n) (hnB : n ≤ B) (hsrc : (s source).length ≤ B)
    (hb : s blockBase = ones b) (hbB : b ≤ width * (B + B))
    (hi : s lookupIndex = []) (ha : s availableIndices = []) (hsc : s scaledIndex = [])
    (hc : s copyBuffer = []) (hs : s skip = []) :
    let (i, rest) := readNumber (s source)
    ∃ flag, ExecutesWithin (writeGlue width d coord) s
      (appendRecords (glueEdges width d b coord i) [] (put (put s source rest) invalid flag))
      (glueCost width d coord B) ∧
      (flag = [] ↔ s invalid = [] ∧ (TimeModelSpec.readUnary (s source)).isSome = true ∧ i < n) := by
  have hrs := scanIndex_exec width n s hn hi ha hsc hc hs
  have hlen := readNumber_length (s source)
  generalize he : readNumber (s source) = q at hrs hlen ⊢
  obtain ⟨i, rest⟩ := q
  dsimp only at hrs hlen ⊢
  obtain ⟨t, hrun, hrest, hidx, hlookup, havail, hflag, hframe⟩ := hrs
  have hsb : t blockBase = ones b := (hframe _ (by decide)).trans hb
  have hcb : t copyBuffer = [] := (hframe _ (by decide)).trans hc
  have hsk : t skip = [] := (hframe _ (by decide)).trans hs
  let es := glueEdges width d b coord i
  let u := appendRecords es [] t
  have hu : u scaledIndex = ones (width * i) := (appendRecords_frame _ _ _ _ (by decide)).trans hidx
  have hemit := emitGlue_exec width d coord i b (width * (B + B)) t hsb hbB hidx hcb hsk
  have hout := clear_exec scaledIndex u
  rw [hu, List.length_replicate] at hout
  -- The scratch cleanup is bounded by the same input length as the scaled index.
  have heq : put u scaledIndex [] = appendRecords es [] (put (put s source rest) invalid (t invalid)) := by
    have ht : put t scaledIndex [] = put (put s source rest) invalid (t invalid) := by
      funext k
      by_cases h₀ : k = scaledIndex
      · subst k
        simp (disch := decide) [Function.update_of_ne, hsc]
      by_cases h₁ : k = source
      · subst k
        simp (disch := decide) [Function.update_of_ne, hrest]
      by_cases h₂ : k = invalid
      · subst k
        simp (disch := decide) [Function.update_of_ne]
      by_cases h₃ : k = lookupIndex
      · subst k
        simp (disch := decide) [Function.update_of_ne, hlookup, hi]
      by_cases h₄ : k = availableIndices
      · subst k
        simp (disch := decide) [Function.update_of_ne, havail, ha]
      have hf := hframe k (by simp [h₀, h₁, h₂, h₃, h₄])
      simp [h₀, h₁, h₂, hf]
    rw [← ht]
    funext k
    by_cases hk : k = scaledIndex
    · subst k
      simp (disch := decide) [u, appendRecords, Function.update_of_ne]
    by_cases h₁ : k = reverseEdges
    · subst k
      simp (disch := decide) [u, appendRecords, Function.update_of_ne]
    by_cases h₂ : k = edgeCount
    · subst k
      simp (disch := decide) [u, appendRecords, Function.update_of_ne]
    by_cases h₃ : k = reverseResult
    · subst k
      simp (disch := decide) [u, appendRecords, Function.update_of_ne]
    by_cases h₄ : k = outputRelationCount
    · subst k
      simp (disch := decide) [u, appendRecords, Function.update_of_ne]
    simp [u, appendRecords, hk, h₁, h₂, h₃, h₄]
  change Executes _ _ (put u scaledIndex []) _ at hout
  rw [heq] at hout
  refine ⟨t invalid, ?_, hflag⟩
  have h_i : i ≤ B := by omega
  have hw := Nat.mul_le_mul_left width h_i
  have hmul : (5 * (width * (B + B)) + 5 * (width * i) + 2 * d + d * coord + 9) * d ≤
      (5 * (width * (B + B)) + 5 * (width * B) + 2 * d + d * coord + 9) * d :=
    Nat.mul_le_mul_right d (by omega)
  have hn' := Nat.mul_le_mul_left (width + 6) h_i
  -- The cost includes clearing the final unary scaled index.
  refine (hrun.seq (hemit.seq hout.within)).weaken ?_
  unfold glueCost
  omega

private theorem appendRecords_update (es : List Edge) (cs : List Scope) (s : Memory)
    (r : Register) (x : Word)
    (h : r ∉ [reverseEdges, edgeCount, reverseResult, outputRelationCount]) :
    appendRecords es cs (put s r x) = put (appendRecords es cs s) r x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [appendRecords, Function.update_of_ne (Ne.symm h₁), Function.update_of_ne (Ne.symm h₂),
    Function.update_of_ne (Ne.symm h₃), Function.update_of_ne (Ne.symm h₄),
    Function.update_comm h₁, Function.update_comm h₂, Function.update_comm h₃, Function.update_comm h₄]

private structure CoordinateScan where
  rest : Word
  edges : List Edge
  valid : Bool

private def scanCoordinates (width d b n : Nat) :
    List Nat → Word → CoordinateScan
  | [], w => ⟨w, [], true⟩
  | coord :: coords, w =>
    let q := readNumber w
    let r := scanCoordinates width d b n coords q.2
    ⟨r.rest, glueEdges width d b coord q.1 ++ r.edges,
      (TimeModelSpec.readUnary w).isSome && decide (q.1 < n) && r.valid⟩

private theorem scanCoordinates_decode (width d b n m : Nat) (coords : List Nat)
    (hm : coords.length = m) (w : Word) :
    let q := scanCoordinates width d b n coords w
    match TimeModelSpec.readTuple (TimeModelSpec.readIndex n) m w with
    | none => q.valid = false
    | some (f, rest) => q.rest = rest ∧ q.valid = true ∧ q.edges =
      (coords.zip (List.ofFn (Fin.val ∘ f))).flatMap
        (fun (i, j) => glueEdges width d b i j) := by
  subst m
  induction coords generalizing w with
  | nil => simp [TimeModelSpec.readTuple, scanCoordinates]
  | cons i coords ih =>
    cases hr : TimeModelSpec.readUnary w with
    | none => simp [scanCoordinates, TimeModelSpec.readTuple, TimeModelSpec.readIndex, hr]
    | some p =>
      obtain ⟨j, rest⟩ := p
      by_cases h : j < n
      · have hi := ih rest
        cases ht : TimeModelSpec.readTuple (TimeModelSpec.readIndex n) coords.length rest with
        | none =>
          simpa [scanCoordinates, TimeModelSpec.readTuple, TimeModelSpec.readIndex,
            readNumber, hr, h, ht] using hi
        | some p =>
          obtain ⟨f, tail⟩ := p
          simp only [ht] at hi
          obtain ⟨hr', hp', he'⟩ := hi
          have hc : (Fin.val ∘ Fin.cons (⟨j, h⟩ : Fin n) f) =
              Fin.cons j (Fin.val ∘ f) := by
            funext k
            refine Fin.cases ?_ (fun i => ?_) k <;> simp
          simp [scanCoordinates, TimeModelSpec.readTuple, TimeModelSpec.readIndex,
            readNumber, hr, h, ht, hr', hp', he', hc, List.ofFn_succ]
          rfl
      · simp [scanCoordinates, TimeModelSpec.readTuple, TimeModelSpec.readIndex,
          readNumber, hr, h]

private theorem glueCost_mono (width d B : Nat) {i j : Nat} (h : i ≤ j) :
    glueCost width d i B ≤ glueCost width d j B := by
  unfold glueCost
  have hm := Nat.mul_le_mul_left d h
  apply Nat.add_le_add_left
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  omega

private theorem writeGlues_exec (width d n b B A : Nat) (coords : List Nat)
    (hcoords : ∀ i ∈ coords, i ≤ A) (s : Memory)
    (hn : s varCount = ones n) (hnB : n ≤ B) (hsrc : (s source).length ≤ B)
    (hb : s blockBase = ones b) (hbB : b ≤ width * (B + B))
    (hi : s lookupIndex = []) (ha : s availableIndices = []) (hsc : s scaledIndex = [])
    (hc : s copyBuffer = []) (hs : s skip = []) :
    let q := scanCoordinates width d b n coords (s source)
    ∃ flag, ExecutesWithin (programs (coords.map (writeGlue width d))) s
      (appendRecords q.edges [] (put (put s source q.rest) invalid flag))
      (glueCost width d A B * coords.length + 1) ∧
      (flag = [] ↔ s invalid = [] ∧ q.valid = true) := by
  induction coords generalizing s with
  | nil =>
    have h := popBit_exec skip s
    rw [hs, List.tail_nil, update_empty s skip hs] at h
    refine ⟨s invalid, ?_, by simp [scanCoordinates]⟩
    simpa [scanCoordinates, appendRecords_nil, programs, Function.update_eq_self] using h.within
  | cons i coords ih =>
    let q := readNumber (s source)
    let es := glueEdges width d b i q.1
    have hstep := writeGlue_exec width d i n b B s hn hnB hsrc hb hbB hi ha hsc hc hs
    have hstep' : ∃ flag, ExecutesWithin (writeGlue width d i) s
        (appendRecords es [] (put (put s source q.2) invalid flag)) (glueCost width d i B) ∧
        (flag = [] ↔ s invalid = [] ∧ (TimeModelSpec.readUnary (s source)).isSome = true ∧ q.1 < n) := by
      simpa only [q, es] using hstep
    obtain ⟨flag, run, hvalid⟩ := hstep'
    let t := appendRecords es [] (put (put s source q.2) invalid flag)
    have hsame (r : Register)
        (hr : r ∉ [reverseEdges, edgeCount, reverseResult, outputRelationCount])
        (h₁ : r ≠ source) (h₂ : r ≠ invalid) : t r = s r := by
      simp only [t, appendRecords_frame _ _ _ _ hr, Function.update_of_ne h₁, Function.update_of_ne h₂]
    have ht : t source = q.2 := by
      simp only [t, appendRecords_frame _ _ _ _ (by decide : source ∉ _),
        Function.update_of_ne (by decide : source ≠ invalid), Function.update_self]
    have hf : t invalid = flag := by
      simp only [t, appendRecords_frame _ _ _ _ (by decide : invalid ∉ _), Function.update_self]
    have hr : q.2.length ≤ B := by
      have hlen := readNumber_length (s source)
      dsimp only [q]
      omega
    have hsrc' : (t source).length ≤ B := ht ▸ hr
    obtain ⟨final, htail, htailValid⟩ := ih (fun j hj => hcoords j (List.mem_cons_of_mem _ hj))
      t ((hsame varCount (by decide) (by decide) (by decide)).trans hn) hsrc'
      ((hsame blockBase (by decide) (by decide) (by decide)).trans hb)
      ((hsame lookupIndex (by decide) (by decide) (by decide)).trans hi)
      ((hsame availableIndices (by decide) (by decide) (by decide)).trans ha)
      ((hsame scaledIndex (by decide) (by decide) (by decide)).trans hsc)
      ((hsame copyBuffer (by decide) (by decide) (by decide)).trans hc)
      ((hsame skip (by decide) (by decide) (by decide)).trans hs)
    rw [ht] at htail htailValid
    rw [hf] at htailValid
    let z := scanCoordinates width d b n coords q.2
    have he : appendRecords z.edges [] (put (put t source z.rest) invalid final) =
        appendRecords (es ++ z.edges) [] (put (put s source z.rest) invalid final) := by
      unfold t
      rw [← appendRecords_update es [] _ _ _ (by decide),
        ← appendRecords_update es [] _ _ _ (by decide)]
      simp only [put, ← Function.update_comm (by decide : source ≠ invalid),
        Function.update_idem]
      exact (appendRecords_append es z.edges [] [] _).symm
    change ExecutesWithin _ _ (appendRecords z.edges [] (put (put t source z.rest) invalid final)) _
      at htail
    rw [he] at htail
    refine ⟨final, ?_, ?_⟩
    · have hm := glueCost_mono width d B (hcoords i List.mem_cons_self)
      have hrun := (run.weaken hm).seq htail
      simpa only [programs, List.map_cons, List.foldr_cons, List.length_cons, scanCoordinates,
        q, es, z, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrun
    · simp only [scanCoordinates, Bool.and_eq_true, decide_eq_true_eq]
      rw [htailValid, hvalid]
      tauto

private def writeDomain {L : Signature.{u}} {d : Nat} (eD : SymbolEnumeration L)
    (width : Nat) (domain : PPFormula L d) : Program :=
  programs (domain.atoms.map (writeAtom eD)) ;;ₛ loadNat blockBase width

private def writeRelation {L : Signature.{u}} {d arity : Nat} (eD : SymbolEnumeration L)
    (width : Nat) (relation : PPFormula L (arity * d)) : Program :=
  programs (relation.atoms.map (writeAtom eD)) ;;ₛ
    programs ((List.range arity).map (writeGlue width d)) ;;ₛ loadNat blockBase width

private def assemblyScratch : List Register :=
  [numeral, lookupIndex, availableIndices, scaledIndex, copyBuffer, skip]

private abbrev ScratchEmpty (s : Memory) : Prop :=
  ∀ r ∈ assemblyScratch, s r = []

private theorem scratch_put (s : Memory) (r : Register) (h : ScratchEmpty s)
    (w : Word) (hw : r ∉ assemblyScratch ∨ w = []) :
    ScratchEmpty (put s r w) := by
  intro k hk
  by_cases he : k = r
  · subst k
    simpa only [Function.update_self] using hw.resolve_left (fun hr => hr hk)
  · exact (Function.update_of_ne he _ _).trans (h k hk)

private theorem scratch_appendRecords (es : List Edge) (cs : List Scope)
    (s : Memory) (h : ScratchEmpty s) : ScratchEmpty (appendRecords es cs s) := by
  intro r hr
  refine (appendRecords_frame es cs s r ?_).trans (h r hr)
  simp only [assemblyScratch, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem writeDomain_exec {L : Signature.{u}} {d : Nat} (eD : SymbolEnumeration L)
    (width : Nat) (f : PPFormula L d) (s : Memory) (b B : Nat)
    (hb : s blockBase = ones b) (hB : b ≤ B) (hs : ScratchEmpty s) :
    ExecutesWithin (writeDomain eD width f) s
      (appendRecords (f.atoms.flatMap (atomEdges b)) (f.atoms.flatMap (atomScopes eD b))
        (put s blockBase (ones (width + b))))
      (atomCost L B (d + f.numExists) * f.atoms.length + 1 + (width + 1)) := by
  let es := f.atoms.flatMap (atomEdges b)
  let cs := f.atoms.flatMap (atomScopes eD b)
  let t := appendRecords es cs s
  have h₁ := writeAtoms_exec eD f.atoms s b B hb hB (hs _ (by decide)) (hs _ (by decide))
  have h₂ := loadNat_exec blockBase (by decide) width t
    (scratch_appendRecords es cs s hs _ (by decide))
  have ht : t blockBase = ones b := (appendRecords_frame _ _ _ _ (by decide)).trans hb
  change Executes _ t (put t blockBase (ones width ++ t blockBase)) _ at h₂
  rw [ht, show ones width ++ ones b = ones (width + b) from (List.replicate_add ..).symm,
    ← appendRecords_update es cs s blockBase _ (by decide)] at h₂
  exact h₁.seq h₂.within

private def relationCost (L : Signature.{u}) (width d arity size atoms B : Nat) :=
  (atomCost L (width * (B + B)) size * atoms + 1) +
    ((glueCost width d arity B * arity + 1) + (width + 1))

private theorem writeRelation_exec {L : Signature.{u}} {d arity : Nat}
    (eD : SymbolEnumeration L) (width : Nat) (f : PPFormula L (arity * d))
    (s : Memory) (b n B : Nat)
    (hb : s blockBase = ones b) (hbB : b ≤ width * (B + B))
    (hn : s varCount = ones n) (hnB : n ≤ B) (hsrc : (s source).length ≤ B)
    (hs : ScratchEmpty s) :
    let q := scanCoordinates width d b n (List.range arity) (s source)
    ∃ flag, ExecutesWithin (writeRelation eD width f) s
      (appendRecords (f.atoms.flatMap (atomEdges b) ++ q.edges)
        (f.atoms.flatMap (atomScopes eD b))
        (put (put (put s source q.rest) invalid flag) blockBase (ones (width + b))))
      (relationCost L width d arity (arity * d + f.numExists) f.atoms.length B) ∧
      (flag = [] ↔ s invalid = [] ∧ q.valid = true) := by
  let es := f.atoms.flatMap (atomEdges b)
  let cs := f.atoms.flatMap (atomScopes eD b)
  let t := appendRecords es cs s
  have r₁ := writeAtoms_exec eD f.atoms s b _ hb hbB (hs _ (by decide)) (hs _ (by decide))
  have ht (k : Register) (h : k ∉ [reverseEdges, edgeCount, reverseResult, outputRelationCount]) :
      t k = s k := appendRecords_frame es cs s k h
  have he := scratch_appendRecords es cs s hs
  obtain ⟨flag, hrun, hf⟩ := writeGlues_exec width d n b B arity (List.range arity)
    (fun _ hi => (List.mem_range.mp hi).le) t
    ((ht _ (by decide)).trans hn) hnB (by rwa [ht _ (by decide)])
    ((ht _ (by decide)).trans hb) hbB
    (he _ (by decide)) (he _ (by decide)) (he _ (by decide)) (he _ (by decide)) (he _ (by decide))
  rw [ht source (by decide)] at hrun hf
  rw [ht invalid (by decide)] at hf
  let q := scanCoordinates width d b n (List.range arity) (s source)
  let u := put (put s source q.rest) invalid flag
  have hu : put (put t source q.rest) invalid flag = appendRecords es cs u := by
    rw [appendRecords_update es cs _ _ _ (by decide),
      appendRecords_update es cs _ _ _ (by decide)]
  change ExecutesWithin _ t (appendRecords q.edges [] (put (put t source q.rest) invalid flag)) _
    at hrun
  rw [hu, ← appendRecords_append, List.append_nil, List.length_range] at hrun
  let z := appendRecords (es ++ q.edges) cs u
  have hzs : ScratchEmpty z :=
    scratch_appendRecords _ _ _ (scratch_put _ _ (scratch_put _ _ hs _ (Or.inl (by decide)))
      _ (Or.inl (by decide)))
  have r₃ := loadNat_exec blockBase (by decide) width z (hzs _ (by decide))
  have hz : z blockBase = ones b := by
    simp only [z, u, appendRecords_frame _ _ _ _ (by decide : blockBase ∉ _),
      Function.update_of_ne (by decide : blockBase ≠ invalid),
      Function.update_of_ne (by decide : blockBase ≠ source), hb]
  change Executes _ z (put z blockBase (ones width ++ z blockBase)) _ at r₃
  rw [hz, show ones width ++ ones b = ones (width + b) from (List.replicate_add ..).symm,
    ← appendRecords_update (es ++ q.edges) cs u blockBase _ (by decide)] at r₃
  exact ⟨flag, r₁.seq (hrun.seq r₃.within), hf⟩

private noncomputable def recordEdges {L : Signature.{u}} {M : Signature.{w}} {d n : Nat}
    (G : Gadgets L M d) (b : Nat) (c : Constraint M n) : List Edge :=
  (G.relation c.1).atoms.flatMap (atomEdges b) ++
    ((List.range (M.arity c.1)).zip (List.ofFn (Fin.val ∘ c.2))).flatMap
      (fun (i, j) => glueEdges G.width d b i j)

private def recordScopes {L : Signature.{u}} {M : Signature.{w}} {d n : Nat}
    (G : Gadgets L M d) (eD : SymbolEnumeration L) (b : Nat) (c : Constraint M n) : List Scope :=
  (G.relation c.1).atoms.flatMap (atomScopes eD b)

private noncomputable def maxAtoms {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (G : Gadgets L M d) : Nat :=
  max G.domain.atoms.length (Finset.univ.sup fun s => (G.relation s).atoms.length)

private theorem atoms_le_max {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (G : Gadgets L M d) (s : M.Symbol) : (G.relation s).atoms.length ≤ maxAtoms G :=
  (Finset.le_sup (f := fun t => (G.relation t).atoms.length) (Finset.mem_univ s)).trans
    (le_max_right _ _)

private theorem atomCost_size_mono (L : Signature.{u}) (B : Nat) {n m : Nat} (h : n ≤ m) :
    atomCost L B n ≤ atomCost L B m := by
  unfold atomCost
  have hmul := Nat.mul_le_mul_right (maxArity L) (show 5 * B + n + 4 ≤ 5 * B + m + 4 by omega)
  omega

private theorem relationCost_mono (L : Signature.{u}) (width d B : Nat)
    {a A n N m M : Nat} (ha : a ≤ A) (hn : n ≤ N) (hm : m ≤ M) :
    relationCost L width d a n m B ≤ relationCost L width d A N M B := by
  have h₁ := Nat.mul_le_mul (atomCost_size_mono L (width * (B + B)) hn) hm
  have h₂ := Nat.mul_le_mul (glueCost_mono width d B ha) ha
  unfold relationCost
  omega

private noncomputable def recordCost {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (G : Gadgets L M d) (B : Nat) : Nat :=
  4 * B + 8 + relationCost L G.width d (maxArity M) G.width (maxAtoms G) B

private noncomputable def recordTable {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (eD : SymbolEnumeration L) (eE : SymbolEnumeration M) (G : Gadgets L M d) : List Program :=
  List.ofFn (fun i => writeRelation eD G.width (G.relation (eE.symm i)))

private noncomputable def writeRecord {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (eD : SymbolEnumeration L) (eE : SymbolEnumeration M) (G : Gadgets L M d) : Program :=
  readField numeral ;;ₛ .branch (.empty invalid)
    (dispatch numeral (recordTable eD eE G)) (clear numeral)

private theorem writeRecord_exec {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (eD : SymbolEnumeration L) (eE : SymbolEnumeration M) (G : Gadgets L M d)
    (s : Memory) (n b B : Nat)
    (hn : s varCount = ones n) (hnB : n ≤ B) (hsrc : (s source).length ≤ B)
    (hb : s blockBase = ones b) (hbB : b ≤ G.width * (B + B))
    (hs : ScratchEmpty s) (hv : s invalid = []) :
    ∃ t, ExecutesWithin (writeRecord eD eE G) s t (recordCost G B) ∧
      t relationCount = s relationCount ∧ t skip = [] ∧
      match TimeModelSpec.readConstraint eE n (s source) with
      | none => t invalid ≠ []
      | some (c, rest) =>
        t = appendRecords (recordEdges G b c) (recordScopes G eD b c)
          (put (put s source rest) blockBase (ones (G.width + b))) ∧ rest.length ≤ B := by
  have h₁ := readField_exec numeral (by decide) s
  have hlen := readNumber_length (s source)
  have hsn := hs numeral (by decide)
  cases hu : TimeModelSpec.readUnary (s source) with
  | none =>
    let p := put (put s source []) numeral (ones (s source).length)
    let t := put p invalid (true :: p invalid)
    let z := put t numeral []
    have hrun : Executes (readField numeral) s t (2 * (s source).length + 3) := by
      simpa [hu, readNumber, hsn, p, t] using h₁
    have htest : (Test.empty invalid).run t = false := by
      simp [t, Test.run, Test.reg, Test.accept]
    have htn : t numeral = ones (s source).length := by
      simp (disch := decide) [t, p, Function.update_of_ne]
    have ht := clear_exec numeral t
    rw [htn, List.length_replicate] at ht
    have hr := hrun.within.seq (ExecutesWithin.no (p := dispatch numeral (recordTable eD eE G)) htest ht.within)
    refine ⟨z, ?_, ?_, ?_, ?_⟩
    · apply hr.weaken
      unfold recordCost
      omega
    · simp (disch := decide) [z, t, p, Function.update_of_ne]
    · simp (disch := decide) [z, t, p, Function.update_of_ne, hs _ (by decide : skip ∈ assemblyScratch)]
    · simp (disch := decide) [TimeModelSpec.readConstraint, TimeModelSpec.readIndex, hu,
        z, t, Function.update_of_ne]
  | some p =>
    obtain ⟨j, rest⟩ := p
    have hj : j ≤ B := by
      rw [show readNumber (s source) = (j, rest) by simp [readNumber, hu]] at hlen
      dsimp at hlen
      omega
    have hrestB : rest.length ≤ B := by
      rw [show readNumber (s source) = (j, rest) by simp [readNumber, hu]] at hlen
      dsimp at hlen
      omega
    let t := put (put s source rest) numeral (ones j)
    let u := put s source rest
    have hrun : Executes (readField numeral) s t (2 * j + 3) := by
      simpa [hu, readNumber, hsn, t] using h₁
    have htest : (Test.empty invalid).run t = true := by
      simp (disch := decide) [t, Test.run, Test.reg, Test.accept, Function.update_of_ne, hv]
    have hti : t numeral = ones j := by simp [t]
    have hclean : put t numeral [] = u := by
      have hun : u numeral = [] := by simpa only [u, Function.update_of_ne (by decide : numeral ≠ source)] using hsn
      change put (put u numeral (ones j)) numeral [] = u
      rw [show put (put u numeral (ones j)) numeral [] = put u numeral [] from
        Function.update_idem ..]
      exact update_empty u numeral hun
    by_cases hi : j < Fintype.card M.Symbol
    · let a := eE.symm ⟨j, hi⟩
      have htab : (recordTable eD eE G)[j]? = some (writeRelation eD G.width (G.relation a)) := by
        simp [recordTable, hi, a]
      have hrel := writeRelation_exec eD G.width (G.relation a) u b n B
        (by simpa only [u, Function.update_of_ne (by decide : blockBase ≠ source)] using hb) hbB
        (by simpa only [u, Function.update_of_ne (by decide : varCount ≠ source)] using hn) hnB
        (by simpa only [u, Function.update_self] using hrestB)
        (scratch_put _ _ hs _ (Or.inl (by decide)))
      have hus : u source = rest := by simp [u]
      rw [hus] at hrel
      obtain ⟨flag, hrel, hfv⟩ := hrel
      let q := scanCoordinates G.width d b n (List.range (M.arity a)) rest
      let es := (G.relation a).atoms.flatMap (atomEdges b) ++ q.edges
      let cs := (G.relation a).atoms.flatMap (atomScopes eD b)
      let v := put (put (put u source q.rest) invalid flag) blockBase (ones (G.width + b))
      let z := appendRecords es cs v
      have ha : M.arity a ≤ maxArity M := Finset.le_sup (Finset.mem_univ a)
      have hc := relationCost_mono L G.width d B ha (G.relation_le a) (atoms_le_max G a)
      have hdispatch := dispatch_exec numeral (recordTable eD eE G) t j hti z
        (relationCost L G.width d (maxArity M) G.width (maxAtoms G) B) (by
          rw [htab, hclean]
          exact hrel.weaken hc)
      have hr := hrun.within.seq (ExecutesWithin.yes (q := clear numeral) htest hdispatch)
      refine ⟨z, hr.weaken (by unfold recordCost; omega), ?_, ?_, ?_⟩
      · simp (disch := decide) [z, v, u, appendRecords_frame, Function.update_of_ne]
      · simp (disch := decide) [z, v, u, appendRecords_frame, Function.update_of_ne, hs _ (by decide : skip ∈ assemblyScratch)]
      · have hrc : TimeModelSpec.readIndex (Fintype.card M.Symbol) (s source) =
            some (⟨j, hi⟩, rest) := by simp [TimeModelSpec.readIndex, hu, hi]
        have hinv : z invalid = flag := by
          simp (disch := decide) [z, v, appendRecords_frame, Function.update_of_ne]
        have hq := scanCoordinates_decode G.width d b n (M.arity a)
          (List.range (M.arity a)) List.length_range rest
        have hqr : q.rest.length ≤ B := by
          have hread (coords : List Nat) (w : Word) :
              (scanCoordinates G.width d b n coords w).rest.length ≤ w.length := by
            induction coords generalizing w with
            | nil => exact le_rfl
            | cons i is ih =>
              have hs' := readNumber_length w
              exact (ih (readNumber w).2).trans (by omega)
          exact (hread _ _).trans hrestB
        simp only [TimeModelSpec.readConstraint, hrc]
        have he : eE.symm ⟨j, hi⟩ = a := rfl
        rw [he]
        cases hp : TimeModelSpec.readTuple (TimeModelSpec.readIndex n) (M.arity a) rest with
        | none =>
          rw [hp] at hq
          change q.valid = false at hq
          change z invalid ≠ []
          rw [hinv]
          intro hf
          have hb := (hfv.mp hf).2
          change q.valid = true at hb
          rw [hq] at hb
          contradiction
        | some p =>
          obtain ⟨f, tail⟩ := p
          rw [hp] at hq
          have hgood : q.rest = tail ∧ q.valid = true ∧ q.edges = _ := hq
          have hflag : flag = [] := hfv.mpr ⟨by simpa [u, Function.update_of_ne (by decide : invalid ≠ source)] using hv, hgood.2.1⟩
          refine ⟨?_, hgood.1 ▸ hqr⟩
          have hupdate : put (put u source q.rest) invalid flag = put s source tail := by
            simp only [u, Function.update_idem, hgood.1, hflag]
            apply update_empty
            simpa only [Function.update_of_ne (by decide : invalid ≠ source)] using hv
          simp only [z, es, cs, v, hupdate, recordEdges, recordScopes, hgood.2.2]
    · let t' := put u invalid (true :: u invalid)
      have hnone : (recordTable eD eE G)[j]? = none := by
        simp [recordTable, hi]
      have hdispatch := dispatch_exec numeral (recordTable eD eE G) t j hti t' 0 (by
        rw [hnone, hclean])
      have hr := hrun.within.seq (ExecutesWithin.yes (q := clear numeral) htest hdispatch)
      refine ⟨t', hr.weaken (by unfold recordCost; omega), ?_, ?_, ?_⟩
      · simp (disch := decide) [t', u, Function.update_of_ne]
      · simp (disch := decide) [t', u, Function.update_of_ne, hs _ (by decide : skip ∈ assemblyScratch)]
      · simp [TimeModelSpec.readConstraint, TimeModelSpec.readIndex, hu, hi, t']

private def blockRecords {α β : Type*} (width : Nat) (f : Nat → α → List β) :
    Nat → List α → List β
  | _, [] => []
  | b, c :: cs => f b c ++ blockRecords width f (width + b) cs

private theorem blockRecords_eq {α β : Type*} (width : Nat) (f : Nat → α → List β)
    (b : Nat) (cs : List α) :
    blockRecords width f b cs =
      (List.finRange cs.length).flatMap fun k => f (b + width * k.val) cs[k] := by
  induction cs generalizing b with
  | nil => simp [blockRecords]
  | cons c cs ih =>
    simp only [blockRecords, ih, List.length_cons, List.finRange_succ,
      List.flatMap_cons, List.flatMap_map, Fin.val_zero, Nat.mul_zero, Nat.add_zero]
    apply congrArg (f b c ++ ·)
    apply List.flatMap_congr
    intro i _
    simp only [Fin.val_succ, Nat.mul_succ]
    rw [show width + b + width * i.val = b + (width * i.val + width) by omega]
    rfl


private def domainRecords {α : Type*} (width : Nat) (f : Nat → List α) (b n : Nat) : List α :=
  blockRecords width (fun k (_ : Unit) => f k) b (List.replicate n ())

private theorem domainRecords_zero {α : Type*} (width : Nat) (f : Nat → List α) (b : Nat) :
    domainRecords width f b 0 = [] := rfl

private theorem domainRecords_succ {α : Type*} (width : Nat) (f : Nat → List α) (b n : Nat) :
    domainRecords width f b (n + 1) = f b ++ domainRecords width f (width + b) n := by
  simp [domainRecords, List.replicate_succ, blockRecords]

private theorem domainRecords_eq {α : Type*} (width : Nat) (f : Nat → List α) (b n : Nat) :
    domainRecords width f b n =
      (List.finRange n).flatMap fun k => f (b + width * k.val) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [domainRecords_succ, ih, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      Fin.val_zero, Nat.mul_zero, Nat.add_zero]
    apply congrArg (f b ++ ·)
    apply List.flatMap_congr
    intro i _
    simp only [Fin.val_succ, Nat.mul_succ]
    rw [show width + b + width * i.val = b + (width * i.val + width) by omega]

open EqualityWordSemanticsSpec (inputWord)

private noncomputable def numericExpansion {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (eD : SymbolEnumeration L) (G : Gadgets L M d) (I : Instance M) : Word :=
  inputWord
    (domainRecords G.width (fun b => G.domain.atoms.flatMap (atomEdges b)) 0 I.numVars ++
      blockRecords G.width (recordEdges G) (G.width * I.numVars) I.constraints)
    ((I.numVars + I.constraints.length) * G.width)
    (domainRecords G.width (fun b => G.domain.atoms.flatMap (atomScopes eD b)) 0 I.numVars ++
      blockRecords G.width (recordScopes G eD) (G.width * I.numVars) I.constraints)

private def numberedEdge {n : Nat} (p : Fin n × Fin n) : Edge := (p.1.val, p.2.val)

private theorem atomEdges_eq {L : Signature.{u}} {r n : Nat} (f : PPFormula L r)
    (p : Fin (r + f.numExists) → Fin n) (b : Nat) (hp : ∀ i, (p i).val = i.val + b) :
    f.atoms.flatMap (atomEdges b) = (equalities f p).map numberedEdge := by
  unfold equalities
  induction f.atoms with
  | nil => rfl
  | cons a as ih => cases a <;> simp [atomEdges, numberedEdge, hp, ← ih]

private theorem atomScopes_eq {L : Signature.{u}} {r n : Nat} (eD : SymbolEnumeration L)
    (f : PPFormula L r) (p : Fin (r + f.numExists) → Fin n)
    (b : Nat) (hp : ∀ i, (p i).val = i.val + b) :
    f.atoms.flatMap (atomScopes eD b) = (relations f p).map (numberedScope eD) := by
  unfold relations
  induction f.atoms with
  | nil => rfl
  | cons a as ih => cases a <;> simp [atomScopes, numberedScope, List.map_ofFn,
      Function.comp_def, hp] <;> exact ih

private theorem zip_range_ofFn {α : Type*} {n : Nat} (f : Fin n → α) :
    (List.range n).zip (List.ofFn f) = List.ofFn (fun i => (i.val, f i)) := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp [List.getElem_zip]

private theorem flatMap_finProd {α : Type*} {r d : Nat} (f : Fin r × Fin d → α) :
    List.ofFn (f ∘ finProdFinEquiv.symm) =
      (List.finRange r).flatMap (fun i => List.ofFn (fun j => f (i, j))) := by
  rw [List.ofFn_mul]
  have h (i : Fin r) (j : Fin d) :
      finProdFinEquiv.symm ⟨i.val * d + j.val, by
        calc
          i.val * d + j.val < i.val * d + d := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ r * d := Nat.mul_le_mul_right _ i.isLt⟩ = (i, j) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change i.val * d + j.val = j.val + d * i.val
    rw [Nat.mul_comm, Nat.add_comm]
  simp only [Function.comp_apply, h, List.ofFn_eq_map, List.flatMap]

private theorem numericGlue {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (G : Gadgets L M d) (I : Instance M) (k : Fin I.constraints.length) :
    ((List.range (M.arity I.constraints[k].1)).zip (List.ofFn (Fin.val ∘ I.constraints[k].2))).flatMap
        (fun (i, j) => glueEdges G.width d (G.width * (I.numVars + k.val)) i j) =
      (List.ofFn (G.glue I k ∘ finProdFinEquiv.symm)).map numberedEdge := by
  rw [List.map_ofFn]
  change _ = List.ofFn ((numberedEdge ∘ G.glue I k) ∘ finProdFinEquiv.symm)
  rw [flatMap_finProd, zip_range_ofFn, List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  have hr : List.range d = List.ofFn (fun j : Fin d => j.val) := by
    apply List.ext_getElem <;> simp
  dsimp only [Function.comp_apply]
  rw [show glueEdges G.width d (G.width * (I.numVars + k.val)) i.val (I.constraints[k].2 i).val =
      List.ofFn (fun j : Fin d =>
        (j.val + d * i.val + G.width * (I.numVars + k.val),
          j.val + G.width * (I.constraints[k].2 i).val)) by simp [glueEdges, hr, List.map_ofFn, Function.comp_def]]
  rfl

private theorem numericExpansion_eq {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (eD : SymbolEnumeration L) (G : Gadgets L M d) (I : Instance M) :
    numericExpansion eD G I = EqualityEliminationSpec.encode eD (G.assemble I) := by
  have he : (domainRecords G.width (fun b => G.domain.atoms.flatMap (atomEdges b)) 0 I.numVars ++
      blockRecords G.width (recordEdges G) (G.width * I.numVars) I.constraints) =
      (G.assemble I).equalities.map numberedEdge := by
    simp only [Gadgets.assemble, domainRecords_eq, blockRecords_eq,
      Nat.zero_add, List.map_append, List.map_flatMap]
    congr 1
    · apply List.flatMap_congr
      intro i _
      apply atomEdges_eq
      intro j
      rfl
    · apply List.flatMap_congr
      intro k _
      simp only [recordEdges, ← Nat.mul_add]
      rw [atomEdges_eq _ (G.relationSlot I k) _ (fun _ => rfl), numericGlue]
  have hc : (domainRecords G.width (fun b => G.domain.atoms.flatMap (atomScopes eD b)) 0 I.numVars ++
      blockRecords G.width (recordScopes G eD) (G.width * I.numVars) I.constraints) =
      (G.assemble I).base.constraints.map (numberedScope eD) := by
    simp only [Gadgets.assemble, domainRecords_eq, blockRecords_eq,
      Nat.zero_add, List.map_append, List.map_flatMap]
    congr 1
    · apply List.flatMap_congr
      intro i _
      apply atomScopes_eq
      intro j
      rfl
    · apply List.flatMap_congr
      intro k _
      simp only [recordScopes, ← Nat.mul_add]
      apply atomScopes_eq
      intro j
      rfl
  rw [numericExpansion, he, hc]
  simp [inputWord, EqualityWordSemanticsSpec.scopesWord, EqualityEliminationSpec.encode,
    TimeModelSpec.encodeInstance, numberedEdge, edgeWord, List.flatMap_map,
    Function.comp_def, EqualityWordSemantics.scopeWord_numbered, Gadgets.assemble,
    List.append_assoc]

private theorem counted_empty {counter : Register} {body : Program} {s : Memory}
    (hs : s counter = []) : ExecutesWithin (counted counter body) s s 1 := by
  have h : (Test.nonempty counter).run s = false := by simp [Test.run, Test.reg, Test.accept, hs]
  exact (Executes.done h : Executes (counted counter body) s s 1).within

private theorem counted_step {counter : Register} {body : Program} {s t z : Memory} {n i j : Nat}
    (hs : s counter = ones (n + 1))
    (first : ExecutesWithin body (put s counter (ones n)) t i)
    (rest : ExecutesWithin (counted counter body) t z j) :
    ExecutesWithin (counted counter body) s z (2 + i + j) := by
  have h : (Test.nonempty counter).run s = true := by
    simp [Test.run, Test.reg, Test.accept, hs, List.replicate_succ]
  have hp : Executes (popBit counter) s (put s counter (ones n)) 1 := by
    simpa only [hs, List.replicate_succ, List.tail_cons] using popBit_exec counter s
  simpa only [counted, show 1 + (1 + i) + j = 2 + i + j by omega] using
    ExecutesWithin.next h (hp.within.seq first) rest

private noncomputable def domainCost {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (G : Gadgets L M d) (B : Nat) : Nat :=
  atomCost L (G.width * (B + B)) G.width * maxAtoms G + 1 + (G.width + 1)

private theorem runDomains {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (eD : SymbolEnumeration L) (G : Gadgets L M d) (B b m : Nat) (s : Memory)
    (hc : s domainCount = ones m) (hb : s blockBase = ones b)
    (hB : G.width * m + b ≤ G.width * (B + B)) (hs : ScratchEmpty s) :
    ExecutesWithin (counted domainCount (writeDomain eD G.width G.domain)) s
      (appendRecords (domainRecords G.width (fun k => G.domain.atoms.flatMap (atomEdges k)) b m)
        (domainRecords G.width (fun k => G.domain.atoms.flatMap (atomScopes eD k)) b m)
        (put (put s domainCount []) blockBase (ones (G.width * m + b))))
      ((2 + domainCost G B) * m + 1) := by
  induction m generalizing s b with
  | zero =>
    have h := counted_empty (body := writeDomain eD G.width G.domain) hc
    have ht : put (put s domainCount []) blockBase (ones b) = s := by
      simp only [update_empty s domainCount hc, ← hb, Function.update_eq_self]
    simpa [ht, domainRecords_zero, appendRecords_nil] using h
  | succ m ih =>
    let t := put s domainCount (ones m)
    let es := G.domain.atoms.flatMap (atomEdges b)
    let cs := G.domain.atoms.flatMap (atomScopes eD b)
    let u := appendRecords es cs (put t blockBase (ones (G.width + b)))
    have ht := scratch_put s domainCount hs (ones m) (Or.inl (by decide))
    have htb : t blockBase = ones b := by
      simpa only [t, Function.update_of_ne (by decide : blockBase ≠ domainCount)] using hb
    have hrun := writeDomain_exec eD G.width G.domain t b (G.width * (B + B))
      htb (by omega) ht
    have hd := Nat.mul_le_mul (atomCost_size_mono L (G.width * (B + B)) G.domain_le)
      (show G.domain.atoms.length ≤ maxAtoms G from le_max_left _ _)
    have h₁ : ExecutesWithin (writeDomain eD G.width G.domain) t u (domainCost G B) :=
      hrun.weaken (by unfold domainCost; omega)
    have hu : ScratchEmpty u :=
      scratch_appendRecords es cs _ (scratch_put _ _ ht _ (Or.inl (by decide)))
    have hcount : u domainCount = ones m := by
      simp (disch := decide) [u, t, appendRecords_frame, Function.update_of_ne]
    have hub : u blockBase = ones (G.width + b) := by
      simp (disch := decide) [u, appendRecords_frame]
    have hsum : G.width * m + (G.width + b) = G.width * (m + 1) + b := by
      rw [Nat.mul_succ]
      omega
    have h₂ := ih (G.width + b) u hcount hub (by rwa [hsum]) hu
    have heq : put (put u domainCount []) blockBase (ones (G.width * m + (G.width + b))) =
        appendRecords es cs (put (put s domainCount []) blockBase (ones (G.width * (m + 1) + b))) := by
      simp only [u, hsum, ← appendRecords_update es cs _ _ _ (by decide : domainCount ∉ _),
        ← appendRecords_update es cs _ _ _ (by decide : blockBase ∉ _)]
      simp only [t, put, Function.update_comm (by decide : domainCount ≠ blockBase), Function.update_idem]
    rw [heq, ← appendRecords_append] at h₂
    have cost : 2 + domainCost G B + ((2 + domainCost G B) * m + 1) =
        (2 + domainCost G B) * (m + 1) + 1 := by rw [Nat.mul_succ]; omega
    simpa only [cost, domainRecords_succ, es, cs] using counted_step hc h₁ h₂

open private update_in_order from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.EqualityScopeMachine

private def guardedRecord (p : Program) : Program := .branch (.empty invalid) p noAction

private theorem skipRecords_exec (p : Program) (s : Memory) (m : Nat)
    (hc : s relationCount = ones m) (hs : s skip = []) (hv : s invalid ≠ []) :
    ExecutesWithin (counted relationCount (guardedRecord p)) s (put s relationCount []) (4 * m + 1) := by
  let f (i : Nat) := put s relationCount (ones i)
  have hf : f m = s := by simp [f, ← hc, Function.update_eq_self]
  have hstep (i : Nat) (_ : i < m) :
      ExecutesWithin (guardedRecord p) (put (f (i + 1)) relationCount (ones i)) (f i) 2 := by
    have htest : (Test.empty invalid).run (f i) = false := by
      simp (disch := decide) [f, Test.run, Test.reg, Test.accept, Function.update_of_ne, hv]
    have hrs : f i skip = [] := by
      simpa only [f, Function.update_of_ne (by decide : skip ≠ relationCount)] using hs
    have hpop := popBit_exec skip (f i)
    rw [hrs, List.tail_nil, update_empty _ _ hrs] at hpop
    simpa only [f, Function.update_idem, guardedRecord, show 1 + 1 = 2 by decide] using
      ExecutesWithin.no (p := p) htest hpop.within
  have h := counted_exec relationCount (guardedRecord p) m 2 f
    (fun i _ => by simp [f]) hstep
  simpa only [hf, f, List.replicate_zero] using h

private theorem runRecords {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (eD : SymbolEnumeration L) (eE : SymbolEnumeration M) (G : Gadgets L M d)
    (n B b m : Nat) (s : Memory)
    (hn : s varCount = ones n) (hnB : n ≤ B) (hsrc : (s source).length ≤ B)
    (hb : s blockBase = ones b) (hc : s relationCount = ones m)
    (hB : G.width * m + b ≤ G.width * (B + B)) (hs : ScratchEmpty s) (hv : s invalid = []) :
    ∃ t, ExecutesWithin (counted relationCount (guardedRecord (writeRecord eD eE G))) s t
        ((3 + recordCost G B) * m + 1) ∧ t skip = [] ∧
      match TimeModelSpec.readList (TimeModelSpec.readConstraint eE n) m (s source) with
      | none => t invalid ≠ []
      | some (cs, rest) =>
        t = appendRecords (blockRecords G.width (recordEdges G) b cs)
          (blockRecords G.width (recordScopes G eD) b cs)
          (put (put (put s source rest) relationCount []) blockBase (ones (G.width * m + b))) := by
  let p := writeRecord eD eE G
  induction m generalizing s b with
  | zero =>
    have hr := counted_empty (body := guardedRecord p) hc
    refine ⟨s, hr, hs _ (by decide), ?_⟩
    simp only [TimeModelSpec.readList, blockRecords, appendRecords_nil, Nat.mul_zero, Nat.zero_add,
      Function.update_eq_self, update_empty s relationCount hc, ← hb]
  | succ m ih =>
    let t := put s relationCount (ones m)
    have htn : t varCount = ones n := by
      simpa only [t, Function.update_of_ne (by decide : varCount ≠ relationCount)] using hn
    have hts : t source = s source := by
      simp only [t, Function.update_of_ne (by decide : source ≠ relationCount)]
    have htb : t blockBase = ones b := by
      simpa only [t, Function.update_of_ne (by decide : blockBase ≠ relationCount)] using hb
    have htv : t invalid = [] := by
      simpa only [t, Function.update_of_ne (by decide : invalid ≠ relationCount)] using hv
    have htest : (Test.empty invalid).run t = true := by simp [Test.run, Test.reg, Test.accept, htv]
    have htscratch := scratch_put _ _ hs (ones m) (Or.inl (by decide : relationCount ∉ assemblyScratch))
    obtain ⟨u, run, huCount, huSkip, hu⟩ := writeRecord_exec eD eE G t n b B htn hnB
      (by rwa [hts]) htb (by omega) htscratch htv
    rw [hts] at hu
    have hr := ExecutesWithin.yes (q := noAction) htest run
    have hcount : u relationCount = ones m := huCount.trans (by simp [t])
    have hcost : 2 + (1 + recordCost G B) + ((3 + recordCost G B) * m + 1) =
        (3 + recordCost G B) * (m + 1) + 1 := by rw [Nat.mul_succ]; omega
    cases hp : TimeModelSpec.readConstraint eE n (s source) with
    | none =>
      have hbad : u invalid ≠ [] := by simpa only [hp] using hu
      have htail := skipRecords_exec p u m hcount huSkip hbad
      have htail' := htail.weaken (Nat.add_le_add_right (Nat.mul_le_mul_right m
        (show 4 ≤ 3 + recordCost G B by unfold recordCost; omega)) 1)
      refine ⟨put u relationCount [], ?_, ?_, ?_⟩
      · simpa only [hcost, guardedRecord] using counted_step hc hr htail'
      · simpa only [Function.update_of_ne (by decide : skip ≠ relationCount)] using huSkip
      · simpa [TimeModelSpec.readList, hp,
          Function.update_of_ne (by decide : invalid ≠ relationCount)] using hbad
    | some pair =>
      obtain ⟨c, rest⟩ := pair
      simp only [hp] at hu
      obtain ⟨rfl, hrest⟩ := hu
      let es := recordEdges G b c
      let cs := recordScopes G eD b c
      let u := appendRecords es cs (put (put t source rest) blockBase (ones (G.width + b)))
      have huS : ScratchEmpty u := scratch_appendRecords es cs _ (scratch_put _ blockBase
        (scratch_put _ source htscratch rest (Or.inl (by decide)))
        (ones (G.width + b)) (Or.inl (by decide)))
      have huR : u source = rest := by simp (disch := decide) [u, appendRecords_frame, Function.update_of_ne]
      have huN : u varCount = ones n := by
        simpa (disch := decide) [u, appendRecords_frame, Function.update_of_ne] using htn
      have huV : u invalid = [] := by
        simpa (disch := decide) [u, appendRecords_frame, Function.update_of_ne] using htv
      have huB : u blockBase = ones (G.width + b) := by simp (disch := decide) [u, appendRecords_frame]
      have hnew : G.width * m + (G.width + b) = G.width * (m + 1) + b := by
        rw [Nat.mul_succ]
        omega
      obtain ⟨z, hz, hzSkip, hread⟩ := ih (G.width + b) u huN (huR ▸ hrest) huB hcount
        (by rwa [hnew]) huS huV
      rw [huR] at hread
      refine ⟨z, ?_, hzSkip, ?_⟩
      · simpa only [hcost, guardedRecord] using counted_step hc hr hz
      · cases htail : TimeModelSpec.readList (TimeModelSpec.readConstraint eE n) m rest with
        | none => simpa [TimeModelSpec.readList, hp, htail] using hread
        | some q =>
          obtain ⟨ds, tail⟩ := q
          rw [htail] at hread
          have he : put (put (put u source tail) relationCount []) blockBase
              (ones (G.width * m + (G.width + b))) =
              appendRecords es cs (put (put (put s source tail) relationCount []) blockBase
                (ones (G.width * (m + 1) + b))) := by
            simp only [u, hnew, ← appendRecords_update es cs _ _ _ (by decide : source ∉ _),
              ← appendRecords_update es cs _ _ _ (by decide : relationCount ∉ _),
              ← appendRecords_update es cs _ _ _ (by decide : blockBase ∉ _)]
            simp (disch := decide) only [t, update_in_order, Function.update_idem]
          dsimp only at hread
          rw [he, ← appendRecords_append] at hread
          simpa [TimeModelSpec.readList, hp, htail, blockRecords, es, cs] using hread

private def readHeader : Program :=
  .branch (.bit source true) (popBit source) (popBit source ;;ₛ pushBit invalid true)

private def initializeAssembly : Program :=
  readHeader ;;ₛ readField varCount ;;ₛ readField relationCount ;;ₛ copy varCount domainCount

private theorem readHeader_exec (w : Word) :
    ExecutesWithin readHeader (input w)
      (put (input w.tail) invalid (if w.head? = some true then [] else [true])) 3 := by
  have hpop : Executes (popBit source) (input w) (input w.tail) 1 := by
    simpa [input, source] using popBit_exec source (input w)
  by_cases h : w.head? = some true
  · have ht : (Test.bit source true).run (input w) = true := by
      simpa [input, Test.run, Test.reg, Test.accept, source] using h
    have hp := ExecutesWithin.yes (q := popBit source ;;ₛ pushBit invalid true) ht hpop.within
    simpa only [readHeader, ite_eq_left h,
      update_empty _ _ (show input w.tail invalid = [] by rfl)] using
      hp.weaken (show 1 + 1 ≤ 3 by decide)
  · have ht : (Test.bit source true).run (input w) = false := by
      simpa [input, Test.run, Test.reg, Test.accept, source, beq_eq_false_iff_ne] using h
    have hp := ExecutesWithin.no (p := popBit source) ht
      (hpop.within.seq ((pushBit_exec invalid true (input w.tail)).within))
    simpa [readHeader, h, show input w.tail invalid = [] from rfl] using hp

private theorem readField_state (s : Memory) (dst : Register)
    (hsrc : dst ≠ source) (he : dst ≠ invalid) (hs : s dst = []) :
    let q := readNumber (s source)
    ∃ flag, Executes (readField dst) s (put (put (put s source q.2) dst (ones q.1)) invalid flag)
      (2 * q.1 + 3) ∧
      (flag = [] ↔ s invalid = [] ∧ (TimeModelSpec.readUnary (s source)).isSome = true) := by
  have h := readField_exec dst hsrc s
  let q := readNumber (s source)
  let t := put (put s source q.2) dst (ones q.1)
  have ht : t invalid = s invalid := by
    simp only [t, Function.update_of_ne he.symm, Function.update_of_ne (by decide : invalid ≠ source)]
  let r := TimeModelSpec.readUnary (s source)
  have hr : Executes (readField dst) s (if r.isSome then t else put t invalid (true :: t invalid))
      (2 * q.1 + 3) := by
    simpa only [q, t, r, hs, List.append_nil] using h
  show ∃ flag, Executes (readField dst) s (put t invalid flag) (2 * q.1 + 3) ∧ _
  cases hb : r.isSome with
  | true =>
    refine ⟨s invalid, ?_, by simp only [r] at hb; simp⟩
    rw [← ht]
    simpa only [hb, ite_true, Function.update_eq_self] using hr
  | false =>
    refine ⟨true :: s invalid, ?_, by simp only [r] at hb; simp⟩
    simpa only [hb, ht, Bool.false_eq_true, ite_false] using hr


private def initialAssemblyMemory (rest flag : Word) (n m : Nat) : Memory :=
  put (put (put (put (input rest) varCount (ones n)) relationCount (ones m))
    invalid flag) domainCount (ones n)

private theorem initialize_exec (w : Word) :
    let a := readNumber w.tail
    let b := readNumber a.2
    ∃ flag, ExecutesWithin initializeAssembly (input w)
        (initialAssemblyMemory b.2 flag a.1 b.1) (9 * w.length + 12) ∧
      (flag = [] ↔ w.head? = some true ∧ (TimeModelSpec.readUnary w.tail).isSome = true ∧
        (TimeModelSpec.readUnary a.2).isSome = true) := by
  let flag := if w.head? = some true then [] else [true]
  let a := readNumber w.tail
  let b := readNumber a.2
  let t := put (input w.tail) invalid flag
  have h₁ := readHeader_exec w
  have hts : t source = w.tail := by simp (disch := decide) [t, input, source, Function.update_of_ne]
  have htv : t varCount = [] := rfl
  obtain ⟨flag₁, h₂, hf₁⟩ := readField_state t varCount (by decide) (by decide) htv
  rw [hts] at h₂ hf₁
  let u := put (put (input a.2) varCount (ones a.1)) invalid flag₁
  have he₁ : put (put (put t source a.2) varCount (ones a.1)) invalid flag₁ = u := by
    simp (disch := decide) only [t, u, input, update_in_order, Function.update_idem]
  change Executes _ t (put (put (put t source a.2) varCount (ones a.1)) invalid flag₁) _ at h₂
  rw [he₁] at h₂
  have hus : u source = a.2 := by simp (disch := decide) [u, input, source, Function.update_of_ne]
  have huv : u relationCount = [] := rfl
  obtain ⟨flag₂, h₃, hf₂⟩ := readField_state u relationCount (by decide) (by decide) huv
  rw [hus] at h₃ hf₂
  let z := put (put (put (input b.2) varCount (ones a.1)) relationCount (ones b.1)) invalid flag₂
  have he₂ : put (put (put u source b.2) relationCount (ones b.1)) invalid flag₂ = z := by
    simp (disch := decide) only [u, z, input, update_in_order, Function.update_idem]
  change Executes _ u (put (put (put u source b.2) relationCount (ones b.1)) invalid flag₂) _ at h₃
  rw [he₂] at h₃
  have hz : z varCount = ones a.1 := by simp (disch := decide) [z, Function.update_of_ne]
  have h₄ : Executes (copy varCount domainCount) z (initialAssemblyMemory b.2 flag₂ a.1 b.1)
      (5 * a.1 + 2) := by
    simpa only [copy, hz, List.length_replicate, show z domainCount = [] from rfl,
      List.append_nil, z, initialAssemblyMemory] using
      copyOnto_exec (src := varCount) (dst := domainCount) (by decide) (by decide) (by decide) z rfl
  refine ⟨flag₂, ?_, ?_⟩
  · have hlen₁ : a.1 + a.2.length ≤ w.tail.length := readNumber_length _
    have hlen₂ : b.1 + b.2.length ≤ a.2.length := readNumber_length _
    have htail : w.tail.length ≤ w.length := by simp
    change ExecutesWithin initializeAssembly (input w) (initialAssemblyMemory b.2 flag₂ a.1 b.1) _
    have hrun : ExecutesWithin initializeAssembly (input w) (initialAssemblyMemory b.2 flag₂ a.1 b.1)
        (3 + ((2 * a.1 + 3) + ((2 * b.1 + 3) + (5 * a.1 + 2)))) :=
      h₁.seq (h₂.within.seq (h₃.within.seq h₄.within))
    exact hrun.weaken (by omega)
  · simp only [u, t, Function.update_self] at hf₁ hf₂
    have he : flag = [] ↔ w.head? = some true := by
      by_cases hh : w.head? = some true <;> simp [flag, hh]
    rw [hf₂, hf₁, he]
    exact and_assoc

private def packAssembly : Program :=
  reverseOnto reverseResult source ;;ₛ
    pushUnary outputRelationCount source ;;ₛ pushUnary blockBase source ;;ₛ pushBit source true ;;ₛ
    reverseOnto reverseEdges source ;;ₛ pushUnary edgeCount source

private def finishAssembly : Program :=
  packAssembly ;;ₛ programs (((List.finRange 32).filter (· ≠ source)).map clear)

private def rejectAssembly : Program :=
  programs ((List.finRange 32).map clear)

private def finishOrReject : Program :=
  .branch (.empty source) (.branch (.empty invalid) finishAssembly rejectAssembly) rejectAssembly

private def packCost (B : Nat) : Nat := 12 * (B + 1)

private def cleanupCost (B : Nat) : Nat := (2 * B + 1) * 32 + 1

private def finishCost (B : Nat) : Nat := 2 + packCost B + cleanupCost (B + packCost B)

private theorem packAssembly_exec (s : Memory) (es : List Edge) (cs : List Scope) (n B : Nat)
    (hsource : s source = []) (hr : s reverseResult = (cs.flatMap scopeWord).reverse)
    (he : s reverseEdges = (es.flatMap edgeWord).reverse)
    (hn : s blockBase = ones n) (hcc : s outputRelationCount = ones cs.length)
    (hec : s edgeCount = ones es.length) (hsize : ∀ k, (s k).length ≤ B)
    (hskip : s skip = []) :
    ∃ t, ExecutesWithin packAssembly s t (packCost B) ∧
      t source = inputWord es n cs ∧ t skip = [] := by
  let p₁ := cs.flatMap scopeWord
  let p₂ := unary cs.length ++ p₁
  let p₃ := unary n ++ p₂
  let p₄ := true :: p₃
  let p₅ := es.flatMap edgeWord ++ p₄
  let p₆ := unary es.length ++ p₅
  let t₁ := put (put s reverseResult []) source p₁
  let t₂ := put (put t₁ outputRelationCount []) source p₂
  let t₃ := put (put t₂ blockBase []) source p₃
  let t₄ := put t₃ source p₄
  let t₅ := put (put t₄ reverseEdges []) source p₅
  let t₆ := put (put t₅ edgeCount []) source p₆
  have h₁ : Executes (reverseOnto reverseResult source) s t₁ (2 * (s reverseResult).length + 1) := by
    simpa only [hr, hsource, List.reverse_reverse, List.append_nil, t₁, p₁] using
      reverseOnto_exec (src := reverseResult) (dst := source) (by decide) s
  have h₁c : t₁ outputRelationCount = ones cs.length := by
    simpa (disch := decide) [t₁, Function.update_of_ne] using hcc
  have h₂ : Executes (pushUnary outputRelationCount source) t₁ t₂ (2 * cs.length + 2) := by
    simpa only [t₂, p₂, show t₁ source = p₁ by simp [t₁]] using
      pushUnary_exec (dst := source) (by decide) t₁ cs.length h₁c
  have h₂b : t₂ blockBase = ones n := by
    simpa (disch := decide) [t₂, t₁, Function.update_of_ne] using hn
  have h₃ : Executes (pushUnary blockBase source) t₂ t₃ (2 * n + 2) := by
    simpa only [t₃, p₃, show t₂ source = p₂ by simp [t₂]] using
      pushUnary_exec (dst := source) (by decide) t₂ n h₂b
  have h₄ : Executes (pushBit source true) t₃ t₄ 1 := by
    simpa only [t₄, p₄, show t₃ source = p₃ by simp [t₃]] using pushBit_exec source true t₃
  have h₄e : t₄ reverseEdges = s reverseEdges := by
    simp (disch := decide) [t₄, t₃, t₂, t₁, Function.update_of_ne]
  have h₅ : Executes (reverseOnto reverseEdges source) t₄ t₅ (2 * (s reverseEdges).length + 1) := by
    simpa only [t₅, p₅, h₄e, he, List.reverse_reverse, show t₄ source = p₄ by simp [t₄]]
      using reverseOnto_exec (src := reverseEdges) (dst := source) (by decide) t₄
  have h₅e : t₅ edgeCount = ones es.length := by
    simpa (disch := decide) [t₅, t₄, t₃, t₂, t₁, Function.update_of_ne] using hec
  have h₆ : Executes (pushUnary edgeCount source) t₅ t₆ (2 * es.length + 2) := by
    simpa only [t₆, p₆, show t₅ source = p₅ by simp [t₅]] using
      pushUnary_exec (dst := source) (by decide) t₅ es.length h₅e
  refine ⟨t₆, ?_, ?_, ?_⟩
  · have hcs : cs.length ≤ B := by simpa [hcc] using hsize outputRelationCount
    have hes : es.length ≤ B := by simpa [hec] using hsize edgeCount
    have hnb : n ≤ B := by simpa [hn] using hsize blockBase
    have hrb := hsize reverseResult
    have heb := hsize reverseEdges
    exact (h₁.within.seq (h₂.within.seq (h₃.within.seq (h₄.within.seq (h₅.within.seq h₆.within))))).weaken
      (by unfold packCost; omega)
  · simp [t₆, p₆, p₅, p₄, p₃, p₂, p₁, inputWord, EqualityWordSemanticsSpec.scopesWord, List.append_assoc]
  · simpa (disch := decide) [t₆, t₅, t₄, t₃, t₂, t₁, Function.update_of_ne] using hskip

private theorem finish_good (s : Memory) (es : List Edge) (cs : List Scope) (n B : Nat)
    (hx : s source = []) (hv : s invalid = [])
    (hr : s reverseResult = (cs.flatMap scopeWord).reverse)
    (he : s reverseEdges = (es.flatMap edgeWord).reverse)
    (hn : s blockBase = ones n) (hcc : s outputRelationCount = ones cs.length)
    (hec : s edgeCount = ones es.length) (hsize : ∀ k, (s k).length ≤ B) (hs : s skip = []) :
    ExecutesWithin finishOrReject s (input (inputWord es n cs)) (finishCost B) := by
  obtain ⟨t, run, ht, hts⟩ := packAssembly_exec s es cs n B hx hr he hn hcc hec hsize hs
  let ks := (List.finRange 32).filter (· ≠ source)
  have hsize' (k : Register) : (t k).length ≤ B + packCost B := by
    obtain ⟨i, hi, h⟩ := run
    exact (execution_length_le h k).trans (Nat.add_le_add (hsize k) hi)
  have clear := clearPrograms_exec ks t (B + packCost B) hts hsize'
  have heq : (fun k => if k ∈ ks then [] else t k) = input (inputWord es n cs) := by
    funext k
    by_cases hk : k = source
    · subst k
      simp [ks, ht, input, source]
    · have hm : k ∈ ks := by simp [ks, hk]
      simpa only [hm, ite_true, input] using
        (Function.update_of_ne hk (inputWord es n cs) (fun _ : Register => ([] : Word))).symm
  rw [heq] at clear
  have hcost : (2 * (B + packCost B) + 1) * ks.length + 1 ≤ cleanupCost (B + packCost B) := by
    have hlen : ks.length ≤ 32 := by simpa only [ks, List.length_finRange] using
      (List.length_filter_le (p := fun k : Register => decide (k ≠ source)) (List.finRange 32))
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) 1
  have h₁ : (Test.empty source).run s = true := by simp [Test.run, Test.reg, Test.accept, hx]
  have h₂ : (Test.empty invalid).run s = true := by simp [Test.run, Test.reg, Test.accept, hv]
  have h := ExecutesWithin.yes (q := rejectAssembly) h₁
    (ExecutesWithin.yes (q := rejectAssembly) h₂ (run.seq (clear.weaken hcost)))
  exact h.weaken (by unfold finishCost; omega)

private theorem finish_bad (s : Memory) (B : Nat)
    (hbad : s source ≠ [] ∨ s invalid ≠ []) (hsize : ∀ k, (s k).length ≤ B) (hs : s skip = []) :
    ExecutesWithin finishOrReject s (input []) (finishCost B) := by
  have run := clearPrograms_exec (List.finRange 32) s B hs hsize
  have hclear : ExecutesWithin rejectAssembly s (input []) (cleanupCost B) := by
    have ht : (fun k : Register => if k ∈ List.finRange 32 then [] else s k) = input [] := by
      funext k
      simp [input, Function.update_eq_self]
    simpa only [ht, rejectAssembly, cleanupCost, List.length_finRange] using run
  by_cases h : s source = []
  · have hv := hbad.resolve_left (by simpa using h)
    have h₁ : (Test.empty source).run s = true := by simp [Test.run, Test.reg, Test.accept, h]
    have h₂ : (Test.empty invalid).run s = false := by simp [Test.run, Test.reg, Test.accept, hv]
    exact (ExecutesWithin.yes (q := rejectAssembly) h₁
      (ExecutesWithin.no (p := finishAssembly) h₂ hclear)).weaken (by unfold finishCost cleanupCost; omega)
  · have h₁ : (Test.empty source).run s = false := by simp [Test.run, Test.reg, Test.accept, h]
    exact (ExecutesWithin.no (p := .branch (.empty invalid) finishAssembly rejectAssembly)
      h₁ hclear).weaken (by unfold finishCost cleanupCost; omega)

private noncomputable def assembleProgram {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (eD : SymbolEnumeration L) (eE : SymbolEnumeration M) (G : Gadgets L M d) : Program :=
  initializeAssembly ;;ₛ counted domainCount (writeDomain eD G.width G.domain) ;;ₛ
    counted relationCount (guardedRecord (writeRecord eD eE G)) ;;ₛ
    finishOrReject

private def instanceFromRecords {M : Signature.{w}} (n : Nat) :
    Option (List (Constraint M n) × Word) → Option (Instance M)
  | some (cs, []) => some ⟨n, cs⟩
  | _ => none

private theorem decode_from_header {M : Signature.{w}} (e : SymbolEnumeration M) (w : Word) :
    let a := readNumber w.tail
    let b := readNumber a.2
    decodeInstance e w =
      if w.head? = some true ∧ (TimeModelSpec.readUnary w.tail).isSome = true ∧
          (TimeModelSpec.readUnary a.2).isSome = true then
        instanceFromRecords a.1
          (TimeModelSpec.readList (TimeModelSpec.readConstraint e a.1) b.1 b.2)
      else none := by
  cases w with
  | nil => rfl
  | cons bit w =>
    cases bit
    · simp [TimeModelSpec.decodeInstance]
    · cases h : TimeModelSpec.readUnary w with
      | none => simp [TimeModelSpec.decodeInstance, h]
      | some p =>
        obtain ⟨n, rest⟩ := p
        have ha : readNumber w = (n, rest) := by simp [readNumber, h]
        cases h' : TimeModelSpec.readUnary rest with
        | none => simp [TimeModelSpec.decodeInstance, ha, h, h']
        | some p =>
          obtain ⟨m, tail⟩ := p
          have hb : readNumber rest = (m, tail) := by simp [readNumber, h']
          simp only [TimeModelSpec.decodeInstance, List.tail_cons, List.head?_cons, h, h', ha, hb,
            Option.isSome_some, and_self, ite_true]
          rw [ha]
          dsimp only
          cases TimeModelSpec.readList (TimeModelSpec.readConstraint e n) m tail with
          | none => rfl
          | some p =>
            obtain ⟨_, tail⟩ := p
            cases tail <;> rfl

private noncomputable def assemblyCost {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (G : Gadgets L M d) (B : Nat) : Nat :=
  let pre := 9 * B + 12 + (((2 + domainCost G B) * B + 1) + ((3 + recordCost G B) * B + 1))
  pre + finishCost (B + pre)

private theorem assembleProgram_exec {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (eD : SymbolEnumeration L) (eE : SymbolEnumeration M) (G : Gadgets L M d) (w : Word) :
    ExecutesWithin (assembleProgram eD eE G) (input w)
      (input (Gadgets.assemblyWord eD eE G w)) (assemblyCost G w.length) := by
  let B := w.length
  let a := readNumber w.tail
  let b := readNumber a.2
  let n := a.1
  let m := b.1
  let rest := b.2
  let c₁ := 9 * B + 12
  let c₂ := (2 + domainCost G B) * B + 1
  let c₃ := (3 + recordCost G B) * B + 1
  let C := c₁ + (c₂ + c₃)
  let limit := B + C
  obtain ⟨flag, hinit, hflag⟩ := initialize_exec w
  let s := initialAssemblyMemory rest flag n m
  let es := domainRecords G.width (fun k => G.domain.atoms.flatMap (atomEdges k)) 0 n
  let cs := domainRecords G.width (fun k => G.domain.atoms.flatMap (atomScopes eD k)) 0 n
  let t := appendRecords es cs (put (put s domainCount []) blockBase (ones (G.width * n)))
  have ha : n + a.2.length ≤ w.tail.length := readNumber_length _
  have hb : m + rest.length ≤ a.2.length := readNumber_length _
  have hw : w.tail.length ≤ B := by dsimp only [B]; simp
  have hn : n ≤ B := by omega
  have hm : m ≤ B := by omega
  have hsub : rest.length ≤ B := by omega
  have hwidth := Nat.mul_le_mul_left G.width (show n + m ≤ B + B by omega)
  have hs : ScratchEmpty s := by
    intro k hk
    simp only [assemblyScratch, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hd := runDomains eD G B 0 n s rfl rfl (by
    simp only [Nat.add_zero]
    exact Nat.mul_le_mul_left _ (by omega)) hs
  have hdom : ExecutesWithin (counted domainCount (writeDomain eD G.width G.domain)) s t c₂ :=
    (by simpa only [Nat.add_zero, es, cs, t] using hd :
      ExecutesWithin (counted domainCount (writeDomain eD G.width G.domain)) s t
        ((2 + domainCost G B) * n + 1)).weaken
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) 1)
  have ht : ScratchEmpty t := scratch_appendRecords es cs _ <|
    scratch_put _ _ (scratch_put _ _ hs _ (Or.inl (by decide))) _ (Or.inl (by decide))
  have htV : t invalid = flag := by
    simp (disch := decide) [t, s, initialAssemblyMemory, appendRecords_frame, Function.update_of_ne]
  have htR : t source = rest := by
    simp (disch := decide) [t, s, initialAssemblyMemory, input, source, appendRecords_frame, Function.update_of_ne]
  have htN : t varCount = ones n := by
    simp (disch := decide) [t, s, initialAssemblyMemory, appendRecords_frame, Function.update_of_ne]
  have htC : t relationCount = ones m := by
    simp (disch := decide) [t, s, initialAssemblyMemory, appendRecords_frame, Function.update_of_ne]
  have htB : t blockBase = ones (G.width * n) := by
    simp (disch := decide) [t, appendRecords_frame]
  let program := counted relationCount (guardedRecord (writeRecord eD eE G))
  have finish (u : Memory) (hrun : ExecutesWithin program t u c₃)
      (hfin : ExecutesWithin finishOrReject u (input (Gadgets.assemblyWord eD eE G w)) (finishCost limit)) :
      ExecutesWithin (assembleProgram eD eE G) (input w)
        (input (Gadgets.assemblyWord eD eE G w)) (assemblyCost G B) := by
    have hf := hinit.seq (hdom.seq (hrun.seq hfin))
    simpa only [assembleProgram, program, assemblyCost, C, limit, c₁, c₂, c₃, Nat.add_assoc] using hf
  have hsize (u : Memory) (hrun : ExecutesWithin program t u c₃) (k : Register) :
      (u k).length ≤ limit := by
    have hfull := hinit.seq (hdom.seq hrun)
    obtain ⟨steps, hsteps, run⟩ := hfull
    have hstart : (input w k).length ≤ B := by
      by_cases hk : k = source <;> simp [input, source, hk, B]
    exact (execution_length_le run k).trans (Nat.add_le_add hstart hsteps)
  have hdecode := decode_from_header eE w
  dsimp only at hdecode
  by_cases hv : flag = []
  · rw [ite_eq_left (hflag.mp hv)] at hdecode
    change decodeInstance eE w =
      instanceFromRecords n (TimeModelSpec.readList (TimeModelSpec.readConstraint eE n) m rest)
      at hdecode
    have hr := runRecords eD eE G n B (G.width * n) m t htN hn
      (htR ▸ hsub) htB htC (by rw [← Nat.mul_add, Nat.add_comm m n]; exact hwidth) ht (htV.trans hv)
    obtain ⟨u, hrun, huSkip, hu⟩ := hr
    rw [htR] at hu
    have huRun : ExecutesWithin program t u c₃ :=
      hrun.weaken (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) 1)
    refine finish u huRun ?_
    cases hread : TimeModelSpec.readList (TimeModelSpec.readConstraint eE n) m rest with
    | none =>
      have hout : Gadgets.assemblyWord eD eE G w = [] := by
        simp [Gadgets.assemblyWord, hdecode, hread, instanceFromRecords]
      rw [hout]
      exact finish_bad u limit (Or.inr (by simpa only [hread] using hu)) (hsize u huRun) huSkip
    | some q =>
      obtain ⟨ds, tail⟩ := q
      rw [hread] at hu
      dsimp only at hu
      let fs := blockRecords G.width (recordEdges G) (G.width * n) ds
      let ks := blockRecords G.width (recordScopes G eD) (G.width * n) ds
      let base := G.width * m + G.width * n
      have huEq : u = appendRecords (es ++ fs) (cs ++ ks)
          (put (put (put (put s domainCount []) source tail) relationCount []) blockBase (ones base)) := by
        change u = appendRecords fs ks (put (put (put t source tail) relationCount []) blockBase (ones base)) at hu
        rw [hu]
        simp only [t, ← appendRecords_update es cs _ _ _ (by decide : source ∉ _),
          ← appendRecords_update es cs _ _ _ (by decide : relationCount ∉ _),
          ← appendRecords_update es cs _ _ _ (by decide : blockBase ∉ _),
          ← appendRecords_append]
        simp (disch := decide) only [update_in_order, Function.update_idem]
      have huRest : u source = tail := by
        simp (disch := decide) [huEq, appendRecords_frame, Function.update_of_ne]
      cases tail with
      | cons bit tl =>
        have hout : Gadgets.assemblyWord eD eE G w = [] := by simp [Gadgets.assemblyWord, hdecode, hread, instanceFromRecords]
        rw [hout]
        exact finish_bad u limit (Or.inl (by simp [huRest])) (hsize u huRun) huSkip
      | nil =>
        let I : Instance M := ⟨n, ds⟩
        have hdI : decodeInstance eE w = some I := by
          simp [hdecode, hread, instanceFromRecords, I]
        have hword : Gadgets.assemblyWord eD eE G w = numericExpansion eD G I := by
          simp [Gadgets.assemblyWord, hdI, numericExpansion_eq]
        rw [hword]
        have hds : ds.length = m := by
          exact readList_length (TimeModelSpec.readConstraint eE n) hread
        have hnvars : (n + ds.length) * G.width = base := by
          rw [hds, Nat.add_mul]
          dsimp only [base]
          rw [Nat.mul_comm n, Nat.mul_comm m, Nat.add_comm]
        change ExecutesWithin finishOrReject u (input (inputWord (es ++ fs) ((n + ds.length) * G.width)
          (cs ++ ks))) (finishCost limit)
        rw [hnvars]
        apply finish_good u (es ++ fs) (cs ++ ks) base limit huRest _ _ _ _ _ _ (hsize u huRun) huSkip
        · simpa (disch := decide) [huEq, s, initialAssemblyMemory, Function.update_of_ne, appendRecords_frame] using hv
        · simp (disch := decide) [huEq, s, initialAssemblyMemory, appendRecords, input, source, Function.update_of_ne]
        · simp (disch := decide) [huEq, s, initialAssemblyMemory, appendRecords, input, source, Function.update_of_ne]
        · simp (disch := decide) [huEq, appendRecords_frame]
        · simp (disch := decide) [huEq, s, initialAssemblyMemory, appendRecords, input, source, Function.update_of_ne]
        · simp (disch := decide) [huEq, s, initialAssemblyMemory, appendRecords, input, source, Function.update_of_ne]
  · rw [ite_eq_right (fun h => hv (hflag.mpr h))] at hdecode
    let u := put t relationCount []
    have hskip := skipRecords_exec (writeRecord eD eE G) t m htC (ht skip (by decide))
      (by simpa only [htV] using hv)
    have hk : 4 ≤ 3 + recordCost G B := by unfold recordCost; omega
    have huRun : ExecutesWithin program t u c₃ := hskip.weaken
      (Nat.add_le_add_right (Nat.mul_le_mul hk hm) 1)
    refine finish u huRun ?_
    have hout : Gadgets.assemblyWord eD eE G w = [] := by simp [Gadgets.assemblyWord, hdecode]
    rw [hout]
    have huv : u invalid ≠ [] := by
      simpa only [u, Function.update_of_ne (by decide : invalid ≠ relationCount), htV] using hv
    have hus : u skip = [] := by
      simpa only [u, Function.update_of_ne (by decide : skip ≠ relationCount)] using ht skip (by decide)
    exact finish_bad u limit (Or.inr huv) (hsize u huRun) hus

private noncomputable def assemblyPolynomial {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (G : Gadgets L M d) : Polynomial Nat :=
  let C := Polynomial.C (R := Nat)
  let X := Polynomial.X (R := Nat)
  let W := C G.width
  let A := C (maxArity M)
  let D := C d
  let F := C (maxAtoms G)
  let R := W * (X + X)
  let atom := 10 * R + 2 * W + C (Fintype.card L.Symbol) + 10 +
    (5 * R + W + 4) * C (maxArity L)
  let glue := (W + 6) * X + 7 * X + 2 * (W * X) + 13 +
    ((5 * R + 5 * (W * X) + 2 * D + D * A + 9) * D + 1)
  let domain := atom * F + 1 + (W + 1)
  let record := 4 * X + 8 + ((atom * F + 1) + ((glue * A + 1) + (W + 1)))
  let pre := 9 * X + 12 + (((2 + domain) * X + 1) + ((3 + record) * X + 1))
  let B := X + pre
  let pack := 12 * (B + 1)
  pre + (2 + pack + ((2 * (B + pack) + 1) * 32 + 1))

private theorem eval_assemblyPolynomial {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (G : Gadgets L M d) (B : Nat) : (assemblyPolynomial G).eval B = assemblyCost G B := by
  simp [assemblyPolynomial, assemblyCost, domainCost, recordCost, relationCost, atomCost, glueCost,
    finishCost, packCost, cleanupCost, Polynomial.eval_ofNat]

end AssemblyMachine

/-- The same-domain hypotheses yield a one-dimensional interpretation using the whole
representing domain. -/
private theorem sameDomain_interpretable {L : Signature.{u}} {M : Signature.{w}}
    (D : Template.{u, v} L) (E : Template.{w, v} M)
    (h : E.Carrier = D.Carrier)
    (hrel : ∀ s : M.Symbol, PPDefinable D
      {t : Fin (M.arity s) → D.Carrier | (fun i => cast h.symm (t i)) ∈ E.Rel s}) :
    ∃ P : PPInterpretation D E, P.val = sameDomainData D E h := by
  let P := sameDomainData D E h
  refine ⟨⟨P, ?_, ?_, ?_, ?_⟩, rfl⟩
  · refine ⟨⟨0, []⟩, fun t => ⟨fun _ => Set.mem_univ t, ?_⟩⟩
    exact fun _ => ⟨t, by ext i; rfl, by simp⟩
  · intro y
    refine ⟨⟨fun _ => cast h y, Set.mem_univ _⟩, ?_⟩
    change cast h.symm (cast h y) = y
    rw [cast_cast]
    rfl
  · let i : Fin (2 * P.dimension) := finProdFinEquiv (0, (0 : Fin 1))
    let j : Fin (2 * P.dimension) := finProdFinEquiv (1, (0 : Fin 1))
    refine ⟨⟨0, [.equal i j]⟩, ?_⟩
    intro t
    have hfree : ∀ (a : Fin (2 * P.dimension + 0) → D.Carrier),
        a ∘ Fin.castAdd 0 = a := fun _ => rfl
    change (∃ a, a ∘ Fin.castAdd 0 = t ∧ ∀ atom ∈ [.equal i j], PPAtom.Holds atom D a) ↔ _
    simp only [hfree, List.mem_singleton, forall_eq, PPAtom.Holds, exists_eq_left]
    change t i = t j ↔ ∃ _h : ∀ k : Fin 2,
        (fun l => t (finProdFinEquiv (k, l))) ∈ Set.univ, cast h.symm (t i) = cast h.symm (t j)
    constructor
    · intro hh
      exact ⟨fun _ => Set.mem_univ _, congrArg (cast h.symm) hh⟩
    · rintro ⟨_, hh⟩
      exact (Equiv.cast h.symm).injective hh
  · intro s
    let r := M.arity s
    obtain ⟨φ, hφ⟩ := hrel s
    have e : r * P.dimension = r := Nat.mul_one r
    refine ⟨cast (congrArg (PPFormula L) e.symm) φ, ?_⟩
    intro t
    have ht : (fun i : Fin r => t (finProdFinEquiv (i, (0 : Fin 1)))) =
        t ∘ Fin.cast e.symm := by
      funext i
      congr 1
      apply Fin.ext
      change (0 : Nat) + 1 * i.val = i.val
      simp
    have hcast {a b : Nat} (h : a = b) (f : PPFormula L b) (t : Fin a → D.Carrier) :
        (cast (congrArg (PPFormula L) h.symm) f).Satisfies D t ↔
          f.Satisfies D (t ∘ Fin.cast h.symm) := by
      subst b
      rfl
    rw [hcast e, hφ]
    change (fun i => cast h.symm ((t ∘ Fin.cast e.symm) i)) ∈ E.Rel s ↔
      ∃ _h : ∀ k : Fin r, (fun l => t (finProdFinEquiv (k, l))) ∈ Set.univ,
        (fun i => cast h.symm (t (finProdFinEquiv (i, (0 : Fin 1))))) ∈ E.Rel s
    rw [← ht]
    exact ⟨fun h => ⟨fun _ => Set.mem_univ _, h⟩, fun ⟨_, h⟩ => h⟩

/-- The remaining machine certificate is solely the pre-elimination assembly.
The semantic proof and the equality-elimination machine consume its exact output. -/
private def AssemblyExecution : Prop :=
  ∀ {L : Signature.{u}} {M : Signature.{w}} {d : Nat}
    (eD : SymbolEnumeration L) (eE : SymbolEnumeration M) (G : Gadgets L M d),
    ∃ b : Polynomial Nat, ∀ w, StackProgram.ExecutesWithin (assembleProgram eD eE G)
      (StackProgram.input w) (StackProgram.input (Gadgets.assemblyWord eD eE G w))
      (b.eval w.length)

private theorem assemblyExecution : AssemblyExecution.{u, w} := by
  intro L M d eD eE G
  refine ⟨assemblyPolynomial G, fun w => ?_⟩
  rw [eval_assemblyPolynomial]
  exact assembleProgram_exec eD eE G w

private theorem interpretationReduction_of_assembly (assembly : AssemblyExecution.{u, w}) :
    InterpretationReduction.{u, v, w, x} := by
  intro L M D E eD eE I
  let P := I.val
  obtain ⟨φ, hd⟩ := I.property.1
  have hrel : ∀ s : M.Symbol, ∃ ψ : PPFormula L (M.arity s * P.dimension),
      ∀ t, Specs.ppFormulaSatisfies ψ D t ↔ t ∈ Specs.interpretationPullback P (E.Rel s) :=
    I.property.2.2.2
  choose ψ hr using hrel
  let G : Gadgets L M P.dimension := ⟨φ, ψ⟩
  obtain ⟨b, hb⟩ := assembly eD eE G
  refine ⟨G, hd, hr, Gadgets.reduce eD eE G,
    reduce_polyTime_of_assembly eD eE G (assembleProgram eD eE G) b hb, ?_, ?_, ?_⟩
  · intro J
    simp [Gadgets.reduce, decodeInstance_encode]
  · intro w hw
    simp [Gadgets.reduce, hw]
  · exact Gadgets.reduce_correct eD eE P G I.property.2.1 hd hr

private theorem sameDomainReduction_of_interpretationReduction
    (reduce : InterpretationReduction.{u, v, w, v}) : SameDomainReduction.{u, v, w} := by
  intro L M D E eD eE h hrel
  obtain ⟨P, hP⟩ := sameDomain_interpretable D E h hrel
  simpa only [hP] using reduce D E eD eE P

/-- The gadget expansion and equality elimination give a polynomial-time reduction
for every primitive-positive interpretation. -/
theorem interpretationReduction : InterpretationReduction.{u, v, w, x} :=
  interpretationReduction_of_assembly assemblyExecution

/-- Primitive-positive definitions on a common domain give the corresponding
polynomial-time reduction. -/
theorem sameDomainReduction : SameDomainReduction.{u, v, w} :=
  sameDomainReduction_of_interpretationReduction interpretationReduction

end TopicsUA.CSP.PrimitivePositiveReduction
