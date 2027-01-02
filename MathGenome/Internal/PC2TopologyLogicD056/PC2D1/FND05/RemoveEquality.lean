import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RemoveEquality
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EffectiveSyntax

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.RemoveEquality
open EffectiveSyntax
universe u v w
variable {L : Language.{u,v}} (h : L.IsRelational) {M N : Type w}
set_option maxHeartbeats 140000

theorem transfer_of_map (A : (extLang L).Structure M) (B : L.Structure N)
    (π : M → N) (sur : Function.Surjective π)
    (eq : ∀ x y, related A x y ↔ π x = π y)
    (rel : ∀ {k} (r : L.Relations k) (x : Fin k → M),
      A.RelMap (old r) x ↔ B.RelMap r (π ∘ x)) : Transfer h A B π := by
  let := A
  let := B
  intro α n p ρ xs
  have tm {n} (x : Fin n → M) (t : L.Term (α ⊕ Fin n)) :
      π ((liftTerm h t).realize (Sum.elim ρ x)) =
        t.realize (Sum.elim (π ∘ ρ) (π ∘ x)) := by
    cases t with
    | var a => cases a <;> rfl
    | func f => exact (h _).elim f
  induction p with
  | falsum => exact Iff.rfl
  | equal a b =>
    rw [body, BoundedFormula.realize_rel₂, BoundedFormula.Realize]
    exact (eq _ _).trans (by rw [tm, tm])
  | rel r ts =>
    rw [body, BoundedFormula.Realize, BoundedFormula.Realize]
    exact (rel r _).trans (by simp only [Function.comp_def, tm])
  | imp p q hp hq => exact imp_congr (hp xs) (hq xs)
  | all p ih =>
    rw [body, BoundedFormula.realize_all, BoundedFormula.realize_all,
      sur.forall]
    exact forall_congr' fun x => (ih _).trans (by rw [Fin.comp_snoc])

theorem models : modelsSpec.{u,v,w} := by
  intro L h M ne
  constructor
  · intro B
    let A : (extLang L).Structure M :=
      { funMap := B.funMap
        RelMap := fun {k} r => match (show L.Relations k ⊕ PLift (k = 2) from r) with
          | .inl s => B.RelMap s
          | .inr ⟨e⟩ => e.symm ▸ (fun x : Fin 2 → M => x 0 = x 1) }
    have e : ∀ x y, related A x y ↔ id x = id y := fun _ _ => Iff.rfl
    refine ⟨A, ⟨?_, ?_⟩, e, transfer_of_map h A B id Function.surjective_id e
      (fun _ _ => Iff.rfl)⟩
    · exact ⟨fun _ => Eq.refl _, fun t => Eq.symm t, fun t s => Eq.trans t s⟩
    · intro k r x y t
      rw [show x = y from funext t]
  · intro A g
    let s : Setoid M := ⟨related A, g.1⟩
    let π := Quotient.mk s
    have sur : Function.Surjective π := Quotient.mk_surjective
    let B : L.Structure (Quotient s) :=
      { funMap := fun {k} f => (h k).elim f
        RelMap := fun r x => A.RelMap (old r) (Quotient.out ∘ x) }
    have e : ∀ x y, related A x y ↔ π x = π y :=
      fun _ _ => ⟨Quotient.sound (s := s), Quotient.exact (s := s)⟩
    refine ⟨Quotient s, ne.map π, B, π, sur, e, transfer_of_map h A B π sur e ?_⟩
    intro k r x
    exact g.2 r x (Quotient.out ∘ π ∘ x) fun i =>
      (e _ _).mpr (Quotient.out_eq (π (x i))).symm

abbrev BF (L : Language) (n : ℕ) := (extLang L).BoundedFormula Empty n
variable {n : ℕ}
theorem cleanInf {p q : BF L n} (a : noEq p) (b : noEq q) : noEq (p ⊓ q) :=
  ⟨⟨a,b,trivial⟩,trivial⟩

theorem cleanAll {p : BF L n} (a : noEq p) : noEq p.alls := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih (p := p.all) a

def conjList {ι : Type*} (f : ι → BF L n) (l : List ι) : BF L n :=
  l.foldr (fun i p => f i ⊓ p) ⊤

theorem cleanList {ι : Type*} (f : ι → BF L n) (a : ∀ i, noEq (f i)) (l : List ι) :
    noEq (conjList f l) := by
  induction l with
  | nil => exact ⟨trivial,trivial⟩
  | cons i l ih => exact cleanInf (a i) ih

theorem realList [A : (extLang L).Structure M] {ι : Type*} (f : ι → BF L n)
    (l : List ι) (v : Empty → M) (x : Fin n → M) :
    (conjList f l).Realize v x ↔ ∀ i ∈ l, (f i).Realize v x := by
  unfold conjList
  induction l <;> simp [*, BoundedFormula.realize_inf]

def testI (L : Language) (i j : Fin n) : BF L n :=
  (ident L).boundedFormula₂ (.var (.inr i)) (.var (.inr j))

def laws (L : Language) : (extLang L).Sentence :=
  let e := @testI 3 L
  (e 0 0 ⊓ ((e 0 1).imp (e 1 0) ⊓ ((e 0 1).imp ((e 1 2).imp (e 0 2))))).alls

theorem realLaws [A : (extLang L).Structure M] :
    M ⊨ laws L ↔ Equivalence (related A) := by
  unfold laws Sentence.Realize
  simp only [BoundedFormula.realize_alls, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, testI, BoundedFormula.realize_rel₂, Term.realize, Sum.elim_inr]
  constructor
  · intro t
    exact ⟨fun x => (t ![x,x,x]).1, fun {x y} => (t ![x,y,y]).2.1,
      fun {x y z} => (t ![x,y,z]).2.2⟩
  · intro e x
    exact ⟨e.refl _, e.symm, e.trans⟩

def compat {k} (r : L.Relations k) : (extLang L).Sentence :=
  let atom (f : Fin k → Fin (k+k)) : BF L (k+k) :=
    .rel (old r) (fun i => .var (.inr (f i)))
  let premise := conjList (fun i : Fin k => testI L (Fin.castAdd k i) (Fin.natAdd k i))
    (List.finRange k)
  (premise.imp ((atom (Fin.castAdd k)).iff (atom (Fin.natAdd k)))).alls

theorem realCompat [A : (extLang L).Structure M] {k} (r : L.Relations k) :
    M ⊨ compat r ↔ ∀ x y : Fin k → M, (∀ i, related A (x i) (y i)) →
      (A.RelMap (old r) x ↔ A.RelMap (old r) y) := by
  unfold compat Sentence.Realize
  simp only [BoundedFormula.realize_alls, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, realList, List.mem_finRange, forall_true_left,
    testI, BoundedFormula.realize_rel₂, Term.realize, Sum.elim_inr]
  constructor
  · intro t x y
    specialize t (Fin.append x y)
    simp only [BoundedFormula.Realize, Term.realize, Sum.elim_inr, Fin.append_left,
      Fin.append_right] at t
    exact t
  · intro t x
    exact t (fun i => x (Fin.castAdd k i)) (fun i => x (Fin.natAdd k i))

theorem cleanBody {n} (p : L.BoundedFormula Empty n) : noEq (body h p) := by
  induction p with
  | imp _ _ ih jh => exact ⟨ih,jh⟩
  | all _ ih => exact ih
  | _ => trivial

theorem axiomsExist (L : Language.{u,v}) [Finite (Σ k, L.Relations k)] :
    ∃ ax : (extLang L).Sentence, noEq ax ∧
      ∀ (M : Type w) [Nonempty M] [A : (extLang L).Structure M], M ⊨ ax ↔ Good A := by
  classical
  let := Fintype.ofFinite (Σ k, L.Relations k)
  let l : List (Σ k, L.Relations k) := Finset.univ.toList
  let f : (Σ k, L.Relations k) → BF L 0 := fun r => compat r.2
  refine ⟨laws L ⊓ conjList f l, cleanInf ?_ (cleanList f ?_ l), ?_⟩
  · apply cleanAll
    exact cleanInf trivial (cleanInf ⟨trivial,trivial⟩ ⟨trivial,trivial,trivial⟩)
  · rintro ⟨k,r⟩
    change noEq (compat r)
    unfold compat
    apply cleanAll
    exact ⟨cleanList (fun i : Fin k => testI L (Fin.castAdd k i) (Fin.natAdd k i)) (fun _ => trivial) _, cleanInf ⟨trivial,trivial⟩ ⟨trivial,trivial⟩⟩
  · intro M _ A
    rw [Sentence.realize_inf, realLaws]
    apply and_congr_right
    intro _
    unfold Sentence.Realize Formula.Realize
    rw [realList]
    constructor
    · intro t k r
      exact (realCompat r).mp (t ⟨k,r⟩ (by simp [l]))
    · rintro t ⟨k,r⟩ _
      exact (realCompat r).mpr (t r)

open Computable

def extended (S : Signature L) : Signature (extLang L) where
  fn := S.fn
  rel := {
    num := fun {n} r => Sum.elim (fun a : L.Relations n => S.rel.num a + 1)
      (fun _ : PLift (n = 2) => 0) r
    inj := by
      intro n a b
      change L.Relations n ⊕ PLift (n = 2) at a b
      cases a <;> cases b <;> simp [(S.rel.inj n).eq_iff]
      · exact fun e => congrArg Sum.inl e
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
    test := fun c => bif c == 0 then 3 else S.rel.test c.pred
    comp := cond (Primrec.beq.to_comp.comp Computable.id (const 0)) (const 3)
      (S.rel.comp.comp pred)
    exactArity := by
      intro c n
      constructor
      · cases c with
        | zero =>
          intro e
          change 3 = n + 1 at e
          exact ⟨Sum.inr ⟨by omega⟩,rfl⟩
        | succ c =>
          intro e
          obtain ⟨a,ha⟩ := (S.rel.exactArity c n).mp e
          exact ⟨Sum.inl a, congrArg Nat.succ ha⟩
      · rintro ⟨a,rfl⟩
        change L.Relations n ⊕ PLift (n = 2) at a
        cases a with
        | inl a => exact arity S.rel a
        | inr e => cases e.down; rfl }

theorem finiteExt (L : Language) [Finite (Σ k, L.Relations k)] :
    Finite (Σ k, (extLang L).Relations k) := by
  let f : Option (Σ k, L.Relations k) → (Σ k, (extLang L).Relations k)
    | none => ⟨2, ident L⟩
    | some r => ⟨r.1, old r.2⟩
  apply Finite.of_surjective f
  rintro ⟨k,r⟩
  change L.Relations k ⊕ PLift (k = 2) at r
  cases r with
  | inl r => exact ⟨some ⟨k,r⟩,rfl⟩
  | inr e => cases e.down; exact ⟨none,rfl⟩

def stepCode (p : Input ℕ) :=
  let a := p.2.1
  let b := p.2.2.1
  bif p.1 == 5 then node 6 0 (pack [a,b])
  else bif p.1 == 6 then node 6 (a+1) b
  else node p.1 p.2.2.2.1 p.2.2.2.2

def rewriteCode := fold 0 stepCode

theorem rewriteComp : Computable rewriteCode := by
  have c : Computable stepCode := by
    have k : Computable (fun p : Input ℕ => p.1) := fst
    have a : Computable (fun p : Input ℕ => p.2.1) := fst.comp snd
    have b : Computable (fun p : Input ℕ => p.2.2.1) := fst.comp (snd.comp snd)
    have t : Computable (fun p : Input ℕ => p.2.2.2) := snd.comp (snd.comp snd)
    have mk := node_pr.to_comp
    have zcode := Computable.const (α := Input ℕ) (0 : ℕ)
    have pairCode := pack_pr.to_comp.comp (list_cons.comp a (list_cons.comp b (const [])))
    have result := cond (Primrec.beq.to_comp.comp k (const 5))
      (mk.comp ((const 6).pair (zcode.pair pairCode)))
      (cond (Primrec.beq.to_comp.comp k (const 6))
        (mk.comp ((const 6).pair ((succ.comp a).pair b))) (mk.comp (k.pair t)))
    exact result
  have d : Computable₂ (fun _ : ℕ => fold 0 stepCode) :=
    fold_comp 0 (g := fun _ : ℕ => stepCode) (c.comp snd).to₂
  exact d.comp (const 0) Computable.id

theorem rewriteCorrect (S : Signature L) {n} (p : L.BoundedFormula Empty n) :
    rewriteCode (fc S Empty.elim p) = fc (extended S) Empty.elim (body h p) := by
  have t {n} (x : L.Term (Empty ⊕ Fin n)) :
      tc (extended S) (vc Empty.elim) (liftTerm h x) = tc S (vc Empty.elim) x := by
    cases x with
    | var => rfl
    | func f => exact (h _).elim f
  unfold rewriteCode
  induction p with
  | falsum => rw [fc, fold_node, fold_zero]; rfl
  | equal a b =>
    rw [fc, fold_node, body, Relations.boundedFormula₂, Relations.boundedFormula, fc]
    simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, t]
    rfl
  | rel r ts =>
    rw [fc, fold_node, body, fc]
    simp only [t]
    rfl
  | imp p q i j => rw [fc, fold_node]; simp only [stepCode, i, j]; rfl
  | all p i => rw [fc, fold_node]; simp only [stepCode, fold_zero, i]; rfl

def attach (a b : ℕ) := node 7 (node 7 a (node 7 b (node 4 0 0))) (node 4 0 0)

theorem attachComp (a : ℕ) : Computable (fun x => attach a (rewriteCode x)) := by
  have mk := node_pr.to_comp
  exact mk.comp ((const 7).pair ((mk.comp ((const 7).pair ((const a).pair
    (mk.comp ((const 7).pair (rewriteComp.pair (const _))))))).pair (const _)))

theorem sentenceTransfer [A : (extLang L).Structure M] [B : L.Structure N]
    {π : M → N} (t : Transfer h A B π) (p : L.Sentence) :
    M ⊨ body h p ↔ N ⊨ p := by
  have e := t p default default
  rw [Subsingleton.elim (π ∘ (default : Empty → M)) default,
    Subsingleton.elim (π ∘ (default : Fin 0 → M)) default] at e
  exact e

theorem reduction : reductionSpec.{u,v,w} := by
  intro L h fin S
  obtain ⟨ax, clean, good⟩ := axiomsExist.{u,v,w} L
  refine ⟨h, finiteExt L, extended S, ax, fun x => attach (sent (extended S) ax) (rewriteCode x),
    clean, good, attachComp _, fun p => ⟨cleanInf clean (cleanBody h p), ?_, ?_⟩⟩
  · unfold sent
    dsimp only
    rw [rewriteCorrect h S]
    rfl
  constructor
  · rintro ⟨M, ne, B, hp⟩
    obtain ⟨A, g, _, t⟩ := (models h M).1 B
    exact ⟨M, ne, A, (Sentence.realize_inf M).mpr
      ⟨(good M).mpr g, (sentenceTransfer h t p).mpr hp⟩⟩
  · rintro ⟨M, ne, A, hp⟩
    obtain ⟨ha,hb⟩ := (Sentence.realize_inf M).mp hp
    obtain ⟨N, nn, B, π, _, _, t⟩ := (models h M).2 A ((good M).mp ha)
    exact ⟨N, nn, B, (sentenceTransfer h t p).mp hb⟩

end PC2D1.FND05.RemoveEquality
