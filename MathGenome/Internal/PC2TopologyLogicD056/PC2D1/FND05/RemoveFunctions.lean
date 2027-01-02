import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RemoveFunctions
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EffectiveSyntax
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
namespace PC2D1.FND05.RemoveFunctions
open EffectiveSyntax
universe u v w
variable {L : Language.{u,v}} {M : Type w} {α β : Type} {k n : ℕ}
set_option maxHeartbeats 220000

abbrev R := relational
abbrev B (L : Language) (α : Type) (k : ℕ) := (R L).BoundedFormula α k

def test (g : α → β) (ps : Fin k → (R L).Formula (Option α)) (q : B L β k) :
    (R L).Formula β :=
  (List.ofFn (fun i : Fin k => BoundedFormula.relabel
    (fun x : Option α => x.elim (Sum.inr i) (Sum.inl ∘ g)) (ps i)) |>.foldr (· ⊓ ·) q).exs

def out (f : L.Functions k) : B L (Option α) k :=
  .rel (Predicate.graph f) (Fin.cons (.var (.inl none)) (fun i => .var (.inr i)))

def value : L.Term α → (R L).Formula (Option α)
  | .var i => .equal (.var (.inl none)) (.var (.inl (some i)))
  | .func f ts => test some (fun i => value (ts i)) (out f)

def atom (ps : Fin k → (R L).Formula (Option (Empty ⊕ Fin n))) (q : B L (Empty ⊕ Fin n) k) :
    B L Empty n := BoundedFormula.relabel id (test id ps q)

def tr : ∀ {n}, L.BoundedFormula Empty n → B L Empty n
  | _, .falsum => .falsum
  | _, .equal a b => atom ![value a, value b] (k := 2)
      (.equal (.var (.inr 0)) (.var (.inr 1)))
  | _, .rel r ts => atom (fun i => value (ts i)) (.rel (Predicate.old r) fun i => .var (.inr i))
  | _, .imp p q => .imp (tr p) (tr q)
  | _, .all p => .all (tr p)

def law (f : L.Functions k) : (R L).Sentence :=
  let z : Fin (k+2) := Fin.last _
  let y := (Fin.last k).castSucc
  let p : B L Empty (k+2) := .rel (Predicate.graph f)
    (Fin.cons (.var (.inr z)) fun i => .var (.inr i.castSucc.castSucc))
  ((p.iff (.equal (.var (.inr z)) (.var (.inr y)))).all.ex).alls

section
variable [(R L).Structure M]

theorem fold_iff (l : List (B L β k)) (q : B L β k) (ρ : β → M) (x : Fin k → M) :
    (l.foldr (· ⊓ ·) q).Realize ρ x ↔ (∀ p ∈ l, p.Realize ρ x) ∧ q.Realize ρ x := by
  induction l <;> simp [*, and_assoc]

theorem test_iff (g : α → β) (ps : Fin k → (R L).Formula (Option α)) (q : B L β k)
    (ρ : β → M) (a : Fin k → M)
    (h : ∀ i y, (ps i).Realize (fun x => x.elim y (ρ ∘ g)) ↔ y = a i) :
    (test g ps q).Realize ρ ↔ q.Realize ρ a := by
  unfold test
  rw [BoundedFormula.realize_exs]
  have e (x : Fin k → M) (i : Fin k) :
      (BoundedFormula.relabel (fun t : Option α => t.elim (Sum.inr i) (Sum.inl ∘ g))
        (ps i)).Realize ρ x ↔ x i = a i := by
    rw [BoundedFormula.realize_relabel, ← h]
    unfold Formula.Realize
    apply iff_of_eq
    congr 1
    · funext t
      cases t <;> simp
    · exact Subsingleton.elim _ _
  simp only [fold_iff, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, e]
  simp only [← funext_iff, exists_eq_left]

theorem cons_map {A C : Type*} (g : A → C) (a : A) (t : Fin k → A) :
    (fun i => g ((Fin.cons a t : Fin (k+1) → A) i)) = Fin.cons (g a) (fun i => g (t i)) := by
  funext i
  cases i using Fin.cases <;> simp

theorem law_iff (f : L.Functions k) :
    M ⊨ law f ↔ ∀ x : Fin k → M, ∃! y : M,
      RelMap (L := R L) (Predicate.graph f) (Fin.cons y x) := by
  unfold law Sentence.Realize
  simp only [BoundedFormula.realize_alls, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_iff]
  simp only [BoundedFormula.Realize, cons_map, Term.realize, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc]
  unfold ExistsUnique
  exact forall_congr' fun x => exists_congr fun y => ⟨fun h => ⟨(h y).mpr rfl,
    fun z => (h z).mp⟩, fun h z => ⟨h.2 z, fun e => e.symm ▸ h.1⟩⟩

variable [L.Structure M] (h : Matches (L := L) (M := M))
include h

theorem value_iff (t : L.Term α) (ρ : α → M) (y : M) :
    (value t).Realize (fun x => x.elim y ρ) ↔ y = t.realize ρ := by
  induction t generalizing y with
  | var => rfl
  | func f ts ih =>
    rw [value, test_iff some _ _ (fun x : Option α => x.elim y ρ) (fun i => (ts i).realize ρ) ih]
    simp only [out, BoundedFormula.Realize, cons_map, Term.realize, Sum.elim_inl, Sum.elim_inr]
    exact h.2 f _ y

theorem atom_iff (ts : Fin k → L.Term (Empty ⊕ Fin n)) (q : B L (Empty ⊕ Fin n) k)
    (ρ : Empty → M) (x : Fin n → M) :
    (atom (fun i => value (ts i)) q).Realize ρ x ↔
    q.Realize (Sum.elim ρ x) (fun i => (ts i).realize (Sum.elim ρ x)) := by
  unfold atom
  rw [BoundedFormula.realize_relabel, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id,
    Function.comp_id, Subsingleton.elim (x ∘ (Fin.natAdd n : Fin 0 → Fin n)) default]
  exact test_iff _ _ _ _ _ (fun i => value_iff h (ts i) _)

theorem tr_iff (p : L.BoundedFormula Empty n) (ρ : Empty → M) (x : Fin n → M) :
    (tr p).Realize ρ x ↔ p.Realize ρ x := by
  induction p with
  | falsum => rfl
  | equal a b =>
    exact atom_iff h ![a,b] (.equal (.var (.inr 0)) (.var (.inr 1))) ρ x
  | rel r ts => rw [tr, atom_iff h]; exact h.1 r _
  | imp p q i j => exact imp_congr (i x) (j x)
  | all p i => exact forall_congr' fun a => i (Fin.snoc x a)
end

theorem expand [L.Structure M] :
    ∃ I : (R L).Structure M, letI := I; Matches (L := L) (M := M) := by
  let I : (R L).Structure M := {
    funMap := fun f => Empty.elim f
    RelMap := fun {n} (r : Predicate L n) => match r with
      | .old r => RelMap r
      | .graph f => fun x => x 0 = funMap f (Fin.tail x) }
  refine ⟨I, fun r x => Iff.rfl, ?_⟩
  intro n f x y
  change (Fin.cons y x : Fin (n+1) → M) 0 = funMap f (Fin.tail (Fin.cons y x : Fin (n+1) → M)) ↔ _
  simp

theorem recover [(R L).Structure M] (h : Graphs L M) :
    ∃ I : L.Structure M, letI := I; Matches (L := L) (M := M) := by
  let I : L.Structure M := {
    funMap := fun f x => (h f x).exists.choose
    RelMap := fun r => RelMap (L := R L) (Predicate.old r) }
  refine ⟨I, fun r x => Iff.rfl, ?_⟩
  intro n f x y
  have e := (h f x).exists.choose_spec
  exact ⟨fun p => (h f x).unique p e, fun eq => eq.symm ▸ e⟩

theorem graphs_of_matches [L.Structure M] [(R L).Structure M] (h : Matches (L := L) (M := M)) :
    Graphs L M := fun f x => ⟨funMap f x, (h.2 f x _).mpr rfl, fun _ => (h.2 f x _).mp⟩

theorem finiteR (L : Language) [Finite L.Symbols] : Finite (R L).Symbols := by
  let f : L.Symbols → (R L).Symbols
    | .inl ⟨_,a⟩ => .inr ⟨_,Predicate.graph a⟩
    | .inr ⟨_,a⟩ => .inr ⟨_,Predicate.old a⟩
  apply Finite.of_surjective f
  rintro (⟨_,a⟩|⟨_,a⟩)
  · cases a
  · change Predicate L _ at a
    cases a with
    | old r => exact ⟨.inr ⟨_,r⟩, rfl⟩
    | graph g => exact ⟨.inl ⟨_,g⟩, rfl⟩

open Computable

theorem table {D : Type*} [Finite D] {A : Type} [Primcodable A]
    (num : D → ℕ) (inj : Function.Injective num)
    (f : D → A → ℕ) (hf : ∀ i, Computable (f i)) :
    ∃ g : ℕ → A → ℕ, Computable₂ g ∧ (∀ i, g (num i) = f i) ∧
      ∀ c, (∀ i, num i ≠ c) → ∀ a, g c a = 0 := by
  obtain ⟨l,_,hl⟩ := Finite.exists_univ_list D
  suffices ∀ s : List D, ∃ g : ℕ → A → ℕ, Computable₂ g ∧ (∀ i ∈ s, g (num i) = f i) ∧
      ∀ c, (∀ i ∈ s, num i ≠ c) → ∀ a, g c a = 0 by
    obtain ⟨g,hg,e,d⟩ := this l
    exact ⟨g,hg,fun i => e i (hl i),fun c h => d c (fun i _ => h i)⟩
  intro s
  induction s with
  | nil => exact ⟨fun _ _ => 0,(const 0).to₂,by simp,fun _ _ _ => rfl⟩
  | cons i s ih =>
    obtain ⟨g,hg,e,d⟩ := ih
    refine ⟨fun c a => bif num i == c then f i a else g c a,
      (cond (Primrec.beq.to_comp.comp (const _) fst) ((hf i).comp snd) hg).to₂,?_,?_⟩
    · intro j hj
      by_cases h : i = j
      · subst j; simp
      · simp [inj.eq_iff,h,e j ((List.mem_cons.mp hj).resolve_left (Ne.symm h))]
    · intro c h a
      simp [h i (by simp),d c (fun j hj => h j (by simp [hj]))]

theorem alphabet (F : ℕ → Type*) [Finite (Σ n, F n)] : Nonempty (Alphabet F) := by
  classical
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin (Σ n, F n)
  let num := fun i => (e i).val
  have inj : Function.Injective num := Fin.val_injective.comp e.injective
  obtain ⟨g,hg,eg,dg⟩ := table num inj (fun i (_ : ℕ) => i.1+1) (fun _ => const _)
  refine ⟨⟨fun {n} a => num ⟨n,a⟩,fun n a b h => eq_of_heq (Sigma.mk.inj (inj h)).2,
    fun c => g c 0,hg.comp Computable.id (const 0),?_⟩⟩
  intro c n
  constructor
  · intro h
    by_cases hc : ∃ i, num i = c
    · obtain ⟨⟨m,a⟩,rfl⟩ := hc
      rw [eg] at h
      have : m = n := Nat.succ.inj h
      subst n
      exact ⟨a,rfl⟩
    · rw [dg c (not_exists.mp hc)] at h
      contradiction
  · rintro ⟨a,rfl⟩
    rw [eg]

theorem signature (L : Language) [Finite L.Symbols] : Nonempty (Signature L) := by
  have : Finite (Σ n, L.Functions n) := Finite.of_injective
    (Sum.inl : _ → L.Symbols) Sum.inl_injective
  have : Finite (Σ n, L.Relations n) := Finite.of_injective
    (Sum.inr : _ → L.Symbols) Sum.inr_injective
  exact ⟨⟨(alphabet _).some,(alphabet _).some⟩⟩

def negC (a : ℕ) := node 7 a (node 4 0 0)
def andC (a b : ℕ) := negC (node 7 a (negC b))
def exC : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => exC k (negC (node 8 0 (negC a)))

theorem and_pr : Primrec₂ andC := by
  have neg : Primrec negC := node_pr.comp ((Primrec.const 7).pair
    (Primrec.id.pair (.const _)))
  exact neg.comp (node_pr.comp ((Primrec.const 7).pair (Primrec.fst.pair (neg.comp .snd))))

theorem ex_comp (k : ℕ) : Computable (exC k) := by
  have neg : Computable negC := node_pr.to_comp.comp ((const 7).pair
    (Computable.id.pair (const _)))
  induction k with
  | zero => exact Computable.id
  | succ k ih => exact ih.comp (neg.comp (node_pr.to_comp.comp ((const 8).pair ((const 0).pair neg))))

def opt (u : α → ℕ) (x : Option α) : ℕ := x.elim 0 (Nat.succ ∘ u)
def idx : Empty ⊕ Fin n → ℕ := Sum.elim Empty.elim Fin.val

def testC (k : ℕ) (e : ℕ → ℕ) (q : ℕ) (l : List ℕ) :=
  exC k ((List.ofFn fun i : Fin k =>
    edit (fun j => bif j == 0 then bound i.val else free (e j.pred))
      (fun j => bound (k+j)) (l.getD i.val 0)).foldr andC q)

theorem test_comp' (k : ℕ) (e : ℕ → ℕ) (he : Computable e) (q : ℕ) :
    Computable (testC k e q) := by
  have a : Primrec (fun l : List ℕ => l.foldr andC q) :=
    Primrec.list_foldr (h := fun (_ : List ℕ) (p : ℕ × ℕ) => andC p.1 p.2) .id (.const q)
      (and_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  apply (ex_comp k).comp
  apply a.to_comp.comp
  apply Computable.list_ofFn
  intro i
  have b : Computable (fun j : ℕ => bif j == 0 then bound i.val else free (e j.pred)) :=
    cond (Primrec.beq.to_comp.comp Computable.id (const 0)) (const _)
      (free_comp.comp (he.comp pred))
  have c : Computable (fun j => bound (k+j)) :=
    bound_comp.comp (Primrec.nat_add.to_comp.comp (const k) Computable.id)
  exact (edit_comp (b.comp snd).to₂ (c.comp snd).to₂).comp
    (const 0) ((Primrec.list_getD 0).to_comp.comp Computable.id (const _))

variable (S : Signature L) (T : Signature (R L))

theorem ex_code (v : β → ℕ) (q : B L β k) : fc T v q.exs = exC k (fc T v q) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih q.ex

theorem and_code (v : β → ℕ) (q : B L β k) (l : List (B L β k)) :
    fc T v (l.foldr (· ⊓ ·) q) = (l.map (fc T v)).foldr andC (fc T v q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change andC (fc T v a) (fc T v _) = andC (fc T v a) _
    rw [ih]

theorem test_code (g : α → β) (u : α → ℕ) (v : β → ℕ) (e : ℕ → ℕ)
    (he : ∀ x, v (g x) = e (u x)) (ps : Fin k → (R L).Formula (Option α)) (q : B L β k) :
    testC k e (fc T v q) (List.ofFn fun i => fc T (opt u) (ps i)) =
      fc T v (test g ps q) := by
  unfold test testC
  rw [ex_code, and_code, List.map_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, List.getD, List.getElem?_ofFn, i.isLt, dite_eq_left,
    Option.getD_some, Fin.eta]
  apply edit_fc
  rintro m ((_|x)|j) <;> simp [vc,opt,BoundedFormula.relabelAux,he]

def closeC (n : ℕ) := edit bound (fun j => bound (n+j))

theorem close_code (p : (R L).Formula (Empty ⊕ Fin n)) :
    closeC n (fc T idx p) = fc T Empty.elim (BoundedFormula.relabel id p) := by
  apply edit_fc
  rintro m ((x|i)|j)
  · cases x
  all_goals simp [vc,idx,BoundedFormula.relabelAux]

def fnC (a : Σ n, L.Functions n) := testC a.1 Nat.succ
  (fc T (opt (@idx 0)) (out a.2))

def relC (a : Σ n, L.Relations n) := testC a.1 id
  (fc T (@idx 0) (BoundedFormula.rel (L := R L) (Predicate.old a.2)
    (fun i => .var (.inr i)) : B L _ a.1))

def eqC := testC 2 id (node 5 (bound 0) (bound 1))

theorem fn_code (f : L.Functions k) (ts : Fin k → L.Term (Empty ⊕ Fin n)) :
    fnC T ⟨_,f⟩ (List.ofFn fun i => fc T (opt idx) (value (ts i))) =
    fc T (opt idx) (value (.func f ts)) := by
  rw [value, ← test_code T some idx _ Nat.succ (fun _ => rfl)]
  unfold fnC
  have e : fc T (opt (@idx 0)) (out f) = fc T (opt (@idx n)) (out f) := by
    simp only [out,fc,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,tc]
    rfl
  rw [e]

theorem num_inj {F : ℕ → Type*} (A : Alphabet F) :
    Function.Injective (fun i : Σ n, F n => A.num i.2) := by
  rintro ⟨n,a⟩ ⟨m,b⟩ h
  change A.num a = A.num b at h
  obtain rfl := sameArity A h
  rw [A.inj _ h]

abbrev Lookup := ℕ → List ℕ → ℕ
def terms (f : Lookup) := fold (0, ([] : List ℕ)) fun p =>
  let a := p.2.1
  let l := p.2.2.2.1
  let r := p.2.2.2.2
  (bif p.1 == 2 then node 5 (free 0) (free a.succ) else f a r.2, l.1 :: r.2)

theorem terms_comp {f : Lookup} (hf : Computable₂ f) : Computable (terms f) := by
  let A := Input (ℕ × List ℕ)
  have a : Computable (fun p : A => p.2.1) := fst.comp snd
  have l : Computable (fun p : A => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have r : Computable (fun p : A => p.2.2.2.2.2) := snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have g := (cond (Primrec.beq.to_comp.comp (fst : Computable (@Prod.fst ℕ (ℕ × ℕ ×
      (ℕ × List ℕ) × (ℕ × List ℕ)))) (const 2))
    (node_pr.to_comp.comp ((const 5).pair ((const (free 0)).pair (free_comp.comp (succ.comp a)))))
    (hf.comp a r)).pair (list_cons.comp (fst.comp l) r)
  exact (fold_comp (0,[]) (g.comp snd).to₂).comp (const 0) Computable.id

theorem terms_pack (f : Lookup) (l : List ℕ) :
    (terms f (pack l)).2 = l.map (fun c => (terms f c).1) := by
  induction l with
  | nil => simp [terms,pack]
  | cons a l ih =>
    change (terms f (node 0 a (pack l))).2 = (terms f a).1 :: _
    rw [← ih]
    simp [terms]

variable {f r : Lookup}
theorem term_code (hf : ∀ a : Σ n, L.Functions n, f (S.fn.num a.2) = fnC T a)
    (t : L.Term (Empty ⊕ Fin n)) :
    (terms f (tc S (vc Empty.elim) t)).1 = fc T (opt idx) (value t) := by
  induction t with
  | var i =>
    cases i with
    | inl i => cases i
    | inr i => simp [tc,vc,bound,terms,value,fc,opt,idx,free]
  | func a ts ih =>
    rw [tc, ← fn_code]
    have e (x y) : (terms f (node 3 x y)).1 = f x (terms f y).2 := by simp [terms]
    rw [e, hf ⟨_,a⟩, terms_pack, List.map_ofFn]
    simp only [Function.comp_def,ih]

def tab (b : ℕ) (g : ℕ → ℕ) := (List.range (b+1)).map g

theorem tab_comp {A : Type} [Primcodable A] {b : A → ℕ} {g : A → ℕ → ℕ}
    (hb : Computable b) (hg : Computable₂ g) : Computable (fun a => tab (b a) (g a)) := by
  have H : Computable₂ (fun (a : A) (p : ℕ × List ℕ) => p.2 ++ [g a p.1]) :=
    (list_concat.comp (snd.comp snd) (hg.comp fst (fst.comp snd))).to₂
  apply (Computable.nat_rec (succ.comp hb) (const []) H).of_eq
  intro a
  unfold tab
  change Nat.rec (motive := fun _ => List ℕ) [] (fun i l => l ++ [g a i]) (b a + 1) = _
  induction (b a + 1) with
  | zero => rfl
  | succ n ih => simp [List.range_succ,ih]

theorem get_tab (b : ℕ) (g : ℕ → ℕ) (h : n ≤ b) :
    (tab b g).getD n 0 = g n := by
  simp [tab,List.getD, Nat.lt_succ_of_le h]

def entry (f r : Lookup) (p : Input (List ℕ)) (d : ℕ) :=
  let a := p.2.1
  let c := p.2.2.1
  let l := p.2.2.2.1
  let s := p.2.2.2.2
  bif p.1 == 4 then node 4 0 0 else
  bif p.1 == 5 then closeC d (eqC [(terms f a).1,(terms f c).1]) else
  bif p.1 == 6 then closeC d (r a (terms f c).2) else
  bif p.1 == 7 then node 7 (l.getD d 0) (s.getD d 0) else
  node 8 0 (s.getD (d+1) 0)

def formStep (f r : Lookup) (b : ℕ) (p : Input (List ℕ)) := tab b (entry f r p)

def forms (f r : Lookup) (b : ℕ) := fold [] (formStep f r b)

theorem entry_comp (hf : Computable₂ f) (hr : Computable₂ r) : Computable₂ (entry f r) := by
  have hc : Computable₂ closeC := edit_comp (bound_comp.comp snd).to₂
    (bound_comp.comp Primrec.nat_add.to_comp).to₂
  have p : Computable (fun x : Input (List ℕ) × ℕ => x.1) := fst
  have a := fst.comp (snd.comp p)
  have c := fst.comp (snd.comp (snd.comp p))
  have l := fst.comp (snd.comp (snd.comp (snd.comp p)))
  have s := snd.comp (snd.comp (snd.comp (snd.comp p)))
  have t := fun i : ℕ => Primrec.beq.to_comp.comp (fst.comp p) (const i)
  have u := (terms_comp hf).comp a
  have v := (terms_comp hf).comp c
  have get := (Primrec.list_getD (0 : ℕ)).to_comp
  exact (cond (t 4) (const (node 4 0 0)) (cond (t 5)
    (hc.comp snd ((test_comp' 2 _root_.id Computable.id (node 5 (bound 0) (bound 1))).comp (list_cons.comp (fst.comp u)
      (list_cons.comp (fst.comp v) (const [])))))
    (cond (t 6) (hc.comp snd (hr.comp a (snd.comp v)))
      (cond (t 7) (node_pr.to_comp.comp ((const 7).pair
        ((get.comp l snd).pair (get.comp s snd))))
        (node_pr.to_comp.comp ((const 8).pair ((const 0).pair (get.comp s (succ.comp snd))))))))).to₂

theorem forms_comp (hf : Computable₂ f) (hr : Computable₂ r) : Computable₂ (forms f r) :=
  fold_comp [] (g := formStep f r)
    (tab_comp (g := fun x : ℕ × Input (List ℕ) => entry f r x.2) fst
      ((entry_comp hf hr).comp (snd.comp fst) snd).to₂).to₂

theorem forms_code
    (hf : ∀ a : Σ n, L.Functions n, f (S.fn.num a.2) = fnC T a)
    (hr : ∀ a : Σ n, L.Relations n, r (S.rel.num a.2) = relC T a)
    (b : ℕ) (p : L.BoundedFormula Empty n) (h : n + fc S Empty.elim p ≤ b) :
    (forms f r b (fc S Empty.elim p)).getD n 0 = fc T Empty.elim (tr p) := by
  have left (i a c) : a < node i a c :=
    Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))
  have right (i a c) : c < node i a c :=
    Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))
  induction p with
  | falsum => simp only [forms,fc,fold_node,formStep,entry,get_tab _ _ (Nat.le_of_add_right_le h),tr]; simp [*]
  | equal a c =>
    have d := Nat.le_of_add_right_le h
    rw [fc, tr,atom, ← close_code T, ← test_code T id idx idx id (fun _ => rfl)]
    unfold forms
    rw [fold_node]
    unfold formStep
    rw [get_tab _ _ d]
    unfold entry
    simp only [beq_iff_eq, Bool.cond_eq_ite, OfNat.ofNat, ↓reduceIte,
      term_code S T hf]
    rfl
  | rel a ts =>
    have d := Nat.le_of_add_right_le h
    rw [fc,tr,atom, ← close_code T, ← test_code T id idx idx id (fun _ => rfl)]
    unfold forms
    rw [fold_node]
    unfold formStep
    rw [get_tab _ _ d]
    unfold entry
    simp [terms_pack,hr ⟨_,a⟩,List.map_ofFn,Function.comp_def,term_code S T hf,relC,fc,tc]
    rfl
  | imp p q i j =>
    rw [fc] at h
    have a := left 7 (fc S Empty.elim p) (fc S Empty.elim q)
    have c := right 7 (fc S Empty.elim p) (fc S Empty.elim q)
    specialize i (by omega)
    specialize j (by omega)
    unfold forms at *
    simp only [fc,fold_node,formStep,entry,get_tab _ _ (Nat.le_of_add_right_le h),tr,i,j]; simp [*]
  | all p i =>
    rw [fc] at h
    have a := right 8 0 (fc S Empty.elim p)
    specialize i (by omega)
    unfold forms at *
    simp only [fc,fold_node,formStep,entry,get_tab _ _ (Nat.le_of_add_right_le h),tr,i]; simp [*]

theorem effective [Finite L.Symbols] (a : (R L).Sentence) :
    ∃ c : ℕ → ℕ, Computable c ∧ ∀ p, c (sent S p) = sent T (a ⊓ tr p) := by
  have : Finite (Σ n, L.Functions n) := Finite.of_injective
    (Sum.inl : _ → L.Symbols) Sum.inl_injective
  have : Finite (Σ n, L.Relations n) := Finite.of_injective
    (Sum.inr : _ → L.Symbols) Sum.inr_injective
  obtain ⟨f,hf,ef,_⟩ := table _ (num_inj S.fn) (fnC T)
    (fun _ => test_comp' _ _ succ _)
  obtain ⟨r,hr,er,_⟩ := table _ (num_inj S.rel) (relC T)
    (fun _ => test_comp' _ _ Computable.id _)
  refine ⟨fun c => andC (sent T a) ((forms f r c c).getD 0 0),
    and_pr.to_comp.comp (const _) ((Primrec.list_getD 0).to_comp.comp
      ((forms_comp hf hr).comp Computable.id Computable.id) (const 0)),?_⟩
  intro p
  have e := forms_code S T ef er (sent S p) p (by simp [sent])
  exact congrArg (andC (sent T a)) e

theorem reduction : reductionSpec.{u,v,w} := by
  intro L hL
  have : Finite (Σ n, L.Functions n) := Finite.of_injective
    (Sum.inl : _ → L.Symbols) Sum.inl_injective
  have := finiteR L
  let a : (R L).Sentence := Formula.iInf (fun i : Σ n, L.Functions n => law i.2)
  have ax (M : Type w) [(R L).Structure M] : M ⊨ a ↔ Graphs L M := by
    unfold Sentence.Realize a
    rw [Formula.realize_iInf]
    exact ⟨fun h _ f => (law_iff f).mp (h ⟨_,f⟩),
      fun h i => (law_iff i.2).mpr (h i.2)⟩
  refine ⟨fun _ => inferInstanceAs (IsEmpty Empty),this,signature _,signature _,
    a,@value L,tr,fun S T => effective S T a,?_⟩
  intro M _
  have transfer [L.Structure M] [(R L).Structure M] (h : Matches (L := L) (M := M))
      (p : L.Sentence) : M ⊨ (a ⊓ tr p) ↔ M ⊨ p := by
    rw [Sentence.realize_inf, and_iff_right ((ax M).mpr (graphs_of_matches h))]
    exact tr_iff h p default default
  refine ⟨fun [_] => expand, fun [_] => ⟨ax M, fun h => recover ((ax M).mp h)⟩,
    fun [_] [_] h => ⟨(ax M).mpr (graphs_of_matches h),fun {_} t => value_iff h t,transfer h⟩,?_⟩
  intro p
  constructor
  · rintro ⟨I,h⟩
    obtain ⟨J,e⟩ := expand (L := L) (M := M)
    exact ⟨J,(transfer e p).mpr h⟩
  · rintro ⟨J,h⟩
    have ha := h
    rw [Sentence.realize_inf] at ha
    obtain ⟨I,e⟩ := recover ((ax M).mp ha.1)
    exact ⟨I,(transfer e p).mp h⟩
end PC2D1.FND05.RemoveFunctions
