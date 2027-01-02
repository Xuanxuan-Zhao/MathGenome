import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.KnightCoding
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_01

open FirstOrder FirstOrder.Language Encodable
namespace PC2D1.FND05.KnightCoding
open EffectiveSyntax Presentation Oracle C04_01 Computable
noncomputable section
universe u v
variable {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ)
set_option maxHeartbeats 350000
abbrev Row := List ℕ
abbrev Test := Bool × ℕ × Row × ℕ
def ask (q : Test) (f : ℕ → ℕ) :=
  let a := (q.2.1,q.2.2.1.map f)
  bif q.1 then fnQuery a (f q.2.2.2) else relQuery a
/-- Basic tests use a relation or the graph of a function. The arity guard
makes malformed tests independent of the presentation. -/
def readQ (q : Test) (f : ℕ → ℕ) :=
  (bif q.1 then S.fn.test q.2.1 else S.rel.test q.2.1) == q.2.2.1.length+1 &&
    bit (fullAtomic S A) (ask q f)

lemma atom (p : L.Formula ℕ) (hp : p.IsAtomic) :
    bit (fullAtomic S A) (fc S id p) = true ↔ (letI := A; p.Realize id) := by
  rw [bit_true]
  constructor
  · rintro ⟨q,hq,_,hr⟩
    have eq : q = p := fc_inj S Function.injective_id hq
    subst q
    exact hr
  · exact fun h => ⟨p,rfl,fun _ => hp,h⟩

def nm (x : ℕ) : L.Term (ℕ ⊕ Fin 0) := .var (.inl x)

lemma fn {n} (g : L.Functions n) (a : Fin n → ℕ) (b : ℕ) (f : ℕ → ℕ) :
    readQ S A (true,S.fn.num g,List.ofFn a,b) f = true ↔
      (letI := A; Structure.funMap g (f ∘ a) = f b) := by
  have ht := (S.fn.exactArity _ n).mpr ⟨g,rfl⟩
  simp only [readQ,ask,fnQuery,encodedArgs,Bool.cond_true,List.length_ofFn,ht,beq_self_eq_true,
    Bool.true_and,List.map_ofFn]
  exact atom S A _ (.equal (.func g (nm ∘ f ∘ a)) (nm (f b)))

lemma rel {n} (g : L.Relations n) (a : Fin n → ℕ) (b : ℕ) (f : ℕ → ℕ) :
    readQ S A (false,S.rel.num g,List.ofFn a,b) f = true ↔
      (letI := A; Structure.RelMap g (f ∘ a)) := by
  have ht := (S.rel.exactArity _ n).mpr ⟨g,rfl⟩
  simp only [readQ,ask,relQuery,encodedArgs,Bool.cond_false,List.length_ofFn,ht,beq_self_eq_true,
    Bool.true_and,List.map_ofFn]
  exact atom S A _ (.rel g (nm ∘ f ∘ a))


lemma transport (e : ℕ ≃ ℕ) (q : Test) (f : ℕ → ℕ) :
    readQ S (pullback A e) q f = readQ S A q (e ∘ f) := by
  obtain ⟨t,i,l,b⟩ := q
  apply Bool.eq_iff_iff.mpr
  cases t
  · by_cases h : S.rel.test i = l.length+1
    · obtain ⟨r,rfl⟩ := (S.rel.exactArity _ _).mp h
      have hr := rel S (pullback A e) r l.get b f
      have hs := rel S A r l.get b (e ∘ f)
      rw [List.ofFn_get] at hr hs
      exact hr.trans hs.symm
    · simp [readQ,h]
  · by_cases h : S.fn.test i = l.length+1
    · obtain ⟨r,rfl⟩ := (S.fn.exactArity _ _).mp h
      have hr := fn S (pullback A e) r l.get b f
      have hs := fn S A r l.get b (e ∘ f)
      rw [List.ofFn_get] at hr hs
      rw [hr,hs]
      exact e.symm_apply_eq
    · simp [readQ,h]

lemma moved (e : Equiv.Perm ℕ) (h : ¬ ∃ f : Iso A A, isoFn f = ⇑e) :
    ∃ q, readQ S A q id ≠ readQ S A q e := by
  by_contra! H
  let _ := A
  apply h
  refine ⟨⟨e,?_,?_⟩,rfl⟩
  · intro n g a
    apply Eq.symm
    apply (fn S A g a (Structure.funMap g a) e).mp
    rw [← H]
    exact (fn S A g a _ id).mpr rfl
  · intro n g a
    exact (rel S A g a 0 e).symm.trans (by rw [← H]; exact rel S A g a 0 id)


def atR (l : Row) (i : ℕ) := l.getD i (l.getD 0 0)
/-- Pairing the code with arbitrary padding repeats each test at unbounded
lengths. An out-of-range argument names the first element of a nonempty row. -/
def test (n : ℕ) := (decode (α := Test) n.unpair.1).getD default
def probe (p a : Row) (n : ℕ) := readQ S A (test n) (atR (p ++ a.take (n+1)))

lemma fresh (p : Row) (n : ℕ) : ∃ a : Row, a.length = n ∧ a.Nodup ∧
    ∀ x ∈ p, ∀ y ∈ a, x ≠ y := by
  refine ⟨(List.range n).map (fun i => upper p + 1 + i),by simp,
    List.nodup_range.map (by intro a b h; dsimp at h; omega),?_⟩
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  have := upper_bound hx
  omega

lemma reindex (p : Row) (q : Test)
    (h : ∀ x ∈ q.2.2.2 :: q.2.2.1, x ∈ p) (f : ℕ → ℕ) :
    readQ S A (q.1,q.2.1,q.2.2.1.map (fun x => p.idxOf x),p.idxOf q.2.2.2)
      (atR (p.map f)) = readQ S A q f := by
  have hx (x) (hx : x ∈ q.2.2.2 :: q.2.2.1) : atR (p.map f) (p.idxOf x) = f x := by
    simp [atR,List.getD,List.getElem?_idxOf (h x hx)]
  have he : (q.2.2.1.map fun x => p.idxOf x).map (atR (p.map f)) = q.2.2.1.map f := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx' => hx x (List.mem_cons_of_mem _ hx')
  simp only [readQ,ask,List.length_map,he,hx _ List.mem_cons_self]

def PairOK (p a b : Row) (n : ℕ) :=
  a.length = n+1 ∧ b.length = n+1 ∧ (p ++ a ++ b).Nodup ∧
    probe S A p a n ≠ probe S A p b n

/-- Reindex a moved fact in a finite row and pad it. A fresh third row
lets us choose disjoint witnesses even if the permutation has small support. -/
lemma extensions (hm : Mobile A) (p : Row) (hp : p.Nodup) :
    ∃ a b n, PairOK S A p a b n := by
  obtain ⟨e,he,hn⟩ := hm p
  obtain ⟨q,hq⟩ := moved S A e hn
  let xs := q.2.2.2 :: q.2.2.1
  let u := xs.dedup.filter (fun x => decide (x ∉ p))
  have hu : (p ++ u).Nodup := by
    refine List.nodup_append.mpr ⟨hp,(List.nodup_dedup _).filter _,?_⟩
    intro x hx y hy h
    subst y
    exact (of_decide_eq_true (List.mem_filter.mp hy).2) hx
  have hx (x) (h : x ∈ xs) : x ∈ p ++ u := by
    by_cases hh : x ∈ p <;> simp [u,h,hh]
  let ix := fun x => (p ++ u).idxOf x
  let r : Test := (q.1,q.2.1,q.2.2.1.map ix,ix q.2.2.2)
  let n := Nat.pair (encode r) u.length
  have ht : test n = r := by simp [test,n]
  have hle : u.length ≤ n := Nat.right_le_pair _ _
  obtain ⟨v,hv,hv',hd⟩ := fresh (p ++ u) (n+1-u.length)
  let a := u ++ v
  let b := a.map e
  have ha : a.length = n+1 := by simp only [a,List.length_append]; omega
  have hb : b.length = n+1 := by simp [b,ha]
  have hpa : (p ++ a).Nodup := by
    rw [show p ++ a = p ++ u ++ v by simp [a] ]
    exact List.nodup_append.mpr ⟨hu,hv',hd⟩
  have ep : p.map e = p := (List.map_congr_left (g := id) he).trans (List.map_id _)
  have hpb : (p ++ b).Nodup := by simpa [ep,b] using hpa.map e.injective
  have eval (f : ℕ → ℕ) (hf : p.map f = p) :
      probe S A p (a.map f) n = readQ S A q f := by
    have hi (x) (h : x ∈ xs) : (p ++ a).idxOf x = ix x := by
      rw [show p ++ a = p ++ u ++ v by simp [a],List.idxOf_append_of_mem (hx x h)]
    have hr : r = (q.1,q.2.1,q.2.2.1.map (fun x => (p ++ a).idxOf x),(p ++ a).idxOf q.2.2.2) := by
      have heq := List.map_congr_left (l := q.2.2.1) (f := fun x => (p ++ a).idxOf x)
        (g := ix) fun x h => hi x (List.mem_cons_of_mem _ h)
      rw [heq,hi _ List.mem_cons_self]
    unfold probe
    rw [ht,hr,List.take_of_length_le (by simp [ha] : (a.map f).length ≤ n+1)]
    have hh := reindex S A (p ++ a) q (fun x h => by
      rw [show p ++ a = p ++ u ++ v by simp [a] ]
      exact List.mem_append_left _ (hx x h)) f
    rw [List.map_append,hf] at hh
    exact hh
  have hab : probe S A p a n ≠ probe S A p b n := by
    have h := eval id (List.map_id _)
    rw [List.map_id] at h
    rw [h,show probe S A p b n = _ from eval e ep]
    exact hq
  obtain ⟨c,hc,hc',hc''⟩ := fresh (p ++ a ++ b) (n+1)
  by_cases h : probe S A p a n = probe S A p c n
  · exact ⟨b,c,n,hb,hc,List.nodup_append.mpr ⟨hpb,hc',fun x hx' =>
      hc'' x (List.mem_append.mpr ((List.mem_append.mp hx').imp_left (fun z => List.mem_append_left _ z)))⟩,fun eq => hab (h.trans eq.symm)⟩
  · exact ⟨a,c,n,ha,hc,List.nodup_append.mpr ⟨hpa,hc',fun x hx' =>
      hc'' x (List.mem_append_left _ hx')⟩,h⟩

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {X : Set ℕ}
abbrev R (X : Set ℕ) (f : α → β) := U (fun _ : Unit => X) (fun _ => f)

lemma findR {f : α × ℕ → Bool} (hf : R X f) (h : ∀ a, ∃ n, f (a,n) = true) :
    ∃ g : α → ℕ, R X g ∧ ∀ a, f (a,g a) = true ∧ ∀ n, f (a,n) = true → g a ≤ n := by
  obtain ⟨g,hg,hg'⟩ := hf.find (fun _ => h)
  exact ⟨g (),hg.eq (by intro i a; cases i; rfl),hg' ()⟩

lemma iterR {s : ℕ × β → β} (z : β) (hs : R X s) :
    ∃ g : ℕ → β, R X g ∧ g 0 = z ∧ ∀ n, g (n+1) = s (n,g n) := by
  let g : ℕ → β := Nat.rec z (fun n b => s (n,b))
  refine ⟨g,?_,rfl,fun _ => rfl⟩
  exact (U.iter (U.ofComp (const z : Computable (fun _ : ℕ => z))) (hs.pre snd)
    (fun _ _ => g) (fun _ _ => rfl) (fun _ _ _ => rfl)).pre (Computable.id.pair Computable.id)

lemma atR_pr : Primrec₂ atR :=
  (Primrec.option_getD.comp (Primrec.list_getElem?.comp .fst .snd)
    ((Primrec.list_getD 0).comp .fst (.const 0))).to₂

lemma readR (h : turingLE (fullAtomic S A) X) :
    R X (fun d : Row × Test => readQ S A d.2 (atR d.1)) := by
  let T := Row × Test
  have q : Primrec (fun d : T => d.2) := .snd
  have t := Primrec.fst.comp q
  have i := Primrec.fst.comp (Primrec.snd.comp q)
  have a := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp q))
  have b := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp q))
  have legal := Primrec.beq.to_comp.comp
    (cond t.to_comp (S.fn.comp.comp i.to_comp) (S.rel.comp.comp i.to_comp))
    (succ.comp (list_length.comp a.to_comp))
  have args := encodedArgs_comp.comp (Primrec.list_map a
    (atR_pr.comp (Primrec.fst.comp .fst) .snd).to₂).to_comp
  have code : Computable (fun d : T => ask d.2 (atR d.1)) :=
    cond t.to_comp (node_pr.to_comp.comp ((const 5).pair ((node_pr.to_comp.comp
      ((const 3).pair (i.to_comp.pair args))).pair
      (free_comp.comp (atR_pr.comp .fst b).to_comp))))
      (node_pr.to_comp.comp ((const 6).pair (i.to_comp.pair args)))
  exact ((U.ofComp legal).pair ((toU h).pre code)).map Primrec.and.to_comp

def unique : Row → Bool
  | [] => true
  | x::xs => (xs.idxOf x == xs.length) && unique xs

lemma unique_iff (l : Row) : unique l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [unique]
  | cons x l ih => simp [unique,List.idxOf_eq_length_iff,ih]

lemma unique_pr : Primrec unique := by
  have h := Primrec.list_rec (Primrec.id (α := Row)) (Primrec.const true)
    (Primrec.and.comp (Primrec.beq.comp
      (Primrec.list_idxOf.comp (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd)))
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp .snd)))) (Primrec.snd.comp (Primrec.snd.comp .snd))).to₂
  apply h.of_eq
  intro l
  induction l <;> simp_all [unique]

lemma chooseR [Inhabited β] {f : α × β → Bool} (hf : R X f)
    (h : ∀ a, ∃ b, f (a,b) = true) :
    ∃ g : α → β, R X g ∧ ∀ a, f (a,g a) = true := by
  let d := fun n => (decode (α := β) n).getD default
  have hd : Computable d := option_getD Computable.decode (const _)
  obtain ⟨g,hg,H⟩ := findR (hf.pre (fst.pair (hd.comp snd))) (by
    intro a
    obtain ⟨b,hb⟩ := h a
    exact ⟨encode b,by simpa [d] using hb⟩)
  exact ⟨_,hg.map hd,fun a => (H a).1⟩

lemma test_pr : Primrec test :=
  Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)) (.const default)

lemma readCompose (h : turingLE (fullAtomic S A) X) {l : α → Row} {q : α → Test}
    (hl : Primrec l) (hq : Primrec q) :
    R X (fun d => readQ S A (q d) (atR (l d))) :=
  (readR S A h).pre (hl.pair hq).to_comp

lemma probeR (h : turingLE (fullAtomic S A) X) {p a : α → Row} {n : α → ℕ}
    (hp : Primrec p) (ha : Primrec a) (hn : Primrec n) :
    R X (fun d => probe S A (p d) (a d) (n d)) := by
  exact readCompose S A h (Primrec.list_append.comp hp
    (Primrec.list_take.comp (Primrec.succ.comp hn) ha)) (test_pr.comp hn)

abbrev Block := Row × Row × ℕ
lemma searchPair (hm : Mobile A) (h : turingLE (fullAtomic S A) X) :
    ∃ g : Row → Block, R X g ∧ ∀ p, p.Nodup → PairOK S A p (g p).1 (g p).2.1 (g p).2.2 := by
  let D := Row × Block
  have p : Primrec (fun d : D => d.1) := .fst
  have a : Primrec (fun d : D => d.2.1) := Primrec.fst.comp .snd
  have b : Primrec (fun d : D => d.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have n : Primrec (fun d : D => d.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have v := Primrec.and.comp (Primrec.beq.comp (Primrec.list_length.comp a) (Primrec.succ.comp n))
    (Primrec.and.comp (Primrec.beq.comp (Primrec.list_length.comp b) (Primrec.succ.comp n))
      (unique_pr.comp (Primrec.list_append.comp (Primrec.list_append.comp p a) b)))
  have e := ((probeR S A h p a n).pair (probeR S A h p b n)).map Primrec.beq.to_comp
  have t := ((U.ofComp (unique_pr.comp p).to_comp).pair
    ((U.ofComp v.to_comp).pair e)).map
      (Primrec.or.comp (Primrec.not.comp .fst) (Primrec.and.comp (Primrec.fst.comp .snd)
        (Primrec.not.comp (Primrec.snd.comp .snd)))).to_comp
  obtain ⟨g,hg,H⟩ := chooseR t (by
    intro p
    by_cases hp : p.Nodup
    · obtain ⟨a,b,n,h₁,h₂,h₃,h₄⟩ := extensions S A hm p hp
      exact ⟨(a,b,n),by simp [h₁,h₂,unique_iff,h₃,h₄,-List.append_assoc]⟩
    · exact ⟨default,by simp [Bool.eq_false_iff,unique_iff,hp]⟩)
  refine ⟨g,hg,fun p hp => ?_⟩
  simpa [PairOK,unique_iff,(unique_iff p).mpr hp,and_assoc] using H p

def Diff (f : ℕ → Bool × Bool) (n : ℕ) :=
  (f n).1 ≠ (f n).2 ∧ ∀ j < n, (f j).1 = (f j).2

/-- A total search returning the bound if the two streams agree through it. -/
lemma bounded {f : α × ℕ → Bool × Bool} (hf : R X f) :
    ∃ m : α × ℕ → ℕ, R X m ∧ ∀ a t, m (a,t) ≤ t ∧
      ((∃ j ≤ t, (f (a,j)).1 ≠ (f (a,j)).2) →
        Diff (fun j => f (a,j)) (m (a,t))) := by
  have hf' : R X (fun p : (α × ℕ) × ℕ => f (p.1.1,p.2)) :=
    hf.pre ((fst.comp fst).pair snd)
  have eq : Computable (fun p : (α × ℕ) × ℕ => p.1.2 == p.2) :=
    Primrec.beq.to_comp.comp (snd.comp fst) snd
  obtain ⟨m,hm,H⟩ := findR (((U.ofComp eq).pair (hf'.map Primrec.beq.to_comp)).map
    (Primrec.or.comp .fst (Primrec.not.comp .snd)).to_comp)
    (fun p => ⟨p.2,by simp⟩)
  refine ⟨m,hm,fun a t => ?_⟩
  have h := H (a,t)
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  have hl := h.2 t (.inl rfl)
  refine ⟨hl,?_⟩
  rintro ⟨j,hj,hne⟩
  constructor
  · rcases h.1 with he|he
    · have := h.2 j (.inr hne)
      have h' : j = m (a,t) := by omega
      exact h' ▸ hne
    · exact he
  · intro j hj
    exact of_not_not fun hne => (Nat.not_le.mpr hj) (h.2 j (.inr hne))

def weave (a b : Row) :=
  (List.range a.length).flatMap (fun i => [a.getD i 0,b.getD i 0])

lemma weave_pr : Primrec₂ weave :=
  (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp .fst))
    (Primrec.list_cons.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp .fst) .snd)
      (Primrec.list_cons.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp .fst) .snd)
        (.const []))).to₂).to₂

@[simp] lemma weave_nil (b) : weave [] b = [] := rfl
@[simp] lemma weave_cons (x y : ℕ) (a b : Row) :
    weave (x::a) (y::b) = x :: y :: weave a b := by
  simp [weave,List.range_succ_eq_map,List.flatMap_map,List.getD]

lemma weave_perm (a b : Row) (h : a.length = b.length) :
    (weave a b).Perm (a ++ b) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [weave_cons,List.cons_append]
      exact (((ih b h).cons y).trans List.perm_middle.symm).cons x


lemma leastFree (X : Set ℕ) :
    ∃ m : Row → ℕ, R X m ∧ ∀ l, m l ∉ l ∧ ∀ i < m l, i ∈ l := by
  have h : R X (fun d : Row × ℕ => d.1.idxOf d.2 == d.1.length) :=
    U.ofComp (Primrec.beq.comp (Primrec.list_idxOf.comp .snd .fst)
      (Primrec.list_length.comp .fst)).to_comp
  obtain ⟨m,hm,H⟩ := findR h (by
    intro a
    refine ⟨upper a + 1,?_⟩
    simp only [beq_iff_eq,List.idxOf_eq_length_iff]
    intro ha
    have := upper_bound ha
    omega)
  simp only [beq_iff_eq,List.idxOf_eq_length_iff] at H
  exact ⟨m,hm,fun l => ⟨(H l).1,fun i hi => of_not_not fun hn =>
    (Nat.not_le.mpr hi) ((H l).2 i hn)⟩⟩

def Step (p q : Row) (v : Bool) :=
  q.Nodup ∧ (∀ i, (∀ j < i, j ∈ p) → i ∈ q) ∧
  ∃ a b : Row, ∃ n : ℕ, ∃ x : ℕ, a.length = n+1 ∧ b.length = n+1 ∧
    q = p ++ weave a b ++ [x] ∧
    Diff (fun j => (probe S A p a j,probe S A p b j)) n ∧ probe S A p a n = v

def put (p : Row) (d : Block) (v : Bool) :=
  let a := d.1.take (d.2.2+1)
  let b := d.2.1.take (d.2.2+1)
  p ++ (bif v then weave a b else weave b a)

lemma put_pr : Primrec (fun d : Row × Block × Bool => put d.1 d.2.1 d.2.2) := by
  have b : Primrec (fun d : Row × Block × Bool => d.2.1) := Primrec.fst.comp .snd
  have n := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp b))
  have x := Primrec.list_take.comp n (Primrec.fst.comp b)
  have y := Primrec.list_take.comp n (Primrec.fst.comp (Primrec.snd.comp b))
  exact Primrec.list_append.comp .fst (Primrec.cond (Primrec.snd.comp .snd)
    (weave_pr.comp x y) (weave_pr.comp y x))

/-- Cut at the first disagreement, orient the pair to display the desired
bit on the even side, then include the least remaining point. -/
lemma makeStep (p a b : Row) (n : ℕ) (v : Bool) (m : Row → ℕ)
    (hm : ∀ l, m l ∉ l ∧ ∀ i < m l, i ∈ l)
    (ha : n < a.length) (hb : n < b.length) (hp : (p ++ a ++ b).Nodup)
    (hd : Diff (fun j => (probe S A p a j,probe S A p b j)) n) :
    let l := put p (a,b,n) (probe S A p a n == v)
    Step S A p (l ++ [m l]) v := by
  let u := a.take (n+1)
  let w := b.take (n+1)
  have hu : u.length = n+1 := by simp [u,Nat.min_eq_left ha]
  have hw : w.length = n+1 := by simp [w,Nat.min_eq_left hb]
  have hpu : (p ++ (u ++ w)).Nodup := by
    rw [← List.append_assoc]
    exact hp.sublist (((List.take_sublist _ _).append_left p).append (List.take_sublist _ _))
  have aux (a b : Row) (ha : a.length = n+1) (hb : b.length = n+1)
      (hp : (p ++ (a ++ b)).Nodup)
      (hd : Diff (fun j => (probe S A p a j,probe S A p b j)) n)
      (hv : probe S A p a n = v) :
      let l := p ++ weave a b
      Step S A p (l ++ [m l]) v := by
    intro l
    have hl : l.Nodup := ((weave_perm a b (ha.trans hb.symm)).append_left p).nodup_iff.mpr hp
    refine ⟨List.nodup_append_comm.mpr (by simp [hl,(hm l).1]),?_,a,b,n,m l,ha,hb,rfl,hd,hv⟩
    intro i hi
    rcases lt_trichotomy i (m l) with h|h|h
    · exact List.mem_append_left _ ((hm l).2 i h)
    · exact List.mem_append_right _ (by simp [h])
    · exact False.elim ((hm l).1 (List.mem_append_left _ (hi _ h)))
  have cut (a : Row) (j : ℕ) (hj : j ≤ n) :
      probe S A p (a.take (n+1)) j = probe S A p a j := by
    simp only [probe,List.take_take,Nat.min_eq_left (Nat.succ_le_succ hj)]
  have du : Diff (fun j => (probe S A p u j,probe S A p w j)) n := by
    refine ⟨?_,fun j hj => ?_⟩
    · simpa only [u,w,cut _ n le_rfl] using hd.1
    · simpa only [u,w,cut _ j hj.le] using hd.2 j hj
  dsimp only [put]
  by_cases he : probe S A p a n = v
  · rw [beq_iff_eq.mpr he,Bool.cond_true]
    exact aux u w hu hw hpu du ((cut a n le_rfl).trans he)
  · rw [beq_eq_false_iff_ne.mpr he,Bool.cond_false]
    apply aux w u hw hu (List.perm_append_comm.append_left p |>.nodup_iff.mp hpu)
      ⟨Ne.symm du.1,fun j hj => (du.2 j hj).symm⟩
    rw [show probe S A p w n = _ from cut b n le_rfl]
    have hne : probe S A p a n ≠ probe S A p b n := hd.1
    revert he hne
    cases probe S A p a n <;> cases probe S A p b n <;> cases v <;> decide

lemma stages (hm : Mobile A) (h : turingLE (fullAtomic S A) X) :
    ∃ P : ℕ → Row, R X P ∧ P 0 = [] ∧ ∀ i, Step S A (P i) (P (i+1)) (bit X i) := by
  obtain ⟨g,hg,H⟩ := searchPair S A hm h
  obtain ⟨m,hm',H'⟩ := leastFree X
  have p : Primrec (fun d : (Row × Block) × ℕ => d.1.1) := Primrec.fst.comp .fst
  have a : Primrec (fun d : (Row × Block) × ℕ => d.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .fst)
  have b : Primrec (fun d : (Row × Block) × ℕ => d.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  have f := (probeR S A h p a .snd).pair (probeR S A h p b .snd)
  obtain ⟨k,hk,K⟩ := bounded f
  have pg : R X (fun p => (p,g p)) := (U.ofComp Computable.id).pair hg
  have n : R X (fun p => k ((p,g p),(g p).2.2)) :=
    hk.comp (pg.pair (hg.map (snd.comp snd)))
  have val := (probeR S A h p a .snd).comp (pg.pair n)
  have d : R X (fun p => ((g p).1,(g p).2.1,k ((p,g p),(g p).2.2))) :=
    (hg.map fst).pair ((hg.map (fst.comp snd)).pair n)
  have t : R X (fun z : ℕ × Row => put z.2 ((g z.2).1,(g z.2).2.1,k ((z.2,g z.2),(g z.2).2.2)) (probe S A z.2 (g z.2).1
      (k ((z.2,g z.2),(g z.2).2.2)) == bit X z.1)) :=
    ((U.ofComp snd).pair ((d.pre snd).pair (((val.pre snd).pair
      (U.ask.pre fst)).map Primrec.beq.to_comp))).map put_pr.to_comp
  obtain ⟨P,hP,h0,hs⟩ := iterR ([] : Row) ((t.pair (hm'.comp t)).map Primrec.list_concat.to_comp)
  have step (i) (hi : (P i).Nodup) : Step S A (P i) (P (i+1)) (bit X i) := by
    obtain ⟨ha,hb,hp,hd⟩ := H _ hi
    obtain ⟨hl,hf⟩ := K (P i,g (P i)) (g (P i)).2.2
    rw [hs]
    exact makeStep S A _ _ _ _ _ m H' (ha.symm ▸ Nat.lt_succ_of_le hl)
      (hb.symm ▸ Nat.lt_succ_of_le hl) hp (hf ⟨_,le_rfl,hd⟩)
  refine ⟨P,hP,h0,fun i => step i ?_⟩
  induction i with
  | zero => simp [h0]
  | succ i ih => exact (step i ih).1


lemma enumerate (P : ℕ → Row) (hP : R X P)
    (hs : ∀ i, Step S A (P i) (P (i+1)) (bit X i)) :
    ∃ g : ℕ ≃ ℕ, functionReducible g X ∧
      ∀ s i (hi : i < (P s).length), g i = (P s)[i] := by
  have ext (i) : (P i).IsPrefix (P (i+1)) ∧ (P i).length < (P (i+1)).length := by
    obtain ⟨a,b,n,x,_,_,he,_⟩ := (hs i).2.2
    rw [he,List.append_assoc]
    exact ⟨⟨_,rfl⟩,by simp⟩
  have chain (i j) (h : i ≤ j) : (P i).IsPrefix (P j) := by
    induction h with
    | refl => exact ⟨[],by simp⟩
    | step h ih => exact ih.trans (ext _).1
  have len (i) : i ≤ (P i).length := by
    induction i with
    | zero => omega
    | succ i ih => exact Nat.lt_of_le_of_lt ih (ext i).2
  let g (i : ℕ) := (P (i+1)).getD i 0
  have eq (s i) (hi : i < (P s).length) : g i = (P s)[i] := by
    unfold g
    rw [List.getD_eq_getElem _ _ (len (i+1))]
    rcases le_total (i+1) s with h|h
    · exact (chain _ _ h).getElem (len (i+1))
    · exact ((chain _ _ h).getElem hi).symm
  have inj : Function.Injective g := by
    intro i j hij
    have hi : i < (P (i+j+1)).length := by have := len (i+j+1); omega
    have hj : j < (P (i+j+1)).length := by have := len (i+j+1); omega
    rw [eq _ _ hi,eq _ _ hj] at hij
    exact (hs (i+j)).1.getElem_inj_iff.mp hij
  have sur : Function.Surjective g := by
    intro i
    have incl (s) : ∀ j < s, j ∈ P s := by
      induction s with
      | zero => simp
      | succ s ih =>
        intro j hj
        exact (hs s).2.1 j (fun x hx => ih x (by omega))
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (incl (i+1) i (by omega))
    exact ⟨j,(eq _ _ hj).trans he⟩
  refine ⟨Equiv.ofBijective g ⟨inj,sur⟩,?_,eq⟩
  exact fromU (((hP.pre succ).pair (U.ofComp Computable.id)).map (Primrec.list_getD 0).to_comp)


def sample (k d j : ℕ) : Row :=
  List.range k ++ (List.range (j+1)).map (fun i => k + (i+i+d))

lemma sample_pr (d : ℕ) : Primrec (fun p : ℕ × ℕ => sample p.1 d p.2) :=
  Primrec.list_append.comp (Primrec.list_range.comp .fst)
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp .snd))
      (Primrec.nat_add.comp (Primrec.fst.comp .fst)
        (Primrec.nat_add.comp (Primrec.nat_add.comp .snd .snd) (.const d))).to₂)

lemma weave_get (a b : Row) (he : a.length = b.length) (i : ℕ) (hi : i < a.length) :
    (weave a b)[i+i]? = a[i]? ∧ (weave a b)[i+i+1]? = b[i]? := by
  induction a generalizing i b with
  | nil => simp at hi
  | cons x a ih =>
    cases b with
    | nil => simp at he
    | cons y b =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.length_cons,Nat.succ.injEq] at he
        rw [weave_cons,show i+1+(i+1) = i+i+1+1 by omega]
        simpa only [List.getElem?_cons_succ] using ih b he i (by simpa using hi)

lemma sample_eq (p l a : Row) (x d : ℕ) (g : ℕ → ℕ)
    (hg : ∀ i (hi : i < (p ++ l ++ [x]).length), g i = (p ++ l ++ [x])[i])
    (ha : ∀ i, i < a.length → l[i+i+d]? = a[i]?) (j : ℕ) (hj : j < a.length) :
    (sample p.length d j).map g = p ++ a.take (j+1) := by
  have ht (i y : ℕ) (h : (p ++ l ++ [x])[i]? = some y) : g i = y := by
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
    exact (hg i hi).trans he
  rw [sample,List.map_append]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i hi hi'
    rw [List.getElem_map,List.getElem_range]
    apply ht
    rw [List.append_assoc,List.getElem?_append_left hi',List.getElem?_eq_getElem hi']
  · apply List.ext_getElem (by simp [Nat.min_eq_left hj])
    intro i hi hi'
    have hil : i < a.length := by simp at hi'; omega
    rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_take]
    apply ht
    have hh := (ha i hil).trans (List.getElem?_eq_getElem hil)
    have hll := (List.getElem?_eq_some_iff.mp hh).choose
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left hll,hh]

lemma atR_map (l : Row) (hl : 0 < l.length) (g : ℕ → ℕ) :
    g ∘ atR l = atR (l.map g) := by
  funext i
  simp only [Function.comp_apply,atR,List.getD,List.getElem?_map,List.getElem?_eq_getElem hl]
  cases l[i]? <;> rfl

def scan (k j : ℕ) :=
  (readQ S A (test j) (atR (sample k 0 j)),readQ S A (test j) (atR (sample k 1 j)))

lemma scanR : R (fullAtomic S A) (fun d : ℕ × ℕ => scan S A d.1 d.2) := by
  have h : R (fullAtomic S A) (bit (fullAtomic S A)) := U.ask
  exact (readCompose S A (toLE h) (sample_pr 0) (test_pr.comp .snd)).pair
    (readCompose S A (toLE h) (sample_pr 1) (test_pr.comp .snd))


def advance (k n : ℕ) := k + ((n+1)+(n+1)) + 1

lemma sync (P : ℕ → Row) (hs : ∀ i, Step S A (P i) (P (i+1)) (bit X i))
    (g : ℕ ≃ ℕ) (hg : ∀ s i (hi : i < (P s).length), g i = (P s)[i]) (i : ℕ) :
    ∃ n, Diff (scan S (pullback A g) (P i).length) n ∧
      (scan S (pullback A g) (P i).length n).1 = bit X i ∧
      (P (i+1)).length = advance (P i).length n := by
  obtain ⟨a,b,n,x,ha,hb,hq,hd,hv⟩ := (hs i).2.2
  have he := ha.trans hb.symm
  have e (j : ℕ) (hj : j ≤ n) : scan S (pullback A g) (P i).length j =
      (probe S A (P i) a j,probe S A (P i) b j) := by
    have h := hg (i+1)
    rw [hq] at h
    have pos (d : ℕ) : 0 < (sample (P i).length d j).length := by simp [sample]
    have h₀ := sample_eq (P i) (weave a b) a x 0 g h
      (fun k hk => (weave_get a b he k hk).1) j (by omega)
    have h₁ := sample_eq (P i) (weave a b) b x 1 g h
      (fun k hk => (weave_get a b he k (by omega)).2) j (by omega)
    unfold scan probe
    rw [transport,transport,atR_map _ (pos 0),atR_map _ (pos 1),h₀,h₁]
  refine ⟨n,⟨?_,?_⟩,?_,?_⟩
  · rw [e n le_rfl]
    exact hd.1
  · intro j hj
    rw [e j hj.le]
    exact hd.2 j hj
  · rw [e n le_rfl]
    exact hv
  · simp only [hq,List.length_append,(weave_perm a b he).length_eq,ha,hb,advance]
    rfl

lemma Diff.unique {f : ℕ → Bool × Bool} {n m : ℕ} (h : Diff f n) (h' : Diff f m) :
    n = m := by
  rcases lt_trichotomy n m with hl|hl|hl
  · exact False.elim (h.1 (h'.2 n hl))
  · exact hl
  · exact False.elim (h'.1 (h.2 m hl))

abbrev State := ℕ × Bool × Bool
def update (s : State) (j : ℕ) (w : Bool × Bool) : State :=
  (advance s.1 j,w.1,s.2.2 && !(w.1 == w.2))

lemma update_pr : Primrec (fun d : State × ℕ × Bool × Bool => update d.1 d.2.1 d.2.2) := by
  have s : Primrec (fun d : State × ℕ × Bool × Bool => d.1) := .fst
  have j : Primrec (fun d : State × ℕ × Bool × Bool => d.2.1) := Primrec.fst.comp .snd
  have w : Primrec (fun d : State × ℕ × Bool × Bool => d.2.2) := Primrec.snd.comp .snd
  have n := Primrec.succ.comp j
  exact (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp s)
    (Primrec.nat_add.comp n n))).pair ((Primrec.fst.comp w).pair
      (Primrec.and.comp (Primrec.snd.comp (Primrec.snd.comp s))
        (Primrec.not.comp (Primrec.beq.comp (Primrec.fst.comp w) (Primrec.snd.comp w)))))

/-- Simulate a finite number of stages with a common search bound. The
validity flag persists only if every stage found a disagreement. Increasing
the bound eventually succeeds, without requiring termination at arbitrary
prefix lengths outside the actual sequence of stages. -/
lemma decodeR {Y : Set ℕ} (F : ℕ → ℕ → Bool × Bool)
    (hf : R Y (fun d : ℕ × ℕ => F d.1 d.2))
    (k : ℕ → ℕ) (h0 : k 0 = 0)
    (hs : ∀ i, ∃ n, Diff (F (k i)) n ∧ (F (k i) n).1 = bit X i ∧
      k (i+1) = advance (k i) n) : turingLE X Y := by
  obtain ⟨m,hm,H⟩ := bounded hf
  let step (t : ℕ) (s : State) :=
    update s (m (s.1,t)) (F s.1 (m (s.1,t)))
  let run (t : ℕ) : ℕ → State := Nat.rec (0,false,true) (fun _ s => step t s)
  have hr (t i) : run t (i+1) = step t (run t i) := rfl
  have sc : Computable (fun d : ℕ × ℕ × State => d.2.2) := snd.comp snd
  have j := hm.pre ((fst.comp sc).pair fst)
  have st : R Y (fun d : ℕ × ℕ × State => step d.1 d.2.2) :=
    ((U.ofComp sc).pair (j.pair (hf.comp ((U.ofComp (fst.comp sc)).pair j)))).map
      update_pr.to_comp
  have rr : R Y (fun d : ℕ × ℕ => run d.1 d.2) :=
    U.iter (U.ofComp (const (0,false,true))) st (fun _ => run)
      (fun _ _ => rfl) (fun _ _ _ => rfl)
  have good (i t : ℕ) (ht : (run t i).2.2 = true) : (run t i).1 = k i ∧
      (∀ a, i = a+1 → (run t i).2.1 = bit X a) := by
    induction i with
    | zero => exact ⟨h0.symm,by simp⟩
    | succ i ih =>
      obtain ⟨n,hd,hv,hk⟩ := hs i
      rw [hr] at ht ⊢
      simp only [step,update,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at ht
      have he := (ih ht.1).1
      have hn := ht.2
      rw [he] at hn
      have eq := (H (k i) t).2 ⟨_,(H (k i) t).1,hn⟩
      have en : m (k i,t) = n := Diff.unique eq hd
      simp [step,update,he,en,hk,hv]
  have eventual (i) : ∃ b, ∀ t ≥ b, (run t i).2.2 = true := by
    induction i with
    | zero => exact ⟨0,fun _ _ => rfl⟩
    | succ i ih =>
      obtain ⟨b,hb⟩ := ih
      obtain ⟨n,hd,_,_⟩ := hs i
      refine ⟨max b n,fun t ht => ?_⟩
      have ok := hb t (by omega)
      have he := (good i t ok).1
      have eq := (H (k i) t).2 ⟨n,by omega,hd.1⟩
      have en : m (k i,t) = n := Diff.unique eq hd
      rw [hr]
      simp [step,update,ok,he,en,hd.1]
  have test := (rr.pre (snd.pair (succ.comp fst))).map (snd.comp snd)
  obtain ⟨g,hg,Hg⟩ := findR test (by
    intro i
    obtain ⟨t,ht⟩ := eventual (i+1)
    exact ⟨t,ht t le_rfl⟩)
  apply toLE
  exact ((rr.comp (hg.pair (U.ofComp succ))).map (fst.comp snd)).eq
    (fun _ i => (good _ _ (Hg i).1).2 i rfl)

theorem coding : Expected.coding := by
  intro L S A X hm h
  obtain ⟨P,hP,h0,hs⟩ := stages S A hm h
  obtain ⟨g,hg,he⟩ := enumerate S A P hP hs
  exact ⟨g,hg,decodeR _ (scanR S (pullback A g)) (fun i => (P i).length)
    (by simp [h0]) (sync S A P hs g he)⟩

end
end PC2D1.FND05.KnightCoding
