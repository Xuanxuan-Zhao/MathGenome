import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EffectiveSyntax

open FirstOrder FirstOrder.Language JointFoundations.FND03
namespace PC2D1.FND05.EffectiveSyntax
universe u v w
variable {L : Language.{u,v}} (S : Signature L)
set_option maxHeartbeats 1000000

theorem semantics (L : Language.{u,v}) : semanticsSpec.{u,v,w} L := by
  refine ⟨?_, strongCompleteness⟩
  intro M _ _ ρ σ t p x
  exact ⟨(substitution ρ σ t p).1, (substitution ρ σ t p).2, allName ρ x p⟩


open Computable

private def more {A : ℕ → Type u} (F : Alphabet A) (d : ℕ → Bool) (hd : Computable d) :
    Alphabet (fun n => A n ⊕ constantsOnFunc {x : ℕ // d x = true} n) where
  num := fun {n} a => match a with
    | .inl f => Nat.pair 0 (F.num f)
    | .inr x => match n with
      | 0 => Nat.pair 1 x.val
      | _+1 => nomatch x
  inj := by
    intro n a b
    cases n <;> cases a <;> cases b <;> simp [Nat.pair_eq_pair, (F.inj _).eq_iff]
    all_goals first | exact fun h => congrArg Sum.inr (Subtype.ext h) | contradiction
  test := fun c => bif c.unpair.1 == 0 then F.test c.unpair.2 else
    bif c.unpair.1 == 1 then (bif d c.unpair.2 then 1 else 0) else 0
  comp := by
    exact cond (Primrec.beq.to_comp.comp (fst.comp unpair) (const 0))
      (F.comp.comp (snd.comp unpair)) (cond (Primrec.beq.to_comp.comp (fst.comp unpair) (const 1))
        (cond (hd.comp (snd.comp unpair)) (const 1) (const 0)) (const 0))
  exactArity := by
    intro c n
    obtain ⟨i,j,he⟩ : ∃ i j, Nat.pair i j = c := ⟨_,_,Nat.pair_unpair c⟩
    subst c
    simp only [Nat.unpair_pair, Bool.cond_eq_ite]
    constructor
    · split
      · next hi =>
          intro hh
          obtain ⟨a,ha⟩ := (F.exactArity j n).mp hh
          exact ⟨.inl a, by simp [ha, beq_iff_eq.mp hi]⟩
      · split
        · next hi =>
            split
            · next hj =>
                intro h
                cases n
                · exact ⟨.inr ⟨j,hj⟩, by simp [beq_iff_eq.mp hi]⟩
                · omega
            · simp
        · simp
    · rintro ⟨a,h⟩
      cases a with
      | inl a =>
        simp [Nat.pair_eq_pair] at h
        rcases h with ⟨rfl,rfl⟩
        exact (F.exactArity _ _).mpr ⟨a,rfl⟩
      | inr x =>
        cases n with
        | succ => cases x
        | zero =>
          simp [Nat.pair_eq_pair] at h
          rcases h with ⟨rfl,rfl⟩
          simp [x.property]

theorem names : namesSpec S := by
  intro d hd
  let R : Alphabet (fun n => L.Relations n ⊕ Empty) :=
    { num := fun a => Sum.elim S.rel.num Empty.elim a
      inj := by
        rintro n (a|a) (b|b) <;> try contradiction
        exact fun h => congrArg Sum.inl (S.rel.inj n h)
      test := S.rel.test
      comp := S.rel.comp
      exactArity := by
        intro c n
        rw [S.rel.exactArity]
        constructor
        · rintro ⟨r,h⟩
          exact ⟨.inl r,h⟩
        · rintro ⟨r|r,h⟩
          exact ⟨r,h⟩
          cases r }
  exact ⟨⟨more S.fn d hd,R⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩


@[simp] theorem node_ne (k a b) : node k a b ≠ 0 := Nat.succ_ne_zero _
@[simp] theorem node_eq {k a b i c d} : node k a b = node i c d ↔ k=i ∧ a=c ∧ b=d := by
  simp [node,Nat.pair_eq_pair]

theorem node_pr : Primrec (fun p : ℕ × ℕ × ℕ => node p.1 p.2.1 p.2.2) :=
  Primrec.succ.comp (Primrec₂.natPair.comp .fst (Primrec₂.natPair.comp
    (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)))

theorem pack_pr : Primrec pack :=
  Primrec.list_foldr .id (.const 0) (node_pr.comp ((Primrec.const 0).pair .snd)).to₂

section Fold
variable {B : Type}
abbrev Input (B : Type) := ℕ × ℕ × ℕ × B × B

def fold (z : B) (g : Input B → B) : ℕ → B
  | 0 => z
  | n+1 =>
    let p := n.unpair
    let q := p.2.unpair
    g (p.1,q.1,q.2,fold z g q.1,fold z g q.2)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
  · exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

@[simp] theorem fold_zero (z : B) (g : Input B → B) : fold z g 0 = z := by rw [fold]
@[simp] theorem fold_node (z : B) (g : Input B → B) (k a b) :
    fold z g (node k a b) = g (k,a,b,fold z g a,fold z g b) := by
  unfold node
  rw [fold]
  simp only [Nat.unpair_pair]

theorem fold_comp {A : Type} [Primcodable A] [Primcodable B] (z : B)
    {g : A → Input B → B} (hg : Computable₂ g) :
    Computable₂ (fun a => fold z (g a)) := by
  let aux (a : A) (l : List B) :=
    let p := l.length.pred.unpair
    let q := p.2.unpair
    some (bif l.length == 0 then z else
      g a (p.1,q.1,q.2,l.getD q.1 z,l.getD q.2 z))
  apply nat_strong_rec _ (g := aux)
  · have len : Computable (fun x : A × List B => x.2.length) := list_length.comp snd
    have p := unpair.comp (pred.comp len)
    have q := unpair.comp (snd.comp p)
    have r := fst.comp q
    have s := snd.comp q
    exact (option_some.comp (cond (Primrec.beq.to_comp.comp len (const 0)) (const z)
      (hg.comp fst ((fst.comp p).pair (r.pair (s.pair
        (((Primrec.list_getD z).to_comp.comp snd r).pair
         ((Primrec.list_getD z).to_comp.comp snd s)))))))).to₂
  · intro a n
    cases n with
    | zero => simp [aux]
    | succ n =>
      have h : n.unpair.2.unpair.1 < n+1 :=
        Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
      have h' : n.unpair.2.unpair.2 < n+1 :=
        Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))
      conv => rhs; rw [fold]
      simp [aux,List.getD,h,h']
end Fold


theorem pack_inj : Function.Injective pack := by
  intro l
  induction l with
  | nil => intro m; cases m <;> simp [node,pack]
  | cons a l ih =>
    intro m
    cases m with
    | nil => simp [pack]
    | cons b m =>
      change node 0 a (pack l) = node 0 b (pack m) → _
      rw [node_eq]
      rintro ⟨_,rfl,h⟩
      rw [ih h]

theorem arity {A : ℕ → Type u} (F : Alphabet A) {n} (a : A n) :
    F.test (F.num a) = n+1 := (F.exactArity _ _).mpr ⟨a,rfl⟩

theorem sameArity {A : ℕ → Type u} (F : Alphabet A) {n m} {a : A n} {b : A m}
    (h : F.num a = F.num b) : n = m := by
  have e := arity F a
  rw [h,arity] at e
  exact (Nat.succ.inj e).symm

theorem tc_inj {α : Type} {f : α → ℕ} (hf : Function.Injective f)
    (hd : ∀ x a b, f x ≠ node 3 a b) : Function.Injective (tc S f) := by
  intro t
  induction t with
  | var x =>
    intro r
    cases r <;> simp [tc,hd,hf.eq_iff]
  | @func n g ts ih =>
    intro r
    cases r with
    | var x => simp [tc,Ne.symm (hd x _ _)]
    | @func m h rs =>
      simp only [tc,node_eq]
      rintro ⟨_,e,k⟩
      cases sameArity S.fn e
      cases S.fn.inj n e
      have eq := List.ofFn_injective (pack_inj k)
      rw [show ts = rs from funext fun i => ih i (congrFun eq i)]

theorem vc_inj {α : Type} {f : α → ℕ} (hf : Function.Injective f) (n) :
    Function.Injective (tc S (vc f (n := n))) := by
  apply tc_inj
  · rintro (x|x) (y|y) <;> simp [vc,free,bound,hf.eq_iff,Fin.ext_iff]
  · rintro (x|x) a b <;> simp [vc,free,bound]

theorem fc_inj {α : Type} {f : α → ℕ} (hf : Function.Injective f) {n} :
    Function.Injective (fc S f (n := n)) := by
  intro p
  induction p with
  | falsum => intro q; cases q <;> simp [fc]
  | equal a b => intro q; cases q <;> simp [fc,(vc_inj S hf _).eq_iff]
  | imp p q hp hq =>
    intro r
    cases r <;> simp [fc]
    exact fun a b => ⟨hp a,hq b⟩
  | all p hp =>
    intro r
    cases r <;> simp [fc]
    exact fun h => hp h
  | @rel n l r ts =>
    intro q
    cases q <;> simp only [fc,node_eq] <;> try simp
    rename_i m s rs
    intro e k
    cases sameArity S.rel e
    cases S.rel.inj l e
    have eq := List.ofFn_injective (pack_inj k)
    have h : ts = rs := funext fun i => vc_inj S hf n (congrFun eq i)
    subst rs
    simp


def edit (f g : ℕ → ℕ) := fold 0 (fun p =>
  bif p.1 == 1 then f p.2.1 else
  bif p.1 == 2 then g p.2.1 else
  bif p.1 == 3 then node 3 p.2.1 p.2.2.2.2 else
  bif p.1 == 6 then node 6 p.2.1 p.2.2.2.2 else
  node p.1 p.2.2.2.1 p.2.2.2.2)

section
variable (f g : ℕ → ℕ)
@[simp] theorem edit_free (x) : edit f g (free x) = f x := by simp [edit,free]
@[simp] theorem edit_bound (x) : edit f g (bound x) = g x := by simp [edit,bound]
@[simp] theorem edit_pack (l) : edit f g (pack l) = pack (l.map (edit f g)) := by
  induction l with
  | nil => simp [edit,pack]
  | cons a l ih =>
    change edit f g (node 0 a (pack l)) = node 0 (edit f g a) (pack (l.map (edit f g)))
    rw [← ih]
    simp [edit]
@[simp] theorem edit3 (a b) : edit f g (node 3 a b) = node 3 a (edit f g b) := by simp [edit]
@[simp] theorem edit4 (a b) : edit f g (node 4 a b) = node 4 (edit f g a) (edit f g b) := by simp [edit]
@[simp] theorem edit5 (a b) : edit f g (node 5 a b) = node 5 (edit f g a) (edit f g b) := by simp [edit]
@[simp] theorem edit6 (a b) : edit f g (node 6 a b) = node 6 a (edit f g b) := by simp [edit]
@[simp] theorem edit7 (a b) : edit f g (node 7 a b) = node 7 (edit f g a) (edit f g b) := by simp [edit]
@[simp] theorem edit8 (a b) : edit f g (node 8 a b) = node 8 (edit f g a) (edit f g b) := by simp [edit]
@[simp] theorem edit0 : edit f g 0 = 0 := by simp [edit]

theorem edit_tc {α β : Type} {u : α → ℕ} {v : β → ℕ} (σ : α → L.Term β)
    (h : ∀ i, edit f g (u i) = tc S v (σ i)) (t : L.Term α) :
    edit f g (tc S u t) = tc S v (t.subst σ) := by
  induction t with
  | var => exact h _
  | func a ts ih => simp [tc,Term.subst,List.map_ofFn,Function.comp_def,ih]

theorem edit_rel {α β : Type} {u : α → ℕ} {v : β → ℕ} (σ : α → β)
    (h : ∀ i, edit f g (u i) = v (σ i)) (t : L.Term α) :
    edit f g (tc S u t) = tc S v (t.relabel σ) := by
  induction t with
  | var => exact h _
  | func a ts ih => simp [tc,List.map_ofFn,Function.comp_def,ih]

theorem edit_fc {α β : Type} {u : α → ℕ} {v : β → ℕ} {m}
    (σ : α → β ⊕ Fin m)
    (h : ∀ n (i : α ⊕ Fin n), edit f g (vc u i) = vc v (BoundedFormula.relabelAux σ n i))
    {n} (p : L.BoundedFormula α n) :
    edit f g (fc S u p) = fc S v (p.relabel σ) := by
  have ht := fun n => edit_rel S f g _ (h n)
  induction p <;>
    simp_all [fc,BoundedFormula.relabel,BoundedFormula.mapTermRel,List.map_ofFn,Function.comp_def]
end


theorem edit_same {α : Type} (f : α → ℕ) {n} (p : L.BoundedFormula α n) :
    edit free bound (fc S f p) = fc S f p := by
  have ht : ∀ n (t : L.Term (α ⊕ Fin n)), edit free bound (tc S (vc f) t) = tc S (vc f) t := by
    intro k t
    induction t with
    | var i => cases i <;> simp [tc,vc]
    | func a ts ih => simp [tc,List.map_ofFn,Function.comp_def,ih]
  induction p <;> simp_all [fc,List.map_ofFn,Function.comp_def]

theorem coding : codingSpec S := by
  refine ⟨tc_inj S ?_ ?_,fc_inj S Function.injective_id,
    fc_inj S (fun x => nomatch x),?_,node_pr.to_comp,pack_pr.to_comp⟩
  · intro a b; simp [free]
  · intros; simp [free]
  · intro s
    unfold form sent asNamed Formula.relabel
    rw [← edit_same S Empty.elim s]
    symm
    apply edit_fc
    rintro n (i|i)
    · cases i
    · simp [vc,BoundedFormula.relabelAux]

theorem edit_comp {A : Type} [Primcodable A] {f g : A → ℕ → ℕ}
    (hf : Computable₂ f) (hg : Computable₂ g) :
    Computable₂ (fun a => edit (f a) (g a)) := by
  unfold edit
  apply fold_comp
  let T := A × Input ℕ
  have k : Computable (fun p : T => p.2.1) := fst.comp snd
  have a : Computable (fun p : T => p.2.2.1) := fst.comp (snd.comp snd)
  have l : Computable (fun p : T => p.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have r : Computable (fun p : T => p.2.2.2.2.2) := snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have test := fun i : ℕ => Primrec.beq.to_comp.comp k (const i)
  exact (cond (test 1) (hf.comp fst a) (cond (test 2) (hg.comp fst a)
    (cond (test 3) (node_pr.to_comp.comp ((const 3).pair (a.pair r)))
      (cond (test 6) (node_pr.to_comp.comp ((const 6).pair (a.pair r)))
        (node_pr.to_comp.comp (k.pair (l.pair r))))))).to₂

def replace (x r i : ℕ) := bif i == x then r else free i

theorem replace_var (x i : ℕ) (r : NamedTerm L) :
    replace x (term S r) i = term S (Function.update Term.var x r i) := by
  by_cases h : i = x <;> simp [replace,h,term,tc]

theorem lift_term (n) (t : NamedTerm L) :
    tc S (vc id (n := n)) (t.relabel Sum.inl) = term S t := by
  induction t <;> simp_all [term,tc,vc]

theorem replace_fc (x : ℕ) (r : NamedTerm L) {n} (p : L.BoundedFormula ℕ n) :
    edit (replace x (term S r)) bound (fc S id p) =
      fc S id (p.subst (Function.update Term.var x r)) := by
  let σ := Function.update Term.var x r
  have ht := fun k => edit_tc S (replace x (term S r)) bound
    (u := vc id (n := k)) (v := vc id (n := k))
    (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))
    (by rintro (i|i)
        · simp only [vc,Sum.elim_inl,Function.comp_apply,id_eq,edit_free]
          exact (replace_var S x i r).trans (lift_term S k _).symm
        · simp [vc,tc])
  unfold σ at ht
  induction p <;> simp_all [fc,BoundedFormula.subst,BoundedFormula.mapTermRel,
    List.map_ofFn,Function.comp_def]


theorem free_comp : Computable free :=
  node_pr.to_comp.comp ((const 1).pair (Computable.id.pair (const 0)))
theorem bound_comp : Computable bound :=
  node_pr.to_comp.comp ((const 2).pair (Computable.id.pair (const 0)))

def subFn (p : ℕ × ℕ × ℕ) := edit (replace p.2.1 p.2.2) bound p.1
def genFn (p : ℕ × ℕ) := node 8 0 (edit (replace p.2 (bound 0)) (bound ∘ Nat.succ) p.1)

theorem ops : opsSpec S := by
  have r : Computable₂ (fun p : ℕ × ℕ => replace p.1 p.2) :=
    (cond (Primrec.beq.to_comp.comp snd (fst.comp fst)) (snd.comp fst)
      (free_comp.comp snd)).to₂
  have st : ∀ (p : NamedFormula L) x r, subFn (form S p,x,term S r) =
      form S (substName x r p) := fun p x r => replace_fc S x r p
  refine ⟨subFn, (edit_comp r (bound_comp.comp snd).to₂).comp snd fst, ?_,st,
    fun p x y => st p x (.var y),genFn,?_,?_⟩
  · intro t x b
    apply edit_tc
    intro i
    rw [edit_free]
    exact replace_var S x i b
  · exact node_pr.to_comp.comp ((const 8).pair ((const 0).pair
      ((edit_comp r (bound_comp.comp (succ.comp snd)).to₂).comp
        (snd.pair (const (bound 0))) fst)))
  · intro p x
    unfold genFn form forallName bindName
    rw [fc]
    congr 1
    apply edit_fc
    rintro n (i|i)
    · by_cases h : i = x <;> simp [vc,BoundedFormula.relabelAux,replace,h]
    · simp [vc,BoundedFormula.relabelAux,Nat.add_comm]


def varsFn := fold ([] : List ℕ) fun p =>
  bif p.1 == 1 then [p.2.1] else
  bif p.1 == 2 then [] else
  bif p.1 == 3 then p.2.2.2.2 else
  bif p.1 == 6 then p.2.2.2.2 else
  p.2.2.2.1 ++ p.2.2.2.2

theorem vars_comp : Computable varsFn := by
  let g (p : Input (List ℕ)) :=
    bif p.1 == 1 then [p.2.1] else
    bif p.1 == 2 then [] else
    bif p.1 == 3 then p.2.2.2.2 else
    bif p.1 == 6 then p.2.2.2.2 else
    p.2.2.2.1 ++ p.2.2.2.2
  have test := fun i : ℕ => Primrec.beq.to_comp.comp
    (show Computable (fun p : Input (List ℕ) => p.1) from fst) (const i)
  have r : Computable (fun p : Input (List ℕ) => p.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp snd))
  have hg : Computable g :=
    cond (test 1) (list_cons.comp (fst.comp snd) (const [])) (cond (test 2) (const [])
      (cond (test 3) r (cond (test 6) r (list_append.comp
        (fst.comp (snd.comp (snd.comp snd))) r))))
  exact (fold_comp [] (g := fun _ : ℕ => g) (hg.comp snd).to₂).comp (const 0) Computable.id

@[simp] theorem vars0 (a b) : varsFn (node 0 a b) = varsFn a ++ varsFn b := by simp [varsFn]
@[simp] theorem vars3 (a b) : varsFn (node 3 a b) = varsFn b := by simp [varsFn]
@[simp] theorem vars4 (a b) : varsFn (node 4 a b) = varsFn a ++ varsFn b := by simp [varsFn]
@[simp] theorem vars5 (a b) : varsFn (node 5 a b) = varsFn a ++ varsFn b := by simp [varsFn]
@[simp] theorem vars6 (a b) : varsFn (node 6 a b) = varsFn b := by simp [varsFn]
@[simp] theorem vars7 (a b) : varsFn (node 7 a b) = varsFn a ++ varsFn b := by simp [varsFn]
@[simp] theorem vars8 (a b) : varsFn (node 8 a b) = varsFn a ++ varsFn b := by simp [varsFn]
@[simp] theorem vars_nil : varsFn 0 = [] := by simp [varsFn]
@[simp] theorem vars_free (x) : varsFn (free x) = [x] := by simp [varsFn,free]
@[simp] theorem vars_bound (x) : varsFn (bound x) = [] := by simp [varsFn,bound]

theorem mem_pack (l : List ℕ) (x) : x ∈ varsFn (pack l) ↔ ∃ c ∈ l, x ∈ varsFn c := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    change x ∈ varsFn (node 0 a (pack l)) ↔ _
    simp [ih]

theorem vars_pack {n} (f : Fin n → ℕ) :
    (varsFn (pack (List.ofFn f))).toFinset =
      Finset.univ.biUnion (fun i => (varsFn (f i)).toFinset) := by
  ext
  simp [mem_pack,List.mem_ofFn]

def upper (l : List ℕ) := l.foldr max 0
theorem upper_bound {x} {l : List ℕ} (h : x ∈ l) : x ≤ upper l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · exact le_max_left _ _
    · exact le_trans (ih hm) (le_max_right _ _)

theorem vars : varsSpec S := by
  have ht : ∀ n (t : L.Term (ℕ ⊕ Fin n)), (varsFn (tc S (vc id) t)).toFinset = t.varFinsetLeft := by
    intro n t
    induction t with
    | var i => cases i <;> simp [tc,vc]
    | func a ts ih => simp [tc,vars_pack,ih]
  have hf : ∀ n (p : L.BoundedFormula ℕ n), (varsFn (fc S id p)).toFinset = p.freeVarFinset := by
    intro n p
    induction p <;> simp_all [fc,BoundedFormula.freeVarFinset,vars_pack]
  refine ⟨varsFn,vars_comp,?_,hf 0,fun l => upper l + 1,?_,?_⟩
  · intro t
    induction t <;> simp_all [term,tc,vars_pack]
  · have hu : Primrec upper :=
      Primrec.list_foldr .id (.const 0) (Primrec.nat_max.comp
        (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
    exact succ.comp hu.to_comp
  · intro l c h x hx
    suffices ∀ k, x ∈ varsFn k → x ≤ k from Nat.lt_succ_of_le ((this c hx).trans (upper_bound h))
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simp
      | succ m =>
        obtain ⟨i,r,e⟩ : ∃ i r, Nat.pair i r = m := ⟨_,_,Nat.pair_unpair m⟩
        obtain ⟨a,b,e'⟩ : ∃ a b, Nat.pair a b = r := ⟨_,_,Nat.pair_unpair r⟩
        subst m r
        have ha : a < node i a b := Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))
        have hb : b < node i a b := Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))
        change x ∈ varsFn (node i a b) → x ≤ node i a b
        have la : x ∈ varsFn a → x ≤ node i a b := fun h => (ih _ ha h).trans ha.le
        have lb : x ∈ varsFn b → x ≤ node i a b := fun h => (ih _ hb h).trans hb.le
        unfold varsFn at *
        rw [fold_node]
        simp only [Bool.cond_eq_ite] at la lb ⊢
        split_ifs <;> try simp only [List.mem_singleton,List.not_mem_nil,List.mem_append]
        all_goals first | exact lb | exact fun h => h.elim la lb | exact fun h => h.symm ▸ ha.le | simp


/-- Sort 0 rejects, 1 denotes a term, 2 a formula and 3+k a k-tuple.
The second component is the minimum number of enclosing binders. -/
abbrev Result := ℕ × ℕ
def checkNode (ok : Bool) (s d : ℕ) : Result := bif ok then (s,d) else (0,0)
def step (allow : Bool) (p : Input Result) : Result :=
  let k := p.1
  let a := p.2.1
  let b := p.2.2.1
  let l := p.2.2.2.1
  let r := p.2.2.2.2
  let d := max l.2 r.2
  bif k == 0 then checkNode (l.1 == 1 && decide (3 ≤ r.1)) (r.1+1) d else
  bif k == 1 then checkNode (allow && b == 0) 1 0 else
  bif k == 2 then checkNode (b == 0) 1 (a+1) else
  bif k == 3 then checkNode (decide (3 ≤ r.1) && S.fn.test a + 2 == r.1) 1 r.2 else
  bif k == 4 then checkNode (a == 0 && b == 0) 2 0 else
  bif k == 5 then checkNode (l.1 == 1 && r.1 == 1) 2 d else
  bif k == 6 then checkNode (decide (3 ≤ r.1) && S.rel.test a + 2 == r.1) 2 r.2 else
  bif k == 7 then checkNode (l.1 == 2 && r.1 == 2) 2 d else
  bif k == 8 then checkNode (a == 0 && r.1 == 2) 2 r.2.pred else
  (0,0)

def parse (allow : Bool) := fold (3,0) (step S allow)


private theorem check_comp {A : Type} [Primcodable A] {b : A → Bool} {i j : A → ℕ}
    (hb : Computable b) (hi : Computable i) (hj : Computable j) :
    Computable (fun x => checkNode (b x) (i x) (j x)) :=
  cond hb (hi.pair hj) (const (0,0))

theorem parse_comp (allow : Bool) : Computable (parse S allow) := by
  have hs : Computable (step S allow) := by
    let T := Input Result
    have k : Computable (fun p : T => p.1) := fst
    have a : Computable (fun p : T => p.2.1) := fst.comp snd
    have b : Computable (fun p : T => p.2.2.1) := fst.comp (snd.comp snd)
    have l : Computable (fun p : T => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
    have r : Computable (fun p : T => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
    have i := fst.comp l
    have j := fst.comp r
    have d := Primrec.nat_max.to_comp.comp (snd.comp l) (snd.comp r)
    have ge := Primrec.nat_le.decide.to_comp.comp (const 3) j
    have eq := @Primrec.beq ℕ _ _
    have andC := Primrec.and.to_comp
    have t := fun n : ℕ => eq.to_comp.comp k (const n)
    have az := eq.to_comp.comp a (const 0)
    have bz := eq.to_comp.comp b (const 0)
    have ca := fun {h : ℕ → ℕ} (hh : Computable h) =>
      andC.comp ge (eq.to_comp.comp (Primrec.nat_add.to_comp.comp (hh.comp a) (const 2)) j)
    have both := fun n : ℕ => andC.comp (eq.to_comp.comp i (const n)) (eq.to_comp.comp j (const n))
    exact cond (t 0) (check_comp (andC.comp (eq.to_comp.comp i (const 1)) ge) (succ.comp j) d) <|
      cond (t 1) (check_comp (andC.comp (const allow) bz) (const 1) (const 0)) <|
      cond (t 2) (check_comp bz (const 1) (succ.comp a)) <|
      cond (t 3) (check_comp (ca S.fn.comp) (const 1) (snd.comp r)) <|
      cond (t 4) (check_comp (andC.comp az bz) (const 2) (const 0)) <|
      cond (t 5) (check_comp (both 1) (const 2) d) <|
      cond (t 6) (check_comp (ca S.rel.comp) (const 2) (snd.comp r)) <|
      cond (t 7) (check_comp (both 2) (const 2) d) <|
      cond (t 8) (check_comp (andC.comp az (eq.to_comp.comp j (const 2))) (const 2)
        (pred.comp (snd.comp r))) (const (0,0))
  exact (fold_comp (3,0) (g := fun _ : ℕ => step S allow) (hs.comp snd).to₂).comp
    (const 0) Computable.id

variable {α : Type} {allow : Bool} {f : α → ℕ}

theorem parse_node (k a b) :
    parse S allow (node k a b) =
    step S allow (k,a,b,parse S allow a,parse S allow b) := fold_node .. 

def Accept (allow : Bool) (n c s : ℕ) : Prop :=
  (parse S allow c).1 = s ∧ (parse S allow c).2 ≤ n

theorem parse_pack {n} (l : List ℕ) (h : ∀ c ∈ l, Accept S allow n c 1) :
    Accept S allow n (pack l) (l.length+3) := by
  induction l with
  | nil => simp [pack,Accept,parse]
  | cons a l ih =>
    obtain ⟨ha,da⟩ := h a (by simp)
    obtain ⟨hl,dl⟩ := ih fun c hc => h c (by simp [hc])
    change Accept S allow n (node 0 a (pack l)) _
    simp [Accept,parse_node,step,ha,hl,checkNode,da,dl,Nat.add_assoc]


theorem parse_args {n m} (l : Fin m → ℕ) (h : ∀ i, Accept S allow n (l i) 1) :
    Accept S allow n (pack (List.ofFn l)) (m+3) := by
  simpa using parse_pack S (allow := allow) (n := n) (List.ofFn l)
    (by simp only [List.mem_ofFn]; rintro _ ⟨i,rfl⟩; exact h i)

theorem parse_tc (ha : ∀ _ : α, allow = true) {n} (t : L.Term (α ⊕ Fin n)) :
    Accept S allow n (tc S (vc f) t) 1 := by
  induction t with
  | var i =>
    cases i with
    | inl x => simp [Accept,tc,vc,free,parse_node,step,checkNode,ha x]
    | inr i => simp [Accept,tc,vc,bound,parse_node,step,checkNode,i.isLt]
  | func g ts ih =>
    obtain ⟨e,d⟩ := parse_args S _ ih
    simp [Accept,tc,parse_node,step,checkNode,arity,e,d,Nat.add_assoc]

theorem parse_fc (ha : ∀ _ : α, allow = true) {n} (p : L.BoundedFormula α n) :
    Accept S allow n (fc S f p) 2 := by
  induction p with
  | falsum => simp [Accept,fc,parse_node,step,checkNode]
  | equal a b =>
    obtain ⟨e,d⟩ := parse_tc S (f := f) ha a
    obtain ⟨e',d'⟩ := parse_tc S (f := f) ha b
    simp [Accept,fc,parse_node,step,checkNode,e,e',d,d']
  | rel r ts =>
    obtain ⟨e,d⟩ := parse_args S _ (fun i => parse_tc S (f := f) ha (ts i))
    simp [Accept,fc,parse_node,step,checkNode,arity,e,d,Nat.add_assoc]
  | imp p q hp hq =>
    simp [Accept,fc,parse_node,step,checkNode,hp.1,hp.2,hq.1,hq.2]
  | all p hp =>
    simp [Accept,fc,parse_node,step,checkNode,hp.1]
    have := hp.2
    omega


def Meaning (f : α → ℕ) (n c : ℕ) : ℕ → Prop
  | 0 => True
  | 1 => ∃ t : L.Term (α ⊕ Fin n), tc S (vc f) t = c
  | 2 => ∃ p : L.BoundedFormula α n, fc S f p = c
  | k+3 => ∃ ts : Fin k → L.Term (α ⊕ Fin n), pack (List.ofFn fun i => tc S (vc f) (ts i)) = c

def Correct (f : α → ℕ) (c : ℕ) (r : Result) :=
  ∀ n, r.2 ≤ n → Meaning S f n c r.1

theorem correct_check {c s d : ℕ} {ok : Bool}
    (h : ok = true → ∀ n, d ≤ n → Meaning S f n c s) :
    Correct S f c (checkNode ok s d) := by
  cases ok
  · intro n _
    exact True.intro
  · exact h rfl

theorem correct_at {c r n s} (h : Correct S f c r) (e : r.1 = s) (d : r.2 ≤ n) :
    Meaning S f n c s := e ▸ h n d

theorem correct_step (ha : allow = true → Function.Surjective f)
    (i a b : ℕ) (l r : Result) (hl : Correct S f a l) (hr : Correct S f b r) :
    Correct S f (node i a b) (step S allow (i,a,b,l,r)) := by
  unfold step
  dsimp only
  simp only [Bool.cond_eq_ite,beq_iff_eq]
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8
  · subst i
    apply correct_check
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,max_le_iff]
    rintro ⟨e,g⟩ n ⟨dl,dr⟩
    obtain ⟨t,ht⟩ := correct_at S hl e dl
    obtain ⟨k,hk⟩ : ∃ k, r.1 = k+3 := ⟨r.1-3,by omega⟩
    obtain ⟨ts,hs⟩ := correct_at S hr hk dr
    rw [hk,show k+3+1 = (k+1)+3 by omega,Meaning]
    refine ⟨Fin.cons t ts,?_⟩
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    change node 0 _ (pack _) = _
    rw [ht,hs]
  · subst i
    apply correct_check
    simp only [Bool.and_eq_true,beq_iff_eq]
    rintro ⟨e,rfl⟩ n _
    obtain ⟨x,rfl⟩ := ha e a
    exact ⟨.var (.inl x),rfl⟩
  · subst i
    apply correct_check
    simp only [beq_iff_eq]
    rintro rfl n h
    exact ⟨.var (.inr ⟨a,h⟩),rfl⟩
  · subst i
    apply correct_check
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    rintro ⟨g,e⟩ n d
    obtain ⟨k,hk⟩ : ∃ k, r.1 = k+3 := ⟨r.1-3,by omega⟩
    obtain ⟨ts,hs⟩ := correct_at S hr hk d
    obtain ⟨u,hu⟩ := (S.fn.exactArity a k).mp (by omega)
    exact ⟨.func u ts,by rw [tc,hu,hs]⟩
  · subst i
    apply correct_check
    simp only [Bool.and_eq_true,beq_iff_eq]
    rintro ⟨rfl,rfl⟩ n _
    exact ⟨.falsum,rfl⟩
  · subst i
    apply correct_check
    simp only [Bool.and_eq_true,beq_iff_eq,max_le_iff]
    rintro ⟨e,g⟩ n ⟨dl,dr⟩
    obtain ⟨t,ht⟩ := correct_at S hl e dl
    obtain ⟨u,hu⟩ := correct_at S hr g dr
    exact ⟨.equal t u,by rw [fc,ht,hu]⟩
  · subst i
    apply correct_check
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    rintro ⟨g,e⟩ n d
    obtain ⟨k,hk⟩ : ∃ k, r.1 = k+3 := ⟨r.1-3,by omega⟩
    obtain ⟨ts,hs⟩ := correct_at S hr hk d
    obtain ⟨u,hu⟩ := (S.rel.exactArity a k).mp (by omega)
    exact ⟨.rel u ts,by rw [fc,hu,hs]⟩
  · subst i
    apply correct_check
    simp only [Bool.and_eq_true,beq_iff_eq,max_le_iff]
    rintro ⟨e,g⟩ n ⟨dl,dr⟩
    obtain ⟨t,ht⟩ := correct_at S hl e dl
    obtain ⟨u,hu⟩ := correct_at S hr g dr
    exact ⟨.imp t u,by rw [fc,ht,hu]⟩
  · subst i
    apply correct_check
    simp only [Bool.and_eq_true,beq_iff_eq]
    rintro ⟨rfl,e⟩ n d
    obtain ⟨p,hp⟩ := correct_at S hr e (n := n+1) (by rw [Nat.pred_eq_sub_one] at d; omega)
    exact ⟨.all p,by rw [fc,hp]⟩
  · exact fun _ _ => True.intro


theorem parse_correct (ha : allow = true → Function.Surjective f) (c : ℕ) :
    Correct S f c (parse S allow c) := by
  induction c using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp only [parse,fold_zero]
      intro n _
      exact ⟨Fin.elim0,by simp [pack]⟩
    | succ m =>
      obtain ⟨i,r,e⟩ : ∃ i r, Nat.pair i r = m := ⟨_,_,Nat.pair_unpair m⟩
      obtain ⟨a,b,e'⟩ : ∃ a b, Nat.pair a b = r := ⟨_,_,Nat.pair_unpair r⟩
      subst m r
      change Correct S f (node i a b) (parse S allow (node i a b))
      rw [parse_node]
      exact correct_step S ha i a b _ _
        (ih a (Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))))
        (ih b (Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))))

def testFn (b : Bool) (s c : ℕ) :=
  (parse S b c).1 == s && decide ((parse S b c).2 ≤ 0)

theorem test_comp (b s) : Computable (testFn S b s) :=
  Primrec.and.to_comp.comp
    (Primrec.beq.to_comp.comp (fst.comp (parse_comp S b)) (const s))
    (Primrec.nat_le.decide.to_comp.comp (snd.comp (parse_comp S b)) (const 0))

theorem test_iff (b s c) : testFn S b s c = true ↔ Accept S b 0 c s := by
  simp [testFn,Accept]

theorem drop_term (t : L.Term (ℕ ⊕ Fin 0)) :
    term S (t.relabel (Sum.elim id Fin.elim0)) = tc S (vc id) t := by
  induction t with
  | var i => cases i with
    | inl => rfl
    | inr i => exact Fin.elim0 i
  | func g ts ih => simp_all [term,tc]

theorem tests : testsSpec S := by
  refine ⟨testFn S true 1,testFn S true 2,testFn S false 2,
    test_comp S _ _,test_comp S _ _,test_comp S _ _,?_,?_,?_⟩
  · intro c
    rw [test_iff]
    constructor
    · rintro ⟨e,d⟩
      obtain ⟨t,ht⟩ := correct_at S (parse_correct S (f := id) (allow := true)
        (fun _ => Function.surjective_id) c) e d
      exact ⟨_,(drop_term S t).trans ht⟩
    · rintro ⟨t,rfl⟩
      rw [← lift_term S 0]
      exact parse_tc S (fun _ => rfl) _
  · intro c
    rw [test_iff]
    constructor
    · rintro ⟨e,d⟩
      exact correct_at S (parse_correct S (f := id) (allow := true)
        (fun _ => Function.surjective_id) c) e d
    · rintro ⟨p,rfl⟩
      exact parse_fc S (f := id) (fun _ => rfl) p
  · intro c
    rw [test_iff]
    constructor
    · rintro ⟨e,d⟩
      exact correct_at S (parse_correct S (f := Empty.elim) (allow := false)
        (by simp) c) e d
    · rintro ⟨p,rfl⟩
      exact parse_fc S (f := Empty.elim) (fun x => nomatch x) p

end PC2D1.FND05.EffectiveSyntax

