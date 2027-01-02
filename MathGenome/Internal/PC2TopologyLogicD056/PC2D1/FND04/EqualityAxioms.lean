import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.EqualityAxioms
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.EqualityAxioms
open FirstOrder FOL Deductions SubProof Function
open private renameProof supply from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion
universe u v
local notation "V" => Language.Term.var

section
variable {L : Language.{u,v}} {e k : Bool} {Γ Δ : Context L e}
  {A B C : Formula L e} {S T : Set (Formula L e)}

private def Has (Γ : Context L e) (A : Formula L e) := ∃ i, (i,A) ∈ Γ
private def Good (S : Set (Formula L e)) (Γ : Context L e) :=
  Distinct Γ ∧ ∀ h ∈ Γ, h.2 ∈ S

private theorem avail (Γ : Context L e) : ∃ i, Available i Γ := by
  let s := (Γ.map Prod.fst).toFinset
  refine ⟨s.sup id + 1, fun h => Nat.not_succ_le_self (s.sup id) ?_⟩
  exact Finset.le_sup (f := id) (show s.sup id + 1 ∈ s from List.mem_toFinset.mpr h)

private theorem extend {i} (h : Distinct Γ) (a : Available i Γ) :
    Distinct ((i,A)::Γ) := List.nodup_cons.mpr ⟨a,h⟩

private theorem collect (l : List (Formula L e)) (hl : ∀ A ∈ l, A ∈ S) :
    ∃ Γ, Good S Γ ∧ ∀ A ∈ l, Has Γ A := by
  induction l with
  | nil => exact ⟨[], ⟨List.nodup_nil, by simp⟩, by simp⟩
  | cons B l ih =>
    obtain ⟨Γ,h,g⟩ := ih fun A ha => hl _ (List.mem_cons_of_mem _ ha)
    obtain ⟨i,a⟩ := avail Γ
    refine ⟨(i,B)::Γ, ⟨extend h.1 a, ?_⟩, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hl B (by simp)
      · exact h.2 _ hz
    · intro A ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨i,by simp⟩
      obtain ⟨j,hj⟩ := g A ha
      exact ⟨j,List.mem_cons_of_mem _ hj⟩

private theorem move {p} (h : Typed k Γ p A)
    (sub : ∀ z ∈ Γ, Has Δ z.2) : ∃ q, Checks k Δ q A := by
  classical
  have hf : ∀ i : Nat, ∃ j, ∀ B, (i,B) ∈ Γ → (j,B) ∈ Δ := by
    intro i
    by_cases b : ∃ B, (i,B) ∈ Γ
    · obtain ⟨B,hB⟩ := b
      obtain ⟨j,hj⟩ := sub _ hB
      refine ⟨j, fun C hc => ?_⟩
      have eq : (i,C) = (i,B) := List.inj_on_of_nodup_map h.1 hc hB rfl
      rw [(Prod.mk.inj eq).2]
      exact hj
    exact ⟨0, fun B hb => (b ⟨B,hb⟩).elim⟩
  choose f hf using hf
  obtain ⟨d,t⟩ := renameProof h.2 f
  obtain ⟨n,hn,lo,_⟩ := supply Δ V d d
  exact ⟨_, t hn lo hf⟩

private theorem doneD (g : Good S Γ) {p} (h : Checks k Γ p A) : Derives k S A :=
  ⟨Γ,g.2,⟨⟨p,g.1,h⟩⟩⟩

private theorem hyp (h : A ∈ S) : Derives k S A :=
  doneD (Γ := [(0,A)]) ⟨by simp [Distinct],by simp [h]⟩ (.hyp (i := 0) (by simp))

private theorem mono (h : Derives k S A) (s : S ⊆ T) : Derives k T A := by
  obtain ⟨Γ,g,d⟩ := h
  exact ⟨Γ,fun z hz => s (g _ hz),d⟩

private theorem one (h : Derives k S A)
    (f : ∀ {Γ : Context L e} {p}, Good S Γ → Checks k Γ p A → ∃ q, Checks k Γ q B) :
    Derives k S B := by
  obtain ⟨Γ,g,⟨⟨p,d,c⟩⟩⟩ := h
  obtain ⟨q,t⟩ := f ⟨d,g⟩ c
  exact doneD ⟨d,g⟩ t

private theorem two (h : Derives k S A) (j : Derives k S B)
    (f : ∀ {Γ : Context L e} {p q}, Good S Γ → Checks k Γ p A → Checks k Γ q B →
      ∃ r, Checks k Γ r C) : Derives k S C := by
  obtain ⟨Γ,g,⟨⟨p,d⟩⟩⟩ := h
  obtain ⟨Δ,l,⟨⟨q,b⟩⟩⟩ := j
  obtain ⟨Ξ,w,m⟩ := collect (S := S) ((Γ ++ Δ).map Prod.snd) (by
    intro X hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact (List.mem_append.mp hz).elim (g z) (l z))
  obtain ⟨_,u⟩ := move (Δ := Ξ) d fun z hz => m _ (List.mem_map.mpr ⟨z, List.mem_append_left _ hz,rfl⟩)
  obtain ⟨_,v⟩ := move (Δ := Ξ) b fun z hz => m _ (List.mem_map.mpr ⟨z, List.mem_append_right _ hz,rfl⟩)
  obtain ⟨_,t⟩ := f w u v
  exact doneD w t

private theorem mp (h : Derives k S (.imp A B)) (j : Derives k S A) : Derives k S B :=
  two h j fun _ p q => ⟨_,.app p q⟩

private theorem lam (h : Derives k (insert A S) B) : Derives k S (.imp A B) := by
  classical
  obtain ⟨Γ,g,⟨⟨p,d⟩⟩⟩ := h
  obtain ⟨Ξ,w,m⟩ := collect (S := S) ((Γ.map Prod.snd).filter (· ∈ S))
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  obtain ⟨i,a⟩ := avail Ξ
  obtain ⟨q,c⟩ := move (Δ := (i,A)::Ξ) d (by
    intro z hz
    rcases g _ hz with e | b
    · exact ⟨i,by rw [e]; simp⟩
    obtain ⟨j,hj⟩ := m _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨z,hz,rfl⟩,decide_eq_true b⟩)
    exact ⟨j,List.mem_cons_of_mem _ hj⟩)
  exact doneD w (.lam a c)

private theorem cutAll {p} (h : Typed k Γ p A) (g : ∀ z ∈ Γ, Derives k S z.2) :
    Derives k S A := by
  induction Γ generalizing A p with
  | nil => exact doneD ⟨h.1,by simp⟩ h.2
  | cons z Γ ih =>
    rcases z with ⟨i,B⟩
    obtain ⟨a,d⟩ := List.nodup_cons.mp h.1
    exact mp (ih ⟨d,Checks.lam a h.2⟩ (fun z hz => g z (List.mem_cons_of_mem _ hz)))
      (g (i,B) (by simp))

private theorem closed (A : Formula L e) (y : Nat) : y ∉ (close A).fv := by
  have aux (l : List Nat) : y ∈ (l.foldr Formula.all A).fv → y ∉ l ∧ y ∈ A.fv := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.foldr_cons,Formula.fv,Finset.mem_erase,List.mem_cons]
      grind
  intro h
  exact (aux _ h).1 (Finset.mem_toList.mpr (aux _ h).2)

private theorem specD {x} (t : Term L) (h : Derives k S (.all x A)) :
    Derives k S (A.inst x t) := one h fun _ c => ⟨_,.spec t c⟩

private theorem alphaD (h : Derives k S A) (a : A.Alpha B) : Derives k S B :=
  one h fun _ c => ⟨_,.alpha c a⟩

private theorem instantiate (h : close A ∈ S) (σ : Nat → Term L) : Derives k S (A.subst σ) := by
  have aux (l : List Nat) (d : Derives k {close A} (l.foldr Formula.all A)) :
      Derives k {close A} A := by
    induction l with
    | nil => exact d
    | cons x l ih =>
      apply ih
      have t := specD (V x) (A := l.foldr Formula.all A) (x := x) d
      simpa only [Formula.inst,single,update_eq_self,identity] using t
  obtain ⟨Γ,g,⟨⟨p,d⟩⟩⟩ := aux A.fv.toList (hyp (Set.mem_singleton _))
  obtain ⟨_,_,t⟩ := Insertion.parameters d σ 0
  apply cutAll t
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  change Derives k S (y.2.subst σ)
  rw [show y.2 = close A from g _ hy]
  apply alphaD (hyp h)
  simpa only [identity] using congruence (close A) (close A) V σ rfl
    (fun i hi => (closed A i hi).elim)

theorem theory : Expected.theory.{u,v} := by
  rintro L e k S T A ⟨Γ,g,⟨⟨p,d⟩⟩⟩
  apply cutAll d
  intro z hz
  rcases g _ hz with a | ⟨B,b,σ,eq⟩
  · exact hyp (.inl a)
  rw [← eq]
  exact instantiate (.inr ⟨B,b,rfl⟩) σ

private theorem splitD (d : Derives k S (.disj A B)) (l : Derives k (insert A S) C)
    (r : Derives k (insert B S) C) : Derives k S C := by
  apply two d (two (lam l) (lam r) (C := .conj (.imp A C) (.imp B C)) fun _ p q => ⟨_,.pair p q⟩)
  intro Γ p q g a b
  obtain ⟨i,hi⟩ := avail Γ
  have wk (X : Formula L e) := Insertion.weakening ⟨g.1,b⟩ (extend (A := X) g.1 hi)
    (fun _ h => List.mem_cons_of_mem _ h) 0
  obtain ⟨_,_,_,u⟩ := wk A
  obtain ⟨_,_,_,v⟩ := wk B
  exact ⟨_,.split a hi (.app (.fst u) (.hyp (i := i) (by simp))) hi
    (.app (.snd v) (.hyp (i := i) (by simp)))⟩

private def Free (S : Set (Formula L e)) (a : Nat) := ∀ A ∈ S, a ∉ A.fv

private theorem genD {x a} (f : Free S a) (b : a ∉ (Formula.all x A).fv)
    (d : Derives k S (A.inst x (.var a))) : Derives k S (.all x A) :=
  one d fun g c => ⟨_,.gen (fun z hz => f _ (g.2 z hz)) b c⟩

private theorem unpackD {x a} (d : Derives k S (.ex x A))
    (f : Free S a) (b : a ∉ (Formula.ex x A).fv) (c : a ∉ C.fv)
    (l : Derives k (insert (A.inst x (.var a)) S) C) : Derives k S C := by
  apply two d (lam l)
  intro Γ p q g u v
  obtain ⟨i,hi⟩ := avail Γ
  obtain ⟨_,_,_,w⟩ := Insertion.weakening ⟨g.1,v⟩ (extend (A := A.inst x (.var a)) g.1 hi)
    (fun _ h => List.mem_cons_of_mem _ h) 0
  exact ⟨_,.unpack u (fun z hz => f _ (g.2 z hz)) b c hi
    (.app w (.hyp (i := i) (by simp)))⟩
end


variable {L : Language.{u,v}} {k : Bool} {S : Set (EF L)}
  {s t r : ET L} {n : Nat}

private theorem axFree {A : EF L} (h : A ∈ axioms L) (a : Nat) : a ∉ A.fv := by
  cases h <;> apply closed

private theorem reflD (h : axioms L ⊆ S) (s : ET L) : Derives k S (eqn s s) := by
  have d := instantiate (k := k) (h (show _ ∈ axioms L from Ax.refl)) (fun _ => s)
  simpa [eqn, Formula.subst, apply_ite] using d

private theorem eqSub (s t : ET L) (σ : Nat → ET L) :
    (eqn s t).subst σ = eqn (s.subst σ) (t.subst σ) := by
  simp only [eqn,Formula.subst]
  congr 1
  funext i
  split <;> rfl

private theorem symD (h : axioms L ⊆ S) (d : Derives k S (eqn s t)) : Derives k S (eqn t s) := by
  have p := instantiate (k := k) (h (show _ ∈ axioms L from Ax.sym))
    (fun i => if i = 0 then s else t)
  simp [Formula.subst, eqSub] at p
  exact mp p d

private theorem transD (h : axioms L ⊆ S) (d : Derives k S (eqn s t))
    (j : Derives k S (eqn t r)) : Derives k S (eqn s r) := by
  have p := instantiate (k := k) (h (show _ ∈ axioms L from Ax.trans))
    (fun i => if i = 0 then s else if i = 1 then t else r)
  simp [Formula.subst, eqSub] at p
  exact mp (mp p d) j

private def args (s t : Fin n → ET L) (i : Nat) : ET L :=
  if h : i < n then s ⟨i,h⟩ else if h : i-n < n then t ⟨i-n,h⟩ else V i

private theorem leftArg (s t : Fin n → ET L) (i : Fin n) :
    (leftVars i).subst (args s t) = s i := by simp [leftVars,args,i.isLt]

private theorem rightArg (s t : Fin n → ET L) (i : Fin n) :
    (rightVars i).subst (args s t) = t i := by simp [rightVars,args,i.isLt]

private theorem applyArgs {s t : Fin n → ET L} {C : EF L}
    (h : close (premises (n := n) leftVars rightVars C) ∈ S)
    (d : ∀ i, Derives k S (eqn (s i) (t i))) : Derives k S (C.subst (args s t)) := by
  have aux (l : List (EF L)) (u : ∀ A ∈ l, Derives k S (A.subst (args s t)))
      (p : Derives k S ((l.foldr Formula.imp C).subst (args s t))) :
      Derives k S (C.subst (args s t)) := by
    induction l with
    | nil => exact p
    | cons A l ih =>
      simp only [List.foldr_cons,Formula.subst] at p
      exact ih (fun B b => u _ (List.mem_cons_of_mem _ b)) (mp p (u _ (by simp)))
  refine aux _ ?_ (instantiate h _)
  intro A ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rw [eqSub,leftArg,rightArg]
  exact d i

private theorem termD (h : axioms L ⊆ S) {σ τ : Nat → ET L}
    (d : ∀ i, Derives k S (eqn (σ i) (τ i))) (a : ET L) :
    Derives k S (eqn (a.subst σ) (a.subst τ)) := by
  induction a with
  | var i => exact d i
  | func f ts ih =>
    have p := applyArgs (h (show _ ∈ axioms L from Ax.func (L := L) f)) ih
    simpa [eqSub,leftVars,rightVars,args,Fin.isLt] using p


private theorem singleD (h : axioms L ⊆ S) (x : Nat) (d : Derives k S (eqn s t)) (i : Nat) :
    Derives k S (eqn (single x s i) (single x t i)) := by
  by_cases a : i = x
  · simpa [single,a] using d
  simpa [single,a] using (reflD (k := k) h (V i))

theorem termReplacement : Expected.termReplacement.{u,v} := by
  intro L k r x s t S
  have h : axioms L ⊆ S := Set.subset_insert _ _
  have d : Derives k S (eqn s t) := hyp (Set.mem_insert _ _)
  have p := termD h (singleD h x d) r
  exact ⟨p,symD h p⟩

private theorem oldD {s t : Fin n → ET L} (h : axioms L ⊆ S) (r : L.Relations n)
    (d : ∀ i, Derives k S (eqn (s i) (t i))) :
    Derives k S (.imp (.atom (Rel.old r) s) (.atom (Rel.old r) t)) := by
  have p := applyArgs (h (show _ ∈ axioms L from Ax.rel r)) d
  simpa [Formula.subst,leftVars,rightVars,args,Fin.isLt] using p

private theorem under {A B : EF L} (d : Derives k S A) : Derives k (insert B S) A :=
  mono d (Set.subset_insert _ _)

private theorem here {A : EF L} : Derives k (insert A S) A := hyp (Set.mem_insert _ _)

private theorem atomD {s t : Fin n → ET L} (h : axioms L ⊆ S) (r : Rel L n)
    (d : ∀ i, Derives k S (eqn (s i) (t i))) :
    Derives k S (.imp (.atom r s) (.atom r t)) := by
  cases r with
  | old r => exact oldD h r d
  | eq =>
    have E (v : Fin 2 → ET L) : Formula.atom (L := extLang L) (e := false)
        (Rel.eq (L := L)) v = eqn (v 0) (v 1) := by
      unfold eqn
      congr 1
      funext i
      rcases i with ⟨_|_|i,hi⟩
      · rfl
      · rfl
      · omega
    rw [E,E]
    apply lam
    have m : axioms L ⊆ insert (eqn (s 0) (s 1)) S := h.trans (Set.subset_insert _ _)
    exact transD m (under (symD h (d 0))) (transD m here (under (d 1)))

open private tcong tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

private theorem openSub (A : EF L) (x a : Nat) (σ : Nat → ET L) :
    let y := A.binderName x σ
    ((A.subst (update σ x (V y))).inst y (V a)).Alpha (A.subst (update σ x (V a))) := by
  intro y
  unfold Formula.inst Formula.Alpha
  rw [show _ = _ from composition A (update σ x (V y)) (single y (V a))]
  apply congruence A A _ _ rfl
  intro z hz
  by_cases b : z = x
  · simp [b,single]
  rw [update_of_ne b,update_of_ne b]
  refine (tcong _ ?_).trans (tid _)
  intro i hi
  exact update_of_ne (fun (e : i = A.binderName x σ) => fresh A x σ z (Finset.mem_erase.mpr ⟨b,hz⟩) (e ▸ hi)) _ _

private theorem liftD {σ τ : Nat → ET L} (h : axioms L ⊆ S)
    (d : ∀ i, Derives k S (eqn (σ i) (τ i))) (x a i : Nat) :
    Derives k S (eqn (update σ x (V a) i) (update τ x (V a) i)) := by
  by_cases b : i = x
  · simpa [b] using (reflD (k := k) h (V a))
  simpa [b] using d i

private theorem freshFor (E A B : EF L) :
    ∃ a, Free (insert E (axioms L)) a ∧ a ∉ A.fv ∧ a ∉ B.fv := by
  let s := E.fv ∪ A.fv ∪ B.fv
  let a := s.sup id + 1
  have ha : a ∉ s := fun m => Nat.not_succ_le_self (s.sup id) (Finset.le_sup (f := id) m)
  simp only [s,Finset.mem_union,not_or] at ha
  refine ⟨a,?_,ha.1.2,ha.2⟩
  rintro X (rfl|h)
  · exact ha.1.1
  exact axFree h a

private theorem freeIns {A : EF L} {a} (f : Free S a) (h : a ∉ A.fv) :
    Free (insert A S) a := by
  rintro X (rfl|b)
  · exact h
  exact f _ b


private theorem pairD {A B : EF L} (p : Derives k S A) (q : Derives k S B) :
    Derives k S (.conj A B) := two p q fun _ u v => ⟨_,.pair u v⟩

private theorem transport (E A : EF L) (σ τ : Nat → ET L)
    (d : ∀ i, Derives k (insert E (axioms L)) (eqn (σ i) (τ i))) :
    Derives k (insert E (axioms L)) (.imp (A.subst σ) (A.subst τ)) := by
  let S := insert E (axioms L)
  have h : axioms L ⊆ S := Set.subset_insert _ _
  induction A generalizing σ τ with
  | atom r ts =>
    simp only [Formula.subst]
    exact atomD h r (fun i => termD h d (ts i))
  | equal b => cases b
  | bot => exact lam here
  | conj A B i j =>
    simp only [Formula.subst]
    apply lam
    have p : Derives k (insert ((A.subst σ).conj (B.subst σ)) S) ((A.subst σ).conj (B.subst σ)) := here
    exact pairD (mp (under (i σ τ d)) (one p fun _ u => ⟨_,.fst u⟩))
      (mp (under (j σ τ d)) (one p fun _ u => ⟨_,.snd u⟩))
  | disj A B i j =>
    simp only [Formula.subst]
    apply lam
    apply splitD (here (A := .disj (A.subst σ) (B.subst σ)))
    · exact one (mp (under (under (i σ τ d))) here) fun _ u => ⟨_,.inl u⟩
    · exact one (mp (under (under (j σ τ d))) here) fun _ u => ⟨_,.inr u⟩
  | imp A B i j =>
    simp only [Formula.subst]
    apply lam
    apply lam
    exact mp (under (under (j σ τ d))) (mp (under here)
      (mp (under (under (i τ σ (fun z => symD h (d z))))) here))
  | all x A ih =>
    obtain ⟨a,f,b,c⟩ := freshFor E ((A.all x).subst σ) ((A.all x).subst τ)
    simp only [Formula.subst] at b c ⊢
    apply lam
    apply genD (freeIns f b) c
    have m := ih _ _ (liftD h d x a)
    exact alphaD (mp (under m) (alphaD (specD (V a) here) (openSub A x a σ)))
      (Eq.symm (openSub A x a τ))
  | ex x A ih =>
    obtain ⟨a,f,b,c⟩ := freshFor E ((A.ex x).subst σ) ((A.ex x).subst τ)
    simp only [Formula.subst] at b c ⊢
    apply lam
    apply unpackD here (freeIns f b) b c
    have m := ih _ _ (liftD h d x a)
    have p := openSub A x a τ
    refine one (B := .ex _ _) ?_ (fun _ u => ⟨_,Checks.pack (t := V a) u⟩)
    exact alphaD (mp (under (under m)) (alphaD here (openSub A x a σ))) (Eq.symm p)

theorem replacement : Expected.replacement.{u,v} := by
  intro L k A x s t S
  have h : axioms L ⊆ S := Set.subset_insert _ _
  have d : Derives k S (eqn s t) := here
  exact ⟨transport _ A _ _ (singleD h x d),transport _ A _ _ (singleD h x (symD h d))⟩


private theorem liftFV (t : Term L) : (liftTerm t).varFinset = t.varFinset := by
  induction t <;> simp_all [liftTerm]

private theorem eqFV (s t : ET L) : (eqn s t).fv = s.varFinset ∪ t.varFinset := by
  ext i
  simp only [eqn,Formula.fv,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · rintro ⟨j,h⟩
    split at h
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

theorem trFV (A : WithEq L) : (tr A).fv = A.fv := by
  induction A <;> simp_all [tr,Formula.fv,eqFV,liftFV]

private theorem liftSub (t : Term L) (σ : Nat → Term L) :
    liftTerm (t.subst σ) = (liftTerm t).subst (fun i => liftTerm (σ i)) := by
  induction t <;> simp_all [liftTerm]

private theorem trBinder (A : WithEq L) (x : Nat) (σ : Nat → Term L) :
    (tr A).binderName x (fun i => liftTerm (σ i)) = A.binderName x σ := by
  unfold Formula.binderName
  dsimp only
  split <;> simp_all [trFV,liftFV]

private theorem liftUpdate (σ : Nat → Term L) (x : Nat) (t : Term L) :
    (fun i => liftTerm (update σ x t i)) = update (fun i => liftTerm (σ i)) x (liftTerm t) := by
  funext i
  by_cases b : i = x <;> simp [b]

theorem trSub (A : WithEq L) (σ : Nat → Term L) :
    tr (A.subst σ) = (tr A).subst (fun i => liftTerm (σ i)) := by
  induction A generalizing σ <;>
    simp_all only [Formula.subst,tr,eqSub,liftSub,trBinder,liftUpdate,liftTerm]

theorem trInst (A : WithEq L) (x : Nat) (t : Term L) :
    tr (A.inst x t) = (tr A).inst x (liftTerm t) := by
  simp only [Formula.inst,single,trSub,liftUpdate,liftTerm]

private theorem liftRelabel (t : Term L) (f : Nat → Nat) :
    liftTerm (t.relabel f) = (liftTerm t).relabel f := by
  induction t <;> simp_all [liftTerm]

private theorem eqCode (s t : ET L) (l : List Nat) :
    (eqn s t).alphaCode l =
    eqn (s.relabel (Formula.leafCode l)) (t.relabel (Formula.leafCode l)) := by
  simp only [eqn,Formula.alphaCode]
  congr 1
  funext i
  split <;> rfl

private theorem trCode (A : WithEq L) (l : List Nat) :
    tr (A.alphaCode l) = (tr A).alphaCode l := by
  induction A generalizing l <;> simp_all [tr,Formula.alphaCode,eqCode,liftRelabel]

private def ctx (Γ : Context L true) : Set (EF L) :=
  {A | ∃ z ∈ Γ, tr z.2 = A} ∪ axioms L

private theorem consCtx (Γ : Context L true) (i : Nat) (A : WithEq L) :
    ctx ((i,A)::Γ) = insert (tr A) (ctx Γ) := by
  ext X
  simp [ctx,or_assoc,eq_comm]

private theorem freshCtx {Γ : Context L true} {a} (h : Fresh a Γ) : Free (ctx Γ) a := by
  rintro X (⟨z,hz,rfl⟩|b)
  · rw [trFV]
    exact h z hz
  exact axFree b a

private theorem replaceD (h : axioms L ⊆ S) (A : EF L) (x : Nat)
    (d : Derives k S (eqn s t)) (p : Derives k S (A.inst x s)) :
    Derives k S (A.inst x t) := by
  have m := (replacement (k := k) A x s t).1
  exact mp (mp (lam (mono m (Set.insert_subset_insert h))) d) p


private theorem translateChecks {Γ : Context L true} {p A} (d : Checks k Γ p A) :
    Derives k (ctx Γ) (tr A) := by
  induction d with
  | hyp h => exact hyp (.inl ⟨_,h,rfl⟩)
  | pair _ _ i j => exact pairD i j
  | fst _ i =>
    rw [tr] at i
    exact one i fun _ u => ⟨_,.fst u⟩
  | snd _ i =>
    rw [tr] at i
    exact one i fun _ u => ⟨_,.snd u⟩
  | inl _ i => rw [tr]; exact one i fun _ u => ⟨_,.inl u⟩
  | inr _ i => rw [tr]; exact one i fun _ u => ⟨_,.inr u⟩
  | split _ _ _ _ _ i j l =>
    rw [tr] at i
    rw [consCtx] at j l
    exact splitD i j l
  | lam _ _ i =>
    rw [consCtx] at i
    exact lam i
  | app _ _ i j =>
    rw [tr] at i
    exact mp i j
  | abort _ i => exact one i fun _ u => ⟨_,.abort u⟩
  | @gen Γ x B a p ha hb _ i =>
    rw [trInst,liftTerm] at i
    rw [tr]
    exact genD (freshCtx ha) (by simpa only [Formula.fv,trFV] using hb) i
  | spec t _ i =>
    rw [tr] at i
    rw [trInst]
    exact specD _ i
  | @pack Γ x B t p _ i =>
    rw [trInst] at i
    rw [tr]
    exact one i fun _ u => ⟨_,.pack (t := liftTerm t) u⟩
  | @unpack Γ t x B a i p C _ ha hb hc _ _ u v =>
    rw [tr] at u
    rw [consCtx,trInst,liftTerm] at v
    exact unpackD u (freshCtx ha) (by simpa only [Formula.fv,trFV] using hb)
      (by rwa [trFV]) v
  | @raa Γ i A p hk hi _ u =>
    rw [consCtx,Formula.neg,tr,tr] at u
    apply one (lam u)
    intro Δ p g c
    obtain ⟨j,hj⟩ := avail Δ
    obtain ⟨_,_,_,w⟩ := Insertion.weakening ⟨g.1,c⟩
      (extend (A := (tr A).neg) g.1 hj) (fun _ h => List.mem_cons_of_mem _ h) 0
    exact ⟨_,.raa hk hj (.app w (.hyp (i := j) (by simp [Formula.neg,tr])))⟩
  | refl h t => exact reflD Set.subset_union_right _
  | @replace Γ x B t p u w h _ _ i j =>
    rw [tr] at i
    rw [trInst] at j ⊢
    exact replaceD Set.subset_union_right _ _ i j
  | alpha _ he i =>
    apply alphaD i
    unfold Formula.Alpha at *
    rw [← trCode,← trCode,he]

theorem translate : Expected.translate.{u,v} := by
  rintro L k S A ⟨Γ,g,⟨⟨p,d,c⟩⟩⟩
  apply mono (translateChecks c)
  rintro X (⟨z,hz,rfl⟩|b)
  · exact .inl ⟨_,g z hz,rfl⟩
  exact .inr b

end PC2D1.FND04.EqualityAxioms

