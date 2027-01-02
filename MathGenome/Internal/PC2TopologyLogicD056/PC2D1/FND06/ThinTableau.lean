import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinTableau
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Bernstein
import Batteries.Tactic.OpenPrivate

/-!
The diagonal of W codes the counterexample y. Above the diagonal, (i,j)
records a bound j on existential witnesses for assignments with names below i.
Enough gives this condition recursively for all subformulas. Internal finite
collection and separation construct all the marks at once.

Play tracks the bound on the names already chosen using Carry. A positive
existential needs a visible mark, and its witness must lie below every marked
bound whose code is below n. A negative existential checks all names below n.
Thus one mark fixes a finite set of candidates at every sufficiently late
stage. The proof of sound collects their failure stages using definability
of the compiled test, even when the set is externally infinite.
-/

namespace PC2D1.FND06.ThinTableau
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Omega Codes.Grid
open PC2D1.FND06.Constructible CountableLevels Bernstein Bernstein.Trees ThinArithmetic
open private naturalFacts noLoop comparable voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
universe u
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
variable {N : M → M → Prop} {R : Reader} {G : GridReader}
variable {α : Type}
set_option maxHeartbeats 1000000

theorem param (E : M → M → Prop) (i : α) (x : M) :
    Reflection.D E (fun s => E (s i) x) :=
  (Reflection.D.mem E true false).sub fun b => if b then .inl i else .inr x

theorem nameD (L : ThinArithmetic.Names E o N R) (i j : α) :
    Reflection.D E (fun s => N (s i) (s j)) :=
  L.defn.sub fun b => .inl (if b then i else j)

local macro "showDef" : tactic => `(tactic|
  (repeat' first
    | with_reducible apply Reflection.D.and
    | with_reducible apply Reflection.D.ex
    | with_reducible apply Reflection.D.all
    | with_reducible apply Reflection.D.neg
    | with_reducible apply Reflection.D.imp
    | with_reducible apply Reflection.D.mem
    | with_reducible apply eqD
    | with_reducible apply graphOnD
    | with_reducible apply Reflection.graphD
    | with_reducible apply inclD
    | with_reducible apply pairD
    | with_reducible apply param
    | dsimp only [Function.comp_apply]))

theorem finiteBound (H : modelsZF E) (ho : leastInductive E o) (Q : M → M → Prop)
    (d : Reflection.D E (fun s : Bool → M => Q (s true) (s false)))
    (mono : ∀ i b c, E b o → E c o → setIncl E b c → Q i b → Q i c)
    (tot : ∀ i, E i o → ∃ b, E b o ∧ Q i b) :
    ∀ n, E n o → ∃ b, E b o ∧ ∀ i, E i n → Q i b := by
  apply natInd H ho
  · apply Reflection.D.ex
    apply Reflection.D.and (param E none o)
    apply Reflection.D.all
    apply Reflection.D.imp (Reflection.D.mem E none (some (some ())))
    exact d.sub fun j => if j then .inl none else .inl (some none)
  · intro n vn
    obtain ⟨z,hz,_⟩ := ho.1.1
    exact ⟨z,hz,fun i hi => (vn i hi).elim⟩
  intro i j hi ij ih
  obtain ⟨a,ha,u⟩ := ih
  obtain ⟨b,hb,v⟩ := tot i hi
  obtain ⟨c,hc,ac,bc⟩ := commonNat H ho ha hb
  refine ⟨c,hc,?_⟩
  intro k hk
  rcases (ij k).mp hk with l|rfl
  · exact mono k a c ha hc ac (u k l)
  exact mono k b c hb hc ((naturalFacts H ho c hc).2.1 b bc) v

theorem hfD (E : M → M → Prop) (o x : α) : Reflection.D E (fun s => HF E (s o) (s x)) := by
  unfold HF injectsInto
  showDef

abbrev Oracle (M : Type u) := Fin 7 → M → M → Prop
def Regular (E : M → M → Prop) (V : Oracle M) :=
  ∀ l, Reflection.D E (fun s : Bool → M => V l (s true) (s false))

theorem reg (E : M → M → Prop) (r x d f g a y : M) :
    Regular E (Test.oracles E r x d f g a y) := by
  intro l
  fin_cases l
  · exact param E true r
  · exact param E true x
  · exact graphDef E d true false
  · exact graphDef E f true false
  · exact graphDef E g true false
  · exact graphDef E a true false
  · exact param E true y

variable {V : Oracle M}
theorem truthD (D : Regular E V) (o : M) (t : Test) (v : ℕ → α) :
    Reflection.D E (fun s => Test.holds E o V (s ∘ v) t) := by
  induction t generalizing α with
  | eq i j => exact eqD E (v i) (v j)
  | mem i j => exact Reflection.D.mem E (v i) (v j)
  | neg _ ih => exact (ih v).neg
  | conj _ _ ih jh => exact (ih v).and (jh v)
  | bit l i j =>
    exact (param E (v i) o).and ((param E (v j) o).and
      ((D l).sub fun b => .inl (if b then v i else v j)))
  | ex t ih =>
    simp only [Test.holds]
    apply Reflection.D.ex
    apply Reflection.D.and ((hfD E true false).sub fun b => if b then .inr o else .inl none)
    apply (ih (fun i => Nat.casesOn i none (some ∘ v))).cong
    intro s
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> rfl

open Test in
def Enough (E : M → M → Prop) (o : M) (N : M → M → Prop) (V : Oracle M)
    (i j : M) (v : ℕ → M) : Test → Prop
  | .neg t => Enough E o N V i j v t
  | .conj t p => Enough E o N V i j v t ∧ Enough E o N V i j v p
  | .ex t =>
    (holds E o V v (.ex t) → ∃ k, E k j ∧ ∃ x, N k x ∧ holds E o V (push v x) t) ∧
    ∀ k, E k i → ∀ x, N k x → Enough E o N V i j (push v x) t
  | _ => True

omit [Nonempty M] in
theorem pushComp (s : Option α → M) (v : ℕ → α) :
    s ∘ Test.push (some ∘ v) none = Test.push ((s ∘ some) ∘ v) (s none) := by
  funext j
  cases j <;> rfl

theorem trivD (E : M → M → Prop) (i : α) : Reflection.D E (fun _ : α → M => True) :=
  (eqD E i i).cong fun _ => by simp

theorem enoughD (L : ThinArithmetic.Names E o N R) (D : Regular E V)
    (t : Test) (i j : α) (v : ℕ → α) :
    Reflection.D E (fun s => Enough E o N V (s i) (s j) (s ∘ v) t) := by
  induction t generalizing α with
  | neg t ih => exact ih i j v
  | conj t p ih jh => exact (ih i j v).and (jh i j v)
  | ex t ih =>
    simp only [Enough]
    apply Reflection.D.and
    · apply Reflection.D.imp (truthD D o (.ex t) v)
      apply Reflection.D.ex
      apply Reflection.D.and (Reflection.D.mem E none (some j))
      apply Reflection.D.ex
      apply Reflection.D.and (nameD L (some none) none)
      apply (truthD D o t (Test.push (some ∘ (some ∘ v)) none)).cong
      intro s
      rw [pushComp]
      rfl
    apply Reflection.D.all
    apply Reflection.D.imp (Reflection.D.mem E none (some i))
    apply Reflection.D.all
    apply Reflection.D.imp (nameD L (some none) none)
    apply (ih (some (some i)) (some (some j)) (Test.push (some ∘ (some ∘ v)) none)).cong
    intro s
    rw [pushComp]
    rfl
  | _ => exact trivD E i

omit [Nonempty M] in
theorem enoughMono {i j b : M} (le : setIncl E j b) (v : ℕ → M) (t : Test)
    (h : Enough E o N V i j v t) : Enough E o N V i b v t := by
  induction t generalizing v with
  | neg t ih => exact ih v h
  | conj t p ih jh => exact ⟨ih v h.1,jh v h.2⟩
  | ex t ih =>
    refine ⟨fun a => ?_,fun k l x r => ih _ (h.2 k l x r)⟩
    obtain ⟨k,hk,p⟩ := h.1 a
    exact ⟨k,le k hk,p⟩
  | _ => trivial


theorem boundNames (H : modelsZF E) (ho : leastInductive E o)
    (L : ThinArithmetic.Names E o N R) (P : M → M → M → Prop)
    (d : Reflection.D E (fun s : Option Bool → M => P (s (some true)) (s none) (s (some false))))
    (mono : ∀ k x b c, E b o → E c o → setIncl E b c → P k x b → P k x c)
    (tot : ∀ k x, N k x → ∃ b, E b o ∧ P k x b) :
    ∀ i, E i o → ∃ b, E b o ∧ ∀ k, E k i → ∀ x, N k x → P k x b := by
  apply finiteBound H ho (fun k b => ∀ x, N k x → P k x b)
  · exact Reflection.D.all ((nameD L (some true) none).imp d)
  · exact fun k b c hb hc le q x p => mono k x b c hb hc le (q x p)
  intro k hk
  by_cases h : ∃ x, N k x
  · obtain ⟨x,hx⟩ := h
    obtain ⟨b,hb,p⟩ := tot k x hx
    exact ⟨b,hb,fun y hy => L.unique k x y hx hy ▸ p⟩
  exact ⟨k,hk,fun x hx => (h ⟨x,hx⟩).elim⟩

theorem enoughExists (H : modelsZF E) (ho : leastInductive E o)
    (L : ThinArithmetic.Names E o N R) (D : Regular E V)
    {i : M} (hi : E i o) (v : ℕ → M) (t : Test) :
    ∃ j, E j o ∧ Enough E o N V i j v t := by
  induction t generalizing v with
  | neg t ih => exact ih v
  | conj t p ih jh =>
    obtain ⟨a,ha,u⟩ := ih v
    obtain ⟨b,hb,w⟩ := jh v
    obtain ⟨c,hc,ac,bc⟩ := commonNat H ho ha hb
    exact ⟨c,hc,enoughMono ac v t u,enoughMono ((naturalFacts H ho c hc).2.1 b bc) v p w⟩
  | ex t ih =>
    have d : Reflection.D E (fun s : Option Bool → M =>
        Enough E o N V i (s (some false)) (Test.push v (s none)) t) := by
      apply ((enoughD L D t (Sum.inl true) (Sum.inl false) (Test.push (Sum.inr ∘ Nat.succ) (.inr 0))).sub
        (fun p : Bool ⊕ ℕ => match p with
          | .inl true => .inr i
          | .inl false => .inl (some false)
          | .inr 0 => .inl none
          | .inr (n+1) => .inr (v n))).cong
      intro s
      apply iff_of_eq
      congr 1
      funext n
      cases n <;> rfl
    obtain ⟨a,ha,u⟩ := boundNames H ho L (fun _ x j => Enough E o N V i j (Test.push v x) t)
      d (fun _ _ _ _ _ _ le => enoughMono le _ _) (fun _ x _ => ih _) i hi
    by_cases p : Test.holds E o V v (.ex t)
    · obtain ⟨x,hx,q⟩ := p
      obtain ⟨k,hk⟩ := L.total x hx
      obtain ⟨b,hb,ab,kb⟩ := commonNat H ho ha (L.valid _ _ hk).1
      exact ⟨b,hb,fun _ => ⟨k,kb,x,hk,q⟩,fun l hl z hz => enoughMono ab _ _ (u l hl z hz)⟩
    exact ⟨a,ha,fun q => (p q).elim,u⟩
  | _ => exact ⟨i,hi,True.intro⟩


open Test
variable {F W n h i j k l b : M}

def Carry (E : M → M → Prop) (o i k b : M) :=
  ∀ z, E z o → (E z b ↔ E z i ∨ E z k ∨ z = k)

theorem carryExists (H : modelsZF E) (ho : leastInductive E o)
    (hi : E i o) (hk : E k o) : ∃ b, E b o ∧ Carry E o i k b := by
  obtain ⟨s,hs,p⟩ := ho.1.2 k hk
  rcases comparable H ho i hi s hs with a|a|a
  · exact ⟨i,hi,fun z _ => or_iff_left_of_imp (fun q => (naturalFacts H ho i hi).2.1 s a z
      ((p z).mpr q)) |>.symm⟩
  · subst s
    exact ⟨i,hi,fun z _ => (or_iff_left_of_imp (p z).mpr).symm⟩
  exact ⟨s,hs,fun z _ => (p z).trans (or_iff_right_of_imp
    (fun q => (p z).mp ((naturalFacts H ho s hs).2.1 i a z q))).symm⟩

theorem carryUnique (H : modelsZF E) (ho : leastInductive E o)
    (hb : E b o) (hj : E j o) (p : Carry E o i k b) (q : Carry E o i k j) : b = j := by
  rcases comparable H ho j hj b hb with a|a|a
  · exact (noLoop H b ((p b hb).mpr ((q b hb).mp a))).elim
  · exact a
  exact (noLoop H j ((q j hj).mpr ((p j hj).mp a))).elim

def Mark (E : M → M → Prop) (o F W i j l : M) :=
  E j o ∧ E i j ∧ E l o ∧ E l W ∧ Entry E F l i j

def Limit (E : M → M → Prop) (o F W n h i k : M) :=
  (∃ j l, Mark E o F W i j l ∧ E l h) ∧
  ∀ j l, Mark E o F W i j l → E l n → E k j

def Signed (p : Bool) (P : Prop) := if p then P else ¬ P
def Join (p : Bool) (P Q : Prop) := if p then P ∧ Q else P ∨ Q
def Atom (E : M → M → Prop) (o F W : M) (V : Oracle M) (h : M)
    (p : Bool) (a : Fin 7) (x y : M) :=
  (¬ (E x o ∧ E y o) ∧ Signed p False) ∨
  (E x o ∧ E y o ∧
   (if a = 6 then ∃ z, E z o ∧ Entry E F z x x ∧ E z h ∧ Signed p (E z W)
    else E x h ∧ E y h ∧ Signed p (V a x y)))

def StepAt (E : M → M → Prop) (o : M) (N : M → M → Prop) (i k : M)
    (P : M → M → Prop) :=
  ∃ x, N k x ∧ ∃ b, E b o ∧ Carry E o i k b ∧ P x b

def Play (E : M → M → Prop) (o F : M) (N : M → M → Prop) (V : Oracle M)
    (W n h i : M) (v : ℕ → M) (p : Bool) : Test → Prop
  | .eq a b => Signed p (v a = v b)
  | .mem a b => Signed p (E (v a) (v b))
  | .bit a x y => Atom E o F W V h p a (v x) (v y)
  | .neg t => Play E o F N V W n h i v (!p) t
  | .conj t q => Join p (Play E o F N V W n h i v p t) (Play E o F N V W n h i v p q)
  | .ex t =>
    if p then ∃ k, E k o ∧ Limit E o F W n h i k ∧
      StepAt E o N i k (fun x b => Play E o F N V W n h b (push v x) true t)
    else ∀ k, E k o → E k n → ∀ x, N k x →
      ∃ b, E b o ∧ Carry E o i k b ∧ Play E o F N V W n h b (push v x) false t

def Agree (E : M → M → Prop) (h : M) (V U : Oracle M) :=
  ∀ a, a ≠ 6 → ∀ x y, E x h → E y h → (V a x y ↔ U a x y)

omit [Nonempty M] in
theorem playMono {m s Z : M} {U : Oracle M}
    (mn : setIncl E m n) (nh : setIncl E n h) (hs : setIncl E h s)
    (wz : Nearby E W Z h) (vu : Agree E h V U)
    (t : Test) (i : M) (v : ℕ → M) (p : Bool)
    (r : Play E o F N V W n h i v p t) : Play E o F N U Z m s i v p t := by
  induction t generalizing i v p with
  | eq | mem => exact r
  | neg t ih => exact ih i v _ r
  | conj t q ih jh =>
    cases p
    · exact Or.imp (ih i v false) (jh i v false) r
    exact ⟨ih i v true r.1,jh i v true r.2⟩
  | bit a x y =>
    simp only [Play,Atom] at r ⊢
    rcases r with r|⟨hx,hy,r⟩
    · exact .inl r
    refine .inr ⟨hx,hy,?_⟩
    by_cases ne : a = 6 <;> simp only [ne, ↓reduceIte] at r ⊢
    · obtain ⟨z,hz,e,l,q⟩ := r
      exact ⟨z,hz,e,hs z l,by rwa [← wz z l]⟩
    · exact ⟨hs _ r.1,hs _ r.2.1,by rw [← vu a ne _ _ r.1 r.2.1]; exact r.2.2⟩
  | ex t ih =>
    cases p
    · intro k hk l x hx
      obtain ⟨b,hb,c,r⟩ := r k hk (mn k l) x hx
      exact ⟨b,hb,c,ih _ _ _ r⟩
    obtain ⟨k,hk,⟨⟨j,l,⟨hj,e,hl,w,g⟩,lh⟩,q⟩,x,hx,b,hb,c,r⟩ := r
    refine ⟨k,hk,⟨⟨j,l,⟨hj,e,hl,(wz l lh).mp w,g⟩,hs l lh⟩,?_⟩,x,hx,b,hb,c,ih _ _ _ r⟩
    rintro a d ⟨ha,ia,hd,wd,gd⟩ dm
    exact q a d ⟨ha,ia,hd,(wz d (nh d (mn d dm))).mpr wd,gd⟩ (mn d dm)


def eitherT (a b : Test) := implies (.neg a) b
def signT (p : Bool) (t : Test) := if p then t else t.neg
def joinT (p : Bool) (t q : Test) := if p then t.conj q else eitherT t q

variable {s : ℕ → M} {w : ℕ}
omit [Nonempty M] in
theorem eitherI (a b : Test) : holds E o V s (eitherT a b) ↔ holds E o V s a ∨ holds E o V s b := by
  rw [eitherT,holds_imp,holds]
  tauto

omit [Nonempty M] in
theorem signI (p : Bool) (t : Test) : holds E o V s (signT p t) ↔ Signed p (holds E o V s t) := by
  cases p <;> rfl

def carryT (w i k b : ℕ) :=
  allNat w (iffTest (.mem 0 (b+1))
    (eitherT (.mem 0 (i+1)) (eitherT (.mem 0 (k+1)) (.eq 0 (k+1)))))

variable (H : modelsZF E) (ho : leastInductive E o)
include H ho

theorem carryI (hw : s w = o) (i k b : ℕ) :
    holds E o V s (carryT w i k b) ↔ Carry E o (s i) (s k) (s b) := by
  rw [carryT,holds_allNat H ho hw]
  simp only [holds_iff,eitherI,holds]
  rfl

def markT (G : GridReader) (w u i j l : ℕ) : Test :=
  .conj (.mem i j) (.conj (.mem l u) (G w i j l))

def limitT (G : GridReader) (w u n h i k : ℕ) : Test :=
  .conj (someNat w (someNat (w+1) (.conj (markT G (w+2) (u+2) (i+2) 1 0) (.mem 0 (h+2)))))
    (allNat w (allNat (w+1) (implies (markT G (w+2) (u+2) (i+2) 1 0)
      (implies (.mem 0 (n+2)) (.mem (k+2) 1)))))

theorem limitI (grid : ReadsGrid E o F G) (hw : s w = o) (u n h i k : ℕ) (hi : E (s i) o) :
    holds E o V s (limitT G w u n h i k) ↔ Limit E o F (s u) (s n) (s h) (s i) (s k) := by
  have mark (j l : M) (hj : E j o) (hl : E l o) :
      holds E o V (push (push s j) l) (markT G (w+2) (u+2) (i+2) 1 0) ↔
        Mark E o F (s u) (s i) j l := by
    rw [markT,holds,holds,holds,holds]
    rw [grid V (push (push s j) l) (w+2) (i+2) 1 0 hw hi hj hl]
    change E (s i) j ∧ E l (s u) ∧ Entry E F l (s i) j ↔ _
    unfold Mark
    tauto
  rw [limitT,holds,holds_someNat H ho hw,holds_allNat H ho hw]
  constructor
  · rintro ⟨⟨j,hj,r⟩,q⟩
    rw [holds_someNat H ho (show push s j (w+1) = o from hw)] at r
    obtain ⟨l,hl,r⟩ := r
    rw [holds,mark j l hj hl] at r
    refine ⟨⟨j,l,r⟩,?_⟩
    intro a b m
    specialize q a m.1
    rw [holds_allNat H ho (show push s a (w+1) = o from hw)] at q
    specialize q b m.2.2.1
    rw [holds_imp,mark a b m.1 m.2.2.1,holds_imp] at q
    exact q m
  · rintro ⟨⟨j,l,m,r⟩,q⟩
    refine ⟨⟨j,m.1,?_⟩,?_⟩
    · rw [holds_someNat H ho (show push s j (w+1) = o from hw)]
      refine ⟨l,m.2.2.1,?_⟩
      rw [holds,mark j l m.1 m.2.2.1]
      exact ⟨m,r⟩
    intro a ha
    rw [holds_allNat H ho (show push s a (w+1) = o from hw)]
    intro b hb
    rw [holds_imp,mark a b ha hb,holds_imp]
    exact q a b

def atomT (G : GridReader) (w u h : ℕ) (p : Bool) (a : Fin 7) (x y : ℕ) : Test :=
  let guard := Test.conj (.mem x w) (.mem y w)
  eitherT (.conj (.neg guard) (signT p (.neg (.eq w w))))
    (.conj guard (if a = 6 then someNat w
      (.conj (G (w+1) (x+1) (x+1) 0) (.conj (.mem 0 (h+1)) (signT p (.mem 0 (u+1)))))
      else .conj (.mem x h) (.conj (.mem y h) (signT p (.bit a x y)))))

theorem atomI (grid : ReadsGrid E o F G) (hw : s w = o) (u h : ℕ) (p : Bool) (a : Fin 7) (x y : ℕ) :
    holds E o V s (atomT G w u h p a x y) ↔ Atom E o F (s u) V (s h) p a (s x) (s y) := by
  simp only [atomT,Atom,eitherI,holds,signI,hw,eq_self,not_true_eq_false]
  apply or_congr Iff.rfl
  rw [← and_assoc]
  apply and_congr_right
  intro g
  split
  · rw [holds_someNat H ho hw]
    apply exists_congr
    intro z
    apply and_congr_right
    intro hz
    rw [holds,grid V (push s z) (w+1) (x+1) (x+1) 0 hw g.1 g.1 hz,holds,signI]
    rfl
  simp only [holds,signI,g.1,g.2,true_and]


def allHF (p : Test) := Test.neg (.ex (.neg p))

omit H ho [Nonempty M] in
theorem allI (t : Test) :
    holds E o V s (allHF t) ↔ ∀ x, HF E o x → holds E o V (push s x) t := by
  simp only [allHF,holds,not_exists,not_and,Classical.not_not]
  rfl

def extend (w i : ℕ) (t : Test) :=
  someNat (w+2) (.conj (carryT (w+3) (i+3) 2 0) t)

def quant (G : GridReader) (R : Reader) (w u n h i : ℕ) (p : Bool) (t : Test) :=
  if p then someNat w (.conj (limitT G (w+1) (u+1) (n+1) (h+1) (i+1) 0)
    (.ex (.conj (R (w+2) 1 0) (extend w i t))))
  else allNat w (implies (.mem 0 (n+1)) (allHF (implies (R (w+2) 1 0) (extend w i t))))

def shift (v : ℕ → ℕ) := push (fun j => v j + 3) 1
def compile (G : GridReader) (R : Reader) (w u n h i : ℕ) (v : ℕ → ℕ) (p : Bool) : Test → Test
  | .eq a b => signT p (.eq (v a) (v b))
  | .mem a b => signT p (.mem (v a) (v b))
  | .bit a x y => atomT G w u h p a (v x) (v y)
  | .neg t => compile G R w u n h i v (!p) t
  | .conj t q => joinT p (compile G R w u n h i v p t) (compile G R w u n h i v p q)
  | .ex t => quant G R w u n h i p
      (compile G R (w+3) (u+3) (n+3) (h+3) 0 (shift v) p t)

theorem compileI (grid : ReadsGrid E o F G) (L : ThinArithmetic.Names E o N R)
    (t : Test) (hw : s w = o) (u n h i : ℕ) (hi : E (s i) o) (v : ℕ → ℕ) (p : Bool) :
    holds E o V s (compile G R w u n h i v p t) ↔
    Play E o F N V (s u) (s n) (s h) (s i) (s ∘ v) p t := by
  induction t generalizing s w u n h i v p with
  | eq a b | mem a b => rw [compile,signI]; rfl
  | bit a x y => exact atomI H ho grid hw u h p a (v x) (v y)
  | neg t ih => exact ih hw u n h i hi v _
  | conj t q ih jh =>
    cases p <;> simp only [compile,Play,joinT,Join,Bool.false_eq_true,↓reduceIte,
      holds,eitherI,ih hw u n h i hi v,jh hw u n h i hi v]
  | ex t ih =>
    let body := compile G R (w+3) (u+3) (n+3) (h+3) 0 (shift v) p t
    have ext (k x : M) :
        holds E o V (push (push s k) x) (extend w i body) ↔
        ∃ b, E b o ∧ Carry E o (s i) k b ∧
          Play E o F N V (s u) (s n) (s h) b (push (s ∘ v) x) p t := by
      rw [extend,holds_someNat H ho (show push (push s k) x (w+2) = o from hw)]
      apply exists_congr
      intro b
      apply and_congr_right
      intro hb
      let a := push (push (push s k) x) b
      have e : a ∘ shift v = push (s ∘ v) x := by funext j; cases j <;> rfl
      change holds E o V a _ ↔ _
      unfold body
      rw [holds,carryI H ho (show a (w+3) = o from hw),
        ih (show a (w+3) = o from hw) (u+3) (n+3) (h+3) 0 hb (shift v) p,e]
      rfl
    rw [compile]
    change holds E o V s (quant G R w u n h i p body) ↔ _
    cases p
    · rw [quant,ite_eq_right (by decide),holds_allNat H ho hw,Play,ite_eq_right (by decide)]
      apply forall_congr'
      intro k
      apply forall_congr'
      intro hk
      rw [holds_imp,allI]
      apply forall_congr'
      intro _
      apply forall_congr'
      intro x
      constructor
      · intro q hx
        have hf := (L.valid k x hx).2
        specialize q hf
        rw [holds_imp,L.reads V (push (push s k) x) (w+2) 1 0 hw hk hf,ext k x] at q
        exact q hx
      intro q hf
      rw [holds_imp,L.reads V (push (push s k) x) (w+2) 1 0 hw hk hf,ext k x]
      exact q
    rw [quant,ite_eq_left rfl,holds_someNat H ho hw,Play,ite_eq_left rfl]
    apply exists_congr
    intro k
    apply and_congr_right
    intro hk
    rw [holds,limitI H ho grid (show push s k (w+1) = o from hw) (u+1) (n+1) (h+1) (i+1) 0 hi,holds]
    apply and_congr Iff.rfl
    unfold StepAt
    apply exists_congr
    intro x
    constructor
    · rintro ⟨hf,q⟩
      change holds E o V (push (push s k) x) _ at q
      rw [holds,L.reads V (push (push s k) x) (w+2) 1 0 hw hk hf,ext k x] at q
      exact q
    intro q
    have hf := (L.valid k x q.1).2
    refine ⟨hf,?_⟩
    change holds E o V (push (push s k) x) _
    rw [holds,L.reads V (push (push s k) x) (w+2) 1 0 hw hk hf,ext k x]
    exact q


/-- One instance of a quantified test, including the update of the name bound. -/
def Trial (E : M → M → Prop) (o F : M) (N : M → M → Prop) (V : Oracle M)
    (W i : M) (v : ℕ → M) (p : Bool) (t : Test) (k x n h : M) :=
  ∃ b, E b o ∧ Carry E o i k b ∧ Play E o F N V W n h b (push v x) p t

variable (grid : ReadsGrid E o F G) (L : ThinArithmetic.Names E o N R)
  (D : Regular E V)
include grid L D

theorem trialD (W : M) (_hi : E i o) (v : ℕ → M) (p : Bool) (t : Test)
    (k x : α) (n h : α ⊕ M) :
    Reflection.D E (fun s => Trial E o F N V W i v p t (s k) (s x)
      (Sum.elim s id n) (Sum.elim s id h)) := by
  let r : ℕ → α ⊕ M := push (push (push (push (push (push (push
    (Sum.inr ∘ v) (.inr i)) h) n) (.inr W)) (.inr o)) (.inl k)) (.inl x)
  let a := push (fun j => j+8) 1
  let body := compile G R 3 4 5 6 0 a p t
  apply ((truthD D o (extend 0 4 body) id).sub r).cong
  intro s
  let z := Sum.elim s id ∘ r
  change holds E o V z (extend 0 4 body) ↔ _
  rw [extend,holds_someNat H ho (show z 2 = o from rfl)]
  apply exists_congr
  intro b
  apply and_congr_right
  intro hb
  have eq : push z b ∘ a = push v (s x) := by funext j; cases j <;> rfl
  unfold body
  rw [holds,carryI H ho (show push z b 3 = o from rfl),
    compileI H ho grid L t (show push z b 3 = o from rfl) 4 5 6 0 hb a p,eq]
  rfl

omit grid L D H ho [Nonempty M] in
theorem shrink {m : M} (le : setIncl E m n) (nh : setIncl E n h)
    {v : ℕ → M} {p : Bool} {t : Test}
    (q : Play E o F N V W n h i v p t) : Play E o F N V W m h i v p t :=
  playMono le nh (fun _ => id) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl) _ _ _ _ q

omit grid L D H ho [Nonempty M] in
theorem grow {s : M} (nh : setIncl E n h) (le : setIncl E h s)
    {v : ℕ → M} {p : Bool} {t : Test}
    (q : Play E o F N V W n h i v p t) : Play E o F N V W n s i v p t :=
  playMono (fun _ => id) nh le (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl) _ _ _ _ q

def Pass (E : M → M → Prop) (o n : M) (P : M → Prop) :=
  ∃ h, E h o ∧ setIncl E n h ∧ P h

def Fail (E : M → M → Prop) (o : M) (P : M → M → Prop) :=
  ∃ n, E n o ∧ ¬ Pass E o n (P n)

theorem collectPass (W : M) (hi : E i o) (v : ℕ → M) (p : Bool) (t : Test)
    (hn : E n o)
    (q : ∀ k x, N k x → Pass E o n (Trial E o F N V W i v p t k x n)) :
    Pass E o n (fun h => ∀ k, E k n → ∀ x, N k x → Trial E o F N V W i v p t k x n h) := by
  let P := fun k x h => setIncl E n h ∧ Trial E o F N V W i v p t k x n h
  have d : Reflection.D E (fun s : Option Bool → M => P (s (some true)) (s none) (s (some false))) :=
    ((inclD E true false).sub (fun b => if b then .inr n else .inl (some false))).and
      (trialD H ho grid L D W hi v p t (some true) none (.inr n) (.inl (some false)))
  have mono : ∀ k x b c, E b o → E c o → setIncl E b c → P k x b → P k x c := by
    rintro k x b c _ _ le ⟨nb,a,ha,u,r⟩
    exact ⟨fun z m => le _ (nb z m),a,ha,u,grow nb le r⟩
  obtain ⟨h,hh,r⟩ := boundNames H ho L P d mono q n hn
  obtain ⟨s,hs,hs',ns⟩ := commonNat H ho hh hn
  exact ⟨s,hs,(naturalFacts H ho s hs).2.1 n ns,
    fun k kn x hx => (mono k x h s hh hs hs' (r k kn x hx)).2⟩

theorem collectFail (W : M) (hi : E i o) (v : ℕ → M) (p : Bool) (t : Test)
    (hj : E j o)
    (q : ∀ k x, N k x → Fail E o (Trial E o F N V W i v p t k x)) :
    ∃ n, E n o ∧ ∀ k, E k j → ∀ x, N k x → ¬ Pass E o n (Trial E o F N V W i v p t k x n) := by
  apply boundNames H ho L (fun k x n => ¬ Pass E o n (Trial E o F N V W i v p t k x n)) _ _ q j hj
  · unfold Pass
    apply Reflection.D.neg
    apply Reflection.D.ex
    apply Reflection.D.and (param E none o)
    apply Reflection.D.and (inclD E (some (some false)) none)
    exact trialD H ho grid L D W hi v p t (some (some true)) (some none)
      (.inl (some (some false))) (.inl none)
  rintro k x b c _ _ le r ⟨h,hh,ch,a,ha,u,z⟩
  exact r ⟨h,hh,fun z l => ch _ (le z l),a,ha,u,shrink le ch z⟩


omit grid L D H ho

structure Coding (E : M → M → Prop) (o F : M) : Prop where
  total : ∀ i j, E i o → E j o → ∃ l, E l o ∧ Entry E F l i j
  unique : ∀ l i j a b, E l o → E i o → E j o → E a o → E b o →
    Entry E F l i j → Entry E F l a b → i = a ∧ j = b
  single : ∀ i j l k, E i o → E j o → E l o → E k o →
    Entry E F l i j → Entry E F k i j → l = k

theorem coding {B : Base E o} (U : Enumeration B) : Coding E o U.f := by
  have read (n i j : Codes.Num E o) : Entry E U.f n.val i.val j.val ↔ U.atN n = (i,j) := by
    constructor
    · rintro ⟨a,p,q⟩
      have e := (pairExists E B.Z _ _).unique q (B.kp_spec i j)
      exact U.equalAt n i j (e ▸ p)
    intro h
    have p := U.val n
    rw [h] at p
    exact ⟨_,p,B.kp_spec i j⟩
  constructor
  · intro i j hi hj
    obtain ⟨n,e⟩ := U.onto (⟨i,hi⟩,⟨j,hj⟩)
    exact ⟨n.val,n.property,(read n ⟨i,hi⟩ ⟨j,hj⟩).mpr e⟩
  · intro l i j a b hl hi hj ha hb p q
    have e := ((read ⟨l,hl⟩ ⟨i,hi⟩ ⟨j,hj⟩).mp p).symm.trans
      ((read ⟨l,hl⟩ ⟨a,ha⟩ ⟨b,hb⟩).mp q)
    exact ⟨congrArg Subtype.val (congrArg Prod.fst e),congrArg Subtype.val (congrArg Prod.snd e)⟩
  intro i j l k hi hj hl hk p q
  exact congrArg Subtype.val (U.inj (((read ⟨l,hl⟩ ⟨i,hi⟩ ⟨j,hj⟩).mp p).trans
    ((read ⟨k,hk⟩ ⟨i,hi⟩ ⟨j,hj⟩).mp q).symm))

theorem entryD (E : M → M → Prop) (f : M) (n i j : α) :
    Reflection.D E (fun s => Entry E f (s n) (s i) (s j)) := by
  unfold Entry
  apply Reflection.D.ex
  exact (graphDef E f (some n) none).and (pairD E (some i) (some j) none)

def Diagonal (E : M → M → Prop) (o F W : M) (V : Oracle M) :=
  ∀ x y l, E x o → E l o → Entry E F l x x → (E l W ↔ V 6 x y)

/-- Every marked bound covering the current assignment suffices for this subtree. -/
def Safe (E : M → M → Prop) (o F : M) (N : M → M → Prop) (V : Oracle M)
    (W i : M) (v : ℕ → M) (t : Test) :=
  ∀ b j l, setIncl E i b → Mark E o F W b j l → E b o → Enough E o N V b j v t

variable (C : Coding E o F)
include C H
theorem decode (W : M) (r x d f g a : M) :
    ∃ y, setIncl E y o ∧ Diagonal E o F W (oracles E r x d f g a y) := by
  obtain ⟨y,e⟩ := separate H o (fun i => ∃ l, E l o ∧ E l W ∧ Entry E F l i i) (by
    apply Reflection.D.ex
    exact (param E none o).and ((param E none W).and (entryD E F none (some ()) (some ()))))
  refine ⟨y,fun z hz => ((e z).mp hz).1,?_⟩
  intro i j l hi hl p
  change E l W ↔ E i y
  rw [e]
  refine ⟨fun h => ⟨hi,l,hl,h,p⟩,?_⟩
  rintro ⟨_,k,hk,q,u⟩
  exact C.single i i k l hi hi hk hl u p ▸ q

include ho L D
theorem encode (last : ∀ x y, V 6 x x ↔ V 6 x y) (t : Test) :
    ∃ W, setIncl E W o ∧ Diagonal E o F W V ∧
      (∀ i, E i o → ∃ j l, Mark E o F W i j l) ∧
      ∀ i, Safe E o F N V W i (fun _ => o) t := by
  let P := fun i j => (i = j ∧ V 6 i i) ∨ (E i j ∧ Enough E o N V i j (fun _ => o) t)
  let Q := fun l => ∃ i j, E i o ∧ E j o ∧ Entry E F l i j ∧ P i j
  have dq : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q P
    apply Reflection.D.ex
    apply Reflection.D.ex
    apply Reflection.D.and (param E (some none) o)
    apply Reflection.D.and (param E none o)
    apply Reflection.D.and (entryD E F (some (some ())) (some none) none)
    apply orD
    · exact (eqD E (some none) none).and ((D 6).sub fun _ => .inl (some none))
    apply Reflection.D.and (Reflection.D.mem E (some none) none)
    exact (enoughD L D t (some true) (some false) (fun _ => none)).sub
      (fun b => match b with
        | some true => .inl (some none)
        | some false => .inl none
        | none => .inr o)
  obtain ⟨W,e⟩ := separate H o Q dq
  have read (i j l : M) (hi : E i o) (hj : E j o) (hl : E l o) (p : Entry E F l i j) :
      E l W ↔ P i j := by
    rw [e]
    refine ⟨?_,fun h => ⟨hl,i,j,hi,hj,p,h⟩⟩
    rintro ⟨_,a,b,ha,hb,u,q⟩
    obtain ⟨rfl,rfl⟩ := C.unique l i j a b hl hi hj ha hb p u
    exact q
  refine ⟨W,fun z hz => ((e z).mp hz).1,?_,?_,?_⟩
  · intro x y l hx hl p
    rw [read _ _ _ hx hx hl p]
    simp only [P,noLoop H x,false_and,or_false,true_and]
    exact last x y
  · intro i hi
    obtain ⟨a,ha,p⟩ := enoughExists H ho L D hi (fun _ => o) t
    obtain ⟨j,hj,aj,ij⟩ := commonNat H ho ha hi
    obtain ⟨l,hl,q⟩ := C.total i j hi hj
    exact ⟨j,l,hj,ij,hl,(read i j l hi hj hl q).mpr (.inr ⟨ij,enoughMono aj _ _ p⟩),q⟩
  rintro i b j l _ ⟨hj,bj,hl,w,q⟩ hb
  rcases (read b j l hb hj hl q).mp w with ⟨rfl,_⟩|⟨_,r⟩
  · exact (noLoop H b bj).elim
  exact r


omit L D C H ho
theorem negSign (p : Bool) (P : Prop) : Signed p (¬ P) ↔ Signed (!p) P := by
  cases p <;> simp [Signed]

theorem joinSign (p : Bool) (P Q : Prop) :
    Signed p (P ∧ Q) ↔ Join p (Signed p P) (Signed p Q) := by
  cases p <;> simp [Signed,Join]; tauto

omit [Nonempty M] in
theorem safeStep {t : Test} {v : ℕ → M} {x : M}
    (safe : Safe E o F N V W i v (.ex t)) (c : Carry E o i k b) (hk : E k o) (hx : N k x)
    (hi : setIncl E i o) : Safe E o F N V W b (push v x) t := by
  intro d j a le m hd
  have l : setIncl E i d := fun z hz => le z ((c z (hi z hz)).mpr (.inl hz))
  exact (safe d j a l m hd).2 k (le k ((c k hk).mpr (.inr (.inr rfl)))) x hx

include H ho
theorem combine {P Q : M → Prop}
    (mp : ∀ h s, E h o → E s o → setIncl E n h → setIncl E h s → P h → P s)
    (mq : ∀ h s, E h o → E s o → setIncl E n h → setIncl E h s → Q h → Q s)
    (p : Pass E o n P) (q : Pass E o n Q) : Pass E o n (fun h => P h ∧ Q h) := by
  obtain ⟨a,ha,na,r⟩ := p
  obtain ⟨b,hb,nb,z⟩ := q
  obtain ⟨c,hc,ac,bc⟩ := commonNat H ho ha hb
  exact ⟨c,hc,fun _ h => ac _ (na _ h),mp _ _ ha hc na ac r,
    mq _ _ hb hc nb ((naturalFacts H ho c hc).2.1 b bc) z⟩

include C
omit C in
theorem minMark (m : Mark E o F W i j l) : ∃ b d, Mark E o F W i b d ∧
    ∀ a z, Mark E o F W i a z → setIncl E b a := by
  let P := fun b => ∃ d, Mark E o F W i b d
  have dp : Reflection.D E (fun s : Unit → M => P (s ())) := by
    unfold P Mark
    apply Reflection.D.ex
    apply Reflection.D.and (param E (some ()) o)
    apply Reflection.D.and ((Reflection.D.mem E true false).sub fun z =>
      if z then .inr i else .inl (some ()))
    apply Reflection.D.and (param E none o)
    apply Reflection.D.and (param E none W)
    exact (entryD E F none (some true) (some false)).sub fun z => match z with
      | none => .inl none
      | some true => .inr i
      | some false => .inl (some ())
  obtain ⟨s,e⟩ := separate H o P dp
  obtain ⟨b,hb,r⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) s
    ⟨j,(e j).mpr ⟨m.1,l,m⟩⟩
  obtain ⟨bo,d,q⟩ := (e b).mp hb
  refine ⟨b,d,q,?_⟩
  intro a z u
  rcases comparable H ho a u.1 b bo with h|h|h
  · exact (naturalFacts H ho a u.1).2.1 b h
  · subst a; exact fun _ => id
  exact (r a h ((e a).mpr ⟨u.1,z,u⟩)).elim

theorem atomPass (diag : Diagonal E o F W V) (hn : E n o)
    (p : Bool) (a : Fin 7) (x y : M) (q : Signed p (E x o ∧ E y o ∧ V a x y)) :
    Pass E o n (fun h => Atom E o F W V h p a x y) := by
  by_cases g : E x o ∧ E y o
  · simp only [g.1,g.2,true_and] at q
    by_cases l : a = 6
    · subst a
      obtain ⟨z,hz,u⟩ := C.total x x g.1 g.1
      obtain ⟨h,hh,nh,zh⟩ := commonNat H ho hn hz
      refine ⟨h,hh,nh,.inr ⟨g.1,g.2,?_⟩⟩
      simp only [↓reduceIte]
      exact ⟨z,hz,u,zh,by rwa [diag x y z g.1 hz u]⟩
    obtain ⟨b,hb,nb,xb⟩ := commonNat H ho hn g.1
    obtain ⟨h,hh,bh,yh⟩ := commonNat H ho hb g.2
    exact ⟨h,hh,fun _ e => bh _ (nb _ e),.inr ⟨g.1,g.2,by rw [ite_eq_right l]; exact ⟨bh _ xb,yh,q⟩⟩⟩
  exact ⟨n,hn,fun _ => id,.inl ⟨g,by simpa only [← and_assoc,g,false_and] using q⟩⟩

include L D grid
theorem complete (diag : Diagonal E o F W V) (marks : ∀ i, E i o → ∃ j l, Mark E o F W i j l)
    (hn : E n o) (t : Test) (v : ℕ → M) (p : Bool) (hi : E i o)
    (safe : Safe E o F N V W i v t) (q : Signed p (holds E o V v t)) :
    Pass E o n (fun h => Play E o F N V W n h i v p t) := by
  induction t generalizing v p i with
  | eq | mem => exact ⟨n,hn,fun _ => id,q⟩
  | bit a x y => exact atomPass H ho C diag hn p a (v x) (v y) q
  | neg t ih => exact ih v (!p) hi safe ((negSign p _).mp q)
  | conj t r ih jh =>
    have l := ih v p hi (fun b j a le m hb => (safe b j a le m hb).1)
    have u := jh v p hi (fun b j a le m hb => (safe b j a le m hb).2)
    have z := (joinSign p (holds E o V v t) (holds E o V v r)).mp q
    cases p
    · rcases z with a|a
      · obtain ⟨h,hh,nh,e⟩ := l a
        exact ⟨h,hh,nh,.inl e⟩
      obtain ⟨h,hh,nh,e⟩ := u a
      exact ⟨h,hh,nh,.inr e⟩
    exact combine H ho (fun _ _ _ _ nh le => grow nh le) (fun _ _ _ _ nh le => grow nh le)
      (l z.1) (u z.2)
  | ex t ih =>
    have sub (k x : M) (hx : N k x) (p : Bool) (z : Signed p (holds E o V (push v x) t)) :
        Pass E o n (Trial E o F N V W i v p t k x n) := by
      have hk := (L.valid _ _ hx).1
      obtain ⟨b,hb,c⟩ := carryExists H ho hi hk
      obtain ⟨h,hh,nh,e⟩ := ih _ _ hb (safeStep safe c hk hx (naturalFacts H ho i hi).1) z
      exact ⟨h,hh,nh,b,hb,c,e⟩
    cases p
    · obtain ⟨h,hh,nh,r⟩ := collectPass H ho grid L D W hi v false t hn
        (fun k x hx => sub k x hx false (fun z => q ⟨x,(L.valid _ _ hx).2,z⟩))
      exact ⟨h,hh,nh,fun k _ => r k⟩
    obtain ⟨j,l,m⟩ := marks i hi
    have least : ∃ j l, Mark E o F W i j l ∧
        ∀ a d, Mark E o F W i a d → setIncl E j a := by
      exact minMark H ho m
    obtain ⟨b,d,mb,min⟩ := least
    obtain ⟨k,kb,x,hx,z⟩ := (safe i b d (fun _ => id) mb hi).1 q
    obtain ⟨h,hh,nh,a,ha,c,e⟩ := sub k x hx true z
    obtain ⟨s,hs,le,ls⟩ := commonNat H ho hh m.2.2.1
    exact ⟨s,hs,fun _ r => le _ (nh _ r),k,(L.valid _ _ hx).1,
      ⟨⟨j,l,m,ls⟩,fun a d ma _ => min a d ma k kb⟩,x,hx,a,ha,c,grow nh le e⟩


omit C grid L D
omit H ho [Nonempty M] in
theorem atomSound (diag : Diagonal E o F W V)
    {p : Bool} {a : Fin 7} {x y : M} (q : Atom E o F W V h p a x y) :
    Signed p (E x o ∧ E y o ∧ V a x y) := by
  rcases q with ⟨g,q⟩|⟨hx,hy,q⟩
  · simpa only [← and_assoc,g,false_and] using q
  simp only [hx,hy,true_and]
  by_cases l : a = 6
  · subst a
    simp only [↓reduceIte] at q
    obtain ⟨z,hz,e,_,q⟩ := q
    rwa [← diag x y z hx hz e]
  rw [ite_eq_right l] at q
  exact q.2.2

def Always (E : M → M → Prop) (o : M) (P : M → M → Prop) :=
  ∀ n, E n o → Pass E o n (P n)

omit H ho [Nonempty M] in
theorem notAlways {P : M → M → Prop} (q : ¬ Always E o P) : Fail E o P := by
  unfold Always at q
  unfold Fail
  simp only [not_forall] at q
  obtain ⟨n,h,q⟩ := q
  exact ⟨n,h,q⟩

include grid L D
theorem sound (diag : Diagonal E o F W V)
    (t : Test) (v : ℕ → M) (p : Bool) (hi : E i o)
    (q : Always E o (fun n h => Play E o F N V W n h i v p t)) :
    Signed p (holds E o V v t) := by
  induction t generalizing v p i with
  | eq | mem =>
    obtain ⟨_,_,_,e⟩ := q i hi
    exact e
  | bit a x y =>
    obtain ⟨_,_,_,e⟩ := q i hi
    exact atomSound diag e
  | neg t ih => exact (negSign p _).mpr (ih v (!p) hi q)
  | conj t r ih jh =>
    apply (joinSign p (holds E o V v t) (holds E o V v r)).mpr
    cases p
    · by_cases z : Always E o (fun n h => Play E o F N V W n h i v false t)
      · exact .inl (ih v false hi z)
      obtain ⟨b,hb,f⟩ := notAlways z
      right
      apply jh v false hi
      intro n hn
      obtain ⟨m,hm,nm,bm⟩ := commonNat H ho hn hb
      obtain ⟨h,hh,mh,e⟩ := q m hm
      rcases e with a|a
      · have le := (naturalFacts H ho m hm).2.1 b bm
        exact (f ⟨h,hh,fun _ l => mh _ (le _ l),shrink le mh a⟩).elim
      exact ⟨h,hh,fun _ l => mh _ (nm _ l),shrink nm mh a⟩
    constructor
    · apply ih v true hi
      intro n hn
      obtain ⟨h,hh,nh,e⟩ := q n hn
      exact ⟨h,hh,nh,e.1⟩
    apply jh v true hi
    intro n hn
    obtain ⟨h,hh,nh,e⟩ := q n hn
    exact ⟨h,hh,nh,e.2⟩
  | ex t ih =>
    have sub (k x : M) (hx : N k x) (p : Bool)
        (r : Always E o (Trial E o F N V W i v p t k x)) :
        Signed p (holds E o V (push v x) t) := by
      obtain ⟨b,hb,c⟩ := carryExists H ho hi (L.valid _ _ hx).1
      apply ih _ p hb
      intro n hn
      obtain ⟨h,hh,nh,a,ha,d,e⟩ := r n hn
      obtain rfl := carryUnique H ho hb ha c d
      exact ⟨h,hh,nh,e⟩
    cases p
    · rintro ⟨x,hx,a⟩
      obtain ⟨k,hk⟩ := L.total x hx
      refine sub k x hk false ?_ a
      intro n hn
      obtain ⟨m,hm,nm,km⟩ := commonNat H ho hn (L.valid _ _ hk).1
      obtain ⟨h,hh,mh,e⟩ := q m hm
      obtain ⟨b,hb,c,u⟩ := e k (L.valid _ _ hk).1 km x hk
      exact ⟨h,hh,fun _ l => mh _ (nm _ l),b,hb,c,shrink nm mh u⟩
    by_contra bad
    have f (k x : M) (hx : N k x) : Fail E o (Trial E o F N V W i v true t k x) :=
      notAlways fun u => bad ⟨x,(L.valid _ _ hx).2,sub k x hx true u⟩
    obtain ⟨_,_,_,_,_,⟨⟨j,l,m,_⟩,_⟩,_⟩ := q i hi
    obtain ⟨n,hn,r⟩ := collectFail H ho grid L D W hi v true t m.1 f
    obtain ⟨s,hs,ns,ls⟩ := commonNat H ho hn m.2.2.1
    obtain ⟨h,hh,sh,k,_,z,x,hx,b,hb,c,e⟩ := q s hs
    exact r k (z.2 j l m ls) x hx ⟨h,hh,fun _ u => sh _ (ns _ u),b,hb,c,shrink ns sh e⟩


omit D

/-- Require the whole stage to be visible and start the name bound at zero. -/
def reader (t : Test) (G : GridReader) (R : Reader) : StageReader := fun w n h u =>
  .conj (allNat w (implies (.mem 0 (n+1)) (.mem 0 (h+1))))
    (someNat w (.conj (allNat (w+1) (.neg (.mem 0 1)))
      (compile G R (w+1) (u+1) (n+1) (h+1) 0 (fun _ => w+1) false t)))

variable {z : M} (hz : E z o) (empty : voidSet E z)
include hz empty
theorem readerI (t : Test) (hw : s w = o) (n h u : ℕ) (hn : E (s n) o) :
    holds E o V s (reader t G R w n h u) ↔ setIncl E (s n) (s h) ∧
      Play E o F N V (s u) (s n) (s h) z (fun _ => o) false t := by
  rw [reader,holds,holds_allNat H ho hw,holds_someNat H ho hw]
  apply and_congr
  · simp only [holds_imp,holds]
    exact ⟨fun q k l => q k ((naturalFacts H ho _ hn).1 k l) l,fun q k _ => q k⟩
  have eq (a : M) : push s a ∘ (fun _ : ℕ => w+1) = fun _ => o := funext fun _ => hw
  constructor
  · rintro ⟨a,ha,q⟩
    rw [holds,holds_allNat H ho (show push s a (w+1) = o from hw),
      compileI H ho grid L t (show push s a (w+1) = o from hw) (u+1) (n+1) (h+1) 0 ha _ false,eq] at q
    have va : voidSet E a := fun k l => q.1 k ((naturalFacts H ho a ha).1 k l) l
    obtain rfl := voidEq H va empty
    exact q.2
  intro q
  refine ⟨z,hz,?_⟩
  rw [holds,holds_allNat H ho (show push s z (w+1) = o from hw),
    compileI H ho grid L t (show push s z (w+1) = o from hw) (u+1) (n+1) (h+1) 0 hz _ false,eq]
  exact ⟨fun k _ => empty k,q⟩

omit grid L hz empty H ho [Nonempty M] in
theorem agree {r x d f g a y d' f' g' a' y' : M}
    (sd : Square E h d d') (sf : Square E h f f') (sg : Square E h g g') (sa : Square E h a a') :
    Agree E h (oracles E r x d f g a y) (oracles E r x d' f' g' a' y') := by
  intro l ne i j hi hj
  fin_cases l
  · rfl
  · rfl
  · exact sd i j hi hj
  · exact sf i j hi hj
  · exact sg i j hi hj
  · exact sa i j hi hj
  · exact (ne rfl).elim

omit grid L hz empty H ho [Nonempty M] in
theorem swap {r x d f g a y y' : M} {t : Test} {u : M}
    (nh : setIncl E n h) (near : Nearby E W u h)
    (q : Play E o F N (oracles E r x d f g a y) W n h i (fun _ => o) false t) :
    Play E o F N (oracles E r x d f g a y') u n h i (fun _ => o) false t :=
  playMono (fun _ => id) nh (fun _ => id) near
    (agree (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)) _ _ _ _ q

theorem satI (t : Test) (r x d f g a y : M) (hn : E n o) (h u : M) :
    Sat E o (reader t G R) r x d f g a n h u ↔ setIncl E n h ∧
      Play E o F N (oracles E r x d f g a y) u n h z (fun _ => o) false t := by
  let v := push (init o n h) u
  have q (b : M) := readerI H ho grid L hz empty (V := oracles E r x d f g a b)
    t (show v 3 = o from rfl) 2 1 0 hn
  constructor
  · rintro ⟨b,_,p⟩
    obtain ⟨nh,e⟩ := (q b).mp p
    exact ⟨nh,swap nh (fun _ _ => Iff.rfl) e⟩
  rintro ⟨nh,e⟩
  exact ⟨z,empty,(q z).mpr ⟨nh,swap nh (fun _ _ => Iff.rfl) e⟩⟩

include C
theorem stageAt (t : Test) (r x d f g a : M) :
    StageAt E o t (reader t G R) r x d f g a := by
  have sat {n : M} := satI (n := n) H ho grid L hz empty t
  constructor
  · intro y _ v w n h u hw hn _ _
    exact (readerI H ho grid L hz empty t hw n h u hn).trans (sat r x d f g a y hn _ _).symm
  · intro n h u hn hh _ q
    obtain ⟨nh,e⟩ := (sat r x d f g a z hn h u).mp q
    refine ⟨h,hh,?_⟩
    intro d' f' g' a' _ _ _ _ sd sf sg sa
    exact (sat r x d' f' g' a' z hn h u).mpr ⟨nh,playMono (fun _ => id) nh
      (fun _ => id) (fun _ _ => Iff.rfl) (agree sd sf sg sa) _ _ _ _ e⟩
  · intro n h u hn _ _ q m mn
    obtain ⟨nh,e⟩ := (sat r x d f g a z hn h u).mp q
    have le := (naturalFacts H ho n hn).2.1 m mn
    exact (sat r x d f g a z ((naturalFacts H ho n hn).1 m mn) h u).mpr
      ⟨fun _ l => nh _ (le _ l),shrink le nh e⟩
  constructor
  · intro fail
    unfold Matrix at fail
    simp only [not_forall] at fail
    obtain ⟨y,_,q⟩ := fail
    have regV := reg E r x d f g a y
    obtain ⟨W,wo,diag,marks,safe⟩ := encode H ho L regV C (fun _ _ => Iff.rfl) t
    refine ⟨W,wo,?_⟩
    intro n b hn hb
    obtain ⟨h,hh,nh,p⟩ := complete H ho grid L regV C diag marks hn t (fun _ => o)
      false hz (safe z) q
    obtain ⟨s,hs,le,bs⟩ := commonNat H ho hh hb
    obtain ⟨u,hu⟩ := separate H s (fun i => E i W) (param E () W)
    have near : Nearby E W u s := fun i l => ((hu i).trans (and_iff_right l)).symm
    have ns : setIncl E n s := fun _ l => le _ (nh _ l)
    exact ⟨s,hs,bs,u,fun i l => ((hu i).mp l).1,near,
      (sat r x d f g a y hn s u).mpr ⟨ns,swap ns near (grow nh le p)⟩⟩
  rintro ⟨W,_,q⟩ mat
  obtain ⟨y,yo,diag⟩ := decode H C W r x d f g a
  refine sound H ho grid L (reg E r x d f g a y) diag t (fun _ => o) false hz ?_ (mat y yo)
  intro n hn
  obtain ⟨h,hh,_,u,_,near,p⟩ := q n z hn hz
  obtain ⟨nh,e⟩ := (sat r x d f g a y hn h u).mp p
  exact ⟨h,hh,nh,swap nh (fun i l => (near i l).symm) e⟩

omit H ho grid L C hz empty in
theorem tableau_conditional : Expected.tableau.{u} := by
  intro t G R
  refine ⟨reader t G R,?_⟩
  intro A _ J Z _ w hw res r x d f g a _ _ _ _ _ _
  obtain ⟨B,U,u⟩ := res.grid
  obtain ⟨N,m⟩ := res.names
  obtain ⟨z,hz,v⟩ := hw.1.1
  exact stageAt Z hw u m (coding U) hz v t r x d f g a

end PC2D1.FND06.ThinTableau

universe v8_closure_c0cdbd0a33f82022_u0
theorem _root_.«PC2D1».«FND06».«ThinTableau».«tableau» : _root_.«PC2D1».«FND06».«ThinTableau».«Expected».«tableau».{v8_closure_c0cdbd0a33f82022_u0} :=
  @_root_.«PC2D1».«FND06».«ThinTableau».«tableau_conditional».{v8_closure_c0cdbd0a33f82022_u0}
