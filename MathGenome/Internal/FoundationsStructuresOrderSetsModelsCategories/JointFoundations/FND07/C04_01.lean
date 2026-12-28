import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C04_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.BooleanData
import Mathlib.Order.SymmDiff

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
open scoped symmDiff
namespace JointFoundations.BooleanProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {B z o m j n I : M}
local notation "El" => {x : M // E x B}

theorem binary (H : modelsZF E) (d : boolBinaryOp E B m) (x y : El) :
    ∃ u : El, ∀ t, boolBinaryValue E m x y t ↔ t = u.val := by
  obtain ⟨D,hd,hf,hb⟩ := d
  obtain ⟨p,hp,hu⟩ := FND02.pairExists E H x y
  have h := (hd p).mpr ⟨_,x.property,_,y.property,hp⟩
  obtain ⟨t,ht,he⟩ := hf.1.2 p h
  refine ⟨⟨t,hb p t h ht⟩, fun a => ⟨?_,?_⟩⟩
  · rintro ⟨q,hq,hv⟩
    rw [hu q hq] at hv
    exact he a hv
  · rintro rfl
    exact ⟨p,hp,ht⟩

theorem realizeAlgebra (H : modelsZF E) (h : isBooleanAlgebra E B z o m j n) :
    ∃ _A : BooleanAlgebra El,
      (⊥ : El).val = z ∧ (⊤ : El).val = o ∧
      (∀ x y : El, boolLE E m x y ↔ x ≤ y) ∧
      (∀ (x y : El) t, boolBinaryValue E m x y t ↔ t = (x ⊓ y).val) ∧
      (∀ (x y : El) t, boolBinaryValue E j x y t ↔ t = (x ⊔ y).val) ∧
      (∀ (x : El) t, graphValue E n x t ↔ t = (xᶜ).val) := by
  obtain ⟨⟨⟨hz,ho,hm,hj,hr,ha,ht,hi,hs⟩,_,hd⟩,hn,hc⟩ := h
  choose f hf using binary H hm
  choose g hg using binary H hj
  have neg (x : El) : ∃ u : El, ∀ t, graphValue E n x t ↔ t = u.val := by
    obtain ⟨a,ha,he⟩ := hn.1.2 _ x.property
    exact ⟨⟨a,(hc _ _ x.property ha).1⟩,fun t => ⟨he t,fun e => e.symm ▸ ha⟩⟩
  choose c hneg using neg
  let ord : PartialOrder El := {
    le := fun x y => boolLE E m x y
    le_refl := fun x => (hr _ x.property).1
    le_trans := fun x y t => ht _ _ _ x.property y.property t.property
    le_antisymm := fun x y a b => Subtype.ext (ha _ _ x.property y.property a b) }
  have fi (x y t : El) : t ≤ f x y ↔ t ≤ x ∧ t ≤ y :=
    hi _ _ _ x.property y.property ((hf x y _).mpr rfl) _ t.property
  have gi (x y t : El) : g x y ≤ t ↔ x ≤ t ∧ y ≤ t :=
    hs _ _ _ x.property y.property ((hg x y _).mpr rfl) _ t.property
  let lat : DistribLattice El := {
    __ := ord
    inf := f
    sup := g
    inf_le_left := fun x y => ((fi x y _).mp le_rfl).1
    inf_le_right := fun x y => ((fi x y _).mp le_rfl).2
    le_inf := fun t x y a b => (fi x y t).mpr ⟨a,b⟩
    le_sup_left := fun x y => ((gi x y _).mp le_rfl).1
    le_sup_right := fun x y => ((gi x y _).mp le_rfl).2
    sup_le := fun x y t a b => (gi x y t).mpr ⟨a,b⟩
    le_sup_inf := by
      intro x y t
      have e : g x (f y t) = f (g x y) (g x t) := Subtype.ext
        ((hf _ _ _).mp (hd _ _ _ x.property y.property t.property _ _ _ _
          ((hf y t _).mpr rfl) ((hg x y _).mpr rfl) ((hg x t _).mpr rfl)
          ((hg x (f y t) _).mpr rfl)))
      exact e.ge }
  let A : BooleanAlgebra El := {
    __ := lat
    compl := c
    bot := ⟨z,hz⟩
    top := ⟨o,ho⟩
    bot_le := fun a => (hr _ a.property).2.1
    le_top := fun a => (hr _ a.property).2.2
    inf_compl_le_bot := fun x => le_of_eq (Subtype.ext
      ((hf x (c x) z).mp (hc _ _ x.property ((hneg x _).mpr rfl)).2.1).symm)
    top_le_sup_compl := fun x => le_of_eq (Subtype.ext
      ((hg x (c x) o).mp (hc _ _ x.property ((hneg x _).mpr rfl)).2.2)) }
  exact ⟨A,rfl,rfl,fun _ _ => Iff.rfl,hf,hg,hneg⟩

theorem _root_.JointFoundations.FND07.complementLaws :
    Specs.JointFoundations.FND07.complementLaws_type.{w} := by
  intro M _ E H B z o m j n h
  obtain ⟨A,hz,ho,hl,hm,hj,hn⟩ := realizeAlgebra H h
  let X := {x : M // E x B}
  refine ⟨?_,?_,?_⟩
  · rw [← hz, (hn ⊥ _), compl_bot, ho]
  · rw [← ho, (hn ⊤ _), compl_top, hz]
  intro a u ha hu
  let x : X := ⟨a,ha⟩
  obtain rfl := (hn x u).mp hu
  refine ⟨?_, (hn xᶜ _).mpr (by rw [compl_compl]), ?_⟩
  · intro c hc h1 h2
    let y : X := ⟨c,hc⟩
    have e : IsCompl x y := isCompl_iff.mpr
      ⟨disjoint_iff.mpr (Subtype.ext (((hm x y z).mp h1).symm.trans hz.symm)),
       codisjoint_iff.mpr (Subtype.ext (((hj x y o).mp h2).symm.trans ho.symm))⟩
    exact congrArg Subtype.val (compl_eq_iff_isCompl.mpr e).symm
  intro b v hb hv
  let y : X := ⟨b,hb⟩
  obtain rfl := (hn y v).mp hv
  refine ⟨(hl x y).trans (compl_le_compl_iff_le.symm.trans (hl yᶜ xᶜ).symm),?_,?_,?_⟩
  · rw [hl x y, hm x yᶜ, ← disjoint_compl_right_iff, disjoint_iff]
    exact ⟨fun e => hz.symm.trans (congrArg Subtype.val e.symm),
      fun e => Subtype.ext (e.symm.trans hz.symm)⟩
  · intro t s ht hs
    rw [(hm x y t).mp ht] at hs
    exact (hj xᶜ yᶜ s).mpr (by rw [← compl_inf]; exact (hn _ _).mp hs)
  · intro t s ht hs
    rw [(hj x y t).mp ht] at hs
    exact (hm xᶜ yᶜ s).mpr (by rw [← compl_sup]; exact (hn _ _).mp hs)

section Formulas
open FirstOrder.Language
variable {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "up" x:max => some x
local notation "up3" x:max => some (some (some x))
local notation "up5" x:max => some (some (some (some (some x))))

private theorem satEx (s : α → M) (p : FND02.Form (Option α)) :
    satisfies E (exist p) s ↔ ∃ t, satisfies E p (fun i => i.elim t s) :=
  @FND02.existClause M (interpret E) α s p

private theorem satAnd (s : α → M) (p q : FND02.Form α) :
    satisfies E (p ⊓ q) s ↔ satisfies E p s ∧ satisfies E q s := by
  let := interpret E
  exact Formula.realize_inf

private theorem satMem (s : α → M) (x y : α) :
    satisfies E (mem x y) s ↔ E (s x) (s y) := Iff.rfl

private theorem satPair (s : α → M) (x y t : α) :
    satisfies E (pair x y t) s ↔ kuratowski E (s x) (s y) (s t) :=
  (FND02.graphFormulas E s x y t).1

private theorem satEval (s : α → M) (x y t : α) :
    satisfies E (eval x y t) s ↔ graphValue E (s x) (s y) (s t) :=
  (FND02.graphFormulas E s x y t).2.1

private theorem satExact (s : α → M) (p : FND02.Form (Option α)) (b : α) :
    satisfies E (exactSet p b) s ↔ ∀ x, E x (s b) ↔ satisfies E p (fun i => i.elim x s) := by
  let := interpret E
  simp only [satisfies, exactSet, FND02.univClause, Formula.realize_iff]
  rfl

private def binF (f a b t : α) : FND02.Form α :=
  exist (pair (up a) (up b) v0 ⊓ eval (up f) v0 (up t))

private theorem satBin (s : α → M) (f a b t : α) :
    satisfies E (binF f a b t) s ↔ boolBinaryValue E (s f) (s a) (s b) (s t) := by
  simp only [binF,satEx,satAnd,satEval,satPair,Option.elim,boolBinaryValue]

private def relF (m j n I a b : α) : FND02.Form α :=
  exist (exist (exist (exist (exist (
    eval (up5 n) (up5 a) v3 ⊓ (eval (up5 n) (up5 b) v2 ⊓
    (binF (up5 m) (up5 a) v2 v1 ⊓ (binF (up5 m) (up5 b) v3 v0 ⊓
    binF (up5 j) v1 v0 v4))) ⊓ mem v4 (up5 I))))))

private theorem satRel (s : α → M) (m j n I a b : α) :
    satisfies E (relF m j n I a b) s ↔
      idealEquiv E (s m) (s j) (s n) (s I) (s a) (s b) := by
  simp only [relF,satEx,satAnd,satEval,satBin,satMem,Option.elim,idealEquiv,
    symmetricDifference,exists_and_right]

private theorem makeGraph (H : modelsZF E) {k : ℕ}
    (p : FND02.Form (Option (Option (Fin k)))) (v : Fin k → M)
    (D : M) (R : M → M → Prop)
    (hp : ∀ x y, instanceRel E p v x y ↔ R x y)
    (ht : ∀ x, E x D → ∃! y, R x y) :
    ∃ f, graphOn E f D ∧ ∀ x y, graphValue E f x y ↔ E x D ∧ R x y := by
  have e : instanceRel E p v = R := funext fun x => funext fun y => propext (hp x y)
  rw [← e] at ht ⊢
  exact (FND02.exactGraph E H p v D ht).exists

private def classF (B m j n I a c : α) : FND02.Form α :=
  exactSet (mem v0 (up B) ⊓ relF (up m) (up j) (up n) (up I) v0 (up a)) c

theorem projection (H : modelsZF E) (B m j n I : M) :
    ∃ p, graphOn E p B ∧ ∀ a c, graphValue E p a c ↔ E a B ∧
      ∀ b, E b c ↔ E b B ∧ idealEquiv E m j n I b a := by
  apply makeGraph H (k := 5)
    (classF (some (some 0)) (some (some 1)) (some (some 2)) (some (some 3))
      (some (some 4)) v1 v0) ![B,m,j,n,I]
  · intro a c
    simp only [instanceRel,classF,satExact,satAnd,satMem,satRel,Option.elim]
    rfl
  · intro a _
    have h := FND02.exactSubset E H (n := 5)
      (relF (some 0) (some 1) (some 2) (some 3) v0 (some 4)) ![m,j,n,I,a] B
    simp only [satRel,Option.elim] at h
    exact h

private def liftOneF (p f a b : α) : FND02.Form α :=
  exist (exist (eval (some (some p)) v1 (some (some a)) ⊓
    (eval (some (some f)) v1 v0 ⊓ eval (some (some p)) v0 (some (some b)))))

private def liftTwoF (p f a b : α) : FND02.Form α :=
  exist (exist (exist (exist (exist (
    eval (up5 p) v4 v2 ⊓ (eval (up5 p) v3 v1 ⊓
    (pair v2 v1 (up5 a) ⊓ (binF (up5 f) v4 v3 v0 ⊓ eval (up5 p) v0 (up5 b)))))))))

variable {p Q : M} {P : {x : M // E x B} → M}
private theorem liftUnary (H : modelsZF E)
    (hp : ∀ x t, graphValue E p x t ↔ ∃ a : El, x = a.val ∧ t = P a)
    (hq : ∀ t, E t Q ↔ ∃ a : El, t = P a)
    (f : M) (F : El → El)
    (hf : ∀ (x : El) t, graphValue E f x t ↔ t = (F x).val)
    (hc : ∀ x y, P x = P y → P (F x) = P (F y)) :
    ∃ g, graphOn E g Q ∧ ∀ (x : El) t, graphValue E g (P x) t ↔ t = P (F x) := by
  let R := fun a b => ∃ x y, graphValue E p x a ∧ graphValue E f x y ∧ graphValue E p y b
  have spec (x : El) (b : M) : R (P x) b ↔ b = P (F x) := by
    constructor
    · rintro ⟨a,y,ha,hy,hb⟩
      obtain ⟨u,rfl,hu⟩ := (hp _ _).mp ha
      obtain rfl := (hf u y).mp hy
      obtain ⟨v,hv,rfl⟩ := (hp _ _).mp hb
      rw [← show F u = v from Subtype.ext hv, hc u x hu.symm]
    · rintro rfl
      exact ⟨_,_,(hp _ _).mpr ⟨x,rfl,rfl⟩,(hf x _).mpr rfl,(hp _ _).mpr ⟨F x,rfl,rfl⟩⟩
  have ht : ∀ a, E a Q → ∃! b, R a b := by
    intro a ha
    obtain ⟨x,rfl⟩ := (hq a).mp ha
    exact ⟨_,(spec x _).mpr rfl,fun _ h => (spec x _).mp h⟩
  obtain ⟨g,hg,he⟩ := makeGraph H (k := 2)
    (liftOneF (some (some 0)) (some (some 1)) v1 v0) ![p,f] Q R
    (by intros; simp only [instanceRel,liftOneF,satEx,satAnd,satEval,Option.elim,R]; rfl) ht
  exact ⟨g,hg,fun x t => (he _ _).trans
    ((and_iff_right ((hq _).mpr ⟨x,rfl⟩)).trans (spec x t))⟩

private theorem liftBinary (H : modelsZF E)
    (hp : ∀ x t, graphValue E p x t ↔ ∃ a : El, x = a.val ∧ t = P a)
    (hq : ∀ t, E t Q ↔ ∃ a : El, t = P a)
    (f : M) (F : El → El → El)
    (hf : ∀ (x y : El) t, boolBinaryValue E f x y t ↔ t = (F x y).val)
    (hc : ∀ x y u v, P x = P y → P u = P v → P (F x u) = P (F y v)) :
    ∃ g, boolBinaryOp E Q g ∧
      ∀ (x y : El) t, boolBinaryValue E g (P x) (P y) t ↔ t = P (F x y) := by
  let R := fun a b => ∃ x y u v t, graphValue E p x u ∧ graphValue E p y v ∧
    kuratowski E u v a ∧ boolBinaryValue E f x y t ∧ graphValue E p t b
  have spec (x y : El) (a b : M) (ha : kuratowski E (P x) (P y) a) :
      R a b ↔ b = P (F x y) := by
    constructor
    · rintro ⟨s,t,u,v,w,hs,ht,hpair,hw,hb⟩
      obtain ⟨i,rfl,rfl⟩ := (hp _ _).mp hs
      obtain ⟨k,rfl,rfl⟩ := (hp _ _).mp ht
      obtain rfl := (hf i k w).mp hw
      obtain ⟨l,hl,rfl⟩ := (hp _ _).mp hb
      have e := (FND02.pairEquality E H _ _ _ _ _ _ hpair ha).mp rfl
      rw [← show F i k = l from Subtype.ext hl, hc i x k y e.1 e.2]
    · rintro rfl
      exact ⟨_,_,_,_,_,(hp _ _).mpr ⟨x,rfl,rfl⟩,(hp _ _).mpr ⟨y,rfl,rfl⟩,
        ha,(hf x y _).mpr rfl,(hp _ _).mpr ⟨F x y,rfl,rfl⟩⟩
  obtain ⟨D,hd⟩ := (FND02.existsProduct E H Q Q).exists
  have dom (a : M) (h : E a D) : ∃ x y, kuratowski E (P x) (P y) a := by
    obtain ⟨u,hu,v,hv,ha⟩ := (hd a).mp h
    obtain ⟨x,rfl⟩ := (hq _).mp hu
    obtain ⟨y,rfl⟩ := (hq _).mp hv
    exact ⟨x,y,ha⟩
  have ht : ∀ a, E a D → ∃! b, R a b := by
    intro a h
    obtain ⟨x,y,ha⟩ := dom a h
    exact ⟨_,(spec x y a _ ha).mpr rfl,fun _ h => (spec x y a _ ha).mp h⟩
  obtain ⟨g,hg,he⟩ := makeGraph H (k := 2)
    (liftTwoF (some (some 0)) (some (some 1)) v1 v0) ![p,f] D R
    (by intros; simp only [instanceRel,liftTwoF,satEx,satAnd,satEval,satPair,satBin,Option.elim,R]; rfl) ht
  refine ⟨g,⟨D,hd,hg,?_⟩,?_⟩
  · intro a b h hb
    obtain ⟨x,y,ha⟩ := dom a h
    exact (hq _).mpr ⟨F x y,(spec x y a b ha).mp ((he _ _).mp hb).2⟩
  · intro x y b
    constructor
    · rintro ⟨a,ha,hb⟩
      exact (spec x y a b ha).mp ((he _ _).mp hb).2
    · intro h
      obtain ⟨a,ha⟩ := (FND02.pairExists E H (P x) (P y)).exists
      exact ⟨a,ha,(he _ _).mpr ⟨(hd _).mpr ⟨_,(hq _).mpr ⟨x,rfl⟩,_,(hq _).mpr ⟨y,rfl⟩,ha⟩,
        (spec x y a b ha).mpr h⟩⟩
end Formulas

section Transfer
variable {X : Type*} [BooleanAlgebra X] {Q : M}

omit [Nonempty M] in
private theorem transfer (P : X → M)
    (hq : ∀ t, E t Q ↔ ∃ x, t = P x)
    (hm : boolBinaryOp E Q m) (hj : boolBinaryOp E Q j) (hn : graphOn E n Q)
    (mi : ∀ x y t, boolBinaryValue E m (P x) (P y) t ↔ t = P (x ⊓ y))
    (su : ∀ x y t, boolBinaryValue E j (P x) (P y) t ↔ t = P (x ⊔ y))
    (co : ∀ x t, graphValue E n (P x) t ↔ t = P xᶜ)
    (ci : ∀ x y u v, P x = P y → P u = P v → P (x ⊓ u) = P (y ⊓ v))
    (cs : ∀ x y u v, P x = P y → P u = P v → P (x ⊔ u) = P (y ⊔ v)) :
    isBooleanAlgebra E Q (P ⊥) (P ⊤) m j n := by
  have memP (x : X) := (hq _).mpr ⟨x,rfl⟩
  let L := fun x y => boolLE E m (P x) (P y)
  have infL (x y) : L x y ↔ P x = P (x ⊓ y) := mi x y _
  have supL (x y) : L x y ↔ P y = P (x ⊔ y) := by
    rw [infL]
    constructor
    · intro h
      have e := cs _ _ y y h rfl
      rw [sup_comm (x ⊓ y), inf_comm x y, sup_inf_self] at e
      exact e.symm
    · intro h
      have e := ci x x _ _ rfl h
      rw [inf_sup_self] at e
      exact e.symm
  have mono (x y) (h : x ≤ y) : L x y := (infL x y).mpr (by rw [inf_eq_left.mpr h])
  have tr (x y t) (a : L x y) (b : L y t) : L x t := by
    have e := (infL x y).mp a
    apply (infL x t).mpr
    calc
      P x = P (x ⊓ y) := e
      _ = P (x ⊓ (y ⊓ t)) := ci _ _ _ _ rfl ((infL y t).mp b)
      _ = P ((x ⊓ y) ⊓ t) := by rw [inf_assoc]
      _ = P (x ⊓ t) := ci _ _ _ _ e.symm rfl
  refine ⟨⟨⟨memP _,memP _,hm,hj,?_,?_,?_,?_,?_⟩,?_,?_⟩,hn,?_⟩
  · intro a ha
    obtain ⟨x,rfl⟩ := (hq _).mp ha
    exact ⟨mono _ _ le_rfl,mono _ _ bot_le,mono _ _ le_top⟩
  · intro a b ha hb
    obtain ⟨x,rfl⟩ := (hq _).mp ha
    obtain ⟨y,rfl⟩ := (hq _).mp hb
    intro h k
    exact ((infL x y).mp h).trans (by rw [inf_comm]; exact ((infL y x).mp k).symm)
  · intro a b c ha hb hc
    obtain ⟨x,rfl⟩ := (hq _).mp ha
    obtain ⟨y,rfl⟩ := (hq _).mp hb
    obtain ⟨t,rfl⟩ := (hq _).mp hc
    exact tr x y t
  · intro a b c ha hb hc d hd
    obtain ⟨x,rfl⟩ := (hq _).mp ha
    obtain ⟨y,rfl⟩ := (hq _).mp hb
    obtain ⟨t,rfl⟩ := (hq _).mp hd
    obtain rfl := (mi x y c).mp hc
    refine ⟨fun h => ⟨tr _ _ _ h (mono _ _ inf_le_left),tr _ _ _ h (mono _ _ inf_le_right)⟩,?_⟩
    rintro ⟨h,k⟩
    apply (infL t _).mpr
    rw [← inf_assoc]
    exact ((infL t y).mp k).trans (ci _ _ _ _ ((infL t x).mp h) rfl)
  · intro a b c ha hb hc d hd
    obtain ⟨x,rfl⟩ := (hq _).mp ha
    obtain ⟨y,rfl⟩ := (hq _).mp hb
    obtain ⟨t,rfl⟩ := (hq _).mp hd
    obtain rfl := (su x y c).mp hc
    refine ⟨fun h => ⟨tr _ _ _ (mono _ _ le_sup_left) h,tr _ _ _ (mono _ _ le_sup_right) h⟩,?_⟩
    rintro ⟨h,k⟩
    apply (supL _ t).mpr
    rw [sup_assoc]
    exact ((supL x t).mp h).trans (cs _ _ _ _ rfl ((supL y t).mp k))
  · intro a b c ha hb hc u v t r hu hv ht hr
    obtain ⟨x,rfl⟩ := (hq _).mp ha
    obtain ⟨y,rfl⟩ := (hq _).mp hb
    obtain ⟨w,rfl⟩ := (hq _).mp hc
    obtain rfl := (su y w u).mp hu
    obtain rfl := (mi x y v).mp hv
    obtain rfl := (mi x w t).mp ht
    exact (su _ _ _).mpr (by rw [← inf_sup_left]; exact (mi x _ _).mp hr)
  · intro a b c ha hb hc u v t r hu hv ht hr
    obtain ⟨x,rfl⟩ := (hq _).mp ha
    obtain ⟨y,rfl⟩ := (hq _).mp hb
    obtain ⟨w,rfl⟩ := (hq _).mp hc
    obtain rfl := (mi y w u).mp hu
    obtain rfl := (su x y v).mp hv
    obtain rfl := (su x w t).mp ht
    exact (mi _ _ _).mpr (by rw [← sup_inf_left]; exact (su x _ _).mp hr)
  · intro a b ha hb
    obtain ⟨x,rfl⟩ := (hq _).mp ha
    obtain rfl := (co x b).mp hb
    exact ⟨memP _,(mi _ _ _).mpr (by rw [inf_compl_eq_bot]),
      (su _ _ _).mpr (by rw [sup_compl_eq_top])⟩

private theorem congruence (D : X → Prop) (hz : D ⊥)
    (down : ∀ x y, D y → x ≤ y → D x)
    (join : ∀ x y, D x → D y → D (x ⊔ y)) :
    let R := fun x y => D (x ∆ y)
    Equivalence R ∧ (∀ x y u v, R x y → R u v → R (x ⊓ u) (y ⊓ v)) ∧
      (∀ x y u v, R x y → R u v → R (x ⊔ u) (y ⊔ v)) ∧
      (∀ x y, R x y → R xᶜ yᶜ) := by
  intro R
  have eqv : Equivalence R := {
    refl := fun x => by change D (x ∆ x); rwa [symmDiff_self]
    symm := fun {x y} h => by change D (y ∆ x); rw [symmDiff_comm]; exact h
    trans := fun {x y t} h k => down _ _ (join _ _ h k) (symmDiff_triangle x y t) }
  have co (x y) (h : R x y) : R xᶜ yᶜ := by
    change D (xᶜ ∆ yᶜ)
    rw [compl_symmDiff_compl]
    exact h
  have mi (x y u v) (h : R x y) (k : R u v) : R (x ⊓ u) (y ⊓ v) := by
    apply eqv.trans (y := y ⊓ u)
    · change D ((x ⊓ u) ∆ (y ⊓ u))
      rw [← inf_symmDiff_distrib_right]
      exact down _ _ h inf_le_left
    · change D ((y ⊓ u) ∆ (y ⊓ v))
      rw [← inf_symmDiff_distrib_left]
      exact down _ _ k inf_le_right
  refine ⟨eqv,mi,?_,co⟩
  intro x y u v h k
  simpa only [compl_inf,compl_compl] using co _ _ (mi _ _ _ _ (co _ _ h) (co _ _ k))
end Transfer

theorem _root_.JointFoundations.FND07.idealQuotient :
    Specs.JointFoundations.FND07.idealQuotient_type.{w} := by
  intro M _ E H B z o m j n h I hi
  obtain ⟨A,hz,ho,hl,hm,hj,hn⟩ := realizeAlgebra H h
  let X := {x : M // E x B}
  let D : X → Prop := fun x => E x.val I
  let R : X → X → Prop := fun x y => D (x ∆ y)
  have rel (x y : X) : idealEquiv E m j n I x y ↔ R x y := by
    change _ ↔ E (x ∆ y).val I
    rw [symmDiff, sdiff_eq, sdiff_eq]
    constructor
    · rintro ⟨d,⟨u,v,a,b,hu,hv,ha,hb,hd⟩,he⟩
      obtain rfl := (hn x u).mp hu
      obtain rfl := (hn y v).mp hv
      obtain rfl := (hm x yᶜ a).mp ha
      obtain rfl := (hm y xᶜ b).mp hb
      rwa [← (hj (x ⊓ yᶜ) (y ⊓ xᶜ) d).mp hd]
    · exact fun e => ⟨_,⟨_,_,_,_,(hn x _).mpr rfl,(hn y _).mpr rfl,
        (hm x yᶜ _).mpr rfl,(hm y xᶜ _).mpr rfl,(hj _ _ _).mpr rfl⟩,e⟩
  have dz : D ⊥ := by change E (⊥ : X).val I; rw [hz]; exact hi.2.1
  obtain ⟨eqv,mi,su,co⟩ := congruence D dz
    (fun x y hy le => hi.2.2.1 _ _ x.property hy ((hl x y).mpr le))
    (fun x y hx hy => hi.2.2.2 _ _ _ hx hy ((hj x y _).mpr rfl))
  obtain ⟨p,hp,he⟩ := projection H B m j n I
  choose P hP using fun x : X => (hp.1.2 x.val x.property).exists
  have pv (a t) : graphValue E p a t ↔ ∃ x : X, a = x.val ∧ t = P x := by
    constructor
    · intro g
      have ha := ((he a t).mp g).1
      exact ⟨⟨a,ha⟩,rfl,(hp.1.2 _ ha).unique g (hP ⟨a,ha⟩)⟩
    · rintro ⟨x,rfl,rfl⟩
      exact hP x
  have cls (x : X) := ((he _ _).mp (hP x)).2
  have ext (a b : M) : (∀ t, E t a ↔ E t b) → a = b :=
    (FND02.extensionalitySemantics E).mp (H _ ((FND02.memZF _).mpr (.inl rfl))) a b
  have pe (x y : X) : P x = P y ↔ R x y := by
    constructor
    · intro e
      apply (rel x y).mp
      have a := (cls x x).mpr ⟨x.property,(rel x x).mpr (eqv.refl x)⟩
      rw [e] at a
      exact ((cls y x).mp a).2
    · intro r
      apply ext
      intro t
      rw [cls x,cls y]
      exact ⟨fun ⟨ht,k⟩ => ⟨ht,(rel ⟨t,ht⟩ y).mpr (eqv.trans ((rel ⟨t,ht⟩ x).mp k) r)⟩,
        fun ⟨ht,k⟩ => ⟨ht,(rel ⟨t,ht⟩ x).mpr (eqv.trans ((rel ⟨t,ht⟩ y).mp k) (eqv.symm r))⟩⟩
  have ci (x y u v : X) (a : P x = P y) (b : P u = P v) : P (x ⊓ u) = P (y ⊓ v) :=
    (pe _ _).mpr (mi _ _ _ _ ((pe _ _).mp a) ((pe _ _).mp b))
  have cs (x y u v : X) (a : P x = P y) (b : P u = P v) : P (x ⊔ u) = P (y ⊔ v) :=
    (pe _ _).mpr (su _ _ _ _ ((pe _ _).mp a) ((pe _ _).mp b))
  obtain ⟨Q,hr⟩ := (FND02.existsRange E H p).exists
  have hq (t) : E t Q ↔ ∃ x, t = P x := by
    rw [hr]
    constructor
    · rintro ⟨a,g⟩
      obtain ⟨x,_,e⟩ := (pv _ _).mp g
      exact ⟨x,e⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,hP x⟩
  obtain ⟨M',gm,vm⟩ := liftBinary H pv hq m (· ⊓ ·) hm ci
  obtain ⟨J',gj,vj⟩ := liftBinary H pv hq j (· ⊔ ·) hj cs
  obtain ⟨N',gn,vn⟩ := liftUnary H pv hq n (·ᶜ) hn
    (fun x y e => (pe _ _).mpr (co x y ((pe _ _).mp e)))
  have compat (f : M) (F : X → X → X)
      (hf : ∀ (x y : X) t, boolBinaryValue E f x y t ↔ t = (F x y).val)
      (c : ∀ x y u v, R x y → R u v → R (F x u) (F y v))
      (a b d e t s : M) (ha : E a B) (hb : E b B) (hd : E d B) (he' : E e B)
      (ab : idealEquiv E m j n I a b) (de : idealEquiv E m j n I d e)
      (ht : boolBinaryValue E f a d t) (hs : boolBinaryValue E f b e s) :
      idealEquiv E m j n I t s := by
    obtain rfl := (hf ⟨a,ha⟩ ⟨d,hd⟩ _).mp ht
    obtain rfl := (hf ⟨b,hb⟩ ⟨e,he'⟩ _).mp hs
    exact (rel _ _).mpr (c _ _ _ _ ((rel _ _).mp ab) ((rel _ _).mp de))
  have pres (f g : M) (F : X → X → X)
      (hf : ∀ (x y : X) t, boolBinaryValue E f x y t ↔ t = (F x y).val)
      (hg : ∀ (x y : X) t, boolBinaryValue E g (P x) (P y) t ↔ t = P (F x y)) :
      preservesBinary E B f g p := by
    intro a b d u v t _ _ hd hu hv ht
    obtain ⟨x,rfl,rfl⟩ := (pv _ _).mp hu
    obtain ⟨y,rfl,rfl⟩ := (pv _ _).mp hv
    obtain rfl := (hf x y _).mp hd
    exact (hg x y t).mpr ((hp.1.2 _ (F x y).property).unique ht (hP _))
  have zero : P ⊥ = I := by
    apply ext
    intro a
    rw [cls]
    have e (ha : E a B) : idealEquiv E m j n I a (⊥ : X).val ↔ E a I := by
      rw [rel ⟨a,ha⟩ ⊥]
      change D ((⟨a,ha⟩ : X) ∆ ⊥) ↔ _
      rw [symmDiff_bot]
    exact ⟨fun ⟨ha,k⟩ => (e ha).mp k, fun k => ⟨hi.1 _ k,(e (hi.1 _ k)).mpr k⟩⟩
  have ker (a) : graphValue E p a (P ⊥) ↔ E a I := by
    constructor
    · intro g
      obtain ⟨x,rfl,e⟩ := (pv _ _).mp g
      rw [← zero,e]
      exact (cls x x).mpr ⟨x.property,(rel _ _).mpr (eqv.refl _)⟩
    · intro ha
      have t := ha
      rw [← zero] at t
      let x : X := ⟨a,hi.1 _ ha⟩
      exact (pv _ _).mpr ⟨x,rfl,((pe x ⊥).mpr ((rel x ⊥).mp ((cls ⊥ a).mp t).2)).symm⟩
  refine ⟨fun a ha => (rel ⟨a,ha⟩ ⟨a,ha⟩).mpr (eqv.refl _),?_,?_,
    compat m _ hm mi,compat j _ hj su,?_,Q,P ⊥,P ⊤,M',J',N',p,
    transfer P hq gm gj gn vm vj vn ci cs,
    ⟨⟨hp,?_,hz ▸ hP ⊥,ho ▸ hP ⊤,pres m M' _ hm vm,pres j J' _ hj vj⟩,?_⟩,
    hr,fun a c g => ((he a c).mp g).2,?_,zero,ker,?_⟩
  · intro a b ha hb k
    exact (rel ⟨b,hb⟩ ⟨a,ha⟩).mpr (eqv.symm ((rel _ _).mp k))
  · intro a b c ha hb hc r s
    exact (rel ⟨a,ha⟩ ⟨c,hc⟩).mpr
      (eqv.trans ((rel ⟨a,ha⟩ ⟨b,hb⟩).mp r) ((rel ⟨b,hb⟩ ⟨c,hc⟩).mp s))
  · intro a b u v ha hb r hu hv
    obtain rfl := (hn ⟨a,ha⟩ u).mp hu
    obtain rfl := (hn ⟨b,hb⟩ v).mp hv
    exact (rel _ _).mpr (co _ _ ((rel ⟨a,ha⟩ ⟨b,hb⟩).mp r))
  · exact fun _ _ _ g => (hr _).mpr ⟨_,g⟩
  · intro a b u v _ g hu hv
    obtain ⟨x,rfl,rfl⟩ := (pv _ _).mp hu
    obtain rfl := (hn x _).mp g
    exact (vn x v).mpr ((hp.1.2 _ xᶜ.property).unique hv (hP _))
  · intro a b c d g k
    obtain ⟨x,rfl,rfl⟩ := (pv _ _).mp g
    obtain ⟨y,rfl,rfl⟩ := (pv _ _).mp k
    exact (pe x y).trans (rel x y).symm
  · intro hproper e
    apply hproper
    rw [← ho,← ker,e]
    exact hP ⊤

end JointFoundations.BooleanProof
