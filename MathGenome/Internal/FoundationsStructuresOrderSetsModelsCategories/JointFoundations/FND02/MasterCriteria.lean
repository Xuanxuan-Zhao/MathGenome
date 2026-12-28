import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MasterCriteria
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Proper
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.PredenseCriterion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HereditarySize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02
open Core Core.Forcing Core.Omega Core.Truth Codes HProof
open private extSet unionSet power two memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private PartialChoice.maximal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
open private Core.Truth.makeSeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
namespace MasterProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {P R N H k o A B : M}

open Codes.Grid
open private indBy voidEq nextEq closeZero closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))

def Reflects (E : M → M → Prop) (N H : M) [Nonempty (Part E H)] :=
  ∀ {n} (p : Form (Option (Fin n))) (v : Fin n → Part E H),
    (∀ i, E (v i).val N) →
    (∃ x, Core.satisfies (ed E H) p (fun i => i.elim x v)) →
    ∃ x, E x.val N ∧ Core.satisfies (ed E H) p (fun i => i.elim x v)

lemma reflectModel (Z : modelsZF E) (ho : leastInductive E o)
    (K : SyntaxPrograms.{w}) (F G : M) (nf : Core.Forcing.membershipGraph E N F)
    (hg : Core.Forcing.membershipGraph E H G)
    (el : Core.satisfies E (Core.Truth.elementary K.val (0 : Fin 4) 1 2 3) ![N,F,H,G])
    [Nonempty (Part E H)] : incl E N H ∧ Reflects E N H := by
  obtain ⟨D,l,r,_⟩ := K.property E Z o ho
  have C : Context D K.val := ⟨Z,ho,l,r⟩
  unfold Core.Truth.elementary Core.Truth.inclusion at el
  rw [sat_inf,subSpec,withOmega C] at el
  have sub : Sub E false N F N H G H := el.1
  have total : TotalAgreement D K.val false N F N H G H :=
    (agreementSpec C false _ _ _ _ _ _ _ _ _ rfl rfl sub).mp el.2
  have up : incl E N H := sub.2.2.1
  have rel {a b} (g : Core.Forcing.membershipGraph E a b) (x y : Part E a) :
      graphValue E b x.val y.val ↔ ed E a x y := by
    constructor
    · rintro ⟨z,hz,t⟩
      obtain ⟨u,v,_,_,uv,j⟩ := (g z).mp hz
      obtain ⟨e,f⟩ := (pairEquality E Z _ _ _ _ _ _ t j).mp rfl
      exact show E x.val y.val from e.symm ▸ f.symm ▸ uv
    intro h
    obtain ⟨z,t,_⟩ := pairExists E Z x.val y.val
    exact ⟨z,(g z).mpr ⟨_,_,x.property,y.property,h,t⟩,t⟩
  let inc : Part E N → Part E H := fun x => ⟨x.val,up _ x.property⟩
  have agree {α : Type} [Fintype α] (p : Form α) (v : α → Part E N) :
      truth (ed E N) p v ↔ truth (ed E H) p (inc ∘ v) := by
    let e := Fintype.equivFin α
    let f := fun i => (e i).val
    obtain ⟨b,hb,hv⟩ := Core.Truth.makeSeq C (v ∘ e.symm)
    obtain ⟨s,hs,hr⟩ := padTuple C sub.1.1 _ _ hb
    have hv' (i) : graphValue E s (D.ops.num (f i)).val (v i).val := by
      apply (restrictRead hr ((l.lt_num _ _).mpr (e i).isLt) _).mpr
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hv (e i)
    have hs' : finiteSeq E H o s := ⟨hs.1,fun i y h => up _ (hs.2 i y h)⟩
    exact (standardSat E Z o ho D K.val l r N F sub.1 _ (rel nf) p f v s hs hv').symm.trans
      ((total _ ((l.accept_num false 0 _).mpr
        ((treeAgreement.2.2 _ _ _).mpr ⟨_,rfl,formulaAgreement.1 f p⟩)) s hs).trans
        (standardSat E Z o ho D K.val l r H G sub.2.1 _ (rel hg) p f (inc ∘ v) s hs' hv'))
  refine ⟨up,?_⟩
  intro n p v hv ex
  let u : Fin n → Part E N := fun i => ⟨(v i).val,hv i⟩
  let : Nonempty (Part E N) := by
    by_contra h
    exact sub.1.1 (fun x hx => h ⟨⟨x,hx⟩⟩)
  obtain ⟨x,hx⟩ := (sat_ex (E := ed E N) u p).mp
    ((agree (exist p) u).mpr ((sat_ex (E := ed E H) v p).mpr ex))
  refine ⟨inc x,x.property,?_⟩
  have h := (agree p (fun i => i.elim x u)).mp hx
  have e : inc ∘ (fun i : Option (Fin n) => i.elim x u) =
      fun i => i.elim (inc x) v := by funext i; cases i <;> rfl
  rw [e] at h
  exact h


variable {α : Type}
def compF (p r x y : α) : Form α :=
  bex p (Core.eval (some r) v0 (some x) ⊓ Core.eval (some r) v0 (some y))

def antiF (p r a : α) : Form α :=
  ball a (ball (some a) ((Core.eq v1 v0).not.imp (compF (s2 p) (s2 r) v1 v0).not))

def maxF (p r a d : α) : Form α :=
  Core.subset a d ⊓ antiF p r a ⊓
    ball p (bex (some a) (compF (s2 p) (s2 r) v1 v0))

def apart (E : M → M → Prop) (P R A : M) :=
  ∀ x, E x A → ∀ y, E y A → x ≠ y → incompatible E P R x y

lemma antiSpec (v : α → M) (p r a : α) :
    Core.satisfies E (antiF p r a) v ↔ apart E (v p) (v r) (v a) := by
  simp only [antiF,Core.ball,sat_all,sat_imp,memClause,Option.elim,sat_not,sat_eq,
    compF,sat_bex,sat_inf,sat_eval,apart,incompatible,compatible,stronger,ne_eq]

lemma extendDense (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (po : isPreorder E P R) (d : dense E P R B) :
    ∃ A, incl E A B ∧ maximalTest E P R A := by
  obtain ⟨U,hU⟩ := power Z B
  obtain ⟨S,hS⟩ := cut Z U (apart E P R) (antiF (some 0) (some 1) v0) ![P,R]
    (fun x => antiSpec _ _ _ _)
  have spec (a) : E a S ↔ incl E a B ∧ apart E P R a :=
    (hS a).trans (and_congr (hU a) Iff.rfl)
  obtain ⟨e,he⟩ := (emptySetSemantics E).mp (Z _ ((memZF _).mpr (.inr (.inl rfl))))
  have se : E e S := (spec e).mpr ⟨fun x h => (he x h).elim, fun x h => (he x h).elim⟩
  have zorn := (choiceEquivalences E Z).2.2.mpr ac
  have ub (C) (sub : setIncl E C S)
      (ch : ∀ x, E x C → ∀ y, E y C → setIncl E x y ∨ setIncl E y x) :
      ∃ u, E u S ∧ ∀ x, E x C → setIncl E x u := by
    obtain ⟨u,hu⟩ := unionSet Z C
    refine ⟨u,(spec u).mpr ⟨?_,?_⟩,fun x hx y hy => (hu y).mpr ⟨x,hx,hy⟩⟩
    · intro x hx
      obtain ⟨a,ha,h⟩ := (hu x).mp hx
      exact ((spec a).mp (sub a ha)).1 x h
    intro x hx y hy
    obtain ⟨a,ha,xa⟩ := (hu x).mp hx
    obtain ⟨b,hb,yb⟩ := (hu y).mp hy
    rcases ch a ha b hb with h|h
    · exact ((spec b).mp (sub b hb)).2 x (h x xa) y yb
    exact ((spec a).mp (sub a ha)).2 x xa y (h y yb)
  obtain ⟨a,ha,m⟩ := PartialChoice.maximal Z zorn S ⟨e,se⟩ ub
  obtain ⟨ab,aa⟩ := (spec a).mp ha
  have ap : incl E a P := fun x h => d.1 x (ab x h)
  refine ⟨a,ab,⟨ap,fun x y hx hy => aa x hx y hy⟩,ap,?_⟩
  intro q hq
  obtain ⟨p,hp,pq⟩ := d.2 q hq
  have pp := d.1 p hp
  by_contra bad
  have no (x) (hx : E x a) : incompatible E P R p x := by
    rintro ⟨t,ht,tp,tx⟩
    exact bad ⟨x,hx,t,ht,po.2.2.2 t p q ht pp hq tp pq,tx⟩
  obtain ⟨b,hb⟩ := cut Z B (fun x => E x a ∨ x = p)
    (mem v0 (some 0) ⊔ Core.eq v0 (some 1)) ![a,p] (fun x => sat_or ..)
  have bs : E b S := by
    refine (spec b).mpr ⟨fun x h => ((hb x).mp h).1,?_⟩
    intro x hx y hy ne
    rcases ((hb x).mp hx).2 with h|rfl <;> rcases ((hb y).mp hy).2 with g|rfl
    · exact aa x h y g ne
    · rintro ⟨t,ht,tx,ty⟩
      exact no x h ⟨t,ht,ty,tx⟩
    · exact no y g
    exact (ne rfl).elim
  have eq := m b bs (fun x h => (hb x).mpr ⟨ab x h,.inl h⟩)
  exact no p (eq.symm ▸ (hb p).mpr ⟨hp,.inr rfl⟩) ⟨p,pp,po.2.2.1 p pp,po.2.2.1 p pp⟩


section Level
variable (D : Data E k o) (Lh : ∀ x, E x H ↔ good E k x)
include D Lh
local notation "U" => Part E H
local notation "J" => ed E H

lemma subH (ha : E A H) (i : incl E B A) : E B H :=
  close D Lh (sub D i (sm D Lh ha)) fun _ h => tr D Lh _ ha _ (i _ h)

lemma compH (p r x y : U) :
    compatible J p r x y ↔ compatible E p.val r.val x.val y.val := by
  simp only [compatible,stronger,valueIff D Lh]
  constructor
  · rintro ⟨a,h,g⟩
    exact ⟨a.val,h,g⟩
  rintro ⟨a,h,g⟩
  exact ⟨⟨a,tr D Lh _ p.property _ h⟩,h,g⟩

variable [Nonempty (Part E H)]
lemma maxSpec (v : α → U) (p r a d : α) (dp : incl E (v d).val (v p).val) :
    Core.satisfies J (maxF p r a d) v ↔ incl E (v a).val (v d).val ∧
      maximalTest E (v p).val (v r).val (v a).val := by
  have c (u : Option (Option α) → U) :
      Core.satisfies J (compF (s2 p) (s2 r) v1 v0) u ↔
      compatible J (u (s2 p)) (u (s2 r)) (u v1) (u v0) := by
    simp only [compF,sat_bex,sat_inf,sat_eval,Option.elim,compatible,stronger]
  simp only [maxF,sat_inf,antiSpec,Core.subset,Core.ball,sat_all,sat_imp,memClause,
    sat_bex,c,Option.elim]
  let lift (b : U) (x : M) (h : E x b.val) : U := ⟨x,tr D Lh _ b.property _ h⟩
  constructor
  · rintro ⟨⟨i,j⟩,t⟩
    have ad : incl E (v a).val (v d).val := fun x h => i (lift (v a) x h) h
    have ap : incl E (v a).val (v p).val := fun x h => dp x (ad x h)
    refine ⟨ad,⟨ap,?_⟩,ap,?_⟩
    · intro x y hx hy ne g
      exact j (lift (v a) x hx) hx (lift (v a) y hy) hy
        (fun e => ne (congrArg Subtype.val e)) ((compH D Lh ..).mpr g)
    intro x hx
    obtain ⟨b,hb,g⟩ := t (lift (v p) x hx) hx
    exact ⟨b.val,hb,(compH D Lh ..).mp g⟩
  rintro ⟨i,⟨_,j⟩,_,t⟩
  refine ⟨⟨fun x h => i x.val h,?_⟩,?_⟩
  · intro x hx y hy ne g
    exact j _ _ hx hy (fun e => ne (Subtype.ext e)) ((compH D Lh ..).mp g)
  intro x hx
  obtain ⟨b,hb,g⟩ := t x.val hx
  exact ⟨lift (v a) b hb,hb,(compH D Lh ..).mpr g⟩


variable (up : incl E N H) (rf : Reflects E N H)
include up rf
omit D Lh [Nonempty M] in
lemma witness {n} (v : Fin n → M) (hv : ∀ i, E (v i) N)
    (p : Form (Option (Fin n))) (B : M → Prop)
    (spec : ∀ x : U, Core.satisfies J p (fun i => i.elim x
      (fun j => ⟨v j,up _ (hv j)⟩)) ↔ B x.val)
    {a} (ha : E a H) (b : B a) : ∃ x, E x N ∧ B x := by
  obtain ⟨x,hx,h⟩ := rf p (fun j => ⟨v j,up _ (hv j)⟩) hv
    ⟨⟨a,ha⟩,(spec _).mpr b⟩
  exact ⟨x.val,hx,(spec x).mp h⟩

lemma maxIn (pn : E P N) (rn : E R N) (bn : E B N)
    (po : isPreorder E P R) (d : dense E P R B) :
    ∃ a, E a N ∧ incl E a B ∧ maximalTest E P R a := by
  obtain ⟨a,i,h⟩ := extendDense D.z D.ac po d
  refine witness up rf ![P,R,B] ?_ (maxF (some 0) (some 1) v0 (some 2))
    _ ?_ (subH D Lh (up _ bn) i) ⟨i,h⟩
  · exact Fin.cases pn (Fin.cases rn (Fin.cases bn (fun i => i.elim0)))
  intro x
  exact maxSpec D Lh _ _ _ _ _ d.1


omit D Lh up rf in
lemma inter (Z : modelsZF E) (a n : M) : ∃ i, ∀ x, E x i ↔ E x a ∧ E x n :=
  cut Z a (fun x => E x n) (mem v0 (some 0)) ![n] (fun _ => Iff.rfl)

omit up rf in
lemma downSpec (v : α → U) (p r a b : α) :
    Core.satisfies J (Core.univ ((mem v0 (some b)).iff
      (mem v0 (some p) ⊓ bex (some a) (Core.eval (s2 r) v1 v0)))) v ↔
    ∀ x, E x (v b).val ↔ E x (v p).val ∧ ∃ y, E y (v a).val ∧
      stronger E (v r).val x y := by
  simp only [sat_all,sat_iff,memClause,sat_inf,sat_bex,sat_eval,Option.elim,valueIff D Lh]
  constructor
  · intro h x
    constructor
    · intro hx
      obtain ⟨i,y,j,g⟩ := (h ⟨x,tr D Lh _ (v b).property _ hx⟩).mp hx
      exact ⟨i,y.val,j,g⟩
    rintro ⟨i,y,j,g⟩
    exact (h ⟨x,tr D Lh _ (v p).property _ i⟩).mpr
      ⟨i,⟨y,tr D Lh _ (v a).property _ j⟩,j,g⟩
  intro h x
  constructor
  · intro hx
    obtain ⟨i,y,j,g⟩ := (h x.val).mp hx
    exact ⟨i,⟨y,tr D Lh _ (v a).property _ j⟩,j,g⟩
  rintro ⟨i,y,j,g⟩
  exact (h x.val).mpr ⟨i,y.val,j,g⟩

lemma downIn (pn : E P N) (rn : E R N) (an : E A N) :
    ∃ b, E b N ∧ ∀ x, E x b ↔ E x P ∧ ∃ y, E y A ∧ stronger E R x y := by
  obtain ⟨b,hb⟩ := cut D.z P (fun x => ∃ y, E y A ∧ stronger E R x y)
    (bex (some 0) (Core.eval (s2 1) v1 v0)) ![A,R] (by
      intro x
      simp only [sat_bex,sat_eval,Option.elim]
      rfl)
  refine witness up rf ![P,R,A] ?_ (Core.univ ((mem v0 v1).iff
    (mem v0 (s2 0) ⊓ bex (s2 2) (Core.eval (s3 1) v1 v0)))) _
      ?_ (subH D Lh (up _ pn) (B := b) (fun x h => ((hb x).mp h).1)) hb
  · exact Fin.cases pn (Fin.cases rn (Fin.cases an (fun i => i.elim0)))
  intro x
  exact downSpec D Lh _ (some 0) (some 1) (some 2) v0

lemma aboveIn (rn : E R N) (an : E A N) {x y} (xn : E x N) (ya : E y A)
    (xy : stronger E R x y) : ∃ z, E z N ∧ E z A ∧ stronger E R x z := by
  refine witness up rf ![R,A,x] ?_ (mem v0 (some 1) ⊓ Core.eval (some 0) (some 2) v0)
    _ ?_ (tr D Lh _ (up _ an) _ ya) ⟨ya,xy⟩
  · exact Fin.cases rn (Fin.cases an (Fin.cases xn (fun i => i.elim0)))
  intro b
  simp only [sat_inf,memClause,sat_eval,Option.elim,valueIff D Lh]
  rfl

lemma equivalence (pn : E P N) (rn : E R N) (po : isPreorder E P R) {q} (hq : E q P) :
    master E P R N q ↔ testsIn E N (maximalTest E P R) (fun I => predenseBelow E P R I q) := by
  have trans := po.2.2.2
  constructor
  · intro h a an ma
    obtain ⟨b,bn,hb⟩ := downIn D Lh up rf pn rn an
    have bp : incl E b P := fun x hx => ((hb x).mp hx).1
    have d : dense E P R b := by
      refine ⟨bp,?_⟩
      intro x hx
      obtain ⟨y,hy,t,ht,tx,ty⟩ := ma.2.2 x hx
      exact ⟨t,(hb t).mpr ⟨ht,y,hy,ty⟩,tx⟩
    have op : Core.Forcing.isOpen E P R b := by
      refine ⟨bp,?_⟩
      intro x y hx hy yx
      obtain ⟨xp,z,za,xz⟩ := (hb x).mp hx
      exact (hb y).mpr ⟨hy,z,za,trans y x z hy xp (ma.1.1 z za) yx xz⟩
    obtain ⟨i,hi,pr⟩ := h.2 b bn d op
    obtain ⟨j,hj⟩ := inter D.z a N
    refine ⟨j,hj,fun x hx => ma.1.1 x ((hj x).mp hx).1,hq,?_⟩
    intro x hx xq
    obtain ⟨y,yi,t,ht,tx,ty⟩ := pr.2.2 x hx xq
    obtain ⟨yb,yn⟩ := (hi y).mp yi
    obtain ⟨yp,z,za,yz⟩ := (hb y).mp yb
    obtain ⟨w,wn,wa,yw⟩ := aboveIn D Lh up rf rn an yn za yz
    exact ⟨w,(hj w).mpr ⟨wa,wn⟩,t,ht,tx,trans t y w ht yp (ma.1.1 w wa) ty yw⟩
  intro test
  refine ⟨hq,?_⟩
  intro b bn d _
  obtain ⟨a,an,i,m⟩ := maxIn D Lh up rf pn rn bn po d
  obtain ⟨j,hj,pr⟩ := test a an m
  obtain ⟨s,hs⟩ := inter D.z b N
  refine ⟨s,hs,fun x hx => d.1 x ((hs x).mp hx).1,hq,?_⟩
  intro x hx xq
  obtain ⟨y,hy,g⟩ := pr.2.2 x hx xq
  obtain ⟨ya,yn⟩ := (hj y).mp hy
  exact ⟨y,(hs y).mpr ⟨i y ya,yn⟩,g⟩


omit up rf [Nonempty (Part E H)] in
lemma omegaH : E o H :=
  (Lh o).mpr (covered D (ordMember D.hk.1 D.lt).1 (fun _ e => e) (omegaSmall D))

omit up rf [Nonempty (Part E H)] in
lemma voidH (x : U) : voidSet J x ↔ voidSet E x.val :=
  ⟨fun h t ht => h ⟨t,tr D Lh _ x.property _ ht⟩ ht,fun h t => h t.val⟩

omit up rf [Nonempty (Part E H)] in
lemma nextH (x y : U) : nextSet J x y ↔ nextSet E x.val y.val := by
  constructor
  · intro h t
    constructor
    · intro ht
      exact ((h ⟨t,tr D Lh _ y.property _ ht⟩).mp ht).imp id (congrArg Subtype.val)
    · rintro (ht|rfl)
      · exact (h ⟨t,tr D Lh _ x.property _ ht⟩).mpr (.inl ht)
      exact (h x).mpr (.inr rfl)
  intro h t
  exact (h t.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)

omit up rf [Nonempty (Part E H)] in
lemma indH (a : U) : Omega.inductiveSet J a ↔ Omega.inductiveSet E a.val := by
  let lift (x) (hx : E x a.val) : U := ⟨x,tr D Lh _ a.property _ hx⟩
  constructor
  · rintro ⟨⟨z,hz,e⟩,s⟩
    refine ⟨⟨z.val,hz,(voidH D Lh z).mp e⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,g⟩ := s (lift x hx) hx
    exact ⟨y.val,hy,(nextH D Lh _ _).mp g⟩
  rintro ⟨⟨z,hz,e⟩,s⟩
  refine ⟨⟨lift z hz,hz,(voidH D Lh _).mpr e⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,g⟩ := s x.val hx
  exact ⟨lift y hy,hy,(nextH D Lh _ _).mpr g⟩

omit up rf in
lemma omegaReal (v : α → U) (a : α) :
    Core.satisfies J (omegaForm a) v ↔ (v a).val = o := by
  have h : Core.satisfies J (omegaForm a) v ↔ leastInductive J (v a) := by
    simp only [omegaForm,inductiveForm,Core.ball,Core.subset,sat_all,sat_imp,sat_inf,
      sat_bex,sat_empty,Compiler.sat_succ,memClause,Option.elim,leastInductive,Omega.inductiveSet,incl]
  rw [h]
  constructor
  · intro l
    have i := l.2 ⟨o,omegaH D Lh⟩ ((indH D Lh _).mpr D.ho.1)
    exact extSet D.z fun t =>
      ⟨fun ht => i ⟨t,tr D Lh _ (v a).property _ ht⟩ ht,
        D.ho.2 _ ((indH D Lh _).mp l.1) t⟩
  intro e
  refine ⟨(indH D Lh _).mpr (e.symm ▸ D.ho.1),?_⟩
  intro b hb t ht
  exact D.ho.2 _ ((indH D Lh _).mp hb) t.val (e ▸ (show E t.val (v a).val from ht))

lemma omegaIn : E o N ∧ incl E o N := by
  have on : E o N := by
    obtain ⟨x,hx,ex⟩ := witness up rf (Fin.elim0 : Fin 0 → M) (fun i => i.elim0)
      (omegaForm v0) (fun x => x = o) (fun x => omegaReal D Lh _ _) (omegaH D Lh) rfl
    exact ex ▸ hx
  refine ⟨on,indBy D.z D.ho (fun x => E x N) (mem v0 (some 0)) ![N]
    (fun x => Iff.rfl) ?_ ?_⟩
  · intro z hz
    obtain ⟨x,hx,g⟩ := witness up rf (Fin.elim0 : Fin 0 → M) (fun i => i.elim0)
      (Core.empty v0) (voidSet E) (fun x => (sat_empty ..).trans (voidH D Lh x))
      (tr D Lh _ (omegaH D Lh) _ (closeZero D.z D.ho.1 hz)) hz
    exact voidEq D.z g hz ▸ hx
  intro x y xo s xn
  obtain ⟨t,ht,g⟩ := witness up rf ![x] (Fin.cases xn (fun i => i.elim0))
    (Core.successor (some 0) v0) (nextSet E x)
    (fun t => (Compiler.sat_succ ..).trans (nextH D Lh _ t))
    (tr D Lh _ (omegaH D Lh) _ (closeNext D.z D.ho.1 xo s)) s
  exact nextEq D.z g s ▸ ht


def injectionF (f a w : α) : Form α :=
  Core.ball a (bex (some w) (Core.eval (s2 f) v1 v0)) ⊓
    Core.univ (Core.univ (Core.univ
      ((Core.eval (s3 f) v2 v0 ⊓ Core.eval (s3 f) v1 v0).imp (Core.eq v2 v1))))

omit up rf in
lemma injectionSpec (v : α → U) (f a w : α) :
    Core.satisfies J (injectionF f a w) v ↔
      (∀ x : U, J x (v a) → ∃ n : U, J n (v w) ∧ graphValue E (v f).val x.val n.val) ∧
      ∀ x y n : U, graphValue E (v f).val x.val n.val ∧ graphValue E (v f).val y.val n.val →
        x = y := by
  simp only [injectionF,Core.ball,sat_all,sat_imp,sat_inf,memClause,sat_bex,sat_eval,
    sat_eq,Option.elim,valueIff D Lh]

lemma countableIn (an : E A N) (ct : atMostCountable E A) : incl E A N := by
  obtain ⟨w,hw,f,hf,r,i⟩ := ct
  have e : w = o := extSet D.z fun x => ⟨hw.2 _ D.ho.1 x,D.ho.2 _ hw.1 x⟩
  subst w
  obtain ⟨on,oi⟩ := omegaIn D Lh up rf
  have ah := up _ an
  have oh := up _ on
  have fh : E f H := by
    apply close D Lh (graphSmall D hf (sm D Lh ah))
    intro z hz
    obtain ⟨x,hx,y,p⟩ := hf.2 z hz
    have xh := tr D Lh _ ah _ hx
    have yh := tr D Lh _ oh _ (r x y ⟨z,hz,p⟩)
    obtain ⟨s,hs,t,ht,u⟩ := p
    exact pairIn D Lh (pairIn D Lh xh xh hs) (pairIn D Lh xh yh ht) u
  let v : Fin 2 → U := ![⟨A,ah⟩,⟨o,oh⟩]
  have vn : ∀ j, E (v j).val N := Fin.cases an (Fin.cases on (fun j => j.elim0))
  let p := injectionF (v0 : Option (Fin 2)) (some 0) (some 1)
  have ex : ∃ g : U, Core.satisfies J p (fun j => j.elim g v) := by
    refine ⟨⟨f,fh⟩,(injectionSpec D Lh _ _ _ _).mpr ⟨?_,?_⟩⟩
    · intro x hx
      obtain ⟨n,g⟩ := (hf.1.1 x.val).mp hx
      exact ⟨⟨n,tr D Lh _ oh _ (r _ _ g)⟩,r _ _ g,g⟩
    rintro x y n ⟨h,g⟩
    exact Subtype.ext (i _ _ _ h g)
  obtain ⟨g,gn,hg⟩ := rf p v vn ex
  obtain ⟨total,inj⟩ := (injectionSpec D Lh _ v0 (some 0) (some 1)).mp hg
  intro x hx
  let b : U := ⟨x,tr D Lh _ ah _ hx⟩
  obtain ⟨n,hn,t⟩ := total b hx
  obtain ⟨y,yn,gy⟩ := witness up rf ![g.val,n.val]
    (Fin.cases gn (Fin.cases (oi n.val hn) (fun j => j.elim0)))
    (Core.eval (some 0) v0 (some 1)) (fun y => graphValue E g.val y n.val)
    (fun y => (sat_eval ..).trans (valueIff D Lh _ _ _)) b.property t
  have e : x = y := congrArg Subtype.val (inj b ⟨y,up _ yn⟩ n ⟨t,gy⟩)
  exact e.symm ▸ yn
end Level


lemma structural (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (K : SyntaxPrograms.{w}) (po : isPreorder E P R)
    (ho : leastInductive E o) (ok : E o k)
    (reg : Core.satisfies E (Core.regularCardinal (0 : Fin 1)) ![k])
    (model : properModel E K P R k N) {q} (hq : E q P) :
    (∀ A, E A N → atMostCountable E A → incl E A N) ∧
    (master E P R N q ↔ testsIn E N (maximalTest E P R) (fun I => predenseBelow E P R I q)) ∧
    (ccc E P R → master E P R N q) := by
  obtain ⟨inf,cf⟩ := (cofinalRealize E ![k] 0 0).2.2.mp reg
  have D : Data E k o := ⟨Z,ac,((sizeRealize E ![k] 0 0).2.2.2.mp inf).1,ho,ok,cf⟩
  obtain ⟨pn,rn,_,h,f,g,hh,nf,hg,el⟩ := model
  obtain ⟨l,Lh⟩ := level D
  have e : h = l := (levelReal D Lh ![k,h] 0 1 rfl).mp hh
  subst h
  let _ : Nonempty (Part E l) := ⟨⟨o,omegaH D Lh⟩⟩
  obtain ⟨up,rf⟩ := reflectModel Z ho K f g nf hg el
  have eq := equivalence D Lh up rf pn rn po hq
  refine ⟨fun _ => countableIn D Lh up rf,eq,?_⟩
  intro cc
  apply eq.mpr
  intro a an ma
  have sub := countableIn D Lh up rf an (cc a ma.1)
  exact ⟨a,fun x => ⟨fun hx => ⟨hx,sub x hx⟩,And.left⟩,ma.1.1,hq,fun x hx _ => ma.2.2 x hx⟩

lemma forceTestsOfHit {q t} (hq : E q P)
    (C : Atomic.Codes) (L : Names.Codes) (laws : Names.laws E L)
    (hit : ∀ i d g, incl E i P → E q P → Names.check E L t i d → Names.generic E L t P g →
      (predenseBelow E P R i q ↔ meetForcing E C P R d g q))
    (T : M → Prop) (sub : ∀ a, T a → incl E a P) :
    testsIn E N T (fun I => predenseBelow E P R I q) ↔
      testsIn E N T (forcedHit E C L P R t q) := by
  unfold testsIn
  refine forall_congr' fun a => imp_congr Iff.rfl (imp_congr_right fun h =>
    exists_congr fun i => and_congr_right fun hi => ?_)
  have ip : incl E i P := fun x hx => sub a h x ((hi x).mp hx).1
  constructor
  · intro pr
    obtain ⟨d,hd,_⟩ := (laws.2.2.1 t).1 i
    obtain ⟨g,hg,_⟩ := (laws.2.2.2.1 t).1 P
    exact ⟨d,g,hd,hg,(hit i d g ip hq hd hg).mp pr⟩
  rintro ⟨d,g,hd,hg,m⟩
  exact (hit i d g ip hq hd hg).mpr m

lemma forceTests {q t} (pos : isForcing E P R t) (hq : E q P)
    (C : Atomic.Codes) (L : Names.Codes) (c : criterion E C L)
    (T : M → Prop) (sub : ∀ a, T a → incl E a P) :
    testsIn E N T (fun I => predenseBelow E P R I q) ↔
      testsIn E N T (forcedHit E C L P R t q) :=
  forceTestsOfHit hq C L c.2.1 (fun i d g => c.2.2 P R t i q d g pos) T sub

end MasterProof
open MasterProof

theorem masterPreorderCriteria : Specs.JointFoundations.FND02.masterPreorderCriteria_type.{w} := by
  intro M _ E Z ac K P R t pos
  have prop : ccc E P R → proper E K P R := by
    intro cc
    obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E Z
    have nat := omegaOrder E Z o ho
    have ord := ordOfTransitiveMembers Z (a := o) nat.1 (fun x hx => (nat.2 x hx).1)
    refine ⟨o,(ordinalRealize E ![o] 0).2.1.mpr ord,?_⟩
    intro k ok reg N model p hp _
    exact ⟨p,(structural Z ac K pos.1 ho ok reg model hp).2.2 cc,pos.1.2.2.1 p hp⟩
  refine ⟨prop,?_⟩
  intro o k N q ho ok reg model hq
  obtain ⟨cnt,eq,cc⟩ := structural Z ac K pos.1 ho ok reg model hq
  refine ⟨cnt,eq,?_,cc,prop⟩
  intro C L c T ht
  have hit := fun i d g => c.2.2 P R t i q d g pos
  rcases ht with rfl|rfl
  · refine Iff.trans ?_ (forceTestsOfHit hq C L c.2.1 hit _ (fun a h => h.1.1))
    exact ⟨fun m a ha h => m.2 a ha h.1 h.2,fun h => ⟨hq,fun a ha d op => h a ha ⟨d,op⟩⟩⟩
  exact eq.trans (forceTestsOfHit hq C L c.2.1 hit _ (fun a h => h.1.1))

theorem genericMasterPreorder : Specs.JointFoundations.FND02.genericMasterPreorder_type.{u} := by
  obtain ⟨C,L,S,sz,amb,h⟩ := predensePreorderCriterion.{u}
  refine ⟨C,L,amb,?_⟩
  intro W _ tr E Z ac
  obtain ⟨c,hit⟩ := h W tr (fun σ hs => Z σ (sz hs))
  refine ⟨c,?_⟩
  intro K P R t o k N q pos ho ok reg model m G gen qg a an test
  have pr : ∃ i, (∀ x, E x i ↔ E x a ∧ E x N) ∧ predenseBelow E P R i q := by
    rcases test with d|ma
    · exact m.2 a an d.1 d.2
    exact ((structural Z ac K pos.1 ho ok reg model m.1).2.1.mp m) a an ma
  obtain ⟨i,hi,p⟩ := pr
  obtain ⟨x,xg,xi⟩ := (hit P R t i pos p.1 G gen).mpr ⟨q,qg,p⟩
  exact ⟨x,xg,(hi ⟨x,tr _ i.property _ xi⟩).mp xi⟩

theorem masterCriteria : Specs.JointFoundations.FND02.masterCriteria_type.{w} := by
  intro M _ E Z ac K P R t pos
  obtain ⟨prop,tests⟩ := masterPreorderCriteria E Z ac K P R t ⟨pos.1.1,pos.2⟩
  refine ⟨prop,?_⟩
  intro o k N q ho ok reg model hq
  obtain ⟨cnt,eq,_,cc,_⟩ := tests o k N q ho ok reg model hq
  refine ⟨cnt,eq,?_,cc,prop⟩
  intro C L c T ht
  rcases ht with rfl|rfl
  · refine Iff.trans ?_ (forceTests pos hq C L c _ (fun a h => h.1.1))
    exact ⟨fun m a ha h => m.2 a ha h.1 h.2,fun h => ⟨hq,fun a ha d op => h a ha ⟨d,op⟩⟩⟩
  exact eq.trans (forceTests pos hq C L c _ (fun a h => h.1.1))

theorem genericMaster : Specs.JointFoundations.FND02.genericMaster_type.{u} := by
  obtain ⟨C,L,S,sz,amb,h⟩ := predenseCriterion.{u}
  refine ⟨C,L,amb,?_⟩
  intro W _ tr E Z ac
  obtain ⟨c,hit⟩ := h W tr (fun σ hs => Z σ (sz hs))
  refine ⟨c,?_⟩
  intro K P R t o k N q pos ho ok reg model m G gen qg a an test
  have pr : ∃ i, (∀ x, E x i ↔ E x a ∧ E x N) ∧ predenseBelow E P R i q := by
    rcases test with d|ma
    · exact m.2 a an d.1 d.2
    exact ((structural Z ac K pos.1.1 ho ok reg model m.1).2.1.mp m) a an ma
  obtain ⟨i,hi,p⟩ := pr
  obtain ⟨x,xg,xi⟩ := (hit P R t i pos p.1 G gen).mpr ⟨q,qg,p⟩
  exact ⟨x,xg,(hi ⟨x,tr _ i.property _ xi⟩).mp xi⟩

end JointFoundations.FND02

