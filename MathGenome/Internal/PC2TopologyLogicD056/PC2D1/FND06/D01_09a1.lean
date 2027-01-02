import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09a1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SeedOrdinal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Mostowski
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Measure
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u v w
namespace PC2D1.FND06.D01_09a1
noncomputable section
section
variable {M : Type u} {Q : Type v} {B : Base M Q}
    (H : Fragment B) (E : Short B) (rank : Rep B → Ordinal.{w})

include H in
theorem represent : Representation E rank := by
  have L := laws H E rank
  obtain ⟨c,j,hc,hj,el,_⟩ := L.embedding
  obtain ⟨I,hi⟩ := SeedOrdinal.seeds H E rank c j hc hj
  exact ⟨L,j,I,el,hi⟩

/-- At length m+2 only enforce the descent at m. A common branch enforces every edge. -/
theorem founded (wf : WellFounded B.s) (C : ExternalComplete E) (L : Laws E rank) :
    WellFounded (edge E rank) := by
  rw [wellFounded_iff_isEmpty_descending_chain] at wf ⊢
  constructor
  rintro ⟨f,hf⟩
  have ex (n : ℕ) : ∃ x, name E rank x = f n := by
    obtain ⟨x,hx⟩ := (f n).property
    exact ⟨x,Subtype.ext hx⟩
  choose x hx using ex
  let b := fun n => (x n).2
  have test (m : ℕ) : ∃ A : B.Input,
      tuple B.large.pair m (fun i => b i.val) ∈ E.image A ∧
      ∀ t : Fin (m+1) → B.K, tuple B.small.pair m t ∈ A.val →
        ∀ n : ℕ, ∀ h : n+1 = m,
          B.s (value (x (n+1)).1 (t ⟨n+1,by omega⟩)) (value (x n).1 (t ⟨n,by omega⟩)) := by
    cases m with
    | zero =>
      obtain ⟨A,_,d⟩ := E.laws.top 1
      exact ⟨A,(d _).mp trivial,fun _ _ _ h => by omega⟩
    | succ m =>
      have h := hf m
      rw [← hx,← hx,L.member] at h
      obtain ⟨D,p,q⟩ := h
      let i : Fin 2 → Fin (m+2) := ![⟨m+1,by omega⟩,⟨m,by omega⟩]
      obtain ⟨A,a,d⟩ := E.laws.subst p i
      have eq : (fun j : Fin (m+2) => b j.val) ∘ i = ![(x (m+1)).2,(x m).2] := by
        funext j
        refine Fin.cases rfl (fun k => ?_) j
        have : k = 0 := Subsingleton.elim _ _
        subst k
        rfl
      refine ⟨A,(d _).mp (show D (_ ∘ i) from eq.symm ▸ q),fun t ht n hn => ?_⟩
      have en : n = m := by omega
      subst n
      exact (a t).mpr ht
  choose A ha using test
  obtain ⟨t,ht⟩ := C A ⟨b,fun n => (ha n).1⟩
  exact wf.false ⟨fun n => value (x n).1 (t n),fun n =>
    (ha (n+1)).2 _ (ht _) n rfl⟩

theorem ultrapowerTheorem : general.{u,v,w} := by
  intro M Q B H E rank
  have r := represent H E rank
  exact ⟨r,fun wf C => founded E rank wf C r.1⟩

open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem transitiveCollapse : collapse.{u,v,w} := by
  intro M Q B H wf ext E rank C
  obtain ⟨⟨_,j,_,el,_⟩,W⟩ := ultrapowerTheorem H E rank
  letI : Nonempty Q := ⟨B.cut⟩
  letI : Nonempty (Ult E rank) := ⟨j B.cut⟩
  let p : TupleForm 1 := Core.univ (Core.univ ((Core.univ
    ((Core.mem none (some (some none))).iff (Core.mem none (some none)))).imp
      (Core.eq (some none) none)))
  have t := el p (fun _ => B.cut)
  simp only [p,Core.satisfies,univClause,Formula.realize_imp,Formula.realize_iff,
    memReal,eqReal,Option.elim] at t
  obtain ⟨T,c,h,i,_⟩ := Mostowski.externalCollapse _ (W wf C) (t.mp ext)
  exact ⟨T,c,h,i⟩
end

open Core Reflection ExtenderTruth.Codes
open private extSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval indBy closeNext closeZero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

local notation "z0" => none
local notation "z1" => some none
local notation "z2" => some (some none)
local notation "s1" x:max => some x
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))
local macro "decodeSet" : tactic => `(tactic|
  simp only [Core.satisfies, Core.ball, Core.bex, univClause, existClause,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, Formula.realize_not,
    memReal, eqReal, realEval, Option.elim, Function.comp_apply] at *)

section
variable {M : Type u} [Nonempty M] {N : Type v} [Nonempty N]
  {r : M → M → Prop} {s : N → N → Prop} {k U : M} {j : M → N}
  (H : modelsZF r) (el : SetTheory.elementary r s j) {z : N}
  (hz : s z (j k)) (extra : ∀ x, r x k → j x ≠ z)
  (small : ∀ a, r a k → ∀ y, s y (j a) → ∃ i, r i a ∧ j i = y)
  (trace : ∀ a, r a U ↔ Core.boolSubset r a k ∧ s z (j a))

include el small in
theorem noNew {a b : M} (hb : r b k) (e : sameSize r a b) (x : N) (hx : s x (j a)) :
    ∃ i, r i a ∧ j i = x := by
  obtain ⟨f,g,l,inj⟩ := e
  have d : ∀ t, r t a → ∃ i, r i b ∧ ∀ u, graphValue r f u i → u = t := by
    intro t ht
    obtain ⟨i,hi⟩ := (g.1.1 t).mp ht
    exact ⟨i,(l i).mpr ⟨t,hi⟩,fun u hu => inj u t i hu hi⟩
  have t := el (Core.ball (0 : Fin 3) (Core.bex (s1 1)
    (Core.univ ((Core.eval (s3 2) z0 z1).imp (Core.eq z0 z2))))) ![a,b,f]
  decodeSet
  obtain ⟨y,hy,h⟩ := t.mp d x hx
  obtain ⟨i,hi,rfl⟩ := small b hb y hy
  obtain ⟨u,hu⟩ := (l i).mp hi
  have m := el (Core.eval (0 : Fin 3) 1 2) ![f,u,i]
  decodeSet
  exact ⟨u,(g.1.1 u).mpr ⟨_,hu⟩,h _ (m.mp hu)⟩

include H el hz extra small trace in
theorem derived (ok : isOrdSet r k) : isInitial r k ∧ Core.measureOn r k U := by
  refine ⟨⟨ok,fun b hb e => ?_⟩,⟨⟨⟨⟨fun a ha => ((trace a).mp ha).1,
    (trace k).mpr ⟨fun _ => id,hz⟩,?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · obtain ⟨i,hi,h⟩ := noNew el small hb e z hz
    exact extra i hi h
  · intro a b ha hb sub
    have t := el (Core.ball (0 : Fin 2) (Core.mem z0 (s1 1))) ![a,b]
    decodeSet
    exact (trace b).mpr ⟨hb,t.mp sub z ((trace a).mp ha).2⟩
  · intro a b ha hb
    obtain ⟨c,hc⟩ := cut H a (fun x => r x b) (k := 1)
      (Core.mem none (some 0)) (fun _ => b) (fun _ => Iff.rfl)
    have t := el (Core.univ ((Core.mem z0 (s1 (0 : Fin 3))).iff
      (Core.mem z0 (s1 1) ⊓ Core.mem z0 (s1 2)))) ![c,a,b]
    decodeSet
    exact ⟨c,(trace c).mpr ⟨fun x hx => ((trace a).mp ha).1 x ((hc x).mp hx).1,
      (t.mp hc z).mpr ⟨((trace a).mp ha).2,((trace b).mp hb).2⟩⟩,hc⟩
  · intro a ha
    have t := el (Core.exist (Core.mem z0 (s1 (0 : Fin 1)))) (fun _ => a)
    decodeSet
    exact t.mpr ⟨z,((trace a).mp ha).2⟩
  · intro F hf sub
    apply extSet H
    intro a
    refine ⟨fun ha => (trace a).mpr ⟨hf.1.1 a ha,?_⟩,sub a⟩
    by_contra hna
    obtain ⟨b,hb⟩ := cut H k (fun x => ¬ r x a) (k := 1)
      (Core.mem none (some 0)).not (fun _ => a) (by intro; decodeSet)
    have t := el (Core.univ ((Core.mem z0 (s1 (0 : Fin 3))).iff
      (Core.mem z0 (s1 1) ⊓ (Core.mem z0 (s1 2)).not))) ![b,k,a]
    decodeSet
    have bu := (trace b).mpr ⟨fun x hx => ((hb x).mp hx).1,(t.mp hb z).mpr ⟨hz,hna⟩⟩
    obtain ⟨c,hc,eqc⟩ := hf.1.2.2.2 a b ha (sub b bu)
    obtain ⟨x,hx⟩ := hf.2 c hc
    exact ((hb x).mp ((eqc x).mp hx).2).2 ((eqc x).mp hx).1
  · intro x hx a sing ha
    have t := el (Core.univ ((Core.mem z0 (s1 (0 : Fin 2))).iff (Core.eq z0 (s1 1)))) ![a,x]
    decodeSet
    exact extra x hx ((t.mp sing z).mp ((trace a).mp ha).2).symm
  · rintro A sub ⟨b,hb,card⟩
    have c : isCardOf r A b :=
      (sizeRealize r (fun i : Bool => if i then b else A) false true).2.1.mp card
    obtain ⟨D,hD⟩ := cut H k (fun x => ∀ a, r a A → r x a) (k := 1)
      (Core.ball (s1 0) (Core.mem z1 z0)) (fun _ => A) (by intro; decodeSet)
    have t := el (Core.univ ((Core.mem z0 (s1 (0 : Fin 3))).iff
      (Core.mem z0 (s1 1) ⊓ Core.ball (s1 2) (Core.mem z1 z0)))) ![D,k,A]
    decodeSet
    refine ⟨D,(trace D).mpr ⟨fun x hx => ((hD x).mp hx).1,(t.mp hD z).mpr ⟨hz,?_⟩⟩,hD⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := noNew el small hb c.2.1 x hx
    exact ((trace a).mp (sub a ha)).2
end

section
open Core.OrdinalRec Core.Recursion
variable {M : Type u} [Nonempty M] {r : M → M → Prop} {o k f a : M}
  (H : modelsZF r) (ho : Omega.leastInductive r o)
include H ho in
theorem iterate (gf : graphOn r f k) (into : ∀ x y, graphValue r f x y → r y k)
    (ha : r a k) :
    ∃ g, graphOn r g o ∧ ∀ i x, graphValue r g i x → r x k ∧
      (Omega.voidSet r i → x = a) ∧
      ∀ j, Omega.nextSet r j i → ∀ z, graphValue r g j z → graphValue r f z x := by
  let S : Core.Recursion.Rule 3 := Core.eval (s3 0) z1 z0 ⊔
    ((Core.mem z1 (s3 1)).not ⊓ Core.eq z0 (s3 2))
  let v := ![f,k,a]
  have sr (i x y) : ruleValue r S v i x y ↔ graphValue r f x y ∨ (¬ r x k ∧ y = a) := by
    let _ := Core.interpret r
    simp only [ruleValue,Core.satisfies,S,Formula.realize_sup,Formula.realize_inf,
      Formula.realize_not,memReal,realEval,eqReal,Option.elim]
    rfl
  have fn (i) (_ : isOrdSet r i) (x) : ∃! y, ruleValue r S v i x y := by
    simp only [sr]
    by_cases hx : r x k
    · simpa only [hx,not_true_eq_false,false_and,or_false] using gf.1.2 x hx
    · refine ⟨a,.inr ⟨hx,rfl⟩,?_⟩
      rintro y (h|h)
      · exact (hx ((gf.1.1 x).mpr ⟨y,h⟩)).elim
      · exact h.2
  obtain ⟨p,hp⟩ := ordinalCaseRule.{u} S S
  obtain ⟨spec,tot⟩ := hp r H v a
  have nat := omegaOrder r H o ho
  have oo := ordOfTransitiveMembers H (a := o) nat.1 (fun i hi => (nat.2 i hi).1)
  obtain ⟨_,recH⟩ := transfiniteRecursion.{u} p
  obtain ⟨g,⟨gg,steps⟩,_⟩ :=
    (recH r H _ (tot fn (fun i oi _ x _ => fn i oi x))).2.1 o oo
  have casesG (i x) (h : graphValue r g i x) :
      (Omega.voidSet r i → x = a) ∧
      ∀ j, Omega.nextSet r j i → ∀ z, graphValue r g j z →
        graphValue r f z x ∨ (¬ r z k ∧ x = a) := by
    have hi := (gg.1.1 i).mpr ⟨x,h⟩
    obtain ⟨d,hd,y,hy,w⟩ := steps i hi
    obtain rfl := (gg.1.2 i hi).unique h hy
    have c := (spec i d x).mp w
    refine ⟨c.1,?_⟩
    rintro j nj z ⟨t,ht,q⟩
    exact (sr j z x).mp (c.2.1 j nj z ⟨t,(hd t).mpr
      ⟨ht,j,(nj j).mpr (.inr rfl),z,q⟩,q⟩)
  have inside (i x) (h : graphValue r g i x) : r x k := by
    have hi := (gg.1.1 i).mpr ⟨x,h⟩
    rcases (nat.2 i hi).2.2.1 with z|⟨j,hj,nj⟩
    · rwa [(casesG i x h).1 z]
    obtain ⟨z,hz⟩ := (gg.1.1 j).mp hj
    rcases (casesG i x h).2 j nj z hz with e|⟨_,rfl⟩
    · exact into z x e
    · exact ha
  exact ⟨g,gg,fun i x h => ⟨inside i x h,(casesG i x h).1,fun j nj z hz =>
    ((casesG i x h).2 j nj z hz).resolve_right (fun e => e.1 (inside j z hz))⟩⟩
end

section
variable {M : Type u} [Nonempty M] {B : Base M M} {α : Type}
    (U : UniverseBase B) (H : modelsZF B.r)
    {h : M} (hc : ∀ x y z, Codes.join B.r h x y z ↔
      ∃ a b : B.Lg, a.val = x ∧ b.val = y ∧ (B.large.pair a b).val = z)

theorem equalD (r : M → M → Prop) (x y : α) :
    D r (fun s => s x = s y) :=
  ⟨Fin 2,inferInstance,Core.eq 0 1,![.inl x,.inl y],fun _ => Iff.rfl⟩

theorem constD' (r : M → M → Prop) (x : α) (a : M) :
    D r (fun s => s x = a) :=
  (equalD r (0 : Fin 2) 1).sub ![.inl x,.inr a]

/-- Test a running code for the form ((p,x),x) with x distinct from the current
index. Start the large branch with an already nested code, then append κ at
every step. On a small branch the last decoded coordinate must stay constant
by internal induction, so its own index gives a contradiction if κ ⊆ ω. -/
def checkCode (B : Base M M) (h i y : M) :=
  ∃ p x d, B.r p B.κ ∧ B.r x B.κ ∧ ¬ x = i ∧
    Codes.join B.r h p x d ∧ Codes.join B.r h d x y

theorem checkD (B : Base M M) (h i : M) (y : α) :
    D B.r (fun s => checkCode B h i (s y)) := by
  unfold checkCode
  repeat' first | apply joinD | apply memC | apply constD' | apply D.neg | apply D.ex | apply D.and

def testSet (B : Base M M) (h i a : M) :=
  ∀ y, B.r y a ↔ B.r y B.κ ∧ checkCode B h i y

include H in
theorem tests (h o : M) :
    ∃ A, graphOn B.r A o ∧ ∀ i a, graphValue B.r A i a ↔ B.r i o ∧ testSet B h i a := by
  have d : Def₂ B.r (testSet B h) := by
    intro α i a
    unfold testSet checkCode
    repeat' first | apply joinD | apply D.mem | apply memC | apply equalD | apply D.neg | apply D.ex | apply D.all | apply D.and | apply iffD
  apply restriction H @d
  intro i _
  obtain ⟨_,p,v,hp⟩ := one (P := checkCode B h i) (checkD B h i ())
  obtain ⟨a,ha⟩ := cut H B.κ _ p v hp
  exact ⟨a,ha,fun b hb => extSet H fun t => (hb t).trans (ha t).symm⟩

include hc in
theorem joinExact (x y : B.Lg) (z : M) :
    Codes.join B.r h x.val y.val z ↔ (B.large.pair x y).val = z := by
  rw [hc]
  constructor
  · rintro ⟨a,b,e,f,rfl⟩
    rw [show x = a from Subtype.ext e.symm,show y = b from Subtype.ext f.symm]
  · exact fun e => ⟨x,y,rfl,rfl,e⟩

include hc in
theorem codeIff (i y : M) : checkCode B h i y ↔
    ∃ p x : B.K, x.val ≠ i ∧ (B.small.pair (B.small.pair p x) x).val = y := by
  have j (p x : B.K) (z : M) : Codes.join B.r h p.val x.val z ↔
      (B.small.pair p x).val = z := by
    rw [B.restrictPair]
    exact joinExact hc (B.lift p) (B.lift x) z
  constructor
  · rintro ⟨p,x,d,hp,hx,ne,a,b⟩
    obtain rfl := (j ⟨p,hp⟩ ⟨x,hx⟩ d).mp a
    exact ⟨_,⟨x,hx⟩,ne,(j (B.small.pair ⟨p,hp⟩ ⟨x,hx⟩) ⟨x,hx⟩ _).mp b⟩
  · rintro ⟨p,x,ne,rfl⟩
    exact ⟨_,_,_,p.property,x.property,ne,(j p x _).mpr rfl,(j _ x _).mpr rfl⟩

include H hc in
theorem impossible {o : M} (ho : Omega.leastInductive B.r o)
    (sub : setIncl B.r B.κ o) {P : M → B.K → Prop}
    (ok : ∀ i y, P i y → checkCode B h i y.val)
    (br : Branch B.small o P) : False := by
  obtain ⟨b,c,_,gc,t⟩ := br
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨_,y,_,gy,py,_,_⟩ := t z hz
  obtain ⟨p,x,_,eq⟩ := (codeIff hc _ _).mp (ok z y py)
  let R := fun i => ∃ d u, B.r d B.κ ∧ graphValue B.r c i u ∧ Codes.join B.r h d x.val u
  have j (a : B.K) (u : M) : Codes.join B.r h a.val x.val u ↔ (B.small.pair a x).val = u := by
    rw [B.restrictPair]
    exact joinExact hc (B.lift a) (B.lift x) u
  have d : D B.r (fun s : Unit → M => R (s ())) := by
    have jc {α : Type} (a u : α) : D B.r (fun s => Codes.join B.r h (s a) x.val (s u)) :=
      (joinD B.r h (0 : Fin 3) 1 2).sub ![.inl a,.inr x.val,.inl u]
    unfold R
    repeat' first | apply jc | apply graphC | apply memC | apply D.ex | apply D.and
  obtain ⟨_,q,v,hq⟩ := one (P := R) d
  have last (i : M) (hi : B.r i o) (ri : R i) (u : B.K) (gu : graphValue B.r c i u.val) :
      ∃ a, B.small.pair a x = u := by
    obtain ⟨a,w,ha,gw,hw⟩ := ri
    exact ⟨⟨a,ha⟩,Subtype.ext (((j ⟨a,ha⟩ w).mp hw).trans ((gc.1.2 i hi).unique gw gu))⟩
  have all := indBy H ho R q v hq (by
    intro a va
    have : a = z := extSet H fun i => iff_of_false (va i) (vz i)
    subst a
    exact ⟨_,_,(B.small.pair p x).property,gy,(j _ _).mpr eq⟩) (by
    intro i l hi nl ri
    obtain ⟨a,u,_,gu,pu,_,step⟩ := t l (closeNext H ho.1 hi nl)
    obtain ⟨d,gd,ed⟩ := step i nl
    obtain ⟨e,ee⟩ := last i hi ri d gd
    obtain ⟨f,w,_,ew⟩ := (codeIff hc _ _).mp (ok l u pu)
    have ew' : B.small.pair (B.small.pair f w) w = B.small.pair d a :=
      (Subtype.ext ew).trans ed
    obtain ⟨e1,e2⟩ := B.small.inj _ _ _ _ ew'
    have ex := (B.small.inj _ _ _ _ (e1.trans ee.symm)).2
    exact ⟨_,_,d.property,gu,(j d _).mpr (congrArg Subtype.val (by rw [ed,← e2,ex]))⟩)
  have hx := sub _ x.property
  obtain ⟨_,u,_,gu,pu,_,_⟩ := t _ hx
  obtain ⟨a,ea⟩ := last _ hx (all _ hx) u gu
  obtain ⟨f,w,ne,ew⟩ := (codeIff hc _ _).mp (ok _ u pu)
  exact ne (congrArg Subtype.val (B.small.inj _ _ _ _ ((Subtype.ext ew).trans ea.symm)).2)

def seed (B : Base M M) : B.Lg := ⟨B.κ,B.lt⟩

include H hc in
theorem possible {o : M} (ho : Omega.leastInductive B.r o)
    {P : M → B.Lg → Prop}
    (ok : ∀ i, B.r i o → ∀ p, P i (B.large.pair (B.large.pair p (seed B)) (seed B))) :
    Branch B.large o P := by
  let k := seed B
  let a := B.large.pair (B.large.pair k k) k
  let R := fun x y => Codes.join B.r h x k.val y
  have dr : Def₂ B.r R := by
    intro α x y
    exact (joinD B.r h (0 : Fin 3) 1 2).sub ![.inl x,.inr k.val,.inl y]
  obtain ⟨f,gf,hf⟩ := restriction H @dr B.support (by
    intro x hx
    exact ⟨_,(joinExact hc ⟨x,hx⟩ k _).mpr rfl,fun y hy => ((joinExact hc ⟨x,hx⟩ k _).mp hy).symm⟩)
  have ev (x : B.Lg) (y : M) (e : graphValue B.r f x.val y) :
      (B.large.pair x k).val = y := (joinExact hc x k _).mp ((hf _ _).mp e).2
  obtain ⟨c,gc,sc⟩ := iterate H ho gf (by
    intro x y e
    have hx := ((hf _ _).mp e).1
    rw [← ev ⟨x,hx⟩ y e]
    exact (B.large.pair ⟨x,hx⟩ k).property) a.property
  have step (i : M) (hi : B.r i o) (y : B.Lg) (gy : graphValue B.r c i y.val)
      (j : M) (sj : Omega.nextSet B.r j i) :
      ∃ x : B.Lg, graphValue B.r c j x.val ∧ y = B.large.pair x k := by
    have hj := (omegaOrder _ H _ ho).1 i hi j ((sj j).mpr (.inr rfl))
    obtain ⟨x,gx⟩ := (gc.1.1 j).mp hj
    exact ⟨⟨x,(sc _ _ gx).1⟩,gx,Subtype.ext (ev _ _ ((sc _ _ gy).2.2 j sj x gx)).symm⟩
  have ends (i : M) (hi : B.r i o) (y : B.Lg) (gy : graphValue B.r c i y.val) :
      ∃ x, y = B.large.pair x k := by
    rcases ((omegaOrder _ H _ ho).2 i hi).2.2.1 with vi|⟨j,_,sj⟩
    · exact ⟨B.large.pair k k,Subtype.ext ((sc _ _ gy).2.1 vi)⟩
    obtain ⟨x,_,e⟩ := step i hi y gy j sj
    exact ⟨_,e⟩
  let S := fun i y => (Omega.voidSet B.r i → y = a.val) ∧ (¬ Omega.voidSet B.r i → y = k.val)
  have ds : Def₂ B.r S := by
    intro α i y
    unfold S Omega.voidSet
    repeat' first | apply constD' | apply D.mem | apply D.neg | apply D.all | apply D.and | apply D.imp
  obtain ⟨b,gb,hb⟩ := restriction H @ds o (by
    intro i _
    by_cases v : Omega.voidSet B.r i
    · exact ⟨_,⟨fun _ => rfl,fun n => (n v).elim⟩,fun y hy => hy.1 v⟩
    · exact ⟨_,⟨fun hv => (v hv).elim,fun _ => rfl⟩,fun y hy => hy.2 v⟩)
  refine ⟨b,c,gb,gc,fun i hi => ?_⟩
  obtain ⟨u,gu⟩ := (gc.1.1 i).mp hi
  let y : B.Lg := ⟨u,(sc _ _ gu).1⟩
  rcases ((omegaOrder _ H _ ho).2 i hi).2.2.1 with vi|⟨j,hj,sj⟩
  · have e : y = a := Subtype.ext ((sc _ _ gu).2.1 vi)
    exact ⟨a,y,(hb _ _).mpr ⟨hi,fun _ => rfl,fun n => (n vi).elim⟩,gu,
      e.symm ▸ show P i a from ok i hi k,fun _ => e,
      fun j sj => (vi j ((sj j).mpr (.inr rfl))).elim⟩
  · obtain ⟨x,gx,ex⟩ := step i hi y gu j sj
    obtain ⟨p,ep⟩ := ends j hj x gx
    have nv : ¬ Omega.voidSet B.r i := fun v => v j ((sj j).mpr (.inr rfl))
    refine ⟨k,y,(hb _ _).mpr ⟨hi,fun v => (nv v).elim,fun _ => rfl⟩,gu,?_,
      fun v => (nv v).elim,step i hi y gu⟩
    rw [ex,ep]
    exact ok i hi p

include U in
theorem inputOf {a : M} (ha : Core.boolSubset B.r a B.κ) :
    ∃ X : B.Input, Names a X.val := by
  refine ⟨⟨{x | B.r x.val a},a,?_,?_⟩,ha,fun _ => Iff.rfl⟩
  · rw [U.rel,U.cut]
    exact ha
  · intro x
    change B.r x.val a ↔ B.s (ground x) a
    rw [U.rel,U.coord]

include U H in
theorem uncountable (E : Extender B)
    (avoid : ∀ i : M, Big E.toShort (fun w => (w (seed B)).val ≠ i)) :
    ∃ o, Core.satisfies B.r (Core.omegaSet ()) (fun _ => o) ∧ B.r o B.κ := by
  obtain ⟨o,wo,C⟩ := E.complete
  have ho : Omega.leastInductive B.r o := (UP.omegaReal _).mp wo
  refine ⟨o,wo,?_⟩
  have nat := omegaOrder _ H _ ho
  have oo := ordOfTransitiveMembers H (a := o) nat.1 (fun i hi => (nat.2 i hi).1)
  have ko := (ordinalRealize B.r (fun _ => B.κ) ()).2.1.mp B.small.ord
  by_contra no
  have sub := (ordinalComparison _ H _ _ ko oo).2.2.2.1.mpr
    ((ordinalComparison _ H _ _ ko oo).1.imp_right (fun d => d.resolve_right no))
  obtain ⟨h,hc⟩ := coding H
  obtain ⟨A,gA,sA⟩ := tests H h o
  have inp (i) (hi : B.r i o) :
      ∃ a, graphValue B.r A i a ∧ ∃ X : B.Input, Names a X.val := by
    obtain ⟨a,ga⟩ := (gA.1.1 i).mp hi
    exact ⟨a,ga,inputOf U (fun y hy => ((((sA i a).mp ga).2 y).mp hy).1)⟩
  apply impossible H hc ho sub (P := fun i y =>
    ∃ a, graphValue B.r A i a ∧ B.r y.val a)
  · rintro i y ⟨a,ga,ha⟩
    exact ((((sA i a).mp ga).2 y.val).mp ha).2
  apply C A gA inp
  apply possible H hc ho
  intro i hi p
  obtain ⟨a,ga,X,hX⟩ := inp i hi
  refine ⟨a,ga,X,hX,?_⟩
  let b := ![p,seed B,seed B]
  have m : B.Maps E.image 1 (fun t => t 0 ∈ X.val) (fun t => t 0 ∈ E.image X) :=
    ⟨X,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  apply (SeedOrdinal.transferTest E.toShort m (fun _ => tuple B.large.pair 2 b)).mp
  apply ((avoid i).meet (coded E.toShort b)).mono
  intro w hw
  change w (tuple B.large.pair 2 b) ∈ X.val
  rw [← hw.2,← hX.2]
  exact ((((sA i a).mp ga).2 _).mpr ⟨(tuple B.small.pair 2 (w ∘ b)).property,
    (codeIff hc _ _).mpr ⟨w p,w (seed B),hw.1,rfl⟩⟩)

include H in
theorem namesUnique {a b : M} {X : Set B.K} (ha : Names a X) (hb : Names b X) :
    a = b := by
  apply extSet H
  intro i
  exact ⟨fun e => (hb.2 ⟨i,ha.1 i e⟩).mpr ((ha.2 _).mp e),
    fun e => (ha.2 ⟨i,hb.1 i e⟩).mpr ((hb.2 _).mp e)⟩

include U H in
theorem deriveSet (E : Extender B) {rank : Rep B → Ordinal.{w}} {j : M → Ult E.toShort rank}
    {I : Fn B} (S : SeedOrdinal.Conclusions E.toShort rank j I) :
    ∃ u, ∀ a, B.r a u ↔ Core.boolSubset B.r a B.κ ∧
      edge E.toShort rank (name E.toShort rank (I,seed B)) (j a) := by
  obtain ⟨P,hP⟩ := power H B.κ
  let R := fun a => ∃ d, graphValue B.r E.graph a d ∧ B.r B.κ d
  have dr : D B.r (fun s : Unit → M => R (s ())) := by
    unfold R
    apply D.ex
    apply D.and
    · apply graphC
    · exact (D.mem B.r true false).sub (fun b => if b then .inr B.κ else .inl none)
  obtain ⟨_,p,v,hp⟩ := one (P := R) dr
  obtain ⟨u,hu⟩ := cut H P R p v hp
  refine ⟨u,fun a => (hu a).trans ?_⟩
  rw [show B.r a P ↔ Core.boolSubset B.r a B.κ from hP a]
  apply and_congr_right
  intro ha
  have tr (X : B.Input) (hx : Names a X.val) :
      edge E.toShort rank (name E.toShort rank (I,seed B)) (j a) ↔ seed B ∈ E.image X :=
    S.trace X a (by intro i; rw [U.rel,U.coord]; exact (hx.2 i).symm) 0 (fun _ => seed B)
  constructor
  · rintro ⟨d,⟨t,ht,e⟩,hd⟩
    obtain ⟨X,x,y,hx,hy,hxy⟩ := E.codes.2 t ht
    obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ e hxy).mp rfl
    exact (tr X hx).mpr ((hy.2 (seed B)).mp hd)
  · intro hz
    obtain ⟨X,hx⟩ := inputOf U ha
    obtain ⟨x,d,hx',hd,g⟩ := E.codes.1 X
    obtain rfl := namesUnique H hx hx'
    exact ⟨d,g,(hd.2 (seed B)).mpr ((tr X hx).mp hz)⟩
end

open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

/-- Use the uncollapsed quotient. The proof uses only internal completeness
for the measure, so the ambient model need not be externally well founded. -/
theorem onUniverse : universeResult.{u,w} := by
  intro M _ B U Z E
  have H : modelsZF B.r := fun σ h => Z σ (.inr h)
  obtain ⟨F,L⟩ := classUltrapower.{u,w} U Z E.toShort E.graph E.codes
  refine ⟨fun rank => ⟨represent F E.toShort rank,(L rank).2⟩,?_⟩
  let rank : Rep B → Ordinal.{w} := fun _ => 0
  have l := (L rank).1
  obtain ⟨c,j,hc,hk,el,_⟩ := l.embedding
  obtain ⟨I,S⟩ := SeedOrdinal.seeds F E.toShort rank c j hc hk
  letI : Nonempty (Ult E.toShort rank) := ⟨j B.κ⟩
  let z := name E.toShort rank (I,seed B)
  have fixed (i : B.K) : j i.val = name E.toShort rank (I,B.lift i) := by
    rw [← U.coord i,S.fixed]
  have extra (x : M) (hx : B.r x B.κ) : j x ≠ z := by
    intro e
    have eq := S.injective ((fixed ⟨x,hx⟩).symm.trans e)
    exact noSelf H B.κ ((show x = B.κ from congrArg Subtype.val eq) ▸ hx)
  have small (a : M) (ha : B.r a B.κ) (y) (hy : edge E.toShort rank y (j a)) :
      ∃ i, B.r i a ∧ j i = y := by
    have e : j a = _ := fixed ⟨a,ha⟩
    rw [e,S.initial] at hy
    obtain ⟨b,hb,rfl⟩ := hy
    exact ⟨b.val,hb,fixed ⟨b.val,SeedOrdinal.transitive B.small.ord a ha _ hb⟩⟩
  have hz : edge E.toShort rank z (j B.κ) := U.cut ▸ S.height.2 (seed B)
  have el' : SetTheory.elementary B.r (edge E.toShort rank) j := by
    rw [← U.rel]
    exact el
  obtain ⟨u,tr⟩ := deriveSet U H E S
  obtain ⟨init,m⟩ := derived H el' hz extra small tr
    ((ordinalRealize B.r (fun _ => B.κ) ()).2.1.mp B.small.ord)
  refine ⟨⟨(sizeRealize B.r (fun _ => B.κ) () ()).2.2.1.mpr init,
    uncountable U H E ?_⟩,u,m⟩
  intro i
  let a : Rep B := (I,seed B)
  let b : Rep B := (c i,seed B)
  have ne : name E.toShort rank a ≠ name E.toShort rank b := by
    intro e
    have h := (eqIff F E.toShort a b).mp ((l.equal a b).mp e)
    obtain ⟨w,hw⟩ := h.point
    change value I (w (seed B)) = value (c i) (w (seed B)) at hw
    rw [S.identity,U.coord,hc] at hw
    have hi : B.r i B.κ := hw ▸ (w (seed B)).property
    exact extra i hi ((hk i (seed B)).trans e.symm)
  rcases dichotomy F E.toShort (Core.eq (0 : Fin 2) 1) ![a,b] with h|h
  · exact (ne ((l.equal a b).mpr ((eqIff F E.toShort a b).mpr h))).elim
  · apply h.mono
    intro w hw
    change value I (w (seed B)) ≠ value (c i) (w (seed B)) at hw
    rwa [S.identity,U.coord,hc] at hw
end
end PC2D1.FND06.D01_09a1
