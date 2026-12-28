import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.IterationMembership
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02.IterationMembership
open Core Core.Forcing Core.Names Core.Atomic Core.Iterations Core.IterationMembership
open Core.ForcingSyntax Core.Recursion Core.OrdinalRec
open Codes Codes.Grid
open Enumeration Mixing TwoStep.Data SyntaxProof FormulaTruth
open private cut restrOn realEval realRestr extendGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet two unionSet graphExt memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private selector fromChoice restrictVal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
open private Context Context.select Context.coded Context.decide Context.compress from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private defines atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private topGuard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_02

set_option maxHeartbeats 1200000
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {C : Atomic.Codes}
  {a Q S T F U V B P R D i j k p q r w t v b x y z g h : A} {α : Type}
local notation "G" => graphValue E
local notation "L" => stronger E
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))
local notation "s₄" x:max => some (some (some (some x)))

theorem localTests_conditional : Specs.JointFoundations.FND02.IterationMembership.local_type.{u} :=
  TwoStep.localTests

private theorem sm (s : α → A) (x y : α) :
    Core.satisfies E (Core.mem x y) s ↔ E (s x) (s y) := Iff.rfl
private theorem sr (s : α → A) (x y z : α) :
    Core.satisfies E (Core.restriction x y z) s ↔ isRestriction E (s x) (s y) (s z) :=
  realRestr x y z s

private def suppF (T t i : α) : Form α :=
  exist (Core.eval (some t) (some i) v0 ⊓ (Core.eval (some T) (some i) v0).not)
private theorem ss (s : α → A) (T t i : α) :
    Core.satisfies E (suppF T t i) s ↔ support E (s T) (s t) (s i) := by
  simp only [suppF,sat_ex,sat_inf,sat_eval,sat_not,Option.elim,support]

private def agreeF (t j b : α) : Form α :=
  exist (restriction (some t) (some j) v0 ⊓ restriction (some b) (some j) v0)
private theorem sa (s : α → A) (t j b : α) :
    Core.satisfies E (agreeF t j b) s ↔ agrees E (s t) (s j) (s b) := by
  simp only [agreeF,sat_ex,sat_inf,sr,Option.elim,agrees]

private def hit (E : A → A → Prop) (U V t j r : A) :=
  ∃ b, E b U ∧ stronger E V r b ∧ agrees E t j b
private def hitF (U V t j r : α) : Form α :=
  exist (Core.mem v0 (some U) ⊓ (Core.eval (some V) (some r) v0 ⊓ agreeF (some t) (some j) v0))
private theorem sh (s : α → A) (U V t j r : α) :
    Core.satisfies E (hitF U V t j r) s ↔ hit E (s U) (s V) (s t) (s j) (s r) := by
  simp only [hitF,sat_ex,sat_inf,sm,sat_eval,sa,Option.elim,hit,stronger]

private theorem generic (H : modelsZF E) (pre : isPreorder E U V)
    (main : ∀ v, E v U → prefixForcing E U V T t v → denseAt E U V (fun r => L V r t) v)
    (ht : E t U) (K : Set A) (gen : genericOver E U V K) (m : prefixMembership E T t K) :
    t ∈ K := by
  let bad := fun p => ∃ i, support E T t i ∧ ∃ j, Omega.nextSet E i j ∧
    ¬ ∃ r, E r U ∧ L V r p ∧ hit E U V t j r
  obtain ⟨D,d⟩ := cut H U (fun p => L V p t ∨ bad p) (k := 4)
    (Core.eval (some 1) v0 (some 2) ⊔ exist (suppF (s₂ 3) (s₂ 2) v0 ⊓
      exist (Core.successor v1 v0 ⊓ (exist (Core.mem v0 (s₄ 0) ⊓
        (Core.eval (s₄ 1) v0 v3 ⊓ hitF (s₄ 0) (s₄ 1) (s₄ 2) v1 v0))).not)))
    ![U,V,t,T] (by
      intro p
      simp only [sat_or,sat_ex,sat_inf,sat_eval,ss,Compiler.sat_succ,sat_not,sm,sh,Option.elim]
      rfl)
  have den : dense E U V D := by
    refine ⟨fun p hp => ((d p).mp hp).1,?_⟩
    intro p hp
    by_cases f : prefixForcing E U V T t p
    · obtain ⟨r,hr,l,k⟩ := main p hp f p hp (pre.2.2.1 p hp)
      exact ⟨r,(d r).mpr ⟨hr,.inl k⟩,l⟩
    unfold prefixForcing denseAt at f
    push Not at f
    obtain ⟨i,si,j,nj,q,hq,l,n⟩ := f
    refine ⟨q,(d q).mpr ⟨hq,.inr ⟨i,si,j,nj,?_⟩⟩,l⟩
    rintro ⟨r,hr,k,b,hb,u,e⟩
    exact n r hr k b hb u e
  obtain ⟨p,hp,pd⟩ := gen.2 D den
  rcases ((d p).mp pd).2 with l | ⟨i,si,j,nj,n⟩
  · exact gen.1.2.2.1 p hp t ht l
  obtain ⟨b,hb,e⟩ := m i si j nj
  obtain ⟨r,hr,l,k⟩ := gen.1.2.2.2 p hp b hb
  exact (n ⟨r,gen.1.1 r hr,l,b,gen.1.1 b hb,k,e⟩).elim

private def candidate (E : A → A → Prop) (U V T w t i b : A) :=
  (support E T b i → support E T w i ∨ support E T t i) ∧
    ∃ j, Omega.nextSet E i j ∧ hit E U V w j b ∧ hit E U V t j b

private def candF (U V T w t i b : α) : Form α :=
  (suppF T b i).imp (suppF T w i ⊔ suppF T t i) ⊓
    exist (Core.successor (some i) v0 ⊓ (hitF (some U) (some V) (some w) v0 (some b) ⊓
      hitF (some U) (some V) (some t) v0 (some b)))

private theorem sc (s : α → A) (U V T w t i b : α) :
    Core.satisfies E (candF U V T w t i b) s ↔
      candidate E (s U) (s V) (s T) (s w) (s t) (s i) (s b) := by
  simp only [candF,sat_inf,sat_imp,ss,sat_or,sat_ex,Compiler.sat_succ,sh,Option.elim,candidate]

private def pool (E : A → A → Prop) (U V T w t i g D : A) :=
  ∀ b, E b D ↔ E b U ∧ isRestriction E b i g ∧ candidate E U V T w t i b ∧ ∃ y, graphValue E b i y

private def poolF (U V T w t i g D : α) : Form α :=
  univ ((Core.mem v0 (some D)).iff (Core.mem v0 (some U) ⊓
    (restriction v0 (some i) (some g) ⊓ (candF (some U) (some V) (some T) (some w)
      (some t) (some i) v0 ⊓ exist (Core.eval v1 (s₂ i) v0)))))

private theorem sp (s : α → A) (U V T w t i g D : α) :
    Core.satisfies E (poolF U V T w t i g D) s ↔
      pool E (s U) (s V) (s T) (s w) (s t) (s i) (s g) (s D) := by
  let _ := interpret E
  rw [poolF,sat_all]
  apply forall_congr'
  intro b
  refine Formula.realize_iff.trans (iff_congr Iff.rfl ?_)
  change Core.satisfies E _ _ ↔ _
  simp only [sat_inf,sm,sr,sc,sat_ex,sat_eval,Option.elim]

private theorem makePool (H : modelsZF E) (U V T w t i g : A) : ∃ D, pool E U V T w t i g D := by
  apply cut H U (fun b => isRestriction E b i g ∧ candidate E U V T w t i b ∧ ∃ y, G b i y) (k := 7)
    (restriction v0 (some 5) (some 6) ⊓ (candF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) v0 ⊓ exist (Core.eval v1 (s₂ 5) v0)))
    ![U,V,T,w,t,i,g]
  intro b
  simp only [sat_inf,sr,sc,sat_ex,sat_eval,Option.elim]
  rfl

private def pick : Rule 6 :=
  exist (poolF (s₄ 0) (s₄ 1) (s₄ 2) (s₄ 3) (s₄ 4) v3 v2 v0 ⊓
    ((Core.empty v0).imp (Core.eq v1 (s₄ 0)) ⊓
      (Core.empty v0).not.imp (exist (Core.eval (some (s₄ 5)) v1 v0 ⊓ Core.eval v0 (some v3) v2))))

private theorem pickIff (H : modelsZF E) {c : A} (hd : pool E U V T w t i g D) (y : A) :
    ruleValue E pick ![U,V,T,w,t,c] i g y ↔
    (Omega.voidSet E D → y = U) ∧ (¬ Omega.voidSet E D → ∃ b, G c D b ∧ G b i y) := by
  have e : ruleValue E pick ![U,V,T,w,t,c] i g y ↔ ∃ d, pool E U V T w t i g d ∧
      (Omega.voidSet E d → y = U) ∧ (¬ Omega.voidSet E d → ∃ b, G c d b ∧ G b i y) := by
    simp only [ruleValue,pick,sat_ex,sat_inf,sp,sat_imp,sat_empty,sat_eq,sat_not,sat_eval,Option.elim]
    rfl
  rw [e]
  refine ⟨?_,fun k => ⟨D,hd,k⟩⟩
  rintro ⟨d,h,k⟩
  rwa [show d = D from extSet H fun b => (h b).trans (hd b).symm] at k

omit [Nonempty A] in
private theorem uniqueVal (f : graphOn E g a) (u : G g i x) (v : G g i y) : x = y :=
  (f.1.2 i ((f.1.1 i).mpr ⟨x,u⟩)).unique u v

private theorem buildGraph (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (oa : isOrdSet E a) (fn : ∀ b, E b U → graphOn E b a) (V T w t : A) :
    ∃ h, graphOn E h a ∧ ∀ i, E i a → ∀ g, isRestriction E h i g →
      (∃ b, E b U ∧ isRestriction E b i g ∧ candidate E U V T w t i b) →
      ∃ b, E b U ∧ isRestriction E b i g ∧ candidate E U V T w t i b ∧
        ∃ y, G h i y ∧ G b i y := by
  obtain ⟨c,sel⟩ := fromChoice H U ac
  have tot : total E pick ![U,V,T,w,t,c] := by
    intro i _ g _
    obtain ⟨D,hd⟩ := makePool H U V T w t i g
    simp only [pickIff H hd]
    by_cases n : Omega.voidSet E D
    · exact ⟨U,⟨fun _ => rfl,fun l => (l n).elim⟩,fun y hy => hy.1 n⟩
    have s := sel D (fun b hb => ((hd b).mp hb).1) (by
      simpa only [Omega.voidSet,not_forall,Classical.not_not] using n)
    obtain ⟨b,hb,ub⟩ := s.1
    obtain ⟨hu,_,_,y,hy⟩ := (hd b).mp (s.2 b hb)
    refine ⟨y,⟨fun e => (n e).elim,fun _ => ⟨b,hb,hy⟩⟩,?_⟩
    intro z hz
    obtain ⟨l,hl,k⟩ := hz.2 n
    rw [ub l hl] at k
    exact uniqueVal (fn b hu) k hy
  obtain ⟨_,tr⟩ := transfiniteRecursion.{w} pick
  obtain ⟨h,⟨fh,step⟩,_⟩ := (tr E H _ tot).2.1 a oa
  refine ⟨h,fh,?_⟩
  rintro i hi g rg ⟨b,hb,rb,cb⟩
  obtain ⟨l,rl,y,hy,py⟩ := step i hi
  obtain rfl := (existsRestriction E H h i).unique rg rl
  obtain ⟨D,hd⟩ := makePool H U V T w t i g
  have ne := (hd b).mpr ⟨hb,rb,cb,((fn b hb).1.1 i).mp hi⟩
  obtain ⟨d,k,m⟩ := ((pickIff H hd y).mp py).2 (fun e => e b ne)
  obtain ⟨u,r,l,_⟩ := (hd d).mp ((sel D (fun x hx => ((hd x).mp hx).1) ⟨b,ne⟩).2 d k)
  exact ⟨d,u,r,l,y,hy,m⟩

private theorem smallUnion (d : TwoStep.Data E C U V)
    (hw : small E true T w) (ht : small E true T t)
    (fh : graphOn E h a) (sub : ∀ i, support E T h i → support E T w i ∨ support E T t i) :
    small E true T h := by
  obtain ⟨D,o,n,f,hd,ho,e,ff,fi,fj⟩ := hw
  obtain ⟨J,l,m,g,hj,hl,e',fg,gi,gj⟩ := ht
  simp only [ite_true] at e e'
  subst n m
  have el : l = o := extSet d.H fun i => ⟨hl.2 o ho.1 i,ho.2 l hl.1 i⟩
  subst l
  obtain ⟨B⟩ := baseExists d.H ho
  obtain ⟨Y⟩ := Codes.Grid.enumerate B
  obtain ⟨X,hx⟩ := cut d.H a (support E T h) (k := 2) (suppF (some 0) (some 1) v0)
    ![T,h] (fun i => ss _ _ _ _)
  let R := fun i k => E k o ∧ ∃ z, G Y.f k z ∧ ∃ r,
    (G f i r ∧ kuratowski E B.z.val r z) ∨ (G g i r ∧ kuratowski E (B.s B.z).val r z)
  have co : Context.coded E R := by
    refine ⟨6,Core.mem v0 (s₂ 0) ⊓ exist (Core.eval (s₃ 1) v1 v0 ⊓ exist
      ((Core.eval (s₄ 2) v3 v0 ⊓ Core.pair (s₄ 4) v0 v1) ⊔
       (Core.eval (s₄ 3) v3 v0 ⊓ Core.pair (s₄ 5) v0 v1))),
      ![o,Y.f,f,g,B.z.val,(B.s B.z).val],?_⟩
    intro i k
    simp only [instanceRel,sat_inf,sm,sat_ex,sat_eval,sat_or,sat_pair,Option.elim]
    rfl
  have enc (x y : Codes.Num E o) : ∃ k, E k o ∧ ∃ z, G Y.f k z ∧ kuratowski E x.val y.val z := by
    refine ⟨_,(Y.back x y).property,B.kp x y,?_,B.kp_spec x y⟩
    have l := Y.val (Y.back x y)
    rw [Y.at_back] at l
    exact l
  have tot : ∀ i, E i X → ∃ k, R i k := by
    intro i hi
    rcases sub i ((hx i).mp hi).2 with u|u
    · obtain ⟨r,fr⟩ := (ff.1.1 i).mp ((hd i).mpr u)
      obtain ⟨k,hk,z,v,p⟩ := enc B.z ⟨r,fi i r fr⟩
      exact ⟨k,hk,z,v,r,.inl ⟨fr,p⟩⟩
    obtain ⟨r,gr⟩ := (fg.1.1 i).mp ((hj i).mpr u)
    obtain ⟨k,hk,z,v,p⟩ := enc (B.s B.z) ⟨r,gi i r gr⟩
    exact ⟨k,hk,z,v,r,.inr ⟨gr,p⟩⟩
  obtain ⟨u,fu,ok⟩ := Context.select (ctx d) co X tot
  refine ⟨X,o,o,u,?_,ho,by simp,fu,fun i k h => (ok i k h).1,?_⟩
  · intro i
    rw [hx]
    exact ⟨And.right,fun s => ⟨(fh.1.1 i).mpr ⟨s.choose,s.choose_spec.1⟩,s⟩⟩
  intro i j k l m
  obtain ⟨_,z,hz,r,p⟩ := ok i k l
  obtain ⟨_,z',hz',r',p'⟩ := ok j k m
  obtain rfl := uniqueVal Y.hist.1 hz hz'
  rcases p with ⟨a,b⟩|⟨a,b⟩ <;> rcases p' with ⟨c,e⟩|⟨c,e⟩ <;>
    obtain ⟨eq,er⟩ := (pairEquality E d.H _ _ _ _ _ _ b e).mp rfl
  · exact fj i j r a (er.symm ▸ c)
  · exact (B.nz _ (Subtype.ext eq.symm)).elim
  · exact (B.nz _ (Subtype.ext eq)).elim
  · exact gj i j r a (er.symm ▸ c)

open Core.TwoStep
private def lowerPairAt (E : A → A → Prop) (C : Atomic.Codes) (P R Q S x y p z : A) :=
  test E C.member P R z Q p ∧ Core.TwoStep.below E C P R Q S z x p ∧
    Core.TwoStep.below E C P R Q S z y p

private theorem mixLower (d : TwoStep.Data E C P R) (hp : E p P)
    (names : ∀ z, E z B → isName E P z)
    (cover : ∀ p x, E p P → isName E P x → test E C.member P R x Q p →
      ∃ y, E y B ∧ test E C.equal P R x y p)
    (den : denseAt E P R (fun q => ∃ z, E z B ∧ lowerPairAt E C P R Q S x y q z) p) :
    ∃ z, E z B ∧ lowerPairAt E C P R Q S x y p z := by
  let J := fun q z => E z B ∧ lowerPairAt E C P R Q S x y q z
  have co : Context.coded E J := by
    let β := Option (Option (Fin 7))
    let u : Fin 7 → β := fun i => s₂ i
    obtain ⟨f,hf⟩ := defines.{w} C edge (β := β) (u 0) (u 1) v1 ⊤ ![u 3,u 2,u 2] ![u 4,v0]
    obtain ⟨g,hg⟩ := defines.{w} C edge (β := β) (u 0) (u 1) v1 ⊤ ![u 3,u 2,u 2] ![u 5,v0]
    refine ⟨7,Core.mem v0 (u 6) ⊓ (Formula.relabel ![u 0,u 1,v0,u 2,v1] C.member ⊓ (f ⊓ g)),
      ![P,R,Q,S,x,y,B],?_⟩
    intro q z
    let s : β → A := fun i => i.elim z fun j => j.elim q ![P,R,Q,S,x,y,B]
    have l := hf E s
    have k := hg E s
    rw [topGuard] at l k
    let _ := interpret E
    exact Formula.realize_inf.trans (and_congr Iff.rfl (Formula.realize_inf.trans
      (and_congr (atomAt C.member (u 0) (u 1) v0 (u 2) v1 s)
        (Formula.realize_inf.trans (and_congr l k)))))
  obtain ⟨D,f,ad,ff,ok,ds⟩ := Context.decide (ctx d) co den
  obtain ⟨z,nz,_,eq⟩ := (Mixing.ground E d.H d.ac C P R d.ord d.V).1 D f
    ⟨ad,ff,fun a b l => names _ (ok a b l).1⟩
  have all : denseAt E P R (fun q => lowerPairAt E C P R Q S x y q z) p := by
    intro q hq qp
    obtain ⟨r,hr,rq,a,ha,ra⟩ := ds q hq qp
    obtain ⟨b,l⟩ := (ff.1.1 a).mp ha
    obtain ⟨_,m,u,v⟩ := ok a b l
    have ap := ad.1 a ha
    have e := d.symEq ap (eq a b l)
    exact ⟨r,hr,rq,d.down ap hr ra (d.substMem ap e m),
      d.lower ap hr ra (d.substLE ap e (d.selfEq ap x) u),
      d.lower ap hr ra (d.substLE ap e (d.selfEq ap y) v)⟩
  have mem := ((d.V.2.1 z Q).2.2 p hp).mp (fun q hq l => by
    obtain ⟨r,h,k,m,_⟩ := all q hq l
    exact ⟨r,h,k,m⟩)
  obtain ⟨b,hb,e⟩ := cover p z hp nz mem
  refine ⟨b,hb,d.substMem hp e mem,d.substLE hp e (d.selfEq hp x) ?_,
    d.substLE hp e (d.selfEq hp y) ?_⟩
  · apply ((d.goodF ![S,Q,Q] edge ![x,z]).2.1 p hp).mp
    intro q hq l
    obtain ⟨r,h,k,_,m,_⟩ := all q hq l
    exact ⟨r,h,k,m⟩
  apply ((d.goodF ![S,Q,Q] edge ![y,z]).2.1 p hp).mp
  intro q hq l
  obtain ⟨r,h,k,_,_,m⟩ := all q hq l
  exact ⟨r,h,k,m⟩

private theorem nextWithin (H : modelsZF E) (oa : isOrdSet E a) (hi : E i a) :
    ∃ j, Omega.nextSet E i j ∧ (E j a ∨ j = a) := by
  obtain ⟨s,hs⟩ := two H i i
  obtain ⟨p,hp⟩ := two H i s
  obtain ⟨j,hj⟩ := unionSet H p
  have n : Omega.nextSet E i j := by
    intro x
    rw [hj]
    constructor
    · rintro ⟨b,hb,k⟩
      rcases (hp b).mp hb with rfl|rfl
      · exact .inl k
      exact .inr (((hs x).mp k).elim id id)
    rintro (k|rfl)
    · exact ⟨i,(hp i).mpr (.inl rfl),k⟩
    exact ⟨s,(hp s).mpr (.inr rfl),(hs x).mpr (.inl rfl)⟩
  have sub : setIncl E j a := fun x hx => ((n x).mp hx).elim (oa.1 i hi x) (fun e => e.symm ▸ hi)
  refine ⟨j,n,?_⟩
  by_cases e : j = a
  · exact .inr e
  refine .inl ((ordinalSegments E H a j oa).1.mpr ⟨sub,e,?_⟩)
  intro x hx y _ k
  rcases (n x).mp hx with u|rfl
  · exact (n y).mpr (.inl ((ordMember oa hi).1 x u y k))
  exact (n y).mpr (.inl k)

omit [Nonempty A] in
private theorem nested (sub : setIncl E i j) (f : isRestriction E h j g)
    (r : isRestriction E h i p) : isRestriction E g i p := by
  intro z
  rw [r,f]
  refine ⟨?_,fun k => ⟨k.1.1,k.2⟩⟩
  rintro ⟨u,k,hk,y,l⟩
  exact ⟨⟨u,k,sub k hk,y,l⟩,k,hk,y,l⟩

omit [Nonempty A] in
private theorem selfRes (f : graphOn E h a) : isRestriction E h a h :=
  fun z => ⟨fun hz => ⟨hz,f.2 z hz⟩,And.left⟩

private structure Setup (E : A → A → Prop) (C : Atomic.Codes) (a Q S T F U V B : A) : Prop where
  data : TwoStep.Data E C U V
  val : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R
  oa : isOrdSet E a
  inp : Core.Iterations.inputs E a Q S T
  sys : System E C true a Q S T F
  fac : factors E C F Q S T
  last : stage E F a U V B
  res : Results E C F Q S T

namespace Setup
variable (d : Setup E C a Q S T F U V B)
include d
private theorem fn (hb : E b U) : graphOn E b a :=
  ((d.sys.carrier _ _ _ _ d.last b).mp hb).1

private theorem coord (hb : E b U) (hi : E i a) : legal E C F Q i b :=
  ((d.sys.carrier _ _ _ _ d.last b).mp hb).2.2 i hi

private theorem cmp (l : L V b t) (hi : E i a) : compares E C F Q S i b t := by
  obtain ⟨z,hz,k⟩ := l
  obtain ⟨p,q,j,_,_,c⟩ := (d.sys.order _ _ _ _ d.last z).mp hz
  obtain ⟨rfl,rfl⟩ := (pairEquality E d.data.H _ _ _ _ _ _ k j).mp rfl
  exact c i hi

private theorem order {D : A} (st : stage E F i P R D) (hp : E p P) (hq : E q P)
    (c : ∀ k, E k i → compares E C F Q S k p q) : L R p q := by
  obtain ⟨z,l,_⟩ := pairExists E d.data.H p q
  exact ⟨z,(d.sys.order _ _ _ _ st z).mpr ⟨p,q,l,hp,hq,c⟩,l⟩

private theorem stageEq {P' R' D' : A} (st : stage E F i P R D)
    (u : stage E F i P' R' D') : P = P' ∧ R = R' ∧ D = D' := by
  obtain ⟨_,_,f⟩ := d.sys.dom
  obtain ⟨z,p,g,k,j⟩ := st
  obtain ⟨z',p',g',k',j'⟩ := u
  obtain rfl := uniqueVal f g g'
  obtain ⟨rfl,rfl⟩ := (pairEquality E d.data.H _ _ _ _ _ _ j j').mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E d.data.H _ _ _ _ _ _ k k').mp rfl
  exact ⟨rfl,rfl,rfl⟩

private theorem restrict (st : stage E F i P R D) (ia : E i a ∨ i = a) (hb : E b U)
    (rb : isRestriction E b i p) : E p P := by
  obtain ⟨_,r,pr,_,res,_⟩ := d.res.project _ _ _ _ _ _ _ _ st d.last ia
  exact (pr.onto p).mpr ⟨b,(res b p).mpr ⟨hb,rb⟩⟩

private theorem lift (st : stage E F i P R D) (ia : E i a ∨ i = a) (hb : E b U)
    (rb : isRestriction E b i p) (hq : E q P) (l : L R q p) :
    ∃ c, E c U ∧ isRestriction E c i q ∧ L V c b ∧
      ∀ k, ¬ E k i → ∀ x, G c k x ↔ G b k x := by
  obtain ⟨_,r,_,_,res,sp,_⟩ := d.res.project _ _ _ _ _ _ _ _ st d.last ia
  obtain ⟨c,m,n,_,s⟩ := sp b p q ((res b p).mpr ⟨hb,rb⟩) hq l
  exact ⟨c,((res c q).mp m).1,((res c q).mp m).2,n,s⟩

private theorem hitOf (st : stage E F i P R D) (ia : E i a ∨ i = a) (hb : E b U)
    (rb : isRestriction E b i p) (ht : E t U) (rt : isRestriction E t i q)
    (l : L R p q) : hit E U V t i b := by
  obtain ⟨f,r,pr,_,res,_⟩ := d.res.project _ _ _ _ _ _ _ _ st d.last ia
  obtain ⟨c,hc⟩ := (pr.emb.1.1 q).mp (d.restrict st ia ht rt)
  exact ⟨c,pr.into q c hc,(pr.adj b p c q ((res b p).mpr ⟨hb,rb⟩) hc).mp l,
    q,rt,((res c q).mp (pr.retract q c hc)).2⟩

private theorem mono (st : stage E F i P R D) (ia : E i a ∨ i = a)
    (hb : E b U) (rb : isRestriction E b i p) (ht : E t U) (rt : isRestriction E t i q)
    (l : L V b t) : L R p q := by
  obtain ⟨_,_,pr,_,res,_⟩ := d.res.project _ _ _ _ _ _ _ _ st d.last ia
  exact pr.mono _ _ _ _ ((res _ _).mpr ⟨hb,rb⟩) ((res _ _).mpr ⟨ht,rt⟩) l

private theorem atCoord {u : A} (st : stage E F i P R D) (qu : G Q i u)
    (hi : E i a) (hb : E b U) (rb : isRestriction E b i p) (bx : G b i x) :
    E x D ∧ test E C.member P R x u p := by
  obtain ⟨_,_,_,_,_,_,s,m,n,e,l,_,f⟩ := d.coord hb hi
  obtain ⟨rfl,rfl,rfl⟩ := d.stageEq st s
  obtain rfl := uniqueVal d.inp.1 qu m
  obtain rfl := uniqueVal (d.fn hb) bx n
  obtain rfl := (existsRestriction E d.data.H b i).unique rb l
  exact ⟨e,f⟩

private theorem atOrder {u s : A} (st : stage E F i P R D) (qu : G Q i u) (ss : G S i s)
    (hi : E i a) (hb : E b U) (rb : isRestriction E b i p) (bx : G b i x)
    (ht : E t U) (ty : G t i y) (l : L V b t) : Core.TwoStep.below E C P R u s x y p := by
  obtain ⟨_,_,_,_,_,_,_,_,st',m,n,e,f,k,o⟩ := d.cmp l hi
  obtain ⟨rfl,rfl,rfl⟩ := d.stageEq st st'
  obtain rfl := uniqueVal d.inp.1 qu m
  obtain rfl := uniqueVal d.inp.2.1 ss n
  obtain rfl := uniqueVal (d.fn hb) bx e
  obtain rfl := uniqueVal (d.fn ht) ty f
  obtain rfl := (existsRestriction E d.data.H b i).unique rb k
  exact o

private theorem coordChoice {u s : A} (st : stage E F i P R D) (qu : G Q i u) (ss : G S i s)
    (hi : E i a) (nj : Omega.nextSet E i j)
    (hw : E w U) (rw : isRestriction E w i p) (wx : G w i x)
    (_ht : E t U) (ty : G t i y) (hg : E g P) (l : L R g p)
    (force : prefixForcing E U V T t w) :
    ∃ z, E z D ∧ lowerPairAt E C P R u s x y g z ∧
      (¬ G T i z → support E T w i ∨ support E T t i) := by
  obtain ⟨pre,o,top,_⟩ := d.res.pre _ _ _ _ st
  let dp : TwoStep.Data E C P R := ⟨d.data.H,d.data.ac,pre,d.val _ _ pre⟩
  obtain ⟨e,te⟩ := (d.inp.2.2.1.1 i).mp hi
  have fac := d.fac _ _ _ _ _ _ _ st qu ss te pre ⟨o,top⟩
  obtain ⟨_,names,cover⟩ := d.sys.reps _ _ _ _ _ _ _ st qu ss te pre fac
  by_cases m : G T i y
  · obtain rfl := uniqueVal d.inp.2.2 m te
    obtain ⟨xd,mx⟩ := d.atCoord st qu hi hw rw wx
    have xg := dp.down (d.restrict st (.inl hi) hw rw) hg l mx
    exact ⟨x,xd,⟨xg,fac.refl _ _ hg (names x xd) xg,
      fac.greatest _ _ hg (names x xd) xg⟩,fun n => .inl ⟨x,wx,n⟩⟩
  have si : support E T t i := ⟨y,ty,m⟩
  suffices ∃ z, E z D ∧ lowerPairAt E C P R u s x y g z by
    obtain ⟨z,hz,k⟩ := this
    exact ⟨z,hz,k,fun _ => .inr si⟩
  apply mixLower dp hg names cover
  intro q hq k
  obtain ⟨b,hb,rb,bw,_⟩ := d.lift st (.inl hi) hw rw hq
    (dp.tr hq hg (d.restrict st (.inl hi) hw rw) k l)
  obtain ⟨r,hr,rb',c,hc,rc,f,tf,cf⟩ := force i si j nj b hb bw
  obtain ⟨p',rp,_⟩ := existsRestriction E d.data.H r i
  obtain ⟨z,rz⟩ := ((d.fn hr).1.1 i).mp hi
  obtain ⟨zd,zm⟩ := d.atCoord st qu hi hr rp rz
  have cy := ((restrictVal d.data.H cf i y).mp ((restrictVal d.data.H tf i y).mpr
    ⟨(nj i).mpr (.inr rfl),ty⟩)).2
  exact ⟨p',d.restrict st (.inl hi) hr rp,d.mono st (.inl hi) hr rp hb rb rb',
    z,zd,zm,d.atOrder st qu ss hi hr rp rz hw wx (d.data.tr hr hb hw rb' bw),
    d.atOrder st qu ss hi hr rp rz hc cy rc⟩

private def ok (E : A → A → Prop) (C : Atomic.Codes) (F Q S T w t h i : A) :=
  (support E T h i → support E T w i ∨ support E T t i) ∧
    legal E C F Q i h ∧ compares E C F Q S i h w ∧ compares E C F Q S i h t

omit d in
private theorem transportOK (H : modelsZF E) (f : graphOn E h a) (fn : graphOn E g j)
    (u : isRestriction E h i p) (r : isRestriction E g i p) (hx : G h i x) (gx : G g i x)
    (good : ok E C F Q S T w t g i) : ok E C F Q S T w t h i := by
  have changeCmp {b} (m : compares E C F Q S i g b) : compares E C F Q S i h b := by
    obtain ⟨P,R,D,q,s,z,y,v,st,l,k,gz,by',rv,c⟩ := m
    obtain rfl := uniqueVal fn gx gz
    obtain rfl := (existsRestriction E H g i).unique r rv
    exact ⟨P,R,D,q,s,x,y,p,st,l,k,hx,by',u,c⟩
  refine ⟨?_,?_,changeCmp good.2.2.1,changeCmp good.2.2.2⟩
  · rintro ⟨y,hy,n⟩
    obtain rfl := uniqueVal f hx hy
    exact good.1 ⟨x,gx,n⟩
  obtain ⟨P,R,D,q,z,v,st,l,gz,k,rv,m,c⟩ := good.2.1
  obtain rfl := uniqueVal fn gx gz
  obtain rfl := (existsRestriction E H g i).unique r rv
  exact ⟨P,R,D,q,x,p,st,l,hx,k,u,m,c⟩

private theorem candidateOK (hi : E i a) (hb : E b U)
    (cb : candidate E U V T w t i b) : ok E C F Q S T w t b i := by
  obtain ⟨sub,j,nj,bw,bt⟩ := cb
  have aux {z} (m : hit E U V z j b) : compares E C F Q S i b z := by
    obtain ⟨l,_,bl,p,zp,lp⟩ := m
    obtain ⟨P,R,D,q,s,x,y,v,st,u,k,bx,ly,rv,c⟩ := d.cmp bl hi
    have zy := ((restrictVal d.data.H zp i y).mp ((restrictVal d.data.H lp i y).mpr
      ⟨(nj i).mpr (.inr rfl),ly⟩)).2
    exact ⟨P,R,D,q,s,x,y,v,st,u,k,bx,zy,rv,c⟩
  exact ⟨sub,d.coord hb hi,aux bw,aux bt⟩

private theorem assemble (st : stage E F i P R D) (ia : E i a ∨ i = a)
    (hw : E w U) (ht : E t U) (fg : graphOn E g i)
    (good : ∀ k, E k i → ok E C F Q S T w t g k) :
    E g P ∧ ∀ b, (b = w ∨ b = t) → ∀ p, isRestriction E b i p → L R g p := by
  have smallG := smallUnion d.data ((d.sys.carrier _ _ _ _ d.last w).mp hw).2.1
    ((d.sys.carrier _ _ _ _ d.last t).mp ht).2.1 fg (by
      rintro k s
      exact (good k ((fg.1.1 k).mpr ⟨s.choose,s.choose_spec.1⟩)).1 s)
  have gp := (d.sys.carrier _ _ _ _ st g).mpr ⟨fg,smallG,fun k hk => (good k hk).2.1⟩
  refine ⟨gp,?_⟩
  intro b eq p rp
  have hb : E b U := eq.elim (fun e => e.symm ▸ hw) (fun e => e.symm ▸ ht)
  apply d.order st gp (d.restrict st ia hb rp)
  intro k hk
  have cmp : compares E C F Q S k g b := by
    rcases eq with rfl | rfl
    · exact (good k hk).2.2.1
    exact (good k hk).2.2.2
  obtain ⟨X,Y,Z,q,s,x,y,v,l,m,n,u,j,r,c⟩ := cmp
  exact ⟨X,Y,Z,q,s,x,y,v,l,m,n,u,(restrictVal d.data.H rp k y).mpr ⟨hk,j⟩,r,c⟩

private theorem makeCandidate (hi : E i a) (hw : E w U) (ht : E t U)
    (force : prefixForcing E U V T t w) (fg : graphOn E g i)
    (good : ∀ k, E k i → ok E C F Q S T w t g k) :
    ∃ b, E b U ∧ isRestriction E b i g ∧ candidate E U V T w t i b := by
  have H := d.data.H
  obtain ⟨j,nj,ja⟩ := nextWithin H d.oa hi
  obtain ⟨P,R,D,st⟩ := d.sys.full _ (.inl hi)
  obtain ⟨X,Y,Z,sj⟩ := d.sys.full _ ja
  obtain ⟨p,rp,_⟩ := existsRestriction E H w i
  obtain ⟨gp,lower⟩ := d.assemble st (.inl hi) hw ht fg good
  obtain ⟨u,qu⟩ := (d.inp.1.1.1 i).mp hi
  obtain ⟨s,ss⟩ := (d.inp.2.1.1.1 i).mp hi
  obtain ⟨x,wx⟩ := ((d.fn hw).1.1 i).mp hi
  obtain ⟨y,ty⟩ := ((d.fn ht).1.1 i).mp hi
  obtain ⟨z,zd,⟨zm,zw,zt⟩,zs⟩ := d.coordChoice st qu ss hi nj hw rp wx ht ty gp
    (lower w (.inl rfl) p rp) force
  obtain ⟨h,app,fh⟩ := extendGraph H fg nj z
  have rg : isRestriction E h i g := by
    intro l
    rw [app]
    refine ⟨fun k => ⟨.inl k,fg.2 _ k⟩,?_⟩
    rintro ⟨m|m,k,hk,a',p'⟩
    · exact m
    have e := ((pairEquality E H _ _ _ _ _ _ m p').mp rfl).1
    exact (d.oa.2.2.1 i hi (e.symm ▸ hk)).elim
  obtain ⟨l,kl,_⟩ := pairExists E H i z
  have hz : G h i z := ⟨l,(app l).mpr (.inr kl),kl⟩
  have goodH : ∀ k, E k j → ok E C F Q S T w t h k := by
    intro k hk
    rcases (nj k).mp hk with m|rfl
    · obtain ⟨v,rv,_⟩ := existsRestriction E H h k
      obtain ⟨x,gx⟩ := (fg.1.1 k).mp m
      exact transportOK H fh fg rv (nested ((ordMember d.oa hi).1 k m) rg rv)
        ((restrictVal H rg k x).mp gx).2 gx (good k m)
    refine ⟨?_,⟨P,R,D,u,z,g,st,qu,hz,zd,rg,gp,zm⟩,
      ⟨P,R,D,u,s,z,x,g,st,qu,ss,hz,wx,rg,zw⟩,⟨P,R,D,u,s,z,y,g,st,qu,ss,hz,ty,rg,zt⟩⟩
    rintro ⟨v,hv,n⟩
    obtain rfl := uniqueVal fh hz hv
    exact zs n
  obtain ⟨hx,low⟩ := d.assemble sj ja hw ht fh goodH
  obtain ⟨_,r,pr,_,res,_⟩ := d.res.project _ _ _ _ _ _ _ _ sj d.last ja
  obtain ⟨b,bh⟩ := (pr.onto h).mp hx
  obtain ⟨hb,rb⟩ := (res b h).mp bh
  have bg : isRestriction E b i g := by
    obtain ⟨v,rv,_⟩ := existsRestriction E H b i
    have e := (existsRestriction E H h i).unique rg (nested (fun x hx => (nj x).mpr (.inl hx)) rb rv)
    exact e.symm ▸ rv
  have hits (v) (hv : E v U) (e : v = w ∨ v = t) : hit E U V v j b := by
    obtain ⟨q,rq,_⟩ := existsRestriction E H v j
    exact d.hitOf sj ja hb rb hv rq (low v e q rq)
  refine ⟨b,hb,bg,?_,j,nj,hits w hw (.inl rfl),hits t ht (.inr rfl)⟩
  rintro ⟨v,bv,n⟩
  exact (goodH i ((nj i).mpr (.inr rfl))).1 ⟨v,
    (restrictVal H rb i v).mpr ⟨(nj i).mpr (.inr rfl),bv⟩,n⟩

private theorem common (hw : E w U) (ht : E t U) (force : prefixForcing E U V T t w) :
    compatible E U V w t := by
  have H := d.data.H
  obtain ⟨h,fh,step⟩ := buildGraph H d.data.ac d.oa (fun _ hb => d.fn hb) V T w t
  let succeeds := fun i => ∃ g, isRestriction E h i g ∧
    ∃ b, E b U ∧ isRestriction E b i g ∧ candidate E U V T w t i b ∧
      ∃ y, G h i y ∧ G b i y
  -- Separate the failures in the ground. External well-foundedness is unnecessary.
  obtain ⟨X,hx⟩ := cut H a (fun i => ¬ succeeds i) (k := 6)
    (exist (restriction (s₂ 5) v1 v0 ⊓ exist (Core.mem v0 (s₃ 0) ⊓
      (restriction v0 v2 v1 ⊓ (candF (s₃ 0) (s₃ 1) (s₃ 2) (s₃ 3) (s₃ 4) v2 v0 ⊓
        exist (Core.eval (s₄ 5) v3 v0 ⊓ Core.eval v1 v3 v0)))))).not
    ![U,V,T,w,t,h] (by
      intro i
      simp only [sat_not,sat_ex,sat_inf,sr,sm,sc,sat_eval,Option.elim]
      rfl)
  have okH (k) (hk : E k a) (s : succeeds k) : ok E C F Q S T w t h k := by
    obtain ⟨p,rp,b,hb,rb,cb,y,hy,by'⟩ := s
    exact transportOK H fh (d.fn hb) rp rb hy by' (d.candidateOK hk hb cb)
  have all (i) (hi : E i a) : succeeds i := by
    by_contra n
    obtain ⟨k,hk,mn⟩ := d.oa.2.1 X (fun i h => ((hx i).mp h).1) ⟨i,(hx i).mpr ⟨hi,n⟩⟩
    obtain ⟨ka,fail⟩ := (hx k).mp hk
    obtain ⟨g,rg,_⟩ := existsRestriction E H h k
    have fg := restrOn H fh (d.oa.1 k ka) rg
    apply fail
    refine ⟨g,rg,step k ka g rg (d.makeCandidate ka hw ht force fg ?_)⟩
    intro l lk
    have la := d.oa.1 k ka l lk
    have s : succeeds l := by
      by_contra ns
      exact mn l ((hx l).mpr ⟨la,ns⟩) lk
    obtain ⟨p,rp,_⟩ := existsRestriction E H h l
    obtain ⟨y,gy⟩ := (fg.1.1 l).mp lk
    exact transportOK H fg fh (nested ((ordMember d.oa ka).1 l lk) rg rp) rp gy
      ((restrictVal H rg l y).mp gy).2 (okH l la s)
  obtain ⟨hu,low⟩ := d.assemble d.last (.inr rfl) hw ht fh (fun i hi => okH i hi (all i hi))
  exact ⟨h,hu,low w (.inl rfl) w (selfRes (d.fn hw)),low t (.inr rfl) t (selfRes (d.fn ht))⟩

end Setup

theorem ground_conditional (verify : Specs.JointFoundations.FND02.Iterations.verification_type.{w}) :
    Specs.JointFoundations.FND02.IterationMembership.ground_type.{w} := by
  intro A _ E H ac C val a Q S T F U V B oa inp sys fac last t ht
  have res := verify E H ac C val true a Q S T F oa inp sys fac
  have pre := (res.pre _ _ _ _ last).1
  let d : Setup E C a Q S T F U V B :=
    ⟨⟨H,ac,pre,val _ _ pre⟩,val,oa,inp,sys,fac,last,res⟩
  have main (v) (hv : E v U) (force : prefixForcing E U V T t v) :
      ∀ w, E w U → stronger E V w v → compatible E U V w t := by
    intro w hw wv
    apply d.common hw ht
    intro i hi j nj q hq qw
    exact force i hi j nj q hq (d.data.tr hq hw hv qw wv)
  exact ⟨fun v hv f => ⟨main v hv f,main v hv f⟩,generic H pre main ht⟩

theorem actual_conditional (verify : Specs.JointFoundations.FND02.Iterations.verification_type.{u+1}) :
    Specs.JointFoundations.FND02.IterationMembership.actual_type.{u} := by
  intro M _ tr E H ac C val a Q S T F U V B oa inp sys fac last t ht K gen hyp
  have k := (ExternalGround.groundGeneric M tr U V K (fun _ h => gen.1.1 _ h)).mpr gen
  exact (ground_conditional verify E H ac C val a Q S T F U V B oa inp sys fac last t ht).2 _ k hyp

theorem actual : Specs.JointFoundations.FND02.IterationMembership.actual_type.{u} :=
  actual_conditional.{u} Iterations.verification.{u+1}

theorem ground : Specs.JointFoundations.FND02.IterationMembership.ground_type.{w} :=
  ground_conditional.{w} Iterations.verification.{w}

theorem localTests : Specs.JointFoundations.FND02.IterationMembership.local_type.{u} :=
  localTests_conditional.{u}

end JointFoundations.FND02.IterationMembership
