import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakStringSize
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakDictionary
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakGrafting
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakCodes
open JointFoundations.FND02 FirstOrder.Language WeakRanks
open JointFoundations.FND02.Core (graphValue isOrdSet setIncl)
open WeakGrafting (Inj satInj seqGraph Supply satSupply omegaOrd idInj Test satTest
  Code Accept Coded satCoded graftSentence)
open WeakStringSize (sizeSentence)
open WeakDictionary (orderSentence)
open private satAnd satAll satEx satBall satBex satImp satOr satNeg satEq satIff satEval
  satOrdinal satMem satExact from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
variable {α : Type} {M : Type} [Nonempty M] {E : M → M → Prop}
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base

theorem transport (H : Weak E) {d a w f j : M} (hj : Inj E d w j)
    (hf : Inj E d a f) (onto : ∀ b, E b a → ∃ x, E x d ∧ graphValue E f x b) :
    ∃ g, Inj E a w g := by
  let R := fun b i => ∃ x, E x d ∧ graphValue E f x b ∧ graphValue E j x i
  have hu (b : M) (hb : E b a) : ∃! i, E i w ∧ R b i := by
    obtain ⟨x,hx,gx⟩ := onto b hb
    obtain ⟨i,hi,gi⟩ := (hj.1.2 x hx).exists
    refine ⟨i,⟨hi,x,hx,gx,gi⟩,?_⟩
    rintro k ⟨hk,y,hy,gy,gk⟩
    obtain rfl := hf.2 x hx y hy b hb ⟨gx,gy⟩
    exact (hj.1.2 x hx).unique ⟨hk,gk⟩ ⟨hi,gi⟩
  obtain ⟨g,hg,h⟩ := graphWeak H (Core.bex (u2 (0 : Fin 3))
    (bEval (u3 1) v0 v2 ⊓ bEval (u3 2) v0 v1)) ![d,f,j] a w R
    (by intro b i; simp only [satBex,satAnd,satBEval,Option.elim]; rfl) hu
  refine ⟨g,seqGraph hg (fun b hb => ?_),?_⟩
  · obtain ⟨i,hi,gi,_⟩ := h b hb
    exact ⟨i,hi,gi⟩
  rintro b hb c hc i hi ⟨gb,gc⟩
  obtain ⟨k,_,gk,x,hx,xb,xk⟩ := h b hb
  obtain ⟨l,_,gl,y,hy,yc,yl⟩ := h c hc
  obtain rfl := (hg.1.2 b hb).unique gb gk
  obtain rfl := (hg.1.2 c hc).unique gc gl
  obtain rfl := hj.2 x hx y hy i hi ⟨xk,yl⟩
  exact (hf.1.2 x hx).unique ⟨hb,xb⟩ ⟨hc,yc⟩

/-- The range of the exact ranks has no holes. For a putative gap z take
the least attained ordinal containing z, and use the local rank equation. -/
theorem rankRange (H : Weak E) {d r : M} (wf : MinimalOn E d r) :
    ∃ a, isOrdSet E a ∧ ∀ b, E b a ↔ ∃ x, E x d ∧ HasRank E d r x b := by
  obtain ⟨a,ha⟩ := imageWeak H (hasCheck (u2 (0 : Fin 2)) (u2 1) v1 v0)
    (sigmaHas ..) ![d,r] d (HasRank E d r) (fun _ _ => satHas H ..) (by
      intro x hx
      obtain ⟨b,hb⟩ := rankTotal H wf x hx
      exact ⟨b,hb,fun c hc => rankUnique H wf x hx c b hc hb⟩)
  have ord (b : M) (hb : E b a) : isOrdSet E b := by
    obtain ⟨x,hx,h⟩ := (ha b).mp hb
    exact (rankLower hx h).1
  refine ⟨a,ordWeak H ?_ (fun b hb => (ord b hb).1)
    (fun b hb c hc => ordCompare H (ord b hb) (ord c hc)),ha⟩
  intro b hb z hz
  obtain ⟨s,hs⟩ := subsetWeak H (Core.mem (u1 (0 : Fin 1)) v0) (fun _ => z) a
    (fun t => E z t) (fun _ => satMem ..)
  obtain ⟨t,ht,m⟩ := minimalWeak H s ⟨b,(hs b).mpr ⟨hb,hz⟩⟩
  obtain ⟨ta,zt⟩ := (hs t).mp ht
  obtain ⟨x,hx,k⟩ := (ha t).mp ta
  obtain ⟨y,hy,e,c,hc,u⟩ := (rankLower hx k).2.2 z zt
  have ca := (ha c).mpr ⟨y,hy,hc⟩
  rcases u with rfl|lt
  · exact ca
  obtain ⟨v,hv,vt⟩ := (rankLower hx k).2.1 y hy e
  obtain rfl := rankUnique H wf y hy c v hc hv
  exact (m c ((hs c).mpr ⟨ca,lt⟩) vt).elim

theorem ordinalCollapse : Expected.ordinalCollapse := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [collapseSentence,collapse,countable,wellOrder,Core.subset,Core.empty,satAll,
    satAnd,satEx,satBall,satBex,satImp,satNeg,satOr,satIff,satMem,satEq,satOrdinal,
    satInj,satEval,Option.elim]
  rintro w d r ⟨⟨j,hj⟩,lin,minim⟩
  have wf : MinimalOn E d r := by
    intro s sub h
    obtain ⟨x,hx⟩ := h
    exact minim s ⟨sub,fun k => k x hx⟩
  obtain ⟨a,oa,ha⟩ := rankRange H wf
  obtain ⟨f,gf,pick⟩ := graphWeak H (hasCheck (u2 (0 : Fin 2)) (u2 1) v1 v0)
    ![d,r] d a (HasRank E d r) (fun _ _ => satHas H ..) (by
      intro x hx
      obtain ⟨b,hb⟩ := rankTotal H wf x hx
      exact ⟨b,⟨(ha b).mpr ⟨x,hx,hb⟩,hb⟩,fun c hc => rankUnique H wf x hx c b hc.2 hb⟩)
  have val {x b : M} (hx : E x d) : graphValue E f x b ↔ HasRank E d r x b := by
    obtain ⟨c,_,gc,hc⟩ := pick x hx
    exact ⟨fun gb => (gf.1.2 x hx).unique gc gb ▸ hc,
      fun hb => rankUnique H wf x hx c b hc hb ▸ gc⟩
  have lower {x y b c : M} (hx : E x d) (hy : E y d)
      (gb : graphValue E f x b) (gc : graphValue E f y c) (e : graphValue E r x y) :
      E c b := by
    obtain ⟨i,hi,ib⟩ := (rankLower hx ((val hx).mp gb)).2.1 y hy e
    exact rankUnique H wf y hy i c hi ((val hy).mp gc) ▸ ib
  have inj : Inj E d a f := by
    refine ⟨seqGraph gf ?_,?_⟩
    · intro x hx
      obtain ⟨b,hb,g,_⟩ := pick x hx
      exact ⟨b,hb,g⟩
    rintro x hx y hy b _ ⟨gx,gy⟩
    rcases (lin x hx y hy).1 with (eq|e)|e
    · exact eq
    · have l := lower hx hy gx gy e
      exact (noCycle H b b l l).elim
    · have l := lower hy hx gy gx e
      exact (noCycle H b b l l).elim
  have onto : ∀ b, E b a → ∃ x, E x d ∧ graphValue E f x b := by
    intro b hb
    obtain ⟨x,hx,h⟩ := (ha b).mp hb
    exact ⟨x,hx,(val hx).mpr h⟩
  refine ⟨a,transport H hj inj onto,f,⟨⟨oa,inj⟩,onto⟩,?_⟩
  rintro x hx y hy b _ c _ ⟨gb,gc⟩
  refine ⟨lower hx hy gb gc,fun lt => ?_⟩
  rcases (lin x hx y hy).1 with (rfl|e)|e
  · obtain rfl := (gf.1.2 x hx).unique gb gc
    exact (noCycle H b b lt lt).elim
  · exact e
  · exact (noCycle H c b lt (lower hy hx gc gb e)).elim

def Trace (E : M → M → Prop) (T x p : M) :=
  ∀ s, E s p ↔ E s T ∧ setIncl E s x

theorem satTrace (T x p : α) (s : α → M) :
    Core.satisfies E (traceOf T x p) s ↔ Trace E (s T) (s x) (s p) := by
  simp only [traceOf,satExact,satAnd,satMem,Core.subset,satBall,Option.elim,Trace,setIncl]

theorem traceExists (H : Weak E) (T x : M) : ∃ p, Trace E T x p :=
  subsetWeak H (Core.subset v0 (u1 (0 : Fin 1))) (fun _ => x) T
    (fun s => setIncl E s x) (by intro s; simp only [Core.subset,satBall,satMem]; rfl)

omit [Nonempty M] in
theorem traceRecover (hw : Omega E w) (hx : Play E w a t x) (hp : Trace E t x p) :
    ∀ z, E z x ↔ ∃ s, E s p ∧ E z s := by
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,y,_,hy⟩ := hx.1.1 z hz
    obtain ⟨k,hk,sk⟩ := hw.1.2 i hi
    obtain ⟨s,hs,rs⟩ := hx.2 k hk
    exact ⟨s,(hp s).mpr ⟨hs,fun b h => ((rs b).mp h).1⟩,
      (rs z).mpr ⟨hz,i,(sk i).mpr (.inr rfl),y,hy⟩⟩
  · rintro ⟨s,hs,h⟩
    exact ((hp s).mp hs).2 z h

theorem subsetBound (H : Weak E) {w t : M} (hw : Omega E w) (hs : Supply E w t) :
    ∃ b, ∀ p, setIncl E p t → E p b := by
  obtain ⟨d,sd,f,_,levels⟩ := hs w ⟨omegaOrd H hw,idInj H w⟩
  obtain ⟨b,_,hb⟩ := levels w ((sd w).mpr (.inr rfl))
  obtain ⟨n,hn,_⟩ := hw.1.1
  obtain ⟨u,gu,hu⟩ := levels n ((sd n).mpr (.inl hn))
  exact ⟨b,fun p hp => (hb p).mpr (.inr ⟨n,hn,u,gu,fun z hz =>
    (hu z).mpr (.inl (hp z hz))⟩)⟩

theorem paths : Expected.paths := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [pathsSentence,settings,body,path,satAll,satEx,satAnd,satImp,satOmega,
    satSupply,satExact,satPlay,satTrace,satEq,Option.elim]
  rintro w a t ⟨⟨hw,_⟩,hs⟩
  constructor
  · obtain ⟨b,hb⟩ := subsetBound H hw hs
    obtain ⟨B,hB⟩ := subsetWeak H (path (u1 (0 : Fin 3)) (u1 1) (u1 2) v0) ![w,a,t] b
      (fun p => ∃ x, Play E w a t x ∧ Trace E t x p)
      (by intro p; simp only [path,satEx,satAnd,satPlay,satTrace,Option.elim]; rfl)
    refine ⟨B,fun p => (hB p).trans ⟨And.right,fun h => ⟨hb p ?_,h⟩⟩⟩
    obtain ⟨x,_,hp⟩ := h
    exact fun s h => ((hp s).mp h).1
  · intro x hx
    obtain ⟨p,hp⟩ := traceExists H t x
    refine ⟨p,hp,?_⟩
    rintro y ⟨hy,hq⟩
    exact extWeak H fun z => (traceRecover hw hy hq z).trans (traceRecover hw hx hp z).symm

omit [Nonempty M] in
theorem testCongr {d c l p h g x : M}
    (eq : ∀ y, E y d → Step E x y → (E y h ↔ E y g)) :
    Test E d c l p h x ↔ Test E d c l p g x := by
  unfold Test
  exact or_congr (and_congr_right fun _ => exists_congr fun y =>
    and_congr_right fun hy => and_congr_right fun e => not_congr (eq y hy e))
    (and_congr_right fun _ => or_congr (exists_congr fun y =>
      and_congr_right fun hy => and_congr_right fun e => eq y hy e) Iff.rfl)

/-- A partial evaluation has a child-closed domain. Bits outside it are ignored. -/
def PartEval (E : M → M → Prop) (d c l p a h : M) :=
  ∀ x, E x a → (E x d ∧ ∀ y, E y d → Step E x y → E y a) ∧
    (E x h ↔ Test E d c l p h x)

def partForm (d c l p a h : α) : Form α :=
  Core.ball a (Core.mem v0 (u1 d) ⊓
    Core.ball (u1 d) ((WeakTheory.step v1 v0).imp (Core.mem v0 (u2 a))) ⊓
    ((Core.mem v0 (u1 h)).iff (test (u1 d) (u1 c) (u1 l) (u1 p) (u1 h) v0)))

theorem satPart (d c l p a h : α) (s : α → M) :
    Core.satisfies E (partForm d c l p a h) s ↔
      PartEval E (s d) (s c) (s l) (s p) (s a) (s h) := by
  simp only [partForm,satBall,satAnd,satImp,satMem,satStep,satIff,satTest,Option.elim,PartEval]

def Terminal (E : M → M → Prop) (d : M) :=
  ∀ a, setIncl E a d → (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y a → ¬ Step E x y

theorem agreement (H : Weak E) {d c l p a b h g : M} (wf : Terminal E d)
    (ha : PartEval E d c l p a h) (hb : PartEval E d c l p b g) :
    ∀ x, E x a → E x b → (E x h ↔ E x g) := by
  obtain ⟨s,hs⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 3)) ⊓
    ((Core.mem v0 (u1 1)).iff (Core.mem v0 (u1 2))).not) ![b,h,g] a
    (fun x => E x b ∧ ¬ (E x h ↔ E x g))
    (by intro x; simp only [satAnd,satNeg,satIff,satMem,Option.elim]; rfl)
  intro z za zb
  by_contra bad
  obtain ⟨x,hx,m⟩ := wf s (fun i hi => (ha i ((hs i).mp hi).1).1.1)
    ⟨z,(hs z).mpr ⟨za,zb,bad⟩⟩
  obtain ⟨xa,xb,ne⟩ := (hs x).mp hx
  obtain ⟨⟨_,ca⟩,va⟩ := ha x xa
  obtain ⟨⟨_,cb⟩,vb⟩ := hb x xb
  apply ne
  refine va.trans ((testCongr ?_).trans vb.symm)
  intro y hy e
  by_contra n
  exact m y ((hs y).mpr ⟨ca y hy e,cb y hy e,n⟩) e

def Covered (E : M → M → Prop) (d c l p x : M) :=
  ∃ a h, PartEval E d c l p a h ∧ E x a

def coverForm (d c l p x : α) : Form α :=
  Core.exist (Core.exist (partForm (u2 d) (u2 c) (u2 l) (u2 p) v1 v0 ⊓ Core.mem (u2 x) v1))

theorem satCover (d c l p x : α) (s : α → M) :
    Core.satisfies E (coverForm d c l p x) s ↔ Covered E (s d) (s c) (s l) (s p) (s x) := by
  simp only [coverForm,satEx,satAnd,satPart,satMem,Option.elim,Covered]

theorem totalEval (H : Weak E) {d : M} (wf : Terminal E d) (c l p : M) :
    ∃ h, setIncl E h d ∧ PartEval E d c l p d h := by
  obtain ⟨h,hh⟩ := subsetWeak H (Core.exist (Core.exist
    (partForm (u3 (0 : Fin 4)) (u3 1) (u3 2) (u3 3) v1 v0 ⊓
      (Core.mem v2 v1 ⊓ Core.mem v2 v0)))) ![d,c,l,p] d
    (fun x => ∃ a h, PartEval E d c l p a h ∧ E x a ∧ E x h)
    (by intro x; simp only [satEx,satAnd,satPart,satMem,Option.elim]; rfl)
  have bits {a g x : M} (ev : PartEval E d c l p a g) (xa : E x a) :
      E x h ↔ E x g := by
    constructor
    · intro xh
      obtain ⟨_,b,k,eb,xb,xk⟩ := (hh x).mp xh
      exact (agreement H wf eb ev x xb xa).mp xk
    · exact fun xg => (hh x).mpr ⟨(ev x xa).1.1,a,g,ev,xa,xg⟩
  obtain ⟨g,hg⟩ := subsetWeak H (test (u1 (0 : Fin 5)) (u1 1) (u1 2) (u1 3) (u1 4) v0)
    ![d,c,l,p,h] d (Test E d c l p h) (by intro x; exact satTest ..)
  have compat (x : M) (hx : Covered E d c l p x) : E x h ↔ E x g := by
    obtain ⟨a,k,ev,xa⟩ := hx
    obtain ⟨⟨xd,cl⟩,v⟩ := ev x xa
    rw [hg,and_iff_right xd]
    exact (bits ev xa).trans (v.trans (testCongr fun y hy e => (bits ev (cl y hy e)).symm))
  obtain ⟨a,ha⟩ := subsetWeak H (Core.ball (u1 (0 : Fin 4)) ((WeakTheory.step v1 v0).imp
    (coverForm (u2 0) (u2 1) (u2 2) (u2 3) v0))) ![d,c,l,p] d
    (fun x => ∀ y, E y d → Step E x y → Covered E d c l p y)
    (by intro x; simp only [satBall,satImp,satStep,satCover,Option.elim]; rfl)
  have inc (x : M) (hx : Covered E d c l p x) : E x a := by
    obtain ⟨b,k,ev,xb⟩ := hx
    obtain ⟨⟨xd,cl⟩,_⟩ := ev x xb
    exact (ha x).mpr ⟨xd,fun y hy e => ⟨b,k,ev,cl y hy e⟩⟩
  have ev : PartEval E d c l p a g := by
    intro x hx
    obtain ⟨xd,cl⟩ := (ha x).mp hx
    refine ⟨⟨xd,fun y hy e => inc y (cl y hy e)⟩,?_⟩
    rw [hg,and_iff_right xd]
    exact testCongr fun y hy e => compat y (cl y hy e)
  suffices a = d by
    subst a
    exact ⟨g,fun x hx => ((hg x).mp hx).1,ev⟩
  apply extWeak H
  intro z
  refine ⟨fun h => ((ha z).mp h).1,fun zd => ?_⟩
  by_contra n
  obtain ⟨b,hb⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 1))).not (fun _ => a) d
    (fun x => ¬ E x a) (fun _ => satNeg .. |>.trans (not_congr (satMem ..)))
  obtain ⟨x,hx,m⟩ := wf b (fun y hy => ((hb y).mp hy).1) ⟨z,(hb z).mpr ⟨zd,n⟩⟩
  obtain ⟨xd,xa⟩ := (hb x).mp hx
  apply xa
  refine (ha x).mpr ⟨xd,fun y hy e => ⟨a,g,ev,?_⟩⟩
  by_contra ya
  exact m y ((hb y).mpr ⟨hy,ya⟩) e

theorem evaluation : Expected.evaluation := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [truthSentence,code,syntaxTree,truth,Core.subset,satAll,satEx,satAnd,satNeg,
    satImp,satOmega,satTree,satPlay,satMem,satBall,satIff,satEq,satTest,Option.elim]
  rintro w t d c l p ⟨hw,⟨⟨⟨⟨ht,_⟩,np⟩,_⟩,_⟩,_⟩
  obtain ⟨r,hr⟩ := edges H d
  have wf : Terminal E d := by
    intro a sub hn
    obtain ⟨x,hx,m⟩ := treeMinimal H hw ht np hr a sub hn
    exact ⟨x,hx,fun y hy e => m y hy ((hr x (sub x hx) y (sub y hy)).mpr e)⟩
  obtain ⟨h,sub,ev⟩ := totalEval H wf c l p
  refine ⟨h,⟨sub,fun x hx => (ev x hx).2⟩,?_⟩
  rintro g ⟨gs,ge⟩
  have eg : PartEval E d c l p d g :=
    fun x hx => ⟨⟨hx,fun _ hy _ => hy⟩,ge x hx⟩
  exact extWeak H fun x => ⟨fun gx => (agreement H wf eg ev x (gs x gx) (gs x gx)).mp gx,
    fun hx => (agreement H wf eg ev x (sub x hx) (sub x hx)).mpr hx⟩

/-- Two power operations suffice for the family of all payoffs. -/
theorem payoffBound (H : Weak E) {w t : M} (hw : Omega E w) (hs : Supply E w t) :
    ∃ b, ∀ A, (∀ p, E p A → setIncl E p t) → E A b := by
  obtain ⟨d,sd,f,_,levels⟩ := hs w ⟨omegaOrd H hw,idInj H w⟩
  obtain ⟨b,_,hb⟩ := levels w ((sd w).mpr (.inr rfl))
  obtain ⟨n,hn,_⟩ := hw.1.1
  obtain ⟨k,hk,sk⟩ := hw.1.2 n hn
  obtain ⟨u,gu,hu⟩ := levels n ((sd n).mpr (.inl hn))
  obtain ⟨v,gv,hv⟩ := levels k ((sd k).mpr (.inl hk))
  refine ⟨b,fun A hA => (hb A).mpr (.inr ⟨k,hk,v,gv,?_⟩)⟩
  intro p hp
  exact (hv p).mpr (.inr ⟨n,(sk n).mpr (.inr rfl),u,gu,fun z hz =>
    (hu z).mpr (.inl (hA p hp z hz))⟩)

theorem family (H : Weak E) {w t B : M} (hw : Omega E w) (hs : Supply E w t)
    (hB : ∀ p, E p B → setIncl E p t) :
    ∃ F, ∀ A, E A F ↔ Coded E w t B A := by
  obtain ⟨b,hb⟩ := payoffBound H hw hs
  obtain ⟨F,hF⟩ := subsetWeak H (coded (u1 (0 : Fin 3)) (u1 1) (u1 2) v0)
    ![w,t,B] b (Coded E w t B) (fun _ => satCoded ..)
  refine ⟨F,fun A => (hF A).trans ⟨And.right,fun h => ⟨hb A ?_,h⟩⟩⟩
  obtain ⟨d,c,l,_,ha⟩ := h
  exact fun p hp => hB p ((ha p).mp hp).1

def Algebra (E : M → M → Prop) (w t B F : M) :=
  (( (∀ A, E A F → setIncl E A B) ∧
     (∀ U, setIncl E U t → ∃ A, E A F ∧ ∀ p, E p A ↔ E p B ∧ ∃ x, E x p ∧ E x U)) ∧
     (∀ A, E A F → ∃ D, E D F ∧ ∀ p, E p D ↔ E p B ∧ ¬ E p A)) ∧
  ∀ f, Seq E F w f → ∃ D, E D F ∧ ∀ p, E p D ↔
    ∃ i, E i w ∧ ∃ A, graphValue E f i A ∧ E p A

theorem satSigma (w t B F : α) (s : α → M) :
    Core.satisfies E (sigma w t B F) s ↔ Algebra E (s w) (s t) (s B) (s F) := by
  simp only [sigma,opened,meets,complement,joined,Core.subset,satAll,satEx,satBall,
    satBex,satAnd,satImp,satMem,satNeg,satExact,satSequence,satEval,Option.elim,Algebra,setIncl]

theorem openLeaf (H : Weak E) {w t U : M} (hw : Omega E w) (sub : setIncl E U t) (B : M) :
    ∃ A, Coded E w t B A ∧ ∀ p, E p A ↔ E p B ∧ ∃ i, E i p ∧ E i U := by
  obtain ⟨z,hz,empty⟩ := hw.1.1
  obtain ⟨d,hd⟩ := (pairingSemantics E).mp
    (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) z z
  have zd : E z d := (hd z).mpr (.inl rfl)
  have eq (x : M) (hx : E x d) : x = z := ((hd x).mp hx).elim id id
  obtain ⟨l,hl⟩ := productWeak H d U
  have row (i : M) : graphValue E l z i ↔ E i U := by
    constructor
    · rintro ⟨p,hp,k⟩
      obtain ⟨x,_,j,hj,q⟩ := (hl p).mp hp
      exact (pairCoords q k).2 ▸ hj
    · intro hi
      obtain ⟨p,hp,_⟩ := pairWeak H z i
      exact ⟨p,(hl p).mpr ⟨z,zd,i,hi,hp⟩,hp⟩
  have tree : Tree E w w d := by
    intro x hx
    obtain rfl := (eq x hx).symm
    exact ⟨z,hz,⟨fun i h => (empty i h).elim,fun i h => (empty i h).elim⟩,
      fun i h => (empty i h).elim⟩
  have np : ¬ ∃ x, Play E w w d x := by
    rintro ⟨x,s,k⟩
    obtain ⟨n,hn,sn⟩ := hw.1.2 z hz
    obtain ⟨y,hy,g⟩ := k n hn
    obtain ⟨i,_,p,hp,q⟩ := (s.2 z hz).exists
    have py := (g p).mpr ⟨hp,z,(sn z).mpr (.inr rfl),i,q⟩
    exact empty p (eq y hy ▸ py)
  have codeOk : Code E w t d z l := by
    refine ⟨⟨⟨⟨⟨tree,z,zd,empty⟩,np⟩,fun i h => (empty i h).elim⟩,
      fun i h => (empty i h).elim⟩,?_⟩
    intro p hp
    obtain ⟨x,hx,i,hi,k⟩ := (hl p).mp hp
    exact ⟨x,hx,i,sub i hi,k⟩
  have leaf (y : M) (hy : E y d) : ¬ Step E z y := by
    rw [eq y hy]
    rintro ⟨_,n,_,k,dk,sk⟩
    obtain ⟨i,p,hp,_⟩ := (dk n).mp ((sk n).mpr (.inr rfl))
    exact empty p hp
  have wf : Terminal E d := by
    rintro a sa ⟨x,hx⟩
    refine ⟨x,hx,fun y hy => ?_⟩
    rw [eq x (sa x hx)]
    exact leaf y (sa y hy)
  obtain ⟨A,hA⟩ := subsetWeak H (meets v0 (u1 (0 : Fin 1))) (fun _ => U) B
    (fun p => ∃ i, E i p ∧ E i U) (by intro p; simp only [meets,satBex,satMem,Option.elim])
  refine ⟨A,⟨d,z,l,codeOk,fun p => (hA p).trans (and_congr_right fun _ => ?_)⟩,hA⟩
  constructor
  · rintro ⟨i,hi,iu⟩
    obtain ⟨h,sh,ev⟩ := totalEval H wf z l p
    refine ⟨h,⟨sh,fun x hx => (ev x hx).2⟩,z,?_,empty⟩
    exact (ev z zd).2.mpr (.inr ⟨empty z,.inr ⟨by
      rintro ⟨y,hy,e⟩
      exact leaf y hy e,i,hi,(row i).mpr iu⟩⟩)
  · rintro ⟨h,⟨sh,ev⟩,x,hx,_⟩
    have root : E z h := eq x (sh x hx) ▸ hx
    rcases (ev z zd).mp root with ⟨h,_⟩|⟨_,(⟨y,hy,e,_⟩|⟨_,i,hi,gi⟩)⟩
    · exact (empty z h).elim
    · exact (leaf y hy e).elim
    · exact ⟨i,hi,(row i).mp gi⟩

def GraftClosure : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
    Core.satisfies E truthSentence default →
    ∀ w t B F, Omega E w → Supply E w t → (∀ A, E A F ↔ Coded E w t B A) →
    (∀ A, E A F → ∃ D, E D F ∧ ∀ p, E p D ↔ E p B ∧ ¬ E p A) ∧
    ∀ f, Seq E F w f → ∃ D, E D F ∧ ∀ p, E p D ↔
      ∃ i, E i w ∧ ∃ A, graphValue E f i A ∧ E p A

theorem codesOfClosure (cl : GraftClosure) : Expected.borelCodes := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [codesSentence,settings,body,path,borel,Core.subset,satAll,satEx,satAnd,satImp,
    satExact,satPlay,satTrace,satOmega,satSupply,satCoded,satSigma,satMem,satBall,
    Option.elim]
  rintro w a t B ⟨⟨⟨hw,_⟩,hs⟩,hB⟩
  obtain ⟨F,hF⟩ := family H (B := B) hw hs (by
    intro p hp
    obtain ⟨x,_,tr⟩ := (hB p).mp hp
    exact fun s h => ((tr s).mp h).1)
  obtain ⟨co,un⟩ := cl M E H ((SetProof.consequence.{0} _ _).mp evaluation M E H) w t B F hw hs hF
  have alg : Algebra E w t B F := by
    refine ⟨⟨⟨?_,?_⟩,co⟩,un⟩
    · intro A hA p hp
      obtain ⟨d,c,l,_,h⟩ := (hF A).mp hA
      exact ((h p).mp hp).1
    · intro U hu
      obtain ⟨A,hA,h⟩ := openLeaf H hw hu B
      exact ⟨A,(hF A).mpr hA,h⟩
  exact ⟨⟨F,hF,alg⟩,fun A h => (hF A).mp (h.2 F alg)⟩

theorem borelCodes : Expected.borelCodes := by
  apply codesOfClosure
  intro M ne E H he
  have hg : Core.satisfies E graftSentence default :=
    (satImp truthSentence graftSentence default).mp
      ((SetProof.consequence.{0} _ _).mp WeakGrafting.result M E H) he
  simp only [graftSentence,complement,joined,satAll,satEx,satAnd,satBall,satBex,satImp,
    satMem,satNeg,satExact,satOmega,satSupply,satCoded,satSequence,satEval,Option.elim] at hg
  exact fun w t B F hw hs hF => hg w t B F ⟨⟨hw,hs⟩,hF⟩

theorem dictionaryOrder : Expected.dictionaryOrder := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  have hs := (SetProof.consequence.{0} _ _).mp WeakStringSize.result M E H
  have ho := (SetProof.consequence.{0} _ _).mp WeakDictionary.result M E H
  simp only [sizeSentence,orderSentence,dictionarySentence,satAll,satImp,satAnd] at hs ho ⊢
  exact fun w d h => ⟨hs w d h,ho w d h⟩

end PC2D1.FND06.WeakCodes
