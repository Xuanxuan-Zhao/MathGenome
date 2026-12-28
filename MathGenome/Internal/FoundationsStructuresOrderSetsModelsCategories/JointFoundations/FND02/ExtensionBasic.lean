import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ExtensionBasic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Core.ForcingSyntax FormulaTruth NameProof ExtensionProof TruthProof
open Specs.JointFoundations.FND02
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private transfer graphIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private pairUp graphDown pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
namespace BasicProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "v6" => some (some (some (some (some (some none)))))
variable {M W G : ZFSet.{u}} {P R : ↥M} {N : Names.Codes} {C : Atomic.Codes}
  {β : Type} {n : ℕ}

structure Closed (M : ZFSet.{u}) [Nonempty ↥M] : Prop where
  two : ∀ a b, ∃ c, twoSet (B M) a b c
  union : ∀ a, ∃ b, ∀ t, (B M) t b ↔ ∃ u, (B M) u a ∧ (B M) t u
  power : ∀ a, ∃ b, ∀ t, (B M) t b ↔ ∀ u, (B M) u t → (B M) u a
  inf : Core.satisfies (B M) infinityAx default

theorem closedSupport : Supported.{u} fun M _ => Closed M := by
  apply weaken (FormulaTruth.join (sentence pairingAx (fun _ h => h _ (by simp [Core.ZF])))
    (FormulaTruth.join (sentence unionAx (fun _ h => h _ (by simp [Core.ZF])))
      (FormulaTruth.join (sentence powerSetAx (fun _ h => h _ (by simp [Core.ZF])))
        (sentence infinityAx (fun _ h => h _ (by simp [Core.ZF]))))))
  exact fun M _ _ h => ⟨(pairingSemantics _).mp h.1,(unionSemantics _).mp h.2.1,
    (powerSetSemantics _).mp h.2.2.1,h.2.2.2⟩

variable [Nonempty ↥M]

theorem Closed.pairEx (h : Closed M) (x y : ↥M) : ∃ z, kuratowski (B M) x y z := by
  obtain ⟨s,hs⟩ := h.two x x
  obtain ⟨p,hp⟩ := h.two x y
  obtain ⟨z,hz⟩ := h.two s p
  exact ⟨z,s,hs,p,hp,hz⟩

theorem Closed.bound (h : Closed M) (a b : ↥M) :
    ∃ d, ∀ s q z, (B M) s a → (B M) q b → kuratowski (B M) s q z → (B M) z d := by
  obtain ⟨c,hc⟩ := h.two a b
  obtain ⟨e,he⟩ := h.union c
  obtain ⟨f,hf⟩ := h.power e
  obtain ⟨d,hd⟩ := h.power f
  refine ⟨d,?_⟩
  rintro s q z sa qb ⟨i,hi,j,hj,hz⟩
  have se := (he s).mpr ⟨a,(hc a).mpr (.inl rfl),sa⟩
  have qe := (he q).mpr ⟨b,(hc b).mpr (.inr rfl),qb⟩
  apply (hd z).mpr
  intro t ht
  apply (hf t).mpr
  intro x hx
  rcases (hz t).mp ht with rfl|rfl
  · rcases (hi x).mp hx with rfl|rfl <;> exact se
  · rcases (hj x).mp hx with rfl|rfl
    · exact se
    · exact qe

theorem Closed.domBound (h : Closed M) (a : ↥M) :
    ∃ d, ∀ x s p, (B M) x a → graphValue (B M) x s p → (B M) s d := by
  obtain ⟨b,hb⟩ := h.union a
  obtain ⟨c,hc⟩ := h.union b
  obtain ⟨d,hd⟩ := h.union c
  refine ⟨d,?_⟩
  rintro x s p hx ⟨z,hz,i,hi,j,hj,k⟩
  exact (hd s).mpr ⟨i,(hc i).mpr ⟨z,(hb z).mpr ⟨x,hx,hz⟩,(k i).mpr (.inl rfl)⟩,
    (hi s).mpr (.inl rfl)⟩

theorem Closed.dom (h : Closed M) (x : ↥M) :
    ∃ d, ∀ s p, graphValue (B M) x s p → (B M) s d := by
  obtain ⟨a,ha⟩ := h.two x x
  obtain ⟨d,hd⟩ := h.domBound a
  exact ⟨d,fun s p => hd x s p ((ha x).mpr (.inl rfl))⟩

def Entries (M : ZFSet.{u}) (b : ↥M) (F : ↥M → ↥M → Prop) :=
  ∀ z, (B M) z b ↔ ∃ s q, kuratowski (B M) s q z ∧ F s q

def CanBuild (M : ZFSet.{u}) [Nonempty ↥M] (g : Form (Option (Option β))) :=
  ∀ (v : β → ↥M) (F : ↥M → ↥M → Prop),
    (∀ s q, Core.satisfies (B M) g (fun i => i.elim q (fun j => j.elim s v)) ↔ F s q) →
    ∀ a b, (∀ s q, F s q → (B M) s a ∧ (B M) q b) → ∃ d, Entries M d F

theorem buildSupport (g : Form (Option (Option β))) :
    Supported.{u} fun M _ => CanBuild M g := by
  let f : Form (Option β) := exist (exist (Core.pair v1 v0 v2 ⊓
    Formula.relabel (Option.map (Option.map some)) g))
  apply weaken (FormulaTruth.join closedSupport (cutSupport f))
  intro M _ _ h v F hf a b bd
  obtain ⟨d,hd⟩ := h.1.bound a b
  let _ := interpret (B M)
  obtain ⟨t,ht⟩ := h.2 d v (fun z => ∃ s q, kuratowski (B M) s q z ∧ F s q) (by
    intro z
    simp only [f,Core.satisfies,existClause,Formula.realize_inf,pairReal,
      Formula.realize_relabel,Option.elim]
    refine exists_congr fun s => exists_congr fun q => and_congr_right' (Iff.trans ?_ (hf s q))
    unfold Core.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|i) <;> rfl)
  refine ⟨t,fun z => (ht z).trans ⟨And.right,fun k => ⟨?_,k⟩⟩⟩
  obtain ⟨s,q,hz,l⟩ := k
  exact hd s q z (bd s q l).1 (bd s q l).2 hz

abbrev Nm (N : Names.Codes) (P x : ↥M) := name Vmem N P.val x.val
abbrev Ev (N : Names.Codes) (G : ZFSet.{u}) (x : ↥M) (y : ↥W) :=
  val Vmem N G x.val y.val

structure Context (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M]
    (P R : ↥M) (o G W : ZFSet.{u}) : Prop where
  tr : transSet Vmem M
  cl : Closed M
  law : laws (M := ZFSet.{u}) Vmem N
  pos : isForcing Vmem P.val R.val o
  gen : isGeneric Vmem M P.val R.val G
  ext : ∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y
  tw : transSet Vmem W
  inc : M ⊆ W

variable {o : ZFSet.{u}} (h : Context N M P R o G W)
include h

theorem Context.child {x s p : ↥M} (nx : Nm N P x) (k : graphValue (B M) x s p) :
    Nm N P s ∧ (B M) p P := by
  obtain ⟨z,hz,kz⟩ := (graphIff h.tr x s p).mp k
  obtain ⟨t,nt,q,hq,l⟩ := (h.law.2.1 _ _).mp nx z hz
  obtain ⟨e,d⟩ := (pairEquality Vmem ambient _ _ _ _ _ _ kz l).mp rfl
  subst t q
  exact ⟨nt,hq⟩

theorem Context.liftName (y : ↥W) : ∃ x : ↥M, Nm N P x ∧ Ev N G x y := by
  obtain ⟨x,xm,nx,v⟩ := (h.ext y.val).mp y.property
  exact ⟨⟨x,xm⟩,nx,v⟩

theorem Context.value {x : ↥M} (nx : Nm N P x) : ∃ y : ↥W, Ev N G x y := by
  obtain ⟨y,v,_⟩ := (h.law.2.2.2.2.1 G).1 x.val
  exact ⟨⟨y,(h.ext y).mpr ⟨_,x.property,nx,v⟩⟩,v⟩

theorem Context.unique {x : ↥M} {y z : ↥W} (a : Ev N G x y) (b : Ev N G x z) : y = z :=
  Subtype.ext (((h.law.2.2.2.2.1 G).1 x.val).unique a b)

theorem Context.members {x : ↥M} {y : ↥W} (v : Ev N G x y) (t : ↥W) :
    (B W) t y ↔ ∃ s p : ↥M, graphValue (B M) x s p ∧ p.val ∈ G ∧ Ev N G s t := by
  refine ((h.law.2.2.2.2.1 G).2 _ _ v t.val).trans ?_
  constructor
  · rintro ⟨s,⟨p,pg,k⟩,e⟩
    obtain ⟨sm,pm,l⟩ := graphDown h.tr (x := x) k
    exact ⟨⟨s,sm⟩,⟨p,pm⟩,l,pg,e⟩
  rintro ⟨s,p,k,pg,e⟩
  exact ⟨_,⟨_,pg,(graphIff h.tr x s p).mp k⟩,e⟩

theorem Context.readEntries {b : ↥M} {F : ↥M → ↥M → Prop} (e : Entries M b F)
    (valid : ∀ s q, F s q → Nm N P s ∧ (B M) q P) :
    Nm N P b ∧ ∃ y : ↥W, Ev N G b y ∧ ∀ t : ↥W,
      (B W) t y ↔ ∃ s q : ↥M, F s q ∧ q.val ∈ G ∧ Ev N G s t := by
  have nb : Nm N P b := by
    apply (h.law.2.1 _ _).mpr
    intro z hz
    let u : ↥M := ⟨z,h.tr _ b.property _ hz⟩
    obtain ⟨s,q,k,l⟩ := (e u).mp hz
    exact ⟨_,(valid s q l).1,_,(valid s q l).2,pairUp h.tr k⟩
  obtain ⟨y,v⟩ := h.value nb
  refine ⟨nb,y,v,fun t => (h.members v t).trans ?_⟩
  constructor
  · rintro ⟨s,q,⟨z,hz,k⟩,g,a⟩
    obtain ⟨i,j,l,m⟩ := (e z).mp hz
    obtain ⟨x,y'⟩ := (pairEquality Vmem ambient _ _ _ _ _ _
      (pairUp h.tr k) (pairUp h.tr l)).mp rfl
    obtain rfl : s = i := Subtype.ext x
    obtain rfl : q = j := Subtype.ext y'
    exact ⟨_,_,m,g,a⟩
  rintro ⟨s,q,m,g,a⟩
  obtain ⟨z,k⟩ := h.cl.pairEx s q
  exact ⟨s,q,⟨z,(e z).mpr ⟨s,q,k,m⟩,k⟩,g,a⟩

theorem Context.topMem : o ∈ G := by
  obtain ⟨p,hp⟩ := h.gen.1.2.1
  exact h.gen.1.2.2.1 _ hp _ h.pos.2.1 (h.pos.2.2 _ (h.gen.1.1 p hp))

omit h

-- Slots q, s, τ, P, R, then the formula parameters.
def cutCode (f : Form (Params (Option (Fin n)))) :
    Form (Option (Option (Option (Option (Option (Fin n)))))) :=
  Core.mem v0 v3 ⊓ (exist (Core.eval v3 v2 v0 ⊓ Core.eval v5 v1 v0)) ⊓
    Formula.relabel (fun i => i.elim v0 fun j => j.elim v3 fun k =>
      k.elim v4 fun l => l.elim v1 fun r => some (some (some (some (some r))))) f

def topCode : Form (Option (Option (Option (Option Empty)))) :=
  Core.mem v1 v2 ⊓ Core.eq v0 v3

def productCode : Form (Option (Option (Option (Option Empty)))) :=
  exist (Core.eval v3 v2 v0) ⊓ Core.mem v0 v3

-- Slots r, π, τ, P, R. Inside the existentials q, p, σ precede them.
def unionCode : Form (Option (Option (Option (Option (Option Empty))))) :=
  Core.mem v0 v3 ⊓ exist (exist (exist
    (Core.eval v5 v2 v1 ⊓ Core.eval v2 v4 v0 ⊓
      Core.eval (some v6) v3 v1 ⊓ Core.eval (some v6) v3 v0)))

variable [Nonempty ↥W]
include h

omit [Nonempty ↥W] in
theorem Context.topImage (build : CanBuild M topCode) (a : ↥M)
    (na : ∀ s, (B M) s a → Nm N P s) :
    ∃ y : ↥W, ∀ t : ↥W, (B W) t y ↔ ∃ s : ↥M, (B M) s a ∧ Ev N G s t := by
  let one : ↥M := ⟨o,h.tr _ P.property _ h.pos.2.1⟩
  let _ := interpret (B M)
  obtain ⟨b,e⟩ := build (fun i => i.elim a fun j => j.elim one Empty.elim)
    (fun s q => (B M) s a ∧ q = one) (by intros; simp only [topCode,Core.satisfies,Formula.realize_inf,memReal,eqReal,Option.elim]) a P
    (by rintro s q ⟨sa,rfl⟩; exact ⟨sa,h.pos.2.1⟩)
  obtain ⟨_,y,_,hy⟩ := h.readEntries e (by
    rintro s q ⟨sa,rfl⟩
    exact ⟨na s sa,h.pos.2.1⟩)
  refine ⟨y,fun t => (hy t).trans ⟨?_,?_⟩⟩
  · rintro ⟨s,q,⟨sa,_⟩,_,v⟩
    exact ⟨s,sa,v⟩
  rintro ⟨s,sa,v⟩
  exact ⟨s,one,⟨sa,rfl⟩,h.topMem,v⟩

theorem Context.pairing (build : CanBuild M topCode) :
    Core.satisfies (B W) pairingAx default := by
  apply (pairingSemantics _).mpr
  intro a b
  obtain ⟨x,nx,vx⟩ := h.liftName a
  obtain ⟨y,ny,vy⟩ := h.liftName b
  obtain ⟨d,hd⟩ := h.cl.two x y
  obtain ⟨c,hc⟩ := h.topImage build d (by
    intro s hs
    rcases (hd s).mp hs with rfl|rfl
    · exact nx
    · exact ny)
  refine ⟨c,fun t => (hc t).trans ⟨?_,?_⟩⟩
  · rintro ⟨s,hs,v⟩
    rcases (hd s).mp hs with rfl|rfl
    · exact .inl (h.unique v vx)
    · exact .inr (h.unique v vy)
  rintro (rfl|rfl)
  · exact ⟨x,(hd x).mpr (.inl rfl),vx⟩
  · exact ⟨y,(hd y).mpr (.inr rfl),vy⟩

theorem Context.union (build : CanBuild M unionCode) :
    Core.satisfies (B W) unionAx default := by
  apply (unionSemantics _).mpr
  intro a
  obtain ⟨x,nx,vx⟩ := h.liftName a
  obtain ⟨d,hd⟩ := h.cl.dom x
  obtain ⟨c,hc⟩ := h.cl.domBound d
  let F := fun i r : ↥M => (B M) r P ∧ ∃ s p q, graphValue (B M) x s p ∧
    graphValue (B M) s i q ∧ stronger (B M) R r p ∧ stronger (B M) R r q
  let _ := interpret (B M)
  obtain ⟨b,e⟩ := build (fun i => i.elim x fun j => j.elim P fun k => k.elim R Empty.elim)
    F (by
      intro i r
      simp only [unionCode,Core.satisfies,Formula.realize_inf,memReal,existClause,realEval,
        Option.elim,F,stronger,and_assoc]) c P (by
      rintro i r ⟨hr,s,p,q,k,l,_⟩
      exact ⟨hc s i q (hd s p k) l,hr⟩)
  obtain ⟨_,y,_,hy⟩ := h.readEntries e (by
    rintro i r ⟨hr,s,p,q,k,l,_⟩
    exact ⟨(h.child (h.child nx k).1 l).1,hr⟩)
  have g := (transfer h.tr P R o G h.pos h.gen).2.1
  refine ⟨y,fun t => (hy t).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,r,⟨_,s,p,q,k,l,rp,rq⟩,rg,v⟩
    obtain ⟨ns,hp⟩ := h.child nx k
    obtain ⟨u,vu⟩ := h.value ns
    exact ⟨u,(h.members vx u).mpr ⟨s,p,k,g.2.2.1 r rg p hp rp,vu⟩,
      (h.members vu t).mpr ⟨i,q,l,g.2.2.1 r rg q (h.child ns l).2 rq,v⟩⟩
  rintro ⟨u,ua,tu⟩
  obtain ⟨s,p,k,pg,vu⟩ := (h.members vx u).mp ua
  obtain ⟨i,q,l,qg,v⟩ := (h.members vu t).mp tu
  obtain ⟨r,rg,rp,rq⟩ := g.2.2.2 p pg q qg
  exact ⟨i,r,⟨g.1 r rg,s,p,q,k,l,rp,rq⟩,rg,v⟩

theorem Context.truth {α : Type} {φ : Form α} {f : Form (Params α)}
    (fc : forcingConclusion C N φ f M)
    (v : α → ↥M) (w : α → ↥W) (nv : ∀ i, Nm N P (v i))
    (vw : ∀ i, Ev N G (v i) (w i)) :
    Core.satisfies (B W) φ w ↔ ∃ q : ↥M, q.val ∈ G ∧
      forces (B M) C P R Set.univ v (parse φ) Fin.elim0 q := by
  refine Iff.trans ?_ ((fc P R o h.pos v nv).2.2.1 G h.gen)
  refine ⟨fun a => ⟨W,h.ext,w,vw,a⟩,?_⟩
  rintro ⟨U,hu,u,vu,a⟩
  have e : U = W := ZFSet.ext fun y => (hu y).trans (h.ext y).symm
  subst U
  have k : u = w := funext fun i => h.unique (x := v i) (vu i) (vw i)
  subst u
  exact a

theorem Context.cut {φ : Form (Option (Fin n))} {f : Form (Params (Option (Fin n)))}
    (fc : forcingConclusion C N φ f M) (build : CanBuild M (cutCode f)) :
    forcedCut C N φ M P R G W := by
  intro τ v nt nv
  let u := fun (s : ↥M) (i : Option (Fin n)) => i.elim s v
  let F := fun s : ↥M => forces (B M) C P R Set.univ (u s) (parse φ) Fin.elim0
  let D := fun s q : ↥M => (B M) q P ∧
    (∃ p, graphValue (B M) τ s p ∧ stronger (B M) R q p) ∧ F s q
  have nu (s : ↥M) (ns : Nm N P s) : ∀ i, Nm N P (u s i) := by
    rintro (_|i)
    · exact ns
    · exact nv i
  obtain ⟨d,hd⟩ := h.cl.dom τ
  let _ := interpret (B M)
  obtain ⟨b,e⟩ := build (fun i => i.elim τ fun j => j.elim P fun k => k.elim R v)
    D (by
      intro s q
      simp only [cutCode,Core.satisfies,Formula.realize_inf,memReal,existClause,realEval,
        Formula.realize_relabel,Option.elim,and_assoc,D,stronger]
      refine and_congr_right fun _ => and_congr_right fun k => ?_
      obtain ⟨p,l,_⟩ := k
      refine Iff.trans ?_ ((fc P R o h.pos (u s) (nu s (h.child nt l).1)).1 q)
      unfold Core.satisfies
      apply iff_of_eq
      congr 1
      funext i
      rcases i with _|(_|(_|(_|i))) <;> rfl) d P (by
      rintro s q ⟨hq,⟨p,k,_⟩,_⟩
      exact ⟨hd s p k,hq⟩)
  obtain ⟨nb,y,vy,hy⟩ := h.readEntries e (by
    rintro s q ⟨hq,⟨p,k,_⟩,_⟩
    exact ⟨(h.child nt k).1,hq⟩)
  refine ⟨b,nb,e,?_⟩
  intro a w va vw
  have truthAt (s : ↥M) (t : ↥W) (ns : Nm N P s) (vt : Ev N G s t) :=
    h.truth fc (u s) (fun i => i.elim t w) (nu s ns) (by
      rintro (_|i)
      · exact vt
      · exact vw i)
  have g := (transfer h.tr P R o G h.pos h.gen).2.1
  refine ⟨y,vy,fun t => (hy t).trans ⟨?_,?_⟩⟩
  · rintro ⟨s,q,⟨_,⟨p,k,qp⟩,fq⟩,qg,vt⟩
    obtain ⟨ns,hp⟩ := h.child nt k
    exact ⟨(h.members va t).mpr ⟨s,p,k,g.2.2.1 q qg p hp qp,vt⟩,
      (truthAt s t ns vt).mpr ⟨q,qg,fq⟩⟩
  rintro ⟨ta,l⟩
  obtain ⟨s,p,k,pg,vt⟩ := (h.members va t).mp ta
  have ns := (h.child nt k).1
  obtain ⟨q,qg,fq⟩ := (truthAt s t ns vt).mp l
  obtain ⟨r,rg,rp,rq⟩ := g.2.2.2 p pg q qg
  exact ⟨s,r,⟨g.1 r rg,⟨p,k,rp⟩,(fc P R o h.pos (u s) (nu s ns)).2.1.1
    q r (g.1 q qg) (g.1 r rg) rq fq⟩,rg,vt⟩

theorem Context.sep {φ : Form (Option (Fin n))} (cut : forcedCut C N φ M P R G W) :
    Core.satisfies (B W) (Core.separation φ) default := by
  apply (separationSemantics _ φ).mpr
  intro a w
  obtain ⟨τ,nt,va⟩ := h.liftName a
  choose v nv vw using fun i => h.liftName (w i)
  obtain ⟨b,_,_,k⟩ := cut τ v nt nv
  obtain ⟨y,_,hy⟩ := k a w va vw
  exact ⟨y,hy⟩

omit h

def memberTest : Form (Option (Fin 1)) := Core.mem none (some 0)
def subsetTest : Form (Option (Fin 1)) := Core.subset none (some 0)

omit [Nonempty ↥W] in
theorem extInner (tw : transSet Vmem W) (a b : ↥W)
    (e : ∀ t, (B W) t a ↔ (B W) t b) : a = b := by
  apply Subtype.ext
  apply ZFSet.ext
  intro t
  exact ⟨fun k => (e ⟨t,tw _ a.property _ k⟩).mp k,
    fun k => (e ⟨t,tw _ b.property _ k⟩).mpr k⟩

include h

-- The membership cut is restricted further to conditions extending an
-- activating condition in τ. This still represents every internal subset.
theorem Context.power (prod : CanBuild M productCode) (top : CanBuild M topCode)
    (mc : forcedCut C N memberTest M P R G W)
    (sc : forcedCut C N subsetTest M P R G W) :
    Core.satisfies (B W) powerSetAx default := by
  apply (powerSetSemantics _).mpr
  intro a
  obtain ⟨x,nx,va⟩ := h.liftName a
  obtain ⟨d,hd⟩ := h.cl.dom x
  let _ := interpret (B M)
  obtain ⟨z,hz⟩ := prod (fun i => i.elim x fun j => j.elim P Empty.elim)
    (fun s q => (∃ p, graphValue (B M) x s p) ∧ (B M) q P) (by
      intros
      simp only [Core.satisfies,productCode,Formula.realize_inf,existClause,realEval,
        memReal,Option.elim]) d P (by
      rintro s q ⟨⟨p,k⟩,hq⟩
      exact ⟨hd s p k,hq⟩)
  obtain ⟨D,hD⟩ := h.cl.power z
  have nd (b : ↥M) (hb : (B M) b D) : Nm N P b := by
    apply (h.law.2.1 _ _).mpr
    intro t ht
    let i : ↥M := ⟨t,h.tr _ b.property _ ht⟩
    obtain ⟨s,q,k,⟨p,l⟩,hq⟩ := (hz i).mp ((hD b).mp hb i ht)
    exact ⟨_,(h.child nx l).1,_,hq,pairUp h.tr k⟩
  obtain ⟨c,hc⟩ := h.topImage top D nd
  have covers (t : ↥W) (sub : ∀ u, (B W) u t → (B W) u a) : (B W) t c := by
    obtain ⟨r,nr,vt⟩ := h.liftName t
    obtain ⟨b,_,e,k⟩ := mc x (fun _ => r) nx (fun _ => nr)
    obtain ⟨y,vy,hy⟩ := k a (fun _ => t) va (fun _ => vt)
    have eq : y = t := extInner h.tw y t (fun u => (hy u).trans
      ⟨fun l => l.2,fun l => ⟨sub u l,l⟩⟩)
    subst y
    refine (hc t).mpr ⟨b,(hD b).mpr ?_,vy⟩
    intro i hi
    obtain ⟨s,q,l,hq,⟨p,m,_⟩,_⟩ := (e i).mp hi
    exact (hz i).mpr ⟨s,q,l,⟨p,m⟩,hq⟩
  obtain ⟨y,hy⟩ := (separationSemantics _ subsetTest).mp (h.sep sc) c (fun _ => a)
  let _ := interpret (B W)
  refine ⟨y,fun t => (hy t).trans ?_⟩
  simp only [Core.satisfies,subsetTest,Core.subset,Core.ball,univClause,
    Formula.realize_imp,memReal,Option.elim]
  exact ⟨And.right,fun sub => ⟨covers t sub,sub⟩⟩

theorem Context.inductiveSet :
    Core.satisfies (B W) emptySetAx default ∧ Core.satisfies (B W) infinityAx default := by
  obtain ⟨a,⟨e,ea,empty⟩,step⟩ := (infinitySemantics _).mp h.cl.inf
  let lift := fun x : ↥M => (⟨x.val,h.inc x.property⟩ : ↥W)
  have emp (t : ↥W) (ht : (B W) t (lift e)) := empty ⟨_,h.tr _ e.property _ ht⟩ ht
  refine ⟨(emptySetSemantics _).mpr ⟨lift e,emp⟩,
    (infinitySemantics _).mpr ⟨lift a,⟨lift e,ea,emp⟩,?_⟩⟩
  intro t ht
  let x : ↥M := ⟨t.val,h.tr _ a.property _ ht⟩
  obtain ⟨u,ua,k⟩ := step x ht
  refine ⟨lift u,ua,fun s => ⟨?_,?_⟩⟩
  · intro hs
    let z : ↥M := ⟨s.val,h.tr _ u.property _ hs⟩
    exact ((k z).mp hs).imp id (fun (eq : z = x) => Subtype.ext (congrArg (fun r : ↥M => r.val) eq))
  rintro (hs|rfl)
  · exact (k ⟨s.val,h.tr _ x.property _ hs⟩).mpr (.inl hs)
  exact (k x).mpr (.inr rfl)

theorem Context.foundation : Core.satisfies (B W) foundationAx default := by
  apply (foundationSemantics _).mpr
  rintro a ⟨x,hx⟩
  have f := (foundationSemantics Vmem).mp (ambient.{u} foundationAx (by simp [Core.ZF]))
  obtain ⟨t,ht,k⟩ := f a.val ⟨x.val,hx⟩
  exact ⟨⟨t,h.tw _ a.property _ ht⟩,ht,fun y => k y.val⟩
omit h

theorem finish (law : laws (M := ZFSet.{u}) Vmem N)
    (φ : Form (Option (Fin n)))
    (f : Form (Params (Option (Fin n))))
    (fm fs : Form (Params (Option (Fin 1))))
    (tr : transSet Vmem M) (cl : Closed M)
    (ex : extensionFacts N M) (fc : forcingConclusion C N φ f M)
    (mc : forcingConclusion C N memberTest fm M)
    (sc : forcingConclusion C N subsetTest fs M)
    (bc : CanBuild M (cutCode f)) (bm : CanBuild M (cutCode fm))
    (bs : CanBuild M (cutCode fs)) (top : CanBuild M topCode)
    (prod : CanBuild M productCode) (un : CanBuild M unionCode) :
    basicResult C N φ f M := by
  refine ⟨ex,fc,?_⟩
  intro P R o G pos gen W _ hw
  obtain ⟨U,hu,tu,inc,_⟩ := ex _ _ o G P.property R.property pos gen.1
  have e : U = W := ZFSet.ext fun y => (hu y).trans (hw y).symm
  subst U
  have h : Context N M P R o G W := ⟨tr,cl,law,pos,gen,hw,tu,inc⟩
  have cut := h.cut fc bc
  refine ⟨cut,?_⟩
  intro σ hs
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (extensionalitySemantics _).mpr (extInner tu)
  · exact h.inductiveSet.1
  · exact h.foundation
  · exact h.inductiveSet.2
  · exact h.pairing top
  · exact h.union un
  · exact h.power prod top (h.cut mc bm) (h.cut sc bs)
  · exact h.sep cut

end BasicProof
open BasicProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

theorem extensionBasic : Specs.JointFoundations.FND02.extensionBasic_type.{u} := by
  obtain ⟨C,N,law,ft⟩ := forcingTheorem.{u}
  refine ⟨C,N,law,?_⟩
  intro n φ
  have each {k : ℕ} (ψ : Form (Option (Fin k))) :
      ∃ g : Form (Params (Option (Fin k))), Supported.{u} fun M _ =>
        extensionFacts N M ∧ forcingConclusion C N ψ g M ∧ CanBuild M (cutCode g) := by
    obtain ⟨g,S,hz,h⟩ := ft ψ
    have a : Supported.{u} fun M _ =>
        extensionFacts N M ∧ forcingConclusion C N ψ g M := by
      refine ⟨S,hz,?_⟩
      intro M _ tr hs
      exact ((h M tr).2 hs).2.2
    refine ⟨g,weaken (FormulaTruth.join a (buildSupport (cutCode g))) ?_⟩
    exact fun _ _ _ l => ⟨l.1.1,l.1.2,l.2⟩
  obtain ⟨f,a⟩ := each φ
  obtain ⟨fm,b⟩ := each memberTest
  obtain ⟨fs,c⟩ := each subsetTest
  obtain ⟨S,hz,h⟩ := FormulaTruth.join a (FormulaTruth.join b (FormulaTruth.join c
    (FormulaTruth.join closedSupport (FormulaTruth.join (buildSupport topCode)
      (FormulaTruth.join (buildSupport productCode) (buildSupport unionCode))))))
  refine ⟨f,S,hz,?_⟩
  intro M _ tr
  have result (hs : ∀ σ ∈ S, Core.satisfies (inner Vmem M) σ default) :
      basicResult C N φ f M := by
    obtain ⟨⟨ex,fc,bc⟩,⟨_,mc,bm⟩,⟨_,sc,bs⟩,cl,top,prod,un⟩ := h M tr hs
    exact finish law φ f fm fs tr cl ex fc mc sc bc bm bs top prod un
  exact ⟨fun H => result fun σ hσ => H σ (hz hσ),result⟩

end JointFoundations.FND02
