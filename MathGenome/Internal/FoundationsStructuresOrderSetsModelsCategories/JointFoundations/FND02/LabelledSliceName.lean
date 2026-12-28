import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LiftMaster
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LabelledSliceName
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core Core.Forcing Core.Names Codes Codes.Grid HProof LiftProof
open Specs.JointFoundations.FND02.LabelledSliceName
open Specs.JointFoundations.FND02.SmallNames (smallName)
open private two extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private NameProof.evaluate NameProof.unfoldName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

namespace SliceNameProof
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
variable {P t i W x y a b h k ω H : A} {L : Names.Codes}

lemma doubleExists (Z : modelsZF E) (t a b : A) : ∃! h, doubletonName E t a b h := by
  obtain ⟨p,hp,_⟩ := pairExists E Z a t
  obtain ⟨q,hq,_⟩ := pairExists E Z b t
  obtain ⟨s,hs⟩ := two Z p q
  have e : doubletonName E t a b s := by
    intro z
    rw [hs]
    exact or_congr
      ⟨fun e => e.symm ▸ hp,fun r => (pairExists E Z a t).unique r hp⟩
      ⟨fun e => e.symm ▸ hq,fun r => (pairExists E Z b t).unique r hq⟩
  exact ⟨s,e,fun _ r => extSet Z fun z => (r z).trans (e z).symm⟩

lemma nameExists (Z : modelsZF E) (t a b : A) : ∃! h, pairName E t a b h := by
  obtain ⟨s,hs,us⟩ := doubleExists Z t a a
  obtain ⟨u,hu,uu⟩ := doubleExists Z t a b
  obtain ⟨d,hd,ud⟩ := doubleExists Z t s u
  refine ⟨d,⟨s,u,hs,hu,hd⟩,?_⟩
  rintro e ⟨r,v,hr,hv,he⟩
  apply ud
  rwa [← us r hr,← uu v hv]

lemma doubleValid (Z : modelsZF E) (tp : E t P) (na : isName E P a) (nb : isName E P b)
    (p : doubletonName E t a b h) : isName E P h := by
  apply (NameProof.unfoldName Z P h).mpr
  intro z hz
  rcases (p z).mp hz with e|e
  · exact ⟨a,na,t,tp,e⟩
  exact ⟨b,nb,t,tp,e⟩

section
variable (D : Data E k ω) (l : ∀ z, E z H ↔ good E k z)
include D l

lemma doubleIn (ht : E t H) (ha : E a H) (hb : E b H)
    (p : doubletonName E t a b h) : E h H := by
  obtain ⟨r,hr,_⟩ := pairExists E D.z a t
  obtain ⟨s,hs,_⟩ := pairExists E D.z b t
  apply pairIn D l (kp D l ha ht hr) (kp D l hb ht hs)
  intro z
  rw [p]
  exact or_congr
    ⟨fun e => (pairExists E D.z a t).unique e hr,fun e => e.symm ▸ hr⟩
    ⟨fun e => (pairExists E D.z b t).unique e hs,fun e => e.symm ▸ hs⟩

lemma doubleAbs (t a b h : Part E H) :
    doubletonName (ed E H) t a b h ↔ doubletonName E t.val a.val b.val h.val := by
  simp only [doubletonName,pairIff D l]
  constructor
  · intro p z
    constructor
    · exact fun hz => (p ⟨z,tr D l _ h.property _ hz⟩).mp hz
    intro e
    have zh : E z H := e.elim (kp D l a.property t.property) (kp D l b.property t.property)
    exact (p ⟨z,zh⟩).mpr e
  exact fun p z => p z.val

lemma nameAbs (t a b h : Part E H) :
    pairName (ed E H) t a b h ↔ pairName E t.val a.val b.val h.val := by
  simp only [pairName,doubleAbs D l]
  constructor
  · exact fun ⟨s,u,p,q,r⟩ => ⟨s.val,u.val,p,q,r⟩
  rintro ⟨s,u,p,q,r⟩
  exact ⟨⟨s,doubleIn D l t.property a.property a.property p⟩,
    ⟨u,doubleIn D l t.property a.property b.property q⟩,p,q,r⟩

lemma restrictAbs (x i a : Part E H) :
    isRestriction (ed E H) x i a ↔ isRestriction E x.val i.val a.val := by
  simp only [isRestriction,pairIff D l]
  constructor
  · intro p z
    constructor
    · intro hz
      obtain ⟨zx,j,hj,y,e⟩ := (p ⟨z,tr D l _ a.property _ hz⟩).mp hz
      exact ⟨zx,j.val,hj,y.val,e⟩
    rintro ⟨zx,j,hj,y,e⟩
    have zh := tr D l _ x.property _ zx
    obtain ⟨jh,yh⟩ := components D l zh e
    exact (p ⟨z,zh⟩).mpr ⟨zx,⟨j,jh⟩,hj,⟨y,yh⟩,e⟩
  intro p z
  constructor
  · intro hz
    obtain ⟨zx,j,hj,y,e⟩ := (p z.val).mp hz
    obtain ⟨jh,yh⟩ := components D l z.property e
    exact ⟨zx,⟨j,jh⟩,hj,⟨y,yh⟩,e⟩
  rintro ⟨zx,j,hj,y,e⟩
  exact (p z.val).mpr ⟨zx,j.val,hj,y.val,e⟩
end

local notation "s2" a:max => some (some a)
local notation "s4" a:max => some (some (some (some a)))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

def doubleF (t a b h : α) : Form α :=
  univ ((mem v0 (some h)).iff (pair (some a) (some t) v0 ⊔ pair (some b) (some t) v0))

def pairF (t a b h : α) : Form α :=
  exist (exist (doubleF (s2 t) (s2 a) (s2 a) v1 ⊓ doubleF (s2 t) (s2 a) (s2 b) v0 ⊓
    doubleF (s2 t) v1 v0 (s2 h)))

def restrictF (x i a : α) : Form α :=
  univ ((mem v0 (some a)).iff (restrictedEntry (some x) (some i) v0))

lemma pairReal (t a b h : α) (v : α → A) :
    satisfies E (pairF t a b h) v ↔ pairName E (v t) (v a) (v b) (v h) := by
  simp only [pairF,doubleF,pairName,doubletonName,sat_ex,sat_inf,sat_all,
    Truth.sat_iff,memClause,sat_or,sat_pair,Option.elim,and_assoc]

lemma restrictReal (x i a : α) (v : α → A) :
    satisfies E (restrictF x i a) v ↔ isRestriction E (v x) (v i) (v a) := by
  simp only [restrictF,restrictedEntry,isRestriction,sat_all,Truth.sat_iff,memClause,
    sat_inf,sat_bex,sat_ex,sat_pair,Option.elim]

def certF (t x c : α) : Form α :=
  exist (checksForm v0 (some t) ⊓ Core.eval v0 (some x) (some c))

def rowF (t i x z : α) : Form α :=
  exist (exist (exist (exist (
    restrictF (s4 x) (s4 i) v3 ⊓ Core.eval (s4 x) (s4 i) v2 ⊓
    certF (s4 t) (s4 x) v1 ⊓ pairF (s4 t) v1 v2 v0 ⊓ pair v0 v3 (s4 z)))))

def Row (E : A → A → Prop) (t i x z : A) :=
  ∃ w y c h, isRestriction E x i w ∧ graphValue E x i y ∧
    (∃ f, Checks E f t ∧ graphValue E f x c) ∧ pairName E t c y h ∧ kuratowski E h w z

lemma rowReal (t i x z : α) (v : α → A) :
    satisfies E (rowF t i x z) v ↔ Row E (v t) (v i) (v x) (v z) := by
  simp only [rowF,Row,certF,sat_ex,sat_inf,restrictReal,sat_eval,checksReal,pairReal,
    sat_pair,Option.elim,and_assoc]

def imageF (t i W d : α) : Form α :=
  univ ((mem v0 (some d)).iff (bex (some W) (rowF (s2 t) (s2 i) v0 v1)))

lemma imageReal (t i W d : α) (v : α → A) :
    satisfies E (imageF t i W d) v ↔
      ∀ z, E z (v d) ↔ ∃ x, E x (v W) ∧ Row E (v t) (v i) x z := by
  simp only [imageF,sat_all,Truth.sat_iff,memClause,sat_bex,rowReal,Option.elim]

lemma rowUnique (Z : modelsZF E) (wf : WellFounded E) (law : laws E L)
    (uy : ∀ y', graphValue E x i y' → y' = y)
    (r : Row E t i x a) (s : Row E t i x b) : a = b := by
  obtain ⟨w,v,c,h,rw,gv,⟨f,hf,fc⟩,ph,pa⟩ := r
  obtain ⟨w',v',c',h',rw',gv',⟨g,hg,gc⟩,ph',pb⟩ := s
  have ew := (existsRestriction E Z x i).unique rw rw'
  have ev := (uy v gv).trans (uy v' gv').symm
  have ec := ((law.2.2.1 t).1 x).unique (checksSound wf Z law hf x c fc)
    (checksSound wf Z law hg x c' gc)
  subst w' v' c'
  have eh := (nameExists Z t c v).unique ph ph'
  subst h'
  exact (pairExists E Z h w).unique pa pb

section
variable (D : Data E k ω) (l : ∀ z, E z H ↔ good E k z)
include D l

lemma pairInLevel (ht : E t H) (ha : E a H) (hb : E b H)
    (p : pairName E t a b h) : E h H := by
  obtain ⟨s,u,r,v,e⟩ := p
  exact doubleIn D l ht (doubleIn D l ht ha ha r) (doubleIn D l ht ha hb v) e

lemma rowAbs {f : A} (wf : WellFounded E) (law : laws E L)
    (t i x z : Part E H) (fh : E f H) (rules : Checks E f t.val)
    (has : ∀ c, check E L t.val x.val c → graphValue E f x.val c) :
    Row (ed E H) t i x z ↔ Row E t.val i.val x.val z.val := by
  simp only [Row,restrictAbs D l,valueIff D l,checksAbs D l,SliceNameProof.nameAbs D l,pairIff D l]
  constructor
  · rintro ⟨w,y,c,h,r,v,⟨g,p,q⟩,u,e⟩
    exact ⟨w.val,y.val,c.val,h.val,r,v,⟨g.val,p,q⟩,u,e⟩
  rintro ⟨w,y,c,h,r,v,⟨g,p,q⟩,u,e⟩
  obtain ⟨hh,wh⟩ := components D l z.property e
  have gv := has c (checksSound wf D.z law p _ _ q)
  exact ⟨⟨w,wh⟩,⟨y,(values D l x.property v).2⟩,⟨c,(values D l fh gv).2⟩,⟨h,hh⟩,
    r,v,⟨⟨f,fh⟩,rules,gv⟩,u,e⟩

lemma topExists {R o N : A} [Nonempty (Part E H)]
    (pos : greatest E P R o) (pn : E P N) (rn : E R N)
    (inc : Omega.incl E N H) (ref : Reflects E N H) :
    ∃ t, greatest E P R t ∧ E t N := by
  let v : Fin 2 → Part E H := ![⟨P,inc _ pn⟩,⟨R,inc _ rn⟩]
  let p : Form (Option (Fin 2)) := mem none (some 0) ⊓
    ball (some 0) (Core.eval (s2 1) v0 v1)
  have test (y : Part E H) :
      satisfies (ed E H) p (fun j => j.elim y v) ↔ greatest E P R y.val := by
    simp only [p,Core.ball,sat_inf,sat_all,sat_imp,memClause,sat_eval,Option.elim,
      valueIff D l]
    exact and_congr_right' ⟨fun h x hx => h ⟨x,tr D l _ (inc _ pn) _ hx⟩ hx,
      fun h x hx => h x.val hx⟩
  obtain ⟨y,yn,hy⟩ := ref p v (by intro j; fin_cases j; exact pn; exact rn)
    ⟨⟨o,tr D l _ (inc _ pn) _ pos.1⟩,(test _).mpr pos⟩
  exact ⟨y.val,(test y).mp hy,yn⟩
end

def ImageSet (E : A → A → Prop) (t i W d : A) :=
  ∀ z, E z d ↔ ∃ x, E x W ∧ Row E t i x z

lemma imageExists (D : Data E k ω) (l : ∀ z, E z H ↔ good E k z)
    (wh : E W H) (total : ∀ x, E x W → ∃! z, Row E t i x z)
    (inside : ∀ x, E x W → ∀ z, Row E t i x z → E z H) :
    ∃ d, E d H ∧ ImageSet E t i W d := by
  let p : Form (Option (Option (Fin 2))) := rowF (s2 0) (s2 1) v1 v0
  have spec (x z : A) : instanceRel E p ![t,i] x z ↔ Row E t i x z :=
    rowReal _ _ _ _ _
  obtain ⟨f,⟨fn,ev⟩,_⟩ := exactGraph E D.z p ![t,i] W (by
    intro x hx
    simp only [spec]
    exact total x hx)
  obtain ⟨d,rd,_⟩ := existsRange E D.z f
  have im : ImageSet E t i W d := by
    intro z
    rw [rd]
    exact exists_congr fun x => (ev x z).trans (and_congr_right' (spec x z))
  refine ⟨d,close D l (rangeSmall D fn (sm D l wh) rd) ?_,im⟩
  intro z hz
  obtain ⟨x,hx,r⟩ := (im z).mp hz
  exact inside x hx z r

lemma imageReflect {N d f : A} [Nonempty (Part E H)]
    (D : Data E k ω) (l : ∀ z, E z H ↔ good E k z)
    (wf : WellFounded E) (law : laws E L) (fh : E f H) (rules : Checks E f t)
    (has : ∀ x, E x W → ∀ c, check E L t x c → graphValue E f x c)
    (inc : Omega.incl E N H) (ref : Reflects E N H)
    (tn : E t N) (in' : E i N) (wn : E W N)
    (dh : E d H) (im : ImageSet E t i W d) : E d N := by
  let T : Part E H := ⟨t,inc _ tn⟩
  let I : Part E H := ⟨i,inc _ in'⟩
  let B : Part E H := ⟨W,inc _ wn⟩
  let v : Fin 3 → Part E H := ![T,I,B]
  let p : Form (Option (Fin 3)) := imageF (some 0) (some 1) (some 2) none
  have test (a : Part E H) :
      satisfies (ed E H) p (fun j => j.elim a v) ↔
        ∀ z : Part E H, E z.val a.val ↔ E z.val d := by
    unfold p
    rw [imageReal]
    apply forall_congr'
    intro z
    rw [im z.val]
    apply iff_congr Iff.rfl
    change (∃ x : Part E H, E x.val W ∧ Row (ed E H) T I x z) ↔ _
    constructor
    · rintro ⟨x,hx,r⟩
      exact ⟨x.val,hx,(rowAbs D l wf law T I x z fh rules (has _ hx)).mp r⟩
    rintro ⟨x,hx,r⟩
    let X : Part E H := ⟨x,tr D l _ B.property _ hx⟩
    exact ⟨X,hx,(rowAbs D l wf law T I X z fh rules (has _ hx)).mpr r⟩
  obtain ⟨a,an,ha⟩ := ref p v (by intro j; fin_cases j; exact tn; exact in'; exact wn)
    ⟨⟨d,dh⟩,(test _).mpr fun _ => Iff.rfl⟩
  have eq : a.val = d := by
    apply extSet D.z
    intro z
    exact ⟨fun hz => ((test a).mp ha ⟨z,tr D l _ a.property _ hz⟩).mp hz,
      fun hz => ((test a).mp ha ⟨z,tr D l _ dh _ hz⟩).mpr hz⟩
  exact eq ▸ an

end SliceNameProof
open SliceNameProof

theorem labelledSliceName : labelledSliceName_type.{w} := by
  intro A inst E C L K P R o k θ N i W Z ac wf dec _po top reg rt lev model pk in' wn wk rows
  have law := dec.1
  obtain ⟨ω,D,_⟩ := regularData Z ac rt
  obtain ⟨w,B,_⟩ := regularData Z ac reg
  obtain ⟨H,l⟩ := level D
  obtain ⟨U,u⟩ := level B
  obtain ⟨T,ht,th⟩ := lev
  have et : T = U := (levelReal B u ![k,T] 0 1 rfl).mp ht
  subst T
  have uh : E U H := (l _).mpr ((realH D ![U,θ] 0 1 rfl).mp th)
  let : Nonempty (Part E H) := ⟨⟨U,uh⟩⟩
  obtain ⟨inc,ref⟩ := reflectsOfModel D l model
  obtain ⟨t,gt,tn⟩ := topExists D l top model.1 model.2.1 inc ref
  have pu : E P U := (u _).mpr ((realH B ![P,k] 0 1 rfl).mp pk)
  have wu : E W U := (u _).mpr ((realH B ![W,k] 0 1 rfl).mp wk)
  have tu := tr B u P pu t gt.1
  obtain ⟨f,fh,rules,vf⟩ := checkTable D l B u uh law tu
  have has (x) (hx : E x W) (c) (hc : check E L t x c) :=
    (vf x c).mpr ⟨tr B u W wu x hx,hc⟩
  have total (x) (hx : E x W) : ∃! z, Row E t i x z := by
    obtain ⟨a,y,r,_,v,uy,_⟩ := rows x hx
    obtain ⟨c,hc,_⟩ := (law.2.2.1 t).1 x
    obtain ⟨h,ph,_⟩ := nameExists Z t c y
    obtain ⟨z,pz,_⟩ := pairExists E Z h a
    have rz : Row E t i x z := ⟨a,y,c,h,r,v,⟨f,rules,has x hx c hc⟩,ph,pz⟩
    exact ⟨z,rz,fun _ r' => rowUnique Z wf law uy r' rz⟩
  have valid (x) (hx : E x W) (z) (rz : Row E t i x z) :
      E z U ∧ ∃ h, isName E P h ∧ ∃ a, E a P ∧ kuratowski E h a z := by
    obtain ⟨a,y,r,ap,_,uy,ny⟩ := rows x hx
    obtain ⟨b,v,c,h,rb,gv,⟨g,hg,gc⟩,ph,pz⟩ := rz
    have eb := (existsRestriction E Z x i).unique rb r
    have ev := uy v gv
    subst b v
    have hc := checksSound wf Z law hg x c gc
    have cu := checkInLevel B u law tu x (tr B u W wu x hx) c hc
    have yu := (values B u (tr B u W wu x hx) gv).2
    have hu := pairInLevel B u tu cu yu ph
    have cn := (law.1 P c).mp ((NameProof.evaluate Z law).1 P t gt.1 x c hc)
    obtain ⟨s,m,ps,pm,p⟩ := ph
    exact ⟨kp B u hu (tr B u P pu a ap) pz,h,
      doubleValid Z gt.1 (doubleValid Z gt.1 cn cn ps) (doubleValid Z gt.1 cn ny.1 pm) p,
      a,ap,pz⟩
  obtain ⟨d,du,im⟩ := imageExists B u wu total (fun x hx z rz => (valid x hx z rz).1)
  have dn := imageReflect D l wf law fh rules has inc ref tn in' wn (tr D l U uh d du) im
  refine ⟨t,d,gt,tn,dn,⟨(NameProof.unfoldName Z P d).mpr ?_,
    (realH B ![d,k] 0 1 rfl).mpr ((u d).mp du)⟩,?_⟩
  · intro z hz
    obtain ⟨x,hx,r⟩ := (im z).mp hz
    exact (valid x hx z r).2
  intro z
  rw [im z]
  constructor
  · rintro ⟨x,hx,a,y,c,h,r,v,⟨g,hg,gc⟩,p,q⟩
    exact ⟨x,a,y,c,h,hx,r,v,checksSound wf Z law hg x c gc,p,q⟩
  rintro ⟨x,a,y,c,h,hx,r,v,hc,p,q⟩
  exact ⟨x,hx,a,y,c,h,r,v,⟨f,rules,has x hx c hc⟩,p,q⟩

end JointFoundations.FND02
