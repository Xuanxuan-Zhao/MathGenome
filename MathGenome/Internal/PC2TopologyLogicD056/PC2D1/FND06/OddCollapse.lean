import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OddCollapse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PrefixAgreement
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree

open JointFoundations.FND02
namespace PC2D1.FND06.OddCollapse
open Iteration PreExtender ExtenderTruth ExtenderTruth.Codes FixedDelta Core Reflection
open OddRound
universe u
set_option maxHeartbeats 900000
variable {M : Type u} [Nonempty M] {W : TypeRecords.World M}
  {S P T : Iteration.Stage.{u}} {s : S.X → M} {p : P.X → M} {q : T.X → M}

def Raw (W : TypeRecords.World M) (e : Active S P T) (s : S.X → M)
    (p : P.X → M) (q : T.X → M) (x z : M) :=
  ∃ f : Fn e.B, ∃ b : e.B.Lg, kuratowski W.r (p f.val) (s b.val) x ∧
    q (e.repr (name e.F e.rank (f,b))) = z

theorem mapDef (e : Active S P T) (vp : View (base W) P p)
    (dp : D W.r (fun t : Unit → M => ∃ w, p w = t ()))
    (dn : Def₂ W.r (Raw W e s p q)) :
    Def₂ W.r (fun x z => ∃ w, p w = x ∧ q (e.map w) = z) := by
  intro α x z
  let H := fun t : α → M => (∃ w, p w = t x) ∧ ∃ a f b, Raw W e s p q a (t z) ∧
    kuratowski W.r f b a ∧ ∀ i, W.r i (p e.B.cut) → graphValue W.r f i (t x)
  have d : D W.r H := by
    apply D.and (dp.sub (fun _ => .inl x))
    repeat' first | apply dn | apply pairD | apply graphD | apply memC | apply D.ex | apply D.and | apply D.all | apply D.imp
  apply d.cong
  intro t
  constructor
  · rintro ⟨⟨w,hw⟩,a,f,b,⟨g,c,k,v⟩,k',h⟩
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique k k'
    have val (j : e.B.K) : value g j = w := by
      have m : P.r (ground j) e.B.cut := by rw [← e.parent]; exact (e.B.identify j).property
      obtain ⟨i,y,hi,hy,hg⟩ := vp.pull (h _ (vp.mem.mpr m))
      have ei := vp.inj hi
      have ey := vp.inj (hy.trans hw.symm)
      subst i y
      exact (parentGraph e g).1.2 _ m |>.unique (parentVal e g j) hg
    refine ⟨w,hw,Eq.trans ?_ v⟩
    apply congrArg q
    apply congrArg e.repr
    apply (same e.fragment _ _ _ _).mpr
    apply (eqIff e.fragment _ _ _).mpr
    exact (bigTrue e.F).mono fun _ _ => (e.constant w _).trans (val _).symm
  · rintro ⟨w,hw,hq⟩
    have k := W.pairs (p (e.const w).val) (s e.B.κ)
    refine ⟨⟨w,hw⟩,_,_,_,⟨e.const w,⟨_,e.B.lt⟩,k,hq⟩,k,?_⟩
    intro i hi
    obtain ⟨j,m,rfl⟩ := (vp.members _ _).mp hi
    obtain ⟨l,rfl⟩ := FixedDelta.coord e _ m
    rw [← hw]; have v := parentVal e (e.const w) l; rw [e.constant] at v
    exact vp.graph v

open D01_09b1.Internal in
theorem seedValues (Z : modelsZF W.r) (e : Active S P T)
    (vs : FixedDelta.View (base W) S s) (vp : FixedDelta.View (base W) P p)
    (vq : FixedDelta.View (base W) T q) (dn : Def₂ W.r (Raw W e s p q))
    (I : Fn e.B) (hi : ∀ i, value I i = ground i) :
    ∀ b : e.B.Lg, q (seed e I b) = s b.val := by
  let H := fun x => W.r x (s e.B.support) →
    ∃ z, kuratowski W.r (p I.val) x z ∧ Raw W e s p q z x
  have d : D W.r (fun t : Unit → M => H (t ())) := by
    apply D.imp (memC W.r () _)
    apply D.ex
    apply D.and _ (dn none (some ()))
    exact (pairD W.r (0 : Fin 3) 1 2).sub ![.inr (p I.val),.inl (some ()),.inl none]
  have read (b : e.B.Lg) (h : H (s b.val)) : q (seed e I b) = s b.val := by
    have m : S.r b.val e.B.support := by rw [← e.supply]; exact b.property
    obtain ⟨z,k,f,c,l,v⟩ := h (vs.mem.mpr m)
    obtain ⟨a,g⟩ := ChangeBase.pairUnique k l
    have ef : I = f := Subtype.ext (vp.inj a)
    have ec : b = c := Subtype.ext (vs.inj g)
    subst f c
    exact v
  intro b₀
  refine read b₀ (D01_09c2.setInduction (W := W) Z (P := H) d ?_ _)
  intro x ih hx
  obtain ⟨b,m,rfl⟩ := (vs.members _ _).mp hx
  rw [← e.supply] at m
  let c : e.B.Lg := ⟨b,m⟩
  refine ⟨_,W.pairs _ _,I,c,W.pairs _ _,?_⟩
  change q (seed e I c) = s b
  apply (extensionalitySemantics W.r).mp (Z _ (.inl (.inl (by simp))))
  intro z
  refine (vq.members _ _).trans (Iff.trans ?_ (vs.members _ _).symm)
  constructor
  · rintro ⟨y,r,rfl⟩
    obtain ⟨a,h,rfl⟩ := ((seedFacts e I hi).2.1 c y).mp r
    exact ⟨_,h,(read a (ih _ (vs.mem.mpr h))).symm⟩
  · rintro ⟨a,h,rfl⟩
    have k := h
    rw [← e.supply] at k
    let l : e.B.Lg := ⟨a,SeedOrdinal.transitive e.B.large.ord _ m _ k⟩
    exact ⟨_,((seedFacts e I hi).2.1 c _).mpr ⟨l,h,rfl⟩,read l (ih _ (vs.mem.mpr h))⟩

theorem real (Z : modelsZF W.r) (e : Active S P T)
    (vs : View (base W) S s) (vp : View (base W) P p) (vq : View (base W) T q)
    (dp : D W.r (fun t : Unit → M => ∃ w, p w = t ()))
    (dn : Def₂ W.r (Raw W e s p q))
    (cut : p e.B.cut = s e.B.κ) (coord : ∀ i : e.B.K, p (ground i) = s i.val) :
    RealStep (V := base W) e s p q := by
  refine ⟨vs,vp,vq,cut,coord,seedValues Z e vs vp vq dn,?_⟩
  intro a
  obtain ⟨g,hg,eq⟩ := restriction (S := fun x z => ∃ w, p w = x ∧ q (e.map w) = z) Z (mapDef e vp dp dn) (p a) (by
    intro x hx
    obtain ⟨w,_,rfl⟩ := (vp.members _ _).mp hx
    exact ⟨_,⟨w,rfl,rfl⟩,by rintro y ⟨v,h,rfl⟩; rw [vp.inj h]⟩)
  exact ⟨g,hg,fun x h => (eq _ _).mpr ⟨vp.mem.mpr h,x,rfl,rfl⟩⟩

open TypeRecords LiftData ResponseTree
theorem uncollapsed {A : Data M} {n i a : ℕ} {D : Prefix W A n}
    {U : TypeRecords.World (D.t.M i).X} {V : TypeRecords.World (D.t.M a).X}
    {τ} {E : Over U} (C : OddBase.Prepared D i a U V τ E) :
    ∃ (Y : Iteration.Stage.{u}) (e : Active (D.t.M i) (D.t.M a) Y),
    e.B = C.B ∧ HEq e.F C.F ∧ HEq e.E C.ext ∧ e.Nice ∧
    e.E.graph = E.E.graph ∧ e.B.κ = E.B.κ ∧ e.B.support = E.B.support ∧ e.B.cut = τ ∧
    ∀ j : e.B.K, D.p a (ground j) = D.p i j.val := by
  let ρ : Rep C.B → Ordinal.{u} := fun _ => 0
  obtain ⟨c,j,hc,_⟩ := (ultrapower C.fragment C.F ρ).embedding
  let Y : Iteration.Stage.{u} := ⟨Ult C.F ρ,⟨j τ⟩,edge C.F ρ⟩
  let e : Active (D.t.M i) (D.t.M a) Y :=
    ⟨C.B,C.supply,C.parent,C.agree,C.ext,C.F,C.uses,C.fragment,ρ,Equiv.refl _,
      fun _ _ => Iff.rfl,c,hc⟩
  exact ⟨Y,e,rfl,HEq.rfl,HEq.rfl,⟨C.inaccessible,C.missing,C.below⟩,
    C.graph,C.critical,C.support,C.cut,C.coord⟩

theorem domainDef (e : Active S P T) (dn : Def₂ W.r (Raw W e s p q)) :
    D W.r (fun t : Unit → M => ∃ y, q y = t ()) := by
  have d : D W.r (fun t : Unit → M => ∃ x, Raw W e s p q x (t ())) :=
    D.ex (dn none (some ()))
  apply d.cong
  intro t
  constructor
  · rintro ⟨_,_,_,_,v⟩
    exact ⟨_,v⟩
  · rintro ⟨y,hy⟩
    obtain ⟨⟨_,⟨f,b⟩,rfl⟩,rfl⟩ := e.repr.surjective y
    exact ⟨_,f,b,W.pairs _ _,hy⟩

/-- The remaining collapse problem, with both charts in the original
coordinates and no requirement of external well-foundedness. -/
def CollapseProblem : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : TypeRecords.World M), SetTheory.models W.r Core.ZFC →
  ∀ {S P T : Iteration.Stage.{u}} (e : Active S P T), e.Nice →
  SetTheory.models S.r Core.ZFC → SetTheory.models P.r Core.ZFC →
  ∀ (cs : D01_09b1.Internal.Chart W.r S) (cp : D01_09b1.Internal.Chart W.r P),
  D01_09b1.Internal.Closed cs → D01_09b1.Internal.Closed cp →
  View (base W) S cs.code → View (base W) P cp.code →
  cp.code e.B.cut = cs.code e.B.κ →
  (∀ i : e.B.K, cp.code (ground i) = cs.code i.val) →
  ∃ q : T.X → M, View (base W) T q ∧ Def₂ W.r (Raw W e cs.code cp.code q)

theorem assemble (collapse : CollapseProblem.{u}) : Expected.build.{u} := by
  intro M _ W A x h n m mn D hD i a U V ur vr zu zv τ gap E crit _ _ _ inc _ _ C
  have ai : a < i := by dsimp [a,i]; omega
  have Z := D01_09e1.zfc h
  have charts := (PrefixAgreement.presentation W Z D.t D.p hD.1).2.2
  obtain ⟨cs,hs,_,ls⟩ := charts i le_rfl
  obtain ⟨cp,hp,_,lp⟩ := charts a ai.le
  obtain ⟨Y,e,b,f,g,nice,gr,k,l,t,coord⟩ := uncollapsed C
  have cut : D.p a e.B.cut = D.p i e.B.κ := by rw [k,t,crit]
  have vs := D.view i le_rfl
  have vp := D.view a ai.le
  have zs := hD.1.zfc i le_rfl
  have zp := hD.1.zfc a ai.le
  obtain ⟨q,vq,dn⟩ := collapse W Z e nice zs zp cs cp ls lp
    (hs.symm ▸ vs) (hp.symm ▸ vp) (by rw [hp,hs]; exact cut)
    (by rw [hp,hs]; exact coord)
  rw [hs,hp] at dn
  have zt := FiniteClosure.modelsStep (Step.use (n := 0) le_rfl e) zp
  have dp := hD.1.domain a ai.le
  refine ⟨Y,e,q,b,f,g,real (D01_09e1.zf h) e vs vp vq dp dn cut coord,nice,
    gr,k,l,t,mapDef e vp dp dn,domainDef e dn,dn,zt,by rw [k,crit],?_,?_,
    D01_09c3.worldOf (fun φ r => zt φ (.inr r))⟩
  · obtain ⟨c,hc⟩ := D.active a (by dsimp [a]; omega) ai
    obtain ⟨d,_,u,v⟩ := gap c hc
    rw [vr] at u v
    refine ⟨c,hc,?_⟩
    rw [k,crit]
    exact vp.mem.mpr (SeedOrdinal.transitive (hD.1.nice a c hc).1.1 _ v _ u)
  · rw [l]
    exact inc


open private unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open ClassRec

section Quotient
variable (T : Iteration.Stage.{u}) (R : M → T.X → Prop)

def Before (a b : M) := ∃ x y, R a x ∧ R b y ∧ T.r x y
def Minimal (W : TypeRecords.World M) :=
  ∀ A, (∀ a, W.r a A → ∃ x, R a x) → (∃ a, W.r a A) →
    ∃ a, W.r a A ∧ ∀ b, W.r b A → ¬ Before T R b a

theorem collapseCodes (Z : modelsZF W.r) (zt : modelsZF T.r)
    (code : T.X → M) (inj : Function.Injective code)
    (de : Def₂ W.r (fun x y => ∃ a b, code a = x ∧ code b = y ∧ T.r a b))
    (sl : ∀ b, ∃ A, ∀ z, W.r z A ↔ ∃ a, T.r a b ∧ code a = z)
    (rep : ∀ a t, W.r t (code a) → R t a)
    (ne : ∀ a, ∃ t, W.r t (code a))
    (wf : Minimal T R W) :
    ∃ q : T.X → M, View (base W) T q ∧
      ∃ F, Def₂ W.r F ∧ ∀ a z, F (code a) z ↔ q a = z := by
  obtain ⟨n,r,v,h⟩ := D.binary
    (R := fun x y => ∃ a b, code a = x ∧ code b = y ∧ T.r a b) (de true false)
  let dom : ClassRec.Dom n := Core.exist r
  have pts (t) : point W.r dom v t ↔ ∃ a, code a = t := by
    let _ := Core.interpret W.r
    have l : point W.r dom v t ↔ ∃ z, instanceRel W.r r v t z := existClause _ _
    rw [l]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨a,_,e,_⟩ := (h _ _).mp hz
      exact ⟨a,e⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,k⟩ := (pairExists _ zt a a).exists
      obtain ⟨c,hc,_⟩ := k
      exact ⟨_,(h _ _).mpr ⟨a,c,rfl,rfl,(hc _).mpr (.inl rfl)⟩⟩
  have pt (a) := (pts _).mpr ⟨a,rfl⟩
  have rel (a b) : instanceRel W.r r v (code a) (code b) ↔ T.r a b := by
    rw [h]
    exact ⟨by rintro ⟨x,y,i,j,k⟩; rwa [← inj i,← inj j],fun k => ⟨a,b,rfl,rfl,k⟩⟩
  have like : setLikeRel W.r dom r v := by
    intro x hx
    obtain ⟨b,rfl⟩ := (pts _).mp hx
    obtain ⟨A,k⟩ := sl b
    refine ⟨A,fun t => (k t).trans ?_⟩
    constructor
    · rintro ⟨a,l,rfl⟩
      exact ⟨pt a,(rel _ _).mpr l⟩
    · rintro ⟨d,l⟩
      obtain ⟨a,rfl⟩ := (pts _).mp d
      exact ⟨_,(rel _ _).mp l,rfl⟩
  have found : wellFoundedSets W.r dom r v := by
    rintro A sub ⟨x,hx⟩
    obtain ⟨B,k⟩ := unionSet Z A
    have get (t) (ht : W.r t B) : ∃ a, W.r (code a) A ∧ R t a := by
      obtain ⟨z,hz,u⟩ := (k _).mp ht
      obtain ⟨a,rfl⟩ := (pts _).mp (sub _ hz)
      exact ⟨_,hz,rep _ _ u⟩
    obtain ⟨a,rfl⟩ := (pts _).mp (sub _ hx)
    obtain ⟨t,ht⟩ := ne a
    obtain ⟨b,hb,min⟩ := wf B (fun i hi => (get i hi).imp fun _ h' => h'.2)
      ⟨t,(k _).mpr ⟨_,hx,ht⟩⟩
    obtain ⟨y,hy,ry⟩ := get b hb
    refine ⟨_,hy,?_⟩
    rintro z hz ⟨dz,l⟩
    obtain ⟨w,rfl⟩ := (pts _).mp dz
    obtain ⟨j,hj⟩ := ne w
    exact min j ((k _).mpr ⟨_,hz,hj⟩) ⟨w,y,rep _ _ hj,ry,(rel _ _).mp l⟩
  have ext : Collapse.extensional (point W.r dom v) (instanceRel W.r r v) := by
    intro x hx y hy e
    obtain ⟨a,rfl⟩ := (pts _).mp hx
    obtain ⟨b,rfl⟩ := (pts _).mp hy
    apply congrArg code
    apply (extensionalitySemantics _).mp (zt _ (.inl (.inl (by simp))))
    exact fun z => (rel _ _).symm.trans ((e _ (pt z)).trans (rel _ _))
  obtain ⟨_,f,L⟩ := Mostowski.classes.{u} dom r
  obtain ⟨iso,eq,_⟩ := L W.r Z v like found ext
  choose q hq using fun a => (iso.2.2.1 _ (pt a)).exists
  refine ⟨q,⟨fun a b e => inj (iso.2.2.2.2.1 _ _ _ (hq a) (e.symm ▸ hq b)),?_⟩,
    instanceRel W.r f v,?_,?_⟩
  · intro a z
    refine (eq _ _ (hq a) z).trans ?_
    constructor
    · rintro ⟨t,d,g,k⟩
      obtain ⟨b,rfl⟩ := (pts _).mp d
      exact ⟨b,(rel _ _).mp g,(iso.2.2.1 _ (pt b)).unique (hq b) k⟩
    · rintro ⟨b,g,rfl⟩
      exact ⟨_,pt b,(rel _ _).mpr g,hq b⟩
  · intro α x y
    refine ⟨_,inferInstance,f,fun i => i.elim (.inl y) (fun j => j.elim (.inl x) (Sum.inr ∘ v)),?_⟩
    intro t
    unfold instanceRel JointFoundations.FND02.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|i) <;> rfl
  · exact fun a z => ⟨fun k => (iso.2.2.1 _ (pt a)).unique (hq a) k,fun e => e ▸ hq a⟩

/- Use the least-rank representatives of each fiber as a single internal code.
Extensionality recovers equality of fibers from the definable predecessor test.
The bounded representatives suffice for Replacement on a set. -/
theorem collapseRaw (Z : modelsZF W.r) (zt : modelsZF T.r)
    (onto : ∀ x, ∃ a, R a x) (un : ∀ t x y, R t x → R t y → x = y)
    (db : Def₂ W.r (Before T R))
    (bounded : ∀ y, ∃ A, ∀ x, T.r x y → ∃ t, W.r t A ∧ R t x)
    (wf : Minimal T R W) :
    ∃ q : T.X → M, View (base W) T q ∧ Def₂ W.r (fun t z => ∃ x, R t x ∧ q x = z) := by
  have dom (t) : (∃ b, Before T R t b) ↔ ∃ x, R t x := by
    constructor
    · rintro ⟨_,x,_,h,_⟩
      exact ⟨x,h⟩
    · rintro ⟨x,h⟩
      obtain ⟨_,a,m,_⟩ := (pairExists _ zt x x).exists
      obtain ⟨b,k⟩ := onto a
      exact ⟨b,x,a,h,k,(m _).mpr (.inl rfl)⟩
  have atPair {t b x y} (r : R t x) (s : R b y) : Before T R t b ↔ T.r x y := by
    constructor
    · rintro ⟨a,c,h,k,g⟩
      rwa [← un _ _ _ h r,← un _ _ _ k s]
    · exact fun g => ⟨_,_,r,s,g⟩
  let Same := fun t b => ∃ x, R t x ∧ R b x
  have ds : Def₂ W.r Same := by
    intro α i j
    have d : D W.r (fun s : α → M => (∃ b, Before T R (s i) b) ∧
        (∃ b, Before T R (s j) b) ∧ ∀ t, Before T R t (s i) ↔ Before T R t (s j)) := by
      repeat' first | apply db | apply D.and | apply D.ex | apply D.all | apply iffD
    apply d.cong
    intro s
    rw [dom,dom]
    constructor
    · rintro ⟨⟨x,h⟩,⟨y,k⟩,l⟩
      have e : x = y := by
        apply (extensionalitySemantics _).mp (zt _ (.inl (.inl (by simp))))
        intro z
        obtain ⟨t,g⟩ := onto z
        exact (atPair g h).symm.trans ((l t).trans (atPair g k))
      exact ⟨x,h,e.symm ▸ k⟩
    · rintro ⟨x,h,k⟩
      refine ⟨⟨_,h⟩,⟨_,k⟩,fun t => ?_⟩
      exact ⟨fun ⟨a,b,g,l,m⟩ => ⟨a,x,g,k,un _ _ _ l h ▸ m⟩,
        fun ⟨a,b,g,l,m⟩ => ⟨a,x,g,h,un _ _ _ l k ▸ m⟩⟩
  obtain ⟨L,V,hl,dl⟩ := hierarchyExists Z
  have fiber {t x} (h : R t x) : Same t = fun b => R b x := by
    funext b
    exact propext ⟨fun ⟨_,r,s⟩ => un _ _ _ r h ▸ s,fun k => ⟨x,h,k⟩⟩
  have unique (x) : ∃! c, minimalSet W.r L (fun b => R b x) c := by
    obtain ⟨a,ha⟩ := onto x
    apply minimalExists Z hl @dl _ ⟨a,ha⟩
    have d : D W.r (fun s : Unit → M => Same a (s ())) :=
      (ds true false).sub (fun i => if i then .inr a else .inl ())
    rw [fiber ha] at d
    exact d
  choose code spec using fun x => (unique x).exists
  have rep (x a) (h : W.r a (code x)) : R a x := by
    obtain ⟨_,_,k⟩ := spec x
    exact ((k a).mp h).1
  have ne (x) : ∃ a, W.r a (code x) := by
    obtain ⟨_,⟨_,⟨a,m,h⟩,_⟩,k⟩ := spec x
    exact ⟨a,(k _).mpr ⟨m,h⟩⟩
  have inj : Function.Injective code := by
    intro x y e
    obtain ⟨a,h⟩ := ne x
    exact un a x y (rep _ _ h) (rep _ _ (e ▸ h))
  let N := fun t => minimalSet W.r L (Same t)
  have dn : Def₂ W.r N := minimalD (S := Same) (R := L) @ds @dl
  have val {t x} (h : R t x) (c) : N t c ↔ code x = c := by
    unfold N
    rw [fiber h]
    exact ⟨fun k => (unique x).unique (spec x) k,fun e => e ▸ spec x⟩
  have de : Def₂ W.r (fun a b => ∃ x y, code x = a ∧ code y = b ∧ T.r x y) := by
    intro α i j
    have d : D W.r (fun s : α → M => ∃ t b, N t (s i) ∧ N b (s j) ∧ Before T R t b) := by
      repeat' first | apply dn | apply db | apply D.ex | apply D.and
    apply d.cong
    intro s
    constructor
    · rintro ⟨t,b,g,k,x,y,r,l,m⟩
      exact ⟨x,y,(val r _).mp g,(val l _).mp k,m⟩
    · rintro ⟨x,y,g,k,m⟩
      obtain ⟨t,r⟩ := onto x
      obtain ⟨b,l⟩ := onto y
      exact ⟨t,b,(val r _).mpr g,(val l _).mpr k,x,y,r,l,m⟩
  have sl (y) : ∃ A, ∀ z, W.r z A ↔ ∃ x, T.r x y ∧ code x = z := by
    obtain ⟨B,hB⟩ := bounded y
    obtain ⟨b,k⟩ := onto y
    obtain ⟨_,φ,u,hφ⟩ := one (P := fun t => Before T R t b)
      ((db true false).sub (fun i => if i then .inl () else .inr b))
    obtain ⟨C,hC,_⟩ := exactSubset _ Z φ u B
    simp_rw [hφ] at hC
    obtain ⟨_,ψ,v,hψ⟩ := D.binary (R := N) (dn true false)
    have total (a) (ha : W.r a C) : ∃! z, instanceRel W.r ψ v a z := by
      obtain ⟨_,x,w,g,_⟩ := (hC a).mp ha
      simp_rw [hψ,val g]
      exact existsUnique_eq'
    obtain ⟨A,hA,_⟩ := exactImage _ Z ψ v C total
    refine ⟨A,fun z => (hA z).trans ?_⟩
    constructor
    · rintro ⟨a,ha,r⟩
      obtain ⟨_,x,w,g,l,m⟩ := (hC a).mp ha
      exact ⟨x,un _ _ _ l k ▸ m,(val g _).mp ((hψ _ _).mp r)⟩
    · rintro ⟨x,m,rfl⟩
      obtain ⟨a,ha,g⟩ := hB _ m
      exact ⟨a,(hC _).mpr ⟨ha,x,y,g,k,m⟩,(hψ _ _).mpr ((val g _).mpr rfl)⟩
  obtain ⟨q,vq,F,df,hf⟩ := collapseCodes T R Z zt code inj de sl rep ne wf
  refine ⟨q,vq,?_⟩
  intro α i j
  have d : D W.r (fun s : α → M => (∃ b, Before T R (s i) b) ∧
      ∃ c, N (s i) c ∧ F c (s j)) := by
    repeat' first | apply dn | apply db | apply df | apply D.ex | apply D.and
  apply d.cong
  intro s
  rw [dom]
  constructor
  · rintro ⟨⟨x,r⟩,c,g,k⟩
    obtain rfl := (val r _).mp g
    exact ⟨x,r,(hf _ _).mp k⟩
  · rintro ⟨x,r,g⟩
    exact ⟨⟨x,r⟩,_,(val r _).mpr rfl,(hf _ _).mpr g⟩
end Quotient

section Pairs
variable (e : Active S P T)
def Represents (W : TypeRecords.World M) (s : S.X → M) (p : P.X → M)
    (t : M) (y : T.X) :=
  ∃ f : Fn e.B, ∃ a : e.B.Lg, kuratowski W.r (p f.val) (s a.val) t ∧
    e.repr (name e.F e.rank (f,a)) = y

omit [Nonempty M] in
theorem covers (W : TypeRecords.World M) (s : S.X → M) (p : P.X → M) (x : T.X) :
    ∃ t, Represents e W s p t x := by
  obtain ⟨⟨_,⟨f,a⟩,rfl⟩,rfl⟩ := e.repr.surjective x
  exact ⟨_,f,a,W.pairs _ _,rfl⟩

theorem single (vs : View (base W) S s) (vp : View (base W) P p)
    (t x y) (h : Represents e W s p t x) (g : Represents e W s p t y) : x = y := by
  obtain ⟨f,a,hf,rfl⟩ := h
  obtain ⟨k,b,hk,rfl⟩ := g
  obtain ⟨u,v⟩ := ChangeBase.pairUnique hf hk
  have l : f = k := Subtype.ext (vp.inj u)
  have m : a = b := Subtype.ext (vs.inj v)
  rw [l,m]

theorem reprMem (x y : Rep e.B) :
    T.r (e.repr (name e.F e.rank x)) (e.repr (name e.F e.rank y)) ↔ atom e.F e.B.s x y :=
  (e.iso (Core.mem (0 : Fin 2) 1) ![name e.F e.rank x,name e.F e.rank y]).symm.trans
    (member e.fragment _ _ _ _)

open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem predecessorBound (Z : modelsZF W.r) (zp : modelsZF P.r)
    (vs : View (base W) S s) (vp : View (base W) P p) (y : T.X) :
    ∃ A, ∀ x, T.r x y → ∃ t, W.r t A ∧ Represents e W s p t x := by
  obtain ⟨⟨_,⟨f,b⟩,rfl⟩,rfl⟩ := e.repr.surjective y
  obtain ⟨r,hr⟩ := (existsRange _ zp f.val).exists
  obtain ⟨d,hd⟩ := unionSet zp r
  obtain ⟨c,hc⟩ := two zp e.B.cut e.B.cut
  obtain ⟨l,hl⟩ := two zp c d
  obtain ⟨u,hu⟩ := unionSet zp l
  obtain ⟨F,hF⟩ := (existsMaps _ zp e.B.cut u).exists
  obtain ⟨A,hA⟩ := (existsProduct _ Z (p F) (s e.B.support)).exists
  refine ⟨A,?_⟩
  intro x hx
  obtain ⟨w,rfl⟩ := e.repr.surjective x
  have edgeW : edge e.F e.rank w (name e.F e.rank (f,b)) :=
    (e.iso (Core.mem (0 : Fin 2) 1) ![w,name e.F e.rank (f,b)]).mpr hx
  obtain ⟨k,a,rfl,hk⟩ := SeedOrdinal.restrictRep e.fragment e.F e.rank e.const
    e.constant f b w edgeW e.B.cut
  have mem : S.r a.val e.B.support := by rw [← e.supply]; exact a.property
  refine ⟨_,(hA _).mpr ⟨_,vp.mem.mpr ?_,_,vs.mem.mpr mem,W.pairs (p k.val) _⟩,
    k,a,W.pairs _ _,rfl⟩
  refine (hF k.val).mpr ⟨parentGraph e k,?_⟩
  intro z hz
  obtain ⟨i,hi,v,hv⟩ := (parentGraph e k).2 _ hz
  obtain ⟨j,rfl⟩ := FixedDelta.coord e i hi
  refine ⟨_,hi,v,(hu v).mpr ?_,hv⟩
  have eq := ((parentGraph e k).1.2 _ hi).unique (parentVal e k j) ⟨z,hz,hv⟩
  rw [← eq]
  rcases hk j with h | ⟨i,h⟩
  · exact ⟨c,(hl _).mpr (.inl rfl),(hc _).mpr (.inl h)⟩
  · rw [e.parent] at h
    exact ⟨d,(hl _).mpr (.inr rfl),(hd _).mpr ⟨_,(hr _).mpr ⟨_,parentVal e f i⟩,h⟩⟩

theorem graphIff (vp : View (base W) P p) (f a : P.X) :
    graphOn W.r (p f) (p a) ↔ graphOn P.r f a := by
  have ev (i y) : graphValue W.r (p f) (p i) (p y) ↔ graphValue P.r f i y := by
    refine ⟨fun g => ?_,vp.graph⟩
    obtain ⟨j,z,h,k,m⟩ := vp.pull g
    rwa [← vp.inj h,← vp.inj k]
  constructor
  · intro g
    have tot (i) (hi : P.r i a) : ∃! y, graphValue P.r f i y := by
      obtain ⟨y,v,u⟩ := g.1.2 _ (vp.mem.mpr hi)
      obtain ⟨j,z,h,rfl,m⟩ := vp.pull v
      exact ⟨z,(ev _ _).mp v,fun b l => vp.inj (u _ (vp.graph l))⟩
    refine ⟨⟨fun i => ⟨fun h => (tot _ h).exists,?_⟩,tot⟩,?_⟩
    · rintro ⟨y,h⟩
      exact vp.mem.mp ((g.1.1 _).mpr ⟨_,vp.graph h⟩)
    · intro z hz
      obtain ⟨i,hi,y,k⟩ := g.2 _ (vp.mem.mpr hz)
      obtain ⟨j,hj,rfl⟩ := (vp.members _ _).mp hi
      obtain ⟨_,b,_,rfl,_⟩ := vp.pull (f := f) ⟨_,vp.mem.mpr hz,k⟩
      obtain ⟨c,hc,d,hd,he⟩ := k
      obtain ⟨u,_,rfl⟩ := (vp.members _ _).mp ((he c).mpr (.inl rfl))
      obtain ⟨v,_,rfl⟩ := (vp.members _ _).mp ((he d).mpr (.inr rfl))
      exact ⟨j,hj,b,u,vp.twoEq.mpr hc,v,vp.twoEq.mpr hd,vp.twoEq.mpr he⟩
  · intro g
    have tot (i) (hi : W.r i (p a)) : ∃! y, graphValue W.r (p f) i y := by
      obtain ⟨j,hj,rfl⟩ := (vp.members _ _).mp hi
      obtain ⟨b,hb,u⟩ := g.1.2 _ hj
      refine ⟨_,vp.graph hb,?_⟩
      intro z l
      obtain ⟨k,y,h,rfl,v⟩ := vp.pull l
      exact congrArg p (u _ ((ev _ _).mp l))
    refine ⟨⟨fun i => ⟨fun h => (tot _ h).exists,?_⟩,tot⟩,?_⟩
    · rintro ⟨y,h⟩
      obtain ⟨j,z,rfl,rfl,v⟩ := vp.pull h
      exact vp.mem.mpr ((g.1.1 _).mpr ⟨_,v⟩)
    · intro z hz
      obtain ⟨b,hb,rfl⟩ := (vp.members _ _).mp hz
      obtain ⟨i,hi,y,k⟩ := g.2 _ hb
      exact ⟨_,vp.mem.mpr hi,_,vp.pair k⟩

theorem valIff (vp : View (base W) P p)
    (coord : ∀ i : e.B.K, p (ground i) = s i.val)
    (f : Fn e.B) (i : e.B.K) (y : M) :
    graphValue W.r (p f.val) (s i.val) y ↔ p (value f i) = y := by
  rw [← coord]
  constructor
  · intro v
    obtain ⟨j,b,h,rfl,g⟩ := vp.pull v
    rw [vp.inj h] at g
    have m : P.r (ground i) e.B.cut := by rw [← e.parent]; exact (e.B.identify i).property
    exact congrArg p (((parentGraph e f).1.2 _ m).unique (parentVal e f i) g)
  · rintro rfl
    exact vp.graph (parentVal e f i)

theorem joinIffView (vs : View (base W) S s) {h : S.X}
    (hc : ∀ x y z, Codes.join e.B.r h x y z ↔
      ∃ a b : e.B.Lg, a.val = x ∧ b.val = y ∧ (e.B.large.pair a b).val = z)
    (i j : e.B.Lg) (z : M) :
    Codes.join W.r (s h) (s i.val) (s j.val) z ↔ s (e.B.large.pair i j).val = z := by
  constructor
  · rintro ⟨u,k,g⟩
    obtain ⟨a,b,rfl,rfl,v⟩ := vs.pull g
    obtain ⟨c,hc',d,hd,hk⟩ := k
    obtain ⟨l,_,rfl⟩ := (vs.members _ _).mp ((hk c).mpr (.inl rfl))
    obtain ⟨m,_,rfl⟩ := (vs.members _ _).mp ((hk d).mpr (.inr rfl))
    have l' : Codes.join e.B.r h i.val j.val b := by
      conv => arg 1; rw [e.supply]
      exact ⟨a,⟨l,vs.twoEq.mpr hc',m,vs.twoEq.mpr hd,vs.twoEq.mpr hk⟩,v⟩
    obtain ⟨x,y,u',v',rfl⟩ := (hc _ _ _).mp l'
    rw [show x = i from Subtype.ext u',show y = j from Subtype.ext v']
  · rintro rfl
    have m := (hc _ _ _).mpr ⟨i,j,rfl,rfl,rfl⟩
    conv at m => arg 1; rw [e.supply]
    obtain ⟨u,k,g⟩ := m
    exact ⟨_,vs.pair k,vs.graph g⟩

def Pass (W : TypeRecords.World M) (s : S.X → M) (h : S.X) (f a g b : M) :=
  ∃ x d, graphValue W.r (s e.E.graph) x d ∧ hit W.r (s h) a b d ∧
    ∀ i, W.r i (s e.B.κ) → ∀ j, W.r j (s e.B.κ) →
      (hit W.r (s h) i j x ↔ ∃ y z, graphValue W.r f i y ∧ graphValue W.r g j z ∧ W.r y z)

theorem passD (W : TypeRecords.World M) (s : S.X → M) (h : S.X) {α : Type} (f a g b : α) :
    D W.r (fun t => Pass e W s h (t f) (t a) (t g) (t b)) := by
  unfold Pass hit
  repeat' first | apply joinD | apply D.mem | apply memC | apply graphD | apply graphC | apply D.ex | apply D.all | apply D.and | apply D.imp | apply iffD

/- The supplier tests the coded binary relation. The parent evaluates the two
functions at the common coordinates. Both calculations take place in the
transitive views, even if the root is externally ill-founded. -/
theorem passReal (vs : View (base W) S s) (vp : View (base W) P p)
    (coord : ∀ i : e.B.K, p (ground i) = s i.val) {h : S.X}
    (hc : ∀ x y z, Codes.join e.B.r h x y z ↔
      ∃ a b : e.B.Lg, a.val = x ∧ b.val = y ∧ (e.B.large.pair a b).val = z)
    (f g : Fn e.B) (a b : e.B.Lg) :
    Pass e W s h (p f.val) (s a.val) (p g.val) (s b.val) ↔ atom e.F e.B.s (f,a) (g,b) := by
  have ht (i j : e.B.Lg) (x : S.X) :
      hit W.r (s h) (s i.val) (s j.val) (s x) ↔ e.B.r (e.B.large.pair i j).val x := by
    unfold hit
    simp only [joinIffView e vs hc]
    conv => rhs; fun; fun; rw [e.supply]
    exact ⟨by rintro ⟨_,rfl,g⟩; exact vs.mem.mp g,fun g => ⟨_,rfl,vs.mem.mpr g⟩⟩
  have val (i j : e.B.K) :
      (∃ y z, graphValue W.r (p f.val) (s i.val) y ∧ graphValue W.r (p g.val) (s j.val) z ∧
        W.r y z) ↔ e.B.s (value f i) (value g j) := by
    simp only [valIff e vp coord]
    conv => rhs; fun; fun; rw [e.parent]
    exact ⟨by rintro ⟨_,_,rfl,rfl,k⟩; exact vp.mem.mp k,fun k => ⟨_,_,rfl,rfl,vp.mem.mpr k⟩⟩
  have eq (x : S.X) (X : (ChangeBase.supplier e.B).Input) (hx : Names x X.val) (i j : e.B.K) :
      hit W.r (s h) (s i.val) (s j.val) (s x) ↔ e.B.small.pair i j ∈ X.val := by
    refine (ht (e.B.lift i) (e.B.lift j) x).trans ?_
    exact (iff_of_eq (congrArg (fun z => e.B.r z x) (e.B.restrictPair i j).symm)).trans (hx.2 _)
  constructor
  · rintro ⟨x,d,gv,ok,test⟩
    obtain ⟨u,v,rfl,rfl,gu⟩ := vs.pull gv
    rw [← e.supply] at gu
    obtain ⟨z,hz,k⟩ := gu
    obtain ⟨X,y,w,hy,hw,l⟩ := e.E.codes.2 z hz
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique k l
    let Y : e.B.Input := ⟨X.val,(e.agree _).mpr X.property⟩
    refine ⟨_,⟨Y,?_,fun _ => Iff.rfl⟩,?_⟩
    · intro t
      have m (i : e.B.K) : W.r (s i.val) (s e.B.κ) :=
        vs.mem.mpr (by rw [← e.supply]; exact i.property)
      exact (val _ _).symm.trans ((test _ (m (t 0)) _ (m (t 1))).symm.trans (eq _ X hy _ _))
    · change e.B.large.pair a b ∈ e.F.image Y
      rw [e.uses Y X rfl]
      exact (hw.2 _).mp ((ht a b v).mp ok)
  · rintro ⟨_,⟨Y,test,l⟩,ok⟩
    let X : (ChangeBase.supplier e.B).Input := ⟨Y.val,(e.agree _).mp Y.property⟩
    obtain ⟨x,d,hx,hd,gv⟩ := e.E.codes.1 X
    change graphValue e.B.r _ _ _ at gv
    rw [e.supply] at gv
    have m : e.B.large.pair a b ∈ e.F.image Y := (l _).mp ok
    rw [e.uses Y X rfl] at m
    refine ⟨_,_,vs.graph gv,(ht _ _ _).mpr ((hd.2 _).mpr m),?_⟩
    intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := (vs.members _ _).mp hu
    obtain ⟨j,hj,rfl⟩ := (vs.members _ _).mp hv
    rw [← e.supply] at hi hj
    let I : e.B.K := ⟨i,hi⟩
    let J : e.B.K := ⟨j,hj⟩
    exact (eq _ X hx I J).trans ((test ![I,J]).symm.trans (val I J).symm)

theorem beforeDef (zs : modelsZF S.r) (vs : View (base W) S s) (vp : View (base W) P p)
    (dp : D W.r (fun t : Unit → M => ∃ w, p w = t ()))
    (coord : ∀ i : e.B.K, p (ground i) = s i.val) :
    Def₂ W.r (Before T (Represents e W s p)) := by
  obtain ⟨h,hc⟩ := coding (B := e.B) (by rw [e.supply]; exact zs)
  let F := fun t => ∃ f : Fn e.B, p f.val = t
  have df {α : Type} (i : α) : D W.r (fun t => F (t i)) := by
    apply ((dp.sub (fun _ => .inl i)).and (fnD W.r i (p e.B.cut))).cong
    intro t
    constructor
    · rintro ⟨⟨x,l⟩,m⟩
      change p x = t i at l
      rw [← l,graphIff vp,← e.parent] at m
      exact ⟨⟨x,m⟩,l⟩
    · rintro ⟨f,l⟩
      exact ⟨⟨_,l⟩,l ▸ (graphIff vp _ _).mpr (parentGraph e f)⟩
  let B := fun t => ∃ a : e.B.Lg, s a.val = t
  have db {α : Type} (i : α) : D W.r (fun t => B (t i)) := by
    apply (memC W.r i (s e.B.support)).cong
    intro t
    refine (vs.members _ _).trans ?_
    constructor
    · rintro ⟨x,m,l⟩
      exact ⟨⟨_,by rw [e.supply]; exact m⟩,l⟩
    · rintro ⟨a,l⟩
      exact ⟨a.val,by rw [← e.supply]; exact a.property,l⟩
  intro α i j
  have d : D W.r (fun t : α → M => ∃ f a g b, F f ∧ B a ∧ F g ∧ B b ∧
      kuratowski W.r f a (t i) ∧ kuratowski W.r g b (t j) ∧ Pass e W s h f a g b) := by
    repeat' first | apply df | apply db | apply pairD | apply passD | apply D.and | apply D.ex
  apply d.cong
  intro t
  constructor
  · rintro ⟨_,_,_,_,⟨f,rfl⟩,⟨a,rfl⟩,⟨g,rfl⟩,⟨b,rfl⟩,k,l,m⟩
    exact ⟨_,_,⟨f,a,k,rfl⟩,⟨g,b,l,rfl⟩,(reprMem e _ _).mpr
      ((passReal e vs vp coord hc f g a b).mp m)⟩
  · rintro ⟨_,_,⟨f,a,k,rfl⟩,⟨g,b,l,rfl⟩,m⟩
    exact ⟨_,_,_,_,⟨f,rfl⟩,⟨a,rfl⟩,⟨g,rfl⟩,⟨b,rfl⟩,k,l,
      (passReal e vs vp coord hc f g a b).mpr ((reprMem e _ _).mp m)⟩

theorem fromMinimal (Z : modelsZF W.r) (zs : modelsZF S.r) (zp : modelsZF P.r)
    (vs : View (base W) S s) (vp : View (base W) P p)
    (dp : D W.r (fun t : Unit → M => ∃ w, p w = t ()))
    (coord : ∀ i : e.B.K, p (ground i) = s i.val)
    (wf : Minimal T (Represents e W s p) W) :
    ∃ q : T.X → M, View (base W) T q ∧ Def₂ W.r (Raw W e s p q) := by
  have zt := FiniteClosure.modelsStep (Step.use (n := 0) le_rfl e) zp
  obtain ⟨q,vq,dq⟩ := collapseRaw T _ Z zt (covers e W s p) (single e vs vp)
    (beforeDef e zs vs vp dp coord) (predecessorBound e Z zp vs vp) wf
  refine ⟨q,vq,?_⟩
  intro α i j
  apply (dq i j).cong
  intro t
  exact ⟨by rintro ⟨_,⟨f,a,k,rfl⟩,l⟩; exact ⟨f,a,k,l⟩,
    fun ⟨f,a,k,l⟩ => ⟨_,⟨f,a,k,rfl⟩,l⟩⟩
end Pairs

section Lists
open D01_09b1.Internal D01_09a1
variable {cs : Chart W.r S} {o : S.X}

theorem nextView (vs : FixedDelta.View (base W) S s) {i j : S.X}
    (h : Omega.nextSet S.r i j) : Omega.nextSet W.r (s i) (s j) := by
  intro z
  refine (vs.members _ _).trans ?_
  constructor
  · rintro ⟨y,k,rfl⟩
    exact ((h y).mp k).imp vs.mem.mpr (congrArg s)
  · rintro (m|rfl)
    · obtain ⟨x,hx,rfl⟩ := (vs.members _ _).mp m
      exact ⟨_,(h _).mpr (.inl hx),rfl⟩
    exact ⟨_,(h _).mpr (.inr rfl),rfl⟩

theorem omegaView (Z : modelsZF W.r) (zs : modelsZF S.r)
    (vs : FixedDelta.View (base W) S s) (wo : Omega.leastInductive S.r o) :
    Omega.leastInductive W.r (s o) := by
  have empty {i} (h : Omega.voidSet S.r i) : Omega.voidSet W.r (s i) := by
    intro x m
    obtain ⟨y,k,_⟩ := (vs.members _ _).mp m
    exact h y k
  have ext := (extensionalitySemantics _).mp (Z _ (.inl (.inl (by simp))))
  constructor
  · constructor
    · obtain ⟨i,m,k⟩ := wo.1.1
      exact ⟨_,vs.mem.mpr m,empty k⟩
    · intro x m
      obtain ⟨i,k,rfl⟩ := (vs.members _ _).mp m
      obtain ⟨j,l,n⟩ := wo.1.2 i k
      exact ⟨_,vs.mem.mpr l,nextView vs n⟩
  · intro A hA
    apply D01_09c2.setInduction (W := W) Z (P := fun x => W.r x (s o) → W.r x A)
      ((memC _ () _).imp (memC _ () _))
    intro x ih m
    obtain ⟨i,k,rfl⟩ := (vs.members _ _).mp m
    rcases ((omegaOrder S.r zs o wo).2 i k).2.2.1 with z|⟨j,l,n⟩
    · obtain ⟨b,hb,eb⟩ := hA.1
      rwa [ext (s i) b (fun t => iff_of_false (empty z t) (eb t))]
    · obtain ⟨b,hb,nb⟩ := hA.2 _ (ih (s j) (vs.mem.mpr ((n j).mpr (.inr rfl))) (vs.mem.mpr l))
      rwa [ext (s i) b (fun t => (nextView vs n t).trans (nb t).symm)]

/- Identify the index map of the closure witness with the actual root
coordinates before storing the list at the supplier’s own omega. -/
theorem storeList (Z : SetTheory.models W.r Core.ZFC) (zs : modelsZF S.r)
    (vs : FixedDelta.View (base W) S cs.code) (cl : Closed cs)
    (wo : Omega.leastInductive S.r o)
    (l : M) (gl : graphOn W.r l (cs.code o))
    (cov : ∀ i y, graphValue W.r l i y → ∃ x, cs.code x = y) :
    ∃ g, graphOn S.r g o ∧ ∀ i x, graphValue S.r g i x →
      graphValue W.r l (cs.code i) (cs.code x) := by
  have H : modelsZF W.r := fun φ h => Z φ (.inr h)
  have ho := omegaView H zs vs wo
  obtain ⟨v⟩ := view cl _ (omegaLength Z ho)
  choose f hf ef using fun i : Below W.r (cs.code o) => (vs.members _ _).mp i.property
  have idx : Listed W.r (cs.code o) (fun i => cs.code (f i)) := by
    obtain ⟨g,hg,h⟩ := restriction H (S := Eq) (equalD W.r) (cs.code o)
      (fun i _ => ⟨i,rfl,fun _ k => k.symm⟩)
    exact ⟨g,hg,fun i => (h _ _).mpr ⟨i.property,(ef i).symm⟩⟩
  have ext := (extensionalitySemantics _).mp (zs _ (.inl (.inl (by simp))))
  have idv := v.unique H ext f idx (by
    intro i y
    constructor
    · intro m
      let j : Below W.r (cs.code o) :=
        ⟨cs.code y,vs.mem.mpr ((omegaOrder _ zs _ wo).1 _ (hf i) _ m)⟩
      exact ⟨j,ef i ▸ vs.mem.mpr m,vs.inj (ef j).symm⟩
    · rintro ⟨j,m,rfl⟩
      apply vs.mem.mp
      rw [ef,ef]
      exact m)
  have vb : v.b = o := by
    apply ext
    intro y
    constructor
    · intro k
      obtain ⟨i,h⟩ := v.e.surjective ⟨y,k⟩
      have e : f i = y := (idv i).symm.trans (congrArg Subtype.val h)
      exact e ▸ hf i
    · intro k
      let i : Below W.r (cs.code o) := ⟨cs.code y,vs.mem.mpr k⟩
      have e : (v.e i).val = y := (idv i).trans (vs.inj (ef i))
      exact e ▸ (v.e i).property
  have vals (i : Below W.r (cs.code o)) : ∃ x, graphValue W.r l i.val (cs.code x) := by
    obtain ⟨y,h⟩ := (gl.1.1 _).mp i.property
    obtain ⟨x,rfl⟩ := cov _ _ h
    exact ⟨x,h⟩
  choose z hz using vals
  obtain ⟨g,hg,vg⟩ := v.lists z ⟨l,gl,hz⟩
  refine ⟨g,vb ▸ hg,?_⟩
  intro i x m
  obtain ⟨j,k⟩ := v.e.surjective ⟨i,(hg.1.1 _).mpr ⟨_,m⟩⟩
  have e : (v.e j).val = i := congrArg Subtype.val k
  rw [← e] at m ⊢
  rw [idv,ef,(hg.1.2 _ (v.e j).property).unique m (vg j)]
  exact hz j
end Lists

section Descent
open D01_09a1
variable (e : Active S P T)
def Entry (W : TypeRecords.World M) (t i f a d : M) :=
  ∃ z u, graphValue W.r t i z ∧ kuratowski W.r u d z ∧ kuratowski W.r f a u

omit [Nonempty M] in
theorem entryUnique {t o i f a d g b c : M} (gt : graphOn W.r t o)
    (u : Entry W t i f a d) (v : Entry W t i g b c) : f = g ∧ a = b ∧ d = c := by
  obtain ⟨x,l,h,k,j⟩ := u
  obtain ⟨y,r,m,n,q⟩ := v
  obtain rfl := (gt.1.2 _ ((gt.1.1 _).mpr ⟨_,h⟩)).unique h m
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique k n
  exact ⟨(ChangeBase.pairUnique j q).1,(ChangeBase.pairUnique j q).2,rfl⟩

structure Chain (W : TypeRecords.World M) (s : S.X → M) (p : P.X → M)
    (o : S.X) (t : M) (x : Below S.r o → Rep e.B) (d : Below S.r o → e.B.Lg) : Prop where
  graph : graphOn W.r t (s o)
  entry : ∀ i, Entry W t (s i.val) (p (x i).1.val) (s (x i).2.val) (s (d i).val)
  next : ∀ i j, Omega.nextSet S.r i.val j.val →
    atom e.F e.B.s (x j) (x i) ∧ d j = e.B.large.pair (d i) (x i).2

variable {h o : S.X} (vs : View (base W) S s) (vp : View (base W) P p)
    (hc : ∀ x y z, Codes.join e.B.r h x y z ↔
      ∃ a b : e.B.Lg, a.val = x ∧ b.val = y ∧ (e.B.large.pair a b).val = z)

include vs vp hc in
theorem descend (Z : SetTheory.models W.r Core.ZFC)
    (wo : Omega.leastInductive W.r (s o))
    (db : Def₂ W.r (Before T (Represents e W s p)))
    (bad : ¬ Minimal T (Represents e W s p) W) :
    ∃ t x d, Chain e W s p o t x d := by
  have H : modelsZF W.r := fun φ r => Z φ (.inr r)
  unfold Minimal at bad
  push Not at bad
  obtain ⟨A,cov,⟨a,ha⟩,step⟩ := bad
  obtain ⟨B,k⟩ := (existsProduct _ H A (s e.B.support)).exists
  let L := fun u v => W.r v B ∧ ∃ i j f b d c, kuratowski W.r i d u ∧
    kuratowski W.r f b i ∧ kuratowski W.r j c v ∧ Before T (Represents e W s p) j i ∧
    Codes.join W.r (s h) d b c
  have dl : Def₂ W.r L := by
    intro α i j
    unfold L
    repeat' first | apply db | apply pairD | apply joinD | apply memC | apply D.and | apply D.ex
  have mem (b : e.B.Lg) : W.r (s b.val) (s e.B.support) :=
    vs.mem.mpr (by rw [← e.supply]; exact b.property)
  obtain ⟨g,gg,eg⟩ := Factor.Tree.select H (Z _ (.inl rfl)) B L dl (by
    intro u hu
    obtain ⟨i,hi,z,hz,r⟩ := (k _).mp hu
    obtain ⟨w,hw,rfl⟩ := (vs.members _ _).mp hz
    let d : e.B.Lg := ⟨w,by rw [e.supply]; exact hw⟩
    obtain ⟨_,f,b,m,_⟩ := cov i hi
    obtain ⟨j,hj,l⟩ := step i hi
    let c := e.B.large.pair d b
    have q := W.pairs j (s c.val)
    exact ⟨_,(k _).mpr ⟨j,hj,_,mem c,q⟩,i,j,_,_,_,_,r,m,q,l,
      (joinIffView e vs hc d b _).mpr rfl⟩)
  obtain ⟨t,gt,et⟩ := iterate H wo gg (fun _ _ m => (eg _ _ m).1)
    ((k _).mpr ⟨_,ha,_,mem ⟨_,e.B.lt⟩,W.pairs _ _⟩)
  have each (i : Below S.r o) : ∃ (x : Rep e.B) (d : e.B.Lg),
      Entry W t (s i.val) (p x.1.val) (s x.2.val) (s d.val) := by
    obtain ⟨u,m⟩ := (gt.1.1 _).mp (vs.mem.mpr i.property)
    obtain ⟨j,hj,z,hz,r⟩ := (k _).mp (et _ _ m).1
    obtain ⟨w,hw,rfl⟩ := (vs.members _ _).mp hz
    obtain ⟨_,f,b,l,_⟩ := cov j hj
    exact ⟨(f,b),⟨w,by rw [e.supply];exact hw⟩,_,_,m,r,l⟩
  choose x d hx using each
  refine ⟨t,x,d,gt,hx,?_⟩
  intro i j m
  obtain ⟨u,a,gu,ku,fu⟩ := hx i
  obtain ⟨v,b,gv,kv,fv⟩ := hx j
  obtain ⟨_,_,_,_,_,_,_,l,r,n,⟨y,z,ry,rz,mz⟩,jn⟩ :=
    eg _ _ ((et _ _ gv).2.2 _ (nextView vs m) _ gu)
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique ku l
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique kv n
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique fu r
  have ey := single e vs vp _ _ _ ry ⟨(x j).1,(x j).2,fv,rfl⟩
  have ez := single e vs vp _ _ _ rz ⟨(x i).1,(x i).2,fu,rfl⟩
  rw [ey,ez] at mz
  exact ⟨(reprMem e _ _).mp mz,Subtype.ext (vs.inj ((joinIffView e vs hc _ _ _).mp jn).symm)⟩

include vs in
theorem liftSequence (Z : SetTheory.models W.r Core.ZFC) (zs : modelsZF S.r)
    (wo : Omega.leastInductive S.r o)
    (cl : ∃ cs : D01_09b1.Internal.Chart W.r S, cs.code = s ∧ D01_09b1.Internal.Closed cs)
    {R : M → M → Prop} (dr : Def₂ W.r R)
    (tot : ∀ i : Below S.r o, ∃ a : S.X, R (s i.val) (s a)) :
    ∃ g, graphOn S.r g o ∧ ∀ i : Below S.r o, ∃ a, graphValue S.r g i.val a ∧ R (s i.val) (s a) := by
  obtain ⟨cs,rfl,ls⟩ := cl
  let U := fun i a => (∃ y, cs.code y = a) ∧ R i a
  have du : Def₂ W.r U := fun {_} i a => (cs.domain.sub (fun _ => .inl a)).and (dr i a)
  have H : modelsZF W.r := fun φ r => Z φ (.inr r)
  obtain ⟨l,gl,el⟩ := Factor.Tree.select H (Z _ (.inl rfl)) (cs.code o) U du (by
    intro z hz
    obtain ⟨i,m,rfl⟩ := (vs.members _ _).mp hz
    obtain ⟨a,k⟩ := tot ⟨i,m⟩
    exact ⟨_,⟨a,rfl⟩,k⟩)
  obtain ⟨g,hg,vg⟩ := storeList Z zs vs ls wo l gl (fun i y h => (el i y h).1)
  refine ⟨g,hg,fun i => ?_⟩
  obtain ⟨a,ga⟩ := (hg.1.1 _).mp i.property
  exact ⟨a,ga,(el _ _ (vg _ _ ga)).2⟩

variable {t : M} {x : Below S.r o → Rep e.B} {d : Below S.r o → e.B.Lg}
    (ch : Chain e W s p o t x d)

def Cumul (W : TypeRecords.World M) (h t i z : M) :=
  ∃ f a b, Entry W t i f a b ∧ Codes.join W.r h b a z

include ch vs hc in
theorem cumulReal (i : Below S.r o) (z : M) :
    Cumul W (s h) t (s i.val) z ↔ s (e.B.large.pair (d i) (x i).2).val = z := by
  constructor
  · rintro ⟨f,a,b,k,l⟩
    obtain ⟨rfl,rfl,rfl⟩ := entryUnique ch.graph k (ch.entry i)
    exact (joinIffView e vs hc _ _ _).mp l
  · exact fun m => ⟨_,_,_,ch.entry i,(joinIffView e vs hc _ _ _).mpr m⟩

/- The running code at the next index has the form ((l,u),v). Only the
last two coordinates matter for the new membership test. The initial index
has no predecessor, so its test can use the full relation. -/
def Trial (W : TypeRecords.World M) (s : S.X → M) (h t i a : M) :=
  (∃ z y, Cumul W h t i z ∧ graphValue W.r (s e.E.graph) a y ∧ W.r z y) ∧
  ∀ j, Omega.nextSet W.r j i → ∀ l u v b z,
    W.r l (s e.B.κ) → W.r u (s e.B.κ) → W.r v (s e.B.κ) →
    Codes.join W.r h l u b → Codes.join W.r h b v z → W.r z a →
    ∃ f c m g r n y w, Entry W t j f c m ∧ Entry W t i g r n ∧
      graphValue W.r f u y ∧ graphValue W.r g v w ∧ W.r w y

theorem trialD (W : TypeRecords.World M) (s : S.X → M) (h t : M) :
    Def₂ W.r (Trial e W s h t) := by
  intro α i j
  unfold Trial Cumul Entry
  repeat' first | apply Factor.Tree.nextD | apply pairD | apply graphC | apply graphD | apply joinD | apply D.mem | apply memC | apply D.and | apply D.ex | apply D.all | apply D.imp

include vs hc in
theorem smallPair (i j : e.B.K) (z : M) :
    Codes.join W.r (s h) (s i.val) (s j.val) z ↔ s (e.B.small.pair i j).val = z := by
  exact (joinIffView e vs hc (e.B.lift i) (e.B.lift j) z).trans
    (iff_of_eq (congrArg (fun b => s b = z) (e.B.restrictPair i j).symm))

include vs vp hc ch in
theorem trialExists (zs : modelsZF S.r)
    (wo : Omega.leastInductive S.r o) (coord : ∀ i : e.B.K, p (ground i) = s i.val)
    (i : Below S.r o) :
    ∃ a, Trial e W s (s h) t (s i.val) (s a) := by
  let c := e.B.large.pair (d i) (x i).2
  have test : ∃ X : e.B.Input, c ∈ e.F.image X ∧
      ∀ j : Below S.r o, Omega.nextSet S.r j.val i.val → ∀ l u v : e.B.K,
      e.B.small.pair (e.B.small.pair l u) v ∈ X.val →
      e.B.s (value (x i).1 v) (value (x j).1 u) := by
    rcases ((omegaOrder _ zs _ wo).2 _ i.property).2.2.1 with void|⟨j,hj,k⟩
    · obtain ⟨X,_,m⟩ := e.F.laws.top 1
      exact ⟨X,(m (fun _ => c)).mp trivial,fun j n => (void _ ((n _).mpr (.inr rfl))).elim⟩
    let J : Below S.r o := ⟨j,hj⟩
    obtain ⟨⟨D,m,l⟩,dc⟩ := ch.next J i k
    let σ : Fin 2 → Fin 3 := ![2,1]
    obtain ⟨X,g,r⟩ := e.F.laws.subst m σ
    refine ⟨X,?_,?_⟩
    · unfold c
      rw [dc]
      let a : Fin 3 → e.B.Lg := ![d J,(x J).2,(x i).2]
      apply (r a).mp
      have eq : a ∘ σ = ![(x i).2,(x J).2] := by funext k; fin_cases k <;> rfl
      rw [eq]
      exact l
    · intro j' n l u v b
      have eq : J = j' := Subtype.ext (Factor.Tree.prevUnique zs wo i.property k n)
      subst j'
      exact (g ![l,u,v]).mpr b
  obtain ⟨X,ok,step⟩ := test
  let Y : (ChangeBase.supplier e.B).Input := ⟨X.val,(e.agree _).mp X.property⟩
  rw [e.uses X Y rfl] at ok
  obtain ⟨a,y,ha,hy,m⟩ := e.E.codes.1 Y
  change graphValue e.B.r _ _ _ at m
  rw [e.supply] at m
  have cy : S.r c.val y := by rw [← e.supply]; exact (hy.2 c).mpr ok
  refine ⟨a,⟨_,_,(cumulReal e vs hc ch i _).mpr rfl,vs.graph m,vs.mem.mpr cy⟩,?_⟩
  intro j n l u v b z hl hu hv lu bv za
  obtain ⟨w,hw,rfl⟩ := (vs.members _ _).mp ((n j).mpr (.inr rfl))
  let J : Below S.r o := ⟨w,(omegaOrder _ zs _ wo).1 _ i.property _ hw⟩
  have nj : Omega.nextSet S.r J.val i.val := by
    intro r
    exact vs.mem.symm.trans ((n (s r)).trans (or_congr vs.mem vs.inj.eq_iff))
  obtain ⟨l',ml,rfl⟩ := (vs.members _ _).mp hl
  obtain ⟨u',mu,rfl⟩ := (vs.members _ _).mp hu
  obtain ⟨v',mv,rfl⟩ := (vs.members _ _).mp hv
  rw [← e.supply] at ml mu mv
  let L : e.B.K := ⟨l',ml⟩
  let U : e.B.K := ⟨u',mu⟩
  let V : e.B.K := ⟨v',mv⟩
  obtain rfl := (smallPair e vs hc L U _).mp lu
  obtain rfl := (smallPair e vs hc (e.B.small.pair L U) V _).mp bv
  have hit' : e.B.r (e.B.small.pair (e.B.small.pair L U) V).val a := by
    conv => fun; fun; rw [e.supply]
    exact vs.mem.mp za
  have lt := step J nj L U V ((ha.2 _).mp hit')
  conv at lt => fun; fun; rw [e.parent]
  refine ⟨_,_,_,_,_,_,_,_,ch.entry J,ch.entry i,?_,?_,vp.mem.mpr lt⟩
  · exact (valIff e vp coord _ U _).mpr rfl
  · exact (valIff e vp coord _ V _).mpr rfl

theorem supplyValue (g i y : S.X) :
    graphValue e.B.r g i y ↔ graphValue S.r g i y := by rw [e.supply]

include vs hc ch in
theorem branchLarge (Z : SetTheory.models W.r Core.ZFC) (zs : modelsZF S.r)
    (wo : Omega.leastInductive S.r o)
    (cl : ∃ cs : D01_09b1.Internal.Chart W.r S, cs.code = s ∧ D01_09b1.Internal.Closed cs)
    (R : S.X → e.B.Lg → Prop)
    (ok : ∀ i, R i.val (e.B.large.pair (d i) (x i).2)) :
    Branch e.B.large o R := by
  let y := fun i => e.B.large.pair (d i) (x i).2
  have dc : Def₂ W.r (Cumul W (s h) t) := by
    intro α i j
    unfold Cumul Entry
    repeat' first | apply graphC | apply joinD | apply pairD | apply D.ex | apply D.and
  obtain ⟨c,gc,ec⟩ := liftSequence vs Z zs wo cl dc
    (fun i => ⟨_,(cumulReal e vs hc ch i _).mpr rfl⟩)
  have vc (i) : graphValue e.B.r c i.val (y i).val := by
    obtain ⟨a,k,l⟩ := ec i
    have eq := vs.inj ((cumulReal e vs hc ch i _).mp l)
    exact (supplyValue e _ _ _).mpr (eq.symm ▸ k)
  let L := fun i z => (Omega.voidSet W.r i → Cumul W (s h) t i z) ∧
    (¬ Omega.voidSet W.r i → ∃ f w, Entry W t i f z w)
  have dl : Def₂ W.r L := by
    intro α i j
    unfold L Entry
    repeat' first | apply dc | apply Factor.Tree.voidD | apply graphC | apply pairD | apply D.ex | apply D.and | apply D.neg | apply D.imp
  obtain ⟨b,gb,eb⟩ := liftSequence vs Z zs wo cl dl (by
    intro i
    by_cases k : Omega.voidSet W.r (s i.val)
    · exact ⟨_,fun _ => (cumulReal e vs hc ch i _).mpr rfl,fun m => (m k).elim⟩
    · exact ⟨_,fun m => (k m).elim,fun _ => ⟨_,_,ch.entry i⟩⟩)
  refine ⟨b,c,by rw [e.supply]; exact gb,by rw [e.supply]; exact gc,?_⟩
  intro i hi
  rw [e.supply] at hi
  let I : Below S.r o := ⟨i,hi⟩
  obtain ⟨a,k,l⟩ := eb I
  by_cases m : Omega.voidSet W.r (s i)
  · have eq := vs.inj ((cumulReal e vs hc ch I _).mp (l.1 m))
    refine ⟨y I,y I,(supplyValue e _ _ _).mpr (eq.symm ▸ k),vc I,ok I,fun _ => rfl,?_⟩
    intro j n
    have ji := (n j).mpr (.inr rfl)
    rw [e.supply] at ji
    exact (m _ (vs.mem.mpr ji)).elim
  · obtain ⟨_,_,r⟩ := l.2 m
    have eq := vs.inj (entryUnique ch.graph r (ch.entry I)).2.1
    refine ⟨(x I).2,y I,(supplyValue e _ _ _).mpr (eq ▸ k),vc I,ok I,?_,?_⟩
    · intro void
      apply False.elim
      apply m
      intro z hz
      obtain ⟨w,hw,_⟩ := (vs.members _ _).mp hz
      exact void w (by rw [e.supply]; exact hw)
    · intro j n
      simp only [e.supply] at n
      let J : Below S.r o := ⟨j,(omegaOrder _ zs _ wo).1 i hi j ((n j).mpr (.inr rfl))⟩
      exact ⟨y J,vc J,congrArg (fun z => e.B.large.pair z (x I).2) (ch.next J I n).2⟩

include vs vp hc ch in
theorem tests (Z : SetTheory.models W.r Core.ZFC) (zs : modelsZF S.r)
    (wo : Omega.leastInductive S.r o)
    (cl : ∃ cs : D01_09b1.Internal.Chart W.r S, cs.code = s ∧ D01_09b1.Internal.Closed cs)
    (coord : ∀ i : e.B.K, p (ground i) = s i.val) :
    ∃ A, graphOn e.B.r A o ∧
      (∀ i, e.B.r i o → ∃ a, graphValue e.B.r A i a ∧
        ∃ X : (ChangeBase.supplier e.B).Input, Names a X.val) ∧
      Branch e.B.large o (fun i y => ∃ a, graphValue e.B.r A i a ∧
        ∃ X : (ChangeBase.supplier e.B).Input, Names a X.val ∧ y ∈ e.E.image X) ∧
      ∀ i a, graphValue e.B.r A i a → Trial e W s (s h) t (s i) (s a) := by
  obtain ⟨A,gA,ea⟩ := liftSequence vs Z zs wo cl (trialD e W s (s h) t)
    (trialExists e vs vp hc ch zs wo coord)
  have good (i : Below S.r o) : ∃ a, graphValue e.B.r A i.val a ∧
      ∃ X : (ChangeBase.supplier e.B).Input, Names a X.val ∧
      e.B.large.pair (d i) (x i).2 ∈ e.E.image X := by
    obtain ⟨a,k,⟨z,y,l,g,m⟩,_⟩ := ea i
    obtain ⟨u,v,eq,rfl,gv⟩ := vs.pull g
    obtain rfl := vs.inj eq
    obtain rfl := (cumulReal e vs hc ch i _).mp l
    obtain ⟨X,hx,hy⟩ := ChangeBase.graphEntry e.E.codes
      ((supplyValue e _ _ _).mpr gv)
    refine ⟨_,(supplyValue e _ _ _).mpr k,X,hx,(hy.2 _).mp ?_⟩
    change e.B.r _ _
    conv => fun; fun; rw [e.supply]
    exact vs.mem.mp m
  refine ⟨A,by rw [e.supply]; exact gA,?_,branchLarge e vs hc ch Z zs wo cl _ good,?_⟩
  · intro i hi
    rw [e.supply] at hi
    obtain ⟨a,g,X,l,_⟩ := good ⟨i,hi⟩
    exact ⟨a,g,X,l⟩
  · intro i a g
    have m := (supplyValue e _ _ _).mp g
    have hi := (gA.1.1 i).mpr ⟨_,m⟩
    obtain ⟨b,k,l⟩ := ea ⟨i,hi⟩
    exact (gA.1.2 _ hi).unique k m ▸ l

/- Decode the last small coordinate and evaluate the corresponding parent
function. The range of this root sequence contradicts internal Foundation. -/
include vs vp hc ch in
theorem impossible (Z : SetTheory.models W.r Core.ZFC)
    (wo : Omega.leastInductive S.r o)
    (coord : ∀ i : e.B.K, p (ground i) = s i.val)
    {A : S.X} (trial : ∀ i a, graphValue e.B.r A i a → Trial e W s (s h) t (s i) (s a))
    (br : Branch e.B.small o (fun i y => ∃ a, graphValue e.B.r A i a ∧ e.B.r y.val a)) :
    False := by
  have H : modelsZF W.r := fun φ r => Z φ (.inr r)
  obtain ⟨_,c,_,gc,path⟩ := br
  let Out := fun i m => ∃ f a b z l u, Entry W t i f a b ∧ graphValue W.r (s c) i z ∧
    W.r l (s e.B.κ) ∧ W.r u (s e.B.κ) ∧ Codes.join W.r (s h) l u z ∧ graphValue W.r f u m
  have dout : Def₂ W.r Out := by
    intro α i m
    unfold Out Entry
    repeat' first | apply graphC | apply pairD | apply joinD | apply graphD | apply memC | apply D.and | apply D.ex
  have mem (u : e.B.K) : W.r (s u.val) (s e.B.κ) :=
    vs.mem.mpr (by rw [← e.supply]; exact u.property)
  have small (i : Below S.r o) : e.B.r i.val o := by rw [e.supply]; exact i.property
  have tot (i) (hi : W.r i (s o)) : ∃ m, Out i m := by
    obtain ⟨j,hj,rfl⟩ := (vs.members _ _).mp hi
    let J : Below S.r o := ⟨j,hj⟩
    obtain ⟨_,y,_,gy,_⟩ := path j (small J)
    obtain ⟨l,u,rfl⟩ := e.B.small.onto y
    exact ⟨_,_,_,_,_,_,_,ch.entry J,vs.graph ((supplyValue e _ _ _).mp gy),mem l,mem u,
      (smallPair e vs hc l u _).mpr rfl,(valIff e vp coord _ u _).mpr rfl⟩
  obtain ⟨F,gF,ef⟩ := Factor.Tree.select H (Z _ (.inl rfl)) _ Out dout tot
  have read (i : Below S.r o) {m} (fm : graphValue W.r F (s i.val) m)
      (l u : e.B.K) (gi : graphValue e.B.r c i.val (e.B.small.pair l u).val) :
      p (value (x i).1 u) = m := by
    obtain ⟨f,a,b,z,l',u',en,g,ml,mu,k,v⟩ := ef _ _ fm
    obtain ⟨rfl,rfl,rfl⟩ := entryUnique ch.graph en (ch.entry i)
    obtain ⟨j,hj,rfl⟩ := (vs.members _ _).mp ml
    obtain ⟨b,hb,rfl⟩ := (vs.members _ _).mp mu
    rw [← e.supply] at hj hb
    let J : e.B.K := ⟨j,hj⟩
    let B : e.B.K := ⟨b,hb⟩
    have eq := ((graphIff vs c o).mpr (by rw [← e.supply]; exact gc)).1.2 _ (vs.mem.mpr i.property)
    have same : e.B.small.pair J B = e.B.small.pair l u :=
      Subtype.ext (vs.inj (((smallPair e vs hc J B _).mp k).trans
        (eq.unique g (vs.graph ((supplyValue e _ _ _).mp gi)))))
    rw [← (e.B.small.inj _ _ _ _ same).2]
    exact (valIff e vp coord _ B _).mp v
  obtain ⟨r,hr⟩ := (existsRange _ H F).exists
  obtain ⟨zero,hz,_⟩ := wo.1.1
  obtain ⟨m,gm⟩ := (gF.1.1 _).mp (vs.mem.mpr hz)
  obtain ⟨y,hy,min⟩ := (foundationSemantics W.r).mp (H _ ((memZF _).mpr (by simp))) r
    ⟨m,(hr _).mpr ⟨_,gm⟩⟩
  obtain ⟨i,fi⟩ := (hr _).mp hy
  obtain ⟨j,hj,rfl⟩ := (vs.members _ _).mp ((gF.1.1 _).mpr ⟨_,fi⟩)
  obtain ⟨k,hk,n⟩ := wo.1.2 _ hj
  obtain ⟨w,fw⟩ := (gF.1.1 _).mp (vs.mem.mpr hk)
  apply min w _ ((hr _).mpr ⟨_,fw⟩)
  let J : Below S.r o := ⟨j,hj⟩
  let K : Below S.r o := ⟨k,hk⟩
  obtain ⟨v,z,_,gz,⟨a,ga,za⟩,_,next⟩ := path k (small K)
  obtain ⟨b,gb,rfl⟩ := next j (by rw [e.supply]; exact n)
  obtain ⟨l,u,rfl⟩ := e.B.small.onto b
  have mza : W.r (s (e.B.small.pair (e.B.small.pair l u) v).val) (s a) := by
    apply vs.mem.mpr
    conv => fun; fun; rw [← e.supply]
    exact za
  obtain ⟨_,_,_,_,_,_,m₁,m₂,rj,rk,g₁,g₂,lt⟩ :=
    (trial k a ga).2 _ (nextView vs n) _ _ _ _ _ (mem l) (mem u) (mem v)
      ((smallPair e vs hc l u _).mpr rfl)
      ((smallPair e vs hc (e.B.small.pair l u) v _).mpr rfl) mza
  obtain ⟨rfl,rfl,rfl⟩ := entryUnique ch.graph rj (ch.entry J)
  obtain ⟨rfl,rfl,rfl⟩ := entryUnique ch.graph rk (ch.entry K)
  have ey := (read J fi l u gb).symm.trans ((valIff e vp coord _ u _).mp g₁)
  have ew := (read K fw _ v gz).symm.trans ((valIff e vp coord _ v _).mp g₂)
  rwa [ey,ew]

end Descent

theorem minimalPairs (Z : SetTheory.models W.r Core.ZFC) (zs : modelsZF S.r)
    (e : Active S P T) (vs : View (base W) S s) (vp : View (base W) P p)
    (cl : ∃ cs : D01_09b1.Internal.Chart W.r S, cs.code = s ∧ D01_09b1.Internal.Closed cs)
    (dp : D W.r (fun t : Unit → M => ∃ w, p w = t ()))
    (coord : ∀ i : e.B.K, p (ground i) = s i.val) :
    Minimal T (Represents e W s p) W := by
  have H : modelsZF W.r := fun φ r => Z φ (.inr r)
  obtain ⟨o,ho,complete⟩ := e.E.complete
  have wo : Omega.leastInductive e.B.r o := (UP.omegaReal _).mp ho
  rw [e.supply] at wo
  obtain ⟨h,hc⟩ := coding (B := e.B) (by rw [e.supply]; exact zs)
  by_contra bad
  obtain ⟨t,x,d,ch⟩ := descend e vs vp hc Z (omegaView H zs vs wo)
    (beforeDef e zs vs vp dp coord) bad
  obtain ⟨A,gA,inputs,large,trial⟩ := tests e vs vp hc ch Z zs wo cl coord
  exact impossible e vs vp hc ch Z wo coord trial (complete A gA inputs large)

theorem collapse : CollapseProblem.{u} := by
  intro M _ W Z S P T e _ zs zp cs cp ls _ vs vp _ coord
  have hs : modelsZF S.r := fun φ r => zs φ (.inr r)
  exact fromMinimal e (fun φ r => Z φ (.inr r)) hs (fun φ r => zp φ (.inr r)) vs vp
    cp.domain coord (minimalPairs Z hs e vs vp ⟨cs,rfl,ls⟩ cp.domain coord)

/- Prepared data are already quantified in the target, so this derivation
requires no proof of the upstream existence theorem. -/
theorem build_conditional : Expected.build.{u} := assemble collapse

end PC2D1.FND06.OddCollapse

universe v8_closure_6c969d5d5216c271_u0
theorem _root_.«PC2D1».«FND06».«OddCollapse».«build» : _root_.«PC2D1».«FND06».«OddCollapse».«Expected».«build».{v8_closure_6c969d5d5216c271_u0} :=
  @_root_.«PC2D1».«FND06».«OddCollapse».«build_conditional».{v8_closure_6c969d5d5216c271_u0}
