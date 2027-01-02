import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddLegality
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalRecordTests
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TypeArchive

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalOddLegality
open TypeRecords TypeArchive InternalIteration D01_09c2
universe u v
set_option maxHeartbeats 1000000
variable {M : Type u} [Nonempty M] {W : World M}
  {N : Type v} [Nonempty N] {U : World N} {j : M ↪ N}
  {a b p k r g o x y z f : M}

theorem pairCode (F : modelsZF W.r) (p x y z : M) :
    Pair W.r p x y z ↔ Raw.Code W p x y z :=
  exists_congr fun _ => and_congr_left' ⟨fun h =>
    (pairExists W.r F _ _).unique h (W.pairs x y), fun h => h.symm ▸ W.pairs x y⟩

section
variable (J : Inclusion W U j)
include J

theorem argPre {t w} (h : graphValue U.r (j g) t w) : ∃ i, j i = t := by
  obtain ⟨q,hq,s,hs,d,_,h⟩ := h
  obtain ⟨m,_,rfl⟩ := (J.members _ _).mp hq
  obtain ⟨n,_,rfl⟩ := (J.members _ _).mp ((h s).mpr (.inl rfl))
  obtain ⟨i,_,e⟩ := (J.members _ _).mp ((hs t).mpr (.inl rfl))
  exact ⟨_,e⟩

theorem graphDown (h : graphOn U.r (j g) (j a)) : graphOn W.r g a := by
  have tot (i) (hi : W.r i a) : ∃! b, graphValue W.r g i b := by
    obtain ⟨w,hw,u⟩ := h.1.2 _ ((J.mem _ _).mpr hi)
    obtain ⟨b,rfl⟩ := J.valuePreimage hw
    exact ⟨b,(J.gv _ _ _).mp hw,fun y hy => j.injective (u _ ((J.gv _ _ _).mpr hy))⟩
  refine ⟨⟨fun i => ⟨fun hi => (tot i hi).exists,?_⟩,tot⟩,?_⟩
  · rintro ⟨b,hb⟩
    exact (J.mem _ _).mp ((h.1.1 _).mpr ⟨_,(J.gv _ _ _).mpr hb⟩)
  intro w hw
  obtain ⟨i,hi,b,hb⟩ := h.2 _ ((J.mem _ _).mpr hw)
  obtain ⟨t,ht,rfl⟩ := (J.members _ _).mp hi
  obtain ⟨s,rfl⟩ := J.valuePreimage (g := g) (a := j t) (z := b) ⟨_,(J.mem _ _).mpr hw,hb⟩
  have e := j.injective (((pairExists U.r J.outer _ _).unique hb (U.pairs _ _)).trans
    (J.pair t s).symm)
  exact ⟨_,ht,_,e.symm ▸ W.pairs t s⟩

theorem pairUp (p x y z : M) : Pair U.r (j p) (j x) (j y) (j z) ↔ Raw.Code W p x y z := by
  rw [pairCode J.outer]
  simp only [Raw.Code,exists_eq_left,← J.pair,J.gv]

theorem pairPre {t} (h : Pair U.r (j p) (j x) (j y) t) : ∃ z, j z = t := by
  obtain ⟨_,_,h⟩ := h
  exact J.valuePreimage h

theorem codingUp (h : Raw.Chart W p a) : Coding U.r (j p) (j a) := by
  obtain ⟨ord,tot,cl,on,inj,lt⟩ := h
  refine ⟨D01_09c4.ord ((InternalRecordTests.ordinal J a).mp ord),?_,?_,?_,?_⟩
  · intro i l hi hl
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨y,hy,rfl⟩ := (J.members _ _).mp hl
    obtain ⟨z,hz,u⟩ := tot _ _ hx hy
    refine ⟨_,(pairUp J _ _ _ _).mpr hz,?_⟩
    intro t ht
    obtain ⟨b,rfl⟩ := pairPre J ht
    exact congrArg j (u _ ((pairUp J _ _ _ _).mp ht))
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := (J.members _ _).mp ht
    obtain ⟨x,y,hx,hy,h⟩ := on z hz
    exact ⟨_,_,(J.mem _ _).mpr hx,(J.mem _ _).mpr hy,(pairUp J _ _ _ _).mpr h⟩
  · intro i l t hi hl ht
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨y,hy,rfl⟩ := (J.members _ _).mp hl
    obtain ⟨z,rfl⟩ := pairPre J ht
    exact (J.mem _ _).mpr (cl _ _ _ hx hy ((pairUp J _ _ _ _).mp ht))
  intro i l t m n w hi hl hm hn ht hw
  obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp hi
  obtain ⟨y,hy,rfl⟩ := (J.members _ _).mp hl
  obtain ⟨b,hb,rfl⟩ := (J.members _ _).mp hm
  obtain ⟨c,hc,rfl⟩ := (J.members _ _).mp hn
  obtain ⟨z,rfl⟩ := pairPre J ht
  obtain ⟨d,rfl⟩ := pairPre J hw
  have e := (pairUp J _ _ _ _).mp ht
  have f := (pairUp J _ _ _ _).mp hw
  simp only [EmbeddingLike.apply_eq_iff_eq,J.mem,J.before]
  refine ⟨⟨fun eq => inj _ _ _ _ _ hx hy hb hc e (eq.symm ▸ f),?_⟩,
    lt _ _ _ _ _ _ hx hy hb hc e f⟩
  rintro ⟨rfl,rfl⟩
  exact (tot _ _ hx hy).unique e f

variable {S : N → Prop} (cover : ∀ x, S x ↔ ∃ i, j i = x)
include cover

theorem completeUp (wo : Omega.leastInductive W.r o) (h : Raw.Complete W k r g p) :
    Complete U.r S (j o) (j p) (j k) (j r) (j g) := by
  obtain ⟨w,hw,h⟩ := h
  have ow : Omega.leastInductive W.r w := (UP.omegaReal _).mp hw
  obtain rfl : w = o := setExt J.ground fun t => ⟨ow.2 _ wo.1 t,wo.2 _ ow.1 t⟩
  intro A sa ga sub path
  obtain ⟨A,rfl⟩ := (cover _).mp sa
  have ga' := graphDown J ga
  have inputs (i) (hi : W.r i w) : ∃ a, graphValue W.r A i a ∧ Raw.Sub W a k := by
    obtain ⟨a,ha⟩ := (ga'.1.1 i).mp hi
    exact ⟨_,ha,fun t ht => (J.mem _ _).mp (sub _ _ ((J.gv _ _ _).mpr ha) _
      ((J.mem _ _).mpr ht))⟩
  have output := h A ga' inputs
  have down : Raw.Path W p r w (fun i y => ∃ a, graphValue W.r A i a ∧
      ∃ d, graphValue W.r g a d ∧ W.r y d) := by
    obtain ⟨b,c,sb,sc,gb,⟨gc,fold⟩,meet⟩ := path
    obtain ⟨b,rfl⟩ := (cover _).mp sb
    obtain ⟨c,rfl⟩ := (cover _).mp sc
    refine ⟨b,c,graphDown J gb.1,graphDown J gc.1,?_⟩
    intro i hi
    have hi' := (J.mem _ _).mpr hi
    obtain ⟨x,y,hx,hy,zero,step⟩ := fold _ hi'
    obtain ⟨a,t,ha,ht,d,hd,yd⟩ := meet _ hi'
    obtain rfl := (gc.1.1.2 _ hi').unique hy ht
    obtain ⟨x,rfl⟩ := J.valuePreimage hx
    obtain ⟨y,rfl⟩ := J.valuePreimage hy
    obtain ⟨a,rfl⟩ := J.valuePreimage ha
    obtain ⟨d,rfl⟩ := J.valuePreimage hd
    refine ⟨x,(J.mem _ _).mp (gb.2 _ _ hx),y,(J.mem _ _).mp (gc.2 _ _ hy),
      (J.gv _ _ _).mp hx,(J.gv _ _ _).mp hy,
      ⟨a,(J.gv _ _ _).mp ha,d,(J.gv _ _ _).mp hd,(J.mem _ _).mp yd⟩,?_,?_⟩
    · intro empty
      apply j.injective
      apply Eq.symm
      apply zero
      intro t ht
      obtain ⟨z,hz,_⟩ := (J.members _ _).mp ht
      exact empty _ hz
    intro l hl
    obtain ⟨t,ht,hp⟩ := step _ ((InternalRecordTests.succ J _ _).mp hl)
    obtain ⟨z,rfl⟩ := J.valuePreimage ht
    exact ⟨z,(J.mem _ _).mp (gc.2 _ _ ht),(J.gv _ _ _).mp ht,(pairUp J _ _ _ _).mp hp⟩
  obtain ⟨b,c,gb,gc,seq⟩ := output down
  have all (i) (hi : U.r i (j w)) :
      ∃ x y, U.r x (j k) ∧ U.r y (j k) ∧
        graphValue U.r (j b) i x ∧ graphValue U.r (j c) i y ∧
        (∃ X, graphValue U.r (j A) i X ∧ U.r y X) ∧
        (Zero U.r i → y = x) ∧ ∀ l, Next U.r l i →
          ∃ z, graphValue U.r (j c) l z ∧ Pair U.r (j p) z x y := by
    obtain ⟨i,hi0,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨x,hx,y,hy,vx,vy,⟨X,hX,m⟩,zero,step⟩ := seq i hi0
    refine ⟨_,_,(J.mem _ _).mpr hx,(J.mem _ _).mpr hy,(J.gv _ _ _).mpr vx,
      (J.gv _ _ _).mpr vy,⟨_,(J.gv _ _ _).mpr hX,(J.mem _ _).mpr m⟩,?_,?_⟩
    · exact fun e => congrArg j (zero fun z hz => e _ ((J.mem _ _).mpr hz)).symm
    intro l hl
    obtain ⟨t,_,rfl⟩ := (J.members _ _).mp ((hl l).mpr (.inr rfl))
    obtain ⟨z,_,vz,hp⟩ := step t ((InternalRecordTests.succ J _ _).mpr hl)
    exact ⟨_,(J.gv _ _ _).mpr vz,(pairUp J _ _ _ _).mpr hp⟩
  refine ⟨j b,j c,(cover _).mpr ⟨_,rfl⟩,(cover _).mpr ⟨_,rfl⟩,
    ⟨J.graph gb,?_⟩,⟨⟨J.graph gc,?_⟩,?_⟩,?_⟩
  · intro i t ht
    have hi := ((J.graph gb).1.1 i).mpr ⟨_,ht⟩
    obtain ⟨x,_,hx,_,vx,_⟩ := all i hi
    exact ((J.graph gb).1.2 _ hi).unique vx ht ▸ hx
  · intro i t ht
    have hi := ((J.graph gc).1.1 i).mpr ⟨_,ht⟩
    obtain ⟨_,y,_,hy,_,vy,_⟩ := all i hi
    exact ((J.graph gc).1.2 _ hi).unique vy ht ▸ hy
  · intro i hi
    obtain ⟨x,y,_,_,vx,vy,_,e⟩ := all i hi
    exact ⟨x,y,vx,vy,e⟩
  intro i hi
  obtain ⟨_,y,_,_,_,vy,⟨X,hX,m⟩,_⟩ := all i hi
  exact ⟨X,y,hX,vy,m⟩
end

open ExtenderTruth
section
variable {e : Over W} (J : Inclusion W U j)
include J

theorem valUp (f : Fn e.B) (i : e.B.K) (x : N) :
    graphValue U.r (j f.val) (j i.val) x ↔ j (value f i) = x := by
  have h (t) : graphValue U.r (j f.val) (j i.val) (j t) ↔ value f i = t := by
    rw [J.gv,← e.ambient]
    exact Codes.valReal (D01_09c4.ub e) f i t
  constructor
  · intro hx
    obtain ⟨t,rfl⟩ := J.valuePreimage hx
    exact congrArg j ((h t).mp hx)
  · rintro rfl
    exact (h _).mpr rfl

theorem atomUp (L : Raw.Link W e.B p) (act : Raw.Acts W e.E.image e.E.graph)
    (R : N → N → Prop) (T : M → M → Prop) (rel : ∀ a b, R (j a) (j b) ↔ T a b)
    (f h : Fn e.B) (i l : e.B.Lg) :
    Atom U.r (j p) (j e.B.κ) (j e.E.graph) R (j f.val) (j i.val) (j h.val) (j l.val) ↔
      atom e.E.toShort T (f,i) (h,l) := by
  have test (s t : e.B.K) :
      (∃ x y, graphValue U.r (j f.val) (j s.val) x ∧
        graphValue U.r (j h.val) (j t.val) y ∧ R x y) ↔ T (value f s) (value h t) := by
    simp only [valUp J (e := e)]
    constructor
    · rintro ⟨_,_,rfl,rfl,m⟩
      exact (rel _ _).mp m
    exact fun m => ⟨_,_,rfl,rfl,(rel _ _).mpr m⟩
  have small (x y : e.B.K) :
      Pair U.r (j p) (j x.val) (j y.val) (j (e.B.small.pair x y).val) :=
    (pairUp J _ _ _ _).mpr ((L.small x y _).mpr rfl)
  have bound (x : e.B.K) : U.r (j x.val) (j e.B.κ) :=
    (J.mem _ _).mpr (by simpa only [e.ambient] using x.property)
  constructor
  · rintro ⟨X,Y,z,v,hz,m,b⟩
    obtain ⟨x,rfl⟩ := argPre J v
    obtain ⟨y,rfl⟩ := J.valuePreimage v
    obtain ⟨z,rfl⟩ := pairPre J hz
    obtain rfl := (L.large i l _).mp ((pairUp J _ _ _ _).mp hz)
    obtain ⟨A,hx,hy⟩ := act.entries _ _ ((J.gv _ _ _).mp v)
    refine ⟨_,⟨A,?_,fun _ => Iff.rfl⟩,(hy _).mp ((J.mem _ _).mp m)⟩
    intro t
    exact (test (t 0) (t 1)).symm.trans
      ((b _ _ _ (bound _) (bound _) (small (t 0) (t 1))).symm.trans
        ((J.mem _ _).trans (hx _)))
  rintro ⟨D,⟨A,ha,hd⟩,m⟩
  obtain ⟨x,y,v,hx,hy⟩ := act.inputs A
  refine ⟨_,_,_,(J.gv _ _ _).mpr v,(pairUp J _ _ _ _).mpr ((L.large i l _).mpr rfl),
    (J.mem _ _).mpr ((hy _).mpr ((hd _).mp m)),?_⟩
  intro s t z hs ht hz
  obtain ⟨s,bs,rfl⟩ := (J.members _ _).mp hs
  obtain ⟨t,bt,rfl⟩ := (J.members _ _).mp ht
  let a : e.B.K := ⟨s,by simpa only [e.ambient] using bs⟩
  let d : e.B.K := ⟨t,by simpa only [e.ambient] using bt⟩
  obtain ⟨z,rfl⟩ := pairPre J hz
  obtain rfl := (L.small a d _).mp ((pairUp J _ _ _ _).mp hz)
  exact (J.mem _ _).trans ((hx _).trans ((ha ![a,d]).symm.trans (test a d).symm))

end

section
variable {e : Over W} (J : Inclusion W U j)
  {S : N → Prop} (cover : ∀ x, S x ↔ ∃ i, j i = x)
include J cover

/-- For subsets of the support, compare the two tests through the same coded collapse.
The identity representative is unique at every seed by the equality test. -/
theorem presentUp (Z : SetTheory.models W.r Core.ZFC)
    (L : Raw.Link W e.B p) (act : Raw.Acts W e.E.image e.E.graph)
    (X : M) (sub : setIncl W.r X e.B.support) :
    Present U.r S (j p) (j e.B.κ) (j e.B.support) (j e.E.graph) (j X) ↔
      ∃ x y, Image W e x y ∧ W.r X y := by
  have zb : SetTheory.models e.B.r Core.ZFC := e.ambient.symm ▸ Z
  have F : modelsZF e.B.r := fun _ h => zb _ (.inr h)
  have B := D01_09c4.ub e
  let ρ : ExtenderTruth.Rep e.B → Ordinal.{0} := fun _ => 0
  obtain ⟨D,d,c,real⟩ := D01_09c1.realizes B zb e.E ρ
  obtain ⟨laws,q,I,_,seed⟩ := ((D01_09a1.onUniverse B zb e.E).1 ρ).1
  have sb : setIncl e.B.r X e.B.support := by rwa [e.ambient]
  rw [D01_09c3.present Z real,← D01_09c1.presentIff F real seed sb]
  have mem (f h : Fn e.B) (i l : e.B.Lg) :=
    (atomUp J L act U.r e.B.s (fun a b => by rw [J.mem,e.ground]) f h i l).trans
      (laws.member _ _).symm
  have eq (f h : Fn e.B) (i l : e.B.Lg) :=
    (atomUp J L act Eq Eq (fun _ _ => j.injective.eq_iff) f h i l).trans
      (laws.equal _ _).symm
  have gr (f : Fn e.B) : graphOn U.r (j f.val) (j e.B.κ) := by
    apply J.graph
    simpa only [e.ground,e.cut] using f.property
  have fn {x} (h : graphOn U.r (j x) (j e.B.κ)) : graphOn e.B.s x e.B.cut := by
    rw [e.ground,e.cut]
    exact graphDown J h
  have inside (i : e.B.Lg) : U.r (j i.val) (j e.B.support) :=
    (J.mem _ _).mpr (by simpa only [e.ambient] using i.property)
  have im (x : M) : S (j x) := (cover _).mpr ⟨_,rfl⟩
  have ident (i : e.B.K) : value I i = i.val := (seed.identity i).trans (e.id i)
  constructor
  · rintro ⟨t,f,a,st,gt,idt,sf,gf,ha,h⟩
    obtain ⟨t,rfl⟩ := (cover _).mp st
    obtain ⟨f,rfl⟩ := (cover _).mp sf
    obtain ⟨a,ba,rfl⟩ := (J.members _ _).mp ha
    let A : e.B.Lg := ⟨a,by simpa only [e.ambient] using ba⟩
    let T : Fn e.B := ⟨t,fn gt⟩
    let G : Fn e.B := ⟨f,fn gf⟩
    have same (b : e.B.Lg) : name e.E.toShort ρ (T,b) = name e.E.toShort ρ (I,b) := by
      apply (laws.equal _ _).mpr
      have fr := Codes.fragment B F (zb _ (.inl rfl))
      apply (eqIff fr _ _ _).mpr
      apply (bigTrue _).mono
      intro w _
      change value T (w b) = value I (w b)
      rw [ident]
      apply j.injective
      exact (valUp J (e := e) T (w b) _).mp (idt _ ((J.mem _ _).mpr
        (by simpa only [e.ambient] using (w b).property)))
    refine ⟨name e.E.toShort ρ (G,A),?_⟩
    rintro ⟨_,⟨v,b⟩,rfl⟩
    refine (mem v G b A).symm.trans ((h _ _ (im v.val) (gr v) (inside b)).trans ?_)
    constructor
    · rintro ⟨u,hu,m⟩
      obtain ⟨u,bu,rfl⟩ := (J.members _ _).mp hu
      let l : e.B.Lg := ⟨u,by simpa only [e.ambient] using sub _ bu⟩
      exact ⟨l,by simpa only [e.ambient] using bu,((eq v T b l).mp m).trans (same l)⟩
    rintro ⟨l,hl,m⟩
    exact ⟨_,(J.mem _ _).mpr (by simpa only [e.ambient] using hl),
      (eq v T b l).mpr (m.trans (same l).symm)⟩
  rintro ⟨⟨_,⟨f,a⟩,rfl⟩,h⟩
  refine ⟨_,_,_,im I.val,gr I,?_,im f.val,gr f,inside a,?_⟩
  · intro t ht
    obtain ⟨t,bt,rfl⟩ := (J.members _ _).mp ht
    let i : e.B.K := ⟨t,by simpa only [e.ambient] using bt⟩
    exact (valUp J (e := e) I i _).mpr (congrArg j (ident i))
  intro v b sv gv hb
  obtain ⟨v,rfl⟩ := (cover _).mp sv
  obtain ⟨b,bb,rfl⟩ := (J.members _ _).mp hb
  let V : Fn e.B := ⟨v,fn gv⟩
  let l : e.B.Lg := ⟨b,by simpa only [e.ambient] using bb⟩
  refine (mem V f l a).trans ((h _).trans ?_)
  constructor
  · rintro ⟨s,hs,m⟩
    exact ⟨_,(J.mem _ _).mpr (by simpa only [e.ambient] using hs),(eq V I l s).mpr m⟩
  rintro ⟨u,hu,m⟩
  obtain ⟨u,bu,rfl⟩ := (J.members _ _).mp hu
  let s : e.B.Lg := ⟨u,by simpa only [e.ambient] using sub _ bu⟩
  exact ⟨s,by simpa only [e.ambient] using bu,(eq V I l s).mp m⟩
end

open private powerBound byInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

section
variable (J : Inclusion W U j) {S : N → Prop} (cover : ∀ x, S x ↔ ∃ i, j i = x)
include J

theorem subIff (x y : M) : setIncl U.r (j x) (j y) ↔ setIncl W.r x y := by
  constructor
  · exact fun h t ht => (J.mem _ _).mp (h _ ((J.mem _ _).mpr ht))
  intro h t ht
  obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp ht
  exact (J.mem _ _).mpr (h i hi)

include cover

theorem inaccessibleUp (Z : SetTheory.models W.r Core.ZFC)
    (wo : Omega.leastInductive W.r o) (hr : Inacc W r) :
    Inaccessible U.r S (j o) (j r) := by
  have F := J.ground
  have ac := Z Core.choiceAx (.inl rfl)
  obtain ⟨⟨ord,⟨w,hw,wr⟩,_⟩,_⟩ := inaccDomain F hr (numNat F 0)
  have ow : Omega.leastInductive W.r w := (UP.omegaReal _).mp hw
  have e : w = o := setExt F fun t => ⟨ow.2 _ wo.1 t,wo.2 _ ow.1 t⟩
  subst w
  let _ := Core.interpret W.r
  simp only [Inacc,Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    FirstOrder.Language.Formula.realize_inf] at hr
  obtain ⟨inf,reg⟩ := (cofinalRealize W.r (fun _ => r) () ()).2.2.mp hr.1.1
  obtain ⟨ini,q,hq,sq⟩ := (sizeRealize W.r (fun _ => r) () ()).2.2.2.mp inf
  refine ⟨D01_09c4.ord ((InternalRecordTests.ordinal J _).mp ord),(J.mem _ _).mpr wr,?_,?_⟩
  · intro d f hd hf into
    obtain ⟨d,dr,rfl⟩ := (J.members _ _).mp hd
    obtain ⟨f,rfl⟩ := (cover _).mp hf
    obtain ⟨b,hb,bd⟩ := shortSequenceBound W.r F ac r q ini hq sq reg d f dr
      (graphDown J into.1) (fun i x v => (J.mem _ _).mp (into.2 _ _ ((J.gv _ _ _).mpr v)))
    refine ⟨_,(J.mem _ _).mpr hb,into.1,?_⟩
    intro i x v
    obtain ⟨i,rfl⟩ := argPre J v
    obtain ⟨x,rfl⟩ := J.valuePreimage v
    exact (J.mem _ _).mpr (bd _ _ ((J.gv _ _ _).mp v))
  rintro d hd ⟨f,hf,gf,sub,inj⟩
  obtain ⟨d,dr,rfl⟩ := (J.members _ _).mp hd
  obtain ⟨f,rfl⟩ := (cover _).mp hf
  have sl : Core.satisfies W.r (Core.strongLimit ()) (fun _ => r) := hr.2
  obtain ⟨P,hP⟩ := power F d
  have sm := byInj F ac ini.1 dr (inclusionInjection F (a := d) fun _ h => h)
  obtain ⟨m,cm,mr⟩ := powerBound F ac sl sm hP
  have injP : injectsInto W.r r P :=
    ⟨f,graphDown J gf,fun i y v => (hP y).mpr ((subIff J _ _).mp
      (sub _ _ ((J.gv _ _ _).mpr v))),fun i k y v w =>
      j.injective (inj _ _ _ ((J.gv _ _ _).mpr v) ((J.gv _ _ _).mpr w))⟩
  obtain ⟨l,cl,lr⟩ := byInj F ac ini.1 mr (injectionTrans F injP (sizeInjections F cm.2.1).1)
  exact ini.2 l lr cl.2.1

theorem missingUp {e : Over W} (Z : SetTheory.models W.r Core.ZFC)
    (L : Raw.Link W e.B p) (act : Raw.Acts W e.E.image e.E.graph)
    (strength : ExactStrength W e e.B.support) :
    Missing U.r S (j p) (j e.B.κ) (j e.B.support) (j e.E.graph) (j e.B.support) ∧
    ∀ d, U.r d (j e.B.support) →
      ¬ Missing U.r S (j p) (j e.B.κ) (j e.B.support) (j e.E.graph) d := by
  obtain ⟨ord,all,X,sub,no⟩ := strength
  refine ⟨⟨j X,(cover _).mpr ⟨_,rfl⟩,(subIff J _ _).mpr sub,
    fun h => no ((presentUp J cover Z L act X sub).mp h)⟩,?_⟩
  rintro d hd ⟨Y,sy,sd,miss⟩
  obtain ⟨d,dr,rfl⟩ := (J.members _ _).mp hd
  obtain ⟨Y,rfl⟩ := (cover _).mp sy
  have s := (subIff J _ _).mp sd
  exact miss ((presentUp J cover Z L act Y (fun i hi =>
    (D01_09c4.ord ord).1 _ dr i (s i hi))).mpr (all d dr Y s))
end

def Operations (E : N → N → Prop) (S : N → Prop) (o p k r g : N) :=
  ∀ X Y, graphValue E g X Y → ∀ n, E n o → ¬ Zero E n →
    (∀ m f, E m o → S f → Into E f n m →
      ∃ A B, graphValue E g A B ∧ Substitution E S p k n m f X A ∧
        Substitution E S p r n m f Y B) ∧
    ∀ i, E i n → ∃ A B, graphValue E g A B ∧ Projection E S p k n i X A ∧
      Projection E S p r n i Y B

section
variable (J : Inclusion W U j) {S : N → Prop} (cover : ∀ x, S x ↔ ∃ i, j i = x)
include J

theorem binaryUp (C : Raw.Chart W p k) {A : M → M → Prop} {R : N → N → Prop}
    (rel : ∀ a b, R (j a) (j b) ↔ A a b)
    (h : ∀ a, W.r a k → ∀ b, W.r b k → (A a b ↔ Raw.Bi W p x a b)) :
    Binary U.r (j p) (j k) (j x) R := by
  intro a b z ha hb hz
  obtain ⟨s,hs,rfl⟩ := (J.members _ _).mp ha
  obtain ⟨t,ht,rfl⟩ := (J.members _ _).mp hb
  obtain ⟨w,rfl⟩ := pairPre J hz
  have q := (pairUp J _ _ _ _).mp hz
  rw [J.mem,rel,h _ hs _ ht]
  exact ⟨fun v => ⟨_,q,v⟩,fun ⟨_,u,v⟩ => (C.2.1 _ _ hs ht).unique u q ▸ v⟩

theorem unaryUp (sub : Raw.Sub W x k) {A : M → Prop} {R : N → Prop}
    (rel : ∀ a, R (j a) ↔ A a)
    (h : ∀ a, W.r a k → (A a ↔ W.r a x)) (z : N) :
    U.r z (j x) ↔ U.r z (j k) ∧ R z := by
  constructor
  · intro hz
    obtain ⟨t,ht,rfl⟩ := (J.members _ _).mp hz
    exact ⟨(J.mem _ _).mpr (sub _ ht),(rel _).mpr ((h _ (sub _ ht)).mpr ht)⟩
  rintro ⟨hz,v⟩
  obtain ⟨t,ht,rfl⟩ := (J.members _ _).mp hz
  exact (J.mem _ _).mpr ((h _ ht).mp ((rel _).mp v))

include cover
theorem preservesUp (C : Raw.Charts W k r p) (G : Raw.ActionGraph W k r g)
    (T : Raw.Tests W k r g p) (ops : Operations U.r S (j o) (j p) (j k) (j r) (j g)) :
    Preserves U.r S (j o) (j p) (j k) (j r) (j g) := by
  obtain ⟨top,fix,mem,neg,inter,eq,ord,_⟩ := T
  have im (x) := (cover (j x)).mpr ⟨_,rfl⟩
  have ex {x y a} (sub : Raw.Sub W x a) (sy : Raw.Sub W y a)
      (h : ∀ i, W.r i a → (W.r i x ↔ W.r i y)) : x = y :=
    setExt J.ground fun i => ⟨fun v => (h i (sub i v)).mp v,fun v => (h i (sy i v)).mpr v⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨d,hd⟩ := power J.ground k
    refine ⟨j d,?_,J.graph ?_⟩
    · intro t
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp h
        exact ⟨im _,(subIff J _ _).mpr ((hd _).mp hx)⟩
      rintro ⟨s,h⟩
      obtain ⟨x,rfl⟩ := (cover _).mp s
      exact (J.mem _ _).mpr ((hd _).mpr ((subIff J _ _).mp h))
    refine ⟨⟨fun x => ⟨fun h => (G.1 _ ((hd _).mp h)).exists,?_⟩,
      fun x h => G.1 _ ((hd _).mp h)⟩,?_⟩
    · rintro ⟨y,h⟩
      exact (hd _).mpr (G.2.1 _ _ h).1
    intro z hz
    obtain ⟨x,y,rfl⟩ := G.2.2 _ hz
    exact ⟨x,(hd _).mpr (G.2.1 x y ⟨_,hz,W.pairs _ _⟩).1,y,W.pairs _ _⟩
  · intro X Y v
    obtain ⟨x,rfl⟩ := argPre J v
    obtain ⟨y,rfl⟩ := J.valuePreimage v
    have h := (J.gv _ _ _).mp v
    refine ⟨im _,(subIff J _ _).mpr (G.2.1 _ _ h).2,?_⟩
    intro t ht
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp ht
    exact (J.mem _ _).trans ((mem _ _ h _ hi).symm.trans (J.mem _ _).symm)
  · obtain ⟨x,y,v,hx,hy⟩ := top
    obtain ⟨sx,sy⟩ := G.2.1 _ _ v
    obtain rfl : x = k := ex sx (fun _ h => h) fun i hi => iff_of_true ((hx i hi).mp trivial) hi
    obtain rfl : y = r := ex sy (fun _ h => h) fun i hi => iff_of_true ((hy i hi).mp trivial) hi
    exact (J.gv _ _ _).mpr v
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp ht
    obtain ⟨x,y,v,hx,hy⟩ := fix i hi
    obtain ⟨sx,sy⟩ := G.2.1 _ _ v
    have si := (D01_09c4.ord C.2.2.1.1).1 i hi
    have a := ex sx si fun z hz => (hx z hz).symm
    have b := ex sy (fun z hz => C.2.1 z (si z hz)) fun z hz => (hy z hz).symm
    rw [a,b] at v
    exact (J.gv _ _ _).mpr v
  · obtain ⟨x,y,v,hx,hy⟩ := eq
    exact ⟨_,_,(J.gv _ _ _).mpr v,binaryUp J C.2.2.1 (fun _ _ => j.injective.eq_iff) hx,
      binaryUp J C.2.2.2.1 (fun _ _ => j.injective.eq_iff) hy⟩
  · obtain ⟨x,y,v,hx,hy⟩ := ord
    exact ⟨_,_,(J.gv _ _ _).mpr v,binaryUp J C.2.2.1 J.mem hx,binaryUp J C.2.2.2.1 J.mem hy⟩
  intro X Y v
  refine ⟨?_,?_,ops X Y v⟩
  · obtain ⟨x,rfl⟩ := argPre J v
    obtain ⟨y,rfl⟩ := J.valuePreimage v
    obtain ⟨a,b,w,ha,hb⟩ := neg _ _ ((J.gv _ _ _).mp v)
    obtain ⟨sa,sb⟩ := G.2.1 _ _ w
    exact ⟨_,_,(J.gv _ _ _).mpr w,unaryUp J sa (fun _ => not_congr (J.mem _ _)) ha,
      unaryUp J sb (fun _ => not_congr (J.mem _ _)) hb⟩
  intro A B u
  obtain ⟨x,rfl⟩ := argPre J v
  obtain ⟨y,rfl⟩ := J.valuePreimage v
  obtain ⟨l,rfl⟩ := argPre J u
  obtain ⟨m,rfl⟩ := J.valuePreimage u
  have h := (J.gv _ _ _).mp v
  obtain ⟨a,b,w,ha,hb⟩ := inter _ _ _ _ h ((J.gv _ _ _).mp u)
  obtain ⟨sa,sb⟩ := G.2.1 _ _ w
  obtain ⟨sx,sy⟩ := G.2.1 _ _ h
  refine ⟨_,_,(J.gv _ _ _).mpr w,fun z => ?_,fun z => ?_⟩
  · exact (unaryUp J sa (R := fun z => U.r z (j x) ∧ U.r z (j l))
      (fun _ => and_congr (J.mem _ _) (J.mem _ _)) ha z).trans
      ⟨And.right,fun t => ⟨(subIff J _ _).mpr sx _ t.1,t⟩⟩
  exact (unaryUp J sb (R := fun z => U.r z (j y) ∧ U.r z (j m))
      (fun _ => and_congr (J.mem _ _) (J.mem _ _)) hb z).trans
      ⟨And.right,fun t => ⟨(subIff J _ _).mpr sy _ t.1,t⟩⟩
end

open PreExtender D01_09c2.FiniteLaws
section
variable {B : Base M M} {E : B.Action}
  {R R' : B.K → B.K → Prop} {T T' : B.Lg → B.Lg → Prop}

/-- Pullback on the part of the segment described by a relation. -/
def PartialPull (E : B.Action) (R : B.K → B.K → Prop) (T : B.Lg → B.Lg → Prop) :=
  ∀ {A D}, Two E A D → ∃ C F, Two E C F ∧
    (∀ x y, R x y → ∀ z, C x z ↔ A y z) ∧
    (∀ x y, T x y → ∀ z, F x z ↔ D y z)

theorem restrictPull {f : B.K → B.K} {g : B.Lg → B.Lg} (h : Pull E f g)
    (a : ∀ x y, R x y → f x = y) (b : ∀ x y, T x y → g x = y) :
    PartialPull E R T := by
  intro A D t
  exact ⟨_,_,h t,fun x y e z => by rw [a x y e],fun x y e z => by rw [b x y e]⟩

theorem composePull {f : B.K → B.K} {g : B.Lg → B.Lg} (h : Pull E f g)
    (q : PartialPull E R T)
    (a : ∀ x y, R' x y → R (f x) y) (b : ∀ x y, T' x y → T (g x) y) :
    PartialPull E R' T' := by
  intro A D t
  obtain ⟨C,F,u,c,d⟩ := q t
  exact ⟨_,_,h u,fun x y e => c _ _ (a x y e),fun x y e => d _ _ (b x y e)⟩

theorem partialLast (h : FiniteLaws.Laws E) (q : PartialPull E R T)
    {A D} (m : Three E A D) :
    ∃ C F, Three E C F ∧
      (∀ x y, R x y → ∀ i l, C i l x ↔ A i l y) ∧
      (∀ x y, T x y → ∀ i l, F i l x ↔ D i l y) := by
  let C := fun x => A (split B.small x).1 (split B.small x).2
  let F := fun x => D (split B.large x).1 (split B.large x).2
  have b : Two E C F := by
    apply unpack.mpr
    simpa [C,F] using m
  obtain ⟨G,H,t,u,v⟩ := q (h.swap b)
  refine ⟨_,_,unpack.mp (h.swap t),?_,?_⟩
  · intro x y e i l
    simpa only [C,split_pair] using u x y e (B.small.pair i l)
  intro x y e i l
  simpa only [F,split_pair] using v x y e (B.large.pair i l)

theorem partialPair (h : FiniteLaws.Laws E) (s : PartialPull E R T)
    (t : PartialPull E R' T') {P : B.K → B.K → Prop} {Q : B.Lg → B.Lg → Prop}
    (a : ∀ x y, P x y → ∃ i l, R x i ∧ R' x l ∧ B.small.pair i l = y)
    (b : ∀ x y, Q x y → ∃ i l, T x i ∧ T' x l ∧ B.large.pair i l = y) :
    PartialPull E P Q := by
  intro A D w
  obtain ⟨C,F,u,c,d⟩ := partialLast h s (h.rotate (h.rotate (unpack.mp w)))
  obtain ⟨G,H,v,g,k⟩ := partialLast h t (h.exchange (h.rotate u))
  refine ⟨_,_,h.contract (h.exchange v),?_,?_⟩
  · intro x y e z
    obtain ⟨i,l,hi,hl,rfl⟩ := a x y e
    exact (g x l hl x z).trans (c x i hi l z)
  intro x y e z
  obtain ⟨i,l,hi,hl,rfl⟩ := b x y e
  exact (k x l hl x z).trans (d x i hi l z)
end

def PullAt (W : World M) (p a X Y : M) (R : M → M → Prop) :=
  ∀ x y z, W.r x a → W.r y a → W.r z a → R x y →
    (Raw.Bi W p Y x z ↔ Raw.Bi W p X y z)

/-- The graph formulation of partial pullback quantifies only over supplier sets.
This permits internal induction even if the supplier has nonstandard natural numbers. -/
def Related (W : World M) (p k r g : M) (R T : M → M → Prop) :=
  ∀ X Y, graphValue W.r g X Y → ∃ A B, graphValue W.r g A B ∧
    PullAt W p k X A R ∧ PullAt W p r Y B T

section
variable {e : Over W}
theorem relatedIff (L : Raw.Link W e.B p) (act : Raw.Acts W e.E.image e.E.graph)
    (R T : M → M → Prop) :
    Related W p e.B.κ e.B.support e.E.graph R T ↔
    PartialPull e.E.image (fun x y => R x.val y.val) (fun x y => T x.val y.val) := by
  have read {a} {C : PreExtender.Coding e.B.r a} (l : Raw.Reads W p C)
      (P : M → M → Prop) (X A : M) : PullAt W p a X A P ↔
      ∀ x y z : Below e.B.r a, P x.val y.val →
        (W.r (C.pair x z).val A ↔ W.r (C.pair y z).val X) := by
    constructor
    · intro h x y z t
      exact (Raw.bi l A x z).symm.trans ((h _ _ _
        (by simpa only [e.ambient] using x.property) (by simpa only [e.ambient] using y.property)
        (by simpa only [e.ambient] using z.property) t).trans (Raw.bi l X y z))
    intro h x y z hx hy hz t
    let u : Below e.B.r a := ⟨x,by simpa only [e.ambient] using hx⟩
    let v : Below e.B.r a := ⟨y,by simpa only [e.ambient] using hy⟩
    let w : Below e.B.r a := ⟨z,by simpa only [e.ambient] using hz⟩
    exact (Raw.bi l A u w).trans ((h u v w t).trans (Raw.bi l X v w).symm)
  have small := read L.small R
  have large := read L.large T
  constructor
  · intro h A D t
    obtain ⟨I,hi,hj⟩ := t
    obtain ⟨X,Y,v,hx,hy⟩ := act.inputs I
    obtain ⟨a,b,w,ha,hb⟩ := h X Y v
    obtain ⟨K,hk,hl⟩ := act.entries a b w
    refine ⟨_,_,⟨K,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩,?_,?_⟩
    · exact fun x y t z => (hk _).symm.trans (((small _ _).mp ha x y z t).trans
        ((hx _).trans (hi y z).symm))
    exact fun x y t z => (hl _).symm.trans (((large _ _).mp hb x y z t).trans
      ((hy _).trans (hj y z).symm))
  intro h X Y v
  obtain ⟨I,hx,hy⟩ := act.entries X Y v
  have t : Two e.E.image (fun i l => W.r (e.B.small.pair i l).val X)
      (fun i l => W.r (e.B.large.pair i l).val Y) := ⟨I,fun _ _ => hx _,fun _ _ => hy _⟩
  obtain ⟨_,_,⟨K,hi,hj⟩,u,w⟩ := h t
  obtain ⟨a,b,g,ha,hb⟩ := act.inputs K
  exact ⟨a,b,g,(small _ _).mpr fun x y z t =>
    (ha _).trans ((hi x z).symm.trans (u x y t z)),(large _ _).mpr fun x y z t =>
    (hb _).trans ((hj x z).symm.trans (w x y t z))⟩
end

def Slot (W : World M) (p k n i x y : M) :=
  ∃ t, Tuple W.r p k n t x ∧ graphValue W.r t i y

def Copies (W : World M) (n f t s : M) :=
  ∀ i j z, W.r i n → graphValue W.r f i j → graphValue W.r t j z → graphValue W.r s i z

def Recode (W : World M) (p k n m f x y : M) :=
  ∃ t s, Tuple W.r p k m t x ∧ Tuple W.r p k n s y ∧ Copies W n f t s

def CanCopy (W : World M) (p k n m f : M) :=
  ∀ t x, Tuple W.r p k m t x → ∃ s y, Tuple W.r p k n s y ∧ Copies W n f t s

def Reordering (W : World M) (p k r g m f n : M) :=
  CanCopy W p k n m f ∧ CanCopy W p r n m f ∧
    Related W p k r g (Recode W p k n m f) (Recode W p r n m f)

open JointFoundations.FND02.Reflection
section
variable {α : Type} (F : modelsZF W.r)
include F

theorem dPair (p : M) (x y z : α) :
    D W.r (fun s => Pair W.r p (s x) (s y) (s z)) := by
  apply (dIndex F p x y z).cong
  intro s
  simp only [Index,pairCode F,Raw.Code,exists_eq_left]

theorem dBi (p : M) (a x y : α) :
    D W.r (fun s => Raw.Bi W p (s a) (s x) (s y)) := by
  unfold Raw.Bi Raw.Code
  repeat' first | refine dpair F _ _ _ | refine dgraph _ _ _ | refine D.mem _ _ _
                | apply D.ex | apply D.and

local macro "tupleLogic" F:ident : tactic =>
  `(tactic| repeat' first
    | refine dPair $F _ _ _ _
    | refine dBi $F _ _ _ _
    | refine D01_09e1.dGraph _ _
    | refine graphD _ _ _ _
    | refine dgraph _ _ _
    | refine D.mem _ _ _
    | refine dparam _ _
    | refine deq _ _ _
    | apply D.all
    | apply D.ex
    | apply D.and
    | apply diff
    | apply dor
    | apply D.neg
    | apply D.imp)

theorem dTuple (p k : M) (n t y : α) :
    D W.r (fun s => Tuple W.r p k (s n) (s t) (s y)) := by
  unfold Tuple Fold Into Next InternalIteration.Zero
  tupleLogic F

theorem dSlot (p k : M) (n i x y : α) :
    D W.r (fun s => Slot W p k (s n) (s i) (s x) (s y)) := by
  unfold Slot
  repeat' first | refine dTuple F _ _ _ _ _ | refine graphD _ _ _ _
                | apply D.ex | apply D.and

theorem dSlots (p k r g : M) (n : α) :
    D W.r (fun s => ∀ i, W.r i (s n) →
      Related W p k r g (Slot W p k (s n) i) (Slot W p r (s n) i)) := by
  unfold Related PullAt
  repeat' first | refine dSlot F _ _ _ _ _ _ | refine dBi F _ _ _ _
                | refine dgraph _ _ _ | refine D.mem _ _ _ | refine dparam _ _
                | apply D.all | apply D.ex | apply D.and | apply diff | apply D.imp

omit F in
theorem dCopies (f : M) (n t a : α) :
    D W.r (fun s => Copies W (s n) f (s t) (s a)) := by
  unfold Copies
  repeat' first | refine graphD _ _ _ _ | refine dgraph _ _ _ | refine D.mem _ _ _
                | apply D.all | apply D.imp

theorem dTfix (p k m : M) (t x : α) :
    D W.r (fun s => Tuple W.r p k m (s t) (s x)) :=
  (dTuple F p k (0 : Fin 3) 1 2).sub ![.inr m,.inl t,.inl x]

theorem dRec (p k m f : M) (n x y : α) :
    D W.r (fun s => Recode W p k (s n) m f (s x) (s y)) := by
  unfold Recode
  repeat' first | refine dTfix F _ _ _ _ _ | refine dTuple F _ _ _ _ _
                | refine dCopies _ _ _ _ | apply D.ex | apply D.and

theorem dCan (p k m f : M) (n : α) :
    D W.r (fun s => CanCopy W p k (s n) m f) := by
  unfold CanCopy
  repeat' first | refine dTfix F _ _ _ _ _ | refine dTuple F _ _ _ _ _
                | refine dCopies _ _ _ _ | apply D.ex | apply D.and | apply D.all | apply D.imp

theorem dReordering (p k r g m f : M) (n : α) :
    D W.r (fun s => Reordering W p k r g m f (s n)) := by
  unfold Reordering Related PullAt
  repeat' first | refine dCan F _ _ _ _ _ | refine dRec F _ _ _ _ _ _ _
                | refine dBi F _ _ _ _ | refine dgraph _ _ _ | refine dparam _ _
                | apply D.all | apply D.ex | apply D.and | apply diff | apply D.imp
end

variable {i l n m t s : M}
section
variable (F : modelsZF W.r)
include F

theorem tailValue (wo : Omega.leastInductive W.r o) (hn : W.r n o) (h : Tuple W.r p k n t x) (step : Next W.r i n) :
    W.r x k ∧ ∃ y, graphValue W.r t i y ∧ (Zero W.r i → x = y) ∧
      (¬ Zero W.r i → ∃ s z, Tuple W.r p k i s z ∧ setIncl W.r s t ∧ Pair W.r p z y x) := by
  obtain ⟨ht,c,b,hb,⟨hc,q⟩,vx⟩ := h
  have be := uniquePred F hb step
  subst i
  have bi := (hb b).mpr (.inr rfl)
  obtain ⟨y,w,vy,vw,zero,next⟩ := q b bi
  obtain rfl := D01_09e1.vals hc.1 vx vw
  refine ⟨hc.2 _ _ vx,y,vy,zero,?_⟩
  intro ne
  have O := omegaOrder W.r F o wo
  have bo := O.1 _ hn _ bi
  obtain ⟨d,_,hd⟩ := ((O.2 _ bo).2.2.1).resolve_left ne
  obtain ⟨z,vz,hp⟩ := next d hd
  have inc : Omega.incl W.r b n := fun j hj => (hb j).mpr (.inl hj)
  obtain ⟨s,⟨rs,gs⟩,_⟩ := ((finiteSequences W.r F o wo k).2 n hn).2 t ht |>.2.1 b inc bo
  obtain ⟨u,⟨ru,gu⟩,_⟩ := ((finiteSequences W.r F o wo k).2 n hn).2 c hc |>.2.1 b inc bo
  have cut {a f} (v : isRestriction W.r f b a) {j y}
      (hj : W.r j b) (h : graphValue W.r f j y) : graphValue W.r a j y := by
    obtain ⟨w,hw,kw⟩ := h
    exact ⟨_,(v _).mpr ⟨hw,j,hj,y,kw⟩,kw⟩
  refine ⟨s,z,⟨gs,u,d,hd,⟨gu,?_⟩,cut ru ((hd d).mpr (.inr rfl)) vz⟩,
    fun w hw => ((rs w).mp hw).1,hp⟩
  intro j hj
  obtain ⟨a,d,va,vd,hz,hs⟩ := q j (inc _ hj)
  refine ⟨a,d,cut rs hj va,cut ru hj vd,hz,?_⟩
  intro l hl
  obtain ⟨w,vw,e⟩ := hs l hl
  exact ⟨w,cut ru ((O.2 _ bo).1 _ hj _ ((hl l).mpr (.inr rfl))) vw,e⟩

theorem appendInto (wo : Omega.leastInductive W.r o) (hi : W.r i o) (step : Next W.r i n)
    (ht : Into W.r t i k) (hy : W.r y k) :
    ∃ s, Into W.r s n k ∧ setIncl W.r t s ∧ graphValue W.r s i y := by
  obtain ⟨s,⟨app,gs⟩,_⟩ := ((finiteSequences W.r F o wo k).2 i hi).2 t ht |>.2.2 y hy n step
  exact ⟨s,gs,fun z hz => (app z).mpr (.inl hz),_,(app _).mpr (.inr (W.pairs i y)),W.pairs i y⟩

theorem pushTuple (wo : Omega.leastInductive W.r o) (hi : W.r i o) (step : Next W.r i n)
    (C : Raw.Chart W p k) (hy : W.r y k) (ht : Tuple W.r p k i t x) :
    ∃ s z, Tuple W.r p k n s z ∧ setIncl W.r t s ∧ graphValue W.r s i y := by
  obtain ⟨gt,c,l,hl,⟨gc,hc⟩,vx⟩ := ht
  obtain ⟨z,hz,_⟩ := C.2.1 x y (gc.2 _ _ vx) hy
  obtain ⟨s,gs,ts,vy⟩ := appendInto F wo hi step gt hy
  obtain ⟨d,gd,cd,vz⟩ := appendInto F wo hi step gc (C.2.2.1 _ _ _ (gc.2 _ _ vx) hy hz)
  refine ⟨s,z,⟨gs,d,i,step,⟨gd,?_⟩,vz⟩,ts,vy⟩
  intro b hb
  rcases (step b).mp hb with h|rfl
  · obtain ⟨a,w,va,vw,zr,su⟩ := hc b h
    refine ⟨a,w,D01_09e1.gvSub ts va,D01_09e1.gvSub cd vw,zr,?_⟩
    intro q hq
    obtain ⟨r,vr,pr⟩ := su q hq
    exact ⟨r,D01_09e1.gvSub cd vr,pr⟩
  refine ⟨y,z,vy,vz,fun zero => (zero l ((hl l).mpr (.inr rfl))).elim,?_⟩
  intro q hq
  have eq := uniquePred F hq hl
  subst q
  exact ⟨x,D01_09e1.gvSub cd vx,(pairCode F _ _ _ _).mpr hz⟩

theorem singleTuple (wo : Omega.leastInductive W.r o) (hi : W.r i o) (step : Next W.r i n)
    (zero : Zero W.r i) (hy : W.r y k) :
    ∃ s, Tuple W.r p k n s y ∧ graphValue W.r s i y := by
  have emp : Into W.r i i k := by
    have bad (a b) : ¬ graphValue W.r i a b := fun ⟨_,h,_⟩ => zero _ h
    exact ⟨⟨⟨fun a => ⟨fun h => (zero _ h).elim,fun ⟨b,h⟩ => (bad a b h).elim⟩,
      fun _ h => (zero _ h).elim⟩,fun _ h => (zero _ h).elim⟩,fun _ _ h => (bad _ _ h).elim⟩
  obtain ⟨s,gs,_,vy⟩ := appendInto F wo hi step emp hy
  refine ⟨s,⟨gs,s,i,step,⟨gs,?_⟩,vy⟩,vy⟩
  intro b hb
  obtain rfl := ((step b).mp hb).resolve_left (zero b)
  exact ⟨y,y,vy,vy,fun _ => rfl,fun j hj => (zero j ((hj j).mpr (.inr rfl))).elim⟩
end

section
variable (F : modelsZF W.r) (wo : Omega.leastInductive W.r o)
  (hn : W.r n o) (step : Next W.r l n)
include F wo hn step

theorem singleVal (zero : Zero W.r l) (h : Tuple W.r p k n t x)
    (v : graphValue W.r t l y) : x = y := by
  obtain ⟨_,_,w,q,_⟩ := tailValue F wo hn h step
  exact (q zero).trans (D01_09e1.vals h.1.1 w v)

theorem slotBase {E : M → M → Prop} (zero : Zero W.r l)
    (x y : Below E k) (h : Slot W p k n l x.val y.val) : x = y :=
  Subtype.ext (singleVal F wo hn step zero h.choose_spec.1 h.choose_spec.2)

theorem splitValue {E : M → M → Prop} {C : PreExtender.Coding E k}
    (amb : E = W.r) (L : Raw.Reads W p C) (ne : ¬ Zero W.r l)
    (x : Below E k) (h : Tuple W.r p k n t x.val) :
    graphValue W.r t l (split C x).2.val ∧
      ∃ s, Tuple W.r p k l s (split C x).1.val ∧ setIncl W.r s t := by
  subst E
  obtain ⟨_,y,vy,_,b⟩ := tailValue F wo hn h step
  obtain ⟨s,z,u,sub,q⟩ := b ne
  have hz : W.r z k := by
    obtain ⟨_,c,_,_,hc,v⟩ := u
    exact hc.1.2 _ _ v
  let i : Below W.r k := ⟨z,hz⟩
  let j : Below W.r k := ⟨y,h.1.2 _ _ vy⟩
  have e : C.pair i j = x := Subtype.ext ((L i j _).mp ((pairCode F _ _ _ _).mp q))
  have d := congrArg (split C) e
  rw [split_pair] at d
  rw [← d]
  exact ⟨vy,s,u,sub⟩

theorem slotEnd {E : M → M → Prop} {C : PreExtender.Coding E k}
    (amb : E = W.r) (L : Raw.Reads W p C) (ne : ¬ Zero W.r l)
    (x y : Below E k) (h : Slot W p k n l x.val y.val) : (split C x).2 = y := by
  obtain ⟨t,ht,v⟩ := h
  exact Subtype.ext (D01_09e1.vals ht.1.1 (splitValue F wo hn step amb L ne x ht).1 v)

theorem slotEarlier {E : M → M → Prop} {C : PreExtender.Coding E k}
    (amb : E = W.r) (L : Raw.Reads W p C) (ne : ¬ Zero W.r l) (hi : W.r i l)
    (x y : Below E k) (h : Slot W p k n i x.val y.val) :
    Slot W p k l i (split C x).1.val y.val := by
  obtain ⟨t,ht,v⟩ := h
  obtain ⟨s,hs,sub⟩ := (splitValue F wo hn step amb L ne x ht).2
  obtain ⟨z,vz⟩ := (hs.1.1.1.1 _).mp hi
  obtain rfl := D01_09e1.vals ht.1.1 (D01_09e1.gvSub sub vz) v
  exact ⟨s,hs,vz⟩
end

section
variable {e : Over W} (F : modelsZF W.r) (wo : Omega.leastInductive W.r o)
  (L : Raw.Link W e.B p) (act : Raw.Acts W e.E.image e.E.graph)
include F wo L act

/-- Read an earlier coordinate by pulling back along the left decoder.
The last coordinate uses the right decoder, except at length one. -/
theorem slotsRelated :
    ∀ n, W.r n o → ∀ i, W.r i n →
      Related W p e.B.κ e.B.support e.E.graph (Slot W p e.B.κ n i) (Slot W p e.B.support n i) := by
  have laws := FiniteLaws.necessary e.E.laws
  refine setInduction F ?_ ?_
  · exact (dparam () o).imp (dSlots F _ _ _ _ ())
  intro n ih hn i hi
  obtain ⟨l,hl,step⟩ := ((omegaOrder W.r F o wo).2 _ hn).2.2.1.resolve_left (fun h => h i hi)
  apply (relatedIff L act _ _).mpr
  by_cases zero : Zero W.r l
  · obtain rfl := ((step i).mp hi).resolve_left (zero i)
    exact restrictPull (f := id) (g := id) (fun w => w)
      (slotBase F wo hn step zero) (slotBase F wo hn step zero)
  rcases (step i).mp hi with lt|rfl
  · have t : PartialPull e.E.image (fun x y => Slot W p e.B.κ l i x.val y.val) (fun x y => Slot W p e.B.support l i x.val y.val) := (relatedIff L act _ _).mp (ih l ((step l).mpr (.inr rfl)) hl i lt)
    exact composePull (pullLeft laws) t (slotEarlier F wo hn step e.ambient L.small zero lt)
      (slotEarlier F wo hn step e.ambient L.large zero lt)
  exact restrictPull (pullRight laws) (slotEnd F wo hn step e.ambient L.small zero)
    (slotEnd F wo hn step e.ambient L.large zero)
end

section
variable (F : modelsZF W.r) (wo : Omega.leastInductive W.r o)
  (hn : W.r n o) (step : Next W.r l n)
  {d j : M} (hf : Into W.r f d m) (v : graphValue W.r f l j)
include F wo hn step hf v

theorem copyNext (C : Raw.Chart W p k)
    (prev : ¬ Zero W.r l → CanCopy W p k l m f) : CanCopy W p k n m f := by
  intro t x ht
  have lo := (omegaOrder W.r F o wo).1 _ hn _ ((step l).mpr (.inr rfl))
  obtain ⟨z,hz⟩ := (ht.1.1.1.1 _).mp (hf.2 _ _ v)
  have zk := ht.1.2 _ _ hz
  by_cases zero : Zero W.r l
  · obtain ⟨s,hs,w⟩ := singleTuple (p := p) F wo lo step zero zk
    refine ⟨s,z,hs,?_⟩
    intro a b c ha vb vc
    obtain rfl := ((step a).mp ha).resolve_left (zero a)
    obtain rfl := D01_09e1.vals hf.1 v vb
    obtain rfl := D01_09e1.vals ht.1.1 hz vc
    exact w
  obtain ⟨s,y,hs,h⟩ := prev zero t x ht
  obtain ⟨u,b,tu,sub,w⟩ := pushTuple F wo lo step C zk hs
  refine ⟨u,b,tu,?_⟩
  intro a b c ha vb vc
  rcases (step a).mp ha with lt|rfl
  · exact D01_09e1.gvSub sub (h _ _ _ lt vb vc)
  obtain rfl := D01_09e1.vals hf.1 v vb
  obtain rfl := D01_09e1.vals ht.1.1 hz vc
  exact w

theorem recBase {E : M → M → Prop} (zero : Zero W.r l) (x y : Below E k)
    (h : Recode W p k n m f x.val y.val) : Slot W p k m j x.val y.val := by
  obtain ⟨t,s,ht,hs,c⟩ := h
  obtain ⟨z,vz⟩ := (ht.1.1.1.1 _).mp (hf.2 _ _ v)
  have eq := singleVal F wo hn step zero hs (c _ _ _ ((step _).mpr (.inr rfl)) v vz)
  exact ⟨t,ht,eq.symm ▸ vz⟩

theorem recPair {E : M → M → Prop} {C : PreExtender.Coding E k}
    (amb : E = W.r) (L : Raw.Reads W p C) (ne : ¬ Zero W.r l) (x y : Below E k)
    (h : Recode W p k n m f x.val y.val) :
    ∃ a b : Below E k, Recode W p k l m f x.val a.val ∧ Slot W p k m j x.val b.val ∧
      C.pair a b = y := by
  obtain ⟨t,s,ht,hs,c⟩ := h
  obtain ⟨w,u,tu,sub⟩ := splitValue F wo hn step amb L ne y hs
  refine ⟨_,_,⟨t,u,ht,tu,?_⟩,⟨t,ht,?_⟩,split_spec C y⟩
  · intro a b z ha vb vz
    obtain ⟨q,vq⟩ := (tu.1.1.1.1 _).mp ha
    have eq := D01_09e1.vals hs.1.1 (D01_09e1.gvSub sub vq)
      (c _ _ _ ((step _).mpr (.inl ha)) vb vz)
    exact eq ▸ vq
  obtain ⟨z,vz⟩ := (ht.1.1.1.1 _).mp (hf.2 _ _ v)
  have eq := D01_09e1.vals hs.1.1 (c _ _ _ ((step _).mpr (.inr rfl)) v vz) w
  exact eq ▸ vz
end
section
variable {e : Over W} (F : modelsZF W.r) (wo : Omega.leastInductive W.r o)
  (L : Raw.Link W e.B p) (act : Raw.Acts W e.E.image e.E.graph)
include F wo L act

/-- Build the copied sequence and its pullback together. Each successor step
appends one selected coordinate and pairs it with the previous code. -/
theorem reordering (charts : Raw.Charts W e.B.κ e.B.support p)
    (hm : W.r m o) {d : M} (hf : Into W.r f d m) :
    ∀ n, W.r n o → setIncl W.r n d → ¬ Zero W.r n →
      Reordering W p e.B.κ e.B.support e.E.graph m f n := by
  have laws := FiniteLaws.necessary e.E.laws
  refine setInduction F ?_ ?_
  · unfold setIncl InternalIteration.Zero
    repeat' first | refine dReordering F _ _ _ _ _ _ _ | refine D.mem _ _ _
                  | refine dparam _ _ | apply D.all | apply D.neg | apply D.imp
  intro n ih hn sub ne
  obtain ⟨l,hl,step⟩ := ((omegaOrder W.r F o wo).2 _ hn).2.2.1.resolve_left ne
  have ln := (step l).mpr (.inr rfl)
  have prev := ih l ln hl (fun i h => sub i ((step i).mpr (.inl h)))
  obtain ⟨j,v⟩ := (hf.1.1.1 l).mp (sub _ ln)
  refine ⟨copyNext F wo hn step hf v charts.2.2.1 (fun h => (prev h).1),
    copyNext F wo hn step hf v charts.2.2.2.1 (fun h => (prev h).2.1),?_⟩
  apply (relatedIff L act _ _).mpr
  have slot := slotsRelated F wo L act m hm j (hf.2 _ _ v)
  intro A D
  rcases Classical.em (Zero W.r l) with zero|zero
  · exact composePull (f := id) (g := id) (fun w => w) ((relatedIff L act _ _).mp slot)
      (recBase F wo hn step hf v zero) (recBase F wo hn step hf v zero)
  exact partialPair laws ((relatedIff L act _ _).mp (prev zero).2.2)
    ((relatedIff L act _ _).mp slot) (recPair F wo hn step hf v e.ambient L.small zero)
    (recPair F wo hn step hf v e.ambient L.large zero)
end

section
variable {e : Over W} (L : Raw.Link W e.B p) (act : Raw.Acts W e.E.image e.E.graph)
include L act

def Unary (W : World M) (k X A : M) (R : M → M → Prop) :=
  ∀ x y, W.r x k → W.r y k → R x y → (W.r x A ↔ W.r y X)

def Bounded (W : World M) (p k X A : M) (R : M → M → Prop) :=
  ∀ x y, W.r x k → W.r y k → R x y →
    (W.r x A ↔ ∃ z, W.r z y ∧ Raw.Bi W p X x z)

theorem unaryEffect {X Y : M} (v : graphValue W.r e.E.graph X Y)
    {R T} (q : Related W p e.B.κ e.B.support e.E.graph R T) :
    ∃ A B, graphValue W.r e.E.graph A B ∧ Unary W e.B.κ X A R ∧ Unary W e.B.support Y B T := by
  have laws := FiniteLaws.necessary e.E.laws
  obtain ⟨I,hx,hy⟩ := act.entries _ _ v
  have t : One e.E.image (fun i => W.r i.val X) (fun i => W.r i.val Y) := ⟨I,hx,hy⟩
  obtain ⟨C,D,w,c,d⟩ := (relatedIff L act _ _).mp q (laws.weaken t)
  obtain ⟨K,hk,hl⟩ := laws.diag w
  obtain ⟨a,b,g,ha,hb⟩ := act.inputs K
  refine ⟨a,b,g,?_,?_⟩
  · intro x y ox oy h
    let i : e.B.K := ⟨x,by simpa only [e.ambient] using ox⟩
    let l : e.B.K := ⟨y,by simpa only [e.ambient] using oy⟩
    exact (ha i).trans ((hk i).symm.trans (c i l h i))
  intro x y ox oy h
  let i : e.B.Lg := ⟨x,by simpa only [e.ambient] using ox⟩
  let l : e.B.Lg := ⟨y,by simpa only [e.ambient] using oy⟩
  exact (hb i).trans ((hl i).symm.trans (d i l h i))

theorem boundedEffect {X Y : M} (v : graphValue W.r e.E.graph X Y)
    {R T} (q : Related W p e.B.κ e.B.support e.E.graph R T) :
    ∃ A B, graphValue W.r e.E.graph A B ∧ Bounded W p e.B.κ X A R ∧
      Bounded W p e.B.support Y B T := by
  have laws := FiniteLaws.necessary e.E.laws
  obtain ⟨I,hx,hy⟩ := act.entries _ _ v
  have t : Two e.E.image (fun i z => W.r (e.B.small.pair i z).val X)
      (fun i z => W.r (e.B.large.pair i z).val Y) := ⟨I,fun _ _ => hx _,fun _ _ => hy _⟩
  obtain ⟨C,D,w,c,d⟩ := (relatedIff L act _ _).mp q (laws.swap (laws.bounded t))
  obtain ⟨K,hk,hl⟩ := laws.diag w
  obtain ⟨a,b,g,ha,hb⟩ := act.inputs K
  have aux {k} {P : PreExtender.Coding e.B.r k} (read : Raw.Reads W p P) (X)
      (i l : Below e.B.r k) :
      (∃ z : Below e.B.r k, e.B.r z.val l.val ∧ W.r (P.pair i z).val X) ↔
      ∃ z, W.r z l.val ∧ Raw.Bi W p X i.val z := by
    constructor
    · rintro ⟨z,hz,h⟩
      exact ⟨_,by simpa only [e.ambient] using hz,(Raw.bi read X i z).mpr h⟩
    rintro ⟨z,hz,h⟩
    rw [← e.ambient] at hz
    let u : Below e.B.r k := ⟨z,SeedOrdinal.transitive P.ord _ l.property _ hz⟩
    exact ⟨u,hz,(Raw.bi read X i u).mp h⟩
  refine ⟨a,b,g,?_,?_⟩
  · intro x y ox oy h
    let i : e.B.K := ⟨x,by simpa only [e.ambient] using ox⟩
    let l : e.B.K := ⟨y,by simpa only [e.ambient] using oy⟩
    exact (ha i).trans ((hk i).symm.trans ((c i l h i).trans (aux L.small X i l)))
  intro x y ox oy h
  let i : e.B.Lg := ⟨x,by simpa only [e.ambient] using ox⟩
  let l : e.B.Lg := ⟨y,by simpa only [e.ambient] using oy⟩
  exact (hb i).trans ((hl i).symm.trans ((d i l h i).trans (aux L.large Y i l)))
end
section
variable (F : modelsZF W.r)
include F

theorem tupleTotal (wo : Omega.leastInductive W.r o) (C : Raw.Chart W p k) :
    ∀ n, W.r n o → ¬ Zero W.r n → ∀ t, Into W.r t n k → ∃ x, Tuple W.r p k n t x := by
  refine setInduction F ?_ ?_
  · unfold Into
    repeat' first | refine dTuple F _ _ _ _ _ | refine D01_09e1.dGraph _ _
                  | refine graphD _ _ _ _ | refine D.mem _ _ _ | refine dparam _ _
                  | apply D.all | apply D.ex | apply D.and | apply D.neg | apply D.imp
  intro n ih hn ne t ht
  obtain ⟨l,hl,step⟩ := ((omegaOrder W.r F o wo).2 _ hn).2.2.1.resolve_left ne
  have ln := (step l).mpr (.inr rfl)
  obtain ⟨y,vy⟩ := (ht.1.1.1 l).mp ln
  have eq (s) (hs : Into W.r s n k)
      (h : ∀ i, W.r i n → ∃ z, graphValue W.r t i z ∧ graphValue W.r s i z) : t = s := by
    apply setExt F
    intro z
    constructor
    · apply D01_09e1.graphSub F ht.1
      intro i hi a va
      obtain ⟨b,vb,w⟩ := h i hi
      rwa [D01_09e1.vals ht.1 va vb]
    apply D01_09e1.graphSub F hs.1
    intro i hi a va
    obtain ⟨b,w,vb⟩ := h i hi
    rwa [D01_09e1.vals hs.1 va vb]
  by_cases zero : Zero W.r l
  · obtain ⟨s,ts,v⟩ := singleTuple (p := p) F wo hl step zero (ht.2 _ _ vy)
    have e := eq s ts.1 (fun i hi => by
      obtain rfl := ((step i).mp hi).resolve_left (zero i)
      exact ⟨_,vy,v⟩)
    exact ⟨y,e.symm ▸ ts⟩
  obtain ⟨s,⟨rs,gs⟩,_⟩ := ((finiteSequences W.r F o wo k).2 n hn).2 t ht |>.2.1 l
    (fun i hi => (step i).mpr (.inl hi)) hl
  obtain ⟨x,tx⟩ := ih l ln hl zero s gs
  obtain ⟨u,z,tz,su,v⟩ := pushTuple F wo hl step C (ht.2 _ _ vy) tx
  have e := eq u tz.1 (fun i hi => by
    rcases (step i).mp hi with lt|rfl
    · obtain ⟨b,w⟩ := (gs.1.1.1 _).mp lt
      exact ⟨_,D01_09e1.gvSub (fun a ha => ((rs a).mp ha).1) w,D01_09e1.gvSub su w⟩
    exact ⟨_,vy,v⟩)
  exact ⟨z,e.symm ▸ tz⟩

theorem tupleUnique (wo : Omega.leastInductive W.r o) (hn : W.r n o)
    (C : InternalIteration.Coding W.r p k)
    (a : Tuple W.r p k n t x) (b : Tuple W.r p k n t y) : x = y := by
  obtain ⟨gt,c,i,si,⟨gc,fc⟩,vx⟩ := a
  obtain ⟨_,d,l,sl,⟨gd,fd⟩,vy⟩ := b
  have eq := uniquePred F sl si
  subst l
  have all : ∀ j, W.r j n → ∀ u v, graphValue W.r c j u → graphValue W.r d j v → u = v := by
    refine setInduction F ?_ ?_
    · repeat' first | refine dgraph _ _ _ | refine deq _ _ _ | refine dparam _ _
                    | apply D.imp | apply D.all
    intro j ih hj u v vu vv
    obtain ⟨a,b,va,vb,zb,sb⟩ := fc _ hj
    obtain ⟨a',b',va',vb',zb',sb'⟩ := fd _ hj
    obtain rfl := D01_09e1.vals gt.1 va va'
    obtain rfl := D01_09e1.vals gc.1 vu vb
    obtain rfl := D01_09e1.vals gd.1 vv vb'
    have O := omegaOrder W.r F o wo
    rcases (O.2 _ (O.1 _ hn _ hj)).2.2.1 with z|⟨l,_,s⟩
    · exact (zb z).trans (zb' z).symm
    obtain ⟨r,vr,h⟩ := sb l s
    obtain ⟨q,vq,g⟩ := sb' l s
    have lj := (s l).mpr (.inr rfl)
    obtain rfl := ih l lj ((O.2 _ hn).1 _ hj _ lj) _ _ vr vq
    exact (C.2.1 _ _ (gc.2 _ _ vr) (gt.2 _ _ va)).unique h g
  exact all i ((si i).mpr (.inr rfl)) _ _ vx vy
end

section
variable (J : Inclusion W U j)
include J

theorem intoUp (h : Into W.r f n k) : Into U.r (j f) (j n) (j k) := by
  refine ⟨J.graph h.1,?_⟩
  intro i y v
  obtain ⟨i,rfl⟩ := argPre J v
  obtain ⟨y,rfl⟩ := J.valuePreimage v
  exact (J.mem _ _).mpr (h.2 _ _ ((J.gv _ _ _).mp v))

theorem intoDown (h : Into U.r (j f) (j n) (j k)) : Into W.r f n k :=
  ⟨graphDown J h.1,fun i y v => (J.mem _ _).mp (h.2 _ _ ((J.gv _ _ _).mpr v))⟩

theorem tupleUp (h : Tuple W.r p k n t x) : Tuple U.r (j p) (j k) (j n) (j t) (j x) := by
  obtain ⟨ht,c,l,sl,⟨hc,fold⟩,vx⟩ := h
  refine ⟨intoUp J ht,j c,j l,(InternalRecordTests.succ J _ _).mp sl,
    ⟨intoUp J hc,?_⟩,(J.gv _ _ _).mpr vx⟩
  intro i hi
  obtain ⟨i,hi',rfl⟩ := (J.members _ _).mp hi
  obtain ⟨a,b,va,vb,z,s⟩ := fold i hi'
  refine ⟨_,_,(J.gv _ _ _).mpr va,(J.gv _ _ _).mpr vb,
    fun e => congrArg j (z fun y hy => e _ ((J.mem _ _).mpr hy)),?_⟩
  intro q hq
  obtain ⟨d,_,rfl⟩ := (J.members _ _).mp ((hq q).mpr (.inr rfl))
  obtain ⟨y,vy,pa⟩ := s d ((InternalRecordTests.succ J _ _).mpr hq)
  exact ⟨_,(J.gv _ _ _).mpr vy,(pairUp J _ _ _ _).mpr ((pairCode J.ground _ _ _ _).mp pa)⟩

/-- The outer fold graph need not be in the supplier. Build a fold inside
the supplier and use uniqueness in the outer universe to recover its last value. -/
theorem tupleDown (wo : Omega.leastInductive W.r o) (hn : W.r n o)
    (C : Raw.Chart W p k) {y : N} (h : Tuple U.r (j p) (j k) (j n) (j t) y) :
    ∃ x, Tuple W.r p k n t x ∧ j x = y := by
  have ne : ¬ Zero W.r n := by
    obtain ⟨_,_,l,sl,_⟩ := h
    obtain ⟨i,hi,_⟩ := (J.members _ _).mp ((sl l).mpr (.inr rfl))
    exact fun e => e i hi
  obtain ⟨x,hx⟩ := tupleTotal J.ground wo C n hn ne t (intoDown J h.1)
  exact ⟨x,hx,tupleUnique J.outer (InternalRecordTests.omegaUp J wo)
    ((J.mem _ _).mpr hn) (codingUp J C) (tupleUp J hx) h⟩

variable {S : N → Prop} (cover : ∀ x, S x ↔ ∃ i, j i = x)
include cover

theorem substitutionUp (wo : Omega.leastInductive W.r o) (hn : W.r n o) (hm : W.r m o)
    (C : Raw.Chart W p k) (hf : Into W.r f n m)
    (can : CanCopy W p k n m f)
    (u : Unary W k x y (Recode W p k n m f)) :
    Substitution U.r S (j p) (j k) (j n) (j m) (j f) (j x) (j y) := by
  intro t z st ht
  obtain ⟨t,rfl⟩ := (cover _).mp st
  obtain ⟨z,tz,rfl⟩ := tupleDown J wo hm C ht
  have bound {l a b} (h : Tuple W.r p k l a b) : W.r b k := by
    obtain ⟨_,_,_,_,v,w⟩ := h
    exact v.1.2 _ _ w
  have test {s a} (ts : Tuple W.r p k n s a) (cp : Copies W n f t s) :
      U.r (j z) (j y) ↔ U.r (j a) (j x) :=
    (J.mem _ _).trans ((u _ _ (bound tz) (bound ts) ⟨t,s,tz,ts,cp⟩).trans (J.mem _ _).symm)
  constructor
  · intro hy
    obtain ⟨s,a,ts,cp⟩ := can t z tz
    refine ⟨j s,j a,(cover _).mpr ⟨_,rfl⟩,tupleUp J ts,(test ts cp).mp hy,?_⟩
    intro i l b v w
    obtain ⟨i,rfl⟩ := argPre J v
    obtain ⟨l,rfl⟩ := J.valuePreimage v
    obtain ⟨b,rfl⟩ := J.valuePreimage w
    have vf := (J.gv _ _ _).mp v
    exact (J.gv _ _ _).mpr (cp _ _ _ ((hf.1.1.1 i).mpr ⟨_,vf⟩) vf ((J.gv _ _ _).mp w))
  rintro ⟨s,a,ss,ts,ax,cp⟩
  obtain ⟨s,rfl⟩ := (cover _).mp ss
  obtain ⟨a,ta,rfl⟩ := tupleDown J wo hn C ts
  exact (test ta (fun i l b _ v w =>
    (J.gv _ _ _).mp (cp _ _ _ ((J.gv _ _ _).mpr v) ((J.gv _ _ _).mpr w)))).mpr ax

theorem projectionUp (wo : Omega.leastInductive W.r o) (hn : W.r n o)
    (C : Raw.Chart W p k) (hi : W.r i n) (u : Bounded W p k x y (Slot W p k n i)) :
    Projection U.r S (j p) (j k) (j n) (j i) (j x) (j y) := by
  intro t z st ht
  obtain ⟨t,rfl⟩ := (cover _).mp st
  obtain ⟨z,tz,rfl⟩ := tupleDown J wo hn C ht
  obtain ⟨b,vb⟩ := (tz.1.1.1.1 _).mp hi
  have zk : W.r z k := by
    obtain ⟨_,_,_,_,v,w⟩ := tz
    exact v.1.2 _ _ w
  rw [J.mem,u _ _ zk (tz.1.2 _ _ vb) ⟨t,tz,vb⟩]
  constructor
  · rintro ⟨a,ha,w,hw,m⟩
    exact ⟨_,_,_,(J.gv _ _ _).mpr vb,(J.mem _ _).mpr ha,(pairUp J _ _ _ _).mpr hw,
      (J.mem _ _).mpr m⟩
  rintro ⟨b',a,w,v,ha,q,m⟩
  obtain rfl := D01_09e1.vals ht.1.1 ((J.gv _ _ _).mpr vb) v
  obtain ⟨a,ha',rfl⟩ := (J.members _ _).mp ha
  obtain ⟨w,rfl⟩ := pairPre J q
  exact ⟨a,ha',w,(pairUp J _ _ _ _).mp q,(J.mem _ _).mp m⟩
end
section
variable (J : Inclusion W U j) {S : N → Prop} (cover : ∀ x, S x ↔ ∃ i, j i = x)
include J cover

theorem operationsUp {e : Over W} (wo : Omega.leastInductive W.r o)
    (L : Raw.Link W e.B p) (act : Raw.Acts W e.E.image e.E.graph)
    (C : Raw.Charts W e.B.κ e.B.support p) :
    Operations U.r S (j o) (j p) (j e.B.κ) (j e.B.support) (j e.E.graph) := by
  intro X Y v n hn ne
  obtain ⟨x,rfl⟩ := argPre J v
  obtain ⟨y,rfl⟩ := J.valuePreimage v
  obtain ⟨n,no,rfl⟩ := (J.members _ _).mp hn
  have h := (J.gv _ _ _).mp v
  constructor
  · intro m f hm sf into
    obtain ⟨m,mo,rfl⟩ := (J.members _ _).mp hm
    obtain ⟨f,rfl⟩ := (cover _).mp sf
    have hf := intoDown J into
    have nz : ¬ Zero W.r n := by
      intro z
      apply ne
      intro b hb
      obtain ⟨i,hi,_⟩ := (J.members _ _).mp hb
      exact z i hi
    obtain ⟨u,w,q⟩ := reordering J.ground wo L act C mo hf n no (fun _ t => t) nz
    obtain ⟨a,b,g,sa,sb⟩ := unaryEffect L act h q
    exact ⟨_,_,(J.gv _ _ _).mpr g,substitutionUp J cover wo no mo C.2.2.1 hf u sa,
      substitutionUp J cover wo no mo C.2.2.2.1 hf w sb⟩
  intro i hi
  obtain ⟨i,in',rfl⟩ := (J.members _ _).mp hi
  obtain ⟨a,b,g,sa,sb⟩ := boundedEffect L act h (slotsRelated J.ground wo L act n no i in')
  exact ⟨_,_,(J.gv _ _ _).mpr g,projectionUp J cover wo no C.2.2.1 in' sa,
    projectionUp J cover wo no C.2.2.2.1 in' sb⟩

theorem legalUp (Z : SetTheory.models W.r Core.ZFC) (wo : Omega.leastInductive W.r o)
    (e : Over W) (hr : Inacc W e.B.support) (strength : ExactStrength W e e.B.support) :
    Legal U.r S S (j o) (j e.B.κ) (j e.B.support) (j e.E.graph) := by
  have G : Raw.Ground W e.B := ⟨e.ambient,e.ground,e.cut,e.id⟩
  obtain ⟨p,L,C⟩ := Raw.chartLink J.ground G
  obtain ⟨g,act⟩ := Raw.graphActs J.ground G e.E.codes
  have tests := (Raw.tests_iff L act).mpr (FiniteLaws.necessary e.E.laws)
  have im (x) := (cover (j x)).mpr ⟨_,rfl⟩
  exact ⟨im _,im _,im _,im _,(J.mem _ _).mpr C.1,fun _ _ => Iff.rfl,
    inaccessibleUp J cover Z wo hr,_,im p,codingUp J C.2.2.1,codingUp J C.2.2.2.1,
    preservesUp J cover C g tests (operationsUp J cover wo L act C),
    completeUp J cover wo ((Raw.complete_iff J.ground L e.E.codes).mpr e.E.complete),
    missingUp J cover Z L act strength⟩
end

open InternalOddRound LiftData

theorem includedIff {P : Data M} {c a : M} [Nonempty (Carrier W P c a)]
    {V : World (Carrier W P c a)} :
    Included W P c a V ↔ Inclusion V W (⟨Subtype.val,Subtype.val_injective⟩ : Carrier W P c a ↪ M) :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.ground,h.outer,h.members⟩⟩

theorem legal : Expected.legal.{u} := by
  intro M _ W P A _ c a _ U inc D A' hD om _ e _ _ hr strength _ _
  let j : Carrier W P c a ↪ M := ⟨Subtype.val,Subtype.val_injective⟩
  have J : Inclusion U W j := includedIff.mp inc
  have cover (x : M) : InternalIteration.Domain W.r P.ω c a x ↔ ∃ i, j i = x :=
    ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨i,h⟩ => h ▸ i.property⟩
  have t := legalUp J cover (D01_09e1.zfc hD) (D01_09e1.omega hD) e hr strength
  have eq : j D.ω = P.ω := om
  rw [eq] at t
  exact t

end PC2D1.FND06.InternalOddLegality
