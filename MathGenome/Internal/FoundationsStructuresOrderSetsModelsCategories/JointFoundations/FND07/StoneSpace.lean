import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.StoneSpace
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.StoneData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactSubspace
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_03
import Batteries.Tactic.OpenPrivate

universe w
open FirstOrder.Language
open JointFoundations.FND02 (Form L pairEquality existsRange existClause univClause)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Topology
open JointFoundations.FND07.Cube JointFoundations.FND07.Stone
open private memReal extSet graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private makeGraph satExact satEval satAnd satMem from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_01

namespace JointFoundations.SpectrumProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {B z o m j n S h D T Y l r i s c X P C A R f g : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))

private theorem bit (H : modelsZF E) (maps : isMaps E B Y X)
    {x a b : M} (hx : E x X) (v : graphValue E x a b) : E b Y := by
  obtain ⟨p,hp,k⟩ := v
  obtain ⟨d,_,t,ht,w⟩ := ((maps x).mp hx).2 p hp
  exact ((pairEquality E H a b d t p p k w).mp rfl).2.symm ▸ ht

omit [Nonempty M] in
private theorem mapsIn (maps : isMaps E B Y X) {x : M}
    (b : booleanMap E B z o m j n Y l r i s c x) : E x X := by
  refine (maps x).mpr ⟨b.1.1,fun p hp => ?_⟩
  obtain ⟨a,ha,t,k⟩ := b.1.1.2 p hp
  exact ⟨a,ha,t,b.1.2.1 a t ha ⟨p,hp,k⟩,k⟩

open private compExists from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP

private theorem homClosed (H : modelsZF E) (alg : isBooleanAlgebra E B z o m j n)
    (cube : cubeData E B Y X P C)
    (ha : ∀ x, E x A ↔ booleanMap E B z o m j n Y l r i s c x) :
    isClosed E X P A := by
  obtain ⟨U,hu,_⟩ := compExists H X A
  refine ⟨fun x hx => mapsIn cube.1 ((ha x).mp hx),U,(cube.2.1 U).mpr
    ⟨fun x hx => ((hu x).mp hx).1,?_⟩,hu⟩
  intro x hx
  obtain ⟨xx,xa⟩ := (hu x).mp hx
  have gx := ((cube.1 x).mp xx).1
  by_contra fail
  have near (a b d : M) (aa : E a B) (bb : E b B) (dd : E d B) :
      ∃ y, booleanMap E B z o m j n Y l r i s c y ∧
        (∀ t, graphValue E x a t → graphValue E y a t) ∧
        (∀ t, graphValue E x b t → graphValue E y b t) ∧
        (∀ t, graphValue E x d t → graphValue E y d t) := by
    obtain ⟨Z,hz,fz⟩ := finiteEmpty H
    obtain ⟨I,fi,hi⟩ := finiteInsert H fz a
    obtain ⟨J,fj,hj⟩ := finiteInsert H fi b
    obtain ⟨K,fk,hk⟩ := finiteInsert H fj d
    have sub : incl E K B := by
      intro q hq
      rw [hk,hj,hi] at hq
      rcases hq with (((e|rfl)|rfl)|rfl)
      · exact (hz q e).elim
      · exact aa
      · exact bb
      · exact dd
    by_contra bad
    apply fail
    refine ⟨K,sub,fk,fun y hy ag => (hu y).mpr ⟨hy,fun ya => bad ?_⟩⟩
    exact ⟨y,(ha y).mp ya,
      ag a ((hk a).mpr (.inl ((hj a).mpr (.inl ((hi a).mpr (.inr rfl)))))),
      ag b ((hk b).mpr (.inl ((hj b).mpr (.inr rfl)))),ag d ((hk d).mpr (.inr rfl))⟩
  have hz := alg.1.1.1
  have ho := alg.1.1.2.1
  obtain ⟨y,yy,az,ao,_⟩ := near z o z hz ho hz
  have bound (a t : M) (aa : E a B) (v : graphValue E y a t)
      (w : ∀ u, graphValue E x a u → graphValue E y a u) : graphValue E x a t := by
    obtain ⟨u,hu',_⟩ := gx.1.2 a aa
    exact (yy.1.1.1.2 a aa).unique (w u hu') v ▸ hu'
  have binary (p q : M)
      (law : ∀ u, booleanMap E B z o m j n Y l r i s c u → preservesBinary E B p q u) :
      preservesBinary E B p q x := by
    intro a b d u v t aa bb op au bv dt
    obtain ⟨w,hw,ea,eb,ed⟩ := near a b d aa bb ((gx.1.1 d).mpr ⟨t,dt⟩)
    exact law w hw a b d u v t aa bb op (ea u au) (eb v bv) (ed t dt)
  apply xa
  apply (ha x).mpr
  refine ⟨⟨gx,fun _ _ _ v => bit H cube.1 xx v,bound z l hz yy.1.2.2.1 az,
    bound o r ho yy.1.2.2.2.1 ao,binary m i (fun _ w => w.1.2.2.2.2.1),
    binary j s (fun _ w => w.1.2.2.2.2.2)⟩,?_⟩
  intro a b u v aa ab au bv
  obtain ⟨w,hw,ea,eb,_⟩ := near a b a aa ((gx.1.1 b).mpr ⟨v,bv⟩) aa
  exact hw.2 a b u v aa ab (ea u au) (eb v bv)

private theorem transfer (H : modelsZF E) (maps : isMaps E B Y X)
    (two : binaryCarrier E Y l r) {x y a b : M} (xx : E x X) (yy : E y X)
    (e : graphValue E x a r ↔ graphValue E y a r)
    (v : graphValue E x a b) : graphValue E y a b := by
  have aa := (((maps x).mp xx).1.1.1 a).mpr ⟨b,v⟩
  obtain ⟨t,ht,_⟩ := ((maps y).mp yy).1.1.2 a aa
  rcases (two.2 b).mp (bit H maps xx v) with rfl | rfl
  · rcases (two.2 t).mp (bit H maps yy ht) with rfl | rfl
    · exact ht
    · exact (two.1 ((((maps x).mp xx).1.1.2 a aa).unique v (e.mpr ht))).elim
  · exact e.mp v

private theorem graphs (H : modelsZF E) (alg : isBooleanAlgebra E B z o m j n)
    (sp : spectrum E B z o m S) (two : twoBoolean E Y l r i s c)
    (maps : isMaps E B Y X) :
    ∃ A f g, (∀ x, E x A ↔ booleanMap E B z o m j n Y l r i s c x) ∧
      graphOn E f S ∧ graphOn E g A ∧
      (∀ F x, graphValue E f F x ↔ graphValue E g x F) ∧
      ∀ F x, graphValue E f F x → membershipTruthMap E B F l r x ∧
        ∀ a, E a F ↔ graphValue E x a r := by
  obtain ⟨fw,bw⟩ := FND07.ultrafilterCorrespondence E H B z o m j n alg Y l r i s c two
  let rel := fun F x => E x X ∧ ∀ a, E a F ↔ graphValue E x a r
  have uniq (F : M) (hf : E F S) : ∃! x, rel F x := by
    obtain ⟨x,⟨b,_,v⟩,_⟩ := fw F ((sp F).mp hf)
    have xx := mapsIn maps b
    refine ⟨x,⟨xx,v⟩,fun y hy => graphExt H ((maps y).mp hy.1).1 b.1.1 ?_⟩
    intro a t
    have e := (hy.2 a).symm.trans (v a)
    exact ⟨transfer H maps two.1 hy.1 xx e,transfer H maps two.1 xx hy.1 e.symm⟩
  obtain ⟨f,gf,hf⟩ := makeGraph H (k := 2)
    (mem v0 (u2 0) ⊓ exactSet (eval v1 v0 (u3 1)) v1) ![X,r] S rel
    (by intros; simp only [instanceRel,satAnd,satMem,satExact,satEval,Option.elim]; rfl) uniq
  obtain ⟨A,ra,_⟩ := existsRange E H f
  have info (F x : M) (fx : graphValue E f F x) :
      booleanMap E B z o m j n Y l r i s c x ∧ membershipTruthMap E B F l r x ∧
        ∀ a, E a F ↔ graphValue E x a r := by
    have fs := ((hf F x).mp fx).1
    obtain ⟨y,hy,_⟩ := fw F ((sp F).mp fs)
    have e := (gf.1.2 F fs).unique fx ((hf F y).mpr ⟨fs,mapsIn maps hy.1,hy.2.2⟩)
    exact e.symm ▸ hy
  have ha (x : M) : E x A ↔ booleanMap E B z o m j n Y l r i s c x := by
    rw [ra]
    constructor
    · rintro ⟨F,fx⟩
      exact (info F x fx).1
    · intro b
      obtain ⟨F,⟨u,_,v⟩,_⟩ := bw x b
      exact ⟨F,(hf F x).mpr ⟨(sp F).mpr u,mapsIn maps b,v⟩⟩
  have inv (x : M) (hx : E x A) : ∃! F, graphValue E f F x := by
    obtain ⟨F,fx⟩ := (ra x).mp hx
    exact ⟨F,fx,fun G gx => extSet H fun a =>
      ((info G x gx).2.2 a).trans ((info F x fx).2.2 a).symm⟩
  obtain ⟨g,gg,hg⟩ := makeGraph H (k := 1) (eval (u2 0) v0 v1) ![f] A
    (fun x F => graphValue E f F x)
    (by intros; simp only [instanceRel,satEval,Option.elim]; rfl) inv
  refine ⟨A,f,g,ha,gf,gg,fun F x => ?_,fun F x fx => (info F x fx).2⟩
  rw [hg]
  exact ⟨fun v => ⟨(ra x).mpr ⟨F,v⟩,v⟩,And.right⟩

private theorem continuousLocal (H : modelsZF E) (t : isTopology E S T)
    (u : isTopology E A R) (gf : graphOn E f S)
    (ran : ∀ x y, graphValue E f x y → E y A)
    (loc : ∀ V, E V R → ∀ x y, graphValue E f x y → E y V →
      ∃ U, E U T ∧ E x U ∧ ∀ a, E a U → ∀ b, graphValue E f a b → E b V) :
    isContinuous E S T A R f := by
  refine ⟨t,u,gf,ran,fun V hv => ?_⟩
  let _ := interpret E
  obtain ⟨W,w⟩ := cut H S (fun a => ∃ b, E b V ∧ graphValue E f a b)
    (k := 2) (bex (some 0) (eval (u2 1) v1 v0)) ![V,f]
    (by intro x; simp only [satisfies,bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]; rfl)
  obtain ⟨K,k⟩ := cut H T (fun U => incl E U W)
    (k := 1) (subset v0 (some 0)) ![W]
    (by intro x; simp only [satisfies,subset,ball,univClause,Formula.realize_imp,memReal,Option.elim]; rfl)
  obtain ⟨U,hu,un⟩ := t.2.2.2.1 K (fun a ha => ((k a).mp ha).1)
  refine ⟨U,hu,fun x => (un x).trans (Iff.trans ?_ (w x))⟩
  constructor
  · rintro ⟨Z,hz,xz⟩
    exact ((k Z).mp hz).2 x xz
  · intro xw
    obtain ⟨_,y,yv,xy⟩ := (w x).mp xw
    obtain ⟨Z,hz,xz,zv⟩ := loc V hv x y xy yv
    refine ⟨Z,(k Z).mpr ⟨hz,?_⟩,xz⟩
    intro a az
    have ha := t.1 Z hz a az
    obtain ⟨b,ab,_⟩ := gf.1.2 a ha
    exact (w a).mpr ⟨ha,b,zv a az b ab,ab⟩

private theorem finiteTests (H : modelsZF E) (t : isTopology E S T)
    (hat : hats E B S h) (d : isRange E h D)
    (cl : ∀ U, E U D → isClopen E S T U)
    {F K : M} (fs : E F S) (sub : incl E K B) (fin : isFinite E K) :
    ∃ U, E U T ∧ E F U ∧ ∀ G, E G U → ∀ a, E a K → (E a F ↔ E a G) := by
  have single (a : M) (ha : E a B) :
      ∃ V, E V T ∧ E F V ∧ ∀ G, E G V → (E a F ↔ E a G) := by
    obtain ⟨V,av,_⟩ := hat.1.1.2 a ha
    have v := ((hat.2 a V).mp av).2
    obtain ⟨vt,_,W,wt,w⟩ := cl V ((d V).mpr ⟨a,av⟩)
    by_cases e : E a F
    · exact ⟨V,vt,(v F).mpr ⟨fs,e⟩,fun G gv => iff_of_true e (((v G).mp gv).2)⟩
    · refine ⟨W,wt,(w F).mpr ⟨fs,fun fv => e (((v F).mp fv).2)⟩,fun G gw => ?_⟩
      obtain ⟨gs,ng⟩ := (w G).mp gw
      exact iff_of_false e (fun ag => ng ((v G).mpr ⟨gs,ag⟩))
  obtain ⟨ω,hω,N,hn,p,gp,rp⟩ := fin
  let Q := fun k => ∃ U, E U T ∧ E F U ∧ ∀ G, E G U → ∀ q, E q k →
    ∀ a, graphValue E p q a → (E a F ↔ E a G)
  let up5 : Fin 3 → Option (Option (Option (Option (Option (Fin 3))))) :=
    fun a => some (some (some (some (some a))))
  have all : Q N := by
    apply indBy H hω Q (k := 3)
      (bex (some 0) (mem (u2 1) v0 ⊓ ball v0 (ball v2 (univ
        ((eval (up5 2) v1 v0).imp ((mem v0 (up5 1)).iff (mem v0 v2)))))))
      ![T,F,p] _ _ _ N hn
    · let _ := interpret E
      intro k
      simp only [satisfies,Q,bex,ball,existClause,univClause,Formula.realize_inf,
        Formula.realize_imp,Formula.realize_iff,memReal,realEval,Option.elim,up5]
      rfl
    · intro k hk
      exact ⟨S,t.2.2.1,fs,fun _ _ q hq => (hk q hq).elim⟩
    · rintro k b _ next ⟨U,ut,fu,old⟩
      by_cases e : E k N
      · obtain ⟨a,ka,uniq⟩ := gp.1.2 k e
        obtain ⟨V,vt,fv,test⟩ := single a (sub a ((rp a).mpr ⟨k,ka⟩))
        obtain ⟨W,wt,w⟩ := t.2.2.2.2 U ut V vt
        refine ⟨W,wt,(w F).mpr ⟨fu,fv⟩,fun G gw q hq => ?_⟩
        obtain ⟨gu,gv⟩ := (w G).mp gw
        rcases (next q).mp hq with prev|rfl
        · exact old G gu q prev
        · intro x qx
          rw [uniq x qx]
          exact test G gv
      · refine ⟨U,ut,fu,fun G gu q hq => ?_⟩
        rcases (next q).mp hq with prev|rfl
        · exact old G gu q prev
        · exact fun a qa => (e ((gp.1.1 q).mpr ⟨a,qa⟩)).elim
  obtain ⟨U,ut,fu,tests⟩ := all
  refine ⟨U,ut,fu,fun G gu a ha => ?_⟩
  obtain ⟨q,qa⟩ := (rp a).mp ha
  exact tests G gu q ((gp.1.1 q).mpr ⟨a,qa⟩) a qa

private theorem separated (H : modelsZF E) (sp : spectrum E B z o m S)
    (hat : hats E B S h) (d : isRange E h D)
    (t : isTopology E S T) (cl : ∀ U, E U D → isClopen E S T U) :
    isHausdorff E S T := by
  refine ⟨t,fun F fs G gs ne => ?_⟩
  by_contra bad
  apply ne
  apply extSet H
  intro a
  by_cases ha : E a B
  · obtain ⟨U,au,_⟩ := hat.1.1.2 a ha
    have u := ((hat.2 a U).mp au).2
    obtain ⟨ut,_,V,vt,v⟩ := cl U ((d U).mpr ⟨a,au⟩)
    constructor
    · intro af
      by_contra ng
      exact bad ⟨U,ut,(u F).mpr ⟨fs,af⟩,V,vt,
        (v G).mpr ⟨gs,fun gu => ng (((u G).mp gu).2)⟩,
        fun x xu xv => ((v x).mp xv).2 xu⟩
    · intro ag
      by_contra nf
      exact bad ⟨V,vt,(v F).mpr ⟨fs,fun fu => nf (((u F).mp fu).2)⟩,
        U,ut,(u G).mpr ⟨gs,ag⟩,fun x xv => ((v x).mp xv).2⟩
  · exact iff_of_false (fun af => ha (((sp F).mp fs).1.1.1 a af))
      (fun ag => ha (((sp G).mp gs).1.1.1 a ag))

private theorem compactOnto (H : modelsZF E) (ca : isCompact E A R)
    (cg : isContinuous E A R S T g) (onto : isRange E g S) : isCompact E S T := by
  have t := cg.2.1
  apply (FND07.compactImage E H A R S T g ca cg).2 S T onto
  refine ⟨t,fun _ h => h,fun V => ⟨fun vt => ⟨V,vt,fun x =>
    ⟨fun xv => ⟨t.1 V vt x xv,xv⟩,And.right⟩⟩,?_⟩⟩
  rintro ⟨U,ut,k⟩
  have e : V = U := extSet H fun x => (k x).trans
    ⟨And.right,fun xu => ⟨t.1 U ut x xu,xu⟩⟩
  exact e.symm ▸ ut

open private traceExists from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactSubspace

private theorem identify (H : modelsZF E) (bp : booleanPrimeIdealPrinciple E)
    (alg : isBooleanAlgebra E B z o m j n)
    (sp : spectrum E B z o m S) (hat : hats E B S h) (d : isRange E h D)
    (base : isBasis E S T D) (cl : ∀ U, E U D → isClopen E S T U)
    (two : twoBoolean E Y l r i s c) :
    isCompact E S T ∧
    ∃ X P C A R f g, cubeData E B Y X P C ∧ isCompact E X P ∧
      (∀ x, E x A ↔ booleanMap E B z o m j n Y l r i s c x) ∧
      isClosed E X P A ∧ isSubspace E X P A R ∧
      isContinuous E S T A R f ∧ isContinuous E A R S T g ∧
      (∀ F x, graphValue E f F x ↔ graphValue E g x F) ∧
      ∀ F x, graphValue E f F x → membershipTruthMap E B F l r x ∧
        ∀ a, E a F ↔ graphValue E x a r := by
  obtain ⟨X,P,C,cube,compact⟩ := FND07.binaryCubeCompact E H bp B Y l r two.1
  obtain ⟨A,f,g,ha,gf,gg,inv,info⟩ := graphs H alg sp two cube.1
  have closed := homClosed H alg cube ha
  obtain ⟨R,tr,_⟩ := (FND07.traceTopology E H X P A compact.1 closed.1).1
  have top := subspaceTopology H tr
  have ran (F x : M) (fx : graphValue E f F x) : E x A :=
    (gg.1.1 x).mpr ⟨F,(inv F x).mp fx⟩
  have onto : isRange E g S := by
    intro F
    rw [gf.1.1]
    exact exists_congr fun x => inv F x
  have cg : isContinuous E A R S T g := by
    apply continuousLocal H top base.1 gg (fun x F xf => (onto F).mpr ⟨x,xf⟩)
    intro V vt x F xf fv
    obtain ⟨U,ud,fu,uv⟩ := base.2.2 V vt F fv
    obtain ⟨a,au⟩ := (d U).mp ud
    obtain ⟨ab,u⟩ := (hat.2 a U).mp au
    obtain ⟨W,w⟩ := cut H X (fun y => graphValue E y a r)
      (k := 2) (eval v0 (some 0) (some 1)) ![a,r]
      (by intro y; simp only [satEval,Option.elim]; rfl)
    have wp : E W P := by
      apply (cube.2.1 W).mpr
      refine ⟨fun y yw => ((w y).mp yw).1,fun y yw => ?_⟩
      obtain ⟨Z,hz,fz⟩ := finiteEmpty H
      obtain ⟨K,fk,k⟩ := finiteInsert H fz a
      refine ⟨K,?_,fk,fun t tx ag => (w t).mpr
        ⟨tx,ag a ((k a).mpr (.inr rfl)) r (((w y).mp yw).2)⟩⟩
      intro q hq
      rcases (k q).mp hq with qz|rfl
      · exact (hz q qz).elim
      · exact ab
    obtain ⟨Z,k⟩ := traceExists H A W
    have fx := (inv F x).mpr xf
    have xa := ran F x fx
    refine ⟨Z,(tr.2.2 Z).mpr ⟨W,wp,k⟩,(k x).mpr ⟨xa,(w x).mpr
      ⟨closed.1 x xa,((info F x fx).2 a).mp (((u F).mp fu).2)⟩⟩,?_⟩
    intro y yz G yg
    exact uv G ((u G).mpr ⟨(onto G).mpr ⟨y,yg⟩,
      ((info G y ((inv G y).mpr yg)).2 a).mpr (((w y).mp (((k y).mp yz).2)).2)⟩)
  have cf : isContinuous E S T A R f := by
    apply continuousLocal H base.1 top gf ran
    intro V vr F x fx xv
    obtain ⟨W,wp,k⟩ := (tr.2.2 V).mp vr
    obtain ⟨K,kb,fk,nh⟩ := ((cube.2.1 W).mp wp).2 x (((k x).mp xv).2)
    obtain ⟨U,ut,fu,test⟩ := finiteTests H base.1 hat d cl
      ((gf.1.1 F).mpr ⟨x,fx⟩) kb fk
    refine ⟨U,ut,fu,fun G gu y gy => (k y).mpr ⟨ran G y gy,?_⟩⟩
    have yy := closed.1 y (ran G y gy)
    apply nh y yy
    intro a ak b
    exact transfer H cube.1 two.1 (closed.1 x (ran F x fx)) yy
      (((info F x fx).2 a).symm.trans ((test G gu a ak).trans ((info G y gy).2 a)))
  have ca := FND07.compactClosed E H X P A R compact closed tr
  exact ⟨compactOnto H ca cg onto,X,P,C,A,R,f,g,cube,compact,ha,closed,tr,cf,cg,inv,info⟩

theorem _root_.JointFoundations.FND07.spectrumStone :
    Specs.JointFoundations.FND07.spectrumStone_type.{w} := by
  intro M _ E H bp B z o m j n alg S h D T sp hat d un
  obtain ⟨_,_,_,_,T',un',base,cl⟩ :=
    FND07.basisTopology E H B z o m j n alg S h D sp hat d
  have e : T' = T := extSet H fun U => (un' U).trans (un U).symm
  subst T'
  obtain ⟨Y,l,r,i,s,c,two⟩ := FND07.existsTwoBoolean E H
  exact ⟨⟨(identify H bp alg sp hat d base cl two).1,
    separated H sp hat d base.1 cl,D,base,cl⟩,base,cl,
    fun _ _ _ _ _ _ t => (identify H bp alg sp hat d base cl t).2⟩

end JointFoundations.SpectrumProof
