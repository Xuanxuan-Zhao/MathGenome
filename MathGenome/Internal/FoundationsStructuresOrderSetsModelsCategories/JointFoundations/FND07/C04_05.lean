import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C04_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.StoneRecovery
import Batteries.Tactic.OpenPrivate

universe w
open FirstOrder.Language
open JointFoundations.FND02 (existClause)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Topology JointFoundations.FND07.Stone
namespace JointFoundations.Duality
open private FND02.extSet FND02.graphExt FND02.memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private FND07.evalReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SetTopology
open private BooleanProof.makeGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_01
open private StoneProof.output from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.StoneData
open private Recovery.continuousOfLocal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.StoneRecovery
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {X Y f D p U V x y : M}

theorem pullExists (H : modelsZF E) (X f D : M) : ∃ p, pull E X f D p := by
  let _ := interpret E
  unfold pull
  apply BooleanProof.makeGraph H (k := 2)
    (Syntax.preimageF (some (some 0)) (some (some 1)) (some none) none) ![X,f]
  · intro V U
    exact FND07.preimageSemantics E _ _ _ _ _
  · intro V _
    have a := FND02.exactSubset E H (n := 2)
      (bex (some 0) (eval (some (some 1)) (some none) none)) ![V,f] X
    simp only [satisfies,bex,existClause,Formula.realize_inf,FND02.memReal,FND07.evalReal,Option.elim] at a
    exact a

omit [Nonempty M] in
private theorem atValue (g : graphOn E f X) (a : graphValue E f x y)
    (b : preimage E X f V U) : E x U ↔ E y V := by
  have hx := (g.1.1 x).mpr ⟨y,a⟩
  rw [b]
  constructor
  · rintro ⟨_,z,hz,c⟩
    exact (g.1.2 x hx).unique c a ▸ hz
  · exact fun h => ⟨hx,y,h,a⟩

omit [Nonempty M] in
private theorem same (g : graphOn E f X)
    (s : incl E U X) (h : ∀ x y, graphValue E f x y → (E x U ↔ E y V)) :
    preimage E X f V U := by
  intro x
  constructor
  · intro hx
    obtain ⟨y,a⟩ := (g.1.1 x).mp (s x hx)
    exact ⟨s x hx,y,(h x y a).mp hx,a⟩
  · rintro ⟨_,y,b,a⟩
    exact (h x y a).mpr b

theorem pullLaws (H : modelsZF E) : laws E := by
  refine ⟨?_,?_,?_⟩
  · intro X f D p q a b
    exact FND02.graphExt H a.1 b.1 fun x y => (a.2 x y).trans (b.2 x y).symm
  · intro X f D p sub idf a U V
    rw [a.2]
    constructor
    · rintro ⟨hu,b⟩
      refine ⟨hu,FND02.extSet H fun x => ?_⟩
      rw [b]
      constructor
      · exact fun hx => ⟨sub U hu x hx,x,hx,(idf x x).mpr ⟨sub U hu x hx,rfl⟩⟩
      · rintro ⟨_,y,hy,g⟩
        exact ((idf x y).mp g).2.symm ▸ hy
    · rintro ⟨hu,rfl⟩
      refine ⟨hu,fun x => ?_⟩
      constructor
      · exact fun hx => ⟨sub U hu x hx,x,hx,(idf x x).mpr ⟨sub U hu x hx,rfl⟩⟩
      · rintro ⟨_,y,hy,g⟩
        exact ((idf x y).mp g).2.symm ▸ hy
  · intro X Y f g h A D p q r maps comp a b into c
    have cv (x z : M) : graphValue E h x z ↔ ∃ y, graphValue E f x y ∧ graphValue E g y z := by
      constructor
      · rintro ⟨t,ht,k⟩
        obtain ⟨u,y,v,fy,gy,l⟩ := (comp t).mp ht
        obtain ⟨rfl,rfl⟩ := (FND02.pairEquality E H _ _ _ _ _ _ k l).mp rfl
        exact ⟨y,fy,gy⟩
      · rintro ⟨y,fy,gy⟩
        obtain ⟨t,k,_⟩ := FND02.pairExists E H x z
        exact ⟨t,(comp t).mpr ⟨x,y,z,fy,gy,k⟩,k⟩
    have step (V U W : M) (d : graphValue E q V U) (e : graphValue E p U W) :
        graphValue E r V W := by
      obtain ⟨hv,i⟩ := (b.2 V U).mp d
      have j := ((a.2 U W).mp e).2
      refine (c.2 V W).mpr ⟨hv,fun x => ?_⟩
      rw [j]
      constructor
      · rintro ⟨hx,y,hy,fy⟩
        obtain ⟨_,z,hz,gy⟩ := (i y).mp hy
        exact ⟨hx,z,hz,(cv x z).mpr ⟨y,fy,gy⟩⟩
      · rintro ⟨hx,z,hz,k⟩
        obtain ⟨y,fy,gy⟩ := (cv x z).mp k
        exact ⟨hx,y,(i y).mpr ⟨maps x y fy,z,hz,gy⟩,fy⟩
    intro t
    constructor
    · intro ht
      obtain ⟨V,hv,W,k⟩ := c.1.2 t ht
      obtain ⟨U,d⟩ := (b.1.1.1 V).mp hv
      obtain ⟨Z,e⟩ := (a.1.1.1 U).mp (into V U d)
      have eq := (c.1.1.2 V hv).unique (step V U Z d e) (show graphValue E r V W from ⟨t,ht,k⟩)
      exact ⟨V,U,W,d,eq ▸ e,k⟩
    · rintro ⟨V,U,W,d,e,k⟩
      obtain ⟨s,hs,l⟩ := step V U W d e
      exact (FND02.pairEquality E H _ _ _ _ _ _ l k).mpr ⟨rfl,rfl⟩ ▸ hs

theorem spectrumPull (H : modelsZF E) : spectrumAction E := by
  intro B z o m j n C l t i s c f ab ac hom S h D T P k A R bs bc
  obtain ⟨p,a⟩ := pullExists H B f P
  have g := hom.1.1
  have maps (F G : M) (d : graphValue E p F G) : E G S := by
    obtain ⟨hf,r⟩ := (a.2 F G).mp d
    have u := (bc.1 F).mp hf
    have sub : boolSubset E G B := fun x hx => ((r x).mp hx).1
    have proper : properBoolFilter E B z o m G := by
      refine ⟨⟨sub,(atValue g hom.1.2.2.2.1 r).mpr u.1.1.2.1,?_,?_⟩,?_⟩
      · intro x y hx hy le
        obtain ⟨v,xv⟩ := (g.1.1 x).mp (sub x hx)
        obtain ⟨w,yw⟩ := (g.1.1 y).mp hy
        exact (atValue g yw r).mpr (u.1.1.2.2.1 v w ((atValue g xv r).mp hx)
          (hom.1.2.1 y w hy yw) (hom.1.2.2.2.2.1 x y x v w v (sub x hx) hy le xv yw xv))
      · intro x y b hx hy meet
        have xb := sub x hx
        have yb := sub y hy
        obtain ⟨v,xv⟩ := (g.1.1 x).mp xb
        obtain ⟨w,yw⟩ := (g.1.1 y).mp yb
        obtain ⟨q,bq⟩ := (g.1.1 b).mp (StoneProof.output ab.1.1.2.2.1 xb yb meet)
        exact (atValue g bq r).mpr (u.1.1.2.2.2 v w q ((atValue g xv r).mp hx)
          ((atValue g yw r).mp hy) (hom.1.2.2.2.2.1 x y b v w q xb yb meet xv yw bq))
      · exact fun hz => u.1.2 ((atValue g hom.1.2.2.1 r).mp hz)
    apply (bs.1 G).mpr
    apply (FND07.ultrafilterTests E H B z o m j n ab G proper).2.1.mpr
    intro x y hx neg
    obtain ⟨v,xv⟩ := (g.1.1 x).mp hx
    obtain ⟨w,yw⟩ := (g.1.1 y).mp (ab.2.2 x y hx neg).1
    rw [atValue g yw r,atValue g xv r]
    exact (FND07.ultrafilterTests E H C l t i s c ac F u.1).2.1.mp u v w
      (hom.1.2.1 x v hx xv) (hom.2 x y v w hx neg xv yw)
  have nat (x y U V : M) (xy : graphValue E f x y) (xu : graphValue E h x U)
      (yv : graphValue E k y V) : preimage E P p U V := by
    have hu := ((bs.2.1.2 x U).mp xu).2
    have hv := ((bc.2.1.2 y V).mp yv).2
    apply same a.1 (fun F hf => ((hv F).mp hf).1)
    intro F G fg
    rw [hv,hu,and_iff_right ((a.2 F G).mp fg).1,and_iff_right (maps F G fg)]
    exact (atValue g xy ((a.2 F G).mp fg).2).symm
  refine ⟨p,a,Recovery.continuousOfLocal H bc.2.2.2.1 bs.2.2.2.1 a.1 maps ?_,nat⟩
  intro W hw F G fg gw
  obtain ⟨U,ud,gu,sub⟩ := bs.2.2.2.2.2 W hw G gw
  obtain ⟨x,xu⟩ := (bs.2.2.1 U).mp ud
  have hx := ((bs.2.1.2 x U).mp xu).1
  obtain ⟨y,xy⟩ := (g.1.1 x).mp hx
  obtain ⟨V,yv⟩ := (bc.2.1.1.1.1 y).mp (hom.1.2.1 x y hx xy)
  have r := nat x y U V xy xu yv
  refine ⟨V,bc.2.2.2.2.1 V ((bc.2.2.1 V).mpr ⟨y,yv⟩),(atValue a.1 fg r).mpr gu,?_⟩
  intro L hl
  obtain ⟨_,K,hk,lk⟩ := (r L).mp hl
  exact ⟨K,sub K hk,lk⟩

theorem clopenPull (H : modelsZF E) : clopenAction E := by
  intro X T Y R u cont B z m j n C l i s c ab ac
  obtain ⟨p,a⟩ := pullExists H X u C
  obtain ⟨_,_,g,into,op⟩ := cont
  have val {V U x y : M} (vu : graphValue E p V U) (xy : graphValue E u x y) :
      E x U ↔ E y V := atValue g xy ((a.2 V U).mp vu).2
  have sub {V U : M} (vu : graphValue E p V U) : incl E U X :=
    fun x hx => ((((a.2 V U).mp vu).2 x).mp hx).1
  have neg {V U W Z : M} (vu : graphValue E p V U) (wz : preimage E X u W Z)
      (vw : complement E Y V W) : complement E X U Z := by
    intro x
    by_cases hx : E x X
    · obtain ⟨y,xy⟩ := (g.1.1 x).mp hx
      rw [atValue g xy wz,val vu xy,vw,and_iff_right hx,and_iff_right (into x y xy)]
    · rw [wz]
      simp only [hx,false_and]
  have maps (V U : M) (hv : E V C) (vu : graphValue E p V U) : E U B := by
    obtain ⟨h,_,W,w,vw⟩ := (ac.1 V).mp hv
    obtain ⟨L,hl,b⟩ := op V h
    obtain ⟨Z,hz,d⟩ := op W w
    have eq : L = U := FND02.extSet H fun x => (b x).trans ((((a.2 V U).mp vu).2 x).symm)
    exact (ab.1 U).mpr ⟨eq ▸ hl,sub vu,Z,hz,neg vu d vw⟩
  refine ⟨p,a,⟨⟨a.1,maps,?_,?_,?_,?_⟩,?_⟩,?_⟩
  · apply (a.2 l z).mpr
    refine ⟨ac.2.2.1.1.1.1, same g (fun x h => (ab.2.1 x h).elim) ?_⟩
    exact fun x y _ => iff_of_false (ab.2.1 x) (ac.2.1 y)
  · apply (a.2 Y X).mpr
    exact ⟨ac.2.2.1.1.1.2.1,same g (fun _ h => h) fun x y xy =>
      iff_of_true ((g.1.1 x).mpr ⟨y,xy⟩) (into x y xy)⟩
  · intro V W L U Z K hv hw meet vu wz lk
    apply (ab.2.2.2.1 U Z K (maps V U hv vu) (maps W Z hw wz)).mpr
    intro x
    by_cases hx : E x X
    · obtain ⟨y,xy⟩ := (g.1.1 x).mp hx
      rw [val lk xy,val vu xy,val wz xy]
      exact (ac.2.2.2.1 V W L hv hw).mp meet y
    · exact iff_of_false (fun h => hx (sub lk x h)) fun h => hx (sub vu x h.1)
  · intro V W L U Z K hv hw join vu wz lk
    apply (ab.2.2.2.2.1 U Z K (maps V U hv vu) (maps W Z hw wz)).mpr
    intro x
    by_cases hx : E x X
    · obtain ⟨y,xy⟩ := (g.1.1 x).mp hx
      rw [val lk xy,val vu xy,val wz xy]
      exact (ac.2.2.2.2.1 V W L hv hw).mp join y
    · exact iff_of_false (fun h => hx (sub lk x h)) fun h => hx (h.elim (sub vu x) (sub wz x))
  · intro V W U Z hv vw vu wz
    exact (ab.2.2.2.2.2 U Z (maps V U hv vu)).mpr
      (neg vu ((a.2 W Z).mp wz).2 ((ac.2.2.2.2.2 V W hv).mp vw))
  · intro e d S q ev dv sp b x y F G xy xf yg
    obtain ⟨e',ev',ultra⟩ := FND07.evaluationExists E H X T B z m j n ab
    have h := (ev.2 x F).mp xf
    apply (b.2 F G).mpr
    refine ⟨(sp F).mpr (ultra x F ((ev'.2 x F).mpr h)),?_⟩
    apply same a.1 (fun V hv => ((((dv.2 y G).mp yg).2 V).mp hv).1)
    intro V U vu
    have hv := ((a.2 V U).mp vu).1
    rw [((dv.2 y G).mp yg).2,h.2,val vu xy,and_iff_right hv,and_iff_right (maps V U hv vu)]

theorem recover (H : modelsZF E) : recovery E := by
  intro X T t
  obtain ⟨B,z,m,j,n,b⟩ := FND07.clopenExists E H X T t.1.1
  obtain ⟨S,h,D,sp,hat,ran⟩ := FND07.spectrumExists E H B z X m
  obtain ⟨_,_,_,_,R,_,basis,_⟩ :=
    FND07.basisTopology E H B z X m j n b.2.2.1 S h D sp hat ran
  obtain ⟨e,ev,_⟩ := FND07.evaluationExists E H X T B z m j n b
  obtain ⟨ce,⟨g,cg,inv⟩,_⟩ :=
    FND07.stoneRecovery E H X T t B z m j n b S h D R e sp hat ran basis ev
  exact ⟨B,z,m,j,n,S,h,D,R,e,g,b,⟨sp,hat,ran,basis⟩,ev,ce,cg,inv⟩

/-- Build the inverse as an internal graph and reflect operations by uniqueness. -/
private theorem inverseMap (H : modelsZF E) {B z o m j n C l t i s c h : M}
    (ab : isBooleanAlgebra E B z o m j n) (ac : isBooleanAlgebra E C l t i s c)
    (hom : booleanMap E B z o m j n C l t i s c h)
    (inj : ∀ a b U, E a B → E b B → graphValue E h a U → graphValue E h b U → a = b)
    (sur : ∀ U, E U C → ∃ a, E a B ∧ graphValue E h a U) :
    ∃ k, booleanMap E C l t i s c B z o m j n k ∧
      ∀ U a, graphValue E k U a ↔ graphValue E h a U := by
  have g := hom.1.1
  have dom {a U : M} (d : graphValue E h a U) := (g.1.1 a).mpr ⟨U,d⟩
  obtain ⟨k,kfun,rel⟩ := BooleanProof.makeGraph H (k := 1)
    (eval (some (some 0)) none (some none)) ![h] C
    (fun U a => graphValue E h a U) (by
      intro U a
      simp only [instanceRel,satisfies,FND07.evalReal,Option.elim]
      rfl) (by
      intro U hu
      obtain ⟨a,ha,d⟩ := sur U hu
      exact ⟨a,d,fun b e => inj b a U (dom e) ha e d⟩)
  have inv (U a : M) : graphValue E k U a ↔ graphValue E h a U := by
    rw [rel]
    exact ⟨And.right,fun d => ⟨hom.1.2.1 a U (dom d) d,d⟩⟩
  have rev {U a : M} (d : graphValue E k U a) := (inv U a).mp d
  have bin {r r' : M} (b : boolBinaryOp E B r) (d : boolBinaryOp E C r')
      (pres : preservesBinary E B r r' h) : preservesBinary E C r' r k := by
    intro U V W a b' w hu hv op ua vb ww
    have ha := dom (rev ua)
    have hb := dom (rev vb)
    obtain ⟨v,hv'⟩ := BooleanProof.binary H b ⟨a,ha⟩ ⟨b',hb⟩
    obtain ⟨L,vl⟩ := (g.1.1 v.val).mp v.property
    have out := pres a b' v.val U V L ha hb ((hv' _).mpr rfl) (rev ua) (rev vb) vl
    obtain ⟨u,e⟩ := BooleanProof.binary H d ⟨U,hu⟩ ⟨V,hv⟩
    have eq : L = W := ((e L).mp out).trans ((e W).mp op).symm
    subst L
    exact (hv' w).mpr (inj w v.val W (dom (rev ww)) v.property (rev ww) vl)
  refine ⟨k,⟨⟨kfun,fun _ _ _ d => dom (rev d),(inv _ _).mpr hom.1.2.2.1,
    (inv _ _).mpr hom.1.2.2.2.1,bin ab.1.1.2.2.1 ac.1.1.2.2.1 hom.1.2.2.2.2.1,
    bin ab.1.1.2.2.2.1 ac.1.1.2.2.2.1 hom.1.2.2.2.2.2⟩,?_⟩,inv⟩
  intro U V a b hu neg ua vb
  have ha := dom (rev ua)
  obtain ⟨v,av⟩ := (ab.2.1.1.1 a).mp ha
  have hv := (ab.2.2 a v ha av).1
  obtain ⟨L,vl⟩ := (g.1.1 v).mp hv
  have eq := (ac.2.1.1.2 U hu).unique (hom.2 a v U L ha av (rev ua) vl) neg
  subst L
  exact (inj v b V hv (dom (rev vb)) vl (rev vb)) ▸ av

theorem _root_.JointFoundations.FND07.stoneDuality :
    Specs.JointFoundations.FND07.stoneDuality_type.{w} := by
  intro M _ E H
  refine ⟨recover H,spectrumPull H,clopenPull H,pullLaws H,fun bp =>
    ⟨?_,recover H,spectrumPull H,clopenPull H,pullLaws H⟩⟩
  intro B z o m j n ab
  obtain ⟨S,h,D,T,C,e,i,s,c,sp,hat,ran,_,st,basis,_,ca,hom,inj,sur,_⟩ :=
    FND07.stoneRepresentation E H bp B z o m j n ab
  exact ⟨S,h,D,T,C,e,i,s,c,⟨sp,hat,ran,basis⟩,st,ca,hom,inj,sur,
    inverseMap H ab ca.2.2.1 hom inj sur⟩

end JointFoundations.Duality
