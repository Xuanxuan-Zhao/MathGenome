import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SupercompactForward
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureEmbedding
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
namespace Super
open Core Core.ClassRec Core.Los
open private extSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

local macro "definable" : tactic =>
  `(tactic| (repeat' first | apply DP.both | apply DP.iffD | apply DP.notD | apply DP.impD | apply DP.orD | apply exD | apply allD | apply onD | apply valD | apply memD | apply eqD | apply constD | apply atD | apply varD))

variable {V : Type w} [Nonempty V] {E : V → V → Prop}
  {k l P U : V} {R S T F : V → V → Prop} {D : V → Prop} {M : Set V} {j : V → M}
  {f A z : V}

theorem seed (H : modelsZF E) (fine : Core.fineUltrafilter E k l P U)
    (norm : Core.normalOnPositiveSets E U)
    (laws : Scott.laws E P U R S T) (dom : ∀ x, D x ↔ ∃ g, S g x)
    (iso : Collapse.iso E D T M F)
    (c : ∀ x, UP.ConstantImage E P S F x (j x).val)
    (hf : graphOn E f P) (idv : ∀ i, E i P → graphValue E f i i)
    (sf : S f A) (fz : F A z) :
    E z (j P).val ∧ ∀ y, E y z ↔ ∃ a, E a l ∧ y = (j a).val := by
  have rel := iso.2.2.2.2.2
  have tests := laws.2.2.2.2.1
  have u := fine.2.1
  constructor
  · obtain ⟨g,B,_,cg,sg,fb⟩ := c P
    exact (rel _ _ _ _ fz fb).mp ((tests _ _ _ _ sf sg).2.mpr
      ⟨P,u.1.1.2.1,fun i => ⟨fun h => ⟨h,i,P,idv i h,cg i h,h⟩,And.left⟩⟩)
  intro y
  constructor
  · intro hy
    obtain ⟨B,fb⟩ := (iso.2.2.2.1 y).mp (iso.1 z ((iso.2.2.2.1 z).mpr ⟨_,fz⟩) y hy)
    obtain ⟨g,sg⟩ := (dom B).mp (iso.2.1 _ _ fb)
    have hg := ((laws.1 _ _).mp sg).1
    obtain ⟨b,hb,t⟩ := (tests _ _ _ _ sg sf).2.mp ((rel _ _ _ _ fb fz).mpr hy)
    have sel (i) (hi : E i b) : E (atG E g i) i := by
      obtain ⟨ip,x,w,v,r,m⟩ := (t i).mp hi
      rw [readEq hg v, (hf.1.2 i ip).unique (idv i ip) r]
      exact m
    obtain ⟨hh,vh⟩ := tabSpec H b (fun i => atG E g i) (atD (constD _) (varD _))
    obtain ⟨a,d,hd,r⟩ := norm b hb _ hh (by
      intro i w hi v
      rw [← readEq hh v,vh i hi]
      exact sel i hi)
    obtain ⟨i,hi⟩ := u.1.2 d hd
    obtain ⟨ib,iv⟩ := (r i).mp hi
    have al := ((fine.1 i).mp ((t i).mp ib).1).1 _ (sel i ib)
    have va : atG E g i = a := (vh i ib).symm.trans (readEq hh iv)
    rw [va] at al
    obtain ⟨q,C,hq,cq,sq,fc⟩ := c a
    have eq : B = C := by
      apply (tests _ _ _ _ sg sq).1.mpr
      obtain ⟨e,he⟩ := sep H P (fun i => atG E g i = a) (by unfold Unary; definable)
      refine (JointFoundations.FND02.Los.testCongr ?_).mp
        ((JointFoundations.FND02.Los.testIff u ⟨e,he⟩).mpr ⟨d,hd,?_⟩)
      · intro i hi
        exact ⟨fun v => ⟨a,v ▸ readG hg hi,cq i hi⟩,by
          rintro ⟨x,v,w⟩
          exact (readEq hg v).trans ((hq.1.2 i hi).unique w (cq i hi))⟩
      · intro i hi
        obtain ⟨ib,iv⟩ := (r i).mp hi
        exact (vh i ib).symm.trans (readEq hh iv)
    subst C
    exact ⟨a,al,(iso.2.2.1 B (iso.2.1 _ _ fb)).unique fb fc⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨g,B,hg,cg,sg,fb⟩ := c a
    obtain ⟨b,hb,r⟩ := fine.2.2 a ha
    apply (rel _ _ _ _ fb fz).mp
    apply (tests _ _ _ _ sg sf).2.mpr
    refine ⟨b,hb,fun i => (r i).trans (and_congr_right fun hi => ?_)⟩
    constructor
    · exact fun m => ⟨a,i,cg i hi,idv i hi,m⟩
    · rintro ⟨x,y,v,w,m⟩
      rwa [(hg.1.2 i hi).unique v (cg i hi),(hf.1.2 i hi).unique w (idv i hi)] at m

abbrev subE (E : V → V → Prop) (M : Set V) (x y : M) := E x.val y.val

omit [Nonempty V] in
theorem liftPair (tr : Core.transitiveTarget E M) {x y t : M}
    (h : kuratowski (subE E M) x y t) : kuratowski E x.val y.val t.val := by
  have lift {a b c : M} (p : twoSet (subE E M) a b c) : twoSet E a.val b.val c.val := by
    intro i
    constructor
    · intro m
      exact ((p ⟨i,tr m c.property⟩).mp m).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (p a).mpr (.inl rfl)
      · exact (p b).mpr (.inr rfl)
  obtain ⟨s,hs,p,hp,ht⟩ := h
  exact ⟨_,lift hs,_,lift hp,lift ht⟩

omit [Nonempty V] in
theorem liftVal (tr : Core.transitiveTarget E M) {g x y : M}
    (h : graphValue (subE E M) g x y) : graphValue E g.val x.val y.val := by
  obtain ⟨p,hp,r⟩ := h
  exact ⟨_,hp,liftPair tr r⟩

theorem liftGraph (H : modelsZF E) (tr : Core.transitiveTarget E M) {g a : M}
    (h : graphOn (subE E M) g a) : graphOn E g.val a.val := by
  have inv (x y) (v : graphValue E g.val x y) :
      ∃ i b : M, graphValue (subE E M) g i b ∧ x = i.val ∧ y = b.val := by
    obtain ⟨p,hp,r⟩ := v
    obtain ⟨i,_,b,t⟩ := h.2 ⟨p,tr hp g.property⟩ hp
    exact ⟨i,b,⟨_,hp,t⟩,(pairEquality E H _ _ _ _ _ _ r (liftPair tr t)).mp rfl⟩
  have total (x) (hx : E x a.val) : ∃! y, graphValue E g.val x y := by
    let i : M := ⟨x,tr hx a.property⟩
    obtain ⟨b,v,u⟩ := h.1.2 i hx
    refine ⟨_,liftVal tr v,fun y w => ?_⟩
    obtain ⟨j,c,t,e,rfl⟩ := inv _ _ w
    have ij : i = j := Subtype.ext e
    subst j
    exact congrArg Subtype.val (u c t)
  refine ⟨⟨fun x => ⟨fun hx => (total x hx).exists,?_⟩,total⟩,?_⟩
  · rintro ⟨y,v⟩
    obtain ⟨i,b,t,rfl,_⟩ := inv _ _ v
    exact (h.1.1 i).mpr ⟨b,t⟩
  · intro p hp
    obtain ⟨i,m,b,t⟩ := h.2 ⟨p,tr hp g.property⟩ hp
    exact ⟨_,m,_,liftPair tr t⟩

theorem targetZFC [Nonempty M] (e : Core.classEmbedding E M j)
    (Z : ∀ σ ∈ Core.ZFC, Core.satisfies E σ default) :
    ∀ σ ∈ Core.ZFC, Core.satisfies (subE E M) σ default := by
  intro σ h
  let _ := interpret E
  let _ := interpret (subE E M)
  have f := e.2.2 (Formula.relabel (Empty.elim : Empty → Fin 0) σ) Fin.elim0
  change Core.satisfies E _ _ ↔ Core.satisfies (subE E M) _ _ at f
  simp only [Core.satisfies,Formula.realize_relabel] at f
  have a := Z σ h
  unfold Core.satisfies at a ⊢
  convert f.mp (by convert a using 1) using 1

theorem orderGraph (H : modelsZF E) (z : V)
    (total : ∀ x, E x z → ∀ y, E y z → x = y ∨ E x y ∨ E y x)
    (tr : ∀ x, E x z → ∀ y, E y z → ∀ t, E t z → E x y → E y t → E x t) :
    ∃ B g, isOrdSet E B ∧ graphOn E g z ∧
      Collapse.iso E (fun x => E x z) E (fun x => E x B) (graphValue E g) := by
  obtain ⟨r,_,hr⟩ := relationOf H z z E (Core.mem (some none) none) Fin.elim0
    (fun _ _ => Iff.rfl)
  have wf : Recursion.minimalProperty E z r := by
    intro b _ ne
    obtain ⟨x,hx,m⟩ := UP.minimal H b ne
    exact ⟨x,hx,fun y hy v => m y ((hr y x).mp v).2.2 hy⟩
  obtain ⟨B,g,o,⟨hg,h⟩,_⟩ := ordinalOrderType E H z r wf
    (fun x _ v => noSelf H x ((hr _ _).mp v).2.2)
    (fun x hx y hy => by rw [hr,hr]; simpa [hx,hy] using total x hx y hy)
    (fun x hx y hy t ht a b => (hr _ _).mpr
      ⟨hx,ht,tr x hx y hy t ht ((hr _ _).mp a).2.2 ((hr _ _).mp b).2.2⟩)
  refine ⟨B,g,o,hg,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_⟩
  intro x y a b u v
  rw [← h.2.2.2.2.2 _ _ _ _ u v,hr]
  exact ⟨fun m => ⟨h.2.1 _ _ u,h.2.1 _ _ v,m⟩,fun m => m.2.2⟩

set_option maxHeartbeats 800000 in
theorem enumeration [Nonempty M] (H : modelsZF E) (e : Core.classEmbedding E M j)
    (HM : modelsZF (subE E M)) (ac : Core.satisfies (subE E M) Core.choiceAx default)
    (L Z : M) (ol : isOrdSet E L.val)
    (seedEq : ∀ y, E y Z.val ↔ ∃ a, E a L.val ∧ y = (j a).val) :
    ∃ g : M, graphOn (subE E M) g L ∧
      ∀ a : M, E a.val L.val → graphValue (subE E M) g a (j a.val) := by
  have mem := classMap_mem (e.2.2 _)
  have repr (x : M) (h : subE E M x Z) : ∃ a, E a L.val ∧ x = j a := by
    obtain ⟨a,ha,r⟩ := (seedEq _).mp h
    exact ⟨a,ha,Subtype.ext r⟩
  have inZ (a) (ha : E a L.val) : subE E M (j a) Z := (seedEq _).mpr ⟨a,ha,rfl⟩
  obtain ⟨B,g,o,hg,iso⟩ := orderGraph HM Z (by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := repr x hx
    obtain ⟨b,hb,rfl⟩ := repr y hy
    exact (ol.2.2.2.1 a ha b hb).imp (congrArg j) (Or.imp (mem _ _).mp (mem _ _).mp))
    (by
      intro x hx y hy t ht
      obtain ⟨a,ha,rfl⟩ := repr x hx
      obtain ⟨b,hb,rfl⟩ := repr y hy
      obtain ⟨c,hc,rfl⟩ := repr t ht
      exact fun u v => (mem _ _).mp (ol.2.2.2.2 a ha b hb c hc
        ⟨(mem _ _).mpr u,(mem _ _).mpr v⟩))
  obtain ⟨p,hp,vp⟩ := e.2.1 L.val
  have gp : graphOn E p L.val := (realGraph _ _ _).mp hp
  have pv (x) (hx : E x L.val) : atG E p x = (j x).val :=
    readEq gp ((realEval _ _ _ _).mp (vp x hx))
  have gg := liftGraph H e.1 hg
  let b (a : V) := atG (subE E M) g (j a)
  have v (a) (ha : E a L.val) : graphValue (subE E M) g (j a) (b a) :=
    readG hg (inZ a ha)
  have val (a) (ha : E a L.val) : atG E g.val (atG E p a) = (b a).val := by
    rw [pv a ha]
    exact readEq gg (liftVal e.1 (v a ha))
  -- Compare the internal order collapse with the set restriction of j by induction in V.
  have step := internalInduction H L.val (fun a => atG E g.val (atG E p a) = a)
    (by unfold Unary; definable) (by
      intro a ha ih
      rw [val a ha]
      have prev (x) (h : E x a) : (b x).val = x :=
        (val x (ol.1 _ ha _ h)).symm.trans (ih x h (ol.1 _ ha _ h))
      apply extSet H
      intro y
      constructor
      · intro hy
        let Y : M := ⟨y,e.1 hy (b a).property⟩
        have bz := (iso.2.2.2.1 _).mpr ⟨_,v a ha⟩
        obtain ⟨i,vi⟩ := (iso.2.2.2.1 Y).mp (o.1 _ bz Y hy)
        obtain ⟨x,hx,rfl⟩ := repr i (iso.2.1 _ _ vi)
        have xa := (mem x a).mpr ((iso.2.2.2.2.2 _ _ _ _ vi (v a ha)).mpr hy)
        have eq : y = x := (congrArg Subtype.val ((hg.1.2 _ (inZ x hx)).unique vi (v x hx))).trans (prev x xa)
        exact eq.symm ▸ xa
      · intro hy
        have m := (iso.2.2.2.2.2 _ _ _ _ (v y (ol.1 _ ha _ hy)) (v a ha)).mp ((mem _ _).mp hy)
        change E (b y).val (b a).val at m
        rwa [prev y hy] at m)
  have inv (a : M) (ha : subE E M a L) : graphValue (subE E M) g (j a.val) a := by
    have eq : b a.val = a := Subtype.ext ((val _ ha).symm.trans (step _ ha))
    have t := v a.val ha
    rwa [eq] at t
  obtain ⟨q,hq,t⟩ := UP.chooseOn HM ac L (fun x y => graphValue (subE E M) g y x)
    (by unfold Binary; definable) (fun a ha => ⟨_,inv a ha⟩)
  refine ⟨q,hq,fun a ha => ?_⟩
  have w := readG hq ha
  rwa [iso.2.2.2.2.1 _ _ _ (t a ha) (inv a ha)] at w


def smallForm : TupleForm 2 :=
  Core.ball 0 (Core.bex (some 1) (Core.equipotent (some none) none))

theorem smallReal (s : Fin 2 → V) :
    Core.satisfies E smallForm s ↔ ∀ x, E x (s 0) → ∃ y, E y (s 1) ∧ UP.Bij E x y := by
  let _ := interpret E
  simp only [smallForm,Core.satisfies,Core.ball,Core.bex,univClause,existClause,
    Formula.realize_imp,Formula.realize_inf,memReal,UP.bijReal,Option.elim]

theorem bound [Nonempty M] (H : modelsZF E) (e : Core.classEmbedding E M j)
    (space : Core.smallSubsetSpace E k l P) (ok : isOrdSet E k) (il : isInitial E l)
    (Z : M) (hz : E Z.val (j P).val) (g : V) (hg : graphOn E g l)
    (v : ∀ a, E a l → graphValue E g a (j a).val)
    (m : ∀ a, E a l → E (j a).val Z.val) : E l (j k).val := by
  have h : Core.satisfies E smallForm ![P,k] := by
    apply (smallReal _).mpr
    intro x hx
    obtain ⟨y,hy,c⟩ := ((space x).mp hx).2
    exact ⟨y,hy,((UP.cardReal _ _).mp c).2.1⟩
  obtain ⟨b,hb,f,hf,r,i⟩ := (smallReal (E := subE E M) (j ∘ ![P,k])).mp
    ((e.2.2 _ _).mp h) Z hz
  change E b.val (j k).val at hb
  -- Compose the enumeration with the smallness witness transferred to M.
  have inj : injectsInto E l Z.val := by
    refine ⟨g,hg,?_,?_⟩
    · intro x y t
      have hx := (hg.1.1 x).mpr ⟨_,t⟩
      rw [(hg.1.2 x hx).unique t (v x hx)]
      exact m x hx
    · intro x y t u w
      have hx := (hg.1.1 x).mpr ⟨_,u⟩
      have hy := (hg.1.1 y).mpr ⟨_,w⟩
      exact classMap_injective (e.2.2 _) (Subtype.ext
        (((hg.1.2 x hx).unique (v x hx) u).trans ((hg.1.2 y hy).unique w (v y hy))))
  have ff := liftGraph H e.1 hf
  have inv (x y) (h : graphValue E f.val x y) :
      ∃ a c : M, subE E M a Z ∧ graphValue (subE E M) f a c ∧ x = a.val ∧ y = c.val := by
    have hx := (ff.1.1 x).mpr ⟨_,h⟩
    let a : M := ⟨x,e.1 hx Z.property⟩
    obtain ⟨c,t,_⟩ := hf.1.2 a hx
    exact ⟨a,c,hx,t,rfl,(ff.1.2 x hx).unique h (liftVal e.1 t)⟩
  have inj' : injectsInto E Z.val b.val := by
    refine ⟨_,ff,?_,?_⟩
    · intro x y t
      obtain ⟨a,c,ha,u,rfl,rfl⟩ := inv x y t
      exact (r c).mpr ⟨a,ha,u⟩
    · intro x y t u w
      obtain ⟨a,c,ha,p,rfl,rfl⟩ := inv x t u
      obtain ⟨d,q,hd,s,rfl,eq⟩ := inv y _ w
      have eq' : c = q := Subtype.ext eq
      subst q
      exact congrArg Subtype.val (i c ((r c).mpr ⟨a,ha,p⟩) a ha d hd ⟨p,s⟩)
  have oj := (UP.ordinals H e k ok).1
  rcases (ordinalComparison E H _ _ il.1 (ordMember oj hb)).1 with h|h|h
  · exact oj.1 _ hb _ h
  · rwa [h]
  · exact (il.2 _ h (cantorBernstein E H _ _ (injectionTrans H inj inj')
      (inclusionInjection H (il.1.1 _ h)))).elim

def evaluation : TupleForm 3 :=
  Core.eval 0 1 2 ⊓ Core.exist (Core.functionGraph (some 0) none)

theorem evaluationReal (s : Fin 3 → V) :
    truth E evaluation s ↔ graphValue E (s 0) (s 1) (s 2) ∧ ∃ d, graphOn E (s 0) d := by
  let _ := interpret E
  simp only [truth,evaluation,Formula.realize_inf,existClause,realEval,realGraph,Option.elim]

set_option maxHeartbeats 800000 in
theorem evalCollapse [Nonempty M] (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (u : Core.powerUltrafilter E P U)
    (laws : Scott.laws E P U R S T) (dom : ∀ x, D x ↔ ∃ g, S g x)
    (iso : Collapse.iso E D T M F)
    (x y t : M) (a b c : V)
    (ha : ∃ A, S a A ∧ F A x.val) (hb : ∃ B, S b B ∧ F B y.val)
    (hc : ∃ C, S c C ∧ F C t.val)
    (h : JointFoundations.FND02.Los.Large E U (fun i => graphValue E (atG E a i) (atG E b i) (atG E c i) ∧
       ∃ d, graphOn E (atG E a i) d)) :
    atG (subE E M) x y = t := by
  have pre (z : M) : ∃ d : JointFoundations.FND02.Los.D S, F d.val z.val := by
    obtain ⟨A,hA⟩ := (iso.2.2.2.1 _).mp z.property
    exact ⟨⟨A,(dom A).mp (iso.2.1 _ _ hA)⟩,hA⟩
  choose r hr using pre
  have bij : Function.Bijective r := by
    constructor
    · intro i j e
      exact Subtype.ext ((iso.2.2.1 _ (iso.2.1 _ _ (hr i))).unique (hr i) (e.symm ▸ hr j))
    · intro d
      obtain ⟨z,hz,_⟩ := iso.2.2.1 _ ((dom _).mpr d.property)
      let w : M := ⟨z,(iso.2.2.2.1 _).mpr ⟨_,hz⟩⟩
      exact ⟨w,Subtype.ext (iso.2.2.2.2.1 _ _ _ (hr w) hz)⟩
  have sc {f} {z : M} (hf : ∃ A, S f A ∧ F A z.val) : S f (r z).val := by
    obtain ⟨A,hA,v⟩ := hf
    rwa [iso.2.2.2.2.1 _ _ _ (hr z) v]
  let p := evaluation
  let s : Fin 3 → M := ![x,y,t]
  let f : Fin 3 → V := ![a,b,c]
  let v := fun i j => atG E (f j) i
  have rep : ∀ j, S (f j) ((r ∘ s) j).val := by
    intro j
    fin_cases j
    · exact sc ha
    · exact sc hb
    · exact sc hc
  have gr (j) := ((laws.1 _ _).mp (rep j)).1
  have vals (i) (hi : E i P) (j) : graphValue E (f j) i (v i j) := readG (gr j) hi
  have eq := UP.isoTruth (subE E M) (JointFoundations.FND02.Los.edge (S := S) T) r bij
    (fun i j => (iso.2.2.2.2.2 _ _ _ _ (hr i) (hr j)).symm) p s
  suffices goal : truth (subE E M) p s by
    obtain ⟨v,d,g⟩ := (evaluationReal s).mp goal
    exact readEq g v
  apply eq.mpr
  apply (JointFoundations.FND02.Los.formula H u ac laws p (s := r ∘ s) (f := f) (v := v) ⟨rep,vals⟩).mpr
  apply (JointFoundations.FND02.Los.testIff u (JointFoundations.FND02.Los.separate H p f v gr vals)).mpr
  exact JointFoundations.FND02.Los.mono u h (fun i _ hi => (evaluationReal (E := E) (v i)).mpr hi)



-- Use the defining formulas of the Scott assignment and collapse for set choice in V.
theorem selectReps (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (s q : Rel 2) (p : Fin 2 → V)
    (dom : ∀ x, D x ↔ ∃ h, instanceRel E s p h x)
    (iso : Collapse.iso E D T M (instanceRel E q p))
    (g : V) (hg : graphOn E g l)
    (ran : ∀ a x, E a l → graphValue E g a x → x ∈ M) :
    ∃ h, graphOn E h l ∧ ∀ a, E a l →
      ∃ A, instanceRel E s p (atG E h a) A ∧ instanceRel E q p A (atG E g a) := by
  let W (a f : V) := ∃ A x, instanceRel E s p f A ∧ instanceRel E q p A x ∧
    graphValue E g a x
  have d : Binary E W := by
    unfold Binary W
    apply exD
    apply exD
    exact DP.both (UP.relD s p (some (some true)) (some none))
      (DP.both (UP.relD q p (some none) none)
        (valD (constD g) (varD (some (some false))) (varD none)))
  have ex (a) (ha : E a l) : ∃ f, W a f := by
    obtain ⟨A,hA⟩ := (iso.2.2.2.1 _).mp (ran _ _ ha (readG hg ha))
    obtain ⟨f,hf⟩ := (dom _).mp (iso.2.1 _ _ hA)
    exact ⟨f,A,_,hf,hA,readG hg ha⟩
  obtain ⟨h,hh,t⟩ := UP.chooseOn H ac l W d ex
  refine ⟨_,hh,fun a ha => ?_⟩
  obtain ⟨A,x,u,v,r⟩ := t a ha
  rw [readEq hg r]
  exact ⟨A,u,v⟩

set_option maxHeartbeats 1000000 in
theorem closure [Nonempty M] (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (HM : modelsZF (subE E M)) (e : Core.classEmbedding E M j)
    (L : M) (fine : Core.fineUltrafilter E k L.val P U)
    (laws : Scott.laws E P U R S T) (dom : ∀ x, D x ↔ ∃ f, S f x)
    (iso : Collapse.iso E D T M F)
    (c : ∀ x, UP.ConstantImage E P S F x (j x).val)
    (enum : M) (ge : graphOn (subE E M) enum L)
    (ev : ∀ a : M, E a.val L.val → graphValue (subE E M) enum a (j a.val))
    (g h : V) (hg : graphOn E g L.val)
    (ran : ∀ a x, E a L.val → graphValue E g a x → x ∈ M)
    (rep : ∀ a, E a L.val → ∃ A, S (atG E h a) A ∧ F A (atG E g a)) :
    g ∈ M := by
  -- Each coordinate stores only the values indexed by members of that coordinate.
  let row := fun i => tab E i (fun a => atG E (atG E h a) i)
  have rowSpec (i) : Tabulates E i (fun a => atG E (atG E h a) i) (row i) :=
    tabSpec H _ _ (by unfold MapDef; definable)
  let f := tab E P row
  have tf : Tabulates E P row f := tabSpec H _ _ (by
    unfold MapDef row
    apply tabD H
    · exact varD ()
    · exact atD (atD (constD h) (varD none)) (varD (some ())))
  obtain ⟨A,sa,_⟩ := laws.2.1 f tf.1
  obtain ⟨w,fw,_⟩ := iso.2.2.1 A ((dom _).mpr ⟨_,sa⟩)
  let W : M := ⟨w,(iso.2.2.2.1 _).mpr ⟨_,fw⟩⟩
  let B := subE E M
  -- Reindex the collapsed row by the increasing enumeration constructed inside M.
  let val := fun a => atG B W (atG B enum a)
  have tv := tabSpec HM L val (by unfold MapDef val; definable)
  have tv' := liftGraph H e.1 tv.1
  suffices eq : g = (tab B L val).val from eq.symm ▸ (tab B L val).property
  apply Core.Los.graphExt H hg tv'
  intro a ha
  let i : M := ⟨a,e.1 ha L.property⟩
  let x : M := ⟨atG E g a,ran _ _ ha (readG hg ha)⟩
  have v : atG E (tab B L val).val a = (val i).val :=
    (readEq tv' (liftVal e.1 (readG tv.1 (show B i L from ha)))).trans
      (congrArg Subtype.val (tv.2 i ha))
  rw [v]
  suffices t : val i = x from congrArg Subtype.val t.symm
  unfold val
  rw [readEq ge (ev i ha)]
  obtain ⟨b,C,hb,cb,sb,fc⟩ := c a
  apply evalCollapse H ac fine.2.1 laws dom iso W (j a) x f b (atG E h a)
    ⟨A,sa,fw⟩ ⟨C,sb,fc⟩ (rep a ha)
  obtain ⟨d,hd,r⟩ := fine.2.2 a ha
  refine ⟨d,hd,fun s hs => ?_⟩
  obtain ⟨sp,m⟩ := (r s).mp hs
  rw [tf.2 s sp, readEq hb (cb s sp)]
  have t := readG (rowSpec s).1 m
  rw [(rowSpec s).2 a m] at t
  exact ⟨t,s,(rowSpec s).1⟩


end Super
open Core Core.ClassRec Core.Los Super
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

set_option maxHeartbeats 1200000 in
theorem supercompactForward : Specs.JointFoundations.FND02.supercompactForward_type.{w} := by
  intro V _ E Z k l P U unc _ hl kl fine normal cc
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have ac := Z _ ((memZFC _).mpr (.inl rfl))
  have ik : isInitial E k := (sizeRealize E (fun _ => k) () ()).2.2.1.mp unc.1
  have il : isInitial E l := (sizeRealize E (fun _ => l) () ()).2.2.1.mp hl
  obtain ⟨r,s,t,d,B,q,J,up⟩ := ultrapowers.{w}.2
  let p := Scott.params P U
  let M : Set V := point E B p
  obtain ⟨hr,laws,dom,_,_,wf⟩ := up E Z P U fine.2.1
  obtain ⟨_,_,iso,_,j,e,defj,c,ord⟩ := wf (measureCountable E H k P U unc cc)
  have fixed := (measureEmbedding E H ac k P U unc fine.2.1 cc _ _ _ _ _ _ j
    laws dom iso e c).1
  obtain ⟨f,hf,vf⟩ := UP.chooseOn H ac P (fun i y => y = i)
    (by unfold Binary; exact eqD (varD _) (varD _)) (fun i _ => ⟨i,rfl⟩)
  have idv (i) (hi : E i P) : graphValue E f i i := by
    have h := readG hf hi
    rwa [vf i hi] at h
  obtain ⟨A,sf,_⟩ := laws.2.1 f hf
  obtain ⟨z,fz,_⟩ := iso.2.2.1 A ((dom _).mpr ⟨_,sf⟩)
  obtain ⟨zp,seedEq⟩ := seed H fine normal laws dom iso (j := j) c hf idv sf fz
  let W : M := ⟨z,e.1 zp (j P).property⟩
  let L : M := ⟨l,(ord l il.1).2.2⟩
  let _ : Nonempty M := Nonempty.map j inferInstance
  have ZM := targetZFC (M := M) e Z
  have HM : modelsZF (subE E M) := fun σ h => ZM σ ((memZFC σ).mpr (.inr h))
  have am := ZM _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨g,hg,vg⟩ := enumeration H e HM am L W il.1 seedEq
  have gg := liftGraph H e.1 hg
  have v (a) (ha : E a l) : graphValue E g.val a (j a).val :=
    liftVal e.1 (vg ⟨a,e.1 ha L.property⟩ ha)
  have lt := bound H e fine.1 ik.1 il W zp _ gg v
    (fun a ha => (seedEq _).mpr ⟨a,ha,rfl⟩)
  have moved : (j k).val ≠ k := by
    intro eq
    rw [eq] at lt
    rcases kl with h|h
    · exact noSelf H k (ik.1.1 _ lt _ h)
    · exact noSelf H k (h ▸ lt)
  refine ⟨M,j,⟨e,J,defj⟩,⟨(ordinalRealize E (fun _ => k) ()).2.1.mpr ik.1,moved,fixed⟩,
    lt,?_,_,_,_,_,_,f,A,z,g.val,hr,laws,dom,iso,c,hf,idv,sf,fz,W.property,seedEq,
    g.property,gg,v,fun a b _ _ => classMap_mem (e.2.2 _) a b⟩
  intro x hx ran
  obtain ⟨h,_,rep⟩ := selectReps H ac s q p dom iso x hx ran
  exact Super.closure H ac HM e L fine laws dom iso c g hg vg x h hx ran rep

end JointFoundations.FND02
