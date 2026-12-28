import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.InfinitaryLos
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Measures
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CodedLos
import Batteries.Tactic.OpenPrivate

/-!
Łoś for infinitary occurrence trees in an arbitrary model of ZFC.
All indexing, tuple formation and choice take place in the model. In particular
the induction uses Separation on the nodes, with a definable comparison of
the evaluation tables, and does not require external well-foundedness.
-/
open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
namespace IL
open Core Core.Omega Core.Los Truth Classical
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Truth.tagNe Truth.termInduction from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {k I U D C H J S Q π f p m s u y x a r v o l n b T W h j : M}
variable (Z : modelsZF E)
include Z

local macro "defin" : tactic =>
  `(tactic| (repeat' first | apply DP.both | apply DP.iffD | apply DP.impD | apply DP.orD | apply DP.notD | apply exD | apply allD | apply onD | apply valD | apply seqD | apply memD | apply eqD | apply constD | apply atD | apply varD | apply tabD <;> try assumption | apply falseD | apply iteD))

theorem smaller (ac : AC E) (hk : isInitial E k) {a b : M}
    (ha : Sshort E k a) (inj : injectsInto E b a) : sizeBelow E b k := by
  obtain ⟨c,hc,ck⟩ := ha
  obtain ⟨d,⟨hd,_⟩,_⟩ := cardinalExists E Z ac b
  refine ⟨d,?_,(sizeRealize E (fun z : Bool => if z then d else b) false true).2.1.mpr hd⟩
  rcases (cardinalComparison E Z b a d c hd hc).1.mp inj with e|e
  · exact hk.1.1 c ck _ e
  · exact e.symm ▸ ck

theorem rangeSmall (ac : AC E) (hk : isInitial E k) {a b g : M}
    (ha : Sshort E k a) (hg : graphOn E g a) (hb : isRange E g b) :
    sizeBelow E b k := by
  let P := fun y t => ∀ x, E x t ↔ E x a ∧ graphValue E g x y
  obtain ⟨F,hF,d⟩ := build Z b P (by unfold Binary P; defin) (by
    intro y _
    obtain ⟨t,ht⟩ := sep Z a (fun x => graphValue E g x y) (by unfold Unary; defin)
    exact ⟨t,ht,fun z hz => extSet Z fun x => (hz x).trans (ht x).symm⟩)
  obtain ⟨w,hw,sel⟩ := chooseSection ac hF (by
    intro y hy no
    obtain ⟨x,hx⟩ := (hb y).mp hy
    exact no x ((d y hy x).mpr ⟨dom hg hx,hx⟩))
  have back (y x) (e : graphValue E w y x) : E x a ∧ graphValue E g x y := by
    have hy := dom hw e
    rw [← readEq hw e]
    exact (d y hy _).mp (sel y hy)
  exact smaller Z ac hk ha ⟨w,hw,fun y x e => (back y x e).1,
    fun y z x e t => uniq hg (back y x e).2 (back z x t).2⟩

structure Base (E : M → M → Prop) (k I U : M) : Prop where
  ac : AC E
  init : isInitial E k
  ultra : powerUltrafilter E I U
  complete : kappaComplete E k I U

theorem largeAll (B : Base E k I U) (ha : Sshort E k a)
    (P : M → M → Prop) (d : Binary E P) :
    Large E I U (fun i => ∀ x, E x a → P i x) ↔ ∀ x, E x a → Large E I U (fun i => P i x) := by
  constructor
  · intro h x hx
    refine upLarge Z B.ultra ?_ h fun i _ hi => hi x hx
    unfold Unary
    apply (constD (E := E) (α := Unit) x).bind (R := fun v y => P (v ()) y)
    exact d.ren (fun j => if j then none else some ())
  intro h
  let R := fun x t => E t U ∧ ∀ i, E i t ↔ E i I ∧ P i x
  have dr : Binary E R := by
    unfold Binary R
    apply DP.both (by defin)
    apply allD
    apply DP.iffD (by defin)
    apply DP.both (by defin)
    exact d.ren (fun j => if j then some false else none)
  obtain ⟨g,hg,hval⟩ := build Z a R dr (by
    intro x hx
    obtain ⟨t,ht,e⟩ := h x hx
    exact ⟨t,⟨ht,e⟩,fun z hz => extSet Z fun i => (hz.2 i).trans (e i).symm⟩)
  obtain ⟨b,hb⟩ := sep Z U (fun t => ∃ x, graphValue E g x t) (by unfold Unary; defin)
  have rg : isRange E g b := by
    intro t
    rw [hb]
    refine ⟨And.right,fun e => ⟨?_,e⟩⟩
    obtain ⟨x,hx⟩ := e
    rw [← readEq hg hx]
    exact (hval x (dom hg hx)).1
  obtain ⟨c,hc,t⟩ := B.complete b (fun y hy => ((hb y).mp hy).1)
    (rangeSmall Z B.ac B.init ha hg rg)
  refine ⟨c,hc,fun i => (t i).trans (and_congr_right fun hi => ?_)⟩
  constructor
  · intro H x hx
    exact ((hval x hx).2 i |>.mp (H _ ((rg _).mpr ⟨x,readG hg hx⟩))).2
  intro H y hy
  obtain ⟨x,hx⟩ := (rg y).mp hy
  rw [← readEq hg hx]
  exact ((hval x (dom hg hx)).2 i).mpr ⟨hi,H x (dom hg hx)⟩

open private selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

theorem aritySmall (B : Base E k I U) (hm : E m k) : Sshort E k m := by
  obtain ⟨c,⟨hc,_⟩,_⟩ := cardinalExists E Z B.ac m
  refine ⟨c,hc,?_⟩
  have cmp := cardinalComparison E Z m k c k hc (selfCard Z B.init)
  rcases cmp.1.mp (inclusionInjection Z (B.init.1.1 m hm)) with e|e
  · exact e
  have t := (sizeInjections Z (cmp.2.mpr e))
  exact (B.init.2 m hm (cantorBernstein E Z k m t.2 t.1)).elim

theorem rows (B : Base E k I U) (q : QuotientData E I U D S Q π)
    (hm : E m k) (tu : finiteSeq E S m u) (tv : finiteSeq E S m v)
    (e : project E π m u = project E π m v) :
    ∃ c, E c U ∧ ∀ i, E i c → Los.row E m u i = Los.row E m v i := by
  obtain ⟨c,hc,t⟩ := (largeAll Z B (aritySmall Z B hm)
    (fun i z => atG E (atG E u z) i = atG E (atG E v z) i)
    (by unfold Binary; defin)).mpr (by
      intro z hz
      apply (quotientEq Z B.ultra q (seqRead tu hz) (seqRead tv hz)).mp
      exact ((projTab Z π m u).2 z hz).symm.trans ((congrArg (fun w => atG E w z) e).trans ((projTab Z π m v).2 z hz)))
  exact ⟨c,hc,fun i hi => graphExt Z (rowTab Z m u i).1 (rowTab Z m v i).1
    fun z hz => ((rowTab Z m u i).2 z hz).trans ((((t i).mp hi).2 z hz).trans ((rowTab Z m v i).2 z hz).symm)⟩

def Factors (E : M → M → Prop) (I f p D C H J : M) :=
  ∀ i, E i I → SstructureOn E f p (atG E D i) (atG E C i) (atG E H i) (atG E J i)

def Coord (E : M → M → Prop) (I C H s m u y : M) :=
  ∀ i, E i I → Soperation E (atG E H i) (atG E C i) s (Los.row E m u i) (atG E y i)

theorem coordExists (q : QuotientData E I U D S Q π) (fa : Factors E I f p D C H J)
    (hs : graphValue E f s m) (tu : finiteSeq E S m u) :
    ∃ y, E y S ∧ Coord E I C H s m u y := by
  obtain ⟨y,hy,t⟩ := build Z I (fun i z => E z (atG E D i) ∧
    Soperation E (atG E H i) (atG E C i) s (Los.row E m u i) z)
    (by unfold Binary Soperation Los.row; defin)
    (fun i hi => operationTotal (fa i hi) hs (rowSeq Z q tu hi))
  exact ⟨y,(q.1 y).mpr ⟨hy,fun i hi => (t i hi).1⟩,fun i hi => (t i hi).2⟩

def Output (E : M → M → Prop) (I C H S π s m t z : M) :=
  ∃ u y, finiteSeq E S m u ∧ project E π m u = t ∧ E y S ∧ Coord E I C H s m u y ∧ atG E π y = z

theorem outputUnique (B : Base E k I U) (q : QuotientData E I U D S Q π)
    (fa : Factors E I f p D C H J) (hs : graphValue E f s m) (hm : E m k)
    {t : M} (ht : finiteSeq E Q m t) : ∃! z, Output E I C H S π s m t z := by
  obtain ⟨u,tu,rfl⟩ := tupleLift Z B.ac B.ultra q ht
  obtain ⟨y,hy,cy⟩ := coordExists Z q fa hs tu
  refine ⟨_,⟨u,y,tu,rfl,hy,cy,rfl⟩,?_⟩
  rintro _ ⟨v,z,tv,e,hz,cz,rfl⟩
  obtain ⟨c,hc,t⟩ := rows Z B q hm tv tu e
  apply (quotientEq Z B.ultra q hz hy).mpr
  apply enlarge Z B.ultra (by unfold Unary; defin) hc
  intro i hi
  have ii := B.ultra.1.1.1 c hc i hi
  have op := cz i ii
  rw [t i hi] at op
  exact (operationTotal (fa i ii) hs (rowSeq Z q tu ii)).unique
    ⟨((q.1 z).mp hz).2 i ii,op⟩ ⟨((q.1 y).mp hy).2 i ii,cy i ii⟩

def OpGraph (E : M → M → Prop) (I C H S Q π f s g : M) :=
  ∃ A, (∀ t, E t A ↔ finiteSeq E Q (atG E f s) t) ∧ graphOn E g A ∧
    ∀ t, E t A → Output E I C H S π s (atG E f s) t (atG E g t)

def RP (E : M → M → Prop) (J s m u i : M) :=
  Spredicate E (atG E J i) s (Los.row E m u i)

def Positive (E : M → M → Prop) (I U J S π s m t : M) :=
  ∃ u, finiteSeq E S m u ∧ project E π m u = t ∧ Large E I U (RP E J s m u)

def RelGraph (E : M → M → Prop) (I U J S Q π p s g : M) :=
  ∀ t, E t g ↔ finiteSeq E Q (atG E p s) t ∧ Positive E I U J S π s (atG E p s) t

theorem makeOps (B : Base E k I U) (q : QuotientData E I U D S Q π)
    (fa : Factors E I f p D C H J) {F : M} (gf : graphOn E f F)
    (ar : ∀ s m, graphValue E f s m → E m k) :
    ∃ h, graphOn E h F ∧ ∀ s, E s F → OpGraph E I C H S Q π f s (atG E h s) := by
  apply build Z F (OpGraph E I C H S Q π f)
  · unfold Binary OpGraph Output Coord Soperation project Los.row
    defin
  intro s hs
  obtain ⟨A,hA,ua⟩ := tuples Z (atG E f s) Q
  have un := fun t ht => outputUnique Z B q fa (readG gf hs)
    (ar _ _ (readG gf hs)) ((hA t).mp ht)
  obtain ⟨g,hg,t⟩ := build Z A (Output E I C H S π s (atG E f s))
    (by unfold Binary Output Coord Soperation project Los.row; defin) un
  refine ⟨g,⟨A,hA,hg,t⟩,?_⟩
  rintro z ⟨A',hA',hz,w⟩
  obtain rfl := ua A' hA'
  exact graphExt Z hz hg fun x hx => (un x hx).unique (w x hx) (t x hx)

theorem makeRels (I U J S Q π p R : M) :
    ∃ j, graphOn E j R ∧ ∀ s, E s R → RelGraph E I U J S Q π p s (atG E j s) := by
  apply build Z R (RelGraph E I U J S Q π p)
  · unfold Binary RelGraph Positive Large RP Spredicate project Los.row
    defin
  intro s _
  obtain ⟨A,hA,_⟩ := tuples Z (atG E p s) Q
  obtain ⟨g,hg⟩ := sep Z A (Positive E I U J S π s (atG E p s))
    (by unfold Unary Positive Large RP Spredicate project Los.row; defin)
  have h : RelGraph E I U J S Q π p s g := fun t => (hg t).trans (and_congr_left' (hA t))
  exact ⟨g,h,fun z hz => extSet Z fun t => (hz t).trans (h t).symm⟩

structure ProductData (E : M → M → Prop) (I U f p C H J S Q π h j : M) : Prop where
  model : SstructureOn E f p Q (atG E π C) h j
  op : ∀ s m, graphValue E f s m → ∀ u, finiteSeq E S m u →
    ∃ y, E y S ∧ Coord E I C H s m u y ∧ Soperation E h (atG E π C) s (project E π m u) (atG E π y)
  rel : ∀ s m, graphValue E p s m → ∀ u, finiteSeq E S m u →
    (Spredicate E j s (project E π m u) ↔ Large E I U (RP E J s m u))

theorem productExists (B : Base E k I U) (q : QuotientData E I U D S Q π)
    (fa : Factors E I f p D C H J) (sg : Ssignature E k f p) (cs : E C S) :
    ∃ h j, ProductData E I U f p C H J S Q π h j := by
  obtain ⟨⟨F,gf,af⟩,⟨R,gp,ap⟩⟩ := sg
  obtain ⟨h,gh,oh⟩ := makeOps Z B q fa gf af
  obtain ⟨j,gj,rj⟩ := makeRels Z I U J S Q π p R
  refine ⟨h,j,⟨projMem q cs,⟨F,gh,fun x => (gf.1.1 x).mp⟩,
    ⟨R,gj,fun x => (gp.1.1 x).mp⟩,?_,?_⟩,?_,?_⟩
  · rintro s m g ⟨hs,hg⟩
    rw [← readEq gf hs,← readEq gh hg]
    obtain ⟨A,hA,gg,t⟩ := oh s (dom gf hs)
    refine ⟨A,hA,seqOf gg ?_⟩
    intro x hx
    obtain ⟨u,y,_,_,hy,_,e⟩ := t x hx
    exact e ▸ projMem q hy
  · rintro s m g ⟨hs,hg⟩ u hu
    rw [← readEq gj hg] at hu
    rw [← readEq gp hs]
    exact ((rj s (dom gp hs) u).mp hu).1
  · intro s m hs u tu
    obtain ⟨y,hy,cy⟩ := coordExists Z q fa hs tu
    refine ⟨y,hy,cy,.inl ⟨_,readG gh (dom gf hs),?_⟩⟩
    have t := oh s (dom gf hs)
    unfold OpGraph at t
    rw [readEq gf hs] at t
    obtain ⟨A,hA,gg,t⟩ := t
    have ha := (hA _).mpr (projSeq Z q tu)
    have e := (outputUnique Z B q fa hs (af _ _ hs) (projSeq Z q tu)).unique
      (t _ ha) ⟨u,y,tu,rfl,hy,cy,rfl⟩
    exact e ▸ readG gg ha
  · intro s m hs u tu
    have t := rj s (dom gp hs) (project E π m u)
    rw [readEq gp hs] at t
    constructor
    · rintro ⟨g,hg,mem⟩
      rw [← readEq gj hg] at mem
      obtain ⟨_,v,tv,e,pos⟩ := t.mp mem
      obtain ⟨c,hc,eq⟩ := rows Z B q (ap _ _ hs) tv tu e
      obtain ⟨b,hb,hpos⟩ := pos
      obtain ⟨w,hw,hw'⟩ := B.ultra.1.1.2.2.2 _ _ hc hb
      apply enlarge Z B.ultra (by unfold Unary RP Spredicate Los.row; defin) hw
      intro i hi
      obtain ⟨ic,ib⟩ := (hw' i).mp hi
      unfold RP
      rw [← eq i ic]
      exact ((hpos i).mp ib).2
    · exact fun pos => ⟨_,readG gj (dom gp hs),t.mpr ⟨projSeq Z q tu,u,tu,rfl,pos⟩⟩

-- Lift variants without changing any unbound coordinate. In the reverse
-- direction choose one whole assignment per index, then transpose.
section

omit Z in
theorem substBinary {P : M → M → Prop} (d : Binary E P) {α : Type} {f g : (α → M) → M}
    (hf : DT E f) (hg : DT E g) : DP E fun v => P (f v) (g v) := by
  apply hf.bind (R := fun v x => P x (g v))
  apply (hg.ren some).bind (R := fun v y => P (v none) y)
  exact d.ren (fun j => if j then none else some none)

theorem liftOff (B : Base E k I U) (q : QuotientData E I U D S Q π)
    (tu : finiteSeq E S v u) {t : M} (ht : finiteSeq E Q v t)
    (off : SagreeOff E (project E π v u) t b) :
    ∃ w, finiteSeq E S v w ∧ project E π v w = t ∧
      ∀ i, SagreeOff E (Los.row E v u i) (Los.row E v w i) b := by
  obtain ⟨z,tz,rfl⟩ := tupleLift Z B.ac B.ultra q ht
  let w := tab E v fun x => if E x b then atG E z x else atG E u x
  have h : Tabulates E v (fun x => if E x b then atG E z x else atG E u x) w :=
    tabSpec Z _ _ (by unfold MapDef; defin)
  refine ⟨w,seqOf h.1 ?_,graphExt Z (projTab Z π v w).1 (projTab Z π v z).1 ?_,?_⟩
  · intro x hx
    rw [h.2 x hx]
    dsimp only
    split
    · exact seqRead tz hx
    · exact seqRead tu hx
  · intro x hx
    rw [(projTab Z π v w).2 x hx]
    dsimp only
    rw [h.2 x hx]
    dsimp only
    split
    · exact ((projTab Z π v z).2 x hx).symm
    · next no =>
      exact ((projTab Z π v u).2 x hx).symm.trans (readEq (projTab Z π v z).1
        (off x _ ⟨no,readG (projTab Z π v u).1 hx⟩)).symm
  · rintro i x y ⟨no,e⟩
    have hx := dom (rowTab Z v u i).1 e
    have eq : atG E w x = atG E u x := (h.2 x hx).trans (ite_eq_right no)
    rw [← readEq (rowTab Z v u i).1 e,(rowTab Z v u i).2 x hx]
    have g := readG (rowTab Z v w i).1 hx
    rw [(rowTab Z v w i).2 x hx] at g
    dsimp only at g
    rwa [eq] at g

theorem transpose (q : QuotientData E I U D S Q π)
    (tu : finiteSeq E S v u) {g : M}
    (t : ∀ i, E i I → finiteSeq E (atG E D i) v (atG E g i) ∧
      SagreeOff E (Los.row E v u i) (atG E g i) b) :
    ∃ w, finiteSeq E S v w ∧ SagreeOff E (project E π v u) (project E π v w) b ∧
      ∀ i, E i I → Los.row E v w i = atG E g i := by
  let col := fun x => tab E I fun i => atG E (atG E g i) x
  have ct (x) : Tabulates E I (fun i => atG E (atG E g i) x) (col x) :=
    tabSpec Z _ _ (by unfold MapDef; defin)
  have wt := tabSpec Z v col (by unfold MapDef col; defin)
  refine ⟨_,seqOf wt.1 ?_,?_,?_⟩
  · intro x hx
    rw [wt.2 x hx]
    exact (q.1 _).mpr ⟨(ct x).1,fun i hi => by
      rw [(ct x).2 i hi]
      exact seqRead (t i hi).1 hx⟩
  · rintro x y ⟨no,e⟩
    have hx := dom (projTab Z π v u).1 e
    have eq : col x = atG E u x := by
      apply graphExt Z (ct x).1 ((q.1 _).mp (seqRead tu hx)).1
      intro i hi
      have a := (t i hi).2 x _ ⟨no,readG (rowTab Z v u i).1 hx⟩
      exact ((ct x).2 i hi).trans ((readEq (t i hi).1.1 a).trans ((rowTab Z v u i).2 x hx))
    have h := readG (projTab Z π v (tab E v col)).1 hx
    rw [(projTab Z π v _).2 x hx] at h
    dsimp only at h
    rw [wt.2 x hx,eq] at h
    rw [← readEq (projTab Z π v u).1 e,(projTab Z π v u).2 x hx]
    exact h
  · intro i hi
    apply graphExt Z (rowTab Z v _ i).1 (t i hi).1.1
    intro x hx
    rw [(rowTab Z v _ i).2 x hx]
    dsimp only
    rw [wt.2 x hx]
    exact (ct x).2 i hi

def Witness (E : M → M → Prop) (D v u b : M) (P : M → M → Prop) (i t : M) :=
  finiteSeq E (atG E D i) v t ∧ SagreeOff E (Los.row E v u i) t b ∧ P i t

theorem block (B : Base E k I U) (q : QuotientData E I U D S Q π)
    (tu : finiteSeq E S v u) (b : M) (R : M → Prop) (P : M → M → Prop)
    (d : Binary E P)
    (ih : ∀ w, finiteSeq E S v w →
      (R (project E π v w) ↔ Large E I U fun i => P i (Los.row E v w i))) :
    (∃ t, finiteSeq E Q v t ∧ SagreeOff E (project E π v u) t b ∧ R t) ↔
      Large E I U (fun i => ∃ t, Witness E D v u b P i t) := by
  constructor
  · rintro ⟨t,ht,off,rp⟩
    obtain ⟨w,tw,rfl,hw⟩ := liftOff Z B q tu ht off
    refine upLarge Z B.ultra ?_ ((ih w tw).mp rp) fun i hi p => ⟨_,rowSeq Z q tw hi,hw i,p⟩
    unfold Unary Witness SagreeOff Los.row
    defin
    all_goals apply substBinary d <;> defin
  rintro ⟨c,hc,kc⟩
  let A := fun i t => finiteSeq E (atG E D i) v t ∧
    SagreeOff E (Los.row E v u i) t b ∧ (E i c → P i t)
  obtain ⟨F,hF,h⟩ := build Z I (fun i a => ∀ t, E t a ↔ A i t) (by
    unfold Binary A SagreeOff Los.row
    defin
    all_goals apply substBinary d <;> defin) (by
      intro i hi
      obtain ⟨a,ha,_⟩ := tuples Z v (atG E D i)
      obtain ⟨z,hz⟩ := sep Z a (fun t => SagreeOff E (Los.row E v u i) t b ∧ (E i c → P i t))
        (by
          unfold Unary SagreeOff Los.row
          defin
          all_goals apply substBinary d <;> defin)
      have e (t) : E t z ↔ A i t := (hz t).trans (and_congr_left' (ha t))
      exact ⟨z,e,fun y hy => extSet Z fun t => (hy t).trans (e t).symm⟩)
  obtain ⟨g,_,sel⟩ := chooseSection B.ac hF (by
    intro i hi no
    by_cases ic : E i c
    · obtain ⟨t,ht,off,p⟩ := ((kc i).mp ic).2
      exact no t ((h i hi t).mpr ⟨ht,off,fun _ => p⟩)
    · exact no _ ((h i hi _).mpr ⟨rowSeq Z q tu hi,fun _ _ a => a.2,fun e => (ic e).elim⟩))
  have a i hi := (h i hi _).mp (sel i hi)
  obtain ⟨w,tw,off,eq⟩ := transpose Z q tu (g := g) (b := b)
    (fun i hi => ⟨(a i hi).1,(a i hi).2.1⟩)
  refine ⟨_,projSeq Z q tw,off,(ih w tw).mpr (enlarge Z B.ultra ?_ hc ?_)⟩
  · unfold Unary Los.row
    apply substBinary d <;> defin
  · intro i ic
    have hi := ((kc i).mp ic).1
    rw [eq i hi]
    exact (a i hi).2.2 ic

end

-- Extract the local node data and collect all factor tables by Replacement.
section

variable {d c g A z t e F : M}

def ArgsData (E : M → M → Prop) (f l n b x s : M) :=
  ∃ z m q, graphValue E n x z ∧ graphValue E f z m ∧ Sargs E l x m q ∧
    graphOn E q m ∧ ∀ i y, graphValue E q i y → E y s ∧ E y b

def One (E : M → M → Prop) (s : M) := ∃ y, ∀ z, E z s ↔ z = y

def FormData (E : M → M → Prop) (p o l n b x s : M) :=
  (Sop2 E o x ∧ ArgsData E p l n b x s) ∨
  (Sop3 E o x ∧ ∃ y z, Sargs E l x y z ∧ E y s ∧ E y b ∧ E z s ∧ E z b) ∨
  ((∀ y, E y s → ¬ E y b) ∧
    ((Sop4 E o x ∧ One E s) ∨ Sop5 E o x ∨ Sop6 E o x ∨
      ((Sop7 E o x ∨ Sop8 E o x) ∧ One E s)))

structure Tree (E : M → M → Prop) (k f p a r v o l n b : M) : Prop where
  small : Sshort E k a
  wf : Swf E a r
  tags : graphOn E o a
  args : graphOn E l a
  names : graphOn E n a
  terms : ∀ x, E x a → E x b → TermData E a r o l n v f b x
  forms : ∀ x, E x a → ¬ E x b → ∃ s, Skids E a r x s ∧ FormData E p o l n b x s

open Core.Inf in
theorem parse {α : Type} (env : α → M) (k f p a r t v o l n b e : α)
    (small : Sshort E (env k) (env a))
    (he : satisfies E (expression k f p a r t v o l n b e) env) :
    Tree E (env k) (env f) (env p) (env a) (env r) (env v) (env o) (env l) (env n) (env b) := by
  let _ := interpret E
  simp only [Core.satisfies,expression,Formula.realize_inf,Formula.realize_sup,Core.Inf.node,
    atomicNode,Core.bijectionOn,Core.subset,Core.ball,Core.bex,realGraph,realEval,memReal,
    Formula.realize_not,Formula.realize_imp,Formula.realize_iff,univClause,existClause,
    rargs,rkids,rwf,rop0,rop1,rop2,rop3,rop4,rop5,rop6,rop7,rop8,oneChild,Core.unordered,
    eqReal,Option.elim,and_assoc,or_assoc,or_self] at he
  obtain ⟨_,_,_,_,wf,_,_,ho,hl,hn,_,_,all⟩ := he
  refine ⟨small,wf,ho,hl,hn,?_,?_⟩
  · intro x hx ht
    obtain ⟨s,_,hs,nd,_⟩ := all x hx
    rcases nd with ⟨tag,_,_,label⟩|⟨tag,_,S,h,q,ns,fs,args,gq,range,_,st⟩|⟨no,_⟩
    · exact .inl ⟨tag,label⟩
    · refine .inr ⟨tag,S,h,q,ns,fs,args,gq,fun w y hy => ?_⟩
      have ys := (range y).mpr ⟨w,dom gq hy,hy⟩
      exact ⟨((hs y).mp ys).1,((hs y).mp ys).2,st y ys⟩
    · exact (no ht).elim
  · intro x hx ht
    obtain ⟨s,_,hs,nd,_⟩ := all x hx
    refine ⟨s,hs,?_⟩
    rcases nd with ⟨_,h,_⟩|⟨_,h,_⟩|⟨_,nd⟩
    · exact (ht h).elim
    · exact (ht h).elim
    rcases nd with ⟨tag,S,h,q,ns,fs,args,gq,range,_,st⟩|⟨tag,sub,y,z,args,_,two⟩|⟨sub,op⟩
    · refine .inl ⟨tag,S,h,q,ns,fs,args,gq,fun w y hy => ?_⟩
      have ys := (range y).mpr ⟨w,dom gq hy,hy⟩
      exact ⟨ys,st y ys⟩
    · have ys := (two y).mpr (.inl rfl)
      have zs := (two z).mpr (.inr rfl)
      exact .inr (.inl ⟨tag,y,z,args,ys,sub y ys,zs,sub z zs⟩)
    · refine .inr (.inr ⟨sub,?_⟩)
      rcases op with t|t|t|⟨t,h,_⟩
      · exact .inl t
      · exact .inr (.inl t)
      · exact .inr (.inr (.inl t))
      · exact .inr (.inr (.inr ⟨t,h⟩))

theorem familyTables (wf : Swf E a r) (I o l n v D C H J : M) :
    ∃ W, graphOn E W I ∧ ∀ i, E i I →
      Sevaluation E a r o l n v (atG E D i) (atG E C i) (atG E H i) (atG E J i) (atG E W i) := by
  refine build Z I (fun i F =>
    Sevaluation E a r o l n v (atG E D i) (atG E C i) (atG E H i) (atG E J i) F)
    ?_ (fun i _ => evalExists Z wf _ _ _ _ _ _ _ _)
  unfold Binary
  apply (atD (constD D) (varD false)).bind (R := fun w d =>
    Sevaluation E a r o l n v d (atG E C (w false)) (atG E H (w false)) (atG E J (w false)) (w true))
  apply (atD (constD C) (varD (some false))).bind (R := fun w c =>
    Sevaluation E a r o l n v (w none) c (atG E H (w (some false))) (atG E J (w (some false))) (w (some true)))
  apply (atD (constD H) (varD (some (some false)))).bind (R := fun w h =>
    Sevaluation E a r o l n v (w (some none)) (w none) h (atG E J (w (some (some false)))) (w (some (some true))))
  apply (atD (constD J) (varD (some (some (some false))))).bind (R := fun w j =>
    Sevaluation E a r o l n v (w (some (some none))) (w (some none)) (w none) j (w (some (some (some true)))))
  refine ⟨Fin 6,inferInstance,![a,r,o,l,n,v],Core.Inf.evaluation (.inr 0) (.inr 1) (.inr 2)
    (.inr 3) (.inr 4) (.inr 5) (.inl (some (some (some none)))) (.inl (some (some none)))
    (.inl (some none)) (.inl none) (.inl (some (some (some (some true))))),?_⟩
  intro w
  exact revaluation _ _ _ _ _ _ _ _ _ _ _ _

end

-- Read a single step of the table on the restriction to the children.
section

variable {d c g A z t e F G L : M}
variable (tr : Tree E k f p a r v o l n b)
include tr

theorem termUnique (model : SstructureOn E f p d c h j)
    (ev : Sevaluation E a r o l n v d c h j T) (hx : E x a) (ht : E x b)
    (ta : finiteSeq E d v A) : ∃! y, SreadAt E T x A y := by
  obtain ⟨B,w,hB,rw,tb⟩ := ev
  exact Truth.termInduction Z model tr.wf tr.tags tr.args tr.names hB rw tb tr.terms
    ((hB A).mpr ta) hx ht

omit tr in
theorem stepAt (ev : Sevaluation E a r o l n v d c h j T) (hx : E x a)
    (hs : Skids E a r x s) (ta : finiteSeq E d v A) :
    ∃ B g, Sassignments E v d B ∧ isRestriction E T s g ∧
    (∀ y, E y d → (SreadAt E T x A y ↔ Sclause E o l n d c h j B x g A y)) ∧
    (SholdsAt E T x A ↔ ∃ y, E y d ∧ Sclause E o l n d c h j B x g A y) := by
  obtain ⟨B,w,hB,rw,tb⟩ := ev
  obtain ⟨s',g,t,hs',hg,ht,step⟩ := tb.2 x hx
  have e : s' = s := extSet Z fun y => (hs' y).trans (hs y).symm
  subst s'
  have eq := fun y hy => computation Z rw tb.1 ht step ((hB A).mpr ta) (y := y) hy
  refine ⟨B,g,hB,hg,eq,?_⟩
  constructor
  · rintro ⟨y,hy⟩
    have yd := bounded Z rw tb _ _ _ hy
    exact ⟨y,yd,(eq y yd).mp hy⟩
  · rintro ⟨y,yd,hy⟩
    exact ⟨y,(eq y yd).mpr hy⟩

def Tagged (E : M → M → Prop) (o x : M) (i : ℕ) := ∃ z, Num E i z ∧ Stag E o x z

theorem tagsEq {i : ℕ} (tag : Tagged E o x i) (j : ℕ) : Tagged E o x j ↔ i = j := by
  constructor
  · intro t
    rcases Nat.lt_trichotomy i j with lt|e|lt
    · exact (Truth.tagNe Z tr.tags lt tag t).elim
    · exact e
    · exact (Truth.tagNe Z tr.tags lt t tag).elim
  · rintro rfl
    exact tag

omit tr Z in
theorem existsConst {P : Prop} (hc : E c d) : (∃ y, E y d ∧ P) ↔ P :=
  ⟨fun h => h.choose_spec.2,fun h => ⟨c,hc,h⟩⟩

omit tr in
theorem someChild (hg : isRestriction E T s g) (A : M) :
    (∃ y, SholdsAt E g y A) ↔ ∃ y, E y s ∧ SholdsAt E T y A := by
  apply exists_congr
  intro y
  simp only [SholdsAt,restrictedRead Z hg,exists_and_left]

omit tr in
theorem oneChildTruth (hg : isRestriction E T s g) (one : ∀ z, E z s ↔ z = y) (A : M) :
    (∃ z, SholdsAt E g z A) ↔ SholdsAt E T y A := by
  rw [someChild Z hg]
  simp only [one,exists_eq_left]

theorem argsEq (ha : Sargs E l x m G) (hb : Sargs E l x t L) : m = t ∧ G = L := by
  obtain ⟨u,hu,pu⟩ := ha
  obtain ⟨w,hw,pw⟩ := hb
  exact (pairEquality E Z _ _ _ _ _ _ pu pw).mp (uniq tr.args hu hw)

def Input (E : M → M → Prop) (T A m G d u : M) :=
  finiteSeq E d m u ∧ ∀ i y, graphValue E G i y → SreadAt E T y A (atG E u i)

omit tr in
theorem restrictedInput (hg : isRestriction E T s g) (_gg : graphOn E G m)
    (kids : ∀ i y, graphValue E G i y → E y s)
    (inp : Input E T A m G d u) : Sinputs E g A m G d u := by
  refine ⟨inp.1,?_⟩
  rintro i y z ⟨hy,hz⟩
  rw [← readEq inp.1.1 hz]
  exact (restrictedRead Z hg _ _ _).mpr ⟨kids i y hy,inp.2 i y hy⟩

theorem relLaw (model : SstructureOn E f p d c h j)
    (ev : Sevaluation E a r o l n v d c h j T) (hx : E x a)
    (hs : Skids E a r x s) (ta : finiteSeq E d v A)
    (tag : Sop2 E o x) (name : graphValue E n x z) (args : Sargs E l x m G)
    (gg : graphOn E G m) (kids : ∀ i y, graphValue E G i y → E y s ∧ E y b)
    (inp : Input E T A m G d u) :
    SholdsAt E T x A ↔ Spredicate E j z u := by
  obtain ⟨B,g,_,hg,_,eq⟩ := stepAt Z ev hx hs ta
  have tg := tagsEq Z tr (i := 2) tag
  have no0 : ¬ Sop0 E o x := fun h => (by decide : 2 ≠ 0) ((tg 0).mp h)
  have no1 : ¬ Sop1 E o x := fun h => (by decide : 2 ≠ 1) ((tg 1).mp h)
  have no3 : ¬ Sop3 E o x := fun h => (by decide : 2 ≠ 3) ((tg 3).mp h)
  have no4 : ¬ Sop4 E o x := fun h => (by decide : 2 ≠ 4) ((tg 4).mp h)
  have no5 : ¬ Sop5 E o x := fun h => (by decide : 2 ≠ 5) ((tg 5).mp h)
  have no6 : ¬ Sop6 E o x := fun h => (by decide : 2 ≠ 6) ((tg 6).mp h)
  have no7 : ¬ Sop7 E o x := fun h => (by decide : 2 ≠ 7) ((tg 7).mp h)
  have no8 : ¬ Sop8 E o x := fun h => (by decide : 2 ≠ 8) ((tg 8).mp h)
  simp only [Sclause,tag,no0,no1,no3,no4,no5,no6,no7,no8,
    false_and,true_and,or_false,false_or,existsConst model.1] at eq
  rw [eq]
  constructor
  · rintro ⟨m',G',u',z',args',inp',name',rel⟩
    obtain ⟨rfl,rfl⟩ := argsEq Z tr args args'
    cases uniq tr.names name name'
    have eu : u' = u := by
      apply graphExt Z inp'.1.1 inp.1.1
      intro i hi
      have hy := readG gg hi
      obtain ⟨ys,yb⟩ := kids _ _ hy
      exact (termUnique Z tr model ev ((hs _).mp ys).1 yb ta).unique
        ((restrictedRead Z hg _ _ _).mp (inp'.2 _ _ _ ⟨hy,readG inp'.1.1 hi⟩)).2 (inp.2 _ _ hy)
    exact eu ▸ rel
  · exact fun rel => ⟨m,G,u,z,args,restrictedInput Z hg gg (fun i y hy => (kids i y hy).1) inp,name,rel⟩

end

-- Truth conditions for equality, Boolean operations and quantifier blocks.
section

variable {d c g A z t e F G L : M}
variable (tr : Tree E k f p a r v o l n b)
include tr

def BlockPred (E : M → M → Prop) (v d A b T y : M) :=
  ∃ w, finiteSeq E d v w ∧ SagreeOff E A w b ∧ SholdsAt E T y w

def BlockFail (E : M → M → Prop) (v d A b T y : M) :=
  ∃ w, finiteSeq E d v w ∧ SagreeOff E A w b ∧ ¬ SholdsAt E T y w

theorem equalLaw (model : SstructureOn E f p d c h j)
    (ev : Sevaluation E a r o l n v d c h j T) (hx : E x a)
    (hs : Skids E a r x s) (ta : finiteSeq E d v A)
    (tag : Sop3 E o x) (args : Sargs E l x y z) (ys : E y s) (yb : E y b) (zs : E z s) (zb : E z b)
    (h1 : SreadAt E T y A u) (h2 : SreadAt E T z A t) :
    SholdsAt E T x A ↔ u = t := by
  obtain ⟨B,g,hb,hg,_,eq⟩ := stepAt Z ev hx hs ta
  have tg := tagsEq Z tr (i := 3) tag
  have no0 : ¬ Sop0 E o x := fun h => (by decide : 3 ≠ 0) ((tg 0).mp h)
  have no1 : ¬ Sop1 E o x := fun h => (by decide : 3 ≠ 1) ((tg 1).mp h)
  have no2 : ¬ Sop2 E o x := fun h => (by decide : 3 ≠ 2) ((tg 2).mp h)
  have no4 : ¬ Sop4 E o x := fun h => (by decide : 3 ≠ 4) ((tg 4).mp h)
  have no5 : ¬ Sop5 E o x := fun h => (by decide : 3 ≠ 5) ((tg 5).mp h)
  have no6 : ¬ Sop6 E o x := fun h => (by decide : 3 ≠ 6) ((tg 6).mp h)
  have no7 : ¬ Sop7 E o x := fun h => (by decide : 3 ≠ 7) ((tg 7).mp h)
  have no8 : ¬ Sop8 E o x := fun h => (by decide : 3 ≠ 8) ((tg 8).mp h)
  simp only [Sclause,tag,no0,no1,no2,no4,no5,no6,no7,no8,
    false_and,true_and,or_false,false_or,existsConst model.1] at eq
  rw [eq]
  constructor
  · rintro ⟨y',z',w,args',hy,hz⟩
    obtain ⟨rfl,rfl⟩ := argsEq Z tr args args'
    exact ((termUnique Z tr model ev ((hs y).mp ys).1 yb ta).unique h1
      ((restrictedRead Z hg _ _ _).mp hy).2).trans
      ((termUnique Z tr model ev ((hs z).mp zs).1 zb ta).unique
        ((restrictedRead Z hg _ _ _).mp hz).2 h2)
  · rintro rfl
    exact ⟨y,z,u,args,(restrictedRead Z hg _ _ _).mpr ⟨ys,h1⟩,
      (restrictedRead Z hg _ _ _).mpr ⟨zs,h2⟩⟩

theorem negLaw (model : SstructureOn E f p d c h j)
    (ev : Sevaluation E a r o l n v d c h j T) (hx : E x a)
    (hs : Skids E a r x s) (ta : finiteSeq E d v A)
    (tag : Sop4 E o x) (one : ∀ z, E z s ↔ z = y) :
    SholdsAt E T x A ↔ ¬ SholdsAt E T y A := by
  obtain ⟨B,g,hb,hg,_,eq⟩ := stepAt Z ev hx hs ta
  have tg := tagsEq Z tr (i := 4) tag
  have no0 : ¬ Sop0 E o x := fun h => (by decide : 4 ≠ 0) ((tg 0).mp h)
  have no1 : ¬ Sop1 E o x := fun h => (by decide : 4 ≠ 1) ((tg 1).mp h)
  have no2 : ¬ Sop2 E o x := fun h => (by decide : 4 ≠ 2) ((tg 2).mp h)
  have no3 : ¬ Sop3 E o x := fun h => (by decide : 4 ≠ 3) ((tg 3).mp h)
  have no5 : ¬ Sop5 E o x := fun h => (by decide : 4 ≠ 5) ((tg 5).mp h)
  have no6 : ¬ Sop6 E o x := fun h => (by decide : 4 ≠ 6) ((tg 6).mp h)
  have no7 : ¬ Sop7 E o x := fun h => (by decide : 4 ≠ 7) ((tg 7).mp h)
  have no8 : ¬ Sop8 E o x := fun h => (by decide : 4 ≠ 8) ((tg 8).mp h)
  simp only [Sclause,tag,no0,no1,no2,no3,no5,no6,no7,no8,
    false_and,true_and,or_false,false_or,existsConst model.1] at eq
  rw [eq]
  exact not_congr (oneChildTruth Z hg one A)

theorem conjLaw (model : SstructureOn E f p d c h j)
    (ev : Sevaluation E a r o l n v d c h j T) (hx : E x a)
    (hs : Skids E a r x s) (ta : finiteSeq E d v A)
    (tag : Sop5 E o x)  :
    SholdsAt E T x A ↔ ∀ y, E y s → SholdsAt E T y A := by
  obtain ⟨B,g,hb,hg,_,eq⟩ := stepAt Z ev hx hs ta
  have tg := tagsEq Z tr (i := 5) tag
  have no0 : ¬ Sop0 E o x := fun h => (by decide : 5 ≠ 0) ((tg 0).mp h)
  have no1 : ¬ Sop1 E o x := fun h => (by decide : 5 ≠ 1) ((tg 1).mp h)
  have no2 : ¬ Sop2 E o x := fun h => (by decide : 5 ≠ 2) ((tg 2).mp h)
  have no3 : ¬ Sop3 E o x := fun h => (by decide : 5 ≠ 3) ((tg 3).mp h)
  have no4 : ¬ Sop4 E o x := fun h => (by decide : 5 ≠ 4) ((tg 4).mp h)
  have no6 : ¬ Sop6 E o x := fun h => (by decide : 5 ≠ 6) ((tg 6).mp h)
  have no7 : ¬ Sop7 E o x := fun h => (by decide : 5 ≠ 7) ((tg 7).mp h)
  have no8 : ¬ Sop8 E o x := fun h => (by decide : 5 ≠ 8) ((tg 8).mp h)
  simp only [Sclause,tag,no0,no1,no2,no3,no4,no6,no7,no8,
    false_and,true_and,or_false,false_or,existsConst model.1] at eq
  rw [eq]
  obtain ⟨_,_,_,_,tb⟩ := ev
  constructor
  · intro h y hy
    have e := (restrictedValue Z hg _ _).mpr ⟨hy,readG tb.1 ((hs y).mp hy).1⟩
    obtain ⟨z,hz⟩ := h y ⟨_,e⟩
    exact ⟨z,((restrictedRead Z hg _ _ _).mp hz).2⟩
  · rintro h y ⟨t,ht⟩
    have hy := ((restrictedValue Z hg _ _).mp ht).1
    obtain ⟨z,hz⟩ := h y hy
    exact ⟨z,(restrictedRead Z hg _ _ _).mpr ⟨hy,hz⟩⟩

theorem disjLaw (model : SstructureOn E f p d c h j)
    (ev : Sevaluation E a r o l n v d c h j T) (hx : E x a)
    (hs : Skids E a r x s) (ta : finiteSeq E d v A)
    (tag : Sop6 E o x)  :
    SholdsAt E T x A ↔ ∃ y, E y s ∧ SholdsAt E T y A := by
  obtain ⟨B,g,hb,hg,_,eq⟩ := stepAt Z ev hx hs ta
  have tg := tagsEq Z tr (i := 6) tag
  have no0 : ¬ Sop0 E o x := fun h => (by decide : 6 ≠ 0) ((tg 0).mp h)
  have no1 : ¬ Sop1 E o x := fun h => (by decide : 6 ≠ 1) ((tg 1).mp h)
  have no2 : ¬ Sop2 E o x := fun h => (by decide : 6 ≠ 2) ((tg 2).mp h)
  have no3 : ¬ Sop3 E o x := fun h => (by decide : 6 ≠ 3) ((tg 3).mp h)
  have no4 : ¬ Sop4 E o x := fun h => (by decide : 6 ≠ 4) ((tg 4).mp h)
  have no5 : ¬ Sop5 E o x := fun h => (by decide : 6 ≠ 5) ((tg 5).mp h)
  have no7 : ¬ Sop7 E o x := fun h => (by decide : 6 ≠ 7) ((tg 7).mp h)
  have no8 : ¬ Sop8 E o x := fun h => (by decide : 6 ≠ 8) ((tg 8).mp h)
  simp only [Sclause,tag,no0,no1,no2,no3,no4,no5,no7,no8,
    false_and,true_and,or_false,false_or,existsConst model.1] at eq
  rw [eq]
  exact someChild Z hg A

theorem exLaw (model : SstructureOn E f p d c h j)
    (ev : Sevaluation E a r o l n v d c h j T) (hx : E x a)
    (hs : Skids E a r x s) (ta : finiteSeq E d v A)
    (tag : Sop7 E o x) (one : ∀ z, E z s ↔ z = y) (name : graphValue E n x z) :
    SholdsAt E T x A ↔ BlockPred E v d A z T y := by
  obtain ⟨B,g,hb,hg,_,eq⟩ := stepAt Z ev hx hs ta
  have tg := tagsEq Z tr (i := 7) tag
  have no0 : ¬ Sop0 E o x := fun h => (by decide : 7 ≠ 0) ((tg 0).mp h)
  have no1 : ¬ Sop1 E o x := fun h => (by decide : 7 ≠ 1) ((tg 1).mp h)
  have no2 : ¬ Sop2 E o x := fun h => (by decide : 7 ≠ 2) ((tg 2).mp h)
  have no3 : ¬ Sop3 E o x := fun h => (by decide : 7 ≠ 3) ((tg 3).mp h)
  have no4 : ¬ Sop4 E o x := fun h => (by decide : 7 ≠ 4) ((tg 4).mp h)
  have no5 : ¬ Sop5 E o x := fun h => (by decide : 7 ≠ 5) ((tg 5).mp h)
  have no6 : ¬ Sop6 E o x := fun h => (by decide : 7 ≠ 6) ((tg 6).mp h)
  have no8 : ¬ Sop8 E o x := fun h => (by decide : 7 ≠ 8) ((tg 8).mp h)
  simp only [Sclause,tag,no0,no1,no2,no3,no4,no5,no6,no8,
    false_and,true_and,or_false,false_or,existsConst model.1] at eq
  rw [eq]
  constructor
  · rintro ⟨w,hw,⟨z',hz,off⟩,t⟩
    cases uniq tr.names name hz
    exact ⟨w,(hb w).mp hw,off,(oneChildTruth Z hg one w).mp t⟩
  · rintro ⟨w,hw,off,t⟩
    exact ⟨w,(hb w).mpr hw,⟨z,name,off⟩,(oneChildTruth Z hg one w).mpr t⟩

theorem allLaw (model : SstructureOn E f p d c h j)
    (ev : Sevaluation E a r o l n v d c h j T) (hx : E x a)
    (hs : Skids E a r x s) (ta : finiteSeq E d v A)
    (tag : Sop8 E o x) (one : ∀ z, E z s ↔ z = y) (name : graphValue E n x z) :
    SholdsAt E T x A ↔ ¬ BlockFail E v d A z T y := by
  obtain ⟨B,g,hb,hg,_,eq⟩ := stepAt Z ev hx hs ta
  have tg := tagsEq Z tr (i := 8) tag
  have no0 : ¬ Sop0 E o x := fun h => (by decide : 8 ≠ 0) ((tg 0).mp h)
  have no1 : ¬ Sop1 E o x := fun h => (by decide : 8 ≠ 1) ((tg 1).mp h)
  have no2 : ¬ Sop2 E o x := fun h => (by decide : 8 ≠ 2) ((tg 2).mp h)
  have no3 : ¬ Sop3 E o x := fun h => (by decide : 8 ≠ 3) ((tg 3).mp h)
  have no4 : ¬ Sop4 E o x := fun h => (by decide : 8 ≠ 4) ((tg 4).mp h)
  have no5 : ¬ Sop5 E o x := fun h => (by decide : 8 ≠ 5) ((tg 5).mp h)
  have no6 : ¬ Sop6 E o x := fun h => (by decide : 8 ≠ 6) ((tg 6).mp h)
  have no7 : ¬ Sop7 E o x := fun h => (by decide : 8 ≠ 7) ((tg 7).mp h)
  simp only [Sclause,tag,no0,no1,no2,no3,no4,no5,no6,no7,
    false_and,true_and,false_or,existsConst model.1] at eq
  rw [eq]
  constructor
  · rintro h ⟨w,hw,off,t⟩
    exact t ((oneChildTruth Z hg one w).mp (h w ⟨(hb w).mpr hw,z,name,off⟩))
  · rintro no w ⟨hw,z',hz,off⟩
    cases uniq tr.names name hz
    apply (oneChildTruth Z hg one w).mpr
    exact byContradiction fun hn => no ⟨w,(hb w).mp hw,off,hn⟩

end

-- Gather the sections representing the arguments of a symbol.
section

variable {d c g A z t e F G L : M}

structure Context (E : M → M → Prop) (k I U D C H J S Q π f p a r v o l n b h j T W : M) : Prop where
  base : Base E k I U
  quot : QuotientData E I U D S Q π
  prod : ProductData E I U f p C H J S Q π h j
  fac : Factors E I f p D C H J
  tree : Tree E k f p a r v o l n b
  top : Sevaluation E a r o l n v Q (atG E π C) h j T
  each : ∀ i, E i I → Sevaluation E a r o l n v (atG E D i) (atG E C i)
    (atG E H i) (atG E J i) (atG E W i)

def Reads (E : M → M → Prop) (I S π v T W u x y : M) :=
  E y S ∧ (∀ i, E i I → SreadAt E (atG E W i) x (Los.row E v u i) (atG E y i)) ∧
    SreadAt E T x (project E π v u) (atG E π y)

def Good (E : M → M → Prop) (I U S π v b T W x : M) :=
  ∀ u, finiteSeq E S v u →
    (E x b → ∃ y, Reads E I S π v T W u x y) ∧
    (¬ E x b → (SholdsAt E T x (project E π v u) ↔
      Large E I U fun i => SholdsAt E (atG E W i) x (Los.row E v u i)))

theorem goodDef (I U S π v b T W : M) : Unary E (Good E I U S π v b T W) := by
  unfold Unary Good Reads Large SholdsAt SreadAt project Los.row
  defin

variable (ctx : Context E k I U D C H J S Q π f p a r v o l n b h j T W)
include ctx

theorem gather (tu : finiteSeq E S v u) (gg : graphOn E G m)
    (kids : ∀ i y, graphValue E G i y → E y a ∧ E y b)
    (ih : ∀ i y, graphValue E G i y → ∃ z, Reads E I S π v T W u y z) :
    ∃ w, finiteSeq E S m w ∧ Input E T (project E π v u) m G Q (project E π m w) ∧
      ∀ i, E i I → Input E (atG E W i) (Los.row E v u i) m G (atG E D i) (Los.row E m w i) := by
  let P := fun i z => Reads E I S π v T W u (atG E G i) z
  have un (i) (hi : E i m) : ∃! z, P i z := by
    have e := readG gg hi
    obtain ⟨ya,yb⟩ := kids _ _ e
    obtain ⟨z,hz⟩ := ih _ _ e
    refine ⟨z,hz,?_⟩
    intro w hw
    apply graphExt Z ((ctx.quot.1 w).mp hw.1).1 ((ctx.quot.1 z).mp hz.1).1
    intro j hj
    exact (termUnique Z ctx.tree (ctx.fac j hj) (ctx.each j hj) ya yb
      (rowSeq Z ctx.quot tu hj)).unique (hw.2.1 j hj) (hz.2.1 j hj)
  obtain ⟨w,gw,t⟩ := build Z m P (by unfold Binary P Reads SreadAt Los.row project; defin) un
  have tw := seqOf (a := S) gw fun i hi => (t i hi).1
  refine ⟨w,tw,⟨projSeq Z ctx.quot tw,?_⟩,fun i hi => ⟨rowSeq Z ctx.quot tw hi,?_⟩⟩
  · intro i y hy
    rw [← readEq gg hy,(projTab Z π m w).2 i (dom gg hy)]
    exact (t i (dom gg hy)).2.2
  · intro z y hy
    rw [← readEq gg hy,(rowTab Z m w i).2 z (dom gg hy)]
    exact (t z (dom gg hy)).2.1 i hi

omit ctx in
theorem varRead (ev : Sevaluation E a r o l n v d c h j T) (hx : E x a)
    (ta : finiteSeq E d v A) (tag : Sop0 E o x) (name : graphValue E n x z)
    (hz : E z v) : SreadAt E T x A (atG E A z) := by
  obtain ⟨B,w,hB,rw,tb⟩ := ev
  obtain ⟨s,g,t,_,_,ht,step⟩ := tb.2 x hx
  exact (computation Z rw tb.1 ht step ((hB A).mpr ta) (seqRead ta hz)).mpr
    (.inl ⟨tag,z,name,readG ta.1 hz⟩)

omit ctx in
theorem appRead (ev : Sevaluation E a r o l n v d c h j T) (hx : E x a)
    (ta : finiteSeq E d v A) (tag : Sop1 E o x) (name : graphValue E n x z)
    (args : Sargs E l x m G) (gg : graphOn E G m)
    (kids : ∀ i y, graphValue E G i y → E y a ∧ graphValue E r y x ∧ E y b)
    (inp : Input E T A m G d u) (yd : E y d) (op : Soperation E h c z u y) :
    SreadAt E T x A y := by
  obtain ⟨B,w,hB,rw,tb⟩ := ev
  obtain ⟨s,g,t,hs,hg,ht,step⟩ := tb.2 x hx
  have sub := fun i y hy => (hs y).mpr ⟨(kids i y hy).1,(kids i y hy).2.1⟩
  exact (computation Z rw tb.1 ht step ((hB A).mpr ta) yd).mpr
    (.inr (.inl ⟨tag,m,G,u,z,args,restrictedInput Z hg gg sub inp,name,op⟩))

def Below (E : M → M → Prop) (I U S π a r v b T W x : M) :=
  ∀ y, E y a → graphValue E r y x → Good E I U S π v b T W y

theorem terms (hx : E x a) (ih : Below E I U S π a r v b T W x)
    (tu : finiteSeq E S v u) (ht : E x b) : ∃ y, Reads E I S π v T W u x y := by
  rcases ctx.tree.terms x hx ht with ⟨tag,z,name,hz⟩|⟨tag,z,m,G,name,fs,args,gg,kids⟩
  · refine ⟨_,seqRead tu hz,fun i hi => ?_,?_⟩
    · have e := (rowTab Z v u i).2 z hz
      dsimp only at e
      exact e ▸
        varRead Z (ctx.each i hi) hx (rowSeq Z ctx.quot tu hi) tag name hz
    · have e := (projTab Z π v u).2 z hz
      dsimp only at e
      exact e ▸ varRead Z ctx.top hx (projSeq Z ctx.quot tu) tag name hz
  · obtain ⟨w,tw,inp,each⟩ := gather Z ctx tu gg
      (fun i y e => ⟨(kids i y e).1,(kids i y e).2.2⟩) (by
        intro i y e
        obtain ⟨ya,yr,yb⟩ := kids i y e
        exact (ih y ya yr u tu).1 yb)
    obtain ⟨y,hy,cy,op⟩ := ctx.prod.op z m fs w tw
    exact ⟨y,hy,fun i hi => appRead Z (ctx.each i hi) hx (rowSeq Z ctx.quot tu hi)
      tag name args gg kids (each i hi) (((ctx.quot.1 y).mp hy).2 i hi) (cy i hi),
      appRead Z ctx.top hx (projSeq Z ctx.quot tu) tag name args gg kids inp (projMem ctx.quot hy) op⟩

end

-- Transfer each connective and rule out a minimal failing occurrence.
section

variable (ctx : Context E k I U D C H J S Q π f p a r v o l n b h j T W)
include ctx

theorem kidsSmall (hs : Skids E a r x s) : Sshort E k s := by
  obtain ⟨d,hd,hc⟩ := smaller Z ctx.base.ac ctx.base.init ctx.tree.small
    (inclusionInjection Z (a := s) fun z hz => ((hs z).mp hz).1)
  exact ⟨d,(sizeRealize E (fun z : Bool => if z then d else s) false true).2.1.mp hc,hd⟩

def AtRow (E : M → M → Prop) (W v u i y : M) :=
  SholdsAt E (atG E W i) y (Los.row E v u i)

omit ctx in
theorem rowDef (W v u y : M) : Unary E fun i => AtRow E W v u i y := by
  unfold Unary AtRow SholdsAt SreadAt Los.row
  defin

theorem disjTransfer (hs : Skids E a r x s)
    (ih : ∀ y, E y s → (SholdsAt E T y (project E π v u) ↔
      Large E I U fun i => AtRow E W v u i y)) :
    (∃ y, E y s ∧ SholdsAt E T y (project E π v u)) ↔
      Large E I U (fun i => ∃ y, E y s ∧ AtRow E W v u i y) := by
  have un := largeAll Z ctx.base (kidsSmall Z ctx hs) (fun i y => ¬ AtRow E W v u i y)
    (by unfold Binary AtRow SholdsAt SreadAt Los.row; defin)
  apply not_iff_not.mp
  rw [← largeNot Z ctx.base.ultra (by unfold Unary AtRow SholdsAt SreadAt Los.row; defin)]
  have e : (Large E I U fun i => ¬ ∃ y, E y s ∧ AtRow E W v u i y) ↔
      Large E I U (fun i => ∀ y, E y s → ¬ AtRow E W v u i y) :=
    largeCongr fun _ _ => by simp only [not_exists,not_and]
  rw [e,un]
  simp only [not_exists,not_and]
  exact forall_congr' fun y => forall_congr' fun hy =>
    (not_congr (ih y hy)).trans (largeNot Z ctx.base.ultra (rowDef Z W v u y)).symm

theorem forms (hx : E x a) (ih : Below E I U S π a r v b T W x)
    (tu : finiteSeq E S v u) (ht : ¬ E x b) :
    SholdsAt E T x (project E π v u) ↔ Large E I U fun i => AtRow E W v u i x := by
  obtain ⟨s,hs,form⟩ := ctx.tree.forms x hx ht
  have sub y (hy : E y s) := ih y ((hs y).mp hy).1 ((hs y).mp hy).2
  have top := projSeq Z ctx.quot tu
  have each := fun i hi => rowSeq Z ctx.quot tu (i := i) hi
  have tr := ctx.tree
  have md := ctx.prod.model
  rcases form with ⟨tag,z,m,G,name,ps,args,gg,kids⟩|⟨tag,y,z,args,ys,yb,zs,zb⟩|⟨fo,logical⟩
  · obtain ⟨w,tw,inp,ei⟩ := gather Z ctx tu gg
      (fun i y e => ⟨((hs y).mp (kids i y e).1).1,(kids i y e).2⟩)
      (fun i y e => (sub y (kids i y e).1 u tu).1 (kids i y e).2)
    refine (relLaw Z tr md ctx.top hx hs top tag name args gg kids inp).trans
      ((ctx.prod.rel z m ps w tw).trans (largeCongr ?_))
    exact fun i hi => (relLaw Z tr (ctx.fac i hi) (ctx.each i hi) hx hs (each i hi)
      tag name args gg kids (ei i hi)).symm
  · obtain ⟨Y,hy,ry,py⟩ := (sub y ys u tu).1 yb
    obtain ⟨Z',hz,rz,pz⟩ := (sub z zs u tu).1 zb
    refine (equalLaw Z tr md ctx.top hx hs top tag args ys yb zs zb py pz).trans
      ((quotientEq Z ctx.base.ultra ctx.quot hy hz).trans (largeCongr ?_))
    exact fun i hi => (equalLaw Z tr (ctx.fac i hi) (ctx.each i hi) hx hs (each i hi)
      tag args ys yb zs zb (ry i hi) (rz i hi)).symm
  have step (y) (hy : E y s) (w) (tw : finiteSeq E S v w) :=
    (sub y hy w tw).2 (fo y hy)
  rcases logical with ⟨tag,y,one⟩|tag|tag|⟨tags,y,one⟩
  · refine (negLaw Z tr md ctx.top hx hs top tag one).trans
      ((not_congr (step y ((one y).mpr rfl) u tu)).trans
        ((largeNot Z ctx.base.ultra (rowDef Z W v u y)).symm.trans (largeCongr ?_)))
    exact fun i hi => (negLaw Z tr (ctx.fac i hi) (ctx.each i hi) hx hs (each i hi) tag one).symm
  · have un := largeAll Z ctx.base (kidsSmall Z ctx hs) (AtRow E W v u)
      (by unfold Binary AtRow SholdsAt SreadAt Los.row; defin)
    refine (conjLaw Z tr md ctx.top hx hs top tag).trans
      (Iff.trans (forall_congr' fun y => forall_congr' fun hy => step y hy u tu)
        (un.symm.trans (largeCongr ?_)))
    exact fun i hi => (conjLaw Z tr (ctx.fac i hi) (ctx.each i hi) hx hs (each i hi) tag).symm
  · refine (disjLaw Z tr md ctx.top hx hs top tag).trans
      ((disjTransfer Z ctx (u := u) hs (fun y hy => step y hy u tu)).trans (largeCongr ?_))
    exact fun i hi => (disjLaw Z tr (ctx.fac i hi) (ctx.each i hi) hx hs (each i hi) tag).symm
  obtain ⟨z,name,_⟩ := tr.names.1.2 x hx
  have st := step y ((one y).mpr rfl)
  rcases tags with tag|tag
  · have ex := block Z ctx.base ctx.quot tu z (SholdsAt E T y)
      (fun i w => SholdsAt E (atG E W i) y w)
      (by unfold Binary SholdsAt SreadAt; defin) st
    refine (exLaw Z tr md ctx.top hx hs top tag one name).trans (ex.trans (largeCongr ?_))
    exact fun i hi => (exLaw Z tr (ctx.fac i hi) (ctx.each i hi) hx hs (each i hi) tag one name).symm
  · have ex := block Z ctx.base ctx.quot tu z (fun w => ¬ SholdsAt E T y w)
      (fun i w => ¬ SholdsAt E (atG E W i) y w)
      (by unfold Binary SholdsAt SreadAt; defin) (fun w tw =>
        (not_congr (st w tw)).trans (largeNot Z ctx.base.ultra (rowDef Z W v w y)).symm)
    refine (allLaw Z tr md ctx.top hx hs top tag one name).trans
      ((not_congr ex).trans ((largeNot Z ctx.base.ultra ?_).symm.trans (largeCongr ?_)))
    · unfold Unary Witness SagreeOff Los.row SholdsAt SreadAt
      defin
    · exact fun i hi => (allLaw Z tr (ctx.fac i hi) (ctx.each i hi) hx hs (each i hi) tag one name).symm

theorem transfer (x : M) (hx : E x a) : Good E I U S π v b T W x := by
  obtain ⟨bad,cut⟩ := sep Z a (fun y => ¬ Good E I U S π v b T W y)
    (goodDef Z I U S π v b T W).notD
  by_contra no
  obtain ⟨z,hz,minimal⟩ := ctx.tree.wf bad ⟨fun y hy => ((cut y).mp hy).1,
    x,(cut x).mpr ⟨hx,no⟩⟩
  obtain ⟨za,fail⟩ := (cut z).mp hz
  have ih : Below E I U S π a r v b T W z := fun y ya yr =>
    byContradiction fun h => minimal y ((cut y).mpr ⟨ya,h⟩) yr
  exact fail fun _ tu => ⟨terms Z ctx za ih tu,forms Z ctx za ih tu⟩

end

omit Z in
theorem regularChange {α : Type} (env : α → M) (i : α)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => env i)) :
    isInitial E (env i) ∧ satisfies E (Core.uncountableRegular i) env := by
  let _ := interpret E
  simp only [Core.satisfies,Core.uncountableRegular,Core.bex,existClause,Formula.realize_inf,
    memReal,rOmega,Option.elim] at hk ⊢
  obtain ⟨reg,w⟩ := hk
  obtain ⟨ic,cf⟩ := (cofinalRealize E (fun _ => env i) () ()).2.2.mp reg
  have hi := (sizeRealize E (fun _ => env i) () ()).2.2.2.mp ic
  exact ⟨hi.1,(cofinalRealize E env i i).2.2.mpr
    ⟨(sizeRealize E env i i).2.2.2.mpr hi,cf⟩,w⟩

omit Z in
theorem readTable {d c : M} (ev : Sevaluation E a r o l n v d c h j T)
    (rd : SreadAt E T x u y) : graphValue E (atG E T x) u y := by
  obtain ⟨_,_,_,_,tb⟩ := ev
  obtain ⟨g,hg,e⟩ := rd
  rwa [readEq tb.1 hg]

end
end IL
open Core Core.Los Truth IL
open Specs.JointFoundations.FND02 in
theorem infinitaryLos : Specs.JointFoundations.FND02.infinitaryLos_type.{w} := by
  intro M _ E zfc k I U hk _ hu complete f p sg D C H J gd gc _ _ fa
  have Z : modelsZF E := fun σ h => zfc σ ((memZFC _).mpr (.inr h))
  have ac : AC E := zfc _ ((memZFC _).mpr (.inl rfl))
  have base : Base E k I U := ⟨ac,(regularChange (fun _ => k) () hk).1,hu,complete⟩
  have fac : Factors E I f p D C H J := fun i hi =>
    (rstructureOn 0 1 2 3 4 5 ![f,p,atG E D i,atG E C i,atG E H i,atG E J i]).mp (fa i hi)
  have sig : Ssignature E k f p := (rsignature 0 1 2 ![k,f,p]).mp sg
  obtain ⟨S,Q,π,q⟩ := quotientExists Z ac U gd (fun i hi no => no _ (fac i hi).1)
  have cs := (q.1 C).mpr ⟨gc,fun i hi => (fac i hi).1⟩
  obtain ⟨h,j,pr⟩ := productExists Z base q fac sig cs
  refine ⟨S,Q,π,h,j,q,cs,?_,fun _ _ t => tupleLift Z ac hu q t,?_,?_,?_⟩
  · exact (rstructureOn 0 1 2 3 4 5 ![f,p,Q,atG E π C,h,j]).mpr pr.model
  · intro s m hs u tu
    obtain ⟨y,hy,each,op⟩ := pr.op s m hs u tu
    refine ⟨y,hy,?_,?_⟩
    · intro i hi
      simp only [infOp,Core.satisfies,roperation]
      exact each i hi
    · simp only [infOp,Core.satisfies,roperation]
      exact op
  · intro s m hs u tu
    simp only [infRel,Core.satisfies,rpredicate]
    exact pr.rel s m hs u tu
  intro a r t v o l n b e he
  let env : Fin 12 → M := ![k,f,p,a,r,t,v,o,l,n,b,e]
  have small := infinitarySize E Z ac env 0 1 2 3 4 5 6 7 8 9 10 11
    (regularChange env 0 hk).2 he
  have tr : Tree E k f p a r v o l n b :=
    IL.parse Z env 0 1 2 3 4 5 6 7 8 9 10 11 ((rshort 0 3 env).mp small) he
  obtain ⟨T,ev,_⟩ := evalExists Z tr.wf o l n v Q (atG E π C) h j
  obtain ⟨W,gw,each⟩ := familyTables Z tr.wf I o l n v D C H J
  have ctx : IL.Context E k I U D C H J S Q π f p a r v o l n b h j T W :=
    ⟨base,q,pr,fac,tr,ev,each⟩
  refine ⟨T,W,?_,gw,?_,?_⟩
  · simp only [evalAt,Core.satisfies,revaluation]
    exact ev
  · intro i hi
    simp only [evalAt,Core.satisfies,revaluation]
    exact each i hi
  intro x hx u tu
  obtain ⟨term,form⟩ := IL.transfer Z ctx x hx u tu
  constructor
  · intro tx
    obtain ⟨y,hy,coord,top⟩ := term tx
    exact ⟨y,hy,fun i hi => readTable (each i hi) (coord i hi),readTable ev top⟩
  · intro fx
    simp only [infHolds,Core.satisfies,rholdsAt]
    exact form fx

end JointFoundations.FND02
