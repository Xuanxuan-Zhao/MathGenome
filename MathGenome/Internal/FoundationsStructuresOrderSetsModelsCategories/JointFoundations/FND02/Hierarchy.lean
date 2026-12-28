import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Hierarchy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ConstructibleDefs
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Core.Constructible
open Omega Truth Codes Codes.Grid OrdinalRec Recursion
open private extSet two power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private voidEq nextEq noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private closureIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M}
  {D : Machine E o} {P : Programs} {α : Type} {u b : Bool} {a m d e r : M}
local notation "Z" => D.ops.zero
local notation "N" => Num E o
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

private theorem exactSpec (v : α → M) (p : Form (Option α)) (x : α) :
    satisfies E (exactSet p x) v ↔ ∀ y, E y (v x) ↔ satisfies E p (fun i => i.elim y v) :=
  (graphLogic E v id (mem x x) (mem x x) (mem x x) x p p).2.2.2.2.2.2.2.2.2.2.1

private theorem singleSpec (v : α → M) (x y : α) :
    satisfies E (unordered x x y) v ↔ ∀ t, E t (v y) ↔ t = v x := by
  simp only [unordered,sat_all,sat_iff,sat_or,sat_eq,memClause,Option.elim,or_self]

private def Edges (E : M → M → Prop) (m e : M) :=
  ∀ p, E p e ↔ ∃ x, E x m ∧ ∃ y, E y m ∧ E x y ∧ kuratowski E x y p

private theorem edgesSpec (v : α → M) (x y : α) :
    satisfies E (membershipEdges x y) v ↔ Edges E (v x) (v y) := by
  simp only [membershipEdges,exactSpec,sat_bex,sat_inf,memClause,sat_pair,Option.elim,Edges]

private theorem edgesEx (H : modelsZF E) (m : M) : ∃! e, Edges E m e := by
  obtain ⟨q,hq,_⟩ := existsProduct E H m m
  let p : Form (Option (Fin 1)) :=
    bex (some 0) (bex (some (some 0)) (mem v1 v0 ⊓ pair v1 v0 v2))
  obtain ⟨e,he,_⟩ := exactSubset E H p ![m] q
  have h : Edges E m e := by
    intro t
    rw [he]
    simp only [p,sat_bex,sat_inf,memClause,sat_pair,Option.elim]
    refine ⟨And.right,fun w => ⟨?_,w⟩⟩
    obtain ⟨x,hx,y,hy,_,k⟩ := w
    exact (hq t).mpr ⟨x,hx,y,hy,k⟩
  exact ⟨e,h,fun f hf => extSet H fun t => (hf t).trans (h t).symm⟩

private def Pad (E : M → M → Prop) (o z m k t x s : M) :=
  (finiteSeq E m o s ∧ graphValue E s z x) ∧
  ∀ i, E i o → ∃ j, E j o ∧ nextSet E i j ∧
    ((E i k ∧ ∃ y, E y m ∧ graphValue E t i y ∧ graphValue E s j y) ∨
      (¬ E i k ∧ graphValue E s j x))

variable (C : Context D P)
include C

private theorem padSpec (v : α → M) (w z l k t x s : α) :
    satisfies E (padded w z l k t x s) v ↔ Pad E (v w) (v z) (v l) (v k) (v t) (v x) (v s) := by
  simp only [padded,sat_inf,satMap C,sat_eval,ball,sat_all,sat_imp,sat_bex,
    Compiler.sat_succ,sat_or,sat_not,memClause,Option.elim,Pad]

private theorem satSpec (b : Bool) (v : α → M) (l f j c s : α) :
    satisfies E (satisfaction P b l f j c s) v ↔ TrueAt E P b (v l) (v f) (v j) (v c) (v s) := by
  unfold satisfaction TrueAt
  rw [sat_inf,structSpec,withOmega C,satisfaction,sat_inf,structSpec,withOmega C]
  apply and_congr_right
  intro h
  rw [atTrue C b _ _ _ _ _ _ _ _ (by rfl) (by rfl) (by exact h),atTrue C b _ _ _ _ _ _ _ _ (by rfl) (by rfl) (by exact h)]
  rfl

private def SyntaxOK (D : Machine E o) (b : Bool) (k c : N) :=
  D.accepts b D.ops.zero c ∧ ¬ E (D.ops.succ k).val (width D c).val

private theorem syntaxSpec (b : Bool) (v : α → M) (w z i j : α) (k c : N)
    (hw : v w = o) (hz : v z = D.ops.zero.val) (hi : v i = k.val) (hj : v j = c.val) :
    satisfies E (sectionSyntax P b w z i j) v ↔ SyntaxOK D b k c := by
  have hv : satisfies E (validAt P b w z z j) v ↔ D.accepts b Z c :=
    accepts_clause C.R b v w z z j Z c hw hz hz hj
  have R := C.R (.test .width) Z Z c
  simp only [sectionSyntax,sat_inf,memClause,hv,sat_bex,Compiler.sat_succ,sat_not,
    test,show @Truth.operation = @call from rfl,call_clause,Option.elim,hw,hz,hi,hj,
    k.property,c.property,true_and,subEx (E := E) (o := o),nextSpec C,R,Machine.exec,
    Subtype.val_inj,exists_eq_left,SyntaxOK,Truth.width]

private def Section (D : Machine E o) (P : Programs) (b : Bool) (m e r y : M) :=
  ∃ k c : N, SyntaxOK D b k c ∧ ∃ t, finiteSeq E m k.val t ∧
    ∀ x, E x y ↔ E x m ∧ ∃ s, Pad E o D.ops.zero.val m k.val t x s ∧ TrueAt E P b m e r c.val s

private theorem sectionSpec (b : Bool) (v : α → M) (w z l f j y : α)
    (hw : v w = o) (hz : v z = D.ops.zero.val) :
    satisfies E (definableSection P b w z l f j y) v ↔ Section D P b (v l) (v f) (v j) (v y) := by
  simp only [definableSection,sat_bex,Option.elim,hw,subEx (E := E) (o := o),sat_inf,
    sat_ex,satMap C,sectionAt,exactSpec,memClause,padSpec C,satSpec C,hz,Section]
  refine exists_congr fun k => exists_congr fun c => and_congr_left' ?_
  apply syntaxSpec C
  all_goals first | exact hw | exact hz | rfl

private def Collected (D : Machine E o) (P : Programs) (b : Bool) (m r d : M) :=
  ∃ e, Edges E m e ∧ ∀ y, E y d ↔ Section D P b m e r y

private theorem collectSpec (b : Bool) (v : α → M) (l j y : α) :
    satisfies E (collect P b l j y) v ↔ Collected D P b (v l) (v j) (v y) := by
  rw [collect,withOmega C]
  simp only [sat_ex,sat_inf,edgesSpec,exactSpec,Option.elim,Collected]
  refine exists_congr fun e => and_congr_right' (forall_congr' fun x => iff_congr Iff.rfl ?_)
  apply sectionSpec C <;> rfl

omit C in
private theorem sectionSub {y : M} (h : Section D P b m e r y) : setIncl E y m := by
  obtain ⟨_,_,_,_,_,q⟩ := h
  exact fun x hx => ((q x).mp hx).1

private theorem collectEx (b : Bool) (m r : M) : ∃! d, Collected D P b m r d := by
  obtain ⟨e,he,ue⟩ := edgesEx C.H m
  obtain ⟨w,hw⟩ := power C.H m
  let p : Form (Option (Fin 5)) :=
    definableSection P b (some 0) (some 1) (some 2) (some 3) (some 4) none
  let v := ![o,D.ops.zero.val,m,e,r]
  obtain ⟨d,hd,_⟩ := exactSubset E C.H p v w
  have q (x : M) : E x d ↔ Section D P b m e r x := by
    rw [hd]
    have h := sectionSpec C b (fun i : Option (Fin 5) => i.elim x v)
      (some 0) (some 1) (some 2) (some 3) (some 4) none rfl rfl
    exact ⟨fun g => h.mp g.2,fun g => ⟨(hw x).mpr (sectionSub g),h.mpr g⟩⟩
  refine ⟨d,⟨e,he,q⟩,?_⟩
  rintro y ⟨f,hf,h⟩
  obtain rfl := ue f hf
  exact extSet C.H fun x => (h x).trans (q x).symm

private def SliceFor (E : M → M → Prop) (b : Bool) (a m r : M) :=
  if b then ∀ x, E x r ↔ E x m ∧ E x a else r = m

private theorem stepClause (b : Bool) (v : α → M) (j l y : α) :
    satisfies E (step P (param b j) l y) v ↔
      (voidSet E (v l) ∧ ∀ t, E t (v y) ↔ t = v l) ∨
      (¬ voidSet E (v l) ∧ ∃ r, SliceFor E b (v j) (v l) r ∧ Collected D P b (v l) r (v y)) := by
  cases b <;> simp [param,step,defGraph,defUnaryGraph,sat_or,sat_inf,sat_empty,
    singleSpec,sat_not,sat_ex,slice,exactSpec,memClause,collectSpec C,Option.elim,SliceFor]

private theorem stepReal (b : Bool) (v : α → M) (j l y : α) :
    satisfies E (step P (param b j) l y) v ↔ operation E P b (v j) (v l) (v y) :=
  (stepClause C b v j l y).trans (stepClause C b ![v j,v l,v y] 0 1 2).symm

omit C in
private theorem sliceEx (H : modelsZF E) (b : Bool) (a m : M) : ∃! r, SliceFor E b a m r := by
  cases b
  · exact ⟨m,rfl,fun _ h => h⟩
  · exact exactSubset E H (mem none (some 0)) ![a] m

theorem operationExists (b : Bool) (a m : M) : ∃! d, operation E P b a m d := by
  have spec (d : M) := stepClause C b ![a,m,d] 0 1 2
  change ∀ d, operation E P b a m d ↔ (voidSet E m ∧ ∀ t, E t d ↔ t = m) ∨
    (¬ voidSet E m ∧ ∃ r, SliceFor E b a m r ∧ Collected D P b m r d) at spec
  simp only [spec]
  by_cases h : voidSet E m
  · obtain ⟨d,hd⟩ := two C.H m m
    have q (x) := (hd x).trans (iff_of_eq (or_self _))
    refine ⟨d,.inl ⟨h,q⟩,?_⟩
    rintro y (⟨_,hy⟩|⟨n,_⟩)
    · exact extSet C.H fun x => (hy x).trans (q x).symm
    · exact (n h).elim
  obtain ⟨r,hr,ur⟩ := sliceEx C.H b a m
  obtain ⟨d,hd,ud⟩ := collectEx C b m r
  refine ⟨d,.inr ⟨h,r,hr,hd⟩,?_⟩
  rintro y (⟨n,_⟩|⟨_,s,hs,hy⟩)
  · exact (h n).elim
  · exact ud y (ur s hs ▸ hy)

open private emptySeq makeSeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
local notation "η" => D.ops.num

private theorem accepted (b : Bool) {n} (p : L.BoundedFormula α n) (f : α → ℕ) :
    D.accepts b (η n) (η (code (tree f p))) := by
  obtain ⟨h,g⟩ := plain f p
  exact (C.Lw.accept_num ..).mpr ((treeAgreement.2.2 ..).mpr
    ⟨_,rfl,h,.inr (g.resolve_left (by decide))⟩)

-- Forget the extra predicate for standard formulas of the pure language.
private theorem forget {s R T : M} (hr : Graph D b m e r R) (ht : Graph D false m e m T)
    (hs : finiteSeq E m o s) {n} (p : L.BoundedFormula α n) (f : α → ℕ)
    (h : M) (hh : finiteSeq E m (η n).val h) :
    Holds E R (η (code (tree f p))).val s h ↔ Holds E T (η (code (tree f p))).val s h := by
  have unfoldNode {j : Bool} {a q g : M} {l : ℕ} (hq : Graph D j m e a q)
      (hg : finiteSeq E m (η l).val g) (t x y : ℕ) (ha : D.accepts j (η l) (η (node t x y))) :
      Holds E q (η (node t x y)).val s g ↔ Branch D m e a q (η l) s g (η t) (η x) (η y) := by
    rw [holdsStep C hq ha hs hg,show η (node t x y) = D.ops.mkNode (η t) (η x) (η y) by
      rw [Ops.mkNode,C.Lw.standardPair,C.Lw.standardPair]; rfl,nodeBranch C]
  induction p generalizing h with
  | falsum => exact iff_of_false (botFalse C hr s h) (botFalse C ht s h)
  | equal x y =>
    have l := accepted C b (.equal x y) f
    have j := accepted C false (.equal x y) f
    simp only [tree,code] at l j ⊢
    rw [unfoldNode hr hh _ _ _ l,unfoldNode ht hh _ _ _ j]
    simp [Branch,C.Lw.inject.eq_iff]
  | rel x y =>
    have l := accepted C b (.rel x y) f
    have j := accepted C false (.rel x y) f
    simp only [tree,code] at l j ⊢
    rw [unfoldNode hr hh _ _ _ l,unfoldNode ht hh _ _ _ j]
    simp [Branch,C.Lw.inject.eq_iff]
  | imp x y ix iy =>
    have l := accepted C b (.imp x y) f
    have j := accepted C false (.imp x y) f
    simp only [tree,code] at l j ⊢
    rw [unfoldNode hr hh _ _ _ l,unfoldNode ht hh _ _ _ j]
    simp [Branch,C.Lw.inject.eq_iff,ix h hh,iy h hh]
  | @all k x ih =>
    have l := accepted C b (.all x) f
    have j := accepted C false (.all x) f
    simp only [tree,code] at l j ⊢
    rw [unfoldNode hr hh _ _ _ l,unfoldNode ht hh _ _ _ j]
    simp [Branch,C.Lw.inject.eq_iff]
    refine forall_congr' fun v => forall_congr' fun hv => exists_congr fun g => and_congr_right fun hg => ih g ?_
    obtain ⟨w,⟨hw,fw⟩,_⟩ := (((finiteSequences E C.H o C.ho m).2 _ (η k).property).2 h hh).2.2
      v hv _ (C.Lw.next (η k))
    have eq : g = w := extSet C.H fun z => (hg z).trans (hw z).symm
    exact eq.symm ▸ fw

private theorem padOne {x y t : M} (hx : E x m) (hy : E y m)
    (ht : graphValue E t (η 0).val y) : ∃ s, Pad E o (η 0).val m (η 1).val t x s := by
  let p : Form (Option (Option (Fin 3))) :=
    (eq v1 (some (some 0)) ⊓ eq v0 (some (some 1))) ⊔
    ((eq v1 (some (some 0))).not ⊓ eq v0 (some (some 2)))
  let v := ![(η 1).val,y,x]
  have spec (i z : M) : instanceRel E p v i z ↔
      (i = (η 1).val ∧ z = y) ∨ (i ≠ (η 1).val ∧ z = x) := by
    simp only [instanceRel,p,sat_or,sat_inf,sat_eq,sat_not,Option.elim]
    rfl
  have total (i : M) (_ : E i o) : ∃! z, instanceRel E p v i z := by
    by_cases h : i = (η 1).val <;> simp [spec,h]
  obtain ⟨s,⟨hs,hv⟩,_⟩ := exactGraph E C.H p v o total
  have get (i : N) (h : i.val ≠ (η 1).val) :=
    (hv i.val x).mpr ⟨i.property,(spec _ _).mpr (.inr ⟨h,rfl⟩)⟩
  refine ⟨s,⟨⟨hs,?_⟩,get (η 0) (fun h => absurd (C.Lw.inject (Subtype.ext h)) (by decide))⟩,?_⟩
  · intro i z h
    rcases (spec i z).mp ((hv i z).mp h).2 with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption
  intro i hi
  let n : N := ⟨i,hi⟩
  refine ⟨_,(D.ops.succ n).property,C.Lw.next n,?_⟩
  by_cases h : E i (η 1).val
  · have he := ((C.Lw.next (η 0) i).mp h).resolve_left (C.Lw.empty i)
    subst i
    exact .inl ⟨h,y,hy,ht,(hv _ _).mpr ⟨(η 1).property,(spec _ _).mpr (.inl ⟨rfl,rfl⟩)⟩⟩
  · refine .inr ⟨h,get _ (fun he => h ?_)⟩
    rw [← he]
    exact (C.Lw.next n i).mpr (.inr rfl)

private theorem standardSection (ok : StructureOK E b m e r) (edges : Edges E m e)
    (p : TupleForm 2) {y : M} (hy : E y m)
    (spec : ∀ x, E x d ↔ ∃ hx : E x m, inside E {z | E z m} p ![⟨x,hx⟩,⟨y,hy⟩]) :
    Section D P b m e r d := by
  let c := code (tree Fin.val p)
  have syn : SyntaxOK D b (η 1) (η c) := by
    refine ⟨accepted C b p Fin.val,?_⟩
    change ¬ E (η 2).val (D.compute .width (η 0) (η 0) (η c)).val
    rw [C.Lw.compute_num,C.Lw.lt_num,not_lt]
    simpa only [sectionCode,Nat.unpair_pair,c] using (tuple_section 1 p).2.2
  obtain ⟨t,ht,vt⟩ := makeSeq C (m := m) (n := 1) (fun _ => ⟨y,hy⟩)
  have ty : graphValue E t (η 0).val y := vt 0
  refine ⟨_,_,syn,t,ht,?_⟩
  have plainOK : StructureOK E false m e m := ⟨ok.1,ok.2.1,fun _ _ h => h⟩
  obtain ⟨R,hr,_⟩ := graphExists C b m e r
  obtain ⟨T,hT,_⟩ := graphExists C false m e m
  have edge (x y : {z // E z m}) : graphValue E e x.val y.val ↔ E x.val y.val := by
    constructor
    · rintro ⟨q,hq,h⟩
      obtain ⟨i,_,j,_,hij,k⟩ := (edges q).mp hq
      obtain ⟨ex,ey⟩ := (pairEquality E C.H _ _ _ _ _ _ h k).mp rfl
      rwa [ex,ey]
    · intro h
      obtain ⟨q,hq,_⟩ := pairExists E C.H x.val y.val
      exact ⟨q,(edges q).mpr ⟨_,x.property,_,y.property,h,hq⟩,hq⟩
  intro x
  have agree (hx : E x m) (s : M) (hs : Pad E o (η 0).val m (η 1).val t x s) :
      TrueAt E P b m e r (η c).val s ↔ inside E {z | E z m} p ![⟨x,hx⟩,⟨y,hy⟩] := by
    erw [trueSpec C ok hr,forget C hr hT hs.1.1 p Fin.val _ (emptySeq C m),
      ← trueSpec C plainOK hT]
    apply standardSat E C.H o C.ho D P C.Lw C.R m e plainOK _ edge p Fin.val _ s hs.1.1
    intro i
    fin_cases i
    · exact hs.1.2
    obtain ⟨j,_,hj,q⟩ := hs.2 _ (η 0).property
    have je := nextEq C.H hj (C.Lw.next (η 0))
    subst j
    have h01 := (C.Lw.lt_num 0 1).mpr (by decide)
    obtain ⟨_,z,_,hz,vs⟩ := q.resolve_right (fun a => a.1 h01)
    obtain rfl := (ht.1.1.2 _ h01).unique hz ty
    exact vs
  rw [spec]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨s,hs⟩ := padOne C hx hy ty
    exact ⟨hx,s,hs,(agree hx s hs).mpr h⟩
  · rintro ⟨hx,s,hs,h⟩
    exact ⟨hx,(agree hx s hs).mp h⟩

omit C in
private theorem heightEx (H : modelsZF E) (m : M) : ∃ h, height E m h := by
  obtain ⟨h,hh,_⟩ := exactSubset E H (n := 0) (ordinal none) Fin.elim0 m
  exact ⟨h,fun x => (hh x).trans (and_congr_right' (ordinalRealize E _ none).2.1)⟩

omit C in
private theorem heightOrd (H : modelsZF E) {h : M} (hm : Core.transSet E m)
    (hh : height E m h) : isOrdSet E h := by
  refine ⟨?_,ordinalsWellOrdered H fun x hx => ((hh x).mp hx).2⟩
  intro x hx y hy
  obtain ⟨xm,xo⟩ := (hh x).mp hx
  exact (hh y).mpr ⟨hm x xm y hy,ordMember xo hy⟩

omit C in
private theorem boundedDelta (x : α) : DeltaZero (boundedOrdinal x) := by
  have t {β : Type} (i : β) : DeltaZero (membershipTransitive i) :=
    .ball i (.ball _ (.mem _ _))
  exact .imp (.imp (t x) (.imp (.ball x (t _)) .bot)) .bot

private theorem operationFacts (h : operation E P b a m d) :
    (∀ x, E x d → setIncl E x m) ∧ E m d ∧
    (Core.transSet E m → setIncl E m d ∧ ∀ j, height E m j → E j d) := by
  rcases (stepClause C b ![a,m,d] 0 1 2).mp h with ⟨h0,q⟩ | ⟨ne,l,hl,f,hf,q⟩
  · change voidSet E m at h0
    change ∀ x, E x d ↔ x = m at q
    refine ⟨fun x hx => (by rw [(q x).mp hx]; exact fun _ => id),
      (q m).mpr rfl,fun _ => ⟨fun x hx => (h0 x hx).elim,?_⟩⟩
    intro j hj
    exact (q j).mpr (extSet C.H fun x => ⟨fun h => ((hj x).mp h).1,fun h => (h0 x h).elim⟩)
  change ∀ x, E x d ↔ Section D P b m f l x at q
  have ok : StructureOK E b m f l := by
    refine ⟨ne,?_,?_⟩
    · intro p hp
      obtain ⟨x,hx,y,hy,_,ht⟩ := (hf p).mp hp
      exact ⟨x,hx,y,hy,ht⟩
    · intro hb
      subst b
      exact fun x hx => ((hl x).mp hx).1
  obtain ⟨y,hy⟩ := not_forall.mp ok.1
  have ym := Classical.not_not.mp hy
  refine ⟨fun x hx => sectionSub ((q x).mp hx),(q m).mpr (standardSection C ok hf (eq 0 0) ym ?_),?_⟩
  · exact fun x => ⟨fun hx => ⟨hx,rfl⟩,fun h => h.1⟩
  intro hm
  constructor
  · intro z hz
    exact (q z).mpr (standardSection C ok hf (mem 0 1) hz fun x =>
      ⟨fun hx => ⟨hm z hz x hx,hx⟩,fun ⟨_,hx⟩ => hx⟩)
  · intro j hj
    apply (q j).mpr
    apply standardSection C ok hf (boundedOrdinal 0) ym
    intro x
    rw [hj]
    have abs (hx : E x m) :
        inside E {z | E z m} (boundedOrdinal (0 : Fin 2)) ![⟨x,hx⟩,⟨y,ym⟩] ↔ isOrdSet E x := by
      let v : Fin 2 → {z // E z m} := ![⟨x,hx⟩,⟨y,ym⟩]
      exact (deltaZeroAbsolute E {z | E z m} (fun i j h k => hm j k i h) _
        (boundedDelta 0) v).trans ((ordinalBoundedTest E C.H (Subtype.val ∘ v) 0).symm.trans
          (ordinalRealize E _ _).2.1)
    exact ⟨fun h => ⟨h.1,(abs h.1).mpr h.2⟩,fun ⟨hx,t⟩ => ⟨hx,(abs hx).mp t⟩⟩

theorem operationLaws (b : Bool) (a : M) : OperationLaws E P b a := by
  intro m
  refine ⟨operationExists C b a m,?_⟩
  intro d hd
  obtain ⟨sub,md,f⟩ := operationFacts C hd
  refine ⟨sub,md,?_⟩
  intro hm
  obtain ⟨inc,add⟩ := f hm
  obtain ⟨j,hj⟩ := heightEx C.H m
  obtain ⟨k,hk⟩ := heightEx C.H d
  have jo := heightOrd C.H hm hj
  refine ⟨inc,fun x hx y hy => inc y (sub x hx y hy),j,k,hj,jo,add j hj,hk,?_⟩
  intro x
  rw [hk]
  constructor
  · rintro ⟨xd,xo⟩
    apply (ordinalComparison E C.H x j xo jo).2.2.2.1.mp
    exact fun y hy => (hj y).mpr ⟨sub x xd y hy,ordMember xo hy⟩
  · rintro (hx|rfl)
    · exact ⟨inc x ((hj x).mp hx).1,ordMember jo hx⟩
    · exact ⟨add _ hj,jo⟩

omit C
variable {i j k x y z f g : M}
private def Start (E : M → M → Prop) (u : Bool) (a y : M) :=
  if u then ∃ s, (∀ t, E t s ↔ t = a) ∧ Core.closureGraph E s y
  else voidSet E y

private theorem startSpec (v : α → M) (u : Bool) (a y : α) :
    satisfies E (initial (param u a) y) v ↔ Start E u (v a) (v y) := by
  cases u
  · exact sat_empty v y
  · simp only [param,ite_true,initial,sat_ex,sat_inf,singleSpec,Option.elim,Start]
    refine exists_congr fun s => and_congr_right' ?_
    exact (TCClause E _ _ _).trans (closureIff _ _).symm

private theorem startEx (C : Context D P) (u : Bool) (a : M) :
    ∃! y, Start E u a y := by
  cases u
  · exact ⟨_,C.Lw.empty,fun _ h => voidEq C.H h C.Lw.empty⟩
  obtain ⟨s,y,hs,hy,_⟩ := singletonClosure E C.H a
  refine ⟨y,⟨s,hs,hy⟩,?_⟩
  rintro z ⟨t,ht,hz⟩
  have eq := extSet C.H fun x => (ht x).trans (hs x).symm
  subst t
  exact (closureExists E C.H s).unique hz hy

private theorem startProperties (h : Start E u a m) :
    Core.transSet E m ∧ (if u then Start E true a m ∧ E a m else voidSet E m) := by
  cases u
  · exact ⟨fun x hx => (show voidSet E m from h) x hx |>.elim,h⟩
  refine ⟨?_,h,?_⟩
  all_goals
    obtain ⟨s,hs,q⟩ := h
    have w := ((closureIff s m).mp q).1
    first | exact w.1 | exact w.2 a ((hs a).mpr rfl)

private def UnionBelow (E : M → M → Prop) (F : M → M → Prop) (i y : M) :=
  ∀ t, E t y ↔ ∃ j, E j i ∧ ∃ m, F j m ∧ E t m

private def Clause (E : M → M → Prop) (P : Programs) (u b : Bool)
    (a : M) (F : M → M → Prop) (i y : M) :=
  ((voidSet E i ∧ Start E u a y) ∨
    ∃ j, E j i ∧ nextSet E j i ∧ ∃ m, F j m ∧ operation E P b a m y) ∨
  (limitAt E i ∧ UnionBelow E F i y)

private theorem clauseCongr {F G : M → M → Prop}
    (h : ∀ j, E j i → ∀ m, F j m ↔ G j m) :
    Clause E P u b a F i y ↔ Clause E P u b a G i y := by
  have aux (q : M → Prop) :
      (∃ j, E j i ∧ ∃ m, F j m ∧ q m) ↔ ∃ j, E j i ∧ ∃ m, G j m ∧ q m :=
    exists_congr fun j => and_congr_right fun hj => exists_congr fun m =>
      and_congr_left' (h j hj m)
  exact or_congr (or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj =>
    and_congr_right' (exists_congr fun m => and_congr_left' (h j hj m))))
    (and_congr_right' (forall_congr' fun _ => iff_congr Iff.rfl (aux _)))

omit [Nonempty M] in
private theorem nextIn (h : nextSet E j i) : E j i := (h j).mpr (.inr rfl)

private theorem prevEq (H : modelsZF E) (hi : isOrdSet E i)
    (hj : nextSet E j i) (hk : nextSet E k i) : j = k := by
  rcases (hk j).mp (nextIn hj) with h|h
  · rcases (hj k).mp (nextIn hk) with v|v
    · exact (noLoop H j ((ordMember hi (nextIn hj)).1 k v j h)).elim
    · exact v.symm
  · exact h

private theorem ordSpec (v : α → M) (i : α) :
    satisfies E (ordinal i) v ↔ isOrdSet E (v i) := (ordinalRealize E v i).2.1

private theorem limSpec (v : α → M) (i : α) :
    satisfies E (nonzeroLimit i) v ↔ isOrdSet E (v i) ∧ limitAt E (v i) := by
  simp only [nonzeroLimit,ordinalZero,ordinalSucc,sat_inf,ordSpec,sat_not,sat_empty,
    sat_bex,Compiler.sat_succ,Option.elim,and_assoc,limitAt]
  exact and_congr_right' (and_congr_right' (not_congr (exists_congr fun j =>
    ⟨And.right,fun h => ⟨nextIn h,h⟩⟩)))

private theorem supSpec (v : α → M) (f i y : α) :
    satisfies E (ordinalSupBelow (graphRel f) i y) v ↔
      UnionBelow E (graphValue E (v f)) (v i) (v y) := by
  let _ := interpret E
  simp only [ordinalSupBelow,sat_all,sat_iff,sat_bex,sat_ex,sat_inf,memClause,Option.elim,
    relAt,UnionBelow]
  refine forall_congr' fun t => iff_congr Iff.rfl (exists_congr fun j =>
    and_congr_right' (exists_congr fun x => and_congr_left' ?_))
  unfold satisfies
  rw [Formula.realize_relabel]
  exact sat_eval _ _ _ _

private theorem paramMap {β : Type} (b : Bool) (a : α) (f : α → β) :
    (param b a).map f = param b (f a) := by cases b <;> rfl

include C
private theorem ruleSpec (v : α → M) (u b : Bool) (a f i y : α) (hi : isOrdSet E (v i)) :
    satisfies E (stageRule P (param u a) (param b a) f i y) v ↔
    Clause E P u b (v a) (graphValue E (v f)) (v i) (v y) := by
  simp only [stageRule,sat_or,sat_inf,ordinalZero,sat_empty,startSpec,sat_bex,
    ordinalSucc,Compiler.sat_succ,sat_ex,sat_eval,paramMap,stepReal C,Option.elim,limSpec,supSpec,
    Clause]
  simp only [hi,true_and]

private def rule (P : Programs) (u b : Bool) : Rule 1 :=
  stageRule P (param u (some (some (some 0)))) (param b (some (some (some 0)))) v1 v2 v0

private theorem ruleReal (u b : Bool) (a f i y : M) (hi : isOrdSet E i) :
    ruleValue E (rule P u b) ![a] i f y ↔ Clause E P u b a (graphValue E f) i y :=
  ruleSpec C (fun l : Option (Option (Option (Fin 1))) => l.elim y (fun j => j.elim f (fun k => k.elim i ![a]))) u b
    (some (some (some 0))) v1 v2 v0 hi

private theorem ruleTotal (u b : Bool) (a : M) : OrdinalRec.total E (rule P u b) ![a] := by
  intro i hi f hf
  simp only [ruleReal C u b a f i _ hi]
  by_cases h0 : voidSet E i
  · obtain ⟨y,hy,uy⟩ := startEx C u a
    refine ⟨y,.inl (.inl ⟨h0,hy⟩),?_⟩
    rintro z ((⟨_,hz⟩|⟨j,hj,_⟩)|⟨hl,_⟩)
    · exact uy z hz
    · exact (h0 j hj).elim
    · exact (hl.1 h0).elim
  by_cases h : ∃ j, nextSet E j i
  · obtain ⟨j,hj⟩ := h
    obtain ⟨m,hm,um⟩ := hf.1.2 j (nextIn hj)
    obtain ⟨y,hy,uy⟩ := operationExists C b a m
    refine ⟨y,.inl (.inr ⟨j,nextIn hj,hj,m,hm,hy⟩),?_⟩
    rintro z ((⟨hz,_⟩|⟨k,_,hk,n,hn,hz⟩)|⟨hl,_⟩)
    · exact (h0 hz).elim
    · obtain rfl := prevEq C.H hi hk hj
      obtain rfl := um n hn
      exact uy z hz
    · exact (hl.2 ⟨j,hj⟩).elim
  obtain ⟨r,hr,_⟩ := existsRange E C.H f
  obtain ⟨y,hy⟩ := unionSet C.H r
  have q : UnionBelow E (graphValue E f) i y := by
    intro t
    rw [hy]
    constructor
    · rintro ⟨m,hm,ht⟩
      obtain ⟨j,hj⟩ := (hr m).mp hm
      exact ⟨j,(hf.1.1 j).mpr ⟨m,hj⟩,m,hj,ht⟩
    · rintro ⟨j,_,m,hj,ht⟩
      exact ⟨m,(hr m).mpr ⟨j,hj⟩,ht⟩
  refine ⟨y,.inr ⟨⟨h0,h⟩,q⟩,?_⟩
  rintro z ((⟨hz,_⟩|⟨j,_,hj,_⟩)|⟨_,hz⟩)
  · exact (h0 hz).elim
  · exact (h ⟨j,hj⟩).elim
  · exact extSet C.H fun t => (hz t).trans (q t).symm

omit C in
private theorem graphSpec (v : α → M) (f i : α) :
    satisfies E (functionGraph f i) v ↔ graphOn E (v f) (v i) :=
  (graphFormulas E v f i i).2.2.1

private theorem segmentSpec (u b : Bool) (a f k : M) (hk : isOrdSet E k) :
    onSegment E (rule P u b) ![a] k f ↔ graphOn E f k ∧
      ∀ i, E i k → ∃ y, graphValue E f i y ∧ Clause E P u b a (graphValue E f) i y := by
  refine and_congr_right' (forall_congr' fun i => forall_congr' fun hi => ?_)
  have rest {g : M} (hg : isRestriction E f i g) (y : M) :
      ruleValue E (rule P u b) ![a] i g y ↔ Clause E P u b a (graphValue E f) i y := by
    rw [ruleReal C u b a g i y (ordMember hk hi)]
    apply clauseCongr
    intro j hj m
    exact ⟨fun ⟨p,hp,l⟩ => ⟨p,((hg p).mp hp).1,l⟩,
      fun ⟨p,hp,l⟩ => ⟨p,(hg p).mpr ⟨hp,j,hj,m,l⟩,l⟩⟩
  constructor
  · rintro ⟨g,hg,y,hy,q⟩
    exact ⟨y,hy,(rest hg y).mp q⟩
  · rintro ⟨y,hy,q⟩
    obtain ⟨g,hg,_⟩ := existsRestriction E C.H f i
    exact ⟨g,hg,y,hy,(rest hg y).mpr q⟩

omit C in
private theorem nextOrd (H : modelsZF E) (hi : isOrdSet E i) (hk : nextSet E i k) :
    isOrdSet E k := by
  have ord (x) (hx : E x k) : isOrdSet E x := by
    rcases (hk x).mp hx with h|rfl
    · exact ordMember hi h
    · exact hi
  refine ⟨?_,ordinalsWellOrdered H ord⟩
  intro x hx y hy
  apply (hk y).mpr
  rcases (hk x).mp hx with h|rfl
  · exact .inl (hi.1 x h y hy)
  · exact .inl hy

omit C in
private theorem nextEx (H : modelsZF E) (i : M) : ∃ k, nextSet E i k := by
  obtain ⟨s,hs⟩ := two H i i
  obtain ⟨p,hp⟩ := two H i s
  obtain ⟨k,hk⟩ := unionSet H p
  refine ⟨k,fun x => (hk x).trans ?_⟩
  constructor
  · rintro ⟨y,hy,hx⟩
    rcases (hp y).mp hy with rfl|rfl
    · exact .inl hx
    · exact .inr (((hs x).mp hx).elim id id)
  · rintro (h|rfl)
    · exact ⟨i,(hp i).mpr (.inl rfl),h⟩
    · exact ⟨s,(hp s).mpr (.inr rfl),(hs _).mpr (.inl rfl)⟩

private theorem hierarchySpec (v : α → M) (u b : Bool) (a i f : α) :
    satisfies E (Constructible.hierarchyGraph P (param u a) (param b a) i f) v ↔
    isOrdSet E (v i) ∧ ∃ k, nextSet E (v i) k ∧ onSegment E (rule P u b) ![v a] k (v f) := by
  simp only [Constructible.hierarchyGraph,sat_inf,ordSpec,sat_ex,Compiler.sat_succ,
    graphSpec,ball,sat_all,sat_imp,memClause,Option.elim,sat_eval,paramMap,and_assoc]
  refine and_congr_right fun hi => exists_congr fun k => and_congr_right fun hk => ?_
  have ko := nextOrd C.H hi hk
  rw [segmentSpec C u b _ _ _ ko]
  refine and_congr_right' (forall_congr' fun j => forall_congr' fun hj =>
    exists_congr fun y => and_congr_right' ?_)
  apply ruleSpec C
  exact ordMember ko hj

private theorem levelSpec (v : α → M) (u b : Bool) (a i m : α) :
    satisfies E (stage P (param u a) (param b a) i m) v ↔
      isOrdSet E (v i) ∧ ∃ k, nextSet E (v i) k ∧
        ∃ f, onSegment E (rule P u b) ![v a] k f ∧ graphValue E f (v i) (v m) := by
  simp only [stage,sat_ex,sat_inf,paramMap,hierarchySpec C,sat_eval,Option.elim]
  exact ⟨fun ⟨f,⟨h,k,hk,hf⟩,g⟩ => ⟨h,k,hk,f,hf,g⟩,
    fun ⟨h,k,hk,f,hf,g⟩ => ⟨f,⟨h,k,hk,hf⟩,g⟩⟩

private theorem levelReal (v : α → M) (u b : Bool) (a i m : α) :
    satisfies E (stage P (param u a) (param b a) i m) v ↔ level E P u b (v a) (v i) (v m) :=
  (levelSpec C v u b a i m).trans (levelSpec C ![v a,v i,v m] u b 0 1 2).symm

private structure Sequence (E : M → M → Prop) (P : Programs) (u b : Bool) (a : M) : Prop where
  unique : ∀ i, isOrdSet E i → ∃! m, level E P u b a i m
  ord : ∀ {i m}, level E P u b a i m → isOrdSet E i
  law : ∀ {i m}, level E P u b a i m → Clause E P u b a (level E P u b a) i m

private theorem sequenceEx (u b : Bool) (a : M) : Sequence E P u b a := by
  obtain ⟨q,hq⟩ := transfiniteRecursion.{w} (rule P u b)
  obtain ⟨sol,ex,ag,_⟩ := hq E C.H ![a] (ruleTotal C u b a)
  have agree (i m : M) : level E P u b a i m ↔ instanceRel E q ![a] i m := by
    have h := levelSpec C ![a,i,m] u b 0 1 2
    change level E P u b a i m ↔ isOrdSet E i ∧ ∃ k, nextSet E i k ∧
      ∃ f, onSegment E (rule P u b) ![a] k f ∧ graphValue E f i m at h
    rw [h]
    constructor
    · rintro ⟨hi,k,hk,f,hf,hm⟩
      exact ((ag k (nextOrd C.H hi hk) f hf i m).mp hm).2
    · intro hm
      have hi := sol.1 i m hm
      obtain ⟨k,hk⟩ := nextEx C.H i
      have ko := nextOrd C.H hi hk
      obtain ⟨f,hf,_⟩ := ex k ko
      exact ⟨hi,k,hk,f,hf,(ag k ko f hf i m).mpr ⟨nextIn hk,hm⟩⟩
  refine ⟨fun i hi => ?_,fun {i m} h => sol.1 i m ((agree i m).mp h),?_⟩
  · simp only [agree]
    exact (sol.2 i hi).1
  intro i m h
  have hm := (agree i m).mp h
  have hi := sol.1 i m hm
  obtain ⟨un,g,_,hg,y,hy,t⟩ := sol.2 i hi
  obtain rfl := un.unique hy hm
  exact (clauseCongr (fun j hj n => (hg j hj n).trans (agree j n).symm)).mp
    ((ruleReal C u b a g i y hi).mp t)

-- A single first-order induction predicate covers all lower levels.
private def Good (E : M → M → Prop) (P : Programs) (u b : Bool) (a i m : M) :=
  Core.transSet E m ∧ setIncl E i m ∧ (u = false → height E m i) ∧
    ∀ j, E j i → ∀ n, level E P u b a j n → E n m

private def goodForm (P : Programs) (u b : Bool) : Form (Option (Fin 1)) :=
  let a := some (some (0 : Fin 1))
  univ ((stage P (param u a) (param b a) v1 v0).imp
    (membershipTransitive v0 ⊓ subset v1 v0 ⊓
     (if u then eq v0 v0 else exactSet (mem v0 v1 ⊓ ordinal v0) v1) ⊓
     ball v1 (univ ((stage P (param u (some (some a))) (param b (some (some a))) v1 v0).imp
       (mem v0 v2)))))

omit C in
private theorem transSpec (v : α → M) (m : α) :
    satisfies E (membershipTransitive m) v ↔ Core.transSet E (v m) := by
  simp only [membershipTransitive,subset,ball,sat_all,sat_imp,memClause,Option.elim,
    Core.transSet,setIncl]

private theorem goodSpec (u b : Bool) (a i : M) :
    i ∈ classSet E ⟨1,goodForm P u b,![a]⟩ ↔
      ∀ m, level E P u b a i m → Good E P u b a i m := by
  change satisfies E (goodForm P u b) (fun j => j.elim i ![a]) ↔ _
  cases u <;> simp [goodForm,sat_all,sat_imp,levelReal C,sat_inf,transSpec,subset,ball,
    sat_eq,exactSpec,ordSpec,memClause,Option.elim,Good,setIncl,height,and_assoc]

omit C in
private theorem later (H : modelsZF E) (hi : isOrdSet E i) (hl : limitAt E i)
    (hj : E j i) : ∃ k, E k i ∧ E j k := by
  obtain ⟨k,hk⟩ := nextEx H j
  have ko := nextOrd H (ordMember hi hj) hk
  refine ⟨k,(ordinalComparison E H k i ko hi).2.2.2.2.mpr ⟨?_,?_⟩,nextIn hk⟩
  · intro x hx
    rcases (hk x).mp hx with h|rfl
    · exact hi.1 j hj x h
    · exact hj
  · rintro rfl
    exact hl.2 ⟨j,hk⟩

private theorem goodStep (s : Sequence E P u b a) (hi : isOrdSet E i)
    (ih : ∀ j, E j i → ∀ n, level E P u b a j n → Good E P u b a j n)
    (hm : level E P u b a i m) : Good E P u b a i m := by
  rcases s.law hm with ((⟨h0,base⟩|⟨j,hj,hnext,n,hn,hop⟩)|⟨hl,hlim⟩)
  · refine ⟨(startProperties base).1,fun x hx => (h0 x hx).elim,?_,
      fun j hj => (h0 j hj).elim⟩
    rintro rfl x
    exact ⟨fun h => (h0 x h).elim,fun h => ((show voidSet E m from base) x h.1).elim⟩
  · obtain ⟨tn,jn,ht,below⟩ := ih j hj n hn
    obtain ⟨_,mem,f⟩ := (operationLaws C b a n).2 m hop
    obtain ⟨inc,tm,h,k,hh,ho,hm',hk,succ⟩ := f tn
    have jo := ordMember hi hj
    refine ⟨tm,?_,?_,?_⟩
    · intro x hx
      rcases (hnext x).mp hx with xj|rfl
      · exact inc x (jn x xj)
      have le : setIncl E x h :=
        fun t tx => (hh t).mpr ⟨jn t tx,ordMember jo tx⟩
      rcases (ordinalComparison E C.H x h jo ho).2.2.2.1.mp le with xh|rfl
      · exact tm h hm' x xh
      · exact hm'
    · intro h0
      have he : h = j := extSet C.H fun t => (hh t).trans (ht h0 t).symm
      subst h
      exact nextEq C.H succ hnext ▸ hk
    · intro t ht' z hz
      rcases (hnext t).mp ht' with tj|rfl
      · exact inc z (below t tj z hz)
      · exact (s.unique _ jo).unique hn hz ▸ mem
  · have inc : setIncl E i m := by
      intro x hx
      obtain ⟨k,hk,xk⟩ := later C.H hi hl hx
      obtain ⟨n,hn,_⟩ := s.unique k (ordMember hi hk)
      exact (hlim x).mpr ⟨k,hk,n,hn,(ih k hk n hn).2.1 x xk⟩
    refine ⟨?_,inc,?_,?_⟩
    · intro x hx y hy
      obtain ⟨j,hj,n,hn,xn⟩ := (hlim x).mp hx
      exact (hlim y).mpr ⟨j,hj,n,hn,(ih j hj n hn).1 x xn y hy⟩
    · intro h0 x
      refine ⟨fun hx => ⟨inc x hx,ordMember hi hx⟩,?_⟩
      rintro ⟨xm,xo⟩
      obtain ⟨j,hj,n,hn,xn⟩ := (hlim x).mp xm
      exact hi.1 j hj x (((ih j hj n hn).2.2.1 h0 x).mpr ⟨xn,xo⟩)
    · intro j hj n hn
      obtain ⟨k,hk,jk⟩ := later C.H hi hl hj
      obtain ⟨z,hz,_⟩ := s.unique k (ordMember hi hk)
      exact (hlim n).mpr ⟨k,hk,z,hz,(ih k hk z hz).2.2.2 j jk n hn⟩

private theorem good (s : Sequence E P u b a) (hm : level E P u b a i m) :
    Good E P u b a i m := by
  let c : ClassCode M := ⟨1,goodForm P u b,![a]⟩
  have step (x) (hx : isOrdSet E x) (ih : ∀ t, E t x → t ∈ classSet E c) :
      x ∈ classSet E c :=
    (goodSpec C u b a x).mpr fun _ h =>
      goodStep C s hx (fun t ht => (goodSpec C u b a t).mp (ih t ht)) h
  exact (goodSpec C u b a i).mp (transfiniteInduction E C.H c step i (s.ord hm)) m hm

theorem hierarchyLaws (u b : Bool) (a : M) : HierarchyLaws E P u b a := by
  have s := sequenceEx C u b a
  refine ⟨s.unique,?_,?_,?_⟩
  · intro i m hm
    obtain ⟨tm,_,ht,below⟩ := good C s hm
    have hi := s.ord hm
    refine ⟨hi,tm,?_,?_,?_,ht⟩
    · intro h0
      rcases s.law hm with ((⟨_,hs⟩|⟨j,hj,_⟩)|⟨hl,_⟩)
      · cases u <;> exact (startProperties hs).2
      · exact (h0 j hj).elim
      · exact (hl.1 h0).elim
    · intro j n hj hn
      have nm := below j hj n hn
      refine ⟨tm n nm,nm,?_⟩
      intro hs
      rcases s.law hm with ((⟨h0,_⟩|⟨k,_,hk,z,hz,hop⟩)|⟨hl,_⟩)
      · exact (h0 j hj).elim
      · have eq := prevEq C.H hi hk hs
        subst k
        exact (s.unique j (ordMember hi hj)).unique hz hn ▸ hop
      · exact (hl.2 ⟨j,hs⟩).elim
    · intro hl
      rcases s.law hm with ((⟨h0,_⟩|⟨j,_,hj,_⟩)|⟨_,q⟩)
      · exact (hl.1 h0).elim
      · exact (hl.2 ⟨j,hj⟩).elim
      · exact q
  · intro x hx
    obtain ⟨k,hk⟩ := nextEx C.H x
    obtain ⟨m,hm,_⟩ := s.unique k (nextOrd C.H hx hk)
    exact ⟨k,m,hm,(good C s hm).2.1 x (nextIn hk)⟩
  · rintro x y ⟨i,m,hm,hy⟩ hx
    exact ⟨i,m,hm,(good C s hm).1 y hy x hx⟩

end JointFoundations.FND02.Core.Constructible

namespace JointFoundations.FND02
open Core.Constructible Core.Truth

theorem constructibleHierarchy : Specs.JointFoundations.FND02.constructibleHierarchy_type.{w} := by
  intro M _ E H o ho D P law rep a
  have C : Context D P := ⟨H,ho,law,rep⟩
  exact ⟨operationLaws C false a,operationLaws C true a,hierarchyLaws C false false a,
    hierarchyLaws C true false a,hierarchyLaws C false true a⟩

end JointFoundations.FND02
