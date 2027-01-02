import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentDiagram
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentExtender
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentUltrapower
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hulls
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PadCompression
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
open JointFoundations.FND02 Cardinal
namespace PC2D1.FND06.DescentDiagram
open Iteration FiniteClosure Mostowski PadCompression
universe u
noncomputable section
open private evalCollapse from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure

theorem Model.ext (M : Model.{u}) : Ext M.S := by
  intro x y h
  apply M.inj
  apply ZFSet.ext
  intro z
  rw [M.images,M.images]
  exact exists_congr fun i => and_congr_left fun _ => h i

theorem Model.wf (M : Model.{u}) : WellFounded M.S.r :=
  Subrelation.wf (r := InvImage (· < ·) (fun x => (M.val x).rank))
    (fun h => ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr h))
    (InvImage.wf _ wellFounded_lt)

theorem present (b : ZFSet.{u}) (tr : b.IsTransitive) (ne : ∃ x, x ∈ b) :
    ∃ M : Model.{u}, M.set = b := by
  let X := Shrink.{u} (↥b)
  let e : X ≃ ↥b := (equivShrink _).symm
  let v : X → ZFSet.{u} := fun x => (e x).val
  obtain ⟨x,hx⟩ := ne
  let S : Stage := ⟨X,⟨e.symm ⟨x,hx⟩⟩,fun i j => v i ∈ v j⟩
  have onto : ∀ y, y ∈ b ↔ ∃ i, v i = y := by
    intro y
    constructor
    · intro hy
      exact ⟨e.symm ⟨y,hy⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  have im : Images S.r v := by
    intro i y
    constructor
    · intro hy
      obtain ⟨j,rfl⟩ := (onto y).mp (tr _ (e i).property hy)
      exact ⟨j,hy,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact hj
  refine ⟨⟨S,v,im,fun _ _ h => e.injective (Subtype.ext h)⟩,?_⟩
  exact ZFSet.ext fun y => ZFSet.mem_range.trans (onto y).symm

/-- All the parameters are included simultaneously, with no requirement
that they be hereditarily countable. -/
theorem hullFor {ι : Type} [Countable ι] (f : ι → ZFSet.{u}) :
    ∃ h : Hull.{u}, ∀ i, ∃ z, h.Lifts z (f i) := by
  let θ := Order.succ (ZFSet.range f).rank
  have incl (i) : f i ∈ ZFSet.vonNeumann θ :=
    ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem (ZFSet.mem_range_self (f := f) i)).trans
      (Order.lt_succ _))
  obtain ⟨V,hV⟩ := present _ (ZFSet.isTransitive_vonNeumann θ)
    ⟨ZFSet.range f,ZFSet.mem_vonNeumann.mpr (Order.lt_succ _)⟩
  have incl' (i) : ∃ x, V.val x = f i :=
    ZFSet.mem_range.mp (show f i ∈ V.set from hV.symm ▸ incl i)
  choose g hg using incl'
  obtain ⟨s,ne,hs,b,_,el⟩ := Hulls.membershipHull V.S.r (Set.range g)
  let := ne
  obtain ⟨wf,ext⟩ := Hulls.inherited V.S.r V.wf V.ext s el
  obtain ⟨_,c,iso,im,_⟩ := Mostowski.externalCollapse _ wf ext
  let H : Model.{u} := ⟨⟨s,ne,fun x y => V.S.r x.val y.val⟩,c,im,iso.2.2.1⟩
  have small : Countable s := mk_le_aleph0_iff.mp (b.trans (max_le le_rfl
    (mk_le_aleph0_iff.mpr (Set.countable_range g))))
  refine ⟨⟨V,θ,hV,H,small,Subtype.val,el⟩,fun i => ?_⟩
  exact ⟨_,⟨g i,hs ⟨i,rfl⟩⟩,rfl,hg i⟩

variable {P : Model.{u}} {k : P.S.X}

theorem countableRange (loc : LocalTheory P.S k) (cl : CountablyClosed P.S)
    {w : P.S.X} (hw : Core.Omega.leastInductive P.S.r w)
    {ι : Type u} [Nonempty ι] [Countable ι] (f : ι → P.S.X) :
    ∃ g e, P.val g = ZFSet.range (P.val ∘ f) ∧ Core.graphOn P.S.r e w ∧
      ∀ z, P.S.r z g ↔ ∃ i, P.S.r i w ∧ Core.graphValue P.S.r e i z := by
  obtain ⟨a,ha,_,_,lists⟩ := cl w ((UP.omegaReal _).mpr hw)
  obtain ⟨s,hs⟩ := exists_surjective_nat ι
  obtain ⟨e,ge,he⟩ := lists (f ∘ s)
  obtain ⟨g,hg⟩ := imageCode P.images P.inj (basicOfLocal loc) e w
  have spec (z) : P.S.r z g ↔ ∃ i, P.S.r i w ∧ Core.graphValue P.S.r e i z := by
    rw [← memCollapse P.images P.inj,hg]
    constructor
    · rintro ⟨b,hb,h⟩
      obtain ⟨i,hi,rfl⟩ := (P.images _ _).mp hb
      exact ⟨i,hi,(evalCollapse P.images P.inj).mpr h⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨_,(memCollapse P.images P.inj).mpr hi,(evalCollapse P.images P.inj).mp h⟩
  refine ⟨g,e,?_,ge,spec⟩
  apply ZFSet.ext
  intro y
  rw [P.images,ZFSet.mem_range]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,hi,hiz⟩ := (spec z).mp hz
    obtain ⟨n,rfl⟩ := (ha i).mp hi
    exact ⟨s n,congrArg P.val ((ge.1.2 _ hi).unique (he n) hiz)⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨n,rfl⟩ := hs i
    exact ⟨_,(spec _).mpr ⟨a n,(ha _).mpr ⟨n,rfl⟩,he n⟩,rfl⟩

theorem containsSmallModel (loc : LocalTheory P.S k) (cl : CountablyClosed P.S)
    {w : P.S.X} (hw : Core.Omega.leastInductive P.S.r w)
    (A : Model.{u}) [Countable A.S.X] (x : A.S.X) : ∃ y, P.val y = A.val x := by
  induction x using A.wf.induction with
  | h x ih =>
    by_cases h : Nonempty {i // A.S.r i x}
    · let := h
      choose f hf using fun i : {i // A.S.r i x} => ih i.val i.property
      obtain ⟨y,_,hy,_⟩ := countableRange loc cl hw f
      refine ⟨y,?_⟩
      apply ZFSet.ext
      intro z
      rw [hy,ZFSet.mem_range,A.images]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,i.property,(hf i).symm⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,hi⟩,hf _⟩
    · obtain ⟨y,_,hy⟩ := hw.1.1
      refine ⟨y,ZFSet.ext fun z => ?_⟩
      rw [P.images,A.images]
      exact iff_of_false (fun ⟨i,hi,_⟩ => hy i hi) (fun ⟨i,hi,_⟩ => h ⟨⟨i,hi⟩⟩)

/-- A presentation of a set in another transitive structure identifies
its points with exactly the predecessors of the set code. -/
theorem points (A M : Model.{u}) {a : M.S.X} (ha : M.val a = A.set) :
    ∃ e : A.S.X ≃ {x // M.S.r x a}, ∀ x, M.val (e x).val = A.val x := by
  have cover (z) : (∃ y, M.S.r y a ∧ M.val y = z) ↔ ∃ x, A.val x = z := by
    rw [← M.images,ha,Model.set,ZFSet.mem_range]
  have ex (x) : ∃ y : {i // M.S.r i a}, M.val y.val = A.val x := by
    obtain ⟨y,hy,h⟩ := (cover _).mpr ⟨x,rfl⟩
    exact ⟨⟨y,hy⟩,h⟩
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      apply A.inj
      rw [← hf,← hf,h]
    · intro y
      obtain ⟨x,hx⟩ := (cover _).mp ⟨y.val,y.property,rfl⟩
      exact ⟨x,Subtype.ext (M.inj ((hf x).trans hx))⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

open FirstOrder FirstOrder.Language in
theorem atPoints (A M : Model.{u}) {a : M.S.X} (e : A.S.X ≃ {x // M.S.r x a})
    (he : ∀ x, M.val (e x).val = A.val x) {n} (p : TupleForm n) (s : Fin n → A.S.X) :
    Core.satisfies A.S.r p s ↔ Core.truth M.S.r
      (Core.translate (Core.mem none (some none)) some p)
      (fun i => i.elim a (Subtype.val ∘ (e ∘ s))) := by
  let Y := {x // M.S.r x a}
  let r : Y → Y → Prop := fun x y => M.S.r x.val y.val
  let _ := Core.interpret A.S.r
  let _ := Core.interpret r
  have rel (x y) : r (e x) (e y) ↔ A.S.r x y := by
    unfold r
    rw [← memCollapse M.images M.inj,he,he,memCollapse A.images A.inj]
  let i : A.S.X ≃[L] Y := ⟨e,(by intro n g; cases g),(by intro n g x; exact rel _ _)⟩
  exact (i.toElementaryEmbedding.map_formula p s).symm.trans
    (setInterpretation M.S.r a p (e ∘ s))

theorem restriction {A P : Model.{u}} {h : Hull.{u}} (lift : h.Lifts A.set P.set) :
    Countable A.S.X ∧ ∃ σ : A.S.X → P.S.X, SetTheory.elementary A.S.r P.S.r σ ∧
      ∀ x, h.Lifts (A.val x) (P.val (σ x)) := by
  obtain ⟨a,ha,hb⟩ := lift
  obtain ⟨e,he⟩ := points A h.H ha
  obtain ⟨f,hf⟩ := points P h.V hb
  let := h.small
  have mem (x) : h.V.S.r (h.j (e x).val) (h.j a) :=
    (h.elem (Core.mem (0 : Fin 2) 1) ![(e x).val,a]).mp (e x).property
  let σ := fun x => f.symm ⟨_,mem x⟩
  have eq (x) : (f (σ x)).val = h.j (e x).val :=
    congrArg Subtype.val (f.apply_symm_apply _)
  refine ⟨e.injective.countable,σ,?_,fun x => ⟨_,he x,?_⟩⟩
  · intro n p s
    rw [atPoints A h.H e he,atPoints P h.V f hf]
    apply Iff.trans (ChangeBase.elementaryFinite h.elem _ _)
    apply iff_of_eq
    apply congrArg (Core.truth h.V.S.r _)
    funext i
    cases i with
    | none => rfl
    | some i => exact (eq (s i)).symm
  · rw [← hf,eq]

theorem initial {A : Model.{u}} {h : Hull.{u}} (lift : h.Lifts A.set P.set)
    (loc : LocalTheory P.S k) (cl : CountablyClosed P.S)
    {w : P.S.X} (hw : Core.Omega.leastInductive P.S.r w) : Initial A P h := by
  obtain ⟨cnt,σ,el,lifts⟩ := restriction lift
  have o := Local.opsOf P.ext loc
  have ex (x : A.S.X) : ∃ z, P.val z = ZFSet.pair (A.val x) (P.val (σ x)) := by
    obtain ⟨y,hy⟩ := containsSmallModel loc cl hw A x
    obtain ⟨s,hs⟩ := Local.pair o y y
    obtain ⟨t,ht⟩ := Local.pair o y (σ x)
    obtain ⟨z,hz⟩ := Local.pair o s t
    rw [← hy]
    exact ⟨z,(pairCollapse P.images P.inj).mp ⟨s,hs,t,ht,hz⟩⟩
  choose f hf using ex
  obtain ⟨g,e,hg,ge,ran⟩ := countableRange loc cl hw f
  refine ⟨σ,el,lifts,g,w,e,?_,hw,ge,ran⟩
  rw [hg]
  exact congrArg ZFSet.range (funext hf)

theorem Hull.mem (h : Hull.{u}) (a b : h.H.S.X) :
    h.V.val (h.j a) ∈ h.V.val (h.j b) ↔ h.H.val a ∈ h.H.val b := by
  rw [memCollapse h.V.images h.V.inj,memCollapse h.H.images h.H.inj]
  exact (h.elem (Core.mem (0 : Fin 2) 1) ![a,b]).symm

theorem Hull.pull (h : Hull.{u}) (M : Model.{u}) {z} (l : h.Lifts z M.set) :
    ∃ A : Model.{u}, h.Lifts A.set M.set := by
  obtain ⟨a,rfl,ha⟩ := l
  have tr : (h.H.val a).IsTransitive := by
    intro y hy x hx
    obtain ⟨b,_,rfl⟩ := (h.H.images _ _).mp hy
    obtain ⟨c,_,rfl⟩ := (h.H.images _ _).mp hx
    apply (h.mem c a).mp
    have hb := (h.mem b a).mpr hy
    rw [ha] at hb ⊢
    obtain ⟨d,hd⟩ := ZFSet.mem_range.mp hb
    have hc := (h.mem c b).mpr hx
    rw [← hd] at hc
    obtain ⟨e,_,he⟩ := (M.images _ _).mp hc
    exact ZFSet.mem_range.mpr ⟨e,he⟩
  have ne : ∃ x, x ∈ h.H.val a := by
    obtain ⟨i⟩ := M.S.ne
    have hi : M.val i ∈ h.V.val (h.j a) := ha.symm ▸ ZFSet.mem_range_self i
    obtain ⟨j,hj,_⟩ := (h.V.images _ _).mp hi
    have test := h.elem (Core.exist (Core.mem none (some (0 : Fin 1)))) ![a]
    unfold Core.satisfies at test
    let _ := Core.interpret h.H.S.r
    let _ := Core.interpret h.V.S.r
    rw [existClause,existClause] at test
    obtain ⟨k,hk⟩ := test.mpr ⟨j,hj⟩
    exact ⟨_,(memCollapse h.H.images h.H.inj).mpr (show h.H.S.r k a from hk)⟩
  obtain ⟨A,hA⟩ := present _ tr ne
  exact ⟨A,a,hA.symm,ha⟩

/-- One hull for all times, including the set graphs of the truncated
embeddings. The remaining step is to identify the collapsed operations. -/
structure Pulled {p : ℕ → ℕ} (D : Diagram.{u} p) where
  h : Hull.{u}
  A : ℕ → Model.{u}
  U : ℕ → Model.{u}
  base : ∀ n, h.Lifts (A n).set (D.B n).set
  full : ∀ n, h.Lifts (U n).set (D.U n).set
  params : ∀ n, (∃ e, h.Lifts e (D.E n)) ∧ (∃ c, h.Lifts c (D.κ n)) ∧
    (∃ r, h.Lifts r (D.ρ n)) ∧ (∃ d, h.Lifts d (D.δ n)) ∧
    ∃ j, h.Lifts j (D.mapCode n)

theorem pullDiagram {p : ℕ → ℕ} (D : Diagram.{u} p) : Nonempty (Pulled D) := by
  let f : ℕ × Fin 7 → ZFSet.{u} := fun (n,i) =>
    ![(D.B n).set,(D.U n).set,D.E n,D.κ n,D.ρ n,D.δ n,D.mapCode n] i
  obtain ⟨h,l⟩ := hullFor f
  have b (n) : ∃ A : Model.{u}, h.Lifts A.set (D.B n).set := by
    obtain ⟨z,hz⟩ := l (n,0)
    exact h.pull _ (z := z) hz
  have u (n) : ∃ U : Model.{u}, h.Lifts U.set (D.U n).set := by
    obtain ⟨z,hz⟩ := l (n,1)
    exact h.pull _ (z := z) hz
  choose A ha using b
  choose U hu using u
  exact ⟨h,A,U,ha,hu,fun n => ⟨l (n,2),l (n,3),l (n,4),l (n,5),l (n,6)⟩⟩

theorem pullInitial {p : ℕ → ℕ} (D : Diagram.{u} p) (cl : CountablyClosed (D.B 0).S)
    (C : Pulled D) : Initial (C.A 0) (D.B 0) C.h := by
  obtain ⟨w,hw,_⟩ := (D.nice 0).2.1
  exact initial (C.base 0) (D.supply 0) cl hw

theorem reflectLocal {A : Model.{u}} {σ : A.S.X → P.S.X}
    (el : SetTheory.elementary A.S.r P.S.r σ) {a : A.S.X}
    (loc : LocalTheory P.S (σ a)) : LocalTheory A.S a := by
  have transfer (T : L.Theory) (m : SetTheory.models P.S.r T) : SetTheory.models A.S.r T := by
    intro q hq
    have e := ChangeBase.elementaryFinite el q default
    rw [Subsingleton.elim (σ ∘ (default : Empty → A.S.X)) (default : Empty → P.S.X)] at e
    exact e.mpr (m q hq)
  exact ⟨transfer _ loc.1,CopyCut.reflectInstances el a loc.2⟩

theorem Hull.unique {h : Hull.{u}} {x y z} (hx : h.Lifts x z) (hy : h.Lifts y z) :
    x = y := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  exact congrArg h.H.val ((h.elem (Core.eq (0 : Fin 2) 1) ![a,b]).mpr
    (h.V.inj (ha.trans hb.symm)))

theorem pullLocal {A : Model.{u}} {h : Hull.{u}} (lift : h.Lifts A.set P.set)
    (loc : LocalTheory P.S k) {z} (lz : h.Lifts z (P.val k)) :
    ∃ a, A.val a = z ∧ LocalTheory A.S a := by
  obtain ⟨_,σ,el,l⟩ := restriction lift
  have mem : z ∈ A.set := by
    obtain ⟨a,ea,ha⟩ := lift
    obtain ⟨b,rfl,hb⟩ := lz
    rw [← ea,← h.mem,hb,ha]
    exact ZFSet.mem_range_self _
  obtain ⟨a,ha⟩ := ZFSet.mem_range.mp mem
  have eq : σ a = k := by
    obtain ⟨b,hb,eb⟩ := l a
    obtain ⟨c,hc,ec⟩ := lz
    have bc := h.H.inj ((hb.trans ha).trans hc.symm)
    subst c
    exact P.inj (eb.symm.trans ec)
  exact ⟨a,ha,reflectLocal el (eq.symm ▸ loc)⟩

section Regularity
open Core FirstOrder.Language
open private realGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

private def intoF {α : Type} (f d a : α) : Form α :=
  Core.univ (Core.univ ((Core.mem (some none) (some (some d))).imp
    ((Core.eval (some (some f)) (some none) none).imp (Core.mem none (some (some a))))))

private def boundF {α : Type} (a : α) : Form α :=
  Core.ball a (Core.univ ((Core.functionGraph none (some none)).imp
    ((intoF none (some none) (some (some a))).imp
      (Core.bex (some (some a)) (intoF (some none) (some (some none)) none)))))

private theorem boundReal (S : Stage.{u}) (a : S.X) :
    Core.truth S.r (boundF ()) (fun _ => a) ↔
    ∀ d, S.r d a → ∀ f, Core.graphOn S.r f d →
    (∀ i y, S.r i d → Core.graphValue S.r f i y → S.r y a) →
    ∃ b, S.r b a ∧ ∀ i y, S.r i d → Core.graphValue S.r f i y → S.r y b := by
  let _ := Core.interpret S.r
  simp only [Core.truth,boundF,intoF,Core.ball,Core.bex,univClause,existClause,
    Formula.realize_imp,Formula.realize_inf,memReal,realGraph,realEval,Option.elim]

private theorem aboveReal (S : Stage.{u}) (a : S.X) :
    Core.truth S.r (Core.exist (Truth.omegaForm none ⊓ Core.mem none (some ()))) (fun _ => a) ↔
      ∃ w, Omega.leastInductive S.r w ∧ S.r w a := by
  let _ := Core.interpret S.r
  unfold Core.truth
  rw [existClause]
  apply exists_congr
  intro w
  rw [Formula.realize_inf]
  exact and_congr (Absolute.omegaReal _ _) Iff.rfl

theorem regularIff {A : Model.{u}} {σ : A.S.X → P.S.X}
    (el : SetTheory.elementary A.S.r P.S.r σ) (a : A.S.X) :
    Regular A.S a ↔ Regular P.S (σ a) := by
  have move (p : Form Unit) : Core.truth A.S.r p (fun _ => a) ↔
      Core.truth P.S.r p (fun _ => σ a) := ChangeBase.elementaryFinite el p (fun _ => a)
  exact and_congr
    ((sizeRealize A.S.r (fun _ => a) () ()).2.2.1.symm.trans
      ((move (Core.initialOrdinal ())).trans (sizeRealize P.S.r (fun _ => σ a) () ()).2.2.1))
    (and_congr ((aboveReal _ _).symm.trans ((move _).trans (aboveReal _ _)))
      ((boundReal _ _).symm.trans ((move _).trans (boundReal _ _))))
end Regularity

section Rank
open Core FirstOrder.Language FiniteClosure.Local
open private realGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

local notation "up" x:max => some (some x)
private def stageF {α : Type} (V i z : α) : Form α :=
  Core.exist (Core.exist (Core.mem (some none) (up i) ⊓
    (Core.eval (up V) (some none) none ⊓ Core.subset (up z) none)))

private def hierF {α : Type} (k V : α) : Form α :=
  Core.functionGraph V k ⊓ Core.univ (Core.univ
    ((Core.eval (up V) (some none) none).imp (Core.univ
      ((Core.mem none (some none)).iff (stageF (some (up V)) (up none) none)))))

private def rankF : TupleForm 2 :=
  Core.exist (hierF (some 0) none ⊓ stageF none (some 0) (some 1))

private theorem rankReal (loc : LocalTheory P.S k) (reg : Regular P.S k) (z : P.S.X) :
    Core.truth P.S.r rankF ![k,z] ↔ (P.val z).rank < (P.val k).rank := by
  let _ := Core.interpret P.S.r
  have ord : PreExtender.IsOrdinal P.S.r k :=
    (ordinalRealize P.S.r (fun _ => k) ()).2.1.mpr reg.1.1
  have eq : Core.truth P.S.r rankF ![k,z] ↔
      ∃ V, Hierarchy P.S k V ∧ ∃ j x, P.S.r j k ∧ graphValue P.S.r V j x ∧ setIncl P.S.r z x := by
    simp only [Core.truth,rankF,hierF,stageF,Core.subset,Core.ball,univClause,existClause,
      Formula.realize_inf,Formula.realize_imp,Formula.realize_iff,memReal,realGraph,realEval,
      Option.elim,Hierarchy,setIncl]
    rfl
  rw [eq,ZFSet.lt_rank_iff]
  constructor
  · rintro ⟨V,H,j,x,hj,hx,sub⟩
    refine ⟨_,(memCollapse P.images P.inj).mpr hj,ZFSet.rank_le_iff.mpr ?_⟩
    intro b hb
    obtain ⟨y,hy,rfl⟩ := (P.images _ _).mp hb
    exact (levelRank P.wf ord H P.images P.inj j x hx y).mp (sub y hy)
  · rintro ⟨b,hb,le⟩
    obtain ⟨j,hj,rfl⟩ := (P.images _ _).mp hb
    obtain ⟨V,H⟩ := hierarchy (opsOf P.ext loc) loc P.wf ord
    obtain ⟨x,hx⟩ := (H.1.1.1 j).mp hj
    exact ⟨V,H,j,x,hj,hx,fun y hy => (levelRank P.wf ord H P.images P.inj j x hx y).mpr
      ((ZFSet.rank_lt_of_mem ((memCollapse P.images P.inj).mpr hy)).trans_le le)⟩

theorem rankIff {A : Model.{u}} {σ : A.S.X → P.S.X}
    (el : SetTheory.elementary A.S.r P.S.r σ) {a : A.S.X}
    (loc : LocalTheory P.S (σ a)) (reg : Regular P.S (σ a)) (z : A.S.X) :
    (A.val z).rank < (A.val a).rank ↔ (P.val (σ z)).rank < (P.val (σ a)).rank := by
  rw [← rankReal (reflectLocal el loc) ((regularIff el a).mpr reg),← rankReal loc reg]
  have eq : σ ∘ ![a,z] = ![σ a,σ z] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun l => Fin.elim0 l) j
      rfl
  exact (ChangeBase.elementaryFinite el rankF ![a,z]).trans (by rw [eq])
end Rank

theorem Hull.Lifts.member {h : Hull.{u}} {x y X Y} (lx : h.Lifts x X) (ly : h.Lifts y Y) :
    x ∈ y ↔ X ∈ Y := by
  obtain ⟨a,rfl,rfl⟩ := lx
  obtain ⟨b,rfl,rfl⟩ := ly
  exact (h.mem a b).symm

theorem Hull.Lifts.functional {h : Hull.{u}} {x X Y} (lx : h.Lifts x X) (ly : h.Lifts x Y) :
    X = Y := by
  obtain ⟨a,rfl,rfl⟩ := lx
  obtain ⟨b,hb,rfl⟩ := ly
  rw [h.H.inj hb]

theorem Hull.Lifts.subset {h : Hull.{u}} {x y X Y} (lx : h.Lifts x X) (ly : h.Lifts y Y)
    (sub : X ⊆ Y) : x ⊆ y := by
  intro z hz
  obtain ⟨a,rfl,rfl⟩ := lx
  obtain ⟨b,_,rfl⟩ := (h.H.images _ _).mp hz
  exact ((Hull.Lifts.member (h := h) ⟨b,rfl,rfl⟩ ly)).mpr (sub ((h.mem b a).mpr hz))

/-- The cut is computed in the collapsed full target, before any
identification of that target with the new extender ultrapower. -/
theorem Pulled.cut {p : ℕ → ℕ} {D : Diagram.{u} p} (C : Pulled D) (n : ℕ) :
    ∃ d : (C.U n).S.X, C.h.Lifts ((C.U n).val d) (D.δ n) ∧
      Regular (C.U n).S d ∧ LocalTheory (C.U n).S d ∧
      (∀ r, C.h.Lifts r (D.ρ n) → r ∈ (C.U n).val d) ∧
      ∀ z, z ∈ (C.A (n+1)).set ↔ z ∈ (C.U n).set ∧ z.rank < ((C.U n).val d).rank := by
  obtain ⟨b,hb⟩ := (C.params n).2.2.2.1
  obtain ⟨d,hd,loc⟩ := pullLocal (C.full n) (D.target n) hb
  subst b
  obtain ⟨_,σ,el,l⟩ := restriction (C.full n)
  have eq : σ d = D.d n := (D.U n).inj ((l d).functional hb)
  have reg : Regular (D.U n).S (σ d) := eq.symm ▸ D.regular n
  have th : LocalTheory (D.U n).S (σ d) := eq.symm ▸ D.target n
  refine ⟨d,hb,(regularIff el d).mpr reg,loc,fun r hr => (hr.member hb).mpr (D.above n),?_⟩
  have sub : (C.A (n+1)).set ⊆ (C.U n).set :=
    (C.base _).subset (C.full n) (fun z hz => ((D.cut n z).mp hz).1)
  intro z
  by_cases mem : z ∈ (C.U n).set
  · obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp mem
    have lt := rankIff el th reg x
    rw [eq] at lt
    rw [and_iff_right mem,(l x).member (C.base _),D.cut,lt]
    exact and_iff_right (ZFSet.mem_range_self _)
  · exact iff_of_false (fun hz => mem (sub hz)) (fun hz => mem hz.1)

section Strength
open Core FirstOrder.Language
open private realGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
local notation "up" x:max => some (some x)
local notation "up3" x:max => some (some (some x))

private def subsetsF {α : Type} (f a d : α) : Form α :=
  Core.univ (Core.univ ((Core.mem (some none) (up a)).imp
    ((Core.eval (up f) (some none) none).imp (Core.subset none (up d)))))

private def injectiveF {α : Type} (f a : α) : Form α :=
  Core.univ (Core.univ (Core.univ ((Core.mem (up none) (up3 a)).imp
    ((Core.mem (some none) (up3 a)).imp
      ((Core.eval (up3 f) (up none) none).imp
        ((Core.eval (up3 f) (some none) none).imp (Core.eq (up none) (some none))))))))

private def strongF (a : Unit) : Form Unit :=
  Core.ball a (Core.exist (Core.functionGraph none (up a) ⊓
    (subsetsF none (up a) (some none) ⊓ injectiveF none (up a)))).not

private theorem strongReal (S : Stage.{u}) (a : S.X) :
    Core.truth S.r (strongF ()) (fun _ => a) ↔
    ∀ d, S.r d a → ¬ ∃ f, Core.graphOn S.r f a ∧
      (∀ i y, S.r i a → Core.graphValue S.r f i y → ∀ z, S.r z y → S.r z d) ∧
      ∀ i j y, S.r i a → S.r j a → Core.graphValue S.r f i y →
        Core.graphValue S.r f j y → i = j := by
  let _ := Core.interpret S.r
  simp only [Core.truth,strongF,subsetsF,injectiveF,Core.subset,Core.ball,univClause,existClause,
    Formula.realize_imp,Formula.realize_inf,Formula.realize_not,memReal,eqReal,realGraph,
    realEval,Option.elim]

theorem inaccessibleIff {A : Model.{u}} {σ : A.S.X → P.S.X}
    (el : SetTheory.elementary A.S.r P.S.r σ) (a : A.S.X) :
    Inaccessible A.S a ↔ Inaccessible P.S (σ a) := by
  have move (p : Form Unit) : Core.truth A.S.r p (fun _ => a) ↔
      Core.truth P.S.r p (fun _ => σ a) := ChangeBase.elementaryFinite el p (fun _ => a)
  exact and_congr (move (Core.ordinal ()))
    (and_congr ((aboveReal _ _).symm.trans ((move _).trans (aboveReal _ _)))
      (and_congr ((boundReal _ _).symm.trans ((move _).trans (boundReal _ _)))
        ((strongReal _ _).symm.trans ((move _).trans (strongReal _ _)))))
end Strength

theorem localAtPoint {A : Model.{u}} {h : Hull.{u}} (lift : h.Lifts A.set P.set)
    (loc : LocalTheory P.S k) {a : A.S.X} (lz : h.Lifts (A.val a) (P.val k)) :
    LocalTheory A.S a := by
  obtain ⟨b,hb,th⟩ := pullLocal lift loc lz
  exact A.inj hb ▸ th

namespace Pulled
variable {p : ℕ → ℕ} {D : Diagram.{u} p} (C : Pulled D)

abbrev Edge (n : ℕ) := Active (C.A n).S (C.A (p n)).S (C.U n).S

/-- Matching the three input parameters, the common critical point
on the parent side and the graph of the resulting set embedding. -/
structure Matches (n : ℕ) (a : C.Edge n) : Prop where
  extender : C.h.Lifts ((C.A n).val a.E.graph) (D.E n)
  critical : C.h.Lifts ((C.A n).val a.B.κ) (D.κ n)
  support : C.h.Lifts ((C.A n).val a.B.support) (D.ρ n)
  parent : C.h.Lifts ((C.A (p n)).val a.B.cut) ((D.B (p n)).val (D.a n).B.cut)
  map : C.h.Lifts (graph (C.A (p n)).val ((C.U n).val ∘ a.map)) (D.mapCode n)

theorem assemble (a : ∀ n, C.Edge n) (m : ∀ n, C.Matches n (a n))
    (closed : CountablyClosed (D.B 0).S) :
    ∃ B : Diagram.{u} p, D.Lifts B C.h ∧ Initial (B.B 0) (D.B 0) C.h := by
  choose d hd reg th above eq using C.cut
  have nice (n) : Inaccessible (C.A n).S (a n).B.support := by
    obtain ⟨_,σ,el,l⟩ := restriction (C.base n)
    have e := (D.B n).inj ((l _).functional (m n).support)
    exact (inaccessibleIff el _).mpr (e.symm ▸ D.nice n)
  let B : Diagram.{u} p :=
    { B := C.A
      U := C.U
      a := a
      d := d
      regular := reg
      above := fun n => above n _ (m n).support
      cut := eq
      nice := nice
      supply := fun n => localAtPoint (C.base n) (D.supply n) (m n).support
      parent := fun n => localAtPoint (C.base _) (D.parent n) (m n).parent
      target := th }
  exact ⟨B,fun n => ⟨C.base n,C.full n,(m n).extender,(m n).critical,(m n).support,
    hd n,(m n).map⟩,pullInitial D closed C⟩
end Pulled

section Map
open Core FirstOrder.Language
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

private def totalF : TupleForm 3 :=
  Core.ball 0 (Core.bex (some 1) (Core.eval (some (some 2)) (some none) none))

private theorem totalReal (S : Stage.{u}) (a b g : S.X) :
    Core.satisfies S.r totalF ![a,b,g] ↔
      ∀ x, S.r x a → ∃ y, S.r y b ∧ graphValue S.r g x y := by
  let _ := Core.interpret S.r
  simp only [Core.satisfies,totalF,Core.ball,Core.bex,univClause,existClause,
    Formula.realize_imp,Formula.realize_inf,memReal,realEval,Option.elim]
  rfl

/-- Pull a map through a single hull. The codomain restriction ensures
that a witness retained by the hull belongs to the collapsed target. -/
theorem pullMap {A B Q : Model.{u}} {h : Hull.{u}} (la : h.Lifts A.set P.set)
    (lb : h.Lifts B.set Q.set) (f : P.S.X → Q.S.X) {G}
    (lg : h.Lifts G (graph P.val (Q.val ∘ f))) :
    ∃ g : A.S.X → B.S.X, graph A.val (B.val ∘ g) = G ∧
      ∀ x y, h.Lifts (A.val x) (P.val y) → h.Lifts (B.val (g x)) (Q.val (f y)) := by
  obtain ⟨a,ha,hA⟩ := la
  obtain ⟨b,hb,hB⟩ := lb
  obtain ⟨d,rfl,hD⟩ := lg
  have eval (x y) : graphValue h.V.S.r (h.j d) x y ↔
      ∃ i, P.val i = h.V.val x ∧ Q.val (f i) = h.V.val y := by
    rw [evalCollapse h.V.images h.V.inj,hD,graph,ZFSet.mem_range]
    exact exists_congr fun i => ZFSet.pair_inj
  have total : ∀ x, h.V.S.r x (h.j a) → ∃ y, h.V.S.r y (h.j b) ∧
      graphValue h.V.S.r (h.j d) x y := by
    intro x hx
    rw [← memCollapse h.V.images h.V.inj,hA,Model.set,ZFSet.mem_range] at hx
    obtain ⟨i,hi⟩ := hx
    obtain ⟨y,hy,ey⟩ := (h.V.images (h.j b) (Q.val (f i))).mp
      (by rw [hB]; exact ZFSet.mem_range_self _)
    exact ⟨y,hy,(eval x y).mpr ⟨i,hi,ey.symm⟩⟩
  have small := (totalReal h.H.S a b d).mp ((h.elem totalF ![a,b,d]).mpr
    ((totalReal h.V.S (h.j a) (h.j b) (h.j d)).mpr total))
  obtain ⟨e,he⟩ := points A h.H ha
  obtain ⟨q,hq⟩ := points B h.H hb
  have ex (i) : ∃ j, graphValue h.H.S.r d (e i).val (q j).val := by
    obtain ⟨y,hy,v⟩ := small _ (e i).property
    obtain ⟨j,hj⟩ := q.surjective ⟨y,hy⟩
    exact ⟨j,by rw [hj]; exact v⟩
  choose g hg using ex
  have map (x y) : graphValue h.H.S.r d x y ↔
      graphValue h.V.S.r (h.j d) (h.j x) (h.j y) :=
    (graphFormulas h.H.S.r ![d,x,y] 0 1 2).2.1.symm.trans
      ((h.elem (Core.eval 0 1 2) ![d,x,y]).trans
        (graphFormulas h.V.S.r ![h.j d,h.j x,h.j y] 0 1 2).2.1)
  have moves (i) := (eval _ _).mp ((map _ _).mp (hg i))
  refine ⟨g,?_,?_⟩
  · apply ZFSet.ext
    intro z
    rw [graph,ZFSet.mem_range]
    constructor
    · rintro ⟨i,rfl⟩
      have v := (evalCollapse h.H.images h.H.inj).mp (hg i)
      rwa [he,hq] at v
    · intro hz
      obtain ⟨w,hw,rfl⟩ := (h.H.images _ _).mp hz
      have above := (h.mem w d).mpr hz
      rw [hD,graph,ZFSet.mem_range] at above
      obtain ⟨i,hi⟩ := above
      have prod : ∃ x, h.V.S.r x (h.j a) ∧ ∃ y, h.V.S.r y (h.j b) ∧
          kuratowski h.V.S.r x y (h.j w) := by
        obtain ⟨x,hx,ex⟩ := (h.V.images (h.j a) (P.val i)).mp
          (by rw [hA]; exact ZFSet.mem_range_self _)
        obtain ⟨y,hy,ey⟩ := (h.V.images (h.j b) (Q.val (f i))).mp
          (by rw [hB]; exact ZFSet.mem_range_self _)
        refine ⟨x,hx,y,hy,(pairCollapse h.V.images h.V.inj).mpr ?_⟩
        rw [ex,ey]
        exact hi.symm
      obtain ⟨x,hx,y,hy,pair⟩ := (graphFormulas h.H.S.r ![a,b,w] 0 1 2).2.2.2.1.mp
        ((h.elem (Core.productEntry 0 1 2) ![a,b,w]).mpr
          ((graphFormulas h.V.S.r ![h.j a,h.j b,h.j w] 0 1 2).2.2.2.1.mpr prod))
      obtain ⟨j,ej⟩ := e.surjective ⟨x,hx⟩
      have exj : (e j).val = x := congrArg Subtype.val ej
      have val : graphValue h.H.S.r d (e j).val y := by rw [exj]; exact ⟨w,hw,pair⟩
      obtain ⟨l,hl,ly⟩ := (eval _ _).mp ((map _ _).mp val)
      obtain ⟨m,hm,my⟩ := moves j
      have lm := P.inj (hl.trans hm.symm)
      subst m
      have eq := Hull.unique (h := h) (x := B.val (g j)) (y := h.H.val y)
        (z := Q.val (f l)) ⟨_,hq _,my.symm⟩ ⟨y,rfl,ly.symm⟩
      refine ⟨j,?_⟩
      change ZFSet.pair (A.val j) (B.val (g j)) = _
      rw [eq,← he,exj]
      exact ((pairCollapse h.H.images h.H.inj).mp pair).symm
  · intro i y lift
    obtain ⟨m,hm,my⟩ := moves i
    have eq := P.inj (lift.functional ⟨_,he i,hm.symm⟩)
    subst m
    exact ⟨_,hq _,my.symm⟩
end Map

theorem Pulled.embedding {p : ℕ → ℕ} {D : Diagram.{u} p} (C : Pulled D) (n : ℕ) :
    ∃ j : (C.A (p n)).S.X → (C.U n).S.X,
      SetTheory.elementary (C.A (p n)).S.r (C.U n).S.r j ∧
      C.h.Lifts (graph (C.A (p n)).val ((C.U n).val ∘ j)) (D.mapCode n) ∧
      ∀ x y, C.h.Lifts ((C.A (p n)).val x) ((D.B (p n)).val y) →
        C.h.Lifts ((C.U n).val (j x)) ((D.U n).val ((D.a n).map y)) := by
  obtain ⟨G,hG⟩ := (C.params n).2.2.2.2
  obtain ⟨j,ej,moves⟩ := pullMap (C.base (p n)) (C.full n) (D.a n).map hG
  obtain ⟨_,π,eπ,lπ⟩ := restriction (C.base (p n))
  obtain ⟨_,σ,eσ,lσ⟩ := restriction (C.full n)
  have comm (x) : σ (j x) = (D.a n).map (π x) :=
    (D.U n).inj ((lσ _).functional (moves x (π x) (lπ x)))
  have el : SetTheory.elementary (D.B (p n)).S.r (D.U n).S.r (D.a n).map :=
    Iteration.elementary (Step.use (n := 0) (Nat.le_refl 0) (D.a n))
  refine ⟨j,?_,ej.symm ▸ hG,moves⟩
  intro k q s
  have eq : σ ∘ (j ∘ s) = (D.a n).map ∘ (π ∘ s) := funext fun i => comm (s i)
  rw [eπ q s,eσ q (j ∘ s),eq]
  exact el q (π ∘ s)

end

namespace Cuts
open Core
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
variable {S P T : Stage.{u}}

theorem zf (Z : SetTheory.models S.r Core.ZFC) : modelsZF S.r := fun p hp => Z p (.inr hp)

/-- A successor cardinal bounds every short internal sequence, by
the bounded union theorem applied to its ordinal values. -/
theorem successorRegular (Z : SetTheory.models S.r Core.ZFC)
    {k l w : S.X} (s : isSuccessorCardinal S.r k l)
    (hw : Omega.leastInductive S.r w) (wk : setIncl S.r w k) : Regular S l := by
  have H := zf Z
  have ac := Z Core.choiceAx (.inl rfl)
  obtain ⟨big,_,small⟩ := successorBounds _ H k l s
  have iw := omegaInitial H ac hw
  have wl := (small w).mpr ⟨iw.1,inclusionInjection H wk⟩
  have ol := s.2.1.1
  have lim := infiniteInitialLimit _ H l w s.2.1 hw (ol.1 w wl)
  refine ⟨s.2.1,⟨w,hw,wl⟩,?_⟩
  intro d hd f hf into
  have each (i y) (hy : graphValue S.r f i y) : injectsInto S.r y k :=
    ((small y).mp (into i y ((hf.1.1 i).mpr ⟨y,hy⟩) hy)).2
  obtain ⟨b,hb,ib⟩ := boundedUnion _ H ac k w s.1 hw wk d f hf ((small d).mp hd).2 each
  have sub : setIncl S.r b l := by
    intro x hx
    obtain ⟨i,y,hy,xy⟩ := (hb x).mp hx
    exact ol.1 y (into i y ((hf.1.1 i).mpr ⟨y,hy⟩) hy) x xy
  have tr : transSet S.r b := by
    intro x hx z hz
    obtain ⟨i,y,hy,xy⟩ := (hb x).mp hx
    exact (hb z).mpr ⟨i,y,hy,(ordMember ol (into i y ((hf.1.1 i).mpr ⟨y,hy⟩) hy)).1 x xy z hz⟩
  have ob := ordOfTransitiveMembers H tr (fun x hx => (ordMember ol (sub x hx)).1)
  obtain ⟨c,hc,bc⟩ := higher ol lim ((small b).mpr ⟨ob,ib⟩)
  refine ⟨c,hc,fun i y hi hy => ?_⟩
  have yb : setIncl S.r y b := fun x hx => (hb x).mpr ⟨i,y,hy,hx⟩
  rcases (ordinalComparison _ H y b (ordMember ol (into i y hi hy)) ob).2.2.2.1.mp yb with h|rfl
  · exact (ordMember ol hc).1 b bc y h
  · exact bc

theorem regularBeyond (Z : SetTheory.models S.r Core.ZFC) (a : S.X) (oa : isOrdSet S.r a) :
    ∃ b, Regular S b ∧ S.r a b := by
  have H := zf Z
  have ac := Z Core.choiceAx (.inl rfl)
  obtain ⟨w,⟨hw,_⟩,_⟩ := omegaExists _ H
  obtain ⟨t,⟨ct,it⟩,_⟩ := cardinalExists _ H ac a
  have iw := omegaInitial H ac hw
  have co : ∃ k, isInitial S.r k ∧ setIncl S.r w k ∧ setIncl S.r t k := by
    rcases (ordinalComparison _ H w t iw.1 it.1).1 with lt|rfl|gt
    · exact ⟨t,it,it.1.1 w lt,fun _ h => h⟩
    · exact ⟨w,iw,fun _ h => h,fun _ h => h⟩
    · exact ⟨w,iw,fun _ h => h,iw.1.1 t gt⟩
  obtain ⟨k,ik,wk,tk⟩ := co
  obtain ⟨l,s,_⟩ := hartogsSuccessor _ H k ik
  exact ⟨l,successorRegular Z s hw wk,((successorBounds _ H k l s).2.2 a).mpr
    ⟨oa,injectionTrans H (sizeInjections H ct.2.1).1 (inclusionInjection H tk)⟩⟩

theorem ordImage {c : S.X → ZFSet.{u}} (hc : Images S.r c) {a} (oa : isOrdSet S.r a) :
    (c a).IsOrdinal :=
  ordinalCollapse (S := S) ((ordinalRealize S.r (fun _ => a) ()).2.1.mpr oa) hc

theorem rankExists (Z : SetTheory.models S.r Core.ZFC) (wf : WellFounded S.r)
    {c : S.X → ZFSet.{u}} (hc : Images S.r c) (x : S.X) :
    ∃ b, isOrdSet S.r b ∧ (c x).rank = (c b).rank := by
  obtain ⟨_,q,spec⟩ := rankRecursion.{u}
  have R := (spec S.r (zf Z) Fin.elim0).2.2.1
  obtain ⟨b,hb⟩ := (R.1 x).exists
  refine ⟨b,(R.2 _ _ hb).1,?_⟩
  clear spec
  induction x using wf.induction generalizing b with
  | h x ih =>
    have mem := (R.2 x b hb).2.1
    apply le_antisymm
    · apply ZFSet.rank_le_iff.mpr
      intro z hz
      obtain ⟨i,hi,rfl⟩ := (hc _ _).mp hz
      obtain ⟨d,hd,_⟩ := R.1 i
      have db := (mem d).mpr ⟨i,hi,d,hd,.inr rfl⟩
      rw [ih i hi d hd]
      exact ZFSet.rank_lt_of_mem ((hc _ _).mpr ⟨d,db,rfl⟩)
    · apply ZFSet.rank_le_iff.mpr
      intro z hz
      obtain ⟨t,ht,rfl⟩ := (hc _ _).mp hz
      obtain ⟨i,hi,d,hd,td⟩ := (mem t).mp ht
      have lt := ZFSet.rank_lt_of_mem ((hc _ _).mpr ⟨i,hi,rfl⟩)
      rw [ih i hi d hd] at lt
      rcases td with h|rfl
      · exact (ZFSet.rank_lt_of_mem ((hc _ _).mpr ⟨_,h,rfl⟩)).trans lt
      · exact lt

/-- Every ordinal graph value is bounded by the rank of the graph. -/
theorem graphBound (Z : SetTheory.models S.r Core.ZFC) (wf : WellFounded S.r) (f : S.X) :
    ∃ b, isOrdSet S.r b ∧ ∀ i y, graphValue S.r f i y → isOrdSet S.r y → S.r y b := by
  obtain ⟨_,c,iso,hc,_⟩ := Mostowski.externalCollapse _ wf
    ((extensionalitySemantics _).mp (Z _ (.inr (.inl (.inl (by simp))))))
  obtain ⟨b,ob,eq⟩ := rankExists Z wf hc f
  refine ⟨b,ob,?_⟩
  rintro i y ⟨p,hp,s,_,t,ht,pp⟩ oy
  rw [← memCollapse hc iso.2.2.1,← (ordImage hc oy).rank_lt_iff_mem (ordImage hc ob),← eq]
  have lt {i j} (h : S.r i j) : (c i).rank < (c j).rank :=
    ZFSet.rank_lt_of_mem ((hc _ _).mpr ⟨_,h,rfl⟩)
  exact (lt ((ht y).mpr (.inr rfl))).trans ((lt ((pp t).mpr (.inr rfl))).trans (lt hp))

open FirstOrder.Language
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Rank

private def regF : Form Unit :=
  Core.initialOrdinal () ⊓ ((Core.exist (Truth.omegaForm none ⊓ Core.mem none (some ()))) ⊓
    boundF ())

private theorem regReal (S : Stage.{u}) {α : Type} (s : α → S.X) (x : α) :
    @Formula.Realize L _ (Core.interpret S.r) α
      (Formula.relabel (fun _ => x) regF) s ↔ Regular S (s x) := by
  let _ := Core.interpret S.r
  rw [Formula.realize_relabel]
  unfold regF
  rw [Formula.realize_inf,Formula.realize_inf]
  exact and_congr (sizeRealize S.r (fun _ => s x) () ()).2.2.1
    (and_congr (aboveReal S _) (boundReal S _))

/-- Even malformed histories admit a bound. Only their ordinal values matter. -/
def Qual (S : Stage.{u}) (a g b : S.X) :=
  Regular S b ∧ S.r a b ∧ ∀ i y, graphValue S.r g i y → isOrdSet S.r y → S.r y b

private def qualF {α : Type} (a g b : α) : Form α :=
  Formula.relabel (fun _ => b) regF ⊓ (Core.mem a b ⊓
    Core.univ (Core.univ ((Core.eval (some (some g)) (some none) none).imp
      ((Core.ordinal none).imp (Core.mem none (some (some b)))))))

private theorem qualReal (S : Stage.{u}) {α : Type} (s : α → S.X) (a g b : α) :
    @Formula.Realize L _ (Core.interpret S.r) α (qualF a g b) s ↔
      Qual S (s a) (s g) (s b) := by
  let _ := Core.interpret S.r
  simp only [qualF,Qual,Formula.realize_inf,regReal,memReal,univClause,
    Formula.realize_imp,realEval,realOrd,Option.elim]

def rule : Core.Recursion.Rule 1 :=
  let a := some (some (some (0 : Fin 1)))
  qualF a (some none) none ⊓
    Core.ball none (qualF (some a) (some (some none)) none).not

theorem ruleReal (a x g b : S.X) :
    Core.Recursion.ruleValue S.r rule ![a] x g b ↔
      Qual S a g b ∧ ∀ y, S.r y b → ¬ Qual S a g y := by
  let _ := Core.interpret S.r
  simp only [Core.Recursion.ruleValue,rule,Core.satisfies,Formula.realize_inf,qualReal,
    Core.ball,univClause,Formula.realize_imp,memReal,Formula.realize_not,Option.elim]
  rfl

theorem total (Z : SetTheory.models S.r Core.ZFC) (wf : WellFounded S.r)
    (a : S.X) (oa : isOrdSet S.r a) : OrdinalRec.total S.r rule ![a] := by
  intro x _ g _
  obtain ⟨b,ob,upper⟩ := graphBound Z wf g
  have pair : ∃ t, Regular S t ∧ S.r a t ∧ S.r b t := by
    rcases (ordinalComparison _ (zf Z) a b oa ob).1 with h|rfl|h
    · obtain ⟨t,rt,bt⟩ := regularBeyond Z b ob
      exact ⟨t,rt,rt.1.1.1 b bt _ h,bt⟩
    · obtain ⟨t,rt,at'⟩ := regularBeyond Z a oa
      exact ⟨t,rt,at',at'⟩
    · obtain ⟨t,rt,at'⟩ := regularBeyond Z a oa
      exact ⟨t,rt,at',rt.1.1.1 a at' _ h⟩
  obtain ⟨t,rt,at',bt⟩ := pair
  have ex : Qual S a g t := ⟨rt,at',fun i y v oy => rt.1.1.1 b bt y (upper i y v oy)⟩
  obtain ⟨l,hl,min⟩ := wf.has_min {l | Qual S a g l} ⟨t,ex⟩
  change Qual S a g l at hl
  refine ⟨l,(ruleReal a x g l).mpr ⟨hl,fun y hy h => min y h hy⟩,?_⟩
  intro m hm
  obtain ⟨q,no⟩ := (ruleReal a x g m).mp hm
  rcases (ordinalComparison _ (zf Z) m l q.1.1.1 hl.1.1.1).1 with h|h|h
  · exact (min m q h).elim
  · exact h
  · exact (no l h hl).elim

theorem moveOrd {f : P.X → T.X} (el : SetTheory.elementary P.r T.r f) (x : P.X) :
    isOrdSet P.r x ↔ isOrdSet T.r (f x) :=
  (ordinalRealize P.r (fun _ => x) ()).2.1.symm.trans
    ((ChangeBase.elementaryFinite el (Core.ordinal ()) (fun _ => x)).trans
      (ordinalRealize T.r (fun _ => f x) ()).2.1)

theorem moveMem {f : P.X → T.X} (el : SetTheory.elementary P.r T.r f) (x y : P.X) :
    P.r x y ↔ T.r (f x) (f y) := el (Core.mem (0 : Fin 2) 1) ![x,y]

private def capsF : TupleForm 2 :=
  Core.univ (Core.univ ((Core.eval (some (some 0)) (some none) none).imp
    ((Core.ordinal none).imp (Core.mem none (some (some 1))))))

private theorem capsReal (S : Stage.{u}) (g b : S.X) :
    Core.satisfies S.r capsF ![g,b] ↔
      ∀ i y, graphValue S.r g i y → isOrdSet S.r y → S.r y b := by
  let _ := Core.interpret S.r
  simp only [Core.satisfies,capsF,univClause,Formula.realize_imp,realEval,realOrd,
    memReal,Option.elim]
  rfl

/-- Cofinality on ordinals uses the seed representation and a bound
in the parent, without any common height assumption. -/
theorem cofinal (Z : SetTheory.models P.r Core.ZFC) (wf : WellFounded P.r)
    (A : Active S P T) (y : T.X) (oy : isOrdSet T.r y) :
    ∃ b, isOrdSet P.r b ∧ T.r y (A.map b) := by
  obtain ⟨seed,_,_,gen⟩ := activeGenerators A
  obtain ⟨f,i,ev,_⟩ := gen y
  obtain ⟨b,ob,cap⟩ := graphBound Z wf f.val
  have e := (activeElementary A capsF ![f.val,b]).mp ((capsReal P _ _).mpr cap)
  have eq : A.map ∘ ![f.val,b] = ![A.map f.val,A.map b] := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun l => Fin.elim0 l) j
      rfl
  rw [eq] at e
  exact ⟨b,ob,(capsReal T _ _).mp e (seed i) y ev oy⟩

theorem countableBound (Z : SetTheory.models S.r Core.ZFC) (good : Good S)
    (f : ℕ → S.X) (ord : ∀ n, isOrdSet S.r (f n)) :
    ∃ b, isOrdSet S.r b ∧ ∀ n, S.r (f n) b := by
  obtain ⟨w,⟨hw,_⟩,_⟩ := omegaExists _ (zf Z)
  obtain ⟨e,_,_,_,lists⟩ := good.2.2 w ((UP.omegaReal _).mpr hw)
  obtain ⟨g,_,v⟩ := lists f
  obtain ⟨b,ob,cap⟩ := graphBound Z good.1 g
  exact ⟨b,ob,fun n => cap (e n) _ (v n) (ord n)⟩

variable (t : OmegaTree.{u}) (a : ∀ n, t.Act n)

noncomputable def rootMap (n : ℕ) : (t.M 0).X → (t.M n).X :=
  match n with
  | 0 => id
  | k+1 => (a k).map ∘ rootMap (t.parent k)
termination_by n
decreasing_by exact Nat.lt_succ_of_le (PadCompression.bound (t.step k trivial))

theorem rootElementary (n : ℕ) :
    SetTheory.elementary (t.M 0).r (t.M n).r (rootMap t a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [rootMap]; exact fun _ _ => Iff.rfl
    | succ n =>
      rw [rootMap]
      have lt := Nat.lt_succ_of_le (PadCompression.bound (t.step n trivial))
      intro k p s
      exact (ih _ lt p s).trans (activeElementary (a n) p (rootMap t a (t.parent n) ∘ s))

theorem rootCofinal (Z : ∀ n, SetTheory.models (t.M n).r Core.ZFC)
    (good : ∀ n, Good (t.M n)) (n : ℕ) (y : (t.M n).X) (oy : isOrdSet (t.M n).r y) :
    ∃ b, isOrdSet (t.M 0).r b ∧ (t.M n).r y (rootMap t a n b) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [rootMap]
      obtain ⟨b,r,lt⟩ := regularBeyond (Z 0) y oy
      exact ⟨b,r.1.1,lt⟩
    | succ n =>
      rw [rootMap]
      have lt := Nat.lt_succ_of_le (PadCompression.bound (t.step n trivial))
      obtain ⟨x,ox,hy⟩ := cofinal (Z _) (good _).1 (a n) y oy
      obtain ⟨b,ob,hx⟩ := ih _ lt x ox
      have o := (moveOrd (rootElementary t a (t.parent n)) b).mp ob
      exact ⟨b,ob,((moveOrd (activeElementary (a n)) _).mp o).1 _
        ((moveMem (activeElementary (a n)) _ _).mp hx) _ hy⟩

theorem uniformBase (Z : ∀ n, SetTheory.models (t.M n).r Core.ZFC)
    (good : ∀ n, Good (t.M n)) (f : ∀ n, (t.M n).X) (ord : ∀ n, isOrdSet (t.M n).r (f n)) :
    ∃ η : ∀ n, (t.M n).X, (∀ n, isOrdSet (t.M n).r (η n)) ∧
      (∀ n, (t.M n).r (f n) (η n)) ∧ ∀ n, η (n+1) = (a n).map (η (t.parent n)) := by
  choose b ob hb using fun n => rootCofinal t a Z good n (f n) (ord n)
  obtain ⟨z,oz,bz⟩ := countableBound (Z 0) (good 0) b ob
  have o (n) := (moveOrd (rootElementary t a n) z).mp oz
  refine ⟨fun n => rootMap t a n z,o,fun n =>
    (o n).1 _ ((moveMem (rootElementary t a n) _ _).mp (bz n)) _ (hb n),?_⟩
  intro n
  have e : rootMap t a (n+1) = (a n).map ∘ rootMap t a (t.parent n) := by rw [rootMap]
  exact congrFun e z

def enum (q : ClassRec.Rel 1) (S : Stage.{u}) (η : S.X) :=
  OrdinalRec.onOrd S.r rule ![η] (instanceRel S.r q ![η])

theorem enumAt {q : ClassRec.Rel 1} {η : S.X} (h : enum q S η)
    {i b : S.X} (v : instanceRel S.r q ![η] i b) :
    Regular S b ∧ S.r η b ∧
      ∀ j d, S.r j i → instanceRel S.r q ![η] j d → S.r d b := by
  obtain ⟨unique,g,_,hist,u,hu,step⟩ := h.2 i (h.1 _ _ v)
  have eq := unique.unique hu v
  subst u
  have qual := ((ruleReal η i g b).mp step).1
  refine ⟨qual.1,qual.2.1,?_⟩
  intro j d ji vd
  obtain ⟨un,g',_,_,z,hz,st⟩ := h.2 j (h.1 _ _ vd)
  have e := un.unique hz vd
  subst z
  exact qual.2.2 j d ((hist j ji d).mpr vd) ((ruleReal η j g' d).mp st).1.1.1.1

theorem moveEnum {f : P.X → T.X} (el : SetTheory.elementary P.r T.r f)
    {q : ClassRec.Rel 1} {η i b : P.X} (v : instanceRel P.r q ![η] i b) :
    instanceRel T.r q ![f η] (f i) (f b) := by
  unfold instanceRel at *
  have m := (ChangeBase.elementaryFinite el q
    (fun l => l.elim b (fun j => j.elim i ![η]))).mp v
  have eq : f ∘ (fun l : Option (Option (Fin 1)) => l.elim b (fun j => j.elim i ![η])) =
      (fun l : Option (Option (Fin 1)) => l.elim (f b) (fun j => j.elim (f i) ![f η])) := by
    funext l
    rcases l with _|(_|j)
    · rfl
    · rfl
    · have e : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  rw [eq] at m
  exact m

theorem enlarge (Z : ∀ n, SetTheory.models (t.M n).r Core.ZFC)
    (good : ∀ n, Good (t.M n)) (active : ∀ n, t.At n (a n))
    (ξ : ∀ n, (t.M n).X) (desc : Descends t ξ)
    (f : ∀ n, (t.M n).X) (ord : ∀ n, isOrdSet (t.M n).r (f n)) :
    ∃ β : ∀ n, (t.M n).X, (∀ n, Regular (t.M n) (β n)) ∧
      (∀ n, (t.M n).r (f n) (β n)) ∧
      ∀ n, (t.M (n+1)).r (β (n+1)) ((a n).map (β (t.parent n))) := by
  obtain ⟨η,oη,lt,comm⟩ := uniformBase t a Z good f ord
  obtain ⟨q,hq⟩ := transfiniteRecursion.{u} rule
  have h (n) : enum q (t.M n) (η n) :=
    (hq _ (zf (Z n)) _ (total (Z n) (good n).1 _ (oη n))).1
  choose β v using fun n => ((h n).2 _ (desc.1 n)).1.exists
  have facts (n) := enumAt (h n) (v n)
  refine ⟨β,fun n => (facts n).1,fun n => (facts n).1.1.1.1 _ (facts n).2.1 _ (lt n),?_⟩
  intro n
  have step : Route t (t.parent n) (n+1) (a n).map := by
    obtain ⟨dom,hd⟩ := active n
    rw [← Blocks.stepMap _ hd]
    exact Route.cons (f := (t.step n dom).map) (g := id) (Tree.Link.step n dom) (Route.nil (n+1))
  have moved := moveEnum (activeElementary (a n)) (v (t.parent n))
  rw [← comm] at moved
  exact (enumAt (h (n+1)) moved).2.2 _ _ (desc.2 _ _ _ step
    (Nat.lt_succ_of_le (PadCompression.bound (t.step n trivial)))) (v (n+1))

theorem initialOfInaccessible {r : S.X} (h : Inaccessible S r) : isInitial S.r r := by
  have ord := (ordinalRealize S.r (fun _ => r) ()).2.1.mp h.1
  refine ⟨ord,?_⟩
  rintro d hd ⟨f,g,ran,inj⟩
  exact h.2.2.2 d hd ⟨f,g,fun i y _ v => (ordMember ord hd).1 y
    ((ran y).mpr ⟨i,v⟩),fun i j y _ _ => inj i j y⟩

theorem threshold (Z : SetTheory.models S.r Core.ZFC) (wf : WellFounded S.r)
    {c : S.X → ZFSet.{u}} (hc : Images S.r c) {r : S.X} (h : Inaccessible S r) (e : S.X) :
    ∃ b, isOrdSet S.r b ∧ (c e).rank < (c b).rank ∧
      ∃ s, isSuccessorCardinal S.r r s ∧ S.r s b := by
  obtain ⟨s,hs,_⟩ := hartogsSuccessor _ (zf Z) r (initialOfInaccessible h)
  obtain ⟨d,od,eq⟩ := rankExists Z wf hc e
  have ex : ∃ b, Regular S b ∧ S.r s b ∧ S.r d b := by
    rcases (ordinalComparison _ (zf Z) s d hs.2.1.1 od).1 with lt|rfl|gt
    · obtain ⟨b,hb,db⟩ := regularBeyond Z d od
      exact ⟨b,hb,hb.1.1.1 d db s lt,db⟩
    · obtain ⟨b,hb,sb⟩ := regularBeyond Z s hs.2.1.1
      exact ⟨b,hb,sb,sb⟩
    · obtain ⟨b,hb,sb⟩ := regularBeyond Z s hs.2.1.1
      exact ⟨b,hb,sb,hb.1.1.1 s sb d gt⟩
  obtain ⟨b,hb,sb,db⟩ := ex
  exact ⟨b,hb.1.1,eq.trans_lt (ZFSet.rank_lt_of_mem ((hc _ _).mpr ⟨_,db,rfl⟩)),s,hs,sb⟩

/-- The untruncated models and regular cuts required before restricting
the parent functions and the ultrapower maps. -/
structure Levels where
  closed : ∀ n, ThroughContinuum (t.M n)
  zfc : ∀ n, SetTheory.models (t.M n).r Core.ZFC
  good : ∀ n, Good (t.M n)
  c : ∀ n, (t.M n).X → ZFSet.{u}
  images : ∀ n, Images (t.M n).r (c n)
  inj : ∀ n, Function.Injective (c n)
  β : ∀ n, (t.M n).X
  regular : ∀ n, Regular (t.M n) (β n)
  room : ∀ n, ∃ s, Core.isSuccessorCardinal (t.M n).r (a n).B.support s ∧
    (t.M n).r s (β n) ∧ (c n (a n).E.graph).rank < (c n (β n)).rank
  decrease : ∀ n, (t.M (n+1)).r (β (n+1)) ((a n).map (β (t.parent n)))

theorem levels (finiteStages : D01_09b1.stagesExpected.{u})
    (nice : t.Nice) (marked : t.Marked) (Z : SetTheory.models (t.M 0).r Core.ZFC)
    (wf : WellFounded (t.M 0).r) (small : D01_09b1.SmallSets (t.M 0))
    (active : ∀ n, t.At n (a n)) (ξ : ∀ n, (t.M n).X) (desc : Descends t ξ) :
    Nonempty (Levels t a) := by
  have stages (n) := finiteStages t nice marked Z wf small n (fun _ _ => trivial)
  have z n := (stages n).1
  have good n := (stages n).2.1
  choose B c iso im _ using fun n => Mostowski.externalCollapse _ (good n).1 (good n).2.1
  choose b ob rank next using fun n =>
    threshold (z n) (good n).1 (im n) (nice.1 n _ (active n)).1 (a n).E.graph
  obtain ⟨β,reg,lt,dec⟩ := enlarge t a z good active ξ desc b ob
  refine ⟨fun n => (stages n).2.2,z,good,c,im,fun n => (iso n).2.2.1,β,reg,?_,dec⟩
  intro n
  obtain ⟨s,hs,sb⟩ := next n
  exact ⟨s,hs,(reg n).1.1.1 _ (lt n) _ sb,(rank n).trans
    (ZFSet.rank_lt_of_mem ((im n _ _).mpr ⟨_,lt n,rfl⟩))⟩

end Cuts

namespace Segments
open Core Cuts PreExtender ExtenderTruth FiniteClosure.Local
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
variable {M : Model.{u}} {β : M.S.X}

structure Level (M : Model.{u}) (β : M.S.X) where
  zfc : SetTheory.models M.S.r Core.ZFC
  reg : Regular M.S β
  V : M.S.X
  mem : ∀ z, M.S.r z V ↔ (M.val z).rank < (M.val β).rank
  table : M.S.X
  stage : Below M.S.r β → M.S.X
  lookup : ∀ i y, graphValue M.S.r table i.val y ↔ y = stage i
  level : ∀ i z, M.S.r z (stage i) ↔ (M.val z).rank < (M.val i.val).rank

theorem existsLevel (Z : SetTheory.models M.S.r Core.ZFC) (reg : Regular M.S β) :
    Nonempty (Level M β) := by
  obtain ⟨γ,r,h⟩ := regularBeyond Z β reg.1.1
  have o : IsOrdinal M.S.r γ :=
    (ordinalRealize M.S.r (fun _ => γ) ()).2.1.mpr r.1.1
  have l := localOfZFC Z γ
  obtain ⟨t,H⟩ := hierarchy (opsOf M.ext l) l M.wf o
  have read := levelRank M.wf o H M.images M.inj
  obtain ⟨V,v⟩ := (H.1.1.1 β).mp h
  have ex (i : Below M.S.r β) := H.1.1.2 i.val (r.1.1.1 β h _ i.property)
  choose s hs uniq using ex
  exact ⟨Z,reg,V,read β V v,t,s,fun i y => ⟨uniq i y,fun e => e.symm ▸ hs i⟩,
    fun i => read i.val (s i) (hs i)⟩

namespace Level
variable (L : Level M β)
theorem lt {a b : M.S.X} (h : M.S.r a b) : (M.val a).rank < (M.val b).rank :=
  ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr h)

include L in
theorem above {i} (hi : M.S.r i β) : ∃ j, M.S.r j β ∧ M.S.r i j := by
  obtain ⟨w,hw,hwβ⟩ := L.reg.2.1
  exact higher L.reg.1.1
    (infiniteInitialLimit _ (zf L.zfc) β w L.reg.1 hw (L.reg.1.1.1 _ hwβ)) hi

theorem trans : DomainCopy.Trans M.S.r L.V :=
  fun x hx y hy => (L.mem y).mpr ((lt hy).trans ((L.mem x).mp hx))

theorem atTrans (i) : DomainCopy.Trans M.S.r (L.stage i) :=
  fun x hx y hy => (L.level i y).mpr ((lt hy).trans ((L.level i x).mp hx))

theorem cover (x) : M.S.r x L.V ↔ ∃ i, M.S.r x (L.stage i) := by
  constructor
  · intro hx
    obtain ⟨d,od,eq⟩ := rankExists L.zfc M.wf M.images x
    have db := (L.mem x).mp hx
    rw [eq,(ordImage M.images od).rank_lt_iff_mem (ordImage M.images L.reg.1.1),
      memCollapse M.images M.inj] at db
    obtain ⟨j,hj,dj⟩ := L.above db
    exact ⟨⟨j,hj⟩,(L.level _ _).mpr (eq.trans_lt (lt dj))⟩
  · rintro ⟨i,hi⟩
    exact (L.mem x).mpr (((L.level i x).mp hi).trans (lt i.property))

theorem power (i : Below M.S.r β) :
    ∃ j, ∀ x, DomainCopy.Sub M.S.r x (L.stage i) → M.S.r x (L.stage j) := by
  obtain ⟨j,hj,ij⟩ := L.above i.property
  refine ⟨⟨j,hj⟩,fun x sub => (L.level _ _).mpr (lt_of_le_of_lt ?_ (lt ij))⟩
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (M.images _ _).mp hz
  exact (L.level i _).mp (sub y hy)

include L in
theorem boundGraph {k f : M.S.X} (hk : M.S.r k β) (hf : graphOn M.S.r f k)
    (into : ∀ i y, M.S.r i k → graphValue M.S.r f i y → M.S.r y β) :
    ∃ j : Below M.S.r β, M.S.r k j.val ∧
      ∀ i y, M.S.r i k → graphValue M.S.r f i y → M.S.r y j.val := by
  obtain ⟨b,hb,v⟩ := L.reg.2.2 k hk f hf into
  rcases L.reg.1.1.2.2.2.1 k hk b hb with e|e|e
  · subst b
    obtain ⟨j,hj,kj⟩ := L.above hk
    exact ⟨⟨j,hj⟩,kj,fun i y hi hy => (ordMember L.reg.1.1 hj).1 k kj _ (v i y hi hy)⟩
  · exact ⟨⟨b,hb⟩,e,v⟩
  · obtain ⟨j,hj,kj⟩ := L.above hk
    exact ⟨⟨j,hj⟩,kj,fun i y hi hy => (ordMember L.reg.1.1 hj).1 k kj _
      ((ordMember L.reg.1.1 hk).1 b e _ (v i y hi hy))⟩

theorem limitRank {X : Type u} (B : Base X M.S.X) (s : B.s = M.S.r)
    (hk : M.S.r B.cut β) :
    ∃ R : DomainCopy.LimitRank B β L.V, ∀ i, DomainCopy.Trans B.s (R.stage i) := by
  let u : Below B.s β → Below M.S.r β := fun i => ⟨i.val,s ▸ i.property⟩
  let stage := L.stage ∘ u
  have lev (i x) : B.s x (stage i) ↔ (M.val x).rank < (M.val i.val).rank := by
    exact (show B.s x (stage i) ↔ M.S.r x (stage i) by rw [s]).trans (L.level (u i) x)
  have trans (i) : DomainCopy.Trans B.s (stage i) := by
    unfold DomainCopy.Trans DomainCopy.Sub
    rw [s]
    exact L.atTrans _
  have same (x y) : B.s x y ↔ M.S.r x y := by rw [s]
  refine ⟨⟨stage,L.table,?_,?_,?_,s.symm ▸ hk,?_,?_,?_,?_⟩,trans⟩
  · intro i y
    exact (show graphValue B.s L.table i.val y ↔ graphValue M.S.r L.table i.val y by
      exact iff_of_eq (congrArg (fun r => graphValue r L.table i.val y) s)).trans (L.lookup (u i) y)
  · intro x
    rw [show B.s x L.V ↔ M.S.r x L.V by rw [s],L.cover]
    exact ⟨fun ⟨i,h⟩ => ⟨⟨i.val,s.symm ▸ i.property⟩,(same _ _).mpr h⟩,
      fun ⟨i,h⟩ => ⟨u i,(same _ _).mp h⟩⟩
  · intro i hi
    rw [s,L.mem]
    exact lt (s ▸ hi)
  · intro i h x hx
    exact (lev _ _).mpr ((lt (M := M) (s ▸ hx)).trans (lt (s ▸ h)))
  · intro i j h x hx
    exact (lev _ _).mpr (((lev _ _).mp hx).trans (lt (s ▸ h)))
  · intro i
    obtain ⟨j,hj⟩ := L.power (u i)
    refine ⟨⟨j.val,s.symm ▸ j.property⟩,fun x hx => ?_⟩
    exact (lev _ _).mpr ((L.level j x).mp (hj x (fun y hy => s ▸ hx y (s.symm ▸ hy))))
  · intro f hf
    have gf : graphOn M.S.r f.val B.cut := s ▸ f.property
    have test (i : B.K) : graphValue M.S.r f.val (ground i) (value f i) :=
      s ▸ readVal f i
    have into (i y) (hi : M.S.r i B.cut) (hy : graphValue M.S.r f.val i y) : M.S.r y β := by
      obtain ⟨a,ha⟩ := B.identify.surjective ⟨i,s.symm ▸ hi⟩
      have e : ground (B := B) a = i := congrArg Subtype.val ha
      have v := test a
      rw [e] at v
      rw [(gf.1.2 i hi).unique hy v]
      exact s ▸ hf a
    obtain ⟨j,hj,v⟩ := L.boundGraph hk gf into
    exact ⟨⟨j.val,s.symm ▸ j.property⟩,(same _ _).mpr hj,
      fun i => (same _ _).mpr (v _ _ ((same _ _).mp (B.identify i).property) (test i))⟩

noncomputable def model : Model.{u} where
  S := ⟨Below M.S.r L.V,by
    obtain ⟨w,_,hw⟩ := L.reg.2.1
    exact ⟨w,(L.mem w).mpr (lt hw)⟩,fun x y => M.S.r x.val y.val⟩
  val x := M.val x.val
  images := by
    intro x z
    rw [M.images]
    exact ⟨fun ⟨y,hy,ey⟩ => ⟨⟨y,L.trans _ x.property y hy⟩,hy,ey⟩,
      fun ⟨y,hy,ey⟩ => ⟨y.val,hy,ey⟩⟩
  inj := fun _ _ e => Subtype.ext (M.inj e)

theorem modelMem (z) : z ∈ L.model.set ↔ ∃ x, M.val x = z ∧ z.rank < (M.val β).rank := by
  rw [Model.set,ZFSet.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl,(L.mem _).mp x.property⟩
  · rintro ⟨x,rfl,hx⟩
    exact ⟨⟨x,(L.mem x).mpr hx⟩,rfl⟩

theorem boundedGraph {g w} (hg : graphOn M.S.r g w) (j : Below M.S.r β)
    (index : ∀ i : Below M.S.r w, M.S.r i.val (L.stage j))
    (ran : ∀ i y, graphValue M.S.r g i y → M.S.r y (L.stage j)) :
    M.S.r g L.V := by
  obtain ⟨l,hl⟩ := L.power j
  obtain ⟨m,hm⟩ := L.power l
  obtain ⟨n,hn⟩ := L.power m
  apply (L.cover g).mpr
  refine ⟨n,hn g ?_⟩
  intro p hp
  obtain ⟨i,hi,y,py⟩ := hg.2 p hp
  have ey := ran i y ⟨p,hp,py⟩
  obtain ⟨s,hs,u,hu,q⟩ := py
  apply hm
  intro z hz
  rcases (q z).mp hz with rfl|rfl
  · apply hl
    intro x hx
    rcases (hs x).mp hx with rfl|rfl <;> exact index ⟨_,hi⟩
  · apply hl
    intro x hx
    rcases (hu x).mp hx with rfl|rfl
    · exact index ⟨_,hi⟩
    · exact ey

open Reflection ExtenderTruth.Codes ExtenderTruth.Ambient in
theorem graphInside {w : M.S.X} (hw : M.S.r w β)
    (f : Below M.S.r w → M.S.X) (inside : ∀ i, M.S.r (f i) L.V)
    {g} (hg : graphOn M.S.r g w) (val : ∀ i, graphValue M.S.r g i.val (f i)) :
    M.S.r g L.V := by
  let R := fun i d => M.S.r d β ∧ ∃ y t, graphValue M.S.r g i y ∧
    graphValue M.S.r L.table d t ∧ M.S.r y t
  have ex (i) (hi : M.S.r i w) : ∃ d, R i d := by
    let a : Below M.S.r w := ⟨i,hi⟩
    obtain ⟨d,hd⟩ := (L.cover _).mp (inside a)
    exact ⟨_,d.property,_,_,val a,(L.lookup d _).mpr rfl,hd⟩
  obtain ⟨t,ht,vt⟩ := Local.choose (opsOf M.ext (localOfZFC L.zfc w)) (R := R) (by
    intro α i d
    unfold R
    repeat' first | apply graphC | apply D.mem | apply memC | apply D.ex | apply D.and) ex
  have into (i y) (hi : M.S.r i w) (hy : graphValue M.S.r t i y) : M.S.r y β := by
    obtain ⟨d,hd,q⟩ := vt i hi
    rw [(ht.1.2 i hi).unique hy hd]
    exact q.1
  obtain ⟨j,hj,v⟩ := L.boundGraph hw ht into
  have index (i : Below M.S.r w) : M.S.r i.val (L.stage j) :=
    (L.level j _).mpr ((lt i.property).trans (lt hj))
  have ran (i : Below M.S.r w) : M.S.r (f i) (L.stage j) := by
    obtain ⟨d,hd,db,y,u,hy,hu,m⟩ := vt i.val i.property
    rw [(L.lookup ⟨d,db⟩ _).mp hu,(hg.1.2 _ i.property).unique hy (val i)] at m
    exact (L.level j _).mpr (((L.level ⟨d,db⟩ _).mp m).trans
      (lt (v i.val d i.property hd)))
  apply L.boundedGraph hg j index
  intro i y h
  have hi := (hg.1.1 i).mpr ⟨y,h⟩
  rw [(hg.1.2 i hi).unique h (val ⟨i,hi⟩)]
  exact ran _

theorem countablyClosed (cl : ThroughContinuum M.S) : CountablyClosed L.model.S := by
  obtain ⟨w,hw,lists⟩ := cl M.val M.images Ordinal.omega0 (by
    rw [← ord_aleph0,ord_le_ord]
    exact aleph0_le_continuum)
  have ow := (standardOmega M.images M.inj hw M.ext).1
  obtain ⟨a,oa,ha⟩ := L.reg.2.1
  have eq : a = w := M.ext a w fun i => ⟨oa.2 _ ow.1 i,ow.2 _ oa.1 i⟩
  subst a
  let w' : L.model.S.X := ⟨w,(L.mem _).mpr (lt ha)⟩
  apply countableAtOmega (a := w') L.model.images L.model.inj L.model.ext hw
  intro f
  let idx : Below M.S.r w → Below L.model.S.r w' :=
    fun i => ⟨⟨i.val,L.trans w w'.property _ i.property⟩,i.property⟩
  let F := fun i => (f (idx i)).val
  obtain ⟨g,hg,v⟩ := lists F
  let g' : L.model.S.X := ⟨g,L.graphInside ha F (fun i => (f (idx i)).property) hg v⟩
  refine ⟨g',(graphCollapse L.model.images L.model.inj).mpr ?_⟩
  intro z
  change z ∈ M.val g ↔ _
  rw [(graphCollapse M.images M.inj (f := F)).mp ⟨hg,v⟩]
  exact ⟨fun ⟨i,e⟩ => ⟨idx i,e⟩,fun ⟨i,e⟩ => ⟨⟨i.val.val,i.property⟩,e⟩⟩

end Level
end Segments

namespace Cuts.Levels
open Core Segments PreExtender
noncomputable section
variable {t : OmegaTree.{u}} {a : ∀ n, t.Act n} (D : Levels t a)

def ambient (n : ℕ) : Model.{u} := ⟨t.M n,D.c n,D.images n,D.inj n⟩

def base (n : ℕ) : Level (D.ambient n) (D.β n) :=
  Classical.choice (existsLevel (D.zfc n) (D.regular n))

def γ (n : ℕ) := (a n).map (D.β (t.parent n))

theorem imageRegular (n : ℕ) : Regular (t.M (n+1)) (D.γ n) :=
  (regularIff (A := D.ambient (t.parent n)) (P := D.ambient (n+1))
    (activeElementary (a n)) _).mp (D.regular _)

def full (n : ℕ) : Level (D.ambient (n+1)) (D.γ n) :=
  Classical.choice (existsLevel (D.zfc _) (D.imageRegular n))

def d (n : ℕ) : (D.full n).model.S.X :=
  ⟨D.β (n+1),(D.full n).mem _ |>.mpr (Level.lt (M := D.ambient (n+1)) (D.decrease n))⟩

theorem closedSegments (n : ℕ) :
    CountablyClosed (D.base n).model.S ∧ CountablyClosed (D.full n).model.S :=
  ⟨(D.base n).countablyClosed (D.closed _),(D.full n).countablyClosed (D.closed _)⟩

theorem cut (n : ℕ) (z : ZFSet.{u}) :
    z ∈ (D.base (n+1)).model.set ↔ z ∈ (D.full n).model.set ∧
      z.rank < ((D.full n).model.val (D.d n)).rank := by
  refine ((D.base (n+1)).modelMem z).trans (Iff.trans ?_ (and_congr ((D.full n).modelMem z).symm Iff.rfl))
  have lt := Level.lt (M := D.ambient (n+1)) (D.decrease n)
  exact ⟨fun ⟨x,hx,b⟩ => ⟨⟨x,hx,b.trans lt⟩,b⟩,fun ⟨⟨x,hx,_⟩,b⟩ => ⟨x,hx,b⟩⟩

theorem supportLt (n : ℕ) : (t.M n).r (a n).B.support (D.β n) := by
  obtain ⟨s,hs,sb,_⟩ := D.room n
  exact (D.regular n).1.1.1 _ sb _ hs.2.2.1

def support (n : ℕ) : (D.base n).model.S.X :=
  ⟨(a n).B.support,((D.base n).mem _).mpr (Level.lt (M := D.ambient n) (D.supportLt n))⟩

def extender (n : ℕ) : (D.base n).model.S.X :=
  ⟨(a n).E.graph,((D.base n).mem _).mpr (D.room n).choose_spec.2.2⟩

def critical (n : ℕ) : (D.base n).model.S.X :=
  ⟨(a n).B.κ,(D.base n).trans _ (D.support n).property _
    (show (t.M n).r (a n).B.κ (a n).B.support from (a n).supply ▸ (a n).B.lt)⟩

theorem above (nice : t.Nice) (active : ∀ n, t.At n (a n)) (n : ℕ) :
    (D.base n).model.val (D.support n) ∈ (D.full n).model.val (D.d n) := by
  have oi := (nice.1 n _ (active n)).1.1
  have lt := rankSmaller oi (nice.2 n (n+1) (Nat.lt_succ_self _) _ _
    (active n) (active (n+1))) (D.images n) (D.images (n+1))
  exact ((ordinalCollapse oi (D.images n)).rank_lt_iff_mem
    (ordImage (D.images (n+1)) (D.regular (n+1)).1.1)).mp
    (lt.trans (Level.lt (M := D.ambient (n+1)) (D.supportLt _)))

theorem parentLt (marked : t.Marked) (active : ∀ n, t.At n (a n)) (n : ℕ) :
    (t.M (t.parent n)).r (a n).B.cut (D.β (t.parent n)) := by
  have o : IsOrdinal (t.M n).r (a n).B.κ := (a n).supply ▸ (a n).B.small.ord
  have op : IsOrdinal (t.M (t.parent n)).r (a n).B.cut :=
    (a n).parent ▸ (a n).B.ground.ord
  have eq := (groundCollapse (a n) (D.good n) (D.images n) (D.images (t.parent n))).1
  rw [← memCollapse (D.images _) (D.inj _),
    ← (ordinalCollapse op (D.images _)).rank_lt_iff_mem
      (ordImage (D.images _) (D.regular _).1.1),eq]
  rcases (PadCompression.bound (t.step n trivial)).eq_or_lt with e|lt
  · rw [congrArg (fun i => (D.c i (D.β i)).rank) e]
    have h : (t.M n).r (a n).B.κ (a n).B.support := (a n).supply ▸ (a n).B.lt
    exact (Level.lt (M := D.ambient n) h).trans (Level.lt (M := D.ambient n) (D.supportLt n))
  · obtain ⟨i,le,_,b,hb,first,sm⟩ := marked n _ (active n) lt
    have e : i = t.parent n := le_antisymm
      (le_of_not_gt fun h => first _ le_rfl (by omega) _ (active _)) le
    subst i
    have eb : b = a (t.parent n) := by
      obtain ⟨h,hh⟩ := hb
      obtain ⟨g,hg⟩ := active (t.parent n)
      exact Option.some.inj (hh.symm.trans hg)
    subst b
    exact (rankSmaller o sm (D.images n) (D.images _)).trans
      (Level.lt (M := D.ambient _) (D.supportLt _))

def parentPoint (marked : t.Marked) (active : ∀ n, t.At n (a n)) (n : ℕ) :
    (D.base (t.parent n)).model.S.X :=
  ⟨(a n).B.cut,((D.base _).mem _).mpr
    (Level.lt (M := D.ambient (t.parent n)) (D.parentLt marked active n))⟩

theorem parentLimit (marked : t.Marked) (active : ∀ n, t.At n (a n)) (n : ℕ) :
    ∃ R : DomainCopy.LimitRank (a n).B (D.β (t.parent n)) (D.base (t.parent n)).V,
      ∀ i, DomainCopy.Trans (a n).B.s (R.stage i) :=
  (D.base _).limitRank (a n).B (a n).parent (D.parentLt marked active n)

theorem parentInstances (marked : t.Marked) (active : ∀ n, t.At n (a n)) (n : ℕ) :
    CopyCut.Instances (D.base (t.parent n)).model.S.r (D.parentPoint marked active n) := by
  obtain ⟨R,tr⟩ := D.parentLimit marked active n
  have h := CopyCut.regular (a n).fragment _ _ R tr
  have transfer {X : Type u} {r s : X → X → Prop} (eq : r = s)
      (V k : X) (hr : r k V) (hs : s k V) :
      (letI : Nonempty (Below r V) := ⟨⟨k,hr⟩⟩
       CopyCut.Instances (fun x y : Below r V => r x.val y.val) ⟨k,hr⟩) →
      (letI : Nonempty (Below s V) := ⟨⟨k,hs⟩⟩
       CopyCut.Instances (fun x y : Below s V => s x.val y.val) ⟨k,hs⟩) := by
    subst s
    exact id
  exact transfer (a n).parent _ _ (R.ordinals _ R.above)
    (D.parentPoint marked active n).property h

end
end Cuts.Levels

namespace Segments.Level
open private evalCollapse from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
open Core Cuts PreExtender FirstOrder.Language
variable {M : Model.{u}} {β : M.S.X} (L : Level M β)

theorem inclusion : DomainCopy.Diagram L.model.S.r M.S.r
    (fun x y => x.val = y) where
  eq := by rintro x _ y _ rfl rfl; exact Subtype.ext_iff
  mem := by rintro x _ y _ rfl rfl; rfl
  left := fun _ x _ => ⟨_,rfl⟩
  right := by
    rintro x _ rfl y hy
    exact ⟨⟨y,L.trans _ x.property _ hy⟩,rfl⟩

theorem memberStage (i) : M.S.r (L.stage i) L.V := by
  obtain ⟨j,h⟩ := L.power i
  exact (L.cover _).mpr ⟨j,h _ (fun _ hz => hz)⟩

/-- Relativized collection and choice for every ordinal domain below β.
We bound a graph of witness levels using the table in the ambient model. -/
theorem instances (a : L.model.S.X) (ha : M.S.r a.val β) :
    CopyCut.Instances L.model.S.r a := by
  let _ := Core.interpret M.S.r
  intro n p s
  let R := fun x y : L.model.S.X => Core.satisfies L.model.S.r p
    (fun i => i.elim y (fun j => j.elim x s))
  let v : Fin (n+1) → M.S.X := Fin.cons L.V (fun i => (s i).val)
  let k : Option (Option (Fin (n+1))) := some (some 0)
  let q : BinaryForm (Fin (n+1)) := Core.mem none k ⊓
    Core.translate (Core.mem none (some k)) (Option.map (Option.map Fin.succ)) p
  let T := fun x y => Core.satisfies M.S.r q (fun i => i.elim y (fun j => j.elim x v))
  have test (x y : L.model.S.X) : T x.val y.val ↔ M.S.r y.val L.V ∧ R x y := by
    apply Formula.realize_inf.trans
    apply and_congr Iff.rfl
    symm
    apply interpretation M.S.r {z | M.S.r z L.V} (Core.mem none (some k))
      (Option.map (Option.map Fin.succ)) p (fun i => i.elim y (fun j => j.elim x s))
      (fun i => i.elim y.val (fun j => j.elim x.val v))
    · rintro (_|(_|i))
      · rfl
      · rfl
      · simp [v,Option.elim]
    · intro z
      rfl
  have build (tot : ∀ x, L.model.S.r x a → ∃ y, R x y) :
      ∃ b g, graphOn L.model.S.r g a ∧ ∀ x, L.model.S.r x a →
        ∃ y, L.model.S.r y b ∧ graphValue L.model.S.r g x y ∧ R x y := by
    let idx : Below M.S.r a.val → L.model.S.X :=
      fun i => ⟨i.val,L.trans _ a.property _ i.property⟩
    have ex (i) (hi : M.S.r i a.val) : ∃ y, T i y := by
      obtain ⟨y,hy⟩ := tot (idx ⟨i,hi⟩) hi
      exact ⟨y.val,(test _ _).mpr ⟨y.property,hy⟩⟩
    obtain ⟨f,hf,h⟩ := ((localOfZFC L.zfc a.val).2 _ q v).2 ex
    have all (i : Below M.S.r a.val) : ∃ y : L.model.S.X,
        graphValue M.S.r f i.val y.val ∧ R (idx i) y := by
      obtain ⟨y,hy,t⟩ := h _ i.property
      have hyV : M.S.r y L.V := (Formula.realize_inf.mp t).1
      exact ⟨⟨y,hyV⟩,hy,((test (idx i) ⟨y,hyV⟩).mp t).2⟩
    choose F val ok using all
    have inside := L.graphInside ha (fun i => (F i).val) (fun i => (F i).property) hf val
    obtain ⟨j,hj⟩ := (L.cover f).mp inside
    let b : L.model.S.X := ⟨L.stage j,L.memberStage j⟩
    let g : L.model.S.X := ⟨f,inside⟩
    refine ⟨b,g,L.inclusion.rev.graph (f := f) (g := g) (x := a.val) (y := a) rfl rfl hf,?_⟩
    intro x hx
    let i : Below M.S.r a.val := ⟨x.val,hx⟩
    have ev : graphValue L.model.S.r g x (F i) :=
      (evalCollapse L.model.images L.model.inj).mpr ((evalCollapse M.images M.inj).mp (val i))
    refine ⟨F i,?_,ev,ok i⟩
    obtain ⟨z,hz,_,_,u,hu,m⟩ := val i
    exact L.atTrans j u (L.atTrans j z (L.atTrans j f hj z hz) u ((m _).mpr (.inr rfl)))
      _ ((hu _).mpr (.inr rfl))
  constructor
  · intro total
    obtain ⟨b,_,_,hb⟩ := build total
    refine ⟨b,fun x hx => ?_⟩
    obtain ⟨y,hy,_,r⟩ := hb x hx
    exact ⟨y,hy,r⟩
  · intro total
    obtain ⟨_,g,hg,h⟩ := build total
    refine ⟨g,hg,fun x hx => ?_⟩
    obtain ⟨y,_,v',r⟩ := h x hx
    exact ⟨y,v',r⟩

theorem together (x y : L.model.S.X) :
    ∃ j, M.S.r x.val (L.stage j) ∧ M.S.r y.val (L.stage j) := by
  rcases le_total (M.val x.val).rank (M.val y.val).rank with h|h
  · obtain ⟨j,hj⟩ := (L.cover _).mp y.property
    exact ⟨j,(L.level _ _).mpr (h.trans_lt ((L.level _ _).mp hj)),hj⟩
  · obtain ⟨j,hj⟩ := (L.cover _).mp x.property
    exact ⟨j,hj,(L.level _ _).mpr (h.trans_lt ((L.level _ _).mp hj))⟩

theorem subsetClosed {x y} (h : M.S.r x L.V) (sub : setIncl M.S.r y x) : M.S.r y L.V := by
  apply (L.mem _).mpr
  refine lt_of_le_of_lt (ZFSet.rank_mono ?_) ((L.mem x).mp h)
  intro z hz
  obtain ⟨t,ht,rfl⟩ := (M.images _ _).mp hz
  exact (memCollapse M.images M.inj).mpr (sub t ht)

theorem evalIff (f x y : L.model.S.X) :
    graphValue L.model.S.r f x y ↔ graphValue M.S.r f.val x.val y.val :=
  (evalCollapse L.model.images L.model.inj).trans (evalCollapse M.images M.inj).symm

theorem choice : Core.satisfies L.model.S.r Core.choiceAx default := by
  apply (choiceSemantics _).mpr
  rintro I A ⟨g,h⟩
  have ga := L.inclusion.graph (f := A) (x := I) rfl rfl g
  obtain ⟨j,ij,aj⟩ := L.together I A
  have below {i y} (ev : graphValue M.S.r A.val i y) : M.S.r y (L.stage j) := by
    obtain ⟨p,hp,_,_,q,hq,r⟩ := ev
    exact L.atTrans j q (L.atTrans j p (L.atTrans j A.val aj p hp) q
      ((r q).mpr (.inr rfl))) _ ((hq y).mpr (.inr rfl))
  obtain ⟨f,hf,s⟩ := (choiceSemantics M.S.r).mp (L.zfc _ (.inl rfl)) I.val A.val
    ⟨ga,by
      intro i hi y hy
      let i' : L.model.S.X := ⟨i,L.trans _ I.property _ hi⟩
      let y' : L.model.S.X := ⟨y,L.trans _ (L.memberStage j) _ (below hy)⟩
      obtain ⟨x,hx⟩ := h i' hi y' ((L.evalIff A i' y').mpr hy)
      exact ⟨x.val,hx⟩⟩
  have fk : M.S.r f L.V := by
    apply L.boundedGraph hf j (fun i => L.atTrans j _ ij _ i.property)
    intro i x hx
    have hi := (hf.1.1 i).mpr ⟨x,hx⟩
    obtain ⟨y,hy⟩ := (ga.1.1 i).mp hi
    obtain ⟨t,ht,vt⟩ := s i hi y hy
    rw [(hf.1.2 _ hi).unique hx vt]
    exact L.atTrans j y (below hy) t ht
  let F : L.model.S.X := ⟨f,fk⟩
  refine ⟨F,L.inclusion.rev.graph (g := F) (y := I) rfl rfl hf,?_⟩
  intro i hi y hy
  obtain ⟨x,hx,vx⟩ := s i.val hi y.val ((L.evalIff A i y).mp hy)
  exact ⟨⟨x,L.trans _ y.property _ hx⟩,hx,(L.evalIff F i _).mpr vx⟩

theorem separation {n} (p : Form (Option (Fin n))) :
    Core.satisfies L.model.S.r (Core.separation p) default := by
  apply (separationSemantics _ p).mpr
  intro a v
  let j : Option (Fin (n+1)) := some 0
  let q := Core.translate (Core.mem none (some j)) (Option.map Fin.succ) p
  let w : Fin (n+1) → M.S.X := Fin.cons L.V (fun i => (v i).val)
  obtain ⟨b,hb,_⟩ := exactSubset M.S.r (zf L.zfc) q w a.val
  refine ⟨⟨b,L.subsetClosed a.property (fun x hx => ((hb x).mp hx).1)⟩,?_⟩
  intro x
  apply (hb x.val).trans
  apply and_congr_right'
  symm
  apply interpretation M.S.r {y | M.S.r y L.V} (Core.mem none (some j)) (Option.map Fin.succ)
    p (fun i => i.elim x v) (fun i => i.elim x.val w)
  · rintro (_|i)
    · rfl
    · simp [w,Option.elim]
  · intro z
    rfl

theorem theory (a : L.model.S.X) (ha : M.S.r a.val β) :
    LocalTheory L.model.S a := by
  refine ⟨?_,L.instances a ha⟩
  intro p hp
  rcases hp with h|⟨n,q,rfl⟩
  · have z := L.zfc
    have l := localOfZFC z β
    have o := FiniteClosure.Local.opsOf M.ext l
    obtain ⟨w,hw,wb⟩ := L.reg.2.1
    let W : L.model.S.X := ⟨w,(L.mem w).mpr (lt wb)⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (extensionalitySemantics _).mpr L.model.ext
    · apply (emptySetSemantics _).mpr
      obtain ⟨x,hx,e⟩ := hw.1.1
      exact ⟨⟨x,L.trans _ W.property _ hx⟩,fun y => e y.val⟩
    · apply (pairingSemantics _).mpr
      intro x y
      obtain ⟨i,hx,hy⟩ := L.together x y
      obtain ⟨j,hj⟩ := L.power i
      obtain ⟨b,hb⟩ := FiniteClosure.Local.pair o x.val y.val
      have hi : M.S.r b L.V := by
        refine (L.cover b).mpr ⟨j,hj b ?_⟩
        intro z hz
        rcases (hb z).mp hz with e|e
        · exact e.symm ▸ hx
        · exact e.symm ▸ hy
      exact ⟨⟨b,hi⟩,(twoCollapse L.model.images L.model.inj).mpr
        ((twoCollapse M.images M.inj).mp hb)⟩
    · apply (unionSemantics _).mpr
      intro x
      obtain ⟨b,hb⟩ := FiniteClosure.Local.union o x.val
      obtain ⟨i,hi⟩ := (L.cover _).mp x.property
      have inside : M.S.r b L.V := by
        apply L.subsetClosed (L.memberStage i)
        intro t ht
        obtain ⟨y,hy,ty⟩ := (hb t).mp ht
        exact L.atTrans i y (L.atTrans i _ hi y hy) t ty
      refine ⟨⟨b,inside⟩,fun t => (hb t.val).trans ?_⟩
      exact ⟨fun ⟨y,hy,ty⟩ => ⟨⟨y,L.trans _ x.property _ hy⟩,hy,ty⟩,
        fun ⟨y,hy,ty⟩ => ⟨y.val,hy,ty⟩⟩
    · apply (powerSetSemantics _).mpr
      intro x
      obtain ⟨b,hb⟩ := FiniteClosure.Local.power l x.val
      obtain ⟨i,hi⟩ := (L.cover _).mp x.property
      obtain ⟨j,hj⟩ := L.power i
      have inside : M.S.r b L.V := by
        apply L.subsetClosed (L.memberStage j)
        intro y hy
        exact hj y (fun t ht => L.atTrans i _ hi t ((hb y).mp hy t ht))
      refine ⟨⟨b,inside⟩,fun y => (hb y.val).trans ?_⟩
      exact ⟨fun h t => h t.val,fun h t ht => h ⟨t,L.trans _ y.property _ ht⟩ ht⟩
    · apply (infinitySemantics _).mpr
      obtain ⟨x,hx,e⟩ := hw.1.1
      refine ⟨W,⟨⟨x,L.trans _ W.property _ hx⟩,hx,fun y => e y.val⟩,?_⟩
      intro y hy
      obtain ⟨b,hb,s⟩ := hw.1.2 y.val hy
      exact ⟨⟨b,L.trans _ W.property _ hb⟩,hb,fun t =>
        (s t.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩
    · apply (foundationSemantics _).mpr
      rintro x ⟨y,hy⟩
      obtain ⟨b,hb,min⟩ := L.model.wf.has_min {b | L.model.S.r b x} ⟨y,hy⟩
      exact ⟨b,hb,fun i hi ib => min i ib hi⟩
    · exact L.choice
  · exact L.separation q


theorem ordinalDown (a : L.model.S.X) (oa : isOrdSet M.S.r a.val) :
    isOrdSet L.model.S.r a := by
  obtain ⟨tr,_,irr,tri,trans⟩ := oa
  refine ⟨fun x hx y hy => tr _ hx _ hy,?_,fun x hx => irr _ hx,?_,?_⟩
  · intro b _ hb
    exact L.model.wf.has_min {x | L.model.S.r x b} hb
  · intro x hx y hy
    exact (tri x.val hx y.val hy).imp Subtype.ext id
  · intro x hx y hy z hz
    exact trans x.val hx y.val hy z.val hz

theorem evalUp {f : L.model.S.X} {x y}
    (v : graphValue M.S.r f.val x y) :
    ∃ i j : L.model.S.X, i.val = x ∧ j.val = y ∧ graphValue L.model.S.r f i j :=
  L.inclusion.rev.val (g := f) rfl v

theorem sameSizeUp {x y : L.model.S.X} (h : sameSize L.model.S.r x y) :
    sameSize M.S.r x.val y.val := by
  obtain ⟨f,hf,r,inj⟩ := h
  refine ⟨f.val,L.inclusion.graph (f := f) (x := x) rfl rfl hf,?_,?_⟩
  · intro z
    constructor
    · intro hz
      let j : L.model.S.X := ⟨z,L.trans _ y.property _ hz⟩
      obtain ⟨i,hi⟩ := (r j).mp hz
      exact ⟨i.val,(L.evalIff f i j).mp hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨k,j,_,rfl,ev⟩ := L.evalUp (f := f) hi
      exact (r j).mpr ⟨k,ev⟩
  · intro i j z hi hj
    obtain ⟨x,t,rfl,rfl,u⟩ := L.evalUp (f := f) hi
    obtain ⟨y,w,rfl,ew,v⟩ := L.evalUp (f := f) hj
    have e : w = t := Subtype.ext ew
    subst w
    exact congrArg Subtype.val (inj x y t u v)

theorem initialDown (a : L.model.S.X) (ia : isInitial M.S.r a.val) :
    isInitial L.model.S.r a :=
  ⟨L.ordinalDown a ia.1,fun d hd h => ia.2 d.val hd (L.sameSizeUp h)⟩

theorem omegaDown (w : L.model.S.X) (hw : Omega.leastInductive M.S.r w.val) :
    Omega.leastInductive L.model.S.r w := by
  obtain ⟨z,hz,e⟩ := hw.1.1
  refine ⟨⟨⟨⟨z,L.trans _ w.property _ hz⟩,hz,fun y => e y.val⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨b,hb,s⟩ := hw.1.2 _ hx
    exact ⟨⟨b,L.trans _ w.property _ hb⟩,hb,fun t =>
      (s t.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩
  · intro a ha x hx
    apply hw.2 a.val _ x.val hx
    obtain ⟨⟨b,hb,eb⟩,next⟩ := ha
    constructor
    · exact ⟨b.val,hb,fun t ht => eb ⟨t,L.trans _ b.property _ ht⟩ ht⟩
    · intro i hi
      let j : L.model.S.X := ⟨i,L.trans _ a.property _ hi⟩
      obtain ⟨y,hy,sy⟩ := next j hi
      refine ⟨y.val,hy,fun t => ?_⟩
      constructor
      · intro ht
        let u : L.model.S.X := ⟨t,L.trans _ y.property _ ht⟩
        exact ((sy u).mp ht).imp id (congrArg Subtype.val)
      · rintro (ht|rfl)
        · exact (sy ⟨t,L.trans _ j.property _ ht⟩).mpr (.inl ht)
        · exact (sy j).mpr (.inr rfl)

theorem regularDown (a : L.model.S.X) (reg : Regular M.S a.val) :
    Regular L.model.S a := by
  obtain ⟨w,hw,wa⟩ := reg.2.1
  let W : L.model.S.X := ⟨w,L.trans _ a.property _ wa⟩
  refine ⟨L.initialDown a reg.1,⟨W,L.omegaDown W hw,wa⟩,?_⟩
  intro d hd f hf into
  have gf := L.inclusion.graph (f := f) (x := d) rfl rfl hf
  obtain ⟨b,hb,v⟩ := reg.2.2 d.val hd f.val gf (by
    intro i y hi hy
    obtain ⟨x,z,rfl,rfl,hz⟩ := L.evalUp (f := f) hy
    exact into x z hi hz)
  exact ⟨⟨b,L.trans _ a.property _ hb⟩,hb,fun i y hi hy =>
    v i.val y.val hi ((L.evalIff f i y).mp hy)⟩

theorem inaccessibleDown (a : L.model.S.X) (ha : Inaccessible M.S a.val) :
    Inaccessible L.model.S a := by
  have reg := L.regularDown a ⟨initialOfInaccessible ha,ha.2.1,ha.2.2.1⟩
  refine ⟨(ordinalRealize _ (fun _ => a) ()).2.1.mpr reg.1.1,reg.2.1,reg.2.2,?_⟩
  rintro d hd ⟨f,hf,into,inj⟩
  refine ha.2.2.2 d.val hd ⟨f.val,L.inclusion.graph (f := f) (x := a) rfl rfl hf,?_,?_⟩
  · intro i y hi hy z hz
    obtain ⟨u,v,rfl,rfl,ev⟩ := L.evalUp (f := f) hy
    exact into u v hi ev ⟨z,L.trans _ v.property _ hz⟩ hz
  · intro i j y hi hj hy hz
    obtain ⟨u,v,rfl,rfl,h⟩ := L.evalUp (f := f) hy
    obtain ⟨x,t,rfl,et,e⟩ := L.evalUp (f := f) hz
    have eq : t = v := Subtype.ext et
    subst t
    exact congrArg Subtype.val (inj u x v hi hj h e)

end Segments.Level

namespace Segments.Level
open Core
variable {M N : Model.{u}} {β : M.S.X} {γ : N.S.X} (L : Level M β) (K : Level N γ)
  {j : M.S.X → N.S.X} (el : SetTheory.elementary M.S.r N.S.r j) (eq : j β = γ)

include el eq in
theorem moveMem (x : M.S.X) : M.S.r x L.V ↔ N.S.r (j x) K.V := by
  subst γ
  rw [L.mem,K.mem]
  exact rankIff (A := M) (P := N) el (localOfZFC K.zfc _) K.reg x

include el eq in
theorem moveLevel : j L.V = K.V := by
  subst γ
  let p : TupleForm 2 := Core.univ ((Core.mem none (some 1)).iff
    (FirstOrder.Language.Formula.relabel ![some 0,none] rankF))
  have test (A : Model.{u}) (a b : A.S.X) (loc : LocalTheory A.S a) (reg : Regular A.S a) :
      Core.satisfies A.S.r p ![a,b] ↔
      ∀ x, A.S.r x b ↔ (A.val x).rank < (A.val a).rank := by
    let _ := Core.interpret A.S.r
    unfold Core.satisfies p
    rw [univClause]
    apply forall_congr'
    intro x
    rw [FirstOrder.Language.Formula.realize_iff,FirstOrder.Language.Formula.realize_relabel]
    refine iff_congr Iff.rfl ?_
    have e : (fun i : Option (Fin 2) => i.elim x ![a,b]) ∘ ![some 0,none] = ![a,x] := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · rfl
      · refine Fin.cases ?_ (fun l => Fin.elim0 l) k
        rfl
    rw [e]
    exact rankReal loc reg x
  have moved := (el p ![β,L.V]).mp ((test M β L.V (localOfZFC L.zfc β) L.reg).mpr L.mem)
  have e : j ∘ ![β,L.V] = ![j β,j L.V] := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun l => Fin.elim0 l) k
      rfl
  rw [e] at moved
  exact N.ext _ _ fun x =>
    ((test N _ _ (localOfZFC K.zfc _) K.reg).mp moved x).trans (K.mem x).symm

include el eq in
theorem restrictElementary (f : L.model.S.X → K.model.S.X)
    (hf : ∀ x, (f x).val = j x.val) : SetTheory.elementary L.model.S.r K.model.S.r f := by
  intro n p s
  refine (setInterpretation M.S.r L.V p s).trans ?_
  apply Iff.trans (ChangeBase.elementaryFinite el _ _)
  refine Iff.trans ?_ (setInterpretation N.S.r K.V p (f ∘ s)).symm
  apply iff_of_eq
  apply congrArg (Core.truth N.S.r _)
  funext i
  cases i with
  | none => exact L.moveLevel K el eq
  | some i => exact (hf (s i)).symm
end Segments.Level

namespace Cuts.Levels
noncomputable section
variable {t : OmegaTree.{u}} {a : ∀ n, t.Act n} (D : Levels t a)

def map (n : ℕ) (x : (D.base (t.parent n)).model.S.X) : (D.full n).model.S.X :=
  ⟨(a n).map x.val,((D.base _).moveMem (D.full n) (activeElementary (a n)) rfl _).mp x.property⟩

theorem elementary (n : ℕ) :
    SetTheory.elementary (D.base (t.parent n)).model.S.r (D.full n).model.S.r (D.map n) :=
  (D.base _).restrictElementary (D.full n) (activeElementary (a n)) rfl _ (fun _ => rfl)

abbrev Edge (n : ℕ) :=
  Active (D.base n).model.S (D.base (t.parent n)).model.S (D.full n).model.S

structure Restricts (n : ℕ) (b : D.Edge n) : Prop where
  critical : b.B.κ = D.critical n
  support : b.B.support = D.support n
  extender : b.E.graph = D.extender n
  parent : b.B.cut.val = (a n).B.cut
  map : b.map = D.map n

theorem assemble (nice : t.Nice) (marked : t.Marked) (active : ∀ n, t.At n (a n))
    (b : ∀ n, D.Edge n) (r : ∀ n, D.Restricts n (b n)) :
    Nonempty (Truncation t a) := by
  have below (n) : (t.M n).r (b n).B.support.val (D.β n) :=
    (r n).support.symm ▸ D.supportLt n
  have above (n) : (D.base n).model.val (b n).B.support ∈ (D.full n).model.val (D.d n) := by
    rw [(r n).support]
    exact D.above nice active n
  have inaccessible (n) : Inaccessible (D.base n).model.S (b n).B.support := by
    rw [(r n).support]
    exact (D.base n).inaccessibleDown _ (nice.1 n _ (active n)).1
  have parent (n) : LocalTheory (D.base (t.parent n)).model.S (b n).B.cut := by
    apply Segments.Level.theory
    exact (r n).parent.symm ▸ D.parentLt marked active n
  let E : Diagram.{u} t.parent :=
    { B := fun n => (D.base n).model
      U := fun n => (D.full n).model
      a := b
      d := D.d
      regular := fun n => (D.full n).regularDown _ (D.regular _)
      above := above
      cut := D.cut
      nice := inaccessible
      supply := fun n => (D.base n).theory _ (below n)
      parent := parent
      target := fun n => (D.full n).theory _ (D.decrease n) }
  refine ⟨D.c,D.images,D.inj,D.β,D.regular,D.room,D.decrease,E,
    fun n => (D.base n).modelMem,fun n => (D.full n).modelMem,?_,?_,D.closedSegments⟩
  · intro n
    change (D.base n).model.val (b n).E.graph = _ ∧
      (D.base n).model.val (b n).B.κ = _ ∧ (D.base n).model.val (b n).B.support = _ ∧ _
    rw [(r n).extender,(r n).critical,(r n).support]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro n x y h
    have e : x.val = y := D.inj _ h
    subst y
    exact congrArg (D.full n).model.val (congrFun (r n).map x)
end
end Cuts.Levels

namespace Segments.Level
open Core PreExtender
noncomputable section
variable {M : Model.{u}} {β : M.S.X} (L : Level M β) (a : L.model.S.X)

def belowEquiv : Below L.model.S.r a ≃ Below M.S.r a.val where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,L.trans _ a.property _ x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def coding (C : Coding M.S.r a.val) : Coding L.model.S.r a where
  ord := (ordinalRealize _ (fun _ => a) ()).2.1.mpr (L.ordinalDown a
    ((ordinalRealize M.S.r (fun _ => a.val) ()).2.1.mp C.ord))
  pair x y := (L.belowEquiv a).symm (C.pair (L.belowEquiv a x) (L.belowEquiv a y))
  onto z := by
    obtain ⟨x,y,h⟩ := C.onto (L.belowEquiv a z)
    exact ⟨(L.belowEquiv a).symm x,(L.belowEquiv a).symm y,congrArg (L.belowEquiv a).symm h⟩
  inj x y b c h := by
    have e := C.inj _ _ _ _ (congrArg (L.belowEquiv a) h)
    exact ⟨(L.belowEquiv a).injective e.1,(L.belowEquiv a).injective e.2⟩
  order x y b c := (C.order (L.belowEquiv a x) (L.belowEquiv a y)
    (L.belowEquiv a b) (L.belowEquiv a c)).trans
      (CopyCut.SegmentTruth.before x.val y.val b.val c.val).symm

theorem pairStage (i : Below M.S.r β) :
    ∃ j, (∀ x, M.S.r x (L.stage i) → M.S.r x (L.stage j)) ∧
      ∀ x y p, M.S.r x (L.stage i) → M.S.r y (L.stage i) →
        kuratowski M.S.r x y p → M.S.r p (L.stage j) := by
  obtain ⟨m,hm⟩ := L.power i
  obtain ⟨n,hn⟩ := L.power m
  refine ⟨n,fun x hx => hn x (fun y hy => hm y
    (L.atTrans i y (L.atTrans i x hx y hy))),?_⟩
  rintro x y p hx hy ⟨s,hs,t,ht,hp⟩
  apply hn
  intro z hz
  apply hm
  intro w hw
  rcases (hp z).mp hz with rfl|rfl
  · rcases (hs w).mp hw with rfl|rfl <;> exact hx
  · rcases (ht w).mp hw with rfl|rfl
    · exact hx
    · exact hy

theorem coded (C : Coding M.S.r a.val) (h : C.coded) : (L.coding a C).coded := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨i,hi⟩ := (L.cover _).mp a.property
  obtain ⟨j,up,pair⟩ := L.pairStage i
  obtain ⟨k,_,outer⟩ := L.pairStage j
  obtain ⟨b,hb,_⟩ := exactSubset M.S.r (Cuts.zf L.zfc)
    (Core.mem none (some (0 : Fin 1))) (fun _ => g) (L.stage k)
  have hb' (x) : M.S.r x b ↔ M.S.r x (L.stage k) ∧ M.S.r x g := hb x
  let f : L.model.S.X := ⟨b,L.subsetClosed (L.memberStage k) (fun x hx => ((hb' x).mp hx).1)⟩
  refine ⟨f,fun p z => ?_⟩
  rw [L.evalIff]
  constructor
  · rintro ⟨q,hq,e⟩
    obtain ⟨x,y,hxy,hz⟩ := (hg p.val z.val).mp ⟨q,((hb' q).mp hq).2,e⟩
    obtain ⟨s,t,hs,ht,st⟩ := L.inclusion.rev.pair (show p.val = p.val from rfl) hxy
    refine ⟨⟨s,?_⟩,⟨t,?_⟩,st,Subtype.ext ?_⟩
    · change M.S.r s.val a.val
      rw [hs]
      exact x.property
    · change M.S.r t.val a.val
      rw [ht]
      exact y.property
    · have us : M.S.r s.val a.val := by rw [hs]; exact x.property
      have ut : M.S.r t.val a.val := by rw [ht]; exact y.property
      have eq : C.pair ⟨s.val,us⟩ ⟨t.val,ut⟩ = C.pair x y :=
        congrArg₂ C.pair (Subtype.ext hs) (Subtype.ext ht)
      exact (congrArg Subtype.val eq).trans hz
  · rintro ⟨x,y,hxy,rfl⟩
    obtain ⟨_,_,rfl,rfl,e⟩ := L.inclusion.pair (show p.val = p.val from rfl) hxy
    let z := (L.coding a C).pair x y
    obtain ⟨q,hq,eq⟩ := (hg p.val z.val.val).mpr ⟨L.belowEquiv a x,L.belowEquiv a y,e,rfl⟩
    have inside (w : Below L.model.S.r a) := L.atTrans i _ hi w.val.val w.property
    exact ⟨q,(hb' q).mpr ⟨outer _ _ _ (pair _ _ _ (inside x) (inside y) e)
      (up _ (inside z)) eq,hq⟩,eq⟩
end
end Segments.Level

namespace Segments.Level
open PreExtender ChangeBase
noncomputable section
variable {M N : Model.{u}} {β : M.S.X} {γ : N.S.X} (L : Level M β) (K : Level N γ)

def indices {r : M.S.X → M.S.X → Prop} (e : r = M.S.r)
    (a : L.model.S.X) : Below L.model.S.r a ≃ Below r a.val where
  toFun x := ⟨x.val.val,by rw [e]; exact x.property⟩
  invFun x := let h := (congrFun (congrFun e x.val) a.val).mp x.property
              ⟨⟨x.val,L.trans _ a.property _ h⟩,h⟩
  left_inv _ := rfl
  right_inv _ := rfl

def recode {r : M.S.X → M.S.X → Prop} (e : r = M.S.r)
    (a : L.model.S.X) (C : Coding r a.val) : Coding L.model.S.r a :=
  L.coding a (e ▸ C)

theorem recode_pair {r : M.S.X → M.S.X → Prop} (e : r = M.S.r)
    (a : L.model.S.X) (C : Coding r a.val) (x y) :
    L.indices e a ((L.recode e a C).pair x y) = C.pair (L.indices e a x) (L.indices e a y) := by
  subst r
  rfl

theorem recode_coded {r : M.S.X → M.S.X → Prop} (e : r = M.S.r)
    (a : L.model.S.X) (C : Coding r a.val) (h : C.coded) : (L.recode e a C).coded := by
  subst r
  exact L.coded a C h

variable (B : Base M.S.X N.S.X) (r : B.r = M.S.r) (s : B.s = N.S.r)
    (hk : M.S.r B.κ L.V) (ht : M.S.r B.support L.V) (hc : N.S.r B.cut K.V)

def restrictBase : Base L.model.S.X K.model.S.X :=
  let k : L.model.S.X := ⟨B.κ,hk⟩
  let t : L.model.S.X := ⟨B.support,ht⟩
  let c : K.model.S.X := ⟨B.cut,hc⟩
  let i := L.indices r k
  let j := K.indices s c
  { r := L.model.S.r
    s := K.model.S.r
    κ := k
    support := t
    cut := c
    lt := (congrFun (congrFun r B.κ) B.support).mp B.lt
    small := L.recode r k B.small
    large := L.recode r t B.large
    ground := K.recode s c B.ground
    ambientCode := L.recode_coded r t B.large B.ambientCode
    incl := fun x hx => (congrFun (congrFun r x.val) B.support).mp
      (B.incl x.val ((congrFun (congrFun r x.val) B.κ).mpr hx))
    identify := (i.trans B.identify).trans j.symm
    sameOrder := fun x y => by
      have e := B.sameOrder (i x) (i y)
      exact (congrFun (congrFun s (B.identify (i x)).val) (B.identify (i y)).val).symm.to_iff.trans
        (e.trans (congrFun (congrFun r (i x).val) (i y).val).to_iff)
    samePair := fun x y => by
      apply j.injective
      change B.identify (L.indices r k ((L.recode r k B.small).pair x y)) =
        K.indices s c ((K.recode s c B.ground).pair (j.symm (B.identify (i x)))
          (j.symm (B.identify (i y))))
      rw [recode_pair,recode_pair]
      exact B.samePair (i x) (i y)
    restrictPair := fun x y => by
      apply Subtype.ext
      exact (congrArg Subtype.val (L.recode_pair r k B.small x y)).trans
        ((B.restrictPair (i x) (i y)).trans
          (congrArg Subtype.val (L.recode_pair r t B.large
            ((L.indices r t).symm (B.lift (i x))) ((L.indices r t).symm (B.lift (i y))))).symm) }
end
end Segments.Level

namespace Segments.Level
open PreExtender ChangeBase
variable {M N : Model.{u}} {β : M.S.X} {γ : N.S.X} (L : Level M β) (K : Level N γ)

theorem represented {X Y : Type u} (A : Base X K.model.S.X) (B : Base Y N.S.X)
    (s : B.s = N.S.r) (q : A.s = K.model.S.r) (h : A.cut.val = B.cut)
    (i : A.K ≃ B.K) (e : ∀ x, (A.identify x).val.val = (B.identify (i x)).val)
    (U : Set A.K) : A.represented U ↔ B.represented (i.symm ⁻¹' U) := by
  have rel (x y) : A.s x y ↔ B.s x.val y.val :=
    (congrFun (congrFun q x) y).to_iff.trans (congrFun (congrFun s x.val) y.val).symm.to_iff
  constructor
  · rintro ⟨a,ha,va⟩
    refine ⟨a.val,fun x hx => ?_,fun x => ?_⟩
    · let z : K.model.S.X := ⟨x,K.trans _ a.property _ ((congrFun (congrFun s x) a.val).mp hx)⟩
      rw [← h]
      exact (rel z _).mp (ha z ((rel z a).mpr hx))
    · rw [Set.mem_preimage,va,rel,e,Equiv.apply_symm_apply]
  · rintro ⟨a,ha,va⟩
    have sub : Core.setIncl N.S.r a A.cut.val := by
      rw [h,← s]
      exact ha
    let z : K.model.S.X := ⟨a,K.subsetClosed A.cut.property sub⟩
    refine ⟨z,fun x hx => ?_,fun x => ?_⟩
    · rw [rel,h]
      exact ha x.val ((rel x z).mp hx)
    · rw [rel,e,show z.val = a from rfl,← va,Set.mem_preimage,Equiv.symm_apply_apply]

theorem agree (B : Base M.S.X N.S.X) (r : B.r = M.S.r) (s : B.s = N.S.r)
    (hk : M.S.r B.κ L.V) (ht : M.S.r B.support L.V) (hc : N.S.r B.cut K.V)
    (ag : Agree B) : Agree (L.restrictBase K B r s hk ht hc) := by
  intro U
  let A := L.restrictBase K B r s hk ht hc
  let i : A.K ≃ B.K := L.indices r ⟨B.κ,hk⟩
  exact (K.represented A B s rfl rfl i (fun _ => rfl) U).trans
    ((ag _).trans (L.represented (supplier A) (supplier B) r rfl rfl i (fun _ => rfl) U).symm)

end Segments.Level

namespace Transport
open PreExtender
variable {M N P Q : Type u} {A : Base M P} {B : Base N Q}

structure Coordinates (A : Base M P) (B : Base N Q) where
  i : A.K ≃ B.K
  j : A.Lg ≃ B.Lg
  small : ∀ x y, i (A.small.pair x y) = B.small.pair (i x) (i y)
  large : ∀ x y, j (A.large.pair x y) = B.large.pair (j x) (j y)
  lift : ∀ x, j (A.lift x) = B.lift (i x)
  order : ∀ x y, A.r x.val y.val ↔ B.r (j x).val (j y).val
  sets : ∀ U, A.represented U ↔ B.represented (i.symm ⁻¹' U)

theorem tuples {X Y : Type u} {p : X → X → X} {q : Y → Y → Y}
    {e : X ≃ Y} (h : ∀ x y, e (p x y) = q (e x) (e y))
    (n) (t : Fin (n+1) → X) : e (PreExtender.tuple p n t) = PreExtender.tuple q n (e ∘ t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PreExtender.tuple,PreExtender.tuple,h,ih]; rfl

variable (C : Coordinates A B) (E : Short B)
def input (X : A.Input) : B.Input := ⟨_,(C.sets _).mp X.property⟩
def image : A.Action := fun X => C.j ⁻¹' E.image (input C X)

theorem inputs : Function.Surjective (input C) := by
  intro Y
  have eq : C.i.symm ⁻¹' (C.i ⁻¹' Y.val) = Y.val := by ext; simp
  exact ⟨⟨_,(C.sets _).mpr (eq.symm ▸ Y.property : B.represented (C.i.symm ⁻¹' (C.i ⁻¹' Y.val)))⟩,
    Subtype.ext eq⟩

theorem maps {n} {a : (Fin n → A.K) → Prop} {d : (Fin n → A.Lg) → Prop}
    {b : (Fin n → B.K) → Prop} {f : (Fin n → B.Lg) → Prop}
    (h : ∀ t, a t ↔ b (C.i ∘ t)) (k : ∀ t, d t ↔ f (C.j ∘ t)) :
    A.Maps (image C E) n a d ↔ B.Maps E.image n b f := by
  cases n with
  | zero =>
    simp only [Base.Maps,h,k,show C.i ∘ (Fin.elim0 : Fin 0 → A.K) = Fin.elim0 from
      funext fun i => Fin.elim0 i,show C.j ∘ (Fin.elim0 : Fin 0 → A.Lg) = Fin.elim0 from
      funext fun i => Fin.elim0 i]
  | succ n =>
    have u (X : A.Input) (t : Fin (n+1) → A.K) :
        PreExtender.tuple B.small.pair n (C.i ∘ t) ∈ (input C X).val ↔ PreExtender.tuple A.small.pair n t ∈ X.val := by
      rw [← tuples C.small]
      simp [input]
    have v (X : A.Input) (t : Fin (n+1) → A.Lg) :
        PreExtender.tuple B.large.pair n (C.j ∘ t) ∈ E.image (input C X) ↔
        PreExtender.tuple A.large.pair n t ∈ image C E X := by rw [← tuples C.large]; rfl
    simp only [Base.Maps]
    constructor
    · rintro ⟨X,hx,hy⟩
      refine ⟨input C X,fun t => ?_,fun t => ?_⟩
      · obtain ⟨s,rfl⟩ := (Equiv.arrowCongr (Equiv.refl (Fin (n+1))) C.i).surjective t
        exact (h s).symm.trans ((hx s).trans (u X s).symm)
      · obtain ⟨s,rfl⟩ := (Equiv.arrowCongr (Equiv.refl (Fin (n+1))) C.j).surjective t
        exact (k s).symm.trans ((hy s).trans (v X s).symm)
    · rintro ⟨Y,hx,hy⟩
      obtain ⟨X,rfl⟩ := inputs C Y
      exact ⟨X,fun t => (h t).trans ((hx _).trans (u X t)),
        fun t => (k t).trans ((hy _).trans (v X t))⟩

theorem up {n a d} (m : A.Maps (image C E) n a d) :
    B.Maps E.image n (fun t => a (C.i.symm ∘ t)) (fun t => d (C.j.symm ∘ t)) :=
  (maps C E (fun t => by simp [← Function.comp_assoc]) (fun t => by simp [← Function.comp_assoc])).mp m

theorem proj {X Y : Type u} (e : X ≃ Y) {r : X → X → Prop} {s : Y → Y → Prop}
    (h : ∀ x y, r x y ↔ s (e x) (e y)) {n} (i : Fin n) (a : (Fin (n+1) → X) → Prop)
    (t : Fin n → X) :
    project r i a t ↔ project s i (fun u => a (e.symm ∘ u)) (e ∘ t) := by
  unfold project
  rw [← e.exists_congr_right]
  apply exists_congr
  intro x
  refine and_congr (h _ _) (iff_of_eq (congrArg a ?_))
  funext z
  cases z using Fin.lastCases <;> simp

theorem laws : Preserves A (image C E) where
  top n := (maps C E (fun _ => Iff.rfl) (fun _ => Iff.rfl)).mpr (E.laws.top n)
  fixed x := by
    refine (maps C E ?_ ?_).mpr (E.laws.fixed (C.i x))
    · intro t
      have h := C.order (A.lift (t 0)) (A.lift x)
      rw [C.lift,C.lift] at h
      exact h
    · intro t
      have h := C.order (t 0) (A.lift x)
      rw [C.lift] at h
      exact h
  membership X x := by
    change C.j (A.lift x) ∈ E.image (input C X) ↔ _
    rw [C.lift,E.laws.membership]
    simp [input]
  neg m := by
    refine (maps C E ?_ ?_).mpr (E.laws.neg (up C E m)) <;> intro t <;>
      simp [← Function.comp_assoc]
  inter m p := by
    refine (maps C E ?_ ?_).mpr (E.laws.inter (up C E m) (up C E p)) <;> intro t <;>
      simp [← Function.comp_assoc]
  subst m f := by
    refine (maps C E ?_ ?_).mpr (E.laws.subst (up C E m) f) <;> intro t <;>
      simp [← Function.comp_assoc]
  equality := by
    refine (maps C E ?_ ?_).mpr E.laws.equality <;> intro t <;> simp
  order := by
    refine (maps C E ?_ ?_).mpr E.laws.order
    · intro t
      have h := C.order (A.lift (t 0)) (A.lift (t 1))
      rw [C.lift,C.lift] at h
      exact h
    · exact fun t => C.order _ _
  coding n := by
    refine (maps C E ?_ ?_).mpr (E.laws.coding n)
    · intro t
      exact (C.i.injective.eq_iff.symm.trans (by rw [tuples C.small]; rfl))
    · intro t
      exact (C.j.injective.eq_iff.symm.trans (by rw [tuples C.large]; rfl))
  bounded m i := by
    refine (maps C E ?_ ?_).mpr (E.laws.bounded (up C E m) i)
    · apply proj
      intro x y
      have h := C.order (A.lift x) (A.lift y)
      rw [C.lift,C.lift] at h
      exact h
    · apply proj; exact C.order

def short : Short A := ⟨_,laws C E⟩
end Transport

namespace Cuts.Levels
open PreExtender ChangeBase ExtenderTruth CopyCut.SegmentTruth
variable {t : Iteration.OmegaTree.{u}} {a : ∀ n, t.Act n} (D : Levels t a)
    (marked : t.Marked) (active : ∀ n, t.At n (a n)) (n : ℕ)

include marked active in
theorem projections :
    Core.truth (D.base (t.parent n)).model.S.r projectionsExist
      (fun _ => D.parentPoint marked active n) := by
  obtain ⟨R,tr⟩ := D.parentLimit marked active n
  have T : DomainCopy.Trans (a n).B.s (D.base (t.parent n)).V := by
    rw [(a n).parent]
    exact (D.base _).trans
  have transfer {X : Type u} {r s : X → X → Prop} (eq : r = s)
      (V k : X) (hr : r k V) (hs : s k V) :
      (letI : Nonempty (Below r V) := ⟨⟨k,hr⟩⟩
       Core.truth (fun x y : Below r V => r x.val y.val) projectionsExist (fun _ => ⟨k,hr⟩)) →
      (letI : Nonempty (Below s V) := ⟨⟨k,hs⟩⟩
       Core.truth (fun x y : Below s V => s x.val y.val) projectionsExist (fun _ => ⟨k,hs⟩)) := by
    subst s
    exact id
  exact transfer (a n).parent _ _ (R.ordinals _ R.above)
    (D.parentPoint marked active n).property (segProj (a n).fragment R T)

noncomputable def restricted := (D.base n).restrictBase (D.base (t.parent n)) (a n).B
  (a n).supply (a n).parent (D.critical n).property (D.support n).property
  (D.parentPoint marked active n).property

theorem fragment : Fragment (D.restricted marked active n) :=
  ofProjections (B := D.restricted marked active n) (D.base _).model.wf
    (D.parentInstances marked active n) (fun _ p => (D.base _).separation p)
    (D.projections marked active n)

noncomputable def coordinates : Transport.Coordinates (supplier (D.restricted marked active n))
    (supplier (a n).B) where
  i := (D.base n).indices (a n).supply (D.critical n)
  j := (D.base n).indices (a n).supply (D.support n)
  small := (D.base n).recode_pair (a n).supply (D.critical n) (a n).B.small
  large := (D.base n).recode_pair (a n).supply (D.support n) (a n).B.large
  lift := fun _ => rfl
  order := fun x y => (congrFun (congrFun (a n).supply x.val.val) y.val.val).symm.to_iff
  sets := (D.base n).represented (supplier (D.restricted marked active n)) (supplier (a n).B) (a n).supply rfl rfl
    ((D.base n).indices (a n).supply (D.critical n)) (fun _ => rfl)
end Cuts.Levels

namespace Segments.Level
open Core PreExtender
variable {M : Model.{u}} {β : M.S.X} (L : Level M β)

theorem names {r : M.S.X → M.S.X → Prop} (e : r = M.S.r)
    (a x : L.model.S.X) (U : Set (Below L.model.S.r a)) :
    Names x U ↔ Names x.val ((L.indices e a).symm ⁻¹' U) := by
  subst r
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun y hy => h ⟨y,L.trans _ x.property y hy⟩ hy,fun y => k ((L.indices rfl a).symm y)⟩
  · rintro ⟨h,k⟩
    exact ⟨fun y => h y.val,fun y => k (L.indices rfl a y)⟩

theorem branch {r : M.S.X → M.S.X → Prop} (e : r = M.S.r)
    (a w : L.model.S.X) (hw : M.S.r w.val β) (C : Coding r a.val)
    (T : L.model.S.X → Below L.model.S.r a → Prop)
    (U : M.S.X → Below r a.val → Prop)
    (test : ∀ i y, T i y ↔ U i.val (L.indices e a y)) :
    Branch (L.recode e a C) w T ↔ Branch C w.val U := by
  subst r
  let f := L.indices rfl a
  constructor
  · rintro ⟨b,c,hb,hc,v⟩
    refine ⟨b.val,c.val,L.inclusion.graph (f := b) (x := w) rfl rfl hb,
      L.inclusion.graph (f := c) (x := w) rfl rfl hc,?_⟩
    intro i hi
    let I : L.model.S.X := ⟨i,L.trans _ w.property _ hi⟩
    obtain ⟨x,y,u,z,t,h,k⟩ := v I hi
    refine ⟨f x,f y,(L.evalIff b I _).mp u,(L.evalIff c I _).mp z,(test _ _).mp t,
      fun q => congrArg f (h (fun j => q j.val)),?_⟩
    intro j hj
    let J : L.model.S.X := ⟨j,L.trans _ I.property _ ((hj j).mpr (.inr rfl))⟩
    obtain ⟨p,hp,eq⟩ := k J (fun m => (hj m.val).trans (or_congr Iff.rfl (show m.val = J.val ↔ m = J from Subtype.ext_iff.symm)))
    exact ⟨f p,(L.evalIff c J _).mp hp,congrArg f eq⟩
  · rintro ⟨b,c,hb,hc,v⟩
    have inside (g) (hg : graphOn M.S.r g w.val)
        (h : ∀ i, M.S.r i w.val → ∃ x : Below M.S.r a.val, graphValue M.S.r g i x.val) :
        M.S.r g L.V := by
      let y (i : Below M.S.r w.val) := (h i.val i.property).choose
      exact L.graphInside hw (fun i => (y i).val) (fun i => L.trans _ a.property _ (y i).property)
        hg (fun i => (h i.val i.property).choose_spec)
    let B : L.model.S.X := ⟨b,inside b hb (by
      intro i hi; obtain ⟨x,y,u,_⟩ := v i hi; exact ⟨x,u⟩)⟩
    let D : L.model.S.X := ⟨c,inside c hc (by
      intro i hi; obtain ⟨x,y,_,u,_⟩ := v i hi; exact ⟨y,u⟩)⟩
    refine ⟨B,D,L.inclusion.rev.graph (g := B) (y := w) rfl rfl hb,
      L.inclusion.rev.graph (g := D) (y := w) rfl rfl hc,?_⟩
    intro i hi
    obtain ⟨x,y,u,z,t,h,k⟩ := v i.val hi
    refine ⟨f.symm x,f.symm y,(L.evalIff B i _).mpr u,(L.evalIff D i _).mpr z,
      (test _ _).mpr t,fun q => congrArg f.symm (h (fun j hj =>
        q ⟨j,L.trans _ i.property _ hj⟩ hj)),?_⟩
    intro j hj
    obtain ⟨p,hp,eq⟩ := k j.val (by
      intro m
      constructor
      · intro hm
        exact ((hj ⟨m,L.trans _ i.property _ hm⟩).mp hm).imp id (congrArg Subtype.val)
      · rintro (hm|rfl)
        · exact (hj ⟨m,L.trans _ j.property _ hm⟩).mpr (.inl hm)
        · exact (hj j).mpr (.inr rfl))
    exact ⟨f.symm p,(L.evalIff D j _).mpr hp,congrArg f.symm eq⟩
end Segments.Level

namespace Cuts.Levels
open PreExtender ChangeBase Transport Core
variable {t : Iteration.OmegaTree.{u}} {a : ∀ n, t.Act n} (D : Levels t a)
    (marked : t.Marked) (active : ∀ n, t.At n (a n)) (n : ℕ)

theorem inclusion : DomainCopy.Diagram (D.base n).model.S.r (a n).B.r
    (fun x y => x.val = y) := by
  rw [(a n).supply]
  exact (D.base n).inclusion

theorem codes : Graph (short (D.coordinates marked active n) (a n).E.toShort)
    (D.extender n) := by
  let C := D.coordinates marked active n
  let L := D.base n
  have h (x : L.model.S.X) (X : (supplier (D.restricted marked active n)).Input) :
      Names x X.val ↔ Names x.val (input C X).val :=
    L.names (a n).supply (D.critical n) x X.val
  have k (x : L.model.S.X) (X : (supplier (D.restricted marked active n)).Input) :
      Names x (image C (a n).E.toShort X) ↔ Names x.val ((a n).E.image (input C X)) := by
    refine (L.names (a n).supply (D.support n) x (image C (a n).E.toShort X)).trans ?_
    have e : C.j.symm ⁻¹' image C (a n).E.toShort X = (a n).E.image (input C X) := by
      ext; simp [image]
    exact iff_of_eq (congrArg (Names x.val) e)
  constructor
  · intro X
    obtain ⟨b,d,u,v,z⟩ := (a n).E.codes.1 (input C X)
    obtain ⟨i,j,ei,ej,w⟩ := (D.inclusion n).rev.val (g := D.extender n) rfl z
    exact ⟨i,j,(h i X).mpr (ei.symm ▸ u),(k j X).mpr (ej.symm ▸ v),w⟩
  · intro z hz
    obtain ⟨Y,b,d,u,v,p⟩ := (a n).E.codes.2 z.val ((D.inclusion n).mem
      (a := z) (x := D.extender n) rfl rfl |>.mp hz)
    obtain ⟨X,rfl⟩ := inputs C Y
    obtain ⟨i,j,ei,ej,w⟩ := (D.inclusion n).rev.pair (q := z) rfl p
    exact ⟨X,i,j,(h i X).mpr (ei.symm ▸ u),(k j X).mpr (ej.symm ▸ v),w⟩

theorem complete : InternalComplete (short (D.coordinates marked active n) (a n).E.toShort) := by
  let C := D.coordinates marked active n
  let L := D.base n
  let A := supplier (D.restricted marked active n)
  let B := supplier (a n).B
  let E := (a n).E
  obtain ⟨w,hw,comp⟩ := E.complete
  have ow : Omega.leastInductive (D.ambient n).S.r w := by
    rw [show (D.ambient n).S.r = B.r from (a n).supply.symm]
    exact (UP.omegaReal w).mp hw
  obtain ⟨o,ho,ob⟩ := L.reg.2.1
  have wb : (D.ambient n).S.r w (D.β n) := by
    rw [show w = o from (D.ambient n).ext _ _ (fun i =>
      ⟨ow.2 o ho.1 i,ho.2 w ow.1 i⟩)]
    exact ob
  let W : L.model.S.X := ⟨w,(L.mem _).mpr (Segments.Level.lt (M := D.ambient n) wb)⟩
  refine ⟨W,(UP.omegaReal W).mpr (L.omegaDown W ow),?_⟩
  intro G hg named br
  have inc := D.inclusion n
  have eq (x : L.model.S.X) (X : A.Input) :
      Names x X.val ↔ Names x.val (input C X).val :=
    L.names (a n).supply (D.critical n) x X.val
  have ev (i x : L.model.S.X) :
      graphValue A.r G i x ↔ graphValue B.r G.val i.val x.val := by
    change _ ↔ graphValue (a n).B.r _ _ _
    rw [(a n).supply]
    exact L.evalIff G i x
  have hG : graphOn B.r G.val w := inc.graph (f := G) (x := W) rfl rfl hg
  have nm : ∀ i, B.r i w → ∃ x, graphValue B.r G.val i x ∧ ∃ X : B.Input, Names x X.val := by
    intro i hi
    obtain ⟨j,rfl⟩ := inc.right (x := W) rfl i hi
    obtain ⟨x,hx,X,hX⟩ := named j ((inc.mem (a := j) (x := W) rfl rfl).mpr hi)
    exact ⟨_,(ev j x).mp hx,_,(eq x X).mp hX⟩
  have large : Branch B.large w (fun i y => ∃ x, graphValue B.r G.val i x ∧
      ∃ X : B.Input, Names x X.val ∧ y ∈ E.image X) := by
    refine (L.branch (a n).supply (D.support n) W wb B.large
      (fun i y => ∃ x, graphValue A.r G i x ∧ ∃ X : A.Input,
        Names x X.val ∧ y ∈ image C E.toShort X) _ ?_).mp br
    intro i y
    constructor
    · rintro ⟨x,hx,X,hX,hy⟩
      exact ⟨_,(ev i x).mp hx,_,(eq x X).mp hX,hy⟩
    · rintro ⟨x,hx,Y,hY,hy⟩
      obtain ⟨X,rfl⟩ := inputs C Y
      obtain ⟨j,z,ej,ez,v⟩ := inc.rev.val (g := G) rfl hx
      have ee : j = i := Subtype.ext ej
      subst j
      exact ⟨z,v,X,(eq z X).mpr (ez.symm ▸ hY),hy⟩
  refine (L.branch (a n).supply (D.critical n) W wb B.small _
    (fun i y => ∃ x, graphValue B.r G.val i x ∧ B.r y.val x) ?_).mpr (comp G.val hG nm large)
  intro i y
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨_,(ev i x).mp hx,(inc.mem (a := y.val) (x := x) rfl rfl).mp hy⟩
  · rintro ⟨x,hx,hy⟩
    obtain ⟨j,z,ej,ez,v⟩ := inc.rev.val (g := G) rfl hx
    have ee : j = i := Subtype.ext ej
    subst j
    exact ⟨z,v,(inc.mem (a := y.val) (x := z) rfl ez).mpr hy⟩

noncomputable def restrictedExtender : Extender (supplier (D.restricted marked active n)) :=
  ⟨_,D.extender n,D.codes marked active n,D.complete marked active n⟩
end Cuts.Levels

namespace Transport
open PreExtender ExtenderTruth DomainCopy
variable {M N P Q : Type u} {A : Base M P} {B : Base N Q}
    (C : Coordinates A B) (E : Short B)

theorem test {n} {a : (Fin n → A.K) → Prop} {b : (Fin n → B.K) → Prop}
    (h : ∀ t, a t ↔ b (C.i ∘ t)) (x : Fin n → A.Lg) :
    Test (short C E) a x ↔ Test E b (C.j ∘ x) := by
  constructor
  · rintro ⟨d,m,v⟩
    refine ⟨fun t => d (C.j.symm ∘ t),(maps C E h ?_).mp m,?_⟩
    · intro t; simp [← Function.comp_assoc]
    · simpa [← Function.comp_assoc]
  · rintro ⟨d,m,v⟩
    exact ⟨fun t => d (C.j ∘ t),(maps C E h (fun _ => Iff.rfl)).mpr m,v⟩

theorem atomRel {R : P → Q → Prop} {r : P → P → Prop} {s : Q → Q → Prop}
    (rel : ∀ {x y a b}, R x y → R a b → (r x a ↔ s y b))
    {f g m n} (u : ∀ i, R (value f i) (value g (C.i i)))
    (v : ∀ i, R (value m i) (value n (C.i i))) (a b : A.Lg) :
    atom (short C E) r (f,a) (m,b) ↔ atom E s (g,C.j a) (n,C.j b) := by
  unfold atom
  have eq : ![C.j a,C.j b] = C.j ∘ ![a,b] := by funext i; fin_cases i <;> rfl
  change _ ↔ Test E (fun t : Fin 2 → B.K => s (value g (t 0)) (value n (t 1))) ![C.j a,C.j b]
  rw [eq]
  exact test C E (fun t => rel (u (t 0)) (v (t 1))) _

theorem quotient {R : P → Q → Prop} (D : DomainCopy.Diagram A.s B.s R)
    (cut : R A.cut B.cut) (coord : ∀ i, R (ground i) (ground (C.i i)))
    (H : Fragment A) (K : Fragment B) {β V} (L : LimitRank B β V)
    (present : CopyCut.Presents R B.s V)
    (ρ : Rep A → Ordinal.{u}) (δ : Rep B → Ordinal.{u})
    (c : P → Fn A) (d : Q → Fn B)
    (hc : ∀ q i, value (c q) i = q) (hd : ∀ q i, value (d q) i = q)
    (b : B.Lg) :
    ∃ e : Ult (short C E) ρ ≃ Below (edge E δ) (name E δ (d V,b)),
      (∀ x y, edge (short C E) ρ x y ↔ edge E δ (e x).val (e y).val) ∧
      ∀ x y, R x y → ∀ a, (e (name (short C E) ρ (c x,a))).val = name E δ (d y,C.j a) := by
  let F := short C E
  let T := fun x y => ∃ (f : Fn A) (g : Fn B) (a : A.Lg),
    x = name F ρ (f,a) ∧ y = name E δ (g,C.j a) ∧
    ∀ i, R (value f i) (value g (C.i i))
  have eq {x y z w} (h : T x y) (k : T z w) : x = z ↔ y = w := by
    obtain ⟨f,g,a,rfl,rfl,u⟩ := h
    obtain ⟨m,n,l,rfl,rfl,v⟩ := k
    rw [same H,same K]
    exact atomRel C E (R := R) (r := Eq) (s := Eq) (f := f) (g := g) (m := m) (n := n) D.eq u v a l
  have mem {x y z w} (h : T x y) (k : T z w) : edge F ρ x z ↔ edge E δ y w := by
    obtain ⟨f,g,a,rfl,rfl,u⟩ := h
    obtain ⟨m,n,l,rfl,rfl,v⟩ := k
    rw [member H,member K]
    exact atomRel C E (R := R) (r := A.s) (s := B.s) (f := f) (g := g) (m := m) (n := n) D.mem u v a l
  let Y := Below (edge E δ) (name E δ (d V,b))
  have total (x) : ∃ y : Y, T x y.val := by
    obtain ⟨_,⟨f,a⟩,rfl⟩ := x
    obtain ⟨q,hq⟩ := present.1 f.val
    let g : Fn B := ⟨q,D.graph hq cut f.property⟩
    have u (i) : R (value f i) (value g (C.i i)) := by
      obtain ⟨_,_,p,v,t⟩ := D.val hq (readVal f i)
      rw [(D.eq p (coord i)).mp rfl] at t
      rwa [← (g.property.1.2 _ (B.identify (C.i i)).property).unique t (readVal g _)]
    refine ⟨⟨name E δ (g,C.j a),?_⟩,f,g,a,rfl,rfl,u⟩
    rw [member K,memIff K]
    apply (bigTrue E).mono
    intro w _
    change B.s (value g (w (C.j a))) (value (d V) (w b))
    rw [hd]
    obtain ⟨i,hi⟩ := C.i.surjective (w (C.j a))
    rw [← hi]
    exact (present.2 _).mpr ⟨_,u i⟩
  choose e he using total
  have bij : Function.Bijective e := by
    constructor
    · exact fun x z h => (eq (he x) (he z)).mpr (congrArg Subtype.val h)
    · rintro ⟨y,hy⟩
      obtain ⟨g,a,rfl,wg⟩ := boundedName K δ d hd hy (V := V)
        (by intro i; rw [hd]; exact fun _ p => p)
      obtain ⟨p,hp⟩ := (present.2 _).mp (L.bound K g wg)
      let f : Fn A := ⟨p,D.rev.graph hp cut g.property⟩
      have u (i) : R (value f i) (value g (C.i i)) := by
        obtain ⟨_,_,l,v,t⟩ := D.val hp (readVal f i)
        rw [(D.eq l (coord i)).mp rfl] at t
        rwa [← (g.property.1.2 _ (B.identify (C.i i)).property).unique t (readVal g _)]
      obtain ⟨a,rfl⟩ := C.j.surjective a
      let x := name F ρ (f,a)
      have h : T x (name E δ (g,C.j a)) := by
        refine ⟨f,g,a,rfl,rfl,fun i => ?_⟩
        exact u i
      exact ⟨x,Subtype.ext ((eq (he x) h).mp rfl)⟩
  refine ⟨Equiv.ofBijective e bij,fun x y => mem (he x) (he y),?_⟩
  intro x y h a
  apply (eq (he _) (show T (name F ρ (c x,a)) (name E δ (d y,C.j a)) from ?_)).mp rfl
  exact ⟨_,_,_,rfl,rfl,fun i => by rw [hc,hd]; exact h⟩
end Transport

namespace Cuts.Levels
open PreExtender ChangeBase ExtenderTruth Transport FiniteClosure Iteration
variable {t : OmegaTree.{u}} {a : ∀ n, t.Act n} (D : Levels t a)
    (marked : t.Marked) (active : ∀ n, t.At n (a n)) (n : ℕ)

noncomputable def parentCoordinates : Coordinates (D.restricted marked active n) (a n).B where
  i := (D.coordinates marked active n).i
  j := (D.coordinates marked active n).j
  small := (D.coordinates marked active n).small
  large := (D.coordinates marked active n).large
  lift := (D.coordinates marked active n).lift
  order := (D.coordinates marked active n).order
  sets := (D.base (t.parent n)).represented (D.restricted marked active n) (a n).B
    (a n).parent rfl rfl (D.coordinates marked active n).i (fun _ => rfl)

theorem uses : Uses (D.restrictedExtender marked active n).toShort
    (short (D.parentCoordinates marked active n) (a n).F) := by
  intro X Y h
  let C := D.parentCoordinates marked active n
  let K := D.coordinates marked active n
  have e := (a n).uses (input C X) (input K Y)
    (congrArg (fun U => C.i.symm ⁻¹' U) h)
  exact congrArg (fun U => C.j ⁻¹' U) e

open FirstOrder FirstOrder.Language in
theorem truthEquiv {X Y : Type u} {r : X → X → Prop} {s : Y → Y → Prop}
    (e : X ≃ Y) (h : ∀ x y, r x y ↔ s (e x) (e y))
    {n} (p : TupleForm n) (v : Fin n → X) :
    Core.truth r p v ↔ Core.truth s p (e ∘ v) := by
  let _ := Core.interpret r
  let _ := Core.interpret s
  let i : X ≃[L] Y := ⟨e,(by intro n g; cases g),(by intro n g x; exact (h _ _).symm)⟩
  exact (i.toElementaryEmbedding.map_formula p v).symm

include marked active in
theorem edgeExists : ∃ b : D.Edge n, D.Restricts n b := by
  let A := D.restricted marked active n
  let C := D.parentCoordinates marked active n
  let B := (a n).B
  let L := D.base (t.parent n)
  let U := D.full n
  let R := fun (x : L.model.S.X) (y : (t.M (t.parent n)).X) => x.val = y
  have di : DomainCopy.Diagram A.s B.s R := by
    change DomainCopy.Diagram L.model.S.r (a n).B.s R
    rw [(a n).parent]
    exact L.inclusion
  have pr : CopyCut.Presents R B.s L.V := by
    refine ⟨fun x => ⟨_,rfl⟩,fun y => ?_⟩
    change (a n).B.s y L.V ↔ _
    rw [(a n).parent]
    exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨x,e⟩ => e ▸ x.property⟩
  let F := short C (a n).F
  let ρ : Rep A → Ordinal.{u} := fun _ => 0
  have H := D.fragment marked active n
  obtain ⟨c,_,hc,_⟩ := (laws H F ρ).embedding
  let b : B.Lg := ⟨B.κ,B.lt⟩
  obtain ⟨l,_⟩ := D.parentLimit marked active n
  obtain ⟨e,he,ce⟩ := Transport.quotient C (a n).F di rfl (fun _ => rfl)
    H (a n).fragment l pr ρ (a n).rank c (a n).const hc (a n).constant b
  let Z := name (a n).F (a n).rank ((a n).const L.V,b)
  have m (x y) : edge (a n).F (a n).rank x y ↔
      (t.M (n+1)).r ((a n).repr x) ((a n).repr y) :=
    (a n).iso (Core.mem (0 : Fin 2) 1) ![x,y]
  have eq : (a n).repr Z = U.V := L.moveLevel U (activeElementary (a n)) rfl
  have mem (x) : edge (a n).F (a n).rank x Z ↔ (t.M (n+1)).r ((a n).repr x) U.V := by
    rw [m,eq]
  let f : Below (edge (a n).F (a n).rank) Z ≃ U.model.S.X :=
    { toFun := fun x => ⟨_,(mem _).mp x.property⟩
      invFun := fun y => ⟨(a n).repr.symm y.val,(mem _).mpr (by erw [(a n).repr.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x => Subtype.ext ((a n).repr.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext ((a n).repr.apply_symm_apply y.val) }
  let g := e.trans f
  have iso (x y) : edge F ρ x y ↔ U.model.S.r (g x) (g y) :=
    (he x y).trans (m _ _)
  have ag : Agree A := (D.base n).agree L B (a n).supply (a n).parent
    (D.critical n).property (D.support n).property (D.parentPoint marked active n).property (a n).agree
  let z : D.Edge n := ⟨A,rfl,rfl,ag,D.restrictedExtender marked active n,F,
    D.uses marked active n,H,ρ,g,truthEquiv g iso,c,hc⟩
  refine ⟨z,rfl,rfl,rfl,rfl,?_⟩
  funext x
  apply Subtype.ext
  exact congrArg (a n).repr (ce x x.val rfl ⟨A.κ,A.lt⟩)

include D in
theorem truncate (nice : t.Nice) (marked : t.Marked) (active : ∀ n, t.At n (a n)) :
    Nonempty (Truncation t a) := by
  choose b hb using D.edgeExists marked active
  exact D.assemble nice marked active b hb
end Cuts.Levels
open Iteration FiniteClosure ExtenderTruth PreExtender PadCompression

theorem truncation (finiteStages : D01_09b1.stagesExpected.{u})
    (t : OmegaTree.{u}) (nice : t.Nice) (marked : t.Marked)
    (Z : SetTheory.models (t.M 0).r Core.ZFC) (wf : WellFounded (t.M 0).r)
    (small : D01_09b1.SmallSets (t.M 0))
    (a : ∀ n, t.Act n) (active : ∀ n, t.At n (a n))
    (ξ : ∀ n, (t.M n).X) (desc : Descends t ξ) : Nonempty (Truncation t a) := by
  obtain ⟨D⟩ := Cuts.levels t a finiteStages nice marked Z wf small active ξ desc
  exact D.truncate nice marked active

namespace Pulled
variable {p : ℕ → ℕ} (D : Diagram.{u} p)

def Represents (C : Pulled D) : Prop :=
  ∀ n x y, C.h.Lifts ((C.U n).val x) ((D.U n).val y) →
    ∃ (f : Fn (D.a n).B) (b : (D.a n).B.Lg),
      y = (D.a n).repr (name (D.a n).F (D.a n).rank (f,b)) ∧
      (∃ g, C.h.Lifts ((C.A (p n)).val g) ((D.B (p n)).val f.val)) ∧
      ∃ i, C.h.Lifts ((C.A n).val i) ((D.B n).val b.val)

theorem withRepresentatives : ∃ C : Pulled D, Represents D C := by
  have ex (n) (y : (D.U n).S.X) :
      ∃ (f : Fn (D.a n).B) (b : (D.a n).B.Lg),
        y = (D.a n).repr (name (D.a n).F (D.a n).rank (f,b)) := by
    obtain ⟨⟨_,⟨f,b⟩,rfl⟩,rfl⟩ := (D.a n).repr.surjective y
    exact ⟨f,b,rfl⟩
  choose fn seed eq using ex
  let F (n) (x) := (fn n x).val
  let S (n) (x) := (seed n x).val
  let data : ℕ × Fin 9 → ZFSet.{u} := fun (n,i) =>
    ![(D.B n).set,(D.U n).set,D.E n,D.κ n,D.ρ n,D.δ n,D.mapCode n,
      graph (D.U n).val ((D.B (p n)).val ∘ F n),
      graph (D.U n).val ((D.B n).val ∘ S n)] i
  obtain ⟨h,l⟩ := hullFor data
  have b (n) : ∃ A : Model.{u}, h.Lifts A.set (D.B n).set := by
    obtain ⟨z,hz⟩ := l (n,0)
    exact h.pull _ (z := z) hz
  have u (n) : ∃ U : Model.{u}, h.Lifts U.set (D.U n).set := by
    obtain ⟨z,hz⟩ := l (n,1)
    exact h.pull _ (z := z) hz
  choose A ha using b
  choose U hu using u
  let C : Pulled D := ⟨h,A,U,ha,hu,fun n => ⟨l (n,2),l (n,3),l (n,4),l (n,5),l (n,6)⟩⟩
  refine ⟨C,?_⟩
  intro n x y hy
  obtain ⟨_,hf⟩ := l (n,7)
  obtain ⟨_,hs⟩ := l (n,8)
  obtain ⟨g,_,hg⟩ := pullMap (hu n) (ha (p n)) (F n) hf
  obtain ⟨i,_,hi⟩ := pullMap (hu n) (ha n) (S n) hs
  exact ⟨_,_,eq n y,⟨g x,hg x y hy⟩,i x,hi x y hy⟩

open private retained from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentUltrapower

/-- Identify the full target at one time with the ultrapower of the
collapsed parent. Both coordinates of a name come from the same hull. -/
theorem matchingEdge {D : Diagram.{u} p} (C : Pulled D)
    (reps : Represents D C)
    (n : ℕ) (closed : CountablyClosed (D.B n).S) : ∃ d : C.Edge n, C.Matches n d := by
  obtain ⟨_,σ,eσ,lσ⟩ := restriction (C.base n)
  obtain ⟨_,π,eπ,lπ⟩ := restriction (C.base (p n))
  obtain ⟨_,τ,eτ,lτ⟩ := restriction (C.full n)
  have good : Good (D.B n).S := ⟨(D.B n).wf,(D.B n).ext,closed⟩
  obtain ⟨⟨_,lg⟩,⟨K,lk⟩,⟨_,lr⟩,_⟩ := C.params n
  obtain ⟨k,hk⟩ := retained (C.base n) lσ (y := (D.a n).B.κ) lk
  obtain ⟨r,hr⟩ := retained (C.base n) lσ (y := (D.a n).B.support) lr
  obtain ⟨g,hg⟩ := retained (C.base n) lσ (y := (D.a n).E.graph) lg
  -- The two presentations of the critical point have the same transitive value.
  have lc : C.h.Lifts K ((D.B (p n)).val (D.a n).B.cut) := by
    rw [(groundCollapse (D.a n) good (D.B n).images (D.B (p n)).images).1]
    exact lk
  obtain ⟨c,hc⟩ := retained (C.base (p n)) lπ lc
  obtain ⟨B,br,bs,_,_,_,sq,frag⟩ := DescentBase.reflect (D.B n) (D.B (p n)) (D.U n)
    (C.A n) (C.A (p n)) (D.a n) good (D.supply n) (D.parent n) C.h
    (C.base n) (C.base (p n)) σ π eσ eπ lσ lπ k r c hk hr hc
  obtain ⟨e,he⟩ := DescentExtender.reflect (X := C.A n) (Y := C.A (p n))
    (S := D.B n) (P := D.B (p n)) (B := B) (C := (D.a n).B)
    br bs (D.a n).supply (D.a n).parent sq (D.a n).E g hg
  have ge : σ e.graph = (D.a n).E.graph := (congrArg σ he).trans hg
  obtain ⟨j,ej,lj,moves⟩ := C.embedding n
  have comm : τ ∘ j = (D.a n).map ∘ π := funext fun y =>
    (D.U n).inj ((lτ (j y)).functional (moves y (π y) (lπ y)))
  have names (z) : ∃ (f : Fn (D.a n).B) (b : (D.a n).B.Lg),
      τ z = (D.a n).repr (name (D.a n).F (D.a n).rank (f,b)) ∧
        f.val ∈ Set.range π ∧ b.val ∈ Set.range σ := by
    obtain ⟨f,b,h,⟨y,hy⟩,x,hx⟩ := reps n z (τ z) (lτ z)
    exact ⟨f,b,h,⟨y,(D.B (p n)).inj ((lπ y).functional hy)⟩,
      x,(D.B n).inj ((lσ x).functional hx)⟩
  obtain ⟨d,hB,hd,hj⟩ := DescentUltrapower.identify (D.B n) (D.B (p n)) (D.U n)
    (C.A n) (C.A (p n)) (C.U n) (D.a n) C.h (C.base n) (C.base (p n)) (C.full n)
    σ π τ eσ eπ eτ lσ lπ lτ B br bs sq frag e ge j ej comm names
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · rw [hd,Diagram.E,← ge]
    exact lσ _
  · rw [hB,Diagram.κ,← sq.critical]
    exact lσ _
  · rw [hB,Diagram.ρ,← sq.support]
    exact lσ _
  · rw [hB,← sq.cut]
    exact lπ _
  · rw [hj]
    exact lj
end Pulled

/-- Truncate first and collapse one countable hull for the entire diagram. -/
theorem construct_conditional :
    D01_09b1.stagesExpected.{u} → expected.{u} := by
  intro finiteStages t nice marked Z wf small a active ξ desc
  obtain ⟨T⟩ := truncation finiteStages t nice marked Z wf small a active ξ desc
  obtain ⟨C,reps⟩ := Pulled.withRepresentatives T.D
  choose d hd using fun n => C.matchingEdge reps n (T.closed n).1
  obtain ⟨B,lifts,init⟩ := C.assemble d hd (T.closed 0).1
  exact ⟨T,C.h,B,lifts,init⟩

end PC2D1.FND06.DescentDiagram

universe v8_closure_d1f862600a9445ee_u0
theorem _root_.«PC2D1».«FND06».«DescentDiagram».«construct» : _root_.«PC2D1».«FND06».«DescentDiagram».«expected».{v8_closure_d1f862600a9445ee_u0} :=
  @_root_.«PC2D1».«FND06».«DescentDiagram».«construct_conditional».{v8_closure_d1f862600a9445ee_u0} (@_root_.«PC2D1».«FND06».«D01_09b1».«stages».{v8_closure_d1f862600a9445ee_u0})
