import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SetSatisfaction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Relativize
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Truth Codes

theorem satisfactionUnique : Specs.JointFoundations.FND02.satisfactionUnique_type.{w} := by
  intro M _ R
  let _ := interpret R
  exact (externalTruth L M).1

theorem guardedAbsolute : Specs.JointFoundations.FND02.guardedAbsolute_type.{w} :=
  ⟨@setInterpretation, @classInterpretation, @deltaZeroAbsolute⟩

namespace Core.Truth
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
  {P : Programs} {m e r s h : M} {α : Type} {n : ℕ}
local notation "η" => D.ops.num
local notation "U" => {x : M // E x m}
variable (C : Context D P)
include C

private theorem emptySeq (m : M) : finiteSeq E m (η 0).val (η 0).val := by
  have z := C.Lw.empty
  refine ⟨⟨⟨fun x => ⟨fun hx => (z x hx).elim,?_⟩,fun x hx => (z x hx).elim⟩,
    fun x hx => (z x hx).elim⟩,?_⟩
  · rintro ⟨_,k,hk,_⟩
    exact (z k hk).elim
  · rintro _ _ ⟨k,hk,_⟩
    exact (z k hk).elim

private theorem snocSeq (hh : finiteSeq E m (η n).val h) (b : Fin n → U)
    (hb : ∀ i, graphValue E h (η i.val).val (b i).val) (x : U) :
    ∃ g, appended E h (η n).val x.val g ∧ finiteSeq E m (η (n+1)).val g ∧
      ∀ i : Fin (n+1), graphValue E g (η i.val).val (Fin.snoc (α := fun _ => U) b x i).val := by
  obtain ⟨g,⟨u,w⟩,_⟩ := (((finiteSequences E C.H o C.ho m).2 _ (η n).property).2 h hh).2.2
    x.val x.property _ (C.Lw.next (η n))
  refine ⟨g,u,w,?_⟩
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    obtain ⟨k,hk,_⟩ := pairExists E C.H (η n).val x.val
    exact ⟨k,(u k).mpr (.inr hk),hk⟩
  | cast j =>
    rw [Fin.snoc_castSucc]
    obtain ⟨k,hk,l⟩ := hb j
    exact ⟨k,(u k).mpr (.inl hk),l⟩

private theorem makeSeq (b : Fin n → U) :
    ∃ h, finiteSeq E m (η n).val h ∧ ∀ i, graphValue E h (η i.val).val (b i).val := by
  induction n with
  | zero => exact ⟨_,emptySeq C m,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨h,hh,hb⟩ := ih (Fin.init b)
    obtain ⟨g,_,hg,hv⟩ := snocSeq C hh _ hb (b (Fin.last n))
    rw [Fin.snoc_init_self] at hv
    exact ⟨g,hg,hv⟩

private theorem readTerm (f : α → ℕ) (v : α → U) (b : Fin n → U)
    (hs : finiteSeq E m o s) (hv : ∀ i, graphValue E s (η (f i)).val (v i).val)
    (hh : finiteSeq E m (η n).val h) (hb : ∀ i, graphValue E h (η i.val).val (b i).val)
    (R : U → U → Prop) (t : L.Term (α ⊕ Fin n)) (a : M) :
    letI := interpret R
    readVar D s h (η (varCode (term f t))) a ↔ a = (t.realize (Sum.elim v b)).val := by
  have inj (i j k l) (q : D.ops.pair i j = D.ops.pair k l) : i = k ∧ j = l := by
    have p := congrArg D.ops.left q
    have u := congrArg D.ops.right q
    rw [C.Lw.fst,C.Lw.fst] at p
    rw [C.Lw.snd,C.Lw.snd] at u
    exact ⟨p,u⟩
  cases t with
  | func g => exact nomatch g
  | var i =>
    cases i with
    | inl i =>
      change readVar D s h (η (Nat.pair 0 (f i))) a ↔ a = (v i).val
      rw [← C.Lw.standardPair]
      refine ⟨?_,fun q => ⟨η (f i),.inl ⟨rfl,q.symm ▸ hv i⟩⟩⟩
      rintro ⟨j,⟨p,u⟩|⟨p,_⟩⟩
      · rw [(inj _ _ _ _ p).2] at u
        exact (graphEvaluation E C.H s o _ hs.1 (η (f i)).property).unique u (hv i)
      · exact ((base C).nz j (inj _ _ _ _ p).1).elim
    | inr i =>
      change readVar D s h (η (Nat.pair (i.val+1) 0)) a ↔ a = (b i).val
      rw [← C.Lw.standardPair]
      refine ⟨?_,fun q => ⟨η i.val,.inr ⟨rfl,q.symm ▸ hb i⟩⟩⟩
      rintro ⟨j,⟨p,_⟩|⟨p,u⟩⟩
      · exact ((base C).nz (η i.val) (inj _ _ _ _ p).1.symm).elim
      · have eq := congrArg D.ops.pred (inj _ _ _ _ p).1
        change D.ops.pred (D.ops.succ j) = D.ops.pred (D.ops.succ (η i.val)) at eq
        rw [C.Lw.predSucc,C.Lw.predSucc] at eq
        rw [eq] at u
        exact (graphEvaluation E C.H h _ _ hh.1 ((C.Lw.lt_num _ _).mpr i.isLt)).unique u (hb i)

private theorem stepNode (t x y : ℕ) :
    Step D m e m r (η n) (η (node t x y)) s h ↔
      Branch D m e m r (η n) s h (η t) (η x) (η y) := by
  have eq : η (node t x y) = D.ops.mkNode (η t) (η x) (η y) := by
    rw [Ops.mkNode,C.Lw.standardPair,C.Lw.standardPair]
    rfl
  rw [eq,nodeBranch C]

private theorem direct (hr : Graph D false m e m r)
    (R : U → U → Prop) (hR : ∀ x y, graphValue E e x.val y.val ↔ R x y)
    (f : α → ℕ) (v : α → U) (hs : finiteSeq E m o s)
    (hv : ∀ i, graphValue E s (η (f i)).val (v i).val)
    (p : L.BoundedFormula α n) (b : Fin n → U)
    (hh : finiteSeq E m (η n).val h) (hb : ∀ i, graphValue E h (η i.val).val (b i).val) :
    letI := interpret R
    Holds E r (η (code (tree f p))).val s h ↔ p.Realize v b := by
  let _ := interpret R
  have unfoldStep {k} (q : L.BoundedFormula α k) {g} (hg : finiteSeq E m (η k).val g) :=
    holdsStep C hr ((C.Lw.accept_num false k (code (tree f q))).mpr
      ((treeAgreement.2.2 _ _ _).mpr ⟨_,rfl,formulaAgreement.1 f q⟩)) hs hg
  induction p generalizing h with
  | falsum => exact iff_of_false (botFalse C hr s h) id
  | equal t u =>
    rw [unfoldStep (.equal t u) hh]
    simp only [tree,code,stepNode C,Branch,C.Lw.inject.eq_iff,readTerm C f v b hs hv hh hb R]
    simp [Subtype.val_inj]
    rfl
  | rel l ts =>
    rw [unfoldStep (.rel l ts) hh]
    simp only [tree,code,stepNode C,Branch,C.Lw.inject.eq_iff,readTerm C f v b hs hv hh hb R]
    simp [hR]
    rfl
  | imp p q ip iq =>
    rw [unfoldStep (.imp p q) hh]
    simp only [tree,code,stepNode C]
    simp [Branch,C.Lw.inject.eq_iff,ip b hh hb,iq b hh hb]
  | @all k p ih =>
    rw [unfoldStep (.all p) hh]
    simp only [tree,code,stepNode C]
    have clause : Branch D m e m r (η k) s h (η 4) (η (code (tree f p))) (η 0) ↔
        ∀ x, E x m → ∃ g, appended E h (η k).val x g ∧
          Holds E r (η (code (tree f p))).val s g := by
      simp [Branch,C.Lw.inject.eq_iff]
    rw [clause]
    constructor
    · intro H x
      obtain ⟨g,hg,fg,vg⟩ := snocSeq C hh b hb x
      obtain ⟨j,hj,t⟩ := H x.val x.property
      have eq : j = g := by
        exact extSet C.H fun z => (hj z).trans (hg z).symm
      exact (ih (Fin.snoc b x) fg vg).mp (eq ▸ t)
    · intro H x hx
      obtain ⟨g,hg,fg,vg⟩ := snocSeq C hh b hb ⟨x,hx⟩
      exact ⟨g,hg,(ih _ fg vg).mpr (H ⟨x,hx⟩)⟩

end Core.Truth

theorem standardSat : Specs.JointFoundations.FND02.standardSat_type.{w} := by
  intro M _ E H o ho D P hd hp m e hm R hR α p f v s hs hv
  have C : Context D P := ⟨H,ho,hd,hp⟩
  obtain ⟨r,hr,_⟩ := graphExists C false m e m
  rw [trueSpec C hm hr]
  exact direct C hr R hR f v hs hv p Fin.elim0 (emptySeq C m) (fun i => i.elim0)

theorem finiteSat : Specs.JointFoundations.FND02.finiteSat_type.{w} := by
  intro M _ E H o ho D P hd hp m e hm k p v c R
  have C : Context D P := ⟨H,ho,hd,hp⟩
  constructor
  · obtain ⟨h,hh,hv⟩ := makeSeq C v
    obtain ⟨s,hs,hr⟩ := padTuple C hm.1 _ _ hh
    exact ⟨s,hs,fun i => (restrictRead hr ((hd.lt_num _ _).mpr i.isLt) _).mpr (hv i)⟩
  · intro s hs hv
    obtain ⟨q,hq,hr⟩ := restrictTuple C hs (width D c)
    exact ⟨q,hq,hr,(tupleSpec C hm c hs hr).trans
      (standardSat E H o ho D P hd hp m e hm R (fun _ _ => Iff.rfl) p Fin.val v s hs hv)⟩

theorem setSatGuard : Specs.JointFoundations.FND02.setSatGuard_type.{w} := by
  intro M _ E H o ho D P hd hp m hm
  obtain ⟨d,hdm,_⟩ := existsProduct E H m m
  let test : Form (Option (Fin 0)) := exist (exist
    (pair (some none) none (some (some none)) ⊓ mem (some none) none))
  have spec (z : M) : satisfies E test (fun i => i.elim z Fin.elim0) ↔
      ∃ x y, kuratowski E x y z ∧ E x y := by
    simp only [test,sat_ex,sat_inf,Grid.sat_pair,memClause,Option.elim]
  obtain ⟨e,he,_⟩ := exactSubset E H test Fin.elim0 d
  have ok : StructureOK E false m e m :=
    ⟨hm,fun z hz => (hdm z).mp ((he z).mp hz).1,fun h => by cases h⟩
  have eq (x y : M) (hx : E x m) (hy : E y m) : graphValue E e x y ↔ E x y := by
    constructor
    · rintro ⟨z,hz,hxy⟩
      obtain ⟨a,b,hab,t⟩ := (spec z).mp ((he z).mp hz).2
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ hxy hab).mp rfl
      exact t
    · intro h
      obtain ⟨z,hz,_⟩ := pairExists E H x y
      exact ⟨z,(he z).mpr ⟨(hdm z).mpr ⟨x,hx,y,hy,hz⟩,(spec z).mpr ⟨x,y,hz,h⟩⟩,hz⟩
  refine ⟨e,ok,eq,?_⟩
  intro α p f v s hs hv
  exact (standardSat E H o ho D P hd hp m e ok (fun x y => E x.val y.val)
    (fun x y => eq _ _ x.property y.property) p f v s hs hv).trans (setInterpretation E m p v)

end JointFoundations.FND02
