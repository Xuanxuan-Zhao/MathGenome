import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09b2
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.B2RegularSegment
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.B2RestrictActive
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentHull
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.B2RegularSegment
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.B2RestrictActive
/-! # No continuous descent (FND06-D01-09b2)

A final string of identity edges would already give an ordinary descent
in a finite iterate. Otherwise compress the identity edges. For the
resulting active tree the diagram supplies the first counted map, and
the hull extension gives a membership decrease at each chronological step.
-/

open JointFoundations.FND02
namespace PC2D1.FND06.D01_09b2
open Iteration PadCompression DescentDiagram DescentCopy FiniteClosure
universe u

private theorem activeCofinal {t : OmegaTree.{u}} {ξ} (d : Descends t ξ)
    (wf : ∀ n, WellFounded (t.M n).r) : ∀ n, ∃ k, n ≤ k ∧ Used t k := by
  intro n
  by_contra! tail
  have aux (S : Stage.{u}) (x : S.X) (acc : Acc S.r x) :
      ∀ i, n ≤ i → ∀ e : t.M i = S, tr e (ξ i) = x → False := by
    induction acc with
    | intro x _ ih =>
      intro i hi e eq
      subst S
      subst x
      obtain ⟨p,l⟩ := pad (tail i hi)
      have drop := d.2 i (i+1) (tr p) (.cons (g := id) l (.nil _)) (Nat.lt_succ_self i)
      have back {A B : Stage.{u}} (e : A = B) (a : A.X) (b : B.X) :
          B.r b (tr e a) → A.r (tr e.symm b) a := by cases e; exact id
      exact ih _ (back p _ _ drop) (i+1) (Nat.le_succ_of_le hi) p.symm rfl
  exact aux _ _ ((wf n).apply (ξ n)) n le_rfl rfl rfl

private theorem initialPrefix {p} (D : Diagram.{u} p) (P : Model.{u}) (h : Hull.{u})
    (cl : FiniteClosure.CountablyClosed P.S) (start : Initial (D.B 0) P h) :
    Nonempty (Prefix D 0) := by
  obtain ⟨σ,elem,_,counted⟩ := start
  let f : ∀ i, (D.B i).S.X → P.S.X
    | 0 => σ
    | _+1 => fun _ => Classical.choice P.S.ne
  refine ⟨⟨fun _ => P, f, fun _ _ => cl, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact elem
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact counted
  · intro i j lt le
    omega
  · intro i j lt le
    omega

private theorem impossible {p} (D : Diagram.{u} p)
    (step : ∀ n (H : Prefix D n), ∃ K : Prefix D (n+1), (K.P (n+1)).set ∈ (H.P n).set)
    (start : Prefix D 0) : False := by
  have aux (z : ZFSet.{u}) : ∀ n (H : Prefix D n), (H.P n).set = z → False := by
    induction z using ZFSet.mem_wf.induction with
    | h z ih =>
      intro n H eq
      obtain ⟨K,mem⟩ := step n H
      exact ih _ (eq ▸ mem) (n+1) K rfl
  exact aux _ 0 start rfl

/-- The proof uses the diagram at the compressed tree, including the
initial map into its zeroth base segment. -/
theorem generalFromDiagram (build : DescentDiagram.expected.{u}) : generalExpected.{u} := by
  rintro t nice marked Z wf small ⟨ξ,d⟩
  have founded (n) : WellFounded (t.M n).r :=
    (D01_09b1.stages t nice marked Z wf small n (fun _ _ => trivial)).2.1.1
  obtain ⟨B,bn,bm,keep,_⟩ := compress t nice marked (activeCofinal d founded)
  have root : B.tree.M 0 = t.M 0 := congrArg t.M B.zero
  have z : SetTheory.models (B.tree.M 0).r Core.ZFC :=
    Eq.mpr (congrArg (fun S : Stage => SetTheory.models S.r Core.ZFC) root) Z
  have w : WellFounded (B.tree.M 0).r := founded _
  have s : D01_09b1.SmallSets (B.tree.M 0) := by rw [root]; exact small
  have act : ∀ i, B.tree.At i (B.step i) := fun _ => ⟨trivial,rfl⟩
  obtain ⟨T,h,D,lifts,init⟩ := build B.tree bn bm z w s B.step act _ (keep ξ d)
  obtain ⟨start⟩ := initialPrefix D _ h (T.closed 0).1 init
  apply impossible D _ start
  intro n H
  obtain ⟨C,L,K,ext⟩ := DescentHull.extend B.tree bn bm z w s B.step act T h D lifts n H
  exact ⟨K,ext.2.1.symm ▸ L.descends⟩

open private universeZFC universeSmall from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1

/-- The ambient root is the entire membership universe one level lower.
Its ZFC and small-set closure are the root facts of b1. -/
theorem ambientOfGeneral (general : generalExpected.{u+1}) : expected.{u} := by
  intro t nice marked root
  apply general t nice marked
  · exact Eq.mpr (congrArg (fun S : Stage => SetTheory.models S.r Core.ZFC) root)
      universeZFC
  · rw [root]
    exact ZFSet.mem_wf
  · rw [root]
    exact universeSmall

theorem noDescentOfSmallSets_conditional : generalExpected.{u} :=
  generalFromDiagram DescentDiagram.construct

/-- A single choice of segment together with the instances it supplies.
Collection and choice are used only with ordinal domains. -/
private structure SegmentAt (M : Model.{u}) (β : M.S.X) where
  X : Model.{u}
  mem : ∀ z, z ∈ X.set ↔ ∃ x, M.val x = z ∧ z.rank < (M.val β).rank
  closed : CountablyClosed X.S
  theory : ∀ i, PreExtender.IsOrdinal X.S.r i → LocalTheory X.S i
  regular : ∀ i x, X.val i = M.val x → Regular M.S x → Regular X.S i
  inaccessible : ∀ i x, X.val i = M.val x → Inaccessible M.S x → Inaccessible X.S i

private theorem segmentAt (segment : B2RegularSegment.Expected.segment.{u})
    (M : Model.{u}) (Z : SetTheory.models M.S.r Core.ZFC) (good : Good M.S)
    (β : M.S.X) (r : Regular M.S β) : Nonempty (SegmentAt M β) := by
  obtain ⟨X,mem,cl,reflect⟩ := segment M Z good β r
  refine ⟨X,mem,cl,?_,fun i x e => (reflect i x e).2.1,fun i x e => (reflect i x e).2.2⟩
  intro i
  obtain ⟨x,eq,_⟩ := (mem (X.val i)).mp (ZFSet.mem_range_self i)
  exact (reflect i x eq.symm).1

/-- A lower height is itself in the larger segment. Cutting the larger
segment there recovers the smaller one on all transitive values. -/
private theorem nestedSegments {M : Model.{u}} {β γ : M.S.X}
    (B : SegmentAt M β) (U : SegmentAt M γ) (lt : M.S.r β γ) :
    ∃ d, U.X.val d = M.val β ∧
      ∀ z, z ∈ B.X.set ↔ z ∈ U.X.set ∧ z.rank < (U.X.val d).rank := by
  have rank := ZFSet.rank_lt_of_mem ((M.images γ _).mpr ⟨β,lt,rfl⟩)
  obtain ⟨d,hd⟩ := ZFSet.mem_range.mp ((U.mem (M.val β)).mpr ⟨β,rfl,rank⟩)
  refine ⟨d,hd,fun z => ?_⟩
  rw [B.mem, U.mem, hd]
  exact ⟨fun ⟨x,h,l⟩ => ⟨⟨x,h,l.trans rank⟩,l⟩,fun ⟨⟨x,h,_⟩,l⟩ => ⟨x,h,l⟩⟩

/-- Restrict each edge to the chosen supplier and parent segments and
to the full image height. The next base segment is a further strict cut. -/
theorem truncationOfSegments (segment : B2RegularSegment.Expected.segment.{u})
    (restrict : B2RestrictActive.Expected.{u})
    {t : OmegaTree.{u}} {a : ∀ n, t.Act n} (L : Cuts.Levels t a)
    (nice : t.Nice) (marked : t.Marked) (act : ∀ n, t.At n (a n)) :
    ∃ T : Truncation t a, ∀ n,
      (T.D.B (t.parent n)).val (T.D.a n).B.cut = L.c (t.parent n) (a n).B.cut := by
  let B (n : ℕ) : SegmentAt (L.ambient n) (L.β n) :=
    Classical.choice (segmentAt segment _ (L.zfc n) (L.good n) _ (L.regular n))
  let U (n : ℕ) : SegmentAt (L.ambient (n+1)) (L.γ n) :=
    Classical.choice (segmentAt segment _ (L.zfc _) (L.good _) _ (L.imageRegular n))
  -- parentLt identifies the parent cut with the supplying critical point
  -- via groundCollapse and uses the first active support at a jump.
  choose b graph critical support parent maps using fun n =>
    restrict (L.ambient n) (L.ambient (t.parent n)) (L.ambient (n+1))
      (L.good _) (L.good _) (L.good _) (L.zfc _) (L.zfc _) (L.zfc _)
      (a n) (nice.1 n _ (act n)) (L.β n) (L.β (t.parent n))
      (L.regular _) (L.regular _) (L.imageRegular n) (L.parentLt marked act n) (L.room n)
      (B n).X (B (t.parent n)).X (U n).X
      (B n).mem (B _).mem (U n).mem
      (B n).closed (B _).closed (U n).closed
      (B n).theory (B _).theory (U n).theory
  choose d value cut using fun n => nestedSegments (B (n+1)) (U n) (L.decrease n)
  have reg (n) : Regular (U n).X.S (d n) :=
    (U n).regular _ _ (value n) (L.regular (n+1))
  have above (n) : (B n).X.val (b n).B.support ∈ (U n).X.val (d n) := by
    rw [support n, value n]
    exact L.above nice act n
  have target (n) : LocalTheory (U n).X.S (d n) :=
    (U n).theory _ ((ordinalRealize (U n).X.S.r (fun _ => d n) ()).2.1.mpr (reg n).1.1)
  let D : Diagram.{u} t.parent :=
    { B := fun n => (B n).X
      U := fun n => (U n).X
      a := b
      d := d
      regular := reg
      above := above
      cut := cut
      nice := fun n => (B n).inaccessible _ _ (support n) (nice.1 n _ (act n)).1
      supply := fun n => (B n).theory _ ((b n).supply ▸ (b n).B.large.ord)
      parent := fun n => (B (t.parent n)).theory _ ((b n).parent ▸ (b n).B.ground.ord)
      target := target }
  exact ⟨⟨L.c,L.images,L.inj,L.β,L.regular,L.room,L.decrease,D,
    fun n => (B n).mem,fun n => (U n).mem,
    fun n => ⟨graph n,critical n,support n,value n⟩,
    maps,fun n => ⟨(B n).closed,(U n).closed⟩⟩,parent⟩

/-- Collapse the diagram just obtained, using a hull that also retains
representatives for all elements of the full target models. -/
theorem diagramOfSegments (segment : B2RegularSegment.Expected.segment.{u})
    (restrict : B2RestrictActive.Expected.{u}) : DescentDiagram.expected.{u} := by
  intro t nice marked Z wf small a act ξ desc
  obtain ⟨L⟩ := Cuts.levels t a D01_09b1.stages nice marked Z wf small act ξ desc
  obtain ⟨T,_⟩ := truncationOfSegments segment restrict L nice marked act
  obtain ⟨P,reps⟩ := Pulled.withRepresentatives T.D
  choose edge matchesEdge using fun n => P.matchingEdge reps n (T.closed n).1
  obtain ⟨D,lift,start⟩ := P.assemble edge matchesEdge (T.closed 0).1
  exact ⟨T,P.h,D,lift,start⟩

/-- The two local theorems are used in the universe of the tree. -/
theorem noDescent_conditional :
    B2RegularSegment.Expected.segment.{u+1} → B2RestrictActive.Expected.{u+1} →
    expected.{u} :=
  fun segment restrict => ambientOfGeneral (generalFromDiagram
    (diagramOfSegments segment restrict))

end PC2D1.FND06.D01_09b2

universe v8_closure_e576cdb23e6a58bf_u0
theorem _root_.«PC2D1».«FND06».«D01_09b2».«noDescent» : _root_.«PC2D1».«FND06».«D01_09b2».«expected».{v8_closure_e576cdb23e6a58bf_u0} :=
  @_root_.«PC2D1».«FND06».«D01_09b2».«noDescent_conditional».{v8_closure_e576cdb23e6a58bf_u0} (@_root_.«PC2D1».«FND06».«B2RegularSegment».«segment».{(v8_closure_e576cdb23e6a58bf_u0 + 1)}) (@_root_.«PC2D1».«FND06».«B2RestrictActive».«restrict».{(v8_closure_e576cdb23e6a58bf_u0 + 1)})
theorem _root_.«PC2D1».«FND06».«D01_09b2».«noDescentOfSmallSets» : _root_.«PC2D1».«FND06».«D01_09b2».«generalExpected».{v8_closure_e576cdb23e6a58bf_u0} :=
  @_root_.«PC2D1».«FND06».«D01_09b2».«noDescentOfSmallSets_conditional».{v8_closure_e576cdb23e6a58bf_u0}
