import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentHull
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hulls
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentCopy
open JointFoundations.FND02 FirstOrder.Language
namespace PC2D1.FND06.DescentHull
open Iteration FiniteClosure DescentDiagram DescentCopy PreExtender ExtenderTruth
universe u
noncomputable section

theorem modelWF (M : Model.{u}) : WellFounded M.S.r :=
  Subrelation.wf (fun h => ZFSet.rank_lt_of_mem ((M.images _ _).mpr ⟨_,h,rfl⟩))
    (InvImage.wf (fun x => (M.val x).rank) wellFounded_lt)

theorem modelExt (M : Model.{u}) : Ext M.S := by
  intro x y h
  apply M.inj
  ext z
  rw [M.images,M.images]
  exact exists_congr fun i => and_congr (h i) Iff.rfl

theorem mapsMem {M N : Model.{u}} {j : M.S.X → N.S.X}
    (e : SetTheory.elementary M.S.r N.S.r j) (x y : M.S.X) :
    M.val x ∈ M.val y ↔ N.val (j x) ∈ N.val (j y) :=
  (memCollapse M.images M.inj).trans
    ((e (Core.mem (0 : Fin 2) 1) ![x,y]).trans (memCollapse N.images N.inj).symm)

open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

private def inclF {α : Type} (x y : α) := Core.ball x (Core.mem none (some y))

private def hierF : TupleForm 2 :=
  Core.functionGraph 1 0 ⊓ Core.univ (Core.univ
    ((Core.eval (some (some 1)) (some none) none).imp
      (Core.univ ((Core.mem none (some none)).iff
        (Core.exist (Core.exist (Core.mem (some none) (some (some (some (some none)))) ⊓
          (Core.eval (some (some (some (some (some 1))))) (some none) none ⊓
          inclF (some (some none)) none))))))))

private theorem hierReal (S : Stage.{u}) (v : Fin 2 → S.X) :
    Core.satisfies S.r hierF v ↔ Local.Hierarchy S (v 0) (v 1) := by
  simp only [Core.satisfies,hierF,Local.Hierarchy,inclF,Core.ball,univClause,existClause,
    Formula.realize_imp,Formula.realize_inf,Formula.realize_iff,realGraph,memReal,evalReal,Option.elim]
  rfl

theorem mapsRank {M N : Model.{u}} {j : M.S.X → N.S.X}
    (e : SetTheory.elementary M.S.r N.S.r j) {a : M.S.X}
    (o : IsOrdinal M.S.r a) (s : LocalTheory M.S a) (x : M.S.X)
    (l : (M.val x).rank < (M.val a).rank) :
    (N.val (j x)).rank < (N.val (j a)).rank := by
  obtain ⟨V,hV⟩ := Local.hierarchy (Local.opsOf (modelExt M) s) s (modelWF M) o
  have hv : Local.Hierarchy N.S (j a) (j V) :=
    (hierReal N.S (j ∘ ![a,V])).mp ((e hierF ![a,V]).mp ((hierReal M.S ![a,V]).mpr hV))
  have oj : IsOrdinal N.S.r (j a) :=
    (ChangeBase.elementaryFinite e (Core.ordinal ()) (fun _ => a)).mp o
  obtain ⟨z,hz,le⟩ := ZFSet.lt_rank_iff.mp l
  obtain ⟨i,hi,rfl⟩ := (M.images _ _).mp hz
  obtain ⟨y,hy⟩ := (hV.1.1.1 i).mp hi
  have sub : ∀ t, M.S.r t x → M.S.r t y := fun t ht =>
    (Local.levelRank (modelWF M) o hV M.images M.inj i y hy t).mpr
      ((ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr ht)).trans_le le)
  have sub' : ∀ t, N.S.r t (j x) → N.S.r t (j y) := by
    have h := e (inclF (0 : Fin 2) 1) ![x,y]
    simp only [Core.satisfies,inclF,Core.ball,univClause,Formula.realize_imp,memReal,Option.elim] at h
    exact h.mp sub
  have hy' : Core.graphValue N.S.r (j V) (j i) (j y) := by
    have h := e (Core.eval (0 : Fin 3) 1 2) ![V,i,y]
    simp only [Core.satisfies,evalReal] at h
    exact h.mp hy
  apply lt_of_le_of_lt _ (ZFSet.rank_lt_of_mem ((mapsMem (M := M) (N := N) e i a).mp hz))
  apply ZFSet.rank_le_iff.mpr
  intro b hb
  obtain ⟨t,ht,rfl⟩ := (N.images _ _).mp hb
  exact (Local.levelRank (modelWF N) oj hv N.images N.inj _ _ hy' t).mp (sub' _ ht)

variable {p : ℕ → ℕ} {D : Diagram.{u} p} {n : ℕ} {H : Prefix D n}
  {C : Copy H} (L : Reduced C)

theorem transitiveModel (M : Model.{u}) : M.set.IsTransitive := by
  intro x hx y hy
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
  obtain ⟨k,_,rfl⟩ := (M.images _ _).mp hy
  exact ZFSet.mem_range_self _

theorem fixes (x : L.P.S.X)
    (hx : (C.R.val (L.j x)).rank < H.φ.rank ∨ C.R.val (L.j x) = H.φ) :
    L.P.val x = C.R.val (L.j x) := by
  let T := {z : ZFSet.{u} | z ∈ C.S.set ∧ (z.rank < H.φ.rank ∨ z = H.φ)}
  apply Hulls.fixesImage L.P.S.r (modelWF L.P) (C.R.val ∘ L.j) L.P.val
    (fun i k => (memCollapse L.P.images L.P.inj).symm.trans
      (mapsMem (M := L.P) (N := C.R) L.elem i k)) L.P.images T
  · exact fun z hz => L.small z hz.1 hz.2
  · intro z hz y hy
    refine ⟨transitiveModel C.S z hz.1 hy, .inl ((ZFSet.rank_lt_of_mem hy).trans_le ?_)⟩
    exact hz.2.elim (fun l => l.le) (fun e => le_of_eq (congrArg ZFSet.rank e))
  · exact ⟨((C.cut _).mp (ZFSet.mem_range_self _)).1,hx⟩

theorem nextElem : SetTheory.elementary (D.B (n+1)).S.r L.P.S.r L.σ := by
  intro m q v
  refine (C.elementary q v).trans ?_
  rw [L.elem]
  rw [← Function.comp_assoc, show L.j ∘ L.σ = C.uMap from funext L.commutes]

theorem lastAgree (x : (D.B n).S.X)
    (hx : ((D.B n).val x).rank < (D.ρ n).rank ∨ (D.B n).val x = D.ρ n) :
    ∃ y, (D.B (n+1)).val y = (D.B n).val x ∧ L.P.val (L.σ y) = (H.P n).val (H.σ n x) := by
  obtain ⟨y,hy,eq⟩ := C.agree x hx
  rw [← L.commutes] at eq
  refine ⟨y,hy,(fixes L _ ?_).trans eq⟩
  rw [eq]
  rcases hx with lt|e
  · exact .inl (mapsRank (M := D.B n) (N := H.P n) (H.elem n le_rfl)
      (D.nice n).1 (D.supply n) x lt)
  · exact .inr (congrArg ((H.P n).val ∘ H.σ n) ((D.B n).inj e))

def Increasing (D : Diagram.{u} p) := ∀ i k, i < k → D.ρ i ∈ D.ρ k

theorem increasing {t : OmegaTree.{u}} (nice : t.Nice) {a : ∀ i, t.Act i}
    (atStep : ∀ i, t.At i (a i)) (T : Truncation t a) (h : DescentDiagram.Hull.{u})
    (B : Diagram.{u} t.parent) (lift : T.D.Lifts B h) : Increasing B := by
  intro i k ik
  obtain ⟨x,hx,ex⟩ := (lift i).2.2.2.2.1
  obtain ⟨y,hy,ey⟩ := (lift k).2.2.2.2.1
  rw [← hx,← hy,mapsMem (M := h.H) (N := h.V) h.elem,ex,ey,(T.data i).2.2.1,(T.data k).2.2.1]
  have oi := (nice.1 _ _ (atStep i)).1.1
  have ok := (nice.1 _ _ (atStep k)).1.1
  exact (ZFSet.IsOrdinal.rank_lt_iff_mem
    (ordinalCollapse (S := t.M i) oi (T.images i))
    (ordinalCollapse (S := t.M k) ok (T.images k))).mp
    (rankSmaller oi (nice.2 i k ik _ _ (atStep i) (atStep k)) (T.images i) (T.images k))

theorem levelMap {M N : Model.{u}} {j : M.S.X → N.S.X}
    (e : SetTheory.elementary M.S.r N.S.r j) {k V : M.S.X}
    (o : IsOrdinal M.S.r k) (v : Local.Hierarchy M.S k V) :
    IsOrdinal N.S.r (j k) ∧ Local.Hierarchy N.S (j k) (j V) :=
  ⟨(ChangeBase.elementaryFinite e (Core.ordinal ()) (fun _ => k)).mp o,
    (hierReal N.S (j ∘ ![k,V])).mp ((e hierF ![k,V]).mp ((hierReal M.S ![k,V]).mpr v))⟩

theorem lastSame (inc : Increasing D) : SameBelow (H.P n) L.P H.φ := by
  intro z hz
  rw [C.same z hz]
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := L.small z h (.inl hz)
    exact ZFSet.mem_range.mpr ⟨i,fixes L i (.inl hz)⟩
  intro h
  obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp h
  obtain ⟨b,hb,eb⟩ := lastAgree L (D.a n).B.support (.inr rfl)
  change L.P.val (L.σ b) = H.φ at eb
  have member : (D.B (n+1)).S.r b (D.a (n+1)).B.support := by
    rw [← memCollapse (D.B (n+1)).images (D.B (n+1)).inj,hb]
    exact inc n (n+1) (by omega)
  have o := (D.nice (n+1)).1
  have s := D.supply (n+1)
  obtain ⟨V,hV⟩ := Local.hierarchy (Local.opsOf (modelExt (D.B (n+1))) s) s (modelWF (D.B _)) o
  let k := (D.a (n+1)).B.support
  obtain ⟨o₁,h₁⟩ := levelMap (M := D.B (n+1)) (N := L.P) (nextElem L) o hV
  obtain ⟨o₂,h₂⟩ := levelMap (M := L.P) (N := C.R) L.elem o₁ h₁
  have m : L.P.S.r (L.σ b) (L.σ k) := (nextElem L (Core.mem (0 : Fin 2) 1) ![b,k]).mp member
  obtain ⟨y,hy⟩ := (h₁.1.1.1 _).mp m
  have hy' : Core.graphValue C.R.S.r (L.j (L.σ V)) (L.j (L.σ b)) (L.j y) := by
    have he := L.elem (Core.eval (0 : Fin 3) 1 2) ![L.σ V,L.σ b,y]
    simp only [Core.satisfies,evalReal] at he
    exact he.mp hy
  rw [← eb] at hz
  have hx := (Local.levelRank (modelWF L.P) o₁ h₁ L.P.images L.P.inj _ _ hy x).mpr hz
  have lt := (Local.levelRank (modelWF C.R) o₂ h₂ C.R.images C.R.inj _ _ hy' (L.j x)).mp
    ((L.elem (Core.mem (0 : Fin 2) 1) ![x,y]).mp hx)
  obtain ⟨b',hb',eq⟩ := C.agree (D.a n).B.support (.inr rfl)
  have e : b' = b := (D.B (n+1)).inj (hb'.trans hb.symm)
  rw [L.commutes,← e,eq] at lt
  rw [fixes L x (.inl lt)]
  exact ((C.cut _).mp (ZFSet.mem_range_self _)).1

private abbrev Entry (D : Diagram.{u} p) (i : ℕ) :=
  Σ M : Model.{u}, (D.B i).S.X → M.S.X

private def update (i : ℕ) : Entry D i :=
  if e : n+1 = i then e ▸ (⟨L.P,L.σ⟩ : Entry D (n+1)) else ⟨H.P i,H.σ i⟩

private theorem old {i : ℕ} (hi : i ≤ n) :
    update L i = ⟨H.P i,H.σ i⟩ := by simp [update,show n+1 ≠ i by omega]

private theorem newEntry : update L (n+1) = ⟨L.P,L.σ⟩ := by simp [update]

private theorem updateGood (i : ℕ) (hi : i ≤ n+1) :
    CountablyClosed (update L i).1.S ∧
    SetTheory.elementary (D.B i).S.r (update L i).1.S.r (update L i).2 ∧
    Counted (D.B i) (update L i).1 (update L i).2 := by
  by_cases h : i ≤ n
  · rw [old L h]
    exact ⟨H.closed i h,H.elem i h,H.counted i h⟩
  obtain rfl : i = n+1 := by omega
  rw [newEntry]
  exact ⟨L.closed,nextElem L,L.counted⟩

private theorem updateSame (inc : Increasing D) (i j : ℕ) (ij : i < j) (hj : j ≤ n+1) :
    SameBelow (update L i).1 (update L j).1
      ((update L i).1.val ((update L i).2 (D.a i).B.support)) := by
  rw [old L (show i ≤ n by omega)]
  by_cases h : j ≤ n
  · rw [old L h]
    exact H.same i j ij h
  obtain rfl : j = n+1 := by omega
  rw [newEntry]
  by_cases e : i = n
  · subst i
    exact lastSame L inc
  have lt : i < n := by omega
  obtain ⟨y,hy,eq⟩ := H.agree i n lt le_rfl (D.a i).B.support (.inr rfl)
  have m : (D.B n).val y ∈ D.ρ n := hy.symm ▸ inc i n lt
  have l := ZFSet.rank_lt_of_mem
    ((mapsMem (M := D.B n) (N := H.P n) (H.elem n le_rfl) y (D.a n).B.support).mp m)
  rw [eq] at l
  exact fun z hz => (H.same i n lt le_rfl z hz).trans (lastSame L inc z (hz.trans l))

private theorem updateAgree (inc : Increasing D) (i j : ℕ) (ij : i < j) (hj : j ≤ n+1)
    (x : (D.B i).S.X) (hx : ((D.B i).val x).rank < (D.ρ i).rank ∨ (D.B i).val x = D.ρ i) :
    ∃ y, (D.B j).val y = (D.B i).val x ∧
      (update L j).1.val ((update L j).2 y) = (update L i).1.val ((update L i).2 x) := by
  rw [old L (show i ≤ n by omega)]
  by_cases h : j ≤ n
  · rw [old L h]
    exact H.agree i j ij h x hx
  obtain rfl : j = n+1 := by omega
  rw [newEntry]
  by_cases e : i = n
  · subst i
    exact lastAgree L x hx
  have lt : i < n := by omega
  obtain ⟨y,hy,eq⟩ := H.agree i n lt le_rfl x hx
  have l : ((D.B n).val y).rank < (D.ρ n).rank := by
    rw [hy]
    exact lt_of_le_of_lt (hx.elim (fun t => t.le) (fun t => le_of_eq (congrArg ZFSet.rank t)))
      (ZFSet.rank_lt_of_mem (inc i n lt))
  obtain ⟨z,hz,ez⟩ := lastAgree L y (.inl l)
  exact ⟨z,hz.trans hy,ez.trans eq⟩

theorem extendReduced (inc : Increasing D) : ∃ K, Extends L K := by
  refine ⟨⟨fun i => (update L i).1,fun i => (update L i).2,
    fun i hi => (updateGood L i hi).1,fun i hi => (updateGood L i hi).2.1,
    fun i hi => (updateGood L i hi).2.2,updateSame L inc,updateAgree L inc⟩,?_⟩
  simp only [Extends,newEntry,true_and]
  refine ⟨?_,fun x => ?_⟩
  intro i hi
  rw [old L hi]
  exact ⟨rfl,fun _ => rfl⟩
  rw [newEntry]

/-- Data before taking the Mostowski collapse, indexed directly by the cut. -/
abbrev Index (H : Prefix D n) := Below (H.P n).S.r (H.σ n (D.a n).B.support)

structure Family (C : Copy H) where
  j : Index H → C.R.S.X
  inj : Function.Injective j
  ne : Nonempty (Index H)
  elem : letI := ne
         SetTheory.elementary (fun x y => C.R.S.r (j x) (j y)) C.R.S.r j
  inside : ZFSet.range (C.R.val ∘ j) ∈ C.S.set
  size : graph (C.R.val ∘ j) (fun i => (H.P n).val i.val) ∈ C.S.set
  small : ∀ z ∈ C.S.set, z.rank < H.φ.rank ∨ z = H.φ →
    ∃ i, C.R.val (j i) = z
  w : Index H
  omega : C.R.val (j w) = Ordinal.omega0.toZFSet
  bound : (C.R.val (j w)).rank < H.φ.rank
  domain : ∀ x, ∃ i, C.R.val (j i) = (D.B (n+1)).val x
  u : (D.B (n+1)).S.X → Index H
  lift : ∀ x, j (u x) = C.uMap x
  g : Index H
  e : Index H
  graphEq : C.R.val (j g) = graph (D.B (n+1)).val (C.R.val ∘ C.uMap)
  enum : Core.graphOn C.R.S.r (j e) (j w)
  covers : ∀ z, C.R.S.r z (j g) ↔ ∃ i, C.R.S.r i (j w) ∧ Core.graphValue C.R.S.r (j e) i z
  sequences : ∀ f : ℕ → Index H, ∃ i, C.R.val (j i) =
    graph (fun m : ULift.{u} ℕ => (m.down : Ordinal.{u}).toZFSet) (C.R.val ∘ j ∘ f ∘ ULift.down)

namespace Family
variable (A : Family C)

def stage : Stage.{u} := ⟨Index H,A.ne,fun x y => C.R.S.r (A.j x) (A.j y)⟩

theorem isElementary : SetTheory.elementary A.stage.r C.R.S.r A.j := A.elem

theorem founded : WellFounded A.stage.r := InvImage.wf A.j (modelWF C.R)

theorem extensional : Ext A.stage := by
  apply (extensionalitySemantics A.stage.r).mp
  have t := (extensionalitySemantics C.R.S.r).mpr (modelExt C.R)
  let := Core.interpret C.R.S.r
  let := Core.interpret A.stage.r
  let p : TupleForm 0 := Formula.relabel (fun i => nomatch i) Core.extensionalityAx
  have f := A.isElementary p default
  simp only [Core.satisfies,p,Formula.realize_relabel] at f
  have aux (M : Stage.{u}) (v : Empty → M.X) : Core.satisfies M.r Core.extensionalityAx v ↔ Core.satisfies M.r Core.extensionalityAx default := by rw [Subsingleton.elim v default]
  exact (aux A.stage _).mp (f.mpr ((aux C.R.S _).mpr t))

theorem rel (i k : Index H) :
    A.stage.r i k ↔ C.R.val (A.j i) ∈ C.R.val (A.j k) :=
  (memCollapse C.R.images C.R.inj).symm

theorem eval (i k l : Index H) :
    Core.graphValue A.stage.r i k l ↔ Core.graphValue C.R.S.r (A.j i) (A.j k) (A.j l) := by
  have h := A.isElementary (Core.eval (0 : Fin 3) 1 2) ![i,k,l]
  simp only [Core.satisfies,evalReal] at h
  exact h

theorem graphOn (i k : Index H) :
    Core.graphOn A.stage.r i k ↔ Core.graphOn C.R.S.r (A.j i) (A.j k) := by
  have h := A.isElementary (Core.functionGraph (0 : Fin 2) 1) ![i,k]
  simp only [Core.satisfies,realGraph] at h
  exact h

theorem allNat (i : C.R.S.X) (hi : C.R.S.r i (A.j A.w)) : ∃ k, A.j k = i := by
  have lt := ZFSet.rank_lt_of_mem ((memCollapse C.R.images C.R.inj).mpr hi)
  obtain ⟨k,h⟩ := A.small (C.R.val i) ((C.cut _).mp (ZFSet.mem_range_self _)).1
    (.inl (lt.trans A.bound))
  exact ⟨k,C.R.inj h⟩

variable {c : Index H → ZFSet.{u}} (im : Mostowski.Images A.stage.r c)
  (ic : Function.Injective c)

include im in
theorem fixedOmega : c A.w = Ordinal.omega0.toZFSet := by
  refine Eq.trans ?_ A.omega
  let T := {z : ZFSet.{u} | z ∈ C.S.set ∧ z.rank < H.φ.rank}
  apply Hulls.fixesImage A.stage.r A.founded (C.R.val ∘ A.j) c A.rel im T
  · exact fun z h => A.small z h.1 (.inl h.2)
  · exact fun z h y hy => ⟨transitiveModel C.S z h.1 hy,(ZFSet.rank_lt_of_mem hy).trans h.2⟩
  · exact ⟨((C.cut _).mp (ZFSet.mem_range_self _)).1,A.bound⟩

include im in
theorem fixedDomain (i : Index H) (hi : C.R.val (A.j i) ∈ (D.B (n+1)).set) :
    c i = C.R.val (A.j i) := by
  apply Hulls.fixesImage A.stage.r A.founded (C.R.val ∘ A.j) c A.rel im
    {z | z ∈ (D.B (n+1)).set} _ _ i hi
  · intro z hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    exact A.domain x
  · exact fun z h _ hy => transitiveModel (D.B _) z h hy

include im ic in
theorem counted : ∃ g w e, c g = graph (D.B (n+1)).val (c ∘ A.u) ∧
    Core.Omega.leastInductive A.stage.r w ∧ Core.graphOn A.stage.r e w ∧
    ∀ z, A.stage.r z g ↔ ∃ i, A.stage.r i w ∧ Core.graphValue A.stage.r e i z := by
  refine ⟨A.g,A.w,A.e,?_,(standardOmega im ic (A.fixedOmega im) A.extensional).1,
    (A.graphOn _ _).mpr A.enum,?_⟩
  · ext z
    unfold graph
    rw [im A.g z,ZFSet.mem_range]
    have pair (i x : Index H) (a : (D.B (n+1)).S.X)
        (ha : C.R.val (A.j x) = (D.B (n+1)).val a) :
        c i = ZFSet.pair ((D.B (n+1)).val a) (c (A.u a)) ↔
        C.R.val (A.j i) = ZFSet.pair ((D.B (n+1)).val a) (C.R.val (C.uMap a)) := by
      have hx := A.fixedDomain im x (ZFSet.mem_range.mpr ⟨a,ha.symm⟩)
      rw [← ha,← hx,← pairCollapse (x := x) (y := A.u a) (z := i) im ic,hx,← A.lift,← pairCollapse C.R.images C.R.inj]
      let v : Fin 3 → A.stage.X := ![x,A.u a,i]
      exact (graphFormulas A.stage.r v 0 1 2).1.symm.trans
        ((A.isElementary (Core.pair 0 1 2) v).trans (graphFormulas C.R.S.r (A.j ∘ v) 0 1 2).1)
    constructor
    · rintro ⟨i,hi,rfl⟩
      have m := (A.rel _ _).mp hi
      rw [A.graphEq] at m
      obtain ⟨a,ea⟩ := ZFSet.mem_range.mp m
      obtain ⟨x,hx⟩ := A.domain a
      exact ⟨a,((pair i x a hx).mpr ea.symm).symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨x,hx⟩ := A.domain a
      have m : ZFSet.pair (C.R.val (A.j x)) (C.R.val (A.j (A.u a))) ∈ C.R.val (A.j A.g) := by
        rw [A.graphEq,hx,A.lift]
        exact ZFSet.mem_range.mpr ⟨a,rfl⟩
      obtain ⟨v,hv,ev⟩ := (C.R.images _ _).mp m
      have he : Core.graphValue C.R.S.r (A.j A.g) (A.j x) (A.j (A.u a)) :=
        ⟨v,hv,(pairCollapse C.R.images C.R.inj).mpr ev⟩
      obtain ⟨i,hi,pi⟩ := (A.eval _ _ _).mpr he
      refine ⟨i,hi,?_⟩
      rw [(pairCollapse im ic).mp pi,A.fixedDomain im x (ZFSet.mem_range.mpr ⟨a,hx.symm⟩),hx]
      rfl
  · intro z
    change C.R.S.r (A.j z) (A.j A.g) ↔ _
    rw [A.covers]
    constructor
    · rintro ⟨i,hi,vi⟩
      obtain ⟨k,rfl⟩ := A.allNat _ hi
      exact ⟨k,hi,(A.eval _ _ _).mpr vi⟩
    · rintro ⟨k,hk,vk⟩
      exact ⟨_,hk,(A.eval _ _ _).mp vk⟩

include im ic in
theorem closed : CountablyClosed A.stage := by
  apply countableAtOmega im ic A.extensional (A.fixedOmega im)
  intro f
  obtain ⟨_,e,ran,_,_,eq⟩ := standardOmega C.R.images C.R.inj A.omega (modelExt C.R)
  have hit (m : ℕ) := A.allNat (e m) ((ran _).mpr ⟨m,rfl⟩)
  choose a ha using hit
  let b (m : ℕ) : Below A.stage.r A.w := ⟨a m,show C.R.S.r (A.j (a m)) (A.j A.w) from
    (ran _).mpr ⟨m,ha m⟩⟩
  obtain ⟨g,hg⟩ := A.sequences (fun m => f (b m))
  have pre (i : Below C.R.S.r (A.j A.w)) := (ran _).mp i.property
  choose r hr using pre
  let F := fun i => A.j (f (b (r i)))
  have idx (i : Below C.R.S.r (A.j A.w)) : C.R.val i.val = (r i : Ordinal.{u}).toZFSet := by
    rw [hr i,eq]
  have gr : Core.graphOn C.R.S.r (A.j g) (A.j A.w) ∧
      ∀ i : Below C.R.S.r (A.j A.w), Core.graphValue C.R.S.r (A.j g) i.val (F i) := by
    apply (graphCollapse C.R.images C.R.inj).mpr
    intro z
    rw [hg,graph,ZFSet.mem_range]
    constructor
    · rintro ⟨⟨m⟩,rfl⟩
      let i : Below C.R.S.r (A.j A.w) := ⟨e m,(ran _).mpr ⟨m,rfl⟩⟩
      have ri : r i = m := by
        have q := (idx i).symm.trans (eq m)
        rw [Ordinal.toZFSet_injective.eq_iff] at q
        exact_mod_cast q
      refine ⟨i,?_⟩
      unfold F
      rw [idx,ri]
      rfl
    · rintro ⟨i,rfl⟩
      refine ⟨⟨r i⟩,?_⟩
      rw [idx]
      rfl
  refine ⟨g,(A.graphOn _ _).mpr gr.1,fun i => (A.eval _ _ _).mpr ?_⟩
  let k : Below C.R.S.r (A.j A.w) := ⟨A.j i.val,i.property⟩
  have h : b (r k) = i := Subtype.ext (A.inj ((ha _).trans (hr k).symm))
  have v := gr.2 k
  unfold F at v
  rw [h] at v
  exact v

open Core Reflection ExtenderTruth.Codes ExtenderTruth.Ambient
open private chooseFormula chooseFormulaReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure

theorem sentence {S T : Stage.{u}} {j : S.X → T.X}
    (e : SetTheory.elementary S.r T.r j) {q : JointFoundations.FND02.L.Sentence}
    (h : Core.satisfies S.r q default) : Core.satisfies T.r q default := by
  have t := (ChangeBase.elementaryFinite e q default).mp h
  rw [Subsingleton.elim (j ∘ (default : Empty → S.X)) default] at t
  exact t

theorem basicMap {S T : Stage.{u}} {j : S.X → T.X}
    (e : SetTheory.elementary S.r T.r j) (b : Basic S) : Basic T :=
  ⟨sentence (S := S) (T := T) e b.1,fun m q => sentence (S := S) (T := T) e (b.2 m q)⟩

theorem ops (H : Prefix D n) :
    Local.Ops (H.P n).S (H.σ n (D.a n).B.support) := by
  have e : SetTheory.elementary (D.B n).S.r (H.P n).S.r (H.σ n) := H.elem n le_rfl
  have t := Local.opsOf (modelExt (D.B n)) (D.supply n)
  refine ⟨modelExt _,basicMap (S := (D.B n).S) (T := (H.P n).S) e t.basic,
    sentence (S := (D.B n).S) (T := (H.P n).S) e t.pair,?_⟩
  intro m q
  exact (chooseFormulaReal (H.P n).S (H.σ n ∘ fun _ => (D.a n).B.support) q).mp
    ((ChangeBase.elementaryFinite e (chooseFormula q) (fun _ => (D.a n).B.support)).mp
      ((chooseFormulaReal (D.B n).S _ q).mpr (t.select m q)))

theorem basicS (C : Copy H) (hn : p n ≤ n) : Basic C.S.S :=
  basicMap (S := (H.P (p n)).S) (T := C.S.S) (activeElementary C.F)
    (basicMap (S := (D.B (p n)).S) (T := (H.P (p n)).S)
      (H.elem _ hn) (basicOfLocal (D.parent n)))

def lg (C : Copy H) (i : Index H) : C.F.B.Lg :=
  ⟨i.val,by rw [C.F.supply,C.support];exact i.property⟩

theorem indexValue (i : Index H) : (H.P n).val i.val ∈ H.φ :=
  (memCollapse (H.P n).images (H.P n).inj).mpr i.property

open private evalCollapse from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure

theorem code (hn : p n ≤ n) :
    ∃ x, ∀ i k : Index H,
      (H.P n).S.r (C.F.B.large.pair (lg C i) (lg C k)).val x ↔ A.stage.r i k := by
  obtain ⟨s,f,hs,_,decode⟩ := seedProjections C.F
  have eq := seedCollapse C.F s hs (modelWF (H.P n)) (H.P n).images C.S.images
  obtain ⟨b,hb⟩ := ZFSet.mem_range.mp A.size
  obtain ⟨a,ha,_⟩ := C.inaccessible
  let test := fun z => ∃ i j v w, graphValue C.S.S.r (f 0) z i ∧
    graphValue C.S.S.r (f 1) z j ∧ graphValue C.S.S.r b v i ∧
    graphValue C.S.S.r b w j ∧ C.S.S.r v w
  obtain ⟨y,hy⟩ := separateD C.S.S (basicS C hn) a (R := test) (by
    unfold test
    repeat' first | apply graphC | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.ex)
  have sub : C.S.val y ⊆ H.φ := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (C.S.images _ _).mp hz
    rw [← ha]
    exact (memCollapse C.S.images C.S.inj).mpr ((hy _).mp hi).1
  obtain ⟨x,hx⟩ := ZFSet.mem_range.mp (C.subsets _ (ZFSet.mem_range_self _) sub)
  have val (i : Index H) (v : C.S.S.X) :
      graphValue C.S.S.r b v (s (lg C i)) ↔ C.S.val v = C.R.val (A.j i) := by
    rw [evalCollapse C.S.images C.S.inj,hb,graph,ZFSet.mem_range,eq]
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨l,r⟩ := ZFSet.pair_inj.mp hj
      have e : j = i := Subtype.ext ((H.P n).inj r)
      subst j
      exact l.symm
    · intro h
      exact ⟨i,by rw [h];rfl⟩
  refine ⟨x,fun i k => ?_⟩
  let t : Fin 2 → C.F.B.Lg := ![lg C i,lg C k]
  let z := C.F.B.large.pair (lg C i) (lg C k)
  have m : C.S.S.r (s z) a := by
    rw [← memCollapse C.S.images C.S.inj,ha,eq,Prefix.φ,memCollapse (H.P n).images (H.P n).inj]
    have l := z.property
    simpa only [C.F.supply,C.support] using l
  have e : (H.P n).S.r z.val x ↔ C.S.S.r (s z) y := by
    rw [← memCollapse (H.P n).images (H.P n).inj,← memCollapse C.S.images C.S.inj,eq,hx]
  rw [e,hy,and_iff_right m,A.rel]
  constructor
  · rintro ⟨l,r,v,w,hl,hr,hv,hw,hvw⟩
    obtain rfl := (decode t 0 l).mp hl
    obtain rfl := (decode t 1 r).mp hr
    rw [← (val i v).mp hv,← (val k w).mp hw]
    exact (memCollapse C.S.images C.S.inj).mpr hvw
  · intro h
    obtain ⟨v,hv⟩ := ZFSet.mem_range.mp ((C.cut _).mp (ZFSet.mem_range_self (f := C.R.val) (A.j i))).1
    obtain ⟨w,hw⟩ := ZFSet.mem_range.mp ((C.cut _).mp (ZFSet.mem_range_self (f := C.R.val) (A.j k))).1
    exact ⟨_,_,v,w,(decode t 0 _).mpr rfl,(decode t 1 _).mpr rfl,
      (val i v).mpr hv,(val k w).mpr hw,(memCollapse C.S.images C.S.inj).mp (by rwa [hv,hw])⟩

theorem definable (hn : p n ≤ n) :
    ∃ U, Def₂ (H.P n).S.r U ∧ ∀ i j : Index H, U i.val j.val ↔ A.stage.r i j := by
  obtain ⟨x,hx⟩ := A.code hn
  obtain ⟨g,hg⟩ := C.F.B.ambientCode
  let U := fun i j => ∃ z, C.F.B.r z x ∧ join C.F.B.r g i j z
  have du : Def₂ C.F.B.r U := by
    intro α i j
    unfold U
    repeat' first | apply memC | apply joinD | apply Reflection.D.and | apply Reflection.D.ex
  refine ⟨U,by rw [← C.F.supply]; exact du,fun i j => ?_⟩
  rw [← hx]
  have same (a b) : C.F.B.r a b ↔ (H.P n).S.r a b := by rw [C.F.supply]
  constructor
  · rintro ⟨z,hz,q,hq,hv⟩
    obtain ⟨l,k,hp,rfl⟩ := (hg _ _).mp hv
    obtain ⟨e,f⟩ := ChangeBase.pairUnique hq hp
    have h₁ : l = lg C i := Subtype.ext e.symm
    have h₂ : k = lg C j := Subtype.ext f.symm
    subst l k
    exact (same _ _).mp hz
  · intro h
    obtain ⟨u,hu⟩ := Local.pair (ops H) i.val i.val
    obtain ⟨v,hv⟩ := Local.pair (ops H) i.val j.val
    obtain ⟨q,hq⟩ := Local.pair (ops H) u v
    refine ⟨_,(same _ _).mpr h,q,?_,(hg _ _).mpr ⟨lg C i,lg C j,?_,rfl⟩⟩ <;>
      change kuratowski C.F.B.r i.val j.val q <;> rw [C.F.supply] <;> exact ⟨_,hu,_,hv,hq⟩

include im in
theorem descends (hn : p n ≤ n) : ZFSet.range c ∈ (H.P n).set := by
  obtain ⟨U,d,hU⟩ := A.definable hn
  have wf : WellFounded (fun i j : Index H => U i.val j.val) :=
    Subrelation.wf (fun h => (hU _ _).mp h) A.founded
  obtain ⟨g,hg,h⟩ := Local.collapse (ops H) d (fun _ => id) wf
  have get (i : Index H) := (hg.1.1 i.val).mp i.property
  choose v hv using get
  have eq (i : Index H) : (H.P n).val (v i) = c i := by
    induction i using A.founded.induction with
    | h i ih =>
      ext z
      rw [(H.P n).images,im i z]
      constructor
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨j,hj,t,ev⟩ := (h _ _ (hv i) y).mp hy
        let k : Index H := ⟨j,hj⟩
        have r := (hU k i).mp t
        have e : y = v k := (hg.1.2 _ hj).unique ev (hv k)
        exact ⟨k,r,by rw [e,ih k r]⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨v j,(h _ _ (hv i) _).mpr ⟨_,j.property,(hU j i).mpr hj,hv j⟩,ih j hj⟩
  obtain ⟨b,hb⟩ := Local.rangeBound (ops H) g
  obtain ⟨a,ha⟩ := Local.cut (ops H) b (R := fun y => ∃ i, graphValue (H.P n).S.r g i y)
    (by apply Reflection.D.ex; apply graphC)
  apply ZFSet.mem_range.mpr
  refine ⟨a,?_⟩
  ext z
  rw [(H.P n).images,ZFSet.mem_range]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨_,i,hi⟩ := (ha _).mp hy
    have m := (hg.1.1 _).mpr ⟨y,hi⟩
    let j : Index H := ⟨i,m⟩
    have e : y = v j := (hg.1.2 _ m).unique hi (hv j)
    exact ⟨j,by rw [e,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨v i,(ha _).mpr ⟨hb _ _ (hv i),_,hv i⟩,eq i⟩

def equivIndex (H : Prefix D n) : Index H ≃ {z // z ∈ H.φ} :=
  Equiv.ofBijective (fun i => ⟨(H.P n).val i.val,indexValue i⟩)
    ⟨fun _ _ h => Subtype.ext ((H.P n).inj (congrArg Subtype.val h)),by
      rintro ⟨z,hz⟩
      obtain ⟨i,hi,rfl⟩ := ((H.P n).images _ _).mp hz
      exact ⟨⟨i,hi⟩,rfl⟩⟩

include A in
theorem reduce (hn : p n ≤ n) : Nonempty (Reduced C) := by
  obtain ⟨_,d,iso,img,_⟩ := Mostowski.externalCollapse A.stage.r A.founded A.extensional
  let M : Model.{u} := ⟨A.stage,d,img,iso.2.2.1⟩
  exact ⟨⟨M,A.j,A.inj,A.isElementary,A.inside,⟨equivIndex H,A.size⟩,A.small,
    ⟨A.g,A.j A.w,A.e,A.graphEq,(standardOmega C.R.images C.R.inj A.omega (modelExt C.R)).1,
      A.enum,A.covers⟩,A.sequences,A.closed img M.inj,A.u,A.lift,A.counted img M.inj,
    A.descends img hn⟩⟩

end Family

theorem parentBound (t : OmegaTree.{u}) (n : ℕ) : t.parent n ≤ n := by
  have aux {i k : ℕ} {S P T : Stage.{u}} (s : Step i k S P T) : k ≤ i := by
    cases s with
    | pad => exact le_rfl
    | use h => exact h
  exact aux (t.step n trivial)

theorem omegaValue (M : Model.{u}) (cl : CountablyClosed M.S) (w : M.S.X)
    (hw : Core.Omega.leastInductive M.S.r w) : M.val w = Ordinal.omega0.toZFSet := by
  obtain ⟨e,ran,z,s,_⟩ := cl w ((UP.omegaReal _).mpr hw)
  have eq (m : ℕ) : M.val (e m) = (m : Ordinal.{u}).toZFSet := by
    induction m with
    | zero =>
      ext x
      rw [M.images]
      simp [z]
    | succ m ih =>
      ext x
      rw [Nat.cast_succ,Ordinal.toZFSet_add_one,ZFSet.mem_insert_iff,← ih,M.images,M.images]
      constructor
      · rintro ⟨i,hi,rfl⟩
        rcases (s m i).mp hi with h|h
        · exact .inr ⟨_,h,rfl⟩
        · exact .inl (congrArg M.val h)
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact ⟨_,(s m _).mpr (.inr rfl),rfl⟩
        · exact ⟨_,(s m _).mpr (.inl hi),rfl⟩
  ext x
  rw [M.images,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨m,rfl⟩ := (ran _).mp hi
    exact ⟨_,Ordinal.natCast_lt_omega0 m,(eq m).symm⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp ha
    exact ⟨_,(ran _).mpr ⟨m,rfl⟩,eq m⟩

theorem omegaIn (C : Copy H) : ∃ w, C.S.val w = Ordinal.omega0.toZFSet ∧
    (C.S.val w).rank < H.φ.rank := by
  obtain ⟨a,ha,_,⟨w,hw,m⟩,_⟩ := C.inaccessible
  refine ⟨w,omegaValue _ C.closed w hw,?_⟩
  rw [← ha]
  exact ZFSet.rank_lt_of_mem ((memCollapse C.S.images C.S.inj).mpr m)

def InternalLists (M : Model.{u}) (b : M.S.X) :=
  ∀ w, Core.Omega.leastInductive M.S.r w → ∀ g, Core.graphOn M.S.r g w →
    (∀ i y, Core.graphValue M.S.r g i y → M.S.r y b) → M.S.r g b

theorem externalLists (M : Model.{u}) (cl : CountablyClosed M.S) (b w : M.S.X)
    (hw : M.val w = Ordinal.omega0.toZFSet) (closed : InternalLists M b)
    (f : ℕ → ZFSet.{u}) (hf : ∀ m, f m ∈ M.val b) :
    graph (fun m : ULift.{u} ℕ => (m.down : Ordinal.{u}).toZFSet)
      (f ∘ ULift.down) ∈ M.val b := by
  obtain ⟨least,e,_,z,s,eq⟩ := standardOmega M.images M.inj hw (modelExt M)
  obtain ⟨a,ran,z',s',ls⟩ := cl w ((UP.omegaReal _).mpr least)
  have ae : a = e := by
    funext m
    induction m with
    | zero => exact modelExt M _ _ fun x => iff_of_false (z' x) (z x)
    | succ m ih => exact modelExt M _ _ fun x => by rw [s',s,ih]
  subst a
  choose v hv ev using fun m => (M.images _ _).mp (hf m)
  obtain ⟨g,hg,vg⟩ := ls v
  have h : M.S.r g b := closed w least g hg (by
    intro i y hy
    have hi := (hg.1.1 _).mpr ⟨y,hy⟩
    obtain ⟨m,rfl⟩ := (ran _).mp hi
    rw [(hg.1.2 _ hi).unique hy (vg m)]
    exact hv m)
  apply (M.images _ _).mpr
  refine ⟨g,h,?_⟩
  ext x
  rw [M.images,graph,ZFSet.mem_range]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,hi,y,q⟩ := hg.2 p hp
    obtain ⟨m,rfl⟩ := (ran _).mp hi
    have u := (hg.1.2 _ hi).unique (show Core.graphValue M.S.r g _ y from ⟨p,hp,q⟩) (vg m)
    refine ⟨⟨m⟩,?_⟩
    rw [(pairCollapse M.images M.inj).mp q,u,ev,eq]
    rfl
  · rintro ⟨⟨m⟩,rfl⟩
    obtain ⟨p,hp,q⟩ := vg m
    refine ⟨p,hp,?_⟩
    rw [(pairCollapse M.images M.inj).mp q,ev,eq]
    rfl

private theorem pairReal {X : Type u} [Nonempty X] (r : X → X → Prop)
    {α : Type} (x y z : α) (s : α → X) :
    @Formula.Realize JointFoundations.FND02.L X (Core.interpret r) α (Core.pair x y z) s ↔
      Core.kuratowski r (s x) (s y) (s z) := (graphFormulas r s x y z).1

private def pairAt : TupleForm 2 :=
  Core.exist (Core.exist (Core.exist
    (Core.eval (some (some (some 0))) (some (some (some 1))) none ⊓
      Core.pair (some (some none)) (some none) none)))

private theorem pairAtReal (M : Stage.{u}) (s : Fin 2 → M.X) :
    Core.satisfies M.r pairAt s ↔ ∃ x y z, Core.graphValue M.r (s 0) (s 1) z ∧
      Core.kuratowski M.r x y z := by
  simp only [Core.satisfies,pairAt,existClause,Formula.realize_inf,evalReal,pairReal,Option.elim]

theorem containsPair {M : Model.{u}} {U : Stage.{u}} {j : U.X → M.S.X}
    (el : SetTheory.elementary U.r M.S.r j) (e i : U.X) (w z : M.S.X)
    (graph : Core.graphOn M.S.r (j e) w) (hi : M.S.r (j i) w)
    (v : Core.graphValue M.S.r (j e) (j i) z) {a b : ZFSet.{u}}
    (eq : M.val z = ZFSet.pair a b) : ∃ x y, M.val (j x) = a ∧ M.val (j y) = b := by
  have h : ({a,b} : ZFSet.{u}) ∈ M.val z := by rw [eq,ZFSet.pair]; simp
  obtain ⟨p,_,hp⟩ := (M.images _ _).mp h
  obtain ⟨x,_,hx⟩ := (M.images p a).mp (by rw [hp];simp)
  obtain ⟨y,_,hy⟩ := (M.images p b).mp (by rw [hp];simp)
  have q : Core.kuratowski M.S.r x y z := (pairCollapse M.images M.inj).mpr (by rw [hx,hy,eq])
  obtain ⟨l,r,t,ev,pt⟩ := (pairAtReal U ![e,i]).mp ((el pairAt ![e,i]).mpr
    ((pairAtReal M.S (j ∘ ![e,i])).mpr ⟨x,y,z,v,q⟩))
  have eh := el (Core.eval (0 : Fin 3) 1 2) ![e,i,t]
  have ph := el (Core.pair (0 : Fin 3) 1 2) ![l,r,t]
  simp only [Core.satisfies,evalReal,pairReal] at eh ph
  have et : j t = z := (graph.1.2 _ hi).unique (eh.mp ev) v
  have ep : M.val (j t) = ZFSet.pair (M.val (j l)) (M.val (j r)) :=
    (pairCollapse M.images M.inj).mp (ph.mp pt)
  rw [et,eq] at ep
  exact ⟨l,r,ZFSet.pair_inj.mp ep.symm⟩

structure InternalHull (C : Copy H) where
  j : Index H → C.R.S.X
  inj : Function.Injective j
  ne : Nonempty (Index H)
  elem : letI := ne
         SetTheory.elementary (fun x y => C.R.S.r (j x) (j y)) C.R.S.r j
  b : C.S.S.X
  rangeEq : C.S.val b = ZFSet.range (C.R.val ∘ j)
  size : graph (C.R.val ∘ j) (fun i => (H.P n).val i.val) ∈ C.S.set
  small : ∀ z ∈ C.S.set, z.rank < H.φ.rank ∨ z = H.φ → z ∈ C.S.val b
  parameters : ∃ g w e, C.R.val (j g) = graph (D.B (n+1)).val (C.R.val ∘ C.uMap) ∧
    Core.Omega.leastInductive C.R.S.r w ∧ Core.graphOn C.R.S.r (j e) w ∧
    ∀ z, C.R.S.r z (j g) ↔ ∃ i, C.R.S.r i w ∧ Core.graphValue C.R.S.r (j e) i z
  lists : InternalLists C.S b

theorem InternalHull.family (A : InternalHull C) : Nonempty (Family C) := by
  have small (z) (h : z ∈ C.S.set) (l : z.rank < H.φ.rank ∨ z = H.φ) :
      ∃ i, C.R.val (A.j i) = z :=
    ZFSet.mem_range.mp (A.rangeEq ▸ A.small z h l : z ∈ ZFSet.range (C.R.val ∘ A.j))
  obtain ⟨s,hs,ls⟩ := omegaIn C
  obtain ⟨k,hk⟩ := small _ (ZFSet.mem_range_self s) (.inl ls)
  obtain ⟨g,w,e,hg,hw,he,cov⟩ := A.parameters
  have lk := (standardOmega C.R.images C.R.inj (hk.trans hs) (modelExt C.R)).1
  have ew := modelExt C.R w (A.j k) fun x => ⟨hw.2 _ lk.1 x,lk.2 _ hw.1 x⟩
  subst w
  let U : Stage.{u} := ⟨Index H,A.ne,fun i l => C.R.S.r (A.j i) (A.j l)⟩
  have both (x : (D.B (n+1)).S.X) :
      ∃ i l, C.R.val (A.j i) = (D.B (n+1)).val x ∧ A.j l = C.uMap x := by
    have m : ZFSet.pair ((D.B (n+1)).val x) (C.R.val (C.uMap x)) ∈ C.R.val (A.j g) := by
      rw [hg]
      exact ZFSet.mem_range.mpr ⟨x,rfl⟩
    obtain ⟨z,hz,eq⟩ := (C.R.images _ _).mp m
    obtain ⟨i,hi,v⟩ := (cov z).mp hz
    have lt := ZFSet.rank_lt_of_mem ((memCollapse C.R.images C.R.inj).mpr hi)
    rw [hk] at lt
    obtain ⟨r,hr⟩ := small (C.R.val i) ((C.cut _).mp (ZFSet.mem_range_self _)).1 (.inl (lt.trans ls))
    obtain rfl := C.R.inj hr
    obtain ⟨l,t,hl,ht⟩ := containsPair (M := C.R) (U := U) (j := A.j) A.elem e r _ z he hi v eq
    exact ⟨l,t,hl,C.R.inj ht⟩
  choose d u hd hu using both
  refine ⟨⟨A.j,A.inj,A.ne,A.elem,ZFSet.mem_range.mpr ⟨A.b,A.rangeEq⟩,A.size,small,k,
    hk.trans hs,by rwa [hk],fun x => ⟨_,hd x⟩,u,hu,g,e,hg,he,cov,?_⟩⟩
  intro f
  have m := externalLists C.S C.closed A.b s hs A.lists (C.R.val ∘ A.j ∘ f)
    (fun i => by rw [A.rangeEq]; exact ZFSet.mem_range.mpr ⟨f i,rfl⟩)
  rw [A.rangeEq] at m
  exact ZFSet.mem_range.mp m

/-- One may iterate through the entire inaccessible instead of stopping
at the first uncountable ordinal. Regularity bounds all list indices. -/
theorem listsAtUnion {M : Model.{u}} (cl : CountablyClosed M.S)
    {a b : M.S.X} (ia : Inaccessible M.S a) (Y : Below M.S.r a → M.S.X)
    (mono : ∀ i j, M.S.r i.val j.val → Core.setIncl M.S.r (Y i) (Y j))
    (union : ∀ x, M.S.r x b ↔ ∃ i, M.S.r x (Y i))
    (step : ∀ w, Core.Omega.leastInductive M.S.r w → ∀ i g, Core.graphOn M.S.r g w →
      (∀ t y, Core.graphValue M.S.r g t y → M.S.r y (Y i)) →
        ∃ j, M.S.r g (Y j)) : InternalLists M b := by
  intro w hw g hg ran
  obtain ⟨o,ho,m⟩ := ia.2.1
  have wo := modelExt M w o fun x => ⟨hw.2 _ ho.1 x,ho.2 _ hw.1 x⟩
  subst o
  have get (t : Below M.S.r w) : ∃ i, ∀ y, Core.graphValue M.S.r g t.val y → M.S.r y (Y i) := by
    obtain ⟨y,hy⟩ := (hg.1.1 _).mp t.property
    obtain ⟨i,hi⟩ := (union y).mp (ran _ _ hy)
    exact ⟨i,fun z hz => (hg.1.2 _ t.property).unique hy hz ▸ hi⟩
  choose k hk using get
  obtain ⟨f,hf,vf⟩ := listsOmega M.images M.inj ⟨modelWF M,modelExt M,cl⟩
    (omegaValue M cl w hw) (fun t => (k t).val)
  obtain ⟨d,hd,bd⟩ := ia.2.2.1 w m f hf (by
    intro t y ht hy
    rw [(hf.1.2 t ht).unique hy (vf ⟨t,ht⟩)]
    exact (k _).property)
  apply (union g).mpr
  apply step w hw ⟨d,hd⟩ g hg
  intro t y hy
  let i : Below M.S.r w := ⟨t,(hg.1.1 t).mpr ⟨_,hy⟩⟩
  exact mono (k i) ⟨d,hd⟩ (bd _ _ i.property (vf i)) _ (hk i _ hy)

open Core Reflection ExtenderTruth.Codes in
theorem internalUnion {M : Model.{u}} (basic : Basic M.S) {a f : M.S.X}
    (Y : Below M.S.r a → M.S.X) (g : graphOn M.S.r f a)
    (v : ∀ i, graphValue M.S.r f i.val (Y i)) :
    ∃ b, ∀ x, M.S.r x b ↔ ∃ i, M.S.r x (Y i) := by
  have un := (unionSemantics M.S.r).mp basic.1
  obtain ⟨p,hp⟩ := un f
  obtain ⟨q,hq⟩ := un p
  obtain ⟨r,hr⟩ := un q
  let test := fun x => ∃ i y, graphValue M.S.r f i y ∧ M.S.r x y
  obtain ⟨b,hb⟩ := separateD M.S basic r (R := test) (by
    unfold test
    repeat' first | apply graphC | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.ex)
  refine ⟨b,fun x => (hb x).trans ?_⟩
  constructor
  · rintro ⟨_,i,y,hy,m⟩
    have hi := (g.1.1 i).mpr ⟨_,hy⟩
    exact ⟨⟨i,hi⟩,(g.1.2 i hi).unique hy (v ⟨i,hi⟩) ▸ m⟩
  · rintro ⟨i,hi⟩
    refine ⟨(hr x).mpr ⟨_,?_,hi⟩,_,_,v i,hi⟩
    obtain ⟨z,hz,s,_,t,ht,e⟩ := v i
    exact (hq _).mpr ⟨t,(hp _).mpr ⟨_,hz,(e _).mpr (.inr rfl)⟩,(ht _).mpr (.inr rfl)⟩

open FirstOrder in
/-- A criterion for the union of elementary stages, independent of
the particular presentations used for those stages and the union. -/
theorem elementaryUnion {U R : Stage.{u}} {j : U.X → R.X}
    (inj : Function.Injective j) (edge : ∀ x y, U.r x y ↔ R.r (j x) (j y))
    (cover : ∀ m (x : Fin m → U.X), ∃ (V : Stage.{u}) (k : V.X → R.X),
      SetTheory.elementary V.r R.r k ∧ Set.range k ⊆ Set.range j ∧
      ∃ y : Fin m → V.X, k ∘ y = j ∘ x) : SetTheory.elementary U.r R.r j := by
  let _ := Core.interpret U.r
  let _ := Core.interpret R.r
  let f : U.X ↪[JointFoundations.FND02.L] R.X :=
    ⟨⟨j,inj⟩,(by intro m g; cases g),by intro m r x; cases r; exact (edge _ _).symm⟩
  intro n q v
  apply Iff.symm
  refine f.isElementary_of_exists ?_ q v
  intro m φ x a ha
  obtain ⟨V,k,el,sub,y,eq⟩ := cover m x
  let _ := Core.interpret V.r
  let h : V.X ↪ₑ[JointFoundations.FND02.L] R.X :=
    ⟨k,fun _ p s => (el p s).symm⟩
  have hv := h.map_boundedFormula φ.ex default y
  rw [Subsingleton.elim (h ∘ (default : Empty → V.X)) default,
      show h ∘ y = f ∘ x from eq] at hv
  obtain ⟨b,hb⟩ := BoundedFormula.realize_ex.mp
    (hv.mp (BoundedFormula.realize_ex.mpr ⟨a,ha⟩))
  obtain ⟨u,hu⟩ := sub (Set.mem_range_self b)
  have hw := (h.map_boundedFormula φ default (Fin.snoc y b)).mpr hb
  rw [Subsingleton.elim (h ∘ (default : Empty → V.X)) default,Fin.comp_snoc,
      show h ∘ y = f ∘ x from eq,show h b = f u from hu.symm] at hw
  exact ⟨u,hw⟩

namespace Construction
open Core Reflection ExtenderTruth.Codes ExtenderTruth.Ambient FiniteClosure.Local
open private chooseFormula chooseFormulaReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure

variable {S T : Stage.{u}} {a b : S.X}

/-- Local choice for the larger ordinal gives both choice and collection
on each included domain. -/
theorem localTransfer {j : T.X → S.X} (el : SetTheory.elementary T.r S.r j)
    {k : T.X} (h : LocalTheory T k) (ext : Ext S) (sub : setIncl S.r a (j k)) :
    LocalTheory S a := by
  have ax := fun q hq => Family.sentence (S := T) (T := S) el (h.1 q hq)
  have op : Ops S (j k) := by
    refine ⟨ext,Family.basicMap (S := T) (T := S) el (basicOfLocal h),
      ax _ (.inl (by simp)),?_⟩
    intro m q
    exact (chooseFormulaReal S (j ∘ fun _ => k) q).mp
      ((ChangeBase.elementaryFinite el (chooseFormula q) (fun _ => k)).mp
        ((chooseFormulaReal T _ q).mpr (fun v => (h.2 m q v).2)))
  refine ⟨ax,fun m q v => ?_⟩
  have sel : SetTheory.choosesAt S.r q v a := by
    unfold SetTheory.choosesAt
    intro r ex
    have dr : Def₂ S.r r := by
      intro α x y
      refine ⟨Option (Option (Fin m)),inferInstance,q,
        fun i => i.elim (.inl y) (fun l => l.elim (.inl x) (fun t => .inr (v t))),?_⟩
      intro s
      have eq : (Sum.elim s id ∘ (fun i : Option (Option (Fin m)) =>
          i.elim (.inl y) (fun l => l.elim (.inl x) (fun t => .inr (v t))))) =
          (fun i : Option (Option (Fin m)) => i.elim (s y) (fun l => l.elim (s x) v)) := by
        funext i
        rcases i with _|(_|i) <;> rfl
      rw [eq]
    obtain ⟨f,g,w⟩ := selectOn op sub dr ex
    refine ⟨f,g,fun i hi => ?_⟩
    obtain ⟨y,hy⟩ := (g.1.1 i).mp hi
    exact ⟨y,hy,w _ _ hy⟩
  refine ⟨?_,sel⟩
  unfold SetTheory.collectsAt
  intro r ex
  obtain ⟨f,_,w⟩ := sel ex
  obtain ⟨c,hc⟩ := rangeBound op f
  refine ⟨c,fun i hi => ?_⟩
  obtain ⟨y,hy,vy⟩ := w i hi
  exact ⟨y,hc _ _ hy,vy⟩

theorem atCut (C : Copy H) {k : C.S.S.X} (hk : C.S.val k = H.φ) :
    LocalTheory C.S.S k := by
  apply localTransfer (T := (D.U n).S) C.elem (D.target n) (modelExt _)
  have m : C.S.S.r k (C.k (D.d n)) :=
    (memCollapse C.S.images C.S.inj).mp (by rw [hk]; exact C.above)
  exact C.regular.1.1.1 _ m

/-- A request can refer only to rows strictly before its index. -/
structure Schedule (S : Stage.{u}) (a b : S.X) where
  ask : S.X → S.X → S.X → Prop
  formula : Def₃ S ask
  prior : ∀ i, S.r i a → ∀ f g,
    (∀ j, S.r j i → ∀ y, graphValue S.r f j y ↔ graphValue S.r g j y) →
    ∀ y, ask i f y ↔ ask i g y
  unique : ∀ i, S.r i a → ∀ u g, graphOn S.r g u →
    ∀ y z, ask i g y → ask i g z → y = z
  into : ∀ i g y, ask i g y → S.r y b

theorem fresh (o : Ops S a) (ia : Inaccessible S a) (wf : WellFounded S.r)
    {i u g : S.X} (hi : S.r i a) (hg : graphOn S.r g u) (sub : setIncl S.r i u) :
    ∃ y, S.r y a ∧ ¬∃ j, S.r j i ∧ graphValue S.r g j y := by
  obtain ⟨w,_,hw⟩ := ia.2.1
  let r := fun j y => S.r y a ∧ ∀ z, graphValue S.r g j z → S.r z a → y = z
  have dr : Def₂ S.r r := by
    intro α j y
    unfold r
    repeat' first | apply memC | apply graphC | apply eqD | apply Reflection.D.and |
      apply Reflection.D.all | apply Reflection.D.imp
  obtain ⟨f,hf,v⟩ := selectOn o (SeedOrdinal.transitive ia.1 i hi) dr (by
    intro j hj
    obtain ⟨y,hy⟩ := (hg.1.1 j).mp (sub j hj)
    by_cases l : S.r y a
    · exact ⟨y,l,fun z hz _ => (hg.1.2 _ (sub j hj)).unique hy hz⟩
    · exact ⟨w,hw,fun z hz h => (l ((hg.1.2 _ (sub j hj)).unique hz hy ▸ h)).elim⟩)
  obtain ⟨d,hd,bd⟩ := ia.2.2.1 i hi f hf (fun j y _ e => (v j y e).1)
  refine ⟨d,hd,?_⟩
  rintro ⟨j,hj,ev⟩
  obtain ⟨z,hz⟩ := (hf.1.1 j).mp hj
  have m := bd j z hj hz
  rw [(v j z hz).2 d ev hd] at m
  exact wf.irrefl.irrefl _ m

namespace Schedule
variable (P : Schedule S a b)

def wanted (i g y : S.X) :=
  P.ask i g y ∧ ¬∃ j, S.r j i ∧ graphValue S.r g j y

def fill (p i g y : S.X) :=
  P.wanted i g y ∨ ((¬∃ z, P.wanted i g z) ∧
    ∃ u, Residual S a i g u ∧ graphValue S.r p u y)

theorem fillFormula (p : S.X) : Def₃ S (P.fill p) := by
  intro α i g y
  unfold fill wanted Residual
  repeat' first | apply P.formula | apply graphC | apply graphD | apply Reflection.D.mem | apply memC | apply iffD | apply orD | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.neg | apply Reflection.D.all

theorem enumerate (h : LocalTheory S a) (ia : Inaccessible S a) (wf : WellFounded S.r)
    (ext : Ext S) (inc : setIncl S.r a b) :
    ∃ f, graphOn S.r f a ∧
      (∀ i y, graphValue S.r f i y → S.r y b) ∧
      (∀ i j y, graphValue S.r f i y → graphValue S.r f j y → i = j) ∧
      ∀ i, S.r i a → ∀ y, P.ask i f y → ∃ j, graphValue S.r f j y := by
  let o := opsOf ext h
  obtain ⟨p,hp⟩ := pick o h a
  have aux (i : S.X) (hi : S.r i a) (u g : S.X) (hg : graphOn S.r g u)
      (sub : setIncl S.r i u) :
      (∃! y, P.fill p i g y) ∧
      ∀ y, P.fill p i g y → S.r y b ∧ ¬∃ j, S.r j i ∧ graphValue S.r g j y := by
    obtain ⟨v,hv⟩ := cut o a (R := fun z => ¬∃ j, S.r j i ∧ graphValue S.r g j z)
      (by repeat' first | apply graphC | apply memC | apply Reflection.D.and |
            apply Reflection.D.ex | apply Reflection.D.neg)
    have ne : Nonvoid S v := by
      obtain ⟨x,hx⟩ := fresh o ia wf hi hg sub
      exact ⟨x,(hv x).mpr hx⟩
    obtain ⟨⟨t,ht,ut⟩,into⟩ := hp v (fun x hx => ((hv _).mp hx).1) ne
    have uniq (z) (hz : ∃ w, Residual S a i g w ∧ graphValue S.r p w z) : z = t := by
      obtain ⟨w,hw,q⟩ := hz
      have e := ext w v (fun x => (hw x).trans (hv x).symm)
      exact ut z (e ▸ q)
    constructor
    · by_cases ex : ∃ z, P.wanted i g z
      · obtain ⟨y,hy⟩ := ex
        refine ⟨y,.inl hy,fun z hz => ?_⟩
        rcases hz with hz|hz
        · exact P.unique i hi u g hg z y hz.1 hy.1
        · exact (hz.1 ⟨_,hy⟩).elim
      · exact ⟨t,.inr ⟨ex,v,hv,ht⟩,fun y hy =>
          uniq _ ((hy.resolve_left fun z => ex ⟨_,z⟩).2)⟩
    · rintro y (hy|hy)
      · exact ⟨P.into _ _ _ hy.1,hy.2⟩
      · rw [uniq _ hy.2]
        exact ((hv t).mp (into t ht)).imp_left (inc t)
  have tr := SeedOrdinal.transitive ia.1
  have r : Rule S a S.r (P.fill p) := by
    refine ⟨Reflection.D.mem _,P.fillFormula p,InvImage.wf Subtype.val wf,?_,
      fun i hi u g hg prev => (aux i hi u g hg (fun j hj => prev j (tr i hi j hj) hj)).1⟩
    intro i hi f g eq y
    have e (j) (hj : S.r j i) := eq j (tr i hi j hj) hj
    have used (z) : (∃ j, S.r j i ∧ graphValue S.r f j z) ↔
        ∃ j, S.r j i ∧ graphValue S.r g j z :=
      exists_congr fun j => and_congr_right fun hj => e j hj z
    have w (z) : P.wanted i f z ↔ P.wanted i g z :=
      and_congr (P.prior i hi f g e z) (not_congr (used z))
    exact or_congr (w y) (and_congr (not_congr (exists_congr w))
      (exists_congr fun u => and_congr (forall_congr' fun z =>
        iff_congr Iff.rfl (and_congr Iff.rfl (not_congr (used z)))) Iff.rfl))
  obtain ⟨f,hf,v⟩ := recursion o (fun _ => id) r
  have good (i y) (hi : graphValue S.r f i y) :=
    (aux i ((hf.1.1 i).mpr ⟨_,hi⟩) a f hf (tr i ((hf.1.1 i).mpr ⟨_,hi⟩))).2 y (v i y hi)
  refine ⟨f,hf,fun i y hi => (good i y hi).1,?_,?_⟩
  · intro i j y vi vj
    have cmp := ((ordinalRealize S.r (fun _ => a) ()).2.1.mp ia.1).2.2.2.1
    rcases cmp i ((hf.1.1 _).mpr ⟨_,vi⟩) j ((hf.1.1 _).mpr ⟨_,vj⟩) with e|l|l
    · exact e
    · exact ((good j y vj).2 ⟨i,l,vi⟩).elim
    · exact ((good i y vi).2 ⟨j,l,vj⟩).elim
  · intro i hi y hy
    by_contra missing
    obtain ⟨x,hx⟩ := (hf.1.1 i).mp hi
    have want : P.wanted i f y := ⟨hy,fun ⟨j,_,q⟩ => missing ⟨j,q⟩⟩
    have eq := (aux i hi a f hf (tr i hi)).1.unique (v i x hx) (.inl want)
    exact missing ⟨i,eq ▸ hx⟩
end Schedule

/-- The two seed projections give an internal pairing test, including
boundedness on rectangles and cofinally many slots for each first index. -/
structure Slots (S : Stage.{u}) (a : S.X) where
  read : S.X → S.X → S.X → Prop
  definable : Def₃ S read
  unique : ∀ i j z u v, read i j z → read u v z → i = u ∧ j = v
  rect : ∀ x y, S.r x a → S.r y a → ∃ d, S.r d a ∧
    ∀ i j, S.r i x → S.r j y → ∃ z, S.r z d ∧ read i j z
  total : ∀ x y, S.r x a → S.r y a → ∃ z, S.r z a ∧ read x y z
  high : ∀ x d, S.r x a → S.r d a → ∃ y z, S.r z a ∧ S.r d z ∧ read x y z

theorem larger {M : Model.{u}} {k : M.S.X} (ia : Inaccessible M.S k)
    (cl : CountablyClosed M.S) (x : M.S.X) (hx : M.S.r x k) :
    ∃ y, M.S.r y k ∧ M.S.r x y := by
  have m := (memCollapse M.images M.inj).mpr hx
  have h := room ia cl M.images (ZFSet.rank_lt_of_mem m)
  have l : (M.val x).rank + 1 < (M.val k).rank :=
    lt_of_lt_of_le ((add_lt_add_iff_left _).mpr Ordinal.one_lt_omega0) h
  obtain ⟨z,hz,le⟩ := ZFSet.lt_rank_iff.mp l
  obtain ⟨y,hy,rfl⟩ := (M.images _ _).mp hz
  refine ⟨y,hy,?_⟩
  have cmp := ((ordinalRealize M.S.r (fun _ => k) ()).2.1.mp ia.1).2.2.2.1
  have lt := lt_of_lt_of_le (Order.lt_succ (M.val x).rank) le
  rcases cmp _ hx _ hy with e|e|e
  · exact (lt.ne (congrArg (fun i => (M.val i).rank) e)).elim
  · exact e
  · exact (lt.asymm (ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr e))).elim

theorem slots (C : Copy H) {k : C.S.S.X} (hk : C.S.val k = H.φ)
    (ia : Inaccessible C.S.S k) : Nonempty (Slots C.S.S k) := by
  obtain ⟨s,f,hs,_,decode⟩ := seedProjections C.F
  have eq := seedCollapse C.F s hs (modelWF (H.P n)) (H.P n).images C.S.images
  have below (i : C.F.B.Lg) : C.S.S.r (s i) k := by
    rw [← memCollapse C.S.images C.S.inj,hk,eq,Prefix.φ,memCollapse (H.P n).images (H.P n).inj]
    simpa only [C.F.supply,C.support] using i.property
  have onto (x) (hx : C.S.S.r x k) : ∃ i, s i = x := by
    have m := (memCollapse C.S.images C.S.inj).mpr hx
    rw [hk] at m
    obtain ⟨i,hi,ei⟩ := ((H.P n).images _ _).mp m
    exact ⟨Family.lg C ⟨i,hi⟩, C.S.inj ((eq _).trans ei)⟩
  have inj : Function.Injective s := fun i j e => Subtype.ext ((H.P n).inj
    ((eq i).symm.trans ((congrArg C.S.val e).trans (eq j))))
  have rel (i j : C.F.B.Lg) : C.S.S.r (s i) (s j) ↔ C.F.B.r i.val j.val := by
    rw [hs]
    exact ⟨fun ⟨l,h,e⟩ => inj e ▸ h,fun h => ⟨_,h,rfl⟩⟩
  let B := C.F.B.large
  let R := fun x y z => C.S.S.r z k ∧ graphValue C.S.S.r (f 0) z x ∧ graphValue C.S.S.r (f 1) z y
  have pair (x y : C.F.B.Lg) : R (s x) (s y) (s (B.pair x y)) :=
    ⟨below _,(decode ![x,y] 0 _).mpr rfl,(decode ![x,y] 1 _).mpr rfl⟩
  have ord := (ordinalRealize C.F.B.r (fun _ => C.F.B.support) ()).2.1.mp B.ord
  have max (x y : C.F.B.Lg) : ∃ m : C.F.B.Lg, Maximum C.F.B.r x.val y.val m.val := by
    rcases ord.2.2.2.1 _ y.property _ x.property with h|h|h
    · exact ⟨x,.inl ⟨rfl,.inl h⟩⟩
    · exact ⟨x,.inl ⟨rfl,.inr h⟩⟩
    · exact ⟨y,.inr ⟨rfl,h⟩⟩
  have diag (i : C.F.B.Lg) : Maximum C.F.B.r i.val i.val i.val := .inl ⟨rfl,.inl rfl⟩
  have cmp := ((ordinalRealize C.S.S.r (fun _ => k) ()).2.1.mp ia.1).2.2.2.1
  have tr := ((ordinalRealize C.S.S.r (fun _ => k) ()).2.1.mp ia.1).2.2.2.2
  have upper (x y) (hx : C.S.S.r x k) (hy : C.S.S.r y k) :
      ∃ d : C.F.B.Lg, C.S.S.r x (s d) ∧ C.S.S.r y (s d) := by
    obtain ⟨m,hm,lt⟩ := larger (M := C.S) ia C.closed x hx
    obtain ⟨q,hq,lq⟩ := larger (M := C.S) ia C.closed y hy
    obtain ⟨i,rfl⟩ := onto m hm
    obtain ⟨j,rfl⟩ := onto q hq
    rcases cmp _ hx _ hy with e|e|e
    · exact ⟨j,e.symm ▸ lq,lq⟩
    · exact ⟨j,tr _ hx _ hy _ hq ⟨e,lq⟩,lq⟩
    · exact ⟨i,lt,tr _ hy _ hx _ hm ⟨e,lt⟩⟩
  refine ⟨⟨R,?_,?_,?_,?_,?_⟩⟩
  · intro α x y z
    unfold R
    repeat' first | apply memC | apply graphC | apply Reflection.D.and
  · rintro i j z u v ⟨hz,fi,fj⟩ ⟨_,fu,fv⟩
    obtain ⟨l,rfl⟩ := onto z hz
    obtain ⟨x,y,rfl⟩ := B.onto l
    exact ⟨((decode ![x,y] 0 _).mp fi).trans ((decode ![x,y] 0 _).mp fu).symm,
      ((decode ![x,y] 1 _).mp fj).trans ((decode ![x,y] 1 _).mp fv).symm⟩
  · intro x y hx hy
    obtain ⟨d,dx,dy⟩ := upper _ _ hx hy
    refine ⟨_,below (B.pair d d),?_⟩
    intro i j hi hj
    obtain ⟨l,rfl⟩ := onto i (SeedOrdinal.transitive ia.1 _ hx _ hi)
    obtain ⟨r,rfl⟩ := onto j (SeedOrdinal.transitive ia.1 _ hy _ hj)
    obtain ⟨m,hm⟩ := max l r
    refine ⟨_,(rel _ _).mpr ((B.order l r d d).mpr ⟨_,_,hm,diag d,.inl ?_⟩),pair l r⟩
    rcases hm with ⟨e,_⟩|⟨e,_⟩
    · rw [e]; exact (rel _ _).mp (tr _ (below _) _ hx _ (below _) ⟨hi,dx⟩)
    · rw [e]; exact (rel _ _).mp (tr _ (below _) _ hy _ (below _) ⟨hj,dy⟩)
  · intro x y hx hy
    obtain ⟨i,rfl⟩ := onto x hx
    obtain ⟨j,rfl⟩ := onto y hy
    exact ⟨_,below _,pair i j⟩
  · intro x d hx hd
    obtain ⟨l,rfl⟩ := onto x hx
    obtain ⟨q,rfl⟩ := onto d hd
    obtain ⟨u,v,rfl⟩ := B.onto q
    obtain ⟨m,hm⟩ := max u v
    obtain ⟨j,lj,mj⟩ := upper _ _ hx (below m)
    exact ⟨_,_,below _,(rel _ _).mpr ((B.order u v l j).mpr
      ⟨_,_,hm,.inr ⟨rfl,(rel _ _).mp lj⟩,.inl ((rel _ _).mp mj)⟩),pair l j⟩

structure Addresses (M : Model.{u}) (k : M.S.X) where
  read : M.S.X → M.S.X → Prop
  definable : Def₂ M.S.r read
  unique : ∀ z x y, read z x → read z y → x = y
  cover : ∀ x, (M.val x).rank < (M.val k).rank →
    ∀ d, M.S.r d k → ∃ i, M.S.r i k ∧ M.S.r d i ∧ read i x

variable {M : Model.{u}} {k : M.S.X}

theorem addresses (h : LocalTheory M.S k) (ia : Inaccessible M.S k)
    (cl : CountablyClosed M.S) (s : Slots M.S k) : Nonempty (Addresses M k) := by
  let o := opsOf (modelExt M) h
  obtain ⟨V,hV⟩ := hierarchy o h (modelWF M) ia.1
  let row := fun j f => ∃ x d, graphValue M.S.r V j x ∧ M.S.r d k ∧ ListsSet M.S x d f
  have rd : Def₂ M.S.r row := by
    intro α j f
    unfold row
    repeat' first | apply listsSetD | apply graphC | apply memC | apply Reflection.D.ex | apply Reflection.D.and
  obtain ⟨F,gF,hF⟩ := selectOn o (a := k) (fun _ => id) rd (by
    intro j hj
    obtain ⟨x,hx⟩ := (hV.1.1.1 j).mp hj
    obtain ⟨d,f,hd,m⟩ := smallLevels o h (modelWF M)
      ⟨s.read,s.definable,s.unique,s.rect⟩ ia hV j x hx
    exact ⟨f,x,d,hx,hd,m⟩)
  let read := fun i x => ∃ z u j t f, s.read z u i ∧ s.read j t z ∧
    graphValue M.S.r F j f ∧ graphValue M.S.r f t x
  refine ⟨⟨read,?_,?_,?_⟩⟩
  · intro α i x
    unfold read
    repeat' first | apply s.definable | apply graphD | apply graphC | apply Reflection.D.and | apply Reflection.D.ex
  · rintro i x y ⟨z,u,j,t,f,e,r,v,w⟩ ⟨z',u',j',t',f',e',r',v',w'⟩
    obtain ⟨rfl,rfl⟩ := s.unique _ _ _ _ _ e e'
    obtain ⟨rfl,rfl⟩ := s.unique _ _ _ _ _ r r'
    obtain rfl := (gF.1.2 _ ((gF.1.1 _).mpr ⟨_,v⟩)).unique v v'
    obtain ⟨_,_,_,_,m⟩ := hF _ _ v
    exact (m.1.1.2 _ ((m.1.1.1 _).mpr ⟨_,w⟩)).unique w w'
  · intro x hx d hd
    have lt : (M.val x).rank + 1 < (M.val k).rank :=
      lt_of_lt_of_le ((add_lt_add_iff_left _).mpr Ordinal.one_lt_omega0) (room ia cl M.images hx)
    obtain ⟨z,hz,le⟩ := ZFSet.lt_rank_iff.mp lt
    obtain ⟨j,hj,rfl⟩ := (M.images _ _).mp hz
    obtain ⟨f,hf⟩ := (gF.1.1 j).mp hj
    obtain ⟨l,a,hl,ha,m⟩ := hF j f hf
    have xm := (levelRank (modelWF M) ia.1 hV M.images M.inj j l hl x).mpr
      (lt_of_lt_of_le (Order.lt_succ _) le)
    obtain ⟨t,ht⟩ := (m.2 x).mp xm
    have tk := SeedOrdinal.transitive ia.1 a ha t ((m.1.1.1 _).mpr ⟨_,ht⟩)
    obtain ⟨q,hq,r⟩ := s.total j t hj tk
    obtain ⟨u,i,hi,di,e⟩ := s.high q d hq hd
    exact ⟨i,hi,di,q,u,j,t,f,e,r,hf,ht⟩

structure Actions (S : Stage.{u}) (w : S.X) where
  act : S.X → S.X → S.X → Prop
  formula : Def₃ S act
  single : ∀ m x y z, act m x y → act m x z → y = z

variable {w r : M.S.X}

def ReadList (S : Stage.{u}) (w i g x l : S.X) :=
  graphOn S.r l w ∧ ∀ t v, graphValue S.r l t v ↔
    ∃ j, S.r j i ∧ graphValue S.r x t j ∧ graphValue S.r g j v

theorem readListD {α : Type} (w : S.X) (i g x l : α) :
    Reflection.D S.r (fun v => ReadList S w (v i) (v g) (v x) (v l)) := by
  unfold ReadList
  repeat' first | apply fnD | apply graphD | apply Reflection.D.mem | apply iffD | apply Reflection.D.and | apply Reflection.D.all | apply Reflection.D.ex

theorem listUnique {i g x l l' : M.S.X} (u : ReadList M.S w i g x l)
    (v : ReadList M.S w i g x l') : l = l' := by
  apply M.inj
  ext z
  have sub (a b : M.S.X) (ha : ReadList M.S w i g x a) (hb : ReadList M.S w i g x b)
      (hz : z ∈ M.val a) : z ∈ M.val b := by
    obtain ⟨p,hp,rfl⟩ := (M.images _ _).mp hz
    obtain ⟨t,_,y,hy⟩ := ha.1.2 p hp
    obtain ⟨q,hq,eq⟩ := (hb.2 t y).mpr ((ha.2 t y).mp ⟨p,hp,hy⟩)
    exact (M.images _ _).mpr ⟨q,hq,((pairCollapse M.images M.inj).mp eq).trans
      ((pairCollapse M.images M.inj).mp hy).symm⟩
  exact ⟨sub l l' u v,sub l' l v u⟩

def request (s : Slots M.S k) (d : Addresses M k) (F : Actions M.S w)
    (r i g y : M.S.X) :=
  M.S.r y r ∧ ∃ z q m a x, s.read z q i ∧ s.read m a z ∧ d.read a x ∧
    ((m = w ∧ y = x) ∨ (M.S.r m w ∧ ∃ l, ReadList M.S w i g x l ∧ F.act m l y))

def schedule (s : Slots M.S k) (d : Addresses M k) (F : Actions M.S w)
    (r : M.S.X) : Schedule M.S k r where
  ask := request s d F r
  formula := by
    intro α i g y
    unfold request
    repeat' first | apply s.definable | apply d.definable | apply F.formula | apply readListD | apply memC | apply eqC (S := M.S) | apply eqD | apply orD | apply Reflection.D.and | apply Reflection.D.ex
  prior := by
    intro i _ f g h y
    have e (x l) : ReadList M.S w i f x l ↔ ReadList M.S w i g x l :=
      and_congr Iff.rfl (forall_congr' fun t => forall_congr' fun z => iff_congr Iff.rfl
        (exists_congr fun j => and_congr_right fun hj => and_congr Iff.rfl (h j hj z)))
    simp only [request,e]
  unique := by
    rintro i _ u g _ y z ⟨_,p,q,m,a,x,h,b,v,ev⟩ ⟨_,p',q',m',a',x',h',b',v',ev'⟩
    obtain ⟨rfl,rfl⟩ := s.unique _ _ _ _ _ h h'
    obtain ⟨rfl,rfl⟩ := s.unique _ _ _ _ _ b b'
    obtain rfl := d.unique _ _ _ v v'
    rcases ev with ⟨rfl,rfl⟩|⟨hm,l,hl,hy⟩
    · rcases ev' with ⟨_,rfl⟩|⟨hw,_⟩
      · rfl
      · exact ((modelWF M).irrefl.irrefl _ hw).elim
    · rcases ev' with ⟨rfl,_⟩|⟨_,t,ht,hz⟩
      · exact ((modelWF M).irrefl.irrefl _ hm).elim
      · obtain rfl := listUnique (M := M) hl ht
        exact F.single _ _ _ _ hy hz
  into := fun _ _ _ h => h.1

structure Output (S : Stage.{u}) (k r f : S.X) : Prop where
  graph : graphOn S.r f k
  into : ∀ i y, graphValue S.r f i y → S.r y r
  inj : ∀ i j y, graphValue S.r f i y → graphValue S.r f j y → i = j

def InRange (S : Stage.{u}) (f x : S.X) := ∃ i, graphValue S.r f i x

def MapsInto (S : Stage.{u}) (w f l : S.X) :=
  graphOn S.r l w ∧ ∀ t y, graphValue S.r l t y → InRange S f y

theorem readIndices (cl : CountablyClosed M.S) (ia : Inaccessible M.S k)
    (hw : M.val w = Ordinal.omega0.toZFSet) (wk : M.S.r w k)
    {f l : M.S.X} (hf : Output M.S k r f) (hl : MapsInto M.S w f l) :
    ∃ x b, (M.val x).rank < (M.val k).rank ∧ M.S.r b k ∧
      ∀ i, M.S.r i k → M.S.r b i → ReadList M.S w i f x l := by
  have get (t : Below M.S.r w) : ∃ j : Below M.S.r k, ∀ y,
      graphValue M.S.r l t.val y → graphValue M.S.r f j.val y := by
    obtain ⟨y,hy⟩ := (hl.1.1.1 _).mp t.property
    obtain ⟨j,hj⟩ := hl.2 t.val y hy
    exact ⟨⟨j,(hf.graph.1.1 _).mpr ⟨y,hj⟩⟩,fun z hz =>
      (hl.1.1.2 _ t.property).unique hy hz ▸ hj⟩
  choose v hv using get
  obtain ⟨x,hx,vx⟩ := listsOmega M.images M.inj ⟨modelWF M,modelExt M,cl⟩ hw (fun t => (v t).val)
  obtain ⟨b,hb,bd⟩ := ia.2.2.1 w wk x hx (by
    intro t y ht hy
    rw [(hx.1.2 _ ht).unique hy (vx ⟨t,ht⟩)]
    exact (v _).property)
  refine ⟨x,b,seedListBound wk ia cl v hx vx M.images M.inj,hb,fun i hi bi => ⟨hl.1,?_⟩⟩
  intro t y
  constructor
  · intro hy
    have ht := (hl.1.1.1 _).mpr ⟨_,hy⟩
    have tr := ((ordinalRealize M.S.r (fun _ => k) ()).2.1.mp ia.1).2.2.2.2
    let u : Below M.S.r w := ⟨t,ht⟩
    exact ⟨_,tr _ (v u).property _ hb _ hi ⟨bd _ _ ht (vx u),bi⟩,vx u,hv u y hy⟩
  · rintro ⟨j,_,hj,hy⟩
    have ht := (hx.1.1 _).mpr ⟨_,hj⟩
    let u : Below M.S.r w := ⟨t,ht⟩
    obtain ⟨z,hz⟩ := (hl.1.1.1 t).mp ht
    rw [(hx.1.2 _ ht).unique hj (vx u)] at hy
    exact (hf.graph.1.2 _ (v u).property).unique (hv u z hz) hy ▸ hz

structure ClosedOutput (M : Model.{u}) (k r : M.S.X) {w : M.S.X} (F : Actions M.S w)
    (f : M.S.X) extends Output M.S k r f where
  small : ∀ x, (M.val x).rank < (M.val k).rank → InRange M.S f x
  closed : ∀ m, M.S.r m w → ∀ l, MapsInto M.S w f l → ∀ y,
    F.act m l y → M.S.r y r → InRange M.S f y

theorem evaluate (h : LocalTheory M.S k) (ia : Inaccessible M.S k) (cl : CountablyClosed M.S)
    (s : Slots M.S k) (small : ∀ x, (M.val x).rank < (M.val k).rank → M.S.r x r)
    (hw : M.val w = Ordinal.omega0.toZFSet) (wk : M.S.r w k) (F : Actions M.S w) :
    ∃ f, ClosedOutput M k r F f := by
  obtain ⟨d⟩ := addresses h ia cl s
  have inc : setIncl M.S.r k r := fun x hx =>
    small x (ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr hx))
  obtain ⟨f,hf,into,inj,hit⟩ := (schedule s d F r).enumerate h ia (modelWF M) (modelExt M) inc
  have out : Output M.S k r f := ⟨hf,into,inj⟩
  refine ⟨f,out,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,_,va⟩ := d.cover x hx w wk
    obtain ⟨z,hz,vz⟩ := s.total w a wk ha
    obtain ⟨q,i,hi,_,vi⟩ := s.high z w hz wk
    exact hit i hi x ⟨small x hx,z,q,w,a,x,vi,vz,va,.inl ⟨rfl,rfl⟩⟩
  · intro m hm l hl y hy yr
    obtain ⟨x,b,hx,hb,vx⟩ := readIndices cl ia hw wk out hl
    obtain ⟨a,ha,_,va⟩ := d.cover x hx w wk
    obtain ⟨z,hz,vz⟩ := s.total m a (SeedOrdinal.transitive ia.1 _ wk _ hm) ha
    obtain ⟨q,i,hi,bi,vi⟩ := s.high z b hz hb
    exact hit i hi y ⟨yr,z,q,m,a,x,vi,vz,va,.inr ⟨hm,l,vx _ hi bi,hy⟩⟩

theorem mkPair (o : Ops S a) (x y : S.X) : ∃ p, kuratowski S.r x y p := by
  obtain ⟨u,hu⟩ := Local.pair o x x
  obtain ⟨v,hv⟩ := Local.pair o x y
  obtain ⟨p,hp⟩ := Local.pair o u v
  exact ⟨p,_,hu,_,hv,hp⟩

theorem pairBound (h : LocalTheory S a) (d : S.X) :
    ∃ b, ∀ x y z, S.r x d → S.r y d → kuratowski S.r x y z → S.r z b := by
  obtain ⟨p,hp⟩ := power h d
  obtain ⟨q,hq⟩ := power h p
  refine ⟨q,?_⟩
  rintro x y z hx hy ⟨u,hu,v,hv,hz⟩
  apply (hq z).mpr
  intro t ht
  rcases (hz _).mp ht with rfl|rfl
  · exact (hp _).mpr fun i hi => by rcases (hu i).mp hi with rfl|rfl <;> exact hx
  · exact (hp _).mpr fun i hi => by rcases (hv i).mp hi with rfl|rfl <;> assumption

theorem pairCode (h : LocalTheory M.S k) (d : M.S.X) {P : M.S.X → M.S.X → Prop}
    (dp : Def₂ M.S.r P) (bd : ∀ i y, P i y → M.S.r i d ∧ M.S.r y d) :
    ∃ g, (∀ z, M.S.r z g ↔ ∃ x y, P x y ∧ kuratowski M.S.r x y z) ∧
      ∀ x y, graphValue M.S.r g x y ↔ P x y := by
  obtain ⟨b,hb⟩ := pairBound h d
  let R := fun z => ∃ x y, P x y ∧ kuratowski M.S.r x y z
  obtain ⟨g,hg⟩ := separateD M.S (basicOfLocal h) b (R := R) (by
    unfold R
    repeat' first | apply dp | apply pairD | apply Reflection.D.and | apply Reflection.D.ex)
  have e (z) : M.S.r z g ↔ R z := (hg z).trans ⟨And.right,fun hz =>
    ⟨by obtain ⟨x,y,xy,p⟩ := hz; exact hb _ _ z (bd _ _ xy).1 (bd _ _ xy).2 p,hz⟩⟩
  refine ⟨g,e,fun x y => ?_⟩
  constructor
  · rintro ⟨z,hz,p⟩
    obtain ⟨i,j,m,q⟩ := (e z).mp hz
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique p q
    exact m
  · intro m
    obtain ⟨z,p⟩ := mkPair (opsOf (modelExt M) h) x y
    exact ⟨z,(e _).mpr ⟨_,_,m,p⟩,p⟩

/-- For each fixed formula, separate the satisfaction relation on a list
of parameters and a proposed last argument. -/
local notation "Lang" => JointFoundations.FND02.L
def translated {m : ℕ} (φ : JointFoundations.FND02.L.BoundedFormula Empty (m+1))
    (S : Stage.{u}) (r : S.X) (x : Fin m → S.X) (y : S.X) :=
  Core.truth S.r (Core.translate (Core.mem none (some none)) some φ.toFormula)
    (fun i => i.elim r (Sum.elim default (Fin.snoc x y)))

def matchesList {m : ℕ} (φ : JointFoundations.FND02.L.BoundedFormula Empty (m+1))
    (S : Stage.{u}) (r : S.X) (e : ℕ → S.X) (l y : S.X) :=
  ∃ x : Fin m → S.X, (∀ i, graphValue S.r l (e i.val) (x i)) ∧ translated φ S r x y

theorem matchesD {m : ℕ} (φ : JointFoundations.FND02.L.BoundedFormula Empty (m+1))
    (r : S.X) (e : ℕ → S.X) : Def₂ S.r (matchesList φ S r e) := by
  intro α l y
  let I := Fin 3 ⊕ Fin m
  let F : I → α ⊕ S.X := Sum.elim ![.inl l,.inl y,.inr r] (fun i => .inr (e i.val))
  let args : Option (Empty ⊕ Fin (m+1)) → I ⊕ Fin m :=
    fun i => i.elim (.inl (.inl 2)) (Sum.elim Empty.elim (Fin.snoc Sum.inr (.inl (.inl 1))))
  let q := Core.translate (Core.mem none (some none)) some φ.toFormula
  let p : Form (I ⊕ Fin m) := (Formula.iInf fun i : Fin m =>
    Core.eval (.inl (.inl 0)) (.inl (.inr i)) (.inr i)) ⊓ Formula.relabel args q
  refine ⟨I,inferInstance,Formula.iExs (Fin m) p,F,fun s => ?_⟩
  let _ := Core.interpret S.r
  unfold JointFoundations.FND02.satisfies Core.satisfies
  rw [Formula.realize_iExs]
  apply exists_congr
  intro x
  unfold p
  rw [Formula.realize_inf,Formula.realize_iInf,Formula.realize_relabel]
  refine and_congr (forall_congr' fun i => evalReal _ _ _ _ _) ?_
  have eq : Sum.elim (Sum.elim s id ∘ F) x ∘ args =
      (fun i : Option (Empty ⊕ Fin (m+1)) => i.elim r (Sum.elim default (Fin.snoc x (s y)))) := by
    funext i
    rcases i with _|(_|i)
    · rfl
    · contradiction
    · induction i using Fin.lastCases with
      | last => simp [args,F]
      | cast i => simp [args,F]
  rw [eq]
  rfl

theorem translateReal {m : ℕ} (φ : JointFoundations.FND02.L.BoundedFormula Empty (m+1))
    (r : S.X) (x : Fin m → Below S.r r) (y : Below S.r r) :
    letI := Core.interpret (fun i j : Below S.r r => S.r i.val j.val)
    translated φ S r (Subtype.val ∘ x) y.val ↔ φ.Realize default (Fin.snoc x y) := by
  let _ := Core.interpret (fun i j : Below S.r r => S.r i.val j.val)
  have h := setInterpretation S.r r φ.toFormula (Sum.elim default (Fin.snoc x y))
  have eq : Subtype.val ∘ Sum.elim (default : Empty → Below S.r r) (Fin.snoc x y) =
      Sum.elim default (Fin.snoc (Subtype.val ∘ x) y.val) := by
    rw [← Fin.comp_snoc]
    funext i
    cases i with
    | inl i => contradiction
    | inr i => rfl
  erw [eq] at h
  have t := BoundedFormula.realize_toFormula φ (Sum.elim (default : Empty → Below S.r r) (Fin.snoc x y))
  exact h.symm.trans t

abbrev Queries := Σ m, JointFoundations.FND02.L.BoundedFormula Empty (m+1)

theorem countQueries : Countable Queries := by
  have : Countable JointFoundations.FND02.L.Symbols := by infer_instance
  exact Function.Injective.countable (f := fun p : Queries =>
    (⟨p.1+1,p.2⟩ : Σ m, JointFoundations.FND02.L.BoundedFormula Empty m)) (by
      rintro ⟨m,p⟩ ⟨n,q⟩ h
      cases h
      rfl)

/-- The trace in the model of one externally fixed Skolem operation. -/
theorem witnessGraph (h : LocalTheory M.S k) (r : M.S.X)
    {P : M.S.X → M.S.X → Prop} (d : Def₂ M.S.r P) :
    ∃ g, (∀ x y z, graphValue M.S.r g x y → graphValue M.S.r g x z → y = z) ∧
      ∀ x, M.S.r x r → (∃ y, M.S.r y r ∧ P x y) →
      ∃ y, graphValue M.S.r g x y ∧ M.S.r y r ∧ P x y := by
  let o := opsOf (modelExt M) h
  obtain ⟨p,hp⟩ := pick o h r
  let fiber := fun x b => ∀ y, M.S.r y b ↔ M.S.r y r ∧ P x y
  let rule := fun x y => M.S.r x r ∧ M.S.r y r ∧ P x y ∧
    ∃ b, fiber x b ∧ graphValue M.S.r p b y
  have dr : Def₂ M.S.r rule := by
    intro α x y
    unfold rule fiber
    repeat' first | apply memC | apply graphC | apply d | apply Reflection.D.mem | apply iffD | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.all
  obtain ⟨g,_,v⟩ := pairCode h r dr (fun _ _ m => ⟨m.1,m.2.1⟩)
  refine ⟨g,?_,?_⟩
  · intro x y z hy hz
    obtain ⟨_,yr,py,b,hb,vy⟩ := (v _ _).mp hy
    obtain ⟨_,_,_,c,hc,vz⟩ := (v _ _).mp hz
    obtain rfl := modelExt M b c (fun i => (hb i).trans (hc i).symm)
    exact (hp _ (fun i hi => ((hb i).mp hi).1) ⟨_,(hb y).mpr ⟨yr,py⟩⟩).1.unique vy vz
  · rintro x xr ⟨y,yr,py⟩
    obtain ⟨b,hb⟩ := cut o r (R := P x) ((d true false).sub (fun i => if i then .inr x else .inl ()))
    obtain ⟨⟨z,hz,_⟩,into⟩ := hp b (fun i hi => ((hb i).mp hi).1) ⟨_,(hb y).mpr ⟨yr,py⟩⟩
    obtain ⟨zr,pz⟩ := (hb z).mp (into _ hz)
    exact ⟨z,(v x z).mpr ⟨xr,zr,pz,b,hb,hz⟩,zr,pz⟩


abbrev Tasks := Fin 4 ⊕ Queries

def criterion (S : Stage.{u}) (r k g e : S.X) (num : ℕ → S.X) :
    Tasks → S.X → S.X → Prop
  | .inl i => ![fun x y => y = x,fun _ y => y = k,fun _ y => y = g,fun _ y => y = e] i
  | .inr ⟨_,φ⟩ => matchesList φ S r num

theorem criterionDef (r k g e : S.X) (num : ℕ → S.X)
    (t : Tasks) : Def₂ S.r (criterion S r k g e num t) := by
  rcases t with i|⟨m,φ⟩
  · intro α x y
    fin_cases i
    · exact eqD S.r y x
    · exact eqC (S := S) S.r y k
    · exact eqC (S := S) S.r y g
    · exact eqC (S := S) S.r y e
  · exact matchesD φ r num

def Services (S : Stage.{u}) (r k g e w : S.X) (num : ℕ → S.X) (F : Actions S w) :=
  ∀ t l, S.r l r → (∃ y, S.r y r ∧ criterion S r k g e num t l y) →
    ∃ m y, S.r m w ∧ F.act m l y ∧ S.r y r ∧ criterion S r k g e num t l y

theorem actions (h : LocalTheory M.S k) (cl : CountablyClosed M.S)
    (hw : M.val w = Ordinal.omega0.toZFSet) (g e r : M.S.X) :
    ∃ (num : ℕ → M.S.X) (F : Actions M.S w),
      (∀ i, M.val (num i) = (i : Ordinal.{u}).toZFSet) ∧ Services M.S r k g e w num F := by
  obtain ⟨least,num,ran,_,_,eq⟩ := standardOmega M.images M.inj hw (modelExt M)
  have : Countable Queries := countQueries
  have : Nonempty Tasks := ⟨.inl 0⟩
  obtain ⟨task,all⟩ := exists_surjective_nat Tasks
  choose code uniq hits using fun n => witnessGraph h r (criterionDef r k g e num (task n))
  have get (i : Below M.S.r w) := (ran _).mp i.property
  choose idx hidx using get
  obtain ⟨G,hG,v⟩ := listsOmega M.images M.inj ⟨modelWF M,modelExt M,cl⟩ hw (code ∘ idx)
  let act := fun m x y => ∃ p, graphValue M.S.r G m p ∧ graphValue M.S.r p x y
  have single (m x y z) (hy : act m x y) (hz : act m x z) : y = z := by
    obtain ⟨p,hp,py⟩ := hy
    obtain ⟨q,hq,qz⟩ := hz
    have hm := (hG.1.1 m).mpr ⟨p,hp⟩
    obtain rfl := (hG.1.2 m hm).unique hp hq
    have ep : p = code (idx ⟨m,hm⟩) := (hG.1.2 m hm).unique hp (v ⟨m,hm⟩)
    rw [ep] at py qz
    exact uniq _ _ _ _ py qz
  have da : Def₃ M.S act := by
    intro α m x y
    unfold act
    repeat' first | apply graphC | apply graphD | apply Reflection.D.and | apply Reflection.D.ex
  refine ⟨num,⟨act,da,single⟩,eq,?_⟩
  intro t l hl ex
  obtain ⟨n,rfl⟩ := all t
  obtain ⟨y,vy,yr,py⟩ := hits n l hl ex
  let i : Below M.S.r w := ⟨num n,(ran _).mpr ⟨n,rfl⟩⟩
  have ei : n = idx i := by
    have q : M.val (num n) = M.val (num (idx i)) := congrArg M.val (hidx i)
    rw [eq,eq,Ordinal.toZFSet_injective.eq_iff] at q
    exact_mod_cast q
  exact ⟨i.val,y,i.property,⟨_,v i,show graphValue M.S.r (code (idx i)) l y by rw [← ei];exact vy⟩,yr,py⟩

theorem regularSucc (reg : Regular M.S k) (cl : CountablyClosed M.S)
    {α : Ordinal.{u}} (lt : α < (M.val k).rank) : Order.succ α < (M.val k).rank := by
  obtain ⟨w,hw,wk⟩ := reg.2.1
  obtain ⟨z,hz,le⟩ := ZFSet.lt_rank_iff.mp lt
  obtain ⟨x,hx,rfl⟩ := (M.images _ _).mp hz
  obtain ⟨g,hg,v⟩ := listsOmega M.images M.inj ⟨modelWF M,modelExt M,cl⟩
    (omegaValue M cl w hw) (fun _ => x)
  obtain ⟨b,hb,bd⟩ := reg.2.2 w wk g hg (by
    intro i y hi hy
    rwa [(hg.1.2 _ hi).unique hy (v ⟨i,hi⟩)])
  obtain ⟨i,hi,_⟩ := hw.1.1
  have xb := bd i x hi (v ⟨i,hi⟩)
  exact (Order.succ_le_of_lt (le.trans_lt
    (ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr xb)))).trans_lt
      (ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr hb))

theorem regularLists (reg : Regular M.S k) (cl : CountablyClosed M.S)
    (h : LocalTheory M.S k) (wk : M.S.r w k) {l : M.S.X}
    (hl : graphOn M.S.r l w)
    (low : ∀ t y, graphValue M.S.r l t y → (M.val y).rank < (M.val k).rank) :
    (M.val l).rank < (M.val k).rank := by
  let o := opsOf (modelExt M) h
  have ok : IsOrdinal M.S.r k := ((ordinalRealize M.S.r (fun _ => k) ()).2.1).mpr reg.1.1
  obtain ⟨V,hV⟩ := hierarchy o h (modelWF M) ok
  let P := fun t i => ∃ x y, graphValue M.S.r l t x ∧ graphValue M.S.r V i y ∧ M.S.r x y
  have dp : Def₂ M.S.r P := by
    intro α t i
    unfold P
    repeat' first | apply graphC | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.ex
  obtain ⟨g,hg,v⟩ := selectOn o (reg.1.1.1 w wk) dp (by
    intro t ht
    obtain ⟨x,hx⟩ := (hl.1.1 _).mp ht
    obtain ⟨z,hz,le⟩ := ZFSet.lt_rank_iff.mp (regularSucc reg cl (low t x hx))
    obtain ⟨i,hi,rfl⟩ := (M.images _ _).mp hz
    obtain ⟨y,hy⟩ := (hV.1.1.1 _).mp hi
    exact ⟨i,x,y,hx,hy,(levelRank (modelWF M) ok hV M.images M.inj i y hy x).mpr
      ((Order.lt_succ _).trans_le le)⟩)
  obtain ⟨b,hb,bd⟩ := reg.2.2 w wk g hg (by
    intro t i _ hi
    obtain ⟨_,_,_,hy,_⟩ := v _ _ hi
    exact (hV.1.1.1 i).mpr ⟨_,hy⟩)
  let β := max (M.val w).rank (M.val b).rank
  have lt : β < (M.val k).rank := max_lt
    (ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr wk))
    (ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr hb))
  apply lt_of_le_of_lt _ (regularSucc reg cl (regularSucc reg cl lt))
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨p,hp,rfl⟩ := (M.images l z).mp hz
  obtain ⟨t,ht,x,q⟩ := hl.2 _ hp
  obtain ⟨i,hi⟩ := (hg.1.1 _).mp ht
  obtain ⟨x',y,hx',hy,m⟩ := v _ _ hi
  obtain rfl := (hl.1.2 _ ht).unique hx' (show graphValue M.S.r l t x from ⟨_,hp,q⟩)
  have tl : (M.val t).rank < β := (ZFSet.rank_lt_of_mem
    ((memCollapse M.images M.inj).mpr ht)).trans_le (le_max_left _ _)
  have xl : (M.val x').rank < β :=
    ((levelRank (modelWF M) ok hV M.images M.inj i y hy x').mp m).trans
      ((ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr (bd _ _ ht hi))).trans_le
        (le_max_right _ _))
  rw [(pairCollapse M.images M.inj).mp q]
  simp only [ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,max_lt_iff]
  have tl' := Order.succ_le_of_lt tl
  have xl' := Order.succ_le_of_lt xl
  exact ⟨(Order.succ_le_succ tl').trans_lt (Order.lt_succ _),
    (Order.succ_le_succ (max_le tl' xl')).trans_lt (Order.lt_succ _)⟩

structure Evaluation (M : Model.{u}) (k r g e : M.S.X) where
  w : M.S.X
  num : ℕ → M.S.X
  F : Actions M.S w
  f : M.S.X
  cl : CountablyClosed M.S
  omega : M.val w = Ordinal.omega0.toZFSet
  wk : M.S.r w k
  natural : ∀ i, M.val (num i) = (i : Ordinal.{u}).toZFSet
  out : ClosedOutput M k r F f
  ops : Services M.S r k g e w num F
  lists : ∀ l, MapsInto M.S w f l → M.S.r l r

namespace Evaluation
variable {g e : M.S.X} (A : Evaluation M k r g e)

theorem omegaHit : InRange M.S A.f A.w :=
  A.out.small _ (ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr A.wk))

theorem applyTask (t : Tasks) {l : M.S.X} (hl : MapsInto M.S A.w A.f l)
    (ex : ∃ y, M.S.r y r ∧ criterion M.S r k g e A.num t l y) :
    ∃ y, InRange M.S A.f y ∧ M.S.r y r ∧ criterion M.S r k g e A.num t l y := by
  obtain ⟨m,y,hm,op,yr,c⟩ := A.ops t l (A.lists l hl) ex
  exact ⟨y,A.out.closed m hm l hl y op yr,yr,c⟩

theorem realizeList {m : ℕ} (x : Fin m → M.S.X) (hx : ∀ i, InRange M.S A.f (x i)) :
    ∃ l, MapsInto M.S A.w A.f l ∧ ∀ i, graphValue M.S.r l (A.num i.val) (x i) := by
  have hn : ∀ t : Below M.S.r A.w, ∃ i, A.num i = t.val := by
    intro t
    have h := (memCollapse M.images M.inj).mpr t.property
    rw [A.omega,Ordinal.mem_toZFSet_iff] at h
    obtain ⟨α,hα,eq⟩ := h
    obtain ⟨i,rfl⟩ := Ordinal.lt_omega0.mp hα
    exact ⟨i,M.inj ((A.natural i).trans eq)⟩
  choose idx hi using hn
  let v (t : Below M.S.r A.w) := if h : idx t < m then x ⟨idx t,h⟩ else A.w
  obtain ⟨l,hl,vl⟩ := listsOmega M.images M.inj ⟨modelWF M,modelExt M,A.cl⟩ A.omega v
  refine ⟨l,⟨hl,?_⟩,?_⟩
  · intro t y hy
    have ht := (hl.1.1 t).mpr ⟨_,hy⟩
    rw [(hl.1.2 _ ht).unique hy (vl ⟨t,ht⟩)]
    unfold v
    split
    · exact hx _
    · exact A.omegaHit
  · intro i
    let t : Below M.S.r A.w := ⟨A.num i.val,by
      rw [← memCollapse M.images M.inj,A.omega,A.natural,Ordinal.toZFSet_mem_toZFSet_iff]
      exact Ordinal.natCast_lt_omega0 _⟩
    have eq : idx t = i.val := by
      have h : M.val (A.num (idx t)) = M.val (A.num i.val) := congrArg M.val (hi t)
      rw [A.natural,A.natural,Ordinal.toZFSet_injective.eq_iff] at h
      exact_mod_cast h
    have z := vl t
    have vt : v t = x i := by simp [v,eq]
    rw [vt] at z
    exact z

theorem parameters (kr : M.S.r k r) (gr : M.S.r g r) (er : M.S.r e r) :
    InRange M.S A.f k ∧ InRange M.S A.f g ∧ InRange M.S A.f e := by
  obtain ⟨l,hl,_⟩ := A.realizeList (m := 0) Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨x,hx,_,ex⟩ := A.applyTask (.inl 1) hl ⟨k,kr,rfl⟩
  obtain ⟨y,hy,_,ey⟩ := A.applyTask (.inl 2) hl ⟨g,gr,rfl⟩
  obtain ⟨z,hz,_,ez⟩ := A.applyTask (.inl 3) hl ⟨e,er,rfl⟩
  change x = k at ex
  change y = g at ey
  change z = e at ez
  exact ⟨ex ▸ hx,ey ▸ hy,ez ▸ hz⟩

theorem listClosed {b : M.S.X} (hb : ∀ y, M.S.r y b ↔ InRange M.S A.f y) :
    InternalLists M b := by
  intro w hw l hl v
  have least := (standardOmega M.images M.inj A.omega (modelExt M)).1
  have we := modelExt M w A.w (fun i => ⟨hw.2 _ least.1 i,least.2 _ hw.1 i⟩)
  subst w
  have m : MapsInto M.S A.w A.f l := ⟨hl,fun t y hy => (hb y).mp (v t y hy)⟩
  obtain ⟨y,hy,_,ey⟩ := A.applyTask (.inl 0) m ⟨l,A.lists _ m,rfl⟩
  change y = l at ey
  exact (hb l).mpr (ey ▸ hy)

open FirstOrder in
theorem elementary {U : Stage.{u}} {j : U.X → Below M.S.r r}
    (inj : Function.Injective j) (edge : ∀ x y, U.r x y ↔ M.S.r (j x).val (j y).val)
    (range : ∀ y, InRange M.S A.f y ↔ ∃ i, (j i).val = y) [Nonempty (Below M.S.r r)] :
    SetTheory.elementary U.r (fun i l : Below M.S.r r => M.S.r i.val l.val) j := by
  let _ := Core.interpret U.r
  let _ := Core.interpret (fun i l : Below M.S.r r => M.S.r i.val l.val)
  let emb : U.X ↪[Lang] Below M.S.r r :=
    ⟨⟨j,inj⟩,(by intro m c; cases c),by intro m c x; cases c; exact (edge _ _).symm⟩
  intro n q v
  apply Iff.symm
  refine emb.isElementary_of_exists ?_ q v
  intro m φ x a ha
  obtain ⟨l,hl,v⟩ := A.realizeList (Subtype.val ∘ (j ∘ x)) (fun i => (range _).mpr ⟨_,rfl⟩)
  have h := (translateReal (S := M.S) φ r (j ∘ x) a).mpr ha
  obtain ⟨y,hy,_,py⟩ := A.applyTask (.inr ⟨m,φ⟩) hl ⟨a.val,a.property,_,v,h⟩
  change matchesList φ M.S r A.num l y at py
  obtain ⟨u,vu,tu⟩ := py
  have eq : u = Subtype.val ∘ (j ∘ x) := by
    funext i
    exact (hl.1.1.2 _ ((hl.1.1.1 _).mpr ⟨_,v i⟩)).unique (vu i) (v i)
  subst u
  obtain ⟨b,rfl⟩ := (range y).mp hy
  exact ⟨b,(translateReal (S := M.S) φ r (j ∘ x) (j b)).mp tu⟩
end Evaluation

theorem evaluationFor (C : Copy H) {k r : C.S.S.X}
    (hk : C.S.val k = H.φ) (ia : Inaccessible C.S.S k) (hr : C.S.val r = C.R.set)
    (g e : C.S.S.X) : Nonempty (Evaluation C.S k r g e) := by
  have h := atCut C hk
  have hδ := localTransfer (T := (D.U n).S) (S := C.S.S) (a := C.k (D.d n))
    C.elem (D.target n) (modelExt C.S) (fun _ => id)
  have low (x : C.S.S.X) : C.S.S.r x r ↔ (C.S.val x).rank < (C.S.val (C.k (D.d n))).rank := by
    rw [← memCollapse C.S.images C.S.inj,hr,C.cut,and_iff_right (show C.S.val x ∈ C.S.set from ZFSet.mem_range_self x)]
  have small (x) (hx : (C.S.val x).rank < (C.S.val k).rank) : C.S.S.r x r :=
    (low x).mpr (hx.trans (ZFSet.rank_lt_of_mem (hk.symm ▸ C.above)))
  obtain ⟨w,hw,wk⟩ := ia.2.1
  have omega := omegaValue C.S C.closed w hw
  obtain ⟨num,F,hn,serv⟩ := actions h C.closed omega g e r
  obtain ⟨s⟩ := slots C hk ia
  obtain ⟨f,hf⟩ := evaluate h ia C.closed s small omega wk F
  refine ⟨⟨w,num,F,f,C.closed,omega,wk,hn,hf,serv,?_⟩⟩
  intro l hl
  have kd := (memCollapse C.S.images C.S.inj).mp (show C.S.val k ∈ C.S.val (C.k (D.d n)) by
    rw [hk]; exact C.above)
  apply (low l).mpr
  apply regularLists C.regular C.closed hδ (C.regular.1.1.1 k kd w wk) hl.1
  intro t y hy
  obtain ⟨i,hi⟩ := hl.2 _ _ hy
  exact (low _).mp (hf.into _ _ hi)

/-- Reindex one small presentation of a set by the members of its code. -/
theorem reindex {X : Type u} {v : X → ZFSet.{u}} (inj : Function.Injective v)
    (a : M.S.X) (ha : M.val a = ZFSet.range v) :
    ∃ i : X ≃ Below M.S.r a, ∀ x, M.val (i x).val = v x := by
  have ex (x : X) : ∃ y : Below M.S.r a, M.val y.val = v x := by
    obtain ⟨y,hy,e⟩ := (M.images _ _).mp (show v x ∈ M.val a by rw [ha]; exact ZFSet.mem_range_self x)
    exact ⟨⟨y,hy⟩,e⟩
  choose j hj using ex
  have bij : Function.Bijective j := by
    constructor
    · intro x y h
      apply inj
      rw [← hj,← hj,h]
    · intro y
      have m := (memCollapse M.images M.inj).mpr y.property
      rw [ha] at m
      obtain ⟨x,hx⟩ := ZFSet.mem_range.mp m
      exact ⟨x,Subtype.ext (M.inj ((hj x).trans hx))⟩
  exact ⟨Equiv.ofBijective j bij,hj⟩

theorem indices (C : Copy H) {k : C.S.S.X} (hk : C.S.val k = H.φ) :
    ∃ i : Index H ≃ Below C.S.S.r k, ∀ x, C.S.val (i x).val = (H.P n).val x.val := by
  apply reindex (M := C.S) (v := fun x : Index H => (H.P n).val x.val)
    (fun _ _ h => Subtype.ext ((H.P n).inj h))
  rw [hk]
  ext z
  rw [Prefix.φ,(H.P n).images,ZFSet.mem_range]
  exact ⟨fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩,fun ⟨x,e⟩ => ⟨_,x.property,e⟩⟩

open FirstOrder in
theorem elementOfEquiv {U V : Stage.{u}} (i : U.X ≃ V.X)
    (edge : ∀ x y, U.r x y ↔ V.r (i x) (i y)) : SetTheory.elementary U.r V.r i := by
  let _ := Core.interpret U.r
  let _ := Core.interpret V.r
  let f : U.X ≃[Lang] V.X :=
    ⟨i,(by intro m c; cases c),by intro m c x; cases c; exact (edge _ _).symm⟩
  intro m q v
  exact (f.toElementaryEmbedding.map_formula q v).symm

theorem inverseCode {X : Type u} (h : LocalTheory M.S k) {f : M.S.X}
    (out : Output M.S k r f) (inc : setIncl M.S.r k r)
    (i : X ≃ Below M.S.r k) (y : X → M.S.X)
    (v : ∀ x, graphValue M.S.r f (i x).val (y x)) :
    graph (M.val ∘ y) (fun x => M.val (i x).val) ∈ M.set := by
  obtain ⟨g,hg,_⟩ := pairCode h r (P := fun z t => graphValue M.S.r f t z)
    (fun a b => graphC _ f b a)
    (fun z t ht => ⟨out.into t z ht,inc t ((out.graph.1.1 t).mpr ⟨_,ht⟩)⟩)
  apply ZFSet.mem_range.mpr
  refine ⟨g,?_⟩
  ext p
  rw [M.images,graph,ZFSet.mem_range]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨z,t,ht,pair⟩ := (hg _).mp hq
    have tk := (out.graph.1.1 _).mpr ⟨_,ht⟩
    obtain ⟨x,hx⟩ := i.surjective ⟨t,tk⟩
    have eq : (i x).val = t := congrArg Subtype.val hx
    have vy := v x
    rw [eq] at vy
    refine ⟨x,?_⟩
    rw [(pairCollapse M.images M.inj).mp pair,(out.graph.1.2 _ tk).unique ht vy,eq]
    rfl
  · rintro ⟨x,rfl⟩
    obtain ⟨q,hq⟩ := mkPair (opsOf (modelExt M) h) (y x) (i x).val
    exact ⟨q,(hg q).mpr ⟨_,_,v x,hq⟩,(pairCollapse M.images M.inj).mp hq⟩

theorem build (C : Copy H) : Nonempty (InternalHull C) := by
  obtain ⟨k,hk,ia⟩ := C.inaccessible
  obtain ⟨r,hr⟩ := ZFSet.mem_range.mp C.inside
  obtain ⟨i,hi⟩ := indices C hk
  obtain ⟨j,hj⟩ := reindex (M := C.S) C.R.inj r hr
  have edge (x y) : C.R.S.r x y ↔ C.S.S.r (j x).val (j y).val := by
    rw [← memCollapse C.S.images C.S.inj,hj,hj,memCollapse C.R.images C.R.inj]
  obtain ⟨g,w,e,hg,hw,he,enum⟩ := C.counted
  obtain ⟨A⟩ := evaluationFor C hk ia hr (j g).val (j e).val
  have kr : C.S.S.r k r := by
    rw [← memCollapse C.S.images C.S.inj,hr,C.cut]
    exact ⟨ZFSet.mem_range_self _,ZFSet.rank_lt_of_mem (by rw [hk];exact C.above)⟩
  have inc : setIncl C.S.S.r k r := by
    intro x hx
    rw [← memCollapse C.S.images C.S.inj,hr]
    exact transitiveModel C.R (C.S.val k) (by rw [← hr,memCollapse C.S.images C.S.inj]; exact kr)
      ((memCollapse C.S.images C.S.inj).mpr hx)
  have get (x : Index H) := (A.out.graph.1.1 _).mp (i x).property
  choose y vy using get
  let t (x : Index H) : Below C.S.S.r r := ⟨y x,A.out.into _ _ (vy x)⟩
  let u := j.symm ∘ t
  have jt (x) : j (u x) = t x := j.apply_symm_apply _
  have val (x) : C.R.val (u x) = C.S.val (y x) := by rw [← hj,jt]
  have inj : Function.Injective t := by
    intro x z eq
    have l : y x = y z := congrArg Subtype.val eq
    exact i.injective (Subtype.ext (A.out.inj _ _ _ (vy x) (l.symm ▸ vy z)))
  have range (z) : InRange C.S.S A.f z ↔ ∃ x, (t x).val = z := by
    constructor
    · rintro ⟨l,vl⟩
      have m := (A.out.graph.1.1 _).mpr ⟨_,vl⟩
      obtain ⟨x,hx⟩ := i.surjective ⟨l,m⟩
      have eq : (i x).val = l := congrArg Subtype.val hx
      have v := vy x
      rw [eq] at v
      exact ⟨x,(A.out.graph.1.2 _ m).unique v vl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,vy x⟩
  have ne : Nonempty (Index H) := ⟨i.symm ⟨A.w,A.wk⟩⟩
  have nr : Nonempty (Below C.S.S.r r) := ⟨j g⟩
  let U : Stage.{u} := ⟨Index H,ne,fun x z => C.R.S.r (u x) (u z)⟩
  let V : Stage.{u} := ⟨Below C.S.S.r r,nr,fun x z => C.S.S.r x.val z.val⟩
  have elem : SetTheory.elementary U.r C.R.S.r u := by
    have et (x z) : U.r x z ↔ C.S.S.r (t x).val (t z).val := by
      rw [← jt,← jt,← edge]
    intro m q v
    refine (A.elementary (U := U) (j := t) inj et range q v).trans ?_
    have ev := elementOfEquiv (U := C.R.S) (V := V) j edge q (u ∘ v)
    rw [← Function.comp_assoc,show j ∘ u = t from funext jt] at ev
    exact ev.symm
  have h := atCut C hk
  obtain ⟨b,hb⟩ := cut (opsOf (modelExt C.S) h) r (R := InRange C.S.S A.f)
    (by unfold InRange;apply Reflection.D.ex;apply graphC)
  have hit (z) : C.S.S.r z b ↔ InRange C.S.S A.f z :=
    (hb z).trans ⟨And.right,fun l => ⟨by obtain ⟨_,v⟩ := l; exact A.out.into _ _ v,l⟩⟩
  obtain ⟨pk,pg,pe⟩ := A.parameters kr (j g).property (j e).property
  refine ⟨⟨u,j.symm.injective.comp inj,ne,elem,b,?_,?_,?_,?_,A.listClosed hit⟩⟩
  · ext z
    rw [C.S.images,ZFSet.mem_range]
    constructor
    · rintro ⟨l,hl,rfl⟩
      obtain ⟨x,rfl⟩ := (range _).mp ((hit _).mp hl)
      exact ⟨x,val x⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,(hit _).mpr ⟨_,vy x⟩,(val x).symm⟩
  · have code := inverseCode h A.out.toOutput inc i y vy
    rw [show C.R.val ∘ u = C.S.val ∘ y from funext val,
      show (fun x : Index H => (H.P n).val x.val) = (fun x => C.S.val (i x).val)
        from (funext hi).symm]
    exact code
  · intro z hz l
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    rw [memCollapse C.S.images C.S.inj,hit]
    rw [← hk] at l
    exact l.elim (A.out.small x) (fun eq => C.S.inj eq ▸ pk)
  · obtain ⟨x,hx⟩ := (range _).mp pg
    obtain ⟨z,hz⟩ := (range _).mp pe
    have ux : u x = g := j.injective ((jt x).trans (Subtype.ext hx))
    have uz : u z = e := j.injective ((jt z).trans (Subtype.ext hz))
    exact ⟨x,w,z,by rw [ux]; exact hg,hw,by rw [uz]; exact he,by rw [ux,uz]; exact enum⟩
end Construction

theorem extend_conditional : DescentCopy.expected.{u} → expected.{u} := by
  intro copy t nice mark z wf sm a act T h B lift m G
  obtain ⟨W⟩ := copy t nice mark z wf sm a act T h B lift m G
  obtain ⟨B'⟩ := Construction.build W
  obtain ⟨A⟩ := B'.family
  obtain ⟨L⟩ := A.reduce (parentBound t m)
  exact ⟨W,L,extendReduced L (increasing nice act T h B lift)⟩

end
end PC2D1.FND06.DescentHull

universe v8_closure_ed2bfe412f0badfa_u0
theorem _root_.«PC2D1».«FND06».«DescentHull».«extend» : _root_.«PC2D1».«FND06».«DescentHull».«expected».{v8_closure_ed2bfe412f0badfa_u0} :=
  @_root_.«PC2D1».«FND06».«DescentHull».«extend_conditional».{v8_closure_ed2bfe412f0badfa_u0} (@_root_.«PC2D1».«FND06».«DescentCopy».«construct».{v8_closure_ed2bfe412f0badfa_u0})
