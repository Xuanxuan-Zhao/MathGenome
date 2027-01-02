import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyMissingElementary
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyMissingSegment
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentDiagram
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentCopy
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
import Batteries.Tactic.OpenPrivate

/-!
# Copying one step in the proof of FND06-D01-09b2

`copiedStep` constructs the extender and the transitive target. The two
missing-subset results apply first in the rank segment, then along the
elementary maps through the hull and into the new supplier.

`segmentCalculation` and `collapsedCalculation` provide a set graph for the
small collapse. This graph lets `throughOfSteps` compare the copy maps even
at the support. The last step, `assembleCopy`, restricts the map, counts its
graph inside the cut and transfers inaccessibility by testing the seeds.
-/

open JointFoundations.FND02
namespace PC2D1.FND06.DescentCopy
open Iteration FiniteClosure DescentDiagram PreExtender
universe u
noncomputable section

open private targetColumns extractColumn from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure

/-- A column of the extender image is the entire trace on the seeds.
This direction uses no minimality assumption on the support. -/
theorem subsetsOfActive (N Q S : Model.{u}) (A : Active N.S Q.S S.S)
    (h : LocalTheory N.S A.B.support) :
    ∀ z, z ∈ S.set → z ⊆ N.val A.B.support → z ∈ N.set := by
  intro z hz sub
  obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp hz
  obtain ⟨s,H,out,_⟩ := targetColumns A
  have eq := seedCollapse A s H N.wf N.images S.images
  obtain ⟨X,b,col⟩ := out y
  obtain ⟨x,bound,test⟩ := extractColumn A h X b
  have key (a : A.B.Lg) : N.val a.val ∈ S.val y ↔ N.S.r a.val x := by
    rw [← eq,memCollapse S.images S.inj,col,test]
  apply ZFSet.mem_range.mpr
  refine ⟨x,?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨i,hi,rfl⟩ := (N.images _ _).mp hw
    exact (key ⟨i,by rw [A.supply]; exact bound _ hi⟩).mpr hi
  · intro hw
    obtain ⟨i,hi,rfl⟩ := (N.images _ _).mp (sub hw)
    exact (memCollapse N.images N.inj).mpr ((key ⟨i,by rw [A.supply]; exact hi⟩).mp hw)

theorem activeProperties (N Q S : Model.{u}) (A : Active N.S Q.S S.S)
    (nice : A.Nice) (cn : CountablyClosed N.S) (cq : CountablyClosed Q.S)
    (hn : LocalTheory N.S A.B.support) (hq : LocalTheory Q.S A.B.cut)
    (margin : ∀ z : ZFSet.{u}, z.rank < (N.val A.B.κ).rank + Ordinal.omega0 →
      (z ∈ N.set ↔ z ∈ Q.set)) :
    WellFounded S.S.r ∧ CountablyClosed S.S ∧ SameBelow N S (N.val A.B.support) ∧
      ∀ z, z ∈ S.set → z ⊆ N.val A.B.support → z ∈ N.set := by
  have shared : Common N.S Q.S A.B.κ Ordinal.omega0 := by
    intro c d hc hd
    have uc := Mostowski.restriction N.S.r N.S.r N.wf id
      (fun x b => by simp) N.val c N.images hc
    have ud := Mostowski.restriction Q.S.r Q.S.r Q.wf id
      (fun x b => by simp) Q.val d Q.images hd
    have ec : c = N.val := funext uc
    have ed : d = Q.val := funext ud
    subst c d
    simpa only [Model.set,ZFSet.mem_range] using margin
  obtain ⟨g,h,_⟩ := FiniteClosure.step A nice ⟨N.wf,N.ext,cn⟩
    ⟨Q.wf,Q.ext,cq⟩ hn hq shared
  refine ⟨g.1,g.2.2,?_,subsetsOfActive N Q S A hn⟩
  simpa only [SameBelow,Model.set,ZFSet.mem_range,add_zero] using
    h N.val S.val N.images S.images

variable {R : Model.{u}}

/-- The graph of any given map from the countable collapse is counted
inside the target as soon as that target is closed under countable lists. -/
theorem countedOfLifts {p : ℕ → ℕ} {D C : Diagram.{u} p} {h : Hull.{u}}
    (L : D.Lifts C h) (m : ℕ) {a w : R.S.X} (loc : LocalTheory R.S a)
    (cl : CountablyClosed R.S) (hw : Core.Omega.leastInductive R.S.r w)
    (σ : (C.B m).S.X → R.S.X) : Counted (C.B m) R σ := by
  have := (DescentDiagram.restriction (L m).1).1
  have pair := (pairingSemantics R.S.r).mp (loc.1 _ (.inl (by simp)))
  have ex (i : (C.B m).S.X) : ∃ z, R.val z = ZFSet.pair ((C.B m).val i) (R.val (σ i)) := by
    obtain ⟨x,hx⟩ := containsSmallModel loc cl hw (C.B m) i
    obtain ⟨b,hb⟩ := pair x x
    obtain ⟨c,hc⟩ := pair x (σ i)
    obtain ⟨z,hz⟩ := pair b c
    rw [← hx]
    exact ⟨z,(pairCollapse R.images R.inj).mp ⟨b,hb,c,hc,hz⟩⟩
  choose f hf using ex
  obtain ⟨g,e,eg,rest⟩ := countableRange loc cl hw f
  exact ⟨g,w,e,eg.trans (congrArg ZFSet.range (funext hf)),hw,rest⟩

open private scheme schemeReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
open FirstOrder.Language

private def allInstances {n : ℕ} (p : BinaryForm (Fin n)) : Form Unit :=
  (Formula.relabel (fun i : Option (Fin n) => i.elim (Sum.inl ()) Sum.inr)
    (scheme p)).iAlls (Fin n)

private theorem allInstancesReal (S : Stage.{u}) {n : ℕ} (p : BinaryForm (Fin n)) (a : S.X) :
    Core.truth S.r (allInstances p) (fun _ => a) ↔
      ∀ v, SetTheory.collectsAt S.r p v a ∧ SetTheory.choosesAt S.r p v a := by
  let _ := Core.interpret S.r
  unfold Core.truth allInstances
  rw [Formula.realize_iAlls]
  apply forall_congr'
  intro v
  rw [Formula.realize_relabel]
  have e : (fun j => Sum.elim (fun _ : Unit => a) v j) ∘
      (fun i : Option (Fin n) => i.elim (Sum.inl ()) Sum.inr) =
      fun i : Option (Fin n) => i.elim a v := by funext i; cases i <;> rfl
  rw [e]
  exact schemeReal S.r p v a

/-- Quantify over all parameters before transferring to the larger model. -/
theorem moveLocal {M N : Stage.{u}} {σ : M.X → N.X} (el : SetTheory.elementary M.r N.r σ)
    {a : M.X} (h : LocalTheory M a) : LocalTheory N (σ a) := by
  constructor
  · intro p hp
    have e := (ChangeBase.elementaryFinite el p default).mp (h.1 p hp)
    rwa [Subsingleton.elim (σ ∘ (default : Empty → M.X)) (default : Empty → N.X)] at e
  · intro n p
    exact (allInstancesReal N p (σ a)).mp ((ChangeBase.elementaryFinite el _ _).mp
      ((allInstancesReal M p a).mpr (h.2 n p)))

open ExtenderTruth ChangeBase
variable {M Q U N P V : Stage.{u}}

theorem activeGraph (A : Active M Q U) : Graph A.F A.E.graph := by
  constructor
  · intro X
    let Y : (supplier A.B).Input := ⟨X.val,(A.agree _).mp X.property⟩
    rw [A.uses X Y rfl]
    exact A.E.codes.1 Y
  · intro z hz
    obtain ⟨Y,a,d,ha,hd,hp⟩ := A.E.codes.2 z hz
    let X : A.B.Input := ⟨Y.val,(A.agree _).mpr Y.property⟩
    refine ⟨X,a,d,ha,?_,hp⟩
    rw [A.uses X Y rfl]
    exact hd

/-- Copy directly between the chosen transitive presentations. -/
theorem copyMap (A : Active M Q U) (B : Active N P V)
    {π : Q.X → P.X} {σ : M.X → N.X} (sq : Square A.B B.B π σ)
    (ext : B.E.graph = σ A.E.graph) :
    ∃ k : U.X → V.X, SetTheory.elementary U.r V.r k ∧
      ∀ x b, ∃ y d, y.val = π x.val ∧ d.val = σ b.val ∧
        k (A.repr (name A.F A.rank (x,b))) = B.repr (name B.F B.rank (y,d)) := by
  let f : Fn A.B → Fn B.B := fun x => ⟨π x.val,moveFn sq x⟩
  let a : A.B.Lg → B.B.Lg := fun b => ⟨σ b.val,moveSeed sq b⟩
  have ef (x) : (f x).val = π x.val := rfl
  have ea (b) : (a b).val = σ b.val := rfl
  have g : Graph B.F (σ A.E.graph) := ext ▸ activeGraph B
  let left := A.repr ∘ name A.F A.rank
  let right := B.repr ∘ name B.F B.rank ∘ moved f a
  have surj : Function.Surjective left := by
    intro u
    obtain ⟨⟨_,x,rfl⟩,rfl⟩ := A.repr.surjective u
    exact ⟨x,rfl⟩
  choose r hr using surj
  refine ⟨right ∘ r,?_,?_⟩
  · intro n p s
    have rel := moveTruth sq A.fragment B.fragment (activeGraph A) g f a ef ea
      A.rank B.rank p (r ∘ s)
    have h : Core.truth U.r p (left ∘ r ∘ s) ↔ Core.truth V.r p (right ∘ r ∘ s) :=
      (A.iso p _).symm.trans (rel.trans (B.iso p _))
    rw [show left ∘ r ∘ s = s from funext fun i => hr (s i)] at h
    exact h
  · intro x b
    refine ⟨f x,a b,rfl,rfl,congrArg B.repr ?_⟩
    exact (moveEqual sq A.fragment B.fragment (activeGraph A) g f a ef ea
      A.rank B.rank (r (left (x,b))) (x,b)).mp (A.repr.injective (hr _))

open ChangeBase.OrdCode
open private fnReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut

private def Bounded (S : Stage) (a : S.X) :=
  ∀ d, S.r d a → ∀ f, Core.graphOn S.r f d →
    (∀ i y, S.r i d → Core.graphValue S.r f i y → S.r y a) →
    ∃ b, S.r b a ∧ ∀ i y, S.r i d → Core.graphValue S.r f i y → S.r y b

local notation "up₂" x:max => some (some x)
local notation "up₃" x:max => some (some (some x))

private def Strong (S : Stage) (a : S.X) :=
  ∀ d, S.r d a → ¬ ∃ f, Core.graphOn S.r f a ∧
    (∀ i y, S.r i a → Core.graphValue S.r f i y → ∀ z, S.r z y → S.r z d) ∧
    ∀ i j y, S.r i a → S.r j a → Core.graphValue S.r f i y →
      Core.graphValue S.r f j y → i = j

theorem prefixMargin {p : ℕ → ℕ} {C : Diagram.{u} p} {n : ℕ} (H : Prefix C n)
    (le : p n ≤ n) (mark : p n < n → C.κ n ∈ C.ρ (p n)) :
    ∀ z : ZFSet.{u}, z.rank < ((H.P n).val (H.σ n (C.a n).B.κ)).rank + Ordinal.omega0 →
      (z ∈ (H.P n).set ↔ z ∈ (H.P (p n)).set) := by
  intro z hz
  rcases le.eq_or_lt with e|lt
  · rw [e]
  obtain ⟨x,hx,ex⟩ := ((C.B (p n)).images _ _).mp (mark lt)
  have small := ZFSet.rank_lt_of_mem (mark lt)
  rw [← ex] at small
  obtain ⟨y,ey,eq⟩ := H.agree _ _ lt le_rfl x (.inl small)
  have ey' := (C.B n).inj (ey.trans ex)
  subst y
  rw [eq] at hz
  have i := (inaccessibleIff (A := C.B (p n)) (P := H.P (p n)) (H.elem _ le) _).mp (C.nice (p n))
  have m : (H.P (p n)).S.r (H.σ (p n) x) (H.σ (p n) (C.a (p n)).B.support) :=
    ((H.elem _ le) (Core.mem (0 : Fin 2) 1) ![x,(C.a (p n)).B.support]).mp hx
  have l := ZFSet.rank_lt_of_mem ((memCollapse (H.P (p n)).images (H.P (p n)).inj).mpr m)
  exact (H.same _ _ lt le_rfl z (hz.trans_le (room i (H.closed _ le)
    (H.P (p n)).images l))).symm

theorem markedCollapse {t : OmegaTree.{u}} (mark : t.Marked) {a : ∀ i, t.Act i}
    (acts : ∀ i, t.At i (a i)) (T : Truncation t a) {h : Hull.{u}}
    {C : Diagram.{u} t.parent} (L : T.D.Lifts C h) (n : ℕ) (lt : t.parent n < n) :
    C.κ n ∈ C.ρ (t.parent n) := by
  obtain ⟨i,le,_,b,hb,first,sm⟩ := mark n _ (acts n) lt
  have e : t.parent n = i := le.eq_or_lt.resolve_right fun l =>
    first _ le_rfl l _ (acts _)
  subst i
  have eb : b = a (t.parent n) := by
    obtain ⟨v,hv⟩ := hb
    obtain ⟨w,hw⟩ := acts (t.parent n)
    exact Option.some.inj (hv.symm.trans hw)
  subst b
  apply ((L n).2.2.2.1.member (L (t.parent n)).2.2.2.2.1).mpr
  rw [(T.data n).2.1,(T.data (t.parent n)).2.2.1]
  have o : IsOrdinal (t.M n).r (a n).B.κ := by
    rw [← (a n).supply]; exact (a n).B.small.ord
  have q : IsOrdinal (t.M (t.parent n)).r (a (t.parent n)).B.support := by
    rw [← (a (t.parent n)).supply]; exact (a (t.parent n)).B.large.ord
  exact ((ordinalCollapse o (T.images n)).rank_lt_iff_mem
    (ordinalCollapse q (T.images _))).mp (rankSmaller o sm (T.images _) (T.images _))

theorem sharedCritical {t : OmegaTree.{u}} (mark : t.Marked) {a : ∀ i, t.Act i}
    (acts : ∀ i, t.At i (a i)) (T : Truncation t a) {h : Hull.{u}}
    {C : Diagram.{u} t.parent} (L : T.D.Lifts C h) {n : ℕ} (H : Prefix C n) :
    ∀ z : ZFSet.{u}, z.rank < ((H.P n).val (H.σ n (C.a n).B.κ)).rank + Ordinal.omega0 →
      (z ∈ (H.P n).set ↔ z ∈ (H.P (t.parent n)).set) :=
  prefixMargin H (PadCompression.bound (t.step n trivial)) (markedCollapse mark acts T L n)

/-- Form the quotient and its transitive presentation from the supplier extender.
Use a constant rank, so each Scott name is its whole equivalence class. -/
theorem formUltrapower (N P : Model.{u}) (B : Base N.S.X P.S.X)
    (supply : B.r = N.S.r) (parent : B.s = P.S.r)
    (agree : Agree B) (frag : Fragment B) (E : Extender (supplier B))
    (cl : CountablyClosed N.S) (localP : LocalTheory P.S B.cut) :
    ∃ (S : Model.{u}) (A : Active N.S P.S S.S),
      A.B = B ∧ A.E.graph = E.graph := by
  obtain ⟨F,useF,_⟩ := ChangeBase.transfer agree E.toShort
  let ρ : Rep B → Ordinal.{u} := fun _ => 0
  obtain ⟨c,j,hc,_⟩ := (ExtenderTruth.laws frag F ρ).embedding
  let U : Stage.{u} := ⟨Ult F ρ,⟨j B.cut⟩,edge F ρ⟩
  let A : Active N.S P.S U :=
    ⟨B,supply,parent,agree,E,F,useF,frag,ρ,Equiv.refl _,fun _ _ => Iff.rfl,c,hc⟩
  have wf := FiniteClosure.founded A N.ext cl P.wf
  have ex := activeExt A localP
  obtain ⟨_,d,iso,im,_⟩ := Mostowski.externalCollapse U.r wf ex
  exact ⟨⟨U,d,im,iso.2.2.1⟩,A,rfl,rfl⟩

theorem copiedProperties {t : OmegaTree.{u}} (mark : t.Marked) {a : ∀ i, t.Act i}
    (acts : ∀ i, t.At i (a i)) (T : Truncation t a) {h : Hull.{u}}
    {C : Diagram.{u} t.parent} (L : T.D.Lifts C h) {n : ℕ} (H : Prefix C n)
    (S : Model.{u}) (F : Active (H.P n).S (H.P (t.parent n)).S S.S)
    (sq : Square (C.a n).B F.B (H.σ (t.parent n)) (H.σ n))
    (nice : F.Nice) (graphEq : F.E.graph = H.σ n (C.a n).E.graph) :
    WellFounded S.S.r ∧ CountablyClosed S.S ∧ SameBelow (H.P n) S H.φ ∧
    (∀ z, z ∈ S.set → z ⊆ H.φ → z ∈ (H.P n).set) ∧
    ∃ k : (C.U n).S.X → S.S.X, SetTheory.elementary (C.U n).S.r S.S.r k ∧
      Regular S.S (k (C.d n)) ∧ LocalTheory S.S (k (C.d n)) ∧
      ∀ x b, ∃ y d, y.val = H.σ (t.parent n) x.val ∧ d.val = H.σ n b.val ∧
        k ((C.a n).repr (name (C.a n).F (C.a n).rank (x,b))) =
          F.repr (name F.F F.rank (y,d)) := by
  have le := PadCompression.bound (t.step n trivial)
  have hn := moveLocal (H.elem n le_rfl) (C.supply n)
  have hp := moveLocal (H.elem _ le) (C.parent n)
  rw [sq.support] at hn
  rw [sq.cut] at hp
  have margin := sharedCritical mark acts T L H
  rw [sq.critical] at margin
  obtain ⟨wf,cl,same,sub⟩ := activeProperties _ _ S F nice (H.closed n le_rfl)
    (H.closed _ le) hn hp margin
  rw [← sq.support] at same sub
  obtain ⟨k,el,names⟩ := copyMap _ F sq graphEq
  exact ⟨wf,cl,same,sub,k,el,(regularIff (A := C.U n) (P := S) el _).mp (C.regular n),
    moveLocal el (C.target n),names⟩

section Levels
open Core Reflection ExtenderTruth.Codes ExtenderTruth.Ambient
open FiniteClosure.Local

def Level (S : Stage) (V i y : S.X) :=
  ∀ z, S.r z y ↔ ∃ j x, S.r j i ∧ graphValue S.r V j x ∧ setIncl S.r z x

theorem buildLevel (S : Model.{u}) (d : S.S.X) (loc : LocalTheory S.S d)
    (ord : IsOrdinal S.S.r d) :
    ∃ V y, Hierarchy S.S d V ∧ Level S.S V d y := by
  let o := opsOf S.ext loc
  obtain ⟨V,hV⟩ := hierarchy o loc S.wf ord
  obtain ⟨b,hb⟩ := rangeBound o V
  obtain ⟨w,hw⟩ := Local.union o b
  obtain ⟨p,hp⟩ := Local.power loc w
  let test := fun z => ∃ j x, S.S.r j d ∧ graphValue S.S.r V j x ∧ setIncl S.S.r z x
  obtain ⟨y,hy⟩ := Local.cut o p (R := test) (by
    unfold test
    repeat' first | apply inclD | apply graphC | apply memC | apply D.ex | apply D.and)
  refine ⟨V,y,hV,fun z => (hy z).trans ⟨And.right,fun q => ⟨?_,q⟩⟩⟩
  obtain ⟨j,x,_,hg,sub⟩ := q
  exact (hp z).mpr fun t ht => (hw t).mpr ⟨_,hb _ _ hg,sub t ht⟩

theorem levelSpec (S : Model.{u}) {d V y : S.S.X} (ord : IsOrdinal S.S.r d)
    (hv : Hierarchy S.S d V) (hy : Level S.S V d y) (z : S.S.X) :
    S.S.r z y ↔ (S.val z).rank < (S.val d).rank := by
  have e := levelRank S.wf ord hv S.images S.inj
  rw [hy,ZFSet.lt_rank_iff]
  constructor
  · rintro ⟨j,x,hj,hx,sub⟩
    refine ⟨_,(memCollapse S.images S.inj).mpr hj,ZFSet.rank_le_iff.mpr ?_⟩
    intro t ht
    obtain ⟨w,hw,rfl⟩ := (S.images _ _).mp ht
    exact (e _ _ hx _).mp (sub w hw)
  · rintro ⟨t,ht,le⟩
    obtain ⟨j,hj,rfl⟩ := (S.images _ _).mp ht
    obtain ⟨x,hx⟩ := (hv.1.1.1 _).mp hj
    exact ⟨j,x,hj,hx,fun w hw => (e _ _ hx _).mpr
      ((ZFSet.rank_lt_of_mem ((memCollapse S.images S.inj).mpr hw)).trans_le le)⟩

private def levelF {α : Type} (V i y : α) : Form α :=
  Core.univ ((Core.mem none (some y)).iff
    (Core.exist (Core.exist (Core.mem (some none) (up₃ i) ⊓
      (Core.eval (up₃ V) (some none) none ⊓
        Core.univ ((Core.mem none (up₃ none)).imp (Core.mem none (some none))))))))

private def hierarchyF : TupleForm 3 :=
  Core.functionGraph 0 1 ⊓
  (Core.univ (Core.univ ((Core.eval (up₂ 0) (some none) none).imp
    (levelF (up₂ 0) (some none) none))) ⊓ levelF 0 1 2)

private theorem hierarchyReal (S : Stage.{u}) (v : Fin 3 → S.X) :
    Core.truth S.r hierarchyF v ↔ Hierarchy S (v 1) (v 0) ∧ Level S (v 0) (v 1) (v 2) := by
  let _ := Core.interpret S.r
  simp only [Core.truth,hierarchyF,levelF,univClause,existClause,Formula.realize_iff,
    Formula.realize_imp,Formula.realize_inf,memR,evalReal,fnReal S.r (0 : Fin 3) 1 v,Option.elim,
    Hierarchy,Level,setIncl,and_assoc]

theorem mapLevel {k : M.X → N.X} (el : SetTheory.elementary M.r N.r k)
    {d V y : M.X} (hv : Hierarchy M d V) (hy : Level M V d y) :
    Hierarchy N (k d) (k V) ∧ Level N (k V) (k d) (k y) :=
  (hierarchyReal N (k ∘ ![V,d,y])).mp ((el hierarchyF _).mp
    ((hierarchyReal M ![V,d,y]).mpr ⟨hv,hy⟩))
end Levels

open FirstOrder
theorem restrictElementary (A U S : Model.{u}) (k : U.S.X → S.S.X)
    (el : SetTheory.elementary U.S.r S.S.r k) (d : U.S.X)
    (reg : Regular U.S d) (loc : LocalTheory U.S d)
    (cut : ∀ z, z ∈ A.set ↔ z ∈ U.set ∧ z.rank < (U.val d).rank) :
    ∃ R : Model.{u}, R.set ∈ S.set ∧
      (∀ z, z ∈ R.set ↔ z ∈ S.set ∧ z.rank < (S.val (k d)).rank) ∧
      ∃ u : A.S.X → R.S.X, SetTheory.elementary A.S.r R.S.r u ∧
        ∀ x y, A.val x = U.val y → R.val (u x) = S.val (k y) := by
  have ord : IsOrdinal U.S.r d := (ordinalRealize U.S.r (fun _ => d) ()).2.1.mpr reg.1.1
  have ord' : IsOrdinal S.S.r (k d) :=
    (ChangeBase.elementaryFinite el (Core.ordinal ()) (fun _ => d)).mp ord
  obtain ⟨V,y,hv,hy⟩ := buildLevel U d loc ord
  obtain ⟨hv',hy'⟩ := mapLevel el hv hy
  have h := levelSpec U ord hv hy
  have h' := levelSpec S ord' hv' hy'
  have existsPre (x : A.S.X) : ∃ z : Below U.S.r y, U.val z.val = A.val x := by
    obtain ⟨m,l⟩ := (cut _).mp (ZFSet.mem_range_self x)
    obtain ⟨z,hz⟩ := ZFSet.mem_range.mp m
    exact ⟨⟨z,(h z).mpr (by rwa [hz])⟩,hz⟩
  choose i hi using existsPre
  have bij : Function.Bijective i := by
    refine ⟨fun x z e => A.inj ((hi x).symm.trans (by rw [e,hi])),?_⟩
    intro z
    obtain ⟨x,hx⟩ := ZFSet.mem_range.mp ((cut _).mpr
      ⟨ZFSet.mem_range_self z.val,(h _).mp z.property⟩)
    exact ⟨x,Subtype.ext (U.inj ((hi x).trans hx))⟩
  let W := Below S.S.r (k y)
  let u : A.S.X → W := fun x => ⟨k (i x).val,
    (el (Core.mem (0 : Fin 2) 1) ![(i x).val,y]).mp (i x).property⟩
  let V' : Stage.{u} := ⟨W,Nonempty.map u inferInstance,fun x z => S.S.r x.val z.val⟩
  let c : W → ZFSet.{u} := fun x => S.val x.val
  have im : Mostowski.Images V'.r c := by
    intro x z
    constructor
    · intro hz
      obtain ⟨b,hb,rfl⟩ := (S.images _ _).mp hz
      exact ⟨⟨b,(h' _).mpr ((ZFSet.rank_lt_of_mem hz).trans ((h' _).mp x.property))⟩,hb,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact (memCollapse S.images S.inj).mpr hb
  let R : Model.{u} := ⟨V',c,im,fun _ _ e => Subtype.ext (S.inj e)⟩
  have eq : R.set = S.val (k y) := by
    ext z
    rw [Model.set,ZFSet.mem_range,S.images]
    constructor
    · rintro ⟨b,e⟩
      exact ⟨b.val,b.property,e⟩
    · rintro ⟨b,hb,e⟩
      exact ⟨⟨b,hb⟩,e⟩
  refine ⟨R,by rw [eq]; exact ZFSet.mem_range_self _,?_,u,?_,?_⟩
  · intro z
    rw [eq,S.images]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨ZFSet.mem_range_self _,(h' _).mp hb⟩
    · rintro ⟨m,l⟩
      obtain ⟨b,rfl⟩ := ZFSet.mem_range.mp m
      exact ⟨_,(h' _).mpr l,rfl⟩
  · let _ := Core.interpret A.S.r
    let _ := Core.interpret (fun a b : Below U.S.r y => U.S.r a.val b.val)
    have rel (x z) : U.S.r (i x).val (i z).val ↔ A.S.r x z := by
      rw [← memCollapse U.images U.inj,hi,hi,memCollapse A.images A.inj]
    let e : A.S.X ≃[L] Below U.S.r y :=
      ⟨Equiv.ofBijective i bij,(by intro n g; cases g),(by intro n g v; exact rel _ _)⟩
    intro n p v
    refine (e.toElementaryEmbedding.map_formula p v).symm.trans
      ((setInterpretation U.S.r y p (i ∘ v)).trans (Iff.trans ?_
        (setInterpretation S.S.r (k y) p (u ∘ v)).symm))
    have trans := ChangeBase.elementaryFinite el
      (Core.translate (Core.mem none (some none)) some p)
      (fun j => j.elim y (Subtype.val ∘ i ∘ v))
    have env : k ∘ (fun j : Option (Fin n) => j.elim y (Subtype.val ∘ i ∘ v)) =
        fun j => j.elim (k y) (Subtype.val ∘ u ∘ v) := by funext j; cases j <;> rfl
    rw [env] at trans
    exact trans
  · intro x z ez
    exact congrArg (S.val ∘ k) (U.inj ((hi x).trans ez))

section Closure
variable {S : Model.{u}} {d : S.S.X}

theorem regularBound (reg : Regular S.S d) (cl : CountablyClosed S.S)
    (f : ℕ → ZFSet.{u}) (lt : ∀ n, (f n).rank < (S.val d).rank) :
    ∃ β < (S.val d).rank, ∀ n, (f n).rank < β := by
  have ex (n) : ∃ x, S.S.r x d ∧ (f n).rank ≤ (S.val x).rank := by
    obtain ⟨z,hz,l⟩ := ZFSet.lt_rank_iff.mp (lt n)
    obtain ⟨x,hx,rfl⟩ := (S.images _ _).mp hz
    exact ⟨x,hx,l⟩
  choose x hx le using ex
  obtain ⟨w,hw,lw⟩ := reg.2.1
  obtain ⟨a,ran,_,_,lists⟩ := cl w ((UP.omegaReal _).mpr hw)
  obtain ⟨g,hg,val⟩ := lists x
  obtain ⟨b,hb,bound⟩ := reg.2.2 _ lw _ hg (by
    intro i y hi hy
    obtain ⟨n,rfl⟩ := (ran _).mp hi
    rw [(hg.1.2 _ hi).unique hy (val n)]
    exact hx n)
  exact ⟨_,ZFSet.rank_lt_of_mem ((memCollapse S.images S.inj).mpr hb),fun n =>
    (le n).trans_lt (ZFSet.rank_lt_of_mem ((memCollapse S.images S.inj).mpr
      (bound _ _ ((ran _).mpr ⟨n,rfl⟩) (val n))))⟩

theorem pairBound (reg : Regular S.S d) (cl : CountablyClosed S.S)
    {x y : ZFSet.{u}} (hx : x.rank < (S.val d).rank) (hy : y.rank < (S.val d).rank) :
    (ZFSet.pair x y).rank < (S.val d).rank := by
  have next (z : ZFSet.{u}) (h : z.rank < (S.val d).rank) :
      Order.succ z.rank < (S.val d).rank := by
    obtain ⟨b,l,m⟩ := regularBound reg cl (fun _ => z) (fun _ => h)
    exact (Order.succ_le_of_lt (m 0)).trans_lt l
  rw [ZFSet.pair,ZFSet.rank_pair]
  exact max_lt (next _ (by rw [ZFSet.rank_singleton]; exact next _ hx))
    (next _ (by rw [ZFSet.rank_pair]; exact max_lt (next _ hx) (next _ hy)))

theorem omegaVal (S : Model.{u}) (cl : CountablyClosed S.S)
    {w : S.S.X} (hw : Core.Omega.leastInductive S.S.r w) :
    S.val w = Ordinal.omega0.toZFSet := by
  obtain ⟨a,ran,z,s,_⟩ := cl w ((UP.omegaReal _).mpr hw)
  have eq (n : ℕ) : S.val (a n) = (n : Ordinal.{u}).toZFSet := by
    induction n with
    | zero =>
      ext x
      simp only [S.images _ x,Nat.cast_zero,Ordinal.toZFSet_zero,ZFSet.notMem_empty,iff_false]
      exact fun ⟨i,hi,_⟩ => z i hi
    | succ n ih =>
      rw [Nat.cast_succ,Ordinal.toZFSet_add_one,← ih]
      ext x
      rw [ZFSet.mem_insert_iff,S.images,S.images]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ((s _ _).mp hi).elim (fun h => .inr ⟨_,h,rfl⟩) (fun e => .inl (congrArg _ e))
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact ⟨_,(s _ _).mpr (.inr rfl),rfl⟩
        · exact ⟨_,(s _ _).mpr (.inl hi),rfl⟩
  ext x
  rw [S.images,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨n,rfl⟩ := (ran _).mp hi
    exact ⟨_,Ordinal.natCast_lt_omega0 n,(eq n).symm⟩
  · rintro ⟨o,l,rfl⟩
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp l
    exact ⟨_,(ran _).mpr ⟨n,rfl⟩,eq n⟩

theorem closedCut (reg : Regular S.S d) (cl : CountablyClosed S.S)
    (cut : ∀ z, z ∈ R.set ↔ z ∈ S.set ∧ z.rank < (S.val d).rank) :
    CountablyClosed R.S ∧ ∃ w, Core.Omega.leastInductive R.S.r w := by
  obtain ⟨w,hw,lw⟩ := reg.2.1
  have wo := omegaVal S cl hw
  have wl := ZFSet.rank_lt_of_mem ((memCollapse S.images S.inj).mpr lw)
  obtain ⟨v,hv⟩ := ZFSet.mem_range.mp ((cut _).mpr ⟨ZFSet.mem_range_self w,wl⟩)
  have vo := hv.trans wo
  obtain ⟨ov,a,ran,_,_,_⟩ := standardOmega R.images R.inj vo R.ext
  refine ⟨countableAtOmega R.images R.inj R.ext vo ?_,v,ov⟩
  intro f
  have inside (x : R.S.X) := (cut _).mp (ZFSet.mem_range_self x)
  choose j hj using fun x => ZFSet.mem_range.mp (inside x).1
  have back (i : Below S.S.r w) : ∃ b : Below R.S.r v, R.val b.val = S.val i.val := by
    obtain ⟨b,hb,e⟩ := (R.images v _).mp (by rw [hv]; exact (memCollapse S.images S.inj).mpr i.property)
    exact ⟨⟨b,hb⟩,e⟩
  choose b hb using back
  have onto (x : Below R.S.r v) : ∃ i, b i = x := by
    have m := (memCollapse R.images R.inj).mpr x.property
    rw [hv] at m
    obtain ⟨i,hi,e⟩ := (S.images _ _).mp m
    exact ⟨⟨i,hi⟩,Subtype.ext (R.inj ((hb _).trans e))⟩
  let F := fun i => j (f (b i))
  obtain ⟨g,gg,eg⟩ := listsOmega S.images S.inj ⟨S.wf,S.ext,cl⟩ wo F
  have graphEq (z) : z ∈ S.val g ↔ ∃ i : Below R.S.r v, z = ZFSet.pair (R.val i.val) (R.val (f i)) := by
    rw [(graphCollapse S.images S.inj (f := F)).mp ⟨gg,eg⟩]
    simp only [F,hj]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨b i,by rw [hb]⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨i,rfl⟩ := onto x
      exact ⟨i,by rw [hb]⟩
  let t : ℕ → Below R.S.r v := fun n => ⟨a n,(ran _).mpr ⟨n,rfl⟩⟩
  obtain ⟨β,lβ,bd⟩ := regularBound reg cl
    (fun n => ZFSet.pair (R.val (t n).val) (R.val (f (t n))))
    (fun _ => pairBound reg cl (inside _).2 (inside _).2)
  have lg : (S.val g).rank < (S.val d).rank := by
    refine lt_of_le_of_lt (ZFSet.rank_le_iff.mpr ?_) lβ
    intro z hz
    obtain ⟨⟨x,hx⟩,rfl⟩ := (graphEq _).mp hz
    obtain ⟨n,rfl⟩ := (ran _).mp hx
    exact bd n
  obtain ⟨e,he⟩ := ZFSet.mem_range.mp ((cut _).mpr ⟨ZFSet.mem_range_self g,lg⟩)
  refine ⟨e,(graphCollapse R.images R.inj (f := f)).mpr ?_⟩
  rw [he]
  exact graphEq

theorem countedCut {p : ℕ → ℕ} {D C : Diagram.{u} p} {h : Hull.{u}}
    (L : D.Lifts C h) (m : ℕ) (reg : Regular S.S d) (cl : CountablyClosed S.S)
    (cut : ∀ z, z ∈ R.set ↔ z ∈ S.set ∧ z.rank < (S.val d).rank)
    (u : (C.B m).S.X → R.S.X) (el : SetTheory.elementary (C.B m).S.r R.S.r u) :
    Counted (C.B m) R u := by
  obtain ⟨cc,w,hw⟩ := closedCut reg cl cut
  exact countedOfLifts L m (moveLocal el (C.supply m)) cc hw u
end Closure

section Transfer
open Reflection ExtenderTruth.Codes Core
variable {N Q S : Model.{u}}

def Reflects (N S : Model.{u}) (r : N.S.X) :=
  ∀ R : S.S.X → S.S.X → Prop, Def₂ S.S.r R →
    ∃ U : N.S.X → N.S.X → Prop, Def₂ N.S.r U ∧
      ∀ i j, N.S.r i r → N.S.r j r → ∀ x y, S.val x = N.val i → S.val y = N.val j →
        (U i j ↔ R x y)

/-- Encode a relation on the support by separating the seed codes, then
decode in the supplier using its own graph of ordinal pairing. -/
theorem reflectRelations (A : Active N.S Q.S S.S) (hs : LocalTheory N.S A.B.support)
    (ht : Basic S.S) {a : S.S.X} (ea : S.val a = N.val A.B.support)
    (sub : ∀ z, z ∈ S.set → z ⊆ N.val A.B.support → z ∈ N.set) :
    Reflects N S A.B.support := by
  intro R dr
  obtain ⟨s,f,H,_,dec⟩ := seedProjections A
  have eq := seedCollapse A s H N.wf N.images S.images
  let test := fun z => ∃ x y, graphValue S.S.r (f 0) z x ∧ graphValue S.S.r (f 1) z y ∧ R x y
  obtain ⟨b,hb⟩ := separateD S.S ht a (R := test) (by
    unfold test
    repeat' first | apply graphC | apply dr | apply D.ex | apply D.and)
  have small : S.val b ⊆ N.val A.B.support := by
    rw [← ea]
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (S.images _ _).mp hz
    exact (memCollapse S.images S.inj).mpr ((hb _).mp hx).1
  obtain ⟨c,hc⟩ := ZFSet.mem_range.mp (sub _ (ZFSet.mem_range_self b) small)
  obtain ⟨g,hg⟩ := A.B.ambientCode
  let U := fun i j => ∃ z, A.B.r z c ∧ join A.B.r g i j z
  have du : Def₂ A.B.r U := by
    intro α i j
    unfold U
    repeat' first | apply memC | apply joinD | apply D.ex | apply D.and
  refine ⟨U,by rw [A.supply] at du; exact du,?_⟩
  intro i j hi hj x y ex ey
  let l : A.B.Lg := ⟨i,by rw [A.supply];exact hi⟩
  let m : A.B.Lg := ⟨j,by rw [A.supply];exact hj⟩
  let p := A.B.large.pair l m
  have mem : A.B.r p.val c ↔ S.S.r (s p) b := by
    rw [congrFun (congrFun A.supply p.val) c,← memCollapse N.images N.inj,hc,← memCollapse S.images S.inj,eq]
  have pa : S.S.r (s p) a := by
    rw [← memCollapse S.images S.inj,ea,eq,memCollapse N.images N.inj,← A.supply]
    exact p.property
  have dx (v) : graphValue S.S.r (f 0) (s p) v ↔ v = x := by
    rw [← S.inj ((eq l).trans ex.symm)]
    exact dec ![l,m] 0 v
  have dy (v) : graphValue S.S.r (f 1) (s p) v ↔ v = y := by
    rw [← S.inj ((eq m).trans ey.symm)]
    exact dec ![l,m] 1 v
  constructor
  · rintro ⟨z,hz,q,hq,hgq⟩
    obtain ⟨u,v,hq',e⟩ := (hg _ _).mp hgq
    obtain ⟨eu,ev⟩ := ChangeBase.pairUnique hq hq'
    have ep : p.val = z := by
      have lu : l = u := Subtype.ext eu
      have mv : m = v := Subtype.ext ev
      unfold p
      rw [lu,mv]; exact e
    obtain ⟨_,w,t,hw,ht',hr⟩ := (hb _).mp (mem.mp (ep.symm ▸ hz))
    rwa [← (dx w).mp hw,← (dy t).mp ht']
  · intro h
    have pair := (pairingSemantics N.S.r).mp (hs.1 _ (.inl (by simp)))
    obtain ⟨u,hu⟩ := pair i i
    obtain ⟨v,hv⟩ := pair i j
    obtain ⟨q,hq⟩ := pair u v
    have k : kuratowski A.B.r i j q := by rw [A.supply]; exact ⟨u,hu,v,hv,hq⟩
    exact ⟨_,mem.mpr ((hb _).mpr ⟨pa,x,y,(dx _).mpr rfl,(dy _).mpr rfl,h⟩),
      q,k,(hg _ _).mpr ⟨l,m,k,rfl⟩⟩

private theorem matchBelow {x : N.S.X} {y : S.S.X} (e : S.val y = N.val x)
    (i : N.S.X) (h : N.S.r i x) : ∃ j, S.S.r j y ∧ S.val j = N.val i :=
  (S.images y _).mp (by rw [e];exact (memCollapse N.images N.inj).mpr h)

private theorem matchMem {x i : N.S.X} {y j : S.S.X} (e : S.val y = N.val x)
    (f : S.val j = N.val i) : S.S.r j y ↔ N.S.r i x := by
  rw [← memCollapse S.images S.inj,← memCollapse N.images N.inj,e,f]

variable {r : N.S.X} {a : S.S.X} (e : S.val a = N.val r)
    (h : Inaccessible N.S r) (loc : LocalTheory N.S r) (ref : Reflects N S r)
include e h loc ref

private theorem pullBound : Bounded S.S a := by
  intro d hd f hf into
  obtain ⟨b,hb,eb⟩ := matchBelow e.symm d hd
  obtain ⟨U,du,rule⟩ := ref (graphValue S.S.r f) (graphC _ _)
  have sub := SeedOrdinal.transitive h.1 b hb
  let test := fun i j => N.S.r j r ∧ U i j
  have dt : Def₂ N.S.r test := fun x y => (memC _ y r).and (du x y)
  have ex (i) (hi : N.S.r i b) : ∃ j, test i j := by
    obtain ⟨x,hx,ex⟩ := matchBelow eb.symm i hi
    obtain ⟨y,hy⟩ := (hf.1.1 x).mp hx
    obtain ⟨j,hj,ej⟩ := matchBelow e.symm y (into x y hx hy)
    exact ⟨j,hj,(rule _ _ (sub i hi) hj x y ex ej.symm).mpr hy⟩
  obtain ⟨g,hg,vg⟩ := Local.selectOn (Local.opsOf N.ext loc) sub dt ex
  obtain ⟨c,hc,bd⟩ := h.2.2.1 b hb g hg (fun i j _ v => (vg i j v).1)
  obtain ⟨z,hz,ez⟩ := matchBelow e c hc
  refine ⟨z,hz,?_⟩
  intro x y hx hy
  obtain ⟨i,hi,ei⟩ := matchBelow eb x hx
  obtain ⟨j,v⟩ := (hg.1.1 _).mp hi
  obtain ⟨hj,t⟩ := vg i j v
  obtain ⟨w,_,ew⟩ := matchBelow e j hj
  have u := (rule _ _ (sub _ hi) hj x w ei.symm ew).mp t
  rw [(hf.1.2 _ hx).unique hy u]
  exact (matchMem ez ew).mpr (bd _ _ hi v)

private theorem pullStrong : Strong S.S a := by
  rintro d hd ⟨f,hf,into,inj⟩
  obtain ⟨b,hb,eb⟩ := matchBelow e.symm d hd
  let rel := fun x y => ∃ t, graphValue S.S.r f x t ∧ S.S.r y t
  have dr : Def₂ S.S.r rel := by
    intro α x y
    unfold rel
    repeat' first | apply graphC | apply D.ex | apply D.and | apply D.mem
  obtain ⟨U,du,rule⟩ := ref rel dr
  let test := fun i y => ∀ j, N.S.r j y ↔ N.S.r j b ∧ U i j
  have dt : Def₂ N.S.r test := by
    intro α x y
    unfold test
    repeat' first | apply D.all | apply iffD | apply D.and | apply D.mem | apply memC | apply du
  let o := Local.opsOf N.ext loc
  obtain ⟨g,hg,vg⟩ := Local.selectOn o (a := r) (fun _ => id) dt (fun i _ =>
    Local.cut o b (R := U i) ((du true false).sub (fun k => if k then .inr i else .inl ())))
  refine h.2.2.2 b hb ⟨g,hg,fun i y _ v j hj => ((vg _ _ v j).mp hj).1,?_⟩
  intro i j u hi hj gi gj
  obtain ⟨x,hx,ex⟩ := matchBelow e i hi
  obtain ⟨y,hy,ey⟩ := matchBelow e j hj
  obtain ⟨v,hv⟩ := (hf.1.1 x).mp hx
  obtain ⟨w,hw⟩ := (hf.1.1 y).mp hy
  have read (l t q) (hl : N.S.r l r) (ht : S.S.r t a) (et : S.val t = N.val l)
      (gl : graphValue N.S.r g l u) (vq : graphValue S.S.r f t q)
      (z : S.S.X) (m : N.S.X) (hm : N.S.r m b) (em : N.val m = S.val z) :
      N.S.r m u ↔ S.S.r z q := by
    rw [vg _ _ gl m,and_iff_right hm,rule _ _ hl (SeedOrdinal.transitive h.1 _ hb _ hm) t z et em.symm]
    constructor
    · rintro ⟨s,hs,hs'⟩
      rwa [← (hf.1.2 _ ht).unique hs vq]
    · exact fun hz => ⟨q,vq,hz⟩
  have eq : v = w := by
    apply S.ext
    intro z
    constructor
    · intro hz
      obtain ⟨m,hm,em⟩ := matchBelow eb z (into x v hx hv z hz)
      exact (read j y w hj hy ey gj hw z m hm em).mp ((read i x v hi hx ex gi hv z m hm em).mpr hz)
    · intro hz
      obtain ⟨m,hm,em⟩ := matchBelow eb z (into y w hy hw z hz)
      exact (read i x v hi hx ex gi hv z m hm em).mp ((read j y w hj hy ey gj hw z m hm em).mpr hz)
  exact N.inj (ex.symm.trans ((congrArg S.val (inj x y v hx hy hv (eq.symm ▸ hw))).trans ey))

theorem pullInaccessible (cn : CountablyClosed N.S)
    {d : S.S.X} (reg : Regular S.S d) (ha : S.S.r a d) : Inaccessible S.S a := by
  obtain ⟨w,hw,l⟩ := h.2.1
  obtain ⟨v,hv,ev⟩ := matchBelow e w l
  exact ⟨(ordinalRealize S.S.r (fun _ => a) ()).2.1.mpr (ordMember reg.1.1 ha),
    ⟨v,(standardOmega S.images S.inj (ev.trans (omegaVal N cn hw)) S.ext).1,hv⟩,
    pullBound e h loc ref,pullStrong e h loc ref⟩
end Transfer

section Assembly
variable {t : OmegaTree.{u}} {a : ∀ i, t.Act i} {h : Hull.{u}}
  {C : Diagram.{u} t.parent} {n : ℕ} (H : Prefix C n) (S : Model.{u})
  (F : Active (H.P n).S (H.P (t.parent n)).S S.S)

def ThroughSupport (H : Prefix C n) (S : Model.{u}) (k : (C.U n).S.X → S.S.X) :=
  ∀ x, ((C.B n).val x).rank < (C.ρ n).rank ∨ (C.B n).val x = C.ρ n →
    ∃ y, (C.U n).val y = (C.B n).val x ∧ S.val (k y) = (H.P n).val (H.σ n x)

theorem assembleCopy (mark : t.Marked) (acts : ∀ i, t.At i (a i))
    (T : Truncation t a) (L : T.D.Lifts C h)
    (sq : Square (C.a n).B F.B (H.σ (t.parent n)) (H.σ n))
    (nice : F.Nice) (graphEq : F.E.graph = H.σ n (C.a n).E.graph)
    (agree : ∀ k : (C.U n).S.X → S.S.X, SetTheory.elementary (C.U n).S.r S.S.r k →
      (∀ x b, ∃ y d, y.val = H.σ (t.parent n) x.val ∧ d.val = H.σ n b.val ∧
        k ((C.a n).repr (name (C.a n).F (C.a n).rank (x,b))) =
          F.repr (name F.F F.rank (y,d))) → ThroughSupport H S k) :
    Nonempty (Copy H) := by
  obtain ⟨wf,cl,same,sub,k,el,reg,loc,names⟩ := copiedProperties mark acts T L H S F sq nice graphEq
  have through := agree k el names
  obtain ⟨z,ez,ek⟩ := through (C.a n).B.support (.inr rfl)
  have zd : (C.U n).S.r z (C.d n) := by
    rw [← memCollapse (C.U n).images (C.U n).inj,ez]
    exact C.above n
  have kd : S.S.r (k z) (k (C.d n)) := (el (Core.mem (0 : Fin 2) 1) ![z,C.d n]).mp zd
  have above : H.φ ∈ S.val (k (C.d n)) := by
    unfold Prefix.φ
    rw [← ek]
    exact (memCollapse S.images S.inj).mpr kd
  obtain ⟨R,inside,cut,u,elem,res⟩ := restrictElementary (C.B (n+1)) (C.U n) S k el _
    (C.regular n) (C.target n) (C.cut n)
  have count := countedCut L (n+1) reg cl cut u elem
  refine ⟨⟨S,F,graphEq,sq.critical.symm,sq.support.symm,wf,cl,same,k,el,names,reg,
    above,R,inside,cut,u,res,elem,count,?_,sub,k z,ek,?_⟩⟩
  · intro x hx
    obtain ⟨y,ey,ky⟩ := through x hx
    have le : ((C.B n).val x).rank ≤ (C.ρ n).rank :=
      hx.elim (fun l => l.le) (fun e => le_of_eq (congrArg ZFSet.rank e))
    have low := le.trans_lt (ZFSet.rank_lt_of_mem (C.above n))
    obtain ⟨b,hb⟩ := ZFSet.mem_range.mp ((C.cut n _).mpr
      ⟨ZFSet.mem_range.mpr ⟨y,ey⟩,low⟩)
    exact ⟨b,hb,(res b y (hb.trans ey.symm)).trans ky⟩
  · have ns := moveLocal (H.elem n le_rfl) (C.supply n)
    unfold Prefix.φ at sub
    rw [sq.support] at ns ek sub
    have rel := reflectRelations (N := H.P n) (Q := H.P (t.parent n)) (S := S)
      F ns (basicOfLocal loc) ek sub
    exact pullInaccessible ek nice.1 ns rel (H.closed n le_rfl) reg kd

private theorem rankImages {X : Type u} {r : X → X → Prop} [wf : WellFounded r]
    {v : X → ZFSet.{u}} (im : Mostowski.Images r v) (x : X) :
    WellFounded.rank r x = (v x).rank := by
  induction x using wf.induction with
  | h x ih =>
    apply le_antisymm
    · rw [WellFounded.rank_eq]
      apply Ordinal.iSup_le
      intro i
      rw [ih _ i.property]
      exact Order.succ_le_of_lt (ZFSet.rank_lt_of_mem ((im _ _).mpr ⟨_,i.property,rfl⟩))
    · apply ZFSet.rank_le_iff.mpr
      intro z hz
      obtain ⟨y,hy,rfl⟩ := (im _ _).mp hz
      rw [← ih _ hy]
      exact WellFounded.rank_lt_of_rel hy

private theorem quotientImages {M P U : Model.{u}} (A : Active M.S P.S U.S) :
    Mostowski.Images (edge A.F A.rank) (U.val ∘ A.repr) := by
  intro x z
  rw [Function.comp_apply,U.images]
  have m (y) : edge A.F A.rank y x ↔ U.S.r (A.repr y) (A.repr x) :=
    A.iso (Core.mem (0 : Fin 2) 1) ![y,x]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨y,rfl⟩ := A.repr.surjective b
    exact ⟨_,(m _).mpr hb,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,(m _).mp hy,rfl⟩

private theorem collapses {M P U : Model.{u}} (A : Active M.S P.S U.S) :
    CopyCut.Collapses A.B.r (edge A.F A.rank) (fun x y => x ∈ y)
      M.val (U.val ∘ A.repr) := by
  refine ⟨fun x y e => ZFSet.ext e,?_,quotientImages (M := M) (P := P) (U := U) A⟩
  rw [A.supply]
  exact M.images

theorem throughOfSteps
    (sq : Square (C.a n).B F.B (H.σ (t.parent n)) (H.σ n))
    (graphEq : F.E.graph = H.σ n (C.a n).E.graph)
    (D : CopyCut.Step (C.a n).F (C.a n).E.toShort (C.a n).rank)
    (D' : CopyCut.Step F.F F.E.toShort F.rank)
    (level : H.σ n (D.W 1) = D'.W 1)
    (small : ∀ x y, D.R x y → (C.a n).B.s x (D.V 4) →
      D'.R (H.σ (t.parent n) x) (H.σ n y))
    (available : CopyCut.Available (C.a n).E.toShort (D.W 1))
    (levels : CopyCut.Levels (C.a n).B.s (C.a n).B.cut (D.V 0))
    (cover : ∀ x, ((C.B n).val x).rank < (C.ρ n).rank → (C.B n).val x ∈ (C.U n).set)
    (k : (C.U n).S.X → S.S.X)
    (names : ∀ x b, ∃ y d, y.val = H.σ (t.parent n) x.val ∧ d.val = H.σ n b.val ∧
        k ((C.a n).repr (name (C.a n).F (C.a n).rank (x,b))) =
          F.repr (name F.F F.rank (y,d))) : ThroughSupport H S k := by
  let A := C.a n
  let f : Fn A.B → Fn F.B := fun x => ⟨_,moveFn sq x⟩
  let b : A.B.Lg → F.B.Lg := fun x => ⟨_,moveSeed sq x⟩
  let l := F.repr.symm ∘ k ∘ A.repr
  have lift (x i) : l (name A.F A.rank (x,i)) = name F.F F.rank (f x,b i) := by
    obtain ⟨y,d,ey,ed,eq⟩ := names x i
    have yf : y = f x := Subtype.ext ey
    have db : d = b i := Subtype.ext ed
    rw [yf,db] at eq
    exact F.repr.symm_apply_eq.mpr eq
  have ext : ∀ u v, (∀ z, F.B.r z u ↔ F.B.r z v) → u = v := by
    rw [F.supply]; exact Model.ext _
  have g : Graph F.E.toShort (H.σ n A.E.graph) := graphEq ▸ F.E.codes
  have src := collapses (M := C.B n) (P := C.B (t.parent n)) (U := C.U n) A
  have dst := collapses (M := H.P n) (P := H.P (t.parent n)) (U := S) F
  obtain ⟨cut,hc,hk,_,below⟩ := CopyCut.copyCut sq D D' A.E.codes g level small ext src dst
    f b l (fun _ => rfl) (fun _ => rfl) lift (.inr available) levels (C.B n).inj
  let _ := D.wf
  have rank := rankImages (quotientImages (M := C.B n) (P := C.B (t.parent n)) (U := C.U n) A)
  have val (w) : (S.val ∘ F.repr) (l w) = S.val (k (A.repr w)) := by simp [l]
  intro x hx
  rcases hx with lt|eq
  · obtain ⟨y,ey⟩ := ZFSet.mem_range.mp (cover _ lt)
    obtain ⟨w,rfl⟩ := A.repr.surjective y
    have low : WellFounded.rank (edge A.F A.rank) w < WellFounded.rank (edge A.F A.rank) cut := by
      rw [rank,rank,hc,Function.comp_apply,ey]
      exact lt
    obtain ⟨j,ej,ek⟩ := below w low
    have e : j = x := (C.B n).inj (ej.symm.trans ey)
    subst j
    exact ⟨_,ey,(val w).symm.trans ek⟩
  · have ex : x = A.B.support := (C.B n).inj eq
    subst x
    exact ⟨_,hc,(val cut).symm.trans hk⟩
end Assembly

section Transport
open CopyCut.SegmentTruth Core Reflection DomainCopy
open private projectionData from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentBase

theorem hasProjections {B : Base M.X Q.X} (fr : Fragment B) :
    truth B.s projectionsExist (fun _ => B.cut) :=
  (projectionData fr).2

theorem transportedFragment {B : Base M.X Q.X} {D : Base N.X P.X}
    {π : Q.X → P.X} {σ : M.X → N.X}
    (sq : Square B D π σ) (fr : Fragment B) (par : D.s = P.r)
    (wf : WellFounded P.r) (loc : LocalTheory P D.cut) : Fragment D := by
  apply ofProjections
  · rw [par]; exact wf
  · rw [par]; exact loc.2
  · intro n p
    rw [par]
    exact loc.1 _ (.inr ⟨n,p,rfl⟩)
  · rw [← sq.cut]
    exact (sq.left projectionsExist (fun _ => B.cut)).mp (hasProjections (M := M) (Q := Q) fr)

end Transport
section Comparison
open DomainCopy
variable {A D : Model.{u}} {B : Base A.S.X D.S.X}

theorem subVal (A : Model.{u}) {r : A.S.X → A.S.X → Prop} (e : r = A.S.r)
    (x y : A.S.X) : Sub r x y ↔ A.val x ⊆ A.val y := by
  subst r
  constructor
  · intro sub z hz
    obtain ⟨a,ha,rfl⟩ := (A.images _ _).mp hz
    exact (memCollapse A.images A.inj).mpr (sub _ ha)
  · intro sub a ha
    exact (memCollapse A.images A.inj).mp (sub ((memCollapse A.images A.inj).mpr ha))

theorem subsetValues (r : B.r = A.S.r) (s : B.s = D.S.r)
    (cut : D.val B.cut = A.val B.κ)
    (idn : ∀ i : B.K, D.val (ground (B := B) i) = A.val i.val)
    (x : D.S.X) (y : A.S.X) :
    SubsetName B x y ↔ D.val x ⊆ D.val B.cut ∧ D.val x = A.val y := by
  have cmp (i : B.K) : (B.s (ground i) x ↔ B.r i.val y) ↔
      (A.val i.val ∈ D.val x ↔ A.val i.val ∈ A.val y) := by
    rw [s,congrFun (congrFun r i.val) y,← memCollapse D.images D.inj,← memCollapse A.images A.inj,idn]
  unfold SubsetName
  rw [subVal D s,subVal A r]
  constructor
  · rintro ⟨hx,hy,h⟩
    refine ⟨hx,ZFSet.ext fun z => ?_⟩
    rw [cut] at hx
    by_cases hz : z ∈ A.val B.κ
    · obtain ⟨i,hi,rfl⟩ := (A.images _ _).mp hz
      let j : B.K := ⟨i,by rw [r]; exact hi⟩
      exact (cmp j).mp (h j)
    · exact iff_of_false (fun h => hz (hx h)) (fun h => hz (hy h))
  · rintro ⟨hx,e⟩
    refine ⟨hx,by rw [← e,← cut]; exact hx,fun i => (cmp i).mpr ?_⟩
    rw [e]

theorem sharedSubsets (r : B.r = A.S.r) (s : B.s = D.S.r)
    (cut : D.val B.cut = A.val B.κ)
    (idn : ∀ i : B.K, D.val (ground (B := B) i) = A.val i.val)
    (same : ∀ z : ZFSet.{u}, z.rank ≤ (A.val B.κ).rank → (z ∈ A.set ↔ z ∈ D.set)) :
    Agree B := by
  intro X
  constructor
  · rintro ⟨x,hx,h⟩
    have sub := (subVal D s _ _).mp hx
    have low := ZFSet.rank_mono sub
    rw [cut] at low
    obtain ⟨y,ey⟩ := ZFSet.mem_range.mp ((same _ low).mpr (ZFSet.mem_range.mpr ⟨x,rfl⟩))
    have m := (subsetValues r s cut idn x y).mpr ⟨sub,ey.symm⟩
    exact ⟨y,m.2.1,fun i => (h i).trans (m.2.2 i)⟩
  · rintro ⟨y,hy,h⟩
    have sub := (subVal A r _ _).mp hy
    obtain ⟨x,ex⟩ := ZFSet.mem_range.mp ((same _ (ZFSet.rank_mono sub)).mp
      (ZFSet.mem_range.mpr ⟨y,rfl⟩))
    have m := (subsetValues r s cut idn x y).mpr ⟨by rw [ex,cut]; exact sub,ex⟩
    exact ⟨x,m.1,fun i => (h i).trans (m.2.2 i).symm⟩

theorem alignBase (r : B.r = A.S.r) (s : B.s = D.S.r) :
    D.val B.cut = A.val B.κ ∧ ∀ i : B.K, D.val (ground (B := B) i) = A.val i.val := by
  have ai : Mostowski.Images B.r A.val := r.symm ▸ A.images
  have di : Mostowski.Images B.s D.val := s.symm ▸ D.images
  have left (z) : z ∈ D.val B.cut ↔ ∃ i : B.K, D.val (ground (B := B) i) = z := by
    rw [di]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,e⟩ := B.identify.surjective ⟨x,hx⟩
      exact ⟨i,congrArg D.val (congrArg Subtype.val e)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,(B.identify i).property,rfl⟩
  have g (i : B.K) : D.val (ground (B := B) i) = A.val i.val := by
    induction i using (InvImage.wf (fun i : B.K => A.val i.val) ZFSet.mem_wf).induction with
    | h i ih =>
      ext z
      have step (j : B.K) (h : B.r j.val i.val) := ih j ((ai _ _).mpr ⟨_,h,rfl⟩)
      constructor
      · intro hz
        have low : z ∈ D.val B.cut := by
          obtain ⟨x,hx,rfl⟩ := (di _ _).mp hz
          exact (di _ _).mpr ⟨_,SeedOrdinal.transitive B.ground.ord _
            (B.identify i).property _ hx,rfl⟩
        obtain ⟨j,rfl⟩ := (left z).mp low
        have h : B.s (ground j) (ground i) := by
          rw [s]; exact (memCollapse D.images D.inj).mp hz
        have l := (B.sameOrder j i).mp h
        exact (ai _ _).mpr ⟨_,l,(step j l).symm⟩
      · intro hz
        obtain ⟨x,hx,rfl⟩ := (ai _ _).mp hz
        let j : B.K := ⟨x,SeedOrdinal.transitive B.small.ord _ i.property _ hx⟩
        exact (di _ _).mpr ⟨_,(B.sameOrder j i).mpr hx,step j hx⟩
  refine ⟨ZFSet.ext fun z => ?_,g⟩
  rw [left,ai]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,i.property,(g i).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,g ⟨i,hi⟩⟩

theorem moveSub {π : M.X → N.X} (el : SetTheory.elementary M.r N.r π)
    {x y} (sub : Sub M.r x y) : Sub N.r (π x) (π y) := by
  let p : TupleForm 2 := Core.ball 0 (Core.mem none (some 1))
  have real (S : Stage.{u}) (x y : S.X) :
      Core.truth S.r p ![x,y] ↔ Sub S.r x y := by
    let _ := Core.interpret S.r
    simp only [Core.truth,p,Core.ball,univClause,Formula.realize_imp,memR,Option.elim]
    rfl
  have h := (el p ![x,y]).mp ((real M x y).mpr sub)
  have e : π ∘ ![x,y] = ![π x,π y] := by funext i; fin_cases i <;> rfl
  rw [e] at h
  exact (real N _ _).mp h

theorem localSupport (r : B.r = A.S.r) (loc : LocalTheory A.S B.support) :
    SupportFragment B := by
  apply supportOfAxioms
  · rw [r]; exact loc.1 _ (.inl (by simp))
  · intro n p
    rw [r]; exact loc.1 _ (.inr ⟨n,p,rfl⟩)

variable {p : ℕ → ℕ} {C : Diagram.{u} p} {n : ℕ}

theorem prefixEqual (H : Prefix C n) {i : ℕ} (le : i ≤ n)
    {x : (C.B i).S.X} {y : (C.B n).S.X} (e : (C.B i).val x = (C.B n).val y)
    (low : i < n → ((C.B i).val x).rank < (C.ρ i).rank) :
    (H.P i).val (H.σ i x) = (H.P n).val (H.σ n y) := by
  rcases le.eq_or_lt with rfl|lt
  · rw [(C.B i).inj e]
  obtain ⟨z,hz,k⟩ := H.agree i n lt le_rfl x (.inl (low lt))
  rw [← (C.B n).inj (hz.trans e),k]

theorem prefixSquare (H : Prefix C n) (le : p n ≤ n)
    (mark : p n < n → C.κ n ∈ C.ρ (p n))
    (G : Base (H.P n).S.X (H.P (p n)).S.X)
    (r : G.r = (H.P n).S.r) (s : G.s = (H.P (p n)).S.r)
    (cut : H.σ (p n) (C.a n).B.cut = G.cut)
    (crit : H.σ n (C.a n).B.κ = G.κ)
    (supp : H.σ n (C.a n).B.support = G.support) :
    Square (C.a n).B G (H.σ (p n)) (H.σ n) := by
  obtain ⟨c,i⟩ := alignBase (A := C.B n) (D := C.B (p n)) (C.a n).supply (C.a n).parent
  obtain ⟨d,j⟩ := alignBase (A := H.P n) (D := H.P (p n)) r s
  refine ⟨(C.a n).agree,sharedSubsets r s d j ?_,?_,?_,cut,crit,supp,?_,
    localSupport (C.a n).supply (C.supply n),localSupport r ?_⟩
  · intro z hz
    apply prefixMargin H le mark
    rw [crit]
    apply hz.trans_lt
    simp
  · rw [(C.a n).parent,s]; exact H.elem _ le
  · rw [(C.a n).supply,r]; exact H.elem _ le_rfl
  · intro x y h
    obtain ⟨sub,e⟩ := (subsetValues (C.a n).supply (C.a n).parent c i x y).mp h
    apply (subsetValues r s d j _ _).mpr
    constructor
    · rw [← cut]
      exact (subVal _ rfl _ _).mp (moveSub (M := (C.B (p n)).S) (N := (H.P (p n)).S)
        (H.elem _ le) ((subVal _ rfl _ _).mpr sub))
    · apply prefixEqual H le e
      intro lt
      rw [c] at sub
      exact (ZFSet.rank_mono sub).trans_lt (ZFSet.rank_lt_of_mem (mark lt))
  · rw [← supp]
    exact moveLocal (H.elem n le_rfl) (C.supply n)
end Comparison

section Towers
open DomainCopy FiniteClosure.Local

def RankTower (A : Model.{u}) (a : A.S.X) (V : ℕ → A.S.X) :=
  ∀ n x, A.S.r x (V n) ↔ (A.val x).rank < (A.val a).rank + n

theorem extendTower (A : Model.{u}) {d a b : A.S.X} (loc : LocalTheory A.S d)
    (base : ∀ x, A.S.r x b ↔ (A.val x).rank < (A.val a).rank) :
    ∃ V, RankTower A a V := by
  choose pow hp using Local.power loc
  let V : ℕ → A.S.X := Nat.rec b (fun _ x => pow x)
  refine ⟨V,?_⟩
  intro n
  induction n with
  | zero => simpa [V] using base
  | succ n ih =>
    intro x
    change A.S.r x (pow (V n)) ↔ _
    rw [hp,Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one,Order.lt_succ_iff,ZFSet.rank_le_iff]
    constructor
    · intro sub z hz
      obtain ⟨y,hy,rfl⟩ := (A.images _ _).mp hz
      exact (ih y).mp (sub _ hy)
    · intro h y hy
      exact (ih y).mpr (h ((memCollapse A.images A.inj).mpr hy))

theorem groundTower (A : Model.{u}) {a : A.S.X} (loc : LocalTheory A.S a)
    (ord : IsOrdinal A.S.r a) :
    ∃ V, RankTower A a V ∧ CopyCut.Levels A.S.r a (V 0) := by
  obtain ⟨g,b,hg,hb⟩ := buildLevel A a loc ord
  obtain ⟨V,hV⟩ := extendTower A loc (levelSpec A ord hg hb)
  refine ⟨V,hV,g,hg.1,?_⟩
  intro i hi x hx z hz
  constructor
  · rw [hV,Nat.cast_zero,add_zero,← levelSpec A ord hg hb,hb]
    exact ⟨_,_,hi,hx,hz⟩
  · intro j _ hij t ht
    exact (hg.2 j t ht z).mpr ⟨i,x,hij,hx,hz⟩

theorem supplierTower (A : Model.{u}) {d a : A.S.X} (loc : LocalTheory A.S d)
    (ord : IsOrdinal A.S.r d) (ha : A.S.r a d) : ∃ V, RankTower A a V := by
  obtain ⟨g,hg⟩ := hierarchy (opsOf A.ext loc) loc A.wf ord
  obtain ⟨b,hb⟩ := (hg.1.1.1 a).mp ha
  exact extendTower A loc (levelRank A.wf ord hg A.images A.inj a b hb)

variable {A D : Model.{u}} {a : A.S.X} {V : ℕ → A.S.X}

theorem RankTower.trans (h : RankTower A a V) (n : ℕ) : DomainCopy.Trans A.S.r (V n) := by
  intro x hx y hy
  exact (h n y).mpr ((ZFSet.rank_lt_of_mem ((memCollapse A.images A.inj).mpr hy)).trans
    ((h n x).mp hx))

theorem RankTower.bound (h : RankTower A a V) (n : ℕ) :
    (A.val (V n)).rank ≤ (A.val a).rank + n := by
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (A.images _ _).mp hz
  exact (h n x).mp hx

theorem RankTower.tower {B : Base M.X A.S.X} (s : B.s = A.S.r)
    (h : RankTower A B.cut V) : Tower B V := by
  constructor
  · rw [s]
    intro x hx
    rw [h,Nat.cast_zero,add_zero]
    exact ZFSet.rank_lt_of_mem ((memCollapse A.images A.inj).mpr hx)
  · rw [s]
    intro n x hx
    rw [h,Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one,Order.lt_succ_iff]
    exact ((h n x).mp hx).le
  · rw [s]
    intro n x hx
    rw [h,Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one,Order.lt_succ_iff]
    exact (ZFSet.rank_mono ((subVal A rfl _ _).mp hx)).trans (h.bound n)

def EqualValue (A D : Model.{u}) (x : A.S.X) (y : D.S.X) := A.val x = D.val y

theorem commonDiagram (A D : Model.{u}) :
    DomainCopy.Diagram A.S.r D.S.r (EqualValue A D) := by
  constructor
  · intro x y z w h k
    unfold EqualValue at *
    rw [← A.inj.eq_iff,← D.inj.eq_iff,h,k]
  · intro x y z w h k
    unfold EqualValue at *
    rw [← memCollapse A.images A.inj,← memCollapse D.images D.inj,h,k]
  · intro x y e a ha
    have m := (memCollapse A.images A.inj).mpr ha
    rw [show A.val x = D.val y from e] at m
    obtain ⟨b,_,hb⟩ := (D.images _ _).mp m
    exact ⟨b,hb.symm⟩
  · intro x y e b hb
    have m := (memCollapse D.images D.inj).mpr hb
    rw [← show A.val x = D.val y from e] at m
    obtain ⟨a,_,ha⟩ := (A.images _ _).mp m
    exact ⟨a,ha⟩

theorem RankTower.members (h : RankTower A a V) (n : ℕ) (z : ZFSet.{u}) :
    z ∈ A.val (V n) ↔ z ∈ A.set ∧ z.rank < (A.val a).rank + n := by
  rw [A.images,Model.set,ZFSet.mem_range]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,(h _ _).mp hx⟩
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,(h _ _).mpr hx,rfl⟩

theorem commonLevels {b : D.S.X} {W : ℕ → D.S.X} (l : RankTower A a V)
    (r : RankTower D b W) (e : A.val a = D.val b)
    (same : ∀ z : ZFSet.{u}, z.rank < (D.val b).rank + Ordinal.omega0 →
      (z ∈ D.set ↔ z ∈ A.set)) (n : ℕ) : EqualValue A D (V n) (W n) := by
  apply ZFSet.ext
  intro z
  rw [l.members,r.members,e]
  exact and_congr_left fun hz => (same z (hz.trans
    (add_lt_add_right (Ordinal.natCast_lt_omega0 n) _))).symm
end Towers

section Supplier
open FiniteClosure.Local Core Reflection
theorem subInstances (A : Model.{u}) {a d : A.S.X} (loc : LocalTheory A.S d)
    (sub : setIncl A.S.r a d) : CopyCut.Instances A.S.r a := by
  let o := opsOf A.ext loc
  intro n p v
  have ch : SetTheory.choosesAt A.S.r p v a := by
    unfold SetTheory.choosesAt
    intro R ex
    have defR : Def₂ A.S.r R := by
      intro α x y
      refine ⟨Option (Option (Fin n)),inferInstance,p,
        fun i => i.elim (.inl y) (fun j => j.elim (.inl x) (Sum.inr ∘ v)),?_⟩
      intro u
      have e : (fun j : Option (Option (Fin n)) => j.elim (u y) (fun k => k.elim (u x) v)) =
          (fun j : Option (Option (Fin n)) => (j.elim (Sum.inl y)
            (fun k => k.elim (Sum.inl x) (Sum.inr ∘ v))).elim u id) := by
        funext j; rcases j with _|(_|j) <;> rfl
      unfold R
      dsimp only
      rw [e]
      rfl
    obtain ⟨f,hf,w⟩ := selectOn o sub defR ex
    refine ⟨f,hf,fun i hi => ?_⟩
    obtain ⟨y,hy⟩ := (hf.1.1 _).mp hi
    exact ⟨y,hy,w _ _ hy⟩
  refine ⟨?_,ch⟩
  unfold SetTheory.collectsAt
  intro R ex
  obtain ⟨f,_,hf⟩ := ch ex
  obtain ⟨b,hb⟩ := rangeBound o f
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨y,hy,w⟩ := hf x hx
  exact ⟨y,hb _ _ hy,w⟩

theorem supplierDecoders {B : Base M.X Q.X} (sup : SupportFragment B) :
    Decoders (supplier B) := by
  intro n
  let t : Fin (n+1) → Option (Fin (n+1) ⊕ Fin 1) := fun i => some (.inl i)
  let b : Option (Fin (n+1) ⊕ Fin 1) := some (.inr 0)
  refine ⟨1,(Formula.iInf fun i => Core.mem (t i) b) ⊓ tupleF forward n b none t,
    fun _ => B.support,?_⟩
  intro x z
  let _ := Core.interpret B.r
  let v := fun i : Option (Fin (n+1) ⊕ Fin 1) =>
    i.elim (tuple B.small.pair n x).val (Sum.elim z (fun _ => B.support))
  have test := tupleR sup.2 (supportPresentation sup) n b none t v rfl
  unfold Core.truth
  rw [Formula.realize_inf,Formula.realize_iInf]
  constructor
  · rintro ⟨h,w⟩
    let y : Fin (n+1) → B.Lg := fun i => ⟨z i,h i⟩
    have e : tuple B.large.pair n (B.lift ∘ x) = tuple B.large.pair n y :=
      Subtype.ext ((Image.liftTuple B n x).trans ((test y (fun _ => rfl)).mp w))
    have eq := (B.large.tuple_bijective n).1 e
    exact funext fun i => (congrArg Subtype.val (congrFun eq i)).symm
  · rintro rfl
    exact ⟨fun i => (B.lift (x i)).property,
      (test (B.lift ∘ x) (fun _ => rfl)).mpr (Image.liftTuple B n x).symm⟩

theorem supplierFragment {A D : Model.{u}} {B : Base A.S.X D.S.X}
    (r : B.r = A.S.r) (loc : LocalTheory A.S B.support) : Fragment (supplier B) := by
  apply fragmentOfInstances (supplierDecoders (M := A.S) (Q := D.S) (localSupport r loc))
  · rintro n p v _ ⟨rfl,_⟩
    change SetTheory.collectsAt B.r p v B.κ ∧ SetTheory.choosesAt B.r p v B.κ
    rw [r]
    apply subInstances A loc
    rw [← r]
    exact B.incl
  · intro n p
    change Core.satisfies B.r _ _
    rw [r]
    exact loc.1 _ (.inr ⟨_,_,rfl⟩)
end Supplier

theorem comparisonStep (A D U : Model.{u}) (F : Active A.S D.S U.S)
    (loc : LocalTheory A.S F.B.support) (par : LocalTheory D.S F.B.cut)
    (same : ∀ z : ZFSet.{u}, z.rank < (A.val F.B.κ).rank + Ordinal.omega0 →
      (z ∈ A.set ↔ z ∈ D.set)) :
    ∃ T : CopyCut.Step F.F F.E.toShort F.rank, T.R = EqualValue D A ∧
      RankTower D F.B.cut T.V ∧ RankTower A F.B.κ T.W ∧
      CopyCut.Levels F.B.s F.B.cut (T.V 0) := by
  have ord : IsOrdinal A.S.r F.B.support := by rw [← F.supply]; exact F.B.large.ord
  have cut : IsOrdinal D.S.r F.B.cut := by rw [← F.parent]; exact F.B.ground.ord
  have lt : A.S.r F.B.κ F.B.support := by rw [← F.supply]; exact F.B.lt
  obtain ⟨V,hv,lev⟩ := groundTower D par cut
  obtain ⟨W,hw⟩ := supplierTower A loc ord lt
  obtain ⟨eq,aligned⟩ := alignBase (A := A) (D := D) F.supply F.parent
  have dia : DomainCopy.Diagram F.B.s F.B.r (EqualValue D A) := by
    rw [F.parent,F.supply]; exact commonDiagram D A
  have seg (n) : DomainCopy.Segment F.B (supplier F.B) (EqualValue D A) (V n) (W n) := by
    refine ⟨commonLevels hv hw eq same n,?_,?_⟩
    · rw [F.parent]; exact hv.trans _
    · change DomainCopy.Trans F.B.r _
      rw [F.supply]; exact hw.trans _
  have wf : WellFounded (edge F.F F.rank) :=
    Subrelation.wf (fun {x y} h => (F.iso (Core.mem (0 : Fin 2) 1) ![x,y]).mp h)
      (InvImage.wf F.repr U.wf)
  obtain ⟨c,j,hc,hj,_⟩ := (laws F.fragment F.F F.rank).embedding
  have right := RankTower.tower (M := A.S) (A := A) (B := supplier F.B) F.supply hw
  have left := RankTower.tower (M := A.S) (A := D) (B := F.B) F.parent hv
  obtain ⟨T,e,v,w,_⟩ := CopyCut.step (activeGraph F) F.E.codes dia eq aligned F.fragment
    (supplierFragment (A := A) (D := D) F.supply loc) V W left right seg F.rank wf c j hc hj
  refine ⟨T,e,v.symm ▸ hv,w.symm ▸ hw,?_⟩
  rw [F.parent,v]
  exact lev

section LevelsTransfer
open Core Reflection FiniteClosure.Local DomainCopy

theorem finiteRoom (A : Model.{u}) {a : A.S.X} (ia : Inaccessible A.S a)
    (loc : LocalTheory A.S a) {β : Ordinal.{u}} (lt : β < (A.val a).rank) (n : ℕ) :
    β + n < (A.val a).rank := by
  induction n with
  | zero => simpa using lt
  | succ n ih =>
    obtain ⟨z,hz,le⟩ := ZFSet.lt_rank_iff.mp ih
    obtain ⟨x,hx,rfl⟩ := (A.images _ _).mp hz
    obtain ⟨w,hw,wa⟩ := ia.2.1
    have sub := SeedOrdinal.transitive ia.1 _ wa
    obtain ⟨f,hf,v⟩ := selectOn (opsOf A.ext loc) sub
      (R := fun _ y => y = x) (fun _ j => eqC (S := A.S) _ j x) (fun _ _ => ⟨x,rfl⟩)
    obtain ⟨b,hb,h⟩ := ia.2.2.1 _ wa _ hf (fun i y _ e => (v i y e).symm ▸ hx)
    obtain ⟨i,hi,_⟩ := hw.1.1
    obtain ⟨y,hy⟩ := (hf.1.1 i).mp hi
    have xy := h i y hi hy
    rw [v i y hy] at xy
    rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one]
    exact (Order.succ_le_of_lt (le.trans_lt (ZFSet.rank_lt_of_mem
      ((memCollapse A.images A.inj).mpr xy)))).trans_lt
        (ZFSet.rank_lt_of_mem ((memCollapse A.images A.inj).mpr hb))

private def exactPower : TupleForm 2 :=
  Core.univ ((Core.mem none (some 1)).iff (Core.ball none (Core.mem none (some (some 0)))))

private theorem exactPowerReal (A : Model.{u}) (v : Fin 2 → A.S.X) :
    Core.truth A.S.r exactPower v ↔ ∀ x, A.S.r x (v 1) ↔ Sub A.S.r x (v 0) := by
  let _ := Core.interpret A.S.r
  simp only [Core.truth,exactPower,Core.ball,univClause,Formula.realize_iff,
    Formula.realize_imp,memR,Option.elim,DomainCopy.Sub]

theorem RankTower.power {A : Model.{u}} {a V} (h : RankTower A a V) :
    ∀ x, A.S.r x (V 1) ↔ Sub A.S.r x (V 0) := by
  intro x
  rw [h,Nat.cast_one,← Order.succ_eq_add_one,Order.lt_succ_iff,ZFSet.rank_le_iff]
  simp only [DomainCopy.Sub,h 0,Nat.cast_zero,add_zero]
  constructor
  · exact fun m y hy => m ((memCollapse A.images A.inj).mpr hy)
  · intro m z hz
    obtain ⟨y,hy,rfl⟩ := (A.images _ _).mp hz
    exact m y hy

theorem moveTowerOne {A D : Model.{u}} {σ : A.S.X → D.S.X}
    (el : SetTheory.elementary A.S.r D.S.r σ)
    {d a V W} (loc : LocalTheory A.S d) (ord : IsOrdinal A.S.r d)
    (ord' : IsOrdinal D.S.r (σ d)) (lt : A.S.r a d)
    (l : RankTower A a V) (r : RankTower D (σ a) W) : σ (V 1) = W 1 := by
  obtain ⟨g,b,hg,hb⟩ := buildLevel A d loc ord
  obtain ⟨x,hx⟩ := (hg.1.1.1 _).mp lt
  have e : x = V 0 := A.ext _ _ fun z =>
    (levelRank A.wf ord hg A.images A.inj a x hx z).trans
      (by simpa using (l 0 z).symm)
  subst x
  have hv := (mapLevel (M := A.S) (N := D.S) el hg hb).1
  have mg : graphValue D.S.r (σ g) (σ a) (σ (V 0)) :=
    (evalReal D.S.r (0 : Fin 3) 1 2 (σ ∘ ![g,a,V 0])).mp
      ((el (Core.eval 0 1 (2 : Fin 3)) ![g,a,V 0]).mp
        ((evalReal A.S.r _ _ _ _).mpr hx))
  have e0 : σ (V 0) = W 0 := D.ext _ _ fun z =>
    (levelRank D.wf ord' hv D.images D.inj _ _ mg z).trans
      (by simpa using (r 0 z).symm)
  have h := (exactPowerReal D (σ ∘ ![V 0,V 1])).mp
    ((el exactPower _).mp ((exactPowerReal A ![V 0,V 1]).mpr l.power))
  change ∀ x, D.S.r x (σ (V 1)) ↔ Sub D.S.r x (σ (V 0)) at h
  rw [e0] at h
  exact D.ext _ _ fun z => (h z).trans (r.power z).symm
end LevelsTransfer

section CodingTransport
open CopyCut.SegmentTruth
variable {X : Type u} {r : X → X → Prop} {a : X}

private theorem pairCompare (o : IsOrdinal r a) (x y i j : Below r a) :
    (x = i ∧ y = j) ∨ PairBefore r x.val y.val i.val j.val ∨
      PairBefore r i.val j.val x.val y.val := by
  let _ : Nonempty X := ⟨a⟩
  obtain ⟨_,_,_,tri,_⟩ := (ordinalRealize r (fun _ => a) ()).2.1.mp o
  have mx (u v : Below r a) : ∃ w : Below r a, Maximum r u.val v.val w.val := by
    rcases tri _ u.property _ v.property with h|h|h
    · exact ⟨u,.inl ⟨rfl,.inl h.symm⟩⟩
    · exact ⟨v,.inr ⟨rfl,h⟩⟩
    · exact ⟨u,.inl ⟨rfl,.inr h⟩⟩
  obtain ⟨w,p⟩ := mx x y
  obtain ⟨z,q⟩ := mx i j
  have l (h : r w.val z.val ∨ (w.val = z.val ∧
      (r x.val i.val ∨ (x.val = i.val ∧ r y.val j.val)))) :
      PairBefore r x.val y.val i.val j.val := ⟨_,_,p,q,h⟩
  have g (h : r z.val w.val ∨ (z.val = w.val ∧
      (r i.val x.val ∨ (i.val = x.val ∧ r j.val y.val)))) :
      PairBefore r i.val j.val x.val y.val := ⟨_,_,q,p,h⟩
  rcases tri _ w.property _ z.property with e|h|h
  · rcases tri _ x.property _ i.property with f|h|h
    · rcases tri _ y.property _ j.property with k|h|h
      · exact .inl ⟨Subtype.ext f,Subtype.ext k⟩
      · exact .inr (.inl (l (.inr ⟨e,.inr ⟨f,h⟩⟩)))
      · exact .inr (.inr (g (.inr ⟨e.symm,.inr ⟨f.symm,h⟩⟩)))
    · exact .inr (.inl (l (.inr ⟨e,.inl h⟩)))
    · exact .inr (.inr (g (.inr ⟨e.symm,.inl h⟩)))
  · exact .inr (.inl (l (.inl h)))
  · exact .inr (.inr (g (.inl h)))

theorem codingFromValid (o : IsOrdinal r a) {e : X → X → X → Prop} (v : Valid r a e) :
    ∃ C : Coding r a, ∀ x y z : Below r a, e x.val y.val z.val ↔ C.pair x y = z := by
  let _ : Nonempty X := ⟨a⟩
  obtain ⟨_,_,irr,tri,_⟩ := (ordinalRealize r (fun _ => a) ()).2.1.mp o
  have tot (x y : Below r a) : ∃ z : Below r a, e x.val y.val z.val := by
    obtain ⟨z,hz,h⟩ := v.1 _ x.property _ y.property
    exact ⟨⟨z,hz⟩,h⟩
  choose p hp using tot
  have ord (x y i j) := v.2.2 _ x.property _ y.property _ (p x y).property
    _ i.property _ j.property _ (p i j).property (hp x y) (hp i j)
  have test (x y z : Below r a) : e x.val y.val z.val ↔ p x y = z := by
    refine ⟨fun h => ?_,by rintro rfl; exact hp _ _⟩
    have no := mt (ord x y x y).mpr (irr _ (p x y).property)
    rcases tri _ (p x y).property _ z.property with k|k|k
    · exact Subtype.ext k
    · exact (no ((v.2.2 _ x.property _ y.property _ (p x y).property
        _ x.property _ y.property _ z.property (hp x y) h).mp k)).elim
    · exact (no ((v.2.2 _ x.property _ y.property _ z.property
        _ x.property _ y.property _ (p x y).property h (hp x y)).mp k)).elim
  refine ⟨⟨o,p,?_,?_,ord⟩,test⟩
  · intro z
    obtain ⟨x,hx,y,hy,h⟩ := v.2.1 _ z.property
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,(test _ _ _).mp h⟩
  · intro x y i j h
    rcases pairCompare o x y i j with k|k|k
    · exact k
    · have m := (ord x y i j).mpr k
      rw [h] at m
      exact (irr _ (p i j).property m).elim
    · have m := (ord i j x y).mpr k
      rw [h] at m
      exact (irr _ (p i j).property m).elim

theorem moveExtender {B : Base M.X Q.X} {G : Base N.X P.X}
    {π : Q.X → P.X} {σ : M.X → N.X} (sq : Square B G π σ)
    (E : Extender (supplier B)) :
    ∃ I : Extender (supplier G), I.graph = σ E.graph := by
  obtain ⟨I,g⟩ := Image.movedShort sq E
  refine ⟨⟨I,σ E.graph,g,?_⟩,rfl⟩
  exact (DescentExtender.completeReal sq.supply' g).mp
    ((Image.moveThree sq _ E.graph).mp
      ((DescentExtender.completeReal sq.supply E.codes).mpr E.complete))
end CodingTransport

theorem copyFromComparison {t : OmegaTree.{u}} {a : ∀ i, t.Act i} {h : Hull.{u}}
    {C : Diagram.{u} t.parent} {n : ℕ} (H : Prefix C n)
    (mark : t.Marked) (acts : ∀ i, t.At i (a i)) (T : Truncation t a) (L : T.D.Lifts C h)
    (margin : ∀ z : ZFSet.{u}, z.rank < (C.κ n).rank + Ordinal.omega0 →
      (z ∈ (C.B n).set ↔ z ∈ (C.B (t.parent n)).set))
    (available : ∀ W, RankTower (C.B n) (C.a n).B.κ W →
      CopyCut.Available (C.a n).E.toShort (W 1))
    (cover : ∀ x, ((C.B n).val x).rank < (C.ρ n).rank → (C.B n).val x ∈ (C.U n).set)
    (S : Model.{u}) (F : Active (H.P n).S (H.P (t.parent n)).S S.S)
    (cut : H.σ (t.parent n) (C.a n).B.cut = F.B.cut)
    (crit : H.σ n (C.a n).B.κ = F.B.κ)
    (supp : H.σ n (C.a n).B.support = F.B.support)
    (nice : F.Nice) (graphEq : F.E.graph = H.σ n (C.a n).E.graph) :
    Nonempty (Copy H) := by
  have le := PadCompression.bound (t.step n trivial)
  have small := markedCollapse mark acts T L n
  have sq := prefixSquare H le small F.B F.supply F.parent cut crit supp
  obtain ⟨D,dr,dv,dw,lev⟩ := comparisonStep _ _ _ (C.a n) (C.supply n) (C.parent n) margin
  have hn := moveLocal (H.elem n le_rfl) (C.supply n)
  have hp := moveLocal (H.elem _ le) (C.parent n)
  have same := sharedCritical mark acts T L H
  rw [supp] at hn
  rw [cut] at hp
  rw [crit] at same
  obtain ⟨E,er,ev,ew,_⟩ := comparisonStep (H.P n) (H.P (t.parent n)) S F hn hp same
  have level : H.σ n (D.W 1) = E.W 1 := by
    rw [← crit] at ew
    have lt : (C.B n).S.r (C.a n).B.κ (C.a n).B.support := by
      rw [← (C.a n).supply]; exact (C.a n).B.lt
    exact moveTowerOne (A := C.B n) (D := H.P n) (H.elem n le_rfl)
      (C.supply n) (C.nice n).1
      ((inaccessibleIff (A := C.B n) (P := H.P n) (H.elem n le_rfl) _).mp (C.nice n)).1 lt dw ew
  apply assembleCopy H S F mark acts T L sq nice graphEq
  intro k _ names
  refine throughOfSteps H S F sq graphEq D E level ?_ (available _ dw) lev cover k names
  rw [dr,er,(C.a n).parent]
  intro x y e low
  apply prefixEqual H le e
  intro lt
  obtain ⟨c,_⟩ := alignBase (A := C.B n) (D := C.B (t.parent n))
    (C.a n).supply (C.a n).parent
  have bound := (dv 4 x).mp low
  rw [c] at bound
  exact bound.trans (finiteRoom _ (C.nice _) (C.supply _) (ZFSet.rank_lt_of_mem (small lt)) 4)

section NewBase
open private dataF dataR supplyData commonCut from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentBase

private theorem pairBeforeValues (A : Model.{u}) (x y z w : A.S.X) :
    PairBefore A.S.r x y z w ↔
      PairBefore (fun a b => a ∈ b) (A.val x) (A.val y) (A.val z) (A.val w) := by
  have mx (a b c) : Maximum A.S.r a b c ↔
      Maximum (fun i j => i ∈ j) (A.val a) (A.val b) (A.val c) := by
    simp only [Maximum,memCollapse A.images A.inj,A.inj.eq_iff]
  constructor
  · rintro ⟨a,b,ma,mb,h⟩
    exact ⟨_,_,(mx _ _ _).mp ma,(mx _ _ _).mp mb,by
      simpa only [memCollapse A.images A.inj,A.inj.eq_iff] using h⟩
  · rintro ⟨a,b,ma,mb,h⟩
    have pre {a x y} (m : Maximum (fun i j => i ∈ j) (A.val x) (A.val y) a) :
        ∃ i, a = A.val i := m.elim (fun l => ⟨_,l.1⟩) (fun l => ⟨_,l.1⟩)
    obtain ⟨a,rfl⟩ := pre ma
    obtain ⟨b,rfl⟩ := pre mb
    exact ⟨a,b,(mx _ _ _).mpr ma,(mx _ _ _).mpr mb,by
      simpa only [memCollapse A.images A.inj,A.inj.eq_iff] using h⟩

theorem sameCoding {A D : Model.{u}} {k : A.S.X} {c : D.S.X}
    (K : Coding A.S.r k) (o : IsOrdinal D.S.r c)
    (l : Below A.S.r k ≃ Below D.S.r c)
    (hl : ∀ i, D.val (l i).val = A.val i.val) :
    ∃ G : Coding D.S.r c, ∀ i j, l (K.pair i j) = G.pair (l i) (l j) := by
  let g (i j) := l (K.pair (l.symm i) (l.symm j))
  have test (i j) : g (l i) (l j) = l (K.pair i j) := by simp [g]
  refine ⟨⟨o,g,?_,?_,?_⟩,fun i j => (test i j).symm⟩
  · intro x
    obtain ⟨i,rfl⟩ := l.surjective x
    obtain ⟨a,b,rfl⟩ := K.onto i
    exact ⟨_,_,test _ _⟩
  · intro x y i j h
    obtain ⟨p,q⟩ := K.inj _ _ _ _ (l.injective h)
    exact ⟨l.symm.injective p,l.symm.injective q⟩
  · intro x y i j
    obtain ⟨x,rfl⟩ := l.surjective x
    obtain ⟨y,rfl⟩ := l.surjective y
    obtain ⟨i,rfl⟩ := l.surjective i
    obtain ⟨j,rfl⟩ := l.surjective j
    rw [test,test,← memCollapse D.images D.inj,hl,hl,memCollapse A.images A.inj,K.order,
      pairBeforeValues A,pairBeforeValues D,hl,hl,hl,hl]

theorem newBase (A D : Model.{u}) {B : Base M.X Q.X} (Z : SupportFragment B)
    {σ : M.X → A.S.X} (el : SetTheory.elementary B.r A.S.r σ)
    {c : D.S.X} (hc : D.val c = A.val (σ B.κ)) (oc : IsOrdinal D.S.r c) :
    ∃ G : Base A.S.X D.S.X, G.r = A.S.r ∧ G.s = D.S.r ∧ c = G.cut ∧
      σ B.κ = G.κ ∧ σ B.support = G.support := by
  have ok : IsOrdinal A.S.r (σ B.κ) :=
    (elementaryFinite el (Core.ordinal ()) (fun _ => B.κ)).mp B.small.ord
  have os : IsOrdinal A.S.r (σ B.support) :=
    (elementaryFinite el (Core.ordinal ()) (fun _ => B.support)).mp B.large.ord
  have lt : A.S.r (σ B.κ) (σ B.support) := (el (Core.mem (0 : Fin 2) 1) ![B.κ,B.support]).mp B.lt
  have incl := SeedOrdinal.transitive os _ lt
  have dat := (el dataF _).mp (supplyData Z).1
  obtain ⟨f,g,vk,vr,w,hw⟩ := (dataR _ _).mp dat
  obtain ⟨K,readK⟩ := codingFromValid ok vk
  obtain ⟨R,readR⟩ := codingFromValid os vr
  obtain ⟨l,hl⟩ := commonCut hc
  obtain ⟨G,hG⟩ := sameCoding K oc l hl
  have code : R.coded := by
    refine ⟨w,fun p z => (hw p z).trans ?_⟩
    constructor
    · rintro ⟨hz,x,hx,y,hy,u,v⟩
      exact ⟨⟨x,hx⟩,⟨y,hy⟩,u,congrArg Subtype.val ((readR _ _ ⟨z,hz⟩).mp v)⟩
    · rintro ⟨x,y,u,rfl⟩
      exact ⟨(R.pair x y).property,_,x.property,_,y.property,u,(readR x y _).mpr rfl⟩
  refine ⟨⟨A.S.r,D.S.r,σ B.κ,σ B.support,c,lt,K,R,code,G,incl,l,?_,hG,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  · intro i j
    rw [← memCollapse D.images D.inj,hl,hl,memCollapse A.images A.inj]
  · intro i j
    let u (x : Below A.S.r (σ B.κ)) : Below A.S.r (σ B.support) :=
      ⟨x.val,incl _ x.property⟩
    exact (congrArg Subtype.val ((readR (u i) (u j) (u (K.pair i j))).mp
      ((readK i j _).mpr rfl))).symm

theorem copiedStep {t : OmegaTree.{u}} {a : ∀ i, t.Act i} {h : Hull.{u}}
    {C : Diagram.{u} t.parent} {n : ℕ} (H : Prefix C n)
    (mark : t.Marked) (acts : ∀ i, t.At i (a i)) (T : Truncation t a) (L : T.D.Lifts C h) :
    ∃ (S : Model.{u}) (F : Active (H.P n).S (H.P (t.parent n)).S S.S),
      H.σ (t.parent n) (C.a n).B.cut = F.B.cut ∧ H.σ n (C.a n).B.κ = F.B.κ ∧
      H.σ n (C.a n).B.support = F.B.support ∧ F.E.graph = H.σ n (C.a n).E.graph := by
  have le := PadCompression.bound (t.step n trivial)
  have small := markedCollapse mark acts T L n
  have eq := (alignBase (A := C.B n) (D := C.B (t.parent n))
    (C.a n).supply (C.a n).parent).1
  have ec := prefixEqual H le eq fun lt => by
    rw [eq]
    exact ZFSet.rank_lt_of_mem (small lt)
  have oc : IsOrdinal (C.B (t.parent n)).S.r (C.a n).B.cut := by
    rw [← (C.a n).parent]; exact (C.a n).B.ground.ord
  obtain ⟨G,r,s,cut,crit,supp⟩ := newBase (M := (C.B n).S) (Q := (C.B (t.parent n)).S)
    (H.P n) (H.P (t.parent n)) (localSupport (C.a n).supply (C.supply n))
    (σ := H.σ n) (by rw [(C.a n).supply]; exact H.elem n le_rfl) ec
    ((elementaryFinite (H.elem _ le) (Core.ordinal ()) (fun _ => (C.a n).B.cut)).mp oc)
  have sq := prefixSquare H le small G r s cut crit supp
  have lp := moveLocal (H.elem _ le) (C.parent n)
  rw [cut] at lp
  have fr := transportedFragment (M := (C.B n).S) (Q := (C.B (t.parent n)).S)
    (N := (H.P n).S) (P := (H.P (t.parent n)).S) sq (C.a n).fragment s (Model.wf _) lp
  obtain ⟨E,e⟩ := moveExtender (M := (C.B n).S) (Q := (C.B (t.parent n)).S)
    (N := (H.P n).S) (P := (H.P (t.parent n)).S) sq (C.a n).E
  obtain ⟨S,F,b,g⟩ := formUltrapower _ _ G r s sq.target fr E (H.closed n le_rfl) lp
  exact ⟨S,F,by rw [b,cut],by rw [b,crit],by rw [b,supp],g.trans e⟩
end NewBase

section TreeFacts
variable {t : OmegaTree.{u}} {a : ∀ i, t.Act i} {C : Diagram.{u} t.parent} {h : Hull.{u}}

theorem fullPast (nice : t.Nice) (mark : t.Marked) (acts : ∀ i, t.At i (a i))
    (zfc : ∀ i, SetTheory.models (t.M i).r Core.ZFC) (good : ∀ i, Good (t.M i)) :
    ∀ n, Past t n := by
  intro n
  induction n with
  | zero => intro i hi; exact (Nat.not_lt_zero _ hi).elim
  | succ n prev =>
    have common := sharedAtJump t nice mark prev (fun _ _ => trivial) (fun i _ => good i)
      (a n) (acts n) (PadCompression.bound (t.step n trivial))
    have later := FiniteClosure.agreement (a n) (nice.1 _ _ (acts n)) (good _) (good _)
      (localOfZFC (zfc n) _) (localOfZFC (zfc _) _) common
    intro i hi b hb
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | lt
    · obtain ⟨_,e⟩ := hb
      obtain ⟨_,f⟩ := acts i
      rw [Option.some.inj (e.symm.trans f)]
      exact later
    · exact commonTrans (good _) (nice.1 _ _ hb).1.1 (nice.2 _ _ lt _ _ hb (acts n))
        (prev _ lt _ hb) later

theorem segmentNice (nice : t.Nice) (acts : ∀ i, t.At i (a i))
    (zfc : ∀ i, SetTheory.models (t.M i).r Core.ZFC) (good : ∀ i, Good (t.M i))
    (T : Truncation t a) (n : ℕ) : (T.D.a n).Nice := by
  obtain ⟨s,hs,sb,_⟩ := T.room n
  obtain ⟨eg,ek,er,_⟩ := T.data n
  refine ⟨T.D.nice n,CopyMissingSegment.restrict (a n) (T.D.a n) (nice.1 _ _ (acts n))
    (zfc n) (good n) ⟨(T.D.B n).wf,(T.D.B n).ext,(T.closed n).1⟩ (T.D.supply n)
    (supplierFragment (A := T.D.B n) (D := T.D.B (t.parent n)) (T.D.a n).supply
      (T.D.supply n)) _ _ (T.images n) (T.D.B n).images (T.inj n) (T.D.B n).inj
    _ (T.regular n).1 _ hs sb ?_ ek er eg⟩
  intro z
  rw [← ZFSet.mem_range]
  exact T.base n z

theorem liftSupplier {p : ℕ → ℕ} {D C : Diagram.{u} p} (L : D.Lifts C h) (n : ℕ) :
    ∃ σ : (C.B n).S.X → (D.B n).S.X, SetTheory.elementary (C.B n).S.r (D.B n).S.r σ ∧
      σ (C.a n).B.κ = (D.a n).B.κ ∧ σ (C.a n).B.support = (D.a n).B.support ∧
      σ (C.a n).E.graph = (D.a n).E.graph := by
  obtain ⟨_,σ,el,l⟩ := DescentDiagram.restriction (L n).1
  exact ⟨σ,el,(D.B n).inj ((l _).functional (L n).2.2.2.1),
    (D.B n).inj ((l _).functional (L n).2.2.2.2.1),
    (D.B n).inj ((l _).functional (L n).2.2.1)⟩

theorem collapsedNice (T : Truncation t a) (L : T.D.Lifts C h)
    (n : ℕ) (nice : (T.D.a n).Nice) : (C.a n).Nice := by
  obtain ⟨σ,el,hk,hs,hg⟩ := liftSupplier L n
  exact ⟨C.nice n,(CopyMissingElementary.transfer (C.a n) (T.D.a n)
    (C.supply n) (T.D.supply n) σ el hk hs hg).mpr nice.2⟩

theorem prefixNice {n : ℕ} (H : Prefix C n) (nice : (C.a n).Nice)
    (S : Model.{u}) (F : Active (H.P n).S (H.P (t.parent n)).S S.S)
    (crit : H.σ n (C.a n).B.κ = F.B.κ) (supp : H.σ n (C.a n).B.support = F.B.support)
    (ge : F.E.graph = H.σ n (C.a n).E.graph) : F.Nice := by
  have hn := moveLocal (H.elem n le_rfl) (C.supply n)
  have hi := (inaccessibleIff (A := C.B n) (P := H.P n) (H.elem n le_rfl) _).mp (C.nice n)
  rw [supp] at hn hi
  exact ⟨hi,(CopyMissingElementary.transfer (C.a n) F (C.supply n) hn _ (H.elem n le_rfl)
    crit supp ge.symm).mp nice.2⟩

theorem increasing (nice : t.Nice) (acts : ∀ i, t.At i (a i))
    (T : Truncation t a) {i j} (lt : i < j) : T.D.ρ i ∈ T.D.ρ j := by
  have oi := (nice.1 i _ (acts i)).1.1
  have oj := (nice.1 j _ (acts j)).1.1
  rw [(T.data i).2.2.1,(T.data j).2.2.1]
  exact ((ordinalCollapse oi (T.images i)).rank_lt_iff_mem
    (ordinalCollapse oj (T.images j))).mp
      (rankSmaller oi (nice.2 _ _ lt _ _ (acts i) (acts j)) (T.images i) (T.images j))

theorem segmentSame (nice : t.Nice) (acts : ∀ i, t.At i (a i)) (T : Truncation t a)
    (past : ∀ n, Past t n) {i j} (lt : i < j) :
    SameBelow (T.D.B i) (T.D.B j) (T.D.ρ i) := by
  have room (l) : (T.D.ρ l).rank < (T.c l (T.β l)).rank := by
    obtain ⟨s,hs,sb,_⟩ := T.room l
    rw [(T.data l).2.2.1]
    exact ZFSet.rank_lt_of_mem ((T.images _ _ _).mpr
      ⟨_,(T.regular l).1.1.1 _ sb _ hs.2.2.1,rfl⟩)
  intro z hz
  rw [T.base,T.base]
  have small := (hz.trans (ZFSet.rank_lt_of_mem (increasing nice acts T lt))).trans (room j)
  simp only [and_iff_left small,and_iff_left (hz.trans (room i))]
  exact past j i lt _ (acts i) _ _ (T.images i) (T.images j) z
    (by rw [add_zero,← (T.data i).2.2.1]; exact hz)

/-- The elementarity argument for rank comparison uses a hierarchy indexed
by the indicated ordinal. Local collection on any larger support suffices. -/
theorem liftBelow {A D : Model.{u}} {σ : A.S.X → D.S.X}
    (el : SetTheory.elementary A.S.r D.S.r σ) {r d : A.S.X}
    (loc : LocalTheory A.S d) (ord : IsOrdinal A.S.r r) (incl : Core.setIncl A.S.r r d)
    (x : A.S.X) :
    (A.val x).rank < (A.val r).rank ↔ (D.val (σ x)).rank < (D.val (σ r)).rank := by
  obtain ⟨V,y,hv,hy⟩ := buildLevel A r ⟨loc.1,subInstances A loc incl⟩ ord
  obtain ⟨V',y'⟩ := mapLevel (M := A.S) (N := D.S) el hv hy
  have o : IsOrdinal D.S.r (σ r) := (elementaryFinite el (Core.ordinal ()) (fun _ => r)).mp ord
  rw [← levelSpec A ord hv hy,← levelSpec D o V' y']
  exact el (Core.mem (0 : Fin 2) 1) ![x,y]

theorem collapsedSame (nice : t.Nice) (acts : ∀ i, t.At i (a i)) (T : Truncation t a)
    (L : T.D.Lifts C h) (past : ∀ n, Past t n) {i j} (lt : i < j) :
    SameBelow (C.B i) (C.B j) (C.ρ i) := by
  have inc := ((L i).2.2.2.2.1.member (L j).2.2.2.2.1).mpr (increasing nice acts T lt)
  have same := segmentSame nice acts T past lt
  intro z hz
  constructor
  · intro m
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp m
    obtain ⟨_,σ,e,f⟩ := DescentDiagram.restriction (L i).1
    have low := (liftBelow e (C.supply i) (C.nice i).1 (fun _ => id) x).mp hz
    rw [(f _).functional (L i).2.2.2.2.1] at low
    exact ((f x).member (L j).1).mpr ((same _ low).mp (ZFSet.mem_range_self _))
  · intro m
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp m
    obtain ⟨r,hr,er⟩ := ((C.B j).images _ _).mp inc
    obtain ⟨_,σ,e,f⟩ := DescentDiagram.restriction (L j).1
    have o : IsOrdinal (C.B j).S.r r := (ordinalRealize _ (fun _ => r) ()).2.1.mpr
      (ordMember ((ordinalRealize _ (fun _ => (C.a j).B.support) ()).2.1.mp (C.nice j).1) hr)
    have low := (liftBelow e (C.supply j) o (SeedOrdinal.transitive (C.nice j).1 _ hr) x).mp
      (by rw [er]; exact hz)
    have lr : h.Lifts ((C.B j).val r) (T.D.ρ i) := er.symm ▸ (L i).2.2.2.2.1
    rw [(f _).functional lr] at low
    exact ((f x).member (L i).1).mpr ((same _ low).mpr (ZFSet.mem_range_self _))

theorem sourceMargin (nice : t.Nice) (mark : t.Marked) (acts : ∀ i, t.At i (a i))
    (T : Truncation t a) (L : T.D.Lifts C h) (past : ∀ n, Past t n) (n : ℕ) :
    ∀ z : ZFSet.{u}, z.rank < (C.κ n).rank + Ordinal.omega0 →
      (z ∈ (C.B n).set ↔ z ∈ (C.B (t.parent n)).set) := by
  intro z hz
  rcases (PadCompression.bound (t.step n trivial)).eq_or_lt with eq|lt
  · rw [eq]
  have sm := ZFSet.rank_lt_of_mem (markedCollapse mark acts T L n lt)
  have bound : (C.κ n).rank + Ordinal.omega0 ≤ (C.ρ (t.parent n)).rank := by
    apply (Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0).mpr
    intro d hd
    obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp hd
    exact (finiteRoom _ (C.nice _) (C.supply _) sm m).le
  exact (collapsedSame nice acts T L past lt _ (hz.trans_le bound)).symm
end TreeFacts

section CardinalBridge
open Core Reflection ExtenderTruth.Codes
open private Hartogs.inverse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private selfCof selfCard realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private realInitial realOmegaSet realRegular realTwo realMaps allMaps initialTwo mapsTo
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

variable (A : Model.{u}) {r : A.S.X}

theorem cofinalitySelf (Z : SetTheory.models A.S.r Core.ZFC) (ia : Inaccessible A.S r) :
    isCofinality A.S.r r r := by
  have card := Cuts.initialOfInaccessible ia
  refine ⟨⟨r,selfCof card.1,selfCard (Cuts.zf Z) card⟩,?_⟩
  rintro i hi ⟨a,co,c⟩
  obtain ⟨f,hf,ran,inj⟩ := c.2.1
  obtain ⟨g,hg,ev⟩ := Hartogs.inverse (Cuts.zf Z) ran inj
  obtain ⟨b,hb,bound⟩ := ia.2.2.1 i hi g hg fun x y _ v =>
    co.2.1 _ ((hf.1.1 _).mpr ⟨x,(ev x y).mp v⟩)
  obtain ⟨y,hy,h⟩ := co.2.2 b hb
  obtain ⟨x,hx⟩ := (hf.1.1 y).mp hy
  have yb := bound x y ((ran x).mpr ⟨_,hx⟩) ((ev _ _).mpr hx)
  rcases h with l|rfl
  · exact A.wf.irrefl.irrefl _ ((ordMember card.1 hb).1 _ yb _ l)
  · exact A.wf.irrefl.irrefl _ yb

/-- The graphs of maps between two small ordinals have all their pairs in
a single bounded level. An enumeration there converts an injection into the
function space into an injection into a small power set. -/
theorem smallFunctions (ia : Inaccessible A.S r) (loc : LocalTheory A.S r)
    (sr : SmallRanks A.S r A.val) {i t F : A.S.X} (hi : A.S.r i r) (ht : A.S.r t r)
    (hf : ∀ f, A.S.r f F ↔ mapsTo A.S.r i t f) :
    ¬injectsInto A.S.r r F := by
  let b := max (A.val i).rank (A.val t).rank
  have lt : b < (A.val r).rank := max_lt
    (ZFSet.rank_lt_of_mem ((memCollapse A.images A.inj).mpr hi))
    (ZFSet.rank_lt_of_mem ((memCollapse A.images A.inj).mpr ht))
  obtain ⟨d,g,hd,hg,_,ran⟩ := sr _ (finiteRoom A ia loc lt 2)
  apply Local.noInjection (Local.opsOf A.ext loc) ia (a := F)
  refine ⟨d,hd,graphValue A.S.r g,graphC _ _,?_,?_⟩
  · exact fun j x y hx hy => (hg.1.2 j ((hg.1.1 j).mpr ⟨_,hx⟩)).unique hx hy
  intro f m p hp
  obtain ⟨gf,values⟩ := (hf f).mp m
  obtain ⟨x,hx,y,hxy⟩ := gf.2 _ hp
  obtain ⟨z,hz,v⟩ := values x hx
  have yz := (gf.1.2 x hx).unique (show graphValue A.S.r f x y from ⟨p,hp,hxy⟩) v
  subst y
  have bx : (A.val x).rank < b := (ZFSet.rank_lt_of_mem
    ((memCollapse A.images A.inj).mpr hx)).trans_le (le_max_left _ _)
  have bz : (A.val z).rank < b := (ZFSet.rank_lt_of_mem
    ((memCollapse A.images A.inj).mpr hz)).trans_le (le_max_right _ _)
  have low : (A.val p).rank < b + (↑(2 : ℕ) : Ordinal.{u}) := by
    rw [(pairCollapse A.images A.inj).mp hxy,ZFSet.pair,ZFSet.rank_pair,
      ZFSet.rank_singleton,ZFSet.rank_pair]
    have a : Order.succ (A.val x).rank ≤ b := Order.succ_le_of_lt bx
    have c : Order.succ (A.val z).rank ≤ b := Order.succ_le_of_lt bz
    change _ < b + (↑(1 + 1 : ℕ) : Ordinal.{u})
    rw [Nat.cast_add,Nat.cast_one,← add_assoc,← Order.succ_eq_add_one,← Order.succ_eq_add_one]
    exact (max_le (Order.succ_le_succ a) (Order.succ_le_succ (max_le a c))).trans_lt
      (Order.lt_succ _)
  obtain ⟨j,vj⟩ := ran _ low
  exact ⟨j,(hg.1.1 _).mpr ⟨_,vj⟩,vj⟩

theorem inaccessibleFormula (Z : SetTheory.models A.S.r Core.ZFC)
    (ia : Inaccessible A.S r) (C : Coding A.S.r r) (cg : C.coded) :
    Core.satisfies A.S.r (Core.stronglyInaccessible ()) (fun _ => r) := by
  have loc := localOfZFC Z r
  have sr := Local.smallRanks A.wf A.ext loc ia C cg A.images A.inj
  have ac := Z Core.choiceAx (.inl rfl)
  have H := Cuts.zf Z
  have card := Cuts.initialOfInaccessible ia
  obtain ⟨w,hw,wr⟩ := ia.2.1
  have sub := card.1.1 _ wr
  let _ := Core.interpret A.S.r
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,Core.strongLimit,
    Core.twoPower,Core.cardinalPow,Core.bex,Core.ball,existClause,univClause,
    Formula.realize_inf,Formula.realize_imp,memReal,realRegular,realOmegaSet,realInitial,
    realTwo,realMaps,realCard,Option.elim,and_assoc]
  refine ⟨card,⟨w,hw,sub⟩,cofinalitySelf A Z ia,⟨w,wr,hw⟩,card,?_⟩
  intro i hi ii
  obtain ⟨z,zw,hz⟩ := hw.1.1
  obtain ⟨o,ow,ho⟩ := hw.1.2 z zw
  obtain ⟨t,tw,ht⟩ := hw.1.2 o ow
  have two : twoSet A.S.r z o t := by
    intro x
    rw [ht,ho,or_iff_right (hz x)]
  have it := initialTwo H (ordMember card.1 (sub t tw)) hz ho two
  obtain ⟨F,hF⟩ := allMaps H i t
  obtain ⟨m,⟨cm,_⟩,_⟩ := cardinalExists _ H ac F
  have no := smallFunctions A ia loc sr hi (sub t tw) hF
  have ord := (cardinalComparison _ H r F r m (selfCard H card) cm).1
  have lt : A.S.r m r := by
    rcases (ordinalComparison _ H m r cm.1 card.1).1 with e|e|e
    · exact e
    · exact (no (ord.mpr (.inr e.symm))).elim
    · exact (no (ord.mpr (.inl e))).elim
  exact ⟨m,lt,t,⟨o,⟨z,hz,ho⟩,ht⟩,it,ii,F,hF,cm⟩
end CardinalBridge

section Hierarchy
open Core Core.ClassRec
open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

variable {A : Model.{u}} {R V : A.S.X → A.S.X → Prop}

/-- Compare the internal rank relation with the external rank test. -/
theorem internalBelow (Z : modelsZF A.S.r) (ranks : Rank.ranks A.S.r R)
    (x y) (xy : R x y) (b) (ob : isOrdSet A.S.r b) :
    A.S.r y b ↔ (A.val x).rank < (A.val b).rank := by
  induction b using A.wf.induction generalizing x y with
  | h b ih =>
    obtain ⟨oy,_,_,bound⟩ := ranks.2 x y xy
    rw [ZFSet.lt_rank_iff]
    constructor
    · intro yb
      refine ⟨_,(memCollapse A.images A.inj).mpr yb,ZFSet.rank_le_iff.mpr ?_⟩
      intro z hz
      obtain ⟨i,hi,rfl⟩ := (A.images _ _).mp hz
      obtain ⟨w,hw⟩ := (ranks.1 i).exists
      exact (ih y yb i w hw oy).mp ((bound y oy).mp (fun _ => id) _ hi _ hw)
    · rintro ⟨z,hz,le⟩
      obtain ⟨d,hd,rfl⟩ := (A.images _ _).mp hz
      have od := ordMember ob hd
      have sub := (bound d od).mpr fun i hi w hw => (ih d hd i w hw od).mpr
        ((ZFSet.rank_lt_of_mem ((memCollapse A.images A.inj).mpr hi)).trans_le le)
      rcases (ordinalComparison _ Z _ _ oy od).2.2.2.1.mp sub with lt|rfl
      · exact ob.1 _ hd _ lt
      · exact hd

theorem stageAt (Z : modelsZF A.S.r) (hh : Core.hierarchy A.S.r R V)
    {a : A.S.X} (oa : isOrdSet A.S.r a) {b}
    (mem : ∀ x, A.S.r x b ↔ (A.val x).rank < (A.val a).rank) : V a b := by
  obtain ⟨d,hd⟩ := (hh.2.2.1 a oa).exists
  suffices b = d by rwa [this]
  apply A.ext
  intro x
  obtain ⟨y,hy⟩ := (hh.1.1 x).exists
  rw [mem,(hh.2.2.2.1 _ _ hd).2.2.2.2.2 x y hy,internalBelow (A := A) Z hh.1 _ _ hy _ oa]

theorem stageOne (Z : SetTheory.models A.S.r Core.ZFC) (hh : Core.hierarchy A.S.r R V)
    {r k : A.S.X} (ia : Inaccessible A.S r) (lt : A.S.r k r)
    {W} (tower : RankTower A k W) : ∃ α, A.S.r α r ∧ V α (W 1) := by
  have ik := ordMember (Cuts.initialOfInaccessible ia).1 lt
  obtain ⟨α,oα,succ⟩ := HierarchyProof.successorOrd (Cuts.zf Z) ik
  have ha : A.S.r α r := by
    have bd : (A.val α).rank ≤ (A.val k).rank + 1 := by
      apply ZFSet.rank_le_iff.mpr
      intro z hz
      obtain ⟨x,hx,rfl⟩ := (A.images _ _).mp hz
      rw [← Order.succ_eq_add_one,Order.lt_succ_iff]
      rcases (succ x).mp hx with hx|rfl
      · exact (ZFSet.rank_lt_of_mem ((memCollapse A.images A.inj).mpr hx)).le
      · exact le_rfl
    have room := finiteRoom A ia (localOfZFC Z _)
      (ZFSet.rank_lt_of_mem ((memCollapse A.images A.inj).mpr lt)) 1
    rw [Nat.cast_one] at room
    exact (memCollapse A.images A.inj).mp (((Cuts.ordImage A.images oα).rank_lt_iff_mem
      (ordinalCollapse ia.1 A.images)).mp (bd.trans_lt room))
  have h0 : V k (W 0) := stageAt (A := A) (Cuts.zf Z) hh ik (by simpa using tower 0)
  obtain ⟨w,hw⟩ := (hh.2.2.1 _ oα).exists
  have eq : W 1 = w := A.ext _ _ fun x =>
    (tower.power x).trans (((hh.2.2.2.1 _ _ h0).2.2.1 α w hw succ x).symm)
  exact ⟨α,ha,eq.symm ▸ hw⟩

/-- The range is the entire rank set and inclusion preserves all members.
This presentation permits arbitrary choices of the carriers in a truncation. -/
theorem segmentInclusion {D : Model.{u}} {β : A.S.X}
    (L : Segments.Level A β)
    (cut : ∀ z, z ∈ D.set ↔ ∃ x, A.val x = z ∧ z.rank < (A.val β).rank) :
    ∃ i : D.S.X → A.S.X, (∀ x, A.val (i x) = D.val x) ∧
      DomainCopy.Diagram D.S.r A.S.r (fun x y => i x = y) ∧
      ∀ x, A.S.r x L.V ↔ ∃ y, i y = x := by
  have total (x : D.S.X) : ∃ y, A.val y = D.val x := by
    obtain ⟨y,hy,_⟩ := (cut _).mp (ZFSet.mem_range_self x)
    exact ⟨y,hy⟩
  choose i hi using total
  have link (x y) : i x = y ↔ EqualValue D A x y := by
    rw [← A.inj.eq_iff,hi]
    rfl
  have rel : (fun x y => i x = y) = EqualValue D A :=
    funext fun x => funext fun y => propext (link x y)
  refine ⟨i,hi,by rw [rel]; exact commonDiagram D A,?_⟩
  intro x
  rw [L.mem]
  constructor
  · intro low
    obtain ⟨y,hy⟩ := ZFSet.mem_range.mp ((cut _).mpr ⟨x,rfl,low⟩)
    exact ⟨y,(link y x).mpr hy⟩
  · rintro ⟨y,rfl⟩
    rw [hi]
    obtain ⟨_,_,h⟩ := (cut _).mp (ZFSet.mem_range_self y)
    exact h

theorem segmentTower {D : Model.{u}} {β : A.S.X}
    (cut : ∀ z, z ∈ D.set ↔ ∃ x, A.val x = z ∧ z.rank < (A.val β).rank)
    {i : D.S.X → A.S.X} (hi : ∀ x, A.val (i x) = D.val x)
    {k : A.S.X} {l : D.S.X} (ek : D.val l = A.val k)
    {V W} (v : RankTower D l V) (w : RankTower A k W)
    (lt : (A.val k).rank + 1 ≤ (A.val β).rank) : i (V 1) = W 1 := by
  apply A.inj
  rw [hi]
  apply ZFSet.ext
  intro z
  rw [v.members,w.members,ek,Nat.cast_one]
  refine and_congr_left fun hz => ?_
  rw [cut,Model.set,ZFSet.mem_range]
  exact exists_congr fun x => and_iff_left (hz.trans_le lt)
end Hierarchy

section Calculation

/-- Bound the collapse on the small representatives by the successor of
the support and restrict the graph to the chosen regular segment. -/
theorem segmentCalculation (A D Q U Y : Model.{u}) (F : Active A.S Q.S U.S)
    (E : Active D.S Y.S V) (Z : SetTheory.models A.S.r Core.ZFC)
    (nice : Inaccessible A.S F.B.support) (loc : LocalTheory D.S E.B.support)
    (J : CopyCut.Step F.F F.E.toShort F.rank) (tower : RankTower A F.B.κ J.W)
    {β δ : A.S.X} (reg : Regular A.S β)
    (succ : Core.isSuccessorCardinal A.S.r F.B.support δ) (lt : A.S.r δ β)
    (cut : ∀ z, z ∈ D.set ↔ ∃ x, A.val x = z ∧ z.rank < (A.val β).rank)
    (ek : D.val E.B.κ = A.val F.B.κ) (es : D.val E.B.support = A.val F.B.support)
    (eg : D.val E.E.graph = A.val F.E.graph)
    (W) (tw : RankTower D E.B.κ W) : CopyCut.Available E.E.toShort (W 1) := by
  obtain ⟨L⟩ := Segments.existsLevel (M := A) Z reg
  obtain ⟨i,hi,dg,im⟩ := segmentInclusion (D := D) L cut
  have link {x y} (eq : D.val x = A.val y) : i x = y := A.inj ((hi _).trans eq)
  have dia : DomainCopy.Diagram E.B.r F.B.r (fun x y => i x = y) := by
    rw [E.supply,F.supply]
    exact dg
  obtain ⟨I⟩ := CopyMissingSegment.makeInclusion dia (link ek) (link es)
    (by rw [E.supply]; exact D.wf) (by rw [F.supply]; exact A.ext)
  have repr : Graph F.E.toShort (i E.E.graph) := by rw [link eg]; exact F.E.codes
  have kl : A.S.r F.B.κ F.B.support := F.supply ▸ F.B.lt
  have kb : A.S.r F.B.κ β := reg.1.1.1 _ lt _ (succ.2.1.1.1 _ succ.2.2.1 _ kl)
  have hw := segmentTower (A := A) (D := D) cut hi ek tw tower (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (Segments.Level.lt (M := A) kb))
  obtain ⟨C,cg⟩ : ∃ C : Coding A.S.r F.B.support, C.coded := by
    rw [← F.supply]
    exact ⟨_,F.B.ambientCode⟩
  obtain ⟨r,q,H⟩ := cumulativeHierarchy.{u}
  have hh := H A.S.r (Cuts.zf Z) Fin.elim0
  obtain ⟨α,ha,level⟩ := stageOne (A := A) Z hh nice kl tower
  have atβ := stageAt (A := A) (Cuts.zf Z) hh reg.1.1 L.mem
  obtain ⟨R,tr⟩ := L.limitRank (supplier F.B) F.supply kb
  have fr := supplierFragment (A := D) (D := Y)
    E.supply loc
  refine CopyCut.segment I fr J E.E.codes repr ?_ ?_ ?_ r q ?_ α (W 1) ?_ ?_ hw δ β L.V
    ?_ ?_ ?_ R tr ?_
  · rw [F.supply]; exact Cuts.zf Z
  · rw [F.supply]; exact Z Core.choiceAx (.inl rfl)
  · rw [F.supply]; exact inaccessibleFormula A Z nice C cg
  · rw [F.supply]; exact hh
  · rw [F.supply]; exact ha
  · rw [F.supply]; exact level
  · rw [F.supply]; exact succ
  · rw [F.supply]; exact lt
  · rw [F.supply]; exact atβ
  · rw [F.supply]; exact im

end Calculation

section Reflection
variable {t : OmegaTree.{u}} {a : ∀ i, t.Act i} {C : Diagram.{u} t.parent} {h : Hull.{u}}

theorem originalCalculation (nice : t.Nice) (mark : t.Marked) (acts : ∀ i, t.At i (a i))
    (zfc : ∀ i, SetTheory.models (t.M i).r Core.ZFC) (good : ∀ i, Good (t.M i))
    (past : ∀ n, Past t n) (T : Truncation t a) (n : ℕ)
    (W) (tw : RankTower (T.D.B n) (T.D.a n).B.κ W) :
    CopyCut.Available (T.D.a n).E.toShort (W 1) := by
  let A (i) : Model.{u} := ⟨t.M i,T.c i,T.images i,T.inj i⟩
  have share := sharedAtJump t nice mark (past n) (fun _ _ => trivial) (fun i _ => good i)
    (a n) (acts n) (PadCompression.bound (t.step n trivial))
  have common (z : ZFSet.{u}) (hz : z.rank < (T.c n (a n).B.κ).rank + Ordinal.omega0) :
      z ∈ (A n).set ↔ z ∈ (A (t.parent n)).set := by
    rw [Model.set,Model.set,ZFSet.mem_range,ZFSet.mem_range]
    exact share _ _ (T.images n) (T.images _) z hz
  obtain ⟨J,_,_,tower,_⟩ := comparisonStep (A n) (A (t.parent n)) (A (n+1)) (a n)
    (localOfZFC (zfc n) _) (localOfZFC (zfc _) _) common
  obtain ⟨δ,succ,lt,_⟩ := T.room n
  obtain ⟨eg,ek,es,_⟩ := T.data n
  exact segmentCalculation (A n) (T.D.B n) (A (t.parent n)) (A (n+1)) (T.D.B (t.parent n))
    (a n) (T.D.a n) (zfc n) (nice.1 _ _ (acts n)).1 (T.D.supply n) J tower
    (T.regular n) succ lt (T.base n) ek es eg W tw

theorem collapsedCalculation (T : Truncation t a) (L : T.D.Lifts C h) (n : ℕ)
    (available : ∀ W, RankTower (T.D.B n) (T.D.a n).B.κ W →
      CopyCut.Available (T.D.a n).E.toShort (W 1))
    (V) (v : RankTower (C.B n) (C.a n).B.κ V) :
    CopyCut.Available (C.a n).E.toShort (V 1) := by
  obtain ⟨σ,el,hk,hs,hg⟩ := liftSupplier L n
  have lt : (C.B n).S.r (C.a n).B.κ (C.a n).B.support :=
    (C.a n).supply ▸ (C.a n).B.lt
  have lt' : (T.D.B n).S.r (T.D.a n).B.κ (T.D.a n).B.support :=
    (T.D.a n).supply ▸ (T.D.a n).B.lt
  obtain ⟨W,w⟩ := supplierTower (T.D.B n) (T.D.supply n) (T.D.nice n).1 lt'
  have same : σ (V 1) = W 1 :=
    moveTowerOne (A := C.B n) (D := T.D.B n) el (C.supply n) (C.nice n).1
      (by rw [hs]; exact (T.D.nice n).1) lt v (by rw [hk]; exact w)
  have gr : Graph (T.D.a n).E.toShort (σ (C.a n).E.graph) := by
    rw [hg]; exact (T.D.a n).E.codes
  apply (CopyCut.reflectAvailable (B := (C.a n).B) (C := (T.D.a n).B)
    (σ := σ) (by rw [(C.a n).supply,(T.D.a n).supply]; exact el)
    hk hs (localSupport (C.a n).supply (C.supply n))
      (localSupport (T.D.a n).supply (T.D.supply n)) (C.a n).E.codes gr (V 1)).mpr
  rw [same]
  exact available W w
end Reflection

/-- Copy the indicated active step of the collapsed descent diagram, keeping
the actual restriction of the copy embedding as a counted graph. -/
theorem construct : expected.{u} := by
  intro t nice mark Z wf small a acts T h C L n H
  have stages (i) := D01_09b1.stages t nice mark Z wf small i (fun _ _ => trivial)
  have zfc (i) := (stages i).1
  have good (i) := (stages i).2.1
  have past := fullPast nice mark acts zfc good
  obtain ⟨S,F,cut,crit,supp,gr⟩ := copiedStep H mark acts T L
  have orig := segmentNice nice acts zfc good T n
  have nf := prefixNice H (collapsedNice T L n orig) S F crit supp gr
  have avail := collapsedCalculation T L n (originalCalculation nice mark acts zfc good past T n)
  refine copyFromComparison H mark acts T L (sourceMargin nice mark acts T L past n)
    avail ?_ S F cut crit supp nf gr
  intro x hx
  have same := collapsedSame nice acts T L past (Nat.lt_succ_self n)
  exact ((C.cut n _).mp ((same _ hx).mp (ZFSet.mem_range_self x))).1


open private universeSmall from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1

/-- At the ambient root the hypotheses on the initial stage follow from
the membership interpretation and closure of the universe. -/
theorem constructOnV (t : OmegaTree.{u+1}) (nice : t.Nice) (mark : t.Marked)
    (root : t.M 0 = D01_09b1.V.{u}) (a : ∀ i, t.Act i) (acts : ∀ i, t.At i (a i))
    (T : Truncation t a) (h : Hull.{u+1}) (C : Diagram.{u+1} t.parent)
    (L : T.D.Lifts C h) (n : ℕ) (H : Prefix C n) : Nonempty (Copy H) := by
  obtain ⟨Z,g,_⟩ := D01_09b1.ambient t nice mark root 0 (fun _ _ => trivial)
  have small : D01_09b1.SmallSets (t.M 0) := by rw [root]; exact universeSmall
  exact construct t nice mark Z g.1 small a acts T h C L n H

end
end PC2D1.FND06.DescentCopy
