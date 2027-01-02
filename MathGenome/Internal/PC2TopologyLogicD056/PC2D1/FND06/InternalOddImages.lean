import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddImages
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalFixation

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.InternalOddImages
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity D01_09c2
universe u
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M} {A : M}

namespace Copy
open PreExtender
theorem historyGraph (F : modelsZF W.r) {H : {B // Hierarchy W B}} (hd : Defined W H)
    {η} (o : IsOrdinal W.r η) :
    ∃ g, graphOn W.r g η ∧ ∀ ν, W.r ν η →
      graphValue W.r g ν (W.pair (H.val ν).lower (H.val ν).elastic) := by
  obtain ⟨φ,hφ⟩ := hd
  let R (ν y) := ∃ l d, Core.satisfies W.r φ ![ν,l,d] ∧ y = W.pair l d
  have dr : Def₂ W.r R := by
    intro α i j
    unfold R
    apply D.ex
    apply D.ex
    apply D.and
    · exact ⟨_,inferInstance,φ,![.inl (some (some i)),.inl (some none),.inl none],fun _ => by
        apply iff_of_eq; congr 1; funext r; fin_cases r <;> rfl⟩
    exact dpair F (some none) none (some (some j))
  obtain ⟨_,p,v,hp⟩ := D.binary (R := R) (dr true false)
  have eq (ν y) (lt : W.r ν η) : instanceRel W.r p v ν y ↔
      y = W.pair (H.val ν).lower (H.val ν).elastic := by
    have vo := (ordinalRealize W.r (fun _ => ν) ()).2.1.mpr (ordMember (D01_09e1.ord o) lt)
    rw [hp]
    constructor
    · rintro ⟨l,d,hd,rfl⟩
      obtain ⟨rfl,rfl⟩ := (hφ _ vo _ _).mp hd
      rfl
    exact fun hy => ⟨_,_,(hφ _ vo _ _).mpr ⟨rfl,rfl⟩,hy⟩
  obtain ⟨g,gg,eg⟩ := (exactGraph W.r F p v η (by
    intro ν lt
    exact ⟨_,(eq _ _ lt).mpr rfl,fun y => (eq _ _ lt).mp⟩)).exists
  exact ⟨g,gg,fun ν lt => (eg _ _).mpr ⟨lt,(eq _ _ lt).mpr rfl⟩⟩

omit [Nonempty M] in
theorem rowL (W : World M) (η g i j p c δ x) :
    Uniform.RowL W η g (W.pair i (W.pair j (W.pair p (W.pair c (W.pair δ x))))) ↔
      Uniform.LowerAt W η g i j p c δ x := by
  constructor
  · rintro ⟨_,_,_,_,_,_,eq,t⟩
    simp only [pairEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
    exact t
  exact fun t => ⟨_,_,_,_,_,_,rfl,t⟩

omit [Nonempty M] in
theorem rowD (W : World M) (η g i δ κ x) :
    Uniform.RowD W η g (W.pair i (W.pair δ (W.pair κ x))) ↔ Uniform.ElasticAt W η g i δ κ x := by
  constructor
  · rintro ⟨_,_,_,_,eq,t⟩
    simp only [pairEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    exact t
  exact fun t => ⟨_,_,_,_,rfl,t⟩
end Copy
namespace Transport
open PreExtender
variable {α : Type}

def formulaAt (W : World M) (φ : TupleForm 3) (x y z : M) : Prop :=
  letI : Nonempty M := ⟨x⟩
  Core.satisfies W.r φ ![x,y,z]

/-- The hierarchy equations for the actual formula defining the stages.
The two row tests are imposed only on correctly shaped arguments. -/
def Describes (W : World M) (φ : TupleForm 3) :=
  ∀ η, IsOrdinal W.r η → ∃ L D g,
    (∀ l d, formulaAt W φ η l d ↔ l = L ∧ d = D) ∧
    graphOn W.r g η ∧
    (∀ ν, W.r ν η → ∃ l d, formulaAt W φ ν l d ∧ Uniform.At W g ν l d) ∧
    (∀ i j p c δ x r, r = W.pair i (W.pair j (W.pair p (W.pair c (W.pair δ x)))) →
      (W.r r L ↔ Uniform.RowL W η g r)) ∧
    ∀ i δ κ x r, r = W.pair i (W.pair δ (W.pair κ x)) →
      (W.r r D ↔ Uniform.RowD W η g r)

theorem uFormula (φ : TupleForm 3) (i x y : α) :
    Uniform.U.{u} (fun W s => formulaAt W φ (s i) (s x) (s y)) := by
  have h : Uniform.U.{u} (α := Fin 3) (fun W s => letI := Nonempty.intro (s 0); Core.satisfies W.r φ s) :=
    ⟨φ,fun _ _ _ => Iff.rfl⟩
  apply (h.sub ![i,x,y]).congr
  intro M _ W _ s
  unfold formulaAt
  apply iff_of_eq
  congr 1
  funext r
  fin_cases r <;> rfl

set_option maxHeartbeats 1200000 in
theorem uDescribes (φ : TupleForm 3) :
    Uniform.U.{u} (α := Fin 0) (fun W _ => Describes W φ) := by
  unfold Describes
  repeat' first
    | refine Uniform.mem _ _
    | refine Uniform.eq _ _
    | refine Uniform.ord _
    | refine uFormula φ _ _ _
    | refine Uniform.graph _ _
    | refine Uniform.uAt _ _ _ _
    | refine Uniform.uRowL Uniform.movesDef _ _ _
    | refine Uniform.uRowD Uniform.movesDef _ _ _
    | refine Uniform.teq ?_ ?_
    | refine Uniform.var _
    | apply Uniform.tpair
    | apply Uniform.U.all
    | apply Uniform.U.ex
    | apply Uniform.U.and
    | apply Uniform.U.imp
    | apply Uniform.U.iff

def ByFormula (W : World M) (φ : TupleForm 3) (H : M → Stage M) :=
  ∀ η, IsOrdinal W.r η → ∀ l d, Core.satisfies W.r φ ![η,l,d] ↔
    l = (H η).lower ∧ d = (H η).elastic

theorem describes {H : {B // Hierarchy W B}} {φ : TupleForm 3}
    (F : modelsZF W.r) (defn : ByFormula W φ H.val) : Describes W φ := by
  intro η o
  obtain ⟨g,hg,ag⟩ := Copy.historyGraph F (H := H) ⟨φ,defn⟩ o
  refine ⟨_,_,g,defn η o,hg,?_,?_,?_⟩
  · intro ν lt
    have vo := (ordinalRealize W.r (fun _ => ν) ()).2.1.mpr (ordMember (ord o) lt)
    exact ⟨_,_,(defn ν vo _ _).mpr ⟨rfl,rfl⟩,_,ag ν lt,rfl⟩
  · rintro i j p c δ x _ rfl
    rw [Copy.rowL,Uniform.lowerAt_iff hg ag]
    exact (H.property η o).1 i j p c δ x
  rintro i δ κ x _ rfl
  rw [Copy.rowD,Uniform.elasticAt_iff hg ag]
  exact (H.property η o).2 i δ κ x

theorem interpret {φ : TupleForm 3} (h : Describes W φ) :
    ∃ H : {B // Hierarchy W B}, ByFormula W φ H.val := by
  classical
  have vals (η) : ∃ s : Stage M, IsOrdinal W.r η →
      ∀ l d, Core.satisfies W.r φ ![η,l,d] ↔ l = s.lower ∧ d = s.elastic := by
    by_cases o : IsOrdinal W.r η
    · obtain ⟨L,D,_,eq,_⟩ := h η o
      exact ⟨⟨L,D⟩,fun _ => eq⟩
    exact ⟨⟨η,η⟩,fun ho => (o ho).elim⟩
  choose H defn using vals
  refine ⟨⟨H,?_⟩,defn⟩
  intro η o
  obtain ⟨L,D,g,eq,hg,ag,rl,rd⟩ := h η o
  obtain ⟨rfl,rfl⟩ := (defn η o L D).mp ((eq _ _).mpr ⟨rfl,rfl⟩)
  have hist (ν) (lt : W.r ν η) :
      graphValue W.r g ν (W.pair (H ν).lower (H ν).elastic) := by
    obtain ⟨l,d,a,_,gv,rfl⟩ := ag ν lt
    have vo := (ordinalRealize W.r (fun _ => ν) ()).2.1.mpr (ordMember (ord o) lt)
    obtain ⟨rfl,rfl⟩ := (defn ν vo l d).mp a
    exact gv
  constructor
  · intro i j p c δ x
    rw [← Uniform.lowerAt_iff hg hist,← Copy.rowL]
    exact rl i j p c δ x _ rfl
  intro i δ κ x
  rw [← Uniform.elasticAt_iff hg hist,← Copy.rowD]
  exact rd i δ κ x _ rfl
end Transport

namespace Transport
variable {N : Type u} [Nonempty N] {V : World N} {f : M → N}

theorem transfer (zw : SetTheory.models W.r Core.ZFC) (zv : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary W.r V.r f)
    {n : ℕ} {R : Uniform.Family.{u} (Fin n)} (d : Uniform.U R) (s : Fin n → M) :
    R W s ↔ R V (f ∘ s) := by
  obtain ⟨p,hp⟩ := d
  exact (hp W zw s).symm.trans ((el p s).trans (hp V zv _))

open FirstOrder.Language PreExtender
variable {α : Type} {φ : TupleForm 3}
/-- Predicates with a hierarchy parameter interpreted by the same formula in both worlds. -/
abbrev Family (α : Type) := ∀ {M : Type u} [Nonempty M] (W : World M),
  {B // Hierarchy W B} → (α → M) → Prop

/-- Uniform first-order definability relative to the fixed definition of the hierarchy. -/
def G (φ : TupleForm 3) (R : Family.{u} α) :=
  ∃ p : Form α, ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ H : {B // Hierarchy W B}, ByFormula W φ H.val → ∀ s, Core.satisfies W.r p s ↔ R W H s

theorem basic {R : Uniform.Family.{u} α} (h : Uniform.U R) :
    G φ (fun W _ s => R W s) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun W Z _ _ => hp W Z⟩

variable {B C : Family.{u} α}
theorem G.congr (h : G φ B) (e : ∀ {M : Type u} [Nonempty M] (W : World M),
    SetTheory.models W.r Core.ZFC → ∀ H : {A // Hierarchy W A}, ByFormula W φ H.val →
    ∀ s, B W H s ↔ C W H s) : G φ C := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun W Z H d s => (hp W Z H d s).trans (e W Z H d s)⟩

theorem G.and (a : G φ B) (b : G φ C) : G φ (fun W H s => B W H s ∧ C W H s) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨p ⊓ q,?_⟩
  intro M _ W Z H d s
  let _ := Core.interpret W.r
  exact Formula.realize_inf.trans (and_congr (hp W Z H d s) (hq W Z H d s))

theorem G.neg (a : G φ B) : G φ (fun W H s => ¬ B W H s) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨p.not,?_⟩
  intro M _ W Z H d s
  let _ := Core.interpret W.r
  exact Formula.realize_not.trans (not_congr (hp W Z H d s))

theorem G.imp (a : G φ B) (b : G φ C) : G φ (fun W H s => B W H s → C W H s) :=
  (a.and b.neg).neg.congr fun _ _ _ _ _ => by simp

theorem G.or (a : G φ B) (b : G φ C) : G φ (fun W H s => B W H s ∨ C W H s) :=
  (a.neg.and b.neg).neg.congr fun _ _ _ _ _ => by tauto

theorem G.iff (a : G φ B) (b : G φ C) : G φ (fun W H s => B W H s ↔ C W H s) :=
  ((a.imp b).and (b.imp a)).congr fun _ _ _ _ _ => iff_iff_implies_and_implies.symm

variable {R : ∀ {M : Type u} [Nonempty M] (W : World M), {B // Hierarchy W B} → (α → M) → M → Prop}
theorem G.all (h : G φ (fun W H (s : Option α → _) => R W H (s ∘ some) (s none))) :
    G φ (fun W H s => ∀ x, R W H s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Core.univ p,?_⟩
  intro M _ W Z H d s
  let _ := Core.interpret W.r
  exact (univClause _ _).trans (forall_congr' fun x => hp W Z H d (fun i => i.elim x s))

theorem G.ex (h : G φ (fun W H (s : Option α → _) => R W H (s ∘ some) (s none))) :
    G φ (fun W H s => ∃ x, R W H s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Core.exist p,?_⟩
  intro M _ W Z H d s
  let _ := Core.interpret W.r
  exact (existClause _ _).trans (exists_congr fun x => hp W Z H d (fun i => i.elim x s))

/-- A realization reads its two predicate sets at an ordinal height. -/
theorem gReal (η δ n x κ b : α) : G.{u} φ (fun W H s =>
    Internal.Realizes W H.val (s η) (s δ) (s n) (s x) (s κ) (s b)) := by
  have h : Uniform.U.{u} (fun W s => ∃ l d, formulaAt W φ (s η) l d ∧
      Uniform.Real W l d (s η) (s δ) (s n) (s x) (s κ) (s b)) := by
    apply Uniform.U.ex
    apply Uniform.U.ex
    apply Uniform.U.and
    · exact uFormula φ _ _ _
    exact Uniform.uReal _ _ _ _ _ _ _ _
  apply (basic h).congr
  intro M _ W _ H d s
  constructor
  · rintro ⟨l,e,a,z⟩
    obtain ⟨rfl,rfl⟩ := (d _ z.2.2.1.1 _ _).mp a
    exact (Uniform.real_iff (A := H.val) (η := s η) rfl).mp z
  intro z
  exact ⟨_,_,(d _ z.2.2.1.1 _ _).mpr ⟨rfl,rfl⟩,(Uniform.real_iff (A := H.val) (η := s η)
    (L := (H.val (s η)).lower) (D := (H.val (s η)).elastic) rfl).mpr z⟩


set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

theorem gGet (x : α) {a b : ∀ {M : Type u}, World M → (α → M) → M}
    (p : Uniform.T a) (q : Uniform.T b) :
    G φ (fun W _ s => Internal.Get W (s x) (a W s) (b W s)) := by
  apply basic
  have t : Uniform.U (fun W s => ∃ i, i = a W s ∧ ∃ j, j = b W s ∧ Internal.Get W (s x) i j) := by
    apply Uniform.U.ex
    apply Uniform.U.and
    · exact p some none
    apply Uniform.U.ex
    exact (q (some ∘ some) none).and (Uniform.get (some (some x)) (some none) none)
  exact t.congr fun _ _ _ => by simp

theorem gValue (x i : α) {b : ∀ {M : Type u}, World M → (α → M) → M}
    (q : Uniform.T b) : G φ (fun W _ s => graphValue W.r (s x) (s i) (b W s)) := by
  apply basic
  have t : Uniform.U (fun W s => ∃ j, j = b W s ∧ graphValue W.r (s x) (s i) j) := by
    apply Uniform.U.ex
    exact (q some none).and (Uniform.gv (some x) (some i) none)
  exact t.congr fun _ _ _ => by simp

theorem gStartReal (η δ S L κ b : α) : G.{u} φ (fun W H s =>
    Internal.Realizes W H.val (s η) (s δ) (W.num 2) (vectorCode W 2 ![s S,s L]) (s κ) (s b)) := by
  have h : G.{u} φ (fun W H s => ∃ n x, n = W.num 2 ∧ x = W.pair (s S) (W.pair (s L) (W.num 0)) ∧
      Internal.Realizes W H.val (s η) (s δ) n x (s κ) (s b)) := by
    apply G.ex
    apply G.ex
    apply G.and
    · exact basic (Uniform.teq (Uniform.var _) (Uniform.numeral _))
    apply G.and
    · refine basic (Uniform.teq ?_ ?_)
      · exact Uniform.var _
      apply Uniform.tpair
      · exact Uniform.var _
      apply Uniform.tpair
      · exact Uniform.var _
      exact Uniform.numeral _
    exact gReal _ _ _ _ _ _
  apply h.congr
  intro M _ W _ H _ s
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem gKur (x y z : α) : G.{u} φ (fun W _ s => kuratowski W.r (s x) (s y) (s z)) :=
  ⟨Core.pair x y z,fun W _ _ _ s => (graphFormulas W.r s x y z).1⟩

theorem gOrd (x : α) : G.{u} φ (fun W _ s => isOrdSet W.r (s x)) :=
  ⟨Core.ordinal x,fun W _ _ _ s => (ordinalRealize W.r s x).2.1⟩

theorem gInitial (x : α) : G.{u} φ (fun W _ s => isInitial W.r (s x)) :=
  ⟨Core.initialOrdinal x,fun W _ _ _ s => (sizeRealize W.r s x x).2.2.1⟩

theorem gMeasure (x y : α) : G.{u} φ (fun W _ s => Core.measureCardinality W.r (s x) (s y)) := by
  refine ⟨Formula.relabel (fun b : Bool => if b then y else x) (Core.cardinalOf false true),?_⟩
  intro M _ W _ _ _ s
  let _ := Core.interpret W.r
  apply Formula.realize_relabel.trans
  unfold Core.measureCardinality
  apply iff_of_eq
  congr 1
  funext b
  cases b <;> rfl

theorem gSat (p : Form Unit) (x : α) : G.{u} φ (fun W _ s => Core.satisfies W.r p (fun _ => s x)) := by
  refine ⟨Formula.relabel (fun _ => x) p,?_⟩
  intro M _ W _ _ _ s
  let _ := Core.interpret W.r
  exact Formula.realize_relabel

theorem gOmega (x : α) : G.{u} φ (fun W _ s => Omega.leastInductive W.r (s x)) := by
  apply (gSat (Core.Choice.leastInductive ()) x).congr
  intro M _ W _ _ _ s
  exact UP.omegaReal _

theorem gZFC : G.{u} φ (α := α) (fun W _ _ => SetTheory.models W.r Core.ZFC) :=
  (basic Uniform.uTrue).congr fun _ Z _ _ _ => iff_of_true trivial Z

namespace Slot
open Uniform
local macro "uform" : tactic =>
  `(tactic| repeat' first
    | refine mem _ _
    | refine eq _ _
    | refine level _ _
    | refine natural _
    | refine domain _
    | refine inaccessible _
    | refine teq ?_ ?_
    | refine tmem ?_ ?_
    | refine var _
    | refine numeral _
    | apply Uniform.tpair
    | refine vec _ _
    | refine get _ _ _
    | refine gv _ _ _
    | refine graph _ _
    | refine ord _
    | refine holds _ _ _
    | refine plainAtom _ _ _ _ _
    | refine domainAtom _ _ _ _ _ _
    | refine valueAtom _ _ _ _ _ _ _
    | apply U.all
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)
theorem slotRename (n k l a b : α) : U.{u} (fun W s =>
    Internal.rename W (s n) (s k) (some (s l)) none (s a) (s b)) := by
  unfold Internal.rename Internal.derive
  dsimp only
  uform
end Slot


theorem gSlots (l n p k b d : α) : G.{u} φ (fun W _ s =>
    {c | W.r c (s d)} = Internal.slots W (s l) (s n) (s p) (s k) (s b)) := by
  have h : G.{u} φ (fun W _ s => ∀ c, W.r c (s d) ↔ Internal.Inj W (s l) (s n) (s p) ∧
      ∃ e, Internal.rename W (s l) (s k) (some (s p)) none c e ∧ W.r e (s b)) := by
    apply G.all
    apply G.iff
    · exact basic (Uniform.mem _ _)
    apply G.and
    · exact basic (Uniform.inj _ _ _)
    apply G.ex
    apply G.and
    · exact basic (Slot.slotRename _ _ _ _ _)
    exact basic (Uniform.mem _ _)
  exact h.congr fun _ _ _ _ _ => Set.ext_iff.symm

local macro "glogic" : tactic =>
  `(tactic| repeat' first
    | refine basic (Uniform.mem _ _)
    | refine basic (Uniform.eq _ _)
    | refine basic (Uniform.gv _ _ _)
    | refine basic (Uniform.graph _ _)
    | refine basic (Uniform.teq ?_ ?_)
    | refine basic (Uniform.tmem ?_ ?_)
    | refine Uniform.var _
    | refine Uniform.numeral _
    | apply Uniform.tpair
    | refine gValue _ _ ?_
    | refine gGet _ ?_ ?_
    | refine gReal _ _ _ _ _ _
    | refine gStartReal _ _ _ _ _ _
    | refine gSlots _ _ _ _ _ _
    | refine gKur _ _ _
    | refine gOrd _
    | refine gMeasure _ _
    | refine gOmega _
    | refine gInitial _
    | refine gZFC
    | refine gSat _ _
    | refine basic (Uniform.ord _)
    | refine basic (Uniform.level _ _)
    | refine basic (Uniform.domain _)
    | refine basic (Uniform.inaccessible _)
    | refine basic (Uniform.natural _)
    | refine basic (Uniform.vec _ _)
    | refine basic (Uniform.inj _ _ _)
    | refine basic (Uniform.matching _ _ _ _)
    | refine basic (Uniform.legal _ _ _)
    | apply G.and
    | apply G.or
    | apply G.iff
    | apply G.ex
    | apply G.neg
    | apply G.imp
    | apply G.all)

theorem gSeq (a b c : α) : G.{u} φ (fun W _ s =>
    Omega.finiteSeq W.r (s a) (s b) (s c)) := by
  unfold Omega.finiteSeq
  glogic

theorem gCut (a b c : α) : G.{u} φ (fun W _ s =>
    cut W.r (s a) (s b) (s c)) := by
  unfold cut setIncl
  glogic

theorem gNode (a b c d : α) : G.{u} φ (fun W _ s =>
    node W.r (s a) (s b) (s c) (s d)) := by
  unfold node
  glogic

theorem gTree (a b c d : α) : G.{u} φ (fun W _ s =>
    tree W.r (s a) (s b) (s c) (s d)) := by
  unfold tree
  repeat' first
    | refine gCut _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gSync (o δ X Y γ e S μ χ θ a b c d : α) : G.{u} φ (fun W _ s =>
    sync W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ (s a) (s b) (s c) (s d)) := by
  unfold sync
  repeat' first
    | refine gSeq _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gAdmit (o δ X Y γ e S μ χ θ a b c : α) : G.{u} φ (fun W _ s =>
    admissible W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ (s a) (s b) (s c)) := by
  unfold admissible Internal.Record
  glogic

theorem gFlat (a b c d f : α) : G.{u} φ (fun W _ s =>
    flat W (s a) (s b) (s c) (s d) (s f)) := by
  unfold flat initialSlots Internal.Succ
  glogic

theorem gLower (a b c d f g : α) : G.{u} φ (fun W _ s =>
    bareLower W (s a) (s b) (s c) (s d) (s f) (s g)) := by
  unfold bareLower initialSlots Internal.Lower Internal.labels Internal.pack
  glogic

theorem gElastic (a b : α) : G.{u} φ (fun W _ s =>
    Internal.Elastic W (s a) (s b)) := by
  unfold Internal.Elastic Internal.labels
  glogic

theorem gSection (o δ X Y γ e S μ χ θ a b c d : α) : G.{u} φ (fun W _ s =>
    sectionMem W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ (s a) (s b) (s c) (s d)) := by
  unfold sectionMem
  repeat' first
    | refine gSync _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gSeq _ _ _
    | refine gNode _ _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gWitness (o δ X Y γ e S μ χ θ a b c d f : α) : G.{u} φ (fun W H s =>
    LiftData.witness W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ H (s a) (s b) (s c) (s d) (s f)) := by
  unfold LiftData.witness dataSlots initialSlots Internal.Succ
  glogic

theorem gHeight (o δ X Y γ e S μ χ θ a b c d f g h : α) : G.{u} φ (fun W H s =>
    height W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ H (s a) (s b) (s c) (s d) (s f) (s g) (s h)) := by
  unfold height
  repeat' first
    | refine gSection _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gWitness _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gSupported (o δ X Y γ e S μ χ θ a b c d f : α) : G.{u} φ (fun W H s =>
    supported W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ H (s a) (s b) (s c) (s d) (s f)) := by
  unfold supported almost Internal.Succ
  repeat' first
    | refine gHeight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gSection _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gSync _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gAdmit _ _ _ _ _ _ _ _ _ _ _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gPrec (o δ X Y γ e S μ χ θ a b c d f g h i j k : α) : G.{u} φ (fun W H s =>
    prec W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ H (s a) (s b) (s c) (s d) (s f) (s g) (s h) (s i) (s j) (s k)) := by
  unfold prec almost
  repeat' first
    | refine gSupported _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gHeight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gSection _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gSync _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gCut _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gTest (o δ X Y γ e S μ χ θ a b c d f g h : α) : G.{u} φ (fun W H s =>
    sectionTest W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ H (s a) (s b) (s c) (s d) (s f) (s g) (s h)) := by
  unfold sectionTest Internal.Succ
  repeat' first
    | refine gSync _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gNode _ _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gRequest (o δ X Y γ e S μ χ θ a b c d f g h i : α) : G.{u} φ (fun W H s =>
    request W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ H (s a) (s b) (s c) (s d) (s f) (s g) (s h) (s i)) := by
  unfold request declares Internal.Succ
  repeat' first
    | refine gSupported _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gFlat _ _ _ _ _
    | refine gElastic _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gResponse (o δ X Y γ e S μ χ θ a b c d f g : α) : G.{u} φ (fun W H s =>
    response W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ H (s a) (s b) (s c) (s d) (s f) (s g)) := by
  unfold response declares twoBelow Internal.Succ
  repeat' first
    | refine gAdmit _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gElastic _ _
    | refine gLower _ _ _ _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gStart (o δ X Y γ e S μ χ θ a b c d : α) : G.{u} φ (fun W H s =>
    start W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ H (s a) (s b) (s c) (s d)) := by
  unfold start
  glogic

theorem gTransition (o δ X Y γ e S μ χ θ a b c d f g h i j k l : α) : G.{u} φ (fun W H s =>
    transition W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ H (s a) (s b) (s c) (s d) (s f) (s g) (s h) (s i) (s j) (s k) (s l)) := by
  unfold transition aboveOmega insertBeforeLast Internal.Exceeds Internal.Succ Internal.pack
  repeat' first
    | refine gPrec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gCut _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gConstruction (o δ X Y γ e S μ χ θ a b c d f : α) : G.{u} φ (fun W H s =>
    construction W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ H (s a) (s b) (s c) (s d) (s f)) := by
  unfold construction Internal.Succ Internal.pack
  repeat' first
    | refine gTree _ _ _ _
    | refine gSeq _ _ _
    | refine gRequest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gTest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gStart _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gTransition _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gResponse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gPrec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine gCut _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gProjects (a b c d f : α) : G.{u} φ (fun W _ s =>
    projects W.r (s a) (s b) (s c) (s d) (s f)) := by
  unfold projects
  repeat' first
    | refine gSeq _ _ _
    | refine gCut _ _ _
    | refine gNode _ _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gSimul (a b c d : α) : G.{u} φ (fun W _ s =>
    simultaneous W.r (s a) (s b) (s c) (s d)) := by
  unfold simultaneous
  repeat' first
    | refine gSeq _ _ _
    | refine gCut _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gPush (a b c d f : α) : G.{u} φ (fun W _ s =>
    pushes W.r (s a) (s b) (s c) (s d) (s f)) := by
  unfold pushes
  repeat' first
    | refine gSeq _ _ _
    | refine gCut _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gPower (a b : α) : G.{u} φ (fun W _ s =>
    Core.powerUltrafilter W.r (s a) (s b)) := by
  unfold Core.powerUltrafilter Core.properPowerFilter Core.powerFilter Core.boolSubset
  glogic

theorem gSize (a b : α) : G.{u} φ (fun W _ s =>
    Core.sizeBelow W.r (s a) (s b)) := by
  unfold Core.sizeBelow
  glogic

theorem gUncount (a : α) : G.{u} φ (fun W _ s =>
    Core.uncountableInitialOrdinal W.r (s a)) := by
  unfold Core.uncountableInitialOrdinal
  glogic

theorem gKappa (a b c : α) : G.{u} φ (fun W _ s =>
    Core.kappaComplete W.r (s a) (s b) (s c)) := by
  unfold Core.kappaComplete Core.boolSubset Core.intersectionIn
  repeat' first
    | refine gSize _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gFilter (a b c d f g : α) : G.{u} φ (fun W _ s =>
    filterData W.r (s a) (s b) (s c) (s d) (s f) (s g)) := by
  unfold filterData word sectionAt
  repeat' first
    | refine gSeq _ _ _
    | refine gCut _ _ _
    | refine gNode _ _ _ _
    | refine gPower _ _
    | refine gKappa _ _ _
    | refine gPush _ _ _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gParams (a b c d f : α) : G.{u} φ (fun W _ s =>
    parameters W.r (s a) (s b) (s c) (s d) (s f)) := by
  unfold parameters
  repeat' first
    | refine gTree _ _ _ _
    | refine gSize _ _
    | refine gUncount _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gSystem (a b c d f g : α) : G.{u} φ (fun W _ s =>
    filterSystem W.r (s a) (s b) (s c) (s d) (s f) (s g)) := by
  unfold filterSystem
  repeat' first
    | refine gParams _ _ _ _ _
    | refine gFilter _ _ _ _ _ _
    | refine gProjects _ _ _ _ _
    | refine gSimul _ _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gPresents (o δ X Y γ e S μ χ θ a : α) : G.{u} φ (fun W _ s =>
    presents W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ (s a)) := by
  unfold presents projected
  repeat' first
    | refine gProjects _ _ _ _ _
    | refine gSync _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic

theorem gBounds (o δ X Y γ e S μ χ θ  : α) : G.{u} φ (fun W _ s =>
    bounds W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ ) := by
  unfold bounds
  repeat' first
    | refine gSize _ _
    | refine gUncount _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic


/-- Woodinness is supplied by stage fixation. The remaining assumptions transfer together. -/
def Rest {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M) :=
  inV W P.X P.δ ∧ (∃ a, W.r a P.X) ∧
  (Core.sizeBelow W.r P.X P.ω ∨ Core.measureCardinality W.r P.X P.ω) ∧
  (∀ z, W.r z P.Y ↔ ∃ a b, W.r a P.X ∧ W.r b P.ω ∧ z = W.pair a b) ∧
  W.r P.δ P.δPlus ∧ (∀ c, W.r P.δ c → W.r c P.δPlus → ¬ isInitial W.r c) ∧
  filterSystem W.r P.ω P.Y P.γ P.S P.δPlus P.μ ∧
  presents W P A ∧ bounds W P

theorem gRest (o δ X Y γ e S μ χ θ a : α) : G.{u} φ (fun W _ s =>
    Rest W ⟨s o,s δ,s X,s Y,s γ,s e,s S,s μ,s χ,s θ⟩ (s a)) := by
  unfold Rest
  repeat' first
    | refine gSize _ _
    | refine gSystem _ _ _ _ _ _
    | refine gPresents _ _ _ _ _ _ _ _ _ _ _
    | refine gBounds _ _ _ _ _ _ _ _ _ _
    | with_reducible apply G.and
    | with_reducible apply G.ex
    | with_reducible apply G.or
    | with_reducible apply G.iff
    | with_reducible apply G.neg
    | with_reducible apply G.imp
    | with_reducible apply G.all
  all_goals glogic


theorem move {n : ℕ} {B : Family.{u} (Fin n)} (g : G φ B)
    (zw : SetTheory.models W.r Core.ZFC) (zv : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary W.r V.r f)
    {H : {C // Hierarchy W C}} {K : {C // Hierarchy V C}}
    (d : ByFormula W φ H.val) (e : ByFormula V φ K.val) (s : Fin n → M) :
    B W H s ↔ B V K (f ∘ s) := by
  obtain ⟨p,hp⟩ := g
  exact (hp W zw H d s).symm.trans ((el p s).trans (hp V zv K e _))

def mapped (P : Data M) (f : M → N) : Data N :=
  ⟨f P.ω,f P.δ,f P.X,f P.Y,f P.γ,f P.δPlus,f P.S,f P.μ,f P.χ,f P.θ⟩

theorem transport (zv : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary W.r V.r f)
    {H : {C // Hierarchy W C}} {T L L₁ R Γ : M}
    (hyp : assumptions W P A) (dh : Defined W H)
    (tree : construction W P H T L L₁ R Γ)
    (wood : Woodin.IsWoodin V.r (f P.δ)) :
    ∃ K : {C // Hierarchy V C}, Defined V K ∧ assumptions V (mapped P f) (f A) ∧
      construction V (mapped P f) K (f T) (f L) (f L₁) (f R) (f Γ) := by
  obtain ⟨φ,d⟩ := dh
  have zw := zfc hyp
  have desc := (transfer zw zv el (uDescribes φ) Fin.elim0).mp
    (describes (H := H) (zf hyp) d)
  obtain ⟨K,e⟩ := interpret desc
  refine ⟨K,⟨φ,e⟩,⟨wood,?_⟩,?_⟩
  · exact (move (gRest (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10) zw zv el (H := H) (K := K) d e
      ![P.ω,P.δ,P.X,P.Y,P.γ,P.δPlus,P.S,P.μ,P.χ,P.θ,A]).mp hyp.2
  exact (move (gConstruction (0 : Fin 15) 1 2 3 4 5 6 7 8 9 10 11 12 13 14) zw zv el
    (H := H) (K := K) d e ![P.ω,P.δ,P.X,P.Y,P.γ,P.δPlus,P.S,P.μ,P.χ,P.θ,T,L,L₁,R,Γ]).mp tree

/-- A set graph is unchanged if its domain, indices and outputs are unchanged. -/
theorem fixedGraph {j : N ↪ M} (J : TypeArchive.Inclusion V W j)
    (zw : SetTheory.models W.r Core.ZFC) (zv : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary W.r V.r f) {g a : M} (hg : graphOn W.r g a)
    (ea : j (f a) = a) (indices : ∀ i, W.r i a → j (f i) = i)
    (values : ∀ i y, graphValue W.r g i y → j (f y) = y) : j (f g) = g := by
  have h' : graphOn W.r (j (f g)) a := by
    have h : graphOn V.r (f g) (f a) :=
      (transfer zw zv el (Uniform.graph (0 : Fin 2) 1) ![g,a]).mp hg
    exact ea ▸ J.graph h
  have sub : setIncl W.r g (j (f g)) := by
    apply graphSub J.outer hg
    intro i hi y hy
    have t : graphValue V.r (f g) (f i) (f y) :=
      (transfer zw zv el (Uniform.gv (0 : Fin 3) 1 2) ![g,i,y]).mp hy
    have r := (J.gv _ _ _).mpr t
    rwa [indices i hi,values i y hy] at r
  suffices rev : setIncl W.r (j (f g)) g from setExt J.outer fun x => ⟨rev x,sub x⟩
  apply graphSub J.outer h'
  intro i hi y hy
  obtain ⟨z,hz⟩ := (hg.1.1 i).mp hi
  rwa [vals h' hy (gvSub sub hz)]

theorem fixedProduct {j : N ↪ M} (J : TypeArchive.Inclusion V W j)
    (h : assumptions W P A) (h' : assumptions V (mapped P f) (f A))
    (ex : j (f P.X) = P.X) (eo : j (f P.ω) = P.ω) : j (f P.Y) = P.Y := by
  have prod := h.2.2.2.2.1
  have prod' := h'.2.2.2.2.1
  apply setExt J.outer
  intro z
  rw [J.members,prod]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := (prod' y).mp hy
    exact ⟨j a,j b,ex ▸ (J.mem a (f P.X)).mpr ha,eo ▸ (J.mem b (f P.ω)).mpr hb,J.pair a b⟩
  rintro ⟨a,b,ha,hb,rfl⟩
  obtain ⟨x,hx,rfl⟩ := (J.members (f P.X) a).mp (ex.symm ▸ ha)
  obtain ⟨y,hy,rfl⟩ := (J.members (f P.ω) b).mp (eo.symm ▸ hb)
  exact ⟨_,(prod' _).mpr ⟨x,y,hx,hy,rfl⟩,J.pair _ _⟩

end Transport

open InternalIteration InternalOddRound Transport PreExtender
theorem rankInside (F : modelsZF W.r) {x κ : M} (v : inV W x κ) :
    ∃ a, InternalFixation.AtRank W.r x a ∧ W.r a κ := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 κ (ord v.1)).exists
  obtain ⟨a,ha⟩ := (V.1.1 x).exists
  exact ⟨a,⟨_,V.1,fun i j => drel r i j,ha⟩,
    ((V.2.2.2.1 _ _ hK).2.2.2.2.2 _ _ ha).mp ((inVIff F V hK x).mp v)⟩

theorem ordinalRankBound (F : modelsZF W.r) {a : M} (oa : IsOrdinal W.r a) :
    ∃ b, InternalFixation.AtRank W.r a b ∧ Le W.r b a := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 a (ord oa)).exists
  obtain ⟨b,hb⟩ := (V.1.1 a).exists
  have R := V.1.2 _ _ hb
  refine ⟨b,⟨_,V.1,fun i j => drel r i j,hb⟩,
    (ordinalComparison _ F _ _ R.1 (ord oa)).2.2.2.1.mp ((R.2.2.2 a (ord oa)).mpr ?_)⟩
  intro i hi z hz
  exact ((V.2.2.2.1 _ _ hK).2.2.2.2.2 _ _ hz).mp
    ((inVIff F V hK i).mp (ordinalInV F oa hi))

open private realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize

theorem omegaSmall (h : assumptions W P A) : W.r P.ω P.θ := by
  have b : bounds W P := h.2.2.2.2.2.2.2.2.2
  obtain ⟨w,hw,wc⟩ := b.1.2
  have ow : Omega.leastInductive W.r w := (realOmegaSet () (fun _ => w)).mp hw
  have op := D01_09e1.omega h
  have eq : P.ω = w := setExt (zf h) fun x => ⟨op.2 _ ow.1 x,ow.2 _ op.1 x⟩
  exact (ord b.2.2.1).1 _ b.2.2.2.2.1 _ (eq.symm ▸ wc)

/-- Transport the entire response tree along the map from the root to any bounded stage. -/
theorem images : Expected.images.{u} := by
  intro M _ W P A H T L L₁ R Γ hyp dh list _ tree c a fin bd
  have F := zf hyp
  have Z := zfc hyp
  have ho := D01_09e1.omega hyp
  have st := InternalStages.stages W.r Z P.ω ho c a (.inl fin.1) fin.2
  have b : bounds W P := hyp.2.2.2.2.2.2.2.2.2
  have ot := b.2.2.1
  have fx := InternalFixation.fixed W.r Z P.ω ho c a fin P.δ P.θ hyp.1
    (ord ot) b.2.2.2.1 bd
  refine ⟨st,?_⟩
  intro i ni
  have anc := InternalFixation.fromZero F fin st W.zero ni
  obtain ⟨w,f,el,mp⟩ := InternalFixation.rootElementary st W.zero anc
  let : Nonempty (Carrier W P c i) := w.to_subtype
  have model := st.models i ni
  let E := fun x y : Carrier W P c i => W.r x.val y.val
  have ze : SetTheory.models E Core.ZFC := model.2.2
  obtain ⟨U,eu⟩ := D01_09c3.worldOf (r := E) (fun _ h => ze _ (.inr h))
  have zu : SetTheory.models U.r Core.ZFC := eu.symm ▸ ze
  have elem : SetTheory.elementary W.r U.r f := by rw [eu]; exact el
  let j : Carrier W P c i ↪ M := ⟨Subtype.val,Subtype.val_injective⟩
  have J : TypeArchive.Inclusion U W j := by
    refine ⟨fun _ h => zu _ (.inr h),F,?_⟩
    intro x y
    rw [eu]
    exact ⟨fun m => ⟨⟨y,model.2.1 y _ m x.property⟩,m,rfl⟩,by rintro ⟨y,m,rfl⟩; exact m⟩
  have image (x) : ImageAt W P c i x (j (f x)) := (mp x (f x)).mpr rfl
  have unique {x y} (m : ImageAt W P c i x y) : j (f x) = y :=
    ((st.evaluated i ni).total _ _ (.inr rfl) anc x (st.root _ W.zero x)).unique (image x) m
  have ed := unique (fx.delta _ _ anc)
  obtain ⟨md,wd⟩ := fx.woodin i ni
  have wood : Woodin.IsWoodin U.r (f P.δ) := by
    rw [eu,show f P.δ = (⟨P.δ,md⟩ : Carrier W P c i) from Subtype.ext ed]
    exact wd
  obtain ⟨K,hk,ha,hc⟩ := transport zu elem hyp dh tree wood
  have small (x) (v : inV W x P.θ) : j (f x) = x := by
    obtain ⟨r,hr,lt⟩ := rankInside F v
    exact unique (fx.root _ W.zero _ ni _ _ hr (.inl lt))
  obtain ⟨r,hr,le⟩ := ordinalRankBound F ot
  have et := unique (fx.root _ W.zero _ ni _ _ hr le)
  obtain ⟨l,lt,v,_⟩ := b.2.2.2.2.2.2
  have ex := small _ (inVMono F ot lt v)
  have ow := omegaSmall hyp
  have eo := small _ (ordinalInV F ot ow)
  have en (n) (hn : W.r n P.ω) := small _ (ordinalInV F ot ((ord ot).1 _ ow _ hn))
  have ey := fixedProduct J hyp ha ex eo
  have eT : j (f T) = T := by
    apply fixedGraph J Z zu elem list.1 eo en
    intro n t nt
    obtain ⟨k,hk,seq,_⟩ := list.2.2.2 n t nt
    exact fixedGraph J Z zu elem seq.1 (en k hk)
      (fun m hm => en m ((omegaOrder W.r F _ ho).1 k hk _ hm))
      (fun m y v => en y (seq.2 m y v))
  refine ⟨inferInstance,U,fun x y => J.mem x y |>.symm,mapped P f,f A,K,f L,f L₁,f R,f Γ,f T,
    hk,ha,hc,image Γ,image R,image P.S,image P.γ,eT,ex,ey,eo,ed,et,?_⟩
  rintro q ⟨y,my,hy⟩
  obtain ⟨Q,hQ,eq⟩ := (J.members (f R) q).mp ((unique my).symm ▸ hy)
  exact ⟨Q,eq,hQ⟩

end PC2D1.FND06.InternalOddImages
