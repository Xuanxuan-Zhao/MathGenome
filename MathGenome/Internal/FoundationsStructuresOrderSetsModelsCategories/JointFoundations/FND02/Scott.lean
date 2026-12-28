import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Scott
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_03
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Truth Codes
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

namespace ScottProof
variable {V : Type w} [Nonempty V] {E : V → V → Prop} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s1" x:max => some x
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))

private def proper (k u : α) : Form α :=
  (Core.ball u (Core.subset v0 (s1 k)) ⊓ Core.mem k u ⊓
   Core.univ (Core.univ ((Core.mem v1 (s2 u)).imp
    ((Core.subset v0 (s2 k)).imp ((Core.subset v1 v0).imp (Core.mem v0 (s2 u)))))) ⊓
   Core.univ (Core.univ ((Core.mem v1 (s2 u)).imp ((Core.mem v0 (s2 u)).imp
    (Core.bex (s2 u) (Core.univ ((Core.mem v0 v1).iff
      (Core.mem v0 v3 ⊓ Core.mem v0 v2)))))))) ⊓
  Core.ball u (Core.exist (Core.mem v0 v1))

private theorem properReal (s : α → V) (k u : α) :
    Core.satisfies E (proper k u) s ↔ Core.properPowerFilter E (s k) (s u) := by
  simp only [proper, Core.ball, Core.bex, Core.subset, sat_all, sat_imp, sat_inf,
    sat_ex, sat_iff, memClause, Option.elim, Core.properPowerFilter, Core.powerFilter,
    Core.boolSubset, and_assoc]

private def nonprincipal (k u : α) : Form α :=
  (proper k u ⊓ Core.univ ((proper (s1 k) v0).imp
    ((Core.subset (s1 u) v0).imp (Core.eq v0 (s1 u))))) ⊓
  Core.ball k (Core.univ ((Core.univ ((Core.mem v0 v1).iff (Core.eq v0 v2))).imp
    (Core.mem v0 (s2 u)).not))

private theorem npReal (s : α → V) (k u : α) :
    Core.satisfies E (nonprincipal k u) s ↔ Core.nonprincipalUltrafilter E (s k) (s u) := by
  simp only [nonprincipal, properReal, Core.ball, Core.subset, sat_all, sat_imp, sat_inf,
    sat_not, sat_eq, sat_iff, memClause, Option.elim, Core.nonprincipalUltrafilter,
    Core.powerUltrafilter, Core.boolSubset]

private def card (a b : α) : Form α :=
  Formula.relabel (fun i : Bool => if i then b else a) (Core.cardinalOf false true)

private theorem cardReal (s : α → V) (a b : α) :
    Core.satisfies E (card a b) s ↔ Core.measureCardinality E (s a) (s b) := by
  let _ := Core.interpret E
  simp only [card, Core.satisfies, Formula.realize_relabel, Core.measureCardinality]
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

private def complete (k u : α) : Form α :=
  Core.univ ((Core.subset v0 (s1 u)).imp
    ((Core.bex (s1 k) (card v1 v0)).imp
      (Core.bex (s1 u) (Core.univ ((Core.mem v0 v1).iff
        (Core.mem v0 (s3 k) ⊓ Core.ball v2 (Core.mem v1 v0)))))))

private theorem completeReal (s : α → V) (k u : α) :
    Core.satisfies E (complete k u) s ↔ Core.kappaComplete E (s k) (s k) (s u) := by
  simp only [complete, Core.ball, Core.bex, Core.subset, sat_all, sat_imp, sat_inf,
    sat_ex, sat_iff, memClause, Option.elim, cardReal, Core.kappaComplete, Core.boolSubset,
    Core.sizeBelow, Core.intersectionIn]

private def unary (p : Form Unit) (a : α) : Form α := Formula.relabel (fun _ => a) p

private theorem unaryReal (s : α → V) (p : Form Unit) (a : α) :
    Core.satisfies E (unary p a) s ↔ Core.satisfies E p (fun _ => s a) := by
  let _ := Core.interpret E
  exact Formula.realize_relabel

private def measurable (k : α) : Form α :=
  (unary (Core.initialOrdinal ()) k ⊓ Core.exist
    (unary (Core.omegaSet ()) v0 ⊓ Core.mem v0 (s1 k))) ⊓
  Core.exist (nonprincipal (s1 k) v0 ⊓ complete (s1 k) v0)

private theorem measurableReal (s : α → V) (k : α) :
    Core.satisfies E (measurable k) s ↔ Core.measurableCardinal E (s k) := by
  simp only [measurable, unaryReal, sat_inf, sat_ex, memClause, npReal, completeReal,
    Option.elim, Core.measurableCardinal, Core.uncountableInitialOrdinal, Core.measureOn]

private theorem least (H : modelsZF E) (h : ∃ a, Core.measurableCardinal E a) :
    ∃ k, Core.measurableCardinal E k ∧ ∀ x, E x k → ¬ Core.measurableCardinal E x := by
  obtain ⟨a,ha⟩ := h
  have oa := ((sizeRealize E (fun _ => a) () ()).2.2.1.mp ha.1.1).1
  obtain ⟨b,hb⟩ := cut H a (Core.measurableCardinal E)
    (measurable none) (Fin.elim0 : Fin 0 → V) (fun x => measurableReal _ _)
  by_cases ex : ∃ x, E x b
  · obtain ⟨k,hk,minimal⟩ := UP.minimal H b ex
    obtain ⟨ka,mk⟩ := (hb k).mp hk
    exact ⟨k,mk,fun x xk mx => minimal x xk ((hb x).mpr ⟨oa.1 k ka x xk,mx⟩)⟩
  exact ⟨a,ha,fun x xa mx => ex ⟨x,(hb x).mpr ⟨xa,mx⟩⟩⟩

private theorem targetInner (H : modelsZF E) {M : Set V} {j : V → M}
    (emb : Core.classEmbedding E M j) : Core.innerModel E ZF M := by
  let : Nonempty M := Nonempty.map j inferInstance
  refine ⟨fun _ _ h m => emb.1 h m,
    fun a o => (UP.ordinals H emb a ((Reflection.ordIff E a).mp o)).2.2, ?_⟩
  intro σ hs
  let r : Empty → Fin 0 := Empty.elim
  let s : Fin 0 → V := Fin.elim0
  let _ := Core.interpret E
  let _ := Core.interpret (fun x y : M => E x.val y.val)
  have h : Core.satisfies E (Formula.relabel r σ) s := by
    unfold Core.satisfies
    rw [Formula.realize_relabel, show s ∘ r = default from Subsingleton.elim _ _]
    exact H σ hs
  have t := (emb.2.2 _ s).mp h
  unfold Core.satisfies at t
  rw [Formula.realize_relabel, show (j ∘ s) ∘ r = default from Subsingleton.elim _ _] at t
  exact t

private theorem impossible (H : modelsZF E) {M : Set V} {j : V → M}
    (emb : Core.classEmbedding E M j) (full : ∀ x : V, x ∈ M)
    {k : V} (crit : Core.criticalPoint E M j k) (mk : Core.measurableCardinal E k)
    (small : ∀ x, E x k → ¬ Core.measurableCardinal E x) : False := by
  let p : TupleForm 1 := Core.ball 0 (measurable none).not
  have test (s : Fin 1 → V) :
      Core.satisfies E p s ↔ ∀ x, E x (s 0) → ¬ Core.measurableCardinal E x := by
    simp only [p, Core.ball, sat_all, sat_imp, memClause, sat_not, measurableReal, Option.elim]
  have h := (emb.2.2 p (fun _ => k)).mp ((test _).mpr small)
  have bij : Function.Bijective (Subtype.val : M → V) :=
    ⟨Subtype.val_injective, fun x => ⟨⟨x,full x⟩,rfl⟩⟩
  have t := (UP.isoTruth (fun x y : M => E x.val y.val) E Subtype.val bij
    (fun _ _ => Iff.rfl) p (j ∘ (fun _ => k))).mp h
  exact (test _).mp t k (Seed.movedUp H emb crit) mk

end ScottProof

/-- This form is independent of the choice of syntax program for L.
It applies to any presentation of L with the least-inner-model property. -/
theorem properInnerModelOfMeasurable {V : Type w} [Nonempty V] {E : V → V → Prop}
    (Z : ∀ σ ∈ ZFC, Core.satisfies E σ default) (h : ∃ k, Core.measurableCardinal E k) :
    ∃ M : Set V, Core.innerModel E ZF M ∧ ¬ ∀ x : V, x ∈ M := by
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  obtain ⟨k,mk,small⟩ := ScottProof.least H h
  obtain ⟨U,hu⟩ := mk.2
  obtain ⟨_,build⟩ := measurableEmbedding.{w}
  obtain ⟨M,j,emb,_,crit⟩ := build E Z k U mk.1 hu
  exact ⟨M,ScottProof.targetInner H emb,fun full =>
    ScottProof.impossible H emb full crit mk small⟩

theorem scott : Specs.JointFoundations.FND02.scott_type.{w} := by
  obtain ⟨P,inner⟩ := leastInnerModel.{w}
  refine ⟨P,?_⟩
  intro V _ E Z
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  obtain ⟨machine,_,_,_,compare⟩ := inner E H
  refine ⟨machine,?_⟩
  intro h vl
  obtain ⟨M,model,proper⟩ := properInnerModelOfMeasurable Z h
  apply proper
  intro x
  apply (compare M model).1
  obtain ⟨o,ho,D,laws,rep,_⟩ := machine
  have C : Context D P := ⟨H,ho,laws,rep⟩
  rw [Core.Constructible.vEqualsL,sat_all] at vl
  apply (inL_iff_level C (fun _ => x) () o).mpr
  exact (inL_iff_level C _ _ o).mp (vl x)

end JointFoundations.FND02
