import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.SetTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
open JointFoundations.FND02
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe w
namespace JointFoundations.FND07
open Topology.Syntax

abbrev isFinite := @Topology.isFinite
abbrev familyOn := @Topology.familyOn
abbrev intersection := @Topology.intersection
abbrev isTopology := @Topology.isTopology
abbrev complement := @Topology.complement
abbrev isClosed := @Topology.isClosed
abbrev isClopen := @Topology.isClopen
abbrev isBasis := @Topology.isBasis
abbrev commonPoint := @Topology.commonPoint
abbrev basicIntersection := @Topology.basicIntersection
abbrev generatedBy := @Topology.generatedBy
abbrev isSubspace := @Topology.isSubspace
abbrev preimage := @Topology.preimage
abbrev isContinuous := @Topology.isContinuous
abbrev isHausdorff := @Topology.isHausdorff
abbrev covers := @Topology.covers
abbrev isCompact := @Topology.isCompact
abbrev finiteIntersectionProperty := @Topology.finiteIntersectionProperty

section
variable {M : Type w} [Nonempty M] (E : M → M → Prop) {α : Type} (s : α → M)

private theorem graphReal (f d : α) :
    @Formula.Realize L M (Core.interpret E) α (Core.functionGraph f d) s ↔
      Core.graphOn E (s f) (s d) :=
  (graphFormulas E s f d d).2.2.1

private theorem evalReal (f x y : α) :
    @Formula.Realize L M (Core.interpret E) α (Core.eval f x y) s ↔
      Core.graphValue E (s f) (s x) (s y) :=
  (graphFormulas E s f x y).2.1

end

theorem isFiniteSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (A : α) :
    @Formula.Realize L M (Core.interpret E) α (isFiniteF A) s ↔ Topology.isFinite E (s A) := by
  let _ := Core.interpret E
  simp only [isFiniteF, Topology.isFinite, omegaF, indF, Core.rangeEntry, Core.successor,
    Core.Omega.leastInductive, Core.Omega.inductiveSet, Core.Omega.nextSet, Core.isRange,
    Core.ball, Core.bex, Core.exactSet, Core.subset, Core.empty, Core.Omega.incl,
    Core.Omega.voidSet, univClause, existClause, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_inf, Formula.realize_not, Formula.realize_sup, memReal, eqReal, graphReal,
    evalReal, Option.elim]

theorem familyOnSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X C : α) :
    @Formula.Realize L M (Core.interpret E) α (familyOnF X C) s ↔ Topology.familyOn E (s X) (s C) := by
  let _ := Core.interpret E
  simp only [familyOnF, Topology.familyOn, Core.ball, Core.subset, Core.Omega.incl, univClause,
    Formula.realize_imp, memReal, Option.elim]

theorem intersectionSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (A B D : α) :
    @Formula.Realize L M (Core.interpret E) α (intersectionF A B D) s ↔ Topology.intersection E (s A) (s B) (s D) := by
  let _ := Core.interpret E
  simp only [intersectionF, Topology.intersection, Core.exactSet, univClause, Formula.realize_iff,
    Formula.realize_inf, memReal, Option.elim]

theorem isTopologySemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T : α) :
    @Formula.Realize L M (Core.interpret E) α (isTopologyF X T) s ↔ Topology.isTopology E (s X) (s T) := by
  let _ := Core.interpret E
  simp only [isTopologyF, Topology.isTopology, familyOnSemantics, intersectionSemantics,
    Core.ball, Core.bex, Core.exactSet, Core.subset, Core.empty, Core.Omega.incl,
    Core.Omega.voidSet, univClause, existClause, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_inf, Formula.realize_not, memReal, Option.elim]

theorem complementSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X A B : α) :
    @Formula.Realize L M (Core.interpret E) α (complementF X A B) s ↔ Topology.complement E (s X) (s A) (s B) := by
  let _ := Core.interpret E
  simp only [complementF, Topology.complement, Core.exactSet, univClause, Formula.realize_iff,
    Formula.realize_inf, Formula.realize_not, memReal, Option.elim]

theorem isClosedSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T A : α) :
    @Formula.Realize L M (Core.interpret E) α (isClosedF X T A) s ↔ Topology.isClosed E (s X) (s T) (s A) := by
  let _ := Core.interpret E
  simp only [isClosedF, Topology.isClosed, complementSemantics, Core.ball, Core.bex, Core.subset,
    Core.Omega.incl, univClause, existClause, Formula.realize_imp, Formula.realize_inf, memReal,
    Option.elim]

theorem isClopenSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T A : α) :
    @Formula.Realize L M (Core.interpret E) α (isClopenF X T A) s ↔ Topology.isClopen E (s X) (s T) (s A) := by
  let _ := Core.interpret E
  simp only [isClopenF, Topology.isClopen, isClosedSemantics, Formula.realize_inf, memReal]

theorem isBasisSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T B : α) :
    @Formula.Realize L M (Core.interpret E) α (isBasisF X T B) s ↔ Topology.isBasis E (s X) (s T) (s B) := by
  let _ := Core.interpret E
  simp only [isBasisF, Topology.isBasis, isTopologySemantics, Core.ball, Core.bex, Core.subset,
    Core.Omega.incl, univClause, existClause, Formula.realize_imp, Formula.realize_inf, memReal,
    Option.elim]

theorem commonPointSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X C x : α) :
    @Formula.Realize L M (Core.interpret E) α (commonPointF X C x) s ↔ Topology.commonPoint E (s X) (s C) (s x) := by
  let _ := Core.interpret E
  simp only [commonPointF, Topology.commonPoint, Core.ball, univClause, Formula.realize_imp,
    Formula.realize_inf, memReal, Option.elim]

theorem basicIntersectionSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X S V : α) :
    @Formula.Realize L M (Core.interpret E) α (basicIntersectionF X S V) s ↔ Topology.basicIntersection E (s X) (s S) (s V) := by
  let _ := Core.interpret E
  simp only [basicIntersectionF, Topology.basicIntersection, isFiniteSemantics,
    commonPointSemantics, Core.ball, Core.exactSet, Core.subset, Core.Omega.incl, univClause,
    existClause, Formula.realize_imp, Formula.realize_iff, Formula.realize_inf, memReal,
    Option.elim]

theorem generatedBySemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T S : α) :
    @Formula.Realize L M (Core.interpret E) α (generatedByF X T S) s ↔ Topology.generatedBy E (s X) (s T) (s S) := by
  let _ := Core.interpret E
  simp only [generatedByF, Topology.generatedBy, familyOnSemantics, isTopologySemantics,
    basicIntersectionSemantics, Core.ball, Core.bex, Core.exactSet, univClause, existClause,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_inf, memReal, Option.elim]

theorem isSubspaceSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T Y R : α) :
    @Formula.Realize L M (Core.interpret E) α (isSubspaceF X T Y R) s ↔ Topology.isSubspace E (s X) (s T) (s Y) (s R) := by
  let _ := Core.interpret E
  simp only [isSubspaceF, Topology.isSubspace, intersectionSemantics, isTopologySemantics,
    Core.ball, Core.bex, Core.exactSet, Core.subset, Core.Omega.incl, univClause, existClause,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_inf, memReal, Option.elim]

theorem preimageSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X f V U : α) :
    @Formula.Realize L M (Core.interpret E) α (preimageF X f V U) s ↔ Topology.preimage E (s X) (s f) (s V) (s U) := by
  let _ := Core.interpret E
  simp only [preimageF, Topology.preimage, Core.bex, Core.exactSet, univClause, existClause,
    Formula.realize_iff, Formula.realize_inf, memReal, evalReal, Option.elim]

theorem isContinuousSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T Y R f : α) :
    @Formula.Realize L M (Core.interpret E) α (isContinuousF X T Y R f) s ↔ Topology.isContinuous E (s X) (s T) (s Y) (s R) (s f) := by
  let _ := Core.interpret E
  simp only [isContinuousF, Topology.isContinuous, isTopologySemantics, preimageSemantics,
    Core.ball, Core.bex, univClause, existClause, Formula.realize_imp, Formula.realize_inf,
    memReal, graphReal, evalReal, Option.elim]

theorem isHausdorffSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T : α) :
    @Formula.Realize L M (Core.interpret E) α (isHausdorffF X T) s ↔ Topology.isHausdorff E (s X) (s T) := by
  let _ := Core.interpret E
  simp only [isHausdorffF, Topology.isHausdorff, isTopologySemantics, Core.ball, Core.bex,
    univClause, existClause, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
    memReal, eqReal, Option.elim, ne_eq]

theorem coversSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X C : α) :
    @Formula.Realize L M (Core.interpret E) α (coversF X C) s ↔ Topology.covers E (s X) (s C) := by
  let _ := Core.interpret E
  simp only [coversF, Topology.covers, Core.ball, Core.bex, univClause, existClause,
    Formula.realize_imp, Formula.realize_inf, memReal, Option.elim]

theorem isCompactSemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T : α) :
    @Formula.Realize L M (Core.interpret E) α (isCompactF X T) s ↔ Topology.isCompact E (s X) (s T) := by
  let _ := Core.interpret E
  simp only [isCompactF, Topology.isCompact, isFiniteSemantics, isTopologySemantics,
    coversSemantics, Core.ball, Core.subset, Core.Omega.incl, univClause, existClause,
    Formula.realize_imp, Formula.realize_inf, memReal, Option.elim]

theorem finiteIntersectionPropertySemantics {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X C : α) :
    @Formula.Realize L M (Core.interpret E) α (finiteIntersectionPropertyF X C) s ↔ Topology.finiteIntersectionProperty E (s X) (s C) := by
  let _ := Core.interpret E
  simp only [finiteIntersectionPropertyF, Topology.finiteIntersectionProperty, isFiniteSemantics,
    familyOnSemantics, commonPointSemantics, Core.ball, Core.subset, Core.Omega.incl, univClause,
    existClause, Formula.realize_imp, Formula.realize_inf, memReal, Option.elim]

end JointFoundations.FND07
