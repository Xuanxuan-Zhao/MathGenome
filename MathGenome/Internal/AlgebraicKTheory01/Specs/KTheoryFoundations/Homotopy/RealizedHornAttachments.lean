import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial unitInterval

universe u

namespace KTheoryFoundations.RealizedHornAttachmentsSpec

open TopologyModelSpec

/-- The stage-zero inclusion into a sequential colimit of simplicial monomorphisms
is a realized weak equivalence if all comparisons to finite stages are. -/
def weakEquivalence_realizedColimit_stageZero : Prop :=
  ∀ {D : ℕ ⥤ SSet.{u}} {c : Cocone D}, IsColimit c →
    (∀ ⦃i j : ℕ⦄ (a : i ⟶ j), Mono (D.map a)) →
    (∀ n : ℕ, IsWeakEquivalence (realization.map (D.map (homOfLE (Nat.zero_le n)))).hom) →
    IsWeakEquivalence (realization.map (c.ι.app 0)).hom

/-- Realized sequential horn attachments are weak equivalences if the realized
horn inclusions admit strong deformation retractions. -/
def weakEquivalence_realizedHornAttachments : Prop :=
  (∀ (n : ℕ) (i : Fin (n + 2)),
    let f := (realization.map (SSet.horn (n + 1) i).ι).hom
    ∃ (r : C(realization.obj (Δ[n + 1] : SSet.{u}),
            realization.obj (SSet.horn (n + 1) i).toSSet)),
      r.comp f = ContinuousMap.id _ ∧
      ∃ H : (ContinuousMap.id _).Homotopy (f.comp r),
        ∀ (t : unitInterval) (x : realization.obj (SSet.horn (n + 1) i).toSSet),
          H (t, f x) = f x) →
  ∀ {X Y : SSet.{u}} (f : X ⟶ Y),
    MorphismProperty.transfiniteCompositionsOfShape
      (MorphismProperty.coproducts.{u} SSet.modelCategoryQuillen.J).pushouts ℕ f →
    IsWeakEquivalence (realization.map f).hom

end KTheoryFoundations.RealizedHornAttachmentsSpec
