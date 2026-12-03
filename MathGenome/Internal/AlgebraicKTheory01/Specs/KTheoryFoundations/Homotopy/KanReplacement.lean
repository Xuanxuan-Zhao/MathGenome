import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Data.Finset.Max
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! The properties of functorial Kan replacement used in the classifying-space fiber argument. -/

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomotopicalAlgebra
open scoped Simplicial

universe u

namespace KTheoryFoundations.KanReplacementSpec

/-- A simplicial map is a weak equivalence when its geometric realization is one. -/
abbrev IsWeakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  TopologyModelSpec.IsWeakEquivalence (TopologyModelSpec.realization.map f).hom

open PartialOrder

private abbrev SimplexVertices (a : SimplexCategory) := ULift.{u} (Fin (a.len + 1))

private def lastVertexOrderHom (a : SimplexCategory) :
    NonemptyFiniteChains (SimplexVertices.{u} a) →o SimplexVertices.{u} a where
  toFun A := A.finset.max' A.nonempty
  monotone' _A B h := Finset.le_max' B.finset _ (h (Finset.max'_mem _ _))

private noncomputable def lastVertexOnPartOrd :
    SimplexCategory.toPartOrd.{u} ⋙ PartOrd.nonemptyFiniteChainsFunctor ⟶
      SimplexCategory.toPartOrd.{u} where
  app a := PartOrd.ofHom (lastVertexOrderHom a)
  naturality a b f := by
    classical
    apply PartOrd.hom_ext
    apply OrderHom.ext
    apply funext
    change ∀ A : NonemptyFiniteChains (SimplexVertices.{u} a), _
    intro A
    let f' : SimplexVertices.{u} a →o SimplexVertices.{u} b :=
      (SimplexCategory.toPartOrd.{u}.map f).hom
    change (A.map f').finset.max' (A.map f').nonempty = f' (A.finset.max' A.nonempty)
    apply le_antisymm
    · obtain ⟨x, hx, he⟩ := (A.mem_map_iff f' _).mp (Finset.max'_mem _ _)
      rw [← he]
      exact f'.monotone (Finset.le_max' _ _ hx)
    · apply Finset.le_max'
      exact (A.mem_map_iff f' _).mpr ⟨_, Finset.max'_mem _ _, rfl⟩

private def stdSimplexIsoNerve :
    SSet.stdSimplex.{u} ≅ SimplexCategory.toPartOrd.{u} ⋙ PartOrd.nerveFunctor :=
  NatIso.ofComponents (fun a => SSet.stdSimplex.isoNerve a.len) (by
    intro a b f
    ext d s
    rfl)

/-- The natural last-vertex map of subdivision. -/
noncomputable def subdivisionLastVertex : SSet.sd.{u} ⟶ 𝟭 SSet.{u} :=
  SSet.sd.descOfIsLeftKanExtension SSet.stdSimplex.sdIso.inv _ (by
    exact whiskerRight lastVertexOnPartOrd PartOrd.nerveFunctor ≫ stdSimplexIsoNerve.inv)

/-- The comparison with `Ex`, adjoint to the last-vertex map. -/
noncomputable def exUnit : 𝟭 SSet.{u} ⟶ SSet.ex.{u} :=
  (conjugateEquiv Adjunction.id SSet.sdExAdjunction) subdivisionLastVertex

def subdivisionLastVertexType := (SSet.sd.{u} ⟶ 𝟭 SSet.{u})
def exUnitType := (𝟭 SSet.{u} ⟶ SSet.ex.{u})

/-- The adjoint last-vertex comparison is a weak equivalence on every simplicial set. -/
def exUnitWeakEquivalence : Prop :=
  ∀ X : SSet.{u}, IsWeakEquivalence (exUnit.app X)

/-- Subdivision of every positive-dimensional horn inclusion is anodyne. -/
def subdividedHornsAnodyne : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 2)),
    SSet.anodyneExtensions (SSet.sd.{u}.map (SSet.horn (n + 1) k).ι)

/-- A horn in `Ex X` extends in `Ex (Ex X)` after applying the last-vertex comparison. -/
def exHornExtension : Prop :=
  ∀ (X : SSet.{u}) (n : ℕ) (k : Fin (n + 2))
    (f : (SSet.horn (n + 1) k : SSet.{u}) ⟶ SSet.ex.obj X),
      ∃ g : (Δ[n + 1] : SSet.{u}) ⟶ SSet.ex.obj (SSet.ex.obj X),
        (SSet.horn (n + 1) k).ι ≫ g = f ≫ exUnit.app (SSet.ex.obj X)

/-- The finite iterates of `Ex` as endofunctors of simplicial sets. -/
noncomputable def exIterate (n : ℕ) : SSet.{u} ⥤ SSet.{u} :=
  match n with
  | 0 => 𝟭 SSet.{u}
  | .succ k => exIterate k ⋙ SSet.ex

/-- The sequence of `Ex` iterates, with transition maps given by the unit. -/
noncomputable def exSequence (j : 𝟭 SSet.{u} ⟶ SSet.ex.{u}) :
    ℕ ⥤ (SSet.{u} ⥤ SSet.{u}) :=
  Functor.ofSequence (X := exIterate) (fun n =>
    (exIterate n).rightUnitor.inv ≫ whiskerLeft (exIterate n) j)

/-- The colimit of the sequence of `Ex` iterates. -/
noncomputable def exInfinity : SSet.{u} ⥤ SSet.{u} :=
  colimit (exSequence exUnit.{u})

/-- The map to the colimit from the initial iterate. -/
noncomputable def exInfinityUnit : 𝟭 SSet.{u} ⟶ exInfinity :=
  colimit.ι (exSequence exUnit.{u}) 0

def exInfinityType := (SSet.{u} ⥤ SSet.{u})
def exInfinityUnitType := (𝟭 SSet.{u} ⟶ exInfinity.{u})

open SSet.modelCategoryQuillen in
/-- The sequential `Ex` colimit is a functorial Kan replacement,
with comparison from the zeroth stage of the same sequence. -/
def functorialKanReplacement : Prop :=
  (∀ X, SSet.KanComplex (exInfinity.{u}.obj X)) ∧
  (∀ X, IsWeakEquivalence (exInfinityUnit.{u}.app X)) ∧
  PreservesFiniteLimits exInfinity.{u} ∧
  (∀ {X Y : SSet.{u}} (p : X ⟶ Y), Fibration p → Fibration (exInfinity.map p))

end KTheoryFoundations.KanReplacementSpec
