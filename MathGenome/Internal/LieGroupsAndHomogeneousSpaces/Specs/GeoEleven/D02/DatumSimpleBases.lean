import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.IntegralDatum
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.SimpleRoots

/-! The simple roots and coroots used in Result D02.08. -/

namespace GeoEleven.D02.DatumSimpleBasesSpecs

open IntegralRootDatum IntegralDatumSpecs
universe u

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]

/-- The index set of simple roots for the specified regular direction. -/
abbrev Simple (D : IntegralRootDatum Λ) (x : {x // isRegularValue D x}) :=
  simpleRootsValue D x

/-- The coroot corresponding to an integral root, viewed in the real coroot span. -/
noncomputable def corootVector (D : IntegralRootDatum Λ) (α : D.roots) :
    corootSpan D.coroots :=
  ⟨toReal (D.pairing α).val, Submodule.subset_span ⟨_, (D.pairing α).property, rfl⟩⟩

/-- A simple root as an element of the full root set. -/
def simpleRoot (D : IntegralRootDatum Λ) {x : {x // isRegularValue D x}}
    (α : Simple D x) : D.roots :=
  ⟨α.val, α.property.1.1⟩

def regularType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ),
    ∃ x, isRegularValue D x

def basesType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
    (x : {x // isRegularValue D x}),
    (∃ b : Module.Basis (Simple D x) ℝ (Module.Dual ℝ (corootSpan D.coroots)),
      ∀ i, b i = restrictRoot D.coroots i.val) ∧
    (∃ b : Module.Basis (Simple D x) ℝ (corootSpan D.coroots),
      ∀ i, b i = corootVector D (simpleRoot D i)) ∧
    (∃ b : Module.Basis (Simple D x) ℤ (corootLatticeValue D),
      ∀ i, (b i : Λ) = (D.pairing (simpleRoot D i)).val)

set_option linter.style.longLine false in
def dualCompatibilityType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
    (x : {x // isRegularValue D x}),
    ∃ metric : InnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)),
      let E := Module.Dual ℝ (corootSpan D.coroots)
      letI := metric
      letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
      letI := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
      let R := restrictedRoots D.roots D.coroots
      ∃ v : E,
        (∀ α : D.roots, inner ℝ v (restrictRoot D.coroots α.val) = realRoot α.val x.val) ∧
        LieAlgebrasAndRepresentations.IsRootSystem R ∧
        LieAlgebrasAndRepresentations.IsRootSystem (LieAlgebrasAndRepresentations.coroot '' R) ∧
        LieAlgebrasAndRepresentations.coroot '' (restrictRoot D.coroots '' Simple D x) =
          LieAlgebrasAndRepresentations.simpleRoots (LieAlgebrasAndRepresentations.coroot '' R) v ∧
        ∀ i j : Simple D x,
          ((j.val (D.pairing (simpleRoot D i)).val : ℤ) : ℝ) =
            inner ℝ (restrictRoot D.coroots j.val)
              (LieAlgebrasAndRepresentations.coroot (restrictRoot D.coroots i.val))

end GeoEleven.D02.DatumSimpleBasesSpecs
