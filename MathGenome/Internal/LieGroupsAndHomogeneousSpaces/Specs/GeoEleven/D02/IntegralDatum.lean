import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.RootSystems
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Finiteness.Defs

/-! Integral root data in the cocharacter-lattice convention of Result D02.08. -/

open scoped TensorProduct

namespace GeoEleven.D02

universe u v

namespace IntegralRootDatum

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]

/-- The real vector space spanned by the lattice. -/
abbrev Realification (Λ : Type u) [AddCommGroup Λ] [Module ℤ Λ] :=
  ℝ ⊗[ℤ] Λ

/-- The canonical map of the lattice into its realification. -/
noncomputable def toReal : Λ →ₗ[ℤ] Realification Λ :=
  TensorProduct.mk ℤ ℝ Λ 1

/-- Real extension of an integral linear functional. -/
noncomputable def realRoot (α : Module.Dual ℤ Λ) : Module.Dual ℝ (Realification Λ) :=
  (((Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap).comp α).liftBaseChange ℝ

/-- The semisimple subspace spanned by the coroots. -/
noncomputable def corootSpan (coroots : Set Λ) : Submodule ℝ (Realification Λ) :=
  Submodule.span ℝ (toReal '' coroots)

/-- The common real kernel of the roots. -/
noncomputable def rootKernel (roots : Set (Module.Dual ℤ Λ)) :
    Submodule ℝ (Realification Λ) :=
  ⨅ α : roots, (realRoot α.val).ker

/-- Restrict a real-extended root to the coroot span. -/
noncomputable def restrictRoot (coroots : Set Λ) (α : Module.Dual ℤ Λ) :
    Module.Dual ℝ (corootSpan coroots) :=
  (realRoot α).comp (corootSpan coroots).subtype

/-- The restrictions of the roots to the coroot span. -/
noncomputable def restrictedRoots (roots : Set (Module.Dual ℤ Λ)) (coroots : Set Λ) :
    Set (Module.Dual ℝ (corootSpan coroots)) :=
  restrictRoot coroots '' roots

/-- The Euclidean system on the dual of the coroot span, with the given lattice pairings. -/
def HasEuclideanRootSystem (roots : Set (Module.Dual ℤ Λ)) (coroots : Set Λ)
    (pairing : roots ≃ coroots) : Prop :=
  ∃ metric : InnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan coroots)),
    letI := metric
    letI : NormedAddCommGroup (Module.Dual ℝ (corootSpan coroots)) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
    letI := InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan coroots)))
    LieAlgebrasAndRepresentations.IsRootSystem (restrictedRoots roots coroots) ∧
      ∀ α β : roots,
        (β.val (pairing α).val : ℝ) =
          2 * inner ℝ (restrictRoot coroots β.val) (restrictRoot coroots α.val) /
            inner ℝ (restrictRoot coroots α.val) (restrictRoot coroots α.val)

end IntegralRootDatum

/-- A finite free cocharacter lattice with paired integral roots and coroots. -/
structure IntegralRootDatum (Λ : Type u) [AddCommGroup Λ] [Module ℤ Λ] where
  free : Module.Free ℤ Λ
  finite : Module.Finite ℤ Λ
  roots : Set (Module.Dual ℤ Λ)
  coroots : Set Λ
  roots_finite : roots.Finite
  pairing : roots ≃ coroots
  isCompl : IsCompl (IntegralRootDatum.corootSpan coroots) (IntegralRootDatum.rootKernel roots)
  euclidean : IntegralRootDatum.HasEuclideanRootSystem roots coroots pairing

namespace IntegralRootDatum

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]
variable {Λ' : Type v} [AddCommGroup Λ'] [Module ℤ Λ']

/-- A lattice equivalence transports a root by precomposition with the inverse. -/
def transportRoot (e : Λ ≃ₗ[ℤ] Λ') (α : Module.Dual ℤ Λ) : Module.Dual ℤ Λ' :=
  α.comp e.symm.toLinearMap

/-- Isomorphisms preserve the roots and their paired coroots under the lattice equivalence. -/
structure Iso (D : IntegralRootDatum Λ) (D' : IntegralRootDatum Λ') where
  latticeEquiv : Λ ≃ₗ[ℤ] Λ'
  root_mem_iff : ∀ α : Module.Dual ℤ Λ,
    transportRoot latticeEquiv α ∈ D'.roots ↔ α ∈ D.roots
  map_coroot : ∀ α : D.roots,
    latticeEquiv (D.pairing α).val =
      (D'.pairing ⟨transportRoot latticeEquiv α.val, (root_mem_iff α.val).2 α.property⟩).val

end IntegralRootDatum

namespace IntegralDatumSpecs

open IntegralRootDatum

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]

def datumType : Type (u + 1) :=
  (Λ : Type u) → [AddCommGroup Λ] → [Module ℤ Λ] → Type u

def datumValue : datumType := IntegralRootDatum

set_option linter.checkUnivs false in
def isoType : Type (max (u + 1) (v + 1)) :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]
    {Λ' : Type v} [AddCommGroup Λ'] [Module ℤ Λ'],
    IntegralRootDatum Λ → IntegralRootDatum Λ' → Type (max u v)

def isoValue : isoType := Iso

def corootLatticeType : Type (u + 1) :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ], IntegralRootDatum Λ → Submodule ℤ Λ

def corootLatticeValue : corootLatticeType :=
  fun D => Submodule.span ℤ D.coroots

def isRegularType : Type (u + 1) :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ], IntegralRootDatum Λ → Realification Λ → Prop

def isRegularValue : isRegularType :=
  fun D x => ∀ α ∈ D.roots, realRoot α x ≠ 0

def rootSubsetType : Type (u + 1) :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ),
    {x : Realification Λ // isRegularValue D x} → Set (Module.Dual ℤ Λ)

def positiveRootsValue : rootSubsetType :=
  fun D x => {α | α ∈ D.roots ∧ 0 < realRoot α x.val}

def simpleRootsValue : rootSubsetType :=
  fun D x =>
    {α | α ∈ positiveRootsValue D x ∧
      ¬ ∃ β ∈ positiveRootsValue D x, ∃ γ ∈ positiveRootsValue D x, α = β + γ}

def realRootToRealType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]
    (α : Module.Dual ℤ Λ) (x : Λ), realRoot α (toReal x) = (α x : ℝ)

def restrictRootInjectiveType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ),
    Set.InjOn (restrictRoot D.coroots) D.roots

def emptyDatumType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ],
    ∃ D : IntegralRootDatum Λ, D.roots = ∅ ∧ D.coroots = ∅

end IntegralDatumSpecs
end GeoEleven.D02
