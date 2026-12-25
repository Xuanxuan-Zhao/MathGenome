import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_TensorPage
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.FiniteFiltrationConvergence

/-! Tensor comparison of the scalar and fiber-valued first-page rows. -/

noncomputable section

open CategoryTheory
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)
open AdvancedHomologicalAlgebra.FiniteFiltrationConvergence (closed closedCycles closedToPage)
open scoped TensorProduct

universe u v

namespace JointGeometry.PathSerre.TensorRowSpecs

open SkeletalSpecs (baseFiltration skeletalFiltration)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.FilteredPages.Specs (object)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev EndpointFiltration (B : BasedCW.{u}) := skeletalFiltration (endpoint B)

abbrev FiberCoefficient (B : BasedCW.{u}) (q : ℕ) := HC F₂ (fiber B) (q : ℤ)

variable {B : BasedCW.{u}}
variable (A : F03Specs.PageData (baseFiltration B))
variable (D : F03Specs.PageData (EndpointFiltration B))
variable (q : ℕ)

abbrev ScalarCoordinates := ∀ p : ℕ, object A 1 p p ≃ₗ[F₂] (Cell B p → F₂)
abbrev FiberCoordinates :=
  ∀ p : ℕ, object D 1 p ((p + q : ℕ) : ℤ) ≃ₗ[F₂] (Cell B p → FiberCoefficient B q)

abbrev Incidence (B : BasedCW.{u}) := ∀ p : ℕ, Cell B (p + 1) → Cell B p →₀ F₂

def ScalarIncidence (a : ScalarCoordinates A) (w : Incidence B) : Prop :=
  ∀ (p : ℕ) (x : object A 1 p p) (i : Cell B (p + 1)),
    a (p + 1) (reindex (object A 1) (by norm_cast) (by norm_cast)
      (A.differential 1 (by omega) p p x)) i =
        (w p i).sum (fun j s => s • a p x j)

def FiberIncidence (e : FiberCoordinates D q) (w : Incidence B) : Prop :=
  ∀ (p : ℕ) (x : object D 1 p ((p + q : ℕ) : ℤ)) (i : Cell B (p + 1)),
    e (p + 1) (reindex (object D 1) (by norm_cast) (by push_cast; omega)
      (D.differential 1 (by omega) p ((p + q : ℕ) : ℤ) x)) i =
        (w p i).sum (fun j s => s • e p x j)

abbrev endpointShort (p : ℕ) :=
  PageCohomology.shortComplex (EndpointFiltration B) D 1 (by omega)
    ((p : ℤ) - 1) (((p + q : ℕ) : ℤ) - 1)

/-- Ordinary base class of a closed scalar representative. -/
def scalarClass (p : ℕ) (c : (closed (baseFiltration B) p p : ModuleCat F₂)) :
    HC F₂ B.space p :=
  let F := baseFiltration B
  (HomologicalComplex.homologyMap (F.inclusion p) p)
    ((F.step p).homologyπ p (closedCycles F p p c))

/-- A single cycle realizes both the specified second-page class and the cell
coordinates on the first page. -/
def HasRepresentative {R : Type*} [Ring R] (T : ShortComplex (ModuleCat R))
    {Y W : Type*} (classOf : T.homology → Y) (observe : T.X₂ → W)
    (y : Y) (w : W) : Prop :=
  ∃ z : T.cycles, classOf (T.homologyπ z) = y ∧ observe (T.iCycles z) = w

def Representative
    (C : PageCohomology.Data (EndpointFiltration B) D)
    (a : ScalarCoordinates A) (e : FiberCoordinates D q)
    (p : ℕ) (E : (HC F₂ B.space p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂]
      object D 2 p ((p + q : ℕ) : ℤ))
    (c : (closed (baseFiltration B) p p : ModuleCat F₂)) (b : FiberCoefficient B q) : Prop :=
  HasRepresentative (endpointShort D q p)
    (C.nextIso 1 (by omega) ((p : ℤ) - 1) (((p + q : ℕ) : ℤ) - 1)).inv
    (fun t => e p (reindex (object D 1) (by omega) (by omega) t))
    (reindex (object D 2) (by omega) (by omega) (E (scalarClass (B := B) p c ⊗ₜ[F₂] b)))
    (fun i => a p (closedToPage (baseFiltration B) A 1 p p c) i • b)

/-- For any common row-finite incidence law, tensoring the scalar row yields
the fiber-valued row and induces the second-page comparison. -/
def RowComparison : Prop :=
  ∀ (B : BasedCW.{u})
    (A : F03Specs.PageData (baseFiltration B)) (_C₀ : PageCohomology.Data (baseFiltration B) A)
    (D : F03Specs.PageData (EndpointFiltration B)) (C : PageCohomology.Data (EndpointFiltration B) D)
    (q : ℕ) {κ : Type v} [Finite κ], Module.Basis κ F₂ (FiberCoefficient B q) →
    ∀ (a : ScalarCoordinates A) (e : FiberCoordinates D q) (w : Incidence B),
    ScalarIncidence A a w → FiberIncidence D q e w →
    (∀ p : ℕ, ∃ J : (object A 1 p p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂]
        object D 1 p ((p + q : ℕ) : ℤ),
      ∀ x b i, e p (J (x ⊗ₜ[F₂] b)) i = a p x i • b) ∧
    ∀ p : ℕ, ∃ E : (HC F₂ B.space p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂]
        object D 2 p ((p + q : ℕ) : ℤ),
      ∀ c b, Representative A D q C a e p E c b

end JointGeometry.PathSerre.TensorRowSpecs
