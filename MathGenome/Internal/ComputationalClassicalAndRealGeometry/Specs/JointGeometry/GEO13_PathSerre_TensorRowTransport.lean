import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_TensorRowComparison

/-! Tensor transport of cycles on the scalar first-page row. -/

noncomputable section

open CategoryTheory AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)
open scoped TensorProduct

universe u v

namespace JointGeometry.PathSerre.TensorRowSpecs

open SkeletalSpecs (baseFiltration)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.FilteredPages.Specs (object)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Read the two coordinates of an endpoint cycle after a change of grading.
This formulation works for two filtered cochain complexes over the same field. -/
def PageCycleTransported {R : Type*} [Field R]
    {Kₛ Kₜ : CochainComplex (ModuleCat.{u} R) ℤ}
    {Fₛ : Filtration Kₛ} {Fₜ : Filtration Kₜ}
    (A : F03Specs.PageData Fₛ) (D : F03Specs.PageData Fₜ)
    (C₀ : PageCohomology.Data Fₛ A) (C : PageCohomology.Data Fₜ D)
    (V : ModuleCat.{u} R) {I : Type*}
    (p : ℕ) (m s n : ℤ) (hp : (p : ℤ) = s+1) (hm : m = n+1)
    (a : object A 1 p p ≃ₗ[R] (I → R)) (e : object D 1 p m ≃ₗ[R] (I → V))
    (P : (object A 2 p p ⊗[R] V) ≃ₗ[R] object D 2 p m)
    (z₀ : (PageCohomology.shortComplex Fₛ A 1 (by omega) s s).cycles) (b : V) : Prop :=
  let S := PageCohomology.shortComplex Fₛ A 1 (by omega) s s
  let T := PageCohomology.shortComplex Fₜ D 1 (by omega) s n
  HasRepresentative T (C.nextIso 1 (by omega) s n).inv
    (fun t => e (reindex (object D 1) hp.symm hm.symm t))
    (reindex (object D 2) hp hm
      (P (reindex (object A 2) hp.symm hp.symm
        ((C₀.nextIso 1 (by omega) s s).inv (S.homologyπ z₀)) ⊗ₜ[R] b)))
    (fun i => a (reindex (object A 1) hp.symm hp.symm (S.iCycles z₀)) i • b)

variable {B : BasedCW.{u}} (A : F03Specs.PageData (baseFiltration B))

/-- The first-page short complex centered in scalar column `p`. -/
abbrev scalarShort (p : ℕ) :=
  PageCohomology.shortComplex (baseFiltration B) A 1 (by omega)
    ((p : ℤ) - 1) ((p : ℤ) - 1)

/-- Read a scalar cycle's quotient class at the natural grading indices. -/
def scalarCycleClass (C₀ : PageCohomology.Data (baseFiltration B) A)
    (p : ℕ) (z₀ : (scalarShort A p).cycles) : object A 2 p p :=
  reindex (object A 2) (by omega) (by omega)
    ((C₀.nextIso 1 (by omega) ((p : ℤ) - 1) ((p : ℤ) - 1)).inv
      ((scalarShort A p).homologyπ z₀))

/-- Read a scalar cycle as an element of the first page. -/
def scalarCycleValue (p : ℕ) (z₀ : (scalarShort A p).cycles) : object A 1 p p :=
  reindex (object A 1) (by omega) (by omega) ((scalarShort A p).iCycles z₀)

variable (D : F03Specs.PageData (EndpointFiltration B)) (q : ℕ)

/-- The same endpoint cycle realizes the tensor class and the pointwise product
of the scalar coordinates with the chosen fiber coefficient. -/
def TransportedCycle (C₀ : PageCohomology.Data (baseFiltration B) A)
    (C : PageCohomology.Data (EndpointFiltration B) D)
    (a : ScalarCoordinates A) (e : FiberCoordinates D q) (p : ℕ)
    (P : (object A 2 p p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂]
      object D 2 p ((p + q : ℕ) : ℤ))
    (z₀ : (scalarShort A p).cycles) (b : FiberCoefficient B q) : Prop :=
  PageCycleTransported A D C₀ C (FiberCoefficient B q) p ((p + q : ℕ) : ℤ)
    ((p : ℤ) - 1) (((p + q : ℕ) : ℤ) - 1) (by omega) (by omega) (a p) (e p) P z₀ b

/-- Transport on the actual page short complexes for a shared row-finite
incidence law. Only the fiber coefficient space needs a finite basis. -/
def CycleTransport : Prop :=
  ∀ (B : BasedCW.{u})
    (A : F03Specs.PageData (baseFiltration B)) (C₀ : PageCohomology.Data (baseFiltration B) A)
    (D : F03Specs.PageData (EndpointFiltration B)) (C : PageCohomology.Data (EndpointFiltration B) D)
    (q : ℕ) {κ : Type v} [Finite κ], Module.Basis κ F₂ (FiberCoefficient B q) →
    ∀ (a : ScalarCoordinates A) (e : FiberCoordinates D q) (w : Incidence B),
    ScalarIncidence A a w → FiberIncidence D q e w →
    (∀ p : ℕ, ∃ J : (object A 1 p p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂]
        object D 1 p ((p + q : ℕ) : ℤ),
      ∀ x b i, e p (J (x ⊗ₜ[F₂] b)) i = a p x i • b) ∧
    ∀ p : ℕ, ∃ P : (object A 2 p p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂]
        object D 2 p ((p + q : ℕ) : ℤ),
      ∀ z₀ b, TransportedCycle A D q C₀ C a e p P z₀ b

end JointGeometry.PathSerre.TensorRowSpecs
