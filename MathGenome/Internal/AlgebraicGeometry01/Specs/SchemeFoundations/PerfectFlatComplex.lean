import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.DerivedTensor
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Module.Projective

namespace Specs.SchemeFoundations.PerfectFlatComplex

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open Specs.DerivedFormalization.Cochains (qValue)
open Specs.DerivedFormalization.CochainTensorTransport (AdequateModel)
open Specs.DerivedFormalization.DerivedTensor (Model)

universe v u

noncomputable section

abbrev Complex (A : Type u) [CommRing A] := CochainComplex (ModuleCat.{v} A) ℤ

abbrev stalk (A : Type u) [CommRing A] : ModuleCat.{v} A ⥤ Complex.{v} A :=
  HomologicalComplex.single _ (.up ℤ) 0

variable {A : Type u} [CommRing A]

/-- Tensor every term and differential with the given module. -/
abbrev termTensor (X : Complex.{v} A) (N : ModuleCat.{v} A) : Complex.{v} A :=
  CochainComplex.of (fun i => ModuleCat.of A (X.X i ⊗[A] N))
    (fun i => ModuleCat.ofHom ((X.d i (i + 1)).hom.rTensor N))
    (fun i => by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      have h := ConcreteCategory.congr_hom (X.d_comp_d i (i + 1) (i + 1 + 1)) x
      change (X.d (i + 1) (i + 1 + 1) (X.d i (i + 1) x)) ⊗ₜ[A] y = 0
      rw [show X.d (i + 1) (i + 1 + 1) (X.d i (i + 1) x) = 0 from h,
        TensorProduct.zero_tmul])

/-- The map of termwise tensors uses the given map in each variable. -/
def termTensorMap {X Y : Complex.{v} A} {N M : ModuleCat.{v} A}
    (f : X ⟶ Y) (g : N ⟶ M) : termTensor X N ⟶ termTensor Y M :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (TensorProduct.map (f.f i).hom g.hom))
    (fun i => by
      simp only [termTensor, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      have h := ConcreteCategory.congr_hom (f.comm i (i + 1)) x
      change Y.d i (i + 1) (f.f i x) ⊗ₜ[A] g y =
        f.f (i + 1) (X.d i (i + 1) x) ⊗ₜ[A] g y
      rw [show Y.d i (i + 1) (f.f i x) = f.f (i + 1) (X.d i (i + 1) x) from h])

/-- A bounded flat complex with finite cohomology admits a bounded finite projective
representative. The tensor comparisons are through the map of these complexes and
are natural for every homomorphism of coefficient modules. -/
def perfectFlatComplexType : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A]
    (C : Complex.{max u v} A) (a b : ℤ), a ≤ b →
    (∀ i, i < a ∨ b < i → IsZero (C.X i)) →
    (∀ i, Module.Flat A (C.X i)) →
    (∀ i, Module.Finite A (C.homology i)) →
    ∃ (P : Complex.{max u v} A) (f : P ⟶ C),
      (∀ i, i < a ∨ b < i → IsZero (P.X i)) ∧
      (∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧
      QuasiIso f ∧
      (∀ N, QuasiIso (termTensorMap f (𝟙 N))) ∧
      ∃ (D : AdequateModel (ULift.ringEquiv.symm : A ≃+* ULift.{v} A)) (T : Model D),
        let q := qValue.{max u v} A
        let s := stalk.{max u v} A
        let F := T.toDescent.tensorFunctor
        ∃ (comparison : ∀ N, F.obj (q.obj C, q.obj (s.obj N)) ≅ q.obj (termTensor P N))
          (ordinary : ∀ N, F.obj (q.obj C, q.obj (s.obj N)) ≅ q.obj (termTensor C N)),
          (∀ N, (comparison N).hom ≫ q.map (termTensorMap f (𝟙 N)) = (ordinary N).hom) ∧
          ∀ {N M} (g : N ⟶ M),
            (F.map (𝟙 (q.obj C), q.map (s.map g)) ≫ (comparison M).hom =
              (comparison N).hom ≫ q.map (termTensorMap (𝟙 P) g)) ∧
            (F.map (𝟙 (q.obj C), q.map (s.map g)) ≫ (ordinary M).hom =
              (ordinary N).hom ≫ q.map (termTensorMap (𝟙 C) g))

end
end Specs.SchemeFoundations.PerfectFlatComplex
