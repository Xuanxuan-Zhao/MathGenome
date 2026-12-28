import MathGenome.Internal.AlgebraCore.Specs.P103.Ch11.TorBalance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

open CategoryTheory HomologicalComplex

universe u v

namespace JointTopology.Homotopy.HFreeCone

/-- Tensor on the right, allowing the module universe to differ from the ring universe. -/
noncomputable def tensorCoefficients {R : Type u} [CommRing R] (M : ModuleCat.{v} R) :
    ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj X := ModuleCat.of R (TensorProduct R X M)
  map f := ModuleCat.ofHom (f.hom.rTensor M)
  map_id X := ModuleCat.hom_ext (LinearMap.rTensor_id M X)
  map_comp f g := ModuleCat.hom_ext (LinearMap.rTensor_comp M g.hom f.hom)

instance {R : Type u} [CommRing R] (M : ModuleCat.{v} R) :
    (tensorCoefficients M).Additive where
  map_add := by
    intro X Y f g
    exact ModuleCat.hom_ext (LinearMap.rTensor_add M f.hom g.hom)

namespace Specs

-- The bottom degree is indexed by zero. ModuleCat uses left modules.
def contractible : Prop :=
  ∀ {R : Type u} [Ring R] (K : ChainComplex (ModuleCat.{v} R) ℕ)
    [∀ n, Projective (K.X n)], K.Acyclic → Nonempty (Homotopy (𝟙 K) 0)

def equivalence : Prop :=
  ∀ {R : Type u} [Ring R] {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    [∀ n, Projective (K.X n)] [∀ n, Projective (L.X n)]
    (f : K ⟶ L), QuasiIso f → homotopyEquivalences _ _ f

def tensorHomotopy : Prop :=
  ∀ {R : Type u} [CommRing R] (M : ModuleCat.{v} R) {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    {f g : K ⟶ L}, Homotopy f g →
    Nonempty (Homotopy
      (((tensorCoefficients M).mapHomologicalComplex _).map f)
      (((tensorCoefficients M).mapHomologicalComplex _).map g))

def tensorEquivalence : Prop :=
  ∀ {R : Type u} [CommRing R] (M : ModuleCat.{v} R) {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    (f : K ⟶ L), homotopyEquivalences _ _ f →
    homotopyEquivalences _ _ (((tensorCoefficients M).mapHomologicalComplex _).map f)

def homHomotopy : Prop :=
  ∀ {R : Type u} [Ring R] (M : ModuleCat.{v} R) {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    {f g : K ⟶ L}, Homotopy f g →
    Nonempty (Homotopy
      (((preadditiveYoneda.obj M).mapHomologicalComplex _).map ((opFunctor _ (.down ℕ)).map f.op))
      (((preadditiveYoneda.obj M).mapHomologicalComplex _).map ((opFunctor _ (.down ℕ)).map g.op)))

def homEquivalence : Prop :=
  ∀ {R : Type u} [Ring R] (M : ModuleCat.{v} R) {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    (f : K ⟶ L), homotopyEquivalences _ _ f →
    homotopyEquivalences _ _ (((preadditiveYoneda.obj M).mapHomologicalComplex _).map ((opFunctor _ (.down ℕ)).map f.op))

-- Right coefficients tensored with left chains, including nonabelian group rings.
open P103.Specs.Ch11.TorBalance (leftTensorFunctor)
universe w

def rightModuleTensorHomotopy : Prop :=
  ∀ {R : Type u} [Ring R] (M : ModuleCat.{w} Rᵐᵒᵖ)
    {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    {f g : K ⟶ L}, Homotopy f g →
    Nonempty (Homotopy
      (((leftTensorFunctor (R := R) M).mapHomologicalComplex _).map f)
      (((leftTensorFunctor (R := R) M).mapHomologicalComplex _).map g))

def rightModuleTensorEquivalence : Prop :=
  ∀ {R : Type u} [Ring R] (M : ModuleCat.{w} Rᵐᵒᵖ)
    {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    (f : K ⟶ L), homotopyEquivalences _ _ f →
    homotopyEquivalences _ _ (((leftTensorFunctor (R := R) M).mapHomologicalComplex _).map f)

end Specs
end JointTopology.Homotopy.HFreeCone
