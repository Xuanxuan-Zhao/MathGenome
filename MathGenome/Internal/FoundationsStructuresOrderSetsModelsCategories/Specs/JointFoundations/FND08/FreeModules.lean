import Mathlib.LinearAlgebra.Finsupp.LSum

/-! FND08-C03-03. The free left module is the standard Finsupp module.
The hom equivalence is oriented from linear maps to generator assignments. -/
noncomputable section
namespace Specs.JointFoundations.FND08.FreeModules

universe u v w t a b

def generatorType :=
  ∀ (R : Type u) [Ring R] {X : Type v} (x : X),
    X →₀ R

def generator (R : Type u) [Ring R] {X : Type v} (x : X) :
    X →₀ R :=
  Finsupp.single x 1

def homEquivType :=
  ∀ (R : Type u) [Ring R] (X : Type v) (M : Type a) [AddCommGroup M] [Module R M],
    ((X →₀ R) →ₗ[R] M) ≃ (X → M)

def homEquiv (R : Type u) [Ring R] (X : Type v) (M : Type a) [AddCommGroup M] [Module R M] :
    ((X →₀ R) →ₗ[R] M) ≃ (X → M) :=
  (Finsupp.lift M R X).symm.toEquiv

def mapType :=
  ∀ (R : Type u) [Ring R] {X : Type v} {Y : Type w} (f : X → Y),
    (X →₀ R) →ₗ[R] (Y →₀ R)

def map (R : Type u) [Ring R] {X : Type v} {Y : Type w} (f : X → Y) :
    (X →₀ R) →ₗ[R] (Y →₀ R) :=
  (homEquiv R X (Y →₀ R)).symm (generator R ∘ f)

def smul_applyType : Prop :=
  ∀ (R : Type u) [Ring R] (X : Type v) (c : R) (v : X →₀ R) (i : X),
    (c • v) i = c * v i

def restrict_applyType : Prop :=
  ∀ (R : Type u) [Ring R] (X : Type v) (M : Type a) [AddCommGroup M] [Module R M] (h : (X →₀ R) →ₗ[R] M) (i : X),
    homEquiv R X M h i = h (generator R i)

def extend_applyType : Prop :=
  ∀ (R : Type u) [Ring R] (X : Type v) (M : Type a) [AddCommGroup M] [Module R M] (f : X → M) (v : X →₀ R),
    (homEquiv R X M).symm f v = ∑ i ∈ v.support, v i • f i

def expansionType : Prop :=
  ∀ (R : Type u) [Ring R] (X : Type v) (v : X →₀ R),
    v = ∑ i ∈ v.support, v i • generator R i

def empty_zeroType : Prop :=
  ∀ (R : Type u) [Ring R] (X : Type v) [IsEmpty X] (v : X →₀ R),
    v = 0

def map_generatorType : Prop :=
  ∀ (R : Type u) [Ring R] (X : Type v) (Y : Type w) (f : X → Y) (i : X),
    map R f (generator R i) = generator R (f i)

def map_idType : Prop :=
  ∀ (R : Type u) [Ring R] (X : Type v),
    map R (id : X → X) = LinearMap.id

def map_compType : Prop :=
  ∀ (R : Type u) [Ring R] (X : Type v) (Y : Type w) (Z : Type t) (f : X → Y) (g : Y → Z),
    map R (g ∘ f) = (map R g).comp (map R f)

def natural_sourceType : Prop :=
  ∀ (R : Type u) [Ring R] (X : Type v) (Y : Type w) (M : Type a) [AddCommGroup M] [Module R M] (f : X → Y) (h : (Y →₀ R) →ₗ[R] M),
    homEquiv R X M (h.comp (map R f)) = homEquiv R Y M h ∘ f

def natural_targetType : Prop :=
  ∀ (R : Type u) [Ring R] (X : Type v) (M : Type a) [AddCommGroup M] [Module R M] (N : Type b) [AddCommGroup N] [Module R N] (h : (X →₀ R) →ₗ[R] M) (k : M →ₗ[R] N),
    homEquiv R X N (k.comp h) = k ∘ homEquiv R X M h

end Specs.JointFoundations.FND08.FreeModules
