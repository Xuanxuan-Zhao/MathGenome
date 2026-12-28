import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FreeModules

/-! FND08-C03-03. The free left module is the standard Finsupp module.
The hom equivalence is oriented from linear maps to generator assignments. -/
noncomputable section
namespace JointFoundations.FND08.FreeModules

universe u v w t a b

def generator (R : Type u) [Ring R] {X : Type v} (x : X) :
    X →₀ R :=
  Finsupp.single x 1

def homEquiv (R : Type u) [Ring R] (X : Type v) (M : Type a) [AddCommGroup M] [Module R M] :
    ((X →₀ R) →ₗ[R] M) ≃ (X → M) :=
  (Finsupp.lift M R X).symm.toEquiv

def map (R : Type u) [Ring R] {X : Type v} {Y : Type w} (f : X → Y) :
    (X →₀ R) →ₗ[R] (Y →₀ R) :=
  (homEquiv R X (Y →₀ R)).symm (generator R ∘ f)

theorem smul_apply (R : Type u) [Ring R] (X : Type v) (c : R) (v : X →₀ R) (i : X) :
    (c • v) i = c * v i :=
  rfl

theorem restrict_apply (R : Type u) [Ring R] (X : Type v) (M : Type a) [AddCommGroup M] [Module R M] (h : (X →₀ R) →ₗ[R] M) (i : X) :
    homEquiv R X M h i = h (generator R i) :=
  rfl

theorem extend_apply (R : Type u) [Ring R] (X : Type v) (M : Type a) [AddCommGroup M] [Module R M] (f : X → M) (v : X →₀ R) :
    (homEquiv R X M).symm f v = ∑ i ∈ v.support, v i • f i :=
  rfl

theorem expansion (R : Type u) [Ring R] (X : Type v) (v : X →₀ R) :
    v = ∑ i ∈ v.support, v i • generator R i :=
  by
    have h : homEquiv R X (X →₀ R) LinearMap.id = generator R := rfl
    rw [← extend_apply R X (X →₀ R), ← h, Equiv.symm_apply_apply]
    rfl

theorem empty_zero (R : Type u) [Ring R] (X : Type v) [IsEmpty X] (v : X →₀ R) :
    v = 0 :=
  by
    apply Finsupp.ext
    intro i
    exact isEmptyElim i

theorem map_generator (R : Type u) [Ring R] (X : Type v) (Y : Type w) (f : X → Y) (i : X) :
    map R f (generator R i) = generator R (f i) :=
  by
    rw [← restrict_apply R X (Y →₀ R), map, Equiv.apply_symm_apply]
    rfl

theorem map_id (R : Type u) [Ring R] (X : Type v) :
    map R (id : X → X) = LinearMap.id :=
  by
    apply (homEquiv R X (X →₀ R)).injective
    funext i
    exact map_generator R X X id i

theorem map_comp (R : Type u) [Ring R] (X : Type v) (Y : Type w) (Z : Type t) (f : X → Y) (g : Y → Z) :
    map R (g ∘ f) = (map R g).comp (map R f) :=
  by
    apply (homEquiv R X (Z →₀ R)).injective
    funext i
    simp only [restrict_apply, LinearMap.comp_apply, map_generator, Function.comp_apply]

theorem natural_source (R : Type u) [Ring R] (X : Type v) (Y : Type w) (M : Type a) [AddCommGroup M] [Module R M] (f : X → Y) (h : (Y →₀ R) →ₗ[R] M) :
    homEquiv R X M (h.comp (map R f)) = homEquiv R Y M h ∘ f :=
  by
    funext i
    simp only [restrict_apply, LinearMap.comp_apply, map_generator, Function.comp_apply]

theorem natural_target (R : Type u) [Ring R] (X : Type v) (M : Type a) [AddCommGroup M] [Module R M] (N : Type b) [AddCommGroup N] [Module R N] (h : (X →₀ R) →ₗ[R] M) (k : M →ₗ[R] N) :
    homEquiv R X N (k.comp h) = k ∘ homEquiv R X M h :=
  rfl

end JointFoundations.FND08.FreeModules
