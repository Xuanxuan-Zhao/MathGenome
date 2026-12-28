import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Tensor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FreeModules

noncomputable section
namespace JointFoundations.FND08.Tensor
open FreeModules P103.BalancedTensor
universe u v w p v' w'

abbrev relations := @Specs.JointFoundations.FND08.Tensor.relations
abbrev ProductModule := @Specs.JointFoundations.FND08.Tensor.ProductModule
abbrev elementary := @Specs.JointFoundations.FND08.Tensor.elementary

variable (R : Type u) [CommRing R] (M : Type v) (N : Type w)
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

theorem generation : Specs.JointFoundations.FND08.Tensor.generationType := by
  intro R _ M N _ _ _ _
  apply top_unique
  intro z _
  obtain ⟨v, rfl⟩ := (relations R M N).mkQ_surjective z
  rw [expansion R _ v, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem equalClass (x y : M × N →₀ R) (h : x - y ∈ relations R M N) :
    (relations R M N).mkQ x = (relations R M N).mkQ y := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr h

def pairingQ : M →ₗ[R] N →ₗ[R] ProductModule R M N :=
  LinearMap.mk₂ R (elementary R M N)
    (by
      intro x y b
      unfold elementary Specs.JointFoundations.FND08.Tensor.elementary
      rw [← map_add]
      exact equalClass R M N _ _ (Submodule.subset_span (.inl ⟨x,y,b,rfl⟩)))
    (by
      intro r a b
      unfold elementary Specs.JointFoundations.FND08.Tensor.elementary
      rw [← map_smul]
      exact equalClass R M N _ _ (Submodule.subset_span (.inr (.inr (.inl ⟨r,a,b,rfl⟩)))))
    (by
      intro a x y
      unfold elementary Specs.JointFoundations.FND08.Tensor.elementary
      rw [← map_add]
      exact equalClass R M N _ _ (Submodule.subset_span (.inr (.inl ⟨a,x,y,rfl⟩))))
    (by
      intro r a b
      unfold elementary Specs.JointFoundations.FND08.Tensor.elementary
      rw [← map_smul]
      exact equalClass R M N _ _ (Submodule.subset_span (.inr (.inr (.inr ⟨r,a,b,rfl⟩)))))

variable {M N} {P : Type p} [AddCommGroup P] [Module R P]

def extend (f : M →ₗ[R] N →ₗ[R] P) : ProductModule R M N →ₗ[R] P :=
  (relations R M N).liftQ
    ((homEquiv R (M × N) P).symm (fun i => f i.1 i.2)) (by
      apply Submodule.span_le.mpr
      intro z hz
      apply LinearMap.mem_ker.mpr
      rcases hz with ⟨x,y,b,rfl⟩ | ⟨a,x,y,rfl⟩ | ⟨r,a,b,rfl⟩ | ⟨r,a,b,rfl⟩ <;>
        simp only [map_sub, map_add, map_smul] <;>
        simp [Specs.JointFoundations.FND08.FreeModules.generator, homEquiv])

@[simp] theorem extend_elem (f : M →ₗ[R] N →ₗ[R] P) (a : M) (b : N) :
    extend R f (elementary R M N a b) = f a b := by
  change homEquiv R (M × N) P ((homEquiv R (M × N) P).symm
    (fun i => f i.1 i.2)) (a,b) = _
  rw [Equiv.apply_symm_apply]

theorem extQ {f g : ProductModule R M N →ₗ[R] P}
    (h : ∀ a b, f (elementary R M N a b) = g (elementary R M N a b)) : f = g := by
  apply LinearMap.ext
  intro z
  have hz : z ∈ Submodule.span R (Set.range (Function.uncurry (elementary R M N))) := by
    rw [generation R M N]
    trivial
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨⟨a,b⟩,rfl⟩ := hx; exact h a b
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
  | smul _ _ _ h => simp [h]

variable (M N P)

def extensionEquiv : (M →ₗ[R] N →ₗ[R] P) ≃ₗ[R] (ProductModule R M N →ₗ[R] P) where
  toFun := extend R
  map_add' f g := by apply extQ R; intro a b; simp
  map_smul' r f := by apply extQ R; intro a b; simp
  invFun h := (pairingQ R M N).compr₂ h
  left_inv f := by
    ext a b
    exact extend_elem R f a b
  right_inv h := by
    apply extQ R
    intro a b
    rw [extend_elem]
    rfl

theorem universal : Specs.JointFoundations.FND08.Tensor.universalType := by
  intro R _ M N _ _ _ _ P _ _
  exact ⟨(extensionEquiv R M N P).symm, fun _ _ _ => rfl, extend_elem R⟩

def standardEquiv : ProductModule R M N ≃ₗ[R] TensorProduct R M N :=
  LinearEquiv.ofLinearMap (extend R (TensorProduct.mk R M N)) (TensorProduct.lift (pairingQ R M N))
    (by
      apply TensorProduct.ext
      ext a b
      exact extend_elem R (TensorProduct.mk R M N) a b)
    (by
      apply extQ R
      intro a b
      rw [LinearMap.comp_apply, extend_elem]
      rfl)

theorem standard_elem (a : M) (b : N) :
    standardEquiv R M N (elementary R M N a b) = TensorProduct.tmul R a b :=
  extend_elem R (TensorProduct.mk R M N) a b

theorem comparison : Specs.JointFoundations.FND08.Tensor.comparisonType := by
  intro R _ M N _ _ _ _
  let := commRightModule R M
  let : Module R (Tensor R M N) := rightModule
  let : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  refine ⟨standardEquiv R M N, commLinearEquiv, standard_elem R M N,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro X Y _ _ _ _ f g fo k
  let := commRightModule R X
  let : Module R (Tensor R X Y) := rightModule
  let : IsCentralScalar R X := ⟨fun _ _ => rfl⟩
  let h := (standardEquiv R X Y).symm.toLinearMap.comp
    ((TensorProduct.map f g).comp (standardEquiv R M N).toLinearMap)
  refine ⟨standardEquiv R X Y, commLinearEquiv, h, standard_elem R X Y,
    fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    change (standardEquiv R X Y).symm
      (TensorProduct.map f g (standardEquiv R M N (elementary R M N a b))) = _
    rw [standard_elem, TensorProduct.map_tmul]
    rfl
  · intro z
    exact LinearEquiv.apply_symm_apply _ _
  · intro z
    exact commAddEquiv_natural fo g f (fun _ => rfl) z
  · intro z
    simp [h]
  · intro z
    apply (commLinearEquiv (K := R) (A := X) (B := Y)).injective
    rw [LinearEquiv.apply_symm_apply]
    have hn := commAddEquiv_natural fo g f (fun _ => rfl)
      ((commAddEquiv (K := R) (A := M) (B := N)).symm z)
    rw [AddEquiv.apply_symm_apply] at hn
    exact hn

end JointFoundations.FND08.Tensor
