import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Getzler
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Mehler

noncomputable section
namespace IndexGeometry.GEO12.NormalOperator
open Getzler Mehler
open scoped TensorProduct
variable {m r : ℕ}

private theorem pair_mem (a b : Fin (2*m)) :
    wedge a * wedge b ∈ ⋀[ℂ]^2 (V m) := by
  change _ ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ (M := V m))) ^ 2
  rw [sq]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

variable (P : Local (2*m) (Coef r))

private theorem curvature_mem (i j : Fin (2*m)) :
    curvature P i j ∈ ⋀[ℂ]^2 (V m) :=
  Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (pair_mem a b)

private theorem twist_mem (k l : Fin r) :
    entry m k l P.modelPotential ∈ ⋀[ℂ]^2 (V m) := by
  simp only [Local.modelPotential, map_sum]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  change (P.F a b [] k l) • (wedge a * wedge b) ∈ _
  exact Submodule.smul_mem _ _ (pair_mem a b)

private theorem skew (i j : Fin (2*m)) :
    curvature P j i = -curvature P i j := by
  simp only [curvature, Local.R, ← Finset.sum_neg_distrib, ← neg_smul, ← neg_div, neg_sub]

private theorem linear_term (i j : Fin (2*m)) :
    P.modelConnection i [j] =
    ((-1/4 : ℂ) • curvature P i j) ⊗ₜ[ℂ] (1 : Coef r) := by
  simp only [Local.modelConnection, curvature, Finset.smul_sum, smul_smul,
    TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show -P.R i j a b / 8 = -1 / 4 * (P.R i j a b / 2) by ring]

theorem rescaled : statement := by
  intro m r Q
  obtain ⟨P,hR,hF,hsq,htrans⟩ := geometricTheorem Q
  obtain ⟨hw,hheat,hd⟩ := expansionTheorem P
  refine ⟨P,hR,hF,hsq,hw,fun N u hu j hj =>
    ⟨htrans N u hu j hj, hheat j, hd j⟩, ?_⟩
  let R : Spatial m := Matrix.of fun i j =>
    ⟨curvature P i j, two_central _ (curvature_mem P i j)⟩
  let F : Mat m r := Matrix.of fun k l =>
    ⟨entry m k l P.modelPotential, two_central _ (twist_mem P k l)⟩
  have hs : R.transpose = -R := by
    apply Matrix.ext
    intro i j
    exact Subtype.ext (skew P i j)
  have hr : ∀ i j, Two (R i j) := curvature_mem P
  have hf : ∀ k l, Two (F k l) := twist_mem P
  obtain ⟨hform,_,hpde,hpole,hdiag⟩ := Support.mehler R F hs hr hf
  refine ⟨R,F,fun _ _ => rfl,linear_term P,fun _ _ => rfl,hs,hr,hf,
    hform,hpde,hpole,hdiag,?_,?_⟩
  · intro t
    rw [smul_pow, smul_pow, matrix_nil R (reduce_two R hr),
      matrix_nil F (reduce_two F hf), smul_zero, smul_zero]
    exact ⟨rfl,rfl⟩
  · intro hm t ht
    rw [hdiag t ht]
    subst m
    simp [pref, root, twist, series]

end IndexGeometry.GEO12.NormalOperator
