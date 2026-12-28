import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BInvariant

namespace JointTopology.Bundles.BInvariant
open Specs.Geo0702.Core.Principal
noncomputable section
universe u

abbrev Tensor : InvariantExpected.TensorType := @InvariantData.Tensor
abbrev homogeneous : InvariantExpected.homogeneousType := @InvariantData.homogeneous
abbrev constant : InvariantExpected.constantType := @InvariantData.constant
abbrev invariantAlgebra : InvariantExpected.invariantAlgebraType := @InvariantData.invariantAlgebra
abbrev evaluate : InvariantExpected.evaluateType := @InvariantData.evaluate
abbrev polarization : InvariantExpected.polarizationType := @InvariantData.polarization
abbrev polarizedForm : InvariantExpected.polarizedFormType := @InvariantData.polarizedForm
abbrev characteristicForm : InvariantExpected.characteristicFormType := @InvariantData.characteristicForm

variable {d k : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
  {L : Manifold d .euclidean G} {H : LieStructure L}

theorem polarization_diagonal (Q : homogeneous H k) (x : PrincipalLieAlgebra L) :
    polarization Q (fun _ => x) = Q.val x := by
  have hn : (Fintype.card (Equiv.Perm (Fin k)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [polarization, InvariantData.polarization, smul_apply,
    sum_apply, MultilinearMap.domDomCongr_apply, Q.property.1.choose_spec x,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  exact inv_mul_cancel_left₀ hn _

theorem polarization_symmetric (Q : homogeneous H k) (σ : Equiv.Perm (Fin k))
    (v : Fin k → PrincipalLieAlgebra L) :
    polarization Q (v ∘ σ) = polarization Q v := by
  simp only [polarization, InvariantData.polarization, smul_apply,
    sum_apply, MultilinearMap.domDomCongr_apply]
  exact congrArg (fun z : ℝ => (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ • z)
    (Equiv.sum_comp (Equiv.mulLeft σ)
      (fun τ : Equiv.Perm (Fin k) => Q.property.1.choose (fun i => v (τ i))))

theorem homogeneous_smul (Q : homogeneous H k) (c : ℝ) (x : PrincipalLieAlgebra L) :
    Q.val (c • x) = c ^ k * Q.val x := by
  rw [← polarization_diagonal, ← polarization_diagonal Q x]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    (polarization Q).map_smul_univ (fun _ => c) (fun _ => x)

theorem degree_zero (Q : homogeneous H 0) : Q = constant H (Q.val 0) := by
  apply Subtype.ext
  funext x
  change Q.val x = Q.val 0
  rw [← polarization_diagonal, ← polarization_diagonal Q 0]
  exact congrArg (polarization Q) (Subsingleton.elim _ _)

end
end JointTopology.Bundles.BInvariant
