import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.Examples
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MatrixStates
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Pure
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Irreducible
import Mathlib.Topology.ContinuousMap.Ideals

namespace IndexGeometry.AN10.C03.Examples
open States.Spec Star.Spec
open scoped ComplexOrder InnerProductSpace
universe u

theorem matrices : Spec.matrices.{u} :=
  ⟨MatrixStates.classification, MatrixStates.realization, MatrixStates.purity, MatrixStates.model⟩

variable {X : Type u} [TopologicalSpace X] [CompactSpace X]

private lemma pureMul {φ : C(X, ℂ) →L[ℂ] ℂ} (hp : IsPureState _ φ)
    (a b : C(X, ℂ)) : φ (a * b) = φ a * φ b := by
  obtain ⟨H, ng, ip, cs, π, ξ, _, hc, he, hn, _⟩ := Gns.existence _ φ hp.1.1
  have hi := (Pure.criterion _ H π ξ φ hp.1 hc he).mp hp
  have hm : π a ∈ commutant H (Set.range π) := by
    rintro _ ⟨c, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm a c]
  obtain ⟨z,hz⟩ := (Irreducible.scalarCommutant _ H π).mp hi _ hm
  have hξ : ⟪ξ, ξ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hn, hp.1.2, RCLike.ofReal_one]
  rw [he, he a, he b, map_mul, hz, mul_apply_eq_comp]
  simp only [smul_apply, one_apply_eq_self, inner_smul_right, hξ, mul_one]

private noncomputable def evalRep (x : X) : Representation C(X, ℂ) ℂ where
  toFun a := a x • (1 : ℂ →L[ℂ] ℂ)
  map_zero' := by simp
  map_add' a b := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]
  map_smul' z a := by simp [smul_smul]
  map_star' a := by simp [star_smul]

private lemma pureEval (x : X) : IsPureState C(X, ℂ) (ContinuousMap.evalCLM ℂ x) := by
  let φ : C(X, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
  have hp : IsPositiveFunctional _ φ := fun a => star_mul_self_nonneg (a x)
  have hs : IsState _ φ := by
    refine ⟨hp, Complex.ofReal_injective ?_⟩
    rw [PositiveExtension.normOneValue _ φ hp, Complex.ofReal_one]
    rfl
  have hc : Cyclic _ _ (evalRep x) 1 := by
    apply Function.Surjective.denseRange
    intro z
    exact ⟨ContinuousMap.const X z, mul_one z⟩
  have he (a : C(X, ℂ)) : φ a = ⟪(1 : ℂ), evalRep x a 1⟫_ℂ := by
    change a x = ⟪(1 : ℂ), a x * 1⟫_ℂ
    simp [RCLike.inner_apply]
  apply (Pure.criterion _ ℂ (evalRep x) 1 φ hs hc he).mpr
  apply (Irreducible.scalarCommutant _ ℂ (evalRep x)).mpr
  intro T _
  refine ⟨T 1, ContinuousLinearMap.ext fun z => ?_⟩
  change T z = T 1 * z
  simpa [mul_comm] using T.map_smul z (1 : ℂ)

theorem evaluations : Spec.evaluations.{u} := by
  intro X _ _ _ φ
  constructor
  · intro hp
    have hn : φ ≠ 0 := norm_ne_zero_iff.mp (hp.1.2.trans_ne one_ne_zero)
    let χ : WeakDual.characterSpace ℂ C(X, ℂ) := ⟨φ, hn, pureMul hp⟩
    obtain ⟨x,hx⟩ := (WeakDual.CharacterSpace.continuousMapEval_bijective X ℂ).2 χ
    exact ⟨x, ContinuousLinearMap.ext fun a => (DFunLike.congr_fun hx a).symm⟩
  · rintro ⟨x,rfl⟩
    exact pureEval x

end IndexGeometry.AN10.C03.Examples
