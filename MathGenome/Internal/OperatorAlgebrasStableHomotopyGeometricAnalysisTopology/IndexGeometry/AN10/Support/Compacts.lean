import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Compacts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Star

noncomputable section
namespace IndexGeometry.AN10.Compacts
open ExpandedFA.CStar
open Spec (H tensorSpace finiteCorners stableAlgebra)
universe u

abbrev SequenceSpace : Spec.SequenceSpaceType := Spec.SequenceSpace
abbrev basisVector : Spec.basisVectorType := Spec.basisVector
abbrev e11 : Spec.e11Type := Spec.e11
abbrev compactIdeal : Spec.compactIdealType := Spec.compactIdeal
abbrev K : Spec.KType := Spec.K
abbrev representation : Spec.representationType.{u} := Spec.representation
abbrev block : Spec.blockType.{u} := Spec.block
abbrev finiteCorner : Spec.finiteCornerType.{u} := Spec.finiteCorner
abbrev stabilization : Spec.stabilizationType.{u} := Spec.stabilization
abbrev B : Spec.BType.{u} := Spec.B
abbrev corner : Spec.cornerType.{u} := Spec.corner

theorem compact_iff : Spec.compact_iff := by
  intro T
  exact ⟨fun h => h.1, fun h => ⟨h, IdealApproximateIdentities.star_invariant
    _ compactIdeal T h⟩⟩

theorem faithful : Spec.faithful.{u} := by
  intro A _
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  exact (FaithfulGNS.sumOperator_norm (FaithfulGNS.gnsFamily (Unitization ℂ A))
    (Star.inclusion A a)).trans (Unitization.isometry_inr.norm_map_of_map_zero (by simp) a)

theorem corner_eq : Spec.corner_eq.{u} := by
  intro A _ a
  change finiteCorner A 1 (fun _ _ => a) = block A 0 0 a
  simp [finiteCorner, Spec.finiteCorner]

example : NonUnitalCStarAlgebra K := inferInstance
variable (A : Type u) [NonUnitalCStarAlgebra A]
example : NonUnitalCStarAlgebra (B A) := inferInstance

lemma block_apply (i j : ℕ) (a : A) (x : tensorSpace A) :
    block A i j a x = lp.single 2 i (representation A a (x j)) := rfl

@[simp] lemma block_zero (i j : ℕ) : block A i j 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  simp [block_apply]

lemma block_add (i j : ℕ) (a b : A) :
    block A i j (a+b) = block A i j a + block A i j b := by
  apply ContinuousLinearMap.ext
  intro x
  simp [block_apply, lp.single_add]

lemma block_smul (z : ℂ) (i j : ℕ) (a : A) :
    block A i j (z • a) = z • block A i j a := by
  apply ContinuousLinearMap.ext
  intro x
  simp [block_apply, lp.single_smul]

lemma block_star (i j : ℕ) (a : A) :
    star (block A i j a) = block A j i (star a) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [block_apply, block_apply, lp.inner_single_left, lp.inner_single_right,
    map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma block_mul (i j k l : ℕ) (a b : A) :
    block A i j a * block A k l b =
      if j = k then block A i l (a*b) else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  by_cases h : j = k
  · subst k
    simp [ContinuousLinearMap.mul_apply, block_apply, lp.single_apply]
  · simp [h, ContinuousLinearMap.mul_apply, block_apply, lp.single_apply, Pi.single_eq_of_ne h]

def pad {m : ℕ} (x : Matrix (Fin m) (Fin m) A) : Matrix (Fin (m+1)) (Fin (m+1)) A :=
  fun i j => Fin.lastCases 0 (fun k => Fin.lastCases 0 (x k) j) i

lemma pad_eq {m : ℕ} (x : Matrix (Fin m) (Fin m) A) :
    finiteCorner A (m+1) (pad A x) = finiteCorner A m x := by
  simp [finiteCorner, Spec.finiteCorner, Fin.sum_univ_castSucc, pad]

lemma nested : Monotone (fun m => Set.range (finiteCorner A m)) := by
  apply monotone_nat_of_le_succ
  rintro m _ ⟨x,rfl⟩
  exact ⟨pad A x, pad_eq A x⟩

lemma common_size {s t : Star.Operator (tensorSpace A)} (hs : s ∈ finiteCorners A)
    (ht : t ∈ finiteCorners A) :
    ∃ m, s ∈ Set.range (finiteCorner A m) ∧ t ∈ Set.range (finiteCorner A m) := by
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hs
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ht
  exact ⟨max m n, nested A (le_max_left _ _) hm, nested A (le_max_right _ _) hn⟩

lemma block_sum {m : ℕ} (i j : ℕ) (x : Fin m → A) :
    block A i j (∑ k, x k) = ∑ k, block A i j (x k) := by
  let f : A →+ Star.Operator (tensorSpace A) :=
    ⟨⟨block A i j, block_zero A i j⟩, block_add A i j⟩
  exact map_sum f x _

lemma finiteCorner_mul {m : ℕ} (x y : Matrix (Fin m) (Fin m) A) :
    finiteCorner A m (x*y) = finiteCorner A m x * finiteCorner A m y := by
  unfold finiteCorner Spec.finiteCorner
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, block_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finset.mul_sum, block_mul, Fin.val_inj]

def algebraicCorners : NonUnitalStarSubalgebra ℂ (Star.Operator (tensorSpace A)) where
  carrier := finiteCorners A
  zero_mem' := Set.mem_iUnion.mpr ⟨0, 0, by simp [finiteCorner, Spec.finiteCorner]⟩
  add_mem' := by
    intro s t hs ht
    obtain ⟨m, ⟨x,rfl⟩, ⟨y,rfl⟩⟩ := common_size A hs ht
    refine Set.mem_iUnion.mpr ⟨m, x+y, ?_⟩
    simp [Spec.finiteCorner, block_add, Finset.sum_add_distrib]
  mul_mem' := by
    intro s t hs ht
    obtain ⟨m, ⟨x,rfl⟩, ⟨y,rfl⟩⟩ := common_size A hs ht
    exact Set.mem_iUnion.mpr ⟨m, x*y, finiteCorner_mul A x y⟩
  smul_mem' := by
    intro z s hs
    obtain ⟨m,x,rfl⟩ := Set.mem_iUnion.mp hs
    refine Set.mem_iUnion.mpr ⟨m, z • x, ?_⟩
    simp [Spec.finiteCorner, block_smul, Finset.smul_sum]
  star_mem' := by
    intro s hs
    obtain ⟨m,x,rfl⟩ := Set.mem_iUnion.mp hs
    refine Set.mem_iUnion.mpr ⟨m, star x, ?_⟩
    simp [Spec.finiteCorner, star_sum, block_star, Matrix.star_apply]
    exact Finset.sum_comm

theorem stable_eq : Spec.stable_eq.{u} := by
  intro A _
  change closure (NonUnitalStarAlgebra.adjoin ℂ (algebraicCorners A : Set (Star.Operator (tensorSpace A))) : Set (Star.Operator (tensorSpace A))) =
    closure (algebraicCorners A : Set (Star.Operator (tensorSpace A)))
  rw [NonUnitalStarAlgebra.adjoin_eq]

end IndexGeometry.AN10.Compacts
