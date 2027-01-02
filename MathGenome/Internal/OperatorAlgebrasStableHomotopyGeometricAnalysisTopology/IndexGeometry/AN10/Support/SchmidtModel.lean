import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.SchmidtModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.HilbertTensor

noncomputable section
namespace IndexGeometry.AN10.SchmidtModel
open HilbertTensor ExpandedFA.TraceIdeals HilbertSchmidtDefinitions HilbertSchmidtBasis TraceClassDefinitions
open scoped Classical InnerProductSpace TensorProduct
open UniformSpace Filter
universe u v
variable {I : Type u} {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] (b : HilbertBasis I ℂ K)
set_option maxHeartbeats 800000

lemma col (X : HS I K) (j : I) : op b X (b j) = X j := columnOperator_basis b X j

lemma mem (X : HS I K) : IsHilbertSchmidt (op b X) := columnOperator_finiteness b X

def coords : HS I K →ₗᵢ[ℂ] Scalar (I × I) where
  toLinearMap := matrixCoordinates b b b (hilbertBasis_isBasis b) (hilbertBasis_isBasis b)
  norm_map' := matrixCoordinates_norm b b b (hilbertBasis_isBasis b) (hilbertBasis_isBasis b)

lemma entry (X : HS I K) (j i : I) :
    coords b X (j,i) = ⟪b i, op b X (b j)⟫_ℂ := rfl

lemma pairing (X Y : HS I K) : IsTraceClass ((op b X).adjoint.comp (op b Y)) ∧
    ⟪X,Y⟫_ℂ = trace ((op b X).adjoint.comp (op b Y)) := by
  have ht := HilbertSchmidt.trace_inner_product ⟨_, mem b X⟩ ⟨_, mem b Y⟩ b b
    (hilbertBasis_isBasis b) (hilbertBasis_isBasis b)
  refine ⟨ht.1, ?_⟩
  rw [← (coords b).inner_map_map, lp.inner_eq_tsum]
  refine Eq.trans ?_ ht.2.2.symm
  exact tsum_congr fun p => RCLike.inner_apply' _ _

lemma onto : Function.Surjective (coords b) := by
  have h := (coords b).isometry.isClosedEmbedding.isClosed_range
  intro z
  change z ∈ Set.range (coords b)
  apply h.mem_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top z)
  apply Eventually.of_forall
  intro s
  refine ⟨∑ p ∈ s, lp.single 2 p.1 (z p • b p.2), ?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  rintro ⟨j,i⟩ _
  apply lp.ext
  funext ⟨k,l⟩
  rw [entry, col]
  by_cases hj : j = k <;> by_cases hi : i = l <;>
    simp [lp.single_apply, b.orthonormal.norm_eq_one, Ne.symm, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal, *]

lemma inj : Function.Injective (op b) := columnSynthesis_injective b

def liftOp (A : K →L[ℂ] K) (h : IsHilbertSchmidt A) : HS I K :=
  ((columnSynthesis_range b A).mpr h).choose

lemma lift_eq (A : K →L[ℂ] K) (h : IsHilbertSchmidt A) :
    op b (liftOp b A h) = A := ((columnSynthesis_range b A).mpr h).choose_spec

lemma lift_norm (A : K →L[ℂ] K) (h : IsHilbertSchmidt A) :
    ‖liftOp b A h‖ = hilbertSchmidtNorm ⟨A,h⟩ := by
  refine (columnOperator_norm b _ (mem b (liftOp b A h))).trans ?_
  apply congrArg hilbertSchmidtNorm
  exact Subtype.ext (lift_eq b A h)

def flipOp (X : HS I K) := liftOp b _ ((adjoint_finiteness _).mpr (mem b X))

lemma flip_eq (X : HS I K) : op b (flipOp b X) = (op b X).adjoint := lift_eq b _ _

lemma twice : Function.Involutive (flipOp b) := by
  intro X
  apply inj b
  rw [flip_eq, flip_eq, ContinuousLinearMap.adjoint_adjoint]

def conjugation : HS I K ≃ₗᵢ⋆[ℂ] HS I K where
  toFun := flipOp b
  invFun := flipOp b
  left_inv := twice b
  right_inv := twice b
  map_add' X Y := by
    apply inj b
    rw [flip_eq, map_add, map_add, map_add, flip_eq, flip_eq]
  map_smul' a X := by
    apply inj b
    rw [flip_eq, map_smul, map_smulₛₗ, map_smul, flip_eq]
  norm_map' X := by
    change ‖flipOp b X‖ = ‖X‖
    unfold flipOp
    rw [lift_norm, adjoint_norm ⟨_, mem b X⟩]
    exact (columnOperator_norm b X (mem b X)).symm

def act (A : K →L[ℂ] K) (X : HS I K) :=
  liftOp b _ (postcomp_finiteness _ A (mem b X))

lemma act_eq (A : K →L[ℂ] K) (X : HS I K) :
    op b (act b A X) = A.comp (op b X) := lift_eq b _ _

def left [Nontrivial K] (A : K →L[ℂ] K) : HS I K →L[ℂ] HS I K :=
  LinearMap.mkContinuous
    (show HS I K →ₗ[ℂ] HS I K from
      { toFun := act b A
        map_add' := fun X Y => by
          apply inj b
          rw [act_eq, map_add, map_add, act_eq, act_eq, ContinuousLinearMap.comp_add]
        map_smul' := fun a X => by
          apply inj b
          rw [act_eq, map_smul, map_smul, act_eq]
          ext
          simp })
    ‖A‖ (by
      intro X
      change ‖act b A X‖ ≤ _
      unfold act
      rw [lift_norm]
      have h := ideal_norm_bound ⟨_, mem b X⟩ A (ContinuousLinearMap.id ℂ K)
        (postcomp_finiteness _ A (mem b X))
      rw [ContinuousLinearMap.norm_id, mul_one] at h
      exact h.trans_eq (congrArg (‖A‖ * ·) (columnOperator_norm b X (mem b X)).symm))

def columnLeg (j : I) : K →ₗᵢ[ℂ] Tensor K (Scalar I) where
  toLinearMap := (simpleLeft (K := K) (delta j)).toLinearMap
  norm_map' x := by
    change ‖simple x (delta j)‖ = _
    rw [norm_simple, norm_delta, mul_one]

lemma tensorModel :
    ∃ C : K ≃ₗᵢ⋆[ℂ] Scalar I, ∃ U : HS I K ≃ₗᵢ[ℂ] Tensor K (Scalar I),
      ∀ x j, U (lp.single 2 j x) = simple x (C (b j)) := by
  have orth : OrthogonalFamily ℂ (fun _ : I => K) columnLeg := by
    intro i j hij x y
    change ⟪simple x (delta i), simple y (delta j)⟫_ℂ = 0
    rw [productInner K (Scalar I)]
    simp [delta, lp.inner_single_left, lp.single_apply, hij]
  let V := orth.linearIsometry
  let R := LinearMap.range V.toLinearMap
  have hc : IsClosed (R : Set (Tensor K (Scalar I))) :=
    V.isometry.isClosedEmbedding.isClosed_range
  have hs (x : K) (y : Scalar I) : simple x y ∈ R := by
    let f : Scalar I →L[ℂ] Tensor K (Scalar I) :=
      Completion.toComplL.comp (TensorProduct.mkL ℂ K (Scalar I) x)
    apply hc.mem_of_tendsto (f.hasSum (lp.hasSum_single ENNReal.ofNat_ne_top y))
    apply Eventually.of_forall
    intro s
    apply Submodule.sum_mem
    intro j _
    have he : (lp.single 2 j (y j) : Scalar I) = y j • delta j := by
      rw [delta, ← lp.single_smul, smul_eq_mul, mul_one]
    change f (lp.single 2 j (y j)) ∈ R
    rw [he, map_smul]
    exact R.smul_mem _ ⟨lp.single 2 j x, orth.linearIsometry_apply_single x⟩
  have hv : Function.Surjective V := by
    intro z
    change z ∈ R
    refine Completion.induction_on z hc ?_
    intro a
    induction a using TensorProduct.inductionOn with
    | add a c ha hc => rw [Completion.coe_add]; exact R.add_mem ha hc
    | tmul x y => exact hs x y
  refine ⟨b.repr.trans (starₗᵢ ℂ), LinearIsometryEquiv.ofSurjective V hv, ?_⟩
  intro x j
  have he : star (b.repr (b j)) = delta j := by
    rw [b.repr_self]
    apply lp.ext
    funext k
    by_cases e : j = k <;> simp [delta, lp.star_apply, lp.single_apply, e]
  change V (lp.single 2 j x) = simple x (star (b.repr (b j)))
  rw [he]
  exact orth.linearIsometry_apply_single x

lemma J_eq (X : HS I K) : op b (conjugation b X) = (op b X).adjoint := flip_eq b X
lemma JJ (X : HS I K) : conjugation b (conjugation b X) = X := twice b X

variable [Nontrivial K]

lemma L_eq (A : K →L[ℂ] K) (X : HS I K) :
    op b (left b A X) = A.comp (op b X) := act_eq b A X

lemma right_eq (A : K →L[ℂ] K) (X : HS I K) :
    op b (conjugation b (left b A (conjugation b X))) = (op b X).comp A.adjoint := by
  rw [J_eq, L_eq, J_eq, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

open InnerProductSpace in
lemma selectColumn (i j : I) (X : HS I K) :
    conjugation b (left b (rankOne ℂ (b i) (b j)) (conjugation b X)) =
      lp.single 2 i (X j) := by
  apply lp.ext
  funext k
  rw [← col b _ k, right_eq, adjoint_rankOne, ContinuousLinearMap.comp_apply,
    InnerProductSpace.rankOne_apply, map_smul, col]
  by_cases e : i = k
  · subst k
    rw [orthonormal_iff_ite.mp b.orthonormal, if_pos rfl, one_smul, lp.single_apply_self]
  · rw [orthonormal_iff_ite.mp b.orthonormal, if_neg e, zero_smul, lp.single_apply_ne _ _ _ (Ne.symm e)]

lemma commutes (T : HS I K →L[ℂ] HS I K) :
    T ∈ Star.Spec.commutant (HS I K) (Set.range (left b)) ↔
      ∃ A, ∀ X, T X = conjugation b (left b A (conjugation b X)) := by
  constructor
  · intro h
    obtain ⟨i⟩ : Nonempty I := by
      by_contra hn
      obtain ⟨x,y,ne⟩ := exists_pair_ne K
      apply ne
      apply b.repr.injective
      apply lp.ext
      funext j
      exact (hn ⟨j⟩).elim
    let J : HS I K →L⋆[ℂ] HS I K := conjugation b
    let S : HS I K →L[ℂ] HS I K := J.comp (T.comp J)
    let put := lp.singleContinuousLinearMap ℂ (fun _ : I => K) 2 i
    let get := lp.evalCLM ℂ (fun _ : I => K) 2 i
    let A := get.comp (S.comp put)
    have hs (X : HS I K) (j : I) : A (X j) = S X j := by
      let E := InnerProductSpace.rankOne ℂ (b i) (b j)
      have he : T (left b E (conjugation b X)) = left b E (T (conjugation b X)) :=
        DFunLike.congr_fun (h _ ⟨E,rfl⟩) (conjugation b X)
      have eq : S (lp.single 2 i (X j)) = lp.single 2 i (S X j) := by
        rw [← selectColumn b i j X, ← selectColumn b i j (S X)]
        change conjugation b (T (conjugation b (conjugation b (left b E (conjugation b X))))) =
          conjugation b (left b E (conjugation b (conjugation b (T (conjugation b X)))))
        rw [JJ, he, JJ]
      change S (lp.single 2 i (X j)) i = _
      rw [eq, lp.single_apply_self]
    have hall (X : HS I K) : S X = left b A X := by
      apply lp.ext
      funext j
      rw [← col b (left b A X), L_eq]
      change S X j = A (op b X (b j))
      rw [col, hs]
    refine ⟨A, fun X => ?_⟩
    rw [← hall]
    change T X = conjugation b (conjugation b (T (conjugation b (conjugation b X))))
    rw [JJ, JJ]
  · rintro ⟨A,hA⟩ _ ⟨B,rfl⟩
    apply ContinuousLinearMap.ext
    intro X
    change T (left b B X) = left b B (T X)
    apply inj b
    rw [hA, hA, right_eq, L_eq, L_eq, right_eq]
    rfl

theorem model : Spec.model.{u,v} := by
  intro I K _ _ _ _ _ b
  exact ⟨inj b, columnSynthesis_range b, pairing b,
    ⟨LinearIsometryEquiv.ofSurjective (coords b) (onto b), fun X i j => entry b X j i⟩,
    tensorModel b, left b, conjugation b, L_eq b, J_eq b, JJ b, commutes b⟩

end IndexGeometry.AN10.SchmidtModel
