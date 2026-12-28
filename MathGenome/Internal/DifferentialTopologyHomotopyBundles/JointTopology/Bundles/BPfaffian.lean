import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPfaffian
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariantRules
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.FinRange
namespace JointTopology.Bundles.Pfaffian
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open InvariantData FormData ExteriorAlgebra
noncomputable section
universe u
set_option maxHeartbeats 800000
variable {m n k l : ℕ}

def vol (n : ℕ) : E n := ιMulti ℝ n (basis n)

lemma coeff_vol (n : ℕ) : coeff n (vol n) = 1 := by
  simp [coeff, vol, liftAlternating_apply_ιMulti, Module.Basis.det_self]

lemma two_mem (A : Mat n) : twoForm A ∈ ⋀[ℝ]^2 (V n) := by
  unfold twoForm
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  rw [exteriorPower, pow_two]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

lemma power_mem (A : Mat n) (m : ℕ) : twoForm A ^ m ∈ ⋀[ℝ]^(2*m) (V n) := by
  rw [exteriorPower, pow_mul]
  exact Submodule.pow_mem_pow _ (two_mem A) m

/-- Terms of excessive degree vanish in each separate summand. -/
lemma above (A : Mat n) (h : n < 2*m) : twoForm A ^ m = 0 := by
  have hz : (ιMulti ℝ (2*m) (M := V n)) = 0 := by
    apply (basis n).ext_alternating
    intro v hv
    have := Fintype.card_le_of_injective v hv
    simp at this
    omega
  have ha := power_mem A m
  rw [← ιMulti_span_fixedDegree, hz] at ha
  simpa using ha

/-- The coefficient functional recovers the full top exterior power. -/
lemma top (A : Mat n) (h : n = 2*m) :
    twoForm A ^ m = coeff n (twoForm A ^ m) • vol n := by
  have ha := power_mem A m
  rw [← h, ← ιMulti_span_fixedDegree] at ha
  generalize twoForm A ^ m = z at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    have hh : ιMulti ℝ n = (basis n).det.smulRight (vol n) := by
      apply (basis n).ext_alternating
      intro f hf
      let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      change ιMulti ℝ n (basis n ∘ σ) = ((basis n).det.smulRight (vol n)) (basis n ∘ σ)
      rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
      simp [vol, Module.Basis.det_self]
    rw [hh]
    simp [coeff_vol]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_smul, ← hx, ← hy]
  | smul a x _ hx => rw [map_smul, smul_assoc, ← hx]

lemma commute_two (A B : Mat n) : Commute (twoForm A) (twoForm B) := by
  unfold twoForm
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.sum_left
  intro i _
  apply Commute.sum_left
  intro j _
  apply Commute.smul_left
  apply Commute.sum_right
  intro k _
  apply Commute.sum_right
  intro l _
  apply Commute.smul_right
  have h := ιMulti_mul_ιMulti_anticomm (R := ℝ)
    ![basis n i, basis n j] ![basis n k, basis n l]
  change gen i * gen j * (gen k * gen l) = _
  simpa [ιMulti_succ_apply, Matrix.vecTail, gen, show (2:ℕ) * 2 = 4 by decide,
    show (-1 : ℤˣ)^4 = 1 by decide] using h

lemma cong_two (Q A : Mat n) :
    twoForm (Q * A * Q.transpose) = ExteriorAlgebra.map (Matrix.toLin' Q) (twoForm A) := by
  have hg (j : Fin n) : ExteriorAlgebra.map (Matrix.toLin' Q) (gen j) =
      ∑ i, Q i j • gen i := by
    unfold gen
    rw [map_apply_ι]
    simp only [← map_smul, ← map_sum, basis, Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
    congr 1
    ext i
    simp [Pi.single_apply, Matrix.col]
  simp only [twoForm, map_smul, map_sum, map_mul, hg, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul,
    Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have rev (f : Fin n → Fin n → Fin n → Fin n → E n) :
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
    conv_lhs =>
      arg 2; ext a
      arg 2; ext b
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [rev]
  iterate 4
    apply Finset.sum_congr rfl
    intro _ _
  congr 1
  ring

theorem Results.congruence : congruenceType := by
  intro m n h A Q
  have hv : coeff n (ExteriorAlgebra.map (Matrix.toLin' Q) (vol n)) = Q.det := by
    rw [vol, map_apply_ιMulti, coeff, liftAlternating_apply_ιMulti]
    simp only [dite_eq_left rfl, basis, Pi.basisFun_det_apply, Function.comp_def,
      Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
    exact Matrix.det_transpose Q
  unfold pf
  rw [cong_two, ← map_pow, top A h, map_smul, map_smul, hv, map_smul, coeff_vol]
  simp [mul_div_assoc, mul_comm]

/-- In an oriented orthonormal frame the inverse is the transpose. -/
theorem so_invariant (h : n = 2*m) (A Q : Mat n)
    (ho : Q.transpose * Q = 1) (hd : Q.det = 1) :
    pf m (Q * A * Q⁻¹) = pf m A := by
  have hi : Q⁻¹ = Q.transpose := Matrix.inv_eq_left_inv ho
  rw [hi, Results.congruence h, hd, one_mul]

def embed (f : Fin n → Fin k) : E n →ₐ[ℝ] E k :=
  ExteriorAlgebra.map ((basis n).constr ℝ (fun i => basis k (f i)))

lemma embed_gen (f : Fin n → Fin k) (i : Fin n) : embed f (gen i) = gen (f i) := by
  simp [embed, gen, map_apply_ι]

lemma embed_vol (f : Fin n → Fin k) : embed f (vol n) =
    ιMulti ℝ n (fun i => basis k (f i)) := by
  simp [embed, vol, map_apply_ιMulti, Function.comp_def]

lemma block_two (A : Mat n) (B : Mat k) :
    twoForm (block A B) = embed (Fin.castAdd k) (twoForm A) +
      embed (Fin.natAdd n) (twoForm B) := by
  have s (f : Fin (n+k) → E (n+k)) :
      ∑ i, f i = (∑ i : Fin n, f (finSumFinEquiv (Sum.inl i))) +
        ∑ i : Fin k, f (finSumFinEquiv (Sum.inr i)) := by
    rw [← Equiv.sum_comp finSumFinEquiv f, Fintype.sum_sum_type]
  simp only [twoForm, s, block, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    zero_smul, Finset.sum_const_zero, add_zero, zero_add, smul_add, map_smul,
    map_sum, map_mul, embed_gen]
  rfl

lemma two_zero (n : ℕ) : twoForm (0 : Mat n) = 0 := by simp [twoForm]

theorem Results.block : blockType := by
  intro m l n k h g A B
  let x := embed (Fin.castAdd k) (twoForm A)
  let y := embed (Fin.natAdd n) (twoForm B)
  have hc : Commute x y := by
    simpa only [block_two, two_zero, map_zero, add_zero, zero_add] using
      commute_two (Pfaffian.block A (0 : Mat k)) (Pfaffian.block (0 : Mat n) B)
  have he : (x+y)^(m+l) = ((m+l).choose m : ℝ) • (x^m * y^l) := by
    rw [hc.add_pow, Finset.sum_eq_single m]
    · rw [Nat.add_sub_cancel_left, Nat.cast_smul_eq_nsmul, ← nsmul_eq_mul']
    · intro i _ ne
      rcases lt_or_gt_of_ne ne with hi|hi
      · have hy : y^(m+l-i) = 0 := by
          unfold y
          rw [← map_pow, above B (by omega), map_zero]
        rw [hy, mul_zero, zero_mul]
      · have hx : x^i = 0 := by
          unfold x
          rw [← map_pow, above A (by omega), map_zero]
        rw [hx, zero_mul, zero_mul]
    · simp
  have hv : embed (Fin.castAdd k) (vol n) * embed (Fin.natAdd n) (vol k) = vol (n+k) := by
    rw [embed_vol, embed_vol, ιMulti_mul_ιMulti, Fin.append_castAdd_natAdd]
    rfl
  have hp : x^m * y^l =
      (coeff n (twoForm A ^ m) * coeff k (twoForm B ^ l)) • vol (n+k) := by
    unfold x y
    rw [← map_pow, ← map_pow, top A h, top B g, map_smul, map_smul, smul_mul_assoc,
      mul_smul_comm, hv, smul_smul]
    simp [coeff_vol]
  have hf : ((m+l).choose m : ℝ) * m.factorial * l.factorial = (m+l).factorial := by
    exact_mod_cast (show (m+l).choose m * m.factorial * l.factorial = (m+l).factorial by
      simpa using Nat.choose_mul_factorial_mul_factorial (show m ≤ m+l by omega))
  unfold pf
  rw [block_two, he, hp, map_smul, map_smul, coeff_vol, smul_eq_mul, smul_eq_mul]
  field_simp
  rw [← hf]
  ring

theorem Results.normalization : normalizationType := by
  have h0 : coeff 0 1 = 1 := by simpa [vol] using coeff_vol 0
  refine ⟨fun a => ?_, by simp [signedEmpty, pf, h0], by simp [signedEmpty, pf, h0]⟩
  have hs : gen (1 : Fin 2) * gen 0 = -(gen (0 : Fin 2) * gen 1) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  have hv : gen (0 : Fin 2) * gen 1 = vol 2 := by
    simp [vol, ιMulti_succ_apply, gen, Matrix.vecTail]
  simp [pf, twoForm, Fin.sum_univ_two, hs, hv, coeff_vol]
  ring

def twoLinear (n : ℕ) : Mat n →ₗ[ℝ] E n where
  toFun := twoForm
  map_add' A B := by simp [twoForm, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c A := by
    simp only [twoForm, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul,
      ← Finset.smul_sum]
    rw [smul_comm]

theorem Results.form : formType.{u} := by
  intro d n m G _ _ L H h ρ hρ
  let f : PrincipalLieAlgebra L →ₗ[ℝ] E n :=
    (twoLinear n).comp ((2 * Real.pi)⁻¹ • ρ)
  let T : Tensor L m := (m.factorial : ℝ)⁻¹ • (coeff n).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℝ m (E n)).compLinearMap (fun _ => f))
  have ht (v : Fin m → PrincipalLieAlgebra L) : T v = mixed m ρ v := by
    change (m.factorial : ℝ)⁻¹ * coeff n (List.ofFn (fun i => f (v i))).prod =
      coeff n (List.ofFn (fun i => f (v i))).prod / m.factorial
    rw [div_eq_inv_mul]
  have hd (x : PrincipalLieAlgebra L) : T (fun _ => x) =
      pf m ((2 * Real.pi)⁻¹ • ρ x) := by
    rw [ht]
    simp [mixed, pf]
  let P : homogeneous H m :=
    ⟨fun x => pf m ((2 * Real.pi)⁻¹ • ρ x), ⟨T, hd⟩, by
      intro g x
      obtain ⟨Q, _, hq, hx⟩ := hρ g
      dsimp only
      rw [hx, ← smul_mul_assoc, ← mul_smul_comm, Results.congruence h, hq, one_mul]⟩
  have hs (σ : Equiv.Perm (Fin m)) (v : Fin m → PrincipalLieAlgebra L) :
      T (v ∘ σ) = T v := by
    rw [ht, ht]
    unfold mixed
    apply congrArg (fun z => coeff n z / m.factorial)
    apply (σ.ofFn_comp_perm (fun i => f (v i))).prod_eq'
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    exact commute_two _ _
  have eq : T = polarization P := (InvariantRules.polarizationRule P).2.2.1 T hd hs
  refine ⟨P, fun _ => rfl, fun v => by rw [← eq, ht], ?_⟩
  intro r M _ S A
  unfold characteristicForm polarizedForm multilinearWedge
  rw [← eq]
  simp only [ht]
  have hc {i j : ℕ} (hij : i = j) (w : smoothFormValue S i) :
      cast (congrArg (smoothFormValue S) hij) w = FormRules.shift hij w := by
    subst j
    rfl
  apply hc

namespace Results
abbrev pf : pfType := @Pfaffian.pf
abbrev signedEmpty : signedEmptyType := Pfaffian.signedEmpty
end Results
end
end JointTopology.Bundles.Pfaffian
