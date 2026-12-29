import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GKinematicExpansion
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C06_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GKinematicValuation
import Mathlib.LinearAlgebra.Vandermonde
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Pointwise Matrix
namespace A056.Geometry.GKinematicExpansion
open private scale_set from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GKinematicValuation
variable {n j : ℕ}

private theorem combine (w : Fin (n+1) → ℝ) (f : Fin (n+1) → Set (E n) → ℝ)
    (hf : ∀ i, IsContinuousInvariantValuation (f i)) :
    IsContinuousInvariantValuation (fun K => ∑ i, w i * f i K) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · exact Finset.sum_eq_zero fun i _ => by rw [(hf i).1.1, mul_zero]
  · intro K L hk ck hl cl hu
    dsimp only
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← mul_add, (hf i).1.2 K L hk ck hl cl hu]
  · exact continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).2.1
  · intro K hk ck x
    exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ((hf i).2.2.1 K hk ck x)
  · intro K hk ck g
    exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ((hf i).2.2.2 K hk ck g)

private theorem ball_pos (k : Fin (n+1)) :
    0 < intrinsicVolumeSet k.val (unitBody (E n) : Set (E n)) := by
  rw [intrinsicVolumeSet_coe]
  have hd : Module.finrank ℝ (E n) = n := by simp
  apply pos_of_mul_pos_right _ (kappaReal_pos (n-k.val)).le
  rw [intrinsicVolume_coeff hd (Nat.le_of_lt_succ k.isLt)]
  simp only [ite_self, mixedVolume_diagonal hd]
  exact mul_pos (by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)) (kappaReal_pos n)

private def radius (i : Fin (n+1)) : ℝ := i.val + 1

private theorem invert (x : Fin (n+1) → ℝ) :
    (Matrix.vandermonde radius)⁻¹ *ᵥ (Matrix.vandermonde radius *ᵥ x) = x := by
  have hi : Function.Injective (radius (n := n)) := by
    intro i l h
    simp only [radius, add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr hi)), Matrix.one_mulVec]

theorem coefficientValuations : GKinematicExpansionSpec.coefficientValuations := by
  intro n j hj
  let B := unitBody (E n)
  let D (i : Fin (n+1)) := radius i • (B : Set (E n))
  let f (i : Fin (n+1)) (K : Set (E n)) := kinematicIntegral j K (D i)
  let v (k : Fin (n+1)) := intrinsicVolumeSet k.val (B : Set (E n))
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.vandermonde radius
  let w (k i : Fin (n+1)) := M⁻¹ k i / v k
  refine ⟨fun k K => ∑ i, w k i * f i K, fun k => combine (w k) f fun i =>
    (GKinematicValuation.valuations hj (D i) (B.isCompact.smul _) (B.convex.smul _)).1, ?_⟩
  intro K L hk ck hl cl
  obtain ⟨a, ha, -⟩ := C06_02.hadwiger (GKinematicValuation.valuations hj K hk ck).2
  have he : (fun i => f i K) = M *ᵥ (fun k => a k * v k) := by
    funext i
    unfold f
    rw [ha (D i) (B.isCompact.smul _) (B.convex.smul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold D M v
    rw [scale_set (Nat.le_of_lt_succ k.isLt) B.isCompact B.convex
      (show 0 ≤ radius i by unfold radius; positivity)]
    exact mul_left_comm (a k) (radius i ^ k.val) (intrinsicVolumeSet k.val (B : Set (E n)))
  have hi : M⁻¹ *ᵥ (fun i => f i K) = fun k => a k * v k := by
    rw [he]
    exact invert _
  rw [ha L hl cl]
  refine Finset.sum_congr rfl fun k _ => congrArg (· * intrinsicVolumeSet k.val L) ?_
  dsimp only [w]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, eq_div_iff (show v k ≠ 0 from (ball_pos k).ne')]
  exact (congrFun hi k).symm

private theorem scaleCoefficients (hj : j ≤ n)
    (b : Fin (n+1) → Set (E n) → ℝ)
    (hb : ∀ K L : Set (E n), IsCompact K → Convex ℝ K → IsCompact L → Convex ℝ L →
      kinematicIntegral j K L = ∑ k, b k K * intrinsicVolumeSet k.val L)
    (k : Fin (n+1)) (K : Set (E n)) (hk : IsCompact K) (ck : Convex ℝ K) :
    b k ((2 : ℝ) • K) * 2^k.val = 2^(n+j) * b k K := by
  obtain ⟨a, -, ua⟩ := C06_02.hadwiger (GKinematicValuation.valuations hj K hk ck).2
  have h₁ : (fun i => b i K) = a := ua _ fun L hl cl => hb K L hk ck hl cl
  have h₂ : (fun i => b i ((2 : ℝ) • K) * 2^i.val / 2^(n+j)) = a := by
    apply ua
    intro L hl cl
    apply mul_left_cancel₀ (show (2 : ℝ)^(n+j) ≠ 0 by positivity)
    rw [← GKinematicValuation.scaling hj K L hk ck hl cl 2 (by norm_num),
      hb _ _ (hk.smul _) (ck.smul _) (hl.smul _) (cl.smul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scale_set (Nat.le_of_lt_succ i.isLt) hl cl (show (0 : ℝ) ≤ 2 by norm_num)]
    field_simp
  rw [mul_comm (2^(n+j) : ℝ)]
  exact (div_eq_iff (by positivity : (2 : ℝ)^(n+j) ≠ 0)).mp (congrFun (h₂.trans h₁.symm) k)

private theorem supported (k : Fin (n+1)) (φ : Set (E n) → ℝ)
    (hv : IsContinuousInvariantValuation φ)
    (hs : ∀ K : Set (E n), IsCompact K → Convex ℝ K →
      φ ((2 : ℝ) • K) * 2^k.val = 2^(n+j) * φ K) :
    ∃ c : ℝ, (k.val < j → c = 0) ∧ ∀ K : Set (E n), IsCompact K → Convex ℝ K →
      φ K = c * intrinsicVolumeSet (n-k.val+j) K := by
  obtain ⟨a, ha, ua⟩ := C06_02.hadwiger hv
  have he : (fun i : Fin (n+1) => a i * 2^(i.val+k.val) / 2^(n+j)) = a := by
    apply ua
    intro K hk ck
    apply mul_left_cancel₀ (show (2 : ℝ)^(n+j) ≠ 0 by positivity)
    rw [← hs K hk ck, ha _ (hk.smul _) (ck.smul _), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scale_set (Nat.le_of_lt_succ i.isLt) hk ck (show (0 : ℝ) ≤ 2 by norm_num), pow_add 2 i.val]
    field_simp
  have hz (i : Fin (n+1)) (h : i.val + k.val ≠ n+j) : a i = 0 := by
    by_contra hne
    exact h (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
      (mul_left_cancel₀ hne ((div_eq_iff (by positivity : (2 : ℝ)^(n+j) ≠ 0)).mp
        (congrFun he i))))
  by_cases h : k.val < j
  · refine ⟨0, fun _ => rfl, ?_⟩
    intro K hk ck
    rw [ha K hk ck, zero_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [hz i (by omega), zero_mul]
  · let l : Fin (n+1) := ⟨n-k.val+j, by omega⟩
    refine ⟨a l, fun h' => (h h').elim, ?_⟩
    intro K hk ck
    rw [ha K hk ck, Finset.sum_eq_single l]
    · intro i _ hi
      rw [hz i (by intro e; apply hi; apply Fin.ext; dsimp [l]; omega), zero_mul]
    · simp

theorem expansion : GKinematicExpansionSpec.expansion := by
  intro n j hj
  obtain ⟨b, hv, hb⟩ := coefficientValuations hj
  choose c hc hφ using fun k => supported k (b k) (hv k) (scaleCoefficients hj b hb k)
  let a (k : ℕ) : ℝ := if h : k < n+1 then c ⟨k,h⟩ else 0
  refine ⟨a, ?_⟩
  intro K L hk ck hl cl
  let f (k : ℕ) := a k * intrinsicVolumeSet (n-k+j) K * intrinsicVolumeSet k L
  calc
    kinematicIntegral j K L = ∑ k : Fin (n+1), f k.val := by
      rw [hb K L hk ck hl cl]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hφ k K hk ck, f, a, dite_eq_left k.isLt]
    _ = ∑ k ∈ Finset.range (n+1), f k := Fin.sum_univ_eq_sum_range f _
    _ = ∑ k ∈ Finset.Icc j n, f k := by
      symm
      apply Finset.sum_subset
      · intro k hk'
        simp only [Finset.mem_Icc, Finset.mem_range] at *
        omega
      · intro k hr hm
        have h := Finset.mem_range.mp hr
        simp only [Finset.mem_Icc] at hm
        simp only [f, a, dite_eq_left h, hc ⟨k,h⟩ (by dsimp; omega), zero_mul]
end A056.Geometry.GKinematicExpansion
