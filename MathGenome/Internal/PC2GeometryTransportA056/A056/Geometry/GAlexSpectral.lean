import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GAlexSpectral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace A056.Geometry
open scoped RealInnerProductSpace

private theorem dominant {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (off : ∀ i j, i ≠ j → 0 ≤ A i j)
    (conn : ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < A a b) i j)
    (hp : ∀ i, 0 < h i) (fixh : A.mulVec h = h)
    (r : ℝ) (hr : 1 ≤ r) (x : ι → ℝ) (hx : A.mulVec x = r • x) :
    ∃ c : ℝ, x = c • h := by
  have aux (z : ι → ℝ) (hz : A.mulVec z = r • z) (pos : ∃ j, 0 ≤ z j) :
      ∃ c : ℝ, z = c • h := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => z j / h j)
      Finset.univ_nonempty
    let c := z i / h i
    have hc : 0 ≤ c := by
      obtain ⟨j, hj⟩ := pos
      exact (div_nonneg hj (hp j).le).trans (hi j (Finset.mem_univ _))
    have bound (j) : z j ≤ c * h j :=
      (div_le_iff₀ (hp j)).mp (hi j (Finset.mem_univ _))
    refine ⟨c, funext fun j => ?_⟩
    change z j = c * h j
    induction conn i j with
    | refl => exact (div_mul_cancel₀ _ (hp i).ne').symm
    | @tail a b _ edge ih =>
      have nonpos (k) (_ : k ∈ Finset.univ) : A a k * (z k - c * h k) ≤ 0 := by
        by_cases e : a = k
        · subst k
          simp [ih]
        exact mul_nonpos_of_nonneg_of_nonpos (off _ _ e) (sub_nonpos.mpr (bound k))
      have zero : ∑ k, A a k * (z k - c * h k) = 0 := by
        apply le_antisymm (Finset.sum_nonpos nonpos)
        change 0 ≤ A.mulVec (z - c • h) a
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, fixh, hz, Pi.sub_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ih]
        exact sub_nonneg.mpr (le_mul_of_one_le_left (mul_nonneg hc (hp a).le) hr)
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonpos nonpos).mp zero b (Finset.mem_univ _))).resolve_left
          edge.2.ne')
  by_cases pos : ∃ j, 0 ≤ x j
  · exact aux x hx pos
  push Not at pos
  obtain ⟨c, hc⟩ := aux (-x) (by rw [Matrix.mulVec_neg, hx, smul_neg])
    ⟨Classical.arbitrary ι, neg_nonneg.mpr (pos _).le⟩
  exact ⟨-c, by rw [neg_smul, ← hc, neg_neg]⟩

private theorem spectralBound {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (C : InnerProductSpace.Core ℝ E)
    (T : E →ₗ[ℝ] E) (h : E)
    (symm : ∀ x y, C.inner x (T y) = C.inner (T x) y)
    (quad : ∀ x, C.inner x (T x) ≤ C.inner (T x) (T x))
    (dom : ∀ r : ℝ, 1 ≤ r → ∀ x, T x = r • x → ∃ c : ℝ, x = c • h)
    (x y : E) (hy : 0 < C.inner y (T y)) :
    C.inner x (T x) * C.inner y (T y) ≤ C.inner x (T y) ^ 2 := by
  let : InnerProductSpace.Core ℝ E := C
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore C.toCore
  have hs : T.IsSymmetric := fun u v => (symm u v).symm
  have nonpos (z : E) (hz : ⟪z, h⟫ = 0) : ⟪z, T z⟫ ≤ 0 := by
    let n := Module.finrank ℝ E
    have hn : Module.finrank ℝ E = n := rfl
    let b := hs.eigenvectorBasis hn
    rw [← b.sum_inner_mul_inner]
    apply Finset.sum_nonpos
    intro i _
    let r := hs.eigenvalues hn i
    have ev : T (b i) = r • b i := hs.apply_eigenvectorBasis hn i
    rw [← hs, ev, real_inner_smul_left, real_inner_comm z (b i)]
    by_cases hr : 0 < r
    · have q : ⟪b i, T (b i)⟫ ≤ ⟪T (b i), T (b i)⟫ := quad _
      rw [ev, real_inner_smul_left, real_inner_smul_right] at q
      have hp : 0 < r * ⟪b i, b i⟫ :=
        mul_pos hr (real_inner_self_pos.mpr (b.orthonormal.ne_zero i))
      have hr' : 1 ≤ r := le_of_mul_le_mul_right (by rwa [one_mul]) hp
      obtain ⟨c, hc⟩ := dom r hr' _ ev
      rw [hc, real_inner_smul_right, hz]
      simp
    · rw [← mul_assoc, mul_comm _ r, mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) (mul_self_nonneg _)
  change 0 < ⟪y, T y⟫ at hy
  have yn : ⟪y, h⟫ ≠ 0 := fun e => hy.not_ge (nonpos y e)
  let t := ⟪x, h⟫ / ⟪y, h⟫
  have ht := nonpos (x - t • y) (by
    rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ yn, sub_self])
  have cy : ⟪y, T x⟫ = ⟪x, T y⟫ := by rw [real_inner_comm, hs]
  rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, inner_sub_right,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, cy] at ht
  change ⟪x, T x⟫ * ⟪y, T y⟫ ≤ ⟪x, T y⟫ ^ 2
  linarith only [mul_nonpos_of_nonpos_of_nonneg ht hy.le, sq_nonneg (⟪x, T y⟫ - t * ⟪y, T y⟫)]

@[instance_reducible] private def weightedCore {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    InnerProductSpace.Core ℝ (ι → ℝ) where
  inner := weightedPair p
  conj_inner_symm x y := by
    simp only [weightedPair, RCLike.conj_to_real]
    apply Finset.sum_congr rfl
    intros
    ring
  re_inner_nonneg x := by
    change 0 ≤ weightedPair p x x
    exact Finset.sum_nonneg fun i _ => by
      rw [mul_assoc]
      exact mul_nonneg (hp i).le (mul_self_nonneg _)
  add_left x y z := by
    simp [weightedPair, mul_add, add_mul, Finset.sum_add_distrib]
  smul_left x y r := by
    simp only [weightedPair, Pi.smul_apply, smul_eq_mul, RCLike.conj_to_real, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  definite x hx := by
    have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ p i * x i * x i := by
      rw [mul_assoc]
      exact mul_nonneg (hp i).le (mul_self_nonneg _)
    funext i
    have e := (Finset.sum_eq_zero_iff_of_nonneg nn).mp hx i (Finset.mem_univ _)
    simpa [(hp i).ne'] using e

theorem alexSpectral : alexSpectralStatement := by
  intro ι _ _ p A h hp symm off conn hh fixh quad x y hy
  exact spectralBound (weightedCore p hp) A.mulVecLin h symm quad
    (dominant A h off conn hh fixh) x y hy

end A056.Geometry
