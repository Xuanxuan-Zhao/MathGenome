import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexAnalysis.ExtendedFunctions
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C03_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C03_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D02_01
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Mul

namespace FourVolumeAnalysis.AN17
open scoped RealInnerProductSpace
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m : ℕ}
private theorem dot (q y : E m) : ⟪q, y⟫ = ∑ i, q i * y i := by
  simp [PiLp.inner_apply, mul_comm]

-- The gap is half the squared stationarity residual plus the sum of
-- the nonnegative coordinate slacks.
private theorem gap (A : E n →ₗ[ℝ] E m) (b x : E n) (a : Fin m → ℝ)
    (hx : ∀ i, |A x i| ≤ a i) (q : E m) :
    let D := ⟪q, A b⟫ - ‖LinearMap.adjoint A q‖ ^ 2 / 2 - ∑ i, a i * |q i|
    D ≤ ‖x - b‖ ^ 2 / 2 ∧
    (‖x - b‖ ^ 2 / 2 ≤ D → x = b - LinearMap.adjoint A q ∧
      ∀ i, q i * A x i = a i * |q i|) := by
  intro D
  have hi (i : Fin m) : q i * A x i ≤ a i * |q i| := by
    calc
      _ ≤ |q i * A x i| := le_abs_self _
      _ = |A x i| * |q i| := by rw [abs_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)
  have hs : ⟪q, A x⟫ ≤ ∑ i, a i * |q i| := by
    rw [dot]
    exact Finset.sum_le_sum fun i _ => hi i
  have h := norm_sub_sq_real (b - x) (LinearMap.adjoint A q)
  rw [real_inner_comm, LinearMap.adjoint_inner_left, map_sub, inner_sub_right,
    norm_sub_rev b x] at h
  have hn := sq_nonneg ‖b - x - LinearMap.adjoint A q‖
  dsimp [D]
  constructor
  · linarith
  intro he
  constructor
  · have hz : ‖b - x - LinearMap.adjoint A q‖ ^ 2 = 0 := by linarith
    have hz' := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    rw [← hz', sub_sub_cancel]
  · have eq : ⟪q, A x⟫ = ∑ i, a i * |q i| := by linarith
    rw [dot] at eq
    exact fun i => (Finset.sum_eq_sum_iff_of_le (fun j _ => hi j)).mp eq i (Finset.mem_univ _)

private theorem sqConv (b : E n) :
    IsConvex (fun x : E n => ((‖x - b‖ ^ 2 / 2 : ℝ) : WithTop ℝ)) := by
  apply (VariationalNotes.ConvexAnalysis.convex_iff_twoPoint _).mpr
  intro x y r s hx hy u v hu hv huv
  have h := ((convexOn_dist b convex_univ).pow (fun _ _ => dist_nonneg) 2).2
    (Set.mem_univ x) (Set.mem_univ y) hu hv huv
  simp only [Pi.pow_apply, dist_eq_norm, smul_eq_mul] at h
  simp only [WithTop.coe_eq_coe] at hx hy
  rw [← hx, ← hy, WithTop.coe_le_coe]
  linarith

private theorem indConv (K : Set (E m)) (hc : Convex ℝ K) : IsConvex (indicator K) := by
  classical
  apply (VariationalNotes.ConvexAnalysis.convex_iff_twoPoint _).mpr
  intro x y r s hx hy u v hu hv huv
  have h : x ∈ K := by by_contra hn; simp [indicator, hn] at hx
  have k : y ∈ K := by by_contra hn; simp [indicator, hn] at hy
  have hr : r = 0 := by simpa [indicator, h, eq_comm] using hx
  have hs : s = 0 := by simpa [indicator, k, eq_comm] using hy
  simp [indicator, hc h k hu hv huv, hr, hs]

private theorem conjLower (f : E n → WithTop ℝ) (l : E n →L[ℝ] ℝ)
    (x : E n) (r : ℝ) (h : f x = r) :
    ((l x - r : ℝ) : EReal) ≤ conjugate f l := by
  rw [conjugate_eq_iSup_sub, EReal.coe_sub]
  have he : toEReal (f x) = (r : EReal) := by rw [h]; rfl
  rw [← he]
  exact le_iSup (fun z => (l z : EReal) - toEReal (f z)) x

private theorem corner (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (q : E m) :
    ∃ y : E m, (∀ i, |y i| ≤ a i) ∧ ⟪q, y⟫ = ∑ i, a i * |q i| := by
  let y : E m := WithLp.toLp 2 (fun i => if 0 ≤ q i then a i else -a i)
  refine ⟨y, ?_, ?_⟩
  · intro i
    change |if 0 ≤ q i then a i else -a i| ≤ a i
    split <;> simp [abs_of_pos (ha i)]
  rw [dot]
  apply Finset.sum_congr rfl
  intro i _
  change q i * (if 0 ≤ q i then a i else -a i) = _
  split
  · rename_i h
    rw [abs_of_nonneg h, mul_comm]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h), mul_neg, mul_neg, mul_comm]

-- Testing the two suprema at b - A* q and a supporting corner gives
-- the reverse inequality for the Riesz vector of a Fenchel maximizer.
private theorem certificate (A : E n →ₗ[ℝ] E m) (b : E n)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (K : Set (E m)) (hK : K = {y | ∀ i, |y i| ≤ a i})
    (l : E m →L[ℝ] ℝ) (p : ℝ)
    (hl : -conjugate (fun x : E n => ((‖x - b‖ ^ 2 / 2 : ℝ) : WithTop ℝ))
      (-(l.comp A.toContinuousLinearMap)) - conjugate (indicator K) l = (p : EReal)) :
    ∃ q : E m, p ≤ ⟪q, A b⟫ - ‖LinearMap.adjoint A q‖ ^ 2 / 2 - ∑ i, a i * |q i| := by
  let q := (InnerProductSpace.toDual ℝ (E m)).symm l
  have hq (y : E m) : ⟪q, y⟫ = l y := InnerProductSpace.toDual_symm_apply
  let z := LinearMap.adjoint A q
  obtain ⟨y, hy, he⟩ := corner a ha q
  have hyK : y ∈ K := hK.symm ▸ hy
  have h₁ := conjLower (fun x : E n => ((‖x - b‖ ^ 2 / 2 : ℝ) : WithTop ℝ))
    (-(l.comp A.toContinuousLinearMap)) (b - z) (‖b - z - b‖ ^ 2 / 2) rfl
  have h₂ := conjLower (indicator K) l y 0 (by simp [indicator, hyK])
  have h := EReal.sub_le_sub (EReal.neg_le_neg_iff.2 h₁) h₂
  rw [hl, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
  change p ≤ -(-l (A (b - z)) - ‖b - z - b‖ ^ 2 / 2) - (l y - 0) at h
  rw [← hq, ← hq, he, ← LinearMap.adjoint_inner_left, inner_sub_right,
    show b - z - b = -z by abel, norm_neg] at h
  refine ⟨q, ?_⟩
  dsimp [z] at h
  rw [real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left] at h
  linarith

private theorem attain (A : E n →ₗ[ℝ] E m) (b x : E n)
    (K : Set (E m)) (hK : Convex ℝ K)
    (h₀ : ∃ x₀, A x₀ ∈ interior K) (hx : A x ∈ K)
    (hp : ∀ y, A y ∈ K → ‖x - b‖ ^ 2 / 2 ≤ ‖y - b‖ ^ 2 / 2) :
    ∃ l : E m →L[ℝ] ℝ, -conjugate (fun y : E n => ((‖y - b‖ ^ 2 / 2 : ℝ) : WithTop ℝ))
      (-(l.comp A.toContinuousLinearMap)) - conjugate (indicator K) l =
        ((‖x - b‖ ^ 2 / 2 : ℝ) : EReal) := by
  classical
  obtain ⟨x₀, hx₀⟩ := h₀
  let f := fun y : E n => ((‖y - b‖ ^ 2 / 2 : ℝ) : WithTop ℝ)
  have hf (y) : f y < ⊤ := WithTop.coe_lt_top _
  have hg (y) (hy : y ∈ K) : indicator K y < ⊤ := by simp [indicator, hy]
  have hc : ContinuousAt (indicator K) (A x₀) := by
    have he : indicator K =ᶠ[nhds (A x₀)] fun _ => (0 : WithTop ℝ) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx₀] with y hy
      simp [indicator, hy]
    exact continuousAt_const.congr he.symm
  have hv (y) (hy : A y ∈ K) :
      toEReal (f y + indicator K (A y)) = ((‖y - b‖ ^ 2 / 2 : ℝ) : EReal) := by
    rw [show indicator K (A y) = 0 by simp [indicator, hy], add_zero]
    rfl
  have hi : (⨅ y, toEReal (f y + indicator K (A y))) =
      ((‖x - b‖ ^ 2 / 2 : ℝ) : EReal) := by
    apply le_antisymm
    · exact iInf_le_of_le x (hv x hx).le
    apply le_iInf
    intro y
    by_cases hy : A y ∈ K
    · rw [hv y hy, EReal.coe_le_coe_iff]
      exact hp y hy
    · rw [show indicator K (A y) = ⊤ by simp [indicator, hy], WithTop.add_top]
      exact le_top
  exact (fenchelMaxBanach A.toContinuousLinearMap f (indicator K) ⟨x, hf x⟩ (sqConv b)
    ⟨A x, hg _ hx⟩ (indConv K hK)
    ⟨x₀, hf _, hg _ (interior_subset hx₀), hc⟩ _ hi).1

theorem boxQuadraticDuality : Specs.boxQuadraticDuality := by
  intro n m A b a ha K h₀ P D
  have hc : IsClosed K := by
    change IsClosed {y : E m | ∀ i, |y i| ≤ a i}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).abs continuous_const
  have hv : Convex ℝ K := by
    intro x hx y hy u v hu hv huv i
    change |u * x i + v * y i| ≤ a i
    calc
      _ ≤ |u * x i| + |v * y i| := abs_add_le _ _
      _ = u * |x i| + v * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ u * a i + v * a i := add_le_add (mul_le_mul_of_nonneg_left (hx i) hu)
        (mul_le_mul_of_nonneg_left (hy i) hv)
      _ = a i := by rw [← add_mul, huv, one_mul]
  have hn : (A ⁻¹' K).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := h₀
    exact ⟨x₀, show A x₀ ∈ K from interior_subset hx₀⟩
  obtain ⟨x, ⟨hx, hmin⟩, _⟩ := (projectionClosedConvex (A ⁻¹' K) hn
    (hc.preimage A.continuous_of_finiteDimensional) (hv.linear_preimage A)).1 b
  have hp : ∀ y, A y ∈ K → P x ≤ P y := by
    intro y hy
    dsimp [P]
    rw [norm_sub_rev x b, norm_sub_rev y b]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hmin y hy) 2)
      (by norm_num)
  obtain ⟨l, hl⟩ := attain A b x K hv h₀ hx hp
  obtain ⟨q, hq⟩ := certificate A b a ha K rfl l (P x) hl
  have weak (r) : D r ≤ P x := (gap A b x a hx r).1
  refine ⟨x, ⟨hx, hp⟩, ?_, ⟨q, fun r => (weak r).trans hq, le_antisymm hq (weak q)⟩, ?_⟩
  · intro y hy he
    exact ((gap A b y a hy q).2 (he.le.trans hq)).1.trans
      ((gap A b x a hx q).2 hq).1.symm
  · intro r hr
    exact (gap A b x a hx r).2 (hq.trans (hr q))

end FourVolumeAnalysis.AN17
