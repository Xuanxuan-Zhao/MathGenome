import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTimeRank
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MOverlap
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

open Filter Set Metric
open scoped BigOperators Topology

namespace YeChenExp.MTimeRank

open Specs.YeChenExp.MCompactSetup
open MCompactSetup (normalizedConverges_iff_closedBall tau_tauInv)
open MAffineTimes (affine_zero affine_add affine_neg compose_orbit)
open MOverlap (bounded_charts)
open private phi_univalent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MOverlap
open private phi_differentiableAt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes

/-- Rounding in a fixed basis gives a cover by lattice-centered balls of one radius.
On each compact ball, only a finite set of centers is needed. -/
private theorem lattice_cover (v : Fin 3 → ℝ × ℂ) (hv : LinearIndependent ℝ v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ M : ℝ, ∃ A : Finset (Fin 3 → ℤ),
        closedBall (0 : ℝ × ℂ) M ⊆ ⋃ m ∈ A, ball (∑ i, (m i : ℝ) • v i) C := by
  classical
  have hdim : Fintype.card (Fin 3) = Module.finrank ℝ (ℝ × ℂ) := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  let basis := basisOfLinearIndependentOfCardEqFinrank hv hdim
  have hb (x : ℝ × ℂ) : ∑ i, basis.repr x i • v i = x := by
    simpa only [basis, coe_basisOfLinearIndependentOfCardEqFinrank] using basis.sum_repr x
  let C := (∑ i, ‖v i‖) + 1
  refine ⟨C, by dsimp [C]; positivity, fun M => ?_⟩
  apply (isCompact_closedBall (0 : ℝ × ℂ) M).elim_finite_subcover
    (fun m : Fin 3 → ℤ => ball (∑ i, (m i : ℝ) • v i) C) (fun _ => isOpen_ball)
  intro x _
  let m (i : Fin 3) : ℤ := ⌊basis.repr x i⌋
  refine mem_iUnion.mpr ⟨m, ?_⟩
  rw [mem_ball, dist_eq_norm]
  have heq : x - ∑ i, (m i : ℝ) • v i =
      ∑ i, (basis.repr x i - (m i : ℝ)) • v i := by
    simp only [sub_smul, Finset.sum_sub_distrib, hb]
  rw [heq]
  calc
    _ ≤ ∑ i, ‖(basis.repr x i - (m i : ℝ)) • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_of_le_one_left (norm_nonneg _)
      change |basis.repr x i - (⌊basis.repr x i⌋ : ℤ)| ≤ 1
      rw [Int.self_sub_floor, Int.abs_fract]
      exact (Int.fract_lt_one _).le
    _ < C := by dsimp [C]; linarith

variable {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}

private theorem translation_add (d : CompactData c μ) (s : Rescaling ultra)
    {p q : ℕ → ℤ} {b e : ℂ} (hp : HasAffineLimit d s p 1 b)
    (hq : HasAffineLimit d s q 1 e) :
    HasAffineLimit d s (fun n => p n + q n) 1 (b + e) := by
  simpa only [one_mul] using affine_add d s p q 1 b 1 e hp hq

private theorem translation_zsmul (d : CompactData c μ) (s : Rescaling ultra)
    {p : ℕ → ℤ} {b : ℂ} (hp : HasAffineLimit d s p 1 b) (m : ℤ) :
    HasAffineLimit d s (fun n => m * p n) 1 (m • b) := by
  induction m using Int.induction_on with
  | zero => simpa using affine_zero d s
  | succ m ih =>
    simpa only [add_mul, one_mul, add_zsmul, one_zsmul] using translation_add d s ih hp
  | pred m ih =>
    have hneg : HasAffineLimit d s (fun n => -p n) 1 (-b) := by
      simpa using affine_neg d s p 1 b hp
    simpa only [sub_eq_add_neg, add_mul, neg_mul, one_mul, add_zsmul, neg_zsmul, one_zsmul] using
      translation_add d s ih hneg

private theorem translation_sum {ι : Type*} (d : CompactData c μ) (s : Rescaling ultra)
    (p : ι → ℕ → ℤ) (b : ι → ℂ) (h : ∀ i, HasAffineLimit d s (p i) 1 (b i))
    (A : Finset ι) :
    HasAffineLimit d s (fun n => ∑ i ∈ A, p i n) 1 (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using affine_zero d s
  | insert i A hi hA =>
    simpa only [Finset.sum_insert hi] using translation_add d s (h i) hA

private theorem chart_ball_open (d : CompactData c μ) (s : Rescaling ultra)
    (n : ℕ) (t : ℤ) {M : ℝ} (hM : 0 < M)
    (hd : closedBall 0 M ⊆ orbitDomain d s n t) (hne : deriv (phi d s n t) 0 ≠ 0) :
    IsOpen (phi d s n t '' ball 0 M) := by
  have hu := phi_univalent d s n t (ball_subset_closedBall.trans hd)
  have ha : AnalyticOnNhd ℂ (phi d s n t) (ball 0 M) :=
    (show DifferentiableOn ℂ (phi d s n t) (ball 0 M) from
      fun z hz => (hu.1.2 z hz).differentiableWithinAt).analyticOnNhd isOpen_ball
  rcases ha.is_constant_or_isOpen (convex_ball (0 : ℂ) M).isPreconnected with h | h
  · obtain ⟨w, hw⟩ := h
    have he : phi d s n t =ᶠ[𝓝 0] fun _ => w :=
      eventually_of_mem (ball_mem_nhds 0 hM) hw
    exact (hne (he.deriv_eq.trans (deriv_const 0 w))).elim
  · exact h _ Subset.rfl isOpen_ball


/-- A third independent time-displacement vector would make a finite chart union open. -/
theorem time_rank : Specs.YeChenExp.MTimeRank.time_rank_type := by
  classical
  intro c μ ultra d s _ _ _ _ P a B hPpos hP p r b hp _ hr hind
  obtain ⟨C, hC, hcover⟩ := lattice_cover (fun i => (r i, b i)) hind
  let M := C + 2
  have hM : 0 < M := by dsimp [M]; linarith
  obtain ⟨A, hA⟩ := hcover M
  let q (m : Fin 3 → ℤ) (n : ℕ) := ∑ i, m i * p i n
  let offset (m : Fin 3 → ℤ) : ℂ := ∑ i, (m i : ℝ) • b i
  let ratio (m : Fin 3 → ℤ) : ℝ := ∑ i, (m i : ℝ) * r i
  have hshift (m : Fin 3 → ℤ) : HasAffineLimit d s (q m) 1 (offset m) := by
    simpa only [q, offset, Int.cast_smul_eq_zsmul] using
      translation_sum d s (fun i n => m i * p i n) (fun i => m i • b i)
        (fun i => translation_zsmul d s (hp i) (m i)) Finset.univ
  have htime (m : Fin 3 → ℤ) :
      Tendsto (fun n => (q m n : ℝ) / (P n : ℝ)) (freeFilter ultra) (𝓝 (ratio m)) := by
    simpa only [q, ratio, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc] using
      tendsto_finsetSum Finset.univ (fun i _ => (hr i).const_mul (m i : ℝ))
  have htimes : ∀ᶠ n in freeFilter ultra, ∀ m ∈ A,
      |(q m n : ℝ) / (P n : ℝ) - ratio m| < 1 := by
    apply A.eventually_all.mpr
    intro m _
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (htime m)) 1 zero_lt_one
  have hreturns : ∀ᶠ n in freeFilter ultra, ∀ m ∈ A,
      closedBall 0 M ⊆ orbitDomain d s n (q m n) ∧
      ∀ z ∈ closedBall 0 M, ‖normalizedReturn d s n (q m n) z - (z + offset m)‖ < 1 := by
    apply A.eventually_all.mpr
    intro m _
    obtain ⟨hd, hlim⟩ := (normalizedConverges_iff_closedBall d s _ _).mp (hshift m).2.2 M hM
    filter_upwards [hd, (tendstoUniformlyOn_iff.mp hlim) 1 zero_lt_one] with n hdn hln
    exact ⟨hdn, fun z hz => by simpa only [one_mul, dist_eq_norm, norm_sub_rev] using hln z hz⟩
  let _ : (freeFilter ultra).NeBot := ultra.1.neBot
  obtain ⟨n, hn, hchart, htn, hret⟩ :=
    (hPpos.and ((bounded_charts d s P a B hPpos hP M M 1 hM zero_lt_one).and
      (htimes.and hreturns))).exists
  let T : Set ℤ := {t | |(t : ℝ)| ≤ M * (P n : ℝ)}
  have hPn : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast hn
  have hTfin : T.Finite := by
    refine (Set.finite_Icc (-⌈M * (P n : ℝ)⌉) ⌈M * (P n : ℝ)⌉).subset ?_
    intro t ht
    have hc : |(t : ℝ)| ≤ (⌈M * (P n : ℝ)⌉ : ℤ) := ht.trans (Int.le_ceil _)
    have hh := abs_le.mp hc
    exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩
  have hT0 : (0 : ℤ) ∈ T := by
    change |((0 : ℤ) : ℝ)| ≤ M * (P n : ℝ)
    simpa using (mul_nonneg hM.le hPn.le)
  let K := ⋃ t ∈ T, phi d s n t '' closedBall 0 M
  let V := ⋃ t ∈ T, phi d s n t '' ball 0 M
  have hK : IsCompact K := by
    apply hTfin.isCompact_biUnion
    intro t ht
    have hc : ContinuousOn (phi d s n t) (closedBall 0 M) := by
      intro z hz
      have hd := (hchart t ht).1 hz
      exact (phi_differentiableAt d s n t z hd t
        ⟨min_le_right _ _, le_max_right _ _⟩).continuousAt.continuousWithinAt
    exact (isCompact_closedBall 0 M).image_of_continuousOn hc
  have hKne : K.Nonempty :=
    ⟨phi d s n 0 0, mem_iUnion.mpr ⟨0, mem_iUnion.mpr
      ⟨hT0, mem_image_of_mem _ (mem_closedBall_self hM.le)⟩⟩⟩
  have hV : IsOpen V :=
    isOpen_biUnion fun t ht => chart_ball_open d s n t hM (hchart t ht).1 (hchart t ht).2.2.1
  have hVK : V ⊆ K := iUnion₂_mono fun _ _ => image_mono ball_subset_closedBall
  -- The finite set of shifts works for every point in the closed chart union.
  have hKV : K ⊆ V := by
    intro y hy
    obtain ⟨t, ht, z, hz, rfl⟩ := mem_iUnion₂.mp hy
    have htz : ((t : ℝ) / (P n : ℝ), -z) ∈ closedBall (0 : ℝ × ℂ) M := by
      rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      refine ⟨?_, by simpa using mem_closedBall_zero_iff.mp hz⟩
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hPn, div_le_iff₀ hPn]
      exact ht
    obtain ⟨m, hm, hnear⟩ := mem_iUnion₂.mp (hA htz)
    have hpair : (∑ i, (m i : ℝ) • (r i, b i)) = (ratio m, offset m) := by
      ext <;> simp [ratio, offset, Prod.fst_sum, Prod.snd_sum, smul_eq_mul]
    rw [hpair, mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hnear
    have htnear : |(t : ℝ) / (P n : ℝ) - ratio m| < C := by
      simpa only [Prod.fst_sub, Real.norm_eq_abs] using hnear.1
    have hznear : ‖z + offset m‖ < C := by
      have he : -z - offset m = -(z + offset m) := by abel
      simpa only [Prod.snd_sub, he, norm_neg] using hnear.2
    have htq : t - q m n ∈ T := by
      change |((t - q m n : ℤ) : ℝ)| ≤ M * (P n : ℝ)
      rw [← div_le_iff₀ hPn, ← abs_of_pos hPn, ← abs_div, Int.cast_sub, sub_div]
      calc
        _ ≤ |(t : ℝ) / (P n : ℝ) - ratio m| +
            |(q m n : ℝ) / (P n : ℝ) - ratio m| := by
          have he := abs_sub_le ((t : ℝ) / (P n : ℝ)) (ratio m) ((q m n : ℝ) / (P n : ℝ))
          rw [abs_sub_comm (ratio m)] at he
          exact he
        _ ≤ M := by dsimp [M]; linarith [htn m hm]
    let w := normalizedReturn d s n (q m n) z
    have hw : w ∈ ball 0 M := by
      rw [mem_ball, dist_zero_right]
      calc
        ‖w‖ ≤ ‖w - (z + offset m)‖ + ‖z + offset m‖ := norm_le_norm_sub_add _ _
        _ < M := by dsimp [M]; linarith [(hret m hm).2 z hz]
    have he := (compose_orbit d s n (q m n) (t - q m n) z ((hret m hm).1 hz)
      ((hchart _ htq).1 (ball_subset_closedBall hw))).2
    rw [add_sub_cancel] at he
    have hphi : phi d s n t z = phi d s n (t - q m n) w := by
      simpa only [w, normalizedReturn, Function.comp_apply, tau_tauInv] using
        congrArg (tau d.x s n) he
    exact mem_iUnion₂.mpr ⟨t - q m n, htq, w, hw, hphi.symm⟩
  have hKO : IsOpen K := (Subset.antisymm hKV hVK).symm ▸ hV
  exact noncompact_univ ℂ ((IsClopen.eq_univ ⟨hK.isClosed, hKO⟩ hKne) ▸ hK)

end YeChenExp.MTimeRank
