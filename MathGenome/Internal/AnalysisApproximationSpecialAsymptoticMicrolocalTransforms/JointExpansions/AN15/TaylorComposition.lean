import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.TaylorComposition
import Mathlib.Analysis.Calculus.Taylor

open Filter Finset
open scoped ContDiff ENNReal Topology
namespace JointExpansions.AN15
open TaylorSpec ScaleSpec
noncomputable section
universe u v
variable {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ → P → E} {a : ℕ → P → E} {Φ : P → E → ℝ} {r : ℝ}

private def piece (f : E → ℝ) (x d : E) (k : ℕ) :=
  (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f x (fun _ => d)

private lemma segment_bound {f : E → ℝ} {x y : E} {B : ℝ} (n : ℕ)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball x r))
    (hy : ‖y - x‖ < r)
    (hb : ∀ z ∈ Metric.ball x r, ‖iteratedFDeriv ℝ (n+1) f z‖ ≤ B) :
    ‖f y - ∑ k ∈ range (n+1), piece f x (y-x) k‖ ≤
      B * ‖y-x‖ ^ (n+1) / n.factorial := by
  let g : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap x y
  have gm : Set.MapsTo g (Set.Icc 0 1) (Metric.ball x r) := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖t • (y-x) + x - x‖ < r
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hy
  have g0 : g 0 = x := by change (0:ℝ) • (y-x) + x = x; simp
  have g1 : g 1 = y := by change (1:ℝ) • (y-x) + x = y; simp
  have hd (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      iteratedDerivWithin k (f ∘ g) (Set.Icc 0 1) t =
        iteratedFDeriv ℝ k f (g t) (fun _ => y-x) := by
    have e := (((hf.ftaylorSeriesWithin Metric.isOpen_ball.uniqueDiffOn
      ).comp_continuousAffineMap g).mono gm).eq_iteratedFDerivWithin_of_uniqueDiffOn
        (m := k) (by simp) (uniqueDiffOn_Icc zero_lt_one) ht
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← e]
    change iteratedFDerivWithin ℝ k f (Metric.ball x r) (g t)
      (fun _ => g.contLinear 1) = _
    have gl : g.contLinear 1 = y-x := by
      have h : g.contLinear (1-0) = g 1 - g 0 := g.toAffineMap.linear_apply_vsub 1 0
      simpa only [sub_zero, g1, g0] using h
    rw [gl, iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball (gm ht)]
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun t : ℝ => t • (y-x) + x)
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  have hs := hf.comp hg.contDiffOn gm
  have b := taylor_mean_remainder_bound (n := n) (C := B * ‖y-x‖ ^ (n+1))
    zero_le_one (hs.of_le (by simp)) (Set.right_mem_Icc.mpr zero_le_one) (by
      intro t ht
      rw [hd _ _ ht]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans (by
        simpa using mul_le_mul_of_nonneg_right (hb _ (gm ht))
          (pow_nonneg (norm_nonneg (y-x)) (n+1))))
  rw [taylor_within_apply] at b
  simp only [hd _ 0 (Set.left_mem_Icc.mpr zero_le_one), Function.comp_apply,
    sub_zero, one_pow, mul_one, smul_eq_mul] at b
  simpa only [g0, g1, piece] using b

private lemma regroup (a : ℕ → P → E) (Φ : P → E → ℝ) (p : P) (h : ℝ) (N : ℕ) :
    (∑ n ∈ range N, h^n • coeff a Φ n p) =
    ∑ k ∈ range N, ∑ i ∈ tuples k N,
      if degree i < N then h ^ degree i * term a Φ i p else 0 := by
  have expand (n : ℕ) (hn : n ∈ range N) :
      h^n • coeff a Φ n p =
        ∑ k ∈ range N, ∑ i ∈ tuples k N,
          if n = degree i then h ^ n * term a Φ i p else 0 := by
    rw [coeff, smul_eq_mul, mul_sum]
    have hn' := mem_range.mp hn
    apply sum_subset_zero_on_sdiff (range_mono hn')
    · intro k hk
      have hnk := not_lt.mp (mt mem_range.mpr (mem_sdiff.mp hk).2)
      apply sum_eq_zero
      intro i hi
      have hk' : k ≤ degree i := by
        simpa [degree] using sum_le_sum (s := (univ : Finset (Fin k)))
          (f := fun _ => 1) (g := i) (fun j _ =>
            (mem_Ico.mp (Fintype.mem_piFinset.mp hi j)).1)
      rw [ite_eq_right (by omega)]
    intro k _
    rw [mul_sum]
    apply sum_subset_zero_on_sdiff
    · intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      exact Fintype.mem_piFinset.mpr fun j =>
        Ico_subset_Ico le_rfl hn' (Fintype.mem_piFinset.mp hi j)
    · intro i hi
      obtain ⟨hi, hno⟩ := mem_sdiff.mp hi
      apply ite_eq_right
      intro he
      apply hno
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
        mem_Ico.mpr ⟨(mem_Ico.mp (Fintype.mem_piFinset.mp hi j)).1, ?_⟩, he.symm⟩
      rw [he]
      exact Nat.lt_succ_of_le (single_le_sum (f := i) (fun _ _ => Nat.zero_le _) (mem_univ j))
    · intro i hi
      rw [ite_eq_left (mem_filter.mp hi).2.symm]
  rw [sum_congr rfl expand, sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  simp only [sum_ite_eq', mem_range]

private def trunc (a : ℕ → P → E) (p : P) (h : ℝ) (N : ℕ) :=
  ∑ j ∈ Ico 1 N, h^j • a j p

private lemma distribute (a : ℕ → P → E) (Φ : P → E → ℝ) (p : P) (h : ℝ) (N k : ℕ) :
    piece (Φ p) (a 0 p) (trunc a p h N) k =
      ∑ i ∈ tuples k N, h ^ degree i * term a Φ i p := by
  let D := iteratedFDeriv ℝ k (Φ p) (a 0 p)
  have e := D.toMultilinearMap.map_sum_finset (α := fun _ => ℕ)
    (fun _ j => h^j • a j p) (fun _ => Ico 1 N)
  change D (fun _ => trunc a p h N) =
    ∑ i ∈ tuples k N, D (fun j => h^(i j) • a (i j) p) at e
  unfold piece
  rw [e, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [D.map_smul_univ (fun j => h^(i j)) (fun j => a (i j) p),
    Finset.prod_pow_eq_pow_sum, smul_eq_mul, mul_left_comm]
  rfl

private lemma sum_error {ι : Type*} (s : Finset ι) (f g C : ι → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, ‖f i - g i‖ ≤ C i * t) :
    ‖∑ i ∈ s, f i - ∑ i ∈ s, g i‖ ≤ (∑ i ∈ s, C i) * t := by
  rw [← sum_sub_distrib, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum h)

private lemma replace_piece {x d e : E} {f : E → ℝ} (k : ℕ)
    {B L C t : ℝ} (hb : ‖iteratedFDeriv ℝ k f x‖ ≤ B)
    (hd : ‖d‖ ≤ L) (he : ‖e‖ ≤ L) (hde : ‖d-e‖ ≤ C*t) :
    ‖piece f x d k - piece f x e k‖ ≤
      (‖(k.factorial : ℝ)⁻¹‖ * (B * k * L^(k-1) * C)) * t := by
  let D := iteratedFDeriv ℝ k f x
  have hl := (norm_nonneg _).trans hd
  have hm : max ‖fun _ : Fin k => d‖ ‖fun _ : Fin k => e‖ ≤ L :=
    max_le ((pi_norm_le_iff_of_nonneg hl).mpr fun _ => hd)
      ((pi_norm_le_iff_of_nonneg hl).mpr fun _ => he)
  have hs : ‖(fun _ : Fin k => d) - (fun _ : Fin k => e)‖ ≤ C*t :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hde)).mpr fun _ => hde
  unfold piece
  rw [← mul_sub, norm_mul, mul_assoc _ _ t, mul_assoc _ C t]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (D.norm_image_sub_le (fun _ => d) (fun _ => e)).trans ?_
  rw [Fintype.card_fin]
  have hB := (norm_nonneg _).trans hb
  change ‖D‖ ≤ B at hb
  gcongr

private lemma tail_bound (a : ℕ → P → E) (Φ : P → E → ℝ)
    (T : ∀ k, (Fin k → ℕ) → ℝ)
    (ht : ∀ k i p, ‖term a Φ (k := k) i p‖ ≤ T k i)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (p : P) :
    ‖(∑ k ∈ range N, piece (Φ p) (a 0 p) (trunc a p h N) k) -
      ∑ n ∈ range N, h^n • coeff a Φ n p‖ ≤
      (∑ k ∈ range N, ∑ i ∈ tuples k N, T k i) * h^N := by
  rw [regroup]
  apply sum_error
  intro k _
  rw [distribute]
  apply sum_error
  intro i _
  have ht' := ht k i p
  have hT := (norm_nonneg _).trans ht'
  split
  · rw [sub_self, norm_zero]
    positivity
  · rename_i hn
    rw [sub_zero, norm_mul, Real.norm_eq_abs, abs_of_pos (pow_pos hh _), mul_comm (T k i)]
    exact mul_le_mul (pow_le_pow_of_le_one hh.le hu (le_of_not_gt hn)) ht'
      (norm_nonneg _) (pow_nonneg hh.le _)

private lemma to_uniform {G : ℝ → P → ℝ} {N : ℕ} (C : ℝ)
    (hG : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ p, ‖G h p‖ ≤ C * h^N) :
    UniformBigO G (fun h => h^N) := by
  have hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  refine ⟨hp.mono fun _ h => pow_pos h _, max C 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  filter_upwards [hp, hG] with h hh hg
  apply iSup_le
  intro p
  exact ENNReal.ofReal_le_ofReal ((hg p).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh.le _)))

private lemma get_error (ha : PowerExpansion F a) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ p,
      ‖F h p - ∑ j ∈ range N, h ^ j • a j p‖ ≤ C * h^N := by
  obtain ⟨hp,C,hC,he⟩ := (ha.2 N)
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,he] with h hh e
  intro p
  exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hC hh).le).mp
    ((le_iSup (fun q => ENNReal.ofReal ‖F h q - ∑ j ∈ range N, h ^ j • a j q‖) p).trans e)

theorem taylorComposition : TaylorSpec.composition.{u,v} := by
  intro P E _ _ _ F a Φ r ha hr hs hb
  choose B hB using hb
  have hc (k : ℕ) (p : P) : ‖iteratedFDeriv ℝ k (Φ p) (a 0 p)‖ ≤ B k :=
    hB k p _ (Metric.mem_ball_self hr)
  let A (n : ℕ) := (uniformNorm (a n)).toReal
  have hA (n : ℕ) (p : P) : ‖a n p‖ ≤ A n :=
    (ENNReal.ofReal_le_iff_le_toReal (ha.1 n).ne).mp
      (le_iSup (fun q => ENNReal.ofReal ‖a n q‖) p)
  let T (k : ℕ) (i : Fin k → ℕ) :=
    ‖(k.factorial : ℝ)⁻¹‖ * (B k * ∏ j, A (i j))
  have ht (k : ℕ) (i : Fin k → ℕ) (p : P) : ‖term a Φ i p‖ ≤ T k i := by
    rw [term, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (hc k p)
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hA (i j) p))
      (by positivity) ((norm_nonneg _).trans (hc k p))
  constructor
  · intro n
    let U := ∑ k ∈ range (n+1), ∑ i ∈ tuples k (n+1) with degree i = n, T k i
    refine lt_of_le_of_lt (b := ENNReal.ofReal U) (iSup_le fun p =>
      ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_lt_top
    unfold coeff
    exact (norm_sum_le _ _).trans (sum_le_sum fun k _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => ht k i p))
  obtain ⟨D,hD,hd⟩ := get_error ha 1
  have tube : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ 1 ∧
      ∀ p, ‖F h p - a 0 p‖ ≤ D*h ∧ ‖F h p - a 0 p‖ < r := by
    filter_upwards [hd, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (div_pos hr hD))]
      with h he hh hu hv
    refine ⟨hh, le_of_lt hu, fun p => ?_⟩
    have e : ‖F h p - a 0 p‖ ≤ D*h := by simpa using he p
    exact ⟨e, e.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hD).mp hv)⟩
  intro N
  cases N with
  | zero =>
    apply to_uniform (B 0)
    filter_upwards [tube] with h hh
    intro p
    have e := hB 0 p (F h p) (by rw [Metric.mem_ball, dist_eq_norm]; exact (hh.2.2 p).2)
    simpa [norm_iteratedFDeriv_zero] using e
  | succ n =>
    obtain ⟨C,hC,he⟩ := get_error ha (n+1)
    let R (k : ℕ) := ‖(k.factorial : ℝ)⁻¹‖ * (B k * k * (D+C)^(k-1) * C)
    apply to_uniform (B (n+1) * D^(n+1) / n.factorial +
      (∑ k ∈ range (n+1), R k) + ∑ k ∈ range (n+1), ∑ i ∈ tuples k (n+1), T k i)
    filter_upwards [tube, he] with h hh herr
    intro p
    obtain ⟨hp,hu,hd'⟩ := hh
    obtain ⟨hdp,hdr⟩ := hd' p
    let d := F h p - a 0 p
    let e := trunc a p h (n+1)
    have hde : ‖d-e‖ ≤ C*h^(n+1) := by
      unfold d e trunc
      rw [sum_Ico_eq_sub _ (Nat.succ_pos n), sum_range_one, pow_zero, one_smul,
        sub_sub_sub_cancel_right]
      exact herr p
    have hd1 : ‖d‖ ≤ D := hdp.trans (mul_le_of_le_one_right hD.le hu)
    have he1 : ‖e‖ ≤ D+C := by
      have h1 := hde.trans (mul_le_of_le_one_right hC.le (pow_le_one₀ hp.le hu))
      rw [← sub_sub_cancel d e]
      exact (norm_sub_le _ _).trans (add_le_add hd1 h1)
    let S (z : E) := ∑ k ∈ range (n+1), piece (Φ p) (a 0 p) z k
    have first : ‖Φ p (F h p) - S d‖ ≤ B (n+1) * D^(n+1) / n.factorial * h^(n+1) := by
      refine (segment_bound n (hs p) hdr (hB _ p)).trans ?_
      rw [div_mul_eq_mul_div, mul_assoc, ← mul_pow]
      have hpos := (norm_nonneg _).trans (hc (n+1) p)
      gcongr
    have second : ‖S d - S e‖ ≤ (∑ k ∈ range (n+1), R k) * h^(n+1) :=
      sum_error _ _ _ _ _ fun k _ =>
        replace_piece k (hc k p) (hd1.trans (le_add_of_nonneg_right hC.le)) he1 hde
    have third := tail_bound a Φ T ht (n+1) hp hu p
    rw [add_mul, add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (S e) _).trans
      (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (S d) _).trans
        (add_le_add first second)) third)

end
end JointExpansions.AN15
