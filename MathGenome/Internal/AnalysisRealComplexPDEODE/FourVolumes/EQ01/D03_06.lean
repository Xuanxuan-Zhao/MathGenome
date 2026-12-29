import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SmoothedOrbits
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.LaplaceComparison
import Batteries.Tactic.OpenPrivate

open ExpandedFA ExpandedFA.Semigroups Filter Topology Set
open scoped NNReal
namespace FourVolumes.EQ01.D03_06
open SpaceComparison SemigroupFacts
open private diff_bound from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.LaplaceComparison
open private compact_small from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SmoothedOrbits

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

theorem dense_resolvent_square (T : C0Semigroup 𝕜 X) {M ω lam : ℝ}
    (hg : ∀ t, ‖T.operators t‖ ≤ M * Real.exp (ω * t)) (hl : ω < lam) :
    DenseRange (fun x => R T lam (R T lam x)) := by
  obtain ⟨_, ⟨A,hA⟩, _⟩ := laplace_resolvent T M ω lam hg hl
  change A.inverse = R T lam at hA
  have hd : Dense ((Evolution.Generator T).domain : Set X) := generator_dense T
  have hr : DenseRange (R T lam) := by
    apply hd.mono
    intro x hx
    rw [← hA]
    exact ⟨_, A.left_inverse ⟨x,hx⟩⟩
  exact hr.comp hr (R T lam).continuous

variable {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
  [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]

private theorem extend_orbits (T : C0Semigroup 𝕜 X) (U : ∀ n, C0Semigroup 𝕜 (Y n))
    (P : ∀ n, X →L[𝕜] Y n) {M ω lam C : ℝ} (h : CommonBoundAt T U M ω lam)
    (hp : ∀ n, ‖P n‖ ≤ C) (hd : DenseRange (fun x => R T lam (R T lam x)))
    (hr : StrongResolventComparison T U P lam) : StrongOrbitComparison T U P := by
  intro x b hb
  let K := |M| * Real.exp (|ω| * b)
  have hK : 0 ≤ K := by unfold K; positivity
  have hC := (norm_nonneg _).trans (hp 0)
  have bound (t : ℝ≥0) (ht : t ≤ b) : M * Real.exp (ω * t) ≤ K :=
    mul_le_mul (le_abs_self M)
      (Real.exp_le_exp.mpr (mul_le_mul (le_abs_self ω) ht t.coe_nonneg (abs_nonneg _)))
      (Real.exp_pos _).le (abs_nonneg _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp hd x (ε / 2 / (2*K*C + 1)) (by positivity)
  let z := R T lam (R T lam y)
  have hz : dist x z * (2*K*C + 1) < ε / 2 :=
    (lt_div_iff₀ (by positivity : 0 < 2*K*C + 1)).mp hy
  have hs := SmoothedOrbits.smoothed_orbits T U P M ω lam h ⟨C,hp⟩ hr y b hb
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hs (ε/2) (half_pos he)] with n hn t ht
  specialize hn t ht
  simp only [dist_zero_left, Real.norm_eq_abs, abs_norm] at hn ⊢
  change ‖D T U P n t z‖ < ε / 2 at hn
  have hD : ‖D T U P n t‖ ≤ 2*K*C :=
    diff_bound (T.operators t) ((U n).operators t) (P n)
      ((h.2.1 t).trans (bound t ht.2)) ((h.2.2 n t).trans (bound t ht.2)) (hp n)
  refine (norm_le_norm_sub_add _ (D T U P n t z)).trans_lt ?_
  rw [← map_sub]
  have hsmall := ((D T U P n t).le_opNorm (x-z)).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  rw [← dist_eq_norm] at hsmall
  linarith [dist_nonneg (x := x) (y := z)]

theorem approximation : Expected.approximation := by
  intro 𝕜 X _ _ _ _ Y _ _ _ T U P J M ω lam h hm
  obtain ⟨⟨C,hC⟩, hPJ, hJP⟩ := hm
  have hp (n : ℕ) := (hC n).1
  have hj (n : ℕ) := (hC n).2
  have hc := (norm_nonneg _).trans (hp 0)
  have hd := dense_resolvent_square T h.2.1 h.1
  refine ⟨hd, ⟨extend_orbits T U P h hp hd,
    (LaplaceComparison.comparison T U P M ω lam C h hp).2.2⟩, ?_⟩
  let F := fun n => (J n).comp (P n) - ContinuousLinearMap.id 𝕜 X
  have hF (n : ℕ) : ‖F n‖ ≤ C*C + ‖ContinuousLinearMap.id 𝕜 X‖ :=
    (norm_sub_le _ _).trans (add_le_add (((J n).opNorm_comp_le _).trans
      (mul_le_mul (hj n) (hp n) (norm_nonneg _) hc)) le_rfl)
  have hf (x : X) : Tendsto (fun n => ‖F n x‖) atTop (𝓝 0) := by
    change Tendsto (fun n => ‖J n (P n x) - x‖) atTop (𝓝 0)
    simpa only [sub_self, norm_zero] using ((hJP x).sub (tendsto_const_nhds (x := x))).norm
  constructor
  · intro ho x b hb
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    let δ := ε / 2 / (C + 1)
    have hδ : 0 < δ := by unfold δ; positivity
    have heq : δ * (C+1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
    have hs := compact_small F hF hf
      ((isCompact_Icc : IsCompact (Icc 0 b)).image (strong_continuity T x)) hδ
    filter_upwards [hs, Metric.tendstoUniformlyOn_iff.mp (ho x b hb) δ hδ] with n hn hu t ht
    specialize hu t ht
    simp only [dist_zero_left, Real.norm_eq_abs, abs_norm] at hu
    rw [dist_comm]
    refine (dist_triangle _ (J n (P n (T.operators t x))) _).trans_lt ?_
    simp only [dist_eq_norm, ← map_sub]
    have h1 : ‖J n (D T U P n t x)‖ ≤ C * δ :=
      ((J n).le_opNorm _).trans (mul_le_mul (hj n) hu.le (norm_nonneg _) hc)
    have h2 := hn _ ⟨t,ht,rfl⟩
    exact (add_le_add h1 h2).trans_lt (by linarith)
  · intro hr x b hb
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    let δ := ε / (C + 1)
    have hδ : 0 < δ := by unfold δ; positivity
    have heq : δ * (C+1) = ε := div_mul_cancel₀ _ (by positivity)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hr x b hb) δ hδ] with n hn t ht
    specialize hn t ht
    rw [dist_comm, dist_eq_norm] at hn
    simp only [dist_zero_left, Real.norm_eq_abs, abs_norm]
    have hid (y : Y n) : P n (J n y) = y :=
      DFunLike.congr_fun (hPJ n) y
    have h1 := ((P n).le_opNorm _).trans (mul_le_mul (hp n) hn.le (norm_nonneg _) hc)
    rw [map_sub, hid] at h1
    exact h1.trans_lt (by linarith)

end FourVolumes.EQ01.D03_06
