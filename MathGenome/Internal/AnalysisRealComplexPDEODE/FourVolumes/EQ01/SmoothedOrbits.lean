import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpaceComparison
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SemigroupFacts
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SmoothedOrbits
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.TrotterKatoApproximation

noncomputable section
open ExpandedFA ExpandedFA.Semigroups Filter Topology Set
open scoped NNReal
namespace FourVolumes.EQ01.SmoothedOrbits
open SpaceComparison SemigroupFacts
open TrotterKatoApproximation
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

section
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
local instance : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
local instance : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
local instance : NormedSpace ℝ Z := NormedSpace.restrictScalars ℝ 𝕜 Z
local instance : IsScalarTower ℝ 𝕜 Z := IsScalarTower.restrictScalars ℝ 𝕜 Z

private theorem product_deriv (S : C0Semigroup 𝕜 Z) (u : ℝ → Z) (v : Z)
    {t s : ℝ} (hst : s < t) (hy : u s ∈ (Evolution.Generator S).domain)
    (hd : HasDerivWithinAt u v (Ici s) s) :
    HasDerivWithinAt (fun r => S.operators (t-r).toNNReal (u r))
      (S.operators (t-s).toNNReal (v - Evolution.Generator S ⟨u s, hy⟩)) (Ici s) s := by
  let y : (Evolution.Generator S).domain := ⟨u s, hy⟩
  have hg : HasDerivAt (fun r : ℝ => S.operators (t-r).toNNReal (u s))
      (-S.operators (t-s).toNNReal (Evolution.Generator S y)) s :=
    ((orbit_derivative S y (t-s) (sub_pos.mpr hst).le).hasDerivAt
      (Ici_mem_nhds (sub_pos.mpr hst))).comp_const_sub t s
  have ht : Tendsto (fun r : ℝ => (t-r).toNNReal) (𝓝[>] s) (𝓝 (t-s).toNNReal) :=
    (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim := (GeneratorDeterminesSemigroup.tendsto_apply S ht
    ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (hd.mono Ioi_subset_Ici_self))).add
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (hg.hasDerivWithinAt (s := Ioi s)))
  rw [map_sub, sub_eq_add_neg (S.operators _ v)]
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr
  apply hlim.congr'
  refine Eventually.of_forall fun r => ?_
  simp only [slope_def_module]
  rw [(S.operators _).map_smul_of_tower, map_sub, ← smul_add]
  congr 1
  abel

private theorem estimate (T : C0Semigroup 𝕜 X) (S : C0Semigroup 𝕜 Z)
    (P : X →L[𝕜] Z) (ζ : 𝕜)
    (A : Unbounded.ResolventInverse (Evolution.Generator T) ζ)
    (Q : Unbounded.ResolventInverse (Evolution.Generator S) ζ)
    (x : X) (t : ℝ≥0) {C δ : ℝ} (hC : 0 ≤ C)
    (hS : ∀ u, u ≤ t → ‖S.operators u‖ ≤ C)
    (hδ : ∀ u, u ≤ t → ‖Q.inverse (P (T.operators u x)) - P (A.inverse (T.operators u x))‖ ≤ δ) :
    ‖S.operators t (Q.inverse (P (A.inverse x))) -
      Q.inverse (P (T.operators t (A.inverse x)))‖ ≤ C * δ * (t : ℝ) := by
  let L := Q.inverse.comp P
  let u := fun r : ℝ => L (T.operators r.toNNReal (A.inverse x))
  let f := fun r : ℝ => S.operators ((t : ℝ)-r).toNNReal (u r)
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro s
    apply GeneratorDeterminesSemigroup.tendsto_apply S
    · exact (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).continuousAt
    · exact (L.continuous.comp (T.continuous_real_orbit _)).continuousAt
  let d := fun s : ℝ => S.operators ((t : ℝ)-s).toNNReal
    (P (A.inverse (T.operators s.toNNReal x)) - Q.inverse (P (T.operators s.toNNReal x)))
  have hd : ∀ s ∈ Ico (0 : ℝ) (t : ℝ), HasDerivWithinAt f (d s) (Ici s) s := by
    intro s hs
    have hu : HasDerivWithinAt u (L (T.operators s.toNNReal (Evolution.Generator T ⟨_, A.mem_domain x⟩))) (Ici s) s := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      ((orbit_derivative T ⟨_, A.mem_domain x⟩ s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    have hp := product_deriv S u _ hs.2 (Q.mem_domain _) hu
    unfold d
    convert hp using 1
    congr 1
    simp only [u, L, ContinuousLinearMap.comp_apply,
      Evolution.Generator, Evolution.Expected.GeneratorValue, P201.Common.IntegratedMild.Generator]
    rw [generator_resolvent, generator_resolvent, map_sub, map_smul, map_sub, map_smul,
      map_sub, map_smul, resolvent_semigroup_commute T ζ A]
    abel
  have hb : ∀ s ∈ Ico (0 : ℝ) (t : ℝ), ‖d s‖ ≤ C * δ := by
    intro s hs
    apply ((S.operators _).le_opNorm _).trans
    apply mul_le_mul (hS _ ?_) _ (norm_nonneg _) hC
    · simpa using Real.toNNReal_le_toNNReal (sub_le_self (t : ℝ) hs.1)
    · rw [norm_sub_rev]
      exact hδ _ (by simpa using Real.toNNReal_le_toNNReal hs.2.le)
  have hh := norm_image_sub_le_of_norm_deriv_right_le_segment hc.continuousOn hd hb
    (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  rw [norm_sub_rev] at hh
  simpa only [f,u,L,ContinuousLinearMap.comp_apply,sub_self,Real.toNNReal_zero,S.zero_apply,
    sub_zero,Real.toNNReal_coe,T.zero_apply] using hh
end

variable {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
  [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]

private theorem compact_small (F : ∀ n, X →L[𝕜] Y n) {C : ℝ}
    (hF : ∀ n, ‖F n‖ ≤ C) (h : ∀ x, Tendsto (fun n => ‖F n x‖) atTop (𝓝 0))
    {K : Set X} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖F n x‖ ≤ δ := by
  have hC := (norm_nonneg _).trans (hF 0)
  obtain ⟨D, _, hD, hc⟩ := hK.finite_cover_balls
    (show 0 < δ / 2 / (C + 1) by positivity)
  have he : ∀ᶠ n in atTop, ∀ y ∈ D, ‖F n y‖ < δ / 2 :=
    hD.eventually_all.mpr fun y _ => (h y).eventually (gt_mem_nhds (half_pos hδ))
  filter_upwards [he] with n hn x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc hx)
  have ht := (lt_div_iff₀ (show 0 < C + 1 by positivity)).mp
    (show dist x y < δ / 2 / (C + 1) from hxy)
  have hd : ‖F n x - F n y‖ ≤ δ / 2 := by
    rw [← map_sub]
    refine ((F n).le_opNorm _).trans ?_
    rw [← dist_eq_norm, mul_comm]
    exact (mul_le_mul_of_nonneg_left ((hF n).trans (by linarith)) dist_nonneg).trans ht.le
  exact (norm_le_norm_sub_add (F n x) (F n y)).trans (by linarith [hn y hy])

theorem smoothed_orbits : Expected.smoothed_orbits := by
  intro 𝕜 X _ _ _ _ Y _ _ _ T U P M ω lam h hP hlim x b hb
  obtain ⟨K,hK⟩ := hP
  obtain ⟨_, ⟨A,hA⟩, _, _, hR, hc⟩ := laplace_resolvent T M ω lam h.2.1 h.1
  change A.inverse = R T lam at hA
  change ‖R T lam‖ ≤ M / (lam - ω) at hR
  change ∀ s y, R T lam (T.operators s y) = T.operators s (R T lam y) at hc
  have hB (n : ℕ) : ‖B T U P lam n‖ ≤ M / (lam - ω) * K + K * (M / (lam - ω)) := by
    have hQ : ‖Rn U lam n‖ ≤ M / (lam - ω) :=
      (laplace_resolvent (U n) M ω lam (h.2.2 n) h.1).2.2.2.2.1
    refine (norm_sub_le ((Rn U lam n).comp (P n)) ((P n).comp (R T lam))).trans ?_
    exact add_le_add (((Rn U lam n).opNorm_comp_le _).trans
      (mul_le_mul hQ (hK n) (norm_nonneg _) ((norm_nonneg _).trans hR)))
      (((P n).opNorm_comp_le _).trans
        (mul_le_mul (hK n) hR (norm_nonneg _) ((norm_nonneg _).trans (hK n))))
  let C := |M| * Real.exp (|ω| * b)
  have hC : 0 ≤ C := by unfold C; positivity
  have hu (n : ℕ) (u : ℝ≥0) (hu : u ≤ b) : ‖(U n).operators u‖ ≤ C :=
    (h.2.2 n u).trans (mul_le_mul (le_abs_self M)
      (Real.exp_le_exp.mpr (mul_le_mul (le_abs_self ω) hu u.coe_nonneg (abs_nonneg _)))
      (Real.exp_pos _).le (abs_nonneg _))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / 2 / (C + C * b + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have small (y : X) : ∀ᶠ n in atTop, ∀ s, s ≤ b → ‖B T U P lam n (T.operators s y)‖ ≤ δ := by
    filter_upwards [compact_small (B T U P lam) hB hlim
      ((isCompact_Icc : IsCompact (Icc 0 b)).image (strong_continuity T y)) hδ] with n hn s hs
    exact hn _ ⟨s, ⟨zero_le, hs⟩, rfl⟩
  filter_upwards [small x, small (R T lam x)] with n hn hr t ht
  obtain ⟨_, ⟨Q,hQ⟩, _⟩ := laplace_resolvent (U n) M ω lam (h.2.2 n) h.1
  change Q.inverse = Rn U lam n at hQ
  have he := estimate T (U n) (P n) (lam : 𝕜) A Q x t (δ := δ) hC
    (fun u hu' => hu n u (hu'.trans ht.2)) (by
      rw [hQ, hA]
      exact fun u hu' => hn u (hu'.trans ht.2))
  rw [hQ, hA] at he
  have h0 := hr 0 zero_le
  rw [T.zero_apply] at h0
  have h1 := hr t ht.2
  change ‖Rn U lam n (P n (T.operators t (R T lam x))) -
    P n (R T lam (T.operators t (R T lam x)))‖ ≤ δ at h1
  rw [hc] at h1
  simp only [dist_zero_left, Real.norm_eq_abs, abs_norm]
  change ‖(U n).operators t (P n (R T lam (R T lam x))) -
    P n (T.operators t (R T lam (R T lam x)))‖ < ε
  have htri := dist_triangle4 ((U n).operators t (P n (R T lam (R T lam x))))
    ((U n).operators t (Rn U lam n (P n (R T lam x))))
    (Rn U lam n (P n (T.operators t (R T lam x))))
    (P n (T.operators t (R T lam (R T lam x))))
  simp only [dist_eq_norm] at htri
  refine htri.trans_lt ((add_le_add (add_le_add (show _ ≤ C * δ from ?_) he) h1).trans_lt ?_)
  · rw [norm_sub_rev, ← map_sub]
    exact (((U n).operators t).le_opNorm _).trans
      (mul_le_mul (hu n t ht.2) h0 (norm_nonneg _) hC)
  · have hdt : δ * (C + C * (b : ℝ) + 1) = ε / 2 :=
      div_mul_cancel₀ _ (by positivity)
    have ht' : (t : ℝ) ≤ b := ht.2
    linarith [mul_le_mul_of_nonneg_left ht' (mul_nonneg hC hδ.le)]

end FourVolumes.EQ01.SmoothedOrbits
