import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CriticalBumps
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.P102.U4.PointSupport
import MathGenome.Internal.FourierSobolev.P102.Sobolev.HolderConcentration
import MathGenome.Internal.FourierSobolev.P102.Sobolev.SubcriticalConcentration

noncomputable section
open Set TopologicalSpace MeasureTheory Filter P102.U4
open P102.Sobolev.EndpointNoncompactness
open P102.Sobolev.EndpointNoncompactness.HolderConcentration
open scoped ContDiff ENNReal Topology
namespace JointAnalysis.AN11

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Opens (Space d)}

private lemma partialTest (φ : TestSpace 𝕜 Ω) (γ : MultiIndex d) :
    ∃ ψ : TestSpace 𝕜 Ω, ⇑ψ = multiPartial φ γ :=
  ⟨testPartialWord Ω (γ.sort (· ≤ ·)) φ, testPartialWord_coe Ω _ φ⟩

private lemma scaleWord (φ : TestSpace 𝕜 Ω) (x : Space d) (a : ℝ)
    {r : ℝ} (hr : 0 < r) (l : List (Fin d)) :
    partialWord (rescale φ x a r) l =
      rescale (partialWord φ l) x (a - l.length) r := by
  induction l with
  | nil => simp [partialWord]
  | cons i l ih =>
    have hs := (testPartialWord Ω l φ).contDiff
    rw [testPartialWord_coe] at hs
    simp only [partialWord, ih, List.length_cons, Nat.cast_add, Nat.cast_one, ← sub_sub]
    funext y
    exact rescale_fderiv hs x _ hr y _

private lemma scaleMulti (φ : TestSpace 𝕜 Ω) (x : Space d) (a : ℝ)
    {r : ℝ} (hr : 0 < r) (γ : MultiIndex d) :
    multiPartial (rescale φ x a r) γ =
      rescale (multiPartial φ γ) x (a - γ.card) r := by
  simp [multiPartial, scaleWord φ x a hr]

private lemma testRep {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : TestSpace 𝕜 Ω)
    (u : Sobolev 𝕜 Ω m p) (hu : sobolevUnderlying u = testToDomainLp Ω p φ)
    (γ : SobolevIndex d m) :
    (sobolevDerivative u γ : Space d → 𝕜) =ᵐ[volume.restrict (Ω : Set (Space d))]
      multiPartial φ γ.val := by
  obtain ⟨ψ,hψ⟩ := partialTest φ γ.val
  have he : testToDomainLp Ω p ψ = sobolevDerivative u γ := by
    apply P102.U4.sobolev_derivative_unique Ω m p
    rw [hu, regular_testToDomainLp, regular_testToDomainLp,
      derivative_classicalCompatibility d 𝕜 Ω γ.val φ
        (φ.contDiff.of_le (by simp)).contDiffOn, hψ]
  rw [← he, ← hψ]
  exact testToDomainLp_ae Ω p ψ

private lemma partialNorm (φ : TestSpace 𝕜 Ω) (γ : MultiIndex d) (q : ℝ≥0∞) :
    eLpNorm (multiPartial φ γ) q (volume.restrict (Ω : Set (Space d))) =
      eLpNorm (multiPartial φ γ) q volume := by
  obtain ⟨ψ,hψ⟩ := partialTest φ γ
  rw [← hψ, eLpNorm_restrict_of_support Ω ψ.tsupport_subset]

private lemma boundedFamily (φ : TestSpace 𝕜 Ω) {V : Opens (Space d)}
    (x : Space d) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ε : ℕ → ℝ) (hp : ∀ n, 0 < ε n) (hle : ∀ n, ε n ≤ 1)
    (f : ℕ → TestSpace 𝕜 V)
    (hf : ∀ n, ⇑(f n) = rescale φ x (m - (d : ℝ) / p.toReal) (ε n))
    (u : ℕ → Sobolev 𝕜 V m p)
    (hu : ∀ n, sobolevUnderlying (u n) = testToDomainLp V p (f n)) :
    ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C := by
  refine ⟨∑ γ : SobolevIndex d m, (eLpNorm (multiPartial φ γ.val) p volume).toReal, ?_⟩
  intro n
  rw [P102.U4.sobolev_norm V m p]
  apply Finset.sum_le_sum
  intro γ _
  obtain ⟨ψ,hψ⟩ := partialTest φ γ.val
  rw [Lp.norm_def, eLpNorm_congr_ae (testRep (f n) _ (hu n) γ),
    partialNorm, hf, scaleMulti φ x _ (hp n), ← hψ,
    rescale_lpNorm ψ ψ.continuous x _ (hp n)]
  apply mul_le_of_le_one_left ENNReal.toReal_nonneg
  apply Real.rpow_le_one (hp n).le (hle n)
  have h : (γ.val.card : ℝ) ≤ m := by exact_mod_cast γ.property
  linarith

private lemma nonzeroJet (φ : Space d → 𝕜) (α : MultiIndex d)
    (h : multiPartial φ α 0 = 1) : φ ≠ 0 := by
  intro hz
  subst φ
  have aux (l : List (Fin d)) : partialWord (0 : Space d → 𝕜) l = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih => funext y; simp [partialWord, ih]
  simp [multiPartial, aux] at h

private lemma lowerPair (i : Fin d) (ψ : Space d → 𝕜)
    (hs : tsupport ψ ⊆ Metric.ball 0 1) (hv : ψ 0 = 1)
    (x : Space d) {r ρ : ℝ} (hr : 0 < r) (hlt : r < ρ)
    (hb : Metric.ball x ρ ⊆ Ω) (b : ℝ) :
    ∃ y ∈ (Ω : Set (Space d)), ∃ z ∈ (Ω : Set (Space d)), y ≠ z ∧
      ‖y - z‖ ^ b ≤ ‖rescale ψ x b r y - rescale ψ x b r z‖ := by
  let w := coordinateVector d i
  have hw : ‖w‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i
  have hz : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ zero_lt_one : 0 < ‖w‖)
  have hout : ψ w = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
    simpa [hw] using hs h)
  have hmem : x + r • w ∈ Ω := hb (by
    simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos hr, hw] using hlt)
  refine ⟨x + r • (0 : Space d), by simpa using hb (Metric.mem_ball_self (hr.trans hlt)),
    x + r • w, hmem, ?_, ?_⟩
  · exact fun e => hz (smul_right_injective _ hr.ne' (add_left_cancel e)).symm
  · simpa [hv, hout, hw] using (rescale_holder_quotient ψ x 0 w b hr hz.symm).ge

/-- Concentration at a prescribed order via interpolation of a single unit jet. -/
theorem criticalBumps : Expected.CriticalBumps := by
  intro d hd 𝕜 _ Ω hΩ m k hkm p _ _hp
  obtain ⟨x,hx⟩ := hΩ
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  let ρ := min R 1
  have hρ : 0 < ρ := lt_min hR zero_lt_one
  have hb : Metric.ball x ρ ⊆ Ω :=
    (Metric.ball_subset_ball (min_le_left R 1)).trans hball
  let i : Fin d := ⟨0,hd⟩
  let α : MultiIndex d := Multiset.replicate k i
  have ha : α.card = k := Multiset.card_replicate _ _
  let B : Opens (Space d) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  obtain ⟨φ,hjet⟩ := pointSupport_jetInterpolation d 𝕜 B 0
    (Metric.mem_ball_self zero_lt_one) k α ha.le
  have hunit : multiPartial φ α 0 = 1 := by simpa using hjet α ha.le
  have hs : tsupport ⇑φ ⊆ Metric.ball 0 1 := φ.tsupport_subset
  let a := (m : ℝ) - d / p.toReal
  let ε := scales ρ
  have he : ∀ n, 0 < ε n := scales_pos hρ
  have hl : ∀ n, ε n < ρ := scales_lt hρ
  let f : ℕ → TestSpace 𝕜 Ω := fun n =>
    ⟨rescale φ x a (ε n), rescale_smooth φ.contDiff x a _,
      rescale_compact φ.hasCompactSupport x a (he n).ne',
      (rescale_support (hs.trans Metric.ball_subset_closedBall) x a (he n) (hl n)).trans hb⟩
  have hf (n : ℕ) : ⇑(f n) = rescale φ x a (ε n) := rfl
  choose u hu using fun n => sobolev_test_inclusion Ω m p (f n)
  refine ⟨x, φ, ε, f, u, α, hx, φ.contDiff, φ.hasCompactSupport, hs,
    nonzeroJet φ α hunit, he, scales_tendsto ρ, hf, hu,
    fun n => testRep (f n) _ (hu n),
    boundedFamily φ x m p ε he (fun n => (hl n).le.trans (min_le_right R 1)) f hf u hu,
    ha, ?_⟩
  obtain ⟨ψ,hψ⟩ := partialTest φ α
  have h0 : ψ 0 = 1 := by rw [hψ, hunit]
  have hsup : tsupport ⇑ψ ⊆ Metric.ball 0 1 := ψ.tsupport_subset
  have eq (n : ℕ) : multiPartial (f n) α = rescale ψ x (a - k) (ε n) := by
    rw [hf, scaleMulti φ x a (he n), ha, hψ]
  constructor
  · intro q hq _hqtop hcrit
    have hexp : a - k + d / q.toReal = 0 := by
      have hd' : (d : ℝ) ≠ 0 := by positivity
      have e := congrArg (fun t : ℝ => (d : ℝ) * t) hcrit
      rw [mul_sub, mul_div_cancel₀ _ hd'] at e
      unfold a
      simp only [mul_div_assoc', mul_one] at e
      linarith
    refine ⟨⟨_, bump_lpNorm_pos ψ.continuous ψ.hasCompactSupport h0
      (q := q) (one_pos.trans_le hq).ne', ?_⟩, ?_⟩
    · intro n
      rw [partialNorm, eq, rescale_lpNorm ψ ψ.continuous x _ (he n),
        hexp, Real.rpow_zero, one_mul]
    · simp_rw [eq]
      filter_upwards [rescale_tendsto_zero_ae hd (hsup.trans Metric.ball_subset_closedBall)
        x (a - k) Ω] with y hy
      exact hy.comp (scales_tendsto_positive hρ)
  · intro β hβ hpos _hlt
    change β = a - k at hβ
    subst β
    constructor
    · intro γ hγ
      obtain ⟨χ,hχ⟩ := partialTest φ γ
      have hg : 0 < a - γ.card := by
        have : (γ.card : ℝ) ≤ k := by exact_mod_cast hγ
        linarith
      have eg (n : ℕ) : multiPartial (f n) γ = rescale χ x (a - γ.card) (ε n) := by
        rw [hf, scaleMulti φ x a (he n), hχ]
      simp_rw [eg]
      have ht := rescale_tendsto_uniformly_zero χ.continuous χ.hasCompactSupport x hg
        (closure (Ω : Set (Space d)))
      exact fun v hv => (scales_tendsto_positive hρ).eventually (ht v hv)
    · intro n
      rw [eq]
      exact lowerPair i ψ hsup h0 x (he n) (hl n) hb _

end JointAnalysis.AN11
