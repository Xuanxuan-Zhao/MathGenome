import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCompactSetup
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Standing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Limits

noncomputable section

open Filter Function Set

namespace YeChenExp.MCompactSetup

abbrev RecurrentAt := Specs.YeChenExp.MCompactSetup.RecurrentAt
abbrev IsPlanarDensityPoint := Specs.YeChenExp.MCompactSetup.IsPlanarDensityPoint
abbrev CompactData := Specs.YeChenExp.MCompactSetup.CompactData
abbrev Rescaling := Specs.YeChenExp.MCompactSetup.Rescaling
abbrev scale := @Specs.YeChenExp.MCompactSetup.scale
abbrev tau := @Specs.YeChenExp.MCompactSetup.tau
abbrev tauInv := @Specs.YeChenExp.MCompactSetup.tauInv
abbrev signedIterate := Specs.YeChenExp.MCompactSetup.signedIterate
abbrev intermediateTimes := Specs.YeChenExp.MCompactSetup.intermediateTimes
abbrev phi := @Specs.YeChenExp.MCompactSetup.phi
abbrev stepDomain := @Specs.YeChenExp.MCompactSetup.stepDomain
abbrev orbitDomain := @Specs.YeChenExp.MCompactSetup.orbitDomain
abbrev normalizedReturn := @Specs.YeChenExp.MCompactSetup.normalizedReturn
abbrev IntermediateNear := @Specs.YeChenExp.MCompactSetup.IntermediateNear
abbrev NormalizedConverges := @Specs.YeChenExp.MCompactSetup.NormalizedConverges
abbrev HasAffineLimit := @Specs.YeChenExp.MCompactSetup.HasAffineLimit
abbrev affineTimes := @Specs.YeChenExp.MCompactSetup.affineTimes

variable {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}

theorem CompactData.univalent (d : CompactData c μ) : UnivalentOn d.U (f c) :=
  ⟨d.inversePair.1, d.inversePair.2.2.2.2.1.injOn⟩

theorem CompactData.subset_stepDomain (d : CompactData c μ) : d.K ⊆ stepDomain d := by
  intro z hz
  refine ⟨d.K_subset_U hz, ?_⟩
  have himage : z ∈ f c '' d.K := d.image_K.symm ▸ hz
  exact image_mono d.K_subset_U himage

theorem CompactData.inverse_image_K (d : CompactData c μ) : d.g '' d.K = d.K := by
  have hleft : LeftInvOn d.g (f c) d.K :=
    fun _ hz => d.inversePair.2.2.2.2.1 (d.K_subset_U hz)
  calc
    d.g '' d.K = d.g '' (f c '' d.K) := congrArg (Set.image d.g) d.image_K.symm
    _ = (d.g ∘ f c) '' d.K := image_image _ _ _
    _ = id '' d.K := image_congr hleft
    _ = d.K := image_id _

theorem scale_pos (s : Rescaling ultra) (n : ℕ) : 0 < scale s n :=
  norm_pos_iff.mpr (s.eta_ne_zero n)

@[simp]
theorem tauInv_tau (x : ℂ) (s : Rescaling ultra) (n : ℕ) (z : ℂ) :
    tauInv x s n (tau x s n z) = z := by
  change (x + s.eta n * z - x) / s.eta n = z
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (s.eta_ne_zero n)]

@[simp]
theorem tau_tauInv (x : ℂ) (s : Rescaling ultra) (n : ℕ) (w : ℂ) :
    tau x s n (tauInv x s n w) = w := by
  change x + s.eta n * ((w - x) / s.eta n) = w
  rw [mul_comm (s.eta n), div_mul_cancel₀ _ (s.eta_ne_zero n), add_sub_cancel]

/-- Testing the domains and convergence on closed centered disks suffices. -/
theorem normalizedConverges_iff_closedBall
    (d : CompactData c μ) (s : Rescaling ultra) (j : ℕ → ℤ) (H : ℂ → ℂ) :
    NormalizedConverges d s j H ↔
      ∀ R : ℝ, 0 < R →
        (∀ᶠ n in freeFilter ultra, Metric.closedBall 0 R ⊆ orbitDomain d s n (j n)) ∧
        TendstoUniformlyOn (fun n => normalizedReturn d s n (j n)) H (freeFilter ultra)
          (Metric.closedBall 0 R) := by
  constructor
  · intro h R _
    exact h (isCompact_closedBall 0 R) (subset_univ _)
  · intro h K hK _
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
    have hsub : K ⊆ Metric.closedBall 0 (max 1 R) :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_right 1 R))
    obtain ⟨hdom, hlim⟩ := h (max 1 R) (lt_of_lt_of_le zero_lt_one (le_max_left 1 R))
    exact ⟨hdom.mono fun _ hn => hsub.trans hn, hlim.mono hsub⟩

/-- The affine limit relation is independent of the time representative. -/
theorem HasAffineLimit.congr_time
    {d : CompactData c μ} {s : Rescaling ultra} {j j' : ℕ → ℤ} {a b : ℂ}
    (h : HasAffineLimit d s j a b) (heq : j =ᶠ[freeFilter ultra] j') :
    HasAffineLimit d s j' a b := by
  obtain ⟨ha, hnear, hconv⟩ := h
  refine ⟨ha, ?_, ?_⟩
  · intro R hR ε hε
    filter_upwards [heq, hnear R hR ε hε] with n hn hnear_n
    simpa only [hn] using hnear_n
  · intro K hK hsub
    obtain ⟨hdom, hlim⟩ := hconv hK hsub
    constructor
    · filter_upwards [heq, hdom] with n hn hdom_n
      simpa only [hn] using hdom_n
    · apply hlim.congr
      exact heq.mono fun n hn => by
        intro z _
        rw [hn]

/-- A time germ is in 𝒯ₓ exactly when the given representative meets the defining conditions. -/
theorem mem_affineTimes_iff
    (d : CompactData c μ) (s : Rescaling ultra) (j : ℕ → ℤ) :
    (Filter.Germ.ofFun j : Time (freeFilter ultra) ℤ) ∈ affineTimes d s ↔
      ∃ a b, HasAffineLimit d s j a b := by
  constructor
  · rintro ⟨j', ⟨a, b, hlim⟩, heq⟩
    have hevent : j' =ᶠ[freeFilter ultra] j := Quotient.exact heq
    exact ⟨a, b, HasAffineLimit.congr_time hlim hevent⟩
  · intro h
    exact ⟨j, h, rfl⟩

end YeChenExp.MCompactSetup
