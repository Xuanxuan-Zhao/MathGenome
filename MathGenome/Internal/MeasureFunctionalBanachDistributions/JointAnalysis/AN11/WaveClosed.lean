import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_01

namespace JointAnalysis.AN11
open P102.U4 TopologicalSpace
open scoped Topology

variable {d : ℕ} {Ω : Opens (Space d)} (u : DistributionSpace ℂ Ω)

/-- A single cutoff and cone witness regularity throughout a neighborhood. -/
theorem wavefrontSet_isClosed :
    IsClosed {p : {q : Space d × Space d // q.1 ∈ Ω ∧ q.2 ≠ 0} |
      p.val ∈ wavefrontSet u} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨χ, hχ, Γ, hΓ, hξ, hdec⟩ := not_not.mp
    (fun h => hp ⟨p.property.1, p.property.2, h⟩ :
      ¬¬ ∃ χ : TestSpace ℂ Ω, (∀ᶠ x in 𝓝 p.val.1, χ x = 1) ∧
        ∃ Γ : Set (Space d), IsOpenCone Γ ∧ p.val.2 ∈ Γ ∧
          RapidDecayOn (localizedFourier u χ) Γ)
  have hx := (continuous_subtype_val.fst.tendsto p).eventually hχ.eventually_nhds
  have hdir := (continuous_subtype_val.snd.tendsto p).eventually
    (hΓ.1.eventually_mem hξ)
  exact (hx.and hdir).mono fun _ h hw =>
    hw.2.2 ⟨χ, h.1, Γ, hΓ, h.2, hdec⟩

theorem wavefrontSet_conic (x ξ : Space d) (t : ℝ) (ht : 0 < t) :
    (x, t • ξ) ∈ wavefrontSet u ↔ (x, ξ) ∈ wavefrontSet u := by
  constructor
  · rintro ⟨hx, hne, h⟩
    refine ⟨hx, fun e => hne ((congrArg (t • ·) e).trans (smul_zero t)), ?_⟩
    rintro ⟨χ, hχ, Γ, hΓ, hξ, hdec⟩
    exact h ⟨χ, hχ, Γ, hΓ, hΓ.2.2 ξ hξ t ht, hdec⟩
  · rintro ⟨hx, hne, h⟩
    refine ⟨hx, smul_ne_zero ht.ne' hne, ?_⟩
    rintro ⟨χ, hχ, Γ, hΓ, hξ, hdec⟩
    have hmem := hΓ.2.2 (t • ξ) hξ t⁻¹ (inv_pos.mpr ht)
    rw [inv_smul_smul₀ ht.ne'] at hmem
    exact h ⟨χ, hχ, Γ, hΓ, hmem, hdec⟩

end JointAnalysis.AN11
