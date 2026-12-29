import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U121.Endpoint
import MathGenome.Internal.NotesSupplements057.NotesR057.P102.U121.Concentration

open Set TopologicalSpace MeasureTheory Filter P102.U4 P102.Sobolev.TrudingerMoser
open scoped ENNReal NNReal Topology
namespace NotesR057.P102.U121

/-- Extension of a complex Sobolev class preserves the underlying size at any exponent. -/
lemma complexZeroExtension_eLpNorm {d : ℕ} {Ω : Opens (Space d)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevZero ℂ Ω 1 p) (q : ℝ≥0∞) :
    eLpNorm (sobolevUnderlying (sobolevZeroExtensionLI Ω 1 p u)) q volume =
      eLpNorm (sobolevUnderlying u.val) q (volume.restrict (Ω : Set (Space d))) := by
  change eLpNorm (lpZeroExtension Ω p (sobolevUnderlying u.val)) q volume = _
  exact (eLpNorm_congr_ae (lpZeroExtension_ae Ω p (sobolevUnderlying u.val))).trans
    (eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet)

/-- R057-P1-02-121. A single sufficiently high plateau violates any proposed bound. -/
theorem endpoint : EndpointStatement := by
  intro d hd
  let : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
  rintro r hr hrfin ⟨C, hC⟩
  let Ω : Opens (Space d) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  obtain ⟨_, _, u, _, _, hu, hfinite, hdiv, _⟩ :=
    concentration d hd Ω ⟨0, Metric.mem_ball_self zero_lt_one⟩ Metric.isBounded_ball
  obtain ⟨B, hB, hb⟩ := hfinite r (zero_lt_one.trans_le hr) hrfin
  have hlt : (C : ℝ≥0∞) * (1 + B) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr ⟨by simp, hB⟩)
  obtain ⟨n, hn⟩ := (hdiv.eventually (lt_mem_nhds hlt)).exists
  have hmem : MemLp (sobolevUnderlying (sobolevZeroExtensionLI Ω 1 d (u n))) r volume := by
    change eLpNorm _ r volume < ⊤
    rw [complexZeroExtension_eLpNorm]
    exact (hb n).1
  have h := hC _ hmem
  rw [complexZeroExtension_eLpNorm, zeroExtension_gradient_eLpNorm, (hu n).2.2,
    complexZeroExtension_eLpNorm] at h
  exact hn.not_ge (h.trans (mul_le_mul_right (add_le_add_right (hb n).2 _) _))

end NotesR057.P102.U121
