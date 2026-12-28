import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C04_01
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Montel
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.UnivalentLimits
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Set Filter Metric D12Complex
namespace FourVolumeAnalysis.AN04.C04_01

theorem montel : Specs.FourVolumeAnalysis.AN04.C04_01.montel :=
  Ch11.Montel.locallyBounded_iff_finiteNormal

private lemma zeros_closed_iff {c : ℂ} {r : ℝ} {g : ℂ → ℂ}
    (h : ∀ z ∈ sphere c r, g z ≠ 0) (z : ℂ) :
    (z ∈ closedBall c r ∧ g z = 0) ↔ (z ∈ ball c r ∧ g z = 0) := by
  constructor
  · rintro ⟨hz, he⟩
    exact ⟨lt_of_le_of_ne (mem_closedBall.mp hz) (fun e => h z (mem_sphere.mpr e) he), he⟩
  · exact fun ⟨hz, he⟩ => ⟨ball_subset_closedBall hz, he⟩

theorem closedDiskCounts : Specs.FourVolumeAnalysis.AN04.C04_01.closedDiskCounts := by
  intro Ω F f hΩ hF hf hlim hn c r hr hsub hb
  have hcont : ContinuousOn f Ω := fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt
  have hev : ∀ᶠ n in atTop, ∀ z ∈ sphere c r, F n z ≠ 0 := by
    filter_upwards [Hurwitz.eventual_strict_compact_bound (isCompact_sphere c r)
      (sphere_subset_closedBall.trans hsub) hcont hb hlim] with n he
    intro z hz hzero
    simpa [hzero] using he z hz
  rcases hr.eq_or_lt with hr | hr
  · subst r
    filter_upwards [hev] with n hnz
    refine ⟨hnz, ∅, ∅, ?_, ?_, by simp, by simp, by simp⟩
    · intro z
      rw [zeros_closed_iff hb]
      simp
    · intro z
      rw [zeros_closed_iff hnz]
      simp
  filter_upwards [hev, Hurwitz.circle Ω F f hΩ hF hf
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hf.1).mp hlim) hn c r hr hsub hb]
    with n hnz hcount
  obtain ⟨hord, s, t, hs, ht, heq⟩ := hcount
  exact ⟨hnz, s, t, fun z => (hs z).trans (zeros_closed_iff hb z).symm,
    fun z => (ht z).trans (zeros_closed_iff hnz z).symm,
    fun z hz => (hord z ((hs z).mp hz).1).1,
    fun z hz => (hord z ((ht z).mp hz).1).2, heq⟩

private lemma holomorphicLimit {Ω : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (ho : IsOpen Ω) (hF : ∀ n, HolomorphicOn Ω (F n))
    (hl : TendstoLocallyUniformlyOn F f atTop Ω) : HolomorphicOn Ω f := by
  have hd := hl.differentiableOn (Eventually.of_forall fun n z hz =>
    ((hF n).2 z hz).differentiableWithinAt) ho
  exact ⟨ho, fun z hz => hd.differentiableAt (ho.mem_nhds hz)⟩

theorem zeroFreeLimit : Specs.FourVolumeAnalysis.AN04.C04_01.zeroFreeLimit := by
  intro Ω F f hΩ hF hl
  exact Hurwitz.zero_free_or_identically_zero Ω F f hΩ hF (holomorphicLimit hΩ.2.1 hF hl) hl

theorem injectiveLimit : Specs.FourVolumeAnalysis.AN04.C04_01.injectiveLimit := by
  intro Ω F f hΩ hF hl
  exact UnivalentLimits.injective_or_constant Ω F f hΩ hF (holomorphicLimit hΩ.2.1 hF hl)
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ.2.1).mp hl)

end FourVolumeAnalysis.AN04.C04_01
