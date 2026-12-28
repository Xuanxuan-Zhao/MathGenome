import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C04_02
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick

namespace FourVolumeAnalysis.AN04.C04_02
open D12Complex Metric Set
open scoped Topology

local notation "𝔻" => ball (0 : ℂ) 1

private lemma disk_germ {f g : ℂ → ℂ} (h : EqOn f g 𝔻) {z : ℂ} (hz : z ∈ 𝔻) :
    f =ᶠ[𝓝 z] g :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw => h hw

theorem rotations : rotationsSpec := Schwarz.rotation_converse

theorem schwarz : schwarzSpec := by
  intro f hf hm h0
  refine ⟨Schwarz.norm_le_norm f hf hm h0, Schwarz.norm_deriv_zero_le_one f hf hm h0,
    ?_, ?_⟩
  · intro z hz hn
    constructor
    · intro he
      obtain ⟨c, hc, h⟩ := Schwarz.rotation_of_norm_eq f hf hm h0 z hz hn he
      exact ⟨c, hc, fun w hw => h w hw⟩
    · rintro ⟨c, hc, h⟩
      rw [h hz]
      exact (rotations c hc).2.2.2.1 z hz
  · constructor
    · intro he
      obtain ⟨c, hc, h⟩ := Schwarz.rotation_of_norm_deriv_eq_one f hf hm h0 he
      exact ⟨c, hc, fun w hw => h w hw⟩
    · rintro ⟨c, hc, h⟩
      rw [(disk_germ h (mem_ball_self zero_lt_one)).deriv_eq]
      exact (rotations c hc).2.2.2.2

theorem diskPhi : diskPhiSpec := by
  intro a ha
  have inv : DiskPhi (-a) = DiskPhiInv a := by
    funext z
    simp [DiskPhi, DiskPhiInv, sub_neg_eq_add]
  rw [inv]
  exact ⟨DiskAutomorphisms.denominator_ne_zero a ha,
    DiskAutomorphisms.phi_biholomorphicPair a ha⟩

theorem automorphisms : automorphismsSpec := by
  intro f
  constructor
  · intro hf
    obtain ⟨p, ⟨ha, hc, h⟩, _⟩ := DiskAutomorphisms.classification f hf
    exact ⟨p.1, ha, p.2, hc, h⟩
  · rintro ⟨a, ha, c, hc, h⟩
    obtain ⟨g, hF, hg, hm, hn, hl, hr⟩ :=
      DiskAutomorphisms.rotation_phi_automorphism a ha c hc
    refine ⟨g, ⟨isOpen_ball, ?_⟩, hg, ?_, hn, ?_, ?_⟩
    · intro z hz
      exact ((hF.2 z hz).hasDerivAt.congr_of_eventuallyEq (disk_germ h hz)).differentiableAt
    · intro z hz
      rw [h hz]
      exact hm hz
    · intro z hz
      rw [h hz]
      exact hl hz
    · intro z hz
      rw [h (hn hz)]
      exact hr hz

theorem schwarzPick : schwarzPickSpec := by
  intro f hf hm a ha
  exact ⟨SchwarzPick.value_le f hf hm a ha, SchwarzPick.derivative_le f hf hm a ha,
    SchwarzPick.value_eq_iff f hf hm a ha, SchwarzPick.derivative_eq_iff f hf hm a ha⟩

theorem automorphismEqualities : automorphismEqualitiesSpec :=
  SchwarzPick.automorphism_equalities

end FourVolumeAnalysis.AN04.C04_02
