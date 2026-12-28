import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D04_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SurfaceExtremum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SurfaceLog
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D04_03
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.ExtremalOnto
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch20.CompactMaximum

open D12Complex D12Complex.Surfaces Metric Set
namespace FourVolumeAnalysis.AN04.D04_05
local notation "𝔻" => ball (0 : ℂ) 1
variable {X : Type*} [TopologicalSpace X] {S : RiemannSurface X}

private lemma postcompose {F : X → ℂ} (hF : ScalarHolomorphic S F)
    (hm : ∀ x, F x ∈ 𝔻) {p : ℂ → ℂ} (hp : HolomorphicOn 𝔻 p) :
    ScalarHolomorphic S (p ∘ F) := by
  constructor
  · exact continuous_iff_continuousAt.mpr fun x =>
      (hp.2 _ (hm x)).continuousAt.comp hF.1.continuousAt
  · intro d hd
    change HolomorphicOn d.val.target (p ∘ (F ∘ d.val.symm))
    exact ⟨d.val.open_target, fun z hz =>
      (hp.2 _ (hm (d.val.symm z))).comp z ((hF.2 d hd).2 z hz)⟩

theorem extremal : Specs.FourVolumeAnalysis.AN04.D04_05.extremal := by
  intro X _ _ S a e he ha f hf hb hd
  obtain ⟨F, hF, hB, hzero, hpos, hmax⟩ := surfaceExtremum S a e he ha f hf hb hd
  refine ⟨F, hF, hB, hzero, ?_, hpos, hmax⟩
  intro b hbn
  by_contra ho
  have hm (x : X) : F x ∈ 𝔻 := mem_ball_zero_iff.mpr (hB x)
  have hbd : b ∈ 𝔻 := mem_ball_zero_iff.mpr hbn
  have A := DiskAutomorphisms.phi_biholomorphicPair b hbd
  have hn (x : X) : (DiskPhi b ∘ F) x ≠ 0 := by
    intro h
    have hden := DiskAutomorphisms.denominator_ne_zero b hbd (F x) (hm x)
    exact ho ⟨x, sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hden)⟩
  obtain ⟨g, hg, hs⟩ := surfaceSqrt (postcompose hF hm A.1) hn
  have gm (x : X) : g x ∈ 𝔻 := by
    have ht : ‖g x‖ ^ 2 < 1 := by
      rw [← norm_pow, hs x]
      exact mem_ball_zero_iff.mp (A.2.2.1 (hm x))
    exact mem_ball_zero_iff.mpr (by nlinarith)
  have B := DiskAutomorphisms.phi_biholomorphicPair (g a) (gm a)
  let H := DiskPhi (g a) ∘ g
  have hH : ScalarHolomorphic S H := postcompose hg gm B.1
  have hHa : H a = 0 := by simp [H, DiskPhi]
  have hle := hmax H hH (fun x => mem_ball_zero_iff.mp (B.2.2.1 (gm x))) hHa
  let ψ := fun w => DiskPhiInv b ((DiskPhiInv (g a) w)^2)
  have factor (x : X) : F x = ψ (H x) := by
    unfold ψ H
    rw [Function.comp_apply, B.2.2.2.2.1 (gm x), hs x, Function.comp_apply,
      A.2.2.2.2.1 (hm x)]
  have hz : ψ 0 = 0 := by simpa only [hHa, hzero] using (factor a).symm
  have hψ : HolomorphicOn 𝔻 ψ := by
    refine ⟨isOpen_ball, fun w hw => ?_⟩
    have ht := mem_ball_zero_iff.mp (B.2.2.2.1 hw)
    have ht' : (DiskPhiInv (g a) w)^2 ∈ 𝔻 := by
      rw [mem_ball_zero_iff, norm_pow]
      nlinarith [norm_nonneg (DiskPhiInv (g a) w)]
    exact (A.2.1.2 _ ht').comp w ((B.2.1.2 w hw).pow 2)
  exact hle.not_gt (ExtremalOnto.derivative_improves_of_factor e.val.open_target
    (e.val.map_source ha) (scalarHolomorphic_chart_independent S H hH e he)
    hψ (by rw [Function.comp_apply, e.val.left_inv ha, hHa])
    (fun z _ => factor (e.val.symm z)) hpos
    (ExtremalOnto.inverse_square_strict hbd (gm a) hz))

theorem diskModel : Specs.FourVolumeAnalysis.AN04.D04_05.diskModel := by
  intro X _ sc S f hf hb hn j hj hi
  obtain ⟨x, y, hxy⟩ := hn
  rcases (D04_03.recognition S j sc (.inl hj) hi).1 with
    ⟨_, ⟨e, he⟩, _⟩ | ⟨_, ⟨e, he⟩, _⟩ | ⟨_, h, _⟩
  · have hc : Continuous e.symm := continuous_iff_continuousAt.mpr fun z => (he.2 z).1
    let : CompactSpace X := by
      rw [← isCompact_univ_iff, ← e.symm.surjective.range_eq]
      exact isCompact_range hc
    obtain ⟨c, h⟩ := scalarHolomorphic_constant_of_compact S f hf
    exact (hxy ((h x).trans (h y).symm)).elim
  · have hp : HolomorphicMap S plane f := by
      intro z
      obtain ⟨d, hd, hz⟩ := S.isAtlas.1 z
      refine ⟨hf.1.continuousAt, d, hd, _, rfl, hz, mem_univ _, ?_⟩
      exact ⟨d.val.target, d.val.map_source hz, hf.2 d hd⟩
    have hd : Differentiable ℂ (f ∘ e.symm) := by
      intro z
      obtain ⟨_, d, hd, t, ht, _, _, hg⟩ :=
        holomorphic_comp (f := e.symm) hp he.2 z
      change d ∈ ({_} : Set (ComplexChart ℂ)) at hd
      change t ∈ ({_} : Set (ComplexChart ℂ)) at ht
      rw [mem_singleton_iff] at hd ht
      subst d t
      exact hg.differentiableAt
    obtain ⟨M, hM⟩ := hb
    have hsub : range (f ∘ e.symm) ⊆ closedBall 0 M := by
      rintro _ ⟨z, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hM _)
    obtain ⟨c, h⟩ := C01_08.liouville _ hd (isBounded_closedBall.subset hsub)
    apply False.elim
    apply hxy
    simpa using (h (e x)).trans (h (e y)).symm
  · exact h

end FourVolumeAnalysis.AN04.D04_05
