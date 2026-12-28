import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SurfaceExtremum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SurfaceMontel
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_07
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Connected.Clopen

open Set Filter D12Complex D12Complex.Surfaces
open scoped Topology
namespace FourVolumeAnalysis.AN04

variable {X : Type*} [TopologicalSpace X] {S : RiemannSurface X}

/-- Boundary contact propagates across charts, contradicting a zero. -/
theorem diskValued_of_zero {f : X → ℂ} (hf : ScalarHolomorphic S f)
    (hb : ∀ x, ‖f x‖ ≤ 1) {a : X} (ha : f a = 0) : ∀ x, ‖f x‖ < 1 := by
  let := S.connected
  have hc : IsClopen {x | ‖f x‖ = 1} := by
    refine ⟨isClosed_eq hf.1.norm continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro x hx
    change ‖f x‖ = 1 at hx
    obtain ⟨d, hd, hxd⟩ := S.isAtlas.1 x
    have hm : IsLocalMaxOn (fun z => ‖(f ∘ d.val.symm) z‖) d.val.target (d.val x) := by
      apply Eventually.of_forall
      intro z
      simp only [Function.comp_apply, d.val.left_inv hxd, hx]
      exact hb _
    have h := C01_07.constant_of_local_maximum _ _ _ d.property
      (hf.2 d hd) (d.val.map_source hxd) hm
    filter_upwards [d.val.open_source.mem_nhds hxd] with y hy
    have hyx := h _ (d.val.map_source hy)
    simp only [Function.comp_apply, d.val.left_inv hy, d.val.left_inv hxd] at hyx
    change ‖f y‖ = 1
    rwa [hyx]
  intro x
  refine (hb x).lt_of_ne fun hx => ?_
  have h : a ∈ {x | ‖f x‖ = 1} := hc.eq_univ ⟨x, hx⟩ ▸ mem_univ a
  change ‖f a‖ = 1 at h
  simp [ha] at h

private theorem normalizeMap {a : X} {e : ComplexChart X}
    (he : e ∈ maximalAtlas S.atlas) (ha : a ∈ e.val.source)
    {f : X → ℂ} (hf : ScalarHolomorphic S f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M)
    (hd : deriv (f ∘ e.val.symm) (e.val a) ≠ 0) :
    ∃ g : X → ℂ, ScalarHolomorphic S g ∧ (∀ x, ‖g x‖ < 1) ∧ g a = 0 ∧
      0 < ‖deriv (g ∘ e.val.symm) (e.val a)‖ := by
  let R := M + M + 1
  have hM := (norm_nonneg _).trans (hb a)
  have hR : 0 < R := by unfold R; positivity
  refine ⟨fun x => (f x - f a) / (R : ℂ), ⟨(hf.1.sub continuous_const).div_const _,
    fun d h => ⟨d.val.open_target, fun z hz =>
      (((hf.2 d h).2 z hz).sub_const (f a)).div_const _⟩⟩, ?_, by simp, ?_⟩
  · intro x
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_lt_iff₀ hR, one_mul]
    exact ((norm_sub_le _ _).trans (add_le_add (hb x) (hb a))).trans_lt
      (lt_add_one _)
  · have h := (scalarHolomorphic_chart_independent S f hf e he).2 _ (e.val.map_source ha)
    exact norm_pos_iff.mpr (((h.hasDerivAt.sub_const (f a)).div_const (R : ℂ)).deriv.symm ▸
      div_ne_zero hd (Complex.ofReal_ne_zero.mpr hR.ne'))

theorem surfaceExtremum : Specs.FourVolumeAnalysis.AN04.surfaceExtremum_type := by
  intro X inst S a e he ha f hf hbound hd
  obtain ⟨M, hb⟩ := hbound
  obtain ⟨g, hg, hgB, hga, hgD⟩ := normalizeMap he ha hf hb hd
  let D := fun G : X → ℂ => ‖deriv (G ∘ e.val.symm) (e.val a)‖
  let A : Set (X → ℂ) := {G | ScalarHolomorphic S G ∧ (∀ x, ‖G x‖ < 1) ∧ G a = 0}
  have hgA : D g ∈ D '' A := ⟨g, ⟨hg, hgB, hga⟩, rfl⟩
  have hat := e.val.map_source ha
  have bdd : BddAbove (D '' A) := by
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (e.val.open_target.mem_nhds hat)
    refine ⟨1 / r, ?_⟩
    rintro _ ⟨G, ⟨hG, hGB, _⟩, rfl⟩
    obtain ⟨w, _, _, hest⟩ := C01_03.cauchyEstimate _ _ _ _ hr
      (scalarHolomorphic_chart_independent S G hG e he) hsub
    have h := hest 1
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, pow_one] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (hGB _).le)
  obtain ⟨u, _, hu, huA⟩ := exists_seq_tendsto_sSup ⟨_, hgA⟩ bdd
  choose G hG hD using huA
  obtain ⟨φ, F, hφ, hF, hFB, hlim, hder⟩ :=
    surfaceMontel S G (fun j => (hG j).1) (fun j => (hG j).2.1)
  have hFa : F a = 0 := by
    have h := hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ a)
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (.of_forall fun j =>
      (hG (φ j)).2.2.symm))
  have heq : D F = sSup (D '' A) := by
    have h := ((hder e he 1).tendsto_at hat).norm
    simp only [iteratedDeriv_one] at h
    exact tendsto_nhds_unique h ((hu.comp hφ.tendsto_atTop).congr'
      (.of_forall fun j => (hD (φ j)).symm))
  refine ⟨F, hF, diskValued_of_zero hF hFB hFa, hFa, ?_, ?_⟩
  · exact hgD.trans_le ((le_csSup bdd hgA).trans heq.ge)
  · intro H hH hHB hHa
    exact (le_csSup bdd (show D H ∈ D '' A from ⟨H, ⟨hH, hHB, hHa⟩, rfl⟩)).trans heq.ge

end FourVolumeAnalysis.AN04
