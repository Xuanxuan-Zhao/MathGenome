import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ClusterControl
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C01_05
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Normed.Module.Connected

open Filter Topology Set
open ExpandedFA.BanachAlgebra.ContourCalculus (Cycle cycleIntegral cycleIntegral_sub norm_cycleIntegral_le admissible_cycles_exist)
namespace FourVolumeAnalysis.AN09
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem rankBound (P Q : X →L[ℂ] X) (hp : P * P = P) (h : ‖P - Q‖ < 1) :
    Module.rank ℂ P.range ≤ Module.rank ℂ Q.range := by
  let F : P.range →ₗ[ℂ] Q.range := Q.toLinearMap.rangeRestrict.comp P.range.subtype
  apply F.rank_le_of_injective
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hq : Q x = 0 := congrArg Subtype.val hx
  have he : P x = x := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact DFunLike.congr_fun hp y
  apply Subtype.ext
  change (x : X) = 0
  by_contra hn
  have hb := (P - Q).le_opNorm (x : X)
  rw [sub_apply, he, hq, sub_zero] at hb
  exact (not_lt_of_ge hb) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) h)

private theorem integralLimit (T : X →L[ℂ] X) (Δ : Cycle)
    (hd : Δ.trace ⊆ resolventSet ℂ T) (f : ℂ → ℂ)
    (hf : ContinuousOn f Δ.trace) (hb : ∀ z, ‖f z‖ ≤ 1) :
    Tendsto (fun V => contourValue Δ (T + V) f) (𝓝 0) (𝓝 (contourValue Δ T f)) := by
  let g := fun (S : X →L[ℂ] X) z => f z • resolvent S z
  have cg : ∀ S : X →L[ℂ] X, Δ.trace ⊆ resolventSet ℂ S → ContinuousOn (g S) Δ.trace :=
    fun S hs => hf.smul (fun z hz =>
      (spectrum.hasDerivAt_resolvent_const_left (hs hz)).continuousAt.continuousWithinAt)
  suffices ht : Tendsto (fun V => cycleIntegral Δ (g (T + V))) (𝓝 0)
      (𝓝 (cycleIntegral Δ (g T))) from
    ht.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹
  obtain ⟨he, hu⟩ := compactResolventStability T _ Δ.isCompact_trace hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl := Δ.length_nonneg
  have hp : 0 < Δ.length + 1 := by positivity
  have hδ := div_pos hε hp
  filter_upwards [he, Metric.tendstoUniformlyOn_iff.mp hu _ hδ] with V hv hu'
  rw [dist_eq_norm, ← cycleIntegral_sub Δ (cg _ hv) (cg _ hd)]
  refine (norm_cycleIntegral_le Δ ((cg _ hv).sub (cg _ hd)) hδ.le ?_).trans_lt ?_
  · intro z hz
    dsimp [g]
    rw [← smul_sub, norm_smul]
    have hz' := hu' z hz
    rw [dist_comm, dist_eq_norm] at hz'
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb z)).trans hz'.le
  · exact (mul_lt_mul_of_pos_right (lt_add_one _) hδ).trans_eq (mul_div_cancel₀ _ hp.ne')
theorem clusterStability :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) (Γ : Cycle) (U : Set ℂ),
    Γ.trace ⊆ resolventSet ℂ T → U ⊆ Γ.traceᶜ →
    (∀ z : ℂ, ∀ w ∈ connectedComponentIn Γ.traceᶜ z, w ∈ U ↔ z ∈ U) →
    let P := fun S : X →L[ℂ] X => holomorphicValue S Γ.traceᶜ (U.indicator (fun _ => 1))
    Tendsto (fun V => P (T + V)) (𝓝 0) (𝓝 (P T)) ∧
    ∀ᶠ V in 𝓝 (0 : X →L[ℂ] X), Γ.trace ⊆ resolventSet ℂ (T + V) ∧
      Module.rank ℂ (P (T + V)).range = Module.rank ℂ (P T).range := by
  intro X _ _ _ T Γ U hΓ _ hU P
  have stab := (compactResolventStability T _ Γ.isCompact_trace hΓ).1
  rcases subsingleton_or_nontrivial X with hs | hs
  · have he : ∀ V : X →L[ℂ] X, P (T + V) = P T := fun _ => Subsingleton.elim _ _
    simp only [he]
    exact ⟨tendsto_const_nhds, stab.mono fun V h => ⟨h, congrArg (fun Q : X →L[ℂ] X => Module.rank ℂ Q.range) (he V)⟩⟩
  let f := U.indicator (fun _ => (1 : ℂ))
  have ho := Γ.isCompact_trace.isClosed.isOpen_compl
  have hf : DifferentiableOn ℂ f Γ.traceᶜ := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply (differentiableAt_const (f z)).congr_of_eventuallyEq
    filter_upwards [connectedComponentIn_mem_nhds (ho.mem_nhds hz)] with w hw
    by_cases hu : z ∈ U
    · simp [f, hu, (hU z w hw).mpr hu]
    · simp [f, hu, mt (hU z w hw).mp hu]
  have hb : ∀ z, ‖f z‖ ≤ 1 := by
    intro z
    by_cases hz : z ∈ U <;> simp [f, hz]
  have cover : ∀ S : X →L[ℂ] X, Γ.trace ⊆ resolventSet ℂ S → spectrum ℂ S ⊆ Γ.traceᶜ :=
    fun _ h _ hz hw => hz (h hw)
  have idem : ∀ S : X →L[ℂ] X, Γ.trace ⊆ resolventSet ℂ S → P S * P S = P S := by
    intro S h
    have eq : (fun z => f z * f z) = f := by
      funext z
      by_cases hz : z ∈ U <;> simp [f, hz]
    exact (((((contourOperators S _ ho (cover S h)).2.2.2 f hf).2.2.1 f hf).2).symm.trans
      (congrArg (holomorphicValue S Γ.traceᶜ) eq))
  obtain ⟨Δ, hd⟩ := admissible_cycles_exist _ _ (spectrum.isCompact T) ho (cover T hΓ)
  obtain ⟨W, ow, sw, dis, wind⟩ := hd.2.2.1
  have formula : ∀ S : X →L[ℂ] X, Γ.trace ⊆ resolventSet ℂ S → spectrum ℂ S ⊆ W →
      P S = contourValue Δ S f := by
    intro S h hw
    apply ((contourOperators S _ ho (cover S h)).2.2.2 f hf).1
    exact ⟨fun z hz => ⟨(hd.1 hz).1, fun h' => disjoint_left.mp dis (hw h') hz⟩,
      hd.2.1, ⟨W, ow, hw, dis, wind⟩, hd.2.2.2⟩
  have lim : Tendsto (fun V => P (T + V)) (𝓝 0) (𝓝 (P T)) := by
    rw [formula T hΓ sw]
    have hr : Δ.trace ⊆ resolventSet ℂ T :=
      fun _ hz => spectrum.notMem_iff.mp (hd.1 hz).2
    apply (integralLimit T Δ hr f (hf.continuousOn.mono (fun _ hz => (hd.1 hz).1)) hb).congr'
    filter_upwards [stab, spectrumEventuallySubset T W ow sw] with V hv hw
    exact (formula _ hv hw).symm
  refine ⟨lim, ?_⟩
  filter_upwards [stab, Metric.tendsto_nhds.mp lim 1 zero_lt_one] with V hv hn
  rw [dist_eq_norm] at hn
  refine ⟨hv, le_antisymm (rankBound _ _ (idem _ hv) hn) (rankBound _ _ (idem T hΓ) ?_)⟩
  rwa [norm_sub_rev]

end FourVolumeAnalysis.AN09
