import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ZeroExtension
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.LipschitzDomains
import MathGenome.Internal.FourierSobolev.P102.Trace.OrdinaryTrace

noncomputable section
open Set TopologicalSpace MeasureTheory Filter
open scoped ENNReal Topology ContDiff
open P102.U4 P102.U4.GraphPieces P102.Trace P102.Trace.Ordinary
open P102.Sobolev.Geometry P102.Sobolev.Extension
namespace JointAnalysis.AN11.ZeroExtension

variable {d n m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Only the part of the essential support in the closure needs to move. -/
theorem restrict_of_shift (Ω : Opens (Space d)) (hp : p ≠ ⊤)
    (w : Sobolev 𝕜 (⊤ : Opens (Space d)) m p)
    (K : Set (Space d)) (hc : IsCompact K)
    (hw : ∀ᵐ x ∂volume, x ∉ K ∩ (Ω : Set (Space d)) → sobolevUnderlying w x = 0)
    (a : ℝ → Space d) (ha : Continuous a) (hz : a 0 = 0)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K ∩ closure (Ω : Set (Space d)), a t + x ∈ Ω) :
    sobolevRestrict Ω w ∈ sobolevZeroSubmodule 𝕜 Ω m p := by
  have ht := ((sobolevRestrictCLM (𝕜 := 𝕜) (m := m) (p := p) Ω).continuous.comp
    ((continuous_translateWholeSobolev hp w).comp ha)).tendsto 0
  change Tendsto (fun t => sobolevRestrict Ω (translateWholeSobolev (a t) w))
    (𝓝 0) (𝓝 (sobolevRestrict Ω (translateWholeSobolev (a 0) w))) at ht
  rw [hz, translateWholeSobolev_zero] at ht
  apply (smoothSobolevSubmodule 𝕜 Ω m p).isClosed_topologicalClosure.mem_of_tendsto
    (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  filter_upwards [hs] with t h
  apply mem_sobolevZero_of_compactSupport hp
  let L := K ∩ closure (Ω : Set (Space d))
  refine ⟨⟨(a t + ·) '' L, (hc.inter_right isClosed_closure).image
    (continuous_const.add continuous_id)⟩, image_subset_iff.mpr h, ?_⟩
  have hwa := (measurePreserving_sub_right volume (a t)).quasiMeasurePreserving.ae hw
  filter_upwards [P102.U4.domainLpRestrict_ae Ω
      (sobolevUnderlying (translateWholeSobolev (a t) w)), ae_restrict_of_ae hwa,
    ae_restrict_of_ae (translateWholeLp_ae (a t) (sobolevUnderlying w))]
    with x hx hvan htr hxK
  change domainLpRestrict Ω (sobolevUnderlying (translateWholeSobolev (a t) w)) x = 0
  rw [hx]
  change translateWholeLp (a t) (sobolevUnderlying w) x = 0
  rw [htr]
  apply hvan
  intro hmem
  exact hxK ⟨x - a t, ⟨hmem.1, subset_closure hmem.2⟩, add_sub_cancel _ _⟩

theorem restrict_half (hp : p ≠ ⊤)
    (w : Sobolev 𝕜 (⊤ : Opens (Space (n+1))) m p)
    (hw : ∀ᵐ x ∂volume, x ∉ halfSpace n → sobolevUnderlying w x = 0) :
    sobolevRestrict (halfSpace n) w ∈ sobolevZeroSubmodule 𝕜 (halfSpace n) m p := by
  obtain ⟨χ, hχ, h1⟩ := exists_unitSobolevCutoff (n+1)
  obtain ⟨v, hv, hc, ht⟩ := wholeSpace_cutoff m p hp χ hχ h1 w
  have hvw : Tendsto v atTop (𝓝 w) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sobolevSumError_eq_norm] using ht
  apply (smoothSobolevSubmodule 𝕜 (halfSpace n) m p).isClosed_topologicalClosure.mem_of_tendsto
    (((sobolevRestrictCLM (halfSpace n)).continuous.tendsto w).comp hvw)
  refine Eventually.of_forall fun i => ?_
  obtain ⟨K, hK⟩ := hc i
  let a := fun t : ℝ => t • coordinateVector (n+1) (Fin.last n)
  apply restrict_of_shift (halfSpace n) hp (v i) K K.isCompact _ a
    (continuous_id.smul continuous_const) (zero_smul _ _)
  · filter_upwards [self_mem_nhdsWithin] with t ht x hx
    have hsub : closure (halfSpace n : Set (Space (n+1))) ⊆
        {x : Space (n+1) | 0 ≤ x (Fin.last n)} :=
      closure_minimal (fun x h => (show 0 < x (Fin.last n) from h).le)
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ _))
    have hpos : a t (Fin.last n) = t := by
      simp [a, coordinateVector, EuclideanSpace.basisFun_apply]
    change 0 < a t (Fin.last n) + x (Fin.last n)
    rw [hpos]
    exact add_pos_of_pos_of_nonneg ht (hsub hx.2)
  · filter_upwards [hv i, hw, hK] with x hx hxw hxK h
    by_cases hk : x ∈ K
    · rw [hx, hxw (fun hΩ => h ⟨hk, hΩ⟩), mul_zero]
    exact hxK hk

private def up (n : ℕ) (t : ℝ) : Ambient n := WithLp.toLp 2 (0, t)

/-- In the original orthogonal frame, adding positive height puts every
closure point on the open side as long as it stays in the chart. -/
private theorem shift_side {G : Set (Ambient n)} (C : BoundaryChart G)
    {y : Ambient n} (hy : y ∈ closure G)
    (hu : y ∈ chartImage C.frame C.graphFunction C.center C.radius C.height)
    {t : ℝ} (ht : 0 < t)
    (hv : C.frame.linearIsometryEquiv (up n t) + y ∈
      chartImage C.frame C.graphFunction C.center C.radius C.height) :
    C.frame.linearIsometryEquiv (up n t) + y ∈ G := by
  have h : 0 ≤ (C.frame.symm y).ofLp.2 -
      C.graphFunction (C.frame.symm y).ofLp.1 := by
    by_cases hG : y ∈ G
    · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := C.side ▸
        (show y ∈ G ∩ chartImage C.frame C.graphFunction C.center C.radius C.height from ⟨hG, hu⟩)
      rw [C.frame.symm_apply_apply]
      change 0 ≤ C.graphFunction z.ofLp.1 + z.ofLp.2 - C.graphFunction z.ofLp.1
      linarith [hz.2.1]
    · have hf : y ∈ frontier G := ⟨hy, fun h => hG (interior_subset h)⟩
      have hb : y ∈ frontier G ∩ chartImage C.frame C.graphFunction C.center C.radius C.height :=
        ⟨hf, hu⟩
      rw [C.boundary] at hb
      obtain ⟨_, ⟨z, _, rfl⟩, rfl⟩ := hb
      rw [C.frame.symm_apply_apply]
      exact sub_nonneg.mpr le_rfl
  have he : C.frame.linearIsometryEquiv (up n t) + y =
      C.frame (up n t + C.frame.symm y) := by
    simpa only [vadd_eq_add, C.frame.apply_symm_apply] using
      (C.frame.map_vadd (C.frame.symm y) (up n t)).symm
  rw [he] at hv ⊢
  obtain ⟨_, ⟨z, hz, rfl⟩, heq⟩ := hv
  have hz' := C.frame.injective heq
  have h1 : z.ofLp.1 = 0 + (C.frame.symm y).ofLp.1 :=
    congrArg (fun b : Ambient n => b.ofLp.1) hz'
  rw [zero_add] at h1
  have h2 : C.graphFunction z.ofLp.1 + z.ofLp.2 = t + (C.frame.symm y).ofLp.2 :=
    congrArg (fun b : Ambient n => b.ofLp.2) hz'
  rw [h1] at h2
  apply inter_subset_left (t := chartImage C.frame C.graphFunction C.center C.radius C.height)
  rw [C.side]
  exact ⟨_, ⟨z, ⟨hz.1, by linarith, hz.2.2⟩, rfl⟩, heq⟩

private theorem chart_shift (Ω : Opens (Space (n+1))) (e : Ambient n ≃ₗᵢ[ℝ] Space (n+1))
    (C : BoundaryChart (geometricOpen e Ω : Set (Ambient n)))
    (K : Set (Space (n+1))) (hc : IsCompact K)
    (hK : K ⊆ e '' chartImage C.frame C.graphFunction C.center C.radius C.height) :
    ∃ a : ℝ → Space (n+1), Continuous a ∧ a 0 = 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K ∩ closure (Ω : Set (Space (n+1))), a t + x ∈ Ω := by
  let U := chartImage C.frame C.graphFunction C.center C.radius C.height
  let a := fun t => e (C.frame.linearIsometryEquiv (up n t))
  have ha : Continuous a := by
    unfold a up
    fun_prop
  have hz : a 0 = 0 := by
    have hu : up n 0 = 0 := rfl
    simp only [a, hu, map_zero]
  refine ⟨a, ha, hz, ?_⟩
  have ho : IsOpen (e '' U) :=
    e.toHomeomorph.isOpenMap _ (chartImage_open C.frame C.graph_lipschitz)
  have hstay : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, a t + x ∈ e '' U := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    exact ((ha.comp continuous_fst).add continuous_snd).continuousAt.eventually
      (ho.eventually_mem (by simpa only [Pi.add_apply, Function.comp_apply, hz, zero_add] using hK hx))
  filter_upwards [self_mem_nhdsWithin, hstay.filter_mono nhdsWithin_le_nhds] with t ht hkeep x hx
  obtain ⟨y, hy, rfl⟩ := hK hx.1
  have hyc : y ∈ closure (e.toHomeomorph ⁻¹' (Ω : Set (Space (n+1)))) := by
    rw [← e.toHomeomorph.preimage_closure]
    exact hx.2
  have hmem := hx.1
  have hstay' := hkeep _ hmem
  unfold a at hstay' ⊢
  rw [← map_add] at hstay' ⊢
  exact shift_side C hyc hy ht (e.injective.mem_set_image.mp hstay')

theorem restrict_lipschitz (Ω : Opens (Space (n+1))) (hp : p ≠ ⊤)
    (e : Ambient n ≃ₗᵢ[ℝ] Space (n+1))
    (hΩ : IsLipschitzOpen (geometricOpen e Ω : Set (Ambient n)))
    (w : Sobolev 𝕜 (⊤ : Opens (Space (n+1))) m p)
    (hw : ∀ᵐ x ∂volume, x ∉ Ω → sobolevUnderlying w x = 0) :
    sobolevRestrict Ω w ∈ sobolevZeroSubmodule 𝕜 Ω m p := by
  obtain ⟨k, C, χ, hχ, hsum, hi, hb⟩ := exists_physical_partition (Ω := Ω) e hΩ
  choose M hM using fun i => exists_wholeSobolevCutoffCLM (𝕜 := 𝕜) (k := m) p
    (χ i) (hχ i).1 (hχ i).2.1
  have he : ∑ i, M i w = w := by
    apply P102.U4.sobolevUnderlying_injective ⊤ m p
    change (sobolevUnderlyingCLM ⊤ m p) (∑ i, M i w) = _
    rw [map_sum]
    apply Lp.ext
    have hall := ae_all_iff.mpr (fun i => hM i w)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => sobolevUnderlying (M i w)),
        ae_restrict_of_ae hall, ae_restrict_of_ae hw] with x hx hv hxw
    change (∑ i, sobolevUnderlying (M i w)) x = _ at hx ⊢
    rw [hx]
    simp only [Finset.sum_apply]
    simp_rw [hv]
    rw [← Finset.sum_smul]
    by_cases h : x ∈ Ω
    · rw [hsum x (subset_closure h), one_smul]
    · rw [hxw h, smul_zero]
  change sobolevRestrictCLM Ω w ∈ _
  rw [← he, map_sum]
  apply Submodule.sum_mem
  intro i _
  have hs : ∀ᵐ x ∂volume, x ∉ tsupport (χ i) ∩ (Ω : Set (Space (n+1))) →
      sobolevUnderlying (M i w) x = 0 := by
    filter_upwards [hM i w, hw] with x hx hxw h
    rw [hx]
    by_cases hΩx : x ∈ Ω
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => h ⟨h', hΩx⟩), zero_smul]
    rw [hxw hΩx, smul_zero]
  have hc : IsCompact (tsupport (χ i)) := (hχ i).2.1
  cases i using Fin.cases with
  | zero =>
    apply restrict_of_shift Ω hp _ _ hc hs (fun _ => 0) continuous_const rfl
    exact Eventually.of_forall fun _ x hx => by rw [zero_add]; exact hi hx.1
  | succ j =>
    obtain ⟨a, ha, hz, ht⟩ := chart_shift Ω e (C j) _ hc (hb j)
    exact restrict_of_shift Ω hp _ _ hc hs a ha hz ht

end JointAnalysis.AN11.ZeroExtension

namespace JointAnalysis.AN11

theorem zeroExtension_criterion : Expected.ZeroExtensionCriterion := by
  intro n 𝕜 _ Ω hΩ m _ p _ hp u
  constructor
  · intro hu
    exact ⟨sobolevZeroExtensionLI Ω m p ⟨u, hu⟩, rfl⟩
  rintro ⟨w, hw⟩
  have he : sobolevRestrict Ω w = u := by
    apply P102.U4.sobolevUnderlying_injective Ω m p
    change domainLpRestrict Ω (sobolevUnderlying w) = _
    rw [hw]
    exact domainLpRestrict_zeroExtension Ω (sobolevUnderlying u)
  have hz : ∀ᵐ x ∂volume, x ∉ Ω → sobolevUnderlying w x = 0 := by
    rw [hw]
    filter_upwards [lpZeroExtension_ae Ω p (sobolevUnderlying u)] with x hx h
    exact hx.trans (indicator_of_notMem h _)
  rw [← he]
  rcases hΩ with h | rfl
  · exact ZeroExtension.restrict_lipschitz Ω hp (P102.Fractional.geometryCoordinates n) h w hz
  · exact ZeroExtension.restrict_half hp w hz

end JointAnalysis.AN11
