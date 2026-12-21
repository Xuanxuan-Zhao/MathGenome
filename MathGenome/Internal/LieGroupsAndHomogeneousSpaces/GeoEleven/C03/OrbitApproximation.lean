import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitApproximation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.RealCoefficientKernels
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Manifold Topology

namespace GeoEleven.C03.OrbitApproximation

open Specs.GeoEleven.C03.OrbitApproximation
open AN06.Groups.Haar (compactHaar)

private theorem tube_lt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} {K : Set X} {L : Set Y}
    (hK : IsCompact K) (hL : IsCompact L) (hKS : K ⊆ S) (hLT : L ⊆ T)
    {F : X × Y → ℝ} (hF : ContinuousOn F (S ×ˢ T)) {r : ℝ}
    (h : ∀ z ∈ K ×ˢ L, F z < r) :
    ∃ U ∈ 𝓝ˢ[S] K, ∃ W ∈ 𝓝ˢ[T] L, ∀ z ∈ U ×ˢ W, F z < r := by
  obtain ⟨O, hO, heq⟩ := continuousOn_iff'.mp hF (Iio r) isOpen_Iio
  have hsub : K ×ˢ L ⊆ O := fun z hz =>
    (show z ∈ O ∩ (S ×ˢ T) by
      rw [← heq]
      exact ⟨h z hz, ⟨hKS hz.1, hLT hz.2⟩⟩).1
  obtain ⟨U, W, hU, hW, hKU, hLW, hUW⟩ := generalized_tube_lemma hK hL hO hsub
  refine ⟨U ∩ S, mem_nhdsSetWithin.mpr ⟨U, hU, hKU, subset_rfl⟩,
    W ∩ T, mem_nhdsSetWithin.mpr ⟨W, hW, hLW, subset_rfl⟩, ?_⟩
  intro z hz
  have hz' : z ∈ O ∩ (S ×ˢ T) := ⟨hUW ⟨hz.1.1, hz.2.1⟩, hz.1.2, hz.2.2⟩
  rw [← heq] at hz'
  exact hz'.1

private theorem uniformly_close {P X W : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [NormedAddCommGroup W] {K S : Set X} (hK : IsCompact K) (hKS : K ⊆ S)
    {F : P × X → W} (hF : ContinuousOn F (univ ×ˢ S)) (a : P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 a, ∀ x ∈ K, ‖F (p, x) - F (a, x)‖ < δ := by
  have hnorm : ContinuousOn (fun z : P × X => ‖F z - F (a, z.2)‖) (univ ×ˢ S) :=
    (hF.sub (hF.comp (continuous_const.prodMk continuous_snd).continuousOn
      (fun _ h => ⟨mem_univ _, h.2⟩))).norm
  obtain ⟨U, hU, W, hW, h⟩ := tube_lt (isCompact_singleton (x := a)) hK
    (subset_univ _) hKS hnorm (r := δ) (by rintro ⟨p, x⟩ ⟨rfl, hx⟩; simpa using hδ)
  have haU : U ∈ 𝓝 a := by simpa using hU
  filter_upwards [haU] with p hp x hx
  have hxW : x ∈ W := by
    obtain ⟨O, -, hKO, hOW⟩ := mem_nhdsSetWithin.mp hW
    exact hOW ⟨hKO hx, hKS hx⟩
  exact h (p,x) ⟨hp,hxW⟩

section Measures

variable {P V : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [IsProbabilityMeasure μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem normalized_bump [Measure.IsOpenPosMeasure μ] {U : Set P} (hU : IsOpen U)
    {a : P} (ha : a ∈ U) :
    ∃ q : C(P, ℝ), (∀ p, 0 ≤ q p) ∧ EqOn q 0 Uᶜ ∧ (∫ p, q p ∂μ) = 1 := by
  obtain ⟨b, hb0, hb1, hb⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl
      (isClosed_singleton (x := a)) (by simpa using ha)
  have hbne : b a ≠ 0 := by
    have he : b a = 1 := hb1 (mem_singleton a)
    simp [he]
  have hbi := b.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  let m : ℝ := ∫ p, b p ∂μ
  have hm : 0 < m := integral_pos_of_integrable_nonneg_nonzero b.continuous hbi
    (fun p => (hb p).1) hbne
  refine ⟨m⁻¹ • b, fun p => mul_nonneg (inv_nonneg.mpr hm.le) (hb p).1, ?_, ?_⟩
  · intro p hp
    have hzero : b p = 0 := hb0 hp
    simp [hzero]
  · change (∫ p, m⁻¹ • b p ∂μ) = 1
    rw [integral_smul, smul_eq_mul, ← show m = (∫ p, b p ∂μ) from rfl, inv_mul_cancel₀ hm.ne']

omit [T2Space P] in
private theorem weighted_close {p q : C(P, ℝ)} {f : P → V} (hf : Continuous f)
    {a : P} {U : Set P} {B δ η : ℝ}
    (hq : ∀ h, 0 ≤ q h) (hq0 : EqOn q 0 Uᶜ) (hq1 : (∫ h, q h ∂μ) = 1)
    (hbound : ∀ h, ‖f h‖ ≤ B)
    (hδ : ∀ h ∈ U, ‖f h - f a‖ ≤ δ) (hη : ‖p - q‖ ≤ η) :
    ‖(∫ h, p h • f h ∂μ) - f a‖ ≤ η * B + δ := by
  have hpI : Integrable (fun h => p h • f h) μ := (p.continuous.smul hf).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hqI : Integrable (fun h => q h • f h) μ := (q.continuous.smul hf).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hqC : Integrable (fun h => q h • f a) μ := (q.continuous.smul (continuous_const (y := f a))).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hpert : ‖(∫ h, p h • f h ∂μ) - (∫ h, q h • f h ∂μ)‖ ≤ η * B := by
    rw [← integral_sub hpI hqI]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ) (C := η * B)
      (Eventually.of_forall fun h => calc
        ‖p h • f h - q h • f h‖ = ‖(p h - q h) • f h‖ := by rw [sub_smul]
        _ ≤ η * B := by
          rw [norm_smul]
          have hpoint : ‖p h - q h‖ ≤ η := ((p - q).norm_coe_le_norm h).trans hη
          exact mul_le_mul hpoint (hbound h) (norm_nonneg _) (le_trans (norm_nonneg _) hpoint)))
  have hδq : Integrable (fun h => δ • q h) μ :=
    (q.continuous.integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)).smul δ
  have hbump : ‖(∫ h, q h • f h ∂μ) - f a‖ ≤ δ := by
    have he : (∫ h, q h • f a ∂μ) = f a := by rw [integral_smul_const, hq1, one_smul]
    rw [← he, ← integral_sub hqI hqC]
    calc
      _ ≤ ∫ h, δ • q h ∂μ := norm_integral_le_of_norm_le
        hδq (Eventually.of_forall fun h => by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq h), smul_eq_mul, mul_comm δ]
          by_cases hu : h ∈ U
          · exact mul_le_mul_of_nonneg_left (hδ h hu) (hq h)
          · have hz : q h = 0 := hq0 hu
            simp [hz])
      _ = δ := by rw [integral_smul, hq1, smul_eq_mul, mul_one]
  calc
    _ ≤ ‖(∫ h, p h • f h ∂μ) - (∫ h, q h • f h ∂μ)‖ +
        ‖(∫ h, q h • f h ∂μ) - f a‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ η * B + δ := add_le_add hpert hbump

end Measures


section Differentiation

variable {P E V : Type*} [TopologicalSpace P] [CompactSpace P]
  [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A common convex neighborhood makes the first-order remainder uniform over the
compact parameter space. This also applies to relative neighborhoods at the boundary. -/
private theorem hasFDerivWithinAt_average
    {s t : Set E} (ht : Convex ℝ t) (hst : s ⊆ t) {x : E} (hx : x ∈ s)
    (hs : s ∈ 𝓝[t] x)
    {F : P × E → V} {D : P × E → E →L[ℝ] V}
    (hF : ContinuousOn F (univ ×ˢ s)) (hD : ContinuousOn D (univ ×ˢ s))
    (hd : ∀ p y, y ∈ s → HasFDerivWithinAt (fun z => F (p, z)) (D (p,y)) s y)
    {a : P → ℝ} (ha : Continuous a) :
    HasFDerivWithinAt (fun y => ∫ p, a p • F (p,y) ∂μ)
      (∫ p, a p • D (p,x) ∂μ) s x := by
  let G := fun z : P × E => a z.1 • F z
  let B := fun z : P × E => a z.1 • D z
  have hG : ContinuousOn G (univ ×ˢ s) := (ha.comp continuous_fst).continuousOn.smul hF
  have hB : ContinuousOn B (univ ×ˢ s) := (ha.comp continuous_fst).continuousOn.smul hD
  change HasFDerivWithinAt (fun y => ∫ p, G (p,y) ∂μ) (∫ p, B (p,x) ∂μ) s x
  have hGo {y : E} (hy : y ∈ s) : Integrable (fun p => G (p,y)) μ :=
    (hG.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _, hy⟩)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hBo : Integrable (fun p => B (p,x)) μ :=
    (hB.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _, hx⟩)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hnorm : ContinuousOn (fun z : P × E => ‖B z - B (z.1,x)‖) (univ ×ˢ s) :=
    (hB.sub (hB.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun _ _ => ⟨mem_univ _, hx⟩))).norm
  obtain ⟨U, hU, W, hW, hcontrol⟩ :=
    tube_lt isCompact_univ (isCompact_singleton (x := x)) (subset_rfl)
      (singleton_subset_iff.mpr hx) hnorm (r := ε)
      (by rintro ⟨p, y⟩ ⟨hp, rfl⟩; simpa using hε)
  have hUall : univ ⊆ U := by simpa using hU
  have hxW : W ∈ 𝓝[s] x := by simpa using hW
  have hst' : 𝓝[s] x = 𝓝[t] x := le_antisymm (nhdsWithin_mono _ hst)
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hs))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem hs (hst' ▸ hxW) : s ∩ W ∈ 𝓝[t] x)
  let N := Metric.ball x r ∩ t
  have hN : N ⊆ s := fun y hy => (hrsub hy).1
  have hNx : x ∈ N := ⟨Metric.mem_ball_self hr, hst hx⟩
  have hconv : Convex ℝ N := (convex_ball _ _).inter ht
  have hNnhds : N ∈ 𝓝[s] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr))
      (mem_of_superset self_mem_nhdsWithin hst)
  filter_upwards [hNnhds] with y hy
  have hp (p : P) :
      ‖G (p,y) - G (p,x) - B (p,x) (y - x)‖ ≤ ε * ‖y - x‖ := by
    have hder (z : E) (hz : z ∈ N) :
        HasFDerivWithinAt (fun w => G (p,w) - B (p,x) w) (B (p,z) - B (p,x)) N z :=
      (((hd p z (hN hz)).const_smul (a p)).mono hN).sub
        ((B (p,x)).hasFDerivWithinAt)
    have hb (z : E) (hz : z ∈ N) : ‖B (p,z) - B (p,x)‖ ≤ ε :=
      (hcontrol (p,z) ⟨hUall (mem_univ _), (hrsub hz).2⟩).le
    have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hb hNx hy
    convert hmv using 1
    rw [map_sub]
    abel_nf
  change ‖(∫ p, G (p,y) ∂μ) - (∫ p, G (p,x) ∂μ) -
    (∫ p, B (p,x) ∂μ) (y - x)‖ ≤ ε * ‖y - x‖
  have hsub : Integrable (fun p => G (p,y) - G (p,x)) μ :=
    (hGo (hN hy)).sub (hGo hx)
  have happly : Integrable (fun p => B (p,x) (y - x)) μ :=
    (ContinuousLinearMap.apply ℝ V (y - x)).integrable_comp hBo
  rw [integral_apply hBo, ← integral_sub (hGo (hN hy)) (hGo hx), ← integral_sub hsub happly]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hp)

end Differentiation

section Coordinates

variable {P M A E H V : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace P] [ChartedSpace A P] [IsManifold 𝓘(ℝ, A) ∞ P]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

private theorem chart_partial_derivative {f : P × M → V}
    (hf : ContMDiff (𝓘(ℝ, A).prod I) 𝓘(ℝ, V) ∞ f) {c : OpenPartialHomeomorph M H}
    (hchart : c ∈ IsManifold.maximalAtlas I ∞ M) :
    let e := c.extend I
    let F := fun z : P × E => f (z.1, e.symm z.2)
    let D := fun z : P × E => fderivWithin ℝ (fun y => F (z.1,y)) e.target z.2
    ContinuousOn F (univ ×ˢ e.target) ∧ ContinuousOn D (univ ×ˢ e.target) ∧
    ∀ p y, y ∈ e.target → HasFDerivWithinAt (fun z => F (p,z)) (D (p,y)) e.target y := by
  dsimp only
  let e := c.extend I
  let F := fun z : P × E => f (z.1, e.symm z.2)
  let D := fun z : P × E => fderivWithin ℝ (fun y => F (z.1,y)) e.target z.2
  change ContinuousOn F (univ ×ˢ e.target) ∧ ContinuousOn D (univ ×ˢ e.target) ∧ _
  have hdiff : UniqueDiffOn ℝ e.target := by
    rw [OpenPartialHomeomorph.extend_target]
    exact I.uniqueDiffOn_preimage c.open_target
  have hsymm : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target := by
    rw [OpenPartialHomeomorph.extend_target']
    exact contMDiffOn_extend_symm hchart
  have local_deriv (p : P) :
      ContinuousOn D ((extChartAt 𝓘(ℝ, A) p).source ×ˢ e.target) ∧
      ∀ q ∈ (extChartAt 𝓘(ℝ, A) p).source, ∀ y ∈ e.target,
        HasFDerivWithinAt (fun z => F (q,z)) (D (q,y)) e.target y := by
    let d := extChartAt 𝓘(ℝ, A) p
    let g := fun z : A × E => f (d.symm z.1, e.symm z.2)
    let T := d.target ×ˢ e.target
    let inc := ContinuousLinearMap.inr ℝ A E
    have hg : ContDiffOn ℝ ∞ g T := by
      have h := hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm p).prodMap
        hsymm)
      simp_rw +instances [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h.contDiffOn
    have hT : UniqueDiffOn ℝ T := (uniqueDiffOn_extChartAt_target p).prod hdiff
    have hder (q : P) (hq : q ∈ d.source) (y : E) (hy : y ∈ e.target) :
        HasFDerivWithinAt (fun z => F (q,z))
          ((fderivWithin ℝ g T (d q,y)).comp inc) e.target y := by
      have hinc : HasFDerivWithinAt (fun z : E => (d q,z)) inc e.target y := by
        simpa [inc, ContinuousLinearMap.inr] using
          (hasFDerivWithinAt_const (𝕜 := ℝ) (d q) y e.target).prodMk
            (hasFDerivWithinAt_id y e.target)
      have hg' := (hg.differentiableOn (by simp) (d q,y) ⟨d.map_source hq,hy⟩).hasFDerivWithinAt
      simpa only [Function.comp_def, g, d.left_inv hq, F] using
        hg'.comp y hinc (fun z hz => ⟨d.map_source hq,hz⟩)
    have hEq : EqOn (fun z : P × E => (fderivWithin ℝ g T (d z.1,z.2)).comp inc)
        D (d.source ×ˢ e.target) :=
      fun z hz => ((hder z.1 hz.1 z.2 hz.2).fderivWithin (hdiff z.2 hz.2)).symm
    constructor
    · apply ContinuousOn.congr _ (fun z hz => (hEq hz).symm)
      exact ((hg.continuousOn_fderivWithin hT (by simp)).comp
        (((continuousOn_extChartAt (I := 𝓘(ℝ,A)) p).comp continuous_fst.continuousOn
          (fun _ hz => hz.1)).prodMk continuous_snd.continuousOn)
        (fun _ hz => ⟨d.map_source hz.1,hz.2⟩)).clm_comp continuousOn_const
    · intro q hq y hy
      exact hEq (show (q,y) ∈ d.source ×ˢ e.target from ⟨hq,hy⟩) ▸ hder q hq y hy
  refine ⟨hf.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk
    (c.continuousOn_extend_symm.comp continuous_snd.continuousOn (fun _ hz => hz.2))),
    ?_, fun p y hy => (local_deriv p).2 p (mem_extChartAt_source p) y hy⟩
  intro z hz
  exact ((local_deriv z.1).1 z ⟨mem_extChartAt_source z.1,hz.2⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem
      (mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℝ,A)) z.1).mem_nhds (mem_extChartAt_source z.1))))
      (mem_of_superset self_mem_nhdsWithin fun _ h => h.2))

end Coordinates


theorem orbitApproximation : orbitApproximationType := by
  intro A E H G M V
    _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _
    I _ _ i hi n chart K hchart hK hKT ε hε
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let F : G × M → V := fun z => i (z.1⁻¹ • z.2)
  have hF : ContMDiff (𝓘(ℝ,A).prod I) 𝓘(ℝ,V) ∞ F := by
    exact hi.comp ((contMDiff_smul (I := 𝓘(ℝ,A)) (I' := I)).comp
      ((LieGroup.contMDiff_inv (I := 𝓘(ℝ,A)) (n := ∞)).comp contMDiff_fst |>.prodMk contMDiff_snd))
  let μ := compactHaar G
  let : IsProbabilityMeasure μ := AN06.Groups.Haar.compactHaar_probability G
  let : μ.IsHaarMeasure := AN06.Groups.Haar.compactHaar_isHaarMeasure G
  let e (k : Fin n) := (chart k).extend I
  let Fk := fun k (z : G × E) => F (z.1,(e k).symm z.2)
  let D := fun k (z : G × E) => fderivWithin ℝ (fun y => Fk k (z.1,y)) (e k).target z.2
  have hcharts (k : Fin n) := chart_partial_derivative hF (hchart k)
  have hDc (k : Fin n) : ContinuousOn (D k) (univ ×ˢ (e k).target) := (hcharts k).2.1
  obtain ⟨b, hb⟩ := (isCompact_univ (X := G × M)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have bounds (k : Fin n) : ∃ c : ℝ, ∀ z ∈ (univ : Set G) ×ˢ K k, ‖D k z‖ ≤ c :=
    (isCompact_univ.prod (hK k)).exists_bound_of_continuousOn
      ((hDc k).mono (prod_mono_right (hKT k)))
  choose c hc using bounds
  let B : ℝ := max 1 b + ∑ k, max 0 (c k)
  have hfB : ∀ h x, ‖F (h,x)‖ ≤ B := fun h x =>
    (hb (h,x) (mem_univ _)).trans ((le_max_right 1 b).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => le_max_left 0 (c k))))
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one ((le_max_left 1 b).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => le_max_left 0 (c k))))
  have hdB (k : Fin n) (y : E) (hy : y ∈ K k) (h : G) : ‖D k (h,y)‖ ≤ B := by
    refine (hc k (h,y) ⟨mem_univ _,hy⟩).trans ((le_max_right 0 (c k)).trans ?_)
    exact (Finset.single_le_sum (f := fun l => max 0 (c l))
      (fun l _ => le_max_left 0 (c l)) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left (zero_le_one.trans (le_max_left 1 b)))
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcloseF : ∀ᶠ h : G in 𝓝 1, ∀ x : M, ‖F (h,x) - F (1,x)‖ < δ := by
    simpa using uniformly_close isCompact_univ (subset_rfl : (univ : Set M) ⊆ univ)
      hF.continuous.continuousOn (1 : G) hδ
  have hcloseD : ∀ᶠ h : G in 𝓝 1, ∀ k y, y ∈ K k → ‖D k (h,y) - D k (1,y)‖ < δ :=
    Filter.eventually_all.mpr fun k => uniformly_close (hK k) (hKT k) (hDc k) (1 : G) hδ
  obtain ⟨U, hUsub, hU, h1U⟩ := mem_nhds_iff.mp (hcloseF.and hcloseD)
  obtain ⟨q, hq, hq0, hq1⟩ := normalized_bump μ hU h1U
  obtain ⟨p, hp, hpq⟩ := GeoEleven.C03.RealCoefficientKernels.uniformApproximation q
    (δ / B) (div_pos hδ hB)
  have hsmall : δ / B * B + δ < ε := by
    rw [div_mul_cancel₀ _ hB.ne']
    dsimp [δ]
    linarith
  refine ⟨p, hp, ?_, ?_⟩
  · intro x
    have hfx : Continuous (fun h : G => F (h,x)) :=
      hF.continuous.comp (continuous_id.prodMk continuous_const)
    have ha := weighted_close μ hfx hq hq0 hq1 (fun h => hfB h x)
      (fun h hh => ((hUsub hh).1 x).le) hpq.le
    have hf1 : F (1,x) = i x := by simp [F]
    rw [hf1] at ha
    exact ha.trans_lt hsmall
  · intro k y hy
    have hyT := hKT k hy
    have hsubset : (e k).target ⊆ range I := by
      rw [OpenPartialHomeomorph.extend_target]
      exact inter_subset_right
    have htube : (e k).target ∈ 𝓝[range I] y := by
      have hz : (e k).symm y ∈ (chart k).source := by
        rw [← OpenPartialHomeomorph.extend_source (I := I)]
        exact (e k).map_target hyT
      have hh := (chart k).extend_target_mem_nhdsWithin (I := I) hz
      change (e k).target ∈ 𝓝[range I] (e k) ((e k).symm y) at hh
      rwa [(e k).right_inv hyT] at hh
    have havg := hasFDerivWithinAt_average μ I.convex_range hsubset hyT htube
      (hcharts k).1 (hDc k) (hcharts k).2.2 p.continuous
    refine ⟨havg.differentiableWithinAt, ?_⟩
    have hdiff : UniqueDiffOn ℝ (e k).target := by
      rw [OpenPartialHomeomorph.extend_target]
      exact I.uniqueDiffOn_preimage (chart k).open_target
    have hdeq := havg.fderivWithin (hdiff y hyT)
    change ‖fderivWithin ℝ (fun z => ∫ h, p h • Fk k (h,z) ∂μ) (e k).target y -
      fderivWithin ℝ (i ∘ (e k).symm) (e k).target y‖ < ε
    rw [hdeq]
    have hin : D k (1,y) = fderivWithin ℝ (i ∘ (e k).symm) (e k).target y := by
      simp [D, Fk, F, Function.comp_def]
    rw [← hin]
    have hdy : Continuous (fun h : G => D k (h,y)) :=
      (hDc k).comp_continuous (continuous_id.prodMk continuous_const)
        (fun _ => ⟨mem_univ _,hyT⟩)
    exact (weighted_close μ hdy hq hq0 hq1 (hdB k y hy)
      (fun h hh => ((hUsub hh).2 k y hy).le) hpq.le).trans_lt hsmall

end GeoEleven.C03.OrbitApproximation
