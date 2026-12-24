import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRayRelation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPrefix
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation

open Set Filter Metric
open scoped Topology

noncomputable section

namespace YeChenII

open HiRayRelationSpec HiRescaledSpec HiRadialDataSpec DiskSpec LimitSpec RatdefsSpec

open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
open private inverse_holomorphic injOn_of_derivative_close
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private full_prefix_limit terminalChart_injective terminalChart_holomorphic
  rescaled_prefix_link prefix_holomorphic sourceChart_holomorphic iterate_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
open private identity_of_germ holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private holomorphic_ultralimit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPrefix

private theorem radialScale_pos (m : ℕ) : 0 < radialScale m :=
  pow_pos (by norm_num : 0 < (2 : ℝ)⁻¹) _

private theorem radialScale_le_one (m : ℕ) : radialScale m ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem radialCoordinate_mem {θ t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    radialCoordinate θ t ∈ unitDisk := by
  apply mem_ball_zero_iff.mpr
  rw [radialCoordinate, norm_mul, Complex.norm_exp, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2

private theorem radialBase_ball (θ : ℝ) (m : ℕ) :
    ball (radialBase θ m) (radialScale m) ⊆ unitDisk := by
  have hn : ‖radialBase θ m‖ = 1 - radialScale m := by
    rw [radialBase, radialCoordinate, norm_mul, Complex.norm_exp, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (radialScale_le_one m))]
  intro z hz
  apply mem_ball_zero_iff.mpr
  have h₁ := mem_ball.mp hz
  rw [dist_eq_norm] at h₁
  have h₂ := norm_add_le (z - radialBase θ m) (radialBase θ m)
  rw [sub_add_cancel, hn] at h₂
  linarith

private theorem restrict_univalent {V U : Set ℂ} {g : ℂ → ℂ}
    (hg : UnivalentOn U g) (hV : IsOpen V) (hVU : V ⊆ U) :
    UnivalentOn V g :=
  ⟨⟨hV, fun z hz => hg.1.2 z (hVU hz)⟩, hg.2.mono hVU⟩

private theorem deriv_ne_of_univalent {V : Set ℂ} {g : ℂ → ℂ}
    (hg : UnivalentOn V g) {z : ℂ} (hz : z ∈ V) : deriv g z ≠ 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hg.1.1 z hz
  exact univalent_deriv_ne hr (restrict_univalent hg isOpen_ball hsub) (mem_ball_self hr)

private theorem parametrization_maps {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (data : RadialData h) :
    MapsTo data.parametrization unitDisk data.domain := by
  intro z hz
  rw [← data.parametrization_image]
  exact mem_image_of_mem _ hz

private theorem target_univalent {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (data : RadialData h) :
    UnivalentOn unitDisk data.targetMap :=
  ⟨⟨data.parametrization_univalent.1.1, fun z hz =>
    (data.limit_univalent.1.2 _ (parametrization_maps data hz)).comp z
      (data.parametrization_univalent.1.2 z hz)⟩,
    data.limit_univalent.2.comp data.parametrization_univalent.2 (parametrization_maps data)⟩

private theorem inverse_on_image {V : Set ℂ} {g : ℂ → ℂ} (hg : UnivalentOn V g) :
    HolomorphicOn (g '' V) (chartInverse V g) :=
  inverse_holomorphic (M := .plane) (N := .plane) hg.1 hg.2

private theorem eventual_ball_univalent {g : ℂ → ℂ} {p : ℂ}
    (hg : AnalyticAt ℂ g p) (hp : deriv g p ≠ 0) :
    ∃ s > 0, UnivalentOn (ball p s) g := by
  have hd : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ g z :=
    hg.eventually_analyticAt.mono fun _ hz => hz.differentiableAt
  have hc : ContinuousAt (fun z => ‖deriv g z - deriv g p‖) p :=
    (hg.deriv.continuousAt.sub continuousAt_const).norm
  have hb := hc.eventually_lt continuousAt_const (show
      ‖deriv g p - deriv g p‖ < ‖deriv g p‖ / 2 by
    simpa using half_pos (norm_pos_iff.mpr hp))
  obtain ⟨s, hs, hv⟩ := nhds_basis_ball.mem_iff.mp (hd.and hb)
  exact ⟨s, hs, ⟨isOpen_ball, fun z hz => (hv hz).1⟩,
    injOn_of_derivative_close (convex_ball p s) hp (fun z hz => (hv hz).1)
      (fun z hz => (hv hz).2.le)⟩



private theorem analytic_of_holomorphic {V : Set ℂ} {g : ℂ → ℂ}
    (hg : HolomorphicOn V g) : AnalyticOnNhd ℂ g V :=
  DifferentiableOn.analyticOnNhd (fun z hz => (hg.2 z hz).differentiableWithinAt) hg.1

set_option maxHeartbeats 800000 in
theorem rayPrefixRelation : rayPrefixRelation_type := by
  obtain ⟨P, hP, hdist⟩ := koebeTwoPoint (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Q, hQ, hquot⟩ := koebeHalfDiskQuotients
  let M := P * (1 + Q * P)
  let A := 1 + P + P ^ 2 + M + (P * M + Q * P)
  have hPpos : 0 < P := by linarith
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hApos : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hApos, fun c hc => ⟨min c (1 / (2 * A)), by positivity, ?_⟩⟩
  intro d f u h hh data θ m ε J₀ H j hε hsmall hj hH
  dsimp only
  let ζ := radialBase θ m
  let δ := radialScale m
  let G := data.targetMap
  let v := data.parametrization
  let W := G ζ
  let p := v ζ
  intro himage hJ hdisp hder hHeq
  change H =ᶠ[𝓝 p] (J₀ ∘ h.F) at hHeq
  have hδ := radialScale_pos m
  have hζ : ζ ∈ ball ζ δ := mem_ball_self hδ
  have hζU := radialBase_ball θ m hζ
  have hp := parametrization_maps data hζU
  have hG := restrict_univalent (target_univalent data) isOpen_ball (radialBase_ball θ m)
  have hv := restrict_univalent data.parametrization_univalent isOpen_ball (radialBase_ball θ m)
  have hG' := hG.1.2 ζ hζ
  have hv' := hv.1.2 ζ hζ
  have hGn := deriv_ne_of_univalent hG hζ
  have hvn := deriv_ne_of_univalent hv hζ
  have hdₘ : 0 < δ * ‖deriv G ζ‖ := mul_pos hδ (norm_pos_iff.mpr hGn)
  let U := ball ζ (δ / 4)
  let I := chartInverse U G
  let T₀ := I ∘ J₀ ∘ G
  have hUs : U ⊆ ball ζ δ := ball_subset_ball (by linarith)
  have hI := inverse_on_image (restrict_univalent hG isOpen_ball hUs)
  have hJI : J₀ W ∈ G '' U := himage (mem_ball.mpr (by
    rw [dist_eq_norm]
    exact hdisp.trans_lt (mul_lt_mul_of_pos_right
      (hsmall.trans_le (min_le_left _ _)) hdₘ)))
  have hTz : T₀ ζ ∈ U := by
    obtain ⟨w, hw, he⟩ := hJI
    change I (J₀ W) ∈ U
    have hiw : I (G w) = w := (hG.2.mono hUs).leftInvOn_invFunOn hw
    rw [← he, hiw]
    exact hw
  have hTd : DifferentiableAt ℂ T₀ ζ :=
    (hI.2 _ hJI).comp ζ (hJ.differentiableAt.comp ζ hG')
  have hIeq : (G ∘ T₀) =ᶠ[𝓝 ζ] (J₀ ∘ G) := by
    filter_upwards [(hJ.continuousAt.comp hG'.continuousAt) (hI.1.mem_nhds hJI)] with z hz
    obtain ⟨w, hw, he⟩ := hz
    exact Function.invFunOn_eq ⟨w, hw, he⟩
  have hHz : (H ∘ v) =ᶠ[𝓝 ζ] (G ∘ T₀) :=
    (hHeq.comp_tendsto hv'.continuousAt).trans hIeq.symm
  have hζc : ζ ∈ closedBall ζ (δ / 2) := mem_closedBall_self (by positivity)
  have hTclose : T₀ ζ ∈ closedBall ζ (δ / 2) :=
    ball_subset_closedBall (ball_subset_ball (by linarith) hTz)
  have hTfull := hUs hTz
  have hG'T := hG.1.2 _ hTfull
  have hv'T := hv.1.2 _ hTfull
  have hGD := hdist G ζ δ hδ hG (T₀ ζ) (by simpa only [div_eq_inv_mul, one_div, mul_one] using hTclose)
    ζ (by simpa only [div_eq_inv_mul, one_div, mul_one] using hζc)
  have hvD := hdist v ζ δ hδ hv (T₀ ζ) (by simpa only [div_eq_inv_mul, one_div, mul_one] using hTclose)
    ζ (by simpa only [div_eq_inv_mul, one_div, mul_one] using hζc)
  have hGQ := (hquot G ζ δ hδ hG _ hTclose ζ hζc).1
  have hvQ := (hquot v ζ δ hδ hv _ hTclose ζ hζc).1
  have hTdisp : ‖T₀ ζ - ζ‖ ≤ P * ε * δ := by
    have hb : ‖deriv G ζ‖ * ‖T₀ ζ - ζ‖ / P ≤ ε * (δ * ‖deriv G ζ‖) := by
      have hWJ : G (T₀ ζ) = J₀ W := hIeq.self_of_nhds
      exact hGD.2.2.1.trans (by rw [hWJ]; exact hdisp)
    have hb' := (div_le_iff₀ hPpos).mp hb
    apply (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr hGn)).mp
    calc
      ‖deriv G ζ‖ * ‖T₀ ζ - ζ‖ ≤ ε * (δ * ‖deriv G ζ‖) * P := hb'
      _ = ‖deriv G ζ‖ * (P * ε * δ) := by ring
  have hscaled : ‖T₀ ζ - ζ‖ / δ ≤ P * ε := (div_le_iff₀ hδ).mpr hTdisp
  have hGQ' := hGQ.trans (mul_le_mul_of_nonneg_left hscaled hQ.le)
  have hvQ' := hvQ.trans (mul_le_mul_of_nonneg_left hscaled hQ.le)
  have hTchain : deriv G (T₀ ζ) * deriv T₀ ζ = deriv J₀ W * deriv G ζ :=
    ((hG'T.hasDerivAt.comp ζ hTd.hasDerivAt).congr_of_eventuallyEq hIeq.symm).unique
      (hJ.differentiableAt.hasDerivAt.comp ζ hG'.hasDerivAt)
  let q := deriv G (T₀ ζ) / deriv G ζ
  have hq : q * deriv T₀ ζ = deriv J₀ W := by
    dsimp [q]
    apply (mul_left_inj' hGn).mp
    calc
      deriv G (T₀ ζ) / deriv G ζ * deriv T₀ ζ * deriv G ζ =
          deriv G (T₀ ζ) * deriv T₀ ζ := by
            field_simp [show deriv G ζ ≠ 0 from hGn]
      _ = deriv J₀ W * deriv G ζ := hTchain
  have hqlo : 1 / P ≤ ‖q‖ := by
    rw [show ‖q‖ = ‖deriv G (T₀ ζ)‖ / ‖deriv G ζ‖ by exact norm_div _ _]
    exact (le_div_iff₀ (norm_pos_iff.mpr hGn)).mpr (by
      simpa [div_eq_mul_inv, mul_comm] using hGD.1)
  have hTder : ‖deriv T₀ ζ - 1‖ ≤ M * ε := by
    have hb : ‖q‖ * ‖deriv T₀ ζ - 1‖ ≤ (1 + Q * P) * ε := by
      rw [← norm_mul, mul_sub, mul_one, hq]
      calc
        ‖deriv J₀ W - q‖ ≤ ‖deriv J₀ W - 1‖ + ‖q - 1‖ := by
          convert norm_sub_le (deriv J₀ W - 1) (q - 1) using 2
          ring
        _ ≤ (1 + Q * P) * ε := by
          calc
            _ ≤ ε + Q * (P * ε) := add_le_add hder hGQ'
            _ = _ := by ring
    have hb' := (mul_le_mul_of_nonneg_right hqlo (norm_nonneg _)).trans hb
    rw [one_div, inv_mul_eq_div] at hb'
    calc
      _ ≤ (1 + Q * P) * ε * P := (div_le_iff₀ hPpos).mp hb'
      _ = M * ε := by dsimp [M]; ring
  let T := chartInverse data.domain h.F ∘ J₀ ∘ h.F
  have hFInv := inverse_on_image data.limit_univalent
  have hJFin : J₀ W ∈ h.F '' data.domain := by
    obtain ⟨w, hw, he⟩ := hJI
    exact ⟨v w, parametrization_maps data (radialBase_ball θ m (hUs hw)), he⟩
  have hTv : T p = v (T₀ ζ) := by
    have he : G (T₀ ζ) = J₀ W := hIeq.self_of_nhds
    change chartInverse data.domain h.F (J₀ W) = _
    rw [← he]
    exact data.limit_univalent.2.leftInvOn_invFunOn
      (parametrization_maps data (radialBase_ball θ m hTfull))
  have hFp := data.limit_univalent.1.2 p hp
  have hTd' : DifferentiableAt ℂ T p :=
    (hFInv.2 _ hJFin).comp p (hJ.differentiableAt.comp p hFp)
  have hvconj : (T ∘ v) =ᶠ[𝓝 ζ] (v ∘ T₀) := by
    filter_upwards [hIeq, hTd.continuousAt (isOpen_ball.mem_nhds hTz)] with z he hz
    change chartInverse data.domain h.F (J₀ (G z)) = _
    change G (T₀ z) = J₀ (G z) at he
    rw [← he]
    exact data.limit_univalent.2.leftInvOn_invFunOn
      (parametrization_maps data (radialBase_ball θ m (hUs hz)))
  have hTchain' : deriv T p * deriv v ζ = deriv v (T₀ ζ) * deriv T₀ ζ :=
    ((hTd'.hasDerivAt.comp ζ hv'.hasDerivAt).congr_of_eventuallyEq hvconj.symm).unique
      (hv'T.hasDerivAt.comp ζ hTd.hasDerivAt)
  let qv := deriv v (T₀ ζ) / deriv v ζ
  have hqv : deriv T p = qv * deriv T₀ ζ := by
    dsimp [qv]
    apply (mul_left_inj' hvn).mp
    calc
      _ = deriv v (T₀ ζ) * deriv T₀ ζ := hTchain'
      _ = _ := by
        change _ = deriv v (T₀ ζ) / deriv v ζ * deriv T₀ ζ * deriv v ζ
        field_simp [show deriv v ζ ≠ 0 from hvn]
  have hqvhi : ‖qv‖ ≤ P := by
    rw [show ‖qv‖ = ‖deriv v (T₀ ζ)‖ / ‖deriv v ζ‖ by exact norm_div _ _]
    exact (div_le_iff₀ (norm_pos_iff.mpr hvn)).mpr hvD.2.1
  have hTD : ‖deriv T p - 1‖ ≤ A * ε := by
    rw [hqv, show qv * deriv T₀ ζ - 1 = qv * (deriv T₀ ζ - 1) + (qv - 1) by ring]
    calc
      _ ≤ ‖qv‖ * ‖deriv T₀ ζ - 1‖ + ‖qv - 1‖ := by simpa [norm_mul] using norm_add_le (qv * (deriv T₀ ζ - 1)) (qv - 1)
      _ ≤ P * (M * ε) + Q * (P * ε) :=
        add_le_add (mul_le_mul hqvhi hTder (norm_nonneg _) hPpos.le) hvQ'
      _ ≤ A * ε := by
        rw [show P * (M * ε) + Q * (P * ε) = (P * M + Q * P) * ε by ring]
        apply mul_le_mul_of_nonneg_right _ hε
        dsimp [A]
        nlinarith
  have hTDne : deriv T p ≠ 0 := by
    have hs := (lt_div_iff₀ (show 0 < 2 * A by positivity)).mp
      (hsmall.trans_le (min_le_right c (1 / (2 * A))))
    intro he
    rw [he, zero_sub, norm_neg, norm_one] at hTD
    nlinarith
  have hTa : AnalyticAt ℂ T p := by
    have hJp : AnalyticAt ℂ J₀ (h.F p) := hJ
    have hi : AnalyticAt ℂ (J₀ ∘ h.F) p :=
      hJp.comp (analytic_of_holomorphic data.limit_univalent.1 p hp)
    exact (analytic_of_holomorphic hFInv (J₀ W) hJFin).comp (f := J₀ ∘ h.F) hi
  obtain ⟨r₀, hr₀, hTun⟩ := eventual_ball_univalent hTa hTDne
  have hTpo : T p ∈ data.domain := hTv ▸
    parametrization_maps data (radialBase_ball θ m hTfull)
  have hEq : H =ᶠ[𝓝 p] (h.F ∘ T) := by
    have hJp : ContinuousAt J₀ (h.F p) := hJ.continuousAt
    filter_upwards [hHeq, (hJp.comp hFp.continuousAt)
      (hFInv.1.mem_nhds hJFin)] with z he hz
    change H z = h.F (chartInverse data.domain h.F (J₀ (h.F z)))
    obtain ⟨w, hw, hwz⟩ := hz
    exact he.trans (Function.invFunOn_eq ⟨w, hw, hwz⟩).symm
  have hevent : ∀ᶠ z in 𝓝 p, z ∈ ball p r₀ ∧ z ∈ data.domain ∧
      T z ∈ data.domain ∧ H z = (h.F ∘ T) z :=
    (show ∀ᶠ z in 𝓝 p, z ∈ ball p r₀ from ball_mem_nhds p hr₀).and
      ((show ∀ᶠ z in 𝓝 p, z ∈ data.domain from data.limit_univalent.1.1.mem_nhds hp).and
        ((show ∀ᶠ z in 𝓝 p, T z ∈ data.domain from
          hTd'.continuousAt (data.limit_univalent.1.1.mem_nhds hTpo)).and hEq))
  obtain ⟨r, hr, hV⟩ := nhds_basis_ball.mem_iff.mp hevent
  have hsub : ball p r ⊆ data.domain := fun _ hz => (hV hz).2.1
  have hmap : MapsTo T (ball p r) data.domain := fun _ hz => (hV hz).2.2.1
  have hrel : IsRescaledLocalRelation j (ball p r) T :=
    ⟨⟨p, r, hr, rfl⟩, hsub.trans data.subset_kernel,
      restrict_univalent hTun isOpen_ball (fun _ hz => (hV hz).1),
      fun z hz => ⟨data.subset_kernel (hmap hz),
        deriv_ne_of_univalent data.limit_univalent (hmap hz)⟩,
      H, hH, fun _ hz => (hV hz).2.2.2⟩
  obtain ⟨a, b, ha, hab⟩ := rescaledLocalRelation_affine hh hrel
  have hader : deriv T p = (a : ℂ) := by
    have he := (show ∀ᶠ z in 𝓝 p, z ∈ ball p r from ball_mem_nhds p hr).mono (fun _ hz => hab hz)
    have hd := ((hasDerivAt_id p).const_mul (a : ℂ)).add_const b
    exact hTd'.hasDerivAt.unique (by simpa using hd.congr_of_eventuallyEq he)
  obtain ⟨s, hs, hes⟩ := nhds_basis_ball.mem_iff.mp
    ((show ∀ᶠ z in 𝓝 ζ, T₀ z ∈ U from
      hTd.continuousAt (isOpen_ball.mem_nhds hTz)).and (hIeq.and hHz))
  refine ⟨T₀, T, s, r, hs, hr, fun _ hz => (hes hz).1,
    fun _ hz => (hes hz).2.1, fun _ hz => (hes hz).2.2, ?_, ?_,
    hrel, hsub, hmap, hvconj, a, b, ha, hab, ?_, ?_⟩
  · apply hTdisp.trans
    apply mul_le_mul_of_nonneg_right _ hδ.le
    apply mul_le_mul_of_nonneg_right _ hε
    dsimp [A]
    nlinarith
  · apply hTder.trans
    apply mul_le_mul_of_nonneg_right _ hε
    dsimp [A]
    nlinarith
  · rw [hader, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hTD
    exact hTD
  · rw [hTv]
    refine hvD.2.2.2.trans ?_
    calc
      _ ≤ P * ‖deriv v ζ‖ * (P * ε * δ) := by gcongr
      _ = P ^ 2 * ε * δ * ‖deriv v ζ‖ := by ring
      _ ≤ A * ε * δ * ‖deriv v ζ‖ := by
        gcongr
        dsimp [A]
        nlinarith


private theorem physical_prefix_holo {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (n j : ℕ) :
    GermSpec.Holomorphic (M := .plane) (N := .sphere) univ (h.physicalPrefix j n) :=
  Germs.holomorphic_comp (sourceChart_holomorphic n) (iterate_holomorphic f _)
    (mapsTo_univ _ _)

private theorem continue_chart_return {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {n j : ℕ} {Z : ℂ} {R D E : ℝ} {J : ℂ → ℂ}
    (hR : 0 < R) (hA : Function.Injective (h.terminalChart n))
    (hj : j ≤ (h.levels.history n).length)
    (hb : IsChartReturn (h := h) n j Z R D E J)
    {K : Set ℂ} (hK : IsPreconnected K) (hZ : Z ∈ K)
    (hKD : K ⊆ h.prefixDomain 0 n)
    (hKV : MapsTo (h.prefix 0 n) K (ball (h.prefix 0 n Z) R)) :
    K ⊆ h.prefixDomain j n ∧ EqOn (h.prefix j n) (J ∘ h.prefix 0 n) K := by
  rcases hb with ⟨-, hJ, hmark, hreturn, -⟩
  let A := h.terminalChart n
  let V := ball (h.prefix 0 n Z) R
  let P := h.physicalPrefix j n
  let F := h.prefix 0 n
  let U := h.prefixDomain 0 n ∩ F ⁻¹' V
  have hF : HolomorphicOn (h.prefixDomain 0 n) F := prefix_holomorphic 0 hA
  have hU : IsOpen U :=
    ContinuousOn.isOpen_inter_preimage (fun z hz => (hF.2 z hz).continuousAt.continuousWithinAt) hF.1 isOpen_ball
  have hKU : K ⊆ U := fun z hz => ⟨hKD hz, hKV hz⟩
  have hAf : GermSpec.Holomorphic (M := .plane) (N := .sphere) univ A :=
    terminalChart_holomorphic n
  have hInv : GermSpec.Holomorphic (M := .plane) (N := .sphere) V (A ∘ J) :=
    Germs.holomorphic_comp (M := .plane) (N := .plane) hJ.1 hAf (mapsTo_univ _ _)
  have hImg : IsOpen ((A ∘ J) '' V) :=
    ((Germs.holomorphic_iff _ _).mp
      (inverse_holomorphic hInv (hA.injOn.comp hJ.2 (mapsTo_univ _ _)))).1
  have hP := physical_prefix_holo (h := h) n j
  have hPc : ContinuousAt P Z := ((Germs.holomorphic_iff _ _).mp hP).2 Z trivial |>.1
  have hZI : P Z ∈ (A ∘ J) '' V := ⟨F Z, mem_ball_self hR, hmark⟩
  have hiter (z : ℂ) :
      ratIterate f j (P z) = h.physicalPrefix 0 n z := by
    change (f.val^[j]) ((f.val^[(h.levels.history n).length - j]) (h.sourceChart n z))
      = (f.val^[(h.levels.history n).length - 0]) (h.sourceChart n z)
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hj, Nat.sub_zero]
  have hgerm : P =ᶠ[𝓝 Z] ((A ∘ J) ∘ F) := by
    filter_upwards [hPc (hImg.mem_nhds hZI), hU.mem_nhds (hKU hZ)] with z hz hzU
    obtain ⟨w, hw, he⟩ := hz
    have hEq : A w = A (F z) :=
      (hreturn w hw).symm.trans ((congrArg (ratIterate f j) he).trans
        ((hiter z).trans (rescaled_prefix_link hzU.1).symm))
    exact he.symm.trans (congrArg (A ∘ J) (hA hEq))
  have hEq : EqOn P ((A ∘ J) ∘ F) K :=
    identity_of_germ (holomorphic_restrict hP hU (subset_univ _))
      (Germs.holomorphic_comp (N := .plane)
        (holomorphic_restrict (M := .plane) (N := .plane) hF hU inter_subset_left)
        hInv (fun _ hz => hz.2)) hK hKU hZ hgerm
  have hsub : K ⊆ h.prefixDomain j n := fun z hz => ⟨J (F z), (hEq hz).symm⟩
  exact ⟨hsub, fun z hz => hA ((rescaled_prefix_link (hsub hz)).trans (hEq hz))⟩

private theorem continuation_geometry {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (hh : HasRescaledHistory h)
    (data : RadialData h) (θ t : ℝ) (m : ℕ) (C c R : ℝ)
    (ht : t ∈ Ico (1 - radialScale m) 1) (hgood : GoodTail data.targetMap θ m C c)
    (hR : (2 * C + 1) * radialSize data.targetMap θ m < R)
    {Z : ℕ → ℂ} (hZ : Tendsto Z (freeFilter u) (𝓝 (data.sourcePoint θ t))) :
    let p := data.parametrization (radialBase θ m)
    let W := data.targetMap (radialBase θ m)
    let b := radialSize data.targetMap θ m
    ∃ s > 0,
      MapsTo h.F (ball p s) (ball W (b / 4)) ∧ ball p s ⊆ h.kernel ∧
      ∀ᶠ n in freeFilter u,
        ball W b ⊆ ball (h.prefix 0 n (Z n)) R ∧
        IsPreconnected (rayJoin data θ t m (Z n) ∪ ball p s) ∧
        Z n ∈ (rayJoin data θ t m (Z n) ∪ ball p s) ∧
        (rayJoin data θ t m (Z n) ∪ ball p s) ⊆ h.prefixDomain 0 n ∧
        MapsTo (h.prefix 0 n) (rayJoin data θ t m (Z n) ∪ ball p s)
          (ball (h.prefix 0 n (Z n)) R) := by
  dsimp only
  let δ := radialScale m
  let ζ := radialBase θ m
  let p := data.parametrization ζ
  let W := data.targetMap ζ
  let b := radialSize data.targetMap θ m
  let zt := data.sourcePoint θ t
  let L := data.sourcePoint θ '' Icc (1 - δ) t
  obtain ⟨hC, hc, htail, -⟩ := hgood
  have hδ := radialScale_pos m
  have hζ := radialBase_ball θ m (mem_ball_self hδ)
  have hb : 0 < b := mul_pos hδ (norm_pos_iff.mpr (deriv_ne_of_univalent (target_univalent data) hζ))
  have hF := hh.2.2.2.2.2.2.1.1
  have hLmap : MapsTo (radialCoordinate θ) (Icc (1 - δ) t) unitDisk := by
    intro a ha
    exact radialCoordinate_mem ⟨(sub_nonneg.mpr (radialScale_le_one m)).trans ha.1,
      ha.2.trans_lt ht.2⟩
  have hLcont : ContinuousOn (data.sourcePoint θ) (Icc (1 - δ) t) :=
    (data.parametrization_univalent.1.2 |> fun h =>
      (show ContinuousOn data.parametrization unitDisk from fun z hz =>
        (h z hz).continuousAt.continuousWithinAt)).comp
        ((Complex.continuous_ofReal.mul continuous_const).continuousOn) hLmap
  have hLc : IsCompact L := isCompact_Icc.image_of_continuousOn hLcont
  have hLpc : IsPreconnected L := isPreconnected_Icc.image _ hLcont
  have hztL : zt ∈ L := mem_image_of_mem _ ⟨ht.1, le_rfl⟩
  have hpL : p ∈ L := mem_image_of_mem _ ⟨le_rfl, ht.1⟩
  have hLB : L ⊆ h.kernel := by
    rintro _ ⟨a, ha, rfl⟩
    exact data.subset_kernel (parametrization_maps data (hLmap ha))
  have hzt : zt ∈ h.kernel := hLB hztL
  have hp : p ∈ h.kernel := hLB hpL
  have hzW : dist (h.F zt) W ≤ C * b := by
    rw [dist_eq_norm]
    exact htail t ht
  have hLdist : ∀ x ∈ L, dist (h.F x) (h.F zt) ≤ 2 * C * b := by
    rintro _ ⟨a, ha, rfl⟩
    have hl : dist (h.F (data.sourcePoint θ a)) W ≤ C * b := by
      rw [dist_eq_norm]
      exact htail a ⟨ha.1, ha.2.trans_lt ht.2⟩
    linarith [dist_triangle_right (h.F (data.sourcePoint θ a)) (h.F zt) W]
  let e := (R - (2 * C + 1) * b) / 8
  have he : 0 < e := by dsimp [e]; linarith
  let O := h.kernel ∩ h.F ⁻¹' ball (h.F zt) (2 * C * b + e)
  have hOo : IsOpen O :=
    ContinuousOn.isOpen_inter_preimage (fun x hx => (hF.2 x hx).continuousAt.continuousWithinAt) hF.1 isOpen_ball
  have hLO : L ⊆ O := fun x hx => ⟨hLB hx, mem_ball.mpr (by linarith [hLdist x hx])⟩
  let O' := O ∩ (h.kernel ∩ h.F ⁻¹' ball W (b / 4))
  have hO'o : IsOpen O' := hOo.inter
    (ContinuousOn.isOpen_inter_preimage (fun x hx => (hF.2 x hx).continuousAt.continuousWithinAt) hF.1 isOpen_ball)
  have hpO' : p ∈ O' := ⟨hLO hpL, hp, mem_ball_self (by positivity)⟩
  obtain ⟨s, hs, hps⟩ := nhds_basis_closedBall.mem_iff.mp (hO'o.mem_nhds hpO')
  obtain ⟨q, hq, hzq⟩ := nhds_basis_closedBall.mem_iff.mp (hOo.mem_nhds (hLO hztL))
  let K := (closedBall zt q ∪ L) ∪ closedBall p s
  have hKc : IsCompact K := ((isCompact_closedBall _ _).union hLc).union (isCompact_closedBall _ _)
  have hKO : K ⊆ O :=
    union_subset (union_subset hzq hLO) (fun _ hx => (hps hx).1)
  have hKB : K ⊆ h.kernel := fun _ hx => (hKO hx).1
  have hFs : MapsTo h.F (ball p s) (ball W (b / 4)) :=
    fun _ hx => (hps (ball_subset_closedBall hx)).2.2
  have hZq : ∀ᶠ n in freeFilter u, Z n ∈ closedBall zt q := hZ (closedBall_mem_nhds _ hq)
  have hFZ : ∀ᶠ n in freeFilter u, dist (h.F (Z n)) (h.F zt) < e :=
    ((hF.2 _ hzt).continuousAt.tendsto.comp hZ) (ball_mem_nhds _ he)
  have hconv := full_prefix_limit hh
  refine ⟨s, hs, hFs, fun _ hx => (hps (ball_subset_closedBall hx)).2.1, ?_⟩
  filter_upwards [hconv.1 K hKc hKB, hconv.2 K hKc hKB e he, hZq, hFZ] with n hn hne hZn hFe
  have hZK : Z n ∈ K := Or.inl (Or.inl hZn)
  have hcenter : dist (h.prefix 0 n (Z n)) (h.F zt) < 2 * e := by
    linarith [dist_triangle (h.prefix 0 n (Z n)) (h.F (Z n)) (h.F zt), hne _ hZK]
  let P := rayJoin data θ t m (Z n) ∪ ball p s
  have hPK : P ⊆ K := by
    apply union_subset _ (fun _ hx => Or.inr (ball_subset_closedBall hx))
    apply union_subset _ (fun _ hx => Or.inl (Or.inr hx))
    exact fun _ hx => Or.inl (Or.inl ((convex_closedBall zt q).segment_subset hZn
      (mem_closedBall_self hq.le) hx))
  have hPpc : IsPreconnected P := by
    apply IsPreconnected.union p (Or.inr hpL) (mem_ball_self hs) _
      (convex_ball p s).isPreconnected
    exact (convex_segment _ _).isPreconnected.union zt
      (right_mem_segment ℝ _ _) hztL hLpc
  refine ⟨?_, hPpc, Or.inl (Or.inl (left_mem_segment ℝ _ _)), hPK.trans hn, ?_⟩
  · intro w hw
    have hw' : dist w W < b := hw
    have hwt := dist_triangle w W (h.prefix 0 n (Z n))
    have hWt := dist_triangle W (h.F zt) (h.prefix 0 n (Z n))
    rw [dist_comm W (h.F zt), dist_comm (h.F zt) (h.prefix 0 n (Z n))] at hWt
    change dist w (h.prefix 0 n (Z n)) < R
    dsimp [e] at hcenter
    nlinarith
  · intro w hw
    have hwO := hKO (hPK hw)
    have hw' : dist (h.F w) (h.F zt) < 2 * C * b + e := hwO.2
    have hwt := dist_triangle (h.prefix 0 n w) (h.F w) (h.prefix 0 n (Z n))
    have hFt := dist_triangle (h.F w) (h.F zt) (h.prefix 0 n (Z n))
    rw [dist_comm (h.F zt) (h.prefix 0 n (Z n))] at hFt
    change dist (h.prefix 0 n w) (h.prefix 0 n (Z n)) < R
    have herr := hne w (hPK hw)
    dsimp [e] at *
    linarith

private theorem ray_patch_convergence {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (hh : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) :
    HiPatchesSpec.HasRescaledPatchConvergence h ∧
      (match h.terminal with
        | .positiveScale => True
        | .smallerScale _ _ _ s _ => ScaleIsLittleO (freeFilter u) s h.r) := by
  have hH : HasRescaledHistory h := hh.elim And.left And.left
  obtain ⟨_, _, _, hs⟩ := hH.2.2.1
  suffices ht : (∀ᶠ n in freeFilter u, match h.terminal with
      | .positiveScale => 0 < h.r n
      | .smallerScale _ _ _ s _ => 0 < s n) ∧
      (match h.terminal with
        | .positiveScale => True
        | .smallerScale _ _ _ s _ => ScaleIsLittleO (freeFilter u) s h.r) from
    ⟨⟨hH.2.2.2.1, hs.mp (ht.1.mono fun _ hn hp => ⟨hp.2, hn⟩), full_prefix_limit hH⟩, ht.2⟩
  rcases hh with hp | hm
  · rw [hp.2.1]
    obtain ⟨a, b, ht⟩ := hH.2.2.2.2.2.1
    exact ⟨ht.mono (fun _ hn => hn.2.2.2.1), trivial⟩
  · cases he : h.terminal with
    | positiveScale => exact (by simpa [he] using hm.2 : False).elim
    | smallerScale co ph y s k =>
      have hm' := hm.2
      rw [he] at hm'
      exact ⟨hm'.2.1.mono (fun _ hn => hn.2.2), hm'.2.2.1⟩

theorem rayPrefixContinuation : rayPrefixContinuation_type := by
  intro d f u h hh data θ t m C c R D E Z j J ht hgood hR hZ hJ
  have hH : HasRescaledHistory h := hh.elim And.left And.left
  obtain ⟨hPatch, hscale⟩ := ray_patch_convergence hh
  let ζ := radialBase θ m
  let p := data.parametrization ζ
  let W := data.targetMap ζ
  let b := radialSize data.targetMap θ m
  let V := ball W b
  let B := fun n => ball (h.prefix 0 n (Z n)) R
  let : (freeFilter u).NeBot := u.val.neBot
  have hb : 0 < b := mul_pos (radialScale_pos m) (norm_pos_iff.mpr
    (deriv_ne_of_univalent (target_univalent data) (radialBase_ball θ m
      (mem_ball_self (radialScale_pos m)))))
  have hRp : 0 < R :=
    (mul_pos (by linarith [hgood.1] : 0 < 2 * C + 1) hb).trans hR
  obtain ⟨s, hs, hFs, hsK, hgeo⟩ :=
    continuation_geometry hH data θ t m C c R ht hgood hR hZ
  have hcontinued : ∀ᶠ n in freeFilter u, V ⊆ B n ∧
      (rayJoin data θ t m (Z n) ∪ ball p s) ⊆ h.prefixDomain (j.val n) n ∧
      EqOn (h.prefix (j.val n) n) (J n ∘ h.prefix 0 n)
        (rayJoin data θ t m (Z n) ∪ ball p s) := by
    filter_upwards [hgeo, hJ, j.property, terminalChart_injective hH] with n hn hJn hjn hAn
    exact ⟨hn.1, continue_chart_return hRp hAn hjn hJn.2
      hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2⟩
  have hJD : EventuallyContainsCompacts (freeFilter u) B V :=
    fun K _ hK => hcontinued.mono fun _ hn => hK.trans hn.1
  have hJh : ∀ᶠ n in freeFilter u, HolomorphicOn (B n) (J n) :=
    hJ.mono (fun _ hn => hn.2.2.1.1)
  have hbounded : ∀ z ∈ V, ∃ r > 0, ∃ L ≥ 0,
      ∀ᶠ n in freeFilter u, ∀ w ∈ ball z r, ‖J n w‖ ≤ L := by
    intro z hz
    obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
    refine ⟨r, hr, |D| + ‖z‖ + r, by positivity, ?_⟩
    filter_upwards [hJ, hcontinued] with n hn hcn w hw
    have hbound := (hn.2.2.2.2.2 w (hcn.1 (hrv hw))).1
    have hw' := mem_ball.mp hw
    rw [dist_eq_norm] at hw'
    have ha := norm_add_le (J n w - w) w
    have hc := norm_add_le (w - z) z
    simp only [sub_add_cancel] at ha hc
    linarith [le_abs_self D]
  obtain ⟨J₀, hJconv⟩ := holomorphic_ultralimit isOpen_ball hJD hJh hbounded
  have hJ₀ : HolomorphicOn V J₀ := holomorphicLimit hJconv
  have hcov := hJconv.2.2
  have hW : W ∈ V := mem_ball_self hb
  have hJder := coordinateDerivativeConvergence hJconv () () 1
  have hJder' : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist B
      (fun n => deriv (J n)) V (deriv J₀) := by
    have he (g : ℂ → ℂ) : GermSpec.coordinateMap (M := .plane) (N := .plane) () () g = g := rfl
    simpa [CompactConvergenceSpec.coordinateDomain, GermSpec.chart, he, iteratedDeriv_one] using hJder
  have hpoint {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
      (hl : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist B F V G) :
      Tendsto (fun n => F n W) (freeFilter u) (𝓝 (G W)) :=
    Metric.tendsto_nhds.mpr fun ε hε =>
      (hl.2 {W} isCompact_singleton (singleton_subset_iff.mpr hW) ε hε).mono
        fun _ hn => hn W (mem_singleton W)
  have hval : ‖J₀ W - W‖ ≤ D :=
    le_of_tendsto ((hpoint hcov).sub_const W).norm (by
      filter_upwards [hJ, hcontinued] with n hn hcn
      exact (hn.2.2.2.2.2 W (hcn.1 hW)).1)
  have hder : ‖deriv J₀ W - 1‖ ≤ E :=
    le_of_tendsto ((hpoint hJder').sub_const 1).norm (by
      filter_upwards [hJ, hcontinued] with n hn hcn
      exact (hn.2.2.2.2.2 W (hcn.1 hW)).2)
  let L := J₀ ∘ h.F
  have hL : HolomorphicOn (ball p s) L :=
    ⟨isOpen_ball, fun x hx => (hJ₀.2 _ (ball_subset_ball (by linarith) (hFs hx))).comp x
      (hH.2.2.2.2.2.2.1.1.2 x (hsK hx))⟩
  have hLag : HasRescaledPrefixLimitOn (Quotient.mk _ j) (ball p s) L := by
    refine ⟨hL, j, rfl, ?_, ?_⟩
    · intro K hK hKs
      exact hcontinued.mono fun _ hn => hKs.trans (subset_union_right.trans hn.2.1)
    · intro K hK hKs ε hε
      let V' := closedBall W (b / 2)
      have hVs : V' ⊆ V := closedBall_subset_ball (by linarith)
      have huc := (isCompact_closedBall W (b / 2)).uniformContinuousOn_of_continuous
        (fun x hx => (hJ₀.2 x (hVs hx)).continuousAt.continuousWithinAt)
      obtain ⟨η, hη, hnear⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
      have hz := (full_prefix_limit hH).2 K hK (hKs.trans hsK) (min η (b / 4)) (by positivity)
      filter_upwards [hz, hcontinued, hcov.2 V' (isCompact_closedBall _ _) hVs (ε / 2)
        (by positivity)] with n hn hcn hJn
      intro x hx
      let w := h.prefix 0 n x
      have hxF : dist (h.F x) W < b / 4 := hFs (hKs hx)
      have hxn := hn x hx
      have hw : w ∈ V' := mem_closedBall.mpr (by
        linarith [dist_triangle w (h.F x) W, hxn.trans_le (min_le_right η (b / 4))])
      have hw' : h.F x ∈ V' := mem_closedBall.mpr (by linarith)
      rw [hcn.2.2 (Or.inr (hKs hx))]
      change dist (J n w) (J₀ (h.F x)) < ε
      have hJerr : dist (J n w) (J₀ w) < ε / 2 := hJn w hw
      linarith [dist_triangle (J n w) (J₀ w) (J₀ (h.F x)), hJerr,
        hnear w hw (h.F x) hw' (hxn.trans_le (min_le_left η (b / 4)))]
  obtain ⟨H, hHlim, hHeq⟩ := rescaledPrefixLimitExtension hPatch
    (by
      obtain ⟨_, _, _, hs⟩ := hH.2.2.1
      exact hs.mono (fun _ hn => hn.1))
    hH.2.2.2.2.2.1 hscale hH.2.2.2.2.2.2.2.1 (Quotient.mk _ j)
    (ball p s) L isOpen_ball ⟨p, mem_ball_self hs⟩ hsK hLag
  exact ⟨s, hs, J₀, H, hcontinued, hJ₀, hcov, hval, hder, hHlim, hHeq⟩

end YeChenII
