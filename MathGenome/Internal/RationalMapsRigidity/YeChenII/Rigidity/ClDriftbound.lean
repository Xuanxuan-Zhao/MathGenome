import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDriftbound
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Params
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ParamEarlymotion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Moving
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Filter Metric
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)
open DiskSpec (S)
open GermSpec ClDriftboundSpec
open RatdefsSpec (Rat)
open ClBallSpec (ParameterBall)
open ClRotationSpec (roundAnnulus)

open private plane_chart_analytic plane_chart_deriv_ne_zero biholomorphic_deriv_product
  sphere_subset_annulus rat_iterate_holomorphic rat_iterate_apply_add rat_iterate_fatou
  annulus_mul_mem annulus_mul_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
open private analytic_germ coordinate_deriv_comp plane_spherical_chosen chart_open chart_inverse_continuous
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private repellingPeriodicPoints_three from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ParamEarlymotion

abbrev annulusDriftIntegral : annulusDriftIntegral_type :=
  ClDriftboundSpec.annulusDriftIntegral

private theorem density_positive (z : ℂ) : 0 < DiskSpec.sphericalDensity z := by
  change 0 < (1 + ‖z‖ ^ 2)⁻¹
  positivity

private theorem plane_norm_in_chart {A : Set ℂ} {F : ℂ → S}
    (hF : DiskSpec.PlaneSphereHolomorphicOn A F) {z : ℂ} (hz : z ∈ A)
    {c : SphereCoordinate} (hc : F z ∈ (sphereCoordinate c).source) :
    DiskSpec.planeSphericalDeriv F z =
      ‖deriv (sphereCoordinate c ∘ F) z‖ * DiskSpec.sphericalDensity (sphereCoordinate c (F z)) := by
  have hh := Germs.derivative_norm_in_charts (M := .plane) (N := .sphere) () c hF hz trivial hc
  change DiskSpec.planeSphericalDeriv F z = (‖deriv (sphereCoordinate c ∘ F) z‖ * DiskSpec.sphericalDensity (sphereCoordinate c (F z))) / 1 at hh
  simpa only [div_one] using hh

private theorem plane_norm_continuous {A : Set ℂ} {F : ℂ → S}
    (hF : DiskSpec.PlaneSphereHolomorphicOn A F) :
    ContinuousOn (DiskSpec.planeSphericalDeriv F) A := by
  have h := (Germs.holomorphic_iff (M := .plane) (N := .sphere) A F).mp hF
  intro z hz
  let c := DegreeDefsSpec.degreeCoordinate (F z)
  have hc : F z ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere (F z)
  have ha := plane_chart_analytic hF hz hc
  have hd : Continuous (DiskSpec.sphericalDensity : ℂ → ℝ) := by
    change Continuous (fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹)
    apply Continuous.fun_inv₀ (by fun_prop)
    intro z
    positivity
  have hh := ha.deriv.continuousAt.norm.mul (hd.continuousAt.comp ha.continuousAt)
  apply ContinuousAt.continuousWithinAt
  apply hh.congr
  filter_upwards [h.1.mem_nhds hz,
    (h.2 z hz).1.eventually (show (sphereCoordinate c).source ∈ 𝓝 (F z) from
      (chart_open (M := .sphere) c).mem_nhds hc)] with w hw hwc
  exact (plane_norm_in_chart hF hw hwc).symm

private theorem rotation_return {d m : ℕ} {f : Rat d} {U : Set S}
    {r R : ℝ} {φ : ℂ → S} {ψ : S → ℂ} {l : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ l) (N : ℕ)
    {z : ℂ} (hz : z ∈ roundAnnulus r R) :
    RatdefsSpec.ratIterate f (m * N) (φ z) = φ (l ^ N * z) := by
  have hl := h.2.2.2.2.2.2.2.2.1
  induction N with
  | zero => simp [RatdefsSpec.ratIterate]
  | succ N ih =>
    rw [Nat.mul_succ, Nat.add_comm, rat_iterate_apply_add, ih,
      h.2.2.2.2.2.2.2.2.2.2 _ (annulus_mul_mem (by rw [norm_pow, hl, one_pow]) hz),
      pow_succ', mul_assoc]

private theorem rotation_plane_norm {d m : ℕ} {f : Rat d} {U : Set S}
    {r R : ℝ} {φ : ℂ → S} {ψ : S → ℂ} {l : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ l) (N : ℕ)
    {z : ℂ} (hz : z ∈ roundAnnulus r R) :
    DiskSpec.planeSphericalDeriv (RatdefsSpec.ratIterate f (m * N) ∘ φ) z =
      DiskSpec.planeSphericalDeriv φ (l ^ N * z) := by
  let L : ℂ → ℂ := fun w => l ^ N * w
  have hn : ‖l ^ N‖ = 1 := by rw [norm_pow, h.2.2.2.2.2.2.2.2.1, one_pow]
  have hF := h.2.2.2.1
  have hL : Holomorphic (M := .plane) (N := .plane) (roundAnnulus r R) L :=
    annulus_mul_holomorphic _
  have hchain := Germs.derivative_norm_comp (M := .plane) (N := .plane) (P := .sphere)
    hL hF (fun _ hw => annulus_mul_mem hn hw) hz
  have hD : deriv L z = l ^ N := by
    simp [L]
  change DiskSpec.planeSphericalDeriv (φ ∘ L) z =
    DiskSpec.planeSphericalDeriv φ (L z) * ‖deriv L z‖ at hchain
  rw [hD, hn, mul_one] at hchain
  refine Eq.trans ?_ hchain
  have he : (RatdefsSpec.ratIterate f (m * N) ∘ φ) =ᶠ[𝓝 z] φ ∘ L :=
    by filter_upwards [hF.1.mem_nhds hz] with _ hw using rotation_return h N hw
  have he0 := he.eq_of_nhds
  rw [plane_spherical_chosen, plane_spherical_chosen, he0]
  let c := chart (chosenChart .sphere ((φ ∘ L) z))
  have hd : deriv (fun w => c ((RatdefsSpec.ratIterate f (m * N) ∘ φ) w)) z =
      deriv (fun w => c ((φ ∘ L) w)) z := (he.fun_comp c).deriv_eq
  rw [hd]

private theorem circle_extrema {d m : ℕ} {f : Rat d} {U : Set S}
    {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ} {l : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ l)
    (hs : IsAnnulusContourRadius f m φ r R s) :
    ∃ a b : ℝ, 0 < a ∧ IsLeast (DiskSpec.planeSphericalDeriv φ '' sphere 0 s) a ∧
      IsGreatest (DiskSpec.planeSphericalDeriv φ '' sphere 0 s) b := by
  have hs0 := h.2.1.trans_lt hs.1
  have hsub := sphere_subset_annulus hs.1 hs.2.1
  have hK : IsCompact (DiskSpec.planeSphericalDeriv φ '' sphere 0 s) :=
    (isCompact_sphere (0 : ℂ) s).image_of_continuousOn ((plane_norm_continuous h.2.2.2.1).mono hsub)
  have hne : (DiskSpec.planeSphericalDeriv φ '' sphere 0 s).Nonempty :=
    (NormedSpace.sphere_nonempty.mpr hs0.le).image _
  obtain ⟨a, ha⟩ := hK.exists_isLeast hne
  obtain ⟨b, hb⟩ := hK.exists_isGreatest hne
  refine ⟨a, b, ?_, ha, hb⟩
  obtain ⟨z, hz, rfl⟩ := ha.1
  let c := DegreeDefsSpec.degreeCoordinate (φ z)
  have hc : φ z ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere (φ z)
  rw [plane_norm_in_chart h.2.2.2.1 (hsub hz) hc]
  exact mul_pos (norm_pos_iff.mpr
    (plane_chart_deriv_ne_zero h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.1.1 (hsub hz) hc)) (density_positive _)

private theorem rotate_sphere {l : ℂ} {s : ℝ} {z : ℂ} (hl : ‖l‖ = 1)
    (N : ℕ) (hz : z ∈ sphere 0 s) : l ^ N * z ∈ sphere 0 s := by
  simpa [mem_sphere, dist_zero_right, norm_mul, norm_pow, hl] using hz

theorem annulusReturn_derivativeLower : annulusReturn_derivativeLower_type := by
  intro d m f U r R s φ ψ l h hs
  obtain ⟨a, b, ha, hbot, htop⟩ := circle_extrema h hs
  refine ⟨a, b, ha, hbot, htop, ?_⟩
  rintro N - p ⟨z, hz, rfl⟩
  have hzA := sphere_subset_annulus hs.1 hs.2.1 hz
  have hrot := rotate_sphere h.2.2.2.2.2.2.2.2.1 N hz
  have hc := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere)
    h.2.2.2.1 (rat_iterate_holomorphic f (m * N)) (mapsTo_univ _ _) hzA
  change DiskSpec.planeSphericalDeriv (RatdefsSpec.ratIterate f (m * N) ∘ φ) z =
    DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (m * N)) (φ z) * DiskSpec.planeSphericalDeriv φ z at hc
  rw [rotation_plane_norm h N hzA] at hc
  have hmin := hbot.2 (mem_image_of_mem _ hrot)
  have hlo := hbot.2 (mem_image_of_mem _ hz)
  have hhi := htop.2 (mem_image_of_mem _ hz)
  have hpos := ha.trans_le hlo
  have hd : 0 ≤ DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (m * N)) (φ z) := by
    rw [(eq_div_iff hpos.ne').mpr hc.symm]
    exact div_nonneg (ha.le.trans hmin) hpos.le
  exact (div_le_iff₀ (hpos.trans_le hhi)).mpr
    (hmin.trans (hc.trans_le (mul_le_mul_of_nonneg_left hhi hd)))

private theorem plane_holomorphic_of_local_chart {F : ℂ → S} {V : Set ℂ} {z : ℂ}
    (hV : IsOpen V) (hz : z ∈ V) (c : SphereCoordinate)
    (hmap : MapsTo F V (sphereCoordinate c).source)
    (hd : DifferentiableOn ℂ (sphereCoordinate c ∘ F) V) :
    D12Complex.PlaneSphereHolomorphicAt F z := by
  have ha := hd.analyticAt (hV.mem_nhds hz)
  have hc := hmap hz
  apply (D12Complex.planeSphereHolomorphicAt_iff_chart F z c hc).mpr
  refine ⟨?_, analytic_germ.mpr ha⟩
  have hi := chart_inverse_continuous (M := .sphere) c ((sphereCoordinate c).map_source hc)
  have hcomp := hi.comp (f := sphereCoordinate c ∘ F) ha.continuousAt
  apply hcomp.congr
  filter_upwards [hV.mem_nhds hz] with w hw
  exact (sphereCoordinate c).left_inv (hmap hw)

private theorem parameter_label_holomorphic {d : ℕ} {B : ParameterBall d}
    {D : Set ℂ} (hD : IsOpen D) {g : ℂ → B.ball}
    (hg : DifferentiableOn ℂ (fun τ => (g τ).val) D)
    {H : ClParamdefsSpec.ParameterSpace (2 * d + 1) → S}
    (hH : ClParamdefsSpec.ParameterSphereHolomorphicOn B.ball H) :
    DiskSpec.PlaneSphereHolomorphicOn D (fun τ => H (g τ).val) := by
  refine ⟨hD, fun τ hτ => ?_⟩
  let q := fun t => (g t).val
  obtain ⟨c, W, hW, hqW, _, hm, hd⟩ := hH.2 _ (g τ).property
  have he : D ∩ q ⁻¹' W ∈ 𝓝 τ :=
    inter_mem (hD.mem_nhds hτ) ((hg.differentiableAt (hD.mem_nhds hτ)).continuousAt
      (hW.mem_nhds hqW))
  obtain ⟨V, hV, ho, hτV⟩ := _root_.mem_nhds_iff.mp he
  have hq : MapsTo q V W := fun t ht => (hV ht).2
  exact plane_holomorphic_of_local_chart ho hτV c (hm.comp hq)
    (hd.comp (hg.mono fun t ht => (hV ht).1) hq)

private theorem parameter_iterate_holomorphic {d : ℕ} {B : ParameterBall d}
    {D : Set ℂ} (hD : IsOpen D) {g : ℂ → B.ball}
    (hg : DifferentiableOn ℂ (fun τ => (g τ).val) D) (n : ℕ) (p : S) :
    DiskSpec.PlaneSphereHolomorphicOn D (fun τ => RatdefsSpec.ratIterate (B.rat (g τ)) n p) := by
  let c := DegreeDefsSpec.degreeCoordinate p
  have hc : p ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere p
  obtain ⟨F, hF, hloc⟩ := ratIterate_jointHolomorphic
    (le_trans (by decide : 1 ≤ 2) B.degree_ge_two) B.chart n c
  let q := fun τ => ((g τ).val, sphereCoordinate c p)
  have hdq : DifferentiableOn ℂ q D := hg.prodMk (differentiableOn_const _)
  have heq (τ : ℂ) : F (q τ) = RatdefsSpec.ratIterate (B.rat (g τ)) n p := by
    rw [hF ⟨(g τ).val, B.ball_subset_chart (g τ).property⟩, (sphereCoordinate c).left_inv hc]
    rfl
  refine ⟨hD, fun τ hτ => ?_⟩
  obtain ⟨e, W, hW, hτW, _, hmap, hd⟩ := hloc (q τ)
    ⟨B.ball_subset_chart (g τ).property, (sphereCoordinate c).map_source hc⟩
  have he : D ∩ q ⁻¹' W ∈ 𝓝 τ :=
    inter_mem (hD.mem_nhds hτ)
      ((hdq.differentiableAt (hD.mem_nhds hτ)).continuousAt (hW.mem_nhds hτW))
  obtain ⟨V, hV, ho, hτV⟩ := _root_.mem_nhds_iff.mp he
  have hq : MapsTo q V W := fun t ht => (hV ht).2
  rw [← show F ∘ q = _ from funext heq]
  exact plane_holomorphic_of_local_chart ho hτV e (hmap.comp hq)
    (hd.comp (hdq.mono fun t ht => (hV ht).1) hq)

private theorem parameter_iterate_norm_bound {d : ℕ} (B : ParameterBall d) (t₀ : B.ball)
    {K : Set S} (hK : IsCompact K) (hKF : K ⊆ DynSpec.fatouSet (B.rat t₀))
    {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → B.ball} (hg0 : g 0 = t₀)
    (hg : DifferentiableOn ℂ (fun τ => (g τ).val) (ball 0 ρ)) :
    ∃ M : ℝ, ∀ (n : ℕ) (p : S), p ∈ K →
      DiskSpec.planeSphericalDeriv (fun τ => RatdefsSpec.ratIterate (B.rat (g τ)) n p) 0 ≤ M := by
  letI := sphericalSpace
  let J := DynSpec.juliaSet (B.rat t₀)
  have hJ : IsClosed J := juliaSet_closed _
  have hJne (t : B.ball) : (DynSpec.juliaSet (B.rat t)).Nonempty :=
    (juliaSet_infinite _ B.degree_ge_two).nonempty
  obtain ⟨⟨H, hf, hH, _, hRange⟩, hHaus⟩ := (parameterBall_earlyMotion B).2 t₀
  obtain ⟨a, b, c, hab, hac, hbc⟩ := repellingPeriodicPoints_three (B.rat t₀) B.degree_ge_two
  let label (x : ClPeriodlabelsSpec.repellingPeriodicPoints (B.rat t₀)) : J :=
    ⟨x.val, by
      change x.val ∈ DynSpec.juliaSet (B.rat t₀)
      rw [← closure_repellingPeriodicPoints _ B.degree_ge_two]
      exact subset_closure x.property⟩
  have hlabel : Function.Injective label := fun _ _ he =>
    Subtype.ext (congrArg (fun y : J => y.val) he)
  have hgC : ContinuousAt g 0 :=
    tendsto_subtype_rng.mpr ((hg.differentiableAt (ball_mem_nhds _ hρ)).continuousAt)
  have hct : Tendsto g (𝓝 0) (𝓝 t₀) := by simpa only [hg0] using hgC.tendsto
  have hlim := (hHaus sphericalSpace sphericalSpace_dist).comp hct
  have hdis : Disjoint K J := disjoint_left.mpr (fun _ hp hq => hq (hKF hp))
  obtain ⟨ε, hε, hsep⟩ := exists_pos_forall_lt_edist hK hJ hdis
  have hevent : ∀ᶠ τ in 𝓝 (0 : ℂ), Disjoint K (DynSpec.juliaSet (B.rat (g τ))) := by
    have hsmall := hlim (Iio_mem_nhds (show (0 : ℝ) < ε from hε))
    filter_upwards [hsmall] with τ hτ
    apply disjoint_left.mpr
    intro p hp hpJ
    have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (hJne (g τ)) (hJne t₀)
      ((juliaSet_closed _).isCompact.isBounded) (hJ.isCompact.isBounded)
    obtain ⟨q, hq, hpq⟩ := exists_dist_lt_of_hausdorffDist_lt hpJ hτ hfin
    have hh := hsep p hp q hq
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε.coe_nonneg] at hh
    exact (hh.not_gt hpq)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : ℂ) hρ) hevent)
  let D := ball (0 : ℂ) δ
  have hgD := hg.mono (fun τ hτ => (hsub hτ).1 : D ⊆ ball 0 ρ)
  let A := fun τ => H (g τ).val (label a)
  let E := fun τ => H (g τ).val (label b)
  let C := fun τ => H (g τ).val (label c)
  have hhol (x : J) : DiskSpec.PlaneSphereHolomorphicOn D (fun τ => H (g τ).val x) :=
    parameter_label_holomorphic isOpen_ball hgD (hH.2.2.2 x)
  have hdistinct (τ : ℂ) (_ : τ ∈ D) : A τ ≠ E τ ∧ A τ ≠ C τ ∧ E τ ≠ C τ := by
    have hinj := (hH.2.1 _ (g τ).property).comp hlabel
    exact ⟨fun e => hab (hinj e), fun e => hac (hinj e), fun e => hbc (hinj e)⟩
  obtain ⟨M, hM⟩ := (holomorphicOmissions_of_sections (hhol (label a)) (hhol (label b))
    (hhol (label c)) hdistinct).2 ({0} : Set ℂ) isCompact_singleton
      (singleton_subset_iff.mpr (mem_ball_self hδ))
  refine ⟨M, fun n p hp => hM _ ⟨parameter_iterate_holomorphic isOpen_ball hgD n p, ?_⟩
    0 (mem_singleton 0)⟩
  intro τ hτ
  have hpF : p ∈ DynSpec.fatouSet (B.rat (g τ)) := by
    by_contra hpJ
    exact disjoint_left.mp ((hsub hτ).2) hp hpJ
  have hnF := rat_iterate_fatou (B.rat (g τ)) hpF n
  have ho (x : J) : RatdefsSpec.ratIterate (B.rat (g τ)) n p ≠ H (g τ).val x := by
    intro he
    have hv : H (g τ).val x ∈ DynSpec.juliaSet (B.rat (g τ)) :=
      (hRange (g τ)).1 ▸ mem_range_self x
    exact hv (he ▸ hnF)
  exact ⟨ho _, ho _, ho _⟩

/-- In the annular parameter the contracted form has coefficient equal to
the parameter velocity divided by the spatial derivative and by z². -/
private theorem drift_integrand_in_annulus {A : Set ℂ} {V : Set S} {F : ℂ → S} {H : S → ℂ}
    (hF : DiskSpec.PlaneSphereHolomorphicOn A F)
    (hH : DiskSpec.SpherePlaneHolomorphicOn V H)
    (hFV : MapsTo F A V) (hInv : LeftInvOn H F A)
    {G : ℂ → S → S} (hG : DiskSpec.SphereHolomorphicOn univ (G 0))
    {z : ℂ} (hz : z ∈ A) (hz0 : z ≠ 0)
    (hD : 0 < DiskSpec.planeSphericalDeriv (G 0 ∘ F) z) :
    let p := F z
    let c := DegreeDefsSpec.degreeCoordinate p
    let e := DegreeDefsSpec.degreeCoordinate (G 0 p)
    (deriv (H ∘ (sphereCoordinate c).symm) (sphereCoordinate c p) / H p) ^ 2 *
      (ClSectionSpec.familyDerivative G 0 p / ClSectionSpec.sphereDifferential (G 0) p) *
      deriv (sphereCoordinate c ∘ F) z =
    (ClSectionSpec.familyDerivative G 0 p / deriv (sphereCoordinate e ∘ G 0 ∘ F) z) / z ^ 2 := by
  dsimp only
  let p := F z
  let c := DegreeDefsSpec.degreeCoordinate p
  let e := DegreeDefsSpec.degreeCoordinate (G 0 p)
  have hc : p ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere p
  have he : G 0 p ∈ (sphereCoordinate e).source := Germs.chart_valid .sphere (G 0 p)
  have hi := biholomorphic_deriv_product (M := .plane) (N := .sphere) hF hH hFV hInv hz (c := ()) (e := c) trivial hc
  change deriv (H ∘ (sphereCoordinate c).symm) (sphereCoordinate c p) *
      deriv (sphereCoordinate c ∘ F) z = 1 at hi
  have hFp := (Germs.holomorphic_iff (M := .plane) (N := .sphere) A F).mp hF |>.2 z hz
  have hGp := (Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ (G 0)).mp hG
    |>.2 p (mem_univ _)
  have hd := coordinate_deriv_comp (M := .plane) (N := .sphere) (P := .sphere) (c := ()) (d := c) (e := e) hFp.1 trivial hc
    (hFp.2 () c trivial hc) (hGp.2 c e hc he)
  change deriv (sphereCoordinate e ∘ G 0 ∘ F) z =
    ClSectionSpec.sphereDifferential (G 0) p * deriv (sphereCoordinate c ∘ F) z at hd
  have hcomp := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hF hG (mapsTo_univ F A)
  rw [plane_norm_in_chart hcomp hz he, hd, norm_mul] at hD
  have hG0 : ClSectionSpec.sphereDifferential (G 0) p ≠ 0 := by
    intro heq
    simp [heq] at hD
  have hF0 := right_ne_zero_of_mul (hi.trans_ne one_ne_zero)
  change (deriv (H ∘ (sphereCoordinate c).symm) (sphereCoordinate c p) / H p) ^ 2 *
    (ClSectionSpec.familyDerivative G 0 p / ClSectionSpec.sphereDifferential (G 0) p) *
    deriv (sphereCoordinate c ∘ F) z = _
  rw [show H p = z from hInv hz, hd]
  have hi' : deriv (H ∘ (sphereCoordinate c).symm) (sphereCoordinate c p) =
      (deriv (sphereCoordinate c ∘ F) z)⁻¹ := by
    simpa only [one_div] using (eq_div_iff hF0).mpr hi
  rw [hi']
  field_simp
  rfl

theorem annulusDriftIntegral_bounded : annulusDriftIntegral_bounded_type := by
  classical
  intro d m B t₀ U r R s φ ψ l h hs j hj ρ hρ g hg0 hg
  let f := B.rat t₀
  let A := roundAnnulus r R
  let F := annulusCycleChart f φ j
  let V := annulusCycleDomain f φ r R j
  let H := annulusCycleInverse f φ r R j
  have hFφ : F = φ := by simp [F, ClAnnulusdefsSpec.annulusCycleChart, hj, RatdefsSpec.ratIterate]
  obtain ⟨_, hc⟩ := annulusCycle_conformal h
  obtain ⟨_, hF, hH, hmap, _, hInv, _, _⟩ := hc j
  change DiskSpec.PlaneSphereHolomorphicOn A F at hF
  change DiskSpec.SpherePlaneHolomorphicOn V H at hH
  change MapsTo F A V at hmap
  have hleft : LeftInvOn H F A := hInv.1
  have hs0 := h.2.1.trans_lt hs.1
  have hsub := sphere_subset_annulus hs.1 hs.2.1
  obtain ⟨a, b, ha, hmin, _⟩ := circle_extrema h hs
  let K := annulusCircle φ s
  have hK : IsCompact K := by
    apply (isCompact_sphere (0 : ℂ) s).image_of_continuousOn
    intro z hz
    exact (((Germs.holomorphic_iff (M := .plane) (N := .sphere) A φ).mp h.2.2.2.1).2
      z (hsub hz)).1.continuousWithinAt
  have hKF : K ⊆ DynSpec.fatouSet f := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, _, hU⟩ := h.1.1
    have hUsub : U ⊆ DynSpec.fatouSet f := by
      rw [hU]
      exact connectedComponentIn_subset _ _
    exact hUsub (h.2.2.2.2.2.1 (hsub hz))
  obtain ⟨M, hM⟩ := parameter_iterate_norm_bound B t₀ hK hKF hρ hg0 hg
  refine ⟨s * (M / a / s ^ 2), fun N _ => ?_⟩
  let G : ℂ → S → S := fun τ => RatdefsSpec.ratIterate (B.rat (g τ)) (m * N)
  have hG0 : G 0 = RatdefsSpec.ratIterate f (m * N) := by simp [G, f, hg0]
  have hG : DiskSpec.SphereHolomorphicOn univ (G 0) := hG0.symm ▸ rat_iterate_holomorphic f (m * N)
  let ω := ClQuadSpec.sphereQuadraticContract (annulusCycleQuadratic f φ r R j)
    (ClSectionSpec.sectionVectorField
      (fun p => ClSectionSpec.familyDerivative G 0 p / ClSectionSpec.sphereDifferential (G 0) p))
  change ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * annulusContourIntegral F s ω‖ ≤ _
  unfold annulusContourIntegral ClAnnulusdefsSpec.annulusContourIntegral
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hs0.le
  intro z hz
  have hzA := hsub hz
  have hzV := hmap hzA
  have hzs : ‖z‖ = s := by simpa [mem_sphere, dist_zero_right] using hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hzs.symm ▸ hs0)
  let p := F z
  let e := DegreeDefsSpec.degreeCoordinate (G 0 p)
  have hpa : p ∈ K := by rw [show p = φ z from congrFun hFφ z]; exact mem_image_of_mem _ hz
  have hrot := rotate_sphere h.2.2.2.2.2.2.2.2.1 N hz
  have hD : a ≤ DiskSpec.planeSphericalDeriv (G 0 ∘ F) z := by
    rw [hG0, hFφ, rotation_plane_norm h N hzA]
    exact hmin.2 (mem_image_of_mem _ hrot)
  have hform : ω.coefficient ⟨F z, hzV⟩ =
      (deriv (H ∘ (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p)).symm)
        (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p) / H p) ^ 2 *
      (ClSectionSpec.familyDerivative G 0 p / ClSectionSpec.sphereDifferential (G 0) p) := by
    let Y : ClSectionSpec.SectionAlong id :=
      fun p => ClSectionSpec.familyDerivative G 0 p / ClSectionSpec.sphereDifferential (G 0) p
    change _ * ClSectionSpec.vectorFieldSection (ClSectionSpec.sectionVectorField Y) p = _
    have hY : ClSectionSpec.vectorFieldSection (ClSectionSpec.sectionVectorField Y) = Y :=
      ClSectionSpec.sphereVectorFieldEquiv.right_inv Y
    rw [hY]
    rfl
  rw [dite_eq_left hzV, hform]
  dsimp only [p]
  rw [drift_integrand_in_annulus hF hH hmap hleft hG hzA hz0 (ha.trans_le hD)]
  rw [norm_div, norm_div, norm_pow, hzs]
  have he : G 0 p ∈ (sphereCoordinate e).source := Germs.chart_valid .sphere (G 0 p)
  let w := DiskSpec.sphericalDensity (sphereCoordinate e (G 0 p))
  have hw : 0 < w := density_positive _
  have hL := hM (m * N) p hpa
  rw [plane_spherical_chosen] at hL
  change ‖ClSectionSpec.familyDerivative G 0 p‖ * w ≤ M at hL
  have hcomp := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hF hG (mapsTo_univ F A)
  rw [plane_norm_in_chart hcomp hzA he] at hD
  change a ≤ ‖deriv (sphereCoordinate e ∘ G 0 ∘ F) z‖ * w at hD
  have hden : 0 < ‖deriv (sphereCoordinate e ∘ G 0 ∘ F) z‖ :=
    pos_of_mul_pos_left (ha.trans_le hD) hw.le
  apply div_le_div_of_nonneg_right _ (sq_nonneg s)
  rw [div_le_div_iff₀ hden ha]
  calc
    ‖ClSectionSpec.familyDerivative G 0 p‖ * a
        ≤ ‖ClSectionSpec.familyDerivative G 0 p‖ *
            (‖deriv (sphereCoordinate e ∘ G 0 ∘ F) z‖ * w) :=
      mul_le_mul_of_nonneg_left hD (norm_nonneg _)
    _ = (‖ClSectionSpec.familyDerivative G 0 p‖ * w) *
          ‖deriv (sphereCoordinate e ∘ G 0 ∘ F) z‖ := by ring
    _ ≤ M * ‖deriv (sphereCoordinate e ∘ G 0 ∘ F) z‖ :=
      mul_le_mul_of_nonneg_right hL hden.le

end YeChenII
