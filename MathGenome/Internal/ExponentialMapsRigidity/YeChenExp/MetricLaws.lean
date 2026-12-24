import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MetricLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DiskAut
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter D12Complex InnerProductSpace Laplacian
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.MetricLaws


open private zero_mem_unitDisk isOpen_unitDisk holomorphic_comp deriv_eq_of_eqOn_open
  pair_deriv_mul pair_norm_deriv_mul pair_symm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem disk_simplyConnected : IsSimplyConnected 𝔻 :=
  by
  let : ContractibleSpace 𝔻 := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, zero_mem_unitDisk⟩
  exact (inferInstance : SimplyConnectedSpace 𝔻)

private theorem plane_cover_mapsTo {A B : Set ℂ} {f : ℂ → ℂ}
    (h : PlaneHolomorphicCover A B f) : MapsTo f A B :=
  h.2.2.1.choose

private theorem plane_cover_holomorphic {A B : Set ℂ} {f : ℂ → ℂ}
    (h : PlaneHolomorphicCover A B f) : HolomorphicOn A f :=
  (Cover.plane_holomorphic_iff A f).mp h.2.1

private theorem plane_cover_deriv_ne_zero {A B : Set ℂ} {f : ℂ → ℂ}
    (h : PlaneHolomorphicCover A B f) {z : ℂ} (hz : z ∈ A) : deriv f z ≠ 0 := by
  obtain ⟨W, Z, g, hzW, hW, hWA, _, hf, hg, hl, hr, hgH⟩ := h.2.2.2 z hz
  have hp : BiholomorphicPair W Z f g :=
    ⟨⟨hW, fun w hw => (plane_cover_holomorphic h).2 w (hWA hw)⟩,
      (Cover.plane_holomorphic_iff Z g).mp hgH, hf, hg, hl, hr⟩
  intro he
  simpa [he] using pair_deriv_mul hp hzW

private theorem chosen_pointed_cover {U : Set ℂ} {x : ℂ} (h : IsHyperbolicComponent U x) :
    PointedDiskCover planeCharts (connectedComponentIn U x) x (pointedDiskCover U x) := by
  have he : ∃ p, IsOpen U ∧ PointedDiskCover planeCharts (connectedComponentIn U x) x p := by
    obtain ⟨ho, p, hp⟩ := h
    exact ⟨p, ho, hp⟩
  change PointedDiskCover planeCharts _ _ (Specs.YeChenExp.Geometry.pointedDiskCover U x)
  unfold Specs.YeChenExp.Geometry.pointedDiskCover
  rw [dite_eq_left he]
  exact (Classical.choose_spec he).2

private theorem disk_covers_deriv_relation {B : Set ℂ} {p q : ℂ → ℂ} {z : ℂ}
    (hp : PlaneHolomorphicCover 𝔻 B p) (hq : PlaneHolomorphicCover 𝔻 B q)
    (hz : z ∈ 𝔻) (hmark : p z = q 0) :
    ‖deriv p z‖ = ‖deriv q 0‖ * (1 / (1 - ‖z‖ ^ 2)) := by
  obtain ⟨g, k, hg, hk, hgm, hkm, hg0, _, hgl, hgr, hgp, _, _⟩ :=
    Cover.pointed_cover_equivalence Cover.plane_atlas Cover.plane_atlas Cover.plane_atlas
      disk_simplyConnected disk_simplyConnected hp hq hz zero_mem_unitDisk hmark
  have hgH := (Cover.plane_holomorphic_iff 𝔻 g).mp hg
  have hpair : IsBiholomorphism 𝔻 𝔻 g :=
    ⟨k, hgH, (Cover.plane_holomorphic_iff 𝔻 k).mp hk, hgm, hkm, hgl, hgr⟩
  have hgd := (schwarzPick_disk_deriv_eq g hgH hgm z hz).mpr hpair
  rw [hg0, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one] at hgd
  rw [← deriv_eq_of_eqOn_open isOpen_unitDisk hz hgp,
    deriv_comp z ((plane_cover_holomorphic hq).2 _ (hgm hz)) (hgH.2 z hz),
    hg0, norm_mul, hgd]

theorem coveringRadius_eq_norm_deriv : coveringRadius_eq_norm_deriv_type := by
  intro U x p hU hp
  have hq := chosen_pointed_cover ⟨hU, p, hp⟩
  change ‖deriv (pointedDiskCover U x) 0‖ = ‖deriv p 0‖
  simpa using disk_covers_deriv_relation hq.1 hp.1 zero_mem_unitDisk (hq.2.trans hp.2.symm)

theorem hyperbolicDensity_eq_of_pointed_cover : hyperbolicDensity_eq_of_pointed_cover_type := by
  intro U x p hU hp
  change 2 / Specs.YeChenExp.Geometry.coveringRadius U x = _
  rw [coveringRadius_eq_norm_deriv hU hp]

theorem hyperbolicDensity_pos : hyperbolicDensity_pos_type := by
  intro U x hx
  obtain ⟨hU, p, hp⟩ := hx
  rw [hyperbolicDensity_eq_of_pointed_cover hU hp]
  exact div_pos (by norm_num) (norm_pos_iff.mpr (plane_cover_deriv_ne_zero hp.1 zero_mem_unitDisk))

theorem hyperbolicDensity_pullback_disk : hyperbolicDensity_pullback_disk_type := by
  intro U p x z hU hp hz hzp
  have hpz := plane_cover_mapsTo hp hz
  obtain ⟨_, q, hq⟩ := hzp
  rw [← connectedComponentIn_eq hpz] at hq
  have h := disk_covers_deriv_relation hp hq.1 hz hq.2.symm
  have hqn := norm_ne_zero_iff.mpr (plane_cover_deriv_ne_zero hq.1 zero_mem_unitDisk)
  rw [connectedComponentIn_eq hpz] at hq
  rw [hyperbolicDensity_eq_of_pointed_cover hU hq, h]
  field_simp

theorem hyperbolicDensity_contract : hyperbolicDensity_contract_type := by
  intro U V f x hU hV hf hm
  obtain ⟨hoU, p, hp⟩ := hU
  obtain ⟨hoV, q, hq⟩ := hV
  have hpm := plane_cover_mapsTo hp.1
  have hph := plane_cover_holomorphic hp.1
  obtain ⟨g, hg, hgm, hg0, he, _⟩ :=
    Cover.pointed_holomorphic_lift Cover.plane_atlas Cover.plane_atlas Cover.plane_atlas
      disk_simplyConnected hq.1
      ((Cover.plane_holomorphic_iff 𝔻 (f ∘ p)).mpr (holomorphic_comp hf hph hpm))
      (hm.comp hpm) zero_mem_unitDisk zero_mem_unitDisk (by simp [hp.2, hq.2])
  have hgh := (Cover.plane_holomorphic_iff 𝔻 g).mp hg
  have hx : x ∈ connectedComponentIn U x := hp.2 ▸ hpm zero_mem_unitDisk
  have hd := deriv_eq_of_eqOn_open isOpen_unitDisk zero_mem_unitDisk he
  have hqd := (plane_cover_holomorphic hq.1).2 _ (hgm zero_mem_unitDisk)
  rw [deriv_comp 0 hqd (hgh.2 _ zero_mem_unitDisk),
    deriv_comp 0 (hp.2.symm ▸ hf.2 x hx) (hph.2 _ zero_mem_unitDisk), hg0, hp.2] at hd
  have hn := congrArg norm hd
  simp only [norm_mul] at hn
  have hgb := schwarzPick_disk_deriv g hgh hgm 0 zero_mem_unitDisk
  have hg_le : ‖deriv g 0‖ ≤ 1 := by simpa [hg0] using hgb
  have hpn := norm_pos_iff.mpr (plane_cover_deriv_ne_zero hp.1 zero_mem_unitDisk)
  have hqn := norm_pos_iff.mpr (plane_cover_deriv_ne_zero hq.1 zero_mem_unitDisk)
  rw [hyperbolicDensity_eq_of_pointed_cover hoU hp, hyperbolicDensity_eq_of_pointed_cover hoV hq]
  apply (le_div_iff₀ hpn).mpr
  rw [mul_assoc, ← hn, ← mul_assoc, div_mul_cancel₀ _ hqn.ne']
  linarith

theorem hyperbolicDensity_pullback_cover : hyperbolicDensity_pullback_cover_type := by
  intro U V f x hV hU hf
  obtain ⟨hoU, p, hp⟩ := hU
  have hcomp : PointedDiskCover planeCharts (connectedComponentIn V (f x)) (f x) (f ∘ p) :=
    ⟨Cover.holomorphic_cover_comp Cover.plane_atlas Cover.plane_atlas Cover.plane_atlas hp.1 hf,
      congrArg f hp.2⟩
  have hx := hp.2 ▸ plane_cover_mapsTo hp.1 zero_mem_unitDisk
  have hd : deriv (f ∘ p) 0 = deriv f x * deriv p 0 := by
    rw [deriv_comp 0 ((plane_cover_holomorphic hf).2 _ (plane_cover_mapsTo hp.1 zero_mem_unitDisk))
      ((plane_cover_holomorphic hp.1).2 _ zero_mem_unitDisk), hp.2]
  rw [hyperbolicDensity_eq_of_pointed_cover hV hcomp,
    hyperbolicDensity_eq_of_pointed_cover hoU hp, hd, norm_mul]
  field_simp [plane_cover_deriv_ne_zero hf hx, plane_cover_deriv_ne_zero hp.1 zero_mem_unitDisk]

theorem hyperbolicDensity_mono : hyperbolicDensity_mono_type := by
  intro U V x hUV hU hV
  simpa using hyperbolicDensity_contract (f := id) hU hV
    ⟨hU.1.connectedComponentIn, fun _ _ => differentiableAt_id⟩
    (connectedComponentIn_mono x hUV)

private theorem plane_cover_of_pair {A B : Set ℂ} {f g : ℂ → ℂ}
    (h : BiholomorphicPair A B f g) : PlaneHolomorphicCover A B f := by
  obtain ⟨hf, hg, hfm, hgm, hl, hr⟩ := h
  let e : A ≃ₜ B :=
    { toFun := hfm.restrict f A B
      invFun := hgm.restrict g B A
      left_inv := fun z => Subtype.ext (hl z.2)
      right_inv := fun z => Subtype.ext (hr z.2)
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
        (fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt)).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
        (fun z hz => (hg.2 z hz).continuousAt.continuousWithinAt)).subtype_mk _ }
  refine ⟨hg.1, (Cover.plane_holomorphic_iff A f).mpr hf, ⟨hfm, e.surjective, ?_⟩, ?_⟩
  · intro x
    change IsEvenlyCovered e x (e ⁻¹' {x})
    have he : IsEvenlyCovered e x PUnit.{1} := by
      refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, by simp, ?_⟩
      let E := (Homeomorph.setCongr (preimage_univ : e ⁻¹' (univ : Set B) = univ)).trans
        ((Homeomorph.Set.univ A).trans
          (e.trans (Homeomorph.Set.univ B).symm))
      exact ⟨E.trans (Homeomorph.prodUnique _ PUnit.{1}).symm, fun _ => rfl⟩
    exact he.to_isEvenlyCovered_preimage
  · exact fun x hx => ⟨A, B, g, hx, hf.1, subset_rfl, subset_rfl, hfm, hgm, hl, hr,
      (Cover.plane_holomorphic_iff B g).mpr hg⟩

theorem coveringRadius_eq_conformalRadius : coveringRadius_eq_conformalRadius_type := by
  intro U x hx
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hx
  have he := coveringRadius_eq_norm_deriv hx.1 ⟨plane_cover_of_pair hp, h0⟩
  refine ⟨he, ?_⟩
  change 2 / Specs.YeChenExp.Geometry.coveringRadius U x = _
  rw [he]
  rfl

/-- A local inverse of a cover centered at the point gives the density in complex coordinates. -/
private theorem local_density_formula {U : Set ℂ} {x : ℂ} (hU : IsOpen U)
    (hall : ∀ y ∈ U, IsHyperbolicComponent U y) (hx : x ∈ U) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q x ∧ q x = 0 ∧ deriv q x ≠ 0 ∧
      hyperbolicDensity U =ᶠ[𝓝 x] fun y => 2 * ‖deriv q y‖ / (1 - ‖q y‖ ^ 2) := by
  obtain ⟨_, p, hp⟩ := hall x hx
  obtain ⟨W, Z, q, h0W, hW, hWD, hZU, hpW, hqZ, hl, hr, hqH⟩ := hp.1.2.2.2 0 zero_mem_unitDisk
  have hq := (Cover.plane_holomorphic_iff Z q).mp hqH
  have hxZ : x ∈ Z := hp.2 ▸ hpW h0W
  have hq0 : q x = 0 := hp.2 ▸ hl h0W
  have hpair : BiholomorphicPair W Z p q :=
    ⟨⟨hW, fun z hz => (plane_cover_holomorphic hp.1).2 z (hWD hz)⟩, hq, hpW, hqZ, hl, hr⟩
  have hnonzero : deriv q x ≠ 0 := by
    have hprod := pair_deriv_mul (pair_symm hpair) hxZ
    intro he
    simp [he] at hprod
  refine ⟨q, (show DifferentiableOn ℂ q Z from fun y hy => (hq.2 y hy).differentiableWithinAt).analyticAt (hq.1.mem_nhds hxZ), hq0, hnonzero, ?_⟩
  filter_upwards [hq.1.mem_nhds hxZ] with y hy
  have hyD := hWD (hqZ hy)
  have hyU := connectedComponentIn_subset U x (hZU hy)
  have h := hyperbolicDensity_pullback_disk hU hp.1 hyD (show IsHyperbolicComponent U (p (q y)) by
    rw [hr hy]
    exact hall y hyU)
  rw [hr hy] at h
  calc
    hyperbolicDensity U y =
        (hyperbolicDensity U y * ‖deriv p (q y)‖) * ‖deriv q y‖ := by
      rw [mul_assoc, pair_norm_deriv_mul (pair_symm hpair) hy, mul_one]
    _ = 2 * ‖deriv q y‖ / (1 - ‖q y‖ ^ 2) := by rw [h, div_mul_eq_mul_div]

theorem hyperbolicDensity_contDiffOn : hyperbolicDensity_contDiffOn_type := by
  intro U hU hall x hx
  obtain ⟨q, hq, hq0, hqn, he⟩ := local_density_formula hU hall hx
  have hqC : ContDiffAt ℝ (⊤ : ℕ∞) q x := hq.contDiffAt.restrict_scalars ℝ
  have hdC : ContDiffAt ℝ (⊤ : ℕ∞) (deriv q) x := hq.deriv.contDiffAt.restrict_scalars ℝ
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => 1 - ‖q y‖ ^ 2) x :=
    (contDiffAt_const (c := (1 : ℝ))).sub (hqC.norm_sq ℂ)
  have hden : (fun y => 1 - ‖q y‖ ^ 2) x ≠ 0 := by simp [hq0]
  have hc := (contDiffAt_const (c := (2 : ℝ))).mul (hdC.norm ℝ hqn) |>.div hs hden
  exact (hc.congr_of_eventuallyEq he).contDiffWithinAt

private theorem laplacian_log_disk_denominator {q : ℂ → ℂ} {x : ℂ}
    (hq : AnalyticAt ℂ q x) (h0 : q x = 0) :
    laplacian (fun y => Real.log (1 - ‖q y‖ ^ 2)) x = -4 * ‖deriv q x‖ ^ 2 := by
  let s : ℂ → ℝ := fun y => 1 - ‖q y‖ ^ 2
  have hs0 : s x = 1 := by simp [s, h0]
  have hqC : ContDiffAt ℝ 2 q x := hq.contDiffAt.restrict_scalars ℝ
  have hsC : ContDiffAt ℝ 2 s x := (contDiffAt_const (c := (1 : ℝ))).sub (hqC.norm_sq ℂ)
  have hlog := hsC.log (by simp [hs0])
  have hfderiv := (hlog.fderiv_right_succ (n := 1)).differentiableAt (by decide)
  have hqderiv := (hqC.fderiv_right_succ (n := 1)).differentiableAt (by decide)
  have hdiff := hq.eventually_analyticAt.mono (fun _ ha => ha.differentiableAt.restrictScalars ℝ)
  have hnon := hsC.continuousAt.eventually_ne (by simp [hs0] : s x ≠ 0)
  have hdir (v : ℂ) :
      fderiv ℝ (fderiv ℝ (fun y => Real.log (s y))) x v v =
        -2 * ‖fderiv ℝ q x v‖ ^ 2 := by
    let b : ℂ → ℂ := fun y => fderiv ℝ q y v
    have hb : DifferentiableAt ℝ b x := hqderiv.clm_apply (differentiableAt_const v)
    have hinner := (hqC.differentiableAt (by decide)).hasFDerivAt.inner ℝ hb.hasFDerivAt
    have hInv : DifferentiableAt ℝ (fun y => (s y)⁻¹) x :=
      (hsC.differentiableAt (by decide)).inv (by simp [hs0])
    have he : (fun y => fderiv ℝ (fun w => Real.log (s w)) y v) =ᶠ[𝓝 x]
        (fun y => (s y)⁻¹ * (-2 * inner ℝ (q y) (b y))) := by
      filter_upwards [hdiff, hnon] with y hy hsy
      have hd := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) y).sub hy.hasFDerivAt.norm_sq
      change HasFDerivAt s _ y at hd
      rw [(hd.log hsy).fderiv]
      simp only [s, b, smul_apply, sub_apply,
        zero_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        smul_eq_mul]
      ring
    have hh := hInv.hasFDerivAt.mul (hinner.const_mul (-2))
    change HasFDerivAt (fun y => (s y)⁻¹ * (-2 * inner ℝ (q y) (b y))) _ x at hh
    calc
      _ = fderiv ℝ (fun y => fderiv ℝ (fun w => Real.log (s w)) y v) x v := by
        rw [fderiv_clm_apply hfderiv (differentiableAt_const v), fderiv_fun_const]
        simp
      _ = fderiv ℝ (fun y => (s y)⁻¹ * (-2 * inner ℝ (q y) (b y))) x v :=
        congrArg (fun l : ℂ →L[ℝ] ℝ => l v) he.fderiv_eq
      _ = _ := by
        rw [hh.fderiv]
        simp [hs0, h0, b]
  have hderiv (v : ℂ) : fderiv ℝ q x v = deriv q x * v := by
    have hh := hq.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [hh.fderiv]
    simp [mul_comm]
  change laplacian (fun y => Real.log (s y)) x = _
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hdir, hdir, hderiv, hderiv, mul_one, norm_mul, Complex.norm_I, mul_one]
  ring

theorem laplacian_log_hyperbolicDensity : laplacian_log_hyperbolicDensity_type := by
  intro U hU hall x hx
  obtain ⟨q, hq, hq0, hqn, he⟩ := local_density_formula hU hall hx
  let s : ℂ → ℝ := fun y => 1 - ‖q y‖ ^ 2
  have hs0 : s x = 1 := by simp [s, hq0]
  have hqC : ContDiffAt ℝ 2 q x := hq.contDiffAt.restrict_scalars ℝ
  have hsC : ContDiffAt ℝ 2 s x := (contDiffAt_const (c := (1 : ℝ))).sub (hqC.norm_sq ℂ)
  have hhd := hq.deriv.harmonicAt_log_norm hqn
  have hlog : (fun y => Real.log (hyperbolicDensity U y)) =ᶠ[𝓝 x]
      (fun y => (Real.log 2 + Real.log ‖deriv q y‖) - Real.log (s y)) := by
    filter_upwards [he, hsC.continuousAt.eventually_ne (by simp [hs0] : s x ≠ 0),
      hq.deriv.continuousAt.eventually_ne hqn] with y hy hsy hdy
    rw [hy, Real.log_div (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hdy)) hsy,
      Real.log_mul (by norm_num) (norm_ne_zero_iff.mpr hdy)]
  change laplacian (fun y => Real.log (hyperbolicDensity U y)) x = hyperbolicDensity U x ^ 2
  rw [(laplacian_congr_nhds hlog).self_of_nhds]
  have ha : ContDiffAt ℝ 2 (fun y : ℂ => Real.log 2 + Real.log ‖deriv q y‖) x :=
    (contDiffAt_const (c := Real.log 2)).add hhd.1
  have hapos : laplacian (fun y : ℂ => Real.log 2 + Real.log ‖deriv q y‖) x = 0 := by
    change laplacian ((fun _ : ℂ => Real.log 2) + fun y => Real.log ‖deriv q y‖) x = 0
    rw [(contDiffAt_const (c := Real.log 2)).laplacian_add hhd.1, laplacian_const,
      hhd.2.self_of_nhds]
    simp
  change laplacian ((fun y : ℂ => Real.log 2 + Real.log ‖deriv q y‖) -
    fun y => Real.log (s y)) x = _
  rw [ha.laplacian_sub (hsC.log (by simp [hs0])), hapos]
  change 0 - laplacian (fun y => Real.log (1 - ‖q y‖ ^ 2)) x = _
  rw [laplacian_log_disk_denominator hq hq0, he.self_of_nhds]
  simp [hq0]
  ring

end YeChenExp
