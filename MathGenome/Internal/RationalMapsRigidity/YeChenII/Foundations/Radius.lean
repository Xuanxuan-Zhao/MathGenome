import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Radius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter
open D12Complex (DiskPhi DiskPhiInv SphereCoordinate sphereCoordinate)
open scoped Topology

open private holomorphic_restrict holomorphic_id homeChart homeChart_equiv chart_inverse_continuous
  derivative_norm_chosen density_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

namespace YeChenII

open GermSpec RadiusSpec LiftSpec
open DiskSpec (unitDisk sphericalDensity)

private theorem zero_mem_disk : (0 : ℂ) ∈ unitDisk :=
  Metric.mem_ball_self zero_lt_one

private theorem disk_open : IsOpen unitDisk := Metric.isOpen_ball

private theorem disk_preconnected : IsPreconnected unitDisk :=
  (convex_ball (0 : ℂ) 1).isPreconnected

private theorem holContinuous {M N : Model} {U : Set M.Point} {f : M.Point → N.Point}
    (hf : Holomorphic U f) : ContinuousOn f U :=
  fun x hx => ((Germs.holomorphic_iff U f).mp hf |>.2 x hx).1.continuousWithinAt

private theorem holOpen {M N : Model} {U : Set M.Point} {f : M.Point → N.Point}
    (hf : Holomorphic U f) : IsOpen U :=
  ((Germs.holomorphic_iff U f).mp hf).1

private theorem cover_mapsTo {M N : Model} {U : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} (hf : HolomorphicCover U V f) : MapsTo f U V :=
  hf.2.2.1.choose

private theorem disk_mapsTo_component {M : Model} {U : Set M.Point} {f : ℂ → M.Point}
    (hf : Holomorphic (M := .plane) unitDisk f) (hm : MapsTo f unitDisk U) :
    MapsTo f unitDisk (connectedComponentIn U (f 0)) :=
  mapsTo_iff_image_subset.mpr <|
    (disk_preconnected.image f (holContinuous hf)).subset_connectedComponentIn
      (mem_image_of_mem _ zero_mem_disk) (mapsTo_iff_image_subset.mp hm)

private theorem pointed_exists {M : Model} {U : Set M.Point} (hU : Hyperbolic U)
    {x : M.Point} (hx : x ∈ U) : ∃ f, PointedDiskCover U x f := by
  cases M
  · exact hU.2 x hx
  · exact hU.2 x hx

private theorem chosen_radius {M : Model} {U : Set M.Point} {x : M.Point}
    (h : ∃ f, PointedDiskCover U x f) :
    ∃ f, PointedDiskCover U x f ∧ radius U x = derivativeNorm (M := .plane) f 0 := by
  classical
  cases M with
  | plane =>
    change ∃ f, CoverdefsSpec.IsPlanePointedDiskCover U x f ∧
      CoverdefsSpec.planeCoveringRadius U x = ‖deriv f 0‖
    exact ⟨h.choose, h.choose_spec, dite_eq_left h⟩
  | sphere =>
    change ∃ f, CoverdefsSpec.IsPointedDiskCover U x f ∧
      CoverdefsSpec.coveringRadius U x = DiskSpec.planeSphericalDeriv f 0
    exact ⟨h.choose, h.choose_spec, dite_eq_left h⟩

theorem coveringRadius_outside : coveringRadius_outside_type := by
  intro M U x hx
  have h : ¬ ∃ f, PointedDiskCover U x f := fun ⟨_, hf⟩ => hx hf.1
  cases M
  · exact dite_eq_right h
  · exact dite_eq_right h

private theorem derivativeNorm_nonneg {M N : Model} (f : M.Point → N.Point) (x : M.Point) :
    0 ≤ derivativeNorm f x := by
  rw [derivative_norm_chosen]
  exact div_nonneg (mul_nonneg (norm_nonneg _) (density_pos _ _).le) (density_pos _ _).le

private theorem disk_deriv_eq {M : Model} {f g : ℂ → M.Point} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) :
    derivativeNorm (M := .plane) f z = derivativeNorm (M := .plane) g z := by
  cases M
  · exact congrArg norm h.deriv_eq
  · exact D12Complex.SphericalDerivative.sphericalDeriv_congr h

private theorem disk_schwarz_zero {f : ℂ → ℂ} (hf : Holomorphic (M := .plane) (N := .plane) unitDisk f)
    (hm : MapsTo f unitDisk unitDisk) (h0 : f 0 = 0) : ‖deriv f 0‖ ≤ 1 := by
  have h := (diskSchwarzPick f hf hm 0 zero_mem_disk).2
  rw [h0] at h
  simp [SchwarzSpec.diskDensity] at h
  linarith

theorem pointedDiskCover_rotation : pointedDiskCover_rotation_type := by
  intro M U x f g hf hg
  obtain ⟨a, ha, ham, ha0, hga, huniqA⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := M) Lift.unitDisk_simplyConnected hg.2.1 hf.2.1.1
      (cover_mapsTo hf.2.1) zero_mem_disk zero_mem_disk (hg.2.2.trans hf.2.2.symm)
  obtain ⟨b, hb, hbm, hb0, hfb, huniqB⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := M) Lift.unitDisk_simplyConnected hf.2.1 hg.2.1.1
      (cover_mapsTo hg.2.1) zero_mem_disk zero_mem_disk (hf.2.2.trans hg.2.2.symm)
  have hleft : LeftInvOn b a unitDisk := by
    obtain ⟨k, _, _, hk0, _, hu⟩ :=
      Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := M) Lift.unitDisk_simplyConnected hf.2.1 hf.2.1.1
        (cover_mapsTo hf.2.1) zero_mem_disk zero_mem_disk rfl
    have hid := hu id continuous_id.continuousOn (mapsTo_id _) rfl (fun _ _ => rfl)
    have hc := hu (b ∘ a) ((holContinuous hb).comp (holContinuous ha) ham) (hbm.comp ham)
      (by simp [ha0, hb0]) (fun z hz => (hfb (ham hz)).trans (hga hz))
    exact hc.trans hid.symm
  have hright : RightInvOn b a unitDisk := by
    obtain ⟨k, _, _, hk0, _, hu⟩ :=
      Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := M) Lift.unitDisk_simplyConnected hg.2.1 hg.2.1.1
        (cover_mapsTo hg.2.1) zero_mem_disk zero_mem_disk rfl
    have hid := hu id continuous_id.continuousOn (mapsTo_id _) rfl (fun _ _ => rfl)
    have hc := hu (a ∘ b) ((holContinuous ha).comp (holContinuous hb) hbm) (ham.comp hbm)
      (by simp [ha0, hb0]) (fun z hz => (hga (hbm hz)).trans (hfb hz))
    exact hc.trans hid.symm
  obtain ⟨c, hc, he⟩ := (diskAutomorphism_fix_zero a ha0).mp
    ⟨b, ha, hb, ham, hbm, hleft, hright⟩
  exact ⟨c, hc, fun z hz => (congrArg g (he hz).symm).trans (hga hz)⟩

private theorem disk_lift_bound {M : Model} {U : Set M.Point} {x : M.Point}
    {p f : ℂ → M.Point} (hp : PointedDiskCover U x p)
    (hf : Holomorphic (M := .plane) unitDisk f) (hm : MapsTo f unitDisk U)
    (h0 : f 0 = x) :
    derivativeNorm (M := .plane) f 0 ≤ derivativeNorm (M := .plane) p 0 := by
  have hm' := disk_mapsTo_component hf hm
  rw [h0] at hm'
  obtain ⟨g, hg, hgm, hg0, he, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := M) Lift.unitDisk_simplyConnected hp.2.1 hf hm'
      zero_mem_disk zero_mem_disk (hp.2.2.trans h0.symm)
  rw [← disk_deriv_eq (he.eventuallyEq_of_mem (disk_open.mem_nhds zero_mem_disk)),
    Germs.derivative_norm_comp hg hp.2.1.1 hgm zero_mem_disk, hg0]
  exact mul_le_of_le_one_right (derivativeNorm_nonneg (M := .plane) p 0) (disk_schwarz_zero hg hgm hg0)

private theorem id_norm {M : Model} {U : Set M.Point} {f : M.Point → M.Point}
    (hf : Holomorphic U f) {x : M.Point} (hx : x ∈ U) (he : EqOn f id U) :
    derivativeNorm f x = 1 := by
  let c := chosenChart M x
  have hc := Germs.chart_valid M x
  have hfx : f x = x := he hx
  have ht := (chart c).map_source hc
  have hneighborhood : ∀ᶠ z in 𝓝 (chart c x), (chart c).symm z ∈ U := by
    have hcont := chart_inverse_continuous c ht
    apply hcont
    rw [(chart c).left_inv hc]
    exact (holOpen hf).mem_nhds hx
  have htarget : ∀ᶠ z in 𝓝 (chart c x), z ∈ (chart c).target := by
    rw [← homeChart_equiv] at ht ⊢
    exact (homeChart c).open_target.mem_nhds ht
  have he' : coordinateMap c c f =ᶠ[𝓝 (chart c x)] id := by
    filter_upwards [hneighborhood, htarget] with z hz hzt
    exact (congrArg (chart c) (he hz)).trans ((chart c).right_inv hzt)
  rw [Germs.derivative_norm_in_charts c c hf hx hc (hfx.symm ▸ hc), hfx,
    he'.deriv_eq, (hasDerivAt_id _).deriv, norm_one, one_mul]
  exact div_self (density_pos _ _).ne'

private theorem cover_norm_pos {M N : Model} {U : Set M.Point} {V : Set N.Point}
    {p : M.Point → N.Point} (hp : HolomorphicCover U V p) {x : M.Point} (hx : x ∈ U) :
    0 < derivativeNorm p x := by
  obtain ⟨W, Z, g, hW, _, hxW, _, hWU, _, hmap, _, hleft, _, hg⟩ := hp.2.2.2 x hx
  have hpW := holomorphic_restrict hp.1 hW hWU
  have hnorm := Germs.derivative_norm_comp hpW hg hmap hxW
  rw [id_norm (Germs.holomorphic_comp hpW hg hmap) hxW hleft] at hnorm
  exact lt_of_le_of_ne (derivativeNorm_nonneg p x) (fun h => by rw [← h, mul_zero] at hnorm; norm_num at hnorm)

theorem pointedDiskCover_radius : pointedDiskCover_radius_type := by
  intro M U x f hf
  obtain ⟨g, hg, hr⟩ := chosen_radius (M := M) ⟨f, hf⟩
  have hfU := (cover_mapsTo hf.2.1).mono_right (connectedComponentIn_subset U x)
  have hgU := (cover_mapsTo hg.2.1).mono_right (connectedComponentIn_subset U x)
  have he := le_antisymm (disk_lift_bound hf hg.2.1.1 hgU hg.2.2)
    (disk_lift_bound hg hf.2.1.1 hfU hf.2.2)
  exact ⟨hr.trans he, (hr.trans he).symm ▸ cover_norm_pos hf.2.1 zero_mem_disk⟩

theorem coveringRadius_isGreatest : coveringRadius_isGreatest_type := by
  intro M U x hU hx
  obtain ⟨p, hp⟩ := pointed_exists hU hx
  have hr := (pointedDiskCover_radius hp).1
  refine ⟨⟨p, hp.2.1.1, (cover_mapsTo hp.2.1).mono_right
    (connectedComponentIn_subset U x), hp.2.2, hr⟩, ?_⟩
  rintro _ ⟨f, hf, hm, h0, rfl⟩
  exact hr.symm ▸ disk_lift_bound hp hf hm h0

theorem coveringRadius_comp_le : coveringRadius_comp_le_type := by
  intro M N U V p hU hV hp hmap x hx
  obtain ⟨f, hf⟩ := pointed_exists hU hx
  have hfU := (cover_mapsTo hf.2.1).mono_right (connectedComponentIn_subset U x)
  have hd := Germs.derivative_norm_comp hf.2.1.1 hp hfU zero_mem_disk
  rw [hf.2.2, ← (pointedDiskCover_radius hf).1] at hd
  exact (coveringRadius_isGreatest hV (hmap hx)).2
    ⟨p ∘ f, Germs.holomorphic_comp hf.2.1.1 hp hfU, hmap.comp hfU, congrArg p hf.2.2, hd.symm⟩

theorem coveringRadius_comp_eq : coveringRadius_comp_eq_type := by
  intro M N U V p hU hV hp x hx
  apply le_antisymm (coveringRadius_comp_le hU hV hp.1 (cover_mapsTo hp) x hx)
  obtain ⟨g, hg⟩ := pointed_exists hV (cover_mapsTo hp hx)
  have hgV := (cover_mapsTo hg.2.1).mono_right (connectedComponentIn_subset V (p x))
  obtain ⟨f, hf, hfm, hf0, he, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := M) (B := N) Lift.unitDisk_simplyConnected hp hg.2.1.1 hgV
      zero_mem_disk hx hg.2.2.symm
  have hd := Germs.derivative_norm_comp hf hp.1 hfm zero_mem_disk
  rw [hf0, disk_deriv_eq (he.eventuallyEq_of_mem (disk_open.mem_nhds zero_mem_disk)),
    ← (pointedDiskCover_radius hg).1] at hd
  rw [hd]
  exact mul_le_mul_of_nonneg_left
    ((coveringRadius_isGreatest hU hx).2 ⟨f, hf, hfm, hf0, rfl⟩) (derivativeNorm_nonneg p x)

theorem coveringRadius_mono : coveringRadius_mono_type := by
  intro M U V hU hV hUV x
  by_cases hx : x ∈ U
  · obtain ⟨p, hp⟩ := pointed_exists hU hx
    exact (coveringRadius_isGreatest hV (hUV hx)).2
      ⟨p, hp.2.1.1, (cover_mapsTo hp.2.1).mono_right ((connectedComponentIn_subset U x).trans hUV),
        hp.2.2, (pointedDiskCover_radius hp).1⟩
  · rw [coveringRadius_outside hx]
    by_cases hxV : x ∈ V
    · obtain ⟨p, hp⟩ := pointed_exists hV hxV
      exact (pointedDiskCover_radius hp).2.le
    · rw [coveringRadius_outside hxV]

private theorem isCoveringMap_id {X : Type} [TopologicalSpace X] :
    IsCoveringMap (id : X → X) := by
  intro x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
  refine ⟨inferInstance, univ, trivial, isOpen_univ, isOpen_univ, ?_⟩
  exact ⟨(Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩

private theorem inverse_pair_cover {M N : Model} {U : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} {g : N.Point → M.Point}
    (hf : Holomorphic U f) (hg : Holomorphic V g) (hfV : MapsTo f U V)
    (hgU : MapsTo g V U) (hl : LeftInvOn g f U) (hr : RightInvOn g f V) :
    HolomorphicCover U V f := by
  let e : U ≃ₜ V :=
    { toFun := fun x => ⟨f x, hfV x.property⟩
      invFun := fun y => ⟨g y, hgU y.property⟩
      left_inv := fun x => Subtype.ext (hl x.property)
      right_inv := fun y => Subtype.ext (hr y.property)
      continuous_toFun := (holContinuous hf).domRestrict.subtype_mk _
      continuous_invFun := (holContinuous hg).domRestrict.subtype_mk _ }
  refine ⟨hf, holOpen hg, ⟨hfV, e.surjective, ?_⟩, ?_⟩
  · exact isCoveringMap_id.comp_homeomorph e
  · exact fun x hx =>
      ⟨U, V, g, holOpen hf, holOpen hg, hx, hfV hx, subset_rfl, subset_rfl, hfV, hgU, hl, hr, hg⟩

private theorem density_eq {M : Model} (U : Set M.Point) (x : M.Point) :
    metricDensity U x = 2 / radius U x := by
  cases M <;> rfl

private theorem diskPhiInv_norm_deriv {z : ℂ} (hz : z ∈ unitDisk) :
    ‖deriv (DiskPhiInv z) 0‖ = 1 - ‖z‖ ^ 2 := by
  have hgap : 0 < 1 - ‖z‖ ^ 2 := by
    have hn : ‖z‖ < 1 := by simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hz
    nlinarith [norm_nonneg z, mul_pos (sub_pos.mpr hn) (show 0 < 1 + ‖z‖ by positivity)]
  have hderiv : HasDerivAt (DiskPhiInv z) (1 - star z * z) 0 := by
    have hd := ((hasDerivAt_id (0 : ℂ)).add_const z).div
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add
        ((hasDerivAt_id (0 : ℂ)).const_mul (star z))) (by simp)
    convert hd using 1
    · rfl
    · simp [mul_comm]
  have hcast : (1 : ℂ) - (‖z‖ : ℂ) ^ 2 = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by norm_cast
  rw [hderiv.deriv, Complex.star_def, Complex.conj_mul', hcast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hgap]

theorem coveringRadius_liftedDensity : coveringRadius_liftedDensity_type := by
  intro M U x f hf z hz
  obtain ⟨⟨ha, hb, haD, hbD, hl, hr⟩, _, hb0⟩ := diskAutomorphism_normalized z hz
  have hbc : HolomorphicCover (E := .plane) (B := .plane) unitDisk unitDisk (DiskPhiInv z) :=
    inverse_pair_cover hb ha hbD haD hr hl
  have hzC := cover_mapsTo hf.2.1 hz
  have hzU := connectedComponentIn_subset U x hzC
  have hrec : PointedDiskCover U (f z) (f ∘ DiskPhiInv z) := by
    refine ⟨hzU, ?_, congrArg f hb0⟩
    rw [← connectedComponentIn_eq hzC]
    exact Lift.holomorphic_cover_comp hbc hf.2.1
  have he := (pointedDiskCover_radius hrec).1
  have hchain := Germs.derivative_norm_comp hbc.1 hf.2.1.1 hbD zero_mem_disk
  rw [hb0] at hchain
  change _ = _ * ‖deriv (DiskPhiInv z) 0‖ at hchain
  rw [hchain, diskPhiInv_norm_deriv hz] at he
  have hpos := cover_norm_pos hf.2.1 hz
  rw [density_eq, he, div_mul_eq_mul_div, mul_comm (2 : ℝ), mul_div_mul_left _ _ hpos.ne']

private theorem coordinate_pair (c : SphereCoordinate) {U : Set DiskSpec.S}
    (ho : IsOpen U) (hs : U ⊆ (sphereCoordinate c).source) :
    let e := sphereCoordinate c
    Holomorphic (M := .sphere) (N := .plane) U e ∧
      Holomorphic (M := .plane) (N := .sphere) (e '' U) e.symm ∧
      MapsTo e U (e '' U) ∧ MapsTo e.symm (e '' U) U ∧
      LeftInvOn e.symm e U ∧ RightInvOn e.symm e (e '' U) := by
  let e := sphereCoordinate c
  have he : e = (homeChart (M := .sphere) c).toPartialEquiv := (homeChart_equiv (M := .sphere) c).symm
  have hl : LeftInvOn e.symm e U := fun x hx => e.left_inv (hs hx)
  have ht : e '' U ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hs hx)
  have hV : IsOpen (e '' U) := by
    rw [he]
    exact (homeChart (M := .sphere) c).isOpen_image_of_subset_source ho (he ▸ hs)
  refine ⟨?_, ?_, mapsTo_image _ _, ?_, hl, fun z hz => e.right_inv (ht hz)⟩
  · refine (Germs.holomorphic_iff (M := .sphere) (N := .plane) U e).mpr ⟨ho, fun x hx => ⟨?_, ?_⟩⟩
    · rw [he]
      exact (homeChart (M := .sphere) c).continuousAt (he ▸ hs hx)
    · intro a d hax _
      exact (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ id).mp holomorphic_id).2 x trivial).2
        a c hax (hs hx)
  · refine (Germs.holomorphic_iff (M := .plane) (N := .sphere) (e '' U) e.symm).mpr ⟨hV, fun z hz => ⟨?_, ?_⟩⟩
    · exact chart_inverse_continuous (M := .sphere) c (ht hz)
    · intro a d _ hd
      have h := (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ id).mp holomorphic_id).2
        (e.symm z) trivial).2 c d (e.map_target (ht hz)) hd
      change D12Complex.HolomorphicGermAt (fun w => chart d (e.symm w)) (e (e.symm z)) at h
      rw [e.right_inv (ht hz)] at h
      exact h
  · rintro _ ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ U
    simpa only [hl hx] using hx

private theorem coordinate_component (c : SphereCoordinate) {U : Set DiskSpec.S}
    (ho : IsOpen U) (hs : U ⊆ (sphereCoordinate c).source) {x : DiskSpec.S} (hx : x ∈ U) :
    sphereCoordinate c '' connectedComponentIn U x =
      connectedComponentIn (sphereCoordinate c '' U) (sphereCoordinate c x) := by
  let e := sphereCoordinate c
  obtain ⟨hf, hg, hfV, hgU, hl, hr⟩ := coordinate_pair c ho hs
  apply (holContinuous hf).image_connectedComponentIn_subset hx |>.antisymm
  intro z hz
  have hzV := connectedComponentIn_subset _ _ hz
  have hg' := (holContinuous hg).mapsTo_connectedComponentIn (hfV hx) hz
  rw [hl hx] at hg'
  exact ⟨e.symm z, connectedComponentIn_mono _ (mapsTo_iff_image_subset.mp hgU) hg', hr hzV⟩

private theorem coordinate_norm (c : SphereCoordinate) {U : Set DiskSpec.S}
    (hf : Holomorphic (M := .sphere) (N := .plane) U (sphereCoordinate c))
    {x : DiskSpec.S} (hx : x ∈ U) (hc : x ∈ (sphereCoordinate c).source) :
    derivativeNorm (M := .sphere) (N := .plane) (sphereCoordinate c) x =
      1 / sphericalDensity (sphereCoordinate c x) := by
  have ht := (sphereCoordinate c).map_source hc
  have hop : IsOpen (sphereCoordinate c).target := by
    change IsOpen (chart (M := .sphere) c).target
    rw [← homeChart_equiv]
    exact (homeChart (M := .sphere) c).open_target
  have hloc : coordinateMap (M := .sphere) (N := .plane) c () (sphereCoordinate c)
      =ᶠ[𝓝 (sphereCoordinate c x)] id := by
    filter_upwards [hop.mem_nhds ht] with z hz
    exact (sphereCoordinate c).right_inv hz
  rw [Germs.derivative_norm_in_charts (M := .sphere) (N := .plane) c () hf hx hc (mem_univ _)]
  change ‖deriv (coordinateMap (M := .sphere) (N := .plane) c () (sphereCoordinate c)) (sphereCoordinate c x)‖ * 1 /
    sphericalDensity (sphereCoordinate c x) = _
  rw [hloc.deriv_eq, (hasDerivAt_id _).deriv, norm_one, mul_one]

theorem coveringRadius_coordinate : coveringRadius_coordinate_type := by
  intro c U hU hs
  let e := sphereCoordinate c
  let V := e '' U
  obtain ⟨hf, hg, hfV, hgU, hl, hr⟩ := coordinate_pair c hU.1 hs
  have hV : Hyperbolic (M := .plane) V := by
    refine ⟨holOpen hg, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp⟩ := pointed_exists (M := .sphere) hU hx
    let C := connectedComponentIn U x
    obtain ⟨hf', hg', hfV', hgU', hl', hr'⟩ :=
      coordinate_pair c hp.2.1.2.1 ((connectedComponentIn_subset U x).trans hs)
    have hcomp : PointedDiskCover (M := .plane) V (e x) (e ∘ p) := by
      refine ⟨hfV hx, ?_, congrArg e hp.2.2⟩
      rw [← coordinate_component c hU.1 hs hx]
      exact Lift.holomorphic_cover_comp hp.2.1 (inverse_pair_cover hf' hg' hfV' hgU' hl' hr')
    exact ⟨e ∘ p, hcomp⟩
  refine ⟨hV, fun x hx => ?_⟩
  have he := coveringRadius_comp_eq (M := .sphere) (N := .plane) hU hV
    (inverse_pair_cover hf hg hfV hgU hl hr) x hx
  rw [coordinate_norm c hf hx (hs hx), one_div, inv_mul_eq_div] at he
  change CoverdefsSpec.coveringRadius U x / sphericalDensity (e x) =
    CoverdefsSpec.planeCoveringRadius V (e x) at he
  have hinv : e.symm (e x) = x := hl hx
  have hRad : CoverdefsSpec.coveringRadiusIn c U (e x) = CoverdefsSpec.planeCoveringRadius V (e x) := by
    unfold CoverdefsSpec.coveringRadiusIn
    change CoverdefsSpec.coveringRadius U (e.symm (e x)) / sphericalDensity (e x) = _
    rw [hinv]
    exact he
  refine ⟨hRad, ?_⟩
  unfold CoverdefsSpec.hyperbolicDensityIn CoverdefsSpec.hyperbolicDensity CoverdefsSpec.planeHyperbolicDensity
  change 2 / CoverdefsSpec.coveringRadius U (e.symm (e x)) * sphericalDensity (e x) = _
  rw [hinv, ← he]
  rw [div_mul_eq_mul_div, div_div_eq_mul_div]

end YeChenII
