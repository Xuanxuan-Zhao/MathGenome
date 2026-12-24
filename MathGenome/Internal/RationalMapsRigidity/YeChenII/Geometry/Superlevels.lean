import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Superlevels
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.RegularJordan
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.ClassicalBoundaryGeometry
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section

open Set Filter Metric
open scoped Topology ENNReal ContDiff
open D12Complex (SphereCoordinate sphereCoordinate HasNormalizedLogPole)
open D12Complex.HarmonicRemovable

namespace YeChenII

open Harmonic

open private coordinate_open coordinate_continuousAt coordinate_exists from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private chart_mem chartRegion_mono sphere_locallyConnected spherePoleInChart
  sphere_harmonic_sub sphere_harmonic_const sphereContinuousOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

abbrev greenCriticalHeights : SuperlevelsSpec.greenCriticalHeights_type :=
  SuperlevelsSpec.greenCriticalHeights

private theorem mem_superlevel_off_pole {U : Set S} {x y : S} {t : ℝ}
    (ht : 0 ≤ t) (hy : y ≠ x) :
    y ∈ greenSuperlevel U x t ↔ t < sphereGreen U x y := by
  change ENNReal.ofReal t < sphereGreenExtended U x y ↔ _
  rw [sphereGreenExtended_of_ne hy, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]

private theorem pole_mem_superlevel {U : Set S} {x : S} (h : HasSphereGreen U x) (t : ℝ) :
    x ∈ greenSuperlevel U x t := by
  change ENNReal.ofReal t < sphereGreenExtended U x x
  rw [sphereGreenExtended_pole h]
  exact ENNReal.ofReal_lt_top

/-- The real representative diverges on the punctured neighborhood of the pole. -/
private theorem green_tendsto_pole {U : Set S} {x : S} (h : HasSphereGreen U x) :
    Tendsto (sphereGreen U x) (𝓝[≠] x) atTop := by
  obtain ⟨c, hc, r, hr, _, H, hH, he⟩ := (sphereGreen_isLeast h).1.2.2.2.1
  let e := sphereCoordinate c
  have hball : ∀ᶠ y in 𝓝 x, e y ∈ ball (e x) r :=
    coordinate_continuousAt c x hc (ball_mem_nhds _ hr)
  have hsrc : ∀ᶠ y in 𝓝 x, y ∈ e.source := (coordinate_open c).mem_nhds hc
  have hHlim : Tendsto (fun y => H (e y)) (𝓝 x) (𝓝 (H (e x))) :=
    ((hH.2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).comp
      (coordinate_continuousAt c x hc))
  have hd : Tendsto (fun y => e y - e x) (𝓝[≠] x) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hd' : ContinuousAt (fun y => e y - e x) x :=
        (coordinate_continuousAt c x hc).sub continuousAt_const
      simpa only [sub_self] using hd'.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] x ≤ 𝓝 x)
    · filter_upwards [hsrc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hne
      exact sub_ne_zero.mpr (fun eq => hne (e.injOn hy hc eq))
  have hlog := (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).comp hd
  refine tendsto_atTop.mpr fun M => ?_
  have hlow := hHlim.eventually (lt_mem_nhds (show H (e x) - 1 < H (e x) by linarith))
  filter_upwards [hlow.filter_mono nhdsWithin_le_nhds,
    hlog.eventually_le_atBot (H (e x) - 1 - M), hball.filter_mono nhdsWithin_le_nhds,
    hsrc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hyH hylog hyball hySrc hyne
  have heq := he (show e y ∈ ball (e x) r \ {e x} from
    ⟨hyball, fun eq => hyne (e.injOn hySrc hc eq)⟩)
  change H (e y) = sphereGreen U x (e.symm (e y)) + Real.log ‖e y - e x‖ at heq
  rw [e.left_inv hySrc] at heq
  change H (e x) - 1 < H (e y) at hyH
  change Real.log ‖e y - e x‖ ≤ H (e x) - 1 - M at hylog
  linarith

private theorem superlevel_open {U : Set S} {x : S} {t : ℝ}
    (h : HasBoundaryVanishingGreen U x) (ht : 0 ≤ t) :
    IsOpen (greenSuperlevel U x t) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  by_cases hyx : y = x
  · subst y
    have hlarge := (green_tendsto_pole h.1).eventually_gt_atTop t
    rw [nhdsWithin, Filter.eventually_inf_principal] at hlarge
    filter_upwards [hlarge] with y hy
    by_cases heq : y = x
    · exact heq ▸ pole_mem_superlevel h.1 t
    · exact (mem_superlevel_off_pole ht heq).mpr (hy heq)
  · have hy' : y ∈ ({x} : Set S)ᶜ := hyx
    have hcont := (h.2 y hy').continuousAt (isOpen_compl_iff.mpr isClosed_singleton |>.mem_nhds hy')
    filter_upwards [(isOpen_compl_iff.mpr isClosed_singleton).mem_nhds hy',
      hcont.eventually (lt_mem_nhds ((mem_superlevel_off_pole ht hyx).mp hy))] with z hz hz'
    exact (mem_superlevel_off_pole ht hz).mpr hz'

private theorem superlevel_closure_bound {U : Set S} {x : S} {t : ℝ}
    (h : HasBoundaryVanishingGreen U x) (ht : 0 ≤ t) {y : S}
    (hy : y ∈ closure (greenSuperlevel U x t)) (hyx : y ≠ x) :
    t ≤ sphereGreen U x y := by
  by_contra! hn
  have hy' : y ∈ ({x} : Set S)ᶜ := hyx
  have hopen : IsOpen ({x} : Set S)ᶜ := isClosed_singleton.isOpen_compl
  have hcont := (h.2 y hy').continuousAt (hopen.mem_nhds hy')
  have hb : {z | z ≠ x ∧ sphereGreen U x z < t} ∈ 𝓝 y := by
    filter_upwards [hopen.mem_nhds hy', hcont.eventually (gt_mem_nhds hn)] with z hz hz'
    exact ⟨hz, hz'⟩
  obtain ⟨z, hz, hzV⟩ := mem_closure_iff_nhds.mp hy _ hb
  exact hz.2.not_gt ((mem_superlevel_off_pole ht hz.1).mp hzV)

private theorem sphere_harmonic_restrict {W V : Set S} {u : S → ℝ}
    (hu : SphereHarmonicOn V u) (hW : IsOpen W) (hsub : W ⊆ V) :
    SphereHarmonicOn W u :=
  ⟨hW, fun c => harmonicOn_mono (hu.2 c) (chartRegionOpen W hW c) (chartRegion_mono c hsub)⟩

private theorem closure_component_inter_subset {W : Set S} {y : S} (hy : y ∈ W) :
    closure (connectedComponentIn W y) ∩ W ⊆ connectedComponentIn W y := by
  intro p hp
  rw [connectedComponentIn_eq_image hy] at hp ⊢
  have hcl := (isClosed_connectedComponent (x := (⟨y, hy⟩ : W))).closure_eq
  have hm : (⟨p, hp.2⟩ : W) ∈ closure (connectedComponent (⟨y, hy⟩ : W)) := by
    rw [closure_subtype]
    exact hp.1
  rw [hcl] at hm
  exact ⟨⟨p, hp.2⟩, hm, rfl⟩

theorem greenSuperlevel_domain : SuperlevelsSpec.greenSuperlevel_domain_type := by
  intro U x t h ht
  let : LocallyConnectedSpace S := sphere_locallyConnected
  let V := greenSuperlevel U x t
  have hx := pole_mem_superlevel h.1 t
  have hV := superlevel_open h ht.le
  have hcl : closure V ⊆ connectedComponentIn U x := by
    intro y hy
    by_contra hn
    have hyx : y ≠ x := fun he => hn (he.symm ▸ mem_connectedComponentIn h.1.2.1)
    have hb := superlevel_closure_bound h ht.le hy hyx
    rw [sphereGreen_eq_zero (fun hp => hn hp.1)] at hb
    exact ht.not_ge hb
  refine ⟨hx, hV, ?_, isClosed_closure.isCompact, hcl⟩
  have hv : V ⊆ connectedComponentIn V x := by
    intro y hy
    by_contra hn
    let C := connectedComponentIn V y
    have hyC : y ∈ C := mem_connectedComponentIn hy
    have hCx : x ∉ C := fun hxC => hn (connectedComponentIn_eq hxC ▸ hyC)
    have hCo : IsOpen C := hV.connectedComponentIn
    have hfr (z : S) (hz : z ∈ frontier C) : z ∉ V := by
      intro hzV
      have hzC := closure_component_inter_subset hy ⟨frontier_subset_closure hz, hzV⟩
      exact hz.2 (hCo.interior_eq.symm ▸ hzC)
    have hsub : C ⊆ connectedComponentIn U x \ {x} :=
      fun z hz => ⟨hcl (subset_closure (connectedComponentIn_subset V y hz)),
        fun he => hCx (he ▸ hz)⟩
    have hh := sphere_harmonic_restrict (sphereGreen_isLeast h.1).1.2.2.1 hCo hsub
    have hmax := sphereBoundaryMaximum C (sphereGreen U x) t
      (isConnected_connectedComponentIn_iff.mpr hy) (fun he => hCx (he.symm ▸ mem_univ x)) hh
    have hbound : ∀ z ∈ frontier C, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ q in 𝓝[C] z, sphereGreen U x q ≤ t + ε := by
      intro z hz ε hε
      have hzV := hfr z hz
      have hzx : z ≠ x := fun he => hzV (he.symm ▸ hx)
      have hzle : sphereGreen U x z ≤ t :=
        le_of_not_gt (fun hgt => hzV ((mem_superlevel_off_pole ht.le hzx).mpr hgt))
      have hz' : z ∈ ({x} : Set S)ᶜ := hzx
      have hc := (h.2 z hz').continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hz')
      exact (hc.eventually (gt_mem_nhds (by linarith : sphereGreen U x z < t + ε))).filter_mono
        nhdsWithin_le_nhds |>.mono (fun _ hq => hq.le)
    exact ((mem_superlevel_off_pole ht.le (hsub hyC).2).mp hy).not_ge (hmax hbound y hyC)
  change IsConnected V
  rw [Set.Subset.antisymm hv (connectedComponentIn_subset V x)]
  exact isConnected_connectedComponentIn_iff.mpr hx

open private restrict_pole from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

private theorem positive_green_difference_bounded {V : Set S} {x : S} {u v : S → ℝ}
    (hu : IsSpherePositiveGreen V x u) (hv : IsSpherePositiveGreen V x v) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝[V \ {x}] x, |u y - v y| ≤ M := by
  obtain ⟨c, hc⟩ := coordinate_exists x
  let e := sphereCoordinate c
  obtain ⟨r, hr, _, H, hH, he⟩ := spherePoleInChart hu.1 hu.2.1 hu.2.2.2.1 hc
  obtain ⟨s, hs, _, K, hK, ke⟩ := spherePoleInChart hv.1 hv.2.1 hv.2.2.2.1 hc
  have hcont : ContinuousAt (fun y => H (e y) - K (e y)) x :=
    ((hH.2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).comp
      (coordinate_continuousAt c x hc)).sub
    ((hK.2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hs))).comp
      (coordinate_continuousAt c x hc))
  refine ⟨|H (e x) - K (e x)| + 1, ?_⟩
  have hb := hcont.abs.eventually
    (gt_mem_nhds (show |H (e x) - K (e x)| < |H (e x) - K (e x)| + 1 by linarith))
  have hf := coordinate_continuousAt c x hc
  have hbr : ∀ᶠ y in 𝓝 x, e y ∈ ball (e x) r := hf (ball_mem_nhds _ hr)
  have hbs : ∀ᶠ y in 𝓝 x, e y ∈ ball (e x) s := hf (ball_mem_nhds _ hs)
  have hsrc : ∀ᶠ y in 𝓝 x, y ∈ e.source := (coordinate_open c).mem_nhds hc
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,
    hbr.filter_mono nhdsWithin_le_nhds,
    hbs.filter_mono nhdsWithin_le_nhds,
    hsrc.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hb' hby hcy hey hy
  have hne : e y ∉ {e x} := fun heq => hy.2 (e.injOn hey hc (mem_singleton_iff.mp heq))
  have h1 := he (show e y ∈ ball (e x) r \ {e x} from ⟨hby, hne⟩)
  have h2 := ke (show e y ∈ ball (e x) s \ {e x} from ⟨hcy, hne⟩)
  change H (e y) = u (e.symm (e y)) + Real.log ‖e y - e x‖ at h1
  change K (e y) = v (e.symm (e y)) + Real.log ‖e y - e x‖ at h2
  rw [e.left_inv hey] at h1 h2
  have heq : u y - v y = H (e y) - K (e y) := by linarith
  rw [heq]
  exact hb'.le

private theorem least_positive_of_boundary_limit {V : Set S} {x : S} {u : S → ℝ}
    (hconn : IsConnected V) (hproper : V ≠ univ) (hu : IsSpherePositiveGreen V x u)
    (hbound : ∀ z ∈ frontier V, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[V] z, u y ≤ ε) :
    IsSphereLeastPositiveGreen V x u := by
  refine ⟨hu, fun v hv y hy => ?_⟩
  have hdiff := sphere_harmonic_sub hu.2.2.1 hv.2.2.1
  obtain ⟨w, hw, heq, _⟩ :=
    sphereRemovable V x (fun y => u y - v y) hu.1 hu.2.1 hdiff
      (positive_green_difference_bounded hu hv)
  have hboundary : ∀ z ∈ frontier V, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ q in 𝓝[V] z, w q ≤ 0 + ε := by
    intro z hz ε hε
    have hzx : z ∈ ({x} : Set S)ᶜ := by
      intro he
      exact hz.2 (hu.1.interior_eq.symm ▸ (he ▸ hu.2.1))
    have hnear : ∀ᶠ q in 𝓝 z, q ≠ x := isClosed_singleton.isOpen_compl.mem_nhds hzx
    filter_upwards [hbound z hz ε hε, self_mem_nhdsWithin,
      hnear.filter_mono nhdsWithin_le_nhds] with q hq hqV hqx
    have hq' : q ∈ V \ {x} := ⟨hqV, hqx⟩
    have hvpos := hv.2.2.2.2 q hq'
    have hval := heq hq'
    change w q = u q - v q at hval
    linarith
  have hle := sphereBoundaryMaximum V w 0 hconn hproper hw hboundary y hy.1
  have hval := heq hy
  change w y = u y - v y at hval
  linarith

private theorem punctured_sphere_connected (x : S) :
    IsConnected ((univ : Set S) \ {x}) := by
  rw [Set.sdiff_eq_compl_inter, inter_univ]
  change IsConnected ({x} : Set (OnePoint ℂ))ᶜ
  induction x using OnePoint.rec with
  | infty =>
    rw [← OnePoint.compl_range_coe, compl_compl, ← image_univ]
    exact isConnected_univ.image _ OnePoint.continuous_coe.continuousOn
  | coe a =>
    let B : Set (OnePoint ℂ) := range ((↑) : ℂ → OnePoint ℂ)
    have he : ((↑) : ℂ → OnePoint ℂ) '' ({a} : Set ℂ)ᶜ = B ∩ {(a : OnePoint ℂ)}ᶜ := by
      ext q
      change q ∈ ((↑) : ℂ → OnePoint ℂ) '' ({a} : Set ℂ)ᶜ ↔
        q ∈ B ∧ q ≠ (a : OnePoint ℂ)
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, rfl⟩, fun h => hz (OnePoint.coe_injective h)⟩
      · rintro ⟨⟨z, rfl⟩, hz⟩
        exact ⟨z, fun h => hz (congrArg ((↑) : ℂ → OnePoint ℂ) h), rfl⟩
    have hc := (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) a).image _ OnePoint.continuous_coe.continuousOn
    rw [he] at hc
    refine hc.subset_closure inter_subset_right ?_
    rw [inter_comm]
    exact OnePoint.denseRange_coe.open_subset_closure_inter isClosed_singleton.isOpen_compl

theorem greenSuperlevel_kernel : SuperlevelsSpec.greenSuperlevel_kernel_type := by
  classical
  intro U x t h ht
  let V := greenSuperlevel U x t
  let W := connectedComponentIn U x
  let G := sphereGreen U x
  let u := fun y => G y - t
  obtain ⟨hx, hV, hconn, _, hcl⟩ := greenSuperlevel_domain U x t h ht
  have hsub : V ⊆ W := fun _ hz => hcl (subset_closure hz)
  have heqV : connectedComponentIn V x = V := hconn.isPreconnected.connectedComponentIn hx
  have hG := (sphereGreen_isLeast h.1).1
  have hh : SphereHarmonicOn (V \ {x}) u :=
    sphere_harmonic_sub
      (sphere_harmonic_restrict hG.2.2.1 (hV.sdiff isClosed_singleton)
        (fun _ hz => ⟨hsub hz.1, hz.2⟩))
      (sphere_harmonic_const _ (hV.sdiff isClosed_singleton) t)
  have hp : HasSphereLogPole V x u := by
    obtain ⟨c, hc, hp⟩ := hG.2.2.2.1
    obtain ⟨r, hr, hsub', H, hH, he⟩ :=
      restrict_pole hp (chartRegionOpen V hV c) (chart_mem hx hc)
    refine ⟨c, hc, r, hr, hsub', fun z => H z - t,
      harmonicOn_sub hH ((sphere_harmonic_const V hV t).2 c |> fun hh =>
        harmonicOn_mono hh isOpen_ball hsub'), ?_⟩
    intro z hz
    have heq := he hz
    change H z = G ((sphereCoordinate c).symm z) + _ at heq
    change H z - t = G ((sphereCoordinate c).symm z) - t + _
    linarith
  have hu : IsSpherePositiveGreen V x u :=
    ⟨hV, hx, hh, hp, fun y hy => sub_pos.mpr ((mem_superlevel_off_pole ht.le hy.2).mp hy.1)⟩
  have hproper : V ≠ univ := by
    intro hVu
    have hGall : SphereHarmonicOn (univ \ {x}) G :=
      sphere_harmonic_restrict hG.2.2.1 (isOpen_univ.sdiff isClosed_singleton)
        (fun y hy => ⟨hsub (hVu.symm ▸ hy.1), hy.2⟩)
    -- On the whole sphere the positive kernel would attain its minimum off the pole.
    obtain ⟨y, hy⟩ : ∃ y : S, y ≠ x := exists_ne x
    let K : Set S := {z | z ≠ x ∧ G z ≤ G y}
    have hyK : y ∈ K := ⟨hy, le_rfl⟩
    have hxK : x ∉ closure K := by
      have hb := (green_tendsto_pole h.1).eventually_gt_atTop (G y)
      rw [nhdsWithin, Filter.eventually_inf_principal] at hb
      intro hc
      obtain ⟨z, hz, hzK⟩ := mem_closure_iff_nhds.mp hc _ hb
      exact hzK.2.not_gt (hz hzK.1)
    have hne : closure K ⊆ ({x} : Set S)ᶜ := fun _ hz he => hxK (he ▸ hz)
    obtain ⟨z, hz, hmin⟩ := isClosed_closure.isCompact.exists_isMinOn
      ⟨y, subset_closure hyK⟩ (h.2.mono hne)
    have hmin' : ∀ q : S, q ≠ x → G z ≤ G q := by
      intro q hq
      by_cases hqy : G q ≤ G y
      · exact hmin (subset_closure (show q ∈ K from ⟨hq, hqy⟩))
      · exact (hmin (subset_closure hyK)).trans (le_of_not_ge hqy)
    -- Use the minimum principle locally, then connectedness of the punctured sphere.
    have hconn' := punctured_sphere_connected x
    have hneg := sphere_harmonic_sub (sphere_harmonic_const _ hGall.1 0) hGall
    have hin := sphereStrongMaximum _ _ hconn' hneg z ⟨mem_univ _, hne hz⟩
      (fun q hq => by have hh := hmin' q hq.2; change 0 - G q ≤ 0 - G z; linarith)
    have hpole := (green_tendsto_pole h.1).eventually_gt_atTop (G z)
    have := hpole.and self_mem_nhdsWithin
    obtain ⟨q, hq, hqx⟩ := this.exists
    have he := hin q ⟨mem_univ _, hqx⟩
    change 0 - G q = 0 - G z at he
    linarith
  have hlim : ∀ z ∈ frontier V, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[V] z, u y ≤ ε := by
    intro z hz ε hε
    have hzV : z ∉ V := fun hmem => hz.2 (hV.interior_eq.symm ▸ hmem)
    have hzx : z ≠ x := fun he => hzV (he.symm ▸ hx)
    have hzle : G z ≤ t :=
      le_of_not_gt (fun hgt => hzV ((mem_superlevel_off_pole ht.le hzx).mpr hgt))
    have hz' : z ∈ ({x} : Set S)ᶜ := hzx
    have hc := (h.2 z hz').continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hz')
    have hb := hc.eventually (gt_mem_nhds (by linarith : G z < t + ε))
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds] with q hq
    change G q < t + ε at hq
    dsimp [u]
    linarith
  have hleast := least_positive_of_boundary_limit hconn hproper hu hlim
  have hl : IsSphereLeastPositiveGreen (connectedComponentIn V x) x u := heqV.symm ▸ hleast
  have hhas : HasSphereGreen V x := ⟨hV, hx, ⟨u, hl⟩⟩
  have hvalue : sphereGreen V x = greenAboveHeight U x t := by
    funext y
    by_cases hy : y ∈ connectedComponentIn V x \ {x}
    · have hval := sphereGreen_eqOn_of_isLeast hhas hl hy
      have hyV : y ∈ V := heqV ▸ hy.1
      have hpos := (mem_superlevel_off_pole ht.le hy.2).mp hyV
      simpa only [EnergySpec.greenAboveHeight, u, G, max_eq_left (sub_nonneg.mpr hpos.le)] using hval
    · rw [sphereGreen_eq_zero hy]
      change 0 = max (G y - t) 0
      by_cases hye : y = x
      · subst y
        rw [show G x = 0 from sphereGreen_eq_zero (fun hp => hp.2 rfl)]
        simp [ht.le]
      · have hyV : y ∉ V := fun hmem => hy ⟨heqV.symm ▸ hmem, hye⟩
        have hn := le_of_not_gt (fun hgt => hyV ((mem_superlevel_off_pole ht.le hye).mpr hgt))
        exact (max_eq_right (sub_nonpos.mpr hn)).symm
  refine ⟨⟨hhas, ?_⟩, hvalue, ?_⟩
  · change ContinuousOn (sphereGreen V x) ({x}ᶜ)
    rw [hvalue]
    exact (h.2.sub continuousOn_const).sup continuousOn_const
  · funext y
    change sphereGreenExtended V x y = if y = x then ⊤ else ENNReal.ofReal (greenAboveHeight U x t y)
    by_cases hy : y = x
    · subst y
      simp [sphereGreenExtended_pole hhas]
    · simp [hy, sphereGreenExtended_of_ne hy, hvalue]


private theorem locally_constant_image_countable {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {K : Set X} {g : X → ℝ}
    (h : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, w ∈ K → g w = g z) :
    (g '' K).Countable := by
  classical
  have hb (t : ℝ) (ht : t ∈ g '' K) :
      ∃ B ∈ TopologicalSpace.countableBasis X,
        (B ∩ K).Nonempty ∧ ∀ w ∈ B ∩ K, g w = t := by
    obtain ⟨z, hz, rfl⟩ := ht
    obtain ⟨B, hB, hzB, hs⟩ :=
      (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp (h z hz)
    exact ⟨B, hB, ⟨z, hzB, hz⟩, fun w hw => hs hw.1 hw.2⟩
  choose B hB hne hval using hb
  let F : g '' K → TopologicalSpace.countableBasis X := fun t => ⟨B t t.2, hB t t.2⟩
  have hF : Function.Injective F := by
    intro t s he
    obtain ⟨w, hw⟩ := hne t t.2
    have hEq : B t t.2 = B s s.2 := congrArg Subtype.val he
    apply Subtype.ext
    exact (hval t t.2 w hw).symm.trans (hval s s.2 w (hEq ▸ hw))
  exact Set.countable_coe_iff.mp hF.countable

private theorem realPart_fderiv_eq_zero_iff {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    fderiv ℝ (fun w => (f w).re) z = 0 ↔ deriv f z = 0 := by
  have hd := (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hreal := Complex.reCLM.hasFDerivAt.comp z hd
  change HasFDerivAt (fun w => (f w).re) _ z at hreal
  rw [hreal.fderiv]
  constructor
  · intro he
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) he
    have hI := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) he
    simp [Complex.mul_re] at h1 hI
    exact Complex.ext (by simpa using h1) (by simpa using hI)
  · intro he
    simp [he]

private theorem chart_critical_values_countable {W : Set S} {u : S → ℝ}
    (hu : SphereHarmonicOn W u) (c : SphereCoordinate) :
    ((u ∘ (sphereCoordinate c).symm) ''
      {z ∈ sphereChartRegion c W | fderiv ℝ (u ∘ (sphereCoordinate c).symm) z = 0}).Countable := by
  let g := u ∘ (sphereCoordinate c).symm
  let K := {z ∈ sphereChartRegion c W | fderiv ℝ g z = 0}
  apply locally_constant_image_countable (K := K)
  intro z hz
  obtain ⟨r, hr, _, v, _, hv⟩ := sphereLocalConjugate W u hu c z hz.1
  let f : ℂ → ℂ := fun w => (g w : ℂ) + Complex.I * (v w : ℂ)
  have hf : D12Complex.HolomorphicOn (ball z r) f := hv
  have hreal : (fun w => (f w).re) = g := by
    funext w
    simp [f, Complex.mul_re]
  have hdiff : DifferentiableOn ℂ f (ball z r) :=
    fun w hw => (hf.2 w hw).differentiableWithinAt
  have hana := hdiff.analyticOnNhd isOpen_ball z (mem_ball_self hr)
  rcases hana.deriv.eventually_eq_zero_or_eventually_ne_zero with hzero | hisol
  · have hb : ball z r ∈ 𝓝 z := ball_mem_nhds z hr
    have hi : ball z r ∩ {w | deriv f w = 0} ∈ 𝓝 z := inter_mem hb hzero
    obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hi
    have hconst : EqOn f (fun _ => f z) (ball z s) := by
      refine isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
        (fun w hw => (hf.2 w (hsub hw).1).differentiableWithinAt)
        (differentiableOn_const _) ?_ (mem_ball_self hs) rfl
      intro w hw
      rw [deriv_const]
      exact (hsub hw).2
    filter_upwards [ball_mem_nhds z hs] with w hw _
    change g w = g z
    rw [← hreal]
    exact congrArg Complex.re (hconst hw)
  · rw [nhdsWithin, Filter.eventually_inf_principal] at hisol
    filter_upwards [hisol, ball_mem_nhds z hr] with w hw hwball hwK
    by_cases hwz : w = z
    · rw [hwz]
    · have hcrit := (realPart_fderiv_eq_zero_iff (hf.2 w hwball)).mp
        (by rw [hreal]; exact hwK.2)
      exact (hw hwz hcrit).elim

theorem greenCriticalHeights_countable : SuperlevelsSpec.greenCriticalHeights_countable_type := by
  intro U x h
  let W := connectedComponentIn U x \ {x}
  let G := sphereGreen U x
  have hh : SphereHarmonicOn W G := (sphereGreen_isLeast h.1).1.2.2.1
  let F := fun c : SphereCoordinate => (G ∘ (sphereCoordinate c).symm) ''
      {z ∈ sphereChartRegion c W | fderiv ℝ (G ∘ (sphereCoordinate c).symm) z = 0}
  have hF : ∀ c, (F c).Countable := fun c => chart_critical_values_countable hh c
  apply ((hF .finite).union (hF .reciprocal)).mono
  rintro t ⟨y, hy, hval, c, hc, hd⟩
  have he := (sphereCoordinate c).left_inv hc
  have hm : t ∈ F c := ⟨sphereCoordinate c y, ⟨chart_mem hy hc, hd⟩,
    by simpa only [Function.comp_apply, he] using hval⟩
  cases c
  · exact Or.inl hm
  · exact Or.inr hm

theorem greenRegularHeights_approach : SuperlevelsSpec.greenRegularHeights_approach_type := by
  classical
  intro U x M h _
  let C := greenCriticalHeights U x
  have hd : Dense Cᶜ := (greenCriticalHeights_countable U x h).dense_compl ℝ
  have hnext (b : ℝ) (hb : M < b) : ∃ t : ℝ, t ∈ Ioo M b ∧ t ∉ C := by
    obtain ⟨t, ht, htn⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hb)
    exact ⟨t, ht, htn⟩
  let next (b : Set.Ioi M) (n : ℕ) : Set.Ioi M :=
    let w := hnext (min b.1 (M + 1 / ((n : ℝ) + 1)))
      (lt_min b.2 (lt_add_of_pos_right M (by positivity)))
    ⟨w.choose, w.choose_spec.1.1⟩
  let start := hnext (M + 1) (by linarith)
  let a : ℕ → Set.Ioi M := Nat.rec ⟨start.choose, start.choose_spec.1.1⟩
    (fun n a => next a (n + 1))
  have hstep (n : ℕ) :
      (a (n + 1)).val < min (a n).val (M + 1 / (((n + 1 : ℕ) : ℝ) + 1)) ∧
        (a (n + 1)).val ∉ C := by
    let hb : M < min (a n).val (M + 1 / (((n + 1 : ℕ) : ℝ) + 1)) :=
      lt_min (a n).2 (lt_add_of_pos_right M (by positivity))
    exact ⟨(hnext _ hb).choose_spec.1.2, (hnext _ hb).choose_spec.2⟩
  refine ⟨fun n => (a n).val, strictAnti_nat_of_succ_lt (fun n => (lt_min_iff.mp (hstep n).1).1),
    ?_, fun n => ⟨(a n).2, ?_⟩⟩
  · have hlim : Tendsto (fun n : ℕ => M + 1 / ((n : ℝ) + 1)) atTop (𝓝 M) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := M)).add tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => (a n).2.le)
    intro n
    cases n with
    | zero => simpa [a] using start.choose_spec.1.2.le
    | succ n => exact (lt_min_iff.mp (hstep n).1).2.le
  · cases n with
    | zero => exact start.choose_spec.2
    | succ n => exact (hstep n).2


open private coordinate_inverse_continuous from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

theorem greenRegularSuperlevel_frontier_eq {U : Set S} {x : S} {t : ℝ}
    (h : HasBoundaryVanishingGreen U x) (ht : 0 < t) (hreg : t ∉ greenCriticalHeights U x) :
    frontier (greenSuperlevel U x t) =
      {y ∈ connectedComponentIn U x \ {x} | sphereGreen U x y = t} := by
  let V := greenSuperlevel U x t
  obtain ⟨hx, hV, _, _, hcl⟩ := greenSuperlevel_domain U x t h ht
  ext y
  constructor
  · intro hy
    have hycl := frontier_subset_closure hy
    have hyV : y ∉ V := fun hz => hy.2 (hV.interior_eq.symm ▸ hz)
    have hyx : y ≠ x := fun he => hyV (he.symm ▸ hx)
    have hge := superlevel_closure_bound h ht.le hycl hyx
    have hle := le_of_not_gt (fun hh => hyV ((mem_superlevel_off_pole ht.le hyx).mpr hh))
    exact ⟨⟨hcl hycl, hyx⟩, le_antisymm hle hge⟩
  · rintro ⟨hy, hval⟩
    have hyV : y ∉ V := fun hh => (lt_irrefl t) (hval ▸ (mem_superlevel_off_pole ht.le hy.2).mp hh)
    change y ∈ closure V \ interior V
    refine ⟨?_, fun hh => hyV (interior_subset hh)⟩
    by_contra hc
    obtain ⟨c, hcy⟩ := coordinate_exists y
    let e := sphereCoordinate c
    have hy' : y ∈ Vᶜ := hyV
    have hys : e.symm (e y) = y := e.left_inv hcy
    have hh : ∀ᶠ z in 𝓝 (e y), e.symm z ∈ Vᶜ := by
      have hno : ∀ᶠ p in 𝓝 y, p ∈ (closure V)ᶜ :=
        isClosed_closure.isOpen_compl.mem_nhds hc
      have hd : Tendsto e.symm (𝓝 (e y)) (𝓝 (e.symm (e y))) :=
        (coordinate_inverse_continuous c).continuousAt.tendsto
      have hc' : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by rwa [hys] at hd
      exact (hc'.eventually hno).mono (fun _ hp hz => hp (subset_closure hz))
    have hmax : IsLocalMax (sphereGreen U x ∘ e.symm) (e y) := by
      apply Filter.Eventually.mono hh
      intro z hz
      change sphereGreen U x (e.symm z) ≤ sphereGreen U x (e.symm (e y))
      rw [hys, hval]
      by_contra! hgt
      by_cases he : e.symm z = x
      · exact hz (he.symm ▸ hx)
      · exact hz ((mem_superlevel_off_pole ht.le he).mpr hgt)
    exact hreg ⟨y, hy, hval, c, hcy, hmax.fderiv_eq_zero⟩


private theorem level_connected_neighborhood {W : Set S} {u : S → ℝ}
    (hu : SphereHarmonicOn W u) {y : S} (hy : y ∈ W) {c : SphereCoordinate}
    (hc : y ∈ (sphereCoordinate c).source)
    (hreg : fderiv ℝ (u ∘ (sphereCoordinate c).symm) (sphereCoordinate c y) ≠ 0)
    {O : Set S} (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ N : Set S, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧
      IsPreconnected (N ∩ {p ∈ W | u p = u y}) := by
  let e := sphereCoordinate c
  let z := e y
  let g := u ∘ e.symm
  have hz := chart_mem hy hc
  obtain ⟨r, hr, hsub, v, _, hv⟩ := sphereLocalConjugate W u hu c z hz
  let f : ℂ → ℂ := fun w => (g w : ℂ) + Complex.I * (v w : ℂ)
  have hf : D12Complex.HolomorphicOn (ball z r) f := hv
  have hreal : (fun w => (f w).re) = g := by
    funext w
    simp [f, Complex.mul_re]
  have hd : DifferentiableOn ℂ f (ball z r) := fun w hw =>
    (hf.2 w hw).differentiableWithinAt
  have ha := hd.analyticOnNhd isOpen_ball z (mem_ball_self hr)
  have hne : deriv f z ≠ 0 := fun he => hreg (by
    change fderiv ℝ g z = 0
    rw [← hreal]
    exact (realPart_fderiv_eq_zero_iff ha.differentiableAt).mpr he)
  let L : ℂ ≃L[ℂ] ℂ := .unitsEquivAut ℂ (.mk0 _ hne)
  have hs : HasStrictFDerivAt f L.toContinuousLinearMap z := ha.hasStrictDerivAt
  let P := hs.toOpenPartialHomeomorph f
  have hzP : z ∈ P.source := hs.mem_toOpenPartialHomeomorph_source
  have hfP : (P : ℂ → ℂ) = f := hs.toOpenPartialHomeomorph_coe
  have htarget : f z ∈ P.target := hs.image_mem_toOpenPartialHomeomorph_target
  have hleft : P.symm (f z) = z := by
    rw [← hfP]
    exact P.left_inv hzP
  have hcont : ContinuousAt P.symm (f z) := P.symm.continuousAt htarget
  have hyz : e.symm z = y := e.left_inv hc
  have hN : {w | w ∈ P.target ∧ P.symm w ∈ ball z r ∧ e.symm (P.symm w) ∈ O} ∈ 𝓝 (f z) := by
    have hb : ∀ᶠ w in 𝓝 (f z), P.symm w ∈ ball z r :=
      hcont (by rw [hleft]; exact ball_mem_nhds z hr)
    have ho : ∀ᶠ w in 𝓝 (f z), e.symm (P.symm w) ∈ O := by
      apply ((coordinate_inverse_continuous c).continuousAt.comp hcont)
      rw [Function.comp_apply, hleft, hyz]
      exact hO.mem_nhds hyO
    filter_upwards [P.open_target.eventually_mem htarget, hb, ho] with w hw hwb hwo
    exact ⟨hw, hwb, hwo⟩
  obtain ⟨s, hs', hsmall⟩ := Metric.mem_nhds_iff.mp hN
  let B := ball (f z) s
  let A := P.source ∩ P ⁻¹' B
  let N := e.source ∩ e ⁻¹' A
  have hAo : IsOpen A := P.continuousOn.isOpen_inter_preimage P.open_source isOpen_ball
  have hecont : ContinuousOn e e.source :=
    fun q hq => (coordinate_continuousAt c q hq).continuousWithinAt
  have hyN : y ∈ N := ⟨hc, hzP, by rw [hfP]; exact mem_ball_self hs'⟩
  have hNsub : N ⊆ O := by
    intro p hp
    have h := hsmall hp.2.2
    have h' := h.2.2
    rw [P.left_inv hp.2.1, e.left_inv hp.1] at h'
    exact h'
  refine ⟨N, hecont.isOpen_inter_preimage (coordinate_open c) hAo, hyN, hNsub, ?_⟩
  let D := B ∩ Complex.reCLM ⁻¹' {u y}
  have hD : Convex ℝ D := (convex_ball _ _).inter ((convex_singleton _).linear_preimage _)
  have hDS : D ⊆ P.target := fun _ hw => (hsmall hw.1).1
  have himage : (e.symm ∘ P.symm) '' D = N ∩ {p ∈ W | u p = u y} := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h := hsmall hw.1
      have hzr := hsub h.2.1
      have hright := e.right_inv hzr.1
      refine ⟨⟨e.map_target hzr.1, ?_⟩, hzr.2, ?_⟩
      · change e (e.symm (P.symm w)) ∈ A
        rw [hright]
        exact ⟨P.map_target h.1, by change P (P.symm w) ∈ B; rw [P.right_inv h.1]; exact hw.1⟩
      · have hre := congrFun hreal (P.symm w)
        change (f (P.symm w)).re = u (e.symm (P.symm w)) at hre
        rw [← hfP, P.right_inv h.1] at hre
        exact hre.symm.trans hw.2
    · rintro ⟨hp, _, hval⟩
      refine ⟨P (e p), ⟨hp.2.2, ?_⟩, ?_⟩
      · change (P (e p)).re = u y
        rw [hfP, congrFun hreal (e p)]
        simpa only [g, Function.comp_apply, e.left_inv hp.1] using hval
      · change e.symm (P.symm (P (e p))) = p
        rw [P.left_inv hp.2.1, e.left_inv hp.1]
  rw [← himage]
  exact hD.isPreconnected.image _ ((coordinate_inverse_continuous c).comp_continuousOn
    (P.continuousOn_symm.mono hDS))

private theorem regular_level_locallyConnected {W : Set S} {u : S → ℝ} {t : ℝ}
    (hu : SphereHarmonicOn W u)
    (hreg : ∀ y ∈ {p ∈ W | u p = t}, ∀ c : SphereCoordinate,
      y ∈ (sphereCoordinate c).source →
        fderiv ℝ (u ∘ (sphereCoordinate c).symm) (sphereCoordinate c y) ≠ 0) :
    LocallyConnectedSpace {p ∈ W | u p = t} := by
  let K : Set S := {p ∈ W | u p = t}
  change LocallyConnectedSpace K
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro y A hA
  obtain ⟨O', hsub, hO', hyO'⟩ := mem_nhds_iff.mp hA
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hO'
  obtain ⟨c, hc⟩ := coordinate_exists y.val
  obtain ⟨N, hN, hyN, hNO, hconn⟩ :=
    level_connected_neighborhood hu y.2.1 hc (hreg _ y.2 c hc) hO hyO'
  rw [show u y.val = t from y.2.2] at hconn
  refine ⟨Subtype.val ⁻¹' N, fun p hp => hsub (hNO hp), hN.preimage continuous_subtype_val,
    hyN, ⟨⟨y, hyN⟩, ?_⟩⟩
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  rw [image_preimage_eq_inter_range, Subtype.range_val]
  exact hconn


open P202Specs.PlanarRegionTopology (ParameterCircle)
open InnerProductSpace
open scoped Manifold ComplexConjugate Gradient

private theorem extend_smooth_near_compact {D K : Set ℂ} {g : ℂ → ℝ}
    (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) (hg : ContDiffOn ℝ ∞ g D) :
    ∃ G : ℂ → ℝ, ContDiff ℝ ∞ G ∧ ∀ p ∈ K, G =ᶠ[𝓝 p] g := by
  obtain ⟨W, hWo, hKW, hWD⟩ :=
    hK.exists_isOpen_closure_subset (hD.mem_nhdsSet.mpr hKD)
  obtain ⟨χ, hχ, hχ₀, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, ℂ))
      (n := (⊤ : ℕ∞)) hK.isClosed (show K ⊆ interior (closure W) from
        hKW.trans (interior_maximal subset_closure hWo))
  let G := fun z : ℂ => χ z * g z
  have hχsmooth : ContDiff ℝ ∞ (χ : ℂ → ℝ) := contMDiff_iff_contDiff.mp χ.contMDiff
  refine ⟨G, contDiff_iff_contDiffAt.mpr (fun p => ?_), fun p hp => ?_⟩
  · by_cases hp : p ∈ D
    · exact hχsmooth.contDiffAt.mul (hg.contDiffAt (hD.mem_nhds hp))
    · have hzero : G =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.eventually_mem
          (show p ∉ closure W from fun hn => hp (hWD hn))] with q hq
        simp [G, hχ₀ q hq]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · filter_upwards [eventually_nhdsSet_iff_forall.mp hχ p hp] with q hq
    simp [G, hq]

private theorem planar_regular_component_loop {K : Set ℂ} {g : ℂ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hne : K.Nonempty) (hK : IsCompact K) (hc : IsPreconnected K)
    (hreg : ∀ p ∈ K, fderiv ℝ g p ≠ 0)
    (hlocal : ∀ p ∈ K, ∃ O : Set ℂ, IsOpen O ∧ p ∈ O ∧ ∀ q ∈ O, q ∈ K ↔ g q = 0) :
    ∃ γ : C(ParameterCircle, ℂ), Function.Injective γ ∧ range γ = K ∧
      ContDiff ℝ ∞ (fun s : ℝ => γ (s : ParameterCircle)) ∧
      ∀ s : ℝ, deriv (fun r : ℝ => γ (r : ParameterCircle)) s ≠ 0 := by
  let F : ℂ → ℂ := fun z => Complex.I * gradient g z
  have hgrad : ContDiff ℝ ∞ (gradient g) :=
    ((InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff).comp
      (contDiff_infty_iff_fderiv.mp hg).2
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul hgrad
  have hFne (p : ℂ) (hp : p ∈ K) : F p ≠ 0 := by
    intro he
    have hz := (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero
    exact hreg p hp (by rw [← toDual_gradient, hz, map_zero])
  have htan (p : ℂ) : (fderiv ℝ g p) (F p) = 0 := by
    rw [← inner_gradient_left, Complex.inner]
    simp only [F, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hlocal' (p : ℂ) (hp : p ∈ K) :
      ∃ (O : Set ℂ) (f : ℂ → ℝ), IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ 1 f O ∧
        (∀ q ∈ O, q ∈ K ↔ f q = 0) ∧ Function.Surjective (fderiv ℝ f p) ∧
          ∀ q ∈ O, q ∈ K → (fderiv ℝ f q) (F q) = 0 := by
    obtain ⟨O, hO, hpO, he⟩ := hlocal p hp
    refine ⟨O, g, hO, hpO, (hg.of_le (by simp)).contDiffOn, he, ?_, fun q _ _ => htan q⟩
    apply LinearMap.surjective_iff_ne_zero.mpr
    intro H
    apply hreg p hp
    ext v
    exact DFunLike.congr_fun H v
  obtain ⟨T, γ, _, hγ, hrange, hderiv⟩ :=
    BoundaryParametrization.regular_embedded_loop_of_global_tangent_field
      Complex.equivRealProdCLM F (hF.of_le (by simp)) hne hK hc hFne hlocal'
  let lift := Specs.D13Unified.Ch21.Collar.realLift γ
  change range γ = (Complex.equivRealProdCLM.trans Complex.equivRealProdCLM.symm) '' K at hrange
  have hcoord : ∀ z : ℂ,
      (Complex.equivRealProdCLM.trans Complex.equivRealProdCLM.symm) z = z :=
    Complex.equivRealProdCLM.symm_apply_apply
  have hcoords : ∀ z : ℂ,
      (Complex.equivRealProdCLM.trans Complex.equivRealProdCLM.symm).symm z = z :=
    Complex.equivRealProdCLM.symm_apply_apply
  have hrange' : range γ = K := by simpa only [hcoord, image_id'] using hrange
  have hder (s : ℝ) : HasDerivAt lift (T • F (lift s)) s := by
    simpa only [hcoords, lift] using (hderiv s).2
  have hderEq : deriv lift = fun s => T • F (lift s) := funext fun s => (hder s).deriv
  have hsmooth : ContDiff ℝ ∞ lift := by
    apply contDiff_infty.mpr
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hγ.1.continuous
    | succ n ih =>
      have hstep := (contDiff_succ_iff_deriv (𝕜 := ℝ) (f := lift) (n := n)).mpr
        ⟨fun s => (hder s).differentiableAt, by simp,
          by
            rw [hderEq]
            have hk : ContDiff ℝ n (fun s => F (lift s)) :=
              (hF.of_le (by simp)).comp ih
            exact (contDiff_const (c := T)).smul hk⟩
      simpa using hstep
  have hγcont : Continuous γ := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact hsmooth.continuous
  exact ⟨⟨γ, hγcont⟩, hγ.2.1, hrange', hsmooth, hγ.2.2⟩


open D12Complex (sphereHolomorphicAt_iff_charts HolomorphicGermAt)

private theorem germ_smooth {f : ℂ → ℂ} {z : ℂ} (h : HolomorphicGermAt f z) :
    ContDiffAt ℝ ∞ f z := by
  obtain ⟨D, hz, ho, hd⟩ := h
  have hdiff : DifferentiableOn ℂ f D := fun w hw => (hd w hw).differentiableWithinAt
  exact ((hdiff.analyticOnNhd ho z hz).contDiffAt : ContDiffAt ℂ ∞ f z).restrict_scalars ℝ

private theorem sphere_regular_component_loop {W C : Set S} {u : S → ℝ} {t : ℝ} {x : S}
    (hu : SphereHarmonicOn W u) (hK : IsCompact C) (hne : C.Nonempty)
    (hconn : IsPreconnected C) (hx : x ∉ W) (hCW : C ⊆ {y ∈ W | u y = t})
    (hreg : ∀ y ∈ C, ∀ c : SphereCoordinate, y ∈ (sphereCoordinate c).source →
      fderiv ℝ (u ∘ (sphereCoordinate c).symm) (sphereCoordinate c y) ≠ 0)
    (hlocal : ∀ y ∈ C, ∃ O : Set S, IsOpen O ∧ y ∈ O ∧
       ∀ p ∈ O, p ∈ C ↔ p ∈ {y ∈ W | u y = t}) :
    ∃ γ : C(ParameterCircle, S), SuperlevelsSpec.SmoothRegularSphereLoop γ ∧ range γ = C := by
  classical
  obtain ⟨e, M, hM, he, hex⟩ := jordanProjectionChart x
  let b := sphereCoordinate .finite
  let F : ℂ → S := e ∘ b.symm
  let H : S → ℂ := b ∘ e.symm
  have hpair := D12Complex.Mobius.mobiusMap_biholomorphic M hM
  have heinv : (e.symm : S → S) =
      D12Complex.Mobius.mobiusMap (D12Complex.Mobius.inverseCoefficients M) := by
    funext y
    have h := hpair.2.2.1 (e.symm y)
    rw [← he] at h
    exact (by simpa only [e.apply_symm_apply] using h.symm)
  have hE : D12Complex.SphereHolomorphicOn univ e := he.symm ▸ hpair.1
  have hEi : D12Complex.SphereHolomorphicOn univ e.symm := heinv.symm ▸ hpair.2.1
  have hbtarget (z : ℂ) : z ∈ b.target := mem_univ z
  have hbs (z : ℂ) := b.map_target (hbtarget z)
  have hFinj : Function.Injective F :=
    e.injective.comp (fun z w hw => by
      simpa only [b.right_inv (hbtarget z), b.right_inv (hbtarget w)] using congrArg b hw)
  have hHF (z : ℂ) : H (F z) = z := by
    simp only [F, H, Function.comp_apply, e.symm_apply_apply, b.right_inv (hbtarget z)]
  have hbx (y : S) (hy : y ≠ x) : e.symm y ∈ b.source := by
    intro h
    apply hy
    exact (e.apply_symm_apply y).symm.trans ((congrArg e h).trans hex)
  have hFH (y : S) (hy : y ≠ x) : F (H y) = y := by
    simp only [F, H, Function.comp_apply, b.left_inv (hbx y hy), e.apply_symm_apply]
  have hFcont : Continuous F := e.continuous.comp (coordinate_inverse_continuous .finite)
  have hHcont : ContinuousOn H {x}ᶜ := fun y hy =>
    ((coordinate_continuousAt .finite _ (hbx y hy)).comp
      e.symm.continuous.continuousAt).continuousWithinAt
  have hbranchF (z : ℂ) (c : SphereCoordinate) (hc : F z ∈ (sphereCoordinate c).source) :
      ContDiffAt ℝ ∞ (sphereCoordinate c ∘ F) z := by
    have hh := (sphereHolomorphicAt_iff_charts e (b.symm z) .finite c (hbs z) hc).mp
      (hE.2 (b.symm z) (mem_univ _))
    have hg := germ_smooth hh.2
    rwa [show sphereCoordinate .finite (b.symm z) = z from b.right_inv (hbtarget z)] at hg
  have hbranchH (y : S) (c : SphereCoordinate) (hc : y ∈ (sphereCoordinate c).source)
      (hy : y ≠ x) : ContDiffAt ℝ ∞ (H ∘ (sphereCoordinate c).symm) (sphereCoordinate c y) :=
    germ_smooth ((sphereHolomorphicAt_iff_charts e.symm y c .finite hc (hbx y hy)).mp
      (hEi.2 y (mem_univ _))).2
  let D := F ⁻¹' W
  let K := H '' C
  let g := fun z => u (F z) - t
  have hD : IsOpen D := hu.1.preimage hFcont
  have hcx : C ⊆ {x}ᶜ := fun y hy he => hx (he ▸ (hCW hy).1)
  have hKp : K = F ⁻¹' C := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change F (H y) ∈ C
      rwa [hFH y (hcx hy)]
    · intro hz
      exact ⟨F z, hz, hHF z⟩
  have hKc := hK.image_of_continuousOn (hHcont.mono hcx)
  have hKne := hne.image H
  have hKconn := hconn.image H (hHcont.mono hcx)
  have hKC {z : ℂ} (hz : z ∈ K) : F z ∈ C := by rwa [hKp] at hz
  have hKD : K ⊆ D := fun _ hz => (hCW (hKC hz)).1
  have hg : ContDiffOn ℝ ∞ g D := by
    intro z hz
    obtain ⟨c, hc⟩ := coordinate_exists (F z)
    let a := sphereCoordinate c
    have hzC := chart_mem (show F z ∈ W from hz) hc
    obtain ⟨r, hr, _, v, _, hv⟩ := sphereLocalConjugate W u hu c _ hzC
    let f : ℂ → ℂ := fun w => ((u ∘ a.symm) w : ℂ) + Complex.I * (v w : ℂ)
    have hhol : D12Complex.HolomorphicOn (ball (a (F z)) r) f := hv
    have hsm := germ_smooth (show HolomorphicGermAt f (a (F z)) from
      ⟨_, mem_ball_self hr, hhol⟩)
    have hreal : (fun w => (f w).re) = u ∘ a.symm := by
      funext w
      simp [f, Complex.mul_re]
    have hd' : ContDiffAt ℝ ∞ (u ∘ a.symm) (a (F z)) :=
      hreal ▸ Complex.reCLM.contDiff.contDiffAt.comp _ hsm
    have hc' := (hd'.comp z (hbranchF z c hc)).sub (contDiffAt_const (c := t))
    have heq : g =ᶠ[𝓝 z] (fun w => ((u ∘ a.symm) ∘ (a ∘ F)) w - t) := by
      have hsrc : ∀ᶠ w in 𝓝 z, F w ∈ a.source :=
        hFcont.continuousAt ((coordinate_open c).mem_nhds hc)
      filter_upwards [hsrc] with w hw
      simp only [g, Function.comp_apply, a.left_inv hw]
    exact (hc'.congr_of_eventuallyEq heq).contDiffWithinAt
  obtain ⟨G, hG, heG⟩ := extend_smooth_near_compact hD hKc hKD hg
  have hGreg (z : ℂ) (hz : z ∈ K) : fderiv ℝ G z ≠ 0 := by
    have hy : F z ∈ C := hKC hz
    obtain ⟨c, hc⟩ := coordinate_exists (F z)
    let a := sphereCoordinate c
    let j := H ∘ a.symm
    have hj : j (a (F z)) = z := by
      simp only [j, Function.comp_apply, a.left_inv hc, hHF]
    have hj' := (hbranchH (F z) c hc (hcx hy)).differentiableAt (by simp)
    have heq : (fun w => u (a.symm w) - t) =ᶠ[𝓝 (a (F z))] g ∘ j := by
      have haway : ∀ᶠ w in 𝓝 (a (F z)), a.symm w ∈ ({x} : Set S)ᶜ :=
        (coordinate_inverse_continuous c).continuousAt
          (by rw [a.left_inv hc]; exact isClosed_singleton.isOpen_compl.mem_nhds (hcx hy))
      filter_upwards [haway] with w hw
      simp only [j, g, Function.comp_apply, hFH _ hw]
    have hg' := (hg.contDiffAt (hD.mem_nhds (hKD hz))).differentiableAt (by simp)
    have hg'' : HasFDerivAt g (fderiv ℝ g z) (j (a (F z))) := by
      rw [hj]
      exact hg'.hasFDerivAt
    have hcomp := hg''.comp (a (F z)) hj'.hasFDerivAt
    have hcompeq := heq.fderiv_eq.trans hcomp.fderiv
    intro H0
    have hgzero : fderiv ℝ g z = 0 := (heG z hz).fderiv_eq.symm.trans H0
    rw [hgzero, ContinuousLinearMap.zero_comp] at hcompeq
    rw [fderiv_sub_const] at hcompeq
    exact hreg _ hy c hc hcompeq
  have hGloc (z : ℂ) (hz : z ∈ K) :
      ∃ O : Set ℂ, IsOpen O ∧ z ∈ O ∧ ∀ w ∈ O, w ∈ K ↔ G w = 0 := by
    have hzC : F z ∈ C := hKC hz
    obtain ⟨O, hO, hzO, hchar⟩ := hlocal (F z) hzC
    obtain ⟨A, hsub, hAo, hzA⟩ := _root_.mem_nhds_iff.mp (heG z hz)
    refine ⟨A ∩ D ∩ F ⁻¹' O, (hAo.inter hD).inter (hO.preimage hFcont),
      ⟨⟨hzA, hKD hz⟩, hzO⟩, ?_⟩
    intro w hw
    have heq : G w = g w := hsub hw.1.1
    rw [heq, hKp]
    exact (hchar _ hw.2).trans ⟨fun he => sub_eq_zero.mpr he.2,
      fun he => ⟨hw.1.2, sub_eq_zero.mp he⟩⟩
  obtain ⟨β, hβinj, hβK, hβsm, hβreg⟩ :=
    planar_regular_component_loop hG hKne hKc hKconn hGreg hGloc
  let γ : C(ParameterCircle, S) := ⟨F ∘ β, hFcont.comp β.continuous⟩
  refine ⟨γ, ⟨hFinj.comp hβinj, ?_⟩, ?_⟩
  · intro c s hs
    let bLift : ℝ → ℂ := fun r => β (r : ParameterCircle)
    let a := sphereCoordinate c
    let j := H ∘ a.symm
    have hs' : F (bLift s) ∈ a.source := hs
    have hsm := (hbranchF (bLift s) c hs').comp s hβsm.contDiffAt
    refine ⟨hsm, ?_⟩
    intro hzero
    have hzl : bLift s ∈ K := by
      rw [show K = range β from hβK.symm]
      exact mem_range_self (s : ParameterCircle)
    have hz : F (bLift s) ∈ C := hKC hzl
    have hjsm := hbranchH (F (bLift s)) c hs' (hcx hz)
    have hnear : ∀ᶠ r in 𝓝 s, F (bLift r) ∈ a.source :=
      (hFcont.comp hβsm.continuous).continuousAt ((coordinate_open c).mem_nhds hs')
    have hcomp : bLift =ᶠ[𝓝 s] j ∘ ((a ∘ F) ∘ bLift) := by
      filter_upwards [hnear] with r hr
      simp only [j, Function.comp_apply, a.left_inv hr, hHF]
    have hder := hjsm.differentiableAt (by simp)
    have hin := (hsm.differentiableAt (by simp)).hasDerivAt
    change deriv ((a ∘ F) ∘ bLift) s = 0 at hzero
    rw [hzero] at hin
    have hback := hder.hasFDerivAt.comp_hasDerivAt s hin
    have hback' : HasDerivAt (j ∘ ((a ∘ F) ∘ bLift)) 0 s := by
      convert hback using 1
      simp
    exact hβreg s (hcomp.deriv_eq.trans hback'.deriv)
  · change range (F ∘ β) = C
    rw [range_comp, hβK]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hKC hz
    · intro hy
      exact ⟨H y, ⟨y, hy, rfl⟩, hFH y (hcx hy)⟩


theorem greenRegularSuperlevel_frontier : SuperlevelsSpec.greenRegularSuperlevel_frontier_type := by
  classical
  intro U x t h ht hreg
  have heq := greenRegularSuperlevel_frontier_eq h ht hreg
  refine ⟨heq, ?_⟩
  let W := connectedComponentIn U x \ {x}
  let G := sphereGreen U x
  let K : Set S := {y ∈ W | G y = t}
  have hK : IsCompact K := by
    change IsCompact {y ∈ connectedComponentIn U x \ {x} | sphereGreen U x y = t}
    rw [← heq]
    exact isClosed_frontier.isCompact
  have hH : SphereHarmonicOn W G := (sphereGreen_isLeast h.1).1.2.2.1
  have hnonzero (y : S) (hy : y ∈ K) (c : SphereCoordinate)
      (hc : y ∈ (sphereCoordinate c).source) :
      fderiv ℝ (G ∘ (sphereCoordinate c).symm) (sphereCoordinate c y) ≠ 0 :=
    fun hz => hreg ⟨y, hy.1, hy.2, c, hc, hz⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : LocallyConnectedSpace K := regular_level_locallyConnected hH hnonzero
  let A (i : ConnectedComponents K) : Set K := ConnectedComponents.mk ⁻¹' {i}
  let B (i : ConnectedComponents K) : Set S := Subtype.val '' A i
  have hBsub (i : ConnectedComponents K) : B i ⊆ K := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hA (i : ConnectedComponents K) : IsOpen (A i) ∧ IsCompact (A i) ∧ IsConnected (A i) := by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe i
    change IsOpen (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z}) ∧
      IsCompact (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z}) ∧
        IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z})
    rw [connectedComponents_preimage_singleton]
    exact ⟨isOpen_connectedComponent, isClosed_connectedComponent.isCompact,
      isConnected_connectedComponent⟩
  have hloops (i : ConnectedComponents K) :
      ∃ γ : C(ParameterCircle, S), SuperlevelsSpec.SmoothRegularSphereLoop γ ∧ range γ = B i := by
    have hBc := (hA i).2.2.image _ continuous_subtype_val.continuousOn
    apply sphere_regular_component_loop hH ((hA i).2.1.image continuous_subtype_val)
      hBc.nonempty hBc.isPreconnected (x := x) (fun hx => hx.2 rfl) (hBsub i)
      (fun y hy => hnonzero y (hBsub i hy))
    intro y hy
    obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.mp (hA i).1
    obtain ⟨p, hp, rfl⟩ := hy
    refine ⟨O, hO, ?_, ?_⟩
    · change p ∈ Subtype.val ⁻¹' O
      rwa [hOA]
    · intro q hq
      constructor
      · intro hqC
        exact hBsub i hqC
      · intro hk
        exact ⟨⟨q, hk⟩, by rw [← hOA]; exact hq, rfl⟩
  choose γ hγ htrace using hloops
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents K)
  refine ⟨n, γ ∘ e.symm, fun i => hγ (e.symm i), ?_, ?_⟩
  · intro i j hij
    rw [Function.comp_apply, Function.comp_apply, htrace, htrace]
    apply Set.disjoint_left.mpr
    rintro y ⟨p, hp, rfl⟩ ⟨q, hq, heq'⟩
    have hpq : q = p := Subtype.ext heq'
    subst q
    exact hij (e.symm.injective ((mem_singleton_iff.mp hp).symm.trans (mem_singleton_iff.mp hq)))
  · rw [heq]
    change K = ⋃ i : Fin n, range (γ (e.symm i))
    simp only [htrace]
    ext y
    constructor
    · intro hy
      let p : K := ⟨y, hy⟩
      exact mem_iUnion.mpr ⟨e (ConnectedComponents.mk p), p,
        by exact mem_singleton_iff.mpr (e.symm_apply_apply _).symm, rfl⟩
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact hBsub _ hi

end YeChenII
