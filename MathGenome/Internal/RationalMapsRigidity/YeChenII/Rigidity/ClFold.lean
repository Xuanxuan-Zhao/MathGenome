import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClFold
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.LocalMappingNormalForm
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.RingTheory.RootsOfUnity.Complex

open Set Function Filter MeasureTheory
open scoped ComplexConjugate Topology

noncomputable section

namespace YeChenII

open DiskSpec (disk planeArea S)
open YeChenII.Null (pullback_area image_null)
open GermSpec (Model ComponentwiseNonconstant degree chart chosenChart)
open ClFoldSpec
open CoefficientSpec (planeBeltramiPull beltramiPullValue beltramiChange)
open CoefficientLawsSpec (coefficientPull coefficientDeriv)
open ChangeSpec (area)

private theorem disk_mem_iff {z : ℂ} {r : ℝ} : z ∈ disk 0 r ↔ ‖z‖ < r := by
  change dist z 0 < r ↔ ‖z‖ < r
  rw [dist_zero_right]

private theorem pow_disk_iff {e : ℕ} (he : e ≠ 0) {r : ℝ} (hr : 0 ≤ r) {z : ℂ} :
    z ^ e ∈ disk 0 (r ^ e) ↔ z ∈ disk 0 r := by
  simp only [disk_mem_iff, norm_pow, pow_lt_pow_iff_left₀ (norm_nonneg z) hr he]

private theorem openMap_nonconstant {g : ℂ → ℂ} (hg : IsOpenMap g) {U : Set ℂ}
    (hU : IsOpen U) : ComponentwiseNonconstant U g := by
  intro x hx h
  have heq : g '' connectedComponentIn U x = {g x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact h hy
    · exact mem_image_of_mem g (mem_connectedComponentIn hx)
  exact not_isOpen_singleton (g x) (heq ▸ hg _ hU.connectedComponentIn)

private theorem power_holomorphic (e : ℕ) {U : Set ℂ} (hU : IsOpen U) :
    GermSpec.Holomorphic (M := .plane) (N := .plane) U (fun z : ℂ => z ^ e) :=
  ⟨hU, fun _ _ => differentiableAt_id.pow e⟩

private theorem rotation_qmp {ξ : ℂ} (hξ : ξ ≠ 0) :
    QuasiMeasurePreserving (fun z : ℂ => ξ * z) planeArea planeArea := by
  have hHol : GermSpec.Holomorphic (M := .plane) (N := .plane) univ
      (fun z : ℂ => ξ * z) :=
    ⟨isOpen_univ, fun _ _ => differentiableAt_id.const_mul ξ⟩
  have hOpen : IsOpenMap (fun z : ℂ => ξ * z) :=
    (Homeomorph.mulLeft₀ ξ hξ).isOpenMap
  simpa [area] using pullback_area hHol (openMap_nonconstant hOpen isOpen_univ) 0

private theorem root_equivariance {e : ℕ} (he : e ≠ 0) {ξ u : ℂ} (hξ : ξ ^ e = 1)
    (hu : u ≠ 0) (μ : ℂ → ℂ) :
    planeBeltramiPull (fun z : ℂ => z ^ e) μ (ξ * u) =
      ξ ^ 2 * planeBeltramiPull (fun z : ℂ => z ^ e) μ u := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp [zero_pow he] at hξ
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hξ he
  have hconj : conj ξ * ξ = 1 := by simpa [hnorm] using Complex.conj_mul' ξ
  have hec : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he
  have hpow : ξ ^ (e - 1) * ξ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero he), hξ]
  simp only [CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue, deriv_pow_field, mul_pow, hξ, one_mul,
    star_mul, star_pow]
  change μ (u ^ e) * (conj u ^ (e - 1) * conj ξ ^ (e - 1) * conj (e : ℂ) /
    ((e : ℂ) * (ξ ^ (e - 1) * u ^ (e - 1)))) =
      ξ ^ 2 * (μ (u ^ e) * ((conj u ^ (e - 1) * conj (e : ℂ)) / ((e : ℂ) * u ^ (e - 1))))
  have hs : conj ξ ^ (e - 1) * conj ξ = 1 := by
    simpa only [map_mul, map_pow, map_one] using congrArg conj hpow
  have hs' : conj ξ ^ (e - 1) = ξ := by
    calc
      _ = (conj ξ ^ (e - 1) * conj ξ) * ξ := by rw [mul_assoc, hconj, mul_one]
      _ = ξ := by rw [hs, one_mul]
  rw [hs']
  field_simp
  linear_combination
    -(μ (u ^ e) * conj (e : ℂ) * conj u ^ (e - 1)) * hpow

private theorem power_equivariance {e : ℕ} {r : ℝ} {ν μ : ℂ → ℂ} (he : e ≠ 0)
    (hν : ContinuousOn ν (disk 0 r))
    (h : planeBeltramiPull (fun u : ℂ => u ^ e) μ =ᵐ[planeArea.restrict (disk 0 r)] ν)
    (ξ : ℂ) (hξ : ξ ^ e = 1) :
    ∀ u ∈ disk 0 r, ν (ξ * u) = ξ ^ 2 * ν u := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp [zero_pow he] at hξ
  have hmaps : MapsTo (fun u : ℂ => ξ * u) (disk 0 r) (disk 0 r) := by
    intro u hu
    simpa [disk_mem_iff, norm_mul, Complex.norm_eq_one_of_pow_eq_one hξ he] using
      (disk_mem_iff.mp hu)
  have h' := (ae_restrict_iff' (Metric.isOpen_ball.measurableSet)).mp h
  have hrot := (rotation_qmp hξ0).ae h'
  have hne : ∀ᵐ u : ℂ ∂planeArea, u ≠ 0 := by
    have hnull : planeArea ({0} : Set ℂ) = 0 :=
      (measure_singleton (μ := volume) (0 : ℂ))
    exact (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun _ hz => hz
  have hae : (fun u : ℂ => ν (ξ * u)) =ᵐ[planeArea.restrict (disk 0 r)]
      (fun u => ξ ^ 2 * ν u) := by
    apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
    filter_upwards [h', hrot, hne] with u hu huv h0 hum
    rw [← hu hum, ← huv (hmaps hum)]
    exact root_equivariance he hξ h0 μ
  change _ =ᵐ[volume.restrict (disk 0 r)] _ at hae
  exact Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball
    (hν.comp (by fun_prop) hmaps) (continuousOn_const.mul hν)

open private inverse_chart_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null

theorem fold_in_power_coordinates : fold_in_power_coordinates_type := by
  intro e r ν μ he hr hν hn h
  have hrot := power_equivariance (Nat.ne_of_gt he) hν h
  let ξ := Complex.exp (2 * Real.pi * Complex.I / e)
  have hξ : IsPrimitiveRoot ξ e := Complex.isPrimitiveRoot_exp e (Nat.ne_of_gt he)
  have h0 : (0 : ℂ) ∈ disk 0 r := disk_mem_iff.mpr (by simpa using hr)
  have hval := hrot ξ hξ.pow_eq_one 0 h0
  rw [mul_zero] at hval
  have hsq : ξ ^ 2 = 1 := by
    apply mul_right_cancel₀ (hn 0 h0)
    simpa only [one_mul] using hval.symm
  refine ⟨hrot, Nat.le_of_dvd (by decide) (hξ.dvd_of_pow_eq_one 2 hsq), ?_, ?_⟩
  · rintro rfl
    filter_upwards [h] with u hu
    change CoefficientSpec.planeBeltramiPull (fun u : ℂ => u ^ 1) μ u = ν u at hu
    simpa [CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue, deriv_id''] using hu
  · rintro rfl
    have hp := Complex.isOpenQuotientMap_pow 2
    let root (t : ℂ) : ℂ := (hp.surjective t).choose
    have hroot (t : ℂ) : root t ^ 2 = t := (hp.surjective t).choose_spec
    let τ (t : ℂ) := ν (root t)
    have hmem (t : ℂ) (ht : t ∈ disk 0 (r ^ 2)) : root t ∈ disk 0 r :=
      (pow_disk_iff two_ne_zero hr.le).mp (by rw [hroot]; exact ht)
    have hτ : ∀ u ∈ disk 0 r, τ (u ^ 2) = ν u := by
      intro u hu
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hroot (u ^ 2)) with heq | heq
      · simp [τ, heq]
      · simpa [τ, heq] using hrot (-1) (by norm_num) u hu
    refine ⟨τ, ?_, fun t ht => hn _ (hmem t ht), hτ, ?_⟩
    · apply (hp.isQuotientMap.continuousOn_isOpen_iff Metric.isOpen_ball).mpr
      have hs : (fun z : ℂ => z ^ 2) ⁻¹' disk 0 (r ^ 2) = disk 0 r :=
        Set.ext fun _ => pow_disk_iff two_ne_zero hr.le
      change ContinuousOn (τ ∘ fun z : ℂ => z ^ 2) ((fun z : ℂ => z ^ 2) ⁻¹' disk 0 (r ^ 2))
      rw [hs]
      exact hν.congr hτ
    · let B := {u ∈ disk 0 r | planeBeltramiPull (fun z : ℂ => z ^ 2) μ u ≠ ν u}
      have hB : planeArea B = 0 := by
        rw [EventuallyEq, ae_iff, Measure.restrict_apply'
          (show MeasurableSet (disk 0 r) from Metric.isOpen_ball.measurableSet)] at h
        rw [show B = _ from Set.ext fun _ => and_comm]
        exact h
      have hN : planeArea ((fun z : ℂ => z ^ 2) '' B) = 0 :=
        image_null (power_holomorphic 2 isOpen_univ)
          (openMap_nonconstant hp.isOpenMap isOpen_univ) (subset_univ B) hB
      apply (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0))).mpr
      have hAvoid : ∀ᵐ t ∂planeArea, t ∉ (fun z : ℂ => z ^ 2) '' B := by
        exact measure_eq_zero_iff_ae_notMem.mp hN
      filter_upwards [hAvoid] with t ht htD
      have hu := hmem t htD.1
      have hu0 : root t ≠ 0 := by
        intro hz
        have ht0 : t ≠ 0 := htD.2
        exact ht0 (by simpa [hz] using (hroot t).symm)
      have hgood : planeBeltramiPull (fun z : ℂ => z ^ 2) μ (root t) = ν (root t) :=
        Classical.not_not.mp fun hbad => ht ⟨root t, ⟨hu, hbad⟩, hroot t⟩
      have hphase := (squareLine.1 (root t) hu0).1
      let D := deriv (fun z : ℂ => z ^ 2) (root t)
      have hD : D ≠ 0 := by
        dsimp [D]
        rw [deriv_pow_field]
        simpa using hu0
      change beltramiChange D 1 = _ at hphase
      change beltramiPullValue D (μ (root t ^ 2)) = _ at hgood
      rw [hroot] at hphase hgood
      rw [← hphase]
      change μ t = beltramiChange D 1 * ν (root t)
      rw [← hgood]
      simp only [CoefficientSpec.beltramiChange, CoefficientSpec.beltramiPullValue, one_mul]
      field_simp [hD, star_ne_zero.mpr hD]

theorem square_fold_example : square_fold_example_type := by
  refine ⟨?_, ?_, ?_, by ring⟩
  · intro z hz
    exact ⟨(squareLine.1 z hz).1, by simpa using (squareLine.1 (-z) (neg_ne_zero.mpr hz)).1⟩
  · intro t ht
    obtain ⟨z, hz, heq⟩ := squareLine.2 t ht
    exact ⟨z, hz, heq, by simpa using heq⟩
  · intro θ
    rw [Circle.norm_coe, Complex.ofReal_one, div_one, show 2 * (θ / 2) = θ by ring]

private theorem coefficient_congr_open {U : Set ℂ} (hU : IsOpen U) {g k : ℂ → S}
    (h : EqOn g k U) (v : S → ℂ) :
    EqOn (coefficientPull (M := .plane) (N := .sphere) g v)
      (coefficientPull (M := .plane) (N := .sphere) k v) U := by
  intro u hu
  have he := h hu
  have H : EqOn
      (GermSpec.coordinateMap (CoefficientLawsSpec.coefficientChart .plane)
        (CoefficientLawsSpec.coefficientChart .sphere) g)
      (GermSpec.coordinateMap (CoefficientLawsSpec.coefficientChart .plane)
        (CoefficientLawsSpec.coefficientChart .sphere) k) U := by
    intro w hw
    change DiskSpec.finiteChart (g w) = DiskSpec.finiteChart (k w)
    rw [h hw]
  have hd := H.deriv hU hu
  simp only [CoefficientLawsSpec.coefficientPull, CoefficientLawsSpec.coefficientDeriv, he]
  have hu0 : (chart (CoefficientLawsSpec.coefficientChart .plane)) u = u := rfl
  rw [hu0, hd, he]

private theorem holomorphic_restrict {M N : Model} {U V : Set M.Point} {g : M.Point → N.Point}
    (hg : GermSpec.Holomorphic U g) (hV : IsOpen V) (hVU : V ⊆ U) :
    GermSpec.Holomorphic V g :=
  (Germs.holomorphic_iff V g).mpr
    ⟨hV, fun x hx => ((Germs.holomorphic_iff U g).mp hg).2 x (hVU hx)⟩

private theorem disk_inj_nonconstant {Y : Type} {r : ℝ} {g : ℂ → Y}
    (hg : InjOn g (disk 0 r)) : ComponentwiseNonconstant (disk 0 r) g := by
  intro x hx h
  have ho : IsOpen (connectedComponentIn (disk 0 r) x) :=
    Metric.isOpen_ball.connectedComponentIn (x := x)
  have hsingle : connectedComponentIn (disk 0 r) x = {x} :=
    Subset.antisymm (fun y hy => hg (connectedComponentIn_subset _ _ hy) hx (h hy))
      (singleton_subset_iff.mpr (mem_connectedComponentIn hx))
  exact not_isOpen_singleton x (hsingle ▸ ho)

private theorem fold_of_iterate_charts {d : ℕ} {hd : 2 ≤ d} {f : RatdefsSpec.Rat d}
    {v : CoefficientSpec.SphereCoefficient univ} (hv : FieldsSpec.JuliaField hd f v)
    (n : ℕ) {e : ℕ} {r : ℝ} {a b : ℂ → S} {ν : ℂ → ℂ}
    (he : 0 < e) (hr : 0 < r)
    (hF : GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ (RatdefsSpec.ratIterate f n))
    (ha : GermSpec.Holomorphic (M := .plane) (N := .sphere) (disk 0 r) a)
    (hna : ComponentwiseNonconstant (disk 0 r) a)
    (hb : GermSpec.Holomorphic (M := .plane) (N := .sphere) (disk 0 (r ^ e)) b)
    (hnormal : ∀ u ∈ disk 0 r, RatdefsSpec.ratIterate f n (a u) = b (u ^ e))
    (hν : ContinuousOn ν (disk 0 r)) (hn : ∀ u ∈ disk 0 r, ν u ≠ 0)
    (hvν : coefficientPull (M := .plane) (N := .sphere) a v
      =ᵐ[planeArea.restrict (disk 0 r)] ν) :
    FoldConclusion e r ν (coefficientPull (M := .plane) (N := .sphere) b v) := by
  let F := RatdefsSpec.ratIterate f n
  let U := disk 0 r
  let p (u : ℂ) := u ^ e
  let μ := coefficientPull (M := .plane) (N := .sphere) b v
  have : NeZero e := ⟨he.ne'⟩
  have hmaps : MapsTo p U (disk 0 (r ^ e)) :=
    fun _ hu => (pow_disk_iff he.ne' hr.le).mpr hu
  have hinv := juliaField_iterate hd f v hv n
  change CoefficientSpec.sphereBeltramiPull F v =ᵐ[DiskSpec.sphericalArea.restrict univ] v at hinv
  rw [← coefficientPull_coordinates.2.2] at hinv
  have hpull := coefficientPull_ae ha hna isOpen_univ (mapsTo_univ _ _) hinv
  have hcomp := coefficientPull_comp v ha hna hF (mapsTo_univ _ _)
  have hsource := hcomp.trans hpull
  have hpow := coefficientPull_comp v (power_holomorphic e (U := U) Metric.isOpen_ball)
    (openMap_nonconstant (Complex.isOpenQuotientMap_pow e).isOpenMap
      (U := U) Metric.isOpen_ball) hb hmaps
  have hEq := coefficient_congr_open (U := U) Metric.isOpen_ball
    (g := b ∘ p) (k := F ∘ a) (fun u hu => (hnormal u hu).symm) v
  have hbridge : coefficientPull (M := .plane) (N := .sphere) (b ∘ p) v
      =ᵐ[planeArea.restrict U] coefficientPull (M := .plane) (N := .sphere) (F ∘ a) v :=
    (ae_restrict_iff' (μ := planeArea)
    Metric.isOpen_ball.measurableSet).mpr (ae_of_all _ hEq)
  have hPlane := hpow.symm.trans (hbridge.trans (hsource.trans hvν))
  rw [coefficientPull_coordinates.1] at hPlane
  exact fold_in_power_coordinates e r ν μ he hr hν hn hPlane

theorem juliaField_fold : juliaField_fold_type := by
  intro d hd f v hv n x r a b ν
  dsimp only
  intro hr ha hb _ _ _ _ hDa hDb hnormal hν hn hvν
  let F := RatdefsSpec.ratIterate f n
  let e := degree (M := .sphere) (N := .sphere) F x
  obtain ⟨q, hq⟩ := rat_iterate f n
  have hF : GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ F :=
    by
      change DiskSpec.SphereHolomorphicOn univ (RatdefsSpec.ratIterate f n)
      rw [← hq]
      exact rat_holomorphic q
  have hnc : ComponentwiseNonconstant univ F := by
    rw [← show q.val = F from hq]
    intro y _ h
    apply rat_nonconstant q
    exact ⟨q.val y, funext fun z => h (by simp [connectedComponentIn_univ])⟩
  have he : 0 < e := by
    obtain ⟨_, _, _, _, _, h, _⟩ := Germs.power_normal_form
      (chosenChart .sphere x) (chosenChart .sphere (F x)) hF hnc (mem_univ x)
      (Germs.chart_valid .sphere x) (Germs.chart_valid .sphere (F x))
    exact h
  have hA := inverse_chart_holomorphic (M := .sphere) a ha
  have hB := inverse_chart_holomorphic (M := .sphere) b hb
  exact fold_of_iterate_charts hv n he hr hF
    (holomorphic_restrict hA Metric.isOpen_ball hDa)
    (disk_inj_nonconstant (a.symm.injOn.mono hDa))
    (holomorphic_restrict hB Metric.isOpen_ball hDb)
    hnormal hν hn hvν

open private homeChart homeChart_equiv identity_of_germ
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private standard_conformal from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null

set_option maxHeartbeats 500000 in
theorem juliaField_fold_at : juliaField_fold_at_type := by
  intro d hd f v hv n x c η hx hc hη hηn hvη
  let F := RatdefsSpec.ratIterate f n
  let e := degree (M := .sphere) (N := .sphere) F x
  let k := homeChart (M := .sphere) (chosenChart .sphere (F x))
  have hk : F x ∈ k.source := by
    rw [homeChart_equiv]
    exact Germs.chart_valid .sphere (F x)
  have hkc : ∀ y ∈ k.source, GermSpec.ConformalChartAt (M := .sphere) k y :=
    fun _ hy => standard_conformal _ hy
  obtain ⟨q, hq⟩ := rat_iterate f n
  have hF : GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ F := by
    change DiskSpec.SphereHolomorphicOn univ (RatdefsSpec.ratIterate f n)
    rw [← hq]
    exact rat_holomorphic q
  have hFc : Continuous F := continuous_iff_continuousAt.mpr
    fun y => ((Germs.holomorphic_iff _ _).mp hF).2 y (mem_univ _) |>.1
  let g (z : ℂ) := k (F (c.symm z))
  let Ω := c.target ∩ (F ∘ c.symm) ⁻¹' k.source
  have hΩ : IsOpen Ω :=
    (hFc.continuousOn.comp c.continuousOn_symm (mapsTo_univ _ _)).isOpen_inter_preimage
      c.open_target k.open_source
  have hxΩ : c x ∈ Ω := ⟨c.map_source hx, by simpa [Function.comp_def, c.left_inv hx] using hk⟩
  have hgx : g (c x) = k (F x) := by simp [g, c.left_inv hx]
  have hgHol : D12Complex.HolomorphicOn Ω g := by
    refine ⟨hΩ, fun z hz => ?_⟩
    have hz' := c.map_target hz.1
    have hh := (Germs.conformal_chart_change (M := .sphere) (N := .sphere) c k hF (mem_univ (c.symm z))
      (hc _ hz') (hkc _ hz.2)).1
    rw [c.right_inv hz.1] at hh
    exact hh.differentiableAt
  have hgNC : ¬ (∀ᶠ z in 𝓝 (c x), g z = g (c x)) := by
    intro h
    have hlocal : F =ᶠ[𝓝 x] (fun _ => F x) := by
      filter_upwards [(c.continuousAt hx).tendsto h, c.open_source.mem_nhds hx,
        hFc.continuousAt (k.open_source.mem_nhds hk)] with y hy hyc hyk
      apply k.injOn hyk hk
      simpa [g, c.left_inv hyc, hgx] using hy
    have hconst := Germs.holomorphic_const (M := .sphere) (N := .sphere)
      univ (F x) isOpen_univ
    have hEq := identity_of_germ hF hconst isPreconnected_univ (subset_univ univ)
      (mem_univ x) hlocal
    exact rat_nonconstant q ⟨F x, funext fun y => (congrFun hq y).trans (hEq (mem_univ y))⟩
  obtain ⟨m, hm, r, hr, W, φ, ψ, hxW, hW, hpair, hφ0, hpow, himg, _, _, horder⟩ :=
    D12Complex.LocalMappingNormalForm.local_mapping_normal_form Ω g (c x) hgHol hxΩ hgNC
  have hdeg := (Germs.conformal_chart_change (M := .sphere) (N := .sphere) c k hF (mem_univ x) (hc _ hx) (hkc _ hk)).2
  have hme : m = e := by
    change m = degree (M := .sphere) (N := .sphere) F x
    rw [← hdeg]
    change m = analyticOrderNatAt (fun z => g z - k (F x)) (c x)
    rw [← hgx, analyticOrderNatAt, horder]
    simp
  subst m
  obtain ⟨hφ, hψ, _, hψW, hleft, hright⟩ := hpair
  let U := disk 0 r
  let V := disk 0 (r ^ e)
  let shift (t : ℂ) := t + k (F x)
  let a := c.symm ∘ ψ
  let b := k.symm ∘ shift
  let ν := planeBeltramiPull ψ η
  have hψc : MapsTo ψ U c.target := fun _ hu => (hW (hψW hu)).1
  have hshift : MapsTo shift V k.target := by
    intro t ht
    have hball : shift t ∈ Metric.ball (g (c x)) (r ^ e) := by
      change dist (shift t) (g (c x)) < r ^ e
      rw [hgx, dist_eq_norm]
      simpa [shift] using disk_mem_iff.mp ht
    rw [← himg] at hball
    obtain ⟨w, hw, hwt⟩ := hball
    rw [← hwt]
    exact k.map_source (hW hw).2
  have ha0 : a 0 = x := by
    change c.symm (ψ 0) = x
    rw [← hφ0, hleft hxW, c.left_inv hx]
  have hb0 : b 0 = F x := by simp [b, shift, k.left_inv hk]
  have hψHol : GermSpec.Holomorphic (M := .plane) (N := .plane) U ψ := hψ
  have hshiftHol : GermSpec.Holomorphic (M := .plane) (N := .plane) V shift :=
    ⟨Metric.isOpen_ball, fun _ _ => by fun_prop⟩
  have hcInv := inverse_chart_holomorphic (M := .sphere) c hc
  have hkInv := inverse_chart_holomorphic (M := .sphere) k hkc
  have ha := Germs.holomorphic_comp hψHol hcInv hψc
  have hb := Germs.holomorphic_comp hshiftHol hkInv hshift
  have hψi : InjOn ψ U := hright.injOn
  have hai : InjOn a U := c.symm.injOn.comp hψi hψc
  have hbi : InjOn b V := k.symm.injOn.comp (fun _ _ _ _ => add_right_cancel) hshift
  have hnormal : ∀ u ∈ U, F (a u) = b (u ^ e) := by
    intro u hu
    have hw := hW (hψW hu)
    have hEq := hpow (ψ u) (hψW hu)
    rw [hright hu, hgx, sub_eq_iff_eq_add] at hEq
    change F (c.symm (ψ u)) = k.symm (shift (u ^ e))
    rw [← show g (ψ u) = shift (u ^ e) from hEq]
    exact (k.left_inv hw.2).symm
  have hψD : ∀ u ∈ U, deriv ψ u ≠ 0 := by
    intro u hu
    have hEq : φ ∘ ψ =ᶠ[𝓝 u] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with z hz using hright hz
    have hD := hEq.deriv_eq
    rw [deriv_comp _ (hφ.2 _ (hψW hu)) (hψ.2 _ hu), deriv_id] at hD
    intro hh
    rw [hh, mul_zero] at hD
    exact zero_ne_one hD
  have hDc : ContinuousOn (deriv ψ) U := by
    intro u hu
    have hdiff : DifferentiableOn ℂ ψ U := fun z hz => (hψ.2 z hz).differentiableWithinAt
    exact (hdiff.analyticAt (Metric.isOpen_ball.mem_nhds hu)).deriv.continuousAt.continuousWithinAt
  have hν : ContinuousOn ν U :=
    (hη.comp (fun u hu => (hψ.2 u hu).continuousAt.continuousWithinAt) hψc).mul
      ((Complex.continuous_conj.continuousOn.comp hDc (mapsTo_univ _ _)).div hDc hψD)
  have hνn : ∀ u ∈ U, ν u ≠ 0 := fun u hu =>
    mul_ne_zero (hηn _ (hψc hu)) (div_ne_zero (star_ne_zero.mpr (hψD u hu)) (hψD u hu))
  have hψn := disk_inj_nonconstant hψi
  let ηc : ℂ → ℂ := coefficientPull (M := .plane) (N := .sphere) c.symm v
  have hcEq : ηc =ᵐ[(area .plane).restrict c.target] η := hvη
  have hFirst :
      coefficientPull (M := .plane) (N := .sphere) a v
        =ᵐ[(area .plane).restrict U] coefficientPull (M := .plane) (N := .plane) ψ ηc :=
    coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere)
      (U := U) (V := c.target) (f := ψ) (g := c.symm) v hψHol hψn hcInv hψc
  have hSecond : coefficientPull (M := .plane) (N := .plane) ψ ηc
      =ᵐ[(area .plane).restrict U] coefficientPull (M := .plane) (N := .plane) ψ η :=
    coefficientPull_ae (M := .plane) (N := .plane) (U := U) (V := c.target)
      (f := ψ) (v := ηc) (w := η) hψHol hψn c.open_target hψc hcEq
  have hνAE := hFirst.trans (hSecond.trans
    ((coefficientPull_coordinates.1 ψ η).eventuallyEq))
  have hfold : FoldConclusion e r ν (coefficientPull (M := .plane) (N := .sphere) b v) :=
    fold_of_iterate_charts hv n hm hr hF ha (disk_inj_nonconstant hai) hb hnormal hν hνn hνAE
  refine ⟨r, a, b, ν, hr, ha0, hb0, ?_, ?_, hnormal, hν, hνn, hνAE, hfold⟩
  · exact ⟨ha, hai⟩
  · exact ⟨hb, hbi⟩

end YeChenII
