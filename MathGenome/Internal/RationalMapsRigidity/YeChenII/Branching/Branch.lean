import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.Branch
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnGreen

open Set Function Filter Metric
open scoped Topology ENNReal BigOperators

noncomputable section

namespace YeChenII

open BranchSpec BranchdefsSpec CoverdefsSpec
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private model_locallyPathConnected degree_positive continuousOn_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
open private nonconstant_of_proper degree_eqOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary
open private coordinate_degree_id holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

attribute [local instance] sphericalSpace
local instance : LocallyPathConnectedSpace S := model_locallyPathConnected .sphere
local instance : ConnectedSpace S := D12Complex.sphere_connected

/-- Every complementary component meets the boundary of a nonempty open set. -/
private theorem bordered_complement_connected_piece {V : Set S} (hV : IsOpen V)
    (hne : V.Nonempty) {a : S} (ha : a ∈ Vᶜ) :
    ∃ b ∈ frontier V, b ∈ connectedComponentIn Vᶜ a := by
  let K := connectedComponentIn Vᶜ a
  have haK : a ∈ K := mem_connectedComponentIn ha
  have hKV : K ⊆ Vᶜ := connectedComponentIn_subset _ _
  have hK : IsPreconnected K := isPreconnected_connectedComponentIn
  have hc : IsClosed K := by
    apply closure_subset_iff_isClosed.mp
    exact hK.closure.subset_connectedComponentIn (subset_closure haK)
      (closure_minimal hKV hV.isClosed_compl)
  by_contra! hn
  have hi : K ⊆ interior (Vᶜ) := by
    intro x hx
    by_contra hxi
    exact hn x (by rw [← frontier_compl]; exact ⟨subset_closure (hKV hx), hxi⟩) hx
  have ho : IsOpen K := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply Filter.mem_of_superset
      ((isOpen_interior.connectedComponentIn (x := x)).mem_nhds (mem_connectedComponentIn (hi hx)))
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hi hx))
      (fun _ hy => interior_subset (connectedComponentIn_subset _ _ hy)) |>.trans
      (by change connectedComponentIn Vᶜ x ⊆ connectedComponentIn Vᶜ a
          rw [← connectedComponentIn_eq hx])
  rcases isClopen_iff.mp ⟨hc, ho⟩ with he | he
  · simp [he] at haK
  · obtain ⟨x, hx⟩ := hne
    exact hKV (he ▸ mem_univ x) hx

private theorem analytic_curve_connected_pair {C : Set S} (hC : IsAnalyticJordanCurve C) :
    IsConnected C ∧ ∃ x ∈ C, ∃ y ∈ C, x ≠ y := by
  obtain ⟨γ, hγ, hi, rfl, _⟩ := hC
  constructor
  · rw [← image_univ]
    exact isConnected_univ.image γ hγ.continuousOn
  · let u : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : ℝ)
    have hu : u ≠ 0 := by
      exact (AddCircle.coe_eq_zero_iff_of_mem_Ico (show (1 / 2 : ℝ) ∈ Ico 0 1 from
        ⟨by norm_num, by norm_num⟩)).not.mpr (by norm_num)
    exact ⟨γ u, mem_range_self _, γ 0, mem_range_self _, hi.ne hu⟩

theorem analyticBordered_thick : analyticBordered_thick_type := by
  intro V hV
  obtain ⟨n, hn, C, hC, _, hfront⟩ := hV.2.2
  choose x hx y hy hxy using fun i => (analytic_curve_connected_pair (hC i)).2
  have hpos : ∀ i, 0 < dist (x i) (y i) := fun i => dist_pos.mpr (hxy i)
  let i₀ : Fin n := ⟨0, hn⟩
  have hsub : ∀ i, C i ⊆ Vᶜ := by
    intro i z hz
    have hf : z ∈ frontier V := hfront ▸ mem_iUnion_of_mem i hz
    rw [frontier, hV.1.interior_eq] at hf
    exact hf.2
  obtain ⟨z, hz, hdz⟩ := (analytic_curve_connected_pair (hC i₀)).1.isPreconnected.intermediate_value
    (hx i₀) (hy i₀) (continuous_const.dist continuous_id).continuousOn
    (show dist (x i₀) (y i₀) / 2 ∈ Icc (dist (x i₀) (x i₀)) (dist (x i₀) (y i₀)) by
      rw [dist_self]; constructor <;> linarith [hpos i₀])
  change dist (x i₀) z = _ at hdz
  have htrip : HasSeparatedComplementTriples ({V} : Set (Set S)) := by
    refine ⟨dist (x i₀) (y i₀) / 2, half_pos (hpos i₀), ?_⟩
    intro U hU
    rw [mem_singleton_iff] at hU
    subst U
    refine ⟨x i₀, hsub i₀ (hx i₀), y i₀, hsub i₀ (hy i₀), z, hsub i₀ hz, ?_⟩
    simp only [← sphericalSpace_dist]
    have ht := dist_triangle (x i₀) z (y i₀)
    rw [dist_comm z] at ht
    exact ⟨by linarith [hpos i₀], hdz.ge, by linarith⟩
  apply (uniformlyThick_iff_uniformlyPerfect_complements (fun U hU => by
    simpa only [mem_singleton_iff.mp hU] using hV.1) htrip).mpr
  -- Choose a common lower bound for the diameters of all boundary curves.
  obtain ⟨d, hd, hsmall⟩ : ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ dist (x i) (y i) := by
    classical
    let T := Finset.univ.image (fun i => dist (x i) (y i))
    have hT : T.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩
    refine ⟨T.min' hT, ?_, fun i => Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (T.min'_mem hT)
    rw [← hi]
    exact hpos i
  refine ⟨1, d / 2, by norm_num, by positivity, ?_⟩
  rintro E ⟨U, hu, rfl⟩
  rw [mem_singleton_iff] at hu
  subst U
  refine ⟨hV.1.isClosed_compl.isCompact, ?_⟩
  intro a ha r hr hrd
  obtain ⟨b, hb, hbK⟩ := bordered_complement_connected_piece hV.1 hV.2.1.nonempty ha
  rw [hfront] at hb
  obtain ⟨i, hbi⟩ := mem_iUnion.mp hb
  have hCK : C i ⊆ connectedComponentIn Vᶜ a := by
    rw [connectedComponentIn_eq hbK]
    exact (analytic_curve_connected_pair (hC i)).1.isPreconnected.subset_connectedComponentIn hbi (hsub i)
  have hfar : ∃ t ∈ connectedComponentIn Vᶜ a, r ≤ dist a t := by
    by_cases h : r ≤ dist a (x i)
    · exact ⟨_, hCK (hx i), h⟩
    · refine ⟨_, hCK (hy i), ?_⟩
      have ht := dist_triangle_left (x i) (y i) a
      linarith [hsmall i]
  obtain ⟨t, ht, hrt⟩ := hfar
  obtain ⟨w, hw, he⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn ha) ht (continuous_const.dist continuous_id).continuousOn
    (show r ∈ Icc (dist a a) (dist a t) by simpa using ⟨hr.le, hrt⟩)
  change dist a w = r at he
  exact ⟨w, connectedComponentIn_subset _ _ hw, by simp [← sphericalSpace_dist, he]⟩

theorem analyticBordered_green : analyticBordered_green_type := by
  intro V hV a ha
  obtain ⟨⟨_, _, _, _, _, _, hex⟩, _, _, hlim, _⟩ :=
    uniformlyThick_green (analyticBordered_thick hV)
  exact ⟨(hex V (mem_singleton _) a ha).1, hlim V (mem_singleton _) a ha⟩


open GermSpec
private abbrev SphereHol := Holomorphic (M := .sphere) (N := .sphere)
local notation "sphereDegree" => degree (M := Model.sphere) (N := Model.sphere)

private theorem nonconstant_of_injOn {U : Set S} {f : S → S}
    (ho : IsOpen U) (hi : InjOn f U) : ComponentwiseNonconstant U f := by
  intro a ha he
  have h := (ho.connectedComponentIn (x := a)).mem_nhds (mem_connectedComponentIn ha)
  have hnear : ∀ᶠ b in 𝓝[≠] a, b ∈ connectedComponentIn U a :=
    nhdsWithin_le_nhds h
  have hne : ∃ b ∈ connectedComponentIn U a, b ≠ a :=
    (hnear.and self_mem_nhdsWithin).exists
  obtain ⟨b, hb, hba⟩ := hne
  exact hba (hi (connectedComponentIn_subset _ _ hb) ha (he hb))

theorem weightedRamification_conformal_target : weightedRamification_conformal_target_type := by
  intro V W Y p q r hp hq hr hqY hrW hl hv x _
  have hqh : SphereHol W q := hq
  have hrh : SphereHol Y r := hr
  have hpH : SphereHol V p := hp.2.2.1
  have hmp := hp.2.2.2.1.choose
  have hnq := nonconstant_of_injOn ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) W q).mp hqh).1 hl.injOn
  have hnr := nonconstant_of_injOn ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) Y r).mp hrh).1 (show LeftInvOn q r Y from hv).injOn
  have hqr : ∀ a ∈ W, sphereDegree q a = 1 := by
    intro a ha
    have he := Germs.degree_comp hqh hrh hqY hnq hnr ha
    have hi := degree_eqOn ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) W q).mp hqh).1 (show EqOn (r ∘ q) id W from hl) ha
    have hid : sphereDegree id a = 1 :=
      coordinate_degree_id (Germs.chart_valid .sphere a) (Germs.chart_valid .sphere a)
    change sphereDegree (r ∘ q) a = sphereDegree id a at hi
    rw [hi, hid] at he
    exact Nat.eq_one_of_dvd_one ⟨_, he⟩
  have hdeg : ∀ a ∈ V, sphereDegree (q ∘ p) a = sphereDegree p a := by
    intro a ha
    rw [Germs.degree_comp hpH hqh hmp (nonconstant_of_proper hp.1 hp.2.2.2.1) hnq ha,
      hqr _ (hmp ha), mul_one]
  have hc : DegreeDefsSpec.criticalSet V (q ∘ p) = DegreeDefsSpec.criticalSet V p := by
    ext a
    change (a ∈ V ∧ 1 < sphereDegree (q ∘ p) a) ↔ (a ∈ V ∧ 1 < sphereDegree p a)
    exact and_congr_right fun ha => by rw [hdeg a ha]
  change BranchdefsSpec.weightedRamification V (q ∘ p) x =
    BranchdefsSpec.weightedRamification V p x
  unfold BranchdefsSpec.weightedRamification
  rw [hc]
  apply finsum_congr
  intro a
  change ((sphereDegree (q ∘ p) a - 1 : ℕ) : ℝ≥0∞) * _ =
    ((sphereDegree p a - 1 : ℕ) : ℝ≥0∞) * _
  rw [hdeg _ a.property.1]

private theorem finite_sum_subtype {A : Type*} {M : Type*} [AddCommMonoid M]
    {D : Set A} (hD : D.Finite) (f : A → M) :
    (∑ᶠ a : D, f a) = ∑ a ∈ hD.toFinset, f a := by
  classical
  let := hD.fintype
  rw [finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype hD.toFinset (fun _ => hD.mem_toFinset) f).symm

private theorem proper_fiber_finite {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) (a : S) :
    {b ∈ V | p b = a}.Finite :=
  Proper.finite_fibers (show SphereHol V p from hp.2.2.1)
    (nonconstant_of_proper hp.1 hp.2.2.2.1) hp.2.2.2.1 a

open private harmonic_on_of_local from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
open D12Complex (SphereCoordinate sphereCoordinate HarmonicOn)
local notation "sphereGreen" => GreenSpec.sphereGreen
local notation "sphereGreenExtended" => GreenSpec.sphereGreenExtended
local notation "IsSpherePositiveGreen" => GreenSpec.IsSpherePositiveGreen
local notation "SphereHarmonicOn" => GreenSpec.SphereHarmonicOn
local notation "HasSphereLogPole" => GreenSpec.HasSphereLogPole
local notation "ramificationOrder" => BranchdefsSpec.ramificationOrder
local notation "weightedRamification" => BranchdefsSpec.weightedRamification
open private spherePoleInChart chart_mem harmonicAt_of_mem harmonic_continuousOn
  sphereContinuousOn sphere_harmonic_sub sphere_harmonic_const
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
open private harmonic_restrict green_nonnegative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential
open private harmonic_finset_sum from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelSeries
open private chart_continuous chart_open chart_inverse_continuous analytic_germ
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private hyperbolic_of_triple from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness

private theorem bordered_green_positive {V : Set S} (hV : IsAnalyticBorderedDomain V)
    {a : S} (ha : a ∈ V) : IsSpherePositiveGreen V a (sphereGreen V a) := by
  have h := (sphereGreen_isLeast (analyticBordered_green hV a ha).1).1
  rwa [hV.2.1.isPreconnected.connectedComponentIn ha] at h

private theorem bordered_extended_symm {V : Set S} (hV : IsAnalyticBorderedDomain V)
    {a z : S} (ha : a ∈ V) (hz : z ∈ V) :
    sphereGreenExtended V a z = sphereGreenExtended V z a := by
  by_cases he : a = z
  · subst z; rfl
  have h1 : sphereGreenExtended V a z = ENNReal.ofReal (sphereGreen V a z) :=
    sphereGreenExtended_of_ne (Ne.symm he)
  have h2 : sphereGreenExtended V z a = ENNReal.ofReal (sphereGreen V z a) :=
    sphereGreenExtended_of_ne he
  rw [h1, h2]
  obtain ⟨σ, hσ, htrip⟩ := (analyticBordered_thick hV).1
  have hh := hyperbolic_of_triple hV.1 hσ (htrip V (mem_singleton V))
  rw [(sphereGreenSymmetric hh ha hz (analyticBordered_green hV a ha).1).2]

private theorem sphere_harmonic_comp {U T : Set S} {p : S → S} {u : S → ℝ}
    (hp : SphereHol U p) (hu : SphereHarmonicOn T u) (hm : MapsTo p U T) :
    SphereHarmonicOn U (u ∘ p) := by
  have hh := (Germs.holomorphic_iff (M := .sphere) (N := .sphere) U p).mp hp
  refine ⟨hh.1, fun c => ?_⟩
  apply harmonic_on_of_local (Harmonic.chartRegionOpen U hh.1 c)
  intro z hz
  let y := (sphereCoordinate c).symm z
  have hy : y ∈ U := hz.2
  have hyc : y ∈ (sphereCoordinate c).source := (sphereCoordinate c).map_target hz.1
  have hcz : sphereCoordinate c y = z := (sphereCoordinate c).right_inv hz.1
  let d := chosenChart .sphere (p y)
  have hd := Germs.chart_valid .sphere (p y)
  let F := coordinateMap (M := .sphere) (N := .sphere) c d p
  have hg := (hh.2 y hy).2 c d hyc hd
  rw [show (chart (M := .sphere) c) y = z from hcz] at hg
  obtain ⟨N, hzN, hN⟩ := hg
  have hzT : F z ∈ sphereChartRegion d T := chart_mem (hm hy) hd
  let A := sphereChartRegion c (U ∩ p ⁻¹' (sphereCoordinate d).source)
  have hAo : IsOpen A := Harmonic.chartRegionOpen _ ((continuousOn_holomorphic hp).isOpen_inter_preimage
    hh.1 (chart_open (M := .sphere) d)) c
  have hzA : z ∈ A := ⟨hz.1, hz.2, hd⟩
  let B := A ∩ N ∩ F ⁻¹' sphereChartRegion d T
  have hBopen : IsOpen B := by
    have hcont : ContinuousOn F (A ∩ N) := fun w hw =>
      (hN.2 w hw.2).continuousAt.continuousWithinAt
    apply hcont.isOpen_inter_preimage
    · exact hAo.inter hN.1
    · exact Harmonic.chartRegionOpen T hu.1 d
  refine ⟨B, ⟨⟨hzA, hzN⟩, hzT⟩, ?_⟩
  apply D12Complex.HarmonicRemovable.harmonicOn_congr
    (Harmonic.harmonicPullback _ B _ F (hu.2 d)
      ⟨hBopen, fun w hw => hN.2 w hw.1.2⟩ (fun _ hw => hw.2))
  intro w hw
  change u ((sphereCoordinate d).symm (F w)) = u (p ((sphereCoordinate c).symm w))
  have hwd : p ((sphereCoordinate c).symm w) ∈ (sphereCoordinate d).source := hw.1.1.2.2
  rw [show F w = sphereCoordinate d (p ((sphereCoordinate c).symm w)) from rfl,
    (sphereCoordinate d).left_inv hwd]

private theorem sphere_harmonic_finset_sum {A : Type*} {U : Set S} (hU : IsOpen U)
    (s : Finset A) (u : A → S → ℝ) (w : A → ℝ)
    (hu : ∀ i ∈ s, SphereHarmonicOn U (u i)) :
    SphereHarmonicOn U (fun z => ∑ i ∈ s, w i * u i z) := by
  refine ⟨hU, fun c => ?_⟩
  apply harmonic_finset_sum (Harmonic.chartRegionOpen U hU c) s
  intro i hi
  apply (D12Complex.HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _
    (Harmonic.chartRegionOpen U hU c)).mpr
  intro z hz
  exact (harmonicAt_of_mem ((hu i hi).2 c) hz).const_smul (c := w i)

private theorem pole_correction_limit {V : Set S} {a : S} {g : S → ℝ}
    (hV : IsOpen V) (ha : a ∈ V) (hg : HasSphereLogPole V a g)
    (c : SphereCoordinate) (hc : a ∈ (sphereCoordinate c).source) :
    ∃ l : ℝ, Tendsto (fun y => g y + Real.log ‖sphereCoordinate c y - sphereCoordinate c a‖)
      (𝓝[≠] a) (𝓝 l) := by
  obtain ⟨r, hr, _, v, hv, he⟩ := spherePoleInChart hV ha hg hc
  have hcont := chart_continuous (M := .sphere) c hc
  have hlim := ((harmonicAt_of_mem hv (mem_ball_self hr)).1.continuousAt.comp hcont).tendsto
  refine ⟨_, (hlim.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((chart_open (M := .sphere) c).mem_nhds hc),
    nhdsWithin_le_nhds (hcont (isOpen_ball.mem_nhds (mem_ball_self hr))),
    self_mem_nhdsWithin] with y hy hyr hya
  change sphereCoordinate c y ∈ ball (sphereCoordinate c a) r at hyr
  have hn : sphereCoordinate c y ≠ sphereCoordinate c a :=
    fun h => hya ((sphereCoordinate c).injOn hy hc h)
  simpa only [Function.comp_apply, (sphereCoordinate c).left_inv hy] using he ⟨hyr, hn⟩

/-- The local degree is the coefficient of the pulled-back logarithmic pole. -/
private theorem map_log_correction {V : Set S} {p : S → S} {b : S}
    (hp : SphereHol V p) (hn : ComponentwiseNonconstant V p) (hb : b ∈ V)
    (c d : SphereCoordinate) (hc : b ∈ (sphereCoordinate c).source)
    (hd : p b ∈ (sphereCoordinate d).source) :
    ∃ l : ℝ, Tendsto (fun y =>
      Real.log ‖sphereCoordinate d (p y) - sphereCoordinate d (p b)‖ -
        (sphereDegree p b : ℝ) * Real.log ‖sphereCoordinate c y - sphereCoordinate c b‖)
      (𝓝[≠] b) (𝓝 l) := by
  let F := coordinateMap (M := .sphere) (N := .sphere) c d p
  let z := sphereCoordinate c b
  let D : ℂ → ℂ := fun w => F w - sphereCoordinate d (p b)
  have hD : AnalyticAt ℂ D z := by
    have hF : AnalyticAt ℂ F z :=
      analytic_germ.mp (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) V p).mp hp).2 b hb |>.2 c d hc hd)
    exact hF.sub analyticAt_const
  have hord := Germs.degree_in_charts (M := .sphere) (N := .sphere) c d hp hb hc hd
  change (analyticOrderAt D z).toNat = sphereDegree p b at hord
  have hfin : analyticOrderAt D z ≠ ⊤ := by
    intro ht
    have hpos := degree_positive hp hn hb
    rw [← hord, ht] at hpos
    exact (lt_irrefl 0) hpos
  have ho : analyticOrderAt D z = (sphereDegree p b : ℕ∞) := by
    rw [← hord, ENat.natCast_toNat_eq_self.mpr hfin]
  obtain ⟨k, hk, hk0, he⟩ := hD.analyticOrderAt_eq_natCast.mp ho
  have hcc := chart_continuous (M := .sphere) c hc
  have hkl : ContinuousAt (fun y => Real.log ‖k (sphereCoordinate c y)‖) b := by
    apply ContinuousAt.comp' (g := Real.log) (f := fun y => ‖k (sphereCoordinate c y)‖)
    · exact Real.continuousAt_log (norm_ne_zero_iff.mpr hk0)
    · exact (ContinuousAt.comp' (g := k) hk.continuousAt hcc).norm
  refine ⟨_, (hkl.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  have hkne : ∀ᶠ w in 𝓝 z, k w ≠ 0 :=
    hk.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hk0)
  filter_upwards [nhdsWithin_le_nhds (hcc (he.and hkne)),
    nhdsWithin_le_nhds ((chart_open (M := .sphere) c).mem_nhds hc), self_mem_nhdsWithin]
    with y hy hys hya
  have hnz : sphereCoordinate c y ≠ z :=
    fun hh => hya ((sphereCoordinate c).injOn hys hc hh)
  have hfact := hy.1
  simp only [smul_eq_mul] at hfact
  change F (sphereCoordinate c y) - sphereCoordinate d (p b) =
    (sphereCoordinate c y - z) ^ sphereDegree p b * k (sphereCoordinate c y) at hfact
  rw [show F (sphereCoordinate c y) = sphereCoordinate d (p y) from
    congrArg (fun v => sphereCoordinate d (p v)) ((sphereCoordinate c).left_inv hys)] at hfact
  have hky : k (sphereCoordinate c y) ≠ 0 := hy.2
  rw [hfact, norm_mul, norm_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr hnz))) (norm_ne_zero_iff.mpr hky), Real.log_pow]
  ring

private theorem harmonic_remove_finite {U : Set S} (hU : IsOpen U) (s : Finset S)
    (hs : (s : Set S) ⊆ U) (u : S → ℝ)
    (hu : SphereHarmonicOn (U \ (s : Set S)) u)
    (hl : ∀ b ∈ s, ∃ l : ℝ, Tendsto u (𝓝[≠] b) (𝓝 l)) :
    ∃ v, SphereHarmonicOn U v ∧ EqOn v u (U \ (s : Set S)) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    exact ⟨u, by simpa using hu, fun _ _ => rfl⟩
  | insert b s hb ih =>
    have hbU : b ∈ U := hs (Finset.mem_insert_self _ _)
    have hsU : (s : Set S) ⊆ U \ {b} := by
      intro a ha
      exact ⟨hs (Finset.mem_insert_of_mem ha), fun he => hb ((mem_singleton_iff.mp he) ▸ ha)⟩
    have he : (U \ {b}) \ (s : Set S) = U \ (↑(insert b s) : Set S) := by
      ext a
      simp [and_assoc, not_or]
    obtain ⟨v, hv, hev⟩ := ih (hU.sdiff isClosed_singleton) hsU (he ▸ hu)
      (fun a ha => hl a (Finset.mem_insert_of_mem ha))
    obtain ⟨l, hlim⟩ := hl b (Finset.mem_insert_self _ _)
    have hnear : ∀ᶠ y in 𝓝[≠] b, y ∈ U \ {b} ∧ y ∉ (s : Set S) := by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hbU), self_mem_nhdsWithin,
        nhdsWithin_le_nhds (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hb)] with y hy hn hys
      exact ⟨⟨hy, hn⟩, hys⟩
    have hvl : Tendsto v (𝓝[≠] b) (𝓝 l) :=
      hlim.congr' (hnear.mono fun y hy => (hev hy).symm)
    have hbnd : ∀ᶠ y in 𝓝[U \ {b}] b, |v y| ≤ |l| + 1 := by
      apply ((hvl.abs.eventually_lt_const (by linarith : |l| < |l| + 1)).mono
        (fun _ h => h.le)).filter_mono
      exact nhdsWithin_mono _ (sdiff_subset_compl _ _)
    obtain ⟨w, hw, hew, _⟩ := Harmonic.sphereRemovable U b v hU hbU hv ⟨_, hbnd⟩
    exact ⟨w, hw, fun y hy => (hew (sdiff_subset_sdiff_right (by simp) hy)).trans (hev (he.symm ▸ hy))⟩

private theorem proper_green_pullback_real {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {a : S} (ha : a ∈ W)
    {z : S} (hz : z ∈ V) (hza : p z ≠ a) :
    sphereGreen W a (p z) =
      ∑ b ∈ (proper_fiber_finite hp a).toFinset, (sphereDegree p b : ℝ) * sphereGreen V b z := by
  classical
  let s := (proper_fiber_finite hp a).toFinset
  let u : S → ℝ := fun y => sphereGreen W a (p y)
  let g : S → ℝ := fun y => ∑ b ∈ s, (sphereDegree p b : ℝ) * sphereGreen V b y
  let J := V \ (s : Set S)
  have hmem (b : S) : b ∈ s ↔ b ∈ V ∧ p b = a := (proper_fiber_finite hp a).mem_toFinset
  have hsV : (s : Set S) ⊆ V := fun _ hb => ((hmem _).mp hb).1
  have hVo := hp.1.1
  have hJo : IsOpen J := hVo.sdiff s.finite_toSet.isClosed
  have hpH : SphereHol V p := hp.2.2.1
  have hpC := (Germs.holomorphic_iff (M := .sphere) (N := .sphere) V p).mp hpH
  have hmp := hp.2.2.2.1.choose
  have hnp := nonconstant_of_proper hp.1 hp.2.2.2.1
  have hG := bordered_green_positive hp.2.1 ha
  have hGh (b : S) (hb : b ∈ s) := bordered_green_positive hp.1 (hsV hb)
  have hu : SphereHarmonicOn J u :=
    sphere_harmonic_comp (holomorphic_restrict hpH hJo sdiff_subset) hG.2.2.1
      (fun y hy => ⟨hmp hy.1, fun h => hy.2 ((hmem _).mpr ⟨hy.1, h⟩)⟩)
  have hg : SphereHarmonicOn J g := sphere_harmonic_finset_sum hJo s
    (sphereGreen V) (fun b => (sphereDegree p b : ℝ)) (fun b hb =>
      harmonic_restrict (hGh b hb).2.2.1 hJo fun y hy => ⟨hy.1, fun e => hy.2
        ((mem_singleton_iff.mp e).symm ▸ hb)⟩)
  -- Near each fiber point, only its own Green term has a logarithmic singularity.
  have hlim (b : S) (hb : b ∈ s) :
      ∃ l : ℝ, Tendsto (fun y => u y - g y) (𝓝[≠] b) (𝓝 l) := by
    have hbV := hsV hb
    have hba := ((hmem _).mp hb).2
    let c := chosenChart .sphere b
    let d := chosenChart .sphere (p b)
    have hc := Germs.chart_valid .sphere b
    have hd := Germs.chart_valid .sphere (p b)
    have hd' : a ∈ (sphereCoordinate d).source := hba ▸ hd
    have hp' : Tendsto p (𝓝[≠] b) (𝓝[≠] a) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hba ▸ (hpC.2 b hbV).1.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hbV),
        nhdsWithin_le_nhds ((s.erase b).finite_toSet.isClosed.isOpen_compl.mem_nhds
          (by simp : b ∉ (↑(s.erase b) : Set S))), self_mem_nhdsWithin] with y hy hn hne
      exact fun he => hn (Finset.mem_erase.mpr ⟨hne, (hmem _).mpr ⟨hy, he⟩⟩)
    obtain ⟨_, h1⟩ := pole_correction_limit hp.2.1.1 ha hG.2.2.2.1 d hd'
    obtain ⟨_, h2⟩ := pole_correction_limit hVo hbV (hGh b hb).2.2.2.1 c hc
    obtain ⟨_, h3⟩ := map_log_correction hpH hnp hbV c d hc hd
    have hh (i : S) (hi : i ∈ s.erase b) :
        Tendsto (fun y => (sphereDegree p i : ℝ) * sphereGreen V i y) (𝓝 b)
          (𝓝 ((sphereDegree p i : ℝ) * sphereGreen V i b)) := by
      have hij := Finset.mem_erase.mp hi
      have hct := sphereContinuousOn (hGh i hij.2).2.2.1
      exact tendsto_const_nhds.mul
        ((hct b ⟨hbV, hij.1.symm⟩).continuousAt
          ((hVo.sdiff isClosed_singleton).mem_nhds ⟨hbV, hij.1.symm⟩))
    have h4 := (tendsto_finsetSum (s.erase b) hh).mono_left (nhdsWithin_le_nhds (s := {b}ᶜ))
    have ht := (((h1.comp hp').sub h3).sub (h2.const_mul (sphereDegree p b : ℝ))).sub h4
    exact ⟨_, ht.congr (by
      intro y
      rw [show g y = (∑ i ∈ s.erase b, (sphereDegree p i : ℝ) * sphereGreen V i y) +
        (sphereDegree p b : ℝ) * sphereGreen V b y from (Finset.sum_erase_add _ _ hb).symm]
      simp only [Function.comp_apply, u, hba]
      ring)⟩
  obtain ⟨v, hv, he⟩ := harmonic_remove_finite hVo s hsV (fun y => u y - g y)
    (sphere_harmonic_sub hu hg) hlim
  have hbdy : ∀ b ∈ frontier V, Tendsto v (𝓝[V] b) (𝓝 0) := by
    intro b hb
    obtain ⟨U, p', hU, hp', hep, _⟩ := hp.2.2.2.2
    have hpb := AnalyticBoundary.boundary_maps_to hp hU hp' hep hb
    have hpc := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) U p').mp hp').2 b (hU (frontier_subset_closure hb)) |>.1
    have hu0 : Tendsto u (𝓝[V] b) (𝓝 0) :=
      (((analyticBordered_green hp.2.1 a ha).2 _ hpb).comp
        (hpc.tendsto.mono_left nhdsWithin_le_nhds)).congr'
          (Filter.Eventually.mono self_mem_nhdsWithin fun _ hy => congrArg (sphereGreen W a) (hep hy))
    have hg0a (i : S) (hi : i ∈ s) :
        Tendsto (fun y => (sphereDegree p i : ℝ) * sphereGreen V i y) (𝓝 b) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        ((analyticBordered_green hp.1 i (hsV hi)).2 b hb)
    have hg0 : Tendsto g (𝓝[V] b) (𝓝 0) := by
      simpa [g] using (tendsto_finsetSum s hg0a).mono_left (nhdsWithin_le_nhds (s := V))
    have hbV : b ∉ V := fun h => hb.2 (hVo.interior_eq.symm ▸ h)
    have hbs : b ∉ (s : Set S) := fun h => hbV (hsV h)
    refine (by simpa only [sub_zero] using hu0.sub hg0 :
      Tendsto (fun y => u y - g y) (𝓝[V] b) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hbs)] with y hy hys
    exact (he ⟨hy, hys⟩).symm
  have hproper : V ≠ univ := by
    obtain ⟨σ, hσ, h⟩ := (analyticBordered_thick hp.1).1
    obtain ⟨b, hb, _⟩ := h V (mem_singleton _)
    exact fun e => hb (e ▸ mem_univ b)
  have upper {v : S → ℝ} (hv : SphereHarmonicOn V v)
      (hl : ∀ b ∈ frontier V, Tendsto v (𝓝[V] b) (𝓝 0)) : v z ≤ 0 := by
    apply Harmonic.sphereBoundaryMaximum V v 0 hp.1.2.1 hproper hv _ z hz
    intro b hb ε hε
    exact ((hl b hb).eventually_lt_const (by simpa using hε : 0 < 0 + ε)).mono fun _ h => h.le
  have h1 := upper hv hbdy
  have h2 := upper (sphere_harmonic_sub (sphere_harmonic_const V hVo 0) hv)
    (fun b hb => by
      have ht := (hbdy b hb).neg
      simpa [sphere_harmonic_const, sub_eq_add_neg] using ht)
  have hzJ : z ∈ J := ⟨hz, fun h => hza ((hmem _).mp h).2⟩
  have hez := he hzJ
  change u z = g z
  change 0 - v z ≤ 0 at h2
  linarith

theorem proper_green_pullback : proper_green_pullback_type := by
  classical
  intro V W p hp a ha z hz
  have hmp := hp.2.2.2.1.choose
  change sphereGreenExtended W (p z) a =
    ∑ᶠ b : {b ∈ V | p b = a}, (sphereDegree p b : ℝ≥0∞) * sphereGreenExtended V z b
  rw [bordered_extended_symm hp.2.1 (hmp hz) ha,
    finite_sum_subtype (proper_fiber_finite hp a) (fun b => (sphereDegree p b : ℝ≥0∞) * sphereGreenExtended V z b)]
  by_cases he : p z = a
  · have ht : sphereGreenExtended W a (p z) = ⊤ :=
      he.symm ▸ sphereGreenExtended_pole (analyticBordered_green hp.2.1 a ha).1
    rw [ht]
    have hzF : z ∈ (proper_fiber_finite hp a).toFinset := (Set.Finite.mem_toFinset _).mpr ⟨hz, he⟩
    symm
    apply top_unique
    calc
      ⊤ = (sphereDegree p z : ℝ≥0∞) * sphereGreenExtended V z z := by
        have htop : sphereGreenExtended V z z = ⊤ :=
          sphereGreenExtended_pole (analyticBordered_green hp.1 z hz).1
        rw [htop, ENNReal.mul_top]
        exact_mod_cast (degree_positive (show SphereHol V p from hp.2.2.1)
          (nonconstant_of_proper hp.1 hp.2.2.2.1) hz).ne'
      _ ≤ _ := Finset.single_le_sum (f := fun b : S =>
        (sphereDegree p b : ℝ≥0∞) * sphereGreenExtended V z b) (fun _ _ => bot_le) hzF
  · have hreal : sphereGreenExtended W a (p z) = ENNReal.ofReal (sphereGreen W a (p z)) :=
      sphereGreenExtended_of_ne he
    rw [hreal, proper_green_pullback_real hp ha hz he, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro b hb
      have h := (Set.Finite.mem_toFinset _).mp hb
      have hzb : z ≠ b := fun e => he (e.symm ▸ h.2)
      have hbz : sphereGreenExtended V b z = ENNReal.ofReal (sphereGreen V b z) :=
        sphereGreenExtended_of_ne hzb
      rw [bordered_extended_symm hp.1 hz h.1, hbz,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · intro b hb
      exact mul_nonneg (Nat.cast_nonneg _) (green_nonnegative V b z)

private theorem proper_weight_on_finset {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) (x : S) {s : Finset S}
    (hs : DegreeDefsSpec.criticalSet V p ⊆ s) (hV : (s : Set S) ⊆ V) :
    weightedRamification V p x =
      ∑ b ∈ s, (ramificationOrder p b : ℝ≥0∞) * sphereGreenExtended V x b := by
  classical
  unfold BranchdefsSpec.weightedRamification
  rw [finite_sum_subtype (AnalyticBoundary.finite_critical_set hp)
    (fun b => (ramificationOrder p b : ℝ≥0∞) * sphereGreenExtended V x b)]
  apply Finset.sum_subset
  · intro b hb
    exact hs ((Set.Finite.mem_toFinset _).mp hb)
  · intro b hb hn
    have hdeg : ¬ 1 < sphereDegree p b :=
      fun h => hn ((Set.Finite.mem_toFinset _).mpr ⟨hV hb, h⟩)
    have hzero : ramificationOrder p b = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt hdeg)
    simp [hzero]

theorem weightedRamification_comp : weightedRamification_comp_type := by
  classical
  intro V W Y p q hp hq x hx
  let Cp := DegreeDefsSpec.criticalSet V p
  let Cq := DegreeDefsSpec.criticalSet W q
  have hfq : Cq.Finite := AnalyticBoundary.finite_critical_set hq
  let A := DegreeDefsSpec.criticalSet V (q ∘ p)
  have hpq := AnalyticBoundary.comp hp hq
  have hA : A.Finite := AnalyticBoundary.finite_critical_set hpq
  let s := hA.toFinset
  let t := hfq.toFinset
  have hmp := hp.2.2.2.1.choose
  have hpH : SphereHol V p := hp.2.2.1
  have hqH : SphereHol W q := hq.2.2.1
  have hnp := nonconstant_of_proper hp.1 hp.2.2.2.1
  have hnq := nonconstant_of_proper hq.1 hq.2.2.2.1
  have hdeg (b : S) (hb : b ∈ V) :
      sphereDegree (q ∘ p) b = sphereDegree p b * sphereDegree q (p b) :=
    Germs.degree_comp hpH hqH hmp hnp hnq hb
  -- Use the critical set of the composite as a common finite summation set.
  have hcrit (b : S) (hb : b ∈ V) :
      b ∈ A ↔ b ∈ Cp ∨ p b ∈ Cq := by
    have hdp := degree_positive hpH hnp hb
    have hdq := degree_positive hqH hnq (hmp hb)
    change (b ∈ V ∧ 1 < sphereDegree (q ∘ p) b) ↔
      (b ∈ V ∧ 1 < sphereDegree p b) ∨ (p b ∈ W ∧ 1 < sphereDegree q (p b))
    rw [hdeg b hb]
    simp only [hb, hmp hb, true_and]
    rw [Nat.one_lt_mul_iff]
    exact ⟨fun h => h.2.2, fun h => ⟨hdp, hdq, h⟩⟩
  have hsV : (s : Set S) ⊆ V := fun b hb => ((Set.Finite.mem_toFinset _).mp hb).1
  have hsP : Cp ⊆ (s : Set S) := fun b hb => (Set.Finite.mem_toFinset _).mpr
    ((hcrit b hb.1).mpr (Or.inl hb))
  let g := sphereGreenExtended V x
  let f : S → ℝ≥0∞ := fun b =>
    (ramificationOrder q (p b) : ℝ≥0∞) * ((sphereDegree p b : ℝ≥0∞) * g b)
  have hsplit (b : S) (hb : b ∈ s) :
      (ramificationOrder (q ∘ p) b : ℝ≥0∞) * g b =
        (ramificationOrder p b : ℝ≥0∞) * g b + f b := by
    have hpb := hsV hb
    have hdp := degree_positive hpH hnp hpb
    have hdq := degree_positive hqH hnq (hmp hpb)
    have he : ramificationOrder (q ∘ p) b =
        ramificationOrder p b + ramificationOrder q (p b) * sphereDegree p b := by
      change sphereDegree (q ∘ p) b - 1 =
        sphereDegree p b - 1 + (sphereDegree q (p b) - 1) * sphereDegree p b
      rw [hdeg b hpb, Nat.sub_mul, Nat.one_mul, Nat.mul_comm (sphereDegree q (p b))]
      have hm : sphereDegree p b ≤ sphereDegree p b * sphereDegree q (p b) :=
        Nat.le_mul_of_pos_right _ hdq
      change 0 < sphereDegree p b at hdp
      omega
    rw [he, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc]
  have hfiber (a : S) (ha : a ∈ t) :
      s.filter (fun b => p b = a) = (proper_fiber_finite hp a).toFinset := by
    ext b
    rw [Finset.mem_filter, (proper_fiber_finite hp a).mem_toFinset]
    refine ⟨fun h => ⟨hsV h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    exact (Set.Finite.mem_toFinset _).mpr ((hcrit b h.1).mpr
      (Or.inr (h.2 ▸ (Set.Finite.mem_toFinset _).mp ha)))
  have hz (b : S) (hb : b ∈ s) (hbt : p b ∉ t) : f b = 0 := by
    have hn : ¬ 1 < sphereDegree q (p b) :=
      fun h => hbt ((Set.Finite.mem_toFinset _).mpr ⟨hmp (hsV hb), h⟩)
    have h0 : ramificationOrder q (p b) = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt hn)
    simp [f, h0]
  rw [proper_weight_on_finset hpq x (fun _ => (Set.Finite.mem_toFinset _).mpr) hsV,
    proper_weight_on_finset hp x hsP hsV,
    proper_weight_on_finset hq (p x) (fun _ => hfq.mem_toFinset.mpr)
      (fun b hb => (hfq.mem_toFinset.mp hb).1)]
  change (∑ b ∈ s, (ramificationOrder (q ∘ p) b : ℝ≥0∞) * g b) = _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  calc
    ∑ b ∈ s, f b = ∑ b ∈ s.filter (fun b => p b ∈ t), f b :=
      (Finset.sum_subset (Finset.filter_subset _ _) (fun b hb hnot =>
        hz b hb (fun ht => hnot (Finset.mem_filter.mpr ⟨hb, ht⟩)))).symm
    _ = ∑ a ∈ t, ∑ b ∈ s.filter (fun b => p b = a), f b :=
      (Finset.sum_fiberwise_eq_sum_filter s t p f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      have haW : a ∈ W := (hfq.mem_toFinset.mp ha).1
      rw [proper_green_pullback hp a haW x hx,
        finite_sum_subtype (proper_fiber_finite hp a)
          (fun b => (DegreeDefsSpec.localDegree p b : ℝ≥0∞) * sphereGreenExtended V x b),
        Finset.mul_sum, hfiber a ha]
      apply Finset.sum_congr rfl
      intro b hb
      have he := ((Set.Finite.mem_toFinset _).mp hb).2
      simp only [f, he, g]
      rfl

end YeChenII
