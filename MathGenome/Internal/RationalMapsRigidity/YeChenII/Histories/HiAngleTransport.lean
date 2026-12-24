import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiAngleTransport
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Angular
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
import Mathlib.Topology.DiscreteSubset

noncomputable section

local instance : MeasureTheory.Measure.IsOpenPosMeasure YeChenII.DiskSpec.planeArea :=
  inferInstanceAs (MeasureTheory.Measure.IsOpenPosMeasure (MeasureTheory.volume : MeasureTheory.Measure ℂ))

open Set Filter MeasureTheory
open scoped Topology

namespace YeChenII

open DiskSpec CoefficientSpec GermSpec CompactConvergenceSpec HiAngleTransportSpec

local notation "areaC" => DiskSpec.planeArea
local notation "pull" => CoefficientSpec.planeBeltramiPull

open private localL1_unique eventually_mapsTo_compact from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private componentwiseNonconstant_of_injOn degree_one_of_injOn
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem continuousOn_radial (w : ℂ) :
    ContinuousOn (fun z : ℂ => (z - w) / (‖z - w‖ : ℂ)) ({w}ᶜ : Set ℂ) := by
  apply (continuous_id.sub continuous_const).continuousOn.div
    (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const).norm).continuousOn
  intro z hz
  change (↑‖z - w‖ : ℂ) ≠ 0
  exact_mod_cast norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)

theorem angularPhase_noContinuousRepresentative : angularPhase_noContinuousRepresentative_type := by
  intro w r τ hr hτ hunit
  rintro ⟨h, hh, hae⟩
  have he := Measure.eqOn_open_of_ae_eq hae (Metric.isOpen_ball.sdiff isClosed_singleton)
    (hh.mono sdiff_subset) (((continuousOn_radial w).mono fun _ hz => hz.2).mul
      (hτ.mono sdiff_subset))
  have hw : w ∈ disk w r := Metric.mem_ball_self hr
  have ray (a : ℂ) (ha : ‖a‖ = 1) : h w = a * τ w := by
    let p : ℝ → ℂ := fun t => w + (t : ℂ) * a
    have hp : Continuous p := by fun_prop
    have hball : MapsTo p (Icc 0 (r / 2)) (disk w r) := by
      intro t ht
      change dist (w + (t : ℂ) * a) w < r
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        ha, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2]
    have hpos : 0 < r / 2 := by positivity
    have he' : EqOn (h ∘ p) (fun t => a * τ (p t)) (Ioo 0 (r / 2)) := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      have hza : p t - w = (t : ℂ) * a := add_sub_cancel_left ..
      have ha0 : a ≠ 0 := by intro e; simp [e] at ha
      have hne : p t ≠ w := sub_ne_zero.mp (hza ▸ mul_ne_zero ht0 ha0)
      have eq := he (x := p t) ⟨hball (Ioo_subset_Icc_self ht), hne⟩
      change h (p t) = (p t - w) / (‖p t - w‖ : ℂ) * τ (p t) at eq
      rw [hza, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1, mul_comm (t : ℂ) a, mul_div_cancel_right₀ _ ht0] at eq
      exact eq
    have hcl : Icc 0 (r / 2) ⊆ closure (Ioo 0 (r / 2)) := by
      rw [closure_Ioo hpos.ne]
    have hz := he'.of_subset_closure (hh.comp hp.continuousOn hball)
      (continuousOn_const.mul (hτ.comp hp.continuousOn hball)) Ioo_subset_Icc_self hcl
      (show (0 : ℝ) ∈ Icc 0 (r / 2) from ⟨le_rfl, hpos.le⟩)
    simpa [p, Function.comp_def] using hz
  have h₁ := ray 1 (by simp)
  have h₂ := ray (-1) (by simp)
  have hz : τ w = 0 := by
    simp only [one_mul, neg_mul, one_mul] at h₁ h₂
    have hzero : (2 : ℂ) * τ w = 0 := by linear_combination h₂ - h₁
    exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  simpa [hz] using hunit w hw

private theorem localL1_mono {ι : Type*} {l : Filter ι} {A : ι → Set ℂ}
    {F : ι → ℂ → ℂ} {U V : Set ℂ} {f : ℂ → ℂ}
    (h : CoefficientTendstoLocallyL1 l A F U f) (hVU : V ⊆ U) :
    CoefficientTendstoLocallyL1 l A F V f :=
  ⟨fun K hK hKV => h.1 K hK (hKV.trans hVU), fun K hK hKV => h.2 K hK (hKV.trans hVU)⟩

theorem angularSingularities_isolated : angularSingularities_isolated_type := by
  intro ι l _ A F w hw
  obtain ⟨r, hr, τ, ν, hc, _, _, hν, hlim⟩ := hw
  refine ⟨r, hr, fun z hz hzsing => ?_⟩
  by_contra hzw
  obtain ⟨s, hs, σ, η, hσ, hunit, _, hη, hlim'⟩ := hzsing
  have ho : IsOpen ((disk w r \ {w}) ∩ disk z s) :=
    (Metric.isOpen_ball.sdiff isClosed_singleton).inter Metric.isOpen_ball
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.mp ho z ⟨⟨hz, hzw⟩, Metric.mem_ball_self hs⟩
  have ht₁ : disk z t ⊆ disk w r \ {w} := hsub.trans inter_subset_left
  have ht₂ : disk z t ⊆ disk z s := hsub.trans inter_subset_right
  have he : (ν : ℂ → ℂ) =ᵐ[(areaC).restrict (disk z t)] (η : ℂ → ℂ) :=
    localL1_unique (M := .plane) (D := disk z t) Metric.isOpen_ball
    (localL1_mono hlim (ht₁.trans sdiff_subset)) (localL1_mono hlim' ht₂)
    (Eventually.of_forall fun _ => EventuallyEq.rfl)
  apply angularPhase_noContinuousRepresentative ht (hσ.mono ht₂)
    (fun x hx => hunit x (ht₂ hx))
  refine ⟨fun x => (x - w) / (‖x - w‖ : ℂ) * τ x, ?_, ?_⟩
  · exact ((continuousOn_radial w).mono fun x hx => (ht₁ hx).2).mul
      (hc.mono (ht₁.trans sdiff_subset))
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (sdiff_subset.trans ht₁) hν,
      ae_restrict_of_ae_restrict_of_subset sdiff_subset he,
      ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_left ht₂) hη] with x h₁ h₂ h₃
    exact h₁.symm.trans (h₂.trans h₃)

theorem angularSingularities_countable : angularSingularities_countable_type := by
  intro ι l _ A F
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply IsDiscrete.of_nhdsWithin
  intro w hw
  obtain ⟨r, hr, hi⟩ := angularSingularities_isolated hw
  apply Filter.le_pure_iff.mpr
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨_, Metric.ball_mem_nhds w hr, fun z hz => hi z hz.1 hz.2⟩


open CoefficientLawsSpec LimitSpec

private theorem restrict_puncture (U : Set ℂ) (x : ℂ) :
    (areaC).restrict (U \ {x}) = (areaC).restrict U := by
  apply Measure.restrict_congr_set
  have hn : ∀ᵐ z ∂areaC, z ≠ x := ae_iff.mpr (by
    change areaC {z | ¬ z ≠ x} = 0
    simpa only [DiskSpec.planeArea, not_not, ofPred_eq_eq_singleton] using
      (measure_singleton x : (volume : Measure ℂ) {x} = 0))
  filter_upwards [hn] with z hz
  simp [hz]

private theorem holomorphicConvergence_mono {ι : Type*} {l : Filter ι}
    {D V : Set ℂ} {A : ι → Set ℂ} {F : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (h : HolomorphicConvergence (M := .plane) (N := .plane) l A F D g)
    (hV : IsOpen V) (hs : V ⊆ D) :
    HolomorphicConvergence (M := .plane) (N := .plane) l A F V g :=
  ⟨hV, h.2.1, fun K hK hk => h.2.2.1 K hK (hk.trans hs),
    fun K hK hk => h.2.2.2 K hK (hk.trans hs)⟩

private theorem localL1_congr {ι : Type*} {l : Filter ι} {A B : ι → Set ℂ}
    {U : Set ℂ} {F G : ι → ℂ → ℂ} {f g : ℂ → ℂ}
    (h : CoefficientTendstoLocallyL1 l A F U f)
    (hB : EventuallyContainsCompacts l B U) (hfg : f =ᵐ[(areaC).restrict U] g)
    (hFG : ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      ∀ᶠ i in l, F i =ᵐ[(areaC).restrict K] G i) :
    CoefficientTendstoLocallyL1 l B G U g := by
  refine ⟨hB, fun K hK hKU => ?_⟩
  have he := ae_restrict_of_ae_restrict_of_subset hKU hfg
  obtain ⟨hI, hFi, hl⟩ := h.2 K hK hKU
  refine ⟨hI.congr he, ?_, ?_⟩
  · filter_upwards [hFi, hFG K hK hKU] with i hi heq
    exact hi.congr heq
  · apply hl.congr'
    filter_upwards [hFG K hK hKU] with i hi
    apply integral_congr_ae
    filter_upwards [hi, he] with z hz hz'
    rw [hz, hz']

private theorem phase_factor {D : Set ℂ} {g τ : ℂ → ℂ} {x : ℂ} {s : ℝ}
    (hg : Holomorphic (M := .plane) (N := .plane) D g)
    (hx : x ∈ D) (hdeg : degree (M := .plane) (N := .plane) g x = 1)
    (hs : 0 < s) (hτ : ContinuousOn τ (disk (g x) s))
    (hunit : ∀ z ∈ disk (g x) s, ‖τ z‖ = 1) :
    ∃ r > 0, disk x r ⊆ D ∧ MapsTo g (disk x r) (disk (g x) s) ∧
      ∃ σ : ℂ → ℂ, ContinuousOn σ (disk x r) ∧
        (∀ z ∈ disk x r, ‖σ z‖ = 1) ∧
        EqOn (pull g (fun z => (z - g x) / (‖z - g x‖ : ℂ) * τ z))
          (fun z => (z - x) / (‖z - x‖ : ℂ) * σ z) (disk x r) := by
  have hd : DifferentiableOn ℂ g D := fun z hz => (hg.2 z hz).differentiableWithinAt
  have ha := hd.analyticOnNhd hg.1 x hx
  have hsub : AnalyticAt ℂ (fun z => g z - g x) x := ha.sub analyticAt_const
  have ho : analyticOrderNatAt (fun z => g z - g x) x = 1 := hdeg
  have hfinite : analyticOrderAt (fun z => g z - g x) x ≠ ⊤ := by
    intro ht
    simp [analyticOrderNatAt, ht] at ho
  obtain ⟨k, hk, hkx, hfac⟩ := (hsub.analyticOrderNatAt_eq_iff hfinite).mp ho
  have hfac' : ∀ᶠ z in 𝓝 x, g z - g x = (z - x) * k z := by
    simpa only [pow_one, smul_eq_mul] using hfac
  have hder : deriv g x = k x := by
    have hh := ((hasDerivAt_id x).sub_const x).mul hk.differentiableAt.hasDerivAt
    have he := (ha.differentiableAt.hasDerivAt.sub_const (g x)).congr_of_eventuallyEq (show (fun z => (z - x) * k z) =ᶠ[𝓝 x]
      (fun z => g z - g x) from EventuallyEq.symm hfac')
    simpa using he.unique hh
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (hg.1.mem_nhds hx)
      (inter_mem (ha.continuousAt (Metric.ball_mem_nhds _ hs))
        (inter_mem (hk.eventually_analyticAt.and hfac')
          (inter_mem (hk.continuousAt.eventually_ne hkx)
            (ha.deriv.continuousAt.eventually_ne (hder ▸ hkx)))) ) :
      {z | z ∈ D ∧ g z ∈ disk (g x) s ∧
        (AnalyticAt ℂ k z ∧ g z - g x = (z - x) * k z) ∧ k z ≠ 0 ∧ deriv g z ≠ 0} ∈ 𝓝 x)
  let σ : ℂ → ℂ := fun z =>
    k z / (‖k z‖ : ℂ) * τ (g z) * (star (deriv g z) / deriv g z)
  have hkc : ContinuousOn k (disk x r) := fun z hz => (hball hz).2.2.1.1.continuousAt.continuousWithinAt
  have hdc : ContinuousOn (deriv g) (disk x r) := fun z hz =>
    (hd.analyticOnNhd hg.1 z (hball hz).1).deriv.continuousAt.continuousWithinAt
  refine ⟨r, hr, fun z hz => (hball hz).1, fun z hz => (hball hz).2.1, σ, ?_, ?_, ?_⟩
  · exact ((hkc.div (Complex.continuous_ofReal.comp_continuousOn hkc.norm) (fun z hz => by
      change (↑‖k z‖ : ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.mpr (hball hz).2.2.2.1)).mul
        (hτ.comp (hd.continuousOn.mono fun z hz => (hball hz).1)
          (fun z hz => (hball hz).2.1))).mul
            ((Complex.continuous_conj.comp_continuousOn hdc).div hdc
              (fun z hz => (hball hz).2.2.2.2))
  · intro z hz
    simp only [σ, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), hunit _ (hball hz).2.1, norm_star]
    rw [div_self (norm_ne_zero_iff.mpr (hball hz).2.2.2.1),
      div_self (norm_ne_zero_iff.mpr (hball hz).2.2.2.2), mul_one, mul_one]
  · intro z hz
    have hh := (hball hz).2.2.1.2
    change ((g z - g x) / (‖g z - g x‖ : ℂ) * τ (g z)) *
      (star (deriv g z) / deriv g z) = (z - x) / (‖z - x‖ : ℂ) * σ z
    rw [hh, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]
    simp only [σ]
    ring


private theorem pull_regular {B U : Set ℂ} {g : ℂ → ℂ} {x : ℂ}
    (hg : Holomorphic (M := .plane) (N := .plane) B g) (hi : InjOn g B) (hx : x ∈ B)
    (hm : MapsTo g B U) (ν : PlaneCoefficient (U \ {g x}))
    (hreg : PlaneCoefficientRegular ν)
    {η : PlaneCoefficient (B \ {x})}
    (he : (η : ℂ → ℂ) =ᵐ[(areaC).restrict (B \ {x})] pull g ν) :
    PlaneCoefficientRegular η := by
  have ho := hg.1.sdiff (isClosed_singleton (x := x))
  refine ⟨ho, fun z hz => ?_⟩
  have hgz : g z ∈ U \ {g x} := ⟨hm hz.1, fun eq => hz.2 (hi hz.1 hx eq)⟩
  obtain ⟨V, f, ω, hzV, _, hf, hν⟩ := hreg.2 (g z) hgz
  let E := (B \ {x}) ∩ g ⁻¹' V
  have hE : IsOpen E := (show ContinuousOn g (B \ {x}) from fun z hz =>
    (hg.2 z hz.1).continuousAt.continuousWithinAt).isOpen_inter_preimage ho hf.1.1
  have hEg := holomorphic_restrict hg hE (show E ⊆ B from inter_subset_left.trans sdiff_subset)
  have hEi := hi.mono (show E ⊆ B from inter_subset_left.trans sdiff_subset)
  have hEn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hE hEi
  have hEm : MapsTo g E V := fun _ hz => hz.2
  refine ⟨E, f ∘ g, ω, ⟨hz, hzV⟩, inter_subset_left,
    ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane) hEg hf.1 hEm,
      hf.2.comp hEi hEm⟩, ?_⟩
  rw [← coefficientPull_coordinates.1]
  have hηE : (η : ℂ → ℂ) =ᵐ[(areaC).restrict E] pull g ν :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left he
  refine hηE.trans ?_
  rw [← coefficientPull_coordinates.1 g]
  rw [← coefficientPull_coordinates.1 f] at hν
  exact (coefficientPull_ae (M := .plane) (N := .plane) hEg hEn hf.1.1 hEm hν).trans
    (coefficientPull_comp (M := .plane) (N := .plane) (P := .plane)
      (fun _ => (ω : ℂ)) hEg hEn hf.1 hEm).symm

private theorem pull_angular {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : Set ℂ} {A T : ι → Set ℂ} {G : ι → ℂ → ℂ} {g : ℂ → ℂ} {x : ℂ}
    (v : ι → PlaneCoefficient univ) (u : ι → ℂ → ℂ)
    (h : HolomorphicConvergence (M := .plane) (N := .plane) l (fun _ => B) G B g)
    (hi : InjOn g B) (hGi : ∀ᶠ i in l, InjOn (G i) B) (hx : x ∈ B)
    (hA : EventuallyContainsCompacts l A B)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ᵐ z ∂areaC, ‖v i z‖ ≤ C)
    (he : ∀ K : Set ℂ, IsCompact K → K ⊆ B → ∀ᶠ i in l,
      u i =ᵐ[(areaC).restrict K] pull (G i) (v i))
    (ha : AngularSingularity l T (fun i z => v i z) (g x)) :
    AngularSingularity l A u x := by
  obtain ⟨s, hs, τ, ν, hτ, hunit, hreg, hν, hv⟩ := ha
  let U := disk (g x) s
  have hU : IsOpen U := Metric.isOpen_ball
  have hg := holomorphicLimit h
  obtain ⟨r, hr, hRB, hm, σ, hσ, hσunit, hσeq⟩ :=
    phase_factor hg hx (degree_one_of_injOn hg hi hx) hs hτ hunit
  let R := disk x r
  have hR : IsOpen R := Metric.isOpen_ball
  have hRx : x ∈ R := Metric.mem_ball_self hr
  have hH := holomorphicConvergence_mono h hR hRB
  have hgR := holomorphic_restrict hg hR hRB
  have hiR := hi.mono hRB
  have hn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hR hiR
  have hmν : AEStronglyMeasurable (ν : ℂ → ℂ) ((areaC).restrict U) := by
    rw [← restrict_puncture U (g x)]
    exact ν.aestronglyMeasurable
  let ν' : PlaneCoefficient U := AEEqFun.mk _ hmν
  let v' : ι → PlaneCoefficient U := fun i => AEEqFun.mk (v i)
    (v i).stronglyMeasurable.aestronglyMeasurable
  have hν' : (ν' : ℂ → ℂ) =ᵐ[(areaC).restrict U] (ν : ℂ → ℂ) := AEEqFun.coeFn_mk _ _
  have hv' (i : ι) : (v' i : ℂ → ℂ) =ᵐ[(areaC).restrict U] (v i : ℂ → ℂ) :=
    AEEqFun.coeFn_mk _ _
  have hc' : CoefficientTendstoLocallyL1 l (fun _ => U) (fun i z => v' i z) U ν' :=
    localL1_congr hv (fun _ _ hKU => Eventually.of_forall fun _ => hKU) hν'.symm
      (fun _ _ hKU => Eventually.of_forall fun i =>
        ae_restrict_of_ae_restrict_of_subset hKU (hv' i).symm)
  have hb' : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ᵐ z ∂(areaC).restrict U, ‖v' i z‖ ≤ C := by
    obtain ⟨C, hC, hb⟩ := hb
    refine ⟨C, hC, hb.mono fun i hi => ?_⟩
    filter_upwards [hv' i, ae_restrict_of_ae hi] with z hz hle
    simpa only [hz] using hle
  have hbase : CoefficientTendstoLocallyL1 l (fun i => B ∩ G i ⁻¹' U)
      (fun i => pull (G i) (v' i)) R (pull g ν') := by
    simpa only [coefficientPull_coordinates.1, BaseTransportSpec.ModelCoefficientTendstoLocallyL1,
      CoefficientSpec.CoefficientTendstoLocallyL1, ChangeSpec.area] using
      baseTransport (M := .plane) (N := .plane) v' ν' hH hn hU hm hb' hc'
  have hq : (pull g ν') =ᵐ[(areaC).restrict R] pull g ν := by
    simpa only [coefficientPull_coordinates.1, ChangeSpec.area, Model.Point] using
      coefficientPull_ae (M := .plane) (N := .plane) hgR hn hU hm hν'
  have hpull : CoefficientTendstoLocallyL1 l A u R (pull g ν) := by
    apply localL1_congr hbase (fun K hK hKR => hA K hK (hKR.trans hRB)) hq
    intro K hK hKR
    filter_upwards [hbase.1 K hK hKR, h.2.1, hGi, he K hK (hKR.trans hRB)]
      with i hKi hGiH hGiI hEq
    let E := B ∩ G i ⁻¹' U
    have hE : IsOpen E := (show ContinuousOn (G i) B from fun z hz =>
      (hGiH.2 z hz).continuousAt.continuousWithinAt).isOpen_inter_preimage hGiH.1 hU
    have hEG := holomorphic_restrict hGiH hE (show E ⊆ B from inter_subset_left)
    have hEn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hE (hGiI.mono inter_subset_left)
    have hp : pull (G i) (v' i) =ᵐ[(areaC).restrict E]
        pull (G i) (v i) := by
      simpa only [coefficientPull_coordinates.1, ChangeSpec.area, Model.Point] using
        coefficientPull_ae (M := .plane) (N := .plane) hEG hEn hU
          (show MapsTo (G i) E U from fun _ hz => hz.2) (hv' i)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKi hp, hEq] with z hz hz'
    exact hz.trans hz'.symm
  have hP : AEStronglyMeasurable (pull g ν) ((areaC).restrict (R \ {x})) := by
    apply (AEStronglyMeasurable.mono_measure (μ := (areaC).restrict R) (ν := (areaC).restrict (R \ {x})) ·
      (Measure.restrict_mono sdiff_subset le_rfl))
    have hmeas := coefficientPull_measurable (M := .plane) (N := .plane) hgR
    have hgMeas : AEMeasurable g ((areaC).restrict R) := hmeas.1
    have hdirMeas : AEMeasurable (fun z : ℂ =>
        star (coefficientDeriv (M := .plane) (N := .plane) g z) /
          coefficientDeriv (M := .plane) (N := .plane) g z) ((areaC).restrict R) := by
      have hd := hmeas.2
      change AEMeasurable (fun z : ℂ => CoefficientSpec.beltramiPullValue
        (coefficientDeriv (M := .plane) (N := .plane) g z) 1) ((areaC).restrict R) at hd
      simpa only [CoefficientSpec.beltramiPullValue, one_mul] using hd
    rw [← coefficientPull_coordinates.1]
    exact ((ν.measurable.comp_aemeasurable hgMeas).mul hdirMeas).aestronglyMeasurable
  let η : PlaneCoefficient (R \ {x}) := AEEqFun.mk _ hP
  have hη : (η : ℂ → ℂ) =ᵐ[(areaC).restrict (R \ {x})] pull g ν :=
    AEEqFun.coeFn_mk _ _
  have hνfull : (ν : ℂ → ℂ) =ᵐ[(areaC).restrict U]
      (fun z => (z - g x) / (‖z - g x‖ : ℂ) * τ z) :=
    (congrArg (fun m => (ν : ℂ → ℂ) =ᵐ[m]
      (fun z => (z - g x) / (‖z - g x‖ : ℂ) * τ z)) (restrict_puncture U (g x))).mp hν
  have hEq := coefficientPull_ae (M := .plane) (N := .plane) hgR hn hU hm hνfull
  rw [coefficientPull_coordinates.1, coefficientPull_coordinates.1] at hEq
  refine ⟨r, hr, σ, η, hσ, hσunit, pull_regular hgR hiR hRx hm ν hreg hη, ?_, ?_⟩
  · filter_upwards [hη, ae_restrict_of_ae_restrict_of_subset sdiff_subset hEq,
      ae_restrict_mem (hR.sdiff isClosed_singleton).measurableSet] with z hz heq hzR
    exact hz.trans (heq.trans (hσeq hzR.1))
  · apply localL1_congr hpull hpull.1 _ (fun _ _ _ => Eventually.of_forall fun _ => EventuallyEq.rfl)
    exact (congrArg (fun m => pull g ν =ᵐ[m] (η : ℂ → ℂ))
      (restrict_puncture R x)).mp hη.symm


private theorem fixedDomainConvergence {ι : Type*} {l : Filter ι}
    {D B : Set ℂ} {A : ι → Set ℂ} {F : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (h : HolomorphicConvergence (M := .plane) (N := .plane) l A F D g)
    (hB : IsOpen B) (hBD : B ⊆ D) (hBA : ∀ᶠ i in l, B ⊆ A i) :
    HolomorphicConvergence (M := .plane) (N := .plane) l (fun _ => B) F B g := by
  refine ⟨hB, ?_, fun _ _ hKB => Eventually.of_forall fun _ => hKB,
    fun K hK hKB => h.2.2.2 K hK (hKB.trans hBD)⟩
  filter_upwards [h.2.1, hBA] with i hi he
  exact holomorphic_restrict hi hB he

private theorem inverse_on_image {B V : Set ℂ} {f : ℂ → ℂ}
    (hV : V ⊆ f '' B) :
    MapsTo (LimitSpec.chartInverse B f) V B ∧
      RightInvOn (LimitSpec.chartInverse B f) f V := by
  constructor
  · intro y hy
    exact (Function.invFunOn_pos (hV hy)).1
  · intro y hy
    exact (Function.invFunOn_pos (hV hy)).2

theorem angularSingularity_transport : angularSingularity_transport_type := by
  intro ι l _ D W A As At G g u v w h hw hW hwW hAs hAt hdeg hb he
  let D' := D ∩ g ⁻¹' W
  have hD' : IsOpen D' :=
    (show ContinuousOn g D from fun z hz =>
      ((holomorphicLimit h).2 z hz).continuousAt.continuousWithinAt).isOpen_inter_preimage h.1 hW
  have hw' : w ∈ D' := ⟨hw, hwW⟩
  have h' := holomorphicConvergence_mono h hD' inter_subset_left
  have step := regularInverseGermConvergence (M := .plane) (N := .plane) () () h' hw'
    (by trivial) (by trivial) hdeg
  change ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
    Metric.closedBall w r ⊆ univ ∩ id ⁻¹' (D' ∩ g ⁻¹' univ) ∧
    InjOn g (disk w r) ∧ disk (g w) s ⊆ g '' disk w r ∧
    (∀ᶠ i in l, Metric.closedBall w r ⊆ univ ∩ id ⁻¹' (A i ∩ G i ⁻¹' univ) ∧
      InjOn (G i) (disk w r) ∧ disk (g w) s ⊆ G i '' disk w r) ∧
    HolomorphicConvergence (M := .plane) (N := .plane) l (fun _ => disk (g w) s)
      (fun i => LimitSpec.chartInverse (disk w r) (G i)) (disk (g w) s)
      (LimitSpec.chartInverse (disk w r) g) at step
  obtain ⟨r, s, hr, hs, hclosed, hgi, hV, hGi, hInv⟩ := step
  let B := disk w r
  let V := disk (g w) s
  let J := fun i => LimitSpec.chartInverse B (G i)
  let j := LimitSpec.chartInverse B g
  have hCD : Metric.closedBall w r ⊆ D' := fun z hz => (hclosed hz).2.1
  have hBD : B ⊆ D' := Metric.ball_subset_closedBall.trans hCD
  have hBw : w ∈ B := Metric.mem_ball_self hr
  have hBA : ∀ᶠ i in l, B ⊆ A i :=
    hGi.mono fun i hi z hz => (hi.1 (Metric.ball_subset_closedBall hz)).2.1
  have hBsrc : ∀ᶠ i in l, B ⊆ As i :=
    (hAs _ (isCompact_closedBall w r) (hCD.trans inter_subset_left)).mono fun i hi =>
      Metric.ball_subset_closedBall.trans hi
  have hgB : MapsTo g B W := fun z hz => (hBD hz).2
  have hFixed := fixedDomainConvergence h' Metric.isOpen_ball hBD hBA
  obtain ⟨C, hC, hbound⟩ := hb
  constructor
  · intro hu
    obtain ⟨t, ht, htCV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((Metric.isOpen_ball.inter hW).mem_nhds
        (show g w ∈ V ∩ W from ⟨Metric.mem_ball_self hs, hwW⟩))
    let Q := disk (g w) t
    have hQV : Q ⊆ V := Metric.ball_subset_closedBall.trans (htCV.trans inter_subset_left)
    have hQW : Q ⊆ W := Metric.ball_subset_closedBall.trans (htCV.trans inter_subset_right)
    have hQw : g w ∈ Q := Metric.mem_ball_self ht
    have hQtarget : ∀ᶠ i in l, Q ⊆ At i :=
      (hAt _ (isCompact_closedBall (g w) t) (htCV.trans inter_subset_right)).mono
        fun i hi => Metric.ball_subset_closedBall.trans hi
    have hJ := fixedDomainConvergence hInv Metric.isOpen_ball hQV
      (Eventually.of_forall fun _ => hQV)
    have hj := inverse_on_image (hQV.trans hV)
    have hjw : j (g w) = w := hgi.leftInvOn_invFunOn hBw
    have hJI : ∀ᶠ i in l, InjOn (J i) Q := hGi.mono fun i hi =>
      (inverse_on_image (hQV.trans hi.2.2)).2.injOn
    have hEq : ∀ᶠ i in l, (v i : ℂ → ℂ) =ᵐ[(areaC).restrict Q] pull (J i) (u i) := by
      filter_upwards [he, hGi, hBA, hBsrc, hQtarget, hFixed.2.1, hJ.2.1]
        with i hei hGi_i hAi hSi hTi hFG hFJ
      obtain ⟨hmap, hrInv⟩ := inverse_on_image (hQV.trans hGi_i.2.2)
      let E := B ∩ G i ⁻¹' Q
      have hE : IsOpen E := (show ContinuousOn (G i) B from fun z hz =>
        (hFG.2 z hz).continuousAt.continuousWithinAt).isOpen_inter_preimage hFG.1 Metric.isOpen_ball
      have hjE : MapsTo (J i) Q E := fun z hz => ⟨hmap hz, by
        change G i (J i z) ∈ Q
        rwa [hrInv hz]⟩
      have hnei := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane)
        Metric.isOpen_ball hrInv.injOn
      have hbE := ae_restrict_of_ae_restrict_of_subset (show E ⊆ As i ∩ (A i ∩ G i ⁻¹' At i)
        from fun z hz => ⟨hSi hz.1, hAi hz.1, hTi hz.2⟩) hei
      rw [← coefficientPull_coordinates.1] at hbE ⊢
      exact (coefficientPull_inverse (M := .plane) (N := .plane) (v i) hFG hFJ hmap hrInv).symm.trans
        (coefficientPull_ae (M := .plane) (N := .plane) hFJ hnei hE hjE hbE).symm
    apply pull_angular (T := As) (g := j) u (fun i z => v i z) hJ hj.2.injOn hJI hQw
      (fun K hK hKQ => hAt K hK (hKQ.trans hQW))
      ⟨C, hC, hbound.mono fun _ hi => hi.1⟩
      (fun K _ hKQ => hEq.mono fun _ hi => ae_restrict_of_ae_restrict_of_subset hKQ hi)
    rwa [hjw]
  · intro hv
    apply pull_angular v (fun i z => u i z) hFixed hgi (hGi.mono fun _ hi => hi.2.1) hBw
      (fun K hK hKB => hAs K hK (hKB.trans (hBD.trans inter_subset_left)))
      ⟨C, hC, hbound.mono fun _ hi => hi.2⟩ ?_ hv
    intro K hK hKB
    have hcont : ContinuousOn g B := fun z hz =>
      ((holomorphicLimit hFixed).2 z hz).continuousAt.continuousWithinAt
    obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between (hK.image_of_continuousOn (hcont.mono hKB))
      hW (image_subset_iff.mpr (hgB.mono_left hKB))
    let E := B ∩ g ⁻¹' interior L
    have hE : IsOpen E := hcont.isOpen_inter_preimage Metric.isOpen_ball isOpen_interior
    have hKE : K ⊆ E := fun z hz => ⟨hKB hz, hKL (mem_image_of_mem g hz)⟩
    have hm := eventually_mapsTo_compact (M := .plane) (N := .plane)
      (holomorphicConvergence_mono hFixed hE inter_subset_left)
      isOpen_interior (show MapsTo g E (interior L) from fun _ hz => hz.2) hK hKE
    filter_upwards [he, hBA, hBsrc, hm, hAt L hL hLW] with i hei hai hsi hmi hti
    exact ae_restrict_of_ae_restrict_of_subset
      (show K ⊆ As i ∩ (A i ∩ G i ⁻¹' At i) from
        fun z hz => ⟨hsi (hKB hz), hai (hKB hz), hti (interior_subset (hmi hz))⟩) hei

end YeChenII
