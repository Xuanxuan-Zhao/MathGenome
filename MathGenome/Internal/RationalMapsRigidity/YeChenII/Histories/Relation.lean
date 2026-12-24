import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Relation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.RootsOfUnity.Complex

open Set Filter MeasureTheory Function
open scoped Topology

noncomputable section

namespace YeChenII

open GermSpec CompactConvergenceSpec BaseTransportSpec
open DiskSpec (UnitPhase)
open CoefficientSpec (SphereCoefficient CoefficientTendstoLocallyL1)
local notation "pullSphere" => CoefficientSpec.planeSphereBeltramiPull
open LimitSpec (FreeUltrafilter freeFilter)
open RelationSpec
open D12Complex (SphereCoordinate sphereCoordinate)
open HiRescaledSpec
open private inverse_holomorphic degree_one_of_injOn componentwiseNonconstant_of_injOn
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem planePull_eqOn {M : Model} {P Q : ℂ → M.Point}
    {U : Set ℂ} (hU : IsOpen U) (hPQ : EqOn P Q U) (v : M.Point → ℂ) :
    EqOn (coefficientPull (M := .plane) P v) (coefficientPull (M := .plane) Q v) U := by
  classical
  intro x hx
  have he : P =ᶠ[𝓝 x] Q := (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono hPQ
  have hv : P x = Q x := hPQ hx
  have hc : coordinateMap (CoefficientLawsSpec.coefficientChart .plane)
      (CoefficientLawsSpec.coefficientChart M) P =ᶠ[𝓝 x]
      coordinateMap (CoefficientLawsSpec.coefficientChart .plane)
        (CoefficientLawsSpec.coefficientChart M) Q :=
    he.mono fun y hy => congrArg (chart (CoefficientLawsSpec.coefficientChart M)) hy
  unfold coefficientPull CoefficientLawsSpec.coefficientPull CoefficientLawsSpec.coefficientDeriv
  rw [hv]
  change CoefficientSpec.beltramiPullValue (if _ then deriv _ x else 0) _ =
    CoefficientSpec.beltramiPullValue (if _ then deriv _ x else 0) _
  rw [hc.deriv_eq]

private theorem rat_componentwise_nonconstant (f : RatdefsSpec.Rat d) :
    ComponentwiseNonconstant (univ : Set DiskSpec.S) f.val := by
  intro x hx he
  exact rat_nonconstant f ⟨f.val x, funext fun z => he (by simp [connectedComponentIn_univ])⟩

private theorem iterate_holomorphic (f : RatdefsSpec.Rat d) (k : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (f.val^[k]) := by
  obtain ⟨g, hg⟩ := rat_iterate f k
  change g.val = f.val^[k] at hg
  rw [← hg]
  exact rat_holomorphic g

private theorem invariant_iterate_pull {d : ℕ} {f : RatdefsSpec.Rat d}
    (hd : 2 ≤ d) (μ : SphereCoefficient univ)
    (hμ : FieldsSpec.NormalizedJuliaField hd f μ)
    {U : Set ℂ} {P : ℂ → Model.sphere.Point}
    (hP : Holomorphic (M := .plane) (N := .sphere) U P)
    (hnc : ComponentwiseNonconstant U P) (k : ℕ) :
    coefficientPull (M := .plane) (N := .sphere) (f.val^[k] ∘ P) μ
      =ᵐ[DiskSpec.planeArea.restrict U] coefficientPull (M := .plane) (N := .sphere) P μ := by
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hnf := rat_componentwise_nonconstant f
  have him : MapsTo f.val univ univ := mapsTo_univ _ _
  have hi : coefficientPull (M := .sphere) (N := .sphere) f.val μ
      =ᵐ[DiskSpec.sphericalArea.restrict univ] μ := by
    rw [coefficientPull, coefficientPull_coordinates.2.2]
    exact hμ.1.2.1
  have hiter := coefficientPull_iterate hf hnf him hi k
  have hfiter := iterate_holomorphic f k
  exact (coefficientPull_comp (M := .plane) (N := .sphere) (P := .sphere) μ
    hP hnc hfiter (mapsTo_univ _ _)).trans
      (coefficientPull_ae hP hnc isOpen_univ (mapsTo_univ _ _) hiter)

private theorem affine_of_intertwining {ι : Type*} {l : Filter ι} [l.NeBot]
    {D : Set ℂ} {domains : ι → Set ℂ} {Tn : ι → ℂ → ℂ} {T : ℂ → ℂ}
    {v : ι → ℂ → ℂ} {ω : UnitPhase}
    (hD : IsConnected D)
    (hT : Holomorphic (M := .plane) (N := .plane) D T)
    (hinj : InjOn T D)
    (hn : ∀ᶠ i in l, ComponentwiseNonconstant (domains i) (Tn i))
    (hdeg : ∀ x ∈ D, degree (M := .plane) (N := .plane) T x = 1)
    (hconv : HolomorphicConvergence (M := .plane) (N := .plane) l domains Tn D T)
    (hv : CoefficientTendstoLocallyL1 l (fun _ => univ) v univ (fun _ => ω.val))
    (hm : ∀ i, AEStronglyMeasurable (v i) (DiskSpec.planeArea.restrict univ))
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂DiskSpec.planeArea.restrict univ, ‖v i x‖ ≤ 1)
    (hi : ∀ᶠ i in l, v i =ᵐ[DiskSpec.planeArea.restrict (domains i)]
      coefficientPull (M := .plane) (N := .plane) (Tn i) (v i)) :
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ EqOn T (fun z => (a : ℂ) * z + b) D := by
  let V := fun i => AEEqFun.mk (v i) (hm i)
  let ν : AEEqFun ℂ ℂ (DiskSpec.planeArea.restrict univ) :=
    AEEqFun.mk (fun _ => ω.val) aestronglyMeasurable_const
  have hV (i : ι) : (V i : ℂ → ℂ) =ᵐ[DiskSpec.planeArea.restrict univ] v i :=
    AEEqFun.coeFn_mk _ _
  have hν : (ν : ℂ → ℂ) =ᵐ[DiskSpec.planeArea.restrict univ] fun _ => ω.val :=
    AEEqFun.coeFn_mk _ _
  have restrict_ae {F G : ℂ → ℂ} {K : Set ℂ}
      (h : F =ᵐ[DiskSpec.planeArea.restrict univ] G) :
      F =ᵐ[DiskSpec.planeArea.restrict K] G :=
    ae_mono (Measure.restrict_mono_set _ (subset_univ K)) h
  have hVL : ModelCoefficientTendstoLocallyL1 (M := .plane) l (fun _ => univ)
      (fun i x => V i x) univ ν := by
    refine ⟨hv.1, fun K hK hsub => ?_⟩
    obtain ⟨ha, hi, hl⟩ := hv.2 K hK hsub
    refine ⟨ha.congr (restrict_ae hν).symm, hi.mono fun i h => h.congr (restrict_ae (hV i)).symm, ?_⟩
    apply hl.congr'
    apply Eventually.of_forall
    intro i
    apply integral_congr_ae
    filter_upwards [restrict_ae (K := K) (hV i), restrict_ae (K := K) hν] with x hx hy
    rw [hx, hy]
  have hvD : ModelCoefficientTendstoLocallyL1 (M := .plane) l (fun _ => univ)
      v D (fun _ => ω.val) :=
    ⟨fun K hK _ => hv.1 K hK (subset_univ _), fun K hK _ => hv.2 K hK (subset_univ _)⟩
  have hrel : ∀ᶠ i in l, v i =ᵐ[DiskSpec.planeArea.restrict (univ ∩ (domains i ∩ Tn i ⁻¹' univ))]
      coefficientPull (M := .plane) (N := .plane) (Tn i) (V i) := by
    filter_upwards [hi, hconv.2.1, hn] with i he hh hnc
    simp only [preimage_univ, inter_univ, univ_inter]
    exact he.trans (coefficientPull_ae hh hnc isOpen_univ (mapsTo_univ _ _) (hV i).symm)
  have hlim := baseTransportIntertwining (M := .plane) (N := .plane) V ν v
    (fun _ => ω.val) hconv hdeg isOpen_univ (mapsTo_univ _ _)
      ⟨1, zero_le_one, hb.mono fun i h => by
        filter_upwards [h, hV i] with x hx hEq
        change ‖V i x‖ ≤ 1
        rwa [hEq]⟩
      hVL hvD hrel
  have hnc := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hconv.1 hinj
  have hνT := coefficientPull_ae hT hnc isOpen_univ (mapsTo_univ _ _) hν
  have hw : ω.val ≠ 0 := by
    intro hz
    simpa [hz] using ω.property
  have he := (hlim.trans hνT).symm
  rw [coefficientPull_coordinates.1] at he
  exact realAffine_of_constantField hD hT hnc hw he


private theorem physicalChart_holomorphic (c : SphereCoordinate) (ω : UnitPhase)
    (q : DiskSpec.S) (r : ℝ) :
    Holomorphic (M := .plane) (N := .sphere) univ (DiskSpec.A c ω q r) := by
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c ω q
  let G : ℂ → ℂ := fun z => (r : ℂ) * z
  have hg (z : ℂ) : AnalyticAt ℂ G z := analyticAt_const.mul analyticAt_id
  have h : Holomorphic (M := .plane) (N := .sphere) univ (D12Complex.sphereFinite ∘ G) := by
    refine ⟨isOpen_univ, fun z _ => ?_⟩
    apply (D12Complex.planeSphereHolomorphicAt_iff_chart (D12Complex.sphereFinite ∘ G) z .finite
      (OnePoint.coe_ne_infty (G z))).mpr
    exact ⟨D12Complex.continuous_sphereFinite.continuousAt.comp (hg z).continuousAt,
      ⟨univ, trivial, isOpen_univ, fun w _ => (hg w).differentiableAt⟩⟩
  change Holomorphic (M := .plane) (N := .sphere) univ
    (DiskSpec.rotationAt c ω q ∘ (D12Complex.sphereFinite ∘ G))
  change DiskSpec.rotationAt c ω q = _ at hrot
  rw [hrot]
  exact Germs.holomorphic_comp h (D12Complex.Mobius.mobiusMap_holomorphic M hM) (mapsTo_univ _ _)

private theorem physicalChart_injective (c : SphereCoordinate) (ω : UnitPhase)
    (q : DiskSpec.S) (r : ℝ) (hr : r ≠ 0) : Injective (DiskSpec.A c ω q r) := by
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c ω q
  intro x y he
  change DiskSpec.rotationAt c ω q (DiskSpec.sphereFinite ((r : ℂ) * x)) =
    DiskSpec.rotationAt c ω q (DiskSpec.sphereFinite ((r : ℂ) * y)) at he
  change DiskSpec.rotationAt c ω q = _ at hrot
  rw [hrot] at he
  exact mul_left_cancel₀ (by exact_mod_cast hr : (r : ℂ) ≠ 0)
    (D12Complex.sphereFinite_injective ((D12Complex.Mobius.mobiusMap_bijective M hM).1 he))

variable {d : ℕ} {f : RatdefsSpec.Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

private theorem sourceChart_holomorphic (n : ℕ) :
    Holomorphic (M := .plane) (N := .sphere) univ (h.sourceChart n) :=
  physicalChart_holomorphic _ _ _ _

private theorem sourceChart_injective (hh : HasRescaledHistory h) :
    ∀ᶠ n in freeFilter u, Injective (h.sourceChart n) := by
  obtain ⟨x, hx, ht, hn⟩ := hh.2.2.1
  exact hn.mono fun n hpos => physicalChart_injective _ _ _ _ hpos.2.ne'

private theorem terminalChart_holomorphic (n : ℕ) :
    Holomorphic (M := .plane) (N := .sphere) univ (h.terminalChart n) := by
  cases he : h.terminal <;> simpa only [RescaledHistory.terminalChart, RescaledHistory.referenceChart, he] using
    physicalChart_holomorphic _ _ _ _

private theorem prefix_holomorphic {n : ℕ} (j : ℕ)
    (hi : Injective (h.terminalChart n)) :
    Holomorphic (M := .plane) (N := .plane) (h.prefixDomain j n) (h.prefix j n) := by
  have hInv := inverse_holomorphic (terminalChart_holomorphic (h := h) n) hi.injOn
  rw [image_univ] at hInv
  obtain ⟨g, hg⟩ := rat_iterate f ((h.levels.history n).length - j)
  have hp : Holomorphic (M := .plane) (N := .sphere) univ (h.physicalPrefix j n) := by
    change Holomorphic (M := .plane) (N := .sphere) univ
      (RatdefsSpec.ratIterate f _ ∘ h.sourceChart n)
    rw [← hg]
    exact Germs.holomorphic_comp (sourceChart_holomorphic n) (rat_holomorphic g)
      (mapsTo_univ _ _)
  have hd : IsOpen (h.prefixDomain j n) :=
    ((Germs.holomorphic_iff _ _).mp hInv).1.preimage
      (continuous_iff_continuousAt.mpr fun z => ((Germs.holomorphic_iff _ _).mp hp).2 z trivial |>.1)
  exact Germs.holomorphic_comp (holomorphic_restrict hp hd (subset_univ _)) hInv (fun _ hz => hz)

private theorem source_coefficient (hh : HasRescaledHistory h) :
    ∀ᶠ n in freeFilter u, ∀ᵐ x ∂DiskSpec.planeArea.restrict univ,
      ‖pullSphere (h.sourceChart n) h.field x‖ ≤ 1 := by
  filter_upwards [sourceChart_injective hh] with n hinj
  have hp := sourceChart_holomorphic (h := h) n
  have hnorm : ∀ᵐ p ∂DiskSpec.sphericalArea.restrict univ, ‖h.field p‖ ≤ 1 :=
    hh.1.2.mono fun _ hp => hp.elim (fun he => he ▸ zero_le_one) le_of_eq
  simp only [← coefficientPull_coordinates.2.1]
  exact (coefficientPull_norm (M := .plane) (N := .sphere) h.field hp
    (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) isOpen_univ hinj.injOn) isOpen_univ
    (mapsTo_univ _ _)).2 1 hnorm

private theorem source_coefficient_measurable (n : ℕ) :
    AEStronglyMeasurable (pullSphere (h.sourceChart n) h.field)
      (DiskSpec.planeArea.restrict univ) := by
  have he := coefficientPull_measurable (sourceChart_holomorphic (h := h) n)
  have hm := ((h.field.measurable.comp_aemeasurable he.1).mul he.2).aestronglyMeasurable
  refine hm.congr (Eventually.of_forall fun x => ?_)
  rw [← coefficientPull_coordinates.2.1]
  change h.field (h.sourceChart n x) *
    CoefficientSpec.beltramiPullValue (CoefficientLawsSpec.coefficientDeriv
      (M := .plane) (N := .sphere) (h.sourceChart n) x) 1 = _
  simp only [CoefficientLawsSpec.coefficientPull, CoefficientSpec.beltramiPullValue, one_mul]



private theorem source_iterates_intertwine (hh : HasRescaledHistory h)
    {n k l : ℕ} {D : Set ℂ} {T : ℂ → ℂ}
    (hS : Injective (h.sourceChart n))
    (hT : Holomorphic (M := .plane) (N := .plane) D T)
    (hn : ComponentwiseNonconstant D T)
    (he : EqOn (f.val^[k] ∘ h.sourceChart n) ((f.val^[l] ∘ h.sourceChart n) ∘ T) D) :
    pullSphere (h.sourceChart n) h.field
      =ᵐ[DiskSpec.planeArea.restrict D]
      coefficientPull (M := .plane) (N := .plane) T
        (pullSphere (h.sourceChart n) h.field) := by
  let P := h.sourceChart n
  let v := (h.field : DiskSpec.S → ℂ)
  have hP := sourceChart_holomorphic (h := h) n
  have hnc := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere)
    isOpen_univ hS.injOn
  have H (m : ℕ) := invariant_iterate_pull _ h.field hh.1 hP hnc m
  have hR : coefficientPull (M := .plane) (N := .sphere) (f.val^[k] ∘ P) v
      =ᵐ[DiskSpec.planeArea.restrict D]
      coefficientPull (M := .plane) (N := .sphere) P v :=
    ae_mono (Measure.restrict_mono_set _ (subset_univ D)) (H k)
  have hD := ((Germs.holomorphic_iff (M := .plane) (N := .plane) D T).mp hT).1
  have hcomp := coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere)
    (f := T) (g := f.val^[l] ∘ P) v hT hn
    (Germs.holomorphic_comp hP (iterate_holomorphic f l) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have he' : coefficientPull (M := .plane) (N := .sphere) (f.val^[k] ∘ P) v
      =ᵐ[DiskSpec.planeArea.restrict D]
      coefficientPull (M := .plane) (N := .sphere) ((f.val^[l] ∘ P) ∘ T) v :=
    (ae_restrict_mem hD.measurableSet).mono (planePull_eqOn (M := .sphere) hD he v)
  have hout := coefficientPull_ae (M := .plane) (N := .plane) hT hn (V := univ)
    isOpen_univ (mapsTo_univ _ _) (H l)
  simpa only [coefficientPull, coefficientPull_coordinates.2.1] using
    hR.symm.trans (he'.trans (hcomp.trans hout))


private theorem eventual_tendsto_apply {ι : Type*} {l : Filter ι}
    {domains : ι → Set ℂ} {F : ι → ℂ → ℂ} {U : Set ℂ} {g : ℂ → ℂ}
    (hc : LimitSpec.TendstoLocallyUniformlyOn l dist domains F U g)
    {x : ℂ} (hx : x ∈ U) :
    Tendsto (fun i => F i x) l (𝓝 (g x)) := by
  exact Metric.tendsto_nhds.mpr fun ε hε =>
    (hc.2 {x} isCompact_singleton (singleton_subset_iff.mpr hx) ε hε).mono
      fun i hi => hi x (mem_singleton x)

private theorem plane_holomorphic_analytic {U : Set ℂ} {F : ℂ → ℂ}
    (hF : Holomorphic (M := .plane) (N := .plane) U F) : AnalyticOnNhd ℂ F U :=
  fun _ hx => (D12Complex.LocalZeroFactorization.holomorphicNear_iff_analyticAt _ _).mp
    ⟨U, hx, hF⟩

private theorem rescaledKernel_domain (hh : HasRescaledHistory h) :
    IsOpen h.kernel ∧ IsConnected h.kernel := by
  have hhK := hh.2.2.2.1
  have hop : IsOpen (KerneldefsSpec.planeComplement h.complementLimit) :=
    (hhK.1.preimage D12Complex.continuous_sphereFinite).isOpen_compl
  have h0 : (0 : ℂ) ∈ KerneldefsSpec.planeComplement h.complementLimit := hhK.2.1
  exact ⟨hop.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr h0⟩

private theorem rescaledLimit_nonconstant (hh : HasRescaledHistory h) :
    ComponentwiseNonconstant h.kernel h.F := by
  have hc := (rescaledKernel_domain hh).2
  obtain ⟨a, ha, b, hb, he⟩ := hh.2.2.2.2.2.2.2.1
  intro x hx hEq
  have hsub := hc.isPreconnected.subset_connectedComponentIn hx (Subset.rfl : h.kernel ⊆ h.kernel)
  exact he ((hEq (hsub ha)).trans (hEq (hsub hb)).symm)

private theorem derivative_regular_degree {U : Set ℂ} {F : ℂ → ℂ}
    (hF : Holomorphic (M := .plane) (N := .plane) U F)
    (hn : ComponentwiseNonconstant U F) {z : ℂ} (hz : z ∈ U) (hd : deriv F z ≠ 0) :
    degree (M := .plane) (N := .plane) F z = 1 := by
  have h := Germs.derivative_order (M := .plane) (N := .plane) () () hF hn hz trivial trivial
  have hlt : ¬ 1 < degree (M := .plane) (N := .plane) F z := fun hlt => hd (h.2.mp ⟨hz, hlt⟩)
  obtain ⟨r, W, φ, ψ, hr, hpos, _⟩ :=
    Germs.power_normal_form (M := .plane) (N := .plane) () () hF hn hz trivial trivial
  omega


open private uniform_comp_on_compact_range from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport

private theorem uniform_inverse_comp {ι : Type*} {l : Filter ι}
    {D W : Set ℂ} {G I : ℂ → ℂ} {Gn In : ι → ℂ → ℂ} {dg : ι → Set ℂ}
    (hW : IsOpen W) (hG : ContinuousOn G D) (hI : ContinuousOn I W)
    (hm : MapsTo G D W)
    (hg : LimitSpec.TendstoLocallyUniformlyOn l dist dg Gn D G)
    (hi : LimitSpec.TendstoLocallyUniformlyOn l dist (fun _ => W) In W I) :
    LimitSpec.TendstoLocallyUniformlyOn l dist (fun _ => D) (fun n => In n ∘ Gn n) D (I ∘ G) := by
  refine ⟨fun K _ hKD => Eventually.of_forall fun _ => hKD, fun K hK hKD ε hε => ?_⟩
  have hGK := hK.image_of_continuousOn (hG.mono hKD)
  obtain ⟨L, hL, hGKL, hLW⟩ := exists_compact_between hGK hW
    (image_subset_iff.mpr (hm.mono hKD Subset.rfl))
  obtain ⟨δ, hδ, hδL⟩ := hGK.exists_thickening_subset_open isOpen_interior hGKL
  have hgU : TendstoUniformlyOn Gn G l K :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (hg.2 K hK hKD ε hε).mono fun n hh x hx => by rw [dist_comm]; exact hh x hx
  have hcomp := uniform_comp_on_compact_range hK (hG.mono hKD) hgU
    (by rintro _ ⟨x, hx, rfl⟩; exact hI.continuousAt (hW.mem_nhds (hm (hKD hx))))
  filter_upwards [hi.2 L hL hLW (ε / 2) (by positivity),
    hg.2 K hK hKD δ hδ, Metric.tendstoUniformlyOn_iff.mp hcomp (ε / 2) (by positivity)] with n hn hgN hcompN x hx
  have hnx : Gn n x ∈ L := interior_subset (hδL
    (Metric.mem_thickening_iff.mpr ⟨G x, mem_image_of_mem G hx, hgN x hx⟩))
  change dist (In n (Gn n x)) (I (G x)) < ε
  have hstep := hcompN x hx
  rw [dist_comm] at hstep
  exact (dist_triangle _ (I (Gn n x)) _).trans_lt (by linarith [hn (Gn n x) hnx])

private theorem related_patch_affine
    (hh : HasRescaledHistory h)
    {U V : Set ℂ} {F G T : ℂ → ℂ} {Fn Gn : ℕ → ℂ → ℂ}
    {domF domG : ℕ → Set ℂ} (k l : ℕ → ℕ)
    (hcF : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) domF Fn U F)
    (hcG : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) domG Gn V G)
    (hT : Holomorphic (M := .plane) (N := .plane) V T) (hiT : InjOn T V)
    (hm : MapsTo T V U) (he : EqOn G (F ∘ T) V)
    (hreg : ∀ z ∈ V, degree (M := .plane) (N := .plane) F (T z) = 1)
    (hactual : ∀ᶠ n in freeFilter u, ∀ x ∈ domG n, ∀ y ∈ domF n, Gn n x = Fn n y →
      (f.val^[k n] ∘ h.sourceChart n) x = (f.val^[l n] ∘ h.sourceChart n) y)
    (hconn : IsConnected V) :
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ EqOn T (fun z => (a : ℂ) * z + b) V := by
  let _ : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hTa := plane_holomorphic_analytic hT
  have hGa := plane_holomorphic_analytic (holomorphicLimit hcG)
  have hFa := plane_holomorphic_analytic (holomorphicLimit hcF)
  obtain ⟨r, s, hr, hs, hB, hFinj, hcov, hn, hInv⟩ :=
    regularInverseGermConvergence (M := .plane) (N := .plane) () () hcF (hm hx)
      trivial trivial (hreg x hx)
  -- The inverse is on a fixed target disk and maps into the ball about T x.
  let B := Metric.ball (T x) r
  let W := Metric.ball (F (T x)) s
  change InjOn F B at hFinj
  change W ⊆ F '' B at hcov
  change (∀ᶠ n in freeFilter u, Metric.closedBall (T x) r ⊆ _ ∧
    InjOn (Fn n) B ∧ W ⊆ Fn n '' B) at hn
  let I := LimitSpec.chartInverse B F
  let In := fun n => LimitSpec.chartInverse B (Fn n)
  change HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
    (fun _ => W) In W I at hInv
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ V ∧ T z ∈ B ∧ G z ∈ W := by
    have hb : T x ∈ B := Metric.mem_ball_self hr
    have hw : G x ∈ W := he hx ▸ Metric.mem_ball_self hs
    have ht : ∀ᶠ z in 𝓝 x, T z ∈ B :=
      (hTa x hx).continuousAt.tendsto (Metric.isOpen_ball.mem_nhds hb)
    have hg : ∀ᶠ z in 𝓝 x, G z ∈ W :=
      (hGa x hx).continuousAt.tendsto (Metric.isOpen_ball.mem_nhds hw)
    exact (show ∀ᶠ z in 𝓝 x, z ∈ V from hcG.1.mem_nhds hx).and (ht.and hg)
  obtain ⟨t, ht, htSub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let D := Metric.ball x t
  have hDopen : IsOpen D := Metric.isOpen_ball
  have hDV : D ⊆ V := fun z hz => (htSub (Metric.ball_subset_closedBall hz)).1
  have hIG : EqOn (I ∘ G) T D := by
    intro z hz
    have hz' := htSub (Metric.ball_subset_closedBall hz)
    change I (G z) = T z
    rw [he hz'.1]
    exact hFinj.leftInvOn_invFunOn hz'.2.1
  have hGc : ContinuousOn G (Metric.closedBall x t) :=
    fun z hz => (hGa z (htSub hz).1).continuousAt.continuousWithinAt
  have hK₁ := (isCompact_closedBall x t).image_of_continuousOn hGc
  obtain ⟨δ, hδ, hδW⟩ := hK₁.exists_thickening_subset_open Metric.isOpen_ball
    (image_subset_iff.mpr fun z hz => (htSub hz).2.2)
  have hgclose := hcG.2.2.2 _ (isCompact_closedBall x t) (fun z hz => (htSub hz).1) δ hδ
  have hgood : ∀ᶠ n in freeFilter u, D ⊆ domG n ∧ MapsTo (Gn n) D W := by
    filter_upwards [hcG.2.2.1 _ (isCompact_closedBall x t) (fun z hz => (htSub hz).1), hgclose]
      with n hdom hcl
    refine ⟨fun z hz => hdom (Metric.ball_subset_closedBall hz), fun z hz => ?_⟩
    exact hδW (Metric.mem_thickening_iff.mpr
      ⟨G z, mem_image_of_mem G (Metric.ball_subset_closedBall hz),
        hcl z (Metric.ball_subset_closedBall hz)⟩)
  let Tn := fun n => In n ∘ Gn n
  have hTH : ∀ᶠ n in freeFilter u, Holomorphic (M := .plane) (N := .plane) D (Tn n) := by
    filter_upwards [hgood, hcG.2.1, hInv.2.1] with n hgn hgnH hInH
    exact Germs.holomorphic_comp (holomorphic_restrict hgnH hDopen hgn.1) hInH hgn.2
  have hEq : ∀ᶠ n in freeFilter u,
      EqOn (f.val^[k n] ∘ h.sourceChart n) ((f.val^[l n] ∘ h.sourceChart n) ∘ Tn n) D := by
    filter_upwards [hactual, hn, hgood] with n ha hb hg z hz
    have hval := hb.2.2 (hg.2 hz)
    have hmem : Tn n z ∈ B := invFunOn_mem hval
    exact ha z (hg.1 hz) (Tn n z) (hb.1 (Metric.ball_subset_closedBall hmem)).2.1
      (invFunOn_eq hval).symm
  have hTconv : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun _ => D) Tn D T := by
    have hcomp := uniform_inverse_comp Metric.isOpen_ball
      (hGc.mono Metric.ball_subset_closedBall)
      (plane_holomorphic_analytic (holomorphicLimit hInv)).continuousOn
      (fun z hz => (htSub (Metric.ball_subset_closedBall hz)).2.2)
      ⟨fun K hK hk => hcG.2.2.1 K hK (hk.trans hDV),
        fun K hK hk => hcG.2.2.2 K hK (hk.trans hDV)⟩ hInv.2.2
    refine ⟨hDopen, hTH, hcomp.1, fun K hK hk ε hε => ?_⟩
    exact (hcomp.2 K hK hk ε hε).mono fun n hi z hz => hIG (hk hz) ▸ hi z hz
  have hnc : ∀ᶠ n in freeFilter u, ComponentwiseNonconstant D (Tn n) := by
    filter_upwards [hEq, sourceChart_injective hh] with n heq hS z hz hc
    obtain ⟨g, hg⟩ := rat_iterate f (k n)
    have hfin := (rat_fibers_finite g ((f.val^[l n] ∘ h.sourceChart n) (Tn n z))).preimage hS.injOn
    have hs : connectedComponentIn D z ⊆ h.sourceChart n ⁻¹'
        {p | g.val p = (f.val^[l n] ∘ h.sourceChart n) (Tn n z)} := by
      intro y hy
      change g.val (h.sourceChart n y) = _
      rw [hg]
      exact (heq (connectedComponentIn_subset D z hy)).trans
        (congrArg (f.val^[l n] ∘ h.sourceChart n) (hc hy))
    exact (infinite_of_mem_nhds z (hDopen.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hz))) (hfin.subset hs)
  have hrel := hEq.and ((sourceChart_injective hh).and (hTH.and hnc))
  have hinv := hrel.mono fun n hn =>
    source_iterates_intertwine hh hn.2.1 hn.2.2.1 hn.2.2.2 hn.1
  have hThol := holomorphic_restrict hT hDopen hDV
  have hiTD := hiT.mono hDV
  obtain ⟨a, b, ha, hab⟩ := affine_of_intertwining
    (show IsConnected D from ⟨⟨x, Metric.mem_ball_self ht⟩, (convex_ball x t).isPreconnected⟩)
    hThol hiTD hnc (fun z hz => degree_one_of_injOn hThol hiTD hz) hTconv hh.2.2.2.2.1
    source_coefficient_measurable (source_coefficient hh) hinv
  have hAff : AnalyticOnNhd ℂ (fun z : ℂ => (a : ℂ) * z + b) V :=
    fun _ _ => (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact ⟨a, b, ha, hTa.eqOn_of_preconnected_of_eventuallyEq hAff hconn.isPreconnected hx
    ((show ∀ᶠ z in 𝓝 x, z ∈ D from Metric.ball_mem_nhds _ ht).mono hab)⟩


private theorem full_prefix_limit (hh : HasRescaledHistory h) :
    LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist (h.prefixDomain 0)
      (h.prefix 0) h.kernel h.F := by
  obtain ⟨k, hk, hl⟩ := hh.2.2.2.2.2.2.1.2
  have he : ∀ᶠ n in freeFilter u, k.val n = 0 := Quotient.exact hk
  exact ⟨fun K hK hsub => (hl.1 K hK hsub).mp (he.mono fun n hn hK' => by simpa [hn] using hK'),
    fun K hK hsub ε hε => (hl.2 K hK hsub ε hε).mp
      (he.mono fun n hn hb => by simpa [hn] using hb)⟩

private theorem terminalChart_injective (hh : HasRescaledHistory h) :
    ∀ᶠ n in freeFilter u, Injective (h.terminalChart n) := by
  obtain ⟨z, hz, w, hw, hzw⟩ := hh.2.2.2.2.2.2.2.1
  have hl := full_prefix_limit hh
  have hz' := eventual_tendsto_apply hl hz
  have hw' := eventual_tendsto_apply hl hw
  have hne := (hz'.sub hw').eventually_ne (sub_ne_zero.mpr hzw)
  filter_upwards [hne, hl.1 {z} isCompact_singleton (singleton_subset_iff.mpr hz),
    hl.1 {w} isCompact_singleton (singleton_subset_iff.mpr hw)] with n hn hdZ hdW
  have hneq : h.prefix 0 n z ≠ h.prefix 0 n w := sub_ne_zero.mp hn
  have hnc : ∀ b, h.terminalChart n ≠ fun _ => b := by
    intro b hb
    have hzD : h.physicalPrefix 0 n z ∈ range (h.terminalChart n) := hdZ (mem_singleton z)
    have hwD : h.physicalPrefix 0 n w ∈ range (h.terminalChart n) := hdW (mem_singleton w)
    have he : h.physicalPrefix 0 n z = h.physicalPrefix 0 n w := by
      have ha (p : DiskSpec.S) (hp : p ∈ range (h.terminalChart n)) : b = p := by
        obtain ⟨w, hw⟩ := hp
        rwa [hb] at hw
      exact (ha _ hzD).symm.trans (ha _ hwD)
    exact hneq (congrArg (LimitSpec.chartInverse univ (h.terminalChart n)) he)
  have hA (c : SphereCoordinate) (v : UnitPhase) (p : DiskSpec.S) (r : ℝ)
      (he : h.terminalChart n = DiskSpec.A c v p r) : Injective (h.terminalChart n) := by
    rw [he]
    apply physicalChart_injective
    intro hr
    apply hnc (DiskSpec.rotationAt c v p (DiskSpec.sphereFinite 0))
    rw [he]
    funext z
    simp only [DiskSpec.A, hr, Complex.ofReal_zero, zero_mul]
  cases he : h.terminal with
  | positiveScale =>
    exact hA h.targetCoord h.targetPhase h.q (h.r n) (by
      simp only [RescaledHistory.terminalChart, RescaledHistory.referenceChart, he])
  | smallerScale c v y r j =>
    exact hA c v (y n) (r n) (by simp only [RescaledHistory.terminalChart, he])

private theorem rescaled_prefix_link {n j : ℕ} {z : ℂ}
    (hz : z ∈ h.prefixDomain j n) :
    h.terminalChart n (h.prefix j n z) = h.physicalPrefix j n z := by
  obtain ⟨w, hw⟩ := hz
  exact invFunOn_eq ⟨w, trivial, hw⟩

theorem rescaledLocalRelation_affine : rescaledLocalRelation_affine_type := by
  intro d f u h j V T hh hrel
  obtain ⟨⟨x, r, hr, rfl⟩, hsub, hT, hmaps, G, ⟨hG, k, hk, hconv⟩, he⟩ := hrel
  have hB := (rescaledKernel_domain hh).1
  have hterm := terminalChart_injective hh
  have hFC : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (h.prefixDomain 0) (h.prefix 0) h.kernel h.F :=
    ⟨hB, hterm.mono fun n hn => prefix_holomorphic 0 hn, full_prefix_limit hh⟩
  have hGC : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun n => h.prefixDomain (k.val n) n) (fun n => h.prefix (k.val n) n)
      (DiskSpec.disk x r) G :=
    ⟨Metric.isOpen_ball, hterm.mono fun n hn => prefix_holomorphic (k.val n) hn,
      ⟨fun K hK hS => hconv.1 K hK (hS.trans hsub), fun K hK hS => hconv.2 K hK (hS.trans hsub)⟩⟩
  have hreg (z : ℂ) (hz : z ∈ DiskSpec.disk x r) :=
    derivative_regular_degree hh.2.2.2.2.2.2.1.1 (rescaledLimit_nonconstant hh)
      (hmaps hz).1 (hmaps hz).2
  refine related_patch_affine hh (fun n => (h.levels.history n).length - k.val n)
    (fun n => (h.levels.history n).length) hFC hGC hT.1 hT.2
    (fun _ hz => (hmaps hz).1) he hreg ?_ ?_
  · exact Eventually.of_forall fun n x hx y hy hxy => by
      have he := (rescaled_prefix_link hx).symm.trans
        ((congrArg (h.terminalChart n) hxy).trans (rescaled_prefix_link hy))
      simpa [RescaledHistory.physicalPrefix, RatdefsSpec.ratIterate] using he
  · exact ⟨⟨x, Metric.mem_ball_self hr⟩, (convex_ball x r).isPreconnected⟩


private theorem plane_degree_of_affine_symmetries {U : Set ℂ} {F : ℂ → ℂ}
    (hF : Holomorphic (M := .plane) (N := .plane) U F)
    (hn : ComponentwiseNonconstant U F)
    (hAffine : ∀ {x : ℂ} {r : ℝ} {T : ℂ → ℂ}, 0 < r →
      let D := Metric.ball x r
      D ⊆ U → DiskSpec.UnivalentOn D T →
      MapsTo T D {w ∈ U | deriv F w ≠ 0} → EqOn F (F ∘ T) D →
      ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ EqOn T (fun w => (a : ℂ) * w + b) D)
    {z : ℂ} (hz : z ∈ U) :
    DegreeDefsSpec.planeLocalDegree F z ≤ 2 ∧
      (1 < DegreeDefsSpec.planeLocalDegree F z → (fun w => F (z + (z - w))) =ᶠ[𝓝 z] F) := by
  let e := degree (M := .plane) (N := .plane) F z
  obtain ⟨r, W, φ, ψ, hr, he, hzW, hWU, hbih, hφz, hpow, _⟩ :=
    Germs.power_normal_form (M := .plane) (N := .plane) () () hF hn hz trivial trivial
  change 0 < e at he
  change z ∈ W at hzW
  change φ z = 0 at hφz
  have hUs : W ⊆ U := fun _ hw => (hWU hw).2.1
  have hpow' (w : ℂ) (hw : w ∈ W) : F w - F z = φ w ^ e := hpow w hw
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (e : ℂ))
  have hζ : IsPrimitiveRoot ζ e := Complex.isPrimitiveRoot_exp _ he.ne'
  have hζNorm : ‖ζ‖ = 1 := hζ.norm'_eq_one he.ne'
  have hζne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζNorm]; exact zero_lt_one)
  let P := fun w : ℂ => ζ * w
  let T := ψ ∘ P ∘ φ
  have hmapP : MapsTo P (Metric.ball 0 r) (Metric.ball 0 r) := by
    intro w hw
    simpa only [P, Metric.mem_ball, dist_zero_right, norm_mul, hζNorm, one_mul] using hw
  have hφA := plane_holomorphic_analytic hbih.1
  have hψA := plane_holomorphic_analytic hbih.2.1
  have hTmaps : MapsTo T W W := hbih.2.2.2.1.comp (hmapP.comp hbih.2.2.1)
  have hφinj := hbih.2.2.2.2.1.injOn
  have hψinj := hbih.2.2.2.2.2.injOn
  have hPinj : Injective P := fun _ _ heq => mul_left_cancel₀ hζne heq
  have hinj : InjOn T W := fun x hx y hy heq =>
    hφinj hx hy (hPinj (hψinj (hmapP (hbih.2.2.1 hx)) (hmapP (hbih.2.2.1 hy)) heq))
  have hTA : AnalyticOnNhd ℂ T W := by
    intro w hw
    have hinner : AnalyticAt ℂ (fun v => ζ * φ v) w := analyticAt_const.mul (hφA w hw)
    exact AnalyticAt.comp (f := fun v => ζ * φ v)
      (hψA _ (hmapP (hbih.2.2.1 hw))) hinner
  have hfix : T z = z := by
    change ψ (ζ * φ z) = z
    rw [hφz, mul_zero]
    exact hφz ▸ hbih.2.2.2.2.1 hzW
  have hconj : EqOn (φ ∘ T) (P ∘ φ) W := fun w hw =>
    hbih.2.2.2.2.2 (hmapP (hbih.2.2.1 hw))
  have hsym : EqOn F (F ∘ T) W := by
    intro w hw
    change F w = F (T w)
    have heq : φ (T w) = ζ * φ w := hconj hw
    have hp := hpow' _ (hTmaps hw)
    rw [heq, mul_pow, hζ.pow_eq_one, one_mul, ← hpow' w hw] at hp
    linear_combination -hp
  have hφD (w : ℂ) (hw : w ∈ W) : deriv φ w ≠ 0 := by
    have hid : (ψ ∘ φ) =ᶠ[𝓝 w] id :=
      (show ∀ᶠ v in 𝓝 w, v ∈ W from hbih.1.1.mem_nhds hw).mono hbih.2.2.2.2.1
    have hchain := ((hψA _ (hbih.2.2.1 hw)).differentiableAt.hasDerivAt.comp w
      (hφA _ hw).differentiableAt.hasDerivAt).deriv
    rw [hid.deriv_eq, deriv_id] at hchain
    exact right_ne_zero_of_mul (hchain ▸ one_ne_zero)
  have hTd : deriv T z = ζ := by
    have hchain := ((hφA _ (hTmaps hzW)).differentiableAt.hasDerivAt.comp z
      (hTA _ hzW).differentiableAt.hasDerivAt).deriv
    have hG : (φ ∘ T) =ᶠ[𝓝 z] (P ∘ φ) :=
      (show ∀ᶠ w in 𝓝 z, w ∈ W from hbih.1.1.mem_nhds hzW).mono hconj
    have hEq := hG.deriv_eq
    have hp := ((hφA _ hzW).differentiableAt.hasDerivAt.const_mul ζ).deriv
    change deriv (φ ∘ T) z = deriv (fun w => ζ * φ w) z at hEq
    rw [hchain, hp, hfix, mul_comm ζ] at hEq
    exact mul_left_cancel₀ (hφD _ hzW) hEq
  have hregular (w : ℂ) (hw : w ∈ W) (hwz : w ≠ z) : deriv F w ≠ 0 := by
    have hφw : φ w ≠ 0 := fun heq => hwz (hφinj hw hzW (heq.trans hφz.symm))
    have hEq : (fun v => F v - F z) =ᶠ[𝓝 w] (fun v => φ v ^ e) :=
      (show ∀ᶠ v in 𝓝 w, v ∈ W from hbih.1.1.mem_nhds hw).mono hpow'
    have ha := ((hφA _ hw).differentiableAt.hasDerivAt.pow e).deriv
    have hd := (((plane_holomorphic_analytic hF) w (hUs hw)).differentiableAt.hasDerivAt.sub_const (F z)).deriv
    have hdEq := hEq.deriv_eq
    change deriv (fun v => F v - F z) w = deriv (φ ^ e) w at hdEq
    rw [hd, ha] at hdEq
    exact hdEq.trans_ne (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr he.ne')
      (pow_ne_zero _ hφw)) (hφD _ hw))
  obtain ⟨s, hs, hsW⟩ := Metric.nhds_basis_ball.mem_iff.mp (hbih.1.1.mem_nhds hzW)
  have hopen : IsOpen (Metric.ball z s \ {z}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hpunct : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.ball z s ∧ w ≠ z :=
    (show ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.ball z s from
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hs)).and self_mem_nhdsWithin
  obtain ⟨y, hy, hyz⟩ := hpunct.exists
  obtain ⟨t, ht, htD⟩ := Metric.nhds_basis_ball.mem_iff.mp (hopen.mem_nhds ⟨hy, hyz⟩)
  have htW : Metric.ball y t ⊆ W := fun _ hw => hsW (htD hw).1
  obtain ⟨a, b, ha, hEq⟩ := hAffine ht (htW.trans hUs)
    (show DiskSpec.UnivalentOn (Metric.ball y t) T from
      ⟨⟨Metric.isOpen_ball, fun w hw => (hTA w (htW hw)).differentiableAt⟩, hinj.mono htW⟩)
    (fun w hw => ⟨hUs (hTmaps (htW hw)),
      hregular _ (hTmaps (htW hw)) (fun h => (htD hw).2 (hinj (htW hw) hzW (h.trans hfix.symm)))⟩)
    (hsym.mono htW)
  have hAff : AnalyticOnNhd ℂ (fun w : ℂ => (a : ℂ) * w + b) (Metric.ball z s) :=
    fun _ _ => (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hExt := (hTA.mono hsW).eqOn_of_preconnected_of_eventuallyEq hAff
    (convex_ball z s).isPreconnected hy
    ((show ∀ᶠ w in 𝓝 y, w ∈ Metric.ball y t from Metric.ball_mem_nhds _ ht).mono hEq)
  have hGerm : T =ᶠ[𝓝 z] fun w => (a : ℂ) * w + b :=
    (show ∀ᶠ w in 𝓝 z, w ∈ Metric.ball z s from Metric.ball_mem_nhds _ hs).mono hExt
  have hder := hGerm.deriv_eq
  have hdAff : deriv (fun w : ℂ => (a : ℂ) * w + b) z = (a : ℂ) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z |>.const_mul (a : ℂ) |>.add_const b).deriv
  rw [hTd, hdAff] at hder
  have habs : |a| = 1 := by simpa [hder, Complex.norm_real] using hζNorm
  have hcases : a = 1 ∨ a = -1 := by
    rcases le_or_gt 0 a with h | h
    · exact Or.inl (by simpa [abs_of_nonneg h] using habs)
    · exact Or.inr (by rw [abs_of_neg h] at habs; linarith)
  have hζsq : ζ ^ 2 = 1 := by rcases hcases with ha | ha <;> simp [hder, ha]
  have hele : e ≤ 2 := Nat.le_of_dvd (by decide) ((hζ.pow_eq_one_iff_dvd 2).mp hζsq)
  change e ≤ 2 ∧ (1 < e → _)
  refine ⟨hele, fun he' => ?_⟩
  have hneg : a = -1 := hcases.resolve_left (fun hh => hζ.ne_one he' (by simpa [hh] using hder))
  have hb : b = z + z := by
    have hval := hGerm.self_of_nhds
    rw [hfix, hneg] at hval
    push_cast at hval
    linear_combination -hval
  filter_upwards [hGerm, (show ∀ᶠ w in 𝓝 z, w ∈ W from hbih.1.1.mem_nhds hzW)] with w hw hwW
  have hTw : T w = z + (z - w) := by
    rw [hw, hneg, hb]
    push_cast
    ring
  rw [← hTw]
  exact (hsym hwW).symm

theorem rescaledLimit_degree : rescaledLimit_degree_type := by
  intro d f u h hh z hz
  apply plane_degree_of_affine_symmetries hh.2.2.2.2.2.2.1.1
    (rescaledLimit_nonconstant hh) _ hz
  intro x r T hr D hsub hT hm he
  exact rescaledLocalRelation_affine hh
    ⟨⟨x, r, hr, rfl⟩, hsub, hT, hm, h.F, hh.2.2.2.2.2.2.1, he⟩


private theorem positive_target_radius_tendsto (hp : IsPositiveRescaledHistory h) :
    Tendsto h.r (freeFilter u) (𝓝 0) := by
  obtain ⟨lo, hi, he⟩ := hp.1.2.2.2.2.2.1
  let _ : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨n, hn⟩ := he.exists
  have hlo := hn.2.2.2.2.2.1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := h.levels.uniform_decay (lo * ε) (mul_pos hlo hε)
  filter_upwards [he, h.levels.base_tendsto (eventually_ge_atTop k)] with n hn hk'
  have ho := hk n (h.levels.history n).base hk' h.q hn.2.1
  have hle := hn.2.2.2.2.2.2.2.1
  change lo * h.r n ≤ LeveldefsSpec.levelRadius f (h.levels.history n).seed
    (h.levels.history n).base h.q at hle
  rw [Real.dist_eq, sub_zero, abs_of_pos hn.2.2.2.1]
  have hlt := hle.trans_lt ((le_abs_self _).trans_lt ho)
  by_contra! hcontra
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hcontra hlo.le)) hlt


open private coordinate_order chart_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem positive_target_expansion (hp : IsPositiveRescaledHistory h) :
    let E := DiskSpec.A h.targetCoord h.targetPhase h.q 1
    let c := chosenChart .sphere (f.val h.q)
    let e := DegreeDefsSpec.localDegree f.val h.q
    ∃ (R : ℝ) (g : ℂ → ℂ), 0 < R ∧ 0 < e ∧ g 0 ≠ 0 ∧
      AnalyticOnNhd ℂ g (Metric.ball 0 R) ∧
      (∀ w ∈ Metric.ball 0 R, f.val (E w) ∈ (chart c).source ∧
        chart c (f.val (E w)) - chart c (f.val h.q) = w ^ e * g w) := by
  let E := DiskSpec.A h.targetCoord h.targetPhase h.q 1
  let c := chosenChart .sphere (f.val h.q)
  let e := DegreeDefsSpec.localDegree f.val h.q
  obtain ⟨lo, hi, hh⟩ := hp.1.2.2.2.2.2.1
  let _ : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨n, hn⟩ := hh.exists
  have hq := hn.2.2.1
  have hE0 : E 0 = h.q := by
    change DiskSpec.A h.targetCoord h.targetPhase h.q 1 0 = _
    rw [DiskSpec.A, mul_zero]
    exact rotationAt_center _ _ _ hq
  have hE := physicalChart_holomorphic h.targetCoord h.targetPhase h.q 1
  have hiE : InjOn E univ := (physicalChart_injective _ _ _ 1 one_ne_zero).injOn
  have hnE := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) isOpen_univ hiE
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hP : Holomorphic (M := .plane) (N := .sphere) univ (f.val ∘ E) :=
    Germs.holomorphic_comp hE hf (mapsTo_univ _ _)
  have hnP : ComponentwiseNonconstant (univ : Set ℂ) (f.val ∘ E) := by
    intro w _ hconst
    have hfin := (rat_fibers_finite f (f.val (E w))).preimage (hiE.mono (subset_univ _))
    have heq (v : ℂ) : f.val (E v) = f.val (E w) := hconst (by simp [connectedComponentIn_univ])
    exact Set.infinite_univ (hfin.subset (fun v _ => heq v))
  have hd : degree (M := .plane) (N := .sphere) (f.val ∘ E) 0 = e := by
    rw [Germs.degree_comp hE hf (mapsTo_univ _ _) hnE (rat_componentwise_nonconstant f) trivial,
      degree_one_of_injOn hE hiE (mem_univ (0 : ℂ)), one_mul]
    change degree (M := .sphere) (N := .sphere) f.val (E 0) = e
    rw [hE0]
    rfl
  have hc : (f.val ∘ E) 0 ∈ (chart c).source := by
    change f.val (E 0) ∈ _
    rw [hE0]
    exact Germs.chart_valid .sphere (f.val h.q)
  obtain ⟨hord, hpos⟩ := coordinate_order hP hnP (mem_univ (0 : ℂ)) (c := ()) (d := c) trivial hc
  let D := fun w => chart c (f.val (E w)) - chart c (f.val h.q)
  have heD : (fun w => coordinateMap (M := .plane) (N := .sphere) () c (f.val ∘ E) w -
      coordinateMap (M := .plane) (N := .sphere) () c (f.val ∘ E) 0) = D := by
    funext w
    change chart c (f.val (E w)) - chart c (f.val (E 0)) = _
    rw [hE0]
  have hdA : AnalyticAt ℂ D 0 := by
    have hA := (((Germs.holomorphic_iff (M := .plane) (N := .sphere) _ _).mp hP).2
      0 trivial).2 () c trivial hc |>.analyticAt
    rw [← heD]
    exact hA.sub analyticAt_const
  change analyticOrderAt (fun w => coordinateMap (M := .plane) (N := .sphere) () c (f.val ∘ E) w -
    coordinateMap (M := .plane) (N := .sphere) () c (f.val ∘ E) 0) 0 = _ at hord
  rw [hd, heD] at hord
  obtain ⟨g, hg, hg0, hgEq⟩ := hdA.analyticOrderAt_eq_natCast.mp hord
  have hgA : ∀ᶠ w in 𝓝 0, AnalyticAt ℂ g w := hg.eventually_analyticAt
  have hmap : ∀ᶠ w in 𝓝 0, f.val (E w) ∈ (chart c).source :=
    (((Germs.holomorphic_iff (M := .plane) (N := .sphere) _ _).mp hP).2 0 trivial).1.tendsto
      ((chart_open c).mem_nhds hc)
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hgA.and (hmap.and hgEq))
  have he : 0 < e := hd ▸ hpos
  exact ⟨R, g, hR, he, hg0, fun w hw => (hsub hw).1,
    fun w hw => ⟨(hsub hw).2.1, by simpa [D, smul_eq_mul] using (hsub hw).2.2⟩⟩

private theorem scaled_uniformly_zero {ι : Type*} {l : Filter ι}
    {K : Set ℂ} (hK : IsCompact K) {F : ℂ → ℂ} (hF : ContinuousOn F K)
    {Fn : ι → ℂ → ℂ} (hc : TendstoUniformlyOn Fn F l K)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    TendstoUniformlyOn (fun n x => (r n : ℂ) * Fn n x) (fun _ => 0) l K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF
  have hMv : ∀ x ∈ K, ‖F x‖ ≤ max M 0 := fun x hx => (hM x hx).trans (le_max_left _ _)
  let N := max M 0 + 1
  have hN : 0 < N := by dsimp [N]; positivity
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hr' := Metric.tendsto_nhds.mp hr (ε / N) (div_pos hε hN)
  filter_upwards [hr', Metric.tendstoUniformlyOn_iff.mp hc 1 zero_lt_one] with n hn hFn x hx
  have hbound : ‖Fn n x‖ ≤ N := by
    have h := hFn x hx
    rw [dist_comm, dist_eq_norm] at h
    dsimp [N]
    linarith [norm_le_norm_sub_add (Fn n x) (F x), hMv x hx]
  rw [dist_comm, dist_zero_right, norm_mul, Complex.norm_real]
  rw [Real.dist_eq, sub_zero] at hn
  exact ((mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ hN).mp hn))


private theorem nonconstant_of_open_comp {U : Set ℂ} {F P : ℂ → ℂ}
    (hF : Holomorphic (M := .plane) (N := .plane) U F)
    (hn : ComponentwiseNonconstant U F) (hU : IsOpen U)
    (hP : AnalyticOnNhd ℂ P univ) {a b : ℂ} (hab : P a ≠ P b) :
    ComponentwiseNonconstant U (P ∘ F) := by
  intro x hx he
  have ho := Germs.open_image hF hn (hU.connectedComponentIn (x := x))
    (connectedComponentIn_subset U x)
  have hy : F x ∈ F '' connectedComponentIn U x := mem_image_of_mem _ (mem_connectedComponentIn hx)
  have hEq : P =ᶠ[𝓝 (F x)] fun _ => P (F x) := by
    filter_upwards [show ∀ᶠ y in 𝓝 (F x), y ∈ F '' connectedComponentIn U x from ho.mem_nhds hy]
      with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact he hz
  have htot := hP.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    isPreconnected_univ (mem_univ (F x)) hEq
  exact hab ((htot (mem_univ a)).trans (htot (mem_univ b)).symm)

theorem rescaledPositiveLimit_extraDegree : rescaledPositiveLimit_extraDegree_type := by
  intro d f u h hp z hz hz0
  let _ : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨R, g, hR, he, hg0, hg, hExpansion⟩ := positive_target_expansion hp
  let e := DegreeDefsSpec.localDegree f.val h.q
  change 0 < e at he
  let c := chosenChart .sphere (f.val h.q)
  let E := DiskSpec.A h.targetCoord h.targetPhase h.q 1
  change ∀ w ∈ Metric.ball 0 R, f.val (E w) ∈ (chart c).source ∧
    chart c (f.val (E w)) - chart c (f.val h.q) = w ^ e * g w at hExpansion
  let Fn := h.prefix 0
  let scaled := fun n x => (h.r n : ℂ) * Fn n x
  let D := fun n => h.prefixDomain 0 n ∩ scaled n ⁻¹' Metric.ball 0 R
  let Hn := fun n x => g (scaled n x) * Fn n x ^ e
  let H := fun x => g 0 * h.F x ^ e
  have hKernel := rescaledKernel_domain hp.1
  have hF := hp.1.2.2.2.2.2.2.1.1
  have hFA := plane_holomorphic_analytic hF
  have hterm := terminalChart_injective hp.1
  have hFnH := hterm.mono fun n hn => prefix_holomorphic (h := h) 0 hn
  have hFnC := full_prefix_limit hp.1
  have hsc (K : Set ℂ) (hK : IsCompact K) (hsub : K ⊆ h.kernel) :
      TendstoUniformlyOn (scaled : ℕ → ℂ → ℂ) (fun _ => 0) (freeFilter u) K :=
    scaled_uniformly_zero hK (hFA.continuousOn.mono hsub)
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        (hFnC.2 K hK hsub ε hε).mono fun n hh x hx => by rw [dist_comm]; exact hh x hx)
      (positive_target_radius_tendsto hp)
  have hHC : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) D Hn h.kernel H := by
    refine ⟨hKernel.1, ?_, ?_, ?_⟩
    · filter_upwards [hFnH] with n hn
      have hAnalytic := plane_holomorphic_analytic hn
      have ha (x : ℂ) (hx : x ∈ h.prefixDomain 0 n) : AnalyticAt ℂ (scaled n) x :=
        analyticAt_const.mul (hAnalytic x hx)
      have ho : IsOpen (D n) :=
        (show ContinuousOn (scaled n) (h.prefixDomain 0 n) from
          fun x hx => (ha x hx).continuousAt.continuousWithinAt).isOpen_inter_preimage
          ((Germs.holomorphic_iff (M := .plane) (N := .plane) _ _).mp hn).1 Metric.isOpen_ball
      exact ⟨ho, fun x hx => ((AnalyticAt.comp (f := scaled n) (hg _ hx.2) (ha x hx.1)).mul
        ((hAnalytic x hx.1).pow e)).differentiableAt⟩
    · intro K hK hsub
      filter_upwards [hFnC.1 K hK hsub, Metric.tendstoUniformlyOn_iff.mp (hsc K hK hsub) R hR]
        with n hn hsmall x hx
      refine ⟨hn hx, ?_⟩
      change dist (scaled n x) 0 < R
      rw [dist_comm]
      exact hsmall x hx
    · intro K hK hsub ε hε
      let P := fun p : ℂ × ℂ => g p.1 * p.2 ^ e
      have hcF : TendstoUniformlyOn Fn h.F (freeFilter u) K :=
        Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
          (hFnC.2 K hK hsub ε hε).mono fun n hh x hx => by rw [dist_comm]; exact hh x hx
      have hprod : TendstoUniformlyOn (fun n x => (scaled n x, Fn n x))
          (fun x => ((0 : ℂ), h.F x)) (freeFilter u) K := by
        refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hsc K hK hsub) δ hδ,
          Metric.tendstoUniformlyOn_iff.mp hcF δ hδ] with n h1 h2 x hx
        exact max_lt (h1 x hx) (h2 x hx)
      have hpair : ContinuousOn (fun x => ((0 : ℂ), h.F x)) K :=
        continuousOn_const.prodMk (hFA.continuousOn.mono hsub)
      have hpcont : ∀ p ∈ (fun x => ((0 : ℂ), h.F x)) '' K, ContinuousAt P p := by
        rintro _ ⟨x, hx, rfl⟩
        have hf : ContinuousAt (Prod.fst : ℂ × ℂ → ℂ) (0, h.F x) :=
          continuous_fst.continuousAt
        have hg0c : ContinuousAt g ((0, h.F x) : ℂ × ℂ).1 :=
          (hg 0 (Metric.mem_ball_self hR)).continuousAt
        exact (hg0c.comp hf).mul (continuous_snd.continuousAt.pow e)
      have hu := uniform_comp_on_compact_range hK hpair hprod hpcont
      exact (Metric.tendstoUniformlyOn_iff.mp hu ε hε).mono fun n hn x hx => by
        simpa only [distance, dist_comm, P, Hn, H] using hn x hx
  have hHH := holomorphicLimit hHC
  have hP : AnalyticOnNhd ℂ (fun w : ℂ => g 0 * w ^ e) univ :=
    fun _ _ => analyticAt_const.mul (analyticAt_id.pow e)
  have hHnc : ComponentwiseNonconstant h.kernel H :=
    nonconstant_of_open_comp (F := h.F) (P := fun w : ℂ => g 0 * w ^ e) hF (rescaledLimit_nonconstant hp.1) hKernel.1 hP
      (a := 0) (b := 1) (by simpa [zero_pow he.ne'] using hg0.symm)
  have hLink : ∀ᶠ n in freeFilter u, ∀ x ∈ D n, ∀ y ∈ D n, Hn n x = Hn n y →
      (f.val^[(h.levels.history n).length + 1] ∘ h.sourceChart n) x =
        (f.val^[(h.levels.history n).length + 1] ∘ h.sourceChart n) y := by
    refine Eventually.of_forall fun n x hx y hy hxy => ?_
    have hphysical (w : ℂ) (hw : w ∈ D n) :
        (f.val^[(h.levels.history n).length + 1] ∘ h.sourceChart n) w =
          f.val (E (scaled n w)) := by
      have hL := rescaled_prefix_link hw.1
      have hscale : h.terminalChart n (Fn n w) = E (scaled n w) := by
        simp only [RescaledHistory.terminalChart, hp.2.1, RescaledHistory.referenceChart,
          E, DiskSpec.A, Complex.ofReal_one, one_mul, scaled]
      rw [← hscale, hL]
      change f.val^[(h.levels.history n).length + 1] (h.sourceChart n w) =
        f.val (f.val^[(h.levels.history n).length - 0] (h.sourceChart n w))
      rw [Nat.sub_zero, Function.iterate_succ_apply']
    rw [hphysical x hx, hphysical y hy]
    have hxE := hExpansion (scaled n x) hx.2
    have hyE := hExpansion (scaled n y) hy.2
    apply (chart c).injOn hxE.1 hyE.1
    have heq : (scaled n x) ^ e * g (scaled n x) = (scaled n y) ^ e * g (scaled n y) := by
      change g (scaled n x) * Fn n x ^ e = g (scaled n y) * Fn n y ^ e at hxy
      simp only [scaled, mul_pow]
      linear_combination ((h.r n : ℂ) ^ e) * hxy
    exact sub_left_injective (hxE.2.trans (heq.trans hyE.2.symm))
  have hDegree := plane_degree_of_affine_symmetries hHH hHnc (fun {x r T} hr => by
    intro D' hsub hT hm heq
    have hCG : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) D Hn D' H :=
      ⟨Metric.isOpen_ball, hHC.2.1,
        ⟨fun K hK hK' => hHC.2.2.1 K hK (hK'.trans hsub),
          fun K hK hK' => hHC.2.2.2 K hK (hK'.trans hsub)⟩⟩
    let k := fun n => (h.levels.history n).length + 1
    exact related_patch_affine hp.1 k k hHC hCG hT.1 hT.2 (fun x hx => (hm hx).1) heq
      (fun x hx => derivative_regular_degree hHH hHnc (hm hx).1 (hm hx).2) hLink
      ⟨⟨x, Metric.mem_ball_self hr⟩, (convex_ball x r).isPreconnected⟩) hz
  change e * analyticOrderNatAt h.F z ≤ 2
  have heq : DegreeDefsSpec.planeLocalDegree H z = e * analyticOrderNatAt h.F z := by
    change analyticOrderNatAt (fun w => H w - H z) z = _
    have hHz : H z = 0 := by simp [H, hz0, zero_pow he.ne']
    simp only [hHz, sub_zero]
    have hA := hFA z hz
    have hconst : AnalyticAt ℂ (fun _ : ℂ => g 0) z := analyticAt_const
    have hc0 : analyticOrderAt (fun _ : ℂ => g 0) z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hg0)
    change analyticOrderNatAt ((fun _ : ℂ => g 0) * h.F ^ e) z = _
    simp only [analyticOrderNatAt, analyticOrderAt_mul hconst (hA.pow e), hc0, zero_add]
    exact analyticOrderNatAt_pow hA e
  exact heq ▸ hDegree.1

end YeChenII
