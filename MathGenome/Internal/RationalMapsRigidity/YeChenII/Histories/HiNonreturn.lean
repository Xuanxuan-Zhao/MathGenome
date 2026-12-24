import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiNonreturn
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.TermNoidentity
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPrefix
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.TermNoidentity
open Set Filter Metric Function MeasureTheory
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec HiRescaledSpec HiPatchesSpec HiNonreturnSpec LimitSpec RatdefsSpec
open CompactConvergenceSpec CoefficientSpec CoefficientLawsSpec GermSpec ChangeSpec
open RtIdentityDataSpec TermNoidentitySpec BaseTransportSpec
open D12Complex.Chordal D12Complex.Mobius

open private kernel_domain eventually_chart_data physical_chart_mobius physical_prefix_holomorphic
  finite_embedding_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPatches
open private eventually_prefix_holomorphic regular_points_in_open_patch from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPrefix
open private degree_one_of_chart_derivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private chordal_le_one from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}

local instance : (freeFilter u).NeBot := u.val.neBot

private theorem history_patch
    (hh : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) :
    HasRescaledHistory h ∧ HasRescaledPatchConvergence h := by
  have H : HasRescaledHistory h := hh.elim And.left And.left
  have ht : ∀ᶠ n in freeFilter u,
      match h.terminal with
      | .positiveScale => 0 < h.r n
      | .smallerScale _ _ _ s _ => 0 < s n := by
    rcases hh with hp | hs
    · rw [hp.2.1]
      obtain ⟨a, b, hab⟩ := H.2.2.2.2.2.1
      exact hab.mono fun _ hn => hn.2.2.2.1
    · change HiRescaledSpec.IsSmallerRescaledHistory h at hs
      unfold HiRescaledSpec.IsSmallerRescaledHistory at hs
      have hs' := hs.2
      cases he : h.terminal with
      | positiveScale => exact False.elim (by simp only [he] at hs')
      | smallerScale c v y s k =>
          simp only [he] at hs'
          exact hs'.2.1.mono fun _ hn => hn.2.2
  refine ⟨H, H.2.2.2.1, ?_, ?_⟩
  · obtain ⟨x, hx, hl, he⟩ := H.2.2.1
    filter_upwards [he, ht] with n hn ht
    exact ⟨hn.2, ht⟩
  · obtain ⟨_, j, hj, hc⟩ := H.2.2.2.2.2.2.1
    have he : j.val =ᶠ[freeFilter u] (fun _ => 0) := Quotient.exact hj
    exact ⟨fun K hK hsub => (he.and (hc.1 K hK hsub)).mono fun n ⟨hn, hk⟩ => by
      change j.val n = 0 at hn
      simpa only [hn] using hk, fun K hK hsub ε hε =>
      (he.and (hc.2 K hK hsub ε hε)).mono fun n ⟨hn, hk⟩ => by
        change j.val n = 0 at hn
        simpa only [hn] using hk⟩

private theorem prefix_physical (n j : ℕ) {z : ℂ} (hz : z ∈ h.prefixDomain j n) :
    h.terminalChart n (h.prefix j n z) = h.physicalPrefix j n z := by
  apply Function.invFunOn_eq
  obtain ⟨w, hw⟩ := hz
  exact ⟨w, mem_univ _, hw⟩

private theorem prefix_convergence (hh : HasRescaledPatchConvergence h)
    (j : RescaledLagSequence h) {V : Set ℂ} {G : ℂ → ℂ} (hV : IsOpen V)
    (hc : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => h.prefixDomain (j.val n) n) (fun n => h.prefix (j.val n) n) V G) :
    HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun n => h.prefixDomain (j.val n) n) (fun n => h.prefix (j.val n) n) V G :=
  ⟨hV, eventually_prefix_holomorphic hh j, hc⟩

private theorem mobius_chart_univalent (M : Coefficients) (hM : Regular M) :
    DiskSpec.PlaneSphereUnivalentOn univ (mobiusMap M ∘ DiskSpec.sphereFinite) :=
  ⟨Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
    finite_embedding_holomorphic (mobiusMap_holomorphic M hM) (mapsTo_univ _ _),
    ((mobiusMap_bijective M hM).injective.comp OnePoint.coe_injective).injOn⟩

private theorem source_chart_univalent (n : ℕ) (hs : 0 < h.sourceScale n) :
    DiskSpec.PlaneSphereUnivalentOn univ (h.sourceChart n) := by
  obtain ⟨M, hM, he⟩ := physical_chart_mobius h.sourceCoord h.sourcePhase
    (h.levels.history n).source hs
  change h.sourceChart n = mobiusMap M ∘ DiskSpec.sphereFinite at he
  rw [he]
  exact mobius_chart_univalent M hM

private theorem terminal_chart (hh : HasRescaledPatchConvergence h) :
    ∀ᶠ n in freeFilter u, DiskSpec.PlaneSphereUnivalentOn univ (h.terminalChart n) := by
  filter_upwards [eventually_chart_data hh] with n ⟨_, M, hM, he⟩
  rw [he]
  exact mobius_chart_univalent M hM

private theorem ordered_prefix_iterate (i j n : ℕ) (hij : i ≤ j)
    (hj : j ≤ (h.levels.history n).length) (z : ℂ) :
    RatdefsSpec.ratIterate f (j - i) (h.physicalPrefix j n z) = h.physicalPrefix i n z := by
  change f.val^[j - i] (f.val^[(h.levels.history n).length - j] (h.sourceChart n z)) = _
  rw [← Function.iterate_add_apply]
  congr 2
  omega

private theorem identity_from_inverse
    {i j : RescaledLagSequence h} {V : Set ℂ} {G : ℂ → ℂ} {a : ℂ} {r : ℝ}
    {W : Set ℂ}
    (hi : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => h.prefixDomain (i.val n) n) (fun n => h.prefix (i.val n) n) V G)
    (hj : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => h.prefixDomain (j.val n) n) (fun n => h.prefix (j.val n) n) V G)
    (hlt : ∀ᶠ n in freeFilter u, i.val n < j.val n)
    (hr : closedBall a r ⊆ V)
    (hcover : ∀ᶠ n in freeFilter u, W ⊆ h.prefix (j.val n) n '' ball a r)
    (hchart : ∀ᶠ n in freeFilter u, DiskSpec.PlaneSphereUnivalentOn univ (h.terminalChart n)) :
    LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => identityReturnDomain f univ (h.terminalChart n) (max 1 (j.val n - i.val n)))
      (fun n => identityReturnMap f univ (h.terminalChart n) (max 1 (j.val n - i.val n))) W id := by
  let t (n : ℕ) := max 1 (j.val n - i.val n)
  have he : ∀ᶠ n in freeFilter u, ∀ w ∈ W, ∃ x ∈ closedBall a r,
      w ∈ identityReturnDomain f univ (h.terminalChart n) (t n) ∧
      identityReturnMap f univ (h.terminalChart n) (t n) w = h.prefix (i.val n) n x ∧
      h.prefix (j.val n) n x = w := by
    filter_upwards [hlt, j.property, hcover, hchart,
      hi.1 _ (isCompact_closedBall a r) hr, hj.1 _ (isCompact_closedBall a r) hr]
      with n hlt hjn hcov hc hdi hdj w hw
    obtain ⟨x, hx, rfl⟩ := hcov hw
    have hx' := ball_subset_closedBall hx
    have ht : t n = j.val n - i.val n := by
      dsimp [t]
      omega
    have heq : RatdefsSpec.ratIterate f (t n) (h.terminalChart n (h.prefix (j.val n) n x)) =
        h.terminalChart n (h.prefix (i.val n) n x) := by
      rw [ht, prefix_physical n _ (hdj hx'), prefix_physical n _ (hdi hx')]
      exact ordered_prefix_iterate _ _ _ hlt.le hjn _
    refine ⟨x, hx', ⟨mem_univ _, ⟨_, mem_univ _, heq.symm⟩⟩, ?_, rfl⟩
    change LimitSpec.chartInverse univ (h.terminalChart n) _ = _
    rw [heq]
    exact hc.2.leftInvOn_invFunOn (mem_univ _)
  refine ⟨fun K _ hK => he.mono fun n hn w hw => ?_, fun K _ hK ε hε => ?_⟩
  · obtain ⟨x, hx, hd, _, _⟩ := hn w (hK hw)
    exact hd
  · filter_upwards [he, hi.2 _ (isCompact_closedBall a r) hr (ε / 2) (by positivity),
      hj.2 _ (isCompact_closedBall a r) hr (ε / 2) (by positivity)]
      with n hn hi hj w hw
    obtain ⟨x, hx, _, hix, hjx⟩ := hn w (hK hw)
    change dist (identityReturnMap f univ (h.terminalChart n) (t n) w) w < ε
    rw [hix, ← hjx]
    exact (dist_triangle _ (G x) _).trans_lt (by linarith [hi x hx, hj x hx, dist_comm (G x) (h.prefix (j.val n) n x)])


private theorem coefficient_limit_congr {l : Filter ℕ} {D E : ℕ → Set ℂ}
    {V : Set ℂ} {p q : ℕ → ℂ → ℂ} {v w : ℂ → ℂ}
    (h : CoefficientSpec.CoefficientTendstoLocallyL1 l D p V v)
    (hE : EventuallyContainsCompacts l E V)
    (hpq : ∀ᶠ n in l, p n =ᵐ[DiskSpec.planeArea.restrict V] q n)
    (hvw : v =ᵐ[DiskSpec.planeArea.restrict V] w) :
    CoefficientSpec.CoefficientTendstoLocallyL1 l E q V w := by
  refine ⟨hE, fun K hK hKV => ?_⟩
  obtain ⟨hv, hp, hc⟩ := h.2 K hK hKV
  have hlim := ae_restrict_of_ae_restrict_of_subset hKV hvw
  refine ⟨hv.congr hlim, ?_, hc.congr' ?_⟩
  · filter_upwards [hp, hpq] with n hn he
    exact hn.congr (ae_restrict_of_ae_restrict_of_subset hKV he)
  · filter_upwards [hpq] with n he
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKV he, hlim] with x hx hy
    rw [hx, hy]

private theorem planeSphere_pull_eqOn {V : Set ℂ} {g k : ℂ → S}
    (hV : IsOpen V) (he : EqOn g k V) (μ : S → ℂ) :
    EqOn (CoefficientSpec.planeSphereBeltramiPull g μ) (CoefficientSpec.planeSphereBeltramiPull k μ) V := by
  intro x hx
  have heg : (DiskSpec.finiteChart ∘ g) =ᶠ[𝓝 x] (DiskSpec.finiteChart ∘ k) :=
    (hV.eventually_mem hx).mono fun y hy => congrArg DiskSpec.finiteChart (he hy)
  unfold CoefficientSpec.planeSphereBeltramiPull CoefficientSpec.planeSphereBeltramiFactor
  rw [he hx, heg.deriv_eq]

private theorem pull_physicalPrefix (H : HasRescaledHistory h) (n j : ℕ)
    (hs : 0 < h.sourceScale n) :
    CoefficientSpec.planeSphereBeltramiPull (h.physicalPrefix j n) h.field
      =ᵐ[DiskSpec.planeArea.restrict univ] CoefficientSpec.planeSphereBeltramiPull (h.sourceChart n) h.field := by
  obtain ⟨hSh, hSi⟩ := source_chart_univalent (h := h) n hs
  have hSn := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere)
    isOpen_univ hSi
  have hfin : GermSpec.ComponentwiseNonconstant (univ : Set S) f.val := by
    intro y _ he
    simp only [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at he
    exact rat_nonconstant f ⟨f.val y, funext fun x => he (mem_univ x)⟩
  have hinv := coefficientPull_iterate (M := .sphere) (U := univ) (f := f.val)
    (v := (h.field : S → ℂ)) (rat_holomorphic f) hfin (mapsTo_univ _ _)
    (by rw [coefficientPull_coordinates.2.2]; exact H.1.1.2.1)
    ((h.levels.history n).length - j)
  obtain ⟨g, hg⟩ := rat_iterate f ((h.levels.history n).length - j)
  have hgh : SphereHolomorphicOn univ (RatdefsSpec.ratIterate f ((h.levels.history n).length - j)) := by
    rw [← hg]
    exact rat_holomorphic g
  have hc := coefficientPull_comp (M := .plane) (N := .sphere) (P := .sphere)
    (h.field : S → ℂ) hSh hSn hgh (mapsTo_univ _ _)
  have he := coefficientPull_ae (M := .plane) (N := .sphere) hSh hSn isOpen_univ
    (mapsTo_univ _ _) hinv
  simpa only [coefficientPull_coordinates.2.1, HiRescaledSpec.RescaledHistory.physicalPrefix,
    ChangeSpec.area] using hc.trans he

private theorem inverse_transports_field (H : HasRescaledHistory h)
    {j : ℕ → ℕ} {W : Set ℂ} {I : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hconv : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun _ => W) I W g)
    (hgi : InjOn g W)
    (he : ∀ᶠ n in freeFilter u, 0 < h.sourceScale n ∧ InjOn (I n) W ∧
      EqOn (h.physicalPrefix (j n) n ∘ I n) (h.terminalChart n) W) :
    ∃ ν : CoefficientSpec.PlaneCoefficient W, CoefficientSpec.PlaneCoefficientRegular ν ∧
      CoefficientSpec.CoefficientTendstoLocallyL1 (freeFilter u) (fun _ => W)
        (fun n => CoefficientSpec.planeSphereBeltramiPull (h.terminalChart n) h.field) W ν := by
  classical
  let v (n : ℕ) : CoefficientSpec.PlaneCoefficient univ :=
    if hp : PlaneSphereHolomorphicOn univ (h.sourceChart n) then
      let hm := coefficientPull_measurable (M := .plane) (N := .sphere) hp
      CoefficientSpec.weightedCoefficientPull (h.sourceChart n) _ hm.1 hm.2 h.field
    else 0
  let ω : CoefficientSpec.PlaneCoefficient univ := AEEqFun.const _ (h.ω : ℂ)
  have hω : (ω : ℂ → ℂ) =ᵐ[DiskSpec.planeArea.restrict univ] (fun _ => (h.ω : ℂ)) :=
    AEEqFun.coeFn_const ..
  have hsrc : ∀ᶠ n in freeFilter u, DiskSpec.PlaneSphereUnivalentOn univ (h.sourceChart n) :=
    he.mono fun n hn => source_chart_univalent n hn.1
  have hrep : ∀ᶠ n in freeFilter u, (v n : ℂ → ℂ) =ᵐ[DiskSpec.planeArea.restrict univ]
      CoefficientSpec.planeSphereBeltramiPull (h.sourceChart n) h.field := by
    filter_upwards [hsrc] with n hn
    rw [show v n = _ from dite_eq_left hn.1]
    exact (AEEqFun.coeFn_mk ..).trans
      (EventuallyEq.of_eq (by
        rw [← coefficientPull_coordinates.2.1]
        funext x
        simp [CoefficientLawsSpec.coefficientPull, CoefficientSpec.beltramiPullValue]))
  have hbound : ∀ᶠ n in freeFilter u, ∀ᵐ x ∂DiskSpec.planeArea.restrict univ, ‖v n x‖ ≤ 1 := by
    filter_upwards [hsrc, hrep] with n hn hrep
    have hb := (coefficientPull_norm (M := .plane) (N := .sphere) h.field hn.1
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) isOpen_univ hn.2)
      isOpen_univ (mapsTo_univ ..)).2 1 (H.1.2.mono fun _ hx => by rcases hx with hx | hx <;> simp [hx])
    change ∀ᵐ x ∂DiskSpec.planeArea.restrict univ,
      ‖CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (h.sourceChart n) h.field x‖ ≤ 1 at hb
    rw [coefficientPull_coordinates.2.1] at hb
    filter_upwards [hb, hrep] with x hx heq
    rwa [heq]
  have hL : ModelCoefficientTendstoLocallyL1 (M := .plane) (freeFilter u)
      (fun _ => univ) (fun n x => v n x) univ ω :=
    coefficient_limit_congr H.2.2.2.2.1 (fun K _ hK => Eventually.of_forall fun _ => hK)
      (hrep.mono fun _ h => h.symm) hω.symm
  have hgn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hconv.1 hgi
  have htr := baseTransport (M := .plane) (N := .plane) v ω hconv hgn isOpen_univ
    (mapsTo_univ ..) ⟨1, zero_le_one, hbound⟩ hL
  let p := CoefficientSpec.planeBeltramiPull g (fun _ => (h.ω : ℂ))
  have hgh := holomorphicLimit hconv
  have hmeas := coefficientPull_measurable (M := .plane) (N := .plane) hgh
  have hp : AEStronglyMeasurable p (DiskSpec.planeArea.restrict W) := by
    rw [show p = CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) g (fun _ => (h.ω : ℂ)) from
      (coefficientPull_coordinates.1 ..).symm]
    exact (aemeasurable_const (b := (h.ω : ℂ)) |>.mul hmeas.2).aestronglyMeasurable.congr
      (EventuallyEq.of_eq (funext fun x => by simp [CoefficientLawsSpec.coefficientPull, CoefficientSpec.beltramiPullValue]))
  let ν : CoefficientSpec.PlaneCoefficient W := AEEqFun.mk p hp
  have hν : (ν : ℂ → ℂ) =ᵐ[DiskSpec.planeArea.restrict W] p := AEEqFun.coeFn_mk ..
  have hlim := coefficientPull_ae (M := .plane) (N := .plane) hgh hgn isOpen_univ
    (mapsTo_univ ..) hω
  rw [coefficientPull_coordinates.1 g (fun _ => (h.ω : ℂ))] at hlim
  refine ⟨ν, ⟨hconv.1, fun x hx => ⟨W, g, h.ω, hx, Subset.rfl, ⟨hgh, hgi⟩, hν⟩⟩, ?_⟩
  refine coefficient_limit_congr htr (fun K _ hK => Eventually.of_forall fun _ => hK)
    ?_ (hlim.trans hν.symm)
  filter_upwards [he, hrep, hconv.2.1] with n ⟨hs, hIi, hid⟩ hrep hI
  have hIn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hconv.1 hIi
  have hP := physical_prefix_holomorphic (h := h) n (j n) hs
  have hPae := pull_physicalPrefix H n (j n) hs
  have hvr := hrep.trans (hPae.symm.trans
    (EventuallyEq.of_eq (coefficientPull_coordinates.2.1 (h.physicalPrefix (j n) n)
      (h.field : S → ℂ)).symm))
  have hterm := coefficientPull_ae (M := .plane) (N := .plane) hI hIn isOpen_univ
    (mapsTo_univ ..) hvr
  have hcomp := coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere)
    (h.field : S → ℂ) hI hIn hP (mapsTo_univ ..)
  rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1] at hcomp
  rw [coefficientPull_coordinates.2.1 (h.physicalPrefix (j n) n) (h.field : S → ℂ)] at hterm
  exact hterm.trans (hcomp.symm.trans ((ae_restrict_mem hconv.1.measurableSet).mono
    (fun x hx => planeSphere_pull_eqOn hconv.1 hid h.field hx)))

/-- Two strictly ordered prefixes sharing a regular patch would give a positive
return on one fixed target disk where the transported field has a regular limit. -/
private theorem ordered_prefix_collision
    (noidentity : termNoidentity_type) (H : HasRescaledHistory h)
    (hh : HasRescaledPatchConvergence h)
    {i j : RescaledLagSequence h} {V : Set ℂ} {G : ℂ → ℂ} {a : ℂ}
    (hVo : IsOpen V) (ha : a ∈ V) (hder : deriv G a ≠ 0)
    (hi : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => h.prefixDomain (i.val n) n) (fun n => h.prefix (i.val n) n) V G)
    (hj : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => h.prefixDomain (j.val n) n) (fun n => h.prefix (j.val n) n) V G)
    (hlt : ∀ᶠ n in freeFilter u, i.val n < j.val n) : False := by
  classical
  have hc := prefix_convergence hh j hVo hj
  have hg := holomorphicLimit hc
  have hdeg := degree_one_of_chart_derivative (M := .plane) (N := .plane)
    (c := ()) (d := ()) hg ha (mem_univ a) (mem_univ (G a)) hder
  obtain ⟨r, s, hr, hs, hB, hinj, hW, he, hconv⟩ :=
    regularInverseGermConvergence () () hc ha (mem_univ a) (mem_univ (G a)) hdeg
  let B := ball a r
  let W := ball (G a) s
  let I (n : ℕ) := LimitSpec.chartInverse B (h.prefix (j.val n) n)
  let g := LimitSpec.chartInverse B G
  have hclosed : closedBall a r ⊆ V := by
    simpa [coordinateDomain, GermSpec.chart] using hB
  have hcover : W ⊆ G '' B := hW
  have hb : ∀ᶠ n in freeFilter u, closedBall a r ⊆ h.prefixDomain (j.val n) n ∧
      W ⊆ h.prefix (j.val n) n '' B := he.mono fun n hn => by
    refine ⟨?_, hn.2.2⟩
    simpa [coordinateDomain, GermSpec.chart] using hn.1
  have hconv' : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun _ => W) I W g := hconv
  have hgi : InjOn g W :=
    ((show SurjOn G B W from hcover).rightInvOn_invFunOn).injOn
  have he' : ∀ᶠ n in freeFilter u, 0 < h.sourceScale n ∧ InjOn (I n) W ∧
      EqOn (h.physicalPrefix (j.val n) n ∘ I n) (h.terminalChart n) W := by
    filter_upwards [hb, hh.2.1] with n hn hsn
    have hinv := (show SurjOn (h.prefix (j.val n) n) B W from hn.2).rightInvOn_invFunOn
    refine ⟨hsn.1, hinv.injOn, fun w hw => ?_⟩
    have hx : I n w ∈ B := invFunOn_mem (hn.2 hw)
    change h.physicalPrefix (j.val n) n (I n w) = h.terminalChart n w
    have hiw : h.prefix (j.val n) n (I n w) = w := hinv hw
    rw [← prefix_physical n _ (hn.1 (ball_subset_closedBall hx)), hiw]
  obtain ⟨ν, hν, hfield⟩ := inverse_transports_field H hconv' hgi he'
  have hchart := terminal_chart hh
  let Y := h.terminalChart
  let U (n : ℕ) : Set ℂ := if DiskSpec.PlaneSphereUnivalentOn univ (Y n) then univ else ∅
  let t (n : ℕ) := max 1 (j.val n - i.val n)
  have hU : ∀ᶠ n in freeFilter u, U n = univ := hchart.mono fun _ hn => ite_eq_left hn
  have hYu (n : ℕ) : DiskSpec.PlaneSphereUnivalentOn (U n) (Y n) := by
    by_cases hn : DiskSpec.PlaneSphereUnivalentOn univ (Y n)
    · simp [U, hn]
    · simp only [U, ite_eq_right hn]
      exact ⟨⟨isOpen_empty, fun _ hx => hx.elim⟩, injOn_empty _⟩
  have hreturn := identity_from_inverse hi hj hlt hclosed (hb.mono fun _ hn => hn.2) hchart
  apply noidentity (h.levels.history 0).admissible.1 f h.field (freeFilter u) u.property
    U Y t W ν
  refine ⟨H.1, ⟨G a, s, hs, rfl⟩, hYu, hν, ?_, fun n => lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..), ?_⟩
  · exact ⟨fun K _ _ => hU.mono fun n hn => by rw [hn]; exact subset_univ _, hfield.2⟩
  · refine ⟨fun K hK hKW => ?_, fun K hK hKW ε hε => ?_⟩
    · filter_upwards [hU, hreturn.1 K hK hKW] with n hn hk
      rwa [hn]
    · filter_upwards [hU, hreturn.2 K hK hKW ε hε] with n hn hk
      rwa [hn]

private theorem nonconstant_regular_point (hh : HasRescaledPatchConvergence h)
    {G : ℂ → ℂ} (hG : HolomorphicOn h.kernel G)
    (hn : ∃ z ∈ h.kernel, ∃ w ∈ h.kernel, G z ≠ G w) :
    ∃ a ∈ h.kernel, deriv G a ≠ 0 := by
  by_contra! he
  obtain ⟨z, hz, w, hw, hzw⟩ := hn
  exact hzw ((kernel_domain hh).2.1.eqOn_of_deriv_eq (kernel_domain hh).2.2
    (fun x hx => (hG.2 x hx).differentiableWithinAt)
    (differentiableOn_const (G w)) (fun x hx => by simpa using he x hx) hw rfl hz)

/-- Lag uniqueness, conditional on the no-identity theorem. -/
theorem rescaledPrefixLagUnique_conditional :
    termNoidentity_type → rescaledPrefixLagUnique_type := by
  intro hno d f u h hh i j G hi hj hnc
  obtain ⟨H, hp⟩ := history_patch hh
  obtain ⟨hG, i', rfl, hi⟩ := hi
  obtain ⟨_, j', rfl, hj⟩ := hj
  apply Quotient.sound
  by_contra he
  have hne : ∀ᶠ n in freeFilter u, i'.val n ≠ j'.val n :=
    (u.val.eventually_not).2 he
  have hlt : (∀ᶠ n in freeFilter u, i'.val n < j'.val n) ∨
      (∀ᶠ n in freeFilter u, j'.val n < i'.val n) :=
    (u.val.eventually_or).mp (hne.mono fun _ hn => lt_or_gt_of_ne hn)
  obtain ⟨a, ha, hder⟩ := nonconstant_regular_point hp hG hnc
  exact hlt.elim
    (ordered_prefix_collision hno H hp (kernel_domain hp).2.1 ha hder hi hj)
    (ordered_prefix_collision hno H hp (kernel_domain hp).2.1 ha hder hj hi)

private theorem chordal_triangle (p q t : S) :
    chordal p t ≤ chordal p q + chordal q t := by
  let m := Classical.choose D12Complex.Chordal.chordal_metric
  have hd := (Classical.choose_spec D12Complex.Chordal.chordal_metric).2.1
  let : MetricSpace S := m
  simpa only [hd] using dist_triangle p q t

private theorem weight_one_le (z : ℂ) : 1 ≤ weight z := by
  unfold weight
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 from le_add_of_nonneg_right (sq_nonneg _))

private theorem chordal_le_complex_dist (z w : ℂ) :
    chordal (DiskSpec.sphereFinite z) (DiskSpec.sphereFinite w) ≤ dist z w := by
  rw [chordal_finite, dist_eq_norm]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (weight_one_le z) (weight_one_le w))

private theorem chordal_close_to_bounded {L : ℝ} (hL : 0 < L) {w : ℂ} (hw : weight w ≤ L)
    {p : S} {ε : ℝ} (hp : chordal p (DiskSpec.sphereFinite w) < min (1 / (2 * L)) (ε / (2 * L^2))) :
    ∃ z : ℂ, p = DiskSpec.sphereFinite z ∧ dist z w < ε := by
  have hd := one_div_le_one_div_of_le ((zero_lt_one.trans_le (weight_one_le w))) hw
  have hfar : 1 / (2 * L) < chordal p DiskSpec.sphereInfty := by
    have hh := chordal_triangle (DiskSpec.sphereFinite w) p DiskSpec.sphereInfty
    rw [(chordal_infty.2 w).1, chordal_comm (DiskSpec.sphereFinite w) p] at hh
    have he : 1 / L = 2 * (1 / (2 * L)) := by ring
    change 1 / L ≤ 1 / Real.sqrt (1 + ‖w‖ ^ 2) at hd
    linarith [(lt_min_iff.mp hp).1]
  cases p using OnePoint.rec with
  | infty =>
    change 1 / (2 * L) < chordal DiskSpec.sphereInfty DiskSpec.sphereInfty at hfar
    rw [chordal_self] at hfar
    exact (not_lt_of_ge (by positivity : 0 ≤ 1 / (2 * L)) hfar).elim
  | coe z =>
    refine ⟨z, rfl, ?_⟩
    change 1 / (2 * L) < chordal (DiskSpec.sphereFinite z) DiskSpec.sphereInfty at hfar
    rw [(chordal_infty.2 z).1] at hfar
    have hzl : weight z < 2 * L :=
      (one_div_lt_one_div (by positivity) (zero_lt_one.trans_le (weight_one_le z))).mp hfar
    have hmul : weight z * weight w ≤ 2 * L ^ 2 := by
      calc
        _ ≤ (2 * L) * L := mul_le_mul hzl.le hw
          (zero_le_one.trans (weight_one_le w)) (by positivity)
        _ = _ := by ring
    have hs := (lt_min_iff.mp hp).2
    change chordal (DiskSpec.sphereFinite z) (DiskSpec.sphereFinite w) < _ at hs
    rw [chordal_finite] at hs
    change ‖z - w‖ / (weight z * weight w) < _ at hs
    rw [dist_eq_norm]
    have hden : 0 < weight z * weight w := mul_pos
      (zero_lt_one.trans_le (weight_one_le z)) (zero_lt_one.trans_le (weight_one_le w))
    have hε : 0 ≤ ε / (2 * L ^ 2) := (chordal_nonneg _ _).trans (lt_min_iff.mp hp).2.le
    calc
      _ < ε / (2 * L ^ 2) * (weight z * weight w) := (div_lt_iff₀ hden).mp hs
      _ ≤ ε / (2 * L ^ 2) * (2 * L ^ 2) := mul_le_mul_of_nonneg_left hmul hε
      _ = ε := div_mul_cancel₀ _ (by positivity)

private theorem sphericalPrefix_finite {j n z} (hz : z ∈ h.prefixDomain j n) :
    sphericalPrefix h j n z = DiskSpec.sphereFinite (h.prefix j n z) := by
  simp [sphericalPrefix, hz]

private theorem sphericalPrefix_mem {j n z} (hz : sphericalPrefix h j n z ≠ DiskSpec.sphereInfty) :
    z ∈ h.prefixDomain j n := by
  by_contra hnot
  exact hz (by simp [sphericalPrefix, hnot])

private def prefixDistance (h : HiRescaledSpec.RescaledHistory f u) (j n : ℕ) (z : ℂ) :=
  chordal (sphericalPrefix h j n z) (sphericalPrefix h 0 n z)

private def prefixDiskDistance (h : HiRescaledSpec.RescaledHistory f u) (K : Set ℂ) (j n : ℕ) :=
  sSup (prefixDistance h j n '' K)

private theorem chordal_image_bounded {α : Type*} (K : Set α) (g k : α → S) :
    BddAbove ((fun x => chordal (g x) (k x)) '' K) :=
  ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact chordal_le_one _ _⟩

private theorem prefixDiskDistance_bounds {K : Set ℂ} (hK : K.Nonempty) (j n : ℕ) :
    prefixDiskDistance h K j n ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, csSup_le (hK.image _) ?_⟩
  · obtain ⟨z, hz⟩ := hK
    exact (chordal_nonneg _ _).trans (le_csSup (chordal_image_bounded K _ _) (mem_image_of_mem _ hz))
  · rintro _ ⟨z, hz, rfl⟩
    exact chordal_le_one _ _

private theorem minimizing_lag (K : Set ℂ) (n : ℕ) :
    ∃ j ∈ Icc 1 (h.levels.history n).length,
      prefixDiskDistance h K j n = prefixSeparation h K n := by
  have hne : (Icc 1 (h.levels.history n).length).Nonempty :=
    ⟨1, le_rfl, (h.levels.history n).length_pos⟩
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image _ (fun j => prefixDiskDistance h K j n) (finite_Icc ..) hne
  refine ⟨j, hj, le_antisymm ?_ ?_⟩
  · exact le_csInf (hne.image _) (by rintro _ ⟨k, hk, rfl⟩; exact hmin k hk)
  · exact csInf_le ((finite_Icc ..).image (fun j => prefixDiskDistance h K j n)).bddBelow
      (mem_image_of_mem _ hj)

private theorem finite_limit_of_zero_separation (hh : HasRescaledPatchConvergence h)
    {a : ℂ} {r : ℝ} (hK : closedBall a r ⊆ h.kernel)
    {j : RescaledLagSequence h}
    (hz : Tendsto (fun n => prefixDiskDistance h (closedBall a r) (j.val n) n) (freeFilter u) (𝓝 0)) :
    LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => h.prefixDomain (j.val n) n) (fun n => h.prefix (j.val n) n) (ball a r) h.F := by
  let K := closedBall a r
  have hF := holomorphicLimit (rescaledFullHolomorphicConvergence hh)
  have hFc : ContinuousOn h.F h.kernel := fun z hz => (hF.2 z hz).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn (hFc.mono hK)
  let L := 2 + max M 0
  have hL : 0 < L := by dsimp [L]; positivity
  have hclose (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in freeFilter u, K ⊆ h.prefixDomain (j.val n) n ∧
        ∀ z ∈ K, dist (h.prefix (j.val n) n z) (h.F z) < ε := by
    have hη : 0 < min (1 / (2 * L)) ((ε / 2) / (2 * L ^ 2)) := by positivity
    have hδ := hz.eventually (gt_mem_nhds hη)
    have hfull := hh.2.2
    have hpoint : ∀ᶠ n in freeFilter u, ∀ z ∈ K,
        z ∈ h.prefixDomain (j.val n) n ∧ dist (h.prefix (j.val n) n z) (h.F z) < ε := by
      filter_upwards [hδ, hfull.1 K (isCompact_closedBall ..) hK,
        hfull.2 K (isCompact_closedBall ..) hK (min 1 (ε / 2)) (by positivity)]
        with n hd hdom herr z hz
      have hval := lt_min_iff.mp (herr z hz)
      have hnorm : ‖h.prefix 0 n z‖ ≤ L - 1 := by
        have ht := norm_add_le (h.prefix 0 n z - h.F z) (h.F z)
        rw [sub_add_cancel] at ht
        rw [dist_eq_norm] at hval
        dsimp [L]
        linarith [hM z hz, le_max_left M 0]
      have hw : weight (h.prefix 0 n z) ≤ L := by
        unfold weight
        apply (Real.sqrt_le_iff).2
        have hn := norm_nonneg (h.prefix 0 n z)
        refine ⟨hL.le, ?_⟩
        nlinarith [mul_nonneg (show 0 ≤ L - 1 - ‖h.prefix 0 n z‖ by linarith)
          (show 0 ≤ L - 1 + ‖h.prefix 0 n z‖ by linarith)]
      have hch : chordal (sphericalPrefix h (j.val n) n z) (DiskSpec.sphereFinite (h.prefix 0 n z)) <
          min (1 / (2 * L)) ((ε / 2) / (2 * L ^ 2)) := by
        rw [← sphericalPrefix_finite (hdom hz)]
        exact (le_csSup (chordal_image_bounded K _ _) (mem_image_of_mem _ hz)).trans_lt hd
      obtain ⟨w, hw', hwδ⟩ := chordal_close_to_bounded hL hw hch
      have hjdom := sphericalPrefix_mem (hw'.trans_ne (OnePoint.coe_ne_infty _))
      have hew := OnePoint.coe_injective ((sphericalPrefix_finite hjdom).symm.trans hw')
      refine ⟨hjdom, ?_⟩
      rw [hew]
      exact (dist_triangle w (h.prefix 0 n z) (h.F z)).trans_lt (by linarith [hval.2])
    exact hpoint.mono fun _ hn => ⟨fun z hz => (hn z hz).1, fun z hz => (hn z hz).2⟩
  refine ⟨fun C _ hC => (hclose 1 zero_lt_one).mono fun _ hn =>
    hC.trans (ball_subset_closedBall.trans hn.1), fun C _ hC ε hε =>
      (hclose ε hε).mono fun _ hn z hz => hn.2 z (ball_subset_closedBall (hC hz))⟩

private theorem separation_lower_bound (hh : HasRescaledPatchConvergence h)
    {a : ℂ} {r δ : ℝ} (hr : 0 < r) (hK : closedBall a r ⊆ h.kernel)
    (hδ : Tendsto (prefixSeparation h (closedBall a r)) (freeFilter u) (𝓝 δ))
    {j : RescaledLag h} {G : ℂ → ℂ} (hj : IsPositiveRescaledLag j)
    (hG : HasRescaledPrefixLimit j G) :
    δ ≤ sSup ((fun z => chordal (DiskSpec.sphereFinite (G z)) (DiskSpec.sphereFinite (h.F z))) '' closedBall a r) := by
  obtain ⟨j', hj', hjpos⟩ := hj
  obtain ⟨_, k, hk, hkc⟩ := hG
  have hik : j'.val =ᶠ[freeFilter u] k.val := Quotient.exact (hj'.trans hk.symm)
  let K := closedBall a r
  let L := sSup ((fun z => chordal (DiskSpec.sphereFinite (G z)) (DiskSpec.sphereFinite (h.F z))) '' K)
  have hne : K.Nonempty := ⟨a, mem_closedBall_self hr.le⟩
  by_contra! hlt
  change L < δ at hlt
  let ε := (δ - L) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
  have hf := hh.2.2
  have hle : ∀ᶠ n in freeFilter u, prefixSeparation h K n ≤ L + 2 * ε := by
    filter_upwards [hjpos, hik, k.property, hf.1 K (isCompact_closedBall ..) hK,
      hkc.1 K (isCompact_closedBall ..) hK, hf.2 K (isCompact_closedBall ..) hK ε hε,
      hkc.2 K (isCompact_closedBall ..) hK ε hε] with n hp he hk hfd hkd hfn hkn
    have hmin : prefixSeparation h K n ≤ prefixDiskDistance h K (k.val n) n :=
      csInf_le ((finite_Icc ..).image (fun j => prefixDiskDistance h K j n)).bddBelow
        (mem_image_of_mem _ ⟨by omega, hk⟩)
    refine hmin.trans (csSup_le (hne.image _) ?_)
    rintro _ ⟨z, hz, rfl⟩
    unfold prefixDistance
    rw [sphericalPrefix_finite (hkd hz), sphericalPrefix_finite (hfd hz)]
    have h₁ := chordal_triangle (DiskSpec.sphereFinite (h.prefix (k.val n) n z))
      (DiskSpec.sphereFinite (G z)) (DiskSpec.sphereFinite (h.prefix 0 n z))
    have h₂ := chordal_triangle (DiskSpec.sphereFinite (G z)) (DiskSpec.sphereFinite (h.F z))
      (DiskSpec.sphereFinite (h.prefix 0 n z))
    have h₃ := (chordal_le_complex_dist (h.prefix (k.val n) n z) (G z)).trans_lt (hkn z hz)
    have h₄ := (chordal_le_complex_dist (h.prefix 0 n z) (h.F z)).trans_lt (hfn z hz)
    rw [chordal_comm] at h₄
    have h₅ : chordal (DiskSpec.sphereFinite (G z)) (DiskSpec.sphereFinite (h.F z)) ≤ L :=
      le_csSup (chordal_image_bounded K _ _) (mem_image_of_mem _ hz)
    linarith
  have hb := le_of_tendsto hδ hle
  change δ ≤ L + 2 * ((δ - L) / 3) at hb
  linarith

/-- Positive chordal separation, conditional on the no-identity theorem. -/
theorem rescaledPrefixNonreturn_conditional :
    termNoidentity_type → rescaledPrefixNonreturn_type := by
  intro hno d f u h hh a r hr hK
  obtain ⟨H, hp⟩ := history_patch hh
  let K := closedBall a r
  have hne : K.Nonempty := ⟨a, mem_closedBall_self hr.le⟩
  choose j hj hm using minimizing_lag (h := h) K
  have hs : Icc (0 : ℝ) 1 ∈ u.val.map (prefixSeparation h K) := by
    change ∀ᶠ n in freeFilter u, prefixSeparation h K n ∈ Icc 0 1
    exact Eventually.of_forall fun n => hm n ▸ prefixDiskDistance_bounds hne (j n) n
  obtain ⟨δ, hδI, hδ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' _ hs
  change Tendsto (prefixSeparation h K) (freeFilter u) (𝓝 δ) at hδ
  refine ⟨δ, ?_, hδ, fun j G hj hG => separation_lower_bound hp hr hK hδ hj hG⟩
  by_contra! hbad
  have hzero : δ = 0 := le_antisymm hbad hδI.1
  have hz : Tendsto (fun n => prefixDiskDistance h K (j n) n) (freeFilter u) (𝓝 0) := by
    simpa only [hzero, hm] using hδ
  let k : RescaledLagSequence h := ⟨j, Eventually.of_forall fun n => (hj n).2⟩
  let i : RescaledLagSequence h := ⟨fun _ => 0, Eventually.of_forall fun _ => Nat.zero_le _⟩
  have hV : ball a r ⊆ h.kernel := ball_subset_closedBall.trans hK
  obtain ⟨b, hb, hb'⟩ := regular_points_in_open_patch hp H.2.2.2.2.2.2.2.1
    isOpen_ball ⟨a, mem_ball_self hr⟩ hV
  have hf := hp.2.2
  refine ordered_prefix_collision (i := i) (j := k) hno H hp isOpen_ball hb hb'.2 ?_
    (finite_limit_of_zero_separation hp hK hz) (Eventually.of_forall fun n => (hj n).1)
  exact ⟨fun C hC hsub => hf.1 C hC (hsub.trans hV),
    fun C hC hsub => hf.2 C hC (hsub.trans hV)⟩

end YeChenII

theorem _root_.«YeChenII».«rescaledPrefixLagUnique» : _root_.«YeChenII».«HiNonreturnSpec».«rescaledPrefixLagUnique_type» :=
  @_root_.«YeChenII».«rescaledPrefixLagUnique_conditional» (@_root_.«YeChenII».«termNoidentity»)
theorem _root_.«YeChenII».«rescaledPrefixNonreturn» : _root_.«YeChenII».«HiNonreturnSpec».«rescaledPrefixNonreturn_type» :=
  @_root_.«YeChenII».«rescaledPrefixNonreturn_conditional» (@_root_.«YeChenII».«termNoidentity»)
