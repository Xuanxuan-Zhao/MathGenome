import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftNormalization
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLogStep
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDepth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHalf
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.MetricSpace.Thickening
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L212
noncomputable section

open Filter Function Set D12Complex
open scoped ENNReal Function Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.Base (unitDisk UnivalentOn)
open Specs.YeChenExp.Geometry (PointedDiskCover hyperbolicBall planeCharts)
open Specs.YeChenExp.CDepthDef (depthNormalizedChart)
open Specs.YeChenExp.L212 (FirstEntryContinuation)
open Specs.YeChenExp.M162 (IsMarkedInverse)

open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private disk_distance_lt_real_iff from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem normalized_chart_ball {D : Set ℂ} {Ψ Φ : ℂ → ℂ} {z : ℂ}
    (hpair : BiholomorphicPair unitDisk D Ψ Φ) (hmark : Ψ 0 = z)
    (s : ℝ) (hs : 0 < s) (hs₁ : s < 1) :
    MapsTo Ψ (Metric.ball 0 s) (hyperbolicBall D z (ENNReal.ofReal (2 * Real.artanh s))) := by
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hD : Ψ '' unitDisk = D :=
    hpair.2.2.1.image_subset.antisymm fun w hw =>
      ⟨Φ w, hpair.2.2.2.1 hw, hpair.2.2.2.2.2 hw⟩
  have hpre : IsPreconnected D := by
    rw [← hD]
    exact (convex_ball (0 : ℂ) 1).isPreconnected.image Ψ
      (fun w hw => (hpair.1.2 w hw).continuousAt.continuousWithinAt)
  have hz : z ∈ D := hmark ▸ hpair.2.2.1 h0
  have hcover : PointedDiskCover planeCharts (connectedComponentIn D z) z Ψ := by
    rw [hpre.connectedComponentIn hz]
    exact ⟨plane_cover_of_pair hpair, hmark⟩
  intro w hw
  have hb : w ∈ hyperbolicBall unitDisk 0 (ENNReal.ofReal (2 * Real.artanh s)) := by
    change Specs.YeChenExp.Geometry.hyperbolicDistance unitDisk 0 w < _
    rw [disk_distance_lt_real_iff, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.tanh_artanh ⟨by linarith, hs₁⟩]
    simpa [Metric.mem_ball, dist_zero_right] using hw
  change Ψ w ∈ Specs.YeChenExp.Geometry.hyperbolicBall D z _
  rw [hyperbolicBall_image hpair.2.1.1 hcover]
  exact ⟨w, hb, rfl⟩

private theorem pullback_marked_inverse {param z x : ℂ} {k : ℕ} {D : Set ℂ}
    {Ψ Φ J : ℂ → ℂ} {s : ℝ}
    (hΨ : BiholomorphicPair unitDisk D Ψ Φ) (h0 : Ψ 0 = z)
    (hs : 0 < s) (hs₁ : s < 1)
    (hJ : IsMarkedInverse param k
      (hyperbolicBall D z (ENNReal.ofReal (2 * Real.artanh s))) z x J) :
    let L := J ∘ Ψ
    L 0 = x ∧ UnivalentOn (Metric.ball 0 s) L ∧
      EqOn ((Exp.f param)^[k] ∘ L) Ψ (Metric.ball 0 s) := by
  have hm := normalized_chart_ball hΨ h0 s hs hs₁
  have hsub : Metric.ball (0 : ℂ) s ⊆ unitDisk := Metric.ball_subset_ball hs₁.le
  dsimp only
  refine ⟨(congrArg J h0).trans hJ.1, ⟨⟨Metric.isOpen_ball, ?_⟩, ?_⟩, ?_⟩
  · intro w hw
    exact (hJ.2.1.1.2 _ (hm hw)).comp w (hΨ.1.2 w (hsub hw))
  · intro w hw v hv he
    have hh := hJ.2.1.2 (hm hw) (hm hv) he
    rw [← hΨ.2.2.2.2.1 (hsub hw), ← hΨ.2.2.2.2.1 (hsub hv), hh]
  · exact fun w hw => hJ.2.2 (hm hw)

private theorem lifts_on_exhausting_disks {ι : Type} {l : Ultrafilter ι}
    {param : ℂ} {D : ι → Set ℂ} {x z : ι → ℂ} {k cap : ι → ℕ}
    {φ ψ : ι → ℂ → ℂ} (hcap : Tendsto cap l.toFilter atTop)
    (hD : ∀ᶠ i in l.toFilter, BiholomorphicPair (D i) unitDisk (φ i) (ψ i) ∧ z i ∈ D i)
    (hcont : FirstEntryContinuation l param D x z k) :
    ∃ (s : ι → ℝ) (L : ι → ℂ → ℂ),
      Tendsto s l.toFilter (𝓝 1) ∧
      ∀ᶠ i in l.toFilter, 0 < s i ∧ s i < 1 ∧ L i 0 = x i ∧
        UnivalentOn (Metric.ball 0 (s i)) (L i) ∧
        EqOn ((Exp.f param)^[k i] ∘ L i) (depthNormalizedChart (φ i) (ψ i) (z i))
          (Metric.ball 0 (s i)) := by
  classical
  let t (n : ℕ) : ℝ := 1 - ((n : ℝ) + 2)⁻¹
  have htpos (n : ℕ) : 0 < t n := by
    dsimp [t]
    have h : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [(inv_lt_one₀ (by linarith : 0 < (n : ℝ) + 2)).mpr h]
  have htlt (n : ℕ) : t n < 1 := by dsimp [t]; linarith [inv_pos.mpr (by positivity : 0 < (n : ℝ) + 2)]
  let good (i : ι) (n : ℕ) : Prop := ∃ J, IsMarkedInverse param (k i)
    (hyperbolicBall (D i) (z i) (ENNReal.ofReal (2 * Real.artanh (t n)))) (z i) (x i) J
  have hg (n : ℕ) : ∀ᶠ i in l.toFilter, good i n := hcont (2 * Real.artanh (t n))
  let j (i : ι) := Nat.findGreatest (good i) (cap i)
  have hj : Tendsto j l.toFilter atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [hg n, (tendsto_atTop.mp hcap) n] with i hi hni
    exact le_of_not_gt fun hjn => Nat.findGreatest_is_greatest hjn hni hi
  have hgood : ∀ᶠ i in l.toFilter, good i (j i) :=
    (hg 0).mono fun i hi => Nat.findGreatest_spec (Nat.zero_le (cap i)) hi
  let J (i : ι) : ℂ → ℂ :=
    if h : good i (j i) then Classical.choose h else 0
  have ht : Tendsto t atTop (𝓝 1) := by
    have hp : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [t] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hp)
  refine ⟨t ∘ j, fun i => J i ∘ depthNormalizedChart (φ i) (ψ i) (z i), ht.comp hj, ?_⟩
  filter_upwards [hD, hgood] with i hi hgi
  obtain ⟨⟨Φ, hΨ⟩, hz, _⟩ := depth_normalizedChart_spec hi.1 hi.2
  have hJ : IsMarkedInverse param (k i)
      (hyperbolicBall (D i) (z i) (ENNReal.ofReal (2 * Real.artanh (t (j i)))))
      (z i) (x i) (J i) := by
    dsimp [J]
    rw [dite_eq_left hgi]
    exact Classical.choose_spec hgi
  exact ⟨htpos _, htlt _, pullback_marked_inverse hΨ hz (htpos _) (htlt _) hJ⟩

/-- Two lifts through the same mark agree on their common centered disk. -/
private theorem lifts_agree_on_overlap {F P L₁ L₂ : ℂ → ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hF : AnalyticAt ℂ F (L₁ 0))
    (hn : deriv F (L₁ 0) ≠ 0)
    (h₁ : HolomorphicOn (Metric.ball 0 r) L₁) (h₂ : HolomorphicOn (Metric.ball 0 s) L₂)
    (hmark : L₂ 0 = L₁ 0)
    (hleft : EqOn (F ∘ L₁) P (Metric.ball 0 r))
    (hright : EqOn (F ∘ L₂) P (Metric.ball 0 s)) :
    EqOn L₁ L₂ (Metric.ball 0 r ∩ Metric.ball 0 s) := by
  have hmem : (0 : ℂ) ∈ Metric.ball 0 r ∩ Metric.ball 0 s :=
    ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hs⟩
  have ha₁ : AnalyticOnNhd ℂ L₁ (Metric.ball 0 r ∩ Metric.ball 0 s) :=
    (DifferentiableOn.analyticOnNhd
      (fun w hw => (h₁.2 w hw).differentiableWithinAt) Metric.isOpen_ball).mono inter_subset_left
  have ha₂ : AnalyticOnNhd ℂ L₂ (Metric.ball 0 r ∩ Metric.ball 0 s) :=
    (DifferentiableOn.analyticOnNhd
      (fun w hw => (h₂.2 w hw).differentiableWithinAt) Metric.isOpen_ball).mono inter_subset_right
  apply ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂
    (((convex_ball (0 : ℂ) r).inter (convex_ball 0 s)).isPreconnected) hmem
  have hloc := hF.hasStrictDerivAt.eventually_left_inverse hn
  have hL₁ := (h₁.2 0 hmem.1).continuousAt.tendsto
  have hL₂ := (h₂.2 0 hmem.2).continuousAt.tendsto
  rw [hmark] at hL₂
  filter_upwards [hL₁.eventually hloc, hL₂.eventually hloc,
    (Metric.isOpen_ball.inter Metric.isOpen_ball).eventually_mem hmem] with v hv₁ hv₂ hv
  have he : F (L₁ v) = F (L₂ v) := (hleft hv.1).trans (hright hv.2).symm
  rw [he, hv₂] at hv₁
  exact hv₁.symm

/-- Univalence at the return time persists after composing a marked inverse lift. -/
private theorem extra_return_univalent {param : ℂ} {k T : ℕ} {O D : Set ℂ} {L Ψ : ℂ → ℂ}
    (hO : IsOpen O) (hL : HolomorphicOn O L) (hΨ : InjOn Ψ O)
    (hm : MapsTo Ψ O D) (hT : InjOn ((Exp.f param)^[T]) D)
    (he : EqOn ((Exp.f param)^[k] ∘ L) Ψ O) :
    UnivalentOn O ((Exp.f param)^[k + T] ∘ L) := by
  have hf : Differentiable ℂ (Exp.f param) := by
    unfold Exp.f
    fun_prop
  refine ⟨⟨hO, fun w hw => (hf.iterate (k + T) (L w)).comp w (hL.2 w hw)⟩, ?_⟩
  intro v hv w hw h
  rw [Nat.add_comm k T, Function.iterate_add] at h
  change ((Exp.f param)^[T]) (((Exp.f param)^[k]) (L v)) =
    ((Exp.f param)^[T]) (((Exp.f param)^[k]) (L w)) at h
  have hv' : ((Exp.f param)^[k]) (L v) = Ψ v := he hv
  have hw' : ((Exp.f param)^[k]) (L w) = Ψ w := he hw
  rw [hv', hw'] at h
  exact hΨ hv hw (hT (hm hv) (hm hw) h)

open Specs.YeChenExp.CAnnulusDef (IsAnnulusRiemannCoordinate)
open Specs.YeChenExp.CReturnDef (ReturnData returnHeight returnTime returnSliceCount)
open Specs.YeChenExp.LLiftData (FirstLiftEntryData LiftAnnulusData liftDisk)

private theorem returnTime_diverges {ι : Type} {l : Ultrafilter ι} {param : ℂ}
    {I : Set ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    (h : ReturnData l (Exp.f param) I chart p q a b) :
    Tendsto (fun i => returnTime (p i) (q i)) l.toFilter atTop := by
  obtain ⟨_, _, ho, hne, hord, ha, hb, hpq, hchart, hp, hq, _⟩ := h
  apply tendsto_atTop_mono (fun i => Nat.div_le_self _ _)
  exact returnSliceCount_tendsto l _ I chart p q a b ho hne hord ha hb hpq hchart hp hq

private theorem first_entry_disk_lifts {ι : Type} {l : Ultrafilter ι} {param : ℂ}
    {μ : ℂ → ℂ} {E : Set ℂ} {r : ι → ℝ} {I : Set ℝ} {chart : ι → ℂ → ℂ}
    {p q k : ι → ℕ} {a b α γ X σ c₀ : ℝ} {U V : Set ℂ}
    {c x z : ι → ℂ} {φ ψ : ι → ℂ → ℂ}
    (hsetup : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ) :
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    let T := fun i => returnTime (p i) (q i)
    FirstLiftEntryData l param μ E D r c₀ x z k →
    FirstEntryContinuation l param D x z k →
    (∀ᶠ i in l.toFilter, InjOn ((Exp.f param)^[T i]) (D i)) →
    ∃ (s : ι → ℝ) (L : ι → ℂ → ℂ),
      Tendsto s l.toFilter (𝓝 1) ∧
      ∀ᶠ i in l.toFilter, 0 < s i ∧ s i < 1 ∧ L i 0 = x i ∧
        UnivalentOn (Metric.ball 0 (s i)) (L i) ∧
        EqOn ((Exp.f param)^[k i] ∘ L i) (depthNormalizedChart (φ i) (ψ i) (z i))
          (Metric.ball 0 (s i)) ∧
        UnivalentOn (Metric.ball 0 (s i)) ((Exp.f param)^[k i + T i] ∘ L i) := by
  intro D T hentry hcont hTinj
  obtain ⟨_, _, _, hdata, _, _, _, _, _, _, _, _, hcoord⟩ := hsetup
  have hpair : ∀ᶠ i in l.toFilter, BiholomorphicPair (D i) unitDisk (φ i) (ψ i) ∧
      z i ∈ D i := by
    filter_upwards [hcoord, hentry.2.2] with i hi he
    exact ⟨hi.2.2.2.2.2.2.1.2.1, he.2.2.1⟩
  obtain ⟨s, L, hs, hlift⟩ :=
    lifts_on_exhausting_disks (cap := T) (returnTime_diverges hdata) hpair hcont
  refine ⟨s, L, hs, ?_⟩
  filter_upwards [hpair, hlift, hTinj] with i hi ⟨hspos, hslt, hmark, hu, he⟩ hT
  obtain ⟨⟨Φ, hΨ⟩, _, _⟩ := depth_normalizedChart_spec hi.1 hi.2
  have hsub : Metric.ball (0 : ℂ) (s i) ⊆ unitDisk := Metric.ball_subset_ball hslt.le
  refine ⟨hspos, hslt, hmark, hu, he, extra_return_univalent Metric.isOpen_ball hu.1 ?_
    (fun w hw => hΨ.2.2.1 (hsub hw)) hT he⟩
  intro v hv w hw heq
  have he' := congrArg Φ heq
  rwa [hΨ.2.2.2.2.1 (hsub hv), hΨ.2.2.2.2.1 (hsub hw)] at he'

open Specs.YeChenExp.Limits (CompactConvergesOn)

set_option maxHeartbeats 400000 in
/-- Uniform composition on compacta with eventual containment in the varying
domains of the outer maps. -/
private theorem compose_on_exhaustion {ι : Type} {l : Filter ι}
    {O : ι → Set ℂ} {D W : Set ℂ} {g C : ι → ℂ → ℂ} {Q c : ℂ → ℂ}
    (hD : IsOpen D) (hQ : ContinuousOn Q D) (hc : ContinuousOn c W) (hm : MapsTo c W D)
    (hg : CompactConvergesOn l O D g Q)
    (hC : ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ W → TendstoUniformlyOn C c l K)
    {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ W) :
    (∀ᶠ i in l, MapsTo (C i) K (O i)) ∧
      TendstoUniformlyOn (fun i => g i ∘ C i) (Q ∘ c) l K := by
  have hcK : IsCompact (c '' K) := hK.image_of_continuousOn (hc.mono hKW)
  have hcD : c '' K ⊆ D := image_subset_iff.mpr (hm.mono_left hKW)
  obtain ⟨η, hη, hηD⟩ := hcK.exists_cthickening_subset_open hD hcD
  let S := Metric.cthickening η (c '' K)
  have hS : IsCompact S := hcK.cthickening
  have hcS : c '' K ⊆ S := Metric.self_subset_cthickening _
  have hh : ∀ᶠ i in l, MapsTo (C i) K S := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hC hK hKW) η hη] with i hi w hw
    exact Metric.thickening_subset_cthickening η _
      (Metric.mem_thickening_iff.mpr ⟨c w, ⟨w, hw, rfl⟩, (dist_comm _ _).trans_lt (hi w hw)⟩)
  refine ⟨(hh.and (hg hS hηD).1).mono (fun _ hi w hw => hi.2 (hi.1 hw)), ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδQ⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous (hQ.mono hηD)) (ε / 2) (half_pos hε)
  filter_upwards [hh,
    Metric.tendstoUniformlyOn_iff.mp (hg hS hηD).2 (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (hC hK hKW) δ hδ] with i hi hgi hCi w hw
  have h₁ := hδQ _ (hcS ⟨w, hw, rfl⟩) _ (hi hw) (hCi w hw)
  have h₂ := hgi (C i w) (hi hw)
  exact (dist_triangle (Q (c w)) (Q (C i w)) (g i (C i w))).trans_lt
    (by linarith)

/-- Locally uniform composition on exhausting domains also controls first derivatives. -/
private theorem compose_derivatives_on_exhaustion {ι : Type} {l : Filter ι}
    {O : ι → Set ℂ} {D W : Set ℂ} {g C : ι → ℂ → ℂ} {Q c : ℂ → ℂ}
    (hD : IsOpen D) (hW : IsOpen W)
    (hQ : ContinuousOn Q D) (hc : ContinuousOn c W) (hm : MapsTo c W D)
    (hg : CompactConvergesOn l O D g Q)
    (hhol : ∀ᶠ i in l, HolomorphicOn (O i) (g i))
    (hC : ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ W →
      TendstoUniformlyOn C c l K ∧ ∀ᶠ i in l, ∀ w ∈ K, DifferentiableAt ℂ (C i) w)
    {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ W) :
    TendstoUniformlyOn (fun i => deriv (g i ∘ C i)) (deriv (Q ∘ c)) l K := by
  have hcomp {J : Set ℂ} (hJ : IsCompact J) (hJW : J ⊆ W) :=
    compose_on_exhaustion hD hQ hc hm hg (fun _ h₁ h₂ => (hC h₁ h₂).1) hJ hJW
  obtain ⟨η, hη, hηW⟩ := hK.exists_cthickening_subset_open hW hKW
  let S := Metric.cthickening η K
  have hS : IsCompact S := hK.cthickening
  have ho : IsOpen (interior S) := isOpen_interior
  have hsub : interior S ⊆ W := interior_subset.trans hηW
  have hloc : TendstoLocallyUniformlyOn (fun i => g i ∘ C i) (Q ∘ c) l (interior S) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).2 fun J hJ hJ' =>
      (hcomp hJ' (hJ.trans hsub)).2
  have hdiff : ∀ᶠ i in l, DifferentiableOn ℂ (g i ∘ C i) (interior S) := by
    filter_upwards [hhol, (hcomp hS hηW).1, (hC hS hηW).2] with i hi hmi hci w hw
    exact ((hi.2 _ (hmi (interior_subset hw))).comp w (hci w (interior_subset hw))).differentiableWithinAt
  have hKS : K ⊆ interior S :=
    (Metric.self_subset_thickening hη K).trans (interior_maximal (Metric.thickening_subset_cthickening η K)
      Metric.isOpen_thickening)
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp (hloc.deriv hdiff ho) K hKS hK

open Specs.YeChenExp.CAnnulusDef
open Specs.YeChenExp.CReturnDef (returnStrip returnMap returnMapDomain)
open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open private projectedReturnData eventual_rect_transitions projected_annulus_agrees
  transitions_for_rect annulusNestingOn_congr_sections annulusPhi_half_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
open private sliceInterpolation from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private slice_in_fixed_rectangle annulusPhi_eq_of_sliceMaps from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFluxTotal

/-- The fixed return representatives in the lift setup give the same sections
as the representatives on the exhausting rectangle. -/
private theorem lift_sections_agree {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {I : Set ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ : ℝ} {U V : Set ℂ}
    {R : ι → Set ℂ} (hData : ReturnData l f I chart p q a b)
    (hIcc : IsAnnulusInterval I α γ)
    (hR : ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip I →
      ∀ᶠ i in l.toFilter, K ⊆ interior (R i))
    (hInj : ∀ᶠ i in l.toFilter, ∀ u ≤ returnTime (p i) (q i),
      InjOn ((f^[u]) ∘ chart i) (R i))
    (hP : TendstoUniformlyOn (fun i => returnMap f (chart i) U (p i))
      (fun Z => Z + (a : ℂ) * Complex.I) l.toFilter (Complex.ofReal '' Icc α γ))
    (hQ : TendstoUniformlyOn (fun i => annulusBackwardReturn f (chart i) U V (q i))
      (fun Z => Z + (b : ℂ) * Complex.I) l.toFilter (Complex.ofReal '' Icc α γ))
    (hBranch : ∀ᶠ i in l.toFilter,
      Complex.ofReal '' Icc α γ ⊆ returnMapDomain f (chart i) U (p i) ∧
      Complex.ofReal '' Icc α γ ⊆
        returnMap f (chart i) U (q i) '' (V ∩ returnMapDomain f (chart i) U (q i))) :
    ∀ᶠ i in l.toFilter, EqOn
      (annulusPhi f (chart i) U V (p i) (q i) a b)
      (annulusPhi f (chart i) (R i) (R i) (p i) (q i) a b) (Icc α γ) := by
  obtain ⟨_, _, ho, _, hord, ha, hb, hpos, _, _, _, _⟩ := hData
  obtain ⟨S, hS, hSI, ε, hε, haxis, hclose⟩ :=
    slice_in_fixed_rectangle (a := a) (b := b) hIcc ho hord
  filter_upwards [hR S hS hSI, hInj, hpos, hBranch,
    Metric.tendstoUniformlyOn_iff.mp hP ε hε, Metric.tendstoUniformlyOn_iff.mp hQ ε hε]
    with i hSi hi hpq hB hp hq X hX
  have hX' : (X : ℂ) ∈ Complex.ofReal '' Icc α γ := ⟨X, hX, rfl⟩
  let P := returnMap f (chart i) U (p i) X
  let Q := annulusBackwardReturn f (chart i) U V (q i) X
  have hPa : a ∈ Icc 0 (max 0 (max a b)) := ⟨ha.le, (le_max_left ..).trans (le_max_right ..)⟩
  have hQb : b ∈ Icc 0 (max 0 (max a b)) := ⟨hb.le, (le_max_right a b).trans (le_max_right ..)⟩
  have hPR : P ∈ R i := interior_subset (hSi (hclose X a P hX hPa (by
    simpa only [dist_eq_norm, P] using (dist_comm _ _).trans_lt (hp X hX'))))
  have hQR : Q ∈ R i := interior_subset (hSi (hclose X b Q hX hQb (by
    simpa only [dist_eq_norm, Q] using (dist_comm _ _).trans_lt (hq X hX'))))
  obtain ⟨heP, heQ, _, _⟩ := transitions_for_rect
    (by simpa using hi 0 (Nat.zero_le _))
    (hi (q i) (Nat.le_add_left _ _))
    (interior_subset (hSi (haxis X hX))) hPR hQR
    (returnMap_spec (hB.1 hX')).2 (annulusBackwardReturn_spec (hB.2 hX')).2
  apply annulusPhi_eq_of_sliceMaps
  intro j hj v hv
  have he : annulusTransition f (chart i) U V (p i) (q i) (j : ℤ) X =
      annulusTransition f (chart i) (R i) (R i) (p i) (q i) (j : ℤ) X := by
    simp only [annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusTransition]
    split
    · exact heP.symm
    · exact heQ.symm
  change annulusIterateChart f (chart i) (p i) (q i) (j : ℤ)
      (annulusSliceCoordinate f (chart i) U V (p i) (q i) a b (j : ℤ) X v) =
    annulusIterateChart f (chart i) (p i) (q i) (j : ℤ)
      (annulusSliceCoordinate f (chart i) (R i) (R i) (p i) (q i) a b (j : ℤ) X v)
  rw [sliceInterpolation, sliceInterpolation, he]

private theorem lift_disk_return_injective {ι : Type} {l : Ultrafilter ι} {param : ℂ}
    {μ : ℂ → ℂ} {r : ι → ℝ} {I : Set ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ}
    {a b α γ X σ : ℝ} {U V : Set ℂ} {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ}
    (hsetup : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ) :
    ∀ᶠ i in l.toFilter, InjOn ((Exp.f param)^[returnTime (p i) (q i)])
      (liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X) := by
  obtain ⟨_, _, _, hData, hIcc, _, hX, _, _, _, hP, hQ, hbase⟩ := hsetup
  let f := Exp.f param
  obtain ⟨R, ρ, hρ, hR, hcont, hproj⟩ := projectedReturnData hData
  obtain ⟨U', V', τ, _, hnest, _⟩ := annulus hproj hIcc
  have hstd := lift_sections_agree hData hIcc hR (hcont.mono fun _ hi => hi.2)
    hP hQ (hbase.mono fun _ hi => ⟨hi.2.1, hi.2.2.1⟩)
  have hT := eventual_rect_transitions hData hIcc hR (hcont.mono fun _ hi => hi.2)
    1 zero_lt_one
  have hn := hnest 1 zero_lt_one
  filter_upwards [hstd, hT, hn, hcont, hData.2.2.2.2.2.2.2.1] with i hstd hTi hni hci hpq
  have hzero := hni 0 (by simp)
  have hsection := projected_annulus_agrees hpq.1 hpq.2 hData.2.2.2.2.2.1 hData.2.2.2.2.2.2.1
    (hρ i).1 (hρ i).2.1 (hρ i).2.2.1 (hρ i).2.2.2 hci.2 hData.1.continuous
    hci.1 (by simpa only [Function.iterate_zero, id_eq] using hzero.1.continuous)
    (fun y hy j => ⟨(hTi y hy j).1, (hTi y hy j).2.1, (hTi y hy j).2.2.1⟩)
  specialize hsection X hX
  have he := hsection.trans (hstd hX).symm
  change InjOn (f^[returnTime (p i) (q i)])
    (annulusInnerDisk (annulusPhi f (chart i) U V (p i) (q i) a b) X)
  dsimp [f, annulusInnerDisk, Specs.YeChenExp.CAnnulusDef.annulusInnerDisk,
    Specs.YeChenExp.CAnnulusDef.annulusCrossSection]
  rw [← he]
  exact ((hni _ (by simp)).2.2.1 X hX).1.injOn.mono subset_closure

open MeasureTheory
open Specs.YeChenExp.Base (planeArea)
open Specs.YeChenExp.Field (InvariantCoefficient LocallyL1ConvergesOn pullback)
open private component_nonconstant pullback_eqOn_of_eqOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

private theorem holomorphic_expIterate (param : ℂ) (m : ℕ) :
    Differentiable ℂ ((Exp.f param)^[m]) := by
  apply Differentiable.iterate
  unfold Exp.f
  fun_prop

private theorem deriv_expIterate_ne_zero {param : ℂ} (hparam : param ≠ 0) (m : ℕ) (w : ℂ) :
    deriv ((Exp.f param)^[m]) w ≠ 0 := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    have hf : Differentiable ℂ (Exp.f param) := by
      unfold Exp.f
      fun_prop
    rw [Function.iterate_succ', deriv_comp w (hf _) (holomorphic_expIterate param m w)]
    apply mul_ne_zero _ (ih _)
    unfold Exp.f
    rw [deriv_const_mul _ (Complex.differentiable_exp _), Complex.deriv_exp]
    exact mul_ne_zero hparam (Complex.exp_ne_zero _)

private theorem marked_lift_pullbacks_ae {param : ℂ} (hparam : param ≠ 0)
    {μ : ℂ → ℂ} (hμ : InvariantCoefficient (Exp.f param) μ) {k : ℕ}
    {O : Set ℂ} {L Ψ : ℂ → ℂ} (hL : UnivalentOn O L)
    (he : EqOn ((Exp.f param)^[k] ∘ L) Ψ O) :
    pullback L μ =ᵐ[planeArea.restrict O] pullback Ψ μ := by
  have hf : HolomorphicOn univ (Exp.f param) :=
    ⟨isOpen_univ, fun w _ => by simpa using holomorphic_expIterate param 1 w⟩
  change pullback (Exp.f param) μ =ᵐ[planeArea] μ at hμ
  have hInv : pullback ((Exp.f param)^[k]) μ =ᵐ[planeArea] μ := by
    simpa only [Measure.restrict_univ] using invariant_pullback_iterate univ (Exp.f param) μ hf
      (component_nonconstant isOpen_univ fun w _ => by
        simpa using deriv_expIterate_ne_zero hparam 1 w)
      (mapsTo_univ _ _) (by simpa only [Measure.restrict_univ] using hμ) k
  have hLderiv : ∀ w ∈ O, deriv L w ≠ 0 := by
    intro w hw
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hL.1.1.mem_nhds hw)
    exact UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero (Metric.ball w r) L
      ⟨⟨w, Metric.mem_ball_self hr⟩, Metric.isOpen_ball, (convex_ball w r).isPreconnected⟩
      ⟨Metric.isOpen_ball, fun v hv => hL.1.2 v (hsub hv)⟩ (hL.2.mono hsub) w (Metric.mem_ball_self hr)
  have htransport := pullback_congr_ae O univ L (pullback ((Exp.f param)^[k]) μ) μ hL.1
    (component_nonconstant hL.1.1 hLderiv) MeasurableSet.univ.nullMeasurableSet
    (mapsTo_univ _ _) (by simpa only [Measure.restrict_univ] using hInv)
  refine htransport.symm.trans ?_
  apply (ae_restrict_iff' hL.1.1.measurableSet).mpr
  exact Eventually.of_forall fun w hw =>
    (pullback_comp O univ L _ μ hL.1 ⟨isOpen_univ, fun v _ => holomorphic_expIterate param k v⟩
      (mapsTo_univ _ _) hw).symm.trans (pullback_eqOn_of_eqOn hL.1.1 he hw)

/-- Transfer local L¹ convergence from the source lifts to the normalized disk
charts using invariance of the field and the marked inverse equation. -/
private theorem marked_lift_field_limit {ι : Type} {l : Filter ι}
    {param : ℂ} (hparam : param ≠ 0) {μ ν : ℂ → ℂ}
    (hμ : InvariantCoefficient (Exp.f param) μ)
    {k : ι → ℕ} {O : ι → Set ℂ} {L Ψ : ι → ℂ → ℂ}
    (hL : ∀ᶠ i in l, UnivalentOn (O i) (L i) ∧
      EqOn ((Exp.f param)^[k i] ∘ L i) (Ψ i) (O i))
    (hlim : LocallyL1ConvergesOn l O unitDisk (fun i => pullback (L i) μ) ν) :
    LocallyL1ConvergesOn l (fun _ => unitDisk) unitDisk (fun i => pullback (Ψ i) μ) ν := by
  intro K hK hKD
  obtain ⟨hν, he, hc⟩ := hlim hK hKD
  have hEq : ∀ᶠ i in l, IntegrableOn (pullback (L i) μ) K planeArea ∧
      pullback (L i) μ =ᵐ[planeArea.restrict K] pullback (Ψ i) μ := by
    filter_upwards [hL, he] with i hi hKi
    exact ⟨hKi.2, (marked_lift_pullbacks_ae hparam hμ hi.1 hi.2).filter_mono
      (ae_mono (Measure.restrict_mono hKi.1 le_rfl))⟩
  refine ⟨hν, hEq.mono (fun _ hi => ⟨hKD, hi.1.congr hi.2⟩), ?_⟩
  exact hc.congr' (hEq.mono fun _ hi =>
    integral_congr_ae (hi.2.mono fun w hw => congrArg (fun v => ‖v - ν w‖) hw))

open Specs.YeChenExp.CDepthDef (DepthReturnParameters DepthRotationAt)
open private section_sides period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

private theorem lift_nesting_sign_eq {H α γ σ τ : ℝ} {Φ Ψ : ℝ → AddCircle H → ℂ}
    (hH : 0 < H) (hαγ : α < γ)
    (hΦ : IsAnnulusInwardSign α γ (annulusInnerDisk Φ) σ)
    (hΨ : AnnulusNestingOn Ψ id α γ τ) (he : EqOn Φ Ψ (Icc α γ)) :
    σ = τ := by
  have hα : α ∈ Icc α γ := left_mem_Icc.mpr hαγ.le
  have hγ : γ ∈ Icc α γ := right_mem_Icc.mpr hαγ.le
  have hinner {y : ℝ} (hy : y ∈ Icc α γ) :
      annulusInnerDisk Φ y = annulusInnerDisk Ψ y := by
    simp only [annulusInnerDisk, Specs.YeChenExp.CAnnulusDef.annulusInnerDisk,
      Specs.YeChenExp.CAnnulusDef.annulusCrossSection]
    rw [he hy]
  have hσ : IsAnnulusInwardSign α γ (annulusInnerDisk Ψ) σ := by
    refine ⟨hΦ.1, fun y hy t ht hyt => ?_⟩
    rw [← hinner hy, ← hinner ht]
    exact hΦ.2 y hy t ht hyt
  have hτ := (hΨ.2.2.2 α hα γ hγ hαγ.le).1
  obtain ⟨j, hj⟩ := hΨ.2.1 α hα
  obtain ⟨_, _, hSide⟩ := section_sides hH (by simpa only [id_eq] using hj)
  have hcontr (h₁ : closure (annulusInnerDisk Ψ γ) ⊆ annulusInnerDisk Ψ α)
      (h₂ : closure (annulusInnerDisk Ψ α) ⊆ annulusInnerDisk Ψ γ) : False := by
    have hcl := isClosed_of_closure_subset ((h₂.trans subset_closure).trans h₁)
    have heq := IsClopen.eq_univ ⟨hcl, hSide.open_inside⟩ hSide.connected_inside.nonempty
    have hfront := hSide.frontier_inside
    change frontier (annulusInnerDisk Ψ α) = j.trace at hfront
    rw [heq, frontier_univ] at hfront
    exact (show j.trace.Nonempty from ⟨j.curve 0, mem_range_self _⟩).ne_empty hfront.symm
  rcases hσ.1 with h₁ | h₁ <;> rcases hτ.1 with h₂ | h₂
  · exact h₁.trans h₂.symm
  · exact (hcontr (hσ.2 α hα γ hγ (by rw [h₁]; linarith)) (hτ.2 γ hγ α hα (by rw [h₂]; linarith))).elim
  · exact (hcontr (hτ.2 α hα γ hγ (by rw [h₂]; linarith)) (hσ.2 γ hγ α hα (by rw [h₁]; linarith))).elim
  · exact h₁.trans h₂.symm

private theorem lift_ray_subset {I : Set ℝ} {σ X : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hI : I.OrdConnected) (hX : X ∈ I)
    (hInward : Specs.YeChenExp.LLiftData.LiftInwardUnbounded I σ) :
    ∀ t : ℝ, 0 ≤ t → X + σ * t ∈ I := by
  intro t ht
  obtain ⟨Y, hY, hY'⟩ := hInward (σ * X + t)
  rcases hσ with rfl | rfl
  · exact hI.out hX hY ⟨by linarith, by linarith⟩
  · exact hI.out hY hX ⟨by linarith, by linarith⟩

/-- Apply the depth estimates to the disk and coordinate already fixed by the
lift setup. The annulus chosen by the depth theorem has the same sections on
the original interval, so its inward sign and periodic center agree there. -/
private theorem lift_fixed_disk_rotations {ι : Type} {l : Ultrafilter ι} {param : ℂ}
    {μ : ℂ → ℂ} {r : ι → ℝ} {I : Set ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ}
    {a b α γ X σ : ℝ} {U V : Set ℂ} {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ}
    (hsetup : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ) :
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    let H := fun i => returnHeight (p i) (q i) a b
    let f := Exp.f param
    Tendsto H l.toFilter atTop ∧
    ∀ b₀ > (0 : ℝ),
      (∀ᶠ i in l.toFilter, ∀ y, ENNReal.ofReal b₀ ≤ Specs.YeChenExp.CDepthDef.depth (D i) (φ i) (H i) y →
        (f^[p i]) y ∈ D i ∧ (f^[q i]) y ∈ D i) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ y,
        ENNReal.ofReal b₀ ≤ Specs.YeChenExp.CDepthDef.depth (D i) (φ i) (H i) y →
        H i * ‖φ i ((f^[p i]) y) - Specs.YeChenExp.CRotation.returnRotation (H i) σ a * φ i y‖ ≤ ε ∧
        H i * ‖φ i ((f^[q i]) y) - Specs.YeChenExp.CRotation.returnRotation (H i) σ (-b) * φ i y‖ ≤ ε := by
  intro D H f
  obtain ⟨_, _, _, hData, hIcc, hαγ, hX, hInward, _, _, hP, hQ, hbase⟩ := hsetup
  have ⟨_, _, _, _, hOrd, ha, hb, hpq, _, _, _, _⟩ := hData
  obtain ⟨R, ρ, hρ, hR, hcont, hproj⟩ := projectedReturnData hData
  obtain ⟨U', V', τ, c', hτ, hnest, hcenter, hdepth⟩ := annulusDepthRotations hproj (hIcc.2 hX)
  let Φ i := annulusPhi f (chart i) U V (p i) (q i) a b
  let Φ' i := annulusPhi f (chart i ∘ ρ i) (U' i) (V' i) (p i) (q i) a b
  let D' i := annulusInnerDisk (Φ' i) X
  have hn := hnest α γ hIcc
  have hstd := lift_sections_agree hData hIcc hR (hcont.mono fun _ hi => hi.2)
    hP hQ (hbase.mono fun _ hi => ⟨hi.2.1, hi.2.2.1⟩)
  have hT := eventual_rect_transitions hData hIcc hR (hcont.mono fun _ hi => hi.2)
    1 zero_lt_one
  have hEq : ∀ᶠ i in l.toFilter, EqOn (Φ i) (Φ' i) (Icc α γ) := by
    filter_upwards [hstd, hT, hn, hcont, hpq] with i hstd hTi hni hci hpi
    have hsection := projected_annulus_agrees hpi.1 hpi.2 ha hb
      (hρ i).1 (hρ i).2.1 (hρ i).2.2.1 (hρ i).2.2.2 hci.2 hData.1.continuous
      hci.1 (by simpa only [id_eq] using hni.1.continuous)
      (fun y hy j => ⟨(hTi y hy j).1, (hTi y hy j).2.1, (hTi y hy j).2.2.1⟩)
    exact fun y hy => (hstd hy).trans (hsection y hy).symm
  have hτeq : σ = τ := by
    have hev : ∀ᶠ _ in l.toFilter, σ = τ := by
      filter_upwards [hEq, hn, hbase, hpq] with i he hn' hi hpi
      exact lift_nesting_sign_eq (period_positive hpi.1 hpi.2 ha hb)
        hαγ hi.2.2.2.2.1 hn' he
    exact hev.exists.choose_spec
  have hray : ∀ t : ℝ, 0 ≤ t → X + τ * t ∈ I :=
    lift_ray_subset hτ hOrd (hIcc.2 hX) (hτeq ▸ hInward)
  obtain ⟨hH, _, _, hrot⟩ := hdepth hray
  have hDs : ∀ᶠ i in l.toFilter, D i = D' i := hEq.mono fun i he => by
    change annulusInnerDisk (Φ i) X = annulusInnerDisk (Φ' i) X
    simp only [annulusInnerDisk, Specs.YeChenExp.CAnnulusDef.annulusInnerDisk,
      Specs.YeChenExp.CAnnulusDef.annulusCrossSection]
    rw [he hX]
  have hpair : ∀ᶠ i in l.toFilter, BiholomorphicPair unitDisk (D' i) (ψ i) (φ i) ∧
      φ i (c' i) = 0 := by
    filter_upwards [hDs, hbase, hcenter X (hIcc.2 hX) (by simp)] with i hi hb hc
    have hz : IsAnnulusRiemannCoordinate (D i) (c i) (φ i) (ψ i) := hb.2.2.2.2.2.2.1
    have hfix : (f^[p i]) (c' i) = c' i := hc.2.1
    have hc' : c' i ∈ D i := hi ▸ hc.1
    have he := hb.2.2.2.2.2.2.2.2 (c' i) hc' hfix
    rw [← hi, he]
    exact ⟨⟨hz.2.1.2.1, hz.2.1.1, hz.2.1.2.2.2.1, hz.2.1.2.2.1,
      hz.2.1.2.2.2.2.2, hz.2.1.2.2.2.2.1⟩, hz.2.2⟩
  obtain ⟨_, _, hbound⟩ := hrot ψ φ hpair
  refine ⟨hH, fun b₀ hb₀ => ?_⟩
  obtain ⟨hmap, herr⟩ := hbound b₀ hb₀
  refine ⟨?_, fun ε hε => ?_⟩
  · filter_upwards [hDs, hmap] with i hi hm
    rw [hi]
    exact hm
  · filter_upwards [hDs, herr ε hε] with i hi hm
    rw [hi, hτeq]
    exact hm

open Specs.YeChenExp.M131 (ChartPullbackData UniformDiskError PullbackLimit
  chartScale chartPhase normalizedChart limitCoefficient)
open Specs.YeChenExp.Field (LineFieldOn meanNormError)
open Specs.YeChenExp.LLiftData (LiftLebesgueSet)
open Specs.YeChenExp.Base (disk)

private theorem disk_compact_eventually_subset {ι : Type} {l : Filter ι} {s : ι → ℝ}
    (hs : Tendsto s l (𝓝 1)) {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ unitDisk) :
    ∀ᶠ i in l, K ⊆ Metric.ball 0 (s i) := by
  rcases K.eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨w, hw, hwmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hwlt : ‖w‖ < 1 := by
    have hwD : w ∈ Metric.ball (0 : ℂ) 1 := hKD hw
    simpa [Metric.mem_ball, dist_zero_right] using hwD
  filter_upwards [hs.eventually (Ioi_mem_nhds hwlt)] with i hi v hv
  have hlt : ‖v‖ < s i := (hwmax hv).trans_lt hi
  simpa [Metric.mem_ball, dist_zero_right] using hlt

private theorem lift_uniform_disk_error {μ : ℂ → ℂ} {E S : Set ℂ} {x : ℕ → ℂ}
    (hμ : LineFieldOn S μ) (hE : LiftLebesgueSet μ E) (hx : ∀ n, x n ∈ E) :
    UniformDiskError μ x := by
  obtain ⟨hμmeas, A, _, _, _, hmod⟩ := hμ
  have hmod' : ∀ᵐ z ∂planeArea, ‖μ z‖ ≤ 1 := by
    classical
    filter_upwards [hmod] with z hz
    by_cases hzA : z ∈ A <;> simp [hz, hzA]
  intro ε hε
  obtain ⟨δ, hδ, hδE⟩ := hE.2.2 ε hε
  refine ⟨δ, hδ, fun n t ht htδ => ?_⟩
  have hint : IntegrableOn (fun z => μ z - μ (x n)) (disk (x n) t) planeArea := by
    have : IsFiniteMeasure (planeArea.restrict (disk (x n) t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hmeas := hμmeas.aestronglyMeasurable.mono_measure
      (Measure.restrict_le_self (s := disk (x n) t))
    apply Integrable.of_bound (hmeas.sub aestronglyMeasurable_const) 2
    filter_upwards [ae_restrict_of_ae (s := disk (x n) t) hmod'] with z hz
    exact (norm_sub_le _ _).trans (by rw [(hE.2.1 _ (hx n)).1]; linarith)
  have hterr : meanNormError μ (x n) t < ε :=
    (le_abs_self _).trans_lt (hδE t ⟨ht, htδ⟩ _ (hx n))
  change (∫ z in disk (x n) t, ‖μ z - μ (x n)‖ ∂planeArea) / (Real.pi * t ^ 2) < ε at hterr
  rw [← ofReal_integral_norm_eq_lintegral_enorm hint]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < Real.pi * t ^ 2 * ε)).2
    (by simpa [mul_comm] using (div_lt_iff₀ (by positivity : 0 < Real.pi * t ^ 2)).mp hterr)

private theorem lift_chart_pullback_data {l : Filter ℕ} {param : ℂ} {μ : ℂ → ℂ}
    {s : ℕ → ℝ} {L : ℕ → ℂ → ℂ} {m : ℕ → ℕ} {E : Set ℂ}
    (hstanding : Specs.YeChenExp.Standing.Standing_value param μ)
    (hE : LiftLebesgueSet μ E) (hmarks : ∀ n, L n 0 ∈ E)
    (hs : Tendsto s l (𝓝 1)) (hm : Tendsto m l atTop)
    (hL : ∀ᶠ n in l, UnivalentOn (Metric.ball 0 (s n)) (L n) ∧
      UnivalentOn (Metric.ball 0 (s n)) ((Exp.f param)^[m n] ∘ L n)) :
    ChartPullbackData l param (fun n => Metric.ball 0 (s n)) unitDisk
      L (fun _ => 0) 0 m μ := by
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hV : IsDomain unitDisk := ⟨⟨0, h0⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩
  obtain ⟨R, hR⟩ := hE.1.exists_norm_le
  refine ⟨hstanding.1, hV, h0, fun K hK hKD => disk_compact_eventually_subset hs hK hKD,
    hL.mono (fun _ hn => hn.1), tendsto_const_nhds, ?_, ?_, ?_, hstanding.2.2.2.1.1,
    fun n => (hE.2.1 _ (hmarks n)).1,
    lift_uniform_disk_error hstanding.2.2.2.1 hE hmarks⟩
  · rw [hstanding.2.1]
    exact Eventually.of_forall fun _ => mem_univ _
  · exact ⟨R, Eventually.of_forall fun n => hR _ (hmarks n)⟩
  · let W := Metric.ball (0 : ℂ) (1 / 2)
    have hW : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ unitDisk :=
      Metric.closedBall_subset_ball (by norm_num)
    refine ⟨W, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num), Or.inr ⟨hm, ?_⟩⟩
    filter_upwards [disk_compact_eventually_subset hs (isCompact_closedBall _ _) hW, hL] with n hn hi
    have hsub : W ⊆ Metric.ball (0 : ℂ) (s n) := Metric.ball_subset_closedBall.trans hn
    exact ⟨⟨Metric.isOpen_ball, fun w hw => hi.2.1.2 w (hsub hw)⟩, hi.2.2.mono hsub⟩

open Specs.YeChenExp.CDepthDef (DepthDiskFamily DepthFieldLimit DepthRotations depth
  depthCayley depthHalfPlane depthDelta depthRadius markedDepth)
open Specs.YeChenExp.CLogStep (logarithmicCayley)
open Specs.YeChenExp.LLiftNormalization (LiftNormalization LiftDepthLimit)
open private isOpen_depthHalfPlane delta_tendsto eventual_radius from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLogStep

private theorem log_cayley_denom_ne_zero {φ : ℂ → ℂ} {z V : ℂ}
    (hρ : 0 < depthRadius φ z) (hρ₁ : depthRadius φ z < 1) (hV : V ∈ depthHalfPlane) :
    1 - (depthRadius φ z : ℂ) * Complex.exp (-(depthDelta φ z : ℂ) * V) ≠ 0 := by
  have hδ : 0 < depthDelta φ z := neg_pos.mpr (Real.log_neg hρ hρ₁)
  have hv : 0 < V.re := hV
  have he : ‖Complex.exp (-(depthDelta φ z : ℂ) * V)‖ < 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) hv
  apply sub_ne_zero.mpr
  intro h
  have hh := congrArg norm h
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at hh
  linarith [mul_lt_mul_of_pos_left he hρ]

private theorem log_cayley_one {φ : ℂ → ℂ} {z : ℂ} (hρ : 0 < depthRadius φ z) :
    logarithmicCayley φ z 1 = 0 := by
  have he : Complex.exp (-(depthDelta φ z : ℂ) * 1) = (depthRadius φ z : ℂ) := by
    rw [mul_one]
    change Complex.exp (-((-Real.log (depthRadius φ z) : ℝ) : ℂ)) = _
    rw [Complex.ofReal_neg, neg_neg, ← Complex.ofReal_exp, Real.exp_log hρ]
  change ((depthRadius φ z : ℂ) - Complex.exp (-(depthDelta φ z : ℂ) * 1)) / _ = 0
  rw [he, sub_self, zero_div]

private theorem log_cayley_diff {φ : ℂ → ℂ} {z V : ℂ}
    (hρ : 0 < depthRadius φ z) (hρ₁ : depthRadius φ z < 1) (hV : V ∈ depthHalfPlane) :
    DifferentiableAt ℂ (logarithmicCayley φ z) V := by
  unfold Specs.YeChenExp.CLogStep.logarithmicCayley
  dsimp only
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (log_cayley_denom_ne_zero hρ hρ₁ hV)

private theorem disk_pullback_angular {Q : ℂ → ℂ} {ω : ℂ}
    (hQ : UnivalentOn unitDisk Q) (hω : ‖ω‖ = 1) :
    Specs.YeChenExp.CDepthDef.DepthAngularField (limitCoefficient Q ω) := by
  refine ⟨∅, empty_subset _, (by simp [isDiscrete_iff_nhdsWithin]), ?_, by simp⟩
  intro w hw
  have hwD : w ∈ unitDisk := hw.1
  have hder : deriv Q w ≠ 0 := by
    apply UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero unitDisk Q
      ⟨⟨w, hwD⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩ hQ.1 hQ.2 w hwD
  have hA : AnalyticOnNhd ℂ Q unitDisk :=
    DifferentiableOn.analyticOnNhd (fun x hx => (hQ.1.2 x hx).differentiableWithinAt)
      hQ.1.1
  have hc := (hA.deriv w hwD).continuousAt
  refine ⟨(continuousAt_const.mul ((Complex.continuous_conj.continuousAt.comp hc).div hc hder)).continuousWithinAt, ?_⟩
  change ‖ω * (starRingEnd ℂ (deriv Q w) / deriv Q w)‖ = 1
  rw [norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hder), hω, one_mul]

private structure LiftLimits {ι : Type} (l : Ultrafilter ι) (μ : ℂ → ℂ)
    (φ ψ : ι → ℂ → ℂ) (x z : ι → ℂ) (s : ι → ℝ) (L : ι → ℂ → ℂ)
    (Q : ℂ → ℂ) (ω A B : ℂ) : Prop where
  univalent : UnivalentOn unitDisk Q
  value_at_zero : Q 0 = 0
  deriv_at_zero : deriv Q 0 = 1
  unit_phase : ‖ω‖ = 1
  lift_deriv : Tendsto (fun i => deriv (L i) 0) l.toFilter (𝓝 0)
  phase : Tendsto (fun i => μ (x i) * (starRingEnd ℂ (deriv (L i) 0) / deriv (L i) 0))
    l.toFilter (𝓝 ω)
  maps : CompactConvergesOn l.toFilter (fun i => Metric.ball 0 (s i)) unitDisk
    (fun i w => (L i w - x i) / deriv (L i) 0) Q
  field : LocallyL1ConvergesOn l.toFilter (fun _ => unitDisk) unitDisk
    (fun i => pullback (depthNormalizedChart (φ i) (ψ i) (z i)) μ) (limitCoefficient Q ω)
  radius : Tendsto (fun i => depthRadius (φ i) (z i)) l.toFilter (𝓝 1)
  delta : Tendsto (fun i => depthDelta (φ i) (z i)) l.toFilter (𝓝 0)
  cayley_mark : ∀ᶠ i in l.toFilter,
    0 < depthRadius (φ i) (z i) ∧ logarithmicCayley (φ i) (z i) 1 = 0
  slope_ne_zero : A ≠ 0
  affine : EqOn (Q ∘ depthCayley) (fun V => A * V + B) depthHalfPlane
  half_plane : ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
    let O i := Metric.ball (0 : ℂ) (s i)
    let C i := logarithmicCayley (φ i) (z i)
    let g i w := (L i w - x i) / deriv (L i) 0
    (∀ᶠ i in l.toFilter, MapsTo (C i) K (O i)) ∧
    TendstoUniformlyOn (fun i => g i ∘ C i) (Q ∘ depthCayley) l.toFilter K ∧
    TendstoUniformlyOn (fun i => deriv (g i ∘ C i)) (deriv (Q ∘ depthCayley)) l.toFilter K

/-- Once the marked unit-disk fields converge, apply the half-plane limit
and transfer the resulting affine normalization through the exhaustion. -/
private theorem finish_sequential_lift_normalization {l : Ultrafilter ℕ}
    {param : ℂ} {μ : ℂ → ℂ} {D : ℕ → Set ℂ} {φ ψ : ℕ → ℂ → ℂ}
    {H s : ℕ → ℝ} {x z : ℕ → ℂ} {k T p q : ℕ → ℕ} {σ : ℤ} {a b : ℕ → ℝ}
    {L : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {ω : ℂ} {κ : ℝ≥0∞}
    (hparam : param ≠ 0) (hμ : InvariantCoefficient (Exp.f param) μ)
    (hD : DepthDiskFamily l.toFilter D φ ψ H) (hz : ∀ n, z n ∈ D n)
    (hκ : 0 < κ) (hdepth : Tendsto (markedDepth D φ H z) l.toFilter (𝓝 κ))
    (hrot : (κ ≠ ∞ ∧ DepthRotations l.toFilter D φ H (Exp.f param) σ p q a b ∧
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ Tendsto a l.toFilter (𝓝 A) ∧ Tendsto b l.toFilter (𝓝 B) ∧ Irrational (A / B)) ∨
      (κ = ∞ ∧ DepthReturnParameters l.toFilter (Exp.f param) σ p a ∧
        ∃ b₀ > 0, DepthRotationAt l.toFilter D φ H (Exp.f param) σ p a b₀))
    (hL : ∀ᶠ n in l.toFilter, 0 < s n ∧ s n < 1 ∧ L n 0 = x n ∧
      UnivalentOn (Metric.ball 0 (s n)) (L n) ∧
      EqOn ((Exp.f param)^[k n] ∘ L n) (depthNormalizedChart (φ n) (ψ n) (z n)) (Metric.ball 0 (s n)) ∧
      UnivalentOn (Metric.ball 0 (s n)) ((Exp.f param)^[k n + T n] ∘ L n))
    (hzero : Tendsto (chartScale L (fun _ => 0)) l.toFilter (𝓝 0))
    (hphase : Tendsto (chartPhase L (fun _ => 0) μ) l.toFilter (𝓝 ω))
    (hQ : CompactConvergesOn l.toFilter (fun n => Metric.ball 0 (s n)) unitDisk
      (normalizedChart L (fun _ => 0)) Q)
    (hQfield : PullbackLimit l.toFilter (fun n => Metric.ball 0 (s n)) unitDisk L 0 μ Q ω) :
    ∃ A B, LiftLimits l μ φ ψ x z s L Q ω A B := by
  have hfields := marked_lift_field_limit hparam hμ
    (hL.mono fun _ hn => ⟨hn.2.2.2.1, hn.2.2.2.2.1⟩) hQfield.2.2.2.2
  have hν : DepthFieldLimit l.toFilter (fun n => depthNormalizedChart (φ n) (ψ n) (z n))
      μ (limitCoefficient Q ω) := ⟨hfields, disk_pullback_angular hQfield.1 hQfield.2.2.2.1⟩
  obtain ⟨hρ, _, _, _, haff⟩ := half_plane_limit l.toFilter D φ ψ H z (Exp.f param) σ p q a b μ
    (limitCoefficient Q ω) κ hD hz hκ hdepth hrot hμ hν
  obtain ⟨A, B, hA⟩ := haff Q ω hQfield.1 hQfield.2.2.2.1 (fun _ _ => rfl)
  have hcPair := depth_cayley_spec
  have hAn : A ≠ 0 := by
    intro he
    have hm₁ : (1 : ℂ) ∈ depthHalfPlane := by change 0 < (1 : ℂ).re; norm_num
    have hm₂ : (2 : ℂ) ∈ depthHalfPlane := by change 0 < (2 : ℂ).re; norm_num
    have heq : Q (depthCayley 1) = Q (depthCayley 2) := by
      calc
        _ = A * 1 + B := hA hm₁
        _ = A * 2 + B := by simp [he]
        _ = _ := (hA hm₂).symm
    have hh := hQfield.1.2 (hcPair.2.2.1 hm₁) (hcPair.2.2.1 hm₂) heq
    exact (by norm_num : (1 : ℂ) ≠ 2) (hcPair.2.2.2.2.1.injOn hm₁ hm₂ hh)
  have hrad := eventual_radius hD (Eventually.of_forall hz) hρ
  obtain ⟨_, hlog⟩ := logarithmic_normalization hD (Eventually.of_forall hz) hρ
  have hphase' : Tendsto (fun n => μ (x n) * (starRingEnd ℂ (deriv (L n) 0) / deriv (L n) 0))
      l.toFilter (𝓝 ω) := hphase.congr' (hL.mono fun n hn => by
        change μ (L n 0) * _ = μ (x n) * _
        rw [hn.2.2.1])
  let g n w := (L n w - x n) / deriv (L n) 0
  have hg : CompactConvergesOn l.toFilter (fun n => Metric.ball 0 (s n)) unitDisk g Q := by
    intro K hK hKD
    refine ⟨(hQ hK hKD).1, (hQ hK hKD).2.congr ?_⟩
    exact hL.mono fun n hn w _ => by
      change (L n w - L n 0) / _ = (L n w - x n) / _
      rw [hn.2.2.1]
  have hghol : ∀ᶠ n in l.toFilter, HolomorphicOn (Metric.ball 0 (s n)) (g n) :=
    hL.mono fun n hn => ⟨Metric.isOpen_ball, fun w hw =>
      ((hn.2.2.2.1.1.2 w hw).sub_const _).div_const _⟩
  have hC {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ depthHalfPlane) :
      TendstoUniformlyOn (fun n => logarithmicCayley (φ n) (z n)) depthCayley l.toFilter K ∧
      ∀ᶠ n in l.toFilter, ∀ V ∈ K, DifferentiableAt ℂ (logarithmicCayley (φ n) (z n)) V :=
    ⟨(hlog hK hKH).1, hrad.mono fun _ hh V hV => log_cayley_diff hh.1 hh.2 (hKH hV)⟩
  refine ⟨A, B, hQfield.1, hQfield.2.1, hQfield.2.2.1,
    hQfield.2.2.2.1, hzero, hphase', hg, hfields, hρ, delta_tendsto hρ,
    hrad.mono (fun _ hh => ⟨hh.1, log_cayley_one hh.1⟩), hAn, hA, ?_⟩
  intro K hK hKH
  have hQcont : ContinuousOn Q unitDisk := fun w hw =>
    (hQfield.1.1.2 w hw).continuousAt.continuousWithinAt
  have hccont : ContinuousOn depthCayley depthHalfPlane := fun w hw =>
    (hcPair.1.2 w hw).continuousAt.continuousWithinAt
  obtain ⟨hmap, hconv⟩ := compose_on_exhaustion Metric.isOpen_ball hQcont hccont
    hcPair.2.2.1 hg (fun _ h₁ h₂ => (hC h₁ h₂).1) hK hKH
  exact ⟨hmap, hconv, compose_derivatives_on_exhaustion Metric.isOpen_ball
    isOpen_depthHalfPlane hQcont hccont hcPair.2.2.1 hg hghol (@hC) hK hKH⟩

private theorem exists_sequence_in_frequent_set {ι : Type} {l : Filter ι} {F : Filter ι}
    [F.IsCountablyGenerated] (hlF : l ≤ F) {P : ι → Prop} (hP : ∃ᶠ i in l, P i) :
    ∃ v : ℕ → ι, Tendsto v atTop F ∧ ∀ n, P (v n) := by
  obtain ⟨S, hS, hBasis⟩ := F.exists_antitone_seq
  have hmem (n : ℕ) : S n ∈ F := hBasis.mpr ⟨n, Subset.rfl⟩
  choose v hv using fun n => (hP.and_eventually (hlF (hmem n))).exists
  refine ⟨v, ?_, fun n => (hv n).1⟩
  intro U hU
  obtain ⟨n, hn⟩ := hBasis.mp hU
  exact (eventually_ge_atTop n).mono fun m hm => hn (hS hm (hv m).2)

private theorem eventual_of_free_sequences {ι : Type} {l : Filter ι} {F : Filter ι}
    [F.IsCountablyGenerated] (hlF : l ≤ F) {G P : ι → Prop} (hG : ∀ᶠ i in l, G i)
    (U : Specs.YeChenExp.Limits.FreeUltrafilter)
    (h : ∀ v : ℕ → ι, Tendsto v atTop F → (∀ n, G (v n)) →
      ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U, P (v n)) : ∀ᶠ i in l, P i := by
  by_contra hn
  obtain ⟨v, hv, hvG⟩ := exists_sequence_in_frequent_set hlF ((not_eventually.mp hn).and_eventually hG)
  let : (Specs.YeChenExp.Limits.freeFilter U).NeBot := U.1.neBot
  obtain ⟨n, hn⟩ := (h v hv (fun n => (hvG n).2)).exists
  exact (hvG n).1 hn

private theorem marked_normalized_limit_eq {P Q : ℂ → ℂ} {A B A' B' : ℂ}
    (hP : UnivalentOn unitDisk P) (hQ : UnivalentOn unitDisk Q)
    (hP0 : P 0 = 0) (hQ0 : Q 0 = 0) (hP1 : deriv P 0 = 1) (hQ1 : deriv Q 0 = 1)
    (hAP : EqOn (P ∘ depthCayley) (fun V => A * V + B) depthHalfPlane)
    (hAQ : EqOn (Q ∘ depthCayley) (fun V => A' * V + B') depthHalfPlane) :
    A = A' ∧ B = B' ∧ EqOn P Q unitDisk := by
  have h1 : (1 : ℂ) ∈ depthHalfPlane := by change 0 < (1 : ℂ).re; norm_num
  have hC0 : depthCayley 1 = 0 := by simp [Specs.YeChenExp.CDepthDef.depthCayley]
  have hC := depth_cayley_spec
  have hder (R : ℂ → ℂ) (hR : UnivalentOn unitDisk R) (hR1 : deriv R 0 = 1) :
      deriv (R ∘ depthCayley) 1 = deriv depthCayley 1 := by
    rw [deriv_comp (1 : ℂ) (hR.1.2 _ (hC.2.2.1 h1)) (hC.1.2 _ h1)]
    change deriv R (depthCayley 1) * deriv depthCayley 1 = _
    rw [hC0, hR1, one_mul]
  have hcoeff (a b : ℂ) : deriv (fun V : ℂ => a * V + b) 1 = a := by
    simp
  have hA : A = A' := calc
    A = deriv (P ∘ depthCayley) 1 := (hAP.deriv isOpen_depthHalfPlane h1).trans (hcoeff A B) |>.symm
    _ = deriv (Q ∘ depthCayley) 1 := (hder P hP hP1).trans (hder Q hQ hQ1).symm
    _ = A' := (hAQ.deriv isOpen_depthHalfPlane h1).trans (hcoeff A' B')
  have hp := hAP h1
  have hq := hAQ h1
  simp only [comp_apply, hC0, hP0, hQ0, mul_one] at hp hq
  have hB : B = B' := add_left_cancel (a := A) (hp.symm.trans (hA.symm ▸ hq))
  refine ⟨hA, hB, fun w hw => ?_⟩
  obtain ⟨V, hV, rfl⟩ : w ∈ depthCayley '' depthHalfPlane :=
    ⟨_, hC.2.2.2.1 hw, hC.2.2.2.2.2 hw⟩
  change (P ∘ depthCayley) V = (Q ∘ depthCayley) V
  exact (hAP hV).trans (by simpa only [hA, hB] using (hAQ hV).symm)

private theorem liftLimits_replace {ι : Type} {l : Ultrafilter ι} {μ : ℂ → ℂ}
    {φ ψ : ι → ℂ → ℂ} {x z : ι → ℂ} {s : ι → ℝ} {L : ι → ℂ → ℂ}
    {P Q : ℂ → ℂ} {ω A B : ℂ}
    (h : LiftLimits l μ φ ψ x z s L P ω A B)
    (hQ : UnivalentOn unitDisk Q) (hQ0 : Q 0 = 0) (hQ1 : deriv Q 0 = 1)
    (he : EqOn P Q unitDisk) :
    LiftLimits l μ φ ψ x z s L Q ω A B := by
  obtain ⟨_, _, _, hω, hzero, hphase, hconv, hfield, hρ, hδ, hm, hn, haff, hhalf⟩ := h
  have hc : EqOn (P ∘ depthCayley) (Q ∘ depthCayley) depthHalfPlane :=
    fun V hV => he (depth_cayley_spec.2.2.1 hV)
  refine ⟨hQ, hQ0, hQ1, hω, hzero, hphase, ?_, ?_, hρ, hδ, hm, hn,
    fun V hV => (hc hV).symm.trans (haff hV), ?_⟩
  · intro K hK hKD
    obtain ⟨hK', hconv'⟩ := hconv hK hKD
    exact ⟨hK', hconv'.congr_right (he.mono hKD)⟩
  · intro K hK hKD
    obtain ⟨hint, hint', hlim⟩ := hfield hK hKD
    have hd := he.deriv (Metric.isOpen_ball : IsOpen unitDisk)
    have he' : limitCoefficient P ω =ᵐ[planeArea.restrict K] limitCoefficient Q ω :=
      (ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun w hw => by
        simp only [limitCoefficient, hd (hKD hw)])
    exact ⟨hint.congr he', hint', hlim.congr fun i =>
      integral_congr_ae (he'.mono fun w hw => congrArg (fun v => ‖_ - v‖) hw)⟩
  · intro K hK hKH
    obtain ⟨hh, hg, hd⟩ := hhalf hK hKH
    exact ⟨hh, hg.congr_right (hc.mono hKH),
      hd.congr_right ((hc.deriv isOpen_depthHalfPlane).mono hKH)⟩

open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter)
open Specs.YeChenExp.CRotation (returnRotation)
open Specs.YeChenExp.CPuzzleDef (PuzzleBoundary)
open Specs.YeChenExp.LLiftData (ParabolicLiftSetup AffineLiftSetup)
open Specs.YeChenExp.L212 (parabolic_first_entry_continuation_type affine_first_entry_continuation_type)
open Specs.YeChenExp.LLiftNormalization
  (parabolic_lift_normalization_type affine_lift_normalization_type)

set_option maxHeartbeats 1200000 in
private theorem normalize_first_entry_lift {ι : Type} {l : Ultrafilter ι} {param : ℂ}
    {μ : ℂ → ℂ} {E : Set ℂ} {r : ι → ℝ} {I : Set ℝ} {chart : ι → ℂ → ℂ}
    {p q k : ι → ℕ} {a b α γ X σ c₀ : ℝ} {U V : Set ℂ}
    {c x z : ι → ℂ} {φ ψ : ι → ℂ → ℂ} {κ : ℝ≥0∞}
    (haSetup : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ) :
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    let H := fun i => returnHeight (p i) (q i) a b
    FirstLiftEntryData l param μ E D r c₀ x z k →
    FirstEntryContinuation l param D x z k →
    LiftDepthLimit l D φ H z a b κ →
    LiftNormalization l param μ φ ψ x z k (fun i => returnTime (p i) (q i)) := by
  intro D H hEntry hCont hDepth
  let T i := returnTime (p i) (q i)
  let f := Exp.f param
  obtain ⟨s, L, hs, hL⟩ :=
    first_entry_disk_lifts haSetup hEntry hCont (lift_disk_return_injective haSetup)
  obtain ⟨hH, hRot⟩ := lift_fixed_disk_rotations haSetup
  have ⟨hStanding, _, _, hReturn, _, _, _, _, _, _, _, _, hAnn⟩ := haSetup
  have ⟨hf, _, _, _, _, ha, hb, hpq, _, _, _, _⟩ := hReturn
  have hT := returnTime_diverges hReturn
  have ⟨hκ, hkLim, hIrr⟩ := hDepth
  have hsign : σ = 1 ∨ σ = -1 :=
    (hAnn.mono fun _ h => h.2.2.2.2.1.1).exists.choose_spec
  obtain ⟨τ, hτ, hτcast⟩ : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ (τ : ℝ) = σ := by
    rcases hsign with he | he
    · exact ⟨1, Or.inl rfl, by simpa using he.symm⟩
    · exact ⟨-1, Or.inr rfl, by simpa using he.symm⟩
  let G i := BiholomorphicPair (D i) unitDisk (φ i) (ψ i) ∧
    0 < H i ∧ z i ∈ D i ∧ x i ∈ E ∧ 0 < p i ∧ 0 < q i ∧
    (0 < s i ∧ s i < 1 ∧ L i 0 = x i ∧
      UnivalentOn (Metric.ball 0 (s i)) (L i) ∧
      EqOn (f^[k i] ∘ L i) (depthNormalizedChart (φ i) (ψ i) (z i)) (Metric.ball 0 (s i)) ∧
      UnivalentOn (Metric.ball 0 (s i)) (f^[k i + T i] ∘ L i))
  have hG : ∀ᶠ i in l.toFilter, G i := by
    filter_upwards [hAnn, hEntry.2.2, hpq, hL] with i hi he ht hli
    exact ⟨hi.2.2.2.2.2.2.1.2.1, period_positive ht.1 ht.2 ha hb,
      he.2.2.1, he.1, ht.1, ht.2, hli⟩
  let phase i := μ (x i) * (starRingEnd ℂ (deriv (L i) 0) / deriv (L i) 0)
  have hPhaseUnit : ∀ᶠ i in l.toFilter, phase i ∈ Metric.sphere (0 : ℂ) 1 := by
    filter_upwards [hG] with i hi
    have hl := hi.2.2.2.2.2.2
    have hd : deriv (L i) 0 ≠ 0 := by
      have hm : (0 : ℂ) ∈ Metric.ball 0 (s i) := Metric.mem_ball_self hl.1
      exact UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero _ _
        ⟨⟨0, hm⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩
        hl.2.2.2.1.1 hl.2.2.2.1.2 _ hm
    rw [mem_sphere_zero_iff_norm]
    change ‖μ (x i) * (starRingEnd ℂ (deriv (L i) 0) / deriv (L i) 0)‖ = 1
    rw [norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hd),
      (hEntry.1.2.1 _ hi.2.2.2.1).1, one_mul]
  obtain ⟨ω, _, hPhase⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds'
    (l.map phase) hPhaseUnit
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hePos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  let R n := {i | ∀ y, ENNReal.ofReal (e n) ≤ depth (D i) (φ i) (H i) y →
    (f^[p i]) y ∈ D i ∧ (f^[q i]) y ∈ D i ∧
    H i * ‖φ i ((f^[p i]) y) - returnRotation (H i) σ a * φ i y‖ ≤ e n ∧
    H i * ‖φ i ((f^[q i]) y) - returnRotation (H i) σ (-b) * φ i y‖ ≤ e n}
  have hR (n : ℕ) : R n ∈ l.toFilter := by
    obtain ⟨hm, he⟩ := hRot (e n) (hePos n)
    filter_upwards [hm, he (e n) (hePos n)] with i him hie y hy
    exact ⟨(him y hy).1, (him y hy).2, hie y hy⟩
  let d i := depth (D i) (φ i) (H i) (z i)
  -- This coarser filter records only the countably many input convergence tests.
  let F := comap s (𝓝 1) ⊓ comap H atTop ⊓ comap T atTop ⊓ comap d (𝓝 κ) ⊓
    comap phase (𝓝 ω) ⊓ (⨅ n : ℕ, 𝓟 (R n))
  have hF : l.toFilter ≤ F := by
    exact le_inf (le_inf (le_inf (le_inf (le_inf
      (tendsto_iff_comap.mp hs) (tendsto_iff_comap.mp hH)) (tendsto_iff_comap.mp hT))
      (tendsto_iff_comap.mp hkLim)) (tendsto_iff_comap.mp hPhase))
      (le_iInf fun n => le_principal_iff.mpr (hR n))
  let : F.IsCountablyGenerated := by dsimp [F]; infer_instance
  let W : FreeUltrafilter := ⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩
  let : (freeFilter W).NeBot := W.1.neBot
  have hSeq (v : ℕ → ι) (hv : Tendsto v atTop F) (hvG : ∀ n, G (v n)) :
      ∃ Q A B, LiftLimits W.1 μ (φ ∘ v) (ψ ∘ v) (x ∘ v) (z ∘ v) (s ∘ v) (L ∘ v) Q ω A B := by
    have hv' : Tendsto v (freeFilter W) F := hv.mono_left W.2
    have hs' : Tendsto (s ∘ v) (freeFilter W) (𝓝 1) :=
      (tendsto_iff_comap.mpr (show F ≤ comap s (𝓝 1) from
        inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
          (inf_le_left.trans inf_le_left))))).comp hv'
    have hH' : Tendsto (H ∘ v) (freeFilter W) atTop :=
      (tendsto_iff_comap.mpr (show F ≤ comap H atTop from
        inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
          (inf_le_left.trans inf_le_right))))).comp hv'
    have hT' : Tendsto (T ∘ v) (freeFilter W) atTop :=
      (tendsto_iff_comap.mpr (show F ≤ comap T atTop from
        inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))).comp hv'
    have hd' : Tendsto (d ∘ v) (freeFilter W) (𝓝 κ) :=
      (tendsto_iff_comap.mpr (show F ≤ comap d (𝓝 κ) from
        inf_le_left.trans (inf_le_left.trans inf_le_right))).comp hv'
    have hphase' : Tendsto (phase ∘ v) (freeFilter W) (𝓝 ω) :=
      (tendsto_iff_comap.mpr (show F ≤ comap phase (𝓝 ω) from
        inf_le_left.trans inf_le_right)).comp hv'
    have hrv (n : ℕ) : ∀ᶠ m in freeFilter W, v m ∈ R n :=
      hv'.eventually (le_principal_iff.mp (inf_le_right.trans (iInf_le _ n) : F ≤ 𝓟 (R n)))
    have hp' : DepthReturnParameters (freeFilter W) f τ (p ∘ v) (fun _ => a) :=
      ⟨hf, hτ, Eventually.of_forall fun n => ⟨(hvG n).2.2.2.2.1, ha⟩,
        a, ha, tendsto_const_nhds⟩
    have hq' : DepthReturnParameters (freeFilter W) f τ (q ∘ v) (fun _ => b) :=
      ⟨hf, hτ, Eventually.of_forall fun n => ⟨(hvG n).2.2.2.2.2.1, hb⟩,
        b, hb, tendsto_const_nhds⟩
    have hRot' : DepthRotations (freeFilter W) (D ∘ v) (φ ∘ v) (H ∘ v)
        f τ (p ∘ v) (q ∘ v) (fun _ => a) (fun _ => b) := by
      refine ⟨hp', hq', fun t ht => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
        exact (hrv n).mono fun m hm y hy => (hm y ((ENNReal.ofReal_le_ofReal hn.le).trans hy)).1
      · intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht hε)
        refine (hrv n).mono fun m hm y hy => ?_
        have h := (hm y ((ENNReal.ofReal_le_ofReal (hn.le.trans (min_le_left _ _))).trans hy)).2.2.1
        have he := h.trans (hn.le.trans (min_le_right _ _))
        simpa only [comp_apply, hτcast, returnRotation, neg_mul] using he
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
        exact (hrv n).mono fun m hm y hy => (hm y ((ENNReal.ofReal_le_ofReal hn.le).trans hy)).2.1
      · intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht hε)
        refine (hrv n).mono fun m hm y hy => ?_
        have h := (hm y ((ENNReal.ofReal_le_ofReal (hn.le.trans (min_le_left _ _))).trans hy)).2.2.2
        have he := h.trans (hn.le.trans (min_le_right _ _))
        simpa only [comp_apply, hτcast, returnRotation, neg_mul] using he
    have hvL (n : ℕ) := (hvG n).2.2.2.2.2.2
    have hm : Tendsto (fun n => k (v n) + T (v n)) (freeFilter W) atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_left _ _) hT'
    have hdata := lift_chart_pullback_data (L := L ∘ v) (s := s ∘ v) hStanding hEntry.1
      (fun n => by change L (v n) 0 ∈ E; rw [(hvL n).2.2.1]; exact (hvG n).2.2.2.1)
      hs' hm (Eventually.of_forall fun n => ⟨(hvL n).2.2.2.1, (hvL n).2.2.2.2.2⟩)
    obtain ⟨Q, ω', hQ, hω', hQfield⟩ :=
      lebesgue_chart_pullback_ultralimit W param _ unitDisk (L ∘ v) _ 0 _ μ hdata
    have hPhaseChart : Tendsto (chartPhase (L ∘ v) (fun _ => 0) μ) (freeFilter W) (𝓝 ω) :=
      hphase'.congr fun n => by
        change μ (x (v n)) * _ = μ (L (v n) 0) * _
        rw [(hvL n).2.2.1]
        rfl
    have hωeq := tendsto_nhds_unique hω' hPhaseChart
    subst ω'
    have hzero := (lebesgue_chart_pullback (freeFilter W) param _ unitDisk
      (L ∘ v) _ 0 _ μ hdata).1
    have hD : DepthDiskFamily (freeFilter W) (D ∘ v) (φ ∘ v) (ψ ∘ v) (H ∘ v) :=
      ⟨fun n => (hvG n).1, fun n => (hvG n).2.1, hH'⟩
    obtain ⟨A, B, hFin⟩ := finish_sequential_lift_normalization hStanding.1 hStanding.2.2.2.2
      (p := p ∘ v) (q := q ∘ v) (a := fun _ => a) (b := fun _ => b) (σ := τ)
      hD (fun n => (hvG n).2.2.1) hκ hd' (by
        by_cases h : κ = ∞
        · exact Or.inr ⟨h, hp', 1, zero_lt_one, (hRot'.2.2 1 zero_lt_one).1⟩
        · exact Or.inl ⟨h, hRot', a, b, ha, hb, tendsto_const_nhds, tendsto_const_nhds, hIrr h⟩)
      (Eventually.of_forall hvL) hzero hPhaseChart hQ hQfield
    exact ⟨Q, A, B, hFin⟩
  obtain ⟨v₀, hv₀, hv₀G⟩ := exists_sequence_in_frequent_set hF hG.frequently
  obtain ⟨Q, A, B, hBase⟩ := hSeq v₀ hv₀ hv₀G
  have ⟨hQ, hQ0, hQ1, hω, _, _, _, hField, _, _, _, hA, hAff, _⟩ := hBase
  have hAll (v : ℕ → ι) (hv : Tendsto v atTop F) (hvG : ∀ n, G (v n)) :
      LiftLimits W.1 μ (φ ∘ v) (ψ ∘ v) (x ∘ v) (z ∘ v) (s ∘ v) (L ∘ v) Q ω A B := by
    obtain ⟨P, A', B', hp⟩ := hSeq v hv hvG
    have ⟨hP, hP0, hP1, _, _, _, _, _, _, _, _, _, hAff', _⟩ := hp
    obtain ⟨rfl, rfl, he⟩ := marked_normalized_limit_eq hP hQ hP0 hQ0 hP1 hQ1 hAff' hAff
    exact liftLimits_replace hp hQ hQ0 hQ1 he
  -- Test each desired eventual assertion on sequences chosen from its failure set.
  have ev {P : ι → Prop}
      (h : ∀ v : ℕ → ι, Tendsto v atTop F → (∀ n, G (v n)) →
        ∀ᶠ n in freeFilter W, P (v n)) : ∀ᶠ i in l.toFilter, P i :=
    eventual_of_free_sequences hF hG W h
  have tn {Y : Type} [TopologicalSpace Y] {u : ι → Y} {y : Y}
      (h : ∀ v : ℕ → ι, Tendsto v atTop F → (∀ n, G (v n)) →
        Tendsto (u ∘ v) (freeFilter W) (𝓝 y)) : Tendsto u l.toFilter (𝓝 y) :=
    fun S hS => ev fun v hv hvG => h v hv hvG hS
  have tu {u : ι → ℂ → ℂ} {u₀ : ℂ → ℂ} {K : Set ℂ}
      (h : ∀ v : ℕ → ι, Tendsto v atTop F → (∀ n, G (v n)) →
        TendstoUniformlyOn (u ∘ v) u₀ (freeFilter W) K) :
      TendstoUniformlyOn u u₀ l.toFilter K :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      ev fun v hv hvG => Metric.tendstoUniformlyOn_iff.mp (h v hv hvG) ε hε
  refine ⟨s, L, Q, ω, A, B, hL, hs, ?_, hQ, hQ0, hQ1, hω, hPhase, ?_,
    ?_, ?_, ?_, ?_, hA, hAff, ?_⟩
  · exact tn fun v hv hvG => (hAll v hv hvG).lift_deriv
  · intro K hK hKD
    refine ⟨disk_compact_eventually_subset hs hK hKD, tu ?_⟩
    exact fun v hv hvG => ((hAll v hv hvG).maps hK hKD).2
  · intro K hK hKD
    refine ⟨(hField hK hKD).1, ev ?_, tn ?_⟩
    · exact fun v hv hvG => ((hAll v hv hvG).field hK hKD).2.1
    · exact fun v hv hvG => ((hAll v hv hvG).field hK hKD).2.2
  · exact tn fun v hv hvG => (hAll v hv hvG).radius
  · exact tn fun v hv hvG => (hAll v hv hvG).delta
  · exact ev fun v hv hvG => (hAll v hv hvG).cayley_mark
  · intro K hK hKH
    have hhalf (v : ℕ → ι) (hv : Tendsto v atTop F) (hvG : ∀ n, G (v n)) :=
      (hAll v hv hvG).half_plane hK hKH
    exact ⟨ev (fun v hv hvG => (hhalf v hv hvG).1),
      tu (fun v hv hvG => (hhalf v hv hvG).2.1),
      tu (fun v hv hvG => (hhalf v hv hvG).2.2)⟩

theorem parabolic_lift_normalization_conditional
    (h : parabolic_first_entry_continuation_type) : parabolic_lift_normalization_type := by
  intro ι l param μ Γ E r chart p q d k mark P Pinv a b α γ X c₀ U V c x z φ ψ κ
    hSetup hΓ D hEntry hDepth
  exact normalize_first_entry_lift hSetup.1 hEntry (h hSetup hΓ hEntry) hDepth

theorem affine_lift_normalization_conditional
    (h : affine_first_entry_continuation_type) : affine_lift_normalization_type := by
  intro ι l param μ Γ E r chart p q k ζ ξ Z₀ s a b α γ X σ c₀ U V c x z φ ψ κ
    hSetup hΓ D hEntry hDepth
  exact normalize_first_entry_lift hSetup.1 hEntry (h hSetup hΓ hEntry) hDepth

end YeChenExp

theorem _root_.«YeChenExp».«affine_lift_normalization» : _root_.«Specs».«YeChenExp».«LLiftNormalization».«affine_lift_normalization_type» :=
  @_root_.«YeChenExp».«affine_lift_normalization_conditional» (@_root_.«YeChenExp».«affine_first_entry_continuation»)
theorem _root_.«YeChenExp».«parabolic_lift_normalization» : _root_.«Specs».«YeChenExp».«LLiftNormalization».«parabolic_lift_normalization_type» :=
  @_root_.«YeChenExp».«parabolic_lift_normalization_conditional» (@_root_.«YeChenExp».«parabolic_first_entry_continuation»)
