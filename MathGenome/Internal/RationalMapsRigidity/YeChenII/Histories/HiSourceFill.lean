import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSourceFill
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRescaled
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPolygon
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnFill
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

open Filter Set Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

local notation "S" => DiskSpec.S
local notation "A" => DiskSpec.A
local notation "UnitPhase" => DiskSpec.UnitPhase
local notation "sphereFinite" => DiskSpec.sphereFinite
local notation "sphereInfty" => DiskSpec.sphereInfty
local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "sphericalDiam" => DiskSpec.sphericalDiam
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "fill" => FillSpec.fill
local notation "RescaledHistory" => HiRescaledSpec.RescaledHistory
open HiSourceFillSpec HiSourceCompactSpec KerneldefsSpec LimitSpec
open private physicalChart_injective sphericalDist_triangle from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphereChart_exists from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Mobius
open private excludes_hausdorff_limit sourceRadius_tendsto from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
open private sphericalDiam_le sphericalDiam_mono small_ball_exterior
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Fill
open private scaledChart_continuous scaledChart_surjective finite_openEmbedding
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance
open private scaledChart_mobius from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel

set_option maxHeartbeats 1000000

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter}

private theorem sourceScale_eq (h : RescaledHistory f u) (n : ℕ) :
    h.sourceScale n = sourceRadius (h.levels.history n) := by
  simp [HiRescaledSpec.RescaledHistory.sourceScale, HiSourceCompactSpec.sourceRadius,
    HiSourceCompactSpec.sourceLevel, HiLevelSequenceSpec.LevelHistory.radius,
    HiLevelSequenceSpec.LevelHistory.mark, RatdefsSpec.ratIterate]

private theorem sourceScale_small (h : RescaledHistory f u) :
    Tendsto h.sourceScale (freeFilter u) (𝓝 0) :=
  (sourceRadius_tendsto h.levels).congr (fun n => (sourceScale_eq h n).symm)

private theorem compact_forward_diameter (h : RescaledHistory f u)
    (hh : HasRescaledHistory h) {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hKB : K ⊆ h.kernel) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in freeFilter u, ∀ j ≤ (h.levels.history n).length,
      sphericalDiam (RatdefsSpec.ratIterate f j '' (h.sourceChart n '' K)) < ε := by
  classical
  -- Complete the chart choice on the indices outside the eventual source chart.
  let c : ℕ → SphereCoordinate := fun n =>
    if (h.levels.history n).source ∈ (sphereCoordinate h.sourceCoord).source then h.sourceCoord
    else Classical.choose (sphereChart_exists (h.levels.history n).source)
  have hc (n : ℕ) : (h.levels.history n).source ∈ (sphereCoordinate (c n)).source := by
    by_cases hn : (h.levels.history n).source ∈ (sphereCoordinate h.sourceCoord).source
    · simp [c, hn]
    · simpa [c, hn] using Classical.choose_spec (sphereChart_exists (h.levels.history n).source)
  obtain ⟨_, _, _, he⟩ := hh.2.2.1
  have hce : ∀ᶠ n in freeFilter u, c n = h.sourceCoord :=
    he.mono fun n hn => ite_eq_left hn.1
  have hk := hh.2.2.2.1
  have hdata : SourceKernelData h.levels c (fun _ => h.sourcePhase) h.complementLimit := by
    refine ⟨hc, hk.1, fun δ hδ => ?_⟩
    filter_upwards [hk.2.2 δ hδ, hce] with n hn hcn
    simpa only [hcn, ← sourceScale_eq, HiSourceCompactSpec.sourceLevel] using hn
  obtain ⟨L, C, hL, hC, hb⟩ := (levelHistorySourceCompact h.levels c
    (fun _ => h.sourcePhase) h.complementLimit hdata).2 K hK hKB
  filter_upwards [hb, hce, levelHistoryRadiiVanish h.levels (ε / (4 * C)) (by positivity)]
    with n hn hcn hr
  intro j hj
  let i : Fin ((h.levels.history n).length + 1) :=
    ⟨(h.levels.history n).length - j, by omega⟩
  have hi : (h.levels.history n).length - i.val = j := by dsimp [i]; omega
  have hsub := hn.2 i
  simp only [hi, HiSourceCompactSpec.sourceChart, hcn, ← sourceScale_eq] at hsub
  rw [← image_comp]
  apply lt_of_le_of_lt (sphericalDiam_le (hne.image _ ) ?_)
  · have hh' := mul_lt_mul_of_pos_left (hr i) (show 2 * C > 0 by positivity)
    calc
      2 * (C * (h.levels.history n).radius i) =
          (2 * C) * (h.levels.history n).radius i := by ring
      _ < (2 * C) * (ε / (4 * C)) := hh'
      _ = ε / 2 := by
        field_simp
        norm_num
      _ < ε := by linarith
  · intro a ha b hb
    have ha' := hsub ha
    have hb' := hsub hb
    change sphericalDist _ a < _ at ha'
    change sphericalDist _ b < _ at hb'
    rw [sphericalDist_comm _ a] at ha'
    linarith [sphericalDist_triangle a ((h.levels.history n).mark i) b]

private def chartExtension (c : SphereCoordinate) (p : UnitPhase) (x : S)
    {s : ℝ} (hs : 0 < s) : S ≃ₜ S :=
  let g := scaledSphereChart c p x s
  have hi : Injective g := by
    obtain ⟨M, hM, heq⟩ := scaledChart_mobius c p x hs
    rw [show g = _ from heq]
    exact (D12Complex.Mobius.mobiusMap_bijective M hM).injective
  let hc : Continuous g := scaledChart_continuous c p x hs
  (Equiv.ofBijective g ⟨hi, scaledChart_surjective c p x hs⟩).toHomeomorphOfContinuousClosed
    hc hc.isClosedMap

private theorem chart_openEmbedding (c : SphereCoordinate) (p : UnitPhase) (x : S)
    {s : ℝ} (hs : 0 < s) : Topology.IsOpenEmbedding (A c p x s) :=
  (chartExtension c p x hs).isOpenEmbedding.comp finite_openEmbedding

private theorem image_frontier_of_compact_closure {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {g : X → Y} (hg : Topology.IsOpenEmbedding g)
    {U : Set X} (ho : IsOpen U) (hc : IsCompact (closure U)) :
    frontier (g '' U) = g '' frontier U := by
  have he : closure (g '' U) = g '' closure U :=
    closure_minimal (image_mono subset_closure) (hc.image hg.continuous).isClosed |>.antisymm
      (image_closure_subset_closure_image hg.continuous)
  rw [frontier, he, (hg.isOpenMap _ ho).interior_eq, frontier, ho.interior_eq,
    image_sdiff hg.injective]

private theorem small_region_in_fill {U : Set S} (ho : IsOpen U)
    (hc : IsCompact (closure U)) (hE : IsConnected (frontier U))
    (hd : sphericalDiam (closure U) < Real.pi / 10) :
    closure U ⊆ fill (frontier U) := by
  have hK : IsCompact (frontier U) := hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hdE := (sphericalDiam_mono hE.nonempty frontier_subset_closure).trans_lt hd
  obtain ⟨-, ⟨⟨a, ha, haeq⟩, hbig⟩⟩ := fill_omitted_component _ hK hE hdE
  let L := (fill (frontier U))ᶜ
  have hL : IsConnected L := by
    change IsConnected (FillSpec.fill (frontier U))ᶜ
    rw [haeq]
    exact isConnected_connectedComponentIn_iff.mpr ha
  have hsub : L ⊆ U ∪ (closure U)ᶜ := by
    rw [show L = connectedComponentIn (frontier U)ᶜ a from haeq]
    intro x hx
    have hxo := connectedComponentIn_subset _ _ hx
    by_cases hxu : x ∈ U
    · exact Or.inl hxu
    · right
      intro hxc
      exact hxo ⟨hxc, by rwa [ho.interior_eq]⟩
  rcases hL.isPreconnected.subset_or_subset ho isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)) hsub with hLU | hLC
  · have := sphericalDiam_mono hL.nonempty (hLU.trans subset_closure)
    change Real.pi / 3 ≤ sphericalDiam L at hbig
    linarith [Real.pi_pos]
  · exact fun x hx => not_not.mp (fun hxf => hLC hxf hx)

private theorem prefix_zero_converges (h : RescaledHistory f u) (hh : HasRescaledHistory h) :
    DiskSpec.HolomorphicOn h.kernel h.F ∧
    TendstoLocallyUniformlyOn (freeFilter u) dist (h.prefixDomain 0) (h.prefix 0) h.kernel h.F := by
  obtain ⟨hhol, k, hk, hconv⟩ := hh.2.2.2.2.2.2.1
  have hke : ∀ᶠ n in freeFilter u, k.val n = 0 := Quotient.exact hk
  refine ⟨hhol, ⟨?_, ?_⟩⟩
  · intro K hc hKB
    filter_upwards [hconv.1 K hc hKB, hke] with n hn he
    simpa only [he] using hn
  · intro K hc hKB ε hε
    filter_upwards [hconv.2 K hc hKB ε hε, hke] with n hn he
    simpa only [he] using hn

private theorem referenceScale_small (h : RescaledHistory f u) (hh : HasRescaledHistory h) :
    Tendsto h.r (freeFilter u) (𝓝 0) := by
  obtain ⟨l, b, htarget⟩ := hh.2.2.2.2.2.1
  have : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨n, hn⟩ := htarget.exists
  have hl : 0 < l := hn.2.2.2.2.2.1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := h.levels.uniform_decay (l * ε) (mul_pos hl hε)
  filter_upwards [htarget, h.levels.base_tendsto.eventually_ge_atTop k] with n hn hkn
  have h1 := hk n (h.levels.history n).base hkn h.q hn.2.1
  have h2 : l * h.r n ≤ LeveldefsSpec.levelRadius f (h.levels.history n).seed
      (h.levels.history n).base h.q := by
    simpa [HiLevelSequenceSpec.LevelHistory.level, HistorySpec.historyLevel, LeveldefsSpec.levelRadius] using hn.2.2.2.2.2.2.2.1
  rw [Real.dist_eq, sub_zero, abs_of_pos hn.2.2.2.1]
  exact (lt_of_mul_lt_mul_left (h2.trans_lt ((le_abs_self _).trans_lt h1)) hl.le)

private theorem terminal_chart_data (h : RescaledHistory f u)
    (hh : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) :
    ∃ (c : SphereCoordinate) (p : UnitPhase) (x : ℕ → S) (s : ℕ → ℝ),
      Tendsto s (freeFilter u) (𝓝 0) ∧
      ∀ᶠ n in freeFilter u, x n ∈ (sphereCoordinate c).source ∧ 0 < s n ∧
        h.terminalChart n = A c p (x n) (s n) := by
  rcases hh with hp | hs
  · refine ⟨h.targetCoord, h.targetPhase, fun _ => h.q, h.r, referenceScale_small h hp.1, ?_⟩
    obtain ⟨l, b, he⟩ := hp.1.2.2.2.2.2.1
    filter_upwards [he] with n hn
    exact ⟨hn.2.2.1, hn.2.2.2.1, by
      simp [HiRescaledSpec.RescaledHistory.terminalChart, hp.2.1,
        HiRescaledSpec.RescaledHistory.referenceChart]⟩
  · cases ht : h.terminal with
    | positiveScale => exact False.elim (by simpa [ht] using hs.2)
    | smallerScale c p y s h₀ =>
      have hs' := hs.2
      rw [ht] at hs'
      refine ⟨c, p, y, s, hs'.2.2.1.2.trans_tendsto
        (referenceScale_small h hs.1), ?_⟩
      filter_upwards [hs'.2.1] with n hn
      exact ⟨hn.1, hn.2.2, by simp [HiRescaledSpec.RescaledHistory.terminalChart, ht]⟩

private theorem chart_image_near_center {c : SphereCoordinate} {p : UnitPhase} {x : S}
    {s M a : ℝ} (hx : x ∈ (sphereCoordinate c).source) (hs : 0 < s)
    {K : Set ℂ} (hK : ∀ z ∈ K, ‖z‖ ≤ M) (hsa : s * M < a) :
    A c p x s '' K ⊆ sphericalDisk x a := by
  rintro _ ⟨z, hz, rfl⟩
  change sphericalDist x (A c p x s z) < a
  rw [physicalChart_dist c p x hx s hs z]
  exact (Real.arctan_le_self (by positivity)).trans_lt
    ((mul_le_mul_of_nonneg_left (hK z hz) hs.le).trans_lt hsa)

private theorem chart_diameter_le {c : SphereCoordinate} {p : UnitPhase} {x : S}
    {s M a : ℝ} (hx : x ∈ (sphereCoordinate c).source) (hs : 0 < s)
    {K : Set ℂ} (hK : ∀ z ∈ K, ‖z‖ ≤ M) (hne : K.Nonempty) (hsa : s * M < a) :
    sphericalDiam (A c p x s '' K) ≤ 2 * a := by
  have hh := chart_image_near_center (p := p) hx hs hK hsa
  apply sphericalDiam_le (hne.image _)
  intro y hy z hz
  have hy' : sphericalDist x y < a := hh hy
  have hz' : sphericalDist x z < a := hh hz
  rw [sphericalDist_comm x y] at hy'
  linarith [sphericalDist_triangle y x z]

open private iterate_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist

theorem rescaledSourceFill : rescaledSourceFill_type := by
  intro d f u h ht Ω ho hc hconn hbd hBK w R hR hW
  rintro ⟨Kt, _, hKtW, hrange⟩
  have hh : HasRescaledHistory h := ht.elim And.left And.left
  have hdeg : 2 ≤ d := (h.levels.history 0).admissible.1
  let K := frontier Ω
  have hK : IsCompact K := hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨ν, hν, hνle, -, hIter⟩ := en_fill hdeg f
  obtain ⟨M, hM, hnorm⟩ := hc.isBounded.exists_pos_norm_le
  obtain ⟨M', hM', hnorm'⟩ := (Metric.isBounded_ball (x := w) (r := R)).exists_pos_norm_le
  obtain ⟨c, p, y, s, hs, hchart⟩ := terminal_chart_data h ht
  have hsrc := hh.2.2.1.choose_spec.2.2
  have hΩ : ∀ᶠ n in freeFilter u, Ω ⊆ h.sourceChart n ⁻¹'
      (h.levels.history n).level (h.levels.history n).length := by
    have hδ' : Real.pi / 8 < Real.pi / 4 := by linarith [Real.pi_pos]
    have hMW := (hs.mul_const M').eventually_lt_const (show 0 * M' < Real.pi / 8 by rw [zero_mul]; positivity)
    have hMS := ((sourceScale_small h).mul_const M).eventually_lt_const
      (show 0 * M < Real.pi / 40 by rw [zero_mul]; positivity)
    filter_upwards [compact_forward_diameter h hh hK hbd.nonempty hBK hν, hsrc, hchart,
      hMW, hMS, hW, hrange, (prefix_zero_converges h hh).2.1 K hK hBK]
      with n hsmall hsrcn htn hmw hms hWn hrn hdom
    let H := h.levels.history n
    let P := h.sourceChart n
    let Q := h.terminalChart n
    let E := P '' K
    let W := Q '' DiskSpec.disk w R
    have hp : Topology.IsOpenEmbedding P := chart_openEmbedding _ _ _ hsrcn.2
    have hq : Topology.IsOpenEmbedding Q := by
      rw [show Q = _ from htn.2.2]
      exact chart_openEmbedding _ _ _ htn.2.1
    have hcP : closure (P '' Ω) = P '' closure Ω :=
      closure_minimal (image_mono subset_closure) (hc.image hp.continuous).isClosed |>.antisymm
        (image_closure_subset_closure_image hp.continuous)
    have hfr : frontier (P '' Ω) = E := image_frontier_of_compact_closure hp ho hc
    have hEc : IsCompact E := hK.image hp.continuous
    have hEconn : IsConnected E := hbd.image P hp.continuous.continuousOn
    have hdP : sphericalDiam (closure (P '' Ω)) < Real.pi / 10 := by
      rw [hcP]
      exact (chart_diameter_le (p := h.sourcePhase) hsrcn.1 hsrcn.2 hnorm hconn.nonempty
        hms).trans_lt (by linarith [Real.pi_pos])
    have hfillP : P '' closure Ω ⊆ fill E := by
      rw [← hcP, ← hfr]
      exact small_region_in_fill (hp.isOpenMap Ω ho) (hcP.symm ▸ hc.image hp.continuous)
        (hfr ▸ hEconn) hdP
    let T := RatdefsSpec.ratIterate f H.length
    have hTE : T '' E ⊆ W := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hzdom : T (P z) ∈ range Q := by
        simpa [HiRescaledSpec.RescaledHistory.prefixDomain,
          HiRescaledSpec.RescaledHistory.physicalPrefix, T, P, H, Q] using hdom hz
      have hright : Q (h.prefix 0 n z) = T (P z) := by
        change Q (chartInverse univ Q (RatdefsSpec.ratIterate f (H.length - 0) (P z))) = _
        rw [Nat.sub_zero]
        exact invFunOn_eq ⟨_, mem_univ _, hzdom.choose_spec⟩
      refine ⟨h.prefix 0 n z, ?_, hright⟩
      exact hKtW (hrn hz)
    have hWdiam : Real.pi / 3 ≤ sphericalDiam Wᶜ := by
      have hnear : W ⊆ sphericalDisk (y n) (Real.pi / 8) := by
        change Q '' DiskSpec.disk w R ⊆ _
        rw [show Q = _ from htn.2.2]
        exact chart_image_near_center htn.1 htn.2.1 hnorm' hmw
      obtain ⟨hconn', hd'⟩ := small_ball_exterior (y n) (r := Real.pi / 8) (by positivity) hδ'
      refine hd'.trans (sphericalDiam_mono hconn'.nonempty ?_)
      intro a ha haW
      change Real.pi / 8 < sphericalDist (y n) a at ha
      have ha' : sphericalDist (y n) a < Real.pi / 8 := hnear haW
      exact (not_lt_of_ge ha.le) ha'
    have hWmodel : Nonempty (W ≃ₜ ↥DiskSpec.unitDisk) :=
      ⟨(hq.isEmbedding.homeomorphImage (DiskSpec.disk w R)).symm.trans
        (OpenPartialHomeomorph.unitBallBall w R hR).toHomeomorphSourceTarget.symm⟩
    have hT := iterate_continuous f H.length
    have hfillW := fill_subset_jordan_disk (T '' E) W (hEc.image hT)
      (hEconn.image T hT.continuousOn) ((hsmall H.length le_rfl).trans_le hνle)
      hTE (hq.isOpenMap _ Metric.isOpen_ball) hWmodel hWdiam
    intro z hz
    rw [mem_preimage, LevelHistory.level_eq_preimage H H.length]
    apply hWn
    apply hfillW
    apply hIter E H.length hEc hEconn hsmall H.length le_rfl
    exact mem_image_of_mem T (hfillP (mem_image_of_mem P (subset_closure hz)))
  -- Each point has the entire open region as a fixed eventually admitted neighborhood.
  have hplane : Ω ⊆ planeComplement h.complementLimit := by
    intro z hz
    apply excludes_hausdorff_limit (ho.mem_nhds hz) hh.2.2.2.1.2.2
    exact hΩ.mono fun n hn => by
      rw [← scaledDomain_eq_planeComplement]
      exact hn
  have hcl : closure Ω ⊆ planeComplement h.complementLimit := by
    rw [closure_eq_self_union_frontier]
    exact union_subset hplane (hBK.trans (connectedComponentIn_subset _ _))
  obtain ⟨z, hz⟩ := hbd.nonempty
  have hzB := hBK hz
  exact subset_closure.trans (by
    change closure Ω ⊆ connectedComponentIn (planeComplement h.complementLimit) 0
    rw [connectedComponentIn_eq hzB]
    exact hconn.isPreconnected.subset_connectedComponentIn (frontier_subset_closure hz) hcl)

private theorem polygon_side_data {U : Set ℂ} {a : U} (p : Path a a)
    {As B : Set S} (hAB : RegularJordanSpec.JordanSides
      (range (fun t => sphereFinite (p t : ℂ))) As B) (hi : sphereInfty ∈ B) :
    let Ω := sphereFinite ⁻¹' As
    IsOpen Ω ∧ IsCompact (closure Ω) ∧ IsConnected (closure Ω) ∧
    IsConnected (frontier Ω) ∧ frontier Ω ⊆ U := by
  let Ω := sphereFinite ⁻¹' As
  let K := range (fun t => (p t : ℂ))
  obtain ⟨hAo, hBo, hAc, hBc, hd, hu, hfA, hfB⟩ := hAB
  have hcEq : closure Ω = sphereFinite ⁻¹' closure As :=
    (finite_openEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      finite_openEmbedding.continuous As).symm
  have hfr : frontier Ω = K := by
    rw [← finite_openEmbedding.isOpenMap.preimage_frontier_eq_frontier_preimage
      finite_openEmbedding.continuous As, hfA]
    ext z
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, finite_openEmbedding.injective ht⟩
    · rintro ⟨t, rfl⟩
      exact mem_range_self t
  have hr : closure As ⊆ range sphereFinite := by
    rw [closure_eq_self_union_frontier, hfA]
    rintro z (hz | hz)
    · have hz' : z ≠ sphereInfty := by
        intro he
        subst z
        exact disjoint_left.mp hd hz hi
      exact OnePoint.ne_infty_iff_exists.mp hz'
    · obtain ⟨t, rfl⟩ := hz
      exact ⟨p t, rfl⟩
  have hIm : sphereFinite '' closure Ω = closure As := by
    rw [hcEq, image_preimage_eq_of_subset hr]
  have hcont : Continuous (fun t => (p t : ℂ)) := continuous_subtype_val.comp p.continuous
  refine ⟨hAo.preimage finite_openEmbedding.continuous, ?_, ?_, ?_, ?_⟩
  · exact finite_openEmbedding.isEmbedding.isCompact_iff.mpr (hIm ▸ isClosed_closure.isCompact)
  · refine ⟨?_, finite_openEmbedding.isEmbedding.isInducing.isPreconnected_image.mp
        (hIm.symm ▸ hAc.closure.isPreconnected)⟩
    have hne : (sphereFinite '' closure Ω).Nonempty := hIm.symm ▸ hAc.closure.nonempty
    exact image_nonempty.mp hne
  · rw [hfr]
    exact isConnected_range hcont
  · rw [hfr]
    rintro _ ⟨t, rfl⟩
    exact (p t).property

private theorem prefix_closedBall_of_limit_bound (h : RescaledHistory f u)
    (hh : HasRescaledHistory h) {K : Set ℂ} (hK : IsCompact K) (hKB : K ⊆ h.kernel)
    {r R : ℝ} (hrR : r < R) (hb : ∀ z ∈ K, ‖h.F z‖ ≤ r) :
    ∃ Kt : Set ℂ, IsCompact Kt ∧ Kt ⊆ DiskSpec.disk 0 R ∧ ∀ᶠ n in freeFilter u,
      MapsTo (h.prefix 0 n) K Kt := by
  refine ⟨Metric.closedBall 0 ((r + R) / 2), isCompact_closedBall _ _,
    Metric.closedBall_subset_ball (by linarith), ?_⟩
  filter_upwards [(prefix_zero_converges h hh).2.2 K hK hKB ((R - r) / 2)
    (by linarith)] with n hn
  intro z hz
  have he := hn z hz
  have hd := dist_triangle (h.prefix 0 n z) (h.F z) 0
  rw [dist_zero_right, dist_zero_right] at hd
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith [hb z hz]

private theorem positive_target_disk (h : RescaledHistory f u) (hp : IsPositiveRescaledHistory h)
    {α : ℝ} (hα : α < h.α₀) :
    ∀ᶠ n in freeFilter u, h.terminalChart n '' DiskSpec.disk 0 α ⊆ (h.levels.history n).level 0 := by
  obtain ⟨l, b, he⟩ := hp.1.2.2.2.2.2.1
  filter_upwards [he] with n hn
  have hα₀ : 0 < h.α₀ := hn.2.2.2.2.1
  have hsub : DiskSpec.disk 0 α ⊆ Metric.closedBall (0 : ℂ) (4 * h.α₀) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  rw [show h.terminalChart n = h.referenceChart n by
    simp [HiRescaledSpec.RescaledHistory.terminalChart, hp.2.1]]
  exact (image_mono hsub).trans hn.2.2.2.2.2.2.2.2.2.1

private theorem reference_disk_margin {l : Filter ℕ} {a : ℕ → ℝ}
    (ha : Tendsto a l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < a n) :
    ∀ᶠ n in l, 2 * a n < Real.arctan (4 * a n) := by
  have hd : HasDerivAt Real.arctan 1 0 := by simpa using Real.hasDerivAt_arctan 0
  have he := hd.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)
  have ha' : Tendsto (fun n => 4 * a n) l (𝓝 0) := by simpa using ha.const_mul 4
  filter_upwards [ha'.eventually he, hp] with n hn hpn
  simp only [Real.arctan_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hn
  rw [abs_of_pos (by positivity : 0 < 4 * a n)] at hn
  have hh := (neg_le_abs _).trans hn
  linarith

private theorem smaller_target_disk (h : RescaledHistory f u) (hs : IsSmallerRescaledHistory h)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n in freeFilter u, h.terminalChart n '' DiskSpec.disk 0 R ⊆ (h.levels.history n).level 0 := by
  have hh := hs.1
  obtain ⟨l, b, he⟩ := hh.2.2.2.2.2.1
  cases ht : h.terminal with
  | positiveScale => exact False.elim (by simpa [ht] using hs.2)
  | smallerScale c p y s h₀ =>
    have hss := hs.2
    rw [ht] at hss
    have hα₀ : 0 < h.α₀ := by
      have : (freeFilter u).NeBot := u.val.neBot
      obtain ⟨n, hn⟩ := he.exists
      exact hn.2.2.2.2.1
    have hb := hss.2.2.1.2.bound (div_pos hα₀ hR)
    have hmargin := reference_disk_margin (by simpa using (referenceScale_small h hh).mul_const h.α₀)
      (he.mono fun n hn => mul_pos hn.2.2.2.1 hα₀)
    filter_upwards [he, hss.2.1, hb, hmargin] with n hn hy hb hm
    have hrn : 0 < h.r n := hn.2.2.2.1
    have hq : h.q ∈ (sphereCoordinate h.targetCoord).source := hn.2.2.1
    rintro _ ⟨z, hz, rfl⟩
    let v := h.terminalChart n z
    have hz' : ‖z‖ < R := by simpa [DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hz
    have hd1 : sphericalDist (y n) v < h.r n * h.α₀ := by
      change sphericalDist (y n) (h.terminalChart n z) < _
      simp only [HiRescaledSpec.RescaledHistory.terminalChart, ht]
      rw [physicalChart_dist c p (y n) hy.1 _ hy.2.2]
      have hsR : s n * R ≤ h.r n * h.α₀ := by
        rw [Real.norm_eq_abs, abs_of_pos hy.2.2, Real.norm_eq_abs, abs_of_pos hrn] at hb
        calc
          s n * R ≤ (h.α₀ / R * h.r n) * R := mul_le_mul_of_nonneg_right hb hR.le
          _ = h.r n * h.α₀ := by field_simp
      exact (Real.arctan_le_self (mul_nonneg hy.2.2.le (norm_nonneg z))).trans_lt
        ((mul_lt_mul_of_pos_left hz' hy.2.2).trans_le hsR)
    have hd2 : sphericalDist h.q (y n) ≤ h.r n * h.α₀ := by
      obtain ⟨w, hw, hwy⟩ := hy.2.1
      rw [← hwy]
      change sphericalDist h.q (A h.targetCoord h.targetPhase h.q (h.r n) w) ≤ _
      rw [physicalChart_dist _ _ _ hq _ hrn]
      exact (Real.arctan_le_self (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hw) hrn.le)
    have hdv : sphericalDist h.q v < Real.arctan (h.r n * (4 * h.α₀)) := by
      rw [show h.r n * (4 * h.α₀) = 4 * (h.r n * h.α₀) by ring]
      exact (lt_of_le_of_lt (sphericalDist_triangle _ _ _) (by linarith)).trans hm
    let t := Real.arctan (h.r n * (4 * h.α₀))
    have hD := physicalChart_disk h.targetCoord h.targetPhase h.q hq (h.r n) hrn t
      (Real.arctan_pos.mpr (by positivity)).le (Real.arctan_lt_pi_div_two _)
    have ht' : Real.tan t / h.r n = 4 * h.α₀ := by
      dsimp [t]
      rw [Real.tan_arctan, mul_comm, mul_div_cancel_right₀ _ hrn.ne']
    rw [ht'] at hD
    have hv : v ∈ sphericalDisk h.q t := hdv
    rw [← hD] at hv
    exact hn.2.2.2.2.2.2.2.2.2.1 (image_mono Metric.ball_subset_closedBall hv)

theorem positiveSourceSimplyConnected : positiveSourceSimplyConnected_type := by
  intro d f u h hp α h0α hα
  let B := h.kernel
  let U := B ∩ h.F ⁻¹' DiskSpec.disk 0 α
  let C := h.positiveComponent α
  have hh := hp.1
  have hkernel := hh.2.2.2.1
  have hB : DiskSpec.IsDomain B := isDomain_pointedKernel _ hkernel.1 hkernel.2.1
  have hF := (prefix_zero_converges h hh).1
  have hFcont : ContinuousOn h.F B := fun z hz => (hF.2 z hz).continuousAt.continuousWithinAt
  have hUo : IsOpen U := hFcont.isOpen_inter_preimage hB.2.1 Metric.isOpen_ball
  have h0U : (0 : ℂ) ∈ U := ⟨mem_connectedComponentIn hkernel.2.1,
    by simpa [DiskSpec.disk, Metric.mem_ball, dist_zero_right] using h0α⟩
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  apply simplyConnected_of_polygonalFill C
    ⟨⟨0, mem_connectedComponentIn h0U⟩, hUo.connectedComponentIn,
      isPreconnected_connectedComponentIn⟩
  intro a p hp' hs A' B' hAB hi
  let Ω := sphereFinite ⁻¹' A'
  obtain ⟨ho, hc, hconn, hbd, hbdC⟩ := polygon_side_data p hAB hi
  have hK := hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdB : frontier Ω ⊆ B := hbdC.trans (hCU.trans inter_subset_left)
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hbd.nonempty (hFcont.mono hbdB).norm
  have hnorm : ‖h.F z‖ < α := by
    have hz' := (hCU (hbdC hz)).2
    simpa [DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hz'
  have hb := prefix_closedBall_of_limit_bound h hh hK hbdB hnorm
    (fun x hx => hmax hx)
  have hΩB := rescaledSourceFill h (Or.inl hp) Ω ho hc hconn hbd hbdB 0 α
    ((norm_nonneg _).trans_lt h0α) (positive_target_disk h hp hα) hb
  have hclB : closure Ω ⊆ B := by
    rw [closure_eq_self_union_frontier]
    exact union_subset hΩB hbdB
  have hclU : closure Ω ⊆ U := by
    intro x hx
    refine ⟨hclB hx, ?_⟩
    have hd' : DifferentiableOn ℂ h.F (closure Ω) :=
      fun v hv => (hF.2 v (hclB hv)).differentiableWithinAt
    have hd : DiffContOnCl ℂ h.F Ω := hd'.diffContOnCl
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le
      (hc.isBounded.subset subset_closure) hd (fun v hv => hmax hv) hx
    simpa [DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hle.trans_lt hnorm
  change Ω ⊆ connectedComponentIn U 0
  rw [connectedComponentIn_eq (show z ∈ connectedComponentIn U 0 from hbdC hz)]
  exact subset_closure.trans (hconn.isPreconnected.subset_connectedComponentIn
    (frontier_subset_closure hz) hclU)

theorem smallerSourceSimplyConnected : smallerSourceSimplyConnected_type := by
  intro d f u h hs
  have hh := hs.1
  have hk := hh.2.2.2.1
  apply simplyConnected_of_polygonalFill h.kernel (isDomain_pointedKernel _ hk.1 hk.2.1)
  intro a p hp hsimple A' B' hAB hi
  let Ω := sphereFinite ⁻¹' A'
  obtain ⟨ho, hc, hconn, hbd, hbdB⟩ := polygon_side_data p hAB hi
  have hK := hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hF := (prefix_zero_converges h hh).1
  have hcont : ContinuousOn h.F (frontier Ω) := fun x hx =>
    (hF.2 x (hbdB hx)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hbound⟩ := (hK.image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  have hrR : r < r + 1 := by linarith
  exact rescaledSourceFill h (Or.inr hs) Ω ho hc hconn hbd hbdB 0 (r + 1)
    (hr.trans hrR) (smaller_target_disk h hs (hr.trans hrR))
    (prefix_closedBall_of_limit_bound h hh hK hbdB hrR
      (fun z hz => hbound _ (mem_image_of_mem _ hz)))

end YeChenII
