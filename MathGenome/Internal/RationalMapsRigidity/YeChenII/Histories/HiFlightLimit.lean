import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFlightLimit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPrepended
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWidthLimit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTargetMargin
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrAngular
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiCriticalSuffix
open Filter Set Function
open scoped Topology ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

set_option linter.style.haveILetI false

namespace YeChenII

open DiskSpec GermSpec CompactConvergenceSpec LimitSpec RatdefsSpec KerneldefsSpec
open HiCriticalSuffixSpec HiFlightLimitSpec HiFlightDataSpec HiPrependedSpec
open HiLevelSequenceSpec HiSourceCompactSpec CoverdefsSpec
open HiFlightDataSpec.CriticalFlightSegment

open private squareScaleRatio physical_squareForm scaled_square_convergence
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrAngular
open private physicalHolomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel
open private physicalChart_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private physical_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private inverse_holomorphic degree_one_of_injOn
  componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private prepended_iterate_holomorphic prepended_preimage flightLevels_hyperbolic radius_vanishes
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPrepended
open private FinalWidthLimit.finite_ultralimit FinalWidthLimit.in_width_chart
  FinalWidthLimit.hyperbolic_displacement from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWidthLimit

local notation "A" => DiskSpec.A
local notation "disk" => DiskSpec.disk
local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "coveringRadius" => CoverdefsSpec.coveringRadius
local notation "hyperbolicDistance" => CoverdefsSpec.hyperbolicDistance
local notation "sphericalDist" => DiskSpec.sphericalDist

private theorem chartInverse_left {c : SphereCoordinate} {v : UnitPhase} {x : S} {r : ℝ}
    (hr : 0 < r) (z : ℂ) : chartInverse univ (A c v x r) (A c v x r z) = z :=
  (physicalChart_injective c v x r hr).injOn.leftInvOn_invFunOn (mem_univ z)

private theorem chartInverse_right {P : ℂ → S} {x : S} (hx : x ∈ range P) :
    P (chartInverse univ P x) = x := by
  obtain ⟨z, rfl⟩ := hx
  exact invFunOn_apply_eq (mem_univ z)

private theorem coordinateMap_holomorphic {Q : ℂ → S} {H : ℂ → S}
    (hQ : Holomorphic (M := .plane) (N := .sphere) univ Q) (hi : Injective Q)
    (hH : Holomorphic (M := .plane) (N := .sphere) univ H)
    {D : Set ℂ} (hD : IsOpen D) :
    Holomorphic (M := .plane) (N := .plane) (D ∩ H ⁻¹' range Q)
      (chartInverse univ Q ∘ H) := by
  have hInv := inverse_holomorphic hQ hi.injOn
  rw [image_univ] at hInv
  have hh := (Germs.holomorphic_iff _ _).mp hH
  have ho : IsOpen (D ∩ H ⁻¹' range Q) :=
    hD.inter (((Germs.holomorphic_iff _ _).mp hInv).1.preimage
      (continuousOn_univ.mp fun z hz => (hh.2 z hz).1.continuousWithinAt))
  exact Germs.holomorphic_comp (holomorphic_restrict hH ho (subset_univ _)) hInv
    (fun _ hz => hz.2)

theorem criticalFlightQuadraticLimit_conditional
    (regular : criticalFlightRegularSource_type)
    (square : criticalFlightSquareScales_type) : criticalFlightQuadraticLimit_type := by
  intro d f u data c v a hc P V H
  haveI : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨hpos, hs, _, hdeg, _⟩ := regular data
  obtain ⟨b, B, hb, _, hbounds⟩ := square data
  obtain ⟨_, scale, hscale, hratio⟩ := squareScaleRatio u.val
    (hpos.mono fun _ hn => hn.1) ⟨b, B, hb, hbounds⟩
  obtain ⟨W, φ, β, h0W, hφ, hφ0, hder, hβ, he⟩ :=
    physical_squareForm f data.pPhase v data.p_in_chart hc hdeg
  have hlim := scaled_square_convergence (D := univ) hs (hpos.mono fun _ hn => hn.1)
    hratio isOpen_univ h0W hφ hφ0 hder
  have hformula : ∀ᶠ n in freeFilter u,
      ∀ z : ℂ, (a.sourceRadius n : ℂ) * z ∈ W →
        H n z = V n (φ ((a.sourceRadius n : ℂ) * z)^2 / (a.suffixRadius n : ℂ)) := by
    filter_upwards [hpos] with n hn z hz
    have hr : (a.suffixRadius n : ℂ) ≠ 0 := by exact_mod_cast hn.2.ne'
    simpa only [H, P, V, a, CriticalFlightSegment.criticalValue, comp_apply, DiskSpec.A,
      Complex.ofReal_one, one_mul, mul_div_cancel₀ _ hr] using he hz
  refine ⟨(scale : ℂ) * β^2, mul_ne_zero (by exact_mod_cast hscale.ne') (pow_ne_zero _ hβ),
    isOpen_univ, ?_, ?_, ?_⟩
  · filter_upwards [hpos] with n hn
    have hH := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      (physicalHolomorphic data.pCoord data.pPhase a.p.val hn.1)
      (rat_holomorphic f) (mapsTo_univ _ _)
    simpa only [univ_inter] using
      (coordinateMap_holomorphic (physicalHolomorphic c v _ hn.2)
        (physicalChart_injective c v _ _ hn.2) hH isOpen_univ)
  · intro K hK hKU
    filter_upwards [hformula, hlim.2.2.1 K hK hKU] with n hn hk z hz
    exact ⟨_, hn z (hk hz) |>.symm⟩
  · intro K hK hKU ε hε
    filter_upwards [hformula, hpos, hlim.2.2.1 K hK hKU,
      hlim.2.2.2 K hK hKU ε hε] with n hn hp hk hl z hz
    change dist (chartInverse univ (V n) (H n z)) _ < ε
    rw [hn z (hk hz)]
    have hleft : chartInverse univ (V n)
        (V n (φ ((a.sourceRadius n : ℂ) * z) ^ 2 / (a.suffixRadius n : ℂ))) =
          φ ((a.sourceRadius n : ℂ) * z) ^ 2 / (a.suffixRadius n : ℂ) :=
      chartInverse_left hp.2 _
    rw [hleft]
    exact hl z hz


open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private coordinate_exists coordinate_open from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private sourceKernel_geometry from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
open private sphereSphericalDeriv_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.History

private def flightHistoryWith {d : ℕ} {f : Rat d} (h : LevelHistory f)
    (N : ℕ) (x : S) (hN : 0 < N) (hxJ : x ∈ DynSpec.juliaSet f)
    (hx : x ∈ h.level N) : LevelHistory f :=
  ⟨h.seed, h.admissible, h.base, N, hN, x, hxJ, hx⟩

/-- Changes of the marks and lengths keep all levels and uniform constants. -/
private def flightHistorySequence {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (h : ℕ → LevelHistory f)
    (hs : ∀ n, (h n).seed = (data.history n).seed)
    (hb : ∀ n, (h n).base = (data.history n).base) : LevelHistorySequence f u where
  history := h
  base_tendsto := by simpa only [hb] using data.base_tendsto
  uniform_thickness := by simpa only [hs] using data.uniform_thickness
  uniform_decay := by simpa only [hs] using data.uniform_decay

private theorem iterate_split {d : ℕ} (f : Rat d) (i j : ℕ) (x : S) :
    ratIterate f (i + j) x = ratIterate f i (ratIterate f j x) :=
  Function.iterate_add_apply f.val i j x

private theorem postcritical_mark {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (n i : ℕ) (hi : i < a.length n) :
    ratIterate f (a.length n - 1 - i) a.criticalValue =
      ratIterate f (a.length n - i) a.p.val := by
  have he : a.length n - i = (a.length n - 1 - i) + 1 := by omega
  rw [he, iterate_split]
  rfl

private theorem flightCompactSource {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v : UnitPhase) (E : Set S)
    (hc : ∀ᶠ n in freeFilter u, a.source n ∈ (sphereCoordinate c).source)
    (hE : IsClosed E)
    (hlim : TendstoSphericalHausdorff (freeFilter u)
      (fun n => scaledComplement c v (a.source n) (prependedRadius a n)
        (a.level n (a.totalLength n))) E) :
    sphereFinite 0 ∉ E ∧ IsOpen (pointedKernel E) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ pointedKernel E →
        ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in freeFilter u,
          let U := a.level n (a.totalLength n)
          let P := A c v (a.source n) (prependedRadius a n)
          ∀ z ∈ K, P z ∈ U ∧ hyperbolicDistance U (a.source n) (P z) ≤ ENNReal.ofReal L := by
  classical
  let good (n : ℕ) := a.source n ∈ DynSpec.juliaSet f ∧
    a.source n ∈ a.level n (a.totalLength n) ∧ a.source n ∈ (sphereCoordinate c).source
  have he : ∀ᶠ n in freeFilter u, good n := by
    filter_upwards [(prependedGeometry a).1, hc] with n hn hcn
    exact ⟨hn.1, hn.2.1, hcn⟩
  let h (n : ℕ) : LevelHistory f :=
    if hn : good n then
      flightHistoryWith (a.levels.history n) (a.totalLength n) (a.source n)
        (by
          have hm := (a.levels.history n).length_pos
          change 0 < a.length n at hm
          dsimp only [CriticalFlightData.totalLength]
          omega) hn.1 hn.2.1
    else a.levels.history n
  let seq := flightHistorySequence a.levels h
    (fun n => by by_cases hn : good n <;> simp [h, hn, flightHistoryWith])
    (fun n => by by_cases hn : good n <;> simp [h, hn, flightHistoryWith])
  choose k hk using fun n => coordinate_exists (h n).source
  let coord n := if good n then c else k n
  have hcoord (n : ℕ) : (h n).source ∈ (sphereCoordinate (coord n)).source := by
    by_cases hn : good n
    · simpa [coord, h, hn, flightHistoryWith] using hn.2.2
    · simpa [coord, hn] using hk n
  have hEq : (fun n => scaledComplement (coord n) v (h n).source (HiSourceCompactSpec.sourceRadius (h n))
    (sourceLevel (h n))) =ᶠ[freeFilter u]
      (fun n => scaledComplement c v (a.source n) (prependedRadius a n)
        (a.level n (a.totalLength n))) := by
    filter_upwards [he] with n hn
    simp [coord, h, hn, flightHistoryWith, HiSourceCompactSpec.sourceRadius, sourceLevel, prependedRadius,
      HiLevelSequenceSpec.LevelHistory.level, CriticalFlightSegment.level]
  have hker : SourceKernelData seq coord (fun _ => v) E :=
    ⟨hcoord, hE, fun ε hε => by
      filter_upwards [hEq, hlim ε hε] with n hn hm
      change _ = _ at hn
      simpa only [seq, flightHistorySequence, hn] using hm⟩
  obtain ⟨hzero, hB, _⟩ := sourceKernel_geometry hker
  refine ⟨hzero, hB.2.1, ?_⟩
  intro K hK hKB
  obtain ⟨L, C, hL, _, ht⟩ := (levelHistorySourceCompact seq coord (fun _ => v) E hker).2
    K hK hKB
  refine ⟨L, hL, ?_⟩
  filter_upwards [ht, he] with n hn hgood
  simpa [sourceChart, seq, flightHistorySequence, coord, h, hgood, flightHistoryWith,
    HiSourceCompactSpec.sourceRadius, sourceLevel, prependedRadius, HiLevelSequenceSpec.LevelHistory.level,
    CriticalFlightSegment.level] using hn.1

private theorem flightSuffixDisplacement {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (L : ℝ) (hL : 0 ≤ L)
    (hwpos : ∀ᶠ n in freeFilter u, 0 < a.suffixWidth n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter u, ∀ z : S,
      hyperbolicDistance (a.level n (a.length n - 1)) a.criticalValue z ≤ ENNReal.ofReal L →
      sphericalDist (a.landing n) (ratIterate f (a.length n - 1) z) ≤ C * a.suffixWidth n := by
  classical
  letI := sphericalSpace
  obtain ⟨_, _, hlevels⟩ := flightLevels_hyperbolic a
  have hj : a.criticalValue ∈ DynSpec.juliaSet f := by
    change a.p.val ∈ f.val ⁻¹' DynSpec.juliaSet f
    rw [juliaSet_preimage]
    exact a.p_julia
  have hmem : ∀ᶠ n in freeFilter u, a.criticalValue ∈ a.level n (a.length n - 1) := by
    filter_upwards [a.critical_source] with n hn
    let h := a.levels.history n
    have hp : 0 < a.length n := h.length_pos
    have hm := LevelHistory.mark_mem_level h ⟨a.length n - 1, by
      change a.length n - 1 < a.length n + 1
      omega⟩
    change ratIterate f (a.length n - (a.length n - 1)) h.source ∈
      a.level n (a.length n - 1) at hm
    rwa [show a.length n - (a.length n - 1) = 1 by omega, show h.source = a.p.val from hn] at hm
  let good (n : ℕ) := 1 < a.length n ∧ a.criticalValue ∈ a.level n (a.length n - 1)
  let h (n : ℕ) : LevelHistory f :=
    if hn : good n then
      flightHistoryWith (a.levels.history n) (a.length n - 1) a.criticalValue
        (by have := hn.1; omega) hj hn.2
    else a.levels.history n
  let seq := flightHistorySequence a.levels h
    (fun n => by by_cases hn : good n <;> simp [h, hn, flightHistoryWith])
    (fun n => by by_cases hn : good n <;> simp [h, hn, flightHistoryWith])
  obtain ⟨γ, hγ, hsep⟩ := a.intermediate_clearance
  obtain ⟨_, upper, η, _, hu, hη, hmargin⟩ :=
    transferTargetMargin a.levels a.qCoord a.qPhase a.q.val a.r a.α₀ a.cutoffs a.landing
      a.landingCoords a.varpi a.target a.early a.landing_eq a.landing_tendsto a.varpi_mem
  obtain ⟨_, _, hlate⟩ := a.late
  obtain ⟨C, hC, hgrowth⟩ := trGrowth f a.degree_ge_two seq
    (η / upper) γ L (div_pos hη hu) hγ hL
  obtain ⟨C₀, hC₀, hempty⟩ := FinalWidthLimit.hyperbolic_displacement a.levels.uniform_thickness L hL
  refine ⟨max C C₀, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hmem, hsep, hmargin, hlate, hwpos] with n hn hsep hmn hlate hwp
  intro z hz
  have hp : 0 < a.length n := (a.levels.history n).length_pos
  have hland := postcritical_mark a n 0 hp
  simp only [Nat.sub_zero] at hland
  change ratIterate f (a.length n - 1) a.criticalValue = a.landing n at hland
  by_cases hpos : 1 < a.length n
  · have hgood : good n := ⟨hpos, hn⟩
    have he : seq.history n =
      flightHistoryWith (a.levels.history n) (a.length n - 1) a.criticalValue
        (by omega) hj hn := dite_eq_left hgood
    have hm0 : (seq.history n).mark 0 = a.landing n := by
      rw [he]
      simpa [HiLevelSequenceSpec.LevelHistory.mark, flightHistoryWith] using hland
    have hw : (seq.history n).width (Fin.last (seq.history n).length) = a.suffixWidth n := by
      rw [he]
      simp [HiLevelSequenceSpec.LevelHistory.width, HiLevelSequenceSpec.LevelHistory.radius,
        HiLevelSequenceSpec.LevelHistory.mark, flightHistoryWith, CriticalFlightSegment.suffixWidth,
        CriticalFlightSegment.suffixRadius, CriticalFlightSegment.level,
        HiLevelSequenceSpec.LevelHistory.level, RatdefsSpec.ratIterate]
    have hlen : (seq.history n).length = a.length n - 1 := congrArg (fun h : LevelHistory f => h.length) he
    have hsrc : (seq.history n).source = a.criticalValue := congrArg (fun h : LevelHistory f => h.source) he
    have hlev : (seq.history n).level = (a.levels.history n).level := by rw [he]; rfl
    have hsys := LevelHistorySequence.history_system a.levels n
    have hclear (i : Fin ((seq.history n).length + 1)) (hi : 1 ≤ i.val)
        (c : HistorySpec.HistoryCriticalPoint f) :
        ((i.val : ℕ∞) < a.cutoffs n c →
          (η / upper) * (seq.history n).radius 0 ≤
            sphericalDist (ratIterate f i.val c.val) ((seq.history n).mark 0)) ∧
        (a.cutoffs n c ≤ (i.val : ℕ∞) →
          γ * (a.units n c).val ≤ sphericalDist ((seq.history n).mark i) c.val ∧
            coveringRadius ((seq.history n).level i.val) c.val ≤ (a.units n c).val) := by
      constructor
      · intro hm
        change (η / upper) * coveringRadius ((seq.history n).level 0) ((seq.history n).mark 0) ≤ _
        rw [hm0, hlev]
        calc
          _ ≤ (η / upper) * (upper * a.r n) :=
            mul_le_mul_of_nonneg_left hmn.2.2.2.1 (div_nonneg hη.le hu.le)
          _ = η * a.r n := by field_simp
          _ ≤ _ := hmn.2.2.2.2 c i.val hi hm
      · intro hm
        have hil : i.val < a.length n := by
          have hh := i.isLt
          have hi' : i.val < (a.length n - 1) + 1 := hh.trans_le (by rw [hlen])
          omega
        have hmi : (seq.history n).mark i = ratIterate f (a.length n - i.val) a.p.val := by
          change ratIterate f ((seq.history n).length - i.val) (seq.history n).source = _
          rw [hsrc]
          exact (congrArg (fun m : ℕ => ratIterate f (m - i.val) a.criticalValue) hlen).trans
            (postcritical_mark a n i.val hil)
        constructor
        · rw [hmi]
          exact hsep (a.length n - i.val) (by omega) (by omega) c
        · rw [hlev]
          exact historyCutoffBounds hsys (a.cutoffs n) (a.units n) hlate.2 c i.val hm
    have hdist := (hgrowth n (a.cutoffs n) (a.units n) hclear z (by rw [he]; exact hz)).2
    rw [hm0, hw] at hdist
    change sphericalDist (ratIterate f (seq.history n).length z) (a.landing n) ≤ _ at hdist
    rw [hlen] at hdist
    have hsym : sphericalDist (a.landing n) (ratIterate f (a.length n - 1) z) =
        sphericalDist (ratIterate f (a.length n - 1) z) (a.landing n) := by
      simpa only [sphericalSpace_dist] using dist_comm (a.landing n) (ratIterate f (a.length n - 1) z)
    rw [hsym]
    exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      hwp.le)
  · have hzero : a.length n - 1 = 0 := by omega
    rw [hzero] at hn hz hland ⊢
    have hy : a.criticalValue = a.landing n := hland
    have hw : a.suffixWidth n = coveringRadius (a.level n 0) a.criticalValue := by
      unfold suffixWidth suffixRadius
      rw [hzero, show ratIterate f 0 = id from rfl, sphereSphericalDeriv_id, mul_one]
    rw [hw, ← hy]
    exact (hempty _ ⟨(n, (a.levels.history n).base + 0), rfl⟩ _ hn z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw ▸ hwp.le))


private theorem flightTargetChart {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) :
    Tendsto a.r (freeFilter u) (𝓝 0) ∧
      ∀ᶠ n in freeFilter u, a.landing n ∈ (sphereCoordinate a.qCoord).source := by
  obtain ⟨lower, upper, ht⟩ := a.target
  haveI : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨n, hn⟩ := ht.exists
  obtain ⟨_, _, hq, _, _, hl, _, _, _, _, _⟩ := hn
  have hR := radius_vanishes a (fun _ => 0) (fun _ => a.q.val)
    (Eventually.of_forall fun _ => a.q_julia)
  have hr : Tendsto a.r (freeFilter u) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht, Metric.tendsto_nhds.mp hR (lower * ε) (mul_pos hl hε)] with n hn hsmall
    rcases hn with ⟨_, _, _, hp, _, _, _, hlo, _, _, _⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hp]
    change lower * a.r n ≤ coveringRadius (a.level n 0) a.q.val at hlo
    rw [Real.dist_eq, sub_zero] at hsmall
    exact lt_of_mul_lt_mul_left (hlo.trans_lt ((le_abs_self _).trans_lt hsmall)) hl.le
  have hz : Tendsto (fun n => (a.r n : ℂ) * a.landingCoords n) (freeFilter u) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hr).mul a.landing_tendsto
  let V := A a.qCoord a.qPhase a.q.val 1
  have hV := (Germs.holomorphic_iff _ _).mp (physicalHolomorphic a.qCoord a.qPhase a.q.val one_pos)
  have hV0 : V 0 = a.q.val := physical_center _ _ _ hq _
  have hcV : ContinuousAt V (0 : ℂ) := (hV.2 0 (mem_univ _)).1
  have hqy : Tendsto (fun n => V ((a.r n : ℂ) * a.landingCoords n)) (freeFilter u) (𝓝 a.q.val) :=
    by simpa only [hV0, Function.comp_def] using (hcV.tendsto.comp hz)
  refine ⟨hr, ?_⟩
  filter_upwards [hqy.eventually ((coordinate_open a.qCoord).mem_nhds hq), a.landing_eq] with n hn he
  change V ((a.r n : ℂ) * a.landingCoords n) ∈ (sphereCoordinate a.qCoord).source at hn
  rw [← he]
  simpa only [V, DiskSpec.A, Complex.ofReal_one, one_mul] using hn

private theorem flightFullConvergence {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (yPhase v : UnitPhase) (c : SphereCoordinate)
    (E : Set S) (hB : IsOpen (pointedKernel E))
    (hdist : ∀ K : Set ℂ, IsCompact K → K ⊆ pointedKernel E →
        ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in freeFilter u,
          let U := a.level n (a.totalLength n)
          let P := A c v (a.source n) (prependedRadius a n)
          ∀ z ∈ K, P z ∈ U ∧ hyperbolicDistance U (a.source n) (P z) ≤ ENNReal.ofReal L)
    (hw : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter u, 0 < a.suffixWidth n ∧
      a.suffixWidth n ≤ C * a.r n) :
    let P := fun n => A c v (a.source n) (prependedRadius a n)
    let Q := fun n => A a.qCoord yPhase (a.landing n) (a.suffixWidth n)
    let H := fun n => ratIterate f (a.totalLength n) ∘ P n
    ∃ F : ℂ → ℂ,
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
        (fun n => (P n ⁻¹' a.level n (a.totalLength n)) ∩ (H n ⁻¹' range (Q n)))
        (fun n => chartInverse univ (Q n) ∘ H n) (pointedKernel E) F := by
  intro P Q H
  obtain ⟨C, hC, hw⟩ := hw
  obtain ⟨hr, hy⟩ := flightTargetChart a
  have hw0 : Tendsto a.suffixWidth (freeFilter u) (𝓝 0) := by
    have hCr : Tendsto (fun n => C * a.r n) (freeFilter u) (𝓝 0) := by simpa using hr.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCr
      (hw.mono fun _ h => h.1.le) (hw.mono fun _ h => h.2)
  obtain ⟨hg, _, _⟩ := prependedGeometry a
  obtain ⟨_, _, hlev⟩ := flightLevels_hyperbolic a
  apply FinalWidthLimit.finite_ultralimit hB
  · filter_upwards [hw, hg] with n hwn hgn
    have hP := physicalHolomorphic c v (a.source n) hgn.2.2.2
    have hH := Germs.holomorphic_comp hP
      (prepended_iterate_holomorphic f (a.totalLength n)) (mapsTo_univ _ _)
    apply coordinateMap_holomorphic (physicalHolomorphic _ _ _ hwn.1)
      (physicalChart_injective _ _ _ _ hwn.1) hH
    exact (hlev n (a.totalLength n)).1.1.preimage
      (continuousOn_univ.mp fun z hz =>
        ((Germs.holomorphic_iff _ _).mp hP).2 z hz |>.1.continuousWithinAt)
  · intro K hK hKB
    obtain ⟨L, hL, hh⟩ := hdist K hK hKB
    obtain ⟨B, hB, hdisp⟩ := flightSuffixDisplacement a L hL.le (hw.mono fun _ h => h.1)
    have hb : ∀ᶠ n in freeFilter u, ∀ z ∈ K,
        sphericalDist (a.landing n) (H n z) ≤ B * a.suffixWidth n := by
      filter_upwards [hh, hg, hdisp] with n hn hgn hdisp
      let j := a.totalLength n
      let i := a.length n - 1
      let k := a.prefixLength n + 1
      have hm : 0 < a.length n := (a.levels.history n).length_pos
      have hj : j = i + k := by dsimp [j, i, k, CriticalFlightData.totalLength]; omega
      have hmap : MapsTo (ratIterate f k) (a.level n j) (a.level n i) := by
        rw [hj, add_comm i k, prepended_preimage]
        exact fun _ hx => hx
      have hmark : ratIterate f k (a.source n) = a.criticalValue := by
        dsimp [k]
        rw [add_comm, iterate_split, hgn.2.2.1]
        rfl
      have hcontract := distance_contract (M := .sphere) (N := .sphere)
        (hlev n j).1 (hlev n i).1
        (holomorphic_restrict (prepended_iterate_holomorphic f k) (hlev n j).1.1 (subset_univ _)) hmap
      intro z hz
      have hzD := (hcontract _ hgn.2.1 _ (hn z hz).1).trans (hn z hz).2
      change hyperbolicDistance (a.level n i) (ratIterate f k (a.source n))
        (ratIterate f k (P n z)) ≤ ENNReal.ofReal L at hzD
      rw [hmark] at hzD
      simpa only [H, comp_apply, show a.totalLength n = i + k from hj, iterate_split] using
        hdisp (ratIterate f k (P n z)) hzD
    let V := fun n => P n '' K
    let J := fun n => ratIterate f (a.totalLength n)
    have hb' : ∀ᶠ n in freeFilter u, ∀ z ∈ V n,
        sphericalDist (a.landing n) (J n z) ≤ B * a.suffixWidth n := by
      filter_upwards [hb] with n hn
      rintro z ⟨w, hw, rfl⟩
      exact hn w hw
    obtain ⟨R, hR, hchart⟩ := FinalWidthLimit.in_width_chart V J hB hw0
      (hw.mono fun _ h => h.1) hy hb' 
    refine ⟨R, hR, ?_⟩
    filter_upwards [hchart, hh, hw] with n hn hh hp
    constructor
    · intro z hz
      obtain ⟨w, _, he⟩ := hn (P n z) (mem_image_of_mem _ hz)
      exact ⟨(hh z hz).1, ⟨w, he⟩⟩
    · intro z hz
      obtain ⟨w, hw, he⟩ := hn (P n z) (mem_image_of_mem _ hz)
      change Q n w = H n z at he
      change chartInverse univ (Q n) (H n z) ∈ disk 0 R
      rw [← he]
      exact (chartInverse_left hp.1 w).symm ▸ hw

private theorem moving_point_limit {l : Filter ℕ} {D : ℕ → Set ℂ} {g : ℕ → ℂ → ℂ}
    {U : Set ℂ} {G : ℂ → ℂ} {z : ℕ → ℂ} {p : ℂ} (hp : p ∈ U)
    (hg : HolomorphicConvergence (M := .plane) (N := .plane) l D g U G)
    (hG : ContinuousAt G p) (hz : Tendsto z l (𝓝 p)) :
    Tendsto (fun n => g n (z n)) l (𝓝 (G p)) ∧ ∀ᶠ n in l, z n ∈ D n := by
  obtain ⟨r, hr, hU⟩ := Metric.isOpen_iff.mp hg.1 p hp
  let K := Metric.closedBall p (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hU
  have hzin : ∀ᶠ n in l, z n ∈ K :=
    hz.eventually (Metric.closedBall_mem_nhds _ (by linarith : 0 < r / 2))
  refine ⟨?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hzin, hg.2.2.2 K hK hKU (ε/2) (by linarith),
      Metric.tendsto_nhds.mp (hG.tendsto.comp hz) (ε/2) (by linarith)] with n hzn hloc han
    have hh := (dist_triangle (g n (z n)) (G (z n)) (G p)).trans_lt (add_lt_add (hloc _ hzn) han)
    linarith
  · filter_upwards [hzin, hg.2.2.1 K hK hKU] with n hn hD
    exact hD hn

private theorem doubleOrder {F T G : ℂ → ℂ} {b : ℂ}
    (hF : AnalyticAt ℂ F 0) (hT : AnalyticAt ℂ T 0) (hG : AnalyticAt ℂ G 0)
    (ht : T 0 = 0) (hg : G 0 = 0) (hdt : deriv T 0 ≠ 0) (hdg : deriv G 0 ≠ 0)
    (hb : b ≠ 0) (hEq : F =ᶠ[𝓝 0] fun z => T (b * G z ^ 2)) :
    F 0 = 0 ∧ DegreeDefsSpec.planeLocalDegree F 0 = 2 := by
  have hf0 : F 0 = 0 := by simpa [hg, ht] using hEq.self_of_nhds
  obtain ⟨t, hat, htn, htf⟩ := hT.analyticOrderAt_eq_natCast.mp
    (hT.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ht hdt)
  obtain ⟨g, hag, hgn, hgf⟩ := hG.analyticOrderAt_eq_natCast.mp
    (hG.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hg hdg)
  let J := fun z => b * G z ^ 2
  have hJ : AnalyticAt ℂ J 0 := analyticAt_const.mul (hG.pow 2)
  have hJ0 : J 0 = 0 := by simp [J, hg]
  have htJ : AnalyticAt ℂ (t ∘ J) 0 :=
    (show AnalyticAt ℂ t (J 0) by rwa [hJ0]).comp hJ
  let factor := fun z => b * g z ^ 2 * t (J z)
  have ha : AnalyticAt ℂ factor 0 := (analyticAt_const.mul (hag.pow 2)).mul htJ
  have hao : analyticOrderAt F 0 = (2 : ℕ) := hF.analyticOrderAt_eq_natCast.mpr
    ⟨factor, ha, mul_ne_zero (mul_ne_zero hb (pow_ne_zero _ hgn)) (by simpa [hJ0] using htn), by
      have hJt : Tendsto J (𝓝 0) (𝓝 0) := by simpa only [hJ0] using hJ.continuousAt.tendsto
      filter_upwards [hEq, hgf, hJt.eventually htf] with z he hg' ht'
      change F z = T (J z) at he
      simp only [sub_zero, pow_one, smul_eq_mul] at ht' hg'
      rw [he, ht']
      simp only [J, factor, hg', sub_zero, smul_eq_mul]
      ring⟩
  refine ⟨hf0, ?_⟩
  change analyticOrderNatAt (fun z => F z - F 0) 0 = 2
  simp [hf0, analyticOrderNatAt, hao]

theorem criticalFlightLimit_conditional
    (regular : criticalFlightRegularSource_type) (square : criticalFlightSquareScales_type)
    (suffix : criticalFlightSuffixLimit_type) : criticalFlightLimit_type := by
  intro d f u a yPhase
  haveI : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨c, v, ω, hc, hfield, ε, G, hε, hG0, huG, hG, _⟩ := prependedLimit a
  refine ⟨c, v, ω, hc, hfield, ?_⟩
  intro E hE he
  obtain ⟨hzero, hB, hdist⟩ := flightCompactSource a c v E hc hE he
  have hB0 : (0 : ℂ) ∈ pointedKernel E := mem_connectedComponentIn hzero
  obtain ⟨k, hk⟩ := coordinate_exists a.criticalValue
  let vp : UnitPhase := ⟨1, norm_one⟩
  obtain ⟨hw, ⟨R, hR, T, hT, _, hT0, hderT⟩, _, _⟩ := suffix a k vp yPhase hk
  obtain ⟨b, hb, hK⟩ := criticalFlightQuadraticLimit_conditional regular square a k vp hk
  obtain ⟨F, hF⟩ := flightFullConvergence a yPhase v c E hB hdist hw
  refine ⟨hzero, F, hF, ?_⟩
  have h0G : (0 : ℂ) ∈ disk 0 ε := Metric.mem_ball_self hε
  have h0T : (0 : ℂ) ∈ disk 0 R := Metric.mem_ball_self hR
  have analytic_at {W : Set ℂ} {g : ℂ → ℂ}
      (h : Holomorphic (M := .plane) (N := .plane) W g) {p : ℂ} (hp : p ∈ W) :
      AnalyticAt ℂ g p :=
    (show DifferentiableOn ℂ g W from fun z hz => (h.2 z hz).differentiableWithinAt).analyticOnNhd h.1 p hp
  have haG := analytic_at (holomorphicLimit hG) h0G
  have haT := analytic_at (holomorphicLimit hT) h0T
  have haF := analytic_at (holomorphicLimit hF) hB0
  have hG' : deriv G 0 ≠ 0 := by
    have hd := degree_one_of_injOn (holomorphicLimit hG) huG.2 h0G
    by_contra h
    have hdeg := Germs.derivative_order (M := .plane) (N := .plane) () ()
      (holomorphicLimit hG) (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) Metric.isOpen_ball huG.2)
      h0G trivial trivial
    have hc := hdeg.2.mpr h
    exact (lt_irrefl (1 : ℕ)) (hd ▸ hc.2)
  refine doubleOrder haF haT haG hT0 hG0 (fun h => by simp [h] at hderT) hG' hb ?_
  have hJ : ContinuousAt (fun z => b * G z ^ 2) 0 :=
    continuousAt_const.mul (haG.continuousAt.pow 2)
  have hJ0 : b * G 0 ^ 2 ∈ disk 0 R := by simpa [hG0] using h0T
  filter_upwards [hB.mem_nhds hB0, Metric.isOpen_ball.mem_nhds h0G,
    hJ (Metric.isOpen_ball.mem_nhds hJ0)] with z hz hzG hzT
  have pwise {U : Set ℂ} {g : ℕ → ℂ → ℂ} {D : ℕ → Set ℂ} {G₀ : ℂ → ℂ}
      (h : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) D g U G₀)
      (hz : z ∈ U) : Tendsto (fun n => g n z) (freeFilter u) (𝓝 (G₀ z)) :=
    Metric.tendsto_nhds.mpr fun δ hδ =>
      (h.2.2.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz) δ hδ).mono
        fun _ hn => hn z (mem_singleton z)
  obtain ⟨hKg, hKgD⟩ := moving_point_limit (mem_univ (G z)) hK
    (continuousAt_const.mul (continuous_id.continuousAt.pow 2)) (pwise hG hzG)
  have hzT' : b * G z ^ 2 ∈ disk 0 R := hzT
  obtain ⟨hTkg, _⟩ := moving_point_limit hzT' hT
    (analytic_at (holomorphicLimit hT) hzT').continuousAt hKg
  apply tendsto_nhds_unique (pwise hF hz)
  apply hTkg.congr'
  have hGd := hG.2.2.1 {z} isCompact_singleton (singleton_subset_iff.mpr hzG)
  filter_upwards [hGd, hKgD] with n hn hk
  let P := A c v (a.source n) (prependedRadius a n)
  let W := A a.pCoord a.pPhase a.p.val (a.sourceRadius n)
  let V := A k vp a.criticalValue (a.suffixRadius n)
  let Q := A a.qCoord yPhase (a.landing n) (a.suffixWidth n)
  let g := chartInverse univ W (ratIterate f (a.prefixLength n) (P z))
  let k₀ := chartInverse univ V (f.val (W g))
  have hg : W g = ratIterate f (a.prefixLength n) (P z) :=
    chartInverse_right (by
      have hzD : ratIterate f (a.prefixLength n) (P z) ∈ LimitSpec.chartInverseDomain univ W :=
        hn (mem_singleton z)
      simpa only [LimitSpec.chartInverseDomain, image_univ] using hzD)
  have hk₀ : V k₀ = f.val (W g) := chartInverse_right hk
  change chartInverse univ Q (ratIterate f (a.length n - 1) (V k₀)) =
    chartInverse univ Q (ratIterate f (a.totalLength n) (P z))
  rw [hk₀, hg]
  have hm : 0 < a.length n := (a.levels.history n).length_pos
  have hN : a.totalLength n = (a.length n - 1) + (1 + a.prefixLength n) := by
    dsimp [CriticalFlightData.totalLength]
    omega
  rw [hN, iterate_split, iterate_split]
  rfl

end YeChenII

theorem _root_.«YeChenII».«criticalFlightLimit» : _root_.«YeChenII».«HiFlightLimitSpec».«criticalFlightLimit_type» :=
  @_root_.«YeChenII».«criticalFlightLimit_conditional» (@_root_.«YeChenII».«criticalFlightRegularSource») (@_root_.«YeChenII».«criticalFlightSquareScales») (@_root_.«YeChenII».«criticalFlightSuffixLimit»)
theorem _root_.«YeChenII».«criticalFlightQuadraticLimit» : _root_.«YeChenII».«HiFlightLimitSpec».«criticalFlightQuadraticLimit_type» :=
  @_root_.«YeChenII».«criticalFlightQuadraticLimit_conditional» (@_root_.«YeChenII».«criticalFlightRegularSource») (@_root_.«YeChenII».«criticalFlightSquareScales»)
