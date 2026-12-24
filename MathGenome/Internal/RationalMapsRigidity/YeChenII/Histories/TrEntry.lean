import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrEntry
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTargetMargin
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWidthLimit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Mark
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrPositive
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrSmall
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.MetricSpace.Closeds

open Filter Set Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open DiskSpec LimitSpec HiSourceCompactSpec HiLevelSequenceSpec HiWidthLimitSpec
open CompactConvergenceSpec KerneldefsSpec HiRescaledSpec

namespace HistoryEntry

set_option linter.style.haveILetI false

open private sphericalSpace sphericalSpace_dist
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sourceRadius_pos sourceRadius_tendsto sourceKernel_geometry level_mem_family
  final_chart_right_inv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
open private scaledChart_continuous scaledChart_surjective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance
open private thicknessData from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private FinalWidth.backward from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrGrowth
open private FinalWidthLimit.width_eq FinalWidthLimit.finite_ultralimit
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWidthLimit
open private physical_center physical_derivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private physicalChart_injective sphericalDist_nonneg from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private physicalHolomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem kernelData {d : ℕ} {f : RatdefsSpec.Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (c : ℕ → SphereCoordinate) (p : ℕ → UnitPhase)
    (hc : ∀ n, (data.history n).source ∈ (sphereCoordinate (c n)).source) :
    ∃ E, SourceKernelData data c p E := by
  letI := sphericalSpace
  let G (n : ℕ) : TopologicalSpace.NonemptyCompacts S := {
    carrier := scaledComplement (c n) (p n) (data.history n).source
      (sourceRadius (data.history n)) (sourceLevel (data.history n))
    isCompact' := by
      have h := (thicknessData data.uniform_thickness).choose_spec.2 _
        (level_mem_family data n (data.history n).length)
      exact (h.1.1.isClosed_compl.preimage
        (scaledChart_continuous _ _ _ (sourceRadius_pos data n))).isCompact
    nonempty' := by
      have h := (thicknessData data.uniform_thickness).choose_spec.2 _
        (level_mem_family data n (data.history n).length)
      exact h.2.1.preimage (scaledChart_surjective _ _ _ (sourceRadius_pos data n)) }
  let E := (u.val.map G).lim
  have hlim : Tendsto G (freeFilter u) (𝓝 E) := (u.val.map G).le_nhds_lim
  refine ⟨E, hc, E.isCompact.isClosed, ?_⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hn
  have hf : Metric.hausdorffEDist (G n : Set S) (E : Set S) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (G n).nonempty E.nonempty
      (G n).isCompact.isBounded E.isCompact.isBounded
  constructor
  · intro x hx
    simpa only [sphericalSpace_dist] using Metric.exists_dist_lt_of_hausdorffDist_lt hx hn hf
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hx hn hf
    exact ⟨y, hy, by simpa only [dist_comm y x, sphericalSpace_dist] using hxy⟩

private theorem prefixLimit {d : ℕ} {f : RatdefsSpec.Rat d} {u : FreeUltrafilter}
    (h : RescaledHistory f u) {P Q : ℕ → ℂ → S}
    (he : ∀ᶠ n in freeFilter u, P n = HiRescaledSpec.RescaledHistory.sourceChart h n ∧
      Q n = HiRescaledSpec.RescaledHistory.terminalChart h n)
    (hconv : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun n => finalCoordinateDomain (h.levels.history n) (P n) (Q n))
      (fun n => finalCoordinateMap (h.levels.history n) (P n) (Q n))
      (HiRescaledSpec.RescaledHistory.kernel h) h.F) :
    HasRescaledPrefixLimit (RescaledLag.zero h) h.F := by
  letI : (freeFilter u).NeBot := u.val.neBot
  refine ⟨holomorphicLimit hconv, ⟨fun _ => 0, Eventually.of_forall fun _ => Nat.zero_le _⟩,
    rfl, ?_, ?_⟩
  · intro K hK hKB
    filter_upwards [hconv.2.2.1 K hK hKB, he] with n hn ⟨hP, hQ⟩
    intro z hz
    simpa [HiRescaledSpec.RescaledHistory.prefixDomain, HiRescaledSpec.RescaledHistory.physicalPrefix, hP, hQ]
      using (hn hz).2
  · intro K hK hKB ε hε
    filter_upwards [hconv.2.2.2 K hK hKB ε hε, he] with n hn ⟨hP, hQ⟩
    intro z hz
    simpa [HiRescaledSpec.RescaledHistory.prefix, HiRescaledSpec.RescaledHistory.physicalPrefix, finalCoordinateMap, GermSpec.distance, hP, hQ]
      using hn z hz

private theorem nonconstant_of_deriv {F : ℂ → ℂ} {B : Set ℂ}
    (hB : IsOpen B) (h0 : 0 ∈ B) (hF : deriv F 0 ≠ 0) :
    ∃ z ∈ B, ∃ w ∈ B, F z ≠ F w := by
  by_contra! h
  apply hF
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ B := hB.mem_nhds h0
  have he : F =ᶠ[𝓝 0] fun _ => F 0 := hb.mono fun z hz => h z hz 0 h0
  rw [he.deriv_eq, deriv_const]

private theorem referenceAtZero {d : ℕ} {f : RatdefsSpec.Rat d}
    (h : LevelHistory f) (cS cT : SphereCoordinate) (pS pT : UnitPhase)
    (q : S) (r : ℝ) (z : ℂ)
    (hS : h.source ∈ (sphereCoordinate cS).source)
    (hq : q ∈ (sphereCoordinate cT).source) (hr : 0 < r)
    (hρ : 0 < sourceRadius h) (hz : A cT pT q r z = h.mark 0) :
    let P := A cS pS h.source (sourceRadius h)
    let Q := A cT pT q r
    let D := finalCoordinateDomain h P Q
    let G := finalCoordinateMap h P Q
    IsOpen (sourceLevel h) →
    HolomorphicOn D G ∧ G 0 = z ∧ h.width (Fin.last h.length) / r ≤ ‖deriv G 0‖ := by
  intro P Q D G hU
  have hP : GermSpec.Holomorphic (M := .plane) (N := .sphere) univ P := physicalHolomorphic _ _ _ hρ
  have hQ : GermSpec.Holomorphic (M := .plane) (N := .sphere) univ Q := physicalHolomorphic _ _ _ hr
  change Q z = h.mark 0 at hz
  let F := RatdefsSpec.ratIterate f h.length
  have hFP : GermSpec.Holomorphic (M := .plane) (N := .sphere) univ (F ∘ P) :=
    Germs.holomorphic_comp (P := .sphere) hP (iterate_holomorphic f h.length) (mapsTo_univ _ _)
  have hInj : Injective Q := physicalChart_injective _ _ _ _ hr
  have hInv : GermSpec.Holomorphic (M := .sphere) (N := .plane) (range Q) (chartInverse univ Q) := by
    rw [← image_univ]
    exact inverse_holomorphic hQ hInj.injOn
  have hcontP : Continuous P := continuous_iff_continuousAt.mpr fun v =>
    ((Germs.holomorphic_iff _ _).mp hP).2 v (mem_univ v) |>.1
  have hcontFP : Continuous (F ∘ P) := continuous_iff_continuousAt.mpr fun v =>
    ((Germs.holomorphic_iff _ _).mp hFP).2 v (mem_univ v) |>.1
  have hD : IsOpen D := (hU.preimage hcontP).inter
    (((Germs.holomorphic_iff _ _).mp hInv).1.preimage hcontFP)
  have hG : HolomorphicOn D G :=
    Germs.holomorphic_comp (P := .plane)
      (holomorphic_restrict hFP hD (subset_univ _)) hInv (fun _ hv => hv.2)
  have hP0 : P 0 = h.source := physical_center _ _ _ hS _
  have hF0 : F (P 0) = h.mark 0 := by
    rw [hP0]
    rfl
  have h0 : (0 : ℂ) ∈ D := by
    refine ⟨?_, ⟨z, hz.trans hF0.symm⟩⟩
    change P 0 ∈ sourceLevel h
    rw [hP0]
    exact h.source_mem_level
  have hG0 : G 0 = z := by
    change Function.invFunOn Q univ (F (P 0)) = z
    rw [hF0, ← hz]
    exact hInj.injOn.leftInvOn_invFunOn (mem_univ _)
  refine ⟨hG, hG0, ?_⟩
  have hQG := Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
    hG hQ (mapsTo_univ _ _)
  have he : EqOn (Q ∘ G) (F ∘ P) D := fun _ hv => final_chart_right_inv h hv
  have hder : GermSpec.derivativeNorm (M := .plane) (N := .sphere) (Q ∘ G) 0 =
      GermSpec.derivativeNorm (M := .plane) (N := .sphere) (F ∘ P) 0 := by
    refine tendsto_nhds_unique (Germs.derivative_norm_distance_limit hQG h0) ?_
    apply (Germs.derivative_norm_distance_limit hFP (mem_univ 0)).congr'
    filter_upwards [nhdsWithin_le_nhds (hD.mem_nhds h0)] with v hv
    rw [he hv, he h0]
  have hprod := Germs.derivative_norm_comp (M := .plane) (N := .plane) (P := .sphere)
    hG hQ (mapsTo_univ _ _) h0
  have hbase := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere)
    hP (iterate_holomorphic f h.length) (mapsTo_univ _ _) (mem_univ 0)
  have hPder : GermSpec.derivativeNorm (M := .plane) (N := .sphere) P 0 = sourceRadius h := by
    simpa using physical_derivative cS pS h.source hS _ hρ 0
  have hQder : GermSpec.derivativeNorm (M := .plane) (N := .sphere) Q z ≤ r := by
    rw [show GermSpec.derivativeNorm (M := .plane) (N := .sphere) Q z =
      r / (1 + r ^ 2 * ‖z‖ ^ 2) from physical_derivative cT pT q hq r hr z]
    exact div_le_self hr.le (le_add_of_nonneg_right (by positivity))
  change GermSpec.derivativeNorm (M := .plane) (N := .sphere) (F ∘ P) 0 =
    sphereSphericalDeriv F (P 0) * GermSpec.derivativeNorm (M := .plane) (N := .sphere) P 0 at hbase
  rw [hG0, hder, hbase, hP0, hPder] at hprod
  change sphereSphericalDeriv F h.source * sourceRadius h =
    GermSpec.derivativeNorm (M := .plane) (N := .sphere) Q z * ‖deriv G 0‖ at hprod
  apply (div_le_iff₀ hr).2
  calc
    h.width (Fin.last h.length) = sphereSphericalDeriv F h.source * sourceRadius h :=
      (FinalWidthLimit.width_eq h).trans (mul_comm _ _)
    _ = _ := hprod
    _ ≤ ‖deriv G 0‖ * r :=
      (mul_le_mul_of_nonneg_right hQder (norm_nonneg _)).trans_eq (mul_comm _ _)

private theorem coordinateOpen (c : SphereCoordinate) : IsOpen (sphereCoordinate c).source := by
  cases c
  · exact D12Complex.finiteChart_homeomorph.1
  · exact D12Complex.infinityChart_homeomorph.1

private theorem atOrigin {u : FreeUltrafilter} {D : ℕ → Set ℂ} {G : ℕ → ℂ → ℂ}
    {B : Set ℂ} {T : ℂ → ℂ} (h0 : (0 : ℂ) ∈ B)
    (h : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) D G B T) :
    Tendsto (fun n => G n 0) (freeFilter u) (𝓝 (T 0)) ∧
    Tendsto (fun n => deriv (G n) 0) (freeFilter u) (𝓝 (deriv T 0)) := by
  letI : (freeFilter u).NeBot := u.val.neBot
  have pointwise {D' : ℕ → Set ℂ} {G' : ℕ → ℂ → ℂ} {T' : ℂ → ℂ}
      (h' : TendstoLocallyUniformlyOn (freeFilter u) dist D' G' B T') :
      Tendsto (fun n => G' n 0) (freeFilter u) (𝓝 (T' 0)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (h'.2 {0} isCompact_singleton (singleton_subset_iff.mpr h0) ε hε).mono
      fun n hn => hn 0 (mem_singleton 0)
  refine ⟨pointwise h.2.2, ?_⟩
  have hd := coordinateDerivativeConvergence h () () 1
  have hcD (V : Set ℂ) (g : ℂ → ℂ) :
      coordinateDomain (M := .plane) (N := .plane) () () V g = V := by
    ext w
    change (True ∧ w ∈ V ∧ True) ↔ w ∈ V
    simp
  have hcM (g : ℂ → ℂ) : GermSpec.coordinateMap (M := .plane) (N := .plane) () () g = g := rfl
  simp only [hcD, hcM, iteratedDeriv_one] at hd
  exact pointwise hd

open HistorySpec HiTargetDefsSpec CoverdefsSpec CoefficientSpec

set_option maxHeartbeats 1100000 in
private theorem conditionalEntry
    (positive : TrPositiveSpec.rescaledPositiveScale_type)
    (smaller : TrSmallSpec.smallerTerminalScale_type) :
    TrEntrySpec.historyEntryWitness_type := by
  classical
  intro d hd f u data μ cs ct pt xStar q a r α m s z ζ hμ hmark ha hcut htarget hearly
    hchart hz hζ hnear γ hγ hsep
  letI : (freeFilter u).NeBot := u.val.neBot
  let x (n : ℕ) := (data.history n).source
  let y (n : ℕ) := (data.history n).mark 0
  let t (n : ℕ) := (data.history n).width (Fin.last (data.history n).length)
  let ρ (n : ℕ) := sourceRadius (data.history n)
  let Q (n : ℕ) := A ct pt q (r n)
  let ps : UnitPhase := ⟨1, norm_one⟩
  have hρeq (n : ℕ) : (data.history n).radius (Fin.last (data.history n).length) = ρ n := by
    simp [ρ, sourceRadius, sourceLevel, HiLevelSequenceSpec.LevelHistory.radius,
      HiLevelSequenceSpec.LevelHistory.mark, RatdefsSpec.ratIterate]
  have hnear' : ScaleIsBigO (freeFilter u) (fun n => sphericalDist (x n) xStar) ρ := by
    simpa only [hρeq] using hnear
  have hx : Tendsto x (freeFilter u) (𝓝 xStar) := by
    letI := sphericalSpace
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hnear'.2
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hlim : Tendsto (fun n => C * ρ n) (freeFilter u) (𝓝 0) := by
      simpa using (sourceRadius_tendsto data).const_mul C
    filter_upwards [hC, hlim.eventually_lt_const hε] with n hn hlt
    rw [sphericalSpace_dist]
    rw [Real.norm_eq_abs, abs_of_nonneg (sphericalDist_nonneg _ _),
      Real.norm_eq_abs, abs_of_pos (sourceRadius_pos data n)] at hn
    exact hn.trans_lt hlt
  have hxs : ∀ᶠ n in freeFilter u, x n ∈ (sphereCoordinate cs).source :=
    hx.eventually ((coordinateOpen cs).mem_nhds hmark.1)
  let c (n : ℕ) : SphereCoordinate :=
    if x n ∈ (sphereCoordinate cs).source then cs
    else if x n = sphereInfty then .reciprocal else .finite
  have hc : ∀ n, x n ∈ (sphereCoordinate (c n)).source := by
    intro n
    by_cases h : x n ∈ (sphereCoordinate cs).source
    · simpa only [c, ite_eq_left h] using h
    · by_cases hi : x n = sphereInfty
      · simp only [c, ite_eq_right h, hi]
        exact OnePoint.infty_ne_coe 0
      · simp only [c, ite_eq_right h, ite_eq_right hi]
        exact hi
  have hcE : c =ᶠ[freeFilter u] fun _ => cs := hxs.mono fun _ hn => ite_eq_left hn
  obtain ⟨E, hker⟩ := kernelData data c (fun _ => ps) hc
  let B := pointedKernel E
  have hgeom := sourceKernel_geometry hker
  have hB : IsOpen B := hgeom.2.1.2.1
  have h0 : (0 : ℂ) ∈ B := mem_connectedComponentIn hgeom.1
  let P := sourceChart data c (fun _ => ps)
  have hfield := lebesgueMark_blowup (freeFilter u) cs ps μ xStar a hμ.2 hmark ha
    x ρ hxs (sourceRadius_tendsto data) hnear'
  let ω : UnitPhase := ⟨beltramiPullValue (ps : ℂ) a, by
    change ‖CoefficientSpec.beltramiPullValue 1 a‖ = 1
    simpa [CoefficientSpec.beltramiPullValue] using ha⟩
  have hζα : ‖ζ‖ < α := by simpa [DiskSpec.disk, dist_zero_right] using hζ
  have hzα : ∀ᶠ n in freeFilter u, z n ∈ disk 0 α :=
    hz.eventually (Metric.isOpen_ball.mem_nhds hζ)
  have htarget' := htarget
  obtain ⟨L, U, hLU⟩ := htarget'
  obtain ⟨_, hn₀⟩ := hLU.exists
  rcases hn₀ with ⟨hqC, hqJ, hqc, _, hα, hL, hU, _⟩
  have hr : ∀ᶠ n in freeFilter u, 0 < r n := hLU.mono fun _ hn => hn.2.2.2.1
  have hposTarget : PositiveTarget data q ct pt r α := by
    refine ⟨hqJ, hqC, hqc, hα, ⟨⟨?_, ?_⟩, hr, ?_⟩, U, hU, ?_⟩
    · filter_upwards [hLU] with n hn
      rcases hn with ⟨_, _, _, hrn, _, _, _, hl, _, _, _⟩
      exact (mul_pos hL hrn).trans_le hl
    · apply Asymptotics.isBigO_iff.mpr
      refine ⟨1 / L, ?_⟩
      filter_upwards [hLU] with n hn
      rcases hn with ⟨_, _, _, hrn, _, _, _, hl, _, _, _⟩
      rw [Real.norm_eq_abs, abs_of_pos hrn, Real.norm_eq_abs,
        abs_of_pos ((mul_pos hL hrn).trans_le hl), one_div_mul_eq_div]
      exact (le_div_iff₀ hL).mpr (by rwa [mul_comm])
    · apply Asymptotics.isBigO_iff.mpr
      refine ⟨U, ?_⟩
      filter_upwards [hLU] with n hn
      rcases hn with ⟨_, _, _, hrn, _, _, _, hl, hu, _, _⟩
      rwa [Real.norm_eq_abs, abs_of_pos ((mul_pos hL hrn).trans_le hl),
        Real.norm_eq_abs, abs_of_pos hrn]
    · filter_upwards [hLU, hzα, hchart] with n hn hzn hch
      rcases hn with ⟨_, _, _, _, _, _, _, _, _, hsub, hb⟩
      exact ⟨fun v hv => ⟨hsub ⟨v, hv, rfl⟩, (hb _ ⟨v, hv, rfl⟩).2⟩, z n, hzn, hch⟩
  obtain ⟨hr0, hrefBounds⟩ := levelHistoryFinalBounded data c (fun _ => ps) E q ct pt r α hker hposTarget
  have hy : Tendsto y (freeFilter u) (𝓝 q) := by
    letI := sphericalSpace
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hlim : Tendsto (fun n => r n * α) (freeFilter u) (𝓝 0) := by simpa using hr0.mul_const α
    filter_upwards [hr, hchart, hzα, hlim.eventually_lt_const hε] with n hrn hn hzn hlt
    have hnorm : ‖z n‖ ≤ α := (show ‖z n‖ < α by simpa [DiskSpec.disk, dist_zero_right] using hzn).le
    change DiskSpec.A ct pt q (r n) (z n) = y n at hn
    rw [dist_comm, sphericalSpace_dist, ← hn]
    exact (lt_of_eq_of_lt (physicalChart_dist ct pt q hqc (r n) hrn (z n))) (
      (Real.arctan_le_self (mul_nonneg hrn.le (norm_nonneg _))).trans_lt
        ((mul_le_mul_of_nonneg_left hnorm hrn.le).trans_lt hlt))
  have hyCoord : ∀ᶠ n in freeFilter u, y n ∈ (sphereCoordinate ct).source :=
    hy.eventually ((coordinateOpen ct).mem_nhds hqc)
  obtain ⟨_, upper, η₀, _, _, hη₀, hmargin⟩ :=
    transferTargetMargin data ct pt q r α m y z ζ htarget hearly hchart hz hζ
  obtain ⟨η, hη, hclearWidth⟩ :=
    transferTargetHistoryClearance data ct pt q r α m s y z ζ htarget hcut hearly
      hchart hz hζ γ hγ
  have hcW := (hclearWidth.and hsep).mono fun n ⟨hw, hs⟩ =>
    hw (FinalWidth.backward data hd n) rfl hs
  have ht : ∀ᶠ n in freeFilter u, 0 < t n := hcW.mono fun _ hn => hn.2.1
  have htupper : ∀ᶠ n in freeFilter u, t n ≤ upper * r n :=
    (hcW.and hmargin).mono fun _ ⟨hn, hm⟩ => hn.2.2.trans hm.2.2.2.1
  have hwidthClear := hcW.mono fun _ hn => hn.1.2.2
  obtain ⟨_, _, _, T, hT, _, _, hTder, _⟩ :=
    levelHistoryWidthLimit f hd data c (fun _ => ct) (fun _ => ps) (fun _ => pt)
      E m s η γ hker hyCoord hη hγ hwidthClear
  let H (terminal : RescaledTerminal) (F : ℂ → ℂ) : RescaledHistory f u :=
    ⟨data, μ, s, m, cs, ps, ct, pt, q, r, α, terminal, E, F, ω⟩
  have hρH (terminal F n) : HiRescaledSpec.RescaledHistory.sourceScale (H terminal F) n = ρ n := hρeq n
  have hP (terminal F) : ∀ᶠ n in freeFilter u, P n = HiRescaledSpec.RescaledHistory.sourceChart (H terminal F) n := by
    filter_upwards [hcE] with n hn
    simp only [P, HiSourceCompactSpec.sourceChart, HiRescaledSpec.RescaledHistory.sourceChart, hρH, hn, H, ρ]
  have hcommon (terminal : RescaledTerminal) (F : ℂ → ℂ)
      (hlim : HasRescaledPrefixLimit (RescaledLag.zero (H terminal F)) F)
      (hder : deriv F 0 ≠ 0) : HasRescaledHistory (H terminal F) := by
    refine ⟨hμ, hcut, ⟨xStar, hmark.1, hx, ?_⟩, ⟨hker.2.1, hgeom.1, ?_⟩, ?_,
      htarget, hlim, nonconstant_of_deriv hB h0 hder, 0, h0, hder, γ, hγ, ?_⟩
    · exact hxs.mono fun n hn => ⟨hn, by rw [hρH]; exact sourceRadius_pos data n⟩
    · intro ε hε
      filter_upwards [hker.2.2 ε hε, hcE] with n hn hcn
      simpa [H, HiRescaledSpec.RescaledHistory.sourceScale, hcn, sourceRadius, sourceLevel,
        HiLevelSequenceSpec.LevelHistory.radius, HiLevelSequenceSpec.LevelHistory.mark,
        RatdefsSpec.ratIterate] using hn
    · simpa only [HiRescaledSpec.RescaledHistory.sourceChart, hρH, H, ω] using hfield
    · filter_upwards [hxs, hsep] with n hxn hsn
      intro l _ hl a'
      change l < (data.history n).length at hl
      let i : Fin ((data.history n).length + 1) :=
        ⟨(data.history n).length - l, by omega⟩
      have hi : 1 ≤ i.val := by dsimp [i]; omega
      have heq : (data.history n).mark i = RatdefsSpec.ratIterate f l (x n) := by
        change RatdefsSpec.ratIterate f ((data.history n).length -
          ((data.history n).length - l)) (x n) = _
        rw [Nat.sub_sub_self hl.le]
      change γ * (s n a').val ≤ sphericalDist
        (RatdefsSpec.ratIterate f l (A cs ps (x n) (HiRescaledSpec.RescaledHistory.sourceScale (H terminal F) n) 0)) a'.val
      have hcenter : A cs ps (x n) (HiRescaledSpec.RescaledHistory.sourceScale (H terminal F) n) 0 = x n :=
        physical_center cs ps (x n) hxn _
      rw [hcenter, ← heq]
      exact hsn i hi a'
  -- The final-width chart has a regular limit at zero, so a smaller terminal scale is impossible.
  have hnotSmall : ¬ Asymptotics.IsLittleO (freeFilter u) t r := by
    intro hsmall
    let terminal := RescaledTerminal.smallerScale ct pt y t 0
    let h := H terminal T
    have hlim : HasRescaledPrefixLimit (RescaledLag.zero h) T :=
      prefixLimit h ((hP terminal T).mono fun _ hn => ⟨hn, rfl⟩) hT
    apply smaller (h := h)
    refine ⟨hcommon terminal T hlim (fun he => by simp [he] at hTder),
      hqc, ?_, ⟨hr, hsmall⟩, Or.inl rfl, η₀, hη₀, ?_⟩
    · filter_upwards [hyCoord, hchart, hzα, ht] with n hyc hch hzn hp
      exact ⟨hyc, ⟨z n, Metric.ball_subset_closedBall hzn, hch⟩, hp⟩
    · exact hmargin.mono fun _ hn a' i hi _ him => hn.2.2.2.2 a' i hi him
  rw [Asymptotics.isLittleO_iff] at hnotSmall
  push Not at hnotSmall
  obtain ⟨b, hb, hnot⟩ := hnotSmall
  have hlow : ∀ᶠ n in freeFilter u, b * r n ≤ t n := by
    have hnot' := (Ultrafilter.eventually_not (f := u.val)).mpr hnot
    filter_upwards [hnot', hr, ht] with n hn hrn htn
    rw [Real.norm_eq_abs, abs_of_pos hrn, Real.norm_eq_abs, abs_of_pos htn] at hn
    exact (not_not.mp hn).le
  have hcomparable : ScalesComparable (freeFilter u) t r := by
    refine ⟨⟨hr, Asymptotics.isBigO_iff.mpr ⟨upper, ?_⟩⟩, ht,
      Asymptotics.isBigO_iff.mpr ⟨1 / b, ?_⟩⟩
    · filter_upwards [htupper, hr, ht] with n hn hrn htn
      simpa only [Real.norm_eq_abs, abs_of_pos hrn, abs_of_pos htn] using hn
    · filter_upwards [hlow, hr, ht] with n hn hrn htn
      rw [Real.norm_eq_abs, abs_of_pos hrn, Real.norm_eq_abs, abs_of_pos htn, one_div_mul_eq_div]
      exact (le_div_iff₀ hb).mpr (by rwa [mul_comm])
  -- In the reference chart the lower width bound preserves the derivative at the landing.
  have hreference : ∀ᶠ n in freeFilter u,
      let D := finalCoordinateDomain (data.history n) (P n) (Q n)
      let G := finalCoordinateMap (data.history n) (P n) (Q n)
      HolomorphicOn D G ∧ G 0 = z n ∧ b ≤ ‖deriv G 0‖ := by
    filter_upwards [hr, hchart, hlow] with n hrn hzn hbn
    have hU := ((thicknessData data.uniform_thickness).choose_spec.2 _
      (level_mem_family data n (data.history n).length)).1.1
    obtain ⟨hh, hval, hder⟩ := referenceAtZero (data.history n) (c n) ct ps pt
      q (r n) (z n) (hc n) hqc hrn (sourceRadius_pos data n) hzn hU
    exact ⟨hh, hval, ((le_div_iff₀ hrn).mpr hbn).trans hder⟩
  obtain ⟨F, hF⟩ := FinalWidthLimit.finite_ultralimit hB (hreference.mono fun _ hn => hn.1) hrefBounds
  obtain ⟨hval, hder⟩ := atOrigin h0 hF
  have hF0 : F 0 = ζ := tendsto_nhds_unique hval (hz.congr' (hreference.mono fun _ hn => hn.2.1.symm))
  have hFder : deriv F 0 ≠ 0 := by
    have hnorm : b ≤ ‖deriv F 0‖ := ge_of_tendsto hder.norm (hreference.mono fun _ hn => hn.2.2)
    intro he
    simp only [he, norm_zero] at hnorm
    exact hb.not_ge hnorm
  let h := H .positiveScale F
  have hlim : HasRescaledPrefixLimit (RescaledLag.zero h) F :=
    prefixLimit h ((hP .positiveScale F).mono fun _ hn => ⟨hn, rfl⟩) hF
  have hpos : IsPositiveRescaledHistory h := by
    refine ⟨hcommon .positiveScale F hlim hFder, rfl, ?_, hearly⟩
    change ‖F 0‖ < α
    exact hF0.symm ▸ hζα
  have hnearH : ScaleIsBigO (freeFilter u) (fun n => sphericalDist (h.levels.history n).source xStar)
      (HiRescaledSpec.RescaledHistory.sourceScale h) := by
    change ScaleIsBigO (freeFilter u) (fun n => sphericalDist (x n) xStar)
      (fun n => HiRescaledSpec.RescaledHistory.sourceScale (H .positiveScale F) n)
    simpa only [hρH] using hnear'
  exact ⟨hcomparable, (positive hpos).2.2.2 xStar hnearH⟩

end HistoryEntry

/-- Corollary 15.1, conditional on the two rescaled terminal-scale propositions. -/
theorem historyEntryWitness_conditional :
    TrPositiveSpec.rescaledPositiveScale_type →
    TrSmallSpec.smallerTerminalScale_type →
    TrEntrySpec.historyEntryWitness_type :=
  HistoryEntry.conditionalEntry

/-- Corollary 15.1. The final width is comparable to the target scale and
there is a strong inverse witness at the actual history length. -/
theorem historyEntryWitness : TrEntrySpec.historyEntryWitness_type :=
  historyEntryWitness_conditional YeChenII.rescaledPositiveScale YeChenII.smallerTerminalScale

end YeChenII
