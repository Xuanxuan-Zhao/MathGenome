import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndAccess
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbSeparated
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.TermNoidentity
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAccessLimit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbSeparated
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.TermNoidentity
noncomputable section

open Filter Set Function MeasureTheory
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open DiskSpec CoefficientSpec FieldsSpec RatdefsSpec DynSpec DegreeDefsSpec
open LimitSpec HistorySpec LeveldefsSpec GermSpec ChangeSpec
open CompactConvergenceSpec CoefficientLawsSpec BaseTransportSpec IndAccessSpec

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private physicalChart_holomorphic physicalChart_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private iterate_mem_of_preimage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private componentwiseNonconstant_of_injOn inverse_holomorphic from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private localL1_unique from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private coefficientDeriv_of_mem coefficientDeriv_of_not_mem from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CoefficientLaws

private theorem accessChart_holomorphic (c : SphereCoordinate) (u : UnitPhase)
    (p : S) {w : ℝ} (hw : 0 < w) :
    Holomorphic (M := .plane) (N := .sphere) univ (A c u p w) :=
  ⟨isOpen_univ, fun x _ => physicalChart_holomorphic c u p w hw x⟩

private theorem accessChart_univalent (c : SphereCoordinate) (u : UnitPhase)
    (p : S) {w : ℝ} (hw : 0 < w) : PlaneSphereUnivalentOn univ (A c u p w) :=
  ⟨accessChart_holomorphic c u p hw, (physicalChart_injective c u p w hw).injOn⟩

private theorem criticalClearance {d : ℕ} {f : Rat d} {z : S} {δ : ℝ} (hd : 2 ≤ d)
    (hsep : ∀ n c, c ∈ criticalSet univ f.val → δ ≤ sphericalDist (ratIterate f n z) c) :
    ∀ n, δ ≤ sphericalDistToSet (ratIterate f n z) (criticalSet univ f.val) := by
  intro n
  have hn : (criticalSet univ f.val).Nonempty := by
    obtain ⟨p, q, _, hp, _⟩ := rat_exists_two_critical hd f
    exact ⟨p, hp⟩
  exact le_csInf (hn.image _) (by rintro _ ⟨c, hc, rfl⟩; exact hsep n c hc)

private theorem pullReturnBack {d : ℕ} (f : Rat d) {l : Filter ℕ} [l.NeBot]
    {Y C : ℕ → ℂ → S} {F : ℕ → ℂ → ℂ} {T : ℂ → ℂ}
    {B V W : Set ℂ} {j : ℕ → ℕ}
    (hF : HolomorphicConvergence (M := .plane) (N := .plane) l (fun _ => B) F B T)
    (hinj : InjOn T B) (hFi : ∀ n, InjOn (F n) B)
    (hYF : ∀ n, EqOn (C n ∘ F n) (Y n) B)
    (hY : ∀ n, InjOn (Y n) B) (hV : V ⊆ B) (hW : IsOpen W) (hTW : MapsTo T V W)
    (hret : ∀ ε > 0, ∀ᶠ n in l, ∀ x ∈ W, ∃ y : ℂ,
      C n y = ratIterate f (j n) (C n x) ∧ dist y x < ε) :
    TendstoLocallyUniformlyOn l dist
      (fun n => RtIdentityDataSpec.identityReturnDomain f B (Y n) (j n))
      (fun n => RtIdentityDataSpec.identityReturnMap f B (Y n) (j n)) V id := by
  let I := fun n => chartInverse B (F n)
  let J := chartInverse B T
  have hI := inverseOnCompacta hF hinj (Eventually.of_forall hFi)
  have hJ := (Germs.holomorphic_iff (M := .plane) (N := .plane) (T '' B) J).mp (holomorphicLimit (M := .plane) (N := .plane) hI)
  have hT := (Germs.holomorphic_iff (M := .plane) (N := .plane) B T).mp (holomorphicLimit (M := .plane) (N := .plane) hF)
  have hb (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in l, ∀ x ∈ K, ∃ u ∈ B, Y n u = ratIterate f (j n) (Y n x) ∧
        dist u x < ε := by
    let L := T '' K
    have hL : IsCompact L := hK.image_of_continuousOn
      (fun x hx => (hT.2 x (hV (hKV hx))).1.continuousWithinAt)
    have hLB : L ⊆ T '' B := image_mono (hKV.trans hV)
    have hLW : L ⊆ W := image_subset_iff.mpr (hTW.mono_left hKV)
    obtain ⟨a, ha, haL⟩ := hL.exists_cthickening_subset_open (hJ.1.inter hW)
      (subset_inter hLB hLW)
    obtain ⟨b, hb, hbL⟩ := Metric.mem_uniformity_dist.mp
      (hL.uniformContinuousAt_of_continuousAt J (fun y hy => (hJ.2 y (hLB hy)).1)
        (Metric.dist_mem_uniformity (half_pos hε)))
    let δ := min a b / 2
    have hδ : 0 < δ := half_pos (lt_min ha hb)
    have hδa : δ ≤ a := (half_le_self (le_of_lt (lt_min ha hb))).trans (min_le_left _ _)
    filter_upwards [hF.2.2.2 K hK (hKV.trans hV) δ hδ, hret δ hδ,
      hI.2.2.1 _ (hL.cthickening (r := a)) (haL.trans inter_subset_left),
      hI.2.2.2 _ (hL.cthickening (r := a)) (haL.trans inter_subset_left) _ (half_pos hε)]
      with n hFn hrn hIn hId x hx
    have hxB := hV (hKV hx)
    have hxL : T x ∈ L := mem_image_of_mem T hx
    have hFna : F n x ∈ Metric.cthickening a L :=
      Metric.mem_cthickening_of_dist_le _ _ _ _ hxL ((hFn x hx).le.trans hδa)
    obtain ⟨y, hy, hyx⟩ := hrn _ (haL hFna).2
    have hyclose : dist y (T x) < min a b := by
      calc
        dist y (T x) ≤ dist y (F n x) + dist (F n x) (T x) := dist_triangle _ _ _
        _ < δ + δ := add_lt_add hyx (hFn x hx)
        _ = min a b := by dsimp [δ]; ring
    have hyL : y ∈ Metric.cthickening a L :=
      Metric.mem_cthickening_of_dist_le _ _ _ _ hxL (hyclose.le.trans (min_le_left _ _))
    have hyimg := hIn hyL
    have huB : I n y ∈ B := invFunOn_mem hyimg
    have hu : F n (I n y) = y := invFunOn_eq hyimg
    refine ⟨I n y, huB, ?_, ?_⟩
    · rw [← hYF n huB, Function.comp_apply, hu, hy]
      exact congrArg (ratIterate f (j n)) (hYF n hxB)
    · have hjx : J (T x) = x := hinj.leftInvOn_invFunOn hxB
      have hj : dist (J y) (J (T x)) < ε / 2 :=
        by
          rw [dist_comm]
          exact hbL (by rw [dist_comm]; exact hyclose.trans_le (min_le_right _ _)) hxL
      change dist (I n y) x < ε
      rw [← hjx]
      have hdist : dist (I n y) (J y) < ε / 2 := hId y hyL
      exact (dist_triangle (I n y) (J y) (J (T x))).trans_lt (by linarith)
  constructor
  · intro K hK hKV
    filter_upwards [hb K hK hKV 1 zero_lt_one] with n hn x hx
    obtain ⟨u, huB, hu, _⟩ := hn x hx
    exact ⟨hV (hKV hx), u, huB, hu⟩
  · intro K hK hKV ε hε
    filter_upwards [hb K hK hKV ε hε] with n hn x hx
    obtain ⟨u, huB, hu, hdist⟩ := hn x hx
    change dist (chartInverse B (Y n) (ratIterate f (j n) (Y n x))) x < ε
    rw [← hu]
    change dist (Function.invFunOn (Y n) B (Y n u)) x < ε
    rw [(hY n).leftInvOn_invFunOn huB]
    exact hdist

private theorem separatedReturns
    (repeatHistory : RbSeparatedSpec.historySeparatedRepetition_type)
    {d : ℕ} (f : Rat d) {H : Set S} (hH : IsLevelComplement f H)
    {N : ℕ → ℕ} (h : ∀ n, BackwardHistory f (levelDomain f H) (N n))
    {z : S} (hz : z ∈ juliaSet f) (hmark : ∀ n i, (h n).mark i = ratIterate f (N n - i.val) z)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ n c, c ∈ criticalSet univ f.val → δ ≤ sphericalDist (ratIterate f n z) c)
    {a : ℝ} (ha : 0 < a) (hbase : ∀ n, a ≤ historyRadius (h n) 0)
    {w : ℕ → ℝ} (hw : ∀ n, w n = historyWidth (h n) (Fin.last (N n)))
    (hwpos : ∀ n, 0 < w n) (hwlim : Tendsto w atTop (𝓝 0))
    (ct : SphereCoordinate) (ut : UnitPhase)
    (hct : ∀ n, (h n).mark 0 ∈ (sphereCoordinate ct).source) :
    ∃ R > 0, ∃ j : ℕ → ℕ, (∀ n, 0 < j n) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ disk 0 R, ∃ y : ℂ,
        let C := A ct ut ((h n).mark 0) (w n)
        C y = ratIterate f (j n) (C x) ∧ dist y x < ε := by
  have hcrit (n : ℕ) (i : Fin (N n + 1)) :
      δ ≤ sphericalDistToSet ((h n).mark i) (criticalSet univ f.val) := by
    rw [hmark]
    exact criticalClearance hH.1 hsep _
  have hJul (n : ℕ) (i : Fin (N n + 1)) : (h n).mark i ∈ juliaSet f := by
    rw [hmark]
    exact (iterate_mem_of_preimage (juliaSet_preimage f) _ z).mpr hz
  obtain ⟨hth, _, _, _, _⟩ := levelLayers f H hH
  obtain ⟨_, b, c, hb, _, hcmp⟩ := hth
  have hcomp : (levelDomain f H 0)ᶜ = H := by
    rw [levelDomain, compl_compl]
    rfl
  have hsepH (n : ℕ) : b * a ≤ sphericalDistToSet ((h n).mark 0) H := by
    have hh := (hcmp (levelDomain f H 0) (mem_range_self 0)).2 _ ((h n).mem_level 0) |>.1
    change b * historyRadius (h n) 0 ≤ CoverdefsSpec.boundaryDistance (levelDomain f H 0)
      ((h n).mark 0) at hh
    rw [CoverdefsSpec.boundaryDistance, hcomp] at hh
    exact (mul_le_mul_of_nonneg_left (hbase n) hb.le).trans hh
  have hbig : ScaleIsBigO atTop (fun n => historyWidth (h n) (Fin.last (N n))) w := by
    simp only [← hw]
    exact ⟨Eventually.of_forall hwpos, Asymptotics.isBigO_refl _ _⟩
  obtain ⟨_, R, _, hR, D, I, hD, hreturn⟩ :=
    repeatHistory f H hH atTop le_rfl N h w hJul
      ⟨δ, hδ, fun n i _ => hcrit n i⟩ ⟨b * a, mul_pos hb ha, hsepH⟩ hwlim hbig
  let j := fun n => max 1 (D n).val
  refine ⟨R, hR, j, fun n => zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro ε hε
  filter_upwards [hD, hreturn ε hε] with n hn hr x hx
  obtain ⟨_, hmaps, herr⟩ := hr ct ut (hct n)
  let C := A ct ut ((h n).mark 0) (w n)
  let P := ratIterate f (D n).val
  let y := chartInverse univ C (P (C x))
  have hj : j n = (D n).val := max_eq_right (by omega)
  refine ⟨y, ?_, ?_⟩
  · change C y = ratIterate f (j n) (C x)
    rw [hj]
    exact invFunOn_eq (hmaps hx)
  · rw [dist_eq_norm]
    exact lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) (herr x hx)

open private pairPoint contAt_pairPoint from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Mobius
open private chart_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open D12Complex.Mobius
open D12Complex.Chordal (reciprocal chartRotation)
open scoped Matrix

private theorem chartRotation_continuous (u : UnitPhase) :
    Continuous (fun aZ : ℂ × ℂ => chartRotation (-aZ.1) (sphereFinite ((u : ℂ) * aZ.2))) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a, Z⟩
  let v := fun aZ : ℂ × ℂ => (u : ℂ) * aZ.2
  let P := fun aZ : ℂ × ℂ => (v aZ + aZ.1, -(star aZ.1) * v aZ + 1)
  have hP : Continuous P := by dsimp [P, v]; fun_prop
  have hn : (P (a, Z)).1 ≠ 0 ∨ (P (a, Z)).2 ≠ 0 := by
    by_cases h : v (a, Z) + a = 0
    · right
      have hv : v (a, Z) = -a := eq_neg_of_add_eq_zero_left h
      change -(star a) * v (a, Z) + 1 ≠ 0
      rw [hv, neg_mul_neg, mul_comm (star a) a]
      change a * (starRingEnd ℂ) a + 1 ≠ 0
      rw [Complex.mul_conj]
      exact_mod_cast (show 0 < Complex.normSq a + 1 from add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) zero_lt_one).ne'
    · exact Or.inl h
  convert contAt_pairPoint hP.continuousAt hn using 1
  funext y
  rcases y with ⟨b, W⟩
  simp [chartRotation, mobiusMap, P, v, pairPoint, D12Complex.sphereFinite]

private theorem chart_jointContinuous (c : SphereCoordinate) (u : UnitPhase)
    {p : S} (hp : p ∈ (sphereCoordinate c).source) (w : ℝ) (z : ℂ) :
    ContinuousAt (fun q : S × ℝ × ℂ => A c u q.1 q.2.1 q.2.2) (p, w, z) := by
  have hcoord := (chart_continuous (M := .sphere) c hp).comp
    (continuous_fst.continuousAt (x := (p, w, z)))
  have hwz : ContinuousAt (fun q : S × ℝ × ℂ => (q.2.1 : ℂ) * q.2.2) (p, w, z) := by
    fun_prop
  have h := (chartRotation_continuous u).continuousAt.comp (hcoord.prodMk hwz)
  cases c
  · exact h
  · have hr : Continuous reciprocal :=
      continuous_iff_continuousAt.mpr fun x =>
        (mobiusMap_holomorphic !![0, 1; 1, 0]
          (by norm_num [Regular, Matrix.det_fin_two])).2 x (mem_univ x) |>.1
    exact hr.continuousAt.comp h

private theorem locallyUniform_eval {ι Y : Type*} [metricY : MetricSpace Y] {l : Filter ι}
    {K : Set ℂ} (hK : IsCompact K) {F : ι → ℂ → ℂ} {T : ℂ → ℂ}
    (hT : ContinuousOn T K)
    (hF : ∀ ε > 0, ∀ᶠ n in l, ∀ z ∈ K, dist (F n z) (T z) < ε)
    {P : ι → ℂ → Y} {Q : ℂ → Y}
    (hpw : ∀ z, Tendsto (fun q : ι × ℂ => P q.1 q.2) (l ×ˢ 𝓝 z) (𝓝 (Q z)))
    (hlimit : ∀ z, Tendsto Q (𝓝 z) (𝓝 (Q z)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ z ∈ K, dist (P n (F n z)) (Q (T z)) < ε := by
  let L := (fun z : ℂ => (z, z)) '' (T '' K)
  have hL : IsCompact L := (hK.image_of_continuousOn hT).image
    (continuous_id.prodMk continuous_id)
  let E := {q : ι × (ℂ × ℂ) |
    dist (P q.1 q.2.1) (Q q.2.2) < ε}
  have hpw' (b : ℂ × ℂ) (hb : b ∈ L) : E ∈ l ×ˢ 𝓝 b := by
    obtain ⟨z, _, rfl⟩ := hb
    have hp₁ : Tendsto (fun q : ι × (ℂ × ℂ) => (q.1, q.2.1))
        (l ×ˢ 𝓝 (z, z)) (l ×ˢ 𝓝 z) :=
      tendsto_fst.prodMk ((continuous_fst.continuousAt (x := (z, z))).tendsto.comp tendsto_snd)
    have hq₂ : Tendsto (fun q : ι × (ℂ × ℂ) => q.2.2) (l ×ˢ 𝓝 (z, z)) (𝓝 z) :=
      (continuous_snd.continuousAt (x := (z, z))).tendsto.comp tendsto_snd
    have hp₂ := (hlimit z).comp hq₂
    have hh := ((hpw z).comp hp₁).dist hp₂
    rw [dist_self] at hh
    exact hh.eventually (Iio_mem_nhds hε)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp (hL.mem_prod_nhdsSet_of_forall hpw')
  obtain ⟨δ, hδ, hδV⟩ := (Metric.hasBasis_nhdsSet_cthickening hL).mem_iff.mp hV
  filter_upwards [hU, hF δ hδ] with n hn hnF z hz
  have hzL : (T z, T z) ∈ L := ⟨T z, mem_image_of_mem _ hz, rfl⟩
  have hzV : (F n z, T z) ∈ V := hδV
    (Metric.mem_cthickening_of_dist_le _ _ _ _ hzL (by simpa [Prod.dist_eq] using (hnF z hz).le))
  exact hUV (show (n, F n z, T z) ∈ U ×ˢ V from ⟨hn, hzV⟩)

private theorem jointEvalLimit {X R Z W ι : Type*} [TopologicalSpace X]
    [TopologicalSpace R] [TopologicalSpace Z] [TopologicalSpace W]
    {l : Filter ι} {x : ι → X} {p : X} {w : ι → R} {w₀ : R} {z : Z}
    {G : X × R × Z → W} (hg : ContinuousAt G (p, w₀, z))
    (hx : Tendsto x l (𝓝 p)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun q : ι × Z => G (x q.1, w q.1, q.2)) (l ×ˢ 𝓝 z)
      (𝓝 (G (p, w₀, z))) := by
  have hx' : Tendsto (fun q : ι × Z => x q.1) (l ×ˢ 𝓝 z) (𝓝 p) := hx.comp tendsto_fst
  have hw' : Tendsto (fun q : ι × Z => w q.1) (l ×ˢ 𝓝 z) (𝓝 w₀) := hw.comp tendsto_fst
  have hq : Tendsto (fun q : ι × Z => (x q.1, w q.1, q.2)) (l ×ˢ 𝓝 z) (𝓝 (p, w₀, z)) :=
    hx'.prodMk_nhds (hw'.prodMk_nhds tendsto_snd)
  exact hg.tendsto.comp hq

private theorem chart_comp_converges {l : Filter ℕ} [l.NeBot] {B : Set ℂ}
    {F : ℕ → ℂ → ℂ} {T : ℂ → ℂ} {x : ℕ → S} {p : S} {w : ℕ → ℝ} {w₀ : ℝ}
    {c : SphereCoordinate} (u : UnitPhase) (hp : p ∈ (sphereCoordinate c).source)
    (hx : Tendsto x l (𝓝 p)) (hw : Tendsto w l (𝓝 w₀)) (hpos : ∀ n, 0 < w n)
    (hw₀ : 0 < w₀)
    (hF : HolomorphicConvergence (M := .plane) (N := .plane) l (fun _ => B) F B T) :
    HolomorphicConvergence (M := .plane) (N := .sphere) l (fun _ => B)
      (fun n => A c u (x n) (w n) ∘ F n) B (A c u p w₀ ∘ T) := by
  refine ⟨hF.1, hF.2.1.mono fun n hn => Germs.holomorphic_comp
    (M := .plane) (N := .plane) (P := .sphere) hn
    (accessChart_holomorphic c u (x n) (hpos n)) (mapsTo_univ _ _), hF.2.2.1, ?_⟩
  intro K hK hKB ε hε
  have hTc := (Germs.holomorphic_iff (M := .plane) (N := .plane) B T).mp
    (holomorphicLimit (M := .plane) (N := .plane) hF)
  have hKcont : ContinuousOn T K := fun z hz => (hTc.2 z (hKB hz)).1.continuousWithinAt
  have hL (z : ℂ) : Tendsto (A c u p w₀) (𝓝 z) (𝓝 (A c u p w₀ z)) :=
    (physicalChart_holomorphic c u p w₀ hw₀ z).1
  have hh := locallyUniform_eval (Y := S) (metricY := sphericalSpace) (P := fun n => A c u (x n) (w n))
    (Q := A c u p w₀) hK hKcont (hF.2.2.2 K hK hKB)
    (fun z => jointEvalLimit (X := S) (R := ℝ) (Z := ℂ) (W := S)
      (G := fun q => A c u q.1 q.2.1 q.2.2) (chart_jointContinuous c u hp w₀ z) hx hw) hL ε hε
  filter_upwards [hh] with n hn y hy
  change sphericalDist (A c u (x n) (w n) (F n y)) (A c u p w₀ (T y)) < ε
  rw [← sphericalSpace_dist]
  exact hn y hy

private theorem chartPull_iterate {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (μ : SphereCoefficient univ) (hμ : NormalizedJuliaField hd f μ)
    {B : Set ℂ} {Y Z : ℂ → S} (hB : IsOpen B)
    (hY : PlaneSphereUnivalentOn univ Y) (j : ℕ)
    (hZ : EqOn Z (ratIterate f j ∘ Y) B) :
    CoefficientSpec.planeSphereBeltramiPull Z μ =ᵐ[planeArea.restrict B] CoefficientSpec.planeSphereBeltramiPull Y μ := by
  have hy := holomorphic_restrict (M := .plane) (N := .sphere) hY.1 hB (subset_univ _)
  have hyn := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere)
    hB (hY.2.mono (subset_univ B))
  have hfn : ComponentwiseNonconstant (univ : Set S) f.val := by
    intro x _ he
    apply rat_nonconstant f
    exact ⟨f.val x, funext fun y => he (by simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ])⟩
  have hi := hμ.1.2.1
  change CoefficientSpec.sphereBeltramiPull f.val μ =ᵐ[sphericalArea.restrict univ] (μ : S → ℂ) at hi
  rw [← coefficientPull_coordinates.2.2] at hi
  have hi' := coefficientPull_iterate (M := .sphere) (rat_holomorphic f) hfn (mapsTo_univ _ _) hi j
  rw [← coefficientPull_coordinates.2.1, ← coefficientPull_coordinates.2.1]
  apply EventuallyEq.trans _ ((coefficientPull_comp (M := .plane) (N := .sphere)
    (P := .sphere) (μ : S → ℂ) hy hyn (iterate_holomorphic f j) (mapsTo_univ _ _)).trans
      (coefficientPull_ae hy hyn isOpen_univ (mapsTo_univ _ _) hi'))
  filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
  classical
  have he : Z =ᶠ[𝓝 x] ratIterate f j ∘ Y :=
    (show ∀ᶠ x in 𝓝 x, x ∈ B from hB.mem_nhds hx).mono fun _ h => hZ h
  have hv := hZ hx
  have hd : deriv (finiteChart ∘ Z) x = deriv (finiteChart ∘ (ratIterate f j ∘ Y)) x :=
    (he.fun_comp finiteChart).deriv_eq
  simp only [coefficientPull_coordinates.2.1, CoefficientSpec.planeSphereBeltramiPull,
    CoefficientSpec.planeSphereBeltramiFactor, hv, hd]

private theorem regularImageOfPull {B : Set ℂ} {Z : ℂ → S}
    (hZ : Holomorphic (M := .plane) (N := .sphere) B Z) (hZi : InjOn Z B)
    {V : Set ℂ} (hVB : V ⊆ B) (hV : V.Nonempty)
    (μ : SphereCoefficient univ) (ν : PlaneCoefficient V) (hν : PlaneCoefficientRegular ν)
    (he : (ν : ℂ → ℂ) =ᵐ[planeArea.restrict V] CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) Z μ) :
    ∃ (U : Set S) (σ : SphereCoefficient U), U.Nonempty ∧ SphereCoefficientRegular σ ∧
      (μ : S → ℂ) =ᵐ[sphericalArea.restrict U] (σ : S → ℂ) := by
  obtain ⟨p, hp⟩ := hV
  obtain ⟨W, g, u, hpW, hWV, hg, hreg⟩ := hν.2 p hp
  let U := Z '' W
  let J := chartInverse W Z
  have hZW := holomorphic_restrict (M := .plane) (N := .sphere) hZ hg.1.1 (hWV.trans hVB)
  have hZW' := hZi.mono (hWV.trans hVB)
  have hJ := inverse_holomorphic (M := .plane) (N := .sphere) hZW hZW'
  have hU := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) U J).mp hJ).1
  have hjW : MapsTo J U W := fun _ hy => invFunOn_mem hy
  have hjInv : RightInvOn J Z U := fun _ hy => invFunOn_eq hy
  have hJinj : InjOn J U := hjInv.injOn
  have hreg' := (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hWV he)).trans hreg
  rw [← coefficientPull_coordinates.1] at hreg'
  have hpush := coefficientPull_ae (M := .sphere) (N := .plane) hJ
    (componentwiseNonconstant_of_injOn (M := .sphere) (N := .plane) hU hJinj) hg.1.1 hjW hreg'
  have hleft := coefficientPull_inverse (M := .plane) (N := .sphere)
    (μ : S → ℂ) hZW hJ hjW hjInv
  have hright := coefficientPull_comp (M := .sphere) (N := .plane) (P := .plane)
    (fun _ => (u : ℂ)) hJ (componentwiseNonconstant_of_injOn (M := .sphere) (N := .plane) hU hJinj) hg.1 hjW
  have hG : Holomorphic (M := .sphere) (N := .plane) U (g ∘ J) :=
    Germs.holomorphic_comp (M := .sphere) (N := .plane) (P := .plane) hJ hg.1 hjW
  have hGi : InjOn (g ∘ J) U := fun _ hx _ hy hxy => hJinj hx hy (hg.2 (hjW hx) (hjW hy) hxy)
  let σ : SphereCoefficient U := AEEqFun.mk μ
    (μ.measurable.aestronglyMeasurable (μ := sphericalArea.restrict U))
  have hσ : (σ : S → ℂ) =ᵐ[sphericalArea.restrict U] (μ : S → ℂ) := AEEqFun.coeFn_mk _ _
  refine ⟨U, σ, ⟨Z p, mem_image_of_mem Z hpW⟩, ⟨hU, ?_⟩, hσ.symm⟩
  intro x hx
  refine ⟨U, g ∘ J, u, hx, Subset.rfl, ⟨hG, hGi⟩, ?_⟩
  have hh := hσ.trans (hleft.symm.trans (hpush.trans hright.symm))
  rw [← coefficientPull_coordinates.2.2]
  refine hh.trans (Eventually.of_forall fun y => ?_)
  change beltramiPullValue (CoefficientLawsSpec.coefficientDeriv (M := .sphere) (N := .plane) (g ∘ J) y) _ =
    beltramiPullValue
      (CoefficientLawsSpec.coefficientDeriv (M := .sphere) (N := .sphere) (sphereFinite ∘ (g ∘ J)) y) _
  congr 1
  by_cases hy : y ∈ (GermSpec.chart (CoefficientLawsSpec.coefficientChart .sphere)).source
  · have h₁ := coefficientDeriv_of_mem (M := .sphere) (N := .plane)
      (f := g ∘ J) hy (by trivial)
    have h₂ := coefficientDeriv_of_mem (M := .sphere) (N := .sphere)
      (f := sphereFinite ∘ (g ∘ J)) hy (OnePoint.coe_ne_infty _)
    exact h₁.trans h₂.symm
  · have h₁ := coefficientDeriv_of_not_mem (M := .sphere) (N := .plane)
      (f := g ∘ J) (x := y) (fun h => hy h.1)
    have h₂ := coefficientDeriv_of_not_mem (M := .sphere) (N := .sphere)
      (f := sphereFinite ∘ (g ∘ J)) (x := y) (fun h => hy h.1)
    exact h₁.trans h₂.symm

set_option maxHeartbeats 500000 in
private theorem positiveWidthPatch {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (μ : SphereCoefficient univ) (hμ : NormalizedJuliaField hd f μ)
    {l : Filter ℕ} [l.NeBot] {B : Set ℂ} {Y Z : ℕ → ℂ → S} {G : ℂ → S}
    {N : ℕ → ℕ} (hZ : HolomorphicConvergence (M := .plane) (N := .sphere)
      l (fun _ => B) Z B G) (hG : InjOn G B)
    (hY : ∀ n, PlaneSphereUnivalentOn univ (Y n))
    (he : ∀ n, EqOn (Z n) (ratIterate f (N n) ∘ Y n) B)
    {V : Set ℂ} (hVB : V ⊆ B) (hV : V.Nonempty) (ν : PlaneCoefficient V)
    (hν : PlaneCoefficientRegular ν)
    (hpatch : CoefficientTendstoLocallyL1 l (fun _ => univ)
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Y n) μ) V ν) :
    ∃ (U : Set S) (σ : SphereCoefficient U), U.Nonempty ∧ SphereCoefficientRegular σ ∧
      (μ : S → ℂ) =ᵐ[sphericalArea.restrict U] (σ : S → ℂ) := by
  have hm : ∀ᵐ z ∂sphericalArea.restrict univ, ‖μ z‖ ≤ 1 :=
    hμ.2.mono (fun _ hz => hz.elim (fun h => h ▸ zero_le_one) le_of_eq)
  have : IsFiniteMeasure sphericalArea := ⟨by
    rw [sphericalArea_total]
    exact ENNReal.ofReal_lt_top⟩
  have hL : BaseTransportSpec.ModelCoefficientTendstoLocallyL1 (M := .sphere)
      l (fun _ => univ) (fun _ => (μ : S → ℂ)) univ μ := by
    refine ⟨fun K _ _ => Eventually.of_forall fun _ => subset_univ K, ?_⟩
    intro K hK _
    have hi : IntegrableOn (μ : S → ℂ) K sphericalArea := by
      apply Integrable.mono' (integrable_const (1 : ℝ)) μ.measurable.aestronglyMeasurable
      exact ae_restrict_of_ae_restrict_of_subset (subset_univ K) hm
    exact ⟨hi, Eventually.of_forall fun _ => hi, by simp⟩
  have htrans := baseTransport (M := .plane) (N := .sphere) (fun _ => μ) μ hZ
    (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hZ.1 hG) isOpen_univ (mapsTo_univ _ _)
    ⟨1, zero_le_one, Eventually.of_forall fun _ => hm⟩ hL
  have ht : BaseTransportSpec.ModelCoefficientTendstoLocallyL1 (M := .plane)
      l (fun _ => B) (fun n => CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (Z n) μ) V
      (CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) G μ) := by
    have hh : ∀ n, B ∩ Z n ⁻¹' univ = B := fun n => by simp
    rw [show (fun n => B ∩ Z n ⁻¹' univ) = fun _ => B from funext hh] at htrans
    exact ⟨fun K hK hKV => htrans.1 K hK (hKV.trans hVB),
      fun K hK hKV => htrans.2 K hK (hKV.trans hVB)⟩
  have hEq := localL1_unique (M := .plane) hν.1 hpatch ht
    (Eventually.of_forall fun n => by
      simp only [univ_inter, coefficientPull_coordinates.2.1]
      exact (chartPull_iterate f hd μ hμ hZ.1 (hY n) (N n) (he n)).symm)
  exact regularImageOfPull (holomorphicLimit (M := .plane) (N := .sphere) hZ) hG hVB hV μ ν hν hEq

set_option maxHeartbeats 500000 in
private theorem sequencePatch {μ : SphereCoefficient univ} {Y : ℕ → ℂ → S}
    {k : ℕ → ℕ} {V : Set ℂ}
    (h : SphereRegularPatch atTop (fun _ => univ) (Y ∘ k) μ V) :
    (∃ c : ℂ, ∃ r > 0, V = disk c r) ∧
      ∃ ν : PlaneCoefficient V, PlaneCoefficientRegular ν ∧
        CoefficientTendstoLocallyL1 (map k atTop) (fun _ => univ)
          (fun n => CoefficientSpec.planeSphereBeltramiPull (Y n) μ) V ν := by
  obtain ⟨hV, _, ν, hν, hc⟩ := h
  refine ⟨hV, ν, hν, ?_⟩
  refine ⟨fun K _ _ => Eventually.of_forall fun _ => subset_univ K, ?_⟩
  intro K hK hKV
  obtain ⟨hi, hKi, ht⟩ := hc.2 K hK hKV
  exact ⟨hi, eventually_map.mpr hKi, tendsto_map'_iff.mpr ht⟩

private theorem iteratePatch {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (μ : SphereCoefficient univ) (hμ : NormalizedJuliaField hd f μ)
    {l : Filter ℕ} {B V : Set ℂ} {Y Z : ℕ → ℂ → S} {N : ℕ → ℕ}
    (hB : IsOpen B) (hVB : V ⊆ B)
    (hY : ∀ n, PlaneSphereUnivalentOn univ (Y n))
    (he : ∀ n, EqOn (Z n) (ratIterate f (N n) ∘ Y n) B)
    (ν : PlaneCoefficient V)
    (hpatch : CoefficientTendstoLocallyL1 l (fun _ => univ)
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Y n) μ) V ν) :
    CoefficientTendstoLocallyL1 l (fun _ => B)
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Z n) μ) V ν := by
  refine ⟨fun K _ hKV => Eventually.of_forall fun _ => hKV.trans hVB, ?_⟩
  intro K hK hKV
  obtain ⟨hi, hKi, ht⟩ := hpatch.2 K hK hKV
  have eq (n : ℕ) : CoefficientSpec.planeSphereBeltramiPull (Z n) μ =ᵐ[planeArea.restrict K]
      CoefficientSpec.planeSphereBeltramiPull (Y n) μ :=
    ae_restrict_of_ae_restrict_of_subset (hKV.trans hVB)
      (chartPull_iterate f hd μ hμ hB (hY n) (N n) (he n))
  refine ⟨hi, hKi.mono fun n hn => hn.congr (eq n).symm, ht.congr ?_⟩
  intro n
  exact integral_congr_ae ((eq n).mono fun _ h => congrArg (fun v => ‖v - ν _‖) h) |>.symm

/-- Access to the critical set from regular patches at every shrinking scale,
conditional on separated repetition and exclusion of local identity returns. -/
theorem inductionAccess_conditional
    (repeatHistory : RbSeparatedSpec.historySeparatedRepetition_type)
    (noIdentity : TermNoidentitySpec.termNoidentity_type) :
    inductionAccess_type := by
  intro d f hd μ hμ _ hnowhere z hz hpatch
  by_contra! hsep
  obtain ⟨δ, hδ, hsep⟩ := hsep
  obtain ⟨p, H, N, h, hp, hH, hmiss, hN, hNpos, hlim, hmark, s, ε, a, M, hs, hε, ha,
    hclear, hradii, hρ, w₀, hw₀, hwlim, cs, ct, us, ut, r, F, T, hcs, hct, hxct, hr,
    hF, hFT, hT, hT0, hTder⟩ :=
    historyAccessLimit f hd z hz ⟨δ, hδ, hsep⟩
  let ρ := fun n => historyRadius (h n) (Fin.last (N n))
  let w := fun n => historyWidth (h n) (Fin.last (N n))
  let Y := fun n => A cs us z (ρ n)
  let C := fun n => A ct ut ((h n).mark 0) (w n)
  let Z := fun n => C n ∘ F n
  let B := disk (0 : ℂ) r
  have hY (n : ℕ) : PlaneSphereUnivalentOn univ (Y n) :=
    accessChart_univalent cs us z (hradii n).1
  have hCF (n : ℕ) : EqOn (Z n) (ratIterate f (N n) ∘ Y n) B := (hF n).2.2.2
  have hconv : HolomorphicConvergence (M := .plane) (N := .plane)
      atTop (fun _ => B) F B T :=
    ⟨Metric.isOpen_ball, Eventually.of_forall fun n => (hF n).1.1, hFT⟩
  have hZinj (n : ℕ) : InjOn (Z n) B :=
    fun _ hx _ hy he => (hF n).1.2 hx hy
      (physicalChart_injective ct ut ((h n).mark 0) (w n) (hradii n).2.1 he)
  obtain ⟨k, hk, hsel⟩ := hpatch cs us hcs ρ (fun n => (hradii n).1) hρ
  let l := map k atTop
  have hl : l ≤ atTop := hk.tendsto_atTop
  by_cases hzero : w₀ = 0
  · have hwlim' : Tendsto w atTop (𝓝 0) := hzero ▸ hwlim
    obtain ⟨R, hR, j, hj, hret⟩ :=
      separatedReturns repeatHistory f hH h hz hmark hδ hsep ha (fun n => (hradii n).2.2.2.1)
        (fun _ => rfl) (fun n => (hradii n).2.1) hwlim' ct ut hxct
    have hTnear : T ⁻¹' disk 0 R ∈ 𝓝 (0 : ℂ) := by
      have hTc := ((Germs.holomorphic_iff (M := .plane) (N := .plane) B T).mp hT.1).2 0 (Metric.mem_ball_self hr) |>.1
      apply hTc
      rw [hT0]
      exact Metric.ball_mem_nhds 0 hR
    obtain ⟨t, ht, htB⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (Metric.ball_mem_nhds 0 hr) hTnear)
    obtain ⟨V, hV, hP⟩ := hsel t ht
    obtain ⟨hVdisk, ν, hν, hνL⟩ := sequencePatch (Y := Y) (k := k) (V := V) hP
    have hVB : V ⊆ B := hV.trans (htB.trans inter_subset_left)
    have hconv' : HolomorphicConvergence (M := .plane) (N := .plane) l (fun _ => B) F B T :=
      ⟨hconv.1, hconv.2.1.filter_mono hl,
        fun K hK hKB => (hconv.2.2.1 K hK hKB).filter_mono hl,
        fun K hK hKB e he => (hconv.2.2.2 K hK hKB e he).filter_mono hl⟩
    have hRconv := pullReturnBack f hconv' hT.2 (fun n => (hF n).1.2)
      (fun _ _ _ => rfl) hZinj hVB Metric.isOpen_ball
      (hV.trans (htB.trans inter_subset_right))
      (fun e he => (hret e he).filter_mono hl)
    exact noIdentity hd f μ l hl (fun _ => B) Z j V ν
      ⟨hμ, hVdisk, fun n => ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere) (hF n).1.1
        (accessChart_holomorphic ct ut ((h n).mark 0) (hradii n).2.1) (mapsTo_univ _ _),
        hZinj n⟩, hν, iteratePatch f hd μ hμ hconv.1 hVB hY hCF ν hνL, hj, hRconv⟩
  · have hwpos : 0 < w₀ := lt_of_le_of_ne hw₀.1 (Ne.symm hzero)
    obtain ⟨V, hVB, hP⟩ := hsel r hr
    obtain ⟨⟨v, q, hq, hVdisk⟩, ν, hν, hνL⟩ := sequencePatch (Y := Y) (k := k) (V := V) hP
    have hVne : V.Nonempty := by rw [hVdisk]; exact ⟨v, Metric.mem_ball_self hq⟩
    have hxlim : Tendsto (fun n => (h n).mark 0) atTop (𝓝 p) := by
      have hcenters : (fun n => (h n).mark 0) =
          (fun n => RatdefsSpec.ratIterate f (N n) z) := by
        funext n
        rw [hmark, Fin.val_zero, Nat.sub_zero]
      rw [hcenters]
      exact hlim
    have hZconv := chart_comp_converges ut hct hxlim hwlim (fun n => (hradii n).2.1) hwpos hconv
    have hZconv' : HolomorphicConvergence (M := .plane) (N := .sphere) l (fun _ => B) Z B
        (A ct ut p w₀ ∘ T) :=
      ⟨hZconv.1, hZconv.2.1.filter_mono hl,
        fun K hK hKB => (hZconv.2.2.1 K hK hKB).filter_mono hl,
        fun K hK hKB e he => (hZconv.2.2.2 K hK hKB e he).filter_mono hl⟩
    have hZlim : InjOn (A ct ut p w₀ ∘ T) B :=
      fun _ hx _ hy he => hT.2 hx hy (physicalChart_injective ct ut p w₀ hwpos he)
    exact hnowhere (positiveWidthPatch f hd μ hμ hZconv' hZlim hY hCF hVB hVne ν hν hνL)

end YeChenII

theorem _root_.«YeChenII».«inductionAccess» : _root_.«YeChenII».«IndAccessSpec».«inductionAccess_type» :=
  @_root_.«YeChenII».«inductionAccess_conditional» (@_root_.«YeChenII».«historySeparatedRepetition») (@_root_.«YeChenII».«termNoidentity»)
