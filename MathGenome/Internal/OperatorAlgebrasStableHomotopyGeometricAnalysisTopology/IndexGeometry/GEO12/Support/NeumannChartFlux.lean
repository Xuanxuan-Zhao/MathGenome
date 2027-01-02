import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Trace
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannChartFlux
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.SecondTraceLift
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.SharpTrace

noncomputable section
open Set MeasureTheory ExpandedFA.Sobolev ExpandedFA.Sobolev.Trace
open ExpandedFA.Distributions ExpandedFA.PartIV.SecondTrace
open ExpandedFA.Sobolev.HalfSpace ExpandedFA.Sobolev.Lines
open ExpandedFA.PartIV.SecondTraceFlat ExpandedFA.PartIV.SharpTraceBound
open scoped ENNReal Topology

namespace IndexGeometry.GEO12.Neumann.Localization
variable {g : Cometric} {δ B : ℝ} {χ : X → ℝ} {U : Set X}
  {Φ : OpenPartialHomeomorph X X} {d : I → X → ℝ}

theorem flux_pointwise (h : Patch true g δ B χ U Φ)
    {x : X} (hx : x ∈ Φ.source ∩ frontier (ball : Set X))
    (hs : ∀ i j, g i j x = g j i x)
    (hd : ∀ i k, d i x * pairing g x (row Φ x k) x = if k = n then x i else 0)
    (q v : X) (he : (∑ i, x i * ∑ j, density g x * g i j x * q j) =
      ∑ i, x i * v i) :
    (∑ j, fderiv ℝ Φ.symm (Φ x) (coordinateVector n) j * q j) =
      ∑ i, d i x * v i := by
  let a : X := fun j => ∑ i, density g x * g i j x * x i
  have ha (k : I) : fderiv ℝ Φ x a k = pairing g x (row Φ x k) x := by
    rw [derivative_coordinate_expansion]
    unfold pairing
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold a
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold row
    rw [hs i j]
    ring
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    have hq : (∑ j, (x j - (0 : X) j)^2) = (1:ℝ)^2 :=
      frontier_lt_subset_eq (f := fun y : X => ∑ j, (y j - (0 : X) j)^2)
        (g := fun _ => (1:ℝ)^2) (by fun_prop) continuous_const hx.2
    by_contra! hz
    simp [hz] at hq
  let c := pairing g x (row Φ x n) x
  have hc (j : I) : c * d j x = x j := by
    rw [mul_comm]
    simpa using hd j n
  have hc0 : c ≠ 0 := fun hz => hi (by rw [← hc i, hz, zero_mul])
  have hd0 : d i x ≠ 0 := fun hz => hi (by rw [← hc i, hz, mul_zero])
  have hvec : fderiv ℝ Φ x a = c • coordinateVector n := by
    ext k
    rw [ha]
    by_cases hk : k = n
    · subst k
      simp [coordinateVector, c]
    · have hz : pairing g x (row Φ x k) x = 0 :=
        (mul_eq_zero.mp ((hd i k).trans (ite_eq_right hk))).resolve_left hd0
      simp [hz, coordinateVector, hk]
  have hf := (h.forward.reg.contDiffAt (Φ.open_source.mem_nhds hx.1)).differentiableAt
    (by norm_num)
  have hb := (h.inverse.reg.contDiffAt
    (Φ.open_target.mem_nhds (Φ.map_source hx.1))).differentiableAt (by norm_num)
  have hid : Φ.symm ∘ Φ =ᶠ[𝓝 x] id := by
    filter_upwards [Φ.open_source.mem_nhds hx.1] with y hy using Φ.left_inv hy
  have hcomp := hid.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hb hf, fderiv_id] at hcomp
  have hw : c • fderiv ℝ Φ.symm (Φ x) (coordinateVector n) = a := by
    rw [← map_smul, ← hvec]
    exact DFunLike.congr_fun hcomp a
  apply mul_left_cancel₀ hc0
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [← mul_assoc, hc]
  refine Eq.trans ?_ he
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j =>
    x i * (density g x * g i j x * q j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : c * fderiv ℝ Φ.symm (Φ x) (coordinateVector n) j = a j := congrFun hw j
  rw [hj]
  unfold a
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

abbrev face (t : Domain 3) : X := n.insertNth 0 t

theorem flux_on_face (h : Patch true g δ B χ U Φ)
    (hs : ∀ x ∈ Φ.source ∩ frontier (ball : Set X), ∀ i j, g i j x = g j i x)
    (hd : ∀ x ∈ Φ.source ∩ frontier (ball : Set X), ∀ i k,
      d i x * pairing g x (row Φ x k) x = if k = n then x i else 0)
    (q v : I → X → ℝ)
    (he : ∀ᵐ x ∂σ, (∑ i, x i * ∑ j, density g x * g i j x * q j x) =
      ∑ i, x i * v i x) :
    ∀ᵐ t : Domain 3 ∂volume, face t ∈ Φ.target →
      (∑ j, fderiv ℝ Φ.symm (face t) (coordinateVector n) j * q j (Φ.symm (face t))) =
        ∑ i, d i (Φ.symm (face t)) * v i (Φ.symm (face t)) := by
  have side : ∀ x ∈ Φ.source, x ∈ ball ↔ 0 < Φ x n := h.side
  obtain ⟨D, _, hmap⟩ := boundaryParam_map_le_surfaceMeasure ball Φ n side h.forward.lip
  have hac : (volume.restrict (boundaryParameters Φ n)).map (boundaryParam Φ n) ≪ σ :=
    Measure.absolutelyContinuous_of_le_smul
      (hmap.trans (smul_le_smul_left D Measure.restrict_le_self))
  have hp := ae_of_ae_map (boundaryParam_aemeasurable Φ n) (he.filter_mono hac.ae_le)
  have hp' := (ae_restrict_iff' (boundaryParameters_isOpen Φ n).measurableSet).mp hp
  filter_upwards [hp'] with t ht htgt
  let x := Φ.symm (face t)
  have hxs : x ∈ Φ.source := Φ.map_target htgt
  have hxe : Φ x = face t := Φ.right_inv htgt
  have hx : x ∈ Φ.source ∩ frontier (ball : Set X) := by
    refine ⟨hxs, (chart_boundary_iff ball Φ n side x hxs).mpr ?_⟩
    simp [hxe, face]
  have hr := flux_pointwise h hx (hs x hx) (hd x hx) (fun j => q j x)
    (fun i => v i x) (ht htgt)
  rw [hxe] at hr
  exact hr

open TopologicalSpace ExpandedFA.Sobolev.C1Extension
open ExpandedFA.Sobolev.C1Extension.Transport ExpandedFA.PartIV.SecondTraceTransport
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def multBound (L : ℝ) : ℝ := Fintype.card (DerivativeIndex 4 1) * (2 * L)

set_option maxHeartbeats 400000

open private firstJetCoordinate from MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.HalfSpaceExtension
private theorem tuple_bound {𝕜 : Type} [RCLike 𝕜] {D : Opens X}
    (F : SpaceValue 𝕜 4 D 1 p →L[𝕜] DomainLp 𝕜 D p)
    (G : I → SpaceValue 𝕜 4 D 1 p →L[𝕜] DomainLp 𝕜 D p)
    (u : SpaceValue 𝕜 4 D 1 p) (hF : ‖F u‖ ≤ 2 * B * ‖u‖)
    (hG : ∀ j, ‖G j u‖ ≤ 2 * B * ‖u‖) :
    ‖firstTuple F G u‖ ≤ multBound B * ‖u‖ := by
  rw [PiLp.norm_eq_of_L1]
  calc
    _ ≤ ∑ _ : DerivativeIndex 4 1, 2 * B * ‖u‖ := by
      apply Finset.sum_le_sum
      intro i _
      change ‖(if hi : i = zeroIndex 4 1 then F u else G (firstJetCoordinate i hi) u)‖ ≤ _
      split_ifs
      · exact hF
      · exact hG _
    _ = _ := by simp [multBound, mul_assoc]

theorem local_mult_bound {𝕜 : Type} [RCLike 𝕜] {D : Opens X} (a : X → ℝ) (ha : ContDiffOn ℝ 1 a D)
    (h0 : 0 ≤ B) (hv : ∀ x ∈ D, ‖a x‖ ≤ B)
    (hd : ∀ j x, x ∈ D → ‖fderiv ℝ a x (coordinateVector j)‖ ≤ B)
    (hp : p ≠ ∞) (u : SpaceValue 𝕜 4 D 1 p) :
    ‖localC1Multiply a ha B hv hd hp u‖ ≤ multBound B * ‖u‖ := by
  have hu (i : DerivativeIndex 4 1) : ‖u.val i‖ ≤ ‖u‖ := by
    change _ ≤ ‖u.val‖
    rw [PiLp.norm_eq_of_L1]
    exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hm (b : X → ℝ) (hb : AEStronglyMeasurable b (volume.restrict (D : Set X)))
      (h : ∀ᵐ x ∂volume.restrict (D : Set X), ‖b x‖ ≤ B) (i : DerivativeIndex 4 1) :
      ‖aeSmulLpCLM b hb B h (u.val i)‖ ≤ B * ‖u‖ :=
    ((aeSmulLpCLM (𝕜 := 𝕜) (p := p) b hb B h).le_of_opNorm_le (aeSmulLpCLM_norm_le b hb B h0 h) _).trans
      (mul_le_mul_of_nonneg_left (hu i) h0)
  change ‖localProductJet a ha B hv hd u‖ ≤ _
  unfold localProductJet
  apply tuple_bound
  · rw [two_mul, add_mul]
    apply le_add_of_le_of_nonneg _ (mul_nonneg h0 (norm_nonneg _))
    exact hm a (ha.continuousOn.aestronglyMeasurable D.isOpen.measurableSet) (by filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx using hv x hx) (zeroIndex 4 1)
  · intro j
    rw [two_mul, add_mul, add_apply]
    apply (norm_add_le _ _).trans
    exact add_le_add (hm a (ha.continuousOn.aestronglyMeasurable D.isOpen.measurableSet) (by filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx using hv x hx) (HalfSpace.coordinateIndex j))
      (hm (fun x => fderiv ℝ a x (coordinateVector j)) ((Classical.c1_partial_continuousOn a ha j).aestronglyMeasurable D.isOpen.measurableSet) (by filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx using hd j x hx) (zeroIndex 4 1))



theorem weighted_pull_bound (hp : p ≠ ∞) (hB : 1 ≤ B)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hk : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : Cometric} {U : Set X} {Φ : OpenPartialHomeomorph X X},
      Patch true g δ B χ U Φ → ∀ a : X → ℝ, ContDiffOn ℝ 1 a Φ.source →
      (∀ x ∈ Φ.source, |a x| ≤ B ∧ ‖fderiv ℝ a x‖ ≤ B) →
      ∀ v : S ball 1 p, ∃ w : S (Ω true) 1 p, ‖w‖ ≤ C * ‖v‖ ∧
        w.val (zeroIndex 4 1) =ᵐ[ν true] fun y =>
          χ y * (a (Φ.symm y) * v.val (zeroIndex 4 1) (Φ.symm y)) := by
  let η : Tests ℝ (⊤ : Opens X) := ⟨χ, hχ, hk, by simp⟩
  obtain ⟨L,hL,hval,hder⟩ := ambient_test_bounds η
  obtain ⟨J,hJ,hdet⟩ := exists_det_bound_of_norm_bound (E := X) B
  let N : ℝ := Fintype.card (DerivativeIndex 4 1) * (J + (4:ℕ) * B * J)
  have h0 : 0 ≤ B := by linarith
  have hj : 0 ≤ J := by linarith
  have hn : 0 ≤ N := by unfold N; positivity
  have hm : 0 ≤ multBound L := by unfold multBound; positivity
  refine ⟨multBound L * (N * multBound B), by unfold multBound; positivity, ?_⟩
  intro g U Φ h a ha hb v
  let W := chartTarget Φ.symm ball
  let V := chartPreimage Φ.symm ball
  have hw : W ≤ ball := inter_subset_left
  have hv : V ≤ Ω true := by
    intro y hy
    have e := (h.side (Φ.symm y) (Φ.map_target hy.1)).mp hy.2
    rwa [Φ.right_inv hy.1] at e
  have hws : (W : Set X) ⊆ Φ.source := inter_subset_right
  have hwa := ha.mono hws
  have hwb : ∀ x ∈ W, ‖a x‖ ≤ B := fun x hx => by
    rw [Real.norm_eq_abs]; exact (hb x (hws hx)).1
  have hwd : ∀ j x, x ∈ W → ‖fderiv ℝ a x (coordinateVector j)‖ ≤ B := by
    intro j x hx
    apply ((fderiv ℝ a x).le_opNorm _).trans
    simpa only [coordinateVector, Pi.norm_single, norm_one, mul_one] using (hb x (hws hx)).2
  let r : S W 1 p := restrictSobolev hw v
  let m := localC1Multiply a hwa B hwb hwd hp r
  have mr : ‖m‖ ≤ multBound B * ‖v‖ :=
    (local_mult_bound a hwa h0 hwb hwd hp r).trans
      (mul_le_mul_of_nonneg_left (restrictSobolev_norm_le hw v) (by unfold multBound; positivity))
  let f := fun x => a x * v.val (zeroIndex 4 1) x
  have mf : m.val (zeroIndex 4 1) =ᵐ[volume.restrict (W : Set X)] f := by
    apply (localC1Multiply_coe a hwa B hwb hwd hp r).trans
    filter_upwards [restrictSobolev_coe hw v (zeroIndex 4 1)] with x hx
    exact congrArg (a x * ·) hx
  have hI : ContDiffOn ℝ 1 Φ.symm Φ.symm.source := h.inverse.reg.of_le (by norm_num)
  have hF : ContDiffOn ℝ 1 Φ Φ.source := h.forward.reg.of_le (by norm_num)
  have hD : ∀ x ∈ Φ.source, |(fderiv ℝ Φ x).det| ≤ J :=
    fun x hx => hdet _ (h.forward.first x hx)
  let Q : S W 1 p →L[ℝ] S V 1 p :=
    chartSobolevPull Φ.symm hI hF B h.inverse.first h0 J hD hJ ball h.forward.bounded
  have hQ : ‖Q‖ ≤ N :=
    chartSobolevPull_norm_le Φ.symm hI hF B h.inverse.first h0 J hD hJ ball h.forward.bounded
  have hcoe := chartSobolevPull_coe Φ.symm hI hF B h.inverse.first h0 J hD hJ ball
    h.forward.bounded m f mf.symm
  let K := tsupport χ ∩ (Ω true : Set X)
  have hK : IsClosed (K ∪ (Ω true : Set X)ᶜ) := by
    have e : K ∪ (Ω true : Set X)ᶜ = tsupport χ ∪ (Ω true : Set X)ᶜ := by
      unfold K; ext; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
    rw [e]
    exact (isClosed_tsupport χ).union (Ω true).isOpen.isClosed_compl
  have hKV : K ⊆ V := by
    intro y hy
    have ht := h.support hy.1
    refine ⟨ht, (h.side _ (Φ.map_target ht)).mpr ?_⟩
    rw [Φ.right_inv ht]; exact hy.2
  have hc : (V : Set X) ∩ tsupport χ ⊆ K := fun _ hx => ⟨hx.2, hv hx.1⟩
  refine ⟨localizedZeroExtension hv K hK hKV χ hχ L hL hval hder hc (Q m), ?_, ?_⟩
  · apply (localizedZeroExtension_norm_le hv K hK hKV χ hχ L hL hval hder hc (Q m)).trans
    rw [mul_assoc (multBound L), mul_assoc N]
    exact mul_le_mul_of_nonneg_left ((Q.le_of_opNorm_le hQ m).trans
      (mul_le_mul_of_nonneg_left mr hn)) hm
  · have he := localizedZeroExtension_representative hv K hK hKV χ hχ L hL hval hder hc
      (Q m) (f ∘ Φ.symm) hcoe.symm
    filter_upwards [he, ae_restrict_mem (Ω true).isOpen.measurableSet] with y hy hyΩ
    rw [hy]
    change (V : Set X).indicator (fun t => χ t * f (Φ.symm t)) y = χ y * f (Φ.symm y)
    by_cases hyV : y ∈ V
    · exact indicator_of_mem hyV _
    · have hz : y ∉ tsupport χ := fun ht => hyV (hKV ⟨ht, hyΩ⟩)
      rw [indicator_of_notMem hyV, image_eq_zero_of_notMem_tsupport hz, zero_mul]

open ExpandedFA.PartIV.SharpTrace

abbrev FlatTrace (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  S (Ω true) 1 p →L[ℝ] Lp ℝ p (volume : Measure (Transverse n))
abbrev PhysicalTrace (p : ℝ≥0∞) [Fact (1 ≤ p)] := S ball 1 p →L[ℝ] Lp ℝ p σ

theorem trace_multiplier (hp : p ≠ ∞) (T : FlatTrace p)
    (hT : CoordinateTraceCondition n T) (a : X → ℝ)
    (ha : ContDiff ℝ 1 a) (hk : HasCompactSupport a)
    (u w : S (Ω true) 1 p)
    (hw : w.val (zeroIndex 4 1) =ᵐ[ν true] fun x => a x * u.val (zeroIndex 4 1) x) :
    reindexedTrace n T w =ᵐ[volume] fun t => a (face t) * reindexedTrace n T u t := by
  obtain ⟨A,hA⟩ := ha.continuous.bounded_above_of_compact_support hk
  obtain ⟨D,hD⟩ := (ha.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hk.fderiv ℝ)
  have hb (x) : ‖a x‖ ≤ max A D := (hA x).trans (le_max_left _ _)
  have hd (j x) : ‖fderiv ℝ a x (coordinateVector j)‖ ≤ max A D := by
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    simpa only [coordinateVector, Pi.norm_single, norm_one, mul_one] using
      (hD x).trans (le_max_right A D)
  let M := c1Multiply (Ω := upper n) (p := p) a ha (max A D) hb hd hp
  have he : w = M u := by
    apply sobolev_underlying_injective ℝ 4 (upper n) 1 p
    exact Lp.ext (hw.trans (c1Multiply_coe a ha (max A D) hb hd hp u).symm)
  rw [he]
  exact reindexed_trace_multiplier_of_ae n T a u (M u)
    (coordinate_trace_of_continuous_multiplier n hp T hT a ha (max A D) hb M
      (fun v => c1Multiply_coe a ha (max A D) hb hd hp v) u)

theorem trace_weighted_pull (hp : p ≠ ∞) (h : Patch true g δ B χ U Φ)
    (hdense : Dense (SmoothUpToBoundary (𝕜 := ℝ) ball p))
    (T : PhysicalTrace p) (hT : IsTrace T) (F : FlatTrace p)
    (hF : CoordinateTraceCondition n F)
    (a : X → ℝ) (ha : ContDiff ℝ 1 a) (hk : HasCompactSupport a)
    (hs : tsupport a ⊆ Φ.target)
    (v : S ball 1 p) (w : S (Ω true) 1 p)
    (hw : w.val (zeroIndex 4 1) =ᵐ[ν true] fun y =>
      a y * v.val (zeroIndex 4 1) (Φ.symm y)) :
    reindexedTrace n F w =ᵐ[volume] fun t => a (face t) * T v (Φ.symm (face t)) := by
  obtain ⟨θ, _, hθ⟩ := exists_compact_ambient_cutoff (𝕜 := ℝ)
    (closure Φ.source) h.forward.bounded.isCompact_closure ⊤ (by simp)
  obtain ⟨ψ, hψ, hψone⟩ := exists_compact_ambient_cutoff (𝕜 := ℝ)
    (tsupport a) hk ⟨Φ.target, Φ.open_target⟩ hs
  have hi : ContDiffOn ℝ 1 Φ.symm Φ.target := h.inverse.reg.of_le (by norm_num)
  have side : ∀ x ∈ Φ.source, x ∈ ball ↔ 0 < Φ x n := h.side
  obtain ⟨E, hE⟩ := exists_flattened_localization_all_representatives (Ω := ball) (p := p)
    n Φ (h.forward.reg.of_le (by norm_num)) hi B (zero_le_one.trans h.one_le)
    h.forward.first h.inverse.first h.forward.bounded side θ ψ hψ
  have hraw := flattened_trace_raw_boundary_formula ball hdense Φ n side h.forward.lip θ ψ E
    (fun u f hf hu => ⟨contDiff_chart_cutoff_comp Φ hi ψ hψ (fun x => θ x * f x)
      ((θ.contDiff.mul hf).of_le (by simp)), hE u f hu⟩) T hT F hF v
  have he : w.val (zeroIndex 4 1) =ᵐ[ν true] fun y => a y * (E v).val (zeroIndex 4 1) y := by
    filter_upwards [hw, hE v _ Filter.EventuallyEq.rfl] with y hy hz
    rw [hy, hz]
    by_cases hy' : y ∈ tsupport a
    · rw [hψone y hy', hθ _ (subset_closure (Φ.map_target (hs hy'))), one_mul, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy', zero_mul, zero_mul]
  filter_upwards [trace_multiplier hp F hF a ha hk (E v) w he,
    (ae_restrict_iff' (boundaryParameters_isOpen Φ n).measurableSet).mp hraw] with t ht he'
  rw [ht]
  by_cases ht' : face t ∈ tsupport a
  · have htgt := hs ht'
    have hrt : reindexedTrace n F (E v) t =
        ψ (face t) * θ (Φ.symm (face t)) * T v (Φ.symm (face t)) := he' htgt
    rw [hrt, hψone _ ht', hθ _ (subset_closure (Φ.map_target htgt)), one_mul, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport ht', zero_mul, zero_mul]

set_option maxHeartbeats 1600000 in
theorem normal_trace (h : Patch true g δ B χ U Φ)
    (hdense : Dense (SmoothUpToBoundary (𝕜 := ℝ) ball 2))
    (T : PhysicalTrace 2) (hT : IsTrace T) (S₂ : FlatTrace 2)
    (hS : CoordinateTraceCondition n S₂)
    (z : S ball 2 2) (u : S (Ω true) 2 2) (hu : Localized true χ Φ z u) :
    reindexedTrace n S₂ (derivativePart n u) =ᵐ[volume] fun t =>
      χ (face t) * ∑ j, fderiv ℝ Φ.symm (face t) (coordinateVector n) j *
        T (derivativePart j z) (Φ.symm (face t)) := by
  let θ : Tests ℝ (⊤ : Opens X) := ⟨χ, h.smooth, h.compact, by simp⟩
  have hθ : tsupport θ ⊆ Φ.symm.source := h.support
  have hi : ContDiffOn ℝ 1 Φ.symm Φ.target := h.inverse.reg.of_le (by norm_num)
  have hf : ContDiffOn ℝ 1 Φ Φ.source := h.forward.reg.of_le (by norm_num)
  have h0 := zero_le_one.trans h.one_le
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  obtain ⟨J,hJ,hdet⟩ := exists_det_bound_of_norm_bound (E := X) B
  have hD : ∀ x ∈ Φ.source, |(fderiv ℝ Φ x).det| ≤ J :=
    fun x hx => hdet _ (h.forward.first x hx)
  have side : ∀ y ∈ Φ.target, y ∈ Ω true ↔ Φ.symm y ∈ ball := by
    intro y hy
    erw [h.side _ (Φ.map_target hy), Φ.right_inv hy]
  obtain ⟨F,hF,hFd⟩ := exists_localized_chart_pullback_with_derivatives
    (p := 2) (Ω := Ω true) (Λ := ball) Φ.symm hi hf B h0 h.inverse.first J hJ hD
    h.forward.bounded side θ hθ
  have hfirst : orderOnePart u = F (orderOnePart z) := by
    apply sobolev_underlying_injective ℝ 4 (Ω true) 1 2
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (hF (orderOnePart z) (z.val (zeroIndex 4 2))
      Filter.EventuallyEq.rfl).symm
    filter_upwards [hu] with y hy
    change u.val (zeroIndex 4 2) y = χ y * _
    rw [hy]
    by_cases ht : y ∈ Φ.target
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport (mt (@h.support y) ht), zero_mul]
  let a₀ := partialFunction [n] θ
  let a : I → X → ℝ := fun k x => θ x * (chartCoefficient Φ.symm n k x : ℝ)
  have ha₀ := Analytic.compact_cutoff_derivative_coefficient Φ.symm θ hθ n
  have ha (k : I) := Analytic.compact_chart_derivative_coefficient Φ.symm h.inverse.reg θ hθ n k
  obtain ⟨F₀,hF₀⟩ := exists_compact_c1_chart_pullback (Ω := Ω true) (Λ := ball) hp
    Φ.symm hi hf B h0 h.inverse.first J hJ hD h.forward.bounded side a₀ ha₀.1 ha₀.2.1 ha₀.2.2
  choose Fₖ hFₖ using fun k : I => exists_compact_c1_chart_pullback (Ω := Ω true) (Λ := ball) hp
    Φ.symm hi hf B h0 h.inverse.first J hJ hD h.forward.bounded side (a k) (ha k).1 (ha k).2.1 (ha k).2.2
  let W := fun k => Fₖ k (derivativePart k z)
  let w := F₀ (orderOnePart z)
  have hder : derivativePart n u = w + ∑ k, W k := by
    apply sobolev_underlying_injective ℝ 4 (Ω true) 1 2
    let e := evalOne (𝕜 := ℝ) (Ω := Ω true) (p := 2) (zeroIndex 4 1)
    change (derivativePart n u).val (zeroIndex 4 1) = e (w + ∑ k, W k)
    rw [map_add, map_sum]
    apply Lp.ext
    have hfd := hFd (orderOnePart z) n
    rw [← hfirst, orderOnePart_coordinate_eq_derivativePart_zero] at hfd
    filter_upwards [hfd, hF₀ (orderOnePart z) _ Filter.EventuallyEq.rfl,
      ae_all_iff.mpr (fun k => hFₖ k (derivativePart k z) _ Filter.EventuallyEq.rfl),
      Lp.coeFn_add (e w) (∑ k, e (W k)),
      Lp.coeFn_fun_finsetSum Finset.univ (fun k => e (W k))]
      with x hx h₀ hₖ hadd hsum
    rw [hadd, Pi.add_apply, hsum, hx]
    change _ = (F₀ (orderOnePart z)).val (zeroIndex 4 1) x +
      ∑ k, (Fₖ k (derivativePart k z)).val (zeroIndex 4 1) x
    rw [h₀, add_comm]
    simp only [a₀, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hₖ k, orderOnePart_coordinate_eq_derivativePart_zero]
    simp [a, mul_assoc]
  have hw := trace_weighted_pull hp h hdense T hT S₂ hS a₀ ha₀.1 ha₀.2.1 ha₀.2.2
    (orderOnePart z) w (hF₀ _ _ Filter.EventuallyEq.rfl)
  have hW (k : I) := trace_weighted_pull hp h hdense T hT S₂ hS (a k) (ha k).1
    (ha k).2.1 (ha k).2.2 (derivativePart k z) (W k) (hFₖ k _ _ Filter.EventuallyEq.rfl)
  erw [hder, map_add, map_sum]
  filter_upwards [hw, ae_all_iff.mpr hW,
    Lp.coeFn_add (reindexedTrace n S₂ w) (∑ k, reindexedTrace n S₂ (W k)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun k => reindexedTrace n S₂ (W k))]
    with t ht hk hadd hsum
  have hz : a₀ (face t) = 0 := h.even_deriv _ (by simp [face])
  rw [hadd, Pi.add_apply, hsum, ht, hz, zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hk k]
  simp [a, θ, chartCoefficient, mul_assoc]

theorem ball_dense (hp : p ≠ ∞) : Dense (SmoothUpToBoundary (𝕜 := ℝ) ball p) := by
  obtain ⟨hb,hc⟩ := IndexGeometry.GEO12.Support.Trace.geometry 4 0 1 zero_lt_one
  exact smooth_density ℝ 4 ball hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) p hp

theorem data_trace (hp : p ≠ ∞) (h : Patch true g δ B χ U Φ)
    (T : PhysicalTrace p) (hT : IsTrace T) (F : FlatTrace p)
    (hF : CoordinateTraceCondition n F)
    (a : X → ℝ) (ha : ContDiffOn ℝ 1 a Φ.source)
    (v : S ball 1 p) (w : S (Ω true) 1 p)
    (hw : w.val (zeroIndex 4 1) =ᵐ[ν true] fun y =>
      χ y * (a (Φ.symm y) * v.val (zeroIndex 4 1) (Φ.symm y))) :
    reindexedTrace n F w =ᵐ[volume] fun t =>
      χ (face t) * (a (Φ.symm (face t)) * T v (Φ.symm (face t))) := by
  let b := fun y => χ y * a (Φ.symm y)
  have hb : ContDiff ℝ 1 b := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ Φ.target
    · exact (h.smooth.of_le (by norm_num)).contDiffAt.mul
        ((ha.contDiffAt (Φ.open_source.mem_nhds (Φ.map_target hy))).comp y
          ((h.inverse.reg.of_le (by norm_num)).contDiffAt (Φ.open_target.mem_nhds hy)))
    · apply (show ContDiffAt ℝ 1 (fun _ : X => (0 : ℝ)) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@h.support y) hy)] with x hx
      simp [b,hx]
  have he := trace_weighted_pull hp h (ball_dense hp) T hT F hF b hb
    h.compact.mul_right (tsupport_mul_subset_left.trans h.support) v w
    (by simpa only [b,mul_assoc] using hw)
  simpa only [b,mul_assoc] using he

set_option maxHeartbeats 1000000 in
theorem chart_flux : ChartFlux := by
  intro p inst _ hp δ B _ hB χ
  have hfin : p ≠ ∞ := (hp.trans (by norm_num : (4 : ℝ≥0∞) < ∞)).ne
  by_cases hex : ∃ g U Φ, Patch true g δ B χ U Φ
  · obtain ⟨_,_,_,h₀⟩ := hex
    obtain ⟨C,hC,hpull⟩ := weighted_pull_bound (δ := δ) hfin hB h₀.smooth h₀.compact
    refine ⟨(Fintype.card I : ℝ) * C, by positivity, ?_⟩
    intro g U Φ h hs z u hu R _ V hV T₂ Tₚ ht₂ htₚ he S₂ Sₚ hf₂ hfₚ
    obtain ⟨d,hd,hb,hdx⟩ := h.flux rfl
    choose W hW hw using fun i => hpull h (d i) (hd i) (hb i) (V i)
    refine ⟨∑ i, W i, ?_, ?_⟩
    · calc
        _ ≤ ∑ i, ‖W i‖ := norm_sum_le _ _
        _ ≤ ∑ _ : I, C * R := Finset.sum_le_sum fun i _ =>
          (hW i).trans (mul_le_mul_of_nonneg_left (hV i) hC)
        _ = _ := by simp [mul_assoc]
    have hv (i : I) := data_trace hfin h Tₚ htₚ Sₚ hfₚ (d i) (hd i) (V i) (W i) (hw i)
    have hx := flux_on_face h hs hdx (fun j => T₂ (derivativePart j z)) (fun i => Tₚ (V i)) he
    erw [map_sum]
    filter_upwards [normal_trace h (ball_dense (by norm_num)) T₂ ht₂ S₂ hf₂ z u hu,
      hx, ae_all_iff.mpr hv, Lp.coeFn_fun_finsetSum Finset.univ
        (fun i => reindexedTrace n Sₚ (W i))] with t ht heq hwt hsum
    rw [ht, hsum]
    simp_rw [hwt, ← Finset.mul_sum]
    by_cases hy : face t ∈ Φ.target
    · rw [heq hy]
    · rw [image_eq_zero_of_notMem_tsupport (mt (@h.support _) hy), zero_mul, zero_mul]
  · refine ⟨0, le_rfl, ?_⟩
    intro g U Φ h
    exact (hex ⟨g,U,Φ,h⟩).elim

end IndexGeometry.GEO12.Neumann.Localization
