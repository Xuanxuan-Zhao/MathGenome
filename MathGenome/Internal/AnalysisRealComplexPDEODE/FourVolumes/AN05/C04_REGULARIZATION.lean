import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_REGULARIZATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FiniteAverages
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Mollify
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Metric Topology TopologicalSpace
open scoped ENNReal ContDiff
namespace FourVolumes.AN05
namespace Regularization
open Radial
open private extend avg shift mass angles mass_ne from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RadialMeans
variable {n : ℕ} {D : Set (Cn n)} {u : Cn n → EReal} {ρ : Cn n → ℝ} {ε : ℝ} {z : Cn n}

def conv (u : Cn n → EReal) (ρ : Cn n → ℝ) (ε : ℝ) (z : Cn n) :=
  ∫ y, rescaledMollifier ρ ε (z - y) * (u y).toReal ∂lebesgueVolume n

def law (ρ : Cn n → ℝ) := (ballLaw n).withDensity (fun x => ENNReal.ofReal (ρ x))

lemma region_ball (hz : z ∈ smoothingRegion D ε) : euclideanClosedBall z ε ⊆ D := by
  obtain ⟨r,hr,h⟩ := hz
  exact fun y hy => h (lt_of_le_of_lt hy hr)

lemma small (ho : IsOpen D) {K : Set (Cn n)} (hk : IsCompact K) (hs : K ⊆ D) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), K ⊆ smoothingRegion D ε := by
  obtain ⟨δ, hd, h⟩ := hk.exists_cthickening_subset_open ho hs
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)] with e he
  intro x hx
  refine ⟨δ, he, fun y hy => h (mem_cthickening_of_dist_le y x δ K hx ?_)⟩
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hd.le).mpr
  intro i
  exact le_trans (Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun j => ‖(y-x) j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))) (le_of_lt hy)

lemma region_open (ho : IsOpen D) (he : 0 < ε) : IsOpen (smoothingRegion D ε) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨r,hr,hd⟩
  obtain ⟨s,hs,hsr⟩ := exists_between hr
  have h : ∀ᶠ w in 𝓝 a, ∀ x ∈ euclideanClosedBall (0 : Cn n) s, w + x ∈ D := by
    apply (compact _ (he.trans hs).le).eventually_forall_of_forall_eventually
    intro x hx
    apply (continuous_fst.add continuous_snd).continuousAt.eventually
    apply ho.mem_nhds
    apply hd
    change euclideanLength (a + x - a) < r
    rw [add_sub_cancel_left]
    exact lt_of_le_of_lt (by simpa [euclideanClosedBall,euclideanDist] using hx) hsr
  filter_upwards [h] with w hw
  refine ⟨s,hs,fun y hy => ?_⟩
  simpa using hw (y-w) (by simpa [euclideanClosedBall,euclideanDist] using
    (show euclideanLength (y-w) ≤ s from le_of_lt hy))

lemma smooth (ho : IsOpen D) (hi : LocallyIntegrableOn (fun x => (u x).toReal) D (lebesgueVolume n))
    (hρ : IsRadialMollifier ρ) (he : 0 < ε) :
    ContDiffOn ℝ ∞ (conv u ρ ε) (smoothingRegion D ε) := by
  let U : Opens (Cn n) := ⟨D,ho⟩
  have hs : tsupport (rescaledMollifier ρ ε) ⊆ euclideanClosedBall 0 ε := by
    apply closure_minimal _ (compact _ he.le).isClosed
    intro x hx
    have h : ε⁻¹ • x ∈ Function.support ρ := by
      intro e
      exact hx (by simp [rescaledMollifier,e])
    have b := hρ.2.2.2.1 h
    simp only [euclideanBall,mem_ofPred_eq,euclideanDist,sub_zero,len_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr he),inv_mul_lt_iff₀ he,mul_one] at b
    simpa [euclideanClosedBall,euclideanDist] using b.le
  let k : GlobalTest n ℝ := ⟨rescaledMollifier ρ ε,
    contDiff_const.mul (hρ.1.comp (contDiff_id.const_smul (ε⁻¹))),
    (compact _ he.le).of_isClosed_subset (isClosed_tsupport _) hs, subset_univ _⟩
  have hd : smoothingRegion D ε ⊆ convolutionDomain U k := by
    intro a ha y hy
    apply region_ball ha
    have b := hs (show a - y ∈ tsupport (rescaledMollifier ρ ε) from hy)
    change euclideanLength (y - a) ≤ ε
    rw [← neg_sub]
    simpa [euclideanClosedBall, euclideanDist, euclideanLength,norm_sub_rev (a _) (y _)] using b
  let T := regularDistribution U (fun x => (u x).toReal) hi
  apply ((Mollify.mollifyInterior T k).2.1.mono hd).congr
  intro a ha
  rw [Mollify.smoothBy_eq T k (hd ha)]
  exact (Distributions.regularDistribution_apply (Ω := U) _ hi (reflectedTest U k a (hd ha))).symm

lemma formula (hρ : IsRadialMollifier ρ) (he : 0 < ε) (u : Cn n → EReal) (a : Cn n) :
    conv u ρ ε a = ∫ x, (u (a + ε • x)).toReal ∂law ρ := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul hρ.1.continuous.measurable.ennreal_ofReal
    (by simp)]
  simp_rw [fun x => ENNReal.toReal_ofReal (hρ.2.1 x), smul_eq_mul]
  unfold ballLaw
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro x hx
    have h : ρ x = 0 := by by_contra hn; exact hx (hρ.2.2.2.1 hn)
    simp [h])]
  unfold conv lebesgueVolume
  rw [← integral_add_left_eq_self _ a]
  let g := fun x => ρ x * (u (a + ε • x)).toReal
  have eq (x : Cn n) : rescaledMollifier ρ ε (a - (a + x)) * (u (a + x)).toReal =
      (ε ^ (2*n))⁻¹ * g (ε⁻¹ • x) := by
    simp only [rescaledMollifier, g, sub_add_cancel_left, smul_neg, smul_inv_smul₀ he.ne', mul_assoc]
    rw [hρ.2.2.1 (-(ε⁻¹ • x)) (ε⁻¹ • x) (by simp [euclideanLength])]
  simp_rw [eq]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ g he.le,
    show Module.finrank ℝ (Cn n) = 2*n by
      simp [Cn, Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm],
    smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ he.ne')]

variable (hu : IsPlurisubharmonicOn D u)
    (hn : ∀ x ∈ D, ∃ a ∈ connectedComponentIn D x, u a ≠ ⊥)
    (hρ : IsRadialMollifier ρ)
include hu hn hρ

lemma samples (he : 0 < ε) (hd : euclideanClosedBall z ε ⊆ D) :
    Integrable (fun x => (u (z + ε • x)).toReal) (law ρ) ∧
    ∀ᵐ x ∂law ρ, u (z + ε • x) ≠ ⊥ ∧ u (z + ε • x) ≠ ⊤ := by
  let T := fun x : Cn n => z + ε • x
  have ht : Measurable T := by unfold T; fun_prop
  let c := ENNReal.ofReal |(ε ^ Module.finrank ℝ (Cn n))⁻¹|
  have hm : (lebesgueVolume n).map T = c • lebesgueVolume n := by
    unfold lebesgueVolume
    rw [show T = (fun x => z + x) ∘ (fun x : Cn n => ε • x) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ he.ne',
      Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
  obtain ⟨hi,hf⟩ := locallyIntegrablePSH hu hn
  have hb : ∀ᵐ x ∂ballLaw n, T x ∈ euclideanClosedBall z ε :=
    ballAE.mono fun x hx => inBallR hx z ⟨he.le,le_rfl⟩
  constructor
  · rw [law, integrable_withDensity_iff hρ.1.continuous.measurable.ennreal_ofReal (by simp)]
    simp_rw [fun x => ENNReal.toReal_ofReal (hρ.2.1 x)]
    refine IntegrableOn.mul_continuousOn_of_subset ?_ hρ.1.continuous.continuousOn
      ballMeas (compact (0 : Cn n) zero_le_one) (fun y hy => (show euclideanDist y 0 < 1 from hy).le)
    have h := (hi.integrableOn_compact_subset hd (compact _ he.le)).integrable_indicator
      (compact _ he.le).measurableSet
    have hg := h.smul_measure (show c ≠ ⊤ from ENNReal.ofReal_ne_top)
    rw [← hm] at hg
    apply (hg.comp_measurable ht).integrableOn.congr
    filter_upwards [hb] with x hx
    exact indicator_of_mem hx _
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    have h : ∀ᵐ x ∂(lebesgueVolume n).map T, x ∈ D → u x ≠ ⊥ ∧ u x ≠ ⊤ := by
      rw [hm]
      exact Measure.ae_smul_measure ((ae_restrict_iff' hu.1.measurableSet).mp hf) _
    filter_upwards [hb, ae_restrict_of_ae (s := euclideanBall 0 1)
      (ae_of_ae_map ht.aemeasurable h)] with x hx hy using hy (hd hx)

lemma deficit (he : 0 < ε) (hd : euclideanClosedBall z ε ⊆ D) {M : ℝ}
    (hb : ∀ y ∈ euclideanClosedBall z ε, u y ≤ M) :
    loss (law ρ) u z M ε = ENNReal.ofReal (M - conv u ρ ε z) ∧ conv u ρ ε z ≤ M := by
  obtain ⟨hi,hf⟩ := samples hu hn hρ he hd
  have : IsProbabilityMeasure (law ρ) := (mollifierLaw hρ).2
  have ha : ∀ᵐ x ∂law ρ, (u (z + ε • x)).toReal ≤ M ∧
      ((M : EReal) - u (z + ε • x)).toENNReal =
        ENNReal.ofReal (M - (u (z + ε • x)).toReal) := by
    filter_upwards [hf,(lawFacts (mollifierLaw hρ).1).2] with x hx h
    have e := EReal.coe_toReal hx.2 hx.1
    constructor
    · rw [← EReal.coe_le_coe_iff, e]
      exact hb _ (inBallR h z ⟨he.le,le_rfl⟩)
    · rw [← EReal.real_coe_toENNReal, EReal.coe_sub, e]
  rw [formula hρ he]
  constructor
  · unfold loss
    refine (lintegral_congr_ae (ha.mono fun _ h => h.2)).trans ?_
    erw [← ofReal_integral_eq_lintegral_ofReal ((integrable_const M).sub hi)
      (ha.mono fun _ h => sub_nonneg.mpr h.1), integral_sub (integrable_const _) hi]
    simp
  · simpa using integral_mono_ae hi (integrable_const M) (ha.mono fun _ h => h.1)

lemma compare (he : 0 < ε) (hd : euclideanClosedBall z ε ⊆ D) :
    u z ≤ (conv u ρ ε z : EReal) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ ε → conv u ρ δ z ≤ conv u ρ ε z := by
  obtain ⟨M,hM⟩ := (meanBounds hu he.le hd).1
  have : IsProbabilityMeasure (law ρ) := (mollifierLaw hρ).2
  obtain ⟨hm,hl⟩ := normalizedMeans hu he.le hd hM (μ := law ρ) (mollifierLaw hρ).1
    (by simp)
  have eq (d : ℝ) (hp : 0 < d) (hle : d ≤ ε) :
      (M : EReal) - ↑(loss (law ρ) u z M d / law ρ univ) = ↑(conv u ρ d z) := by
    have hs : euclideanClosedBall z d ⊆ euclideanClosedBall z ε := fun _ h => le_trans h hle
    obtain ⟨h,b⟩ := deficit hu hn hρ hp (hs.trans hd) (fun _ hy => hM _ (hs hy))
    rw [h, measure_univ, div_one, ← EReal.real_coe_toENNReal,
      EReal.coe_toENNReal (by exact_mod_cast sub_nonneg.mpr b), ← EReal.coe_sub, sub_sub_cancel]
  constructor
  · rw [← eq ε he le_rfl]
    exact hl ε ⟨he.le,le_rfl⟩
  · intro d hp hle
    rw [← EReal.coe_le_coe_iff, ← eq ε he le_rfl, ← eq d hp hle]
    exact hm ⟨hp.le,hle⟩ ⟨he.le,le_rfl⟩ hle

omit hu hn hρ in
private lemma shiftAt {v : ℂ → EReal} {a : ℂ} {r M : ℝ}
    (h : ∀ t, v (circleMap a r t) ≤ (M : EReal)) :
    avg (fun t => ((M : EReal) - v (circleMap a r t)).toENNReal) =
    ((M : EReal) - extendedCircleMean v a r).toENNReal := by
  have eq (t : ℝ) : a + circleMap 0 r t = circleMap a r t := by simp [circleMap]
  have H := shift (v := fun z => v (a + z)) (r := r) (M := M)
    (fun t => by rw [eq]; exact h t)
  simpa only [extendedCircleMean,eq] using H

omit hu hn hρ in
private lemma recover {x M : ℝ} {y : EReal} (hx : x ≤ M)
    (h : ((M : EReal) - y).toENNReal ≤ ENNReal.ofReal (M - x)) : (x : EReal) ≤ y := by
  cases y with
  | top => exact le_top
  | bot => simp at h
  | coe y =>
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal,
      ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hx)] at h
    exact EReal.coe_le_coe_iff.mpr (by linarith)

lemma disc (he : 0 < ε) (a v : Cn n) (hv : v ≠ 0) (b : ℂ) (r : ℝ) (hr : 0 < r)
    (hd : ∀ w ∈ closedBall b r, a + w • v ∈ smoothingRegion D ε) :
    (conv u ρ ε (a + b • v) : EReal) ≤
      extendedCircleMean (fun w => ↑(conv u ρ ε (a + w • v))) b r := by
  let L := fun w : ℂ => a + w • v
  let B := closedBall b r
  have hb : b ∈ B := mem_closedBall_self hr.le
  have hc (t) : circleMap b r t ∈ B := circleMap_mem_closedBall b hr.le t
  let K := (fun p : ℂ × Cn n => L p.1 + p.2) '' (B ×ˢ euclideanClosedBall 0 ε)
  have hk : IsCompact K := ((isCompact_closedBall b r).prod (compact _ he.le)).image
    (by unfold L; fun_prop)
  have hs : K ⊆ D := by
    rintro _ ⟨⟨w,x⟩,⟨hw,hx⟩,rfl⟩
    apply region_ball (hd w hw)
    simpa [euclideanClosedBall,euclideanDist,L] using hx
  have mem (w) (hw : w ∈ B) (y) (hy : y ∈ euclideanClosedBall (L w) ε) : y ∈ K := by
    refine ⟨(w,y-L w),⟨hw,?_⟩,by simp⟩
    simpa [euclideanClosedBall,euclideanDist] using hy
  have ha : L b ∈ K := mem b hb _ (by
    simpa [euclideanClosedBall,euclideanDist,euclideanLength] using he.le)
  obtain ⟨p,hp,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨_,ha⟩ hk (hu.2.1.1.mono hs)
  let M := (u p).toReal
  have hm (w) (hw : w ∈ B) (y) (hy : y ∈ euclideanClosedBall (L w) ε) : u y ≤ M :=
    (hmax (mem w hw y hy)).trans (EReal.le_coe_toReal (hu.2.1.2 p (hs hp)))
  let g := fun (w : ℂ) (x : Cn n) => ((M : EReal) - D.indicator u (L w + ε • x)).toENNReal
  have hg (w) (hw : w ∈ B) (x : Cn n) (hx : euclideanLength x ≤ 1) :
      g w x = ((M : EReal) - u (L w + ε • x)).toENNReal := by
    unfold g
    rw [indicator_of_mem (region_ball (hd w hw) (inBallR hx (L w) ⟨he.le,le_rfl⟩))]
  have hμ : IsAveragingLaw (law ρ) := (mollifierLaw hρ).1
  have : IsFiniteMeasure (law ρ) := (lawFacts hμ).1
  have eq (w) (hw : w ∈ B) :
      (∫⁻ x, g w x ∂law ρ) = ENNReal.ofReal (M - conv u ρ ε (L w)) ∧
      conv u ρ ε (L w) ≤ M := by
    have e : (∫⁻ x, g w x ∂law ρ) = loss (law ρ) u (L w) M ε :=
      lintegral_congr_ae ((lawFacts hμ).2.mono (hg w hw))
    rw [e]
    exact deficit hu hn hρ he (region_ball (hd w hw)) (hm w hw)
  apply recover (eq b hb).2
  rw [← shiftAt (fun t => EReal.coe_le_coe_iff.mpr (eq _ (hc t)).2), ← (eq b hb).1]
  have e (t) :
      ((M : EReal) - (conv u ρ ε (a + circleMap b r t • v) : EReal)).toENNReal =
      ∫⁻ x, g (circleMap b r t) x ∂law ρ := by
    rw [(eq _ (hc t)).1, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  simp_rw [e]
  have hmeas : Measurable (Function.uncurry (fun (t : ℝ) (x : Cn n) => g (circleMap b r t) x)) :=
    (measurable_const.sub ((extend hu.1.measurableSet
      (upperSemicontinuousOn_iff_restrict.mpr hu.2.1.1).measurable).comp
      (show Continuous (fun q : ℝ × Cn n => L (circleMap b r q.1) + ε • q.2) by
        unfold L; fun_prop).measurable)).ereal_toENNReal
  unfold avg
  rw [lintegral_lintegral_swap hmeas.aemeasurable, ENNReal.div_eq_inv_mul,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr mass_ne)]
  apply lintegral_mono_ae
  filter_upwards [(lawFacts hμ).2] with x hx
  rw [← ENNReal.div_eq_inv_mul, hg b hb x hx]
  let T := fun w : ℂ => (a + ε • x) + w • v
  have et (w) : T w = L w + ε • x := add_right_comm _ _ _
  have ht : B ⊆ T ⁻¹' D := by
    intro w hw
    rw [mem_preimage,et]
    exact region_ball (hd w hw) (inBallR hx _ ⟨he.le,le_rfl⟩)
  have hsub := (convex_closedBall b r).isPreconnected.subset_connectedComponentIn hb ht
  have hle := (hu.2.2 (a + ε • x) v hv b (ht hb)).2.2 b (hsub hb) r hr hsub
  have heq (t) : g (circleMap b r t) x =
      ((M : EReal) - (u ∘ T) (circleMap b r t)).toENNReal := by
    rw [hg _ (hc t) x hx, Function.comp_apply, et]
  simp_rw [heq]
  have up (t) : (u ∘ T) (circleMap b r t) ≤ M := by
    rw [Function.comp_apply,et]
    exact hm _ (hc t) _ (inBallR hx _ ⟨he.le,le_rfl⟩)
  rw [← show (u ∘ T) b = u (L b + ε • x) by rw [Function.comp_apply,et]]
  exact (shiftAt up).le.trans (EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl hle))

lemma psh (he : 0 < ε) :
    ContDiffOn ℝ ∞ (conv u ρ ε) (smoothingRegion D ε) ∧
    IsPlurisubharmonicOn (smoothingRegion D ε) (fun z => ↑(conv u ρ ε z)) := by
  have hd := smooth hu.1 (locallyIntegrablePSH hu hn).1 hρ he
  have ho := region_open hu.1 he
  have hc := (continuous_coe_real_ereal.comp_continuousOn hd.continuousOn).upperSemicontinuousOn
  refine ⟨hd,ho,⟨hc,fun _ _ => EReal.coe_ne_top _⟩,?_⟩
  intro a v hv L t _
  have hl : Continuous L := by unfold L; fun_prop
  have hm : MapsTo L (connectedComponentIn (L ⁻¹' smoothingRegion D ε) t)
      (smoothingRegion D ε) := connectedComponentIn_subset _ _
  refine ⟨(ho.preimage hl).connectedComponentIn,⟨hc.comp hl.continuousOn hm,
    fun _ _ => EReal.coe_ne_top _⟩,?_⟩
  intro b _ r hr h
  exact disc hu hn hρ he a v hv b r hr fun w hw => hm (h hw)

lemma joint {ι : Type} {l : Filter ι} {e : ι → ℝ} {w : ι → Cn n}
    (hz : z ∈ D) (he : Tendsto e l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 z))
    (hc : Tendsto (fun i => u (w i)) l (𝓝 (u z))) :
    Tendsto (fun i => (conv u ρ (e i) (w i) : EReal)) l (𝓝 (u z)) := by
  have hp : ∀ᶠ i in l, 0 < e i := he.eventually self_mem_nhdsWithin
  have aux (O : Set (Cn n)) (hO : O ∈ 𝓝 z) :
      ∀ᶠ i in l, euclideanClosedBall (w i) (e i) ⊆ O := by
    obtain ⟨d,hd,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (interior_mem_nhds.mpr hO)
    filter_upwards [he.eventually (small isOpen_interior (isCompact_closedBall z d) hs),
      hw.eventually (closedBall_mem_nhds z hd)] with i hi hwi
    exact (region_ball (hi hwi)).trans interior_subset
  have hg := aux D (hu.1.mem_nhds hz)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hp,hg,hc.eventually (lt_mem_nhds hb)] with i hi hd h
    exact lt_of_lt_of_le h (compare hu hn hρ hi hd).1
  · intro b hb
    obtain ⟨M,hM,hMb⟩ := EReal.exists_between_coe_real hb
    have h : ∀ᶠ y in 𝓝 z, u y < (M : EReal) := by
      rw [← nhdsWithin_eq_nhds.mpr (hu.1.mem_nhds hz)]
      exact hu.2.1.1 z hz _ hM
    filter_upwards [hp,hg,aux {y | u y < (M : EReal)} h] with i hi hd hmi
    exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr
      (deficit hu hn hρ hi hd (M := M) (fun y hy => (show u y < M from hmi hy).le)).2) hMb

omit hu hn hρ in
lemma compact_uniform {K : Set (Cn n)} (hk : IsCompact K) {P : ℝ → Cn n → Prop}
    (h : ∀ x ∈ K, ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[K] x), P q.1 q.2) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x ∈ K, P e x := by
  have H : ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝ˢ K), q.2 ∈ K → P q.1 q.2 := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro x hx
    obtain ⟨p,hp,b,hb,hpb⟩ := eventually_prod_iff.mp (h x hx)
    exact eventually_prod_iff.mpr ⟨p,hp,fun y => y ∈ K → b y,
      eventually_nhdsWithin_iff.mp hb, fun {_} he {_} hy hK => hpb he (hy hK)⟩
  exact H.curry.mono fun _ he x hx => he.self_of_nhdsSet x hx hx

lemma uniform {K : Set (Cn n)} (hk : IsCompact K) (hs : K ⊆ D)
    (hc : ContinuousOn u K) :
    (∀ V : Set (EReal × EReal), IsOpen V → diagonal EReal ⊆ V →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x ∈ K, (u x, (conv u ρ e x : EReal)) ∈ V) ∧
    ((∀ x ∈ K, u x ≠ ⊥) →
      TendstoUniformlyOn (conv u ρ) (fun x => (u x).toReal) (𝓝[>] 0) K) := by
  have H (x) (hx : x ∈ K) :
      Tendsto (fun q : ℝ × Cn n => (u q.2, (conv u ρ q.1 q.2 : EReal)))
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[K] x)) (𝓝 (u x,u x)) := by
    have h : Tendsto (fun q : ℝ × Cn n => u q.2)
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[K] x)) (𝓝 (u x)) := (hc x hx).tendsto.comp tendsto_snd
    exact h.prodMk_nhds (joint hu hn hρ (hs hx) tendsto_fst
      (tendsto_snd.mono_right nhdsWithin_le_nhds) h)
  constructor
  · intro V hV hdiag
    apply compact_uniform hk
    intro x hx
    exact (H x hx).eventually (hV.mem_nhds (hdiag (show (u x,u x) ∈ diagonal EReal from rfl)))
  · intro hb
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro d hd
    apply compact_uniform hk
    intro x hx
    have ht := EReal.tendsto_toReal (hu.2.1.2 x (hs hx)) (hb x hx)
    have Hx := H x hx
    rw [nhds_prod_eq] at Hx
    have hh := (ht.comp Hx.fst).dist (ht.comp Hx.snd)
    simpa only [Function.comp_def,EReal.toReal_coe] using
      hh.eventually (gt_mem_nhds (show dist (u x).toReal (u x).toReal < d by simpa))

end Regularization
open Regularization

theorem regularization : Expected.regularization := by
  intro n D u hu hn
  refine ⟨locallyIntegrablePSH hu hn,?_⟩
  intro ρ hρ f
  refine ⟨fun _ he => psh hu hn hρ he, ?_, fun K hk hs =>
    ⟨small hu.1 hk hs, uniform hu hn hρ hk hs⟩⟩
  intro z hz
  constructor
  · intro d hd e he hle
    exact (compare hu hn hρ he.1 (region_ball he.2)).2 d hd.1 hle
  · exact joint hu hn hρ hz tendsto_id (w := fun _ => z) tendsto_const_nhds tendsto_const_nhds

end FourVolumes.AN05
