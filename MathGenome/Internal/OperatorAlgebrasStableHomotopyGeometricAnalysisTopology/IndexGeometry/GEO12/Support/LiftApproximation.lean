import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CoordinateAmplitude
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftLocalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftPatching
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftAveraging
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BoundaryJets

noncomputable section
open scoped ContDiff
open JointExpansions.AN19 MeasureTheory TopologicalSpace Set Filter Topology
namespace IndexGeometry.GEO12.LiftApproximation

variable {n p q : ℕ} (A : Axes n p q) {ε : ℝ}

private lemma denom (he : 0 < ε) {z : E n} (hz : z ≠ 0) :
    0 < ‖A.active z‖^2 + 2*(ε * ‖A.passive z‖)^2 := by
  by_cases h : A.active z = 0
  · have : A.passive z ≠ 0 := by
      intro e
      have H := A.split z
      simp [h,e,hz] at H
    positivity
  · positivity

private lemma small (he : 0 < ε) (z : E n) (h : ε * ‖z‖ ≤ 1) :
    radial ε z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 0 ≤ ε * ‖z‖ := by positivity
  nlinarith

private lemma outside (he : 0 < ε) (z : E n)
    (h : 2 * ε * ‖A.passive z‖ ≤ ‖A.active z‖) : cone A ε z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have := pow_le_pow_left₀ (by positivity) h 2
  nlinarith

private lemma passive_le (z : E n) : ‖A.passive z‖ ≤ ‖z‖ := by
  nlinarith [A.split z, sq_nonneg ‖A.active z‖, norm_nonneg z]

private lemma active_lt (he : 0 < ε) (z : E n) (h : cone A ε z ≠ 0) :
    ‖A.active z‖ < 2 * ε * ‖z‖ :=
  lt_of_lt_of_le (lt_of_not_ge (fun e => h (outside A he z e)))
    (mul_le_mul_of_nonneg_left (passive_le A z) (by positivity))

private lemma weight (he : 0 < ε) (z : E n) (h : removed A ε z ≠ 0) :
    rho (A.active z) ≤ 3 * ε * rho z := by
  obtain ⟨hr,hc⟩ := mul_ne_zero_iff.mp h
  have h1 : 1 < ε * ‖z‖ := lt_of_not_ge fun e => hr (small he z e)
  have h2 := active_lt A he z hc
  have h3 : ‖z‖ ≤ rho z := by
    unfold rho
    exact Real.le_sqrt_of_sq_le (by linarith)
  have h4 : rho (A.active z) ≤ 1 + ‖A.active z‖ := by
    unfold rho
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [norm_nonneg (A.active z)]⟩
  nlinarith [mul_le_mul_of_nonneg_left h3 he.le]

private lemma coneSmooth (he : 0 < ε) {z : E n} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (cone A ε) z := by
  have ha := (A.active.contDiff (n := ∞)).norm_sq ℝ
  have hb : ContDiff ℝ ∞ (fun x => (ε * ‖A.passive x‖)^2) := by
    simp_rw [mul_pow]
    exact contDiff_const.mul (A.passive.contDiff.norm_sq ℝ)
  exact Real.smoothTransition.contDiffAt.comp z
    (((contDiff_const.mul hb).sub ha).contDiffAt.div
      (ha.add (contDiff_const.mul hb)).contDiffAt (denom A he hz).ne')

private lemma radialSmooth (ε : ℝ) : ContDiff ℝ ∞ (radial (n := n) ε) := by
  unfold radial
  simp_rw [mul_pow]
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub contDiff_const).div_const _)

private lemma removedSmooth (he : 0 < ε) : ContDiff ℝ ∞ (removed A ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have ht : Continuous (fun z : E n => ε * ‖z‖) := by fun_prop
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds (show ε * ‖(0:E n)‖ < 1 by simp))] with x hx
    exact mul_eq_zero_of_left (small he x (le_of_lt hx)) _
  exact (radialSmooth ε).contDiffAt.mul (coneSmooth A he hz)

theorem cutoffs : Spec.cutoffs := by
  intro n p q A ε he
  refine ⟨fun z hz => (coneSmooth A he hz).contDiffWithinAt, radialSmooth ε,
    removedSmooth A he, fun z => ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩, ?_, ?_, outside A he z,
    small he z, ?_, weight A he z⟩⟩
  · intro t ht
    unfold cone
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    congr 1
    rw [show 4 * (ε * (t * ‖A.passive z‖)) ^ 2 - (t * ‖A.active z‖) ^ 2 =
        t^2 * (4 * (ε * ‖A.passive z‖)^2 - ‖A.active z‖^2) by ring,
      show (t * ‖A.active z‖)^2 + 2 * (ε * (t * ‖A.passive z‖))^2 =
        t^2 * (‖A.active z‖^2 + 2 * (ε * ‖A.passive z‖)^2) by ring,
      mul_div_mul_left _ _ (by positivity)]
  · intro hz h
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ (denom A he hz)).mpr
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  · intro h
    apply Real.smoothTransition.one_of_one_le
    nlinarith

theorem uniform : Spec.uniform := by
  intro n p q A ε C he hC V _ _ f hf z hz
  rw [sub_smul, one_smul, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul]
  by_cases h : cone A ε z = 0
  · rw [h, norm_zero, zero_mul]; positivity
  have ht := active_lt A he z h
  rw [hz, mul_one] at ht
  have hc := ((cutoffs A ε he).2.2.2 z).1
  rw [Real.norm_eq_abs, abs_of_nonneg hc.1]
  calc
    _ ≤ 1 * (C * ‖A.active z‖) := mul_le_mul hc.2 (hf _) (norm_nonneg _) zero_le_one
    _ ≤ 2 * C * ε := by nlinarith [mul_le_mul_of_nonneg_left ht.le hC]

theorem localError : Spec.localError := by
  intro n p q A s K hK
  obtain ⟨N,C,hC,h⟩ := Quantize.schur n s 1 K hK
  refine ⟨N,C*3,by positivity,?_⟩
  intro a ha hs B hB hp ε he
  have smooth : ContDiff ℝ ∞ (errorSymbol A ε a) :=
    ha.mul (Complex.ofRealCLM.contDiff.comp ((removedSmooth A he).comp contDiff_snd))
  have supp : ∀ x z, x ∉ K → errorSymbol A ε a (x,z) = 0 := by
    intro x z hx
    simp [errorSymbol,hs x z hx]
  have bound : Psi.BaseBound K N (B * (3 * ε)) 1 (errorSymbol A ε a) := by
    intro x hx z α hα
    have hz : ContDiff ℝ ∞ (fun y => a (y,z)) :=
      ha.comp (contDiff_id.prodMk contDiff_const)
    dsimp only [errorSymbol]
    rw [BoundaryJets.partials_mul_const hz, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.rpow_one]
    by_cases hr : removed A ε z = 0
    · rw [hr,abs_zero,mul_zero]
      unfold rho
      positivity
    obtain ⟨hc,hd,_⟩ := (cutoffs A ε he).2.2.2 z
    have hb : |removed A ε z| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ removed A ε z from mul_nonneg hd.1 hc.1)]
      simpa [removed] using mul_le_mul hd.2 hc.2 hc.1 zero_le_one
    calc
      _ ≤ B * rho (A.active z) * 1 :=
        mul_le_mul (hp x hx z α hα) hb (abs_nonneg _) (by unfold rho; positivity)
      _ ≤ B * (3 * ε) * rho z := by
        rw [mul_one, mul_assoc B (3*ε)]
        exact mul_le_mul_of_nonneg_left (weight A he z hr) hB
  obtain ⟨L,hl,hn,ht⟩ := h _ smooth supp _ (by positivity) bound
  refine ⟨L,hl,fun u => ?_,ht⟩
  convert hn u using 1
  ring

theorem averaging : Spec.averaging := by
  intro G X Y _ _ _ _ _ _ μ _ _ _ _ _ _ _ U V hu hv mu mv T
  have v1 (y : Y) : V 1 y = y := (V 1).injective (by rw [← mv,one_mul])
  let f (x : X) (g : G) := V g (T (U g⁻¹ x))
  have hf (x : X) : Integrable (f x) μ := by
    have hc : Continuous (f x) :=
      hv.comp (continuous_id.prodMk (T.continuous.comp
        (hu.comp (continuous_inv.prodMk (continuous_const (y := x))))))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : X →ₗ[ℂ] Y := {
    toFun := fun x => ∫ g, f x g ∂μ
    map_add' := by
      intro x y
      rw [← integral_add (hf x) (hf y)]
      simp [f]
    map_smul' := by
      intro c x
      simp [f, integral_smul] }
  have estimate (S : X →L[ℂ] Y) (hs : ∀ g x, S (U g x) = V g (S x)) (x : X) :
      ‖L x - S x‖ ≤ ‖T - S‖ * ‖x‖ := by
    change ‖(∫ g, f x g ∂μ) - S x‖ ≤ _
    have hc : (∫ _ : G, S x ∂μ) = S x := by simp
    rw [← hc, ← integral_sub (hf x) (integrable_const _)]
    apply le_trans (norm_integral_le_of_norm_le_const (C := ‖T-S‖ * ‖x‖) ?_) (by simp)
    filter_upwards with g
    have hx : V g (S (U g⁻¹ x)) = S x := by rw [hs, ← mv, mul_inv_cancel, v1]
    calc
      _ = ‖V g ((T-S) (U g⁻¹ x))‖ := by simp only [f, sub_apply, map_sub,hx]
      _ ≤ _ := by
        rw [LinearIsometryEquiv.norm_map]
        simpa using (T-S).le_opNorm (U g⁻¹ x)
  let R := L.mkContinuous ‖T‖ (fun x => by simpa using estimate 0 (by simp) x)
  refine ⟨R,fun x => rfl,?_,fun S hs => (R-S).opNorm_le_bound (norm_nonneg _) (estimate S hs)⟩
  intro g x
  change (∫ h, f (U g x) h ∂μ) = (V g).toLinearIsometry (∫ h, f x h ∂μ)
  rw [← integral_mul_left_eq_self (f (U g x)) g,
    ← (V g).toLinearIsometry.integral_comp_comm (f x)]
  apply integral_congr_ae
  filter_upwards with h
  change V (g*h) (T (U (g*h)⁻¹ (U g x))) = V g (V h (T (U h⁻¹ x)))
  rw [← mu, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,mv]

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

private lemma reverseWeight {n p q} (A : Axes n p q) {ε : ℝ} (he : 0 < ε)
    (z : E n) (h : removed A ε z ≠ 1) :
    ε / (2*ε+2) * rho z ≤ rho (A.active z) := by
  have ht : rho z ≤ 1 + ‖z‖ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [norm_nonneg z]⟩
  have ha : ‖A.active z‖ ≤ rho (A.active z) := Real.le_sqrt_of_sq_le (by linarith)
  have ho : 1 ≤ rho (A.active z) := Real.one_le_sqrt.mpr (by simp)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left ht he.le
  have h2 := mul_le_mul_of_nonneg_left ho he.le
  by_cases hs : ε * ‖z‖ < 2
  · nlinarith
  have hz : z ≠ 0 := by intro e; simp [e] at hs
  obtain ⟨_,_,_,hc,_,_,hr,_⟩ := (cutoffs A ε he).2.2.2 z
  have hb : ε * ‖A.passive z‖ < ‖A.active z‖ := by
    by_contra! e
    exact h (by rw [removed, hr (le_of_not_gt hs), hc hz e, one_mul])
  have hl : ‖z‖ ≤ ‖A.active z‖ + ‖A.passive z‖ := by
    nlinarith [A.split z, norm_nonneg (A.active z), norm_nonneg (A.passive z)]
  nlinarith [mul_le_mul_of_nonneg_left hl he.le, mul_le_mul_of_nonneg_left ha he.le]

theorem rapid : Spec.rapid := by
  intro n p q A ε he a ha K decay
  refine ⟨ha.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.sub ((removedSmooth A he).comp contDiff_snd))),?_⟩
  intro N m hm
  obtain ⟨B,hB,h⟩ := decay N m hm
  let c := ε / (2*ε+2)
  have cp : 0 < c := by unfold c; positivity
  refine ⟨B * c ^ m,by positivity,?_⟩
  intro x hx z α hα
  have hz : ContDiff ℝ ∞ (fun y => a (y,z)) := ha.comp (contDiff_id.prodMk contDiff_const)
  dsimp only [retained]
  rw [BoundaryJets.partials_mul_const hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hp : 0 < rho z := by unfold rho; positivity
  by_cases hr : removed A ε z = 1
  · rw [hr,sub_self,abs_zero,mul_zero]; positivity
  obtain ⟨hc,hd,_⟩ := (cutoffs A ε he).2.2.2 z
  have hle : removed A ε z ≤ 1 := by
    simpa [removed] using mul_le_mul hd.2 hc.2 hc.1 zero_le_one
  have hab : |1 - removed A ε z| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact sub_le_self _ (mul_nonneg hd.1 hc.1)
  have hw := Real.rpow_le_rpow_of_nonpos (mul_pos cp hp) (reverseWeight A he z hr) hm
  rw [Real.mul_rpow cp.le hp.le] at hw
  calc
    _ ≤ B * rho (A.active z) ^ m * 1 :=
      mul_le_mul (h x hx z α hα) hab (abs_nonneg _) (by unfold rho; positivity)
    _ ≤ _ := by
      rw [mul_one,mul_assoc B (c ^ m)]
      exact mul_le_mul_of_nonneg_left hw hB

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

theorem leading : Spec.leading := by
  intro n p q A V _ _ U K ho hk hku f hf h0 hom
  have hf' : ContinuousOn f (K ×ˢ Metric.sphere (0 : E p) 1) := by
    apply hf.continuousOn.mono
    rintro ⟨x,w⟩ ⟨hx,hw⟩
    refine ⟨hku hx,?_⟩
    change w ≠ 0
    change w ∈ Metric.sphere (0 : E p) 1 at hw
    intro e
    simp [e] at hw
  obtain ⟨D,hD⟩ := (hk.prod (isCompact_sphere (0 : E p) 1)).exists_bound_of_continuousOn hf'
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  have bound (x) (hx : x ∈ K) (w : E p) : ‖f (x,w)‖ ≤ C * ‖w‖ := by
    by_cases hw : w = 0
    · simp [hw,h0 x (hku hx)]
    have hp := norm_pos_iff.mpr hw
    have h := hD (x, ‖w‖⁻¹ • w) ⟨hx, by
      change ‖w‖⁻¹ • w ∈ Metric.sphere (0:E p) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩
    rw [hom x (hku hx) _ _ (inv_pos.mpr hp),norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp)] at h
    rw [mul_comm C]
    exact (inv_mul_le_iff₀ hp).mp (h.trans (le_max_left _ _))
  have smooth (z : E n × E n) (hx : z.1 ∈ U) (hw : A.active z.2 ≠ 0) :
      ContDiffAt ℝ ∞ (fun y : E n × E n => f (y.1,A.active y.2)) z := by
    have H : IsOpen (U ×ˢ {w : E p | w ≠ 0}) := ho.prod (isOpen_ne_fun continuous_id continuous_const)
    exact (hf.contDiffAt (H.mem_nhds (show (z.1,A.active z.2) ∈ _ from ⟨hx,hw⟩))).comp z
      (contDiffAt_fst.prodMk (A.active.contDiff.contDiffAt.comp z contDiffAt_snd))
  constructor
  · intro z hz
    by_cases hw : A.active z.2 = 0
    · unfold ContinuousWithinAt
      dsimp only
      rw [hw,h0 _ (hku hz.1)]
      apply squeeze_zero_norm' (a := fun y : E n × E n => C * ‖A.active y.2‖)
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact bound _ hy.1 _
      · have H : Continuous (fun y : E n × E n => C * ‖A.active y.2‖) := by fun_prop
        simpa [hw] using (H.continuousWithinAt (x := z) (s := K ×ˢ univ)).tendsto
    exact (smooth z (hku hz.1) hw).continuousAt.continuousWithinAt
  refine ⟨2*C,by positivity,fun ε he => ?_⟩
  dsimp only
  refine ⟨?_,?_,fun x hx => uniform A ε C he hC (fun w => f (x,w)) (bound x hx)⟩
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hw : A.active z.2 = 0
    · have hn : z.2 ≠ 0 := hz.2
      have hp : A.passive z.2 ≠ 0 := by
        intro e
        have H := A.split z.2
        simp [hw,e,hn] at H
      have hlt : ‖A.active z.2‖ < ε * ‖A.passive z.2‖ := by rw [hw,norm_zero]; positivity
      have H : ∀ᶠ y : E n × E n in 𝓝 z, ‖A.active y.2‖ < ε * ‖A.passive y.2‖ :=
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hlt
      apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      filter_upwards [H] with y hy
      have hny : y.2 ≠ 0 := by intro e; simp [e] at hy
      rw [((cutoffs A ε he).2.2.2 y.2).2.2.2.1 hny hy.le, sub_self, zero_smul]
    exact (contDiffAt_const.sub ((coneSmooth A he hz.2).comp z contDiffAt_snd)).smul
      (smooth z hz.1 hw)
  · intro x hx z t ht
    simp only [map_smul,hom x hx _ t ht, ((cutoffs A ε he).2.2.2 z).2.2.1 t ht]
    exact smul_comm _ _ _

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

theorem gain : Spec.gain := by
  intro n p q A ε he a ha K hk hs h s m hm
  obtain ⟨N,C,hC,schur⟩ := Quantize.schur n s m K hk
  obtain ⟨smooth,decay⟩ := rapid A ε he a ha K h
  obtain ⟨B,hB,hb⟩ := decay N m hm
  have supp : ∀ x z, x ∉ K → retained A ε a (x,z) = 0 := by
    intro x z hx
    simp [retained,hs x z hx]
  obtain ⟨L,hl,hn,ht⟩ := schur _ smooth supp B hB hb
  exact ⟨C*B,L,mul_nonneg hC hB,hl,hn,ht⟩

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Bookkeeping
open private transfer smoothCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
open private cutoffSymbol from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
open private coord_len peq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail

variable {n p q : ℕ} (A : Axes n p q) {m : ℝ} {a : Sym p}

private lemma smoothSym (ha : IsSymbol univ m a) : ContDiff ℝ ∞ a :=
  contDiffOn_univ.mp (by simpa using ha.2.1)

private lemma directional (ha : IsSymbol univ m a) (v : E p) :
    IsSymbol univ m (fun z => fderiv ℝ a z (v,0)) ∧
    IsSymbol univ (m-1) (fun z => fderiv ℝ a z (0,v)) := by
  have h (f : Fin p → Sym p) (l : ℝ) (hf : ∀ i, IsSymbol univ l (f i)) :
      IsSymbol univ l (fun z => ∑ i, (v i : ℂ) * f i z) := by
    have eq : (fun z => ∑ i, (v i : ℂ) * f i z) = ∑ i, (fun z => (v i : ℂ) * f i z) := by funext z; simp [Finset.sum_apply]
    rw [eq]
    exact
      (Composition.symbol_sum (U := ⊤) Finset.univ (fun i z => (v i : ℂ) * f i z)
        (fun i _ => Composition.symbol_scale (U := ⊤) (hf i) _))
  constructor
  · simp only [Coordinate.decompose, PiLp.zero_apply, Complex.ofReal_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact h _ _ (fun i => (Coordinate.deriv_symbols ha i).1)
  · simp only [Coordinate.decompose, PiLp.zero_apply, Complex.ofReal_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
    exact h _ _ (fun i => (Coordinate.deriv_symbols ha i).2)

private lemma liftDiff (ha : IsSymbol univ m a) (v : E n × E n) :
    (fun z => fderiv ℝ (liftSymbol A a) z v) =
      liftSymbol A (fun w => fderiv ℝ a w (A.active v.1,A.active v.2)) := by
  let L := A.active.prodMap A.active
  funext z
  change fderiv ℝ (a ∘ L) z v = _
  rw [fderiv_comp _ ((smoothSym ha).differentiable (by simp) _) L.differentiableAt,
    ContinuousLinearMap.fderiv]
  rfl

private lemma liftWords (ha : IsSymbol univ m a) (xs ys : List (E n)) :
    ∃ b : Sym p, IsSymbol univ (m - ys.length) b ∧
      partials (xs.map (fun v => (v,(0 : E n))) ++ ys.map (fun v => ((0 : E n),v)))
        (liftSymbol A a) = liftSymbol A b := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.nil_append]
    induction ys with
    | nil => exact ⟨a,by simpa,rfl⟩
    | cons v ys ih =>
      obtain ⟨b,hb,e⟩ := ih
      refine ⟨fun w => fderiv ℝ b w (0,A.active v),?_,?_⟩
      · simp only [List.length_cons,Nat.cast_add,Nat.cast_one,← sub_sub]
        exact (directional hb (A.active v)).2
      · rw [List.map_cons]
        change (fun z => fderiv ℝ (partials _ _) z (0,v)) = _
        rw [e,liftDiff A hb]
        simp
  | cons v xs ih =>
    obtain ⟨b,hb,e⟩ := ih
    refine ⟨_,(directional hb (A.active v)).1,?_⟩
    rw [List.map_cons,List.cons_append]
    change (fun z => fderiv ℝ (partials _ _) z (v,0)) = _
    rw [e,liftDiff A hb]
    simp

private lemma valueEstimate (ha : IsSymbol univ m a) (K : Set (E p)) (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ z, ‖a (x,z)‖ ≤ C * rho z ^ m := by
  have e : coords (0 : MI p) = [] := by simp [coords,List.flatMap_eq_nil_iff]
  simpa [mixed,e,partials] using
    ha.2.2 K (subset_univ _) hk 0 0

theorem liftBounds : Spec.liftBounds := by
  intro n p q A m a ha K hk N
  have h (α β : MI n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ z,
      ‖mixed α β (liftSymbol A a) (x,z)‖ ≤ C * rho (A.active z) ^ (m - degree β) := by
    obtain ⟨b,hb,e⟩ := liftWords A ha (coords α) (coords β)
    rw [coord_len] at hb
    obtain ⟨C,hC,h⟩ := valueEstimate hb _ (hk.image A.active.continuous)
    refine ⟨C,hC, fun x hx z => ?_⟩
    rw [mixed,e]
    exact h _ (mem_image_of_mem _ hx) _
  choose C _ hc using h
  let S := Iic (fun _ : Fin n => N)
  have hs : S.Finite := Set.Finite.pi' (fun _ : Fin n => Set.finite_le_nat N)
  obtain ⟨B,hB⟩ := ((hs.prod hs).image (fun t => C t.1 t.2)).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun x hx z α β hN => (hc α β x hx z).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by unfold rho; positivity)
  have le (γ : MI n) (hγ : degree γ ≤ N) : γ ∈ S := fun i =>
    (Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hγ
  exact le_max_of_le_right (hB ⟨(α,β),⟨le α (by omega),le β (by omega)⟩,rfl⟩)

variable {ε : ℝ}

private lemma radialCut (he : 0 < ε) :
    SymbolCutoff (fun z : E n => (radial ε z : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (radialSmooth ε),?_,2/ε,?_⟩
  · have h : Continuous (fun z : E n => ε * ‖z‖) := by fun_prop
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds (show ε * ‖(0:E n)‖ < 1 by simp))] with z hz
    simp [small he z (le_of_lt hz)]
  · intro z hz
    have h : 2 ≤ ε * ‖z‖ := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hz).le
    have hh : radial ε z = 1 := by
      apply Real.smoothTransition.one_of_one_le
      nlinarith
    simp [hh]

private lemma cutoffOrder (he : 0 < ε) :
    IsSymbol univ 0 (fun z : E n × E n => ((1 - removed A ε z.2 : ℝ) : ℂ)) := by
  let f : Sym n := fun z => ((1 - cone A ε z.2 : ℝ) : ℂ)
  have hh : HomogeneousOn univ 0 f := by
    intro x _ z _ t ht
    simp [f,((cutoffs A ε he).2.2.2 z).2.2.1 t ht]
  have hs : ContDiffOn ℝ ∞ f (univ ×ˢ {z | z ≠ 0}) := by
    intro z hz
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (contDiffAt_const.sub ((coneSmooth A he hz.2).comp z contDiffAt_snd))).contDiffWithinAt
  have hb := cutoffSymbol isOpen_univ hh hs (radialCut he)
  apply transfer isOpen_univ _ hb.2.2 (2/ε)
  · intro z hz
    have ht : 2 ≤ ε * ‖z.2‖ := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hz).le
    have hr := ((cutoffs A ε he).2.2.2 z.2).2.2.2.2.2.2.1 ht
    simp [removed,f,hr]
  · exact (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub ((removedSmooth A he).comp contDiff_snd))).contDiffOn

private lemma rhoActive (z : E n) : rho (A.active z) ≤ rho z := by
  apply Real.sqrt_le_sqrt
  linarith [A.split z,sq_nonneg ‖A.passive z‖]

private lemma goodBound (ha : IsSymbol univ m a) (K : Set (E n)) (hk : IsCompact K)
    (N : ℕ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ z,
      ε / (2*ε+2) * rho z ≤ rho (A.active z) →
      Bound N B m (liftSymbol A a) (x,z) := by
  obtain ⟨B,hB,h⟩ := liftBounds A ha K hk N
  let c := ε / (2*ε+2)
  have hp : 0 < c := by unfold c; positivity
  have hl : c ≤ 1 := by unfold c; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨B * max 1 (c ^ (m-N)), by positivity, ?_⟩
  intro x hx z hz α β hab
  apply (h x hx z α β hab).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  have hr : 0 < rho z := by unfold rho; positivity
  rcases le_total 0 (m - degree β) with ht|ht
  · apply (Real.rpow_le_rpow (by unfold rho; positivity) (rhoActive A z) ht).trans
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · have hw := Real.rpow_le_rpow_of_nonpos (mul_pos hp hr) hz ht
    rw [Real.mul_rpow hp.le hr.le] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right
      (Real.rpow_le_rpow_of_exponent_ge hp hl (sub_le_sub_left
        (Nat.cast_le.mpr (show degree β ≤ N by omega)) _))) (by positivity))

theorem liftOrder : Spec.liftOrder := by
  intro n p q A m a ha ε he
  have hs : ContDiff ℝ ∞ (liftSymbol A a) :=
    (smoothSym ha).comp (A.active.prodMap A.active).contDiff
  have hb := cutoffOrder A he
  refine ⟨isOpen_univ,hs.contDiffOn.mul hb.2.1,?_⟩
  intro K hK hk α β
  let N := degree α + degree β
  obtain ⟨C,hC,hc⟩ := goodBound A ha K hk N he
  obtain ⟨D,hD,hd⟩ := C01_02.finite_bounds (hb.2.2 K hK hk) N
  obtain ⟨B,hB,h⟩ := C01_02.product_bounds N C D hC hD
  refine ⟨B,hB,?_⟩
  intro x hx z
  by_cases hw : ε / (2*ε+2) * rho z ≤ rho (A.active z)
  · have hg := h isOpen_univ (mem_univ x) hs.contDiffOn hb.2.1 (hc x hx z hw) (hd x hx z)
    rw [add_zero] at hg
    exact hg α β le_rfl
  have ho : ∀ᶠ y : E n × E n in 𝓝 (x,z),
      rho (A.active y.2) < ε / (2*ε+2) * rho y.2 := by
    have hc' : Continuous (fun y : E n × E n => rho (A.active y.2)) := by unfold rho; fun_prop
    have hd' : Continuous (fun y : E n × E n => ε / (2*ε+2) * rho y.2) := by unfold rho; fun_prop
    exact (isOpen_lt hc' hd').mem_nhds (lt_of_not_ge hw)
  have eq : retained A ε (liftSymbol A a) =ᶠ[𝓝 (x,z)] 0 := by
    filter_upwards [ho] with y hy
    have hr : removed A ε y.2 = 1 := by
      by_contra hn
      exact hy.not_ge (reverseWeight A he _ hn)
    simp [retained,hr]
  have e : mixed α β (retained A ε (liftSymbol A a)) (x,z) =
      mixed α β 0 (x,z) := (peq eq _).eq_of_nhds
  rw [e]
  have hz (ds : List (E n × E n)) : partials ds 0 = 0 := by
    induction ds with
    | nil => rfl
    | cons v ds ih =>
      change (fun y => fderiv ℝ (partials ds 0) y v) = _
      rw [ih]
      simp
      rfl
  rw [mixed,hz,Pi.zero_apply,norm_zero]
  unfold rho
  positivity

private lemma termRegular (he : 0 < ε) (h : HomogeneousOn univ m a)
    (hs : ContDiffOn ℝ ∞ a (univ ×ˢ {w | w ≠ 0})) :
    HomogeneousOn univ m (liftTerm A ε a) ∧
      ContDiffOn ℝ ∞ (liftTerm A ε a) (univ ×ˢ {w | w ≠ 0}) := by
  constructor
  · intro x _ z hz t ht
    simp only [liftTerm, liftSymbol, map_smul, ((cutoffs A ε he).2.2.2 z).2.2.1 t ht]
    by_cases hw : A.active z = 0
    · have hc := ((cutoffs A ε he).2.2.2 z).2.2.2.1 hz
        (by rw [hw,norm_zero]; positivity)
      simp [hc]
    rw [h _ (mem_univ _) _ hw t ht, smul_mul_assoc]
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hw : A.active z.2 = 0
    · have hn : z.2 ≠ 0 := hz.2
      have hp : A.passive z.2 ≠ 0 := by
        intro e
        have H := A.split z.2
        simp [hw,e,hn] at H
      have hlt : ‖A.active z.2‖ < ε * ‖A.passive z.2‖ := by rw [hw,norm_zero]; positivity
      have H : ∀ᶠ y : E n × E n in 𝓝 z, ‖A.active y.2‖ < ε * ‖A.passive y.2‖ :=
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hlt
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [H] with y hy
      have hny : y.2 ≠ 0 := by intro e; simp [e] at hy
      simp [liftTerm,((cutoffs A ε he).2.2.2 y.2).2.2.2.1 hny hy.le]
    have ho : IsOpen ((univ : Set (E p)) ×ˢ {w : E p | w ≠ 0}) :=
      isOpen_univ.prod (isOpen_ne_fun continuous_id continuous_const)
    have hd : ContDiffAt ℝ ∞ (liftSymbol A a) z :=
      (hs.contDiffAt (ho.mem_nhds (show (A.active z.1,A.active z.2) ∈ _ from
        ⟨trivial,hw⟩))).comp z (A.active.prodMap A.active).contDiff.contDiffAt
    exact hd.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (contDiffAt_const.sub ((coneSmooth A he hz.2).comp z contDiffAt_snd)))

theorem liftClassical : Spec.liftClassical := by
  intro n p q A m a χ b ha ε he ψ hψ
  have ht (j : ℕ) := termRegular A he (ha.2.2.1 j).1 (ha.2.2.1 j).2
  have hl := liftOrder A ha.1 ε he
  refine ⟨hl,hψ,ht,?_⟩
  intro N hN
  have hr := liftOrder A (ha.2.2.2 N hN) ε he
  obtain ⟨R,hR⟩ := ha.2.1.2.2
  obtain ⟨S,hS⟩ := hψ.2.2
  let c := ε / (2*ε+2)
  have cp : 0 < c := by unfold c; positivity
  refine transfer isOpen_univ ?_ hr.2.2 (max (max S (2/ε)) ((1+R)/c)) ?_
  · intro z hz
    apply (hl.2.1 z hz).sub
    exact ContDiffWithinAt.sum (fun j _ =>
      (smoothCut isOpen_univ (ht j).2 hψ (mem_univ z.1)).contDiffWithinAt)
  · intro z hz
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hz
    obtain ⟨h3,h4⟩ := max_lt_iff.mp h1
    have ht' : 2 ≤ ε * ‖z.2‖ := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp h4).le
    have hrad := ((cutoffs A ε he).2.2.2 z.2).2.2.2.2.2.2.1 ht'
    by_cases hw : cone A ε z.2 = 1
    · simp [retained,removed,liftTerm,remainderSym,hrad,hw]
    have hc := reverseWeight A he z.2 (by simpa [removed,hrad] using hw)
    have h5 : 1 + R < c * ‖z.2‖ := by rw [mul_comm]; exact (div_lt_iff₀ cp).mp h2
    have h6 : ‖z.2‖ ≤ rho z.2 := Real.le_sqrt_of_sq_le (by linarith)
    have h7 : rho (A.active z.2) ≤ 1 + ‖A.active z.2‖ :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg (A.active z.2)]⟩
    have h8 : R < ‖A.active z.2‖ := by
      change c * _ ≤ _ at hc
      linarith [mul_le_mul_of_nonneg_left h6 cp.le]
    simp only [retained,removed,liftTerm,liftSymbol,remainderSym,hrad,hR _ h8,hS _ h3,
      one_mul,sub_mul,Finset.sum_mul]

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open KernelLimit
variable {n : ℕ} {m : ℝ}

private lemma kernelPsi {a : Sym n} (ha : IsSymbol univ m a) {K : FullKernel n}
    (hk : IsAmplitudeKernel (left a) K) : IsPsi m K := by
  have hp := leftAmplitude (U := ⊤) ha
  obtain ⟨k,h,eq,_⟩ := regular hp hk
  exact ⟨⟨k,h,eq⟩,fun x hx => ⟨⊤,hx,K,⟨le_rfl,fun _ => rfl⟩,_,hp,hk⟩⟩

theorem quantized : Spec.quantized := by
  rintro n p q A m a b ⟨χ,d,ha,hb⟩ ε he
  have h := liftClassical A ha ε he _ (radialCut (n := n) he)
  obtain ⟨K,hK,_⟩ := distributionLimit (leftAmplitude (U := ⊤) h.1)
  have hl : HasLeftSymbol m K (retained A ε (liftSymbol A a)) := by
    refine ⟨h.1,K,hK,?_⟩
    rw [sub_self]
    refine ⟨0,contDiffOn_const,fun φ => ?_⟩
    simp [kernelPairing]
  refine ⟨K,⟨kernelPsi h.1 hK,fun x hx =>
    ⟨⊤,hx,_,⟨K,⟨le_rfl,fun _ => rfl⟩,hl⟩,_,_,h⟩⟩,hl,⟨_,_,h,?_⟩,agreement h.1 hK⟩
  intro x _ z hz
  by_cases hw : A.active z = 0
  · have hc := ((cutoffs A ε he).2.2.2 z).2.2.2.1 hz
      (by rw [hw,norm_zero]; positivity)
    simp [liftTerm,hc]
  simp only [liftTerm,liftSymbol,hb _ (mem_univ _) _ hw]

theorem smoothLift : Spec.smoothLift := by
  intro n p q A a ha ε he
  have h (r : ℝ) := liftOrder A (ha r) ε he
  obtain ⟨K,hK,_⟩ := distributionLimit (leftAmplitude (U := ⊤) (h 0))
  exact ⟨K,ProperCalculus.smoothing.mp (fun r => kernelPsi (h r) hK),agreement (h 0) hK⟩

theorem smoothRectangle : Spec.smoothRectangle := by
  intro p U K hK χ ψ
  have h (r : ℝ) : ∃ a : Sym p, IsSymbol univ r a ∧
      (∀ x ∉ tsupport χ, ∀ ξ, a (x,ξ) = 0) ∧
      ∀ u v : Tests p,
        kernelAction K (P102.U4.coefficientTestProduct ⟨u,u.contDiff.contDiffOn⟩ ψ)
          (P102.U4.coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ χ) =
          testPairing (Op a u) v := by
    obtain ⟨d,L,hd,hl,e⟩ := ProperAction.local_rectangle (ProperCalculus.psi_of_smooth hK r) χ ψ
    obtain ⟨a,ha,hs,eq⟩ := ProperAction.localized_amplitude hd hl χ ψ
    exact ⟨a,ha,hs,fun u v => (e u v).1.trans (eq u v)⟩
  obtain ⟨a,ha,hs,eq⟩ := h 0
  refine ⟨a,?_,hs,eq⟩
  intro r
  obtain ⟨b,hb,_,eb⟩ := h r
  rw [ProperCalculus.op_injective ha hb (fun u v => (eq u v).symm.trans (eb u v))]
  exact hb

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

open KernelLimit Bookkeeping
open private prod_bound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail
variable {n p q : ℕ} (A : Axes n p q) {a : Sym p}

private lemma sliceWord {m : ℝ} (ha : IsSymbol univ m a) (l : List (E n)) :
    ∃ b : Sym p, IsSymbol univ m b ∧
      ∀ x z, partials l (fun y => liftSymbol A a (y,z)) x = liftSymbol A b (x,z) := by
  induction l with
  | nil => exact ⟨a,ha,fun _ _ => rfl⟩
  | cons v l ih =>
    obtain ⟨b,hb,e⟩ := ih
    refine ⟨_,(directional hb (A.active v)).1,?_⟩
    intro x z
    change fderiv ℝ (partials l _) x v = _
    have h : ContDiff ℝ ∞ (liftSymbol A b) :=
      (smoothSym hb).comp (A.active.prodMap A.active).contDiff
    have eq := congrFun (liftDiff A hb (v,0)) (x,z)
    simp only [map_zero] at eq
    rw [funext (fun y => e y z)]
    change fderiv ℝ (liftSymbol A b ∘ (fun y => (id y,z))) x v = _
    rw [fderiv_comp x (h.differentiable (by simp) _) (differentiableAt_id.prodMk
      (differentiableAt_const z)), DifferentiableAt.fderiv_prodMk differentiableAt_id (differentiableAt_const z)]
    simpa using eq

private lemma localizedWeight {m : ℝ} (ha : IsSymbol univ m a) (f : Tests n) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ tsupport f, ∀ z, ∀ α : MI n, degree α ≤ N →
      ‖partials (coords α) (fun y => f y * liftSymbol A a (y,z)) x‖ ≤ B * rho (A.active z) ^ m := by
  have h (l : List (E n)) : ∃ C : ℝ, ∀ x ∈ tsupport f, ∀ z : E n,
      ‖partials l (fun y => f y * liftSymbol A a (y,z)) x‖ ≤ C * rho (A.active z) ^ m := by
    have hd (u v : List (E n)) : ∃ D : ℝ, ∀ x ∈ tsupport f, ∀ z : E n,
        ‖partials u f x * partials v (fun y => liftSymbol A a (y,z)) x‖ ≤ D * rho (A.active z) ^ m := by
      obtain ⟨b,hb,e⟩ := sliceWord A ha v
      obtain ⟨C,_,hc⟩ := valueEstimate hb _ (f.hasCompactSupport.image A.active.continuous)
      obtain ⟨D,hD⟩ := f.hasCompactSupport.exists_bound_of_continuousOn
        (BoundaryJets.smooth_partials f.contDiff u).continuous.continuousOn
      refine ⟨D*C,fun x hx z => ?_⟩
      have he := hc _ (mem_image_of_mem _ hx) (A.active z)
      rw [norm_mul,e,mul_assoc]
      exact mul_le_mul (hD _ hx) he (norm_nonneg _) ((norm_nonneg _).trans (hD _ hx))
    choose D hd using hd
    have hs := l.sublists.finite_toSet
    obtain ⟨M,hM⟩ := ((hs.prod hs).image (fun t => D t.1 t.2)).bddAbove
    refine ⟨2^l.length * M,fun x hx z => ?_⟩
    have ht : ContDiff ℝ ∞ (fun y => liftSymbol A a (y,z)) :=
      ((smoothSym ha).comp (A.active.prodMap A.active).contDiff).comp
        (contDiff_id.prodMk contDiff_const)
    rw [mul_assoc]
    apply prod_bound isOpen_univ (mem_univ x) f.contDiff.contDiffOn ht.contDiffOn
    intro u v hu hv _
    exact (hd u v x hx z).trans (mul_le_mul_of_nonneg_right
      (hM ⟨(u,v),⟨List.mem_sublists.mpr hu,List.mem_sublists.mpr hv⟩,rfl⟩) (by unfold rho; positivity))
  choose C hc using h
  have hs : (Iic (fun _ : Fin n => N)).Finite :=
    Set.Finite.pi' (fun _ : Fin n => Set.finite_le_nat N)
  obtain ⟨B,hB⟩ := (hs.image (fun α => C (coords α))).bddAbove
  refine ⟨max B 0,le_max_right _ _,fun x hx z α hα => (hc (coords α) x hx z).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by unfold rho; positivity)
  exact le_max_of_le_left (hB ⟨α,fun i =>
    (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hα,rfl⟩)

private lemma phaseInt {b : Sym n} (hb : Continuous b) {C : ℝ} (x : E n)
    (h : ∀ z, ‖b (x,z)‖ ≤ C * rho z) (φ : Tests n) :
    Integrable (fun z => phaseInput b φ z x) (euclideanVolume n) := by
  have hu := (FourierScale.l1 (n := n) φ
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)).1
  have ht : Continuous (fun z => phaseInput b φ z x) := by
    unfold phaseInput dot
    exact Continuous.mul (by fun_prop) ((hb.comp (continuous_const.prodMk continuous_id)).mul hu)
  refine ((rho_pow_integrable 1 φ).const_mul C).mono' ht.aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_phaseInput,Real.rpow_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)

private lemma op_difference (ha : IsSymbol univ 1 a) {ε : ℝ} (he : 0 < ε)
    (f : Tests n) (φ : Tests n) :
    Op (errorSymbol A ε (fun z => f z.1 * liftSymbol A a z)) φ =
      fun x => f x * (Op (liftSymbol A a) φ x - Op (retained A ε (liftSymbol A a)) φ x) := by
  funext x
  obtain ⟨C,hC,hc⟩ := valueEstimate ha _ (isCompact_singleton (x := A.active x))
  have ht : ContDiff ℝ ∞ (liftSymbol A a) :=
    (smoothSym ha).comp (A.active.prodMap A.active).contDiff
  have hi := phaseInt ht.continuous (C := C) x (fun z => by
    have hl := hc _ rfl (A.active z)
    rw [Real.rpow_one] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (rhoActive A z) hC)) φ
  have hb := liftOrder A ha ε he
  obtain ⟨D,_,hd⟩ := valueEstimate hb _ (isCompact_singleton (x := x))
  have hj := phaseInt (smoothSym hb).continuous (C := D) x (fun z => by
    simpa using hd _ rfl z) φ
  unfold phaseInput at hi hj
  unfold Op inverseFourier
  rw [← mul_sub,← integral_sub hi hj,mul_left_comm (f x),← integral_const_mul (f x)]
  congr 1

  apply integral_congr_ae
  filter_upwards with z
  simp only [errorSymbol,retained,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem localizedError : Spec.localizedError := by
  intro n p q A a ha f s
  obtain ⟨N,C,hC,h⟩ := localError A s _ f.hasCompactSupport
  obtain ⟨B,hB,hb⟩ := localizedWeight A ha f N
  simp only [Real.rpow_one] at hb
  have hd : ContDiff ℝ ∞ (liftSymbol A a) :=
    (smoothSym ha).comp (A.active.prodMap A.active).contDiff
  refine ⟨C*B,mul_nonneg hC hB,fun ε he => ?_⟩
  obtain ⟨L,hl,hn,ht⟩ := h _ ((f.contDiff.comp contDiff_fst).mul hd)
    (fun x z hx => by simp [image_eq_zero_of_notMem_tsupport hx]) B hB hb ε he
  refine ⟨L,hl,hn,fun φ u hu => ?_⟩
  have e := ht φ u hu
  simp only [Function.comp_apply] at e
  rw [op_difference A ha he f φ] at e
  exact e

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open KernelLimit

theorem productCharts : Spec.productCharts := by
  intro p q
  let u : E (p+q) ≃ₗᵢ[ℝ] WithLp 2 (E p × E q) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))
  let e := u.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ (E p) (E q))
  have h (x y) : dot x y = dot (e x).1 (e y).1 + dot (e x).2 (e y).2 :=
    (u.inner_map_map x y).symm.trans (WithLp.prod_inner_apply _ _)
  have he : MeasurePreserving e := (WithLp.volume_preserving_ofLp _ _).comp u.measurePreserving
  refine ⟨{ active := (ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap
            passive := (ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap
            split := ?_
            dim := rfl
            coord := e
            components := fun _ => rfl
            volume := he
            inner := h }⟩
  intro x
  change ‖x‖ ^ 2 = ‖(e x).1‖^2 + ‖(e x).2‖^2
  simpa only [dot,real_inner_self_eq_norm_sq] using h x x

variable {n p q : ℕ} (A : ProductChart n p q) (φ : Tests n)

private lemma parts (x : E p) (y : E q) :
    A.active (A.coord.symm (x,y)) = x ∧ A.passive (A.coord.symm (x,y)) = y := by
  have h := A.components (A.coord.symm (x,y))
  rw [A.coord.apply_symm_apply] at h
  exact Prod.mk.inj h.symm

private lemma changeVars (g : E n → ℂ) :
    (∫ z, g z) = ∫ w : E p × E q, g (A.coord.symm w) ∂volume.prod volume := by
  let e := A.coord.toHomeomorph.toMeasurableEquiv
  have h : MeasurePreserving e := A.volume
  exact ((h.symm e).integral_comp' g).symm

private lemma integrableChange {g : E n → ℂ} (h : Integrable g) :
    Integrable (fun w : E p × E q => g (A.coord.symm w)) (volume.prod volume) := by
  let e := A.coord.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e := A.volume
  exact (he.symm e).integrable_comp_of_integrable h

private def partialTransform (ξ : E p) (y : E q) :=
  JointExpansions.AN19.fourier (fun x => φ (A.coord.symm (x,y))) ξ

private lemma partialRegular (ξ : E p) :
    Continuous (partialTransform A φ ξ) ∧ Integrable (partialTransform A φ ξ) := by
  let K := A.coord '' tsupport φ
  have hk : IsCompact K := φ.hasCompactSupport.image A.coord.continuous
  have hv (x : E p) (y : E q) (h : (x,y) ∉ K) : φ (A.coord.symm (x,y)) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun he => h ⟨_,he,A.coord.apply_symm_apply _⟩)
  have hc : Continuous (partialTransform A φ ξ) := by
    apply continuousOn_univ.mp
    unfold partialTransform JointExpansions.AN19.fourier euclideanVolume
    apply continuousOn_integral_of_compact_support (hk.image continuous_fst)
    · apply Continuous.continuousOn
      unfold Function.uncurry dot
      exact Continuous.mul (by fun_prop) (φ.continuous.comp (A.coord.symm.continuous.comp
        (continuous_snd.prodMk continuous_fst)))
    · intro y x _ hx
      dsimp only
      rw [hv x y (fun h => hx ⟨_,h,rfl⟩), mul_zero]
  refine ⟨hc, hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hk.image continuous_snd) ?_)⟩
  intro y hy
  by_contra hn
  apply hy
  have he (x : E p) := hv x y (fun h => hn ⟨_,h,rfl⟩)
  simp [partialTransform,JointExpansions.AN19.fourier,he]

private lemma partialFourier (ξ : E p) (η : E q) :
    JointExpansions.AN19.fourier (partialTransform A φ ξ) η = JointExpansions.AN19.fourier φ (A.coord.symm (ξ,η)) := by
  let g := fun z => Complex.exp (-Complex.I * (dot z (A.coord.symm (ξ,η)) : ℂ)) * φ z
  have hg : Integrable g := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold g dot
      exact Continuous.mul (by fun_prop) φ.continuous
    · exact φ.hasCompactSupport.mul_left
  change _ = ∫ z, g z
  rw [changeVars A g, integral_prod_symm _ (integrableChange A hg)]
  unfold JointExpansions.AN19.fourier partialTransform JointExpansions.AN19.fourier euclideanVolume
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [g,A.inner,(parts A x y).1,(parts A x y).2,(parts A ξ η).1,(parts A ξ η).2,
    Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

private lemma passiveInversion (y : E q) :
    ∀ᵐ ξ : E p ∂volume, partialTransform A φ ξ y =
      inverseFourier (fun η => JointExpansions.AN19.fourier φ (A.coord.symm (ξ,η))) y := by
  have hi : Integrable (JointExpansions.AN19.fourier φ) := by
    obtain ⟨g,hg⟩ := (FourierScale.schwartz (n := n)
      (φ.hasCompactSupport.toSchwartzMap φ.contDiff)).1
    change ⇑g = JointExpansions.AN19.fourier φ at hg
    rw [← hg]
    exact g.integrable
  filter_upwards [(integrableChange A hi).prod_right_ae] with ξ hξ
  rw [← funext (partialFourier A φ ξ)] at hξ ⊢
  obtain ⟨hc,hf⟩ := partialRegular A φ ξ
  exact ((FourierScale.l1 _ hf).2.2.2 hξ).2 _ hc.continuousAt

private lemma selectSlice (y : E q) :
    ∃ u : Tests p, ∀ x, u x = φ (A.coord.symm (x,y)) := by
  let u := fun x => φ (A.coord.symm (x,y))
  have hs : HasCompactSupport u := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((φ.hasCompactSupport.image A.coord.continuous).image continuous_fst)
    intro x hx
    exact ⟨(x,y),⟨_,subset_tsupport _ hx,A.coord.apply_symm_apply _⟩,rfl⟩
  have hd : ContDiff ℝ ∞ u :=
    φ.contDiff.comp (A.coord.symm.contDiff.comp (contDiff_id.prodMk contDiff_const))
  exact ⟨⟨u,hd,hs,subset_univ _⟩,fun x => rfl⟩

theorem slices : Spec.slices := by
  intro n p q A a ha φ y
  obtain ⟨u,hu⟩ := selectSlice A φ y
  refine ⟨u,hu,fun x => ?_⟩
  let w := A.coord.symm (x,y)
  let g := fun z => phaseInput (liftSymbol A.toAxes a) φ z w
  have hg : Integrable g := by
    obtain ⟨C,hC,hc⟩ := valueEstimate ha _ (isCompact_singleton (x := A.active w))
    have ht : ContDiff ℝ ∞ (liftSymbol A.toAxes a) :=
      (smoothSym ha).comp (A.active.prodMap A.active).contDiff
    apply phaseInt ht.continuous (C := C)
    intro z
    have hl := hc _ rfl (A.active z)
    rw [Real.rpow_one] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (rhoActive A.toAxes z) hC)
  let r := 2 * (Real.pi : ℂ)
  change (r^n)⁻¹ * (∫ z, g z) = (r^p)⁻¹ * ∫ ξ, phaseInput a u ξ x
  rw [changeVars A g, integral_prod _ (integrableChange A hg),show r^n = r^p * r^q by rw [A.dim,pow_add],mul_inv,
    mul_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [passiveInversion A φ y] with ξ hξ
  have hu' : JointExpansions.AN19.fourier u ξ = partialTransform A φ ξ y :=
    congrArg (fun f => JointExpansions.AN19.fourier f ξ) (funext hu)
  unfold phaseInput
  rw [hu',hξ]
  unfold inverseFourier euclideanVolume
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  simp only [g,w,phaseInput,liftSymbol,A.inner,(parts A x y).1,(parts A x y).2,
    (parts A ξ η).1,(parts A ξ η).2,Complex.ofReal_add,mul_add,Complex.exp_add,r]
  ring

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open BundleProductSymbols
open private peq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail

private lemma pad {n} {U : Opens (E n)} (f : TestSpace U) (v : Tests n) :
    clip f (localTest (whole (ClosedDuality.larger f)) v) = localTest f v := by
  ext x
  change v x * ClosedDuality.larger f x * f x = v x * f x
  by_cases h : x ∈ tsupport f
  · rw [ClosedDuality.larger_eq f _ h,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport h]

theorem separateEntries : Spec.separateEntries := by
  intro n p q A D T K hk i j a b χ ψ sep
  have hd : Disjoint (region A i χ) (region A j ψ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact sep x hx y hy e.symm
  obtain ⟨H,hH,_,e⟩ := (away_piece hk hd a b).realize
  obtain ⟨d,hd,_,h⟩ := smoothRectangle hH (whole (ClosedDuality.larger χ))
    (whole (ClosedDuality.larger ψ))
  refine ⟨d,hd,fun u v => ?_⟩
  rw [← h u v,← e]
  change K.val i j a b _ = K.val i j a b
    (productTest (clip χ (localTest (whole (ClosedDuality.larger χ)) v))
      (clip ψ (localTest (whole (ClosedDuality.larger ψ)) u)))
  rw [pad,pad]

variable {n : ℕ} {U : Opens (E n)} {m : ℝ} {a : Sym n}

/-- Zero extension is smooth after cutting strictly inside the chart. -/
private lemma extendLeft (χ : TestSpace U) (ha : IsSymbol U m a) :
    IsSymbol univ m (fun z => χ z.1 * a z) := by
  let b : Sym n := fun z => χ z.1 * a z
  have hb := MicrolocalInverse.localizeSymbol χ ha
  have ht (z : E n × E n) (hz : z.1 ∉ tsupport χ) : b =ᶠ[𝓝 z] 0 := by
    filter_upwards [(continuousAt_fst (p := z)).eventually
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds hz)] with w hw
    simp [b,image_eq_zero_of_notMem_tsupport (show w.1 ∉ tsupport χ from hw)]
  refine ⟨isOpen_univ,?_,?_⟩
  · intro z _
    apply ContDiffAt.contDiffWithinAt
    by_cases hz : z.1 ∈ tsupport χ
    · exact hb.2.1.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds ⟨χ.tsupport_subset hz,trivial⟩)
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (ht z hz)
  · intro K _ _ α β
    obtain ⟨C,hC,h⟩ := hb.2.2 _ χ.tsupport_subset χ.hasCompactSupport α β
    refine ⟨C,hC,fun x _ z => ?_⟩
    by_cases hx : x ∈ tsupport χ
    · exact h x hx z
    have he : mixed α β b (x,z) = mixed α β 0 (x,z) := (peq (ht (x,z) hx) _).eq_of_nhds
    have hz (ds : List (E n × E n)) : partials ds 0 = 0 := by
      induction ds with
      | nil => rfl
      | cons v ds ih =>
        change (fun y => fderiv ℝ (partials ds 0) y v) = _
        rw [ih]
        simp
        rfl
    change ‖mixed α β b (x,z)‖ ≤ _
    rw [he,mixed,hz,Pi.zero_apply,norm_zero]
    unfold rho
    positivity

private lemma extendLeading {b : Sym n} (χ : TestSpace U) (ha : PrincipalHomogeneous U m a b) :
    PrincipalHomogeneous univ m (fun z => χ z.1 * a z) (fun z => χ z.1 * b z) := by
  obtain ⟨ψ,d,⟨h,hψ,hd,hr⟩,hb⟩ := ha
  refine ⟨ψ,fun j z => χ z.1 * d j z,⟨extendLeft χ h,hψ,?_,?_⟩,?_⟩
  · intro j
    constructor
    · intro x _ z hz t ht
      by_cases hx : x ∈ tsupport χ
      · dsimp only
        rw [(hd j).1 x (χ.tsupport_subset hx) z hz t ht,mul_smul_comm]
      simp [image_eq_zero_of_notMem_tsupport hx]
    · intro z hz
      apply ContDiffAt.contDiffWithinAt
      by_cases hx : z.1 ∈ tsupport χ
      · have ho : IsOpen ((U : Set (E n)) ×ˢ {z : E n | z ≠ 0}) :=
          U.isOpen.prod (isOpen_ne_fun continuous_id continuous_const)
        exact (χ.contDiff.comp contDiff_fst).contDiffAt.mul
          ((hd j).2.contDiffAt (ho.mem_nhds ⟨χ.tsupport_subset hx,hz.2⟩))
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(continuousAt_fst (p := z)).eventually
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx)] with w hw
      simp [image_eq_zero_of_notMem_tsupport (show w.1 ∉ tsupport χ from hw)]
  · intro N hN
    convert extendLeft χ (hr N hN) using 1
    funext z
    simp only [remainderSym,mul_sub,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · intro x _ z hz
    by_cases hx : x ∈ tsupport χ
    · exact congrArg (χ x * ·) (hb x (χ.tsupport_subset hx) z hz)
    simp [image_eq_zero_of_notMem_tsupport hx]

theorem diagonalEntry : Spec.diagonalEntry := by
  rintro n U m K a b ⟨ha,H,hH,hs⟩ hb χ ψ
  obtain ⟨d,hd,_,e⟩ := smoothRectangle hs χ ψ
  refine ⟨d,hd,extendLeading χ hb,?_⟩
  intro u v
  have he : kernelAction K (localTest ψ u) (localTest χ v) -
      kernelAction H (localTest ψ u) (localTest χ v) = testPairing (Op d u) v := e u v
  rw [← he,KernelLimit.agreement ha hH]
  suffices testPairing (Op a (localTest ψ u)) (localTest χ v) =
      testPairing (Op (fun z => χ z.1 * a z) (whole (localTest ψ u))) v by rw [this]; abel
  apply integral_congr_ae
  filter_upwards with x
  change Op a (localTest ψ u) x * (v x * χ x) =
    Op (fun z => χ z.1 * a z) (whole (localTest ψ u)) x * v x
  have h (z : E n) : JointExpansions.AN19.fourier (whole (localTest ψ u)) z =
      JointExpansions.AN19.fourier (localTest ψ u) z := rfl
  unfold Op inverseFourier
  simp only [h, mul_assoc (χ x),mul_left_comm _ (χ x),integral_const_mul]
  ring

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Psi Sobolev.Scale SobolevCore Quantize Fredholm
open P102.U4 (testToSchwartz)
open BundleProductKernel (single)
open LocalCalculus (pairSection fitsDst values)
open private coord synth pos norm_eq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity

variable {M : Manifold} {D T : SmoothBundle M ℂ} (hM : Closed M) (C : Presentation D T)

private lemma inputFormula (j : C.atlas.Index) (η : TestSpace (patch C.atlas j))
    (b : Fin D.rank) (f : D.sections) (t : E M.dim) :
    inputCut hM C f η b t = η t * chartComponent C D j f b t := by
  change η t * chartValue (fieldSection hM f.val) (C.center j) t b = _
  by_cases h : t ∈ tsupport η
  · obtain ⟨hh,eq⟩ := patchBack hM C j (η.tsupport_subset h)
    simp only [chartValue,dite_eq_left hh,fieldSection]
    change η t * (D.coord (C.center j) ((bundleChart D hM (C.center j)).symm t) (f.val _) b) = _
    rw [eq]
    rfl
  simp [image_eq_zero_of_notMem_tsupport h]

private lemma componentPair (i : C.atlas.Index) (r : Fin T.rank) (f : T.sections)
    (v : TestSpace (patch C.atlas i)) :
    pairSection C (fitsDst C) i (single r v) f = testPairing (chartComponent C T i f r) v := by
  unfold pairSection
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fintype.sum_eq_single r]
  · simp only [single,ite_true]
    rfl
  intro l hl
  simp [single,hl,testPairing]

private lemma componentSingle (W : BundleCalculus.Cutoffs C.atlas) (k : W.I)
    {Q : Sobolev.Partition T univ} (R : Adapted hM C W k Q) (f : T.sections)
    (hs : ∀ x, C.base x ∉ W.block k → f.val x = 0)
    (r : Fin T.rank) (d : E M.dim → ℂ)
    (ds : ∀ z, z ∉ patch C.atlas (W.idx k) → d z = 0)
    (hd : ∀ l : Fin T.rank, ∀ z ∈ patch C.atlas (W.idx k),
      chartComponent C T (W.idx k) f l z = if l = r then d z else 0)
    (v : Tests M.dim) (l : Fin Q.count) (c : Fin T.rank) :
    pairSection C (fitsDst C) (R.j l) (single c (cutBy (R.η l) v)) f =
      if l = R.p ∧ c = r then testPairing d v else 0 := by
  rw [componentPair]
  have zero (i : C.atlas.Index) (z : E M.dim)
      (hz : (C.atlas.chart i).symm z ∉ W.block k) : chartComponent C T i f c z = 0 := by
    unfold chartComponent
    dsimp only
    rw [hs _ (by simpa using hz),map_zero]
    rfl
  by_cases hl : l = R.p
  · subst l
    have aligned (i : C.atlas.Index) (e : i = W.idx k)
        (η : TestSpace (patch C.atlas i))
        (h : ∀ x ∈ W.block k, BundleCalculus.liftCut C.atlas i η x = 1) :
        testPairing (chartComponent C T i f c) (cutBy η v) =
          if c = r then testPairing d v else 0 := by
      subst i
      by_cases hc : c = r
      · rw [ite_eq_left hc]
        apply integral_congr_ae
        filter_upwards with z
        change chartComponent C T _ f c z * (v z * η z) = d z * v z
        by_cases ht : z ∈ patch C.atlas (W.idx k)
        · have he := hd c z ht
          rw [ite_eq_left hc] at he
          rw [← he]
          by_cases hz : (C.atlas.chart (W.idx k)).symm z ∈ W.block k
          · have hh := h _ hz
            rw [BundleCalculus.liftCut,indicator_of_mem ((C.atlas.chart _).map_target ht),
              (C.atlas.chart _).right_inv ht] at hh
            rw [hh,mul_one]
          rw [zero _ _ hz,zero_mul,zero_mul]
        · simp [ds z ht,image_eq_zero_of_notMem_tsupport (fun h => ht (η.tsupport_subset h))]
      rw [ite_eq_right hc]
      unfold testPairing
      apply integral_eq_zero_of_ae
      filter_upwards with z
      change chartComponent C T _ f c z * (v z * η z) = 0
      by_cases ht : z ∈ patch C.atlas (W.idx k)
      · rw [hd c z ht,ite_eq_right hc,zero_mul]
      simp [image_eq_zero_of_notMem_tsupport (fun h => ht (η.tsupport_subset h))]
    simpa using aligned _ R.at_p _ (mainCut hM C W k R)
  rw [ite_eq_right (fun e => hl e.1)]
  unfold testPairing
  apply integral_eq_zero_of_ae
  filter_upwards with z
  change chartComponent C T _ f c z * (v z * R.η l z) = 0
  by_cases ht : z ∈ tsupport (R.η l)
  · rw [zero _ _ (R.away l hl z ht),zero_mul]
  simp [image_eq_zero_of_notMem_tsupport ht]

include hM in
private lemma transferEntry (W : BundleCalculus.Cutoffs C.atlas) (k : W.I)
    (j : C.atlas.Index) (η : TestSpace (patch C.atlas j)) (b : Fin D.rank) (r : Fin T.rank)
    {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s m : ℝ}
    (X : Sobolev.Scale.Model d I s) (Y : Sobolev.Scale.Model d O (s-m)) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ (P : Action D T) (H : Tests M.dim → E M.dim → ℂ),
      (∀ f : D.sections,
        (∀ x, C.base x ∉ W.block k → (P f).val x = 0) ∧
        ∃ u : TestSpace (patch C.atlas j),
          (∀ z, u z = η z * chartComponent C D j f b z) ∧
          ∀ l : Fin T.rank, ∀ z ∈ patch C.atlas (W.idx k),
            chartComponent C T (W.idx k) (P f) l z =
              if l = r then W.outCut k z * H (whole u) z else 0) →
      ∀ (B : ℝ), 0 ≤ B → ∀ L : SobolevSpace M.dim s → SobolevSpace M.dim (s-m),
      (∀ u, sobolevNorm (L u) ≤ B * sobolevNorm u) →
      (∀ (φ : Tests M.dim) (u : SobolevSpace M.dim s), (∀ ψ, u.val ψ = testPairing φ ψ) →
        ∀ ψ : SchwartzTests M.dim, (L u).val ψ =
          testPairing (fun z => W.outCut k z * H φ z) ψ) →
      ∃ G, ExtendsAction ν X Y P G ∧ ‖G‖ ≤ D₀ * B := by
  obtain ⟨Q,⟨R⟩⟩ := adapted_exists hM C W k
  obtain ⟨Z⟩ := model_exists (d := d) hM Q (s-m)
  obtain ⟨F,hF⟩ := changePartition hM Z Y
  obtain ⟨U,hU,hu⟩ := inputBound hM C ν X η b
  refine ⟨‖F‖ * U,by positivity,fun P H hp B hB L hl ht => ?_⟩
  suffices ∃ G, ExtendsAction ν X Z P G ∧ ‖G‖ ≤ U * B by
    obtain ⟨H,hh,hn⟩ := this
    refine ⟨F.comp H,fun f x hx => ?_,?_⟩
    · rw [ContinuousLinearMap.comp_apply,hF]
      exact hh f x hx
    · rw [mul_assoc]
      exact (F.opNorm_comp_le H).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  apply extendEstimate hM ν X Z P (by positivity)
  intro f x y hx hy
  obtain ⟨hs,u,hf,hd⟩ := hp f
  have eq : u = inputCut hM C f η b := by
    ext t
    rw [hf,inputFormula]
  subst u
  let φ := whole (inputCut hM C f η b)
  let φs := testToSchwartz M.dim ℂ φ
  let w := coord s (factor M.dim • J s φs)
  have hw : ∀ v, w.val v = testPairing φ v := by
    intro v
    change synth s ((factor M.dim)⁻¹ • factor M.dim • J s φs) v = _
    rw [inv_smul_smul₀ (pos M.dim).ne',CoordinateSobolev.synthJ]
    rfl
  let g := (factor M.dim)⁻¹ • (coord (s-m)).symm (L w)
  let δ := fun z => W.outCut k z *
    H φ z
  have ds (z) (hz : z ∉ patch C.atlas (W.idx k)) : δ z = 0 := by
    have ho : W.outCut k z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz ((W.outCut k).tsupport_subset h))
    simp [δ,ho]
  have hδ (v : Tests M.dim) :
      synth (s-m) g (testToSchwartz M.dim ℂ v) = testPairing δ v := by
    change (coord (s-m) ((coord (s-m)).symm (L w))).val _ = _
    rw [Equiv.apply_symm_apply]
    exact ht φ w hw _
  have row (l : Fin Q.count) (c : Fin T.rank) :
      mc hM Q Z y (l,c) = factor M.dim • (if l = R.p ∧ c = r then g else 0) := by
    apply readPiece (s := s) (m := m) hM C ν W k Z R _ y hy
    intro v
    rw [componentSingle hM C W k R _ hs r δ ds hd v l c]
    split
    · exact hδ v
    · simpa using ClosedDuality.synth_sum (fun _ : Fin 0 => (0 : Hilbert M.dim)) (s-m) (testToSchwartz M.dim ℂ v)
  have hmc : ‖mc hM Q Z y‖ = ‖factor M.dim • g‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
    erw [Fintype.sum_eq_single (R.p,r)]
    · erw [row]
      simp
    · rintro ⟨l,c⟩ hn
      erw [row]
      simp [show ¬(l = R.p ∧ c = r) from fun e => hn (Prod.ext e.1 e.2)]
  have hbound : ‖mc hM Q Z y‖ ≤ U * B * ‖mc hM I X x‖ := by
    rw [hmc,show factor M.dim • g = _ from smul_inv_smul₀ (pos M.dim).ne' _]
    specialize hl w
    rw [norm_eq,norm_eq] at hl
    apply hl.trans
    rw [show (coord s).symm w = _ from Equiv.symm_apply_apply _ _]
    exact (mul_le_mul_of_nonneg_left (hu f x hx) hB).trans_eq (by ring)
  rw [mc_norm,mc_norm,mul_left_comm (U*B)] at hbound
  exact (mul_le_mul_iff_right₀ (factor_pos M.dim)).mp hbound

theorem entryEstimate : Spec.entryEstimate := by
  intro M hM D T p q A a ha C W k j η b r d ν I O s X Y
  obtain ⟨D₀,hD,transfer⟩ := transferEntry hM C W k j η b r ν X Y
  obtain ⟨B,hB,h⟩ := localizedError A ha (whole (W.outCut k)) s
  refine ⟨D₀*B,by positivity,fun ε he P hp => ?_⟩
  obtain ⟨L,_,hl,ht⟩ := h ε he
  rw [mul_assoc]
  exact transfer P (fun φ z => Op (liftSymbol A a) φ z -
    Op (retained A ε (liftSymbol A a)) φ z) hp _ (mul_nonneg hB he.le) L hl
    (fun φ u hu ψ => (ht φ u hu ψ).2)

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Psi Quantize

theorem finiteEstimate : Spec.finiteEstimate := by
  rintro M hM D T P ⟨n,E',hs,hf⟩ d ν I O s X Y
  have estimate (i : Fin n) : ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Ioo (0:ℝ) 1,
      ∃ L, ExtendsAction ν X Y (E' i ε) L ∧ ‖L‖ ≤ B * ε := by
    obtain ⟨p,q,A,a,C,W,k,j,η,b,r,ha,h⟩ := hf i
    obtain ⟨B,hB,e⟩ := entryEstimate hM A ha C W k j η b r ν X Y
    exact ⟨B,hB,fun ε he => e ε he.1 _ (h ε he)⟩
  choose B hB e using estimate
  refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => hB i),fun ε he => ?_⟩
  choose L hl hb using fun i => e i ε he
  refine ⟨∑ i, L i,?_,?_⟩
  · obtain ⟨g,_,hg⟩ := smoothMap hM ν Y
    intro f x hx
    rw [hg,hs ε he,LinearMap.sum_apply,map_sum,sum_apply]
    exact Finset.sum_congr rfl (fun i _ => (hg _ _).mp (hl i f x hx))
  · rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hb i))

theorem compactLimit : Spec.compactLimit := by
  intro M hM D T P Q hp hq d ν I O s X Y
  obtain ⟨g,_,hg⟩ := smoothMap hM ν Y
  obtain ⟨B,hB,h⟩ := finiteEstimate hM hp ν X Y
  have approx (ε) (he : ε ∈ Ioo (0:ℝ) 1) :
      ∃ L K : X.V →L[ℂ] Y.V, ExtendsAction ν X Y P L ∧ ExtendsAction ν X Y (Q ε) K ∧
        IsCompactOperator K ∧ ‖L-K‖ ≤ B * ε := by
    obtain ⟨E,hE,hb⟩ := h ε he
    obtain ⟨K,hK,hc⟩ := Quantize.compact hM ν X Y (.inl (hq ε he))
    refine ⟨E+K,K,?_,hK,hc,by simpa using hb⟩
    intro f x hx
    have heq := (hg _ _).mp (hE f x hx)
    rw [LinearMap.sub_apply,map_sub] at heq
    rw [hg,add_apply,← heq,← (hg _ _).mp (hK f x hx),sub_add_cancel]
  obtain ⟨L,_,hl,_⟩ := approx (1/2) (by constructor <;> norm_num)
  refine ⟨L,hl,?_⟩
  apply (isClosed_setOfPred_isCompactOperator
    (σ₁₂ := RingHom.id ℂ) (M₁ := X.V) (M₂ := Y.V)).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  let ε := min (1/2) (δ / (B+1))
  have he : ε ∈ Ioo (0:ℝ) 1 := ⟨by unfold ε; positivity,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  obtain ⟨L',K,hl',hk,hc,hn⟩ := approx ε he
  refine ⟨K,hc,?_⟩
  rw [dist_eq_norm]
  have hb : B * ε < δ := by
    have ht := (le_div_iff₀ (by positivity : 0 < B+1)).mp (show ε ≤ δ / (B+1) from min_le_right _ _)
    nlinarith [he.1]
  apply lt_of_le_of_lt _ hb
  apply extensionNorm hM ν X Y (extensionSub hM ν X Y hl hk) (mul_nonneg hB he.1.le)
  intro f x y hx hy
  rw [← (hg _ _).mp hy,(hg _ _).mp (extensionSub hM ν X Y hl' hk f x hx)]
  exact (L'-K).le_of_opNorm_le hn x

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Psi Quantize LocalCalculus KernelLimit
open P102.U4 (testToSchwartz)
variable {M : Manifold} {D T : SmoothBundle M ℂ}

private lemma opLinear {n} {d : Sym n}
    (hi : ∀ (u : Tests n) x, Integrable (fun z => phaseInput d u z x) (euclideanVolume n))
    (u v w : Tests n) (c : ℂ) (hw : ∀ x, w x = u x + c * v x) (x : E n) :
    Op d w x = Op d u x + c * Op d v x := by
  have eq : w = u + c • v := by ext y; exact hw y
  have h (t : Tests n) : fourier t = ⇑(fourierSchwartz n (testToSchwartz n ℂ t)) :=
    (TemperedTransform.forward_apply (testToSchwartz n ℂ t)).symm
  change coeff n * (∫ z, phaseInput d w z x ∂euclideanVolume n) =
    coeff n * (∫ z, phaseInput d u z x ∂euclideanVolume n) +
    c * (coeff n * (∫ z, phaseInput d v z x ∂euclideanVolume n))
  rw [mul_left_comm c, ← mul_add, ← integral_const_mul c,
    ← integral_add (hi u x) ((hi v x).const_mul c)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [eq,phaseInput,h,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

private lemma buildEntry (hM : Closed M) {d : Sym M.dim}
    (hs : ∀ u : Tests M.dim, ContDiff ℝ ∞ (Op d u))
    (hi : ∀ (u : Tests M.dim) x, Integrable (fun z => phaseInput d u z x) (euclideanVolume M.dim))
    (C : Presentation D T) (W : BundleCalculus.Cutoffs C.atlas) (k : W.I)
    (j : C.atlas.Index) (η : TestSpace (patch C.atlas j)) (b : Fin D.rank) (r : Fin T.rank) :
    ∃ P, EntryAction d C W k j η b r P := by
  classical
  let i := W.idx k
  let U := fun f : D.sections => whole (inputCut hM C f η b)
  let V := fun f : D.sections => P102.U4.coefficientTestProduct
    ⟨Op d (U f),(hs _).contDiffOn⟩ (W.outCut k)
  choose S support formula using fun f => realizeTest (reversePair C) i r (V f)
  have outside (f : D.sections) (x : M) (hx : C.base x ∉ (C.atlas.chart i).source) :
      (S f).val x = 0 := by
    by_contra hn
    exact hx (support f (subset_closure hn))
  have inside (f : D.sections) (x : M) (hx : C.base x ∈ (C.atlas.chart i).source)
      (l : Fin T.rank) :
      T.coord (C.center i) x ((S f).val x) l =
        if l = r then W.outCut k (C.atlas.chart i (C.base x)) *
          Op d (U f) (C.atlas.chart i (C.base x)) else 0 := by
    refine (formula f x hx l).symm.trans ?_
    simp only [BundleProductKernel.single]
    by_cases hl : l = r
    · simp only [hl,ite_true]
      exact mul_comm (Op d (U f) (C.atlas.chart i (C.base x))) (W.outCut k _)
    simp only [ite_eq_right hl]
    erw [ite_eq_right hl]
    rfl
  have lin (f g : D.sections) (c : ℂ) : S (f + c • g) = S f + c • S g := by
    apply Subtype.ext
    funext x
    change (S _).val x = (S f).val x + c • (S g).val x
    by_cases hx : C.base x ∈ (C.atlas.chart i).source
    · apply (T.coord (C.center i) x).injective
      funext l
      have hu (t) : U (f+c • g) t = U f t + c * U g t := by
        change inputCut hM C (f+c • g) η b t = inputCut hM C f η b t + c * inputCut hM C g η b t
        simp only [inputFormula,chartComponent]
        let y := C.base.symm ((C.atlas.chart j).symm t)
        change η t * (D.coord (C.center j) y (f.val y + c • g.val y)) b = _
        rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        dsimp [y]
        ring
      rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        inside _ x hx,inside _ x hx,inside _ x hx,opLinear hi _ _ _ c hu]
      split <;> ring
    simp [outside _ x hx]
  let P : Action D T := { toFun := S
                          map_add' := fun f g => by simpa using lin f g 1
                          map_smul' := fun c g => by
                            have e := lin 0 0 1
                            simp at e
                            simpa [e] using lin 0 g c }
  refine ⟨P,fun f => ⟨?_,inputCut hM C f η b,inputFormula hM C j η b f,?_⟩⟩
  · intro x hx
    change (S f).val x = 0
    by_cases h : C.base x ∈ (C.atlas.chart i).source
    · have hz : BundleCalculus.liftCut C.atlas i (W.outCut k) (C.base x) = 0 :=
        of_not_not fun hn => hx (W.out_mem k _ hn)
      rw [BundleCalculus.liftCut,indicator_of_mem h] at hz
      apply (T.coord (C.center i) x).injective
      funext l
      rw [inside _ _ h,map_zero,hz]
      simp
    exact outside f x h
  · intro l z hz
    let x := C.base.symm ((C.atlas.chart i).symm z)
    have hx : C.base x = (C.atlas.chart i).symm z := C.base.apply_symm_apply _
    have e := inside f x (by rw [hx]; exact (C.atlas.chart i).map_target hz) l
    rw [hx,(C.atlas.chart i).right_inv hz] at e
    exact e

theorem realizeEntry : Spec.realizeEntry := by
  intro M hM D T d hd
  apply buildEntry hM (ProperAction.smooth_op hd)
  intro u x
  obtain ⟨B,_,h⟩ := valueEstimate hd _ (isCompact_singleton (x := x))
  exact phaseInt (smoothSym hd).continuous (C := B) x (fun z => by simpa using h x rfl z) u

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open KernelLimit
variable {n p q : ℕ} {A : Axes n p q}

/-- The class of integrands is closed under base differentiation, even at
the passive frequency axis. -/
private inductive Packet (A : Axes n p q) : Sym n → Prop
  | atom {a : Sym p} {w : E n → ℂ} (ha : IsSymbol univ 1 a)
    (hw : ContDiff ℝ ∞ w) (hm : ∀ m : ℝ, Integrable (fun ξ => rho ξ ^ m * ‖w ξ‖)) :
    Packet A (fun z => wave z.1 z.2 * (liftSymbol A a z * w z.2))
  | add {f g} (hf : Packet A f) (hg : Packet A g) : Packet A (f+g)

private lemma Packet.smooth {f : Sym n} (h : Packet A f) : ContDiff ℝ ∞ f := by
  induction h with
  | atom ha hw _ =>
    apply ContDiff.mul
    · exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_fst.inner ℝ contDiff_snd))).cexp
    exact (((smoothSym ha).comp (A.active.prodMap A.active).contDiff).mul (hw.comp contDiff_snd))
  | add _ _ ih ig => exact ih.add ig

private lemma Packet.bound {f : Sym n} (h : Packet A f) {K : Set (E n)} (hk : IsCompact K) :
    ∃ B : E n → ℝ, Integrable B ∧ ∀ ξ, ∀ x ∈ K, ‖f (x,ξ)‖ ≤ B ξ := by
  induction h with
  | atom ha hw hm =>
    obtain ⟨C,hC,hb⟩ := valueEstimate ha _ (hk.image A.active.continuous)
    refine ⟨_,(hm 1).const_mul C,fun ξ x hx => ?_⟩
    have he := hb _ (mem_image_of_mem _ hx) (A.active ξ)
    rw [Real.rpow_one] at he
    rw [norm_mul,wave,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul,
      norm_mul,Real.rpow_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left (rhoActive A ξ) hC))
      (norm_nonneg _)
  | add _ _ ih ig =>
    obtain ⟨B,hB,b⟩ := ih
    obtain ⟨C,hC,c⟩ := ig
    exact ⟨_,hB.add hC,fun ξ x hx => (norm_add_le _ _).trans (add_le_add (b ξ x hx) (c ξ x hx))⟩

private lemma Packet.derivative {f : Sym n} (h : Packet A f) (v : E n) :
    Packet A (fun z => fderiv ℝ f z (v,0)) := by
  induction h with
  | add hf hg ih ig =>
    convert ih.add ig using 1
    funext z
    rw [fderiv_add (hf.smooth.differentiable (by simp) z) (hg.smooth.differentiable (by simp) z)]
    rfl
  | @atom a w ha hw hm =>
    let l := fun ξ => Complex.I * (dot v ξ : ℂ)
    have hl : ContDiff ℝ ∞ l := 
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id))
    have hi (m : ℝ) : Integrable (fun ξ => rho ξ ^ m * ‖l ξ * w ξ‖) := by
      refine ((hm (m+1)).const_mul ‖v‖).mono' ?_ ?_
      · have hr : Continuous (fun ξ : E n => rho ξ ^ m) := by
          apply Continuous.rpow_const (by unfold rho; fun_prop)
          intro ξ
          left
          unfold rho
          positivity
        exact (hr.mul (hl.continuous.mul hw.continuous).norm).aestronglyMeasurable
      filter_upwards with ξ
      have hp : 0 < rho ξ := by unfold rho; positivity
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ rho ξ ^ m * ‖l ξ * w ξ‖),
        norm_mul,Real.rpow_add_one hp.ne']
      have hb : ‖l ξ‖ ≤ ‖v‖ * rho ξ := by
        rw [show l ξ = Complex.I * (dot v ξ : ℂ) from rfl,norm_mul,
          Complex.norm_I,one_mul,Complex.norm_real]
        exact (norm_inner_le_norm (𝕜 := ℝ) v ξ).trans
          (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by simp)) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        (Real.rpow_nonneg hp.le m)).trans_eq (by ring)
    have he := (Packet.atom (A := A) (directional ha (A.active v)).1 hw hm).add
      (Packet.atom ha (hl.mul hw) hi)
    convert he using 1
    funext z
    have hd := ((smoothSym ha).comp (A.active.prodMap A.active).contDiff).differentiable
      (by simp) z
    have hd' : DifferentiableAt ℝ (liftSymbol A a) z := hd
    have dw : DifferentiableAt ℝ (fun t : E n × E n => w t.2) z :=
      (hw.comp contDiff_snd).differentiable (by simp) z
    have dp : DifferentiableAt ℝ (fun t : E n × E n => wave t.1 t.2) z := by
      have hp : ContDiff ℝ ∞ (fun t : E n × E n => wave t.1 t.2) :=
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_fst.inner ℝ contDiff_snd))).cexp
      exact hp.differentiable (by simp) z
    have phase : fderiv ℝ (fun t : E n × E n => wave t.1 t.2) z (v,0) =
        wave z.1 z.2 * l z.2 := by
      have e := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).inner ℝ (hasFDerivAt_snd (p := z)))
      have c := (Complex.ofRealCLM.hasFDerivAt.comp z e).const_mul Complex.I
      refine (congrArg (fun L : E n × E n →L[ℝ] ℂ => L (v,0)) c.cexp.fderiv).trans ?_
      simp [l,dot,wave,fderivInnerCLM_apply]
    change fderiv ℝ ((fun t : E n × E n => wave t.1 t.2) *
      (liftSymbol A a * (fun t => w t.2))) z (v,0) = _
    rw [fderiv_mul dp (hd'.mul dw),fderiv_mul hd' dw]
    have ew : fderiv ℝ (fun t : E n × E n => w t.2) z (v,0) = 0 := by
      change fderiv ℝ (w ∘ Prod.snd) z (v,0) = 0
      rw [((hw.differentiable (by simp) z.2).hasFDerivAt.comp z (hasFDerivAt_snd (p := z))).fderiv]
      simp
    have ea := congrFun (liftDiff A ha (v,0)) z
    simp only [map_zero] at ea
    simp only [add_apply,smul_apply,
      smul_eq_mul,phase,ew,ea,Pi.add_apply,Pi.mul_apply]
    ring

private lemma Packet.integralDiff {f : Sym n} (h : Packet A f) :
    Differentiable ℝ (fun x => ∫ ξ, f (x,ξ)) ∧
    ∀ v, (fun x => fderiv ℝ (fun y => ∫ ξ, f (y,ξ)) x v) =
      fun x => ∫ ξ, fderiv ℝ f (x,ξ) (v,0) := by
  let D := fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (E n) (E n))
  have dc : Continuous D := (h.smooth.continuous_fderiv (by simp)).clm_comp continuous_const
  have fc (x : E n) : Integrable (fun ξ => f (x,ξ)) := by
    obtain ⟨B,hB,hb⟩ := h.bound (isCompact_singleton (x := x))
    exact hB.mono' (h.smooth.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (.of_forall fun ξ => hb ξ x rfl)
  have step (x : E n) : Integrable (fun ξ => D (x,ξ)) ∧
      HasFDerivAt (fun y => ∫ ξ, f (y,ξ)) (∫ ξ, D (x,ξ)) x := by
    choose B hB hb using fun i => (h.derivative (axis i)).bound (isCompact_closedBall x 1)
    have hi : Integrable (fun ξ => ∑ i, B i ξ) := integrable_finsetSum _ (fun i _ => hB i)
    have bd (ξ y : E n) (hy : y ∈ Metric.closedBall x 1) : ‖D (y,ξ)‖ ≤ ∑ i, B i ξ := by
      apply ContinuousLinearMap.opNorm_le_bound _ _ 
      · intro v
        have hv : (∑ i, v i • axis i) = v := by
          simpa [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
            (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
        conv_lhs => arg 1; rw [← hv]
        rw [map_sum,Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [map_smul,norm_smul,mul_comm]
        exact mul_le_mul (hb i ξ y hy) (PiLp.norm_apply_le v i) (norm_nonneg _)
          ((norm_nonneg _).trans (hb i ξ y hy))
      · exact Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hb i ξ y hy)
    have di : Integrable (fun ξ => D (x,ξ)) :=
      hi.mono' (dc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (.of_forall fun ξ => bd ξ x (Metric.mem_closedBall_self zero_le_one))
    exact ⟨di,hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y ξ => f (y,ξ)) (F' := fun y ξ => D (y,ξ))
      (Metric.closedBall_mem_nhds x one_pos) (.of_forall fun y => (fc y).aestronglyMeasurable)
      (fc x) di.aestronglyMeasurable (.of_forall bd) hi
      (.of_forall fun ξ y _ => ((h.smooth.differentiable (by simp)) (y,ξ)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const ξ y)))⟩
  refine ⟨fun x => (step x).2.differentiableAt,fun v => ?_⟩
  funext x
  rw [(step x).2.fderiv,ContinuousLinearMap.integral_apply (step x).1]
  rfl

private lemma Packet.integralSmooth {f : Sym n} (h : Packet A f) :
    ContDiff ℝ ∞ (fun x => ∫ ξ, f (x,ξ)) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing f with
  | zero => simpa using h.integralDiff.1.continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨h.integralDiff.1,by simp,fun v => ?_⟩
    rw [h.integralDiff.2 v]
    exact ih (h.derivative v)

private lemma sliceSmooth {a : Sym p} (ha : IsSymbol univ 1 a) (u : Tests n) :
    ContDiff ℝ ∞ (Op (liftSymbol A a) u) := by
  obtain ⟨g,hg⟩ := (FourierScale.schwartz
    (n := n) (u.hasCompactSupport.toSchwartzMap u.contDiff)).1
  change ⇑g = fourier u at hg
  have hw : ContDiff ℝ ∞ (fourier u) := hg ▸ g.smooth'
  exact (contDiff_const (c := coeff n)).mul
    (Packet.atom (A := A) ha hw (fun m => rho_pow_integrable m u)).integralSmooth

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Psi KernelLimit
variable {M : Manifold} {D T : SmoothBundle M ℂ}

private lemma originalEntry (hM : Closed M) (R : Piece D T) :
    ∃ P, R.Realizes R.uncut P := by
  apply buildEntry hM (sliceSmooth R.order)
  intro u x
  obtain ⟨B,hB,h⟩ := valueEstimate R.order _ (isCompact_singleton (x := R.axes.active x))
  have hc : ContDiff ℝ ∞ R.uncut :=
    (smoothSym R.order).comp (R.axes.active.prodMap R.axes.active).contDiff
  apply phaseInt hc.continuous (C := B)
  intro z
  have e := h _ rfl (R.axes.active z)
  rw [Real.rpow_one] at e
  exact e.trans (mul_le_mul_of_nonneg_left (rhoActive R.axes.toAxes z) hB)

private lemma subtractEntry (R : Piece D T) {P Q : Action D T} {ε : ℝ}
    (hp : R.Realizes R.uncut P) (hq : R.Realizes (R.cut ε) Q) :
    EntryDifference R.axes.toAxes R.a R.C R.W R.k R.j R.η R.b R.r ε (P-Q) := by
  intro f
  obtain ⟨ps,u,hu,pu⟩ := hp f
  obtain ⟨qs,v,hv,qv⟩ := hq f
  have e : v = u := by ext t; rw [hv,hu]
  subst v
  refine ⟨fun x hx => ?_,u,hu,fun l z hz => ?_⟩
  · change (P f).val x - (Q f).val x = 0
    rw [ps x hx,qs x hx,sub_zero]
  · have eq : chartComponent R.C T (R.W.idx R.k) ((P-Q) f) l z =
        chartComponent R.C T (R.W.idx R.k) (P f) l z -
        chartComponent R.C T (R.W.idx R.k) (Q f) l z := by
      unfold chartComponent
      dsimp only
      exact congrFun (map_sub (T.coord _ _) _ _) l
    rw [eq,pu l z hz,qv l z hz]
    split
    · exact (mul_sub _ _ _).symm
    exact sub_zero _

theorem partialActions : Spec.partialActions := by
  intro M hM D T n R
  choose P hp using fun i => originalEntry hM (R i)
  have cut (i : Fin n) (ε : ℝ) : ∃ Q, ε ∈ Ioo (0:ℝ) 1 → (R i).Realizes ((R i).cut ε) Q := by
    by_cases h : ε ∈ Ioo (0:ℝ) 1
    · obtain ⟨Q,hq⟩ := realizeEntry hM (liftOrder (R i).axes.toAxes (R i).order ε h.1)
        (R i).C (R i).W (R i).k (R i).j (R i).η (R i).b (R i).r
      exact ⟨Q,fun _ => hq⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose Q hq using cut
  have hf : FiniteEntries (fun ε => (∑ i, P i) - ∑ i, Q i ε) := by
    refine ⟨n,fun i ε => P i - Q i ε,fun ε _ => (Finset.sum_sub_distrib P (fun i => Q i ε)).symm,fun i => ?_⟩
    exact ⟨_,_,(R i).axes.toAxes,(R i).a,(R i).C,(R i).W,(R i).k,(R i).j,(R i).η,
      (R i).b,(R i).r,(R i).order,fun ε he => subtractEntry (R i) (hp i) (hq i ε he)⟩
  exact ⟨P,Q,hp,hq,hf,finiteEstimate hM hf⟩

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Psi Quantize Sobolev.Scale

private lemma entryMapping {M : Manifold} (hM : Closed M) {D T : SmoothBundle M ℂ}
    (R : Piece D T) {p q} (A : Axes M.dim p q) {m : ℝ} {a₀ : Sym p}
    (ha : IsSymbol univ m a₀) (hw : ∀ z, rho (A.active z) ^ m ≤ rho z ^ m)
    {P : Action D T} (hp : R.Realizes (liftSymbol A a₀) P)
    {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s : ℝ}
    (X : Sobolev.Scale.Model d I s) (Z : Sobolev.Scale.Model d O (s-m)) :
    ∃ L, ExtendsAction ν X Z P L := by
  obtain ⟨D₀,_,transfer⟩ := transferEntry hM R.C R.W R.k R.j R.η R.b R.r ν X Z
  let f := whole (R.W.outCut R.k)
  obtain ⟨N,C,hC,sch⟩ := schur M.dim s m _ f.hasCompactSupport
  obtain ⟨B,hB,hb⟩ := localizedWeight A ha f N
  let a : Sym M.dim := fun z => f z.1 * (liftSymbol A a₀) z
  have h : ContDiff ℝ ∞ (liftSymbol A a₀) :=
    (smoothSym ha).comp (A.active.prodMap A.active).contDiff
  have bd : BaseBound (tsupport f) N B m a := fun x hx z α hα =>
    (hb x hx z α hα).trans (mul_le_mul_of_nonneg_left (hw z) hB)
  obtain ⟨L,_,hl,ht⟩ := sch a ((f.contDiff.comp contDiff_fst).mul h)
    (fun x z hx => by simp [a,image_eq_zero_of_notMem_tsupport hx]) B hB bd
  have eq (φ : Tests M.dim) : Op a φ = fun z => f z * Op (liftSymbol A a₀) φ z := by
    funext z
    unfold Op inverseFourier
    rw [mul_left_comm (f z),← integral_const_mul (f z)]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp [a]
    ring
  obtain ⟨G,hG,_⟩ := transfer P (fun φ => Op (liftSymbol A a₀) φ) hp _ (mul_nonneg hC hB) L hl
    (fun φ u hu ψ => by rw [show (fun z => R.W.outCut R.k z * Op (liftSymbol A a₀) φ z) =
      Op a φ from (eq φ).symm]; exact (ht φ u hu ψ).2)
  exact ⟨G,hG⟩

theorem partialCompact : Spec.partialCompact := by
  intro M hM D T R ha P hp d ν I O s t hst X Y
  obtain ⟨Z⟩ := model_exists (d := d) hM O (s-0)
  obtain ⟨J,hJ,he⟩ := compact_inclusion hM Z Y (by simpa using hst)
  obtain ⟨G,hG⟩ := entryMapping hM R R.axes.toAxes ha (by simp) hp ν X Z
  refine ⟨J.comp G,?_,hJ.comp_clm G⟩
  intro u x hx
  rw [ContinuousLinearMap.comp_apply,he]
  exact hG u x hx

end IndexGeometry.GEO12.LiftApproximation


namespace IndexGeometry.GEO12.LiftApproximation
open Psi Sobolev.Scale

theorem retainedRegularizing : Spec.retainedRegularizing := by
  intro M hM D T R ha ε he P hp d ν I O s t X Y
  let A : Axes M.dim M.dim M.dim := ⟨ContinuousLinearMap.id ℝ _,0,by simp⟩
  have h : IsSymbol univ (s-t) (R.cut ε) := liftOrder R.axes.toAxes (ha _) ε he
  have e : t = s - (s-t) := by ring
  generalize hs : s-t = r at e h
  subst t
  exact entryMapping hM R A h (fun _ => le_rfl) hp ν X Y

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

theorem principalLimit : Spec.principalLimit := by
  rintro n p q A a b ⟨χ,d,hd,hb⟩ K hk
  have hn : PrincipalHomogeneous univ 1 a (normalized b) := by
    refine ⟨χ,d,hd,fun x hx ξ hξ => ?_⟩
    simp [normalized,hξ,hb x hx ξ hξ]
  have h0 : HomogeneousOn univ 1 (d 0) ∧
      ContDiffOn ℝ ∞ (d 0) (univ ×ˢ {ξ | ξ ≠ 0}) := by
    simpa using hd.2.2.1 0
  let f := fun z : E n × E p => normalized b (A.active z.1,z.2)
  have hs : ContDiffOn ℝ ∞ f (univ ×ˢ {ξ | ξ ≠ 0}) := by
    have h := h0.2.comp (f := fun z : E n × E p => (A.active z.1,z.2))
      ((A.active.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (s := univ ×ˢ {ξ | ξ ≠ 0}) (fun _ hz => ⟨trivial,hz.2⟩)
    apply h.congr
    intro z hz
    have he : z.2 ≠ 0 := hz.2
    simp [f,normalized,he,hb _ (mem_univ _) _ he]
  have hom (x : E n) (_ : x ∈ (univ : Set (E n))) (w : E p) (t : ℝ) (ht : 0 < t) :
      f (x,t • w) = t • f (x,w) := by
    by_cases hw : w = 0
    · simp [f,normalized,hw]
    have hv := smul_ne_zero ht.ne' hw
    simp only [f,normalized,ite_eq_right hw,ite_eq_right hv,hb _ (mem_univ _) _ hv,
      hb _ (mem_univ _) _ hw,h0.1 _ (mem_univ _) _ hw t ht,Real.rpow_one]
  obtain ⟨hc,C,hC,e⟩ := leading A univ K isOpen_univ hk (subset_univ _) f hs
    (fun _ _ => by simp [f,normalized]) hom
  refine ⟨hc,C,hC,fun ε he => ⟨(quantized A hn ε he).choose_spec.2.2.1,?_⟩⟩
  intro x hx z
  by_cases hz : z = 0
  · simp [hz,liftTerm,liftSymbol,normalized]
  have hp := norm_pos_iff.mpr hz
  have hi := inv_pos.mpr hp
  have h := (e ε he).2.2 x hx (‖z‖⁻¹ • z) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hi,inv_mul_cancel₀ hp.ne'])
  dsimp only at h
  rw [(cutoffs A ε he).2.2.2 z |>.2.2.1 _ hi,map_smul,hom x trivial _ _ hi,
    smul_comm (1-cone A ε z),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hi] at h
  rw [mul_comm (C*ε)]
  apply (inv_mul_le_iff₀ hp).mp
  simpa only [f,liftTerm,liftSymbol,Complex.real_smul,mul_comm] using h

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
variable {X V : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma oneFrame (R : Evaluation X V) :
    Continuous R.limit ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ x,
      ‖R.approx ε x - R.limit x‖ ≤ C * ε := by
  obtain ⟨hc,C,hC,he⟩ := principalLimit R.A R.principal _
    (R.compact.image_of_continuousOn R.base_cont)
  constructor
  · apply continuous_indicator
    · intro x hx
      rw [frontier,R.compact.isClosed.closure_eq] at hx
      simp [R.vanishes x hx.1 hx.2]
    rw [R.compact.isClosed.closure_eq]
    exact R.frame_cont.clm_apply (hc.comp (R.base_cont.prodMk R.freq_cont)
      (fun x hx => ⟨mem_image_of_mem _ hx,trivial⟩))
  obtain ⟨D,hD⟩ := R.compact.exists_bound_of_continuousOn R.frame_cont
  obtain ⟨B,hB⟩ := R.compact.exists_bound_of_continuousOn R.freq_cont
  refine ⟨|D| * C * |B|,by positivity,fun ε hε x => ?_⟩
  by_cases hx : x ∈ R.support
  · unfold Evaluation.limit Evaluation.approx Evaluation.read
    rw [indicator_of_mem hx,indicator_of_mem hx,← map_sub]
    apply ((R.frame x).le_opNorm _).trans
    apply (mul_le_mul ((hD x hx).trans (le_abs_self D))
      ((he ε hε).2 _ (mem_image_of_mem _ hx) (R.freq x)) (norm_nonneg _) (abs_nonneg _)).trans
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((hB x hx).trans (le_abs_self B)) (mul_nonneg hC hε.le))
      (abs_nonneg D)).trans_eq (by ring)
  simp only [Evaluation.limit,Evaluation.approx,Evaluation.read,indicator_of_notMem hx,
    sub_zero,norm_zero]
  positivity

theorem frameLimit : Spec.frameLimit := by
  intro X V _ _ _ _ ι _ R
  choose C hC h using fun i => (oneFrame (R i)).2
  refine ⟨continuous_finsetSum _ (fun i _ => (oneFrame (R i)).1),∑ i, C i,
    Finset.sum_nonneg (fun i _ => hC i),fun ε he x => ?_⟩
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i ε he x)

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
section Patching
open Psi LiftBundleGeometry LiftLocalization
open private tested from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
open private cutPairExists CutPair.P CutPair.Q CutPair.before CutPair.after transportedBound
  sumExtends from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftPatching

variable {M : Manifold} {D T : SmoothBundle M ℂ}

/-- Discharge the local analytic hypotheses of patching for any expansion. -/
theorem approximateExpansion (hM : Closed M) {P : Action D T} {σ : Symbol D T} {rapid : Prop}
    (h : LocalExpansion P σ rapid) :
    (∃ Q a, Approximation P σ Q a) ∧ (rapid → CompactLoss P) :=
  LiftPatching.patchExpansion partialActions partialCompact liftOrder principalLimit frameLimit hM h

/-- The kernels in a sum may have been constructed in different presentations. -/
private lemma smoothingSum (hM : Closed M) {n : ℕ} (P : Fin n → Action D T)
    (hp : ∀ i, Psi.Smoothing (P i)) : Psi.Smoothing (∑ i, P i) := by
  obtain ⟨C⟩ := LocalCalculus.frames hM D T
  have common (t) : ∃ K, Acts C K (P t) ∧ SmoothKernel K := by
    have allOrders := (LiftLocalization.Results.Spatial.smoothing_iff hM (P t)).mp (hp t)
    obtain ⟨K, _, _, hK, _⟩ := LocalCalculus.transport hM (allOrders 0) C
    refine ⟨K, hK, (BundleCalculus.smoothing K).mp ?_⟩
    intro m
    obtain ⟨L, _, _, hL, h, _⟩ := LocalCalculus.transport hM (allOrders m) C
    rw [LocalCalculus.kernel_unique C hK hL]
    exact ⟨h.1, fun i a b => (h.2 i a b).1⟩
  choose K hK hs using common
  refine ⟨C, LiftDiagonalKernel.total K, LiftDiagonalKernel.totalActs C hK,
    LiftDiagonalKernel.totalOff (K := K) (fun t => (hs t).1), ?_⟩
  intro i a b
  choose f hf eq using fun t => (hs t).2 i a b
  refine ⟨fun z => ∑ t, f t z, ContDiffOn.sum (fun t _ => hf t), ?_⟩
  intro φ
  change (∑ t, diagonalKernel (K t) i a b) φ = _
  simp only [sum_apply, eq, kernelPairing, Finset.sum_mul]
  rw [integral_finsetSum _ (fun t _ => tested (hf t) φ)]

/-- For pieces smoothing in just the active variables, the same cut gives
a family of smooth kernels on the whole bundle, even for distinct patches. -/
theorem smoothingApproximation (hM : Closed M) {P : Action D T}
    (h : LocalExpansion P 0 True) :
    CompactLoss P ∧ ∃ Q, Approximation P 0 Q 0 ∧ ∀ ε ∈ Ioo (0:ℝ) 1, Psi.Smoothing (Q ε) := by
  have patch := approximateExpansion hM h
  refine ⟨patch.2 trivial, ?_⟩
  obtain ⟨n, r, rapid, assemble, _, _⟩ := h
  let pair := fun i => Classical.choice (cutPairExists partialActions (r i))
  let cut := fun ε i => (r i).change.act (CutPair.Q (pair i) ε)
  have smooth (ε) (hε : ε ∈ Ioo (0:ℝ) 1) : Psi.Smoothing (∑ i, cut ε i) := by
    apply smoothingSum hM
    intro i
    exact (r i).compatible.2.1 _ (LiftSmoothKernel.retainedSmoothing liftOrder
      (r i).closed (r i).piece (rapid trivial i) ε hε.1 (CutPair.after (pair i) ε hε)).1.2.1
  refine ⟨fun ε => ∑ i, cut ε i, ⟨?_, ?_, ?_, ?_⟩, smooth⟩
  · obtain ⟨_, _, ha⟩ := patch.1
    exact ha.1
  · intro ε hε
    obtain ⟨C, K, hk, hs⟩ := smooth ε hε
    exact LiftDiagonalKernel.smoothPrincipal C hk hs
  · intro g u v
    refine ⟨0, le_rfl, ?_⟩
    intro ε _ x ξ _ w
    simp [v.zero]
  · intro δ ν I O s X Y
    choose B hn hb using fun i => transportedBound ν X Y (r i) (pair i)
    refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => hn i), ?_⟩
    intro ε hε
    choose L hl he using fun i => hb i ε hε
    refine ⟨∑ i, L i, ?_, ?_⟩
    · dsimp only
      rw [assemble (fun i => CutPair.P (pair i)) (fun i => CutPair.before (pair i)),
        ← Finset.sum_sub_distrib (fun i => (r i).change.act (CutPair.P (pair i))) (cut ε)]
      exact sumExtends ν X Y hM _ L hl
    · rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => he i))

end Patching

open Psi LiftBundleGeometry

/-- The two families work in all Sobolev orders. The product action respects
both limiting symbols. For the remainders we retain the smooth approximants
as well as compactness of the uncut actions. -/
theorem liftFamilies (d : BundleData) :
    ∃ H W h w Q R a b,
      SliceLift d H W ∧ LiftedSymbol d h w ∧
      Approximation H h Q a ∧ Approximation W w R b ∧
      (∀ G : ProductAction d,
        (LiftAveraging.SymbolIntertwines G.src G.hor h ∧
          LiftAveraging.SymbolIntertwines G.src G.ver w) ∧
        Average G.src G.hor H h Q a ∧ Average G.src G.ver W w R b) ∧
      (∀ A : Action d.E d.E', Psi.Smoothing A →
        ∃ T : Action d.D.total d.H.total, ∃ Q,
          CompactLoss T ∧ Approximation T 0 Q 0 ∧
          (∀ ε ∈ Ioo (0:ℝ) 1, Psi.Smoothing (Q ε)) ∧
          ∀ s, ∃ u : Fin d.P.n → d.H.total.sections,
            T s = ∑ i, u i ∧ ∀ i, HorizontalFormula d A s (u i) i) ∧
      (∀ B : Action d.V d.V', Psi.Smoothing B → Intertwines d.L d.R B →
        ∃ T : Action d.D.total d.W.total, ∃ Q,
          CompactLoss T ∧ Approximation T 0 Q 0 ∧
          (∀ ε ∈ Ioo (0:ℝ) 1, Psi.Smoothing (Q ε)) ∧
          ∀ s q, VerticalFormula d B s (T s) q) := by
  obtain ⟨frames⟩ := LiftBundleGeometry.Results.geometry productCharts d
  obtain ⟨⟨H, W, h, w, actions, symbols, hExp, wExp⟩, horizontal, vertical⟩ :=
    LiftLocalization.Results.localizeLifts productCharts slices diagonalEntry separateEntries
      smoothRectangle partialActions d frames
  obtain ⟨Q, a, hQ⟩ := (approximateExpansion frames.closed hExp).1
  obtain ⟨R, b, hR⟩ := (approximateExpansion frames.closed wExp).1
  refine ⟨H, W, h, w, Q, R, a, b, actions, symbols, hQ, hR, ?_, ?_, ?_⟩
  · exact fun G => LiftAveraging.productApproximation averaging d G actions symbols hQ hR
  · intro A hA
    obtain ⟨T, exp, formula⟩ := horizontal A hA
    obtain ⟨hc, S, hs, smooth⟩ := smoothingApproximation frames.closed exp
    exact ⟨T, S, hc, hs, smooth, formula⟩
  · intro B hB equiv
    obtain ⟨T, exp, formula⟩ := vertical B hB equiv
    obtain ⟨hc, S, hs, smooth⟩ := smoothingApproximation frames.closed exp
    exact ⟨T, S, hc, hs, smooth, formula⟩

/-- Classical approximation of the horizontal and vertical lifts on the
compact associated bundle, including Haar averaging on products. -/
theorem globalLiftApproximation : LiftBundleGeometry.GlobalLiftApproximation := by
  refine ⟨partialCompact, ?_⟩
  intro d
  obtain ⟨H, W, h, w, Q, R, a, b, actions, symbols, hQ, hR, avg, hor, ver⟩ := liftFamilies d
  refine ⟨H, W, h, w, Q, R, a, b, actions, symbols, hQ, hR, fun G => (avg G).2, ?_, ?_⟩
  · intro A hA
    obtain ⟨T, _, hc, _, _, formula⟩ := hor A hA
    exact ⟨T, hc, formula⟩
  · intro B hB equiv
    obtain ⟨T, _, hc, _, _, formula⟩ := ver B hB equiv
    exact ⟨T, hc, formula⟩

end IndexGeometry.GEO12.LiftApproximation
