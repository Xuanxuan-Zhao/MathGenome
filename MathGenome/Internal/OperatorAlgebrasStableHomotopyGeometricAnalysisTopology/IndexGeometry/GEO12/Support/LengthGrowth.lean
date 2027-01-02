import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthGrowth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GrowthContractions
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GrowthIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GrowthDelayed
import Mathlib.Analysis.Calculus.Rademacher
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff
open MeasureTheory Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.ActionMinimum
namespace IndexGeometry.GEO12.LengthGrowth
open private interval_square_le slab_maps from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T t₀ t : ℝ} {p x : M}

theorem distance_finite (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (ht : t ∈ Ico 0 T) (hx : x ∈ connectedComponent p) :
    distance (g t) p x ≠ ⊤ := by
  obtain ⟨c,hc,hp,hx'⟩ := smooth_path h hx (b := 1) zero_lt_one
  have hi : IntegrableOn (fun r => Real.sqrt (speedSq (g t) c Geometry.unitInterval r)) Geometry.unitInterval :=
    (continuous_speedSq hg.1 (u := fun _ => t) continuousOn_const
      (fun _ _ => ht) hc.contMDiffOn (uniqueDiffOn_Icc zero_lt_one)).sqrt.integrableOn_Icc
  have hl : length (g t) c Geometry.unitInterval ≠ ⊤ := by
    unfold length
    unfold speedSq at hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
      fun _ => Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_ne_top
  apply ne_of_lt
  exact lt_of_le_of_lt (iInf_le_of_le c (iInf_le_of_le
    (hc.contMDiffOn.of_le (by simp)) (iInf_le_of_le hp (iInf_le _ hx')))) (lt_top_iff_ne_top.mpr hl)

theorem ae_decrease {d : ℝ → ℝ} {A : ℝ}
    (hl : ∀ b ∈ Ico 0 T, ∃ K, LipschitzOnWith K d (Icc 0 b))
    (hd : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ d s → -A / Real.sqrt (T-s) ≤ deriv d s) :
    ∀ᵐ s ∂volume.restrict (Ico 0 T), DifferentiableAt ℝ d s ∧
      -A / Real.sqrt (T-s) ≤ deriv d s := by
  have H : ∀ᵐ s ∂(volume : Measure ℝ), ∀ q : ℚ, (q : ℝ) ∈ Ico 0 T →
      s ∈ Ioo 0 (q : ℝ) → DifferentiableAt ℝ d s := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : (q : ℝ) ∈ Ico 0 T
    · obtain ⟨K,hK⟩ := hl _ hq
      filter_upwards [hK.ae_differentiableWithinAt_of_mem_of_real (μ := volume)] with s hs _ hs'
      exact (hs (Ioo_subset_Icc_self hs')).differentiableAt (Icc_mem_nhds hs'.1 hs'.2)
    · exact Filter.Eventually.of_forall fun _ h => (hq h).elim
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ico' (measure_singleton (0 : ℝ)))]
  filter_upwards [ae_restrict_of_ae H, ae_restrict_mem measurableSet_Ioo] with s hs hs'
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hs'.2
  have he := hs q ⟨hs'.1.le.trans hq.le,hq'⟩ ⟨hs'.1,hq⟩
  exact ⟨he,hd _ hs' he⟩

theorem potential_bound (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) {c : ℝ → M} (hc : RootAdmissible g t₀ p t x c)
    {D : ℝ} (_hD : 0 ≤ D)
    (hs : ∀ s ∈ Ico 0 T, ∀ y, |scalar (g s) y| ≤ D / (T-s)) :
    |potentialIntegral g t₀ t c| ≤ Real.sqrt (backwardTime t₀ t) * (2*D) := by
  have hi := (root_terms_integrable h hg hd hc).2
  have hb := Real.sqrt_nonneg (backwardTime t₀ t)
  have hk : IntegrableOn (fun _ => 2*D) (Icc 0 (Real.sqrt (backwardTime t₀ t))) :=
    continuousOn_const.integrableOn_Icc
  unfold potentialIntegral
  refine (abs_integral_le_integral_abs).trans ?_
  have H := setIntegral_mono_on hi.abs hk measurableSet_Icc (fun r hr => by
    have hm := slab_maps hd hr
    have ht : t₀-r^2 ∈ Ico 0 T := ⟨hd.1.trans hm.1,hm.2.trans_lt hd.2.2.1⟩
    have hr' := (le_div_iff₀ (sub_pos.mpr ht.2)).mp (hs _ ht (c r))
    unfold potentialTerm
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*r^2 by positivity)]
    nlinarith only [hr', mul_nonneg (abs_nonneg (scalar (g (t₀-r^2)) (c r)))
      (sub_nonneg.mpr hd.2.2.1.le)])
  rw [setIntegral_const, Real.volume_real_Icc_of_le hb, sub_zero, smul_eq_mul] at H
  exact H

def travel (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (c : ℝ → M) : ℝ :=
  let b := Real.sqrt (backwardTime t₀ t)
  ∫ r in Icc 0 b, Real.sqrt (speedSq (g (t₀-r^2)) c (Icc 0 b) r)

theorem travel_sq (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) {c : ℝ → M} (hc : RootAdmissible g t₀ p t x c)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 (Real.sqrt (backwardTime t₀ t)))) :
    travel g t₀ t c ^ 2 ≤ Real.sqrt (backwardTime t₀ t) * (2 * kineticIntegral g t₀ t c) := by
  let b := Real.sqrt (backwardTime t₀ t)
  have hb : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr hd.2.1)
  have hm : MapsTo (fun r : ℝ => t₀-r^2) (Icc 0 b) (Ico 0 T) :=
    fun r hr => ⟨hd.1.trans (slab_maps hd hr).1, (slab_maps hd hr).2.trans_lt hd.2.2.1⟩
  have hv := (continuous_speedSq hg.1 (by fun_prop) hm hsm (uniqueDiffOn_Icc hb)).sqrt
  have hk := (root_terms_integrable h hg hd hc).1
  have H := interval_square_le hb.le (hv.integrableOn_Icc (μ := volume))
    (hk.integrable.const_mul 2) (fun r _ => by
      dsimp [kineticTerm,b]
      rw [Real.sq_sqrt (speedSq_nonneg _ _ _ _)]
      exact le_of_eq (by ring))
  rw [sub_zero, integral_const_mul] at H
  exact H

private theorem lower_numeric {d A b v K V D : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (hm : d ≤ A*b+v) (hv : v^2 ≤ b*(2*K)) (hp : |V| ≤ b*(2*D)) :
    1/8 * (d^2 / b^2) - (A^2 / 4 + D) ≤ (K+V)/(2*b) := by
  have H : d^2 ≤ 2*(A*b)^2 + 4*b*K := by
    nlinarith only [sq_le_sq₀ hd (hd.trans hm) |>.mpr hm, sq_nonneg (A*b-v),hv]
  field_simp
  nlinarith only [H,mul_le_mul_of_nonneg_left (abs_le.mp hp).1 hb.le]

private theorem upper_numeric {d E b K V D : ℝ} (hb : 0 < b)
    (hm : K ≤ E*d^2/b) (hp : |V| ≤ b*(2*D)) :
    (K+V)/(2*b) ≤ E/2*(d^2/b^2)+D := by
  have H := (le_div_iff₀ hb).mp hm
  field_simp
  nlinarith only [H,mul_le_mul_of_nonneg_left (abs_le.mp hp).2 hb.le]

/-- Reduction to a scalar contraction estimate, a moving endpoint estimate
for smooth curves, and a kinetic comparison curve. -/
theorem bounds_of_comparison (h : Closed M) (hg : IsFlow g (Ico 0 T))
    {A D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hs : ∀ s ∈ Ico 0 T, ∀ y, |scalar (g s) y| ≤ D / (T-s))
    (hm : ∀ (s : ℝ) (y : M) (u : ℝ) (z : M), RegularDomain T s y u z →
      ∀ c, RootAdmissible g s y u z c →
      ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 (Real.sqrt (backwardTime s u))) →
      (distance (g u) y z).toReal ≤ A * Real.sqrt (backwardTime s u) + travel g s u c)
    (hu : ∀ (s : ℝ) (y : M) (u : ℝ) (z : M), RegularDomain T s y u z →
      ∃ c, RootAdmissible g s y u z c ∧
        kineticIntegral g s u c ≤ E * (distance (g u) y z).toReal ^ 2 /
          Real.sqrt (backwardTime s u)) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ (s : ℝ) (y : M) (u : ℝ) (z : M),
      RegularDomain T s y u z →
      let q := (distance (g u) y z).toReal ^ 2 / backwardTime s u
      a * q - B ≤ ordinary g s y u z ∧ ordinary g s y u z ≤ B * (1 + q) := by
  let B := A^2/4 + D + E + 1
  refine ⟨1/8,B,by norm_num,by unfold B; positivity,?_⟩
  intro s y u z hd
  have hτ : 0 < backwardTime s u := sub_pos.mpr hd.2.1
  have hb := Real.sqrt_pos.mpr hτ
  obtain ⟨γ,ha,he,_⟩ := attainment M g T s y u z h hg hd
  obtain ⟨hc,hr⟩ := toRoot hτ ha
  have hsm := (regularity M g T s y u z h hg hd γ ha he).1
  dsimp only [ordinary]
  constructor
  · rw [← he, hr, split_action h hg hd hc]
    have H := lower_numeric hb ENNReal.toReal_nonneg (hm _ _ _ _ hd _ hc hsm)
      (travel_sq h hg hd hc hsm) (potential_bound h hg hd hc hD hs)
    rw [Real.sq_sqrt hτ.le] at H
    exact le_trans (sub_le_sub_left (show A^2/4 + D ≤ B by unfold B; linarith) _) H
  · obtain ⟨c,hc',hk⟩ := hu _ _ _ _ hd
    have H := upper_numeric hb hk (potential_bound h hg hd hc' hD hs)
    rw [Real.sq_sqrt hτ.le] at H
    have H' := root_minimality h hg hd he hc'
    rw [split_action h hg hd hc'] at H'
    rw [← he, hr]
    refine (div_le_div_of_nonneg_right H' (by positivity)).trans (H.trans ?_)
    have hq : 0 ≤ (distance (g u) y z).toReal ^ 2 / backwardTime s u := by positivity
    have hB : E/2 ≤ B := by unfold B; nlinarith [sq_nonneg A]
    have hdB : D ≤ B := by unfold B; nlinarith [sq_nonneg A]
    linarith only [hdB,mul_le_mul_of_nonneg_right hB hq]

/-- Integrate the fixed-pair bound before forming partitions for a moving point.
The square-root differences telescope exactly. -/
theorem integrated_decrease {d : ℝ → ℝ} {A a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < T) (hl : ∀ u ∈ Ico 0 T, ∃ K, LipschitzOnWith K d (Icc 0 u))
    (hd : ∀ᵐ s ∂volume.restrict (Ico 0 T), DifferentiableAt ℝ d s ∧
      -A / Real.sqrt (T-s) ≤ deriv d s) :
    d a ≤ d b + 2*A*(Real.sqrt (T-a) - Real.sqrt (T-b)) := by
  obtain ⟨K,hK⟩ := hl b ⟨ha.trans hab,hb⟩
  have hac : AbsolutelyContinuousOnInterval d a b :=
    (hK.mono (show Set.uIcc a b ⊆ Icc 0 b by
      rw [uIcc_of_le hab]; exact Icc_subset_Icc ha le_rfl)).absolutelyContinuousOnInterval
  have hp : ∀ s ∈ uIcc a b, 0 < T-s := by
    rw [uIcc_of_le hab]
    exact fun _ hs => sub_pos.mpr (hs.2.trans_lt hb)
  have hi : IntervalIntegrable (fun s => -A / Real.sqrt (T-s)) volume a b :=
    (continuousOn_const.div (continuous_const.sub continuous_id).continuousOn.sqrt
      (fun s hs => (Real.sqrt_pos.mpr (hp s hs)).ne')).intervalIntegrable
  have H := intervalIntegral.integral_mono_ae_restrict hab hi hac.intervalIntegrable_deriv
    ((ae_restrict_of_ae_restrict_of_subset (show Icc a b ⊆ Ico 0 T from
      fun _ hs => ⟨ha.trans hs.1,hs.2.trans_lt hb⟩) hd).mono fun _ hs => hs.2)
  have he : ∀ s ∈ uIcc a b, HasDerivAt (fun u => 2*A*Real.sqrt (T-u))
      (-A / Real.sqrt (T-s)) s := by
    intro s hs
    convert (((hasDerivAt_id' s).const_sub T).sqrt (hp s hs).ne').const_mul (2*A) using 1
    ring
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_eq_sub_of_hasDerivAt he hi] at H
  linarith only [H]


section
open scoped ENNReal
open _root_.Manifold
variable (k : RiemannianMetric M)
@[instance_reducible] def tangentENorm (y : M) : ENorm (Tangent M y) :=
  ⟨fun v => ENNReal.ofReal (Real.sqrt (k.g y v v))⟩

theorem normScaling (y : M) :
    letI := tangentENorm k y
    ENormSMulClass ℝ (Tangent M y) := by
  let := tangentENorm k y
  constructor
  intro r v
  change ENNReal.ofReal (Real.sqrt (k.g y (r • v) (r • v))) =
    ‖r‖ₑ * ENNReal.ofReal (Real.sqrt (k.g y v v))
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← sq]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs, ENNReal.ofReal_mul (abs_nonneg _),
    Real.enorm_eq_ofReal_abs]

theorem distance_eq (y z : M) :
    letI : ∀ w : M, ENorm (Tangent M w) := tangentENorm k
    distance k y z = riemannianEDist M.model y z := by
  let : ∀ w : M, ENorm (Tangent M w) := tangentENorm k
  let : ∀ w : M, ENormSMulClass ℝ (Tangent M w) := normScaling k
  apply le_antisymm
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨c,h₀,h₁,hc,hl⟩ := exists_lt_of_riemannianEDist_lt hr
    rw [pathELength_eq_lintegral_mfderivWithin_Icc] at hl
    exact lt_of_le_of_lt (iInf_le_of_le c (iInf_le_of_le hc
      (iInf_le_of_le h₀ (iInf_le _ h₁)))) hl
  · refine le_iInf fun c => le_iInf fun hc => le_iInf fun h₀ => le_iInf fun h₁ => ?_
    have H := riemannianEDist_le_pathELength hc h₀ h₁ zero_le_one
    rw [pathELength_eq_lintegral_mfderivWithin_Icc] at H
    exact H

theorem distance_triangle (y z w : M) :
    distance k y w ≤ distance k y z + distance k z w := by
  let : ∀ u : M, ENorm (Tangent M u) := tangentENorm k
  let : ∀ u : M, ENormSMulClass ℝ (Tangent M u) := normScaling k
  rw [distance_eq, distance_eq, distance_eq]
  exact riemannianEDist_triangle

theorem distance_self (y : M) : distance k y y = 0 := by
  let : ∀ u : M, ENorm (Tangent M u) := tangentENorm k
  let : ∀ u : M, ENormSMulClass ℝ (Tangent M u) := normScaling k
  rw [distance_eq, riemannianEDist_self]

theorem subpath_bound {a b : ℝ} {c : ℝ → M} {J : Set ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c J) (hab : a ≤ b)
    (hs : Icc a b ⊆ J) (hv : ContinuousOn (fun r => speedSq k c J r) J) :
    (distance k (c a) (c b)).toReal ≤ ∫ r in a..b, Real.sqrt (speedSq k c J r) := by
  let : ∀ u : M, ENorm (Tangent M u) := tangentENorm k
  let : ∀ u : M, ENormSMulClass ℝ (Tangent M u) := normScaling k
  have H := riemannianEDist_le_pathELength ((hc.mono hs).of_le (by simp)) rfl rfl hab
  rw [pathELength_eq_lintegral_mfderiv_Ioo] at H
  have he : ∫⁻ r in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) M.model c r 1‖ₑ =
      ∫⁻ r in Ioo a b, ENNReal.ofReal (Real.sqrt (speedSq k c J r)) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only [speedSq, velocity]
    rw [mfderivWithin_of_mem_nhds (Filter.mem_of_superset (Icc_mem_nhds hr.1 hr.2) hs)]
    rfl
  rw [he, restrict_Ioo_eq_restrict_Icc, ← ofReal_integral_eq_lintegral_ofReal
    ((hv.sqrt.mono hs).integrableOn_Icc) (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)] at H
  rw [distance_eq, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc.symm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.sqrt_nonneg _))
end

/-- Local two-sided increments imply an endpoint inequality without
requiring joint continuity of the moving distance. -/
private theorem endpoint_le {b : ℝ} (hb : 0 < b) (F : ℝ → ℝ)
    (hl : ∀ r ∈ Icc 0 b, ∃ δ : ℝ, 0 < δ ∧
      ∀ u v, u ∈ Icc 0 b → v ∈ Icc 0 b → u ≤ r → r ≤ v →
        r - δ < u → v < r + δ → F v ≤ F u) :
    F b ≤ F 0 := by
  let S := {r | r ∈ Icc 0 b ∧ F r ≤ F 0}
  have h0 : 0 ∈ S := ⟨left_mem_Icc.mpr hb.le,le_rfl⟩
  have hn : S.Nonempty := ⟨0,h0⟩
  have hu : ∀ r ∈ S, r ≤ b := fun _ h => h.1.2
  have hb' : BddAbove S := ⟨b,fun _ hr => hu _ hr⟩
  let r := sSup S
  have hr : r ∈ Icc 0 b := ⟨le_csSup hb' h0,csSup_le hn hu⟩
  obtain ⟨δ,hδ,H⟩ := hl r hr
  obtain ⟨u,hu',hu''⟩ := exists_lt_of_lt_csSup hn (sub_lt_self r hδ)
  have hf := (H u r hu'.1 hr (le_csSup hb' hu') le_rfl hu'' (lt_add_of_pos_right _ hδ)).trans hu'.2
  rcases hr.2.eq_or_lt with he|hlt
  · exact he ▸ hf
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hlt (lt_add_of_pos_right r hδ))
  have hvb : v ∈ Icc 0 b := ⟨hr.1.trans hv.le,(lt_min_iff.mp hv').1.le⟩
  exact (hv.not_ge (le_csSup hb' (show v ∈ S from ⟨hvb,(H r v hr hvb le_rfl hv.le
    (sub_lt_self _ hδ) (lt_min_iff.mp hv').2).trans hf⟩))).elim

open scoped Topology
set_option maxHeartbeats 800000 in
theorem moving_bound (h : Closed M) (hg : IsFlow g (Ico 0 T))
    {A : ℝ} (hA : 0 < A)
    (hdec : ∀ y z : M, z ∈ connectedComponent y →
      ∀ a b, 0 ≤ a → a ≤ b → b < T →
      (distance (g a) y z).toReal ≤ (distance (g b) y z).toReal +
        2*A*(Real.sqrt (T-a) - Real.sqrt (T-b)))
    (hd : RegularDomain T t₀ p t x) {c : ℝ → M} (hc : RootAdmissible g t₀ p t x c)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 (Real.sqrt (backwardTime t₀ t)))) :
    (distance (g t) p x).toReal ≤ (2*A+1)*Real.sqrt (backwardTime t₀ t) +
      travel g t₀ t c := by
  let b := Real.sqrt (backwardTime t₀ t)
  let J := Icc 0 b
  let f := fun r : ℝ => t₀-r^2
  let w := fun r => Real.sqrt (speedSq (g (f r)) c J r)
  let W := fun r => w r + 1
  let d := fun r s => (distance (g (f r)) p (c s)).toReal
  let L := fun r => 2*A*Real.sqrt (T-f r)
  have hτ : 0 < backwardTime t₀ t := sub_pos.mpr hd.2.1
  have hb : 0 < b := Real.sqrt_pos.mpr hτ
  have hm : MapsTo f J (Ico 0 T) :=
    fun _ hr => ⟨hd.1.trans (slab_maps hd hr).1,(slab_maps hd hr).2.trans_lt hd.2.2.1⟩
  have hw : ContinuousOn w J :=
    (continuous_speedSq hg.1 (by unfold f; fun_prop) hm hsm (uniqueDiffOn_Icc hb)).sqrt
  have hW : ContinuousOn W J := hw.add continuousOn_const
  have hy : ∀ r ∈ J, c r ∈ connectedComponent p := by
    have H := isPreconnected_Icc.image c hsm.continuousOn
    exact fun r hr => H.subset_connectedComponent ⟨0,left_mem_Icc.mpr hb.le,hc.1⟩ ⟨r,hr,rfl⟩
  have hstep (u v s : ℝ) (hu : u ∈ J) (hv : v ∈ J) (hs : s ∈ J) (huv : u ≤ v) :
      d v s ≤ d u s + (L v - L u) := by
    have H := hdec p _ (hy s hs) (f v) (f u) (hm hv).1
      (sub_le_sub_left (pow_le_pow_left₀ hu.1 huv 2) _) (hm hu).2
    unfold d L
    rw [mul_sub] at H
    exact H
  let F := fun r => d r r - L r - ∫ s in (0:ℝ)..r, W s
  have hF : F b ≤ F 0 := by
    apply endpoint_le hb
    intro r hr
    let V := fun s => Real.sqrt (speedSq (g (f r)) c J s)
    have hv' : ContinuousOn (fun s => speedSq (g (f r)) c J s) J :=
      continuous_speedSq hg.1 (u := fun _ => f r) continuousOn_const (fun _ _ => hm hr)
        hsm (uniqueDiffOn_Icc hb)
    have hv : ContinuousOn V J := hv'.sqrt
    have he : ∀ᶠ s in 𝓝[J] r, V s < W s :=
      (hv r hr).eventually_lt (hW r hr) (lt_add_one (w r))
    obtain ⟨δ,hδ,Hδ⟩ := Metric.mem_nhdsWithin_iff.mp he
    refine ⟨δ,hδ,?_⟩
    intro u v hu hvv hur hrv hdu hdv
    have huv := hur.trans hrv
    have hs : Icc u v ⊆ J := Icc_subset_Icc hu.1 hvv.2
    have hi : IntervalIntegrable W volume u v :=
      (hW.mono (by rw [uIcc_of_le huv]; exact hs)).intervalIntegrable
    have hi' : IntervalIntegrable W volume 0 u :=
      (hW.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2)).intervalIntegrable
    have hsub := subpath_bound (g (f r)) hsm huv hs hv'
    have H : (distance (g (f r)) (c u) (c v)).toReal ≤ ∫ s in u..v, W s := by
      refine hsub.trans (intervalIntegral.integral_mono_on huv
        (hv.mono (by rw [uIcc_of_le huv]; exact hs)).intervalIntegrable hi ?_)
      intro s hss
      have hh : s ∈ Metric.ball r δ := by
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        constructor <;> linarith only [hdu,hdv,hss.1,hss.2]
      exact le_of_lt (Hδ ⟨hh,hs hss⟩)
    have hf := distance_finite h hg (hm hr) (hy u hu)
    have hf' := distance_finite h hg (hm hr)
      (show c v ∈ connectedComponent (c u) by rw [← connectedComponent_eq (hy u hu)]; exact hy v hvv)
    have Htri : d r v ≤ d r u + (distance (g (f r)) (c u) (c v)).toReal := by
      unfold d
      rw [← ENNReal.toReal_add hf hf']
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,hf'⟩) (distance_triangle _ _ _ _)
    unfold F
    linarith only [hstep u r u hu hr hu hur,hstep r v v hr hvv hvv hrv,Htri,H,
      intervalIntegral.integral_add_adjacent_intervals hi' hi]
  have he : f b = t := by unfold f b; rw [Real.sq_sqrt hτ.le]; unfold backwardTime; ring
  have he' : f 0 = t₀ := by simp [f]
  have hcb : c b = x := hc.2.1
  have hw' : IntervalIntegrable w volume 0 b :=
    (hw.mono (by rw [uIcc_of_le hb.le])).intervalIntegrable
  have hw'' : (∫ r in (0:ℝ)..b, W r) = travel g t₀ t c + b := by
    unfold W
    rw [intervalIntegral.integral_add hw' intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_of_le hb.le, ← integral_Icc_eq_integral_Ioc]
    rfl
  have hroot : Real.sqrt (T-t) ≤ Real.sqrt (T-t₀) + b := by
    apply Real.sqrt_le_iff.mpr
    have hsq : b^2 = t₀-t := Real.sq_sqrt hτ.le
    refine ⟨by positivity,?_⟩
    nlinarith only [hsq, Real.sq_sqrt (sub_nonneg.mpr hd.2.2.1.le),
      mul_nonneg (Real.sqrt_nonneg (T-t₀)) hb.le]
  unfold F d L at hF
  rw [he,he',hcb,hc.1,distance_self,ENNReal.toReal_zero,hw'',intervalIntegral.integral_same] at hF
  change _ ≤ (2*A+1)*b + _
  linarith only [hF,mul_le_mul_of_nonneg_left hroot hA.le]

private theorem metric_nonneg (k : RiemannianMetric M) (y : M) (v : Tangent M y) :
    0 ≤ k.g y v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (k.positive _ _ hv).le

theorem distance_compare {k m : RiemannianMetric M} {R : ℝ} (hr : 1 ≤ R)
    (hm : ∀ y : M, ∀ v : Tangent M y, k.g y v v ≤ R * m.g y v v)
    (hf : distance m p x ≠ ⊤) :
    (distance k p x).toReal ≤ R * (distance m p x).toReal := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have H : distance k p x ≤ ENNReal.ofReal R * distance m p x := by
    rw [mul_comm, ← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun c => le_iInf fun hc => le_iInf fun hp => le_iInf fun hx => ?_
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top,mul_comm]
    refine le_trans (show distance k p x ≤ length k c Geometry.unitInterval from
      iInf_le_of_le c (iInf_le_of_le hc (iInf_le_of_le hp (iInf_le _ hx)))) ?_
    unfold length
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro s
    dsimp only
    rw [← ENNReal.ofReal_mul hR.le]
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (hm _ _).trans ?_⟩
    rw [mul_pow,Real.sq_sqrt (metric_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (metric_nonneg _ _ _)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) H

theorem slab_lipschitz (h : Closed M) (hg : IsFlow g (Ico 0 T))
    {D : ℝ} (hD : 0 ≤ D)
    (hRic : ∀ s ∈ Ico 0 T, ∀ y : M, ∀ v : Tangent M y,
      |ricci (g s) y v v| ≤ D / (T-s) * (g s).g y v v)
    (hx : x ∈ connectedComponent p) (b : ℝ) (hb : b ∈ Ico 0 T) :
    ∃ K, LipschitzOnWith K (fun s => (distance (g s) p x).toReal) (Icc 0 b) := by
  have hsub : Icc 0 b ⊆ Ico 0 T := fun _ hs => ⟨hs.1,hs.2.trans_lt hb.2⟩
  obtain ⟨C,hC,H⟩ := metric_comparison h hg.1 isCompact_Icc hsub
  let L := 2 * (D/(T-b)) * C
  let d := fun s => (distance (g s) p x).toReal
  have hT := sub_pos.mpr hb.2
  have hL : 0 ≤ L := by unfold L; positivity
  have hd : 0 ≤ d b := ENNReal.toReal_nonneg
  have hmax (u : ℝ) (hu : u ∈ Icc 0 b) : d u ≤ (1+C)*d b := by
    apply distance_compare (by linarith) _ (distance_finite h hg hb hx)
    intro y v
    exact (H y u hu b (right_mem_Icc.mpr hb.1) v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (metric_nonneg _ _ _))
  let K := L*((1+C)*d b)
  have hstep (s u : ℝ) (hs : s ∈ Icc 0 b) (hu : u ∈ Icc 0 b) :
      d s - d u ≤ K * |s-u| := by
    have he : 0 ≤ L * |s-u| := mul_nonneg hL (abs_nonneg _)
    have hdist : d s ≤ (1+L*|s-u|)*d u := by
      apply distance_compare (by linarith) _ (distance_finite h hg (hsub hu) hx)
      intro y v
      have hder (r : ℝ) (hr : r ∈ Icc 0 b) :
          HasDerivWithinAt (fun z => (g z).g y v v) (-2*ricci (g r) y v v) (Icc 0 b) r :=
        (hg.2 r (hsub hr) y v v).mono hsub
      have hbd (r : ℝ) (hr : r ∈ Icc 0 b) :
          ‖-2*ricci (g r) y v v‖ ≤ L * (g u).g y v v := by
        rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
        have ha := (hRic r (hsub hr) y v).trans
          (mul_le_mul (div_le_div_of_nonneg_left hD hT (sub_le_sub_left hr.2 T))
            (H y r hr u hu v) (metric_nonneg _ _ _) (by positivity))
        unfold L
        linarith only [ha]
      have ha := (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd hu hs
      rw [Real.norm_eq_abs,Real.norm_eq_abs] at ha
      linarith only [(le_abs_self _).trans ha]
    unfold K
    linarith only [hdist,mul_le_mul_of_nonneg_left (hmax u hu) he]
  refine ⟨⟨K,by unfold K; positivity⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s hs u hu
  change dist (d s) (d u) ≤ K * dist s u
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have H' := hstep u s hu hs
  rw [abs_sub_comm] at H'
  exact ⟨by linarith only [H'],hstep s u hs hu⟩


def integratedRicci (k : RiemannianMetric M) (c : ℝ → M) :=
  ∫ r in Geometry.unitInterval, ricci k (c r) (velocity c Geometry.unitInterval r)
    (velocity c Geometry.unitInterval r)

/-- A single touching upper support suffices at any differentiability time,
even when the minimizing segment is not unique. -/
theorem support_derivative {s A I : ℝ} {d E : ℝ → ℝ} (hd : DifferentiableAt ℝ d s)
    (hp : 0 < d s) (he : HasDerivAt E (-2*I) s) (heq : E s = d s ^ 2)
    (hle : ∀ᶠ u in 𝓝 s, d u ^ 2 ≤ E u) (hi : I ≤ A / Real.sqrt (T-s) * d s) :
    -A / Real.sqrt (T-s) ≤ deriv d s := by
  have hmin : IsLocalMin (fun u => E u - d u ^ 2) s := by
    filter_upwards [hle] with u hu
    linarith only [hu,heq]
  have hzero := hmin.hasDerivAt_eq_zero (he.sub (hd.hasDerivAt.pow 2))
  norm_num at hzero
  rw [neg_div]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hzero,hi]

theorem distance_of_segments (h : Closed M) (hg : IsFlow g (Ico 0 T))
    {D A : ℝ} (hD : 0 ≤ D) (hA : 0 < A)
    (hRic : ∀ s ∈ Ico 0 T, ∀ y : M, ∀ v : Tangent M y,
      |ricci (g s) y v v| ≤ D / (T-s) * (g s).g y v v)
    (hseg : ∀ s ∈ Ioo 0 T, ∀ p x : M, x ∈ connectedComponent p →
      let d := (distance (g s) p x).toReal
      0 < d → ∃ c : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c Geometry.unitInterval ∧
        c 0 = p ∧ c 1 = x ∧ (∀ r ∈ Geometry.unitInterval,
          speedSq (g s) c Geometry.unitInterval r = d^2) ∧
        integratedRicci (g s) c ≤ A / Real.sqrt (T-s) * d)
    (hvar : ∀ s ∈ Ioo 0 T, ∀ p x : M, ∀ c : ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c Geometry.unitInterval → c 0 = p → c 1 = x →
      (∀ r ∈ Geometry.unitInterval, speedSq (g s) c Geometry.unitInterval r =
        (distance (g s) p x).toReal^2) →
      ∃ E : ℝ → ℝ, HasDerivAt E (-2*integratedRicci (g s) c) s ∧
        E s = (distance (g s) p x).toReal^2 ∧
        ∀ᶠ u in 𝓝 s, (distance (g u) p x).toReal^2 ≤ E u) :
    ∀ p x : M, x ∈ connectedComponent p →
      let d := fun s => (distance (g s) p x).toReal
      (∀ s ∈ Ico 0 T, distance (g s) p x ≠ ⊤) ∧
      (∀ b ∈ Ico 0 T, ∃ K, LipschitzOnWith K d (Icc 0 b)) ∧
      (∀ s ∈ Ioo 0 T, DifferentiableAt ℝ d s → -A / Real.sqrt (T-s) ≤ deriv d s) ∧
      ∀ᵐ s ∂volume.restrict (Ico 0 T), DifferentiableAt ℝ d s ∧
        -A / Real.sqrt (T-s) ≤ deriv d s := by
  intro p x hx d
  have hl := slab_lipschitz h hg hD hRic hx
  have H (s : ℝ) (hs : s ∈ Ioo 0 T) (hd : DifferentiableAt ℝ d s) :
      -A / Real.sqrt (T-s) ≤ deriv d s := by
    rcases (show 0 ≤ d s from ENNReal.toReal_nonneg).eq_or_lt with hz|hp
    · have hmin : IsLocalMin d s := Filter.Eventually.of_forall fun _ =>
        hz.symm.le.trans ENNReal.toReal_nonneg
      rw [hmin.hasDerivAt_eq_zero hd.hasDerivAt]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) (Real.sqrt_nonneg _)
    obtain ⟨c,hc,h₀,h₁,hv,hi⟩ := hseg s hs p x hx hp
    obtain ⟨E,he,heq,hle⟩ := hvar s hs p x c hc h₀ h₁ hv
    exact support_derivative hd hp he heq hle hi
  exact ⟨fun _ hs => distance_finite h hg hs hx,hl,H,ae_decrease hl H⟩

theorem quadratic_of_distance
    (hdec : Specs.IndexGeometry.GEO12.LengthGrowth.distanceDecrease)
    (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    {C D E : ℝ} (hC : TypeIBound g T C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hs : ∀ s ∈ Ico 0 T, ∀ y, |scalar (g s) y| ≤ D / (T-s))
    (hu : ∀ (s : ℝ) (y : M) (u : ℝ) (z : M), RegularDomain T s y u z →
      ∃ c, RootAdmissible g s y u z c ∧
        kineticIntegral g s u c ≤ E * (distance (g u) y z).toReal ^ 2 /
          Real.sqrt (backwardTime s u)) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ (s : ℝ) (y : M) (u : ℝ) (z : M),
      RegularDomain T s y u z →
      let q := (distance (g u) y z).toReal ^ 2 / backwardTime s u
      a * q - B ≤ ordinary g s y u z ∧ ordinary g s y u z ≤ B * (1 + q) := by
  obtain ⟨A,hA,H⟩ := hdec M g T C h hT hg hC
  refine bounds_of_comparison (A := 2*A+1) h hg hD hE hs ?_ hu
  intro s y u z hd c hc hsm
  apply moving_bound h hg hA _ hd hc hsm
  intro p x hx a b ha hab hb
  exact integrated_decrease ha hab hb (H p x hx).2.1 (H p x hx).2.2.2


set_option maxHeartbeats 800000 in
theorem energy_variation (h : Closed M) (hg : IsFlow g (Ico 0 T))
    {D : ℝ} (hD : 0 ≤ D)
    (hRic : ∀ s ∈ Ico 0 T, ∀ y : M, ∀ v : Tangent M y,
      |ricci (g s) y v v| ≤ D / (T-s) * (g s).g y v v)
    (s : ℝ) (hs : s ∈ Ioo 0 T) (p x : M) (c : ℝ → M)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c Geometry.unitInterval)
    (hp : c 0 = p) (hx : c 1 = x)
    (hv : ∀ r ∈ Geometry.unitInterval, speedSq (g s) c Geometry.unitInterval r =
        (distance (g s) p x).toReal^2) :
    ∃ E : ℝ → ℝ, HasDerivAt E (-2*integratedRicci (g s) c) s ∧
      E s = (distance (g s) p x).toReal^2 ∧
      ∀ᶠ u in 𝓝 s, (distance (g u) p x).toReal^2 ≤ E u := by
  let J := Geometry.unitInterval
  let μ := volume.restrict J
  let V := velocity c J
  let F := fun u => speedSq (g u) c J
  let R := fun u r => ricci (g u) (c r) (V r) (V r)
  let G := fun u r => -2 * R u r
  let d := (distance (g s) p x).toReal
  have hJ : MeasurableSet J := measurableSet_Icc
  have hcont (u : ℝ) (hu : u ∈ Ioo 0 T) : ContinuousOn (F u) J :=
    continuous_speedSq hg.1 (u := fun _ => u) continuousOn_const
      (fun _ _ => ⟨hu.1.le,hu.2⟩) hc (uniqueDiffOn_Icc zero_lt_one)
  have hi (u : ℝ) (hu : u ∈ Ioo 0 T) : Integrable (F u) μ :=
    (hcont u hu).integrableOn_Icc
  have hdiff (u : ℝ) (hu : u ∈ Ioo 0 T) (r : ℝ) :
      HasDerivAt (fun z => F z r) (G u r) u :=
    (hg.2 u ⟨hu.1.le,hu.2⟩ (c r) (V r) (V r)).hasDerivAt (Ico_mem_nhds hu.1 hu.2)
  have hmeas : AEStronglyMeasurable (G s) μ := by
    let Q := fun u r => if u ∈ Ioo 0 T then slope (fun z => F z r) s u else 0
    apply aestronglyMeasurable_of_tendsto_ae (f := Q) (𝓝[≠] s)
    · intro u
      by_cases hu : u ∈ Ioo 0 T
      · simp only [Q,ite_eq_left hu,slope_def_field]
        exact (((hi u hu).sub (hi s hs)).div_const (u-s)).aestronglyMeasurable
      · simp only [Q,ite_eq_right hu]
        exact aestronglyMeasurable_const
    · refine Filter.Eventually.of_forall fun r => (hdiff s hs r).tendsto_slope.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2)] with u hu
      simp only [Q, ite_eq_left hu]
  obtain ⟨b,hsb,hb⟩ := exists_between hs.2
  obtain ⟨C,hC,H⟩ := metric_comparison h hg.1 (isCompact_Icc (a := (0:ℝ)) (b := b))
    (fun _ hu => ⟨hu.1,hu.2.trans_lt hb⟩)
  let B := 2*(D/(T-b)*(C*d^2))
  have hB : Integrable (fun _ => B) μ :=
    (continuousOn_const (c := B)).integrableOn_Icc
  have hbound : ∀ᵐ r ∂μ, ∀ u ∈ Ioo 0 b, ‖G u r‖ ≤ B := by
    filter_upwards [ae_restrict_mem hJ] with r hr u hu
    have hr' : |R u r| ≤ D/(T-u)*F u r := hRic u ⟨hu.1.le,hu.2.trans hb⟩ _ _
    have hcmp : F u r ≤ C * F s r := H (c r) u ⟨hu.1.le,hu.2.le⟩ s ⟨hs.1.le,hsb.le⟩ (V r)
    rw [show F s r = d^2 from hv r hr] at hcmp
    unfold G B
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (hr'.trans (mul_le_mul
      (div_le_div_of_nonneg_left hD (sub_pos.mpr hb) (sub_le_sub_left hu.2.le T))
      hcmp (speedSq_nonneg _ _ _ _) (div_nonneg hD (sub_nonneg.mpr hb.le)))) (by norm_num)
  have H' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Ioo_mem_nhds hs.1 hsb) ((isOpen_Ioo.eventually_mem hs).mono fun u hu =>
      (hi u hu).aestronglyMeasurable) (hi s hs) hmeas hbound hB
    (Filter.Eventually.of_forall fun r u hu => hdiff u ⟨hu.1,hu.2.trans hb⟩ r)).2
  refine ⟨fun u => ∫ r, F u r ∂μ, ?_, ?_, ?_⟩
  · unfold G at H'
    rw [integral_const_mul] at H'
    exact H'
  · change (∫ r in J, F s r) = d^2
    rw [setIntegral_congr_fun hJ (show EqOn (F s) (fun _ => d^2) J from hv),
      setIntegral_const]
    simp [J,Geometry.unitInterval,Real.volume_real_Icc_of_le zero_le_one]
  · filter_upwards [isOpen_Ioo.eventually_mem hs] with u hu
    have H₁ := subpath_bound (g u) hc zero_le_one subset_rfl (hcont u hu)
    rw [hp,hx,intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at H₁
    have H₂ := interval_square_le zero_le_one ((hcont u hu).sqrt.integrableOn_Icc (μ := volume))
      (hi u hu) (fun r _ => le_of_eq (Real.sq_sqrt (speedSq_nonneg _ _ _ _)))
    rw [sub_zero,one_mul] at H₂
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg H₁ 2).trans H₂

/-- Fixed-point distance decrease, also for minimizing pairs on the cut locus. -/
theorem distanceDecrease : Specs.IndexGeometry.GEO12.LengthGrowth.distanceDecrease := by
  intro M g T C h ht hg hC
  obtain ⟨D,hD,_,hr⟩ := GrowthContractions.contract M g T C h ht hg hC
  obtain ⟨A,hA,H⟩ := GrowthIndex.segment M D h hD
  refine ⟨A,hA,distance_of_segments h hg hD hA hr ?_ (energy_variation h hg hD hr)⟩
  intro s hs p x hx _ _
  have hp := sub_pos.mpr hs.2
  exact H (g s) _ (Real.sqrt_pos.mpr hp) (by
    rw [Real.sq_sqrt hp.le]; exact hr s ⟨hs.1.le,hs.2⟩) p x hx

/-- Uniform ordinary reduced-length bounds on the component of the base point. -/
theorem quadraticBounds : Specs.IndexGeometry.GEO12.LengthGrowth.quadraticBounds := by
  intro M g T C h ht hg hC
  obtain ⟨D,hD,hs,hr⟩ := GrowthContractions.contract M g T C h ht hg hC
  obtain ⟨_,_,H⟩ := GrowthIndex.segment M D h hD
  obtain ⟨E,hE,K⟩ := GrowthDelayed.delayed M g T D h ht hg hD hr
  apply quadratic_of_distance distanceDecrease h ht hg hC hD hE hs
  intro s y u z hu
  have hU : u ∈ Ico 0 T := ⟨hu.1,hu.2.1.trans hu.2.2.1⟩
  have hp := sub_pos.mpr hU.2
  obtain ⟨η,hη,h₀,h₁,hv,_⟩ := H (g u) _ (Real.sqrt_pos.mpr hp) (by
    rw [Real.sq_sqrt hp.le]; exact hr u hU) y z hu.2.2.2
  exact K s y u z hu η hη h₀ h₁ hv

end IndexGeometry.GEO12.LengthGrowth
