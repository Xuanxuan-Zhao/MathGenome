import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntervalConverse
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter A056.OT
attribute [local instance] Measure.Subtype.measureSpace
namespace A056.Transport
open IntervalSpec IntervalEntropy
open private finiteAC interpolatedAC finiteCost cost from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntervalEntropy
open private qmem from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntervalGeodesic
attribute [local instance] uniform01_probability IntervalEntropy.finiteInterval

namespace Weighted
variable {a b K : ℝ}

lemma segments (a b : ℝ) : IsGeodesicSpace (Icc a b) := by
  intro x y
  let g : C(unitInterval, Icc a b) :=
    ⟨fun t => ⟨(1-t.val)*x.val + t.val*y.val,
      convex_Icc a b x.property y.property (sub_nonneg.mpr t.property.2)
        t.property.1 (sub_add_cancel _ _)⟩, by fun_prop⟩
  have h₀ : g 0 = x := Subtype.ext (by simp [g])
  have h₁ : g 1 = y := Subtype.ext (by simp [g])
  refine ⟨⟨g, ?_⟩, Prod.ext h₀ h₁⟩
  intro s t
  rw [h₀, h₁, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, ← abs_mul]
  change |(1-s.val)*x.val+s.val*y.val-((1-t.val)*x.val+t.val*y.val)| = _
  rw [show (1-s.val)*x.val+s.val*y.val-((1-t.val)*x.val+t.val*y.val) =
    -((s.val-t.val)*(x.val-y.val)) by ring, abs_neg]

lemma convexity (hab : a < b) {V : ℝ → ℝ} (hv : ContDiffOn ℝ 2 V (Icc a b))
    (hk : ∀ x ∈ Icc a b, K ≤ derivWithin (derivWithin V (Icc a b)) (Icc a b) x) :
    ConvexOn ℝ (Icc a b) (fun x => V x - K/2*x^2) := by
  let D := Icc a b
  have dv := hv.differentiableOn (by norm_num)
  have hv' : ContDiffOn ℝ 1 (derivWithin V D) D :=
    hv.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
    (f' := fun x => derivWithin V D x - K*x)
    (f'' := fun x => derivWithin (derivWithin V D) D x - K)
  · exact hv.continuousOn.sub (by fun_prop)
  · intro x hx
    apply HasDerivWithinAt.mono _ (interior_subset : interior D ⊆ D)
    convert (dv x (interior_subset hx)).hasDerivWithinAt.sub
      ((((hasDerivAt_id' x).pow 2).const_mul (K/2)).hasDerivWithinAt) using 1
    simp [D]
    ring
  · intro x hx
    have h := (hv'.differentiableOn one_ne_zero x (interior_subset hx)).hasDerivWithinAt.sub
      ((hasDerivAt_id' x).const_mul K).hasDerivWithinAt
    rw [mul_one] at h
    exact h.mono interior_subset
  · exact fun x hx => sub_nonneg.mpr (hk x (interior_subset hx))

local instance prob (μ : Laws a b) : IsProbabilityMeasure (intervalLaw μ.law.toMeasure) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

def potential (W : ℝ → ℝ) (μ : Laws a b) := ∫ u, W (Q μ u) ∂uniform01

lemma intQ {W : ℝ → ℝ} (hw : Continuous W) (μ : Laws a b) :
    Integrable (fun u => W (Q μ u)) uniform01 := by
  have mq : Measurable (Q μ) := measurable_quantile _
  apply (integrable_map_measure hw.aestronglyMeasurable mq.aemeasurable).mp
  rw [Q, map_quantile, intervalLaw,
    integrable_map_measure hw.aestronglyMeasurable measurable_subtype_coe.aemeasurable]
  exact (hw.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma split (hab : a < b) {W : ℝ → ℝ} (hw : Continuous W)
    {m : ProbabilityMeasure (Icc a b)}
    (hm : m.toMeasure = weightedVolume (fun z : Icc a b => W z))
    (μ : Laws a b) (ha : μ.law.toMeasure ≪ volume) :
    relativeEntropy μ.law m = entropyAgainst μ.law volume +
      (potential W μ : EReal) + (Real.log (partition (fun z : Icc a b => W z)) : EReal) := by
  obtain ⟨hp, hn, he⟩ := OTEntropy.densityLaw μ.law volume ha
  have mq : Measurable (Q μ) := measurable_quantile _
  rw [(IntervalEntropy.entropySplit hab _ (hw.comp continuous_subtype_val)
    m μ.law hm _ hp hn he).2.2.2, potential,
    ← integral_map mq.aemeasurable hw.aestronglyMeasurable, Q, map_quantile, intervalLaw,
    integral_map measurable_subtype_coe.aemeasurable hw.aestronglyMeasurable,
    density_real_integral hp.ennreal_ofReal.aemeasurable he]
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (hn _), mul_comm]
  rfl

lemma realEntropy (hab : a < b) (μ : Laws a b) (h : entropyAgainst μ.law volume ≠ ⊤) :
    ∃ r : ℝ, entropyAgainst μ.law volume = ↑r := by
  rw [(IntervalEntropy.quantileEntropy hab μ (finiteAC μ h)).2]
  exact ⟨_, OT.integral_real (finiteCost hab μ h)⟩

lemma potentialBound (hab : a < b) {W : ℝ → ℝ} (hw : Continuous W)
    (hc : ConvexOn ℝ (Icc a b) (fun x => W x - K/2*x^2))
    (μ ν ρ : Laws a b) (t : unitInterval)
    (he : ∀ u ∈ Ioo (0:ℝ) 1, Q ρ u = (1-t.val)*Q μ u + t.val*Q ν u) :
    potential W ρ ≤ (1-t.val)*potential W μ + t.val*potential W ν -
      K/2*t.val*(1-t.val)*Wp μ ν ^ 2 := by
  have data := A056.Transport.intervalGeodesic a b hab.le
  obtain ⟨_,_,_,hj⟩ := data.2.2.1
  have hd : Integrable (fun u => |Q μ u - Q ν u| ^ 2) uniform01 := by
    simp only [sq_abs]
    exact ((qmem μ).sub (qmem ν)).integrable_sq
  have i := (intQ hw μ).const_mul (1-t.val)
  have j := (intQ hw ν).const_mul t.val
  have k := hd.const_mul (K/2*t.val*(1-t.val))
  unfold potential
  rw [(hj μ ν).2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i j]
  erw [← integral_sub (i.add j) k]
  apply MeasureTheory.integral_mono_ae (intQ hw ρ) ((i.add j).sub k)
  filter_upwards [show ∀ᵐ u ∂uniform01, u ∈ Ioo (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioo] with u hu
  have h := hc.2 (data.2.1 μ u hu).1 (data.2.1 ν u hu).1
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h
  simp only [Pi.sub_apply, Pi.add_apply, he u hu, sq_abs]
  linarith only [h]

end Weighted

theorem weightedInterval : IntervalSpec.weightedInterval := by
  intro a b hab V hv K m hm
  refine ⟨A056.Transport.intervalConverse hab V hv K m hm, ?_⟩
  intro hk
  let W : ℝ → ℝ := fun x => V (projIcc a b hab.le x)
  have hw : Continuous W :=
    (hv.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)).comp
      continuous_projIcc
  have he (x : ℝ) (hx : x ∈ Icc a b) : W x = V x := by
    simp [W, projIcc_of_mem hab.le hx]
  have hc : ConvexOn ℝ (Icc a b) (fun x => W x - K/2*x^2) :=
    (Weighted.convexity hab hv hk).congr fun x hx => by dsimp; rw [he x hx]
  let U : Icc a b → ℝ := fun z => W z
  have hu : Continuous U := hw.comp continuous_subtype_val
  have hm' : m.toMeasure = weightedVolume U := by
    rw [hm]
    congr 1
    funext z
    exact (he z z.property).symm
  refine ⟨Weighted.segments a b, hm'.symm ▸ (IntervalEntropy.normalization hab U hu).2.2.1, ?_⟩
  intro μ ν hμ hν
  have fm := finiteOfRelative hab hu hm' hμ.2.ne
  have fn := finiteOfRelative hab hu hm' hν.2.ne
  obtain ⟨γ,hg,_,_,hi⟩ := (A056.Transport.intervalGeodesic a b hab.le).2.2.2 μ ν
  refine ⟨γ, hg, ?_⟩
  intro t
  have h := IntervalEntropy.entropyConvex hab μ ν γ hg fm fn t
  have p := Weighted.potentialBound hab hw hc μ ν (γ t) t (hi t).2
  have am := finiteAC μ fm
  have an := finiteAC ν fn
  rw [Weighted.split hab hw hm' _ (interpolatedAC hab μ ν hg am an t),
    Weighted.split hab hw hm' μ am, Weighted.split hab hw hm' ν an]
  refine le_trans (add_le_add_left (add_le_add_left h _) _) ?_
  obtain ⟨r,hr⟩ := Weighted.realEntropy hab μ fm
  obtain ⟨s,hs⟩ := Weighted.realEntropy hab ν fn
  rw [hr, hs]
  simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith only [p]

end A056.Transport
