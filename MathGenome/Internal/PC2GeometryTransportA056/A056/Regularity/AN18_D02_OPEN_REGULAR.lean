import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_OPEN_REGULAR
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RegularConstantMultiplicity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_DENSITY

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RegularConstantMultiplicity
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace A056.Varifold
open OpenRegularSpec
variable {N m : ℕ} {U : Set (E N)} {V : Varifold U m}

private lemma upperAt (hm : 1 ≤ m) {F : U → E N}
    (h : V.HasGeneralizedMeanCurvature F)
    (hb : ∀ x : U, ∃ C : ℝ, ∃ r : ℝ, 0 < r ∧
      ∀ᵐ y ∂V.weight, y.val ∈ ball x.val r → ‖F y‖ ≤ C)
    (x : U) : UpperSemicontinuousAt V.theta x.val := by
  obtain ⟨hi,ν,hν,hF⟩ := h
  obtain ⟨C,r,hr,hC⟩ := hb x
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((V.property.1.inter isOpen_ball).mem_nhds
      (show x.val ∈ U ∩ ball x.val r from ⟨x.property, mem_ball_self hr⟩))
  let lam : LocalVectorMeasure U (E N) := ⟨fun W => -ν.val W,
    fun W => by simpa [VectorMeasure.variation_neg] using ν.property.1 W,
    fun W Z hw => by rw [VectorMeasure.restrict_neg, ν.property.2 W Z hw]⟩
  apply density_center V x.val s none C
  refine ⟨⟨hm,x.property,hs,hsub.trans inter_subset_left⟩,lam,F,?_,?_,
    hi.aestronglyMeasurable.restrict,?_⟩
  · intro X W hw
    simp [lam, VectorMeasure.integral_neg_vectorMeasure,hν X W hw]
  · intro W t ht _ hw
    simp [lam,hF W t ht,inter_eq_left.mpr hw]
  · have hmset : MeasurableSet {z : U | ‖z.val - x.val‖ < s} :=
      measurableSet_lt (by fun_prop) measurable_const
    apply (ae_restrict_iff' hmset).mpr
    filter_upwards [hC] with y hy hys
    exact hy (hsub (ball_subset_closedBall (mem_ball.mpr
      (by rw [dist_eq_norm]; exact hys)))).2

private lemma constantPatch (hm : 1 ≤ m) {M : Set (E N)} {θ : U → ℝ}
    {T : E N → G N m} (h : V.Represents M θ T)
    (hint : ∀ᵐ x ∂surfaceMeasure U m M, ∃ k : ℕ, θ x = (k : ℝ))
    (hu : ∀ x : U, UpperSemicontinuousAt V.theta x.val)
    (B : Set (E N)) (ho : IsOpen B) (hne : (B ∩ V.relativeSupport).Nonempty) :
    ∃ (W : Set (E N)) (q : ℕ), IsOpen W ∧ W ⊆ U ∧ W ⊆ B ∧
      (V.relativeSupport ∩ W).Nonempty ∧ 1 ≤ q ∧
      ∀ᵐ x ∂surfaceMeasure U m M, x.val ∈ W → θ x = (q : ℝ) := by
  classical
  have ac : V.weight ≪ surfaceMeasure U m M := by
    rw [h.weight_eq]
    exact withDensity_absolutelyContinuous _ _
  let good := fun (x : U) (k : ℕ) =>
    x ∈ V.M ∧ 1 ≤ k ∧ θ x = (k : ℝ) ∧ V.theta x.val = (k : ℝ≥0∞)
  have hg : ∀ᵐ x ∂V.weight, ∃ k, good x k := by
    filter_upwards [VarifoldTheory.tangent hm h, ac.ae_le hint,
      ac.ae_le h.1.2.2.2.2.2.2.1, V.weight.support_mem_ae] with x hx hk hp hs
    obtain ⟨k,hk⟩ := hk
    rw [hk] at hp
    have hkpos : 0 < k := by exact_mod_cast hp
    refine ⟨k,hs,hkpos,hk,?_⟩
    have hd : V.theta x.val = ENNReal.ofReal (θ x) :=
      (show Tendsto (densityRatio m V.ambientWeight x.val) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (θ x))) from hx.1).limUnder_eq
    rw [hd,hk,ENNReal.ofReal_natCast]
  let p := fun k => ∃ x : U, x.val ∈ B ∧ good x k
  have hex : ∃ k, p k := by
    obtain ⟨_,hb,x,hx,rfl⟩ := hne
    have hp := (Measure.mem_support_iff_forall (μ := V.weight) x).mp hx
      (Subtype.val ⁻¹' B) ((ho.preimage continuous_subtype_val).mem_nhds hb)
    by_contra hn
    apply hp.ne'
    apply measure_mono_null _ (ae_iff.mp hg)
    rintro y hy ⟨k,hk⟩
    exact hn ⟨k,y,hy,hk⟩
  let q := Nat.find hex
  obtain ⟨x,hx,hs,hq,_,hd⟩ := Nat.find_spec hex
  have lt : V.theta x.val < ((q+1 : ℕ) : ℝ≥0∞) := by
    rw [hd]
    exact_mod_cast Nat.lt_succ_self q
  obtain ⟨W,hW,hopen,hxW⟩ := _root_.mem_nhds_iff.mp
    (inter_mem ((V.property.1.inter ho).mem_nhds
      (show x.val ∈ U ∩ B from ⟨x.property,hx⟩))
      (show {y | V.theta y < ((q+1 : ℕ) : ℝ≥0∞)} ∈ 𝓝 x.val from
        upperSemicontinuousAt_iff.mp (hu x) _ lt))
  refine ⟨W,q,hopen,fun _ hy => (hW hy).1.1,fun _ hy => (hW hy).1.2,
    ⟨x.val,⟨x,hs,rfl⟩,hxW⟩,hq,?_⟩
  rw [h.weight_eq, surfaceWeight, ae_withDensity_iff' h.1.2.2.2.2.2.1.ennreal_ofReal] at hg
  filter_upwards [hg,h.1.2.2.2.2.2.2.1] with y hy hp hyW
  obtain ⟨k,hk⟩ := hy (ENNReal.ofReal_pos.mpr hp).ne'
  have hmin : q ≤ k := Nat.find_min' hex ⟨y,(hW hyW).1.2,hk⟩
  have hlt : V.theta y.val < ((q+1 : ℕ) : ℝ≥0∞) := (hW hyW).2
  rw [hk.2.2.2] at hlt
  have hkq : k < q+1 := by exact_mod_cast hlt
  exact hk.2.2.1.trans (congrArg Nat.cast (le_antisymm (Nat.le_of_lt_succ hkq) hmin))

theorem openRegular_conditional (hc : RegularConstantMultiplicitySpec.regular) :
    OpenRegularSpec.regular := by
  intro N m hm hN
  obtain ⟨α,hα,hα',hreg⟩ := hc hm hN
  refine ⟨α,hα,hα',?_⟩
  intro U V F hF hb M θ T h hint
  specialize hreg V F hF hb M θ T h hint
  let family : Set (Set (E N)) := {D | IsOpen D ∧ D ⊆ U ∧
    ∀ x ∈ V.relativeSupport ∩ D, ∃ q : ℕ, 1 ≤ q ∧ chart V α D x q}
  let O := ⋃₀ family
  have cover (W : Set (E N)) (hw : IsOpen W) (hs : W ⊆ U)
      (q : ℕ) (hq : 1 ≤ q)
      (he : ∀ᵐ x ∂surfaceMeasure U m M, x.val ∈ W → θ x = (q : ℝ)) :
      V.ambientWeight (W \ O) = 0 ∧
      V.relativeSupport ∩ W ⊆ closure (V.relativeSupport ∩ O) := by
    obtain ⟨D,hd,hsub,hzero,hdense,hchart⟩ := hreg W hw hs q hq he
    have hD : D ∈ family :=
      ⟨hd,hsub.trans hs,fun x hx => ⟨q,hq,hchart x hx⟩⟩
    have hDO : D ⊆ O := subset_sUnion_of_mem hD
    exact ⟨measure_mono_null (show W \ O ⊆ W \ D from fun _ hx => ⟨hx.1,fun hd => hx.2 (hDO hd)⟩) hzero,
      hdense.trans (closure_mono (inter_subset_inter_right _ hDO))⟩
  refine ⟨O,isOpen_sUnion (fun D hD => hD.1),
    sUnion_subset (fun D hD => hD.2.1),?_,?_,?_⟩
  · intro x hx
    apply _root_.mem_closure_iff.mpr
    intro B ho hxB
    obtain ⟨W,q,hw,hs,hB,⟨y,hy⟩,hq,he⟩ :=
      constantPatch hm h hint (upperAt hm hF hb) B ho ⟨x,hxB,hx⟩
    exact _root_.mem_closure_iff.mp ((cover W hw hs q hq he).2 hy) B ho (hB hy.2)
  · rintro x ⟨hx,hxo⟩
    obtain ⟨D,hD,hxD⟩ := mem_sUnion.mp hxo
    obtain ⟨q,hq,a,R,γ,hr,hg,hg',hball,hsub,ht⟩ := hD.2.2 x ⟨hx,hxD⟩
    exact ⟨q,hq,a,R,γ,hr,hg,hg',hball,hsub.trans (subset_sUnion_of_mem hD),ht⟩
  · rintro ⟨q,he⟩
    apply (cover U V.property.1 Subset.rfl (max 1 q) (le_max_left _ _) ?_).1
    filter_upwards [he,h.1.2.2.2.2.2.2.1] with x hx hp _
    rw [hx] at hp
    have hq : 0 < q := by exact_mod_cast hp
    rwa [max_eq_right (show 1 ≤ q from hq)]

end A056.Varifold

theorem _root_.«A056».«Varifold».«openRegular» : _root_.«A056».«Varifold».«OpenRegularSpec».«regular» :=
  @_root_.«A056».«Varifold».«openRegular_conditional» (@_root_.«A056».«Varifold».«regularConstantMultiplicity»)
