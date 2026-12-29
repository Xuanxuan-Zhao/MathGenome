import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TangentialPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.IntegerFlatMetric
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridExpectations
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace A056.GridExpectations

variable {N : ℕ} {δ η t v : ℝ}

def ramp (δ η t : ℝ) : Set ℝ :=
  ⋃ j : ℤ, Ioo (t - j * δ - η * δ) (t - j * δ + η * δ)

lemma ramp_meas : MeasurableSet (ramp δ η t) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioo

lemma ramp_vol (hd : 0 < δ) (he : gridWidthOK η) (t : ℝ) :
    volume (ramp δ η t ∩ Ioo 0 δ) = ENNReal.ofReal (2 * η * δ) := by
  classical
  let a := t - η * δ
  let b := t + η * δ
  have hw := mul_lt_mul_of_pos_right he.2 hd
  have hp := mul_pos he.1 hd
  have hper : Function.Periodic ((ramp δ η t).indicator (fun _ => (1 : ℝ))) δ := by
    intro x
    have h : x + δ ∈ ramp δ η t ↔ x ∈ ramp δ η t := by
      simp only [ramp, mem_iUnion, mem_Ioo]
      constructor
      · rintro ⟨j,h,k⟩
        refine ⟨j+1, ?_, ?_⟩ <;> push_cast <;> linarith
      · rintro ⟨j,h,k⟩
        refine ⟨j-1, ?_, ?_⟩ <;> push_cast <;> linarith
    simp [indicator, h]
  have hset : ramp δ η t ∩ Ioc a (a+δ) = Ioo a b := by
    ext x
    simp only [ramp, mem_inter_iff, mem_iUnion, mem_Ioo, mem_Ioc, a, b]
    constructor
    · rintro ⟨⟨j,h,k⟩,l,u⟩
      refine ⟨l,?_⟩
      by_cases hj : 0 ≤ j
      · linarith [mul_nonneg (by exact_mod_cast hj : (0:ℝ) ≤ j) hd.le]
      · have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        linarith [mul_le_mul_of_nonneg_right hj' hd.le]
    · rintro ⟨l,u⟩
      exact ⟨⟨0, by simp; linarith, by simp; linarith⟩,l,by linarith⟩
  have h := hper.intervalIntegral_add_eq 0 a
  rw [zero_add, intervalIntegral.integral_of_le hd.le,
    intervalIntegral.integral_of_le (by linarith : a ≤ a+δ),
    setIntegral_indicator ramp_meas, setIntegral_indicator ramp_meas,
    inter_comm _ (ramp δ η t), inter_comm (Ioc a _) _, hset,
    setIntegral_const, setIntegral_const] at h
  rw [← Measure.restrict_apply ramp_meas, restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_apply ramp_meas]
  simp only [smul_eq_mul,mul_one,Measure.real,Real.volume_Ioo,
    show b-a = 2*η*δ by dsimp [a,b]; ring] at h
  exact ENNReal.toReal_eq_toReal_iff'
    ((measure_mono (inter_subset_right)).trans_lt measure_Ioc_lt_top |>.ne) ENNReal.ofReal_ne_top |>.mp h

def regular (δ η t v : ℝ) : Prop :=
  ∀ j : ℤ, t ≠ v + j * δ - η * δ ∧ t ≠ v + j * δ + η * δ

lemma regular_ae (δ η t : ℝ) : ∀ᵐ v ∂volume, regular δ η t v := by
  unfold regular
  refine ae_all_iff.mpr fun j => ?_
  have ae_neq (μ : Measure ℝ) [NullSingletonClass μ] (x : ℝ) : ∀ᵐ y ∂μ, y ≠ x := by
    rw [ae_iff]; simp
  filter_upwards [ae_neq (volume : Measure ℝ) (t-j*δ+η*δ),
    ae_neq (volume : Measure ℝ) (t-j*δ-η*δ)] with v h k
  constructor <;> intro e
  · apply h; linarith
  · apply k; linarith

lemma slope_at (hd : 0 < δ) (he : gridWidthOK η) (h : regular δ η t v) :
    HasDerivAt (gridCoordinate δ η v)
      ((ramp δ η t).indicator (fun _ => (2*η)⁻¹) v) t := by
  classical
  by_cases hv : v ∈ ramp δ η t
  · rw [indicator_of_mem hv]
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    obtain ⟨l,u⟩ := mem_Ioo.mp hj
    have d := ((hasDerivAt_id' t).sub_const (v+j*δ-η*δ)).div_const (2*η)
    apply (show HasDerivAt (fun y => j*δ+(y-(v+j*δ-η*δ))/(2*η)) ((2*η)⁻¹) t
      from by simpa [one_div] using d.const_add ((j:ℝ)*δ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (by linarith : v+j*δ-η*δ < t)
      (by linarith : t < v+j*δ+η*δ)] with y hy
    exact gridCoordinate_ramp hd he v y j (Ioo_subset_Icc_self hy)
  rw [indicator_of_notMem hv]
  let j := ⌊(t-v+η*δ)/δ⌋
  have l := (le_div_iff₀ hd).mp (Int.floor_le ((t-v+η*δ)/δ))
  have u := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((t-v+η*δ)/δ))
  have lo : v+j*δ-η*δ < t := lt_of_le_of_ne (by unfold j; linarith) (h j).1.symm
  have hi : t < v+(j+1:ℝ)*δ-η*δ := by unfold j; linarith
  have gl : v+j*δ+η*δ < t := by
    apply lt_of_le_of_ne _ (h j).2.symm
    by_contra! hh
    exact hv (mem_iUnion.mpr ⟨j,mem_Ioo.mpr ⟨by linarith,by linarith⟩⟩)
  apply (hasDerivAt_const t ((j+1:ℝ)*δ)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds gl hi] with y hy
  exact gridCoordinate_gap hd he v y j (Ioo_subset_Icc_self hy)

lemma deriv_ae (hd : 0 < δ) (he : gridWidthOK η) (h : regular δ η t v) :
    ENNReal.ofReal |deriv (gridCoordinate δ η v) t| =
    (ramp δ η t).indicator (fun _ => ENNReal.ofReal ((2*η)⁻¹)) v := by
  have hp := he.1
  rw [(slope_at hd he h).deriv]
  by_cases hv : v ∈ ramp δ η t
  · rw [indicator_of_mem hv, indicator_of_mem hv, abs_of_pos (by positivity : 0 < (2*η)⁻¹)]
  · simp [hv]

lemma ramp_avg (hd : 0 < δ) (he : gridWidthOK η) (t : ℝ) :
    ENNReal.ofReal ((2*η)⁻¹) * volume (ramp δ η t ∩ Ioo 0 δ) = ENNReal.ofReal δ := by
  have hp := he.1
  rw [ramp_vol hd he, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

theorem slope_conditional : Spec.slope := by
  intro δ η hd he t
  have h := ae_restrict_of_ae (s := Ioo 0 δ) (regular_ae δ η t)
  refine ⟨h.mono fun v hv => (slope_at hd he hv).differentiableAt, ?_⟩
  rw [lintegral_congr_ae (h.mono fun v hv => deriv_ae hd he hv),
    lintegral_indicator_const ramp_meas, Measure.restrict_apply ramp_meas, ramp_avg hd he]

lemma grid_regular (δ η : ℝ) (x : E N) :
    ∀ᵐ v ∂gridLaw N δ, ∀ i, regular δ η (x i) (v i) := by
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  apply ae_all_iff.mpr
  intro i
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (volume : Measure ℝ)) i).ae
      (regular_ae δ η (x i)))

theorem avoid_conditional : Spec.avoid := by
  intro N δ η hd he μ hμ
  have := gridLaw_probability N hd
  apply (Measure.ae_ae_comm _).mpr
  · exact Eventually.of_forall (grid_regular δ η)
  simp only [ofPred_forall, ofPred_and, ne_eq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  exact (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.compl.inter
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.compl

lemma grid_box (δ : ℝ) (s : Fin N → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    gridLaw N δ {v | ∀ i, v i ∈ s i} =
      (ENNReal.ofReal δ ^ N)⁻¹ * ∏ i, volume (s i ∩ Ioo 0 δ) := by
  have hm : MeasurableSet {v : E N | ∀ i, v i ∈ s i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => (hs i).preimage (by fun_prop)
  rw [gridLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hm]
  congr 1
  let B := Set.pi Set.univ (fun i => s i ∩ Ioo 0 δ)
  have h : {v : E N | ∀ i, v i ∈ s i} ∩ gridShifts N δ =
      (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm ⁻¹' B := by
    ext v
    simp [gridShifts, B, Set.mem_pi, forall_and]
  rw [h, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).measure_preimage_equiv]
  exact volume_pi_pi _

theorem minors_conditional : Spec.minors := by
  classical
  intro N δ η hd he x s
  let R := fun i => if i ∈ s then ramp δ η (x i) else (univ : Set ℝ)
  let w := fun i => if i ∈ s then ENNReal.ofReal ((2*η)⁻¹) else 1
  let B := {v : E N | ∀ i, v i ∈ R i}
  have hr (i) : MeasurableSet (R i) := by
    unfold R; split
    · exact ramp_meas
    · exact MeasurableSet.univ
  have hb : MeasurableSet B := by
    simp only [B,ofPred_forall]
    exact MeasurableSet.iInter fun i => (hr i).preimage (by fun_prop)
  trans ∫⁻ v, B.indicator (fun _ => ∏ i, w i) v ∂gridLaw N δ
  · apply lintegral_congr_ae
    filter_upwards [grid_regular δ η x] with v hv
    by_cases h : v ∈ B
    · rw [indicator_of_mem h]
      unfold w
      rw [← Finset.prod_filter, show Finset.univ.filter (fun i => i ∈ s) = s by ext; simp]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [deriv_ae hd he (hv i), indicator_of_mem (show v i ∈ ramp δ η (x i) by
        simpa [R,hi] using h i)]
    rw [indicator_of_notMem h]
    simp only [B,mem_ofPred_eq,not_forall] at h
    obtain ⟨i,hi⟩ := h
    by_cases his : i ∈ s
    · apply Finset.prod_eq_zero his
      rw [deriv_ae hd he (hv i), indicator_of_notMem (by simpa [R,his] using hi)]
    simp [R,his] at hi
  rw [lintegral_indicator_const hb, grid_box δ R hr, mul_left_comm, ← Finset.prod_mul_distrib]
  have h (i) : w i * volume (R i ∩ Ioo 0 δ) = ENNReal.ofReal δ := by
    by_cases hi : i ∈ s
    · simp only [w,R,ite_eq_left hi]; exact ramp_avg hd he _
    simp [w,R,hi,Real.volume_Ioo]
  simp_rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hd).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

abbrev Shift (N : ℕ) (δ : ℝ) := ↥(gridShifts N δ)
abbrev law (N : ℕ) (δ : ℝ) := (gridLaw N δ).comap (Subtype.val : Shift N δ → E N)

lemma shift_meas : MeasurableSet (gridShifts N δ) := by
  simp only [gridShifts, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (by fun_prop)

lemma shift_preserving : MeasurePreserving (Subtype.val : Shift N δ → E N)
    (law N δ) (gridLaw N δ) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [(MeasurableEmbedding.subtype_coe shift_meas).map_comap, Subtype.range_coe,
    gridLaw, Measure.restrict_smul, Measure.restrict_restrict shift_meas, inter_self]

lemma law_prob (N : ℕ) (hd : 0 < δ) : IsProbabilityMeasure (law N δ) := by
  have := gridLaw_probability N hd
  constructor
  have h := (shift_preserving (N := N) (δ := δ)).map_eq
  simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using congrArg (fun μ : Measure (E N) => μ univ) h

def factor (δ η t v : ℝ) : ℝ≥0∞ :=
  (ramp δ η t).indicator (fun _ => ENNReal.ofReal ((2*η)⁻¹)) v

lemma factor_meas {X : Type*} [MeasurableSpace X] {t v : X → ℝ}
    (ht : Measurable t) (hv : Measurable v) :
    Measurable fun x => factor δ η (t x) (v x) := by
  let D := {x | v x ∈ ramp δ η (t x)}
  have hm : MeasurableSet D := by
    simp only [D, ramp,mem_iUnion,mem_Ioo,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_lt (by fun_prop) hv).inter (measurableSet_lt hv (by fun_prop))
  convert (measurable_const (a := ENNReal.ofReal ((2*η)⁻¹))).indicator hm using 1
  ext x
  simp [D,factor,indicator]

def weight (δ η : ℝ) (v x : E N) :=
  ∑ s : Finset (Fin N), ∏ i ∈ s, factor δ η (x i) (v i)

lemma weight_meas {X : Type*} [MeasurableSpace X] {x v : X → E N}
    (hx : Measurable x) (hv : Measurable v) :
    Measurable fun z => weight δ η (v z) (x z) := by
  exact Finset.measurable_fun_sum _ fun s _ => Finset.measurable_fun_prod _ fun i _ =>
    factor_meas (by fun_prop) (by fun_prop)

lemma weight_mean (hd : 0 < δ) (he : gridWidthOK η) (x : E N) :
    (∫⁻ v : Shift N δ, weight δ η v.val x ∂law N δ) = 2 ^ N := by
  rw [shift_preserving.lintegral_comp_emb (MeasurableEmbedding.subtype_coe shift_meas)
    (fun v => weight δ η v x)]
  unfold weight
  rw [lintegral_finsetSum _ fun s _ => Finset.measurable_fun_prod _ fun i _ =>
    factor_meas measurable_const (by fun_prop)]
  have h (s : Finset (Fin N)) :
      (∫⁻ v, ∏ i ∈ s, factor δ η (x i) (v i) ∂gridLaw N δ) = 1 := by
    rw [← minors_conditional hd he x s]
    apply lintegral_congr_ae
    filter_upwards [grid_regular δ η x] with v hv
    exact Finset.prod_congr rfl fun i _ => (deriv_ae hd he (hv i)).symm
  simp [h, Fintype.card_finset]


def Controlled {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (f : X → ℝ≥0∞) (a : ℝ≥0∞) : Prop :=
  ∃ g : X → ℝ≥0∞, Measurable g ∧ f ≤ᵐ[ν] g ∧ (∫⁻ x, g x ∂ν) ≤ a

namespace Controlled

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {f g : X → ℝ≥0∞} {a b : ℝ≥0∞}

lemma bound (h : Controlled ν f a) : (∫⁻ x, f x ∂ν) ≤ a := by
  obtain ⟨_,_,he,hb⟩ := h
  exact (lintegral_mono_ae he).trans hb

lemma mono (h : Controlled ν f a) (hfg : ∀ᵐ x ∂ν, g x ≤ f x) (hab : a ≤ b) :
    Controlled ν g b := by
  obtain ⟨k,hk,he,hb⟩ := h
  exact ⟨k,hk,EventuallyLE.trans hfg he,hb.trans hab⟩

lemma add (h : Controlled ν f a) (k : Controlled ν g b) :
    Controlled ν (fun x => f x + g x) (a+b) := by
  obtain ⟨u,hu,he,hb⟩ := h
  obtain ⟨v,hv,he',hb'⟩ := k
  refine ⟨_,hu.add hv,?_,?_⟩
  · filter_upwards [he,he'] with x hx hy using add_le_add hx hy
  simp only [Pi.add_apply]
  rw [lintegral_add_left hu]
  exact add_le_add hb hb'

lemma mul (h : Controlled ν f a) (c : ℝ≥0∞) :
    Controlled ν (fun x => c * f x) (c*a) := by
  obtain ⟨u,hu,he,hb⟩ := h
  refine ⟨_,(measurable_const (a := c)).mul hu,?_,?_⟩
  · filter_upwards [he] with x hx using mul_le_mul_right hx c
  simp only [Pi.mul_apply]
  rw [lintegral_const_mul _ hu]
  exact mul_le_mul_right hb c

lemma const [IsProbabilityMeasure ν] (a : ℝ≥0∞) : Controlled ν (fun _ => a) a :=
  ⟨_,measurable_const,EventuallyLE.rfl,by simp⟩

lemma sum {ι : Type} [Fintype ι] {u : ι → X → ℝ≥0∞} {b : ι → ℝ≥0∞}
    (h : ∀ i, Controlled ν (u i) (b i)) :
    Controlled ν (fun x => ∑ i, u i x) (∑ i, b i) := by
  choose k hk he hb using h
  refine ⟨_,Finset.measurable_fun_sum Finset.univ (fun i _ => hk i),?_,?_⟩
  · filter_upwards [ae_all_iff.mpr he] with x hx using Finset.sum_le_sum fun i _ => hx i
  rw [lintegral_finsetSum _ fun i _ => hk i]
  exact Finset.sum_le_sum fun i _ => hb i

end Controlled

lemma weight_control (hd : 0 < δ) (he : gridWidthOK η)
    (μ : Measure (E N)) [IsFiniteMeasure μ] :
    Controlled (law N δ) (fun v => ∫⁻ x, weight δ η v.val x ∂μ)
      (2 ^ N * μ univ) := by
  have := law_prob N hd
  have hm : Measurable (Function.uncurry (fun (v : Shift N δ) (x : E N) =>
      weight δ η v.val x)) := weight_meas measurable_snd (by fun_prop)
  refine ⟨_, hm.lintegral_prod_right, EventuallyLE.rfl, ?_⟩
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [weight_mean hd he, lintegral_const]
  exact le_rfl

open GridSweep
variable {m : ℤ}

lemma fill_identities {v : E N} {P : Pushes N} {S : Fin N → Step N}
    (hs : IsSweep δ η v P S) {j : ℤ} (e : j-1 = m) (g : m+1 = j)
    (D : PolyhedralChain N m) (C : PolyhedralChain N j)
    (h : D.val = (e ▸ currentBoundary C.val : AmbientCurrent N m)) :
    (∀ r ≤ N, (P r m D).val =
      (e ▸ currentBoundary (P r j C).val : AmbientCurrent N m)) ∧
    (g ▸ (total P S m D).val : AmbientCurrent N j) = (P N j C).val - C.val -
      fillingBoundary (m := j) (total P S j C) := by
  subst m
  refine ⟨fun r hr => (hs.2.1 r hr _ C).2.2 D h, ?_⟩
  rw [(hs.2.2 j C).2.2 D h, add_sub_cancel_left]

lemma take_flat_inf {a b : ℝ≥0∞} (ha : a ≠ 0) (hf : a ≠ ∞)
    (A : PolyhedralChain N m)
    (h : ∀ (B : PolyhedralChain N m) (C : PolyhedralChain N (m+1)),
      (A-B).val = fillingBoundary (m := m) C →
      b ≤ a * (polyhedralMass B + polyhedralMass C)) :
    b ≤ a * polyhedralFlat A := by
  unfold polyhedralFlat
  simp only [ENNReal.mul_iInf_of_ne ha hf]
  refine le_iInf fun B => le_iInf fun C => le_iInf fun he => h B C ?_
  change A.val - B.val = _
  rw [he, add_sub_cancel_left]

open IntegerFlatMetric

lemma mass_sum {ι : Type} (s : Finset ι) (f : ι → PolyhedralChain N m) :
    polyhedralMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyhedralMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mass_add _ _).trans (add_le_add le_rfl ih)

lemma sweep_flat_le {v : E N} {P : Pushes N} {S : Fin N → Step N}
    (hs : IsSweep δ η v P S)
    (A B : PolyhedralChain N m) (C : PolyhedralChain N (m+1))
    (h : (A-B).val = fillingBoundary (m := m) C) :
    polyhedralFlat (total P S m A) ≤ polyhedralMass (total P S m B) +
      (polyhedralMass (P N (m+1) C) + polyhedralMass C +
        polyhedralMass (total P S (m+1) C)) := by
  let T := total P S
  have e : T m A = T m B + T m (A-B) := by rw [map_sub]; abel
  refine (congrArg polyhedralFlat e).le.trans ((triangle _ _).trans
    (add_le_add (flat_le_mass _) ?_))
  let D := P N (m+1) C
  let R := T m (A-B) - (D + -C)
  have hr : polyhedralFlat (-R) ≤ polyhedralMass (T (m+1) C) := by
    refine (flat_le _ 0 (T (m+1) C) ?_).trans_eq (by rw [mass_zero,zero_add])
    intro α
    have eq : (T m (A-B)).val = D.val - C.val -
        fillingBoundary (m := m+1) (T (m+1) C) :=
      (fill_identities hs (add_sub_cancel_right m 1) rfl (A-B) C h).2
    change -((T m (A-B)).val α - (D.val α + -C.val α)) = 0 + _
    rw [eq, sub_apply, sub_apply, fill_apply]
    abel
  rw [flat_neg] at hr
  have e' : T m (A-B) = D + -C + R := by unfold R; abel
  rw [e']
  refine (triangle _ _).trans (add_le_add ((triangle _ _).trans ?_) hr)
  rw [flat_neg]
  exact add_le_add (flat_le_mass _) (flat_le_mass _)

lemma push_flat_le {v : E N} {P : Pushes N} {S : Fin N → Step N}
    (hs : IsSweep δ η v P S) (r : ℕ) (hr : r ≤ N)
    (A B : PolyhedralChain N m) (C : PolyhedralChain N (m+1))
    (h : (A-B).val = fillingBoundary (m := m) C) :
    polyhedralFlat (P r m A) ≤ polyhedralMass (P r m B) + polyhedralMass (P r (m+1) C) := by
  have e : (P r m (A-B)).val = fillingBoundary (m := m) (P r (m+1) C) :=
    (fill_identities hs (add_sub_cancel_right m 1) rfl (A-B) C h).1 r hr
  rw [map_sub] at e
  change (P r m A).val - (P r m B).val = _ at e
  apply flat_le
  intro α
  rw [sub_eq_iff_eq_add.mp e, add_apply, fill_apply, add_comm]

def PushControl (N : ℕ) (c : ℝ≥0∞) : Prop :=
  ∀ {δ η : ℝ}, 0 < δ → gridWidthOK η →
    ∀ (P : Shift N δ → Pushes N) (S : Shift N δ → Fin N → Step N),
      (∀ v, IsSweep δ η v.val (P v) (S v)) →
      ∀ (m : ℤ) (A : PolyhedralChain N m) (r : ℕ), r ≤ N →
        Controlled (law N δ) (fun v => polyhedralMass (P v r m A)) (c * polyhedralMass A)

lemma bounds_of_control (H : ∀ N, ∃ c, c < ∞ ∧ PushControl N c) : Spec.bounds := by
  intro N
  obtain ⟨k,hk,hp⟩ := H N
  let b := (N : ℝ≥0∞) * 2 * k
  let c := k + 1 + b
  have hb : b ≠ ∞ := by unfold b; finiteness
  have hc : c ≠ ∞ := by unfold c; finiteness
  have hc0 : c ≠ 0 := by simp [c]
  have kc : k ≤ c := le_add_right (le_add_right le_rfl)
  have bc : b ≤ c := le_add_left le_rfl
  refine ⟨c,hc.lt_top,?_⟩
  intro δ η hd he P S hs
  have := law_prob N hd
  let d := ENNReal.ofReal δ
  let T := fun v => total (P v) (S v)
  have p := hp hd he P S hs
  have t (m : ℤ) (A : PolyhedralChain N m) :
      Controlled (law N δ) (fun v => polyhedralMass (T v m A)) (b*d*polyhedralMass A) := by
    refine (Controlled.sum (fun i : Fin N =>
      (p m A i.val i.isLt.le).mul (ENNReal.ofReal (2*δ)))).mono ?_ ?_
    · exact Eventually.of_forall fun v => by
        unfold T total
        rw [AddMonoidHom.finsetSum_apply]
        exact (mass_sum _ _).trans (Finset.sum_le_sum fun i _ =>
          (((hs v).1 i).1 m (P v i.val m A)).2.1)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      unfold b d
      exact le_of_eq (by ac_rfl)
  intro m A
  dsimp only
  refine ⟨fun r hr => (p m A r hr).bound.trans (mul_le_mul_left kc _),
    (t m A).bound.trans (mul_le_mul_left (mul_le_mul_left bc _) _), ?_, ?_⟩
  · intro r hr
    apply take_flat_inf hc0 hc A
    intro B C h
    exact (((p m B r hr).add (p _ C r hr)).mono
      (Eventually.of_forall fun v => push_flat_le (hs v) r hr A B C h)
      (by rw [← mul_add]; exact mul_le_mul_left kc _)).bound
  · have hn : c * (1+d) ≠ 0 := mul_ne_zero hc0 (by simp)
    have hf : c * (1+d) ≠ ∞ := by unfold d; finiteness
    apply take_flat_inf hn hf A
    intro B C h
    refine ((t m B).add (((p _ C N le_rfl).add (Controlled.const (polyhedralMass C))).add
      (t _ C))).mono (Eventually.of_forall fun v => sweep_flat_le (hs v) A B C h) ?_ |>.bound
    rw [mul_add (c*(1+d)), mul_add c, mul_one]
    apply add_le_add
    · exact mul_le_mul_left (le_add_left (mul_le_mul_left bc _)) _
    conv_lhs => lhs; rhs; rw [← one_mul (polyhedralMass C)]
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_left (add_le_add (le_add_right le_rfl) (mul_le_mul_left bc _)) _

open scoped NNReal

lemma coord_diff (hd : 0 < δ) (he : gridWidthOK η) (v : ℝ) {x y : ℝ} (h : x ≤ y) :
    0 ≤ gridCoordinate δ η v y - gridCoordinate δ η v x ∧
    gridCoordinate δ η v y - gridCoordinate δ η v x ≤ (y-x)/(2*η) := by
  let u := fun t => t-v+η*δ
  let a := fun t => (⌊u t/δ⌋ : ℤ) * δ
  have ha (t) : a t ≤ u t := (le_div_iff₀ hd).mp (Int.floor_le _)
  have hb (t) : u t < a t+δ := by
    have l := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (u t/δ))
    unfold a; linarith
  have hp := he.1
  have hq : 0 < 2*η := by positivity
  have hk : 2*η ≤ 1 := by linarith [he.2]
  have hxy : u y - u x = y-x := by unfold u; ring
  change 0 ≤ a y + min δ ((u y-a y)/(2*η)) - (a x + min δ ((u x-a x)/(2*η))) ∧
    a y + min δ ((u y-a y)/(2*η)) - (a x + min δ ((u x-a x)/(2*η))) ≤ _
  have hm : ⌊u x/δ⌋ ≤ ⌊u y/δ⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
  have hl : a x ≤ a y := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hd.le
  constructor
  · rcases hm.eq_or_lt with e|l
    · have e' : a x = a y := by unfold a; rw [e]
      rw [e']
      exact sub_nonneg.mpr (add_le_add le_rfl (min_le_min le_rfl
        (div_le_div_of_nonneg_right (by linarith) hq.le)))
    have h1 : a x+δ ≤ a y := by
      have h2 : (⌊u x/δ⌋:ℝ)+1 ≤ ⌊u y/δ⌋ := by exact_mod_cast l
      unfold a
      linarith [mul_le_mul_of_nonneg_right h2 hd.le]
    linarith [min_le_left δ ((u x-a x)/(2*η)),
      le_min hd.le (div_nonneg (sub_nonneg.mpr (ha y)) hq.le)]
  · have h1 := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hl)
    have h2 := mul_le_mul_of_nonneg_left hk hd.le
    rcases min_choice δ ((u x-a x)/(2*η)) with e|e
    · rw [e]
      have h3 := min_le_right δ ((u y-a y)/(2*η))
      have h4 := hb x
      field_simp at h3 ⊢
      rcases hm.eq_or_lt with eq|lt
      · have eq' : a x = a y := by unfold a; rw [eq]
        rw [eq']
        nlinarith [min_le_left δ ((u y-a y)/(2*η))]
      have gap : a x+δ ≤ a y := by
        have h5 : (⌊u x/δ⌋:ℝ)+1 ≤ ⌊u y/δ⌋ := by exact_mod_cast lt
        unfold a
        linarith [mul_le_mul_of_nonneg_right h5 hd.le]
      linarith [mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr gap)]
    rw [e]
    have h3 := min_le_right δ ((u y-a y)/(2*η))
    field_simp at h3 ⊢
    linarith

lemma partial_lip (hd : 0 < δ) (he : gridWidthOK η) (v : E N) (r : ℕ) :
    ∃ L : ℝ≥0, LipschitzWith L (partialCompression δ η v r) := by
  have hp := he.1
  let L : ℝ≥0 := ⟨(2*η)⁻¹, by positivity⟩
  have hL : (1:ℝ) ≤ L := (one_le_inv₀ (by positivity : 0 < 2*η)).mpr (by linarith [he.2])
  refine ⟨L,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm,dist_eq_norm, EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,
    ← Real.sqrt_sq L.coe_nonneg, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [partialCompression, PiLp.sub_apply, Real.norm_eq_abs]
  split
  · have aux (a b : ℝ) (h : a ≤ b) :
        |gridCoordinate δ η (v i) b - gridCoordinate δ η (v i) a| ≤ (L:ℝ)*|b-a| := by
      obtain ⟨hn,hb⟩ := coord_diff hd he (v i) h
      rw [abs_of_nonneg hn, abs_of_nonneg (sub_nonneg.mpr h), mul_comm]
      exact hb.trans_eq (div_eq_mul_inv _ _)
    rcases le_total (x i) (y i) with h|h
    · rw [abs_sub_comm, abs_sub_comm (x i)]; exact aux _ _ h
    exact aux _ _ h
  exact le_mul_of_one_le_left (abs_nonneg _) hL


variable {k : ℕ}
abbrev Cell := PolyhedralOperations.Piece

lemma chart_deriv (p : Cell N k) (x : E k) :
    HasFDerivAt p.chart p.chart.linearIsometry.toContinuousLinearMap x := by
  have e : ⇑p.chart = fun y => p.chart.linearIsometry.toContinuousLinearMap y + p.chart 0 := by
    funext y
    simpa using p.chart.map_vadd (0 : E k) y
  rw [e]
  exact (ContinuousLinearMap.hasFDerivAt _).add_const _

lemma chart_map (p : Cell N k) :
    (volume.restrict p.domain).map p.chart = (H k).restrict p.cell := by
  ext s hs
  rw [Measure.map_apply p.chart.continuous.measurable hs, Measure.restrict_apply hs,
    Measure.restrict_apply (p.chart.continuous.measurable hs)]
  have e : s ∩ p.cell = p.chart '' (p.chart ⁻¹' s ∩ p.domain) := by
    rw [image_preimage_inter]
    rfl
  rw [e, H_affineIsometry_image, lebesgueVolume_apply]

lemma det_bound (M : Matrix (Fin k) (Fin k) ℝ) (h : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.det‖ ≤ (k.factorial : ℝ) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), (1:ℝ) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [norm_mul, norm_prod]
      have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
      rw [hs,one_mul]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)
    _ = _ := by simp [Fintype.card_perm]

open TangentialPush MinorContinuity VariationalNotes.Sobolev Minors

def chainOf (p : Cell N k) : PolyhedralChain N k := ⟨p.act,p.mem (subset_univ _)⟩

lemma domain_compact (p : Cell N k) : IsCompact p.domain := by
  obtain ⟨s,hs,e⟩ := p.full.1
  rw [e]
  exact hs.isCompact_convexHull ℝ

def parametrized (p : Cell N k) : TangentialPush.Piece k N where
  domain := p.domain
  compact := domain_compact p
  parametrization := p.chart
  lip := ⟨1,p.chart.isometry.lipschitzWith⟩
  lower := ⟨1,by simp [p.chart.isometry.dist_eq]⟩
  weight := fun _ => 1
  integrable := integrableOn_const (domain_compact p).measure_lt_top.ne
  integer := Eventually.of_forall fun _ => ⟨1,by simp⟩

lemma cell_pair (p : Cell N k) {f : E N → E N} {L : ℝ≥0} (hl : LipschitzWith L f)
    {B : PolyhedralChain N k} (hs : IsPushLimit p.act f B.val)
    (α : AmbientTest N k) :
    B.val α = ∫ x in p.domain, pull α (f ∘ p.chart) x := by
  obtain ⟨F,hF⟩ := NormalPush.regularize hl
  obtain ⟨χ,hχ,hc,h1⟩ := PolyhedralPush.bump p.compact
  have ht : currentSupport p.act ⊆ p.cell :=
    ((PolyhedralOperations.support_any (chainOf p)).2.2 p.cell).mp (p.mem Subset.rfl)
  have hu (j) : IsPushCutoff p.act (F j) χ :=
    ⟨hχ,hc,fun x hx => h1 x (ht hx),fun _ _ => (hF.smooth j).contDiffAt⟩
  obtain ⟨K,hk,hi,_⟩ := exists_compact_between (PolyhedralPush.normal (chainOf p)).1
    isOpen_univ (Set.subset_univ _)
  have ha : IsPushApproximation p.act f F (fun _ => χ) :=
    ⟨⟨K,⟨hk,hi⟩,hF.conv K hk,L,L.coe_nonneg, fun n _ _ =>
      ⟨(hF.smooth n).contDiffAt, norm_fderiv_le_of_lipschitz ℝ (hF.lip n)⟩⟩,hu⟩
  have h := (hs α).2 F _ ha
  have e (j) : smoothPushPairing p.act (F j) χ α =
      ∫ x in p.domain, (parametrized p).term (F j) α x := by
    unfold smoothPushPairing
    rw [p.eval, ← chart_map,
      p.chart.isometry.isClosedEmbedding.measurableEmbedding.integral_map]
    apply setIntegral_congr_fun (domain_compact p).measurableSet
    intro x hx
    dsimp only
    rw [TangentialPush.Piece.term, cutoffPullback_apply (hu j),
      (h1 _ (mem_image_of_mem _ hx)).eq_of_nhds,one_smul]
    change _ = 1 * pull α (F j ∘ p.chart) x
    rw [one_mul,pull,fderiv_comp x ((hF.smooth j).differentiable (by simp) _)
      (chart_deriv p x).differentiableAt, (chart_deriv p x).fderiv]
    rfl
  simp_rw [e] at h
  have q := tendsto_nhds_unique h ((parametrized p).converges hF.lip hF.conv α).2.2
  simpa only [TangentialPush.Piece.term,parametrized,one_mul] using q

def diag (δ η : ℝ) (v x : E N) (r : ℕ) (i : Fin N) : ℝ :=
  if i.val < r then (ramp δ η (x i)).indicator (fun _ => (2*η)⁻¹) (v i) else 1

lemma diag_prod (v x : E N) (r : ℕ) (s : Rows N k) (he : gridWidthOK η) :
    ‖∏ i, diag δ η v x r (rows s i)‖ₑ ≤ weight δ η v x := by
  classical
  let I := Finset.univ.filter (fun i => (rows s i).val < r)
  let J := I.image (rows s)
  refine le_trans ?_ (Finset.single_le_sum (f := fun u : Finset (Fin N) =>
    ∏ i ∈ u, factor δ η (x i) (v i)) (fun _ _ => bot_le) (Finset.mem_univ J))
  unfold J
  rw [Finset.prod_image (rows s).injective.injOn, ← ofReal_norm, norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  apply le_of_eq
  unfold I
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp := he.1
  unfold diag factor
  split
  · by_cases h : v (rows s i) ∈ ramp δ η (x (rows s i))
    · rw [indicator_of_mem h,indicator_of_mem h,Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < (2*η)⁻¹)]
    simp [h]
  simp

lemma jac_scale (hd : 0 < δ) (he : gridWidthOK η) (p : Cell N k) (v : E N) (r : ℕ)
    (x : E k) (hx : ∀ i, regular δ η (p.chart x i) (v i))
    (hf : DifferentiableAt ℝ (partialCompression δ η v r ∘ p.chart) x)
    (i : Fin N) (j : Fin k) :
    jac (partialCompression δ η v r ∘ p.chart) x (i,j) =
      diag δ η v (p.chart x) r i * p.frame j i := by
  let πi := EuclideanSpace.proj (𝕜 := ℝ) i
  have hc := πi.hasFDerivAt.comp x (chart_deriv p x)
  have hu := πi.hasFDerivAt.comp x hf.hasFDerivAt
  let a := diag δ η v (p.chart x) r i
  have hw : HasFDerivAt (πi ∘ (partialCompression δ η v r ∘ p.chart))
      (a • (πi.comp p.chart.linearIsometry.toContinuousLinearMap)) x := by
    by_cases hi : i.val < r
    · have e : πi ∘ (partialCompression δ η v r ∘ p.chart) =
          gridCoordinate δ η (v i) ∘ (πi ∘ p.chart) := by
        funext z
        exact ite_eq_left hi
      rw [e]
      unfold a diag
      rw [ite_eq_left hi]
      exact (slope_at hd he (hx i)).comp_hasFDerivAt x hc
    have e : πi ∘ (partialCompression δ η v r ∘ p.chart) = πi ∘ p.chart := by
      funext z
      exact ite_eq_right hi
    rw [e, show a = 1 from ite_eq_right hi, one_smul]
    exact hc
  exact DFunLike.congr_fun (hu.unique hw) (EuclideanSpace.basisFun (Fin k) ℝ j)

lemma minor_bound (hd : 0 < δ) (he : gridWidthOK η) (p : Cell N k) (v : E N) (r : ℕ)
    (x : E k) (hx : ∀ i, regular δ η (p.chart x i) (v i))
    (hf : DifferentiableAt ℝ (partialCompression δ η v r ∘ p.chart) x)
    (s : Rows N k) :
    ‖minor (idx s) (jac (partialCompression δ η v r ∘ p.chart) x)‖ₑ ≤
      weight δ η v (p.chart x) * (N.factorial : ℝ≥0∞) := by
  let M := Matrix.of fun i j : Fin k => p.frame j (rows s i)
  have eq : submatrix (idx s) (jac (partialCompression δ η v r ∘ p.chart) x) =
      Matrix.of fun i j => diag δ η v (p.chart x) r (rows s i) * M i j := by
    ext i j
    exact jac_scale hd he p v r x hx hf _ _
  rw [minor,eq, Matrix.det_mul_column (fun i => diag δ η v (p.chart x) r (rows s i)) M,
    enorm_mul]
  refine mul_le_mul' (diag_prod _ _ _ _ he) ?_
  have hk : k ≤ N := by simpa using Fintype.card_le_of_injective _ (rows s).injective
  rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((det_bound M ?_).trans (by exact_mod_cast Nat.factorial_le hk))
  intro i j
  refine (PiLp.norm_apply_le (p.frame j) (rows s i)).trans ?_
  simp [PolyhedralOperations.Piece.frame]

def minorConstant (N : ℕ) : ℝ≥0∞ := 2^N * N.factorial

set_option backward.isDefEq.respectTransparency false in
lemma pull_bound (hd : 0 < δ) (he : gridWidthOK η) (p : Cell N k) (v : E N) (r : ℕ)
    (x : E k) (hx : ∀ i, regular δ η (p.chart x i) (v i))
    (hf : DifferentiableAt ℝ (partialCompression δ η v r ∘ p.chart) x)
    (α : AmbientTest N k) (hα : ∀ y, comass (α y) ≤ 1) :
    ‖pull α (partialCompression δ η v r ∘ p.chart) x‖ₑ ≤
      minorConstant N * weight δ η v (p.chart x) := by
  have hc (s : Rows N k) (y : E N) : ‖coeff α s y‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    refine ((α y).le_opNorm (EuclideanSpace.basisFun (Fin N) ℝ ∘ rows s)).trans ?_
    simp only [Function.comp_apply, (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.1,
      Finset.prod_const_one, mul_one]
    simpa only [comass_eq_norm] using hα y
  rw [expand]
  refine (enorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Rows N k, weight δ η v (p.chart x) * (N.factorial : ℝ≥0∞) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [enorm_mul]
      exact (mul_le_mul' (hc s _) (minor_bound hd he p v r x hx hf s)).trans_eq (one_mul _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc' : Fintype.card (Rows N k) ≤ 2^N := by
        simpa [Fintype.card_finset] using Fintype.card_le_of_injective
          (fun s : Rows N k => (s.val : Finset (Fin N))) Subtype.val_injective
      refine (mul_le_mul_left (show (Fintype.card (Rows N k) : ℝ≥0∞) ≤ 2^N by
        exact_mod_cast hc') _).trans_eq ?_
      unfold minorConstant
      ac_rfl

lemma cell_control (hd : 0 < δ) (he : gridWidthOK η)
    (p : Cell N k) (r : ℕ) (B : Shift N δ → PolyhedralChain N k)
    (hs : ∀ v, IsPushLimit p.act (partialCompression δ η v.val r) (B v).val) :
    Controlled (law N δ) (fun v => polyhedralMass (B v))
      (minorConstant N * 2^N * H k p.cell) := by
  let μ := (H k).restrict p.cell
  have : IsFiniteMeasure μ :=
    ⟨by rw [show μ = _ from rfl, Measure.restrict_apply_univ]
        exact fullPolytope_measure_lt_top p.chart p.full⟩
  refine ((weight_control hd he μ).mul (minorConstant N)).mono ?_ ?_
  · have ha := shift_preserving.quasiMeasurePreserving.ae (avoid_conditional hd he μ)
    filter_upwards [ha] with v hv
    obtain ⟨L,hl⟩ := partial_lip hd he v.val r
    have hm := p.chart.isometry.isClosedEmbedding.measurableEmbedding
    have hr : ∀ᵐ x ∂volume.restrict p.domain, ∀ i, regular δ η (p.chart x i) (v.val i) := by
      rw [← hm.ae_map_iff (p := fun y : E N => ∀ i, regular δ η (y i) (v.val i)), chart_map]
      exact hv
    refine iSup_le fun α => iSup_le fun _ => iSup_le fun hα => ?_
    change ENNReal.ofReal ((B v).val α) ≤ minorConstant N * ∫⁻ x, weight δ η v.val x ∂μ
    rw [cell_pair p hl (hs v), show μ = _ from (chart_map p).symm,
      hm.lintegral_map, ← lintegral_const_mul' _ _ (by unfold minorConstant; finiteness)]
    refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono_ae ?_))
    filter_upwards [hr,ae_restrict_of_ae
      (hl.comp p.chart.isometry.lipschitzWith).ae_differentiableAt] with x hx hf
    exact pull_bound hd he p v.val r x hx hf α hα
  · unfold μ
    rw [Measure.restrict_apply_univ,mul_assoc]

lemma mass_multiple (A : PolyhedralChain N m) (n : ℤ) :
    polyhedralMass (n • A) ≤ (n.natAbs : ℝ≥0∞) * polyhedralMass A := by
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun h => ?_
  have h' := mass_bound A α (r := 1) (by simpa only [comass_eq_norm] using h)
  rw [mul_one] at h'
  change ENNReal.ofReal ((n • A.val) α) ≤ _
  rw [smul_apply,zsmul_eq_mul]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact mul_le_mul_right ((ENNReal.ofReal_le_iff_le_toReal (mass_finite A).ne).mpr h') _

lemma control_nat (hd : 0 < δ) (he : gridWidthOK η)
    (P : Shift N δ → Pushes N) (S : Shift N δ → Fin N → Step N)
    (hs : ∀ v, IsSweep δ η v.val (P v) (S v)) (A : PolyhedralChain N k)
    (r : ℕ) (hr : r ≤ N) :
    Controlled (law N δ) (fun v => polyhedralMass (P v r k A))
      (minorConstant N * 2^N * polyhedralMass A) := by
  obtain ⟨ι,hι,p,n,_,hdj,hA⟩ := PolyhedralOperations.decompose A.property
  have h (i : ι) := (cell_control hd he (p i) r
    (fun v => P v r k (chainOf (p i)))
    (fun v => ((hs v).2.1 r hr k (chainOf (p i))).1)).mul (n i).natAbs
  have e : A = ∑ i, n i • chainOf (p i) := by
    apply Subtype.ext
    change A.val = (polyhedralIn univ (k : ℤ) (N := N)).subtype _
    rw [map_sum]
    exact hA
  refine (Controlled.sum h).mono (Eventually.of_forall fun v => ?_) ?_
  · rw [e, map_sum]
    refine (mass_sum _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_zsmul]
    exact mass_multiple _ _
  · unfold polyhedralMass
    rw [hA, PolyhedralOperations.mass p n hdj, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => le_of_eq (by ac_rfl)

theorem bounds_conditional : Spec.bounds := by
  apply bounds_of_control
  intro N
  refine ⟨minorConstant N * 2^N, by unfold minorConstant; finiteness, ?_⟩
  intro δ η hd he P S hs m A r hr
  cases m with
  | ofNat k => exact control_nat hd he P S hs A r hr
  | negSucc n =>
    have := polyhedral_outside (N := N) (m := Int.negSucc n) (Or.inl (by omega))
    have := law_prob N hd
    exact (Controlled.const 0).mono (Eventually.of_forall fun v => by
      rw [Subsingleton.elim (P v r _ A) 0, mass_zero]) bot_le

end A056.GridExpectations

theorem _root_.«A056».«GridExpectations».«avoid» : _root_.«A056».«GridExpectations».«Spec».«avoid» :=
  @_root_.«A056».«GridExpectations».«avoid_conditional»
theorem _root_.«A056».«GridExpectations».«bounds» : _root_.«A056».«GridExpectations».«Spec».«bounds» :=
  @_root_.«A056».«GridExpectations».«bounds_conditional»
theorem _root_.«A056».«GridExpectations».«minors» : _root_.«A056».«GridExpectations».«Spec».«minors» :=
  @_root_.«A056».«GridExpectations».«minors_conditional»
theorem _root_.«A056».«GridExpectations».«slope» : _root_.«A056».«GridExpectations».«Spec».«slope» :=
  @_root_.«A056».«GridExpectations».«slope_conditional»
