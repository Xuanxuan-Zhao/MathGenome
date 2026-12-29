import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.IntegerSlice
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalSlice
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.MinorContinuity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_TANGENTIAL_AREA
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace MeasureTheory Set Filter Topology
open scoped NNReal ENNReal ContDiff
namespace A056.IntegerSlice
open IntegerSliceSpec
variable {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}

open private restrictZero from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalSlice

theorem integer_of_formula (Hf : IntegerSliceSpec.formula) : IntegerSliceSpec.integer := by
  intro N U m K hm T h f hf hi
  rcases hi with hz | hp | ⟨M,θ,ξ,hc,he⟩
  · refine Eventually.of_forall fun t => Or.inl ?_
    have hb : currentBoundary T = 0 := by
      rw [hz]
      rfl
    unfold currentSlice
    rw [restrictZero T h.1 hz, restrictZero _ h.2 hb]
    exact sub_zero _
  · have := hp.1
    omega
  · obtain ⟨F,P,D,_,_,_,_,hl⟩ := Hf T h f hf M θ ξ hc he
    exact hl.mono fun t ht => ht.1

open private countable_selection from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TestApproximation
open private compactPre from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure
open private limitAction subEval polar from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothSlice

private lemma selectUniform {A X V : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [T2Space X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (j : A → C(X,V)) :
    ∃ s : Set A, s.Countable ∧ ∀ a ε, 0 < ε →
      ∃ b ∈ s, ∀ x, dist (j b x) (j a x) < ε := by
  obtain ⟨s,hs,ha⟩ := countable_selection j
  refine ⟨s,hs,fun a ε he => ?_⟩
  obtain ⟨b,hb,hd⟩ := ha a ε he
  exact ⟨b,hb,fun x => (ContinuousMap.dist_apply_le_dist x).trans_lt hd⟩

set_option maxHeartbeats 400000 in
/-- On a compact support, a single uniform approximation family detects
equality for any two currents of locally finite mass. -/
lemma determiningOn (U : Opens (E N)) (m : ℤ) (L : Set (E N))
    (hc : IsCompact L) (hu : L ⊆ U) :
    ∃ S : Set (TestForm U m), S.Countable ∧
      ∀ T R : Current U m, HasLocallyFiniteMass T → HasLocallyFiniteMass R →
      (∀ β ∈ S, T β = R β) → ∀ β : TestForm U m, tsupport β ⊆ L → T β = R β := by
  let A := {β : TestForm U m // tsupport β ⊆ L}
  let _ := isCompact_iff_compactSpace.mp hc
  let j : A → C(↥L, Covector N m) := fun a =>
    ⟨fun x => a.val x, a.val.continuous.comp continuous_subtype_val⟩
  obtain ⟨s,hs,ha⟩ := selectUniform j
  refine ⟨Subtype.val '' s,hs.image _,?_⟩
  intro T R hT hR he β hβ
  obtain ⟨u,_,hp,hl⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 by norm_num)
  choose b hb hd using fun n => ha ⟨β,hβ⟩ (u n) (hp n).1
  have ed (n : ℕ) (x : E N) (hx : x ∈ L) : dist ((b n).val x) (β x) < u n :=
    hd n ⟨x,hx⟩
  have lim (V : Current U m) (hv : HasLocallyFiniteMass V) :
      Tendsto (fun n => V (b n).val) atTop (𝓝 (V β)) := by
    refine limitAction V hv hc hu β (fun n => (b n).val) (fun n => (b n).property)
      (fun n x hx => (ed n x hx).trans (hp n).2) ?_
    intro x
    by_cases hx : x ∈ L
    · exact Metric.tendsto_nhds.mpr fun ε hε =>
        (hl.eventually (gt_mem_nhds hε)).mono fun n hn => (ed n x hx).trans hn
    · simp only [image_eq_zero_of_notMem_tsupport (fun h => hx (hβ h)),
        fun n => image_eq_zero_of_notMem_tsupport (fun h => hx ((b n).property h)),
        tendsto_const_nhds]
  exact tendsto_nhds_unique (lim T hT) ((lim R hR).congr'
    (Eventually.of_forall fun n => (he _ (mem_image_of_mem _ (hb n))).symm))

theorem simultaneous {T R : ℝ → Current U m}
    (hT : ∀ᵐ t, HasLocallyFiniteMass (T t)) (hR : ∀ᵐ t, HasLocallyFiniteMass (R t))
    (he : ∀ β : TestForm U m, ∀ᵐ t, T t β = R t β) :
    ∀ᵐ t, T t = R t := by
  have := U.isOpen.locallyCompactSpace
  let C := CompactExhaustion.choice ↥U
  choose S hs hd using fun n => determiningOn U m (Subtype.val '' C n)
    ((C.isCompact n).image continuous_subtype_val) (Subtype.coe_image_subset _ _)
  have ha : ∀ᵐ t, ∀ n, ∀ β ∈ S n, T t β = R t β :=
    ae_all_iff.mpr fun n => (ae_ball_iff (hs n)).mpr fun β _ => he β
  filter_upwards [ha,hT,hR] with t ht h1 h2
  apply ContinuousLinearMap.ext
  intro β
  obtain ⟨n,hn⟩ := C.exists_superset_of_isCompact
    (compactPre β.hasCompactSupport β.tsupport_subset)
  exact hd n _ _ h1 h2 (ht n) β fun x hx => ⟨⟨x,β.tsupport_subset hx⟩,hn hx,rfl⟩

lemma subBound (T : Current U m) (h : HasLocallyFiniteMass T) (α : TestForm U m) :
    ∃ C : ℝ, ∀ (f : U → ℝ) (hf : LipschitzWith K f) t, ‖subEval T h f hf α t‖ ≤ C := by
  obtain ⟨_,τ,_,ht⟩ := polar T h
  obtain ⟨_,hi,_,ha⟩ := ht α
  refine ⟨∫ x : U, ‖τ x (α x)‖ ∂currentMeasure T h,fun f hf t => ?_⟩
  rw [subEval,ha]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hi.norm (Eventually.of_forall fun _ => norm_nonneg _))

lemma sliceBound (T : Current U m) (h : IsLocallyNormal T) (β : TestForm U (m-1)) :
    ∃ C : ℝ, ∀ (f : U → ℝ) (hf : LipschitzWith K f) t,
      ‖currentSlice T h f hf t β‖ ≤ C := by
  obtain ⟨a,ha⟩ := subBound (K := K) T h.1 (boundaryD U m β)
  obtain ⟨b,hb⟩ := subBound (K := K) _ h.2 β
  exact ⟨a+b,fun f hf t => (norm_sub_le _ _).trans (add_le_add (ha f hf t) (hb f hf t))⟩

lemma sliceLocal (T : Current U m) (h : IsLocallyNormal T)
    (f : U → ℝ) (hf : LipschitzWith K f) (β : TestForm U (m-1)) :
    LocallyIntegrable (fun t => currentSlice T h f hf t β) volume := by
  obtain ⟨C,hC⟩ := sliceBound (K := K) T h β
  refine locallyIntegrable_iff.mpr fun L hL =>
    (integrableOn_const hL.measure_lt_top.ne (C := C)).mono'
      (SmoothSlice.evaluation T h f hf β).aestronglyMeasurable
      (Eventually.of_forall (hC f hf))

open private weakRestrict from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalSlice

theorem weightedLimit (T : Current U m) (h : IsLocallyNormal T)
    (f : U → ℝ) (hf : LipschitzWith K f) (g : ℕ → U → ℝ)
    (hg : ∀ n, LipschitzWith K (g n)) (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (β : TestForm U (m-1)) (η : ℝ → ℝ) (hi : Integrable η) :
    Tendsto (fun n => ∫ t, η t * currentSlice T h (g n) (hg n) t β)
      atTop (𝓝 (∫ t, η t * currentSlice T h f hf t β)) := by
  obtain ⟨C,hC⟩ := sliceBound (K := K) T h β
  refine tendsto_integral_of_dominated_convergence (fun t => ‖η t‖ * C)
    (fun n => hi.aestronglyMeasurable.mul
      (SmoothSlice.evaluation T h _ (hg n) β).aestronglyMeasurable)
    (hi.norm.mul_const C) ?_ ?_
  · intro n
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ (hg n) t) (norm_nonneg _)
  · filter_upwards [weakRestrict T h.1 f hf g hg hl,
      weakRestrict _ h.2 f hf g hg hl] with t ht hb
    exact tendsto_const_nhds.mul ((ht (boundaryD U m β)).sub (hb β))

theorem identify (hm : 1 ≤ m) (T : Current U m) (h : IsLocallyNormal T)
    (f : U → ℝ) (hf : LipschitzWith K f) (R : ℝ → Current U (m-1))
    (hr : ∀ᵐ t, HasLocallyFiniteMass (R t))
    (hi : ∀ β, LocallyIntegrable (fun t => R t β) volume)
    (he : ∀ β, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ t, η t * currentSlice T h f hf t β) = ∫ t, η t * R t β) :
    ∀ᵐ t, currentSlice T h f hf t = R t :=
  simultaneous ((NormalSlice.normal hm T h f hf).mono fun _ ht => ht.1.1) hr fun β =>
    ae_eq_of_integral_contDiff_smul_eq (sliceLocal T h f hf β) (hi β) (he β)

/-- Smooth pairing limit, with no regularity required of the carrier
beyond its definition. The remaining limit is on the carrier itself. -/
theorem carrierLimit (T : Current U m) (h : IsLocallyNormal T)
    (f : U → ℝ) (hf : LipschitzWith K f)
    {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N m}
    (hc : OrientedCarrier true U m M θ ξ) (he : T = orientedCurrent U m M θ ξ)
    (G : ℕ → E N → ℝ) (hd : ∀ n, ContDiffOn ℝ ∞ (G n) U)
    (hg : ∀ n, LipschitzWith K (fun x : U => G n x))
    (hl : ∀ x : U, Tendsto (fun n => G n x) atTop (𝓝 (f x)))
    (β : TestForm U (m-1)) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    Tendsto (fun n => ∫ x in M, θ x * (η (G n x) * ξ x (wedgeDifferential m (G n) β x))
      ∂H (exteriorArity N m)) atTop (𝓝 (∫ t, η t * currentSlice T h f hf t β)) := by
  apply (weightedLimit T h f hf _ hg hl β η
    (hη.continuous.integrable_of_hasCompactSupport hs)).congr'
  filter_upwards with n
  obtain ⟨_,α,ha,eq⟩ := SmoothSlice.identity hc.1 T h _ (hg n) (G n) (hd n)
    (fun _ => rfl) β η hη hs
  rw [eq,he,orientedCurrent_apply hc]
  simp_rw [ha,map_smul,smul_eq_mul]

open private Tests signed from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_COAREA

/-- Disintegration of a weighted measure passes to real test densities.
The signed coarea lemma applies to the Jacobian-weighted measure. -/
lemma disintegrate {μ : Measure (E N)} {ν : ℝ → Measure (E N)}
    (h : Tests μ volume ν) {u : E N → ℝ} (hu : Measurable u)
    (hf : ∀ᵐ t, ∀ᵐ x ∂ν t, u x = t) {a : E N → ℝ} (ha : Integrable a μ)
    {b : ℝ → ℝ} (hb : ∀ᵐ t, b t = ∫ x, a x ∂ν t) :
    Integrable b ∧ ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η →
      (∫ x, η (u x) * a x ∂μ) = ∫ t, η t * b t := by
  refine ⟨(signed h a ha).2.1.congr (EventuallyEq.symm hb),?_⟩
  intro η hd hs
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hd
  have hi : Integrable (fun x => η (u x) * a x) μ :=
    ha.bdd_mul (hd.measurable.comp hu).aestronglyMeasurable
      (Eventually.of_forall fun x => hC (u x))
  rw [(signed h _ hi).2.2]
  apply integral_congr_ae
  filter_upwards [hf,hb] with t ht et
  rw [et,← integral_const_mul]
  exact integral_congr_ae (ht.mono fun x hx => by simp only [hx])

/-- Reduction to a coarea disintegration, a geometric fiber representation
and the weak limit of the differential on the carrier. -/
theorem formula_of_limit (T : Current U m) (h : IsLocallyNormal T)
    (f : U → ℝ) (hf : LipschitzWith K f)
    {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N m}
    (hc : OrientedCarrier true U m M θ ξ) (he : T = orientedCurrent U m M θ ξ)
    (G : ℕ → E N → ℝ) (hd : ∀ n, ContDiffOn ℝ ∞ (G n) U)
    (hg : ∀ n, LipschitzWith K (fun x : U => G n x))
    (hl : ∀ x : U, Tendsto (fun n => G n x) atTop (𝓝 (f x)))
    (u : E N → ℝ) (hu : Measurable u) (D : E N → E N →L[ℝ] E 1)
    (μ : Measure (E N))
    (hμ : Tests μ volume fun t => (H (exteriorArity N (m-1))).restrict (M ∩ {x | u x = t}))
    (hr : ∀ᵐ t, ∃ R : Current U (m-1), HasLocallyFiniteMass R ∧
      level (m := m) R (M ∩ {x | u x = t}) θ ξ D)
    (ha : ∀ β : TestForm U (m-1), Integrable (fun x => θ x * orientation m D ξ x (β x)) μ)
    (hw : ∀ (β : TestForm U (m-1)) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      Tendsto (fun n => ∫ x in M, θ x * (η (G n x) * ξ x (wedgeDifferential m (G n) β x))
        ∂H (exteriorArity N m)) atTop
        (𝓝 (∫ x, η (u x) * (θ x * orientation m D ξ x (β x)) ∂μ))) :
    ∀ᵐ t, level (m := m) (currentSlice T h f hf t) (M ∩ {x | u x = t}) θ ξ D := by
  classical
  let R : ℝ → Current U (m-1) := fun t => Classical.epsilon fun Q =>
    HasLocallyFiniteMass Q ∧ level (m := m) Q (M ∩ {x | u x = t}) θ ξ D
  have hR : ∀ᵐ t, HasLocallyFiniteMass (R t) ∧
      level (m := m) (R t) (M ∩ {x | u x = t}) θ ξ D :=
    hr.mono fun _ ht => Classical.epsilon_spec ht
  have hfib : ∀ᵐ t, ∀ᵐ x ∂(H (exteriorArity N (m-1))).restrict (M ∩ {x | u x = t}),
      u x = t := hR.mono fun t ht => (ae_restrict_mem₀ ht.2.2.1).mono fun _ hx => hx.2
  have dis (β : TestForm U (m-1)) := disintegrate hμ hu hfib (ha β)
    (b := fun t => R t β) (hR.mono fun _ ht => (ht.2.2.2.2.2.2.2 β).2)
  have eq := identify hc.1 T h f hf R (hR.mono fun _ ht => ht.1)
    (fun β => (dis β).1.locallyIntegrable) fun β η hη hs =>
      (tendsto_nhds_unique (carrierLimit T h f hf hc he G hd hg hl β η hη hs)
        (hw β η hη hs)).trans ((dis β).2 η hη.continuous hs)
  filter_upwards [hR,eq] with t ht et
  rw [et]
  exact ht.2

open private stages from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalSlice

section Fibers
variable {μ : Measure (E N)} {ν : ℝ → Measure (E N)}

lemma fiberAE (h : Tests μ volume ν) {p : E N → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ t, ∀ᵐ x ∂ν t, p x := by
  let S := {x | ¬ p x}
  obtain ⟨hm,he⟩ := h _ (measurableSet_toMeasurable μ S)
  rw [measure_toMeasurable,show μ S = 0 from ae_iff.mp hp] at he
  filter_upwards [(lintegral_eq_zero_iff' hm).mp he.symm] with t ht
  exact ae_iff.mpr (measure_mono_null (subset_toMeasurable μ S) ht)

lemma noncritical {D : E N → E N →L[ℝ] E 1} (hd : Measurable D)
    (h : Tests (μ.withDensity fun x => ENNReal.ofReal ‖scalar (D x)‖) volume ν) :
    ∀ᵐ t, ∀ᵐ x ∂ν t, D x ≠ 0 := by
  apply fiberAE h
  have hm : Measurable (fun x => ENNReal.ofReal ‖scalar (D x)‖) :=
    (show Continuous (fun A : E N →L[ℝ] E 1 => scalar A) from
      continuous_const.clm_comp continuous_id).norm.measurable.ennreal_ofReal.comp hd
  rw [ae_withDensity_iff hm]
  filter_upwards with x hx ex
  exact hx (by simp [ex,scalar])

lemma fiberLocal (h : Tests μ volume ν) {θ : E N → ℝ}
    (hi : LocallyIntegrableOn θ U μ) :
    ∀ᵐ t, LocallyIntegrableOn θ U (ν t) := by
  obtain ⟨V,_,hc,hv⟩ := stages U
  have each (n : ℕ) : ∀ᵐ t, IntegrableOn θ (closure (V n : Set (E N))) (ν t) := by
    have hn := hi.integrableOn_compact_subset (hc n).2 (hc n).1
    have hm := (hc n).1.measurableSet
    exact (signed h _ ((integrable_indicator_iff hm).mpr hn)).1.mono fun _ ht =>
      (integrable_indicator_iff hm).mp ht
  filter_upwards [ae_all_iff.mpr each] with t ht
  refine (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr fun L hu hL => ?_
  obtain ⟨n,hn⟩ := hv L hL hu
  exact (ht n).mono_set (hn.trans subset_closure)

lemma fiberMeasurable {V : Type} [TopologicalSpace V] (h : Tests μ volume ν)
    {ζ : E N → V} (hm : AEStronglyMeasurable ζ μ) :
    ∀ᵐ t, AEStronglyMeasurable ζ (ν t) := by
  filter_upwards [fiberAE h hm.ae_eq_mk] with t ht
  exact hm.stronglyMeasurable_mk.aestronglyMeasurable.congr (EventuallyEq.symm ht)

end Fibers

/-- At degree zero the sign is the value on the constant one form. -/
private lemma signZero (ξ : ExteriorVector N 0) (h : IsUnitSimple (m := 0) ξ) :
    |ξ (scalarCovector N 1)| = 1 ∧
    ∀ a : Covector N 0, ξ a = ξ (scalarCovector N 1) * a (fun _ => 0) := by
  obtain ⟨v,s,_,hs,he⟩ := unit_frame (k := 0) h
  rw [he]
  change |s * 1| = 1 ∧ ∀ a : Covector N 0, s * a v = s * 1 * a (fun _ => 0)
  rw [mul_one]
  exact ⟨hs,fun a => by rw [Subsingleton.elim v (fun _ => 0)]; rfl⟩

set_option maxHeartbeats 600000 in
lemma pointFormula {R : Set (E N)} {θ : E N → ℝ} {ζ : E N → ExteriorVector N 0}
    (Q : Current U 0) (hr : R ⊆ U) (hm : NullMeasurableSet R (H 0))
    (hi : LocallyIntegrableOn θ U ((H 0).restrict R))
    (hu : ∀ᵐ x ∂(H 0).restrict R, (∃ n : ℕ, 0 < n ∧ θ x = n) ∧
      IsUnitSimple (m := 0) (ζ x))
    (he : ∀ β : TestForm U 0, Integrable (fun x => θ x * ζ x (β x)) ((H 0).restrict R) ∧
      Q β = ∫ x in R, θ x * ζ x (β x) ∂H 0) :
    IsPointSum true Q := by
  classical
  rw [H_zero] at hm hi hu he
  have ha := Measure.ae_count_iff.mp ((ae_restrict_iff'₀ hm).mp hu)
  have hone : LocallyIntegrableOn (fun _ => (1:ℝ)) U (Measure.count.restrict R) := by
    apply hi.mono aestronglyMeasurable_const
    filter_upwards [hu] with x hx
    obtain ⟨n,hn,hen⟩ := hx.1
    rw [hen,norm_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast hn
  have hfin (L : Set (E N)) (hc : IsCompact L) (hl : L ⊆ U) : (L ∩ R).Finite := by
    have hh := hone.integrableOn_compact_subset hl hc
    rw [integrableOn_const_iff,Measure.restrict_apply hc.measurableSet,
      Measure.count_apply_lt_top] at hh
    exact hh.resolve_left (by simp)
  obtain ⟨V,_,hc,hv⟩ := stages U
  have hr' : R.Countable := by
    apply (countable_iUnion fun n => (hfin _ (hc n).1 (hc n).2).countable).mono
    intro x hx
    obtain ⟨n,hn⟩ := hv {x} isCompact_singleton (singleton_subset_iff.mpr (hr hx))
    exact mem_iUnion.mpr ⟨n,subset_closure (hn (mem_singleton _)),hx⟩
  let w := R.indicator (fun x => θ x * ζ x (scalarCovector N 1))
  have hw : Function.support w ⊆ R := support_indicator_subset
  refine ⟨rfl,w,hw.trans hr,hr'.mono hw,?_,?_⟩
  · refine And.intro ?_ (fun L hL hl =>
      (hfin L hL hl).subset (inter_subset_inter_right _ hw))
    intro x
    by_cases hx : x ∈ R
    · obtain ⟨n,_,hn⟩ := (ha x hx).1
      rw [show w x = _ from indicator_of_mem hx _,hn]
      rcases eq_or_eq_neg_of_abs_eq (by simpa using (signZero _ (ha x hx).2).1 :
          |ζ x (scalarCovector N 1)| = |(1:ℝ)|) with hs | hs
      · exact ⟨n,by simp [hs]⟩
      · exact ⟨-(n:ℤ),by simp [hs]⟩
    · exact ⟨0,by simp [w,hx]⟩
  intro β
  let a := fun x => w x * β x (fun _ => 0)
  have hs : Function.support a ⊆ tsupport β ∩ R := by
    intro x hx
    constructor
    · by_contra h
      exact hx (by simp [a,image_eq_zero_of_notMem_tsupport h])
    · by_contra h
      exact hx (by simp [a,w,h])
  have hs' := (hfin _ β.hasCompactSupport β.tsupport_subset).subset hs
  have hsum := (show Summable a from summable_of_hasFiniteSupport hs').hasSum
  suffices e : Q β = ∑' x, a x by rw [e]; exact hsum
  rw [(he β).2,setIntegral_countable _ hr' (he β).1,
    ← tsum_subtype_eq_of_support_subset (hs.trans inter_subset_right)]
  apply tsum_congr
  intro x
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,a,w,
    indicator_of_mem x.property,(signZero _ (ha x x.property).2).2 (β x),mul_assoc]

open private scalar_bound from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedData
private abbrev normInst (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance {N : ℕ} {m : ℤ} : ContinuousENorm (ExteriorVector N m) :=
  normInst (ExteriorVector N m)

lemma pairingIntegrable {μ : Measure (E N)} {θ : E N → ℝ}
    {ζ : E N → ExteriorVector N m}
    (hi : LocallyIntegrableOn θ U μ) (hz : AEStronglyMeasurable ζ μ)
    (hn : ∀ᵐ x ∂μ, ‖ζ x‖ = 1) (β : TestForm U m) :
    Integrable (fun x => θ x * ζ x (β x)) μ := by
  have hc : Continuous (fun p : ExteriorVector N m × Covector N m => p.1 p.2) := by fun_prop
  have hs : Function.support (fun x => θ x * ζ x (β x)) ⊆ tsupport β := by
    intro x hx
    by_contra h
    exact hx (by simp [image_eq_zero_of_notMem_tsupport h])
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  obtain ⟨C,hC⟩ := β.hasCompactSupport.exists_bound_of_continuous β.continuous
  have hi' : Integrable θ (μ.restrict (tsupport β)) :=
    hi.integrableOn_compact_subset β.tsupport_subset β.hasCompactSupport
  refine (hi'.norm.mul_const C).mono'
    (hi'.aestronglyMeasurable.mul
      (hc.comp_aestronglyMeasurable (hz.restrict.prodMk β.continuous.aestronglyMeasurable))) ?_
  filter_upwards [ae_restrict_of_ae hn] with x hx
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((ζ x).le_opNorm _).trans (by rw [hx,one_mul]; exact hC x)

set_option maxHeartbeats 700000 in
lemma densityMass {R : Set (E N)} {θ : E N → ℝ} {ζ : E N → ExteriorVector N m}
    (hr : R ⊆ U) (hm : NullMeasurableSet R (H (exteriorArity N m)))
    (hi : LocallyIntegrableOn θ U ((H (exteriorArity N m)).restrict R))
    (hz : AEStronglyMeasurable ζ ((H (exteriorArity N m)).restrict R))
    (hu : ∀ᵐ x ∂(H (exteriorArity N m)).restrict R, 0 ≤ θ x ∧ IsUnitSimple (m := m) (ζ x)) :
    HasLocallyFiniteMass (orientedCurrent U m R θ ζ) ∧
    ∀ β : TestForm U m,
      Integrable (fun x => θ x * ζ x (β x)) ((H (exteriorArity N m)).restrict R) ∧
      orientedCurrent U m R θ ζ β = ∫ x in R, θ x * ζ x (β x) ∂H (exteriorArity N m) := by
  let μ := (H (exteriorArity N m)).restrict R
  have hn : ∀ᵐ x ∂μ, ‖ζ x‖ = 1 := hu.mono fun x hx =>
    (massNorm_eq_norm (m := m) (ζ x)).symm.trans (unit_mass (m := m) hx.2)
  have ht : AEStronglyMeasurable θ μ := by
    have h := hi.aestronglyMeasurable
    rw [Measure.restrict_restrict U.isOpen.measurableSet,inter_eq_self_of_subset_right hr] at h
    exact h
  have hv : LocallyIntegrableOn (fun x => θ x • ζ x) U μ := by
    refine hi.mono (g := fun x => θ x • ζ x) (ht.smul (g := ζ) hz) ?_
    filter_upwards [hn] with x hx
    change ‖θ x • ζ x‖ ≤ _
    exact scalar_bound (F := ExteriorVector N m) (v := ζ x) (θ x) hx
  have eq (β : TestForm U m) : orientedCurrent U m R θ ζ β =
      ∫ x, θ x * ζ x (β x) ∂μ := by
    rw [orientedCurrent,TestFunction.integralAgainstBilinCLM_eq_integral hv]
    rfl
  refine ⟨?_,fun β => ⟨pairingIntegrable hi hz hn β,eq β⟩⟩
  let w := fun x => ENNReal.ofReal (θ x)
  have hw : AEMeasurable w μ := ht.aemeasurable.ennreal_ofReal
  apply Exists.choose (OrientedSuperposition.mass_of_polar (orientedCurrent U m R θ ζ)
    (μ.withDensity w) ?_ ?_ ζ (hz.mono_ac (withDensity_absolutelyContinuous _ _)) ?_ ?_)
  · exact (ae_withDensity_iff' hw).mpr ((ae_restrict_mem₀ hm).mono fun _ hx _ => hr hx)
  · intro L hL hl
    rw [withDensity_apply _ hL.measurableSet]
    refine lt_of_le_of_lt (lintegral_mono ?_) (hi.integrableOn_compact_subset hl hL).hasFiniteIntegral
    intro x
    change w x ≤ ‖θ x‖ₑ
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · exact (ae_withDensity_iff' hw).mpr (hn.mono fun _ hx _ => hx)
  · intro β
    rw [eq,integral_withDensity_eq_integral_toReal_smul₀ hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    simp [w,ENNReal.toReal_ofReal hx.1]


set_option maxHeartbeats 700000 in
lemma buildLevel (hm : 1 ≤ m) {R : Set (E N)} {θ : E N → ℝ}
    {ξ : E N → ExteriorVector N m} {D : E N → E N →L[ℝ] E 1}
    (hr : R ⊆ U) (hb : NullMeasurableSet R (H (exteriorArity N (m-1))))
    (hc : CountablyRectifiable (exteriorArity N (m-1)) R)
    (hi : LocallyIntegrableOn θ U ((H (exteriorArity N (m-1))).restrict R))
    (hz : AEStronglyMeasurable (orientation m D ξ) ((H (exteriorArity N (m-1))).restrict R))
    (hu : ∀ᵐ x ∂(H (exteriorArity N (m-1))).restrict R, D x ≠ 0 ∧
      (∃ n : ℕ, 0 < n ∧ θ x = n) ∧ IsUnitSimple (m := m-1) (orientation m D ξ x))
    (hp : 1 < m → OrientedCarrier true U (m-1) R θ (orientation m D ξ)) :
    ∃ Q : Current U (m-1), HasLocallyFiniteMass Q ∧ level (m := m) Q R θ ξ D := by
  obtain ⟨hmass,he⟩ := densityMass (m := m-1) hr hb hi hz (hu.mono fun x hx =>
    ⟨by obtain ⟨n,_,hn⟩ := hx.2.1; rw [hn]; positivity,hx.2.2⟩)
  refine ⟨_,hmass,?_,hb,hc,hi,hu,hp,he⟩
  rcases hm.eq_or_lt with h|h
  · subst m
    have hb0 : NullMeasurableSet R (H 0) := by simpa [exteriorArity] using hb
    have hi0 : LocallyIntegrableOn θ U ((H 0).restrict R) := by simpa [exteriorArity] using hi
    exact Or.inr (Or.inl (pointFormula (ζ := orientation 1 D ξ) _ hr hb0 hi0
      (by simpa only [show (exteriorArity N (1-1) : ℝ) = 0 by simp [exteriorArity]] using
        (hu.mono fun _ hx => hx.2)) (by intro β; simpa only [show (exteriorArity N (1-1) : ℝ) = 0 by simp [exteriorArity]] using he β)))
  · exact Or.inr (Or.inr ⟨R,θ,orientation m D ξ,hp h,rfl⟩)


open private rectSubset from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_TANGENT_COMPATIBILITY
open TangentialArea SurfaceCoareaChart

section Local
variable {k : ℕ} {M : Set (E N)} {F : E N → E 1}

/-- Local data retain uniqueness on the patches, so the chosen plane can
be compared to the plane in the original orientation. -/
def Patch (k : ℕ) (S : Set (E N)) (F : E N → E 1) (P : E N → G N k)
    (D : E N → E N →L[ℝ] E 1) : Prop :=
  Measurable P ∧ Measurable D ∧ SurfaceAreaSpec.onCharts S F P D ∧
  (∀ᵐ x ∂(H k).restrict S, HasApproxTangent S x (P x) ∧
    (∀ Q, HasApproxTangent S x Q → Q = P x) ∧ (D x).comp (P x).val = D x) ∧
  Tests (((H k).restrict S).withDensity (J P D)) (euclideanVolume 1)
    (fun y => (H (↑(k-1) : ℝ)).restrict (fiber S F y)) ∧
  ∀ᵐ y ∂euclideanVolume 1, NullMeasurableSet (fiber S F y) (H (↑(k-1) : ℝ)) ∧
    CountablyRectifiable (k-1) (fiber S F y) ∧
    ∀ᵐ x ∂(H (↑(k-1) : ℝ)).restrict (fiber S F y), KernelTangent (k-1) (fiber S F y) P D x

lemma patchExists (hk : 1 ≤ k) (hn : k ≤ N) (hm : NullMeasurableSet M (H k))
    (hr : CountablyRectifiable k M) (hf : LipschitzWith K F)
    (hfin : H k M < ⊤) : ∃ P D, Patch k M F P D := by
  have : IsFiniteMeasure ((H k).restrict M) := isFiniteMeasure_restrict.mpr hfin.ne
  obtain ⟨P,D,hp,hd,ha,hc,_,hs⟩ := tangentialArea hk hn hm hr inferInstance isOpen_univ
    (subset_univ _) (localLip hf)
  obtain ⟨hw,ht⟩ := hs le_rfl hk
  refine ⟨P,D,hp,hd,hc,ha.mono (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩),?_,ht⟩
  intro s h
  obtain ⟨hg,he⟩ := hw (g := s.indicator (fun _ => 1)) (measurable_const.indicator h).aemeasurable
  have eq : sliceLIntegral (↑(k-1) : ℝ) M F (s.indicator (fun _ => 1)) =
      fun y => (H (↑(k-1) : ℝ)).restrict (fiber M F y) s := by
    funext y
    simp [sliceLIntegral,lintegral_indicator h]
  rw [eq] at hg he
  refine ⟨hg,?_⟩
  rw [withDensity_apply _ h,← lintegral_indicator h,← he]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s <;> simp [hx,J]

lemma fields (V : ℕ → Opens (E N)) (hc : M ⊆ ⋃ i, (V i : Set (E N)))
    (hm : NullMeasurableSet M (H k))
    (P : ℕ → E N → G N k) (D : ℕ → E N → E N →L[ℝ] E 1)
    (hp : ∀ i, Patch k (M ∩ V i) F (P i) (D i)) :
    ∃ T B, Measurable T ∧ Measurable B ∧ SurfaceAreaSpec.onCharts M F T B ∧
      (∀ᵐ x ∂(H k).restrict M, HasApproxTangent M x (T x) ∧
        (∀ Q, HasApproxTangent M x Q → Q = T x) ∧ (B x).comp (T x).val = B x) ∧
      ∀ i, ∀ x ∈ disjointed (fun i => (V i : Set (E N))) i, T x = P i x ∧ B x = D i x := by
  let W := disjointed fun i => (V i : Set (E N))
  have hw : ∀ i, MeasurableSet (W i) :=
    MeasurableSet.disjointed fun i => (V i).isOpen.measurableSet
  have cut {Y : Type} [MeasurableSpace Y] (g : ℕ → E N → Y) (hg : ∀ i, Measurable (g i)) :
      ∃ G, Measurable G ∧ ∀ i, ∀ x ∈ W i, G x = g i x :=
    exists_measurable_piecewise W hw g hg fun i j hij x hx =>
      False.elim (disjoint_left.mp (disjoint_disjointed _ hij) hx.1 hx.2)
  obtain ⟨T,ht,et⟩ := cut P fun i => (hp i).1
  obtain ⟨B,hb,eb⟩ := cut D fun i => (hp i).2.1
  have cover : M ⊆ ⋃ i, W i := by unfold W; rwa [iUnion_disjointed]
  have sub (i) : W i ⊆ V i := disjointed_le _ i
  refine ⟨T,B,ht,hb,?_,?_,fun i x hx => ⟨et i x hx,eb i x hx⟩⟩
  · intro A p L C hmap hL hC
    let A' := fun i => A ∩ p ⁻¹' (V i : Set (E N))
    have hh (i) := (hp i).2.2.1 (A := A' i) (p := p) (M := C)
      (fun _ hx => ⟨hmap hx.1,hx.2⟩) (hL.mono inter_subset_left)
      (fun x hx y hy => hC x hx.1 y hy.1)
    filter_upwards [ae_all_iff.mpr hh] with a ha ha'
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (hmap ha'))
    have hn := (hL.continuousOn a ha').preimage_mem_nhdsWithin
      ((V i).isOpen.mem_nhds (sub i hi))
    obtain ⟨h1,h2,h3⟩ := ha i ⟨ha',sub i hi⟩
    refine ⟨(differentiableWithinAt_inter' hn).mp h1,
      (differentiableWithinAt_inter' hn).mp h2,?_⟩
    rw [et i _ hi,eb i _ hi]
    exact fun b c h1 h2 => h3 b c (h1.mono inter_subset_left) (h2.mono inter_subset_left)
  · have aux (i) := (ae_restrict_iff'₀
      (hm.inter (V i).isOpen.measurableSet.nullMeasurableSet)).mp (hp i).2.2.2.1
    apply (ae_restrict_iff'₀ hm).mpr
    filter_upwards [ae_all_iff.mpr aux] with x hx h
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover h)
    obtain ⟨ha,hu,he⟩ := hx i ⟨h,sub i hi⟩
    have hn := (V i).isOpen.mem_nhds (sub i hi)
    rw [et i _ hi,eb i _ hi]
    exact ⟨(LevelProof.local_iff hn _).mp ha,
      fun Q hQ => hu Q ((LevelProof.local_iff hn _).mpr hQ),he⟩

private lemma piecesSum (V : ℕ → Opens (E N)) {S : Set (E N)}
    (hc : S ⊆ ⋃ i, (V i : Set (E N))) (μ : Measure (E N))
    (g : E N → ℝ≥0∞) (s : Set (E N)) (hs : MeasurableSet s) :
    ((μ.restrict S).withDensity g) s =
      ∑' i, ((μ.restrict (S ∩ V i)).withDensity g)
        (s ∩ disjointed (fun i => (V i : Set (E N))) i) := by
  let W := disjointed fun i => (V i : Set (E N))
  have hw : ∀ i, MeasurableSet (W i) :=
    MeasurableSet.disjointed fun i => (V i).isOpen.measurableSet
  have he : ((μ.restrict S).withDensity g).restrict (⋃ i, W i) =
      (μ.restrict S).withDensity g := by
    rw [restrict_withDensity (MeasurableSet.iUnion hw),
      Measure.restrict_restrict (MeasurableSet.iUnion hw),inter_eq_self_of_subset_right]
    unfold W
    rwa [iUnion_disjointed]
  rw [← he, Measure.restrict_iUnion_apply (disjoint_disjointed _) hw hs]
  apply tsum_congr
  intro i
  rw [← Measure.restrict_apply hs,restrict_withDensity (hw i),restrict_withDensity (hw i),
    Measure.restrict_restrict (hw i),Measure.restrict_restrict (hw i)]
  have sub : W i ⊆ V i := disjointed_le _ _
  rw [← inter_assoc,inter_eq_self_of_subset_left (inter_subset_left.trans sub)]

lemma glueTests (V : ℕ → Opens (E N)) (hc : M ⊆ ⋃ i, (V i : Set (E N)))
    (P : ℕ → E N → G N k) (D : ℕ → E N → E N →L[ℝ] E 1)
    (hp : ∀ i, Patch k (M ∩ V i) F (P i) (D i))
    {T : E N → G N k} {B : E N → E N →L[ℝ] E 1}
    (he : ∀ i, ∀ x ∈ disjointed (fun i => (V i : Set (E N))) i,
      T x = P i x ∧ B x = D i x) :
    Tests (((H k).restrict M).withDensity (J T B)) (euclideanVolume 1)
      (fun y => (H (↑(k-1) : ℝ)).restrict (fiber M F y)) := by
  intro s hs
  let W := disjointed fun i => (V i : Set (E N))
  have hw : ∀ i, MeasurableSet (W i) :=
    MeasurableSet.disjointed fun i => (V i).isOpen.measurableSet
  let b := fun i y => (H (↑(k-1) : ℝ)).restrict (fiber (M ∩ V i) F y) (s ∩ W i)
  have hb (i) := (hp i).2.2.2.2.1 _ (hs.inter (hw i))
  have hm : ∀ i, AEMeasurable (b i) (euclideanVolume 1) := fun i => (hb i).1
  have eq : (fun y => (H (↑(k-1) : ℝ)).restrict (fiber M F y) s) =
      fun y => ∑' i, b i y := by
    funext y
    have e := piecesSum V (S := fiber M F y) (fun _ hx => hc hx.1)
      (H (↑(k-1) : ℝ)) 1 s hs
    simp only [withDensity_one] at e
    rw [e]
    apply tsum_congr
    intro i
    have h : fiber M F y ∩ V i = fiber (M ∩ V i) F y :=
      Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    rw [h]
  rw [eq]
  refine ⟨AEMeasurable.tsum hm,?_⟩
  rw [lintegral_tsum hm,piecesSum V hc _ _ s hs]
  apply tsum_congr
  intro i
  rw [← (hb i).2,withDensity_apply _ (hs.inter (hw i)),withDensity_apply _ (hs.inter (hw i))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hs.inter (hw i))] with x hx
  exact congrArg₂ (fun (p : G N k) (d : E N →L[ℝ] E 1) =>
    ENNReal.ofReal (rowJacobian (d.comp (planeSubspace p).subtypeL)))
    (he i x hx.2).1 (he i x hx.2).2

lemma glueGeometry (V : ℕ → Opens (E N)) (hc : M ⊆ ⋃ i, (V i : Set (E N)))
    (P : ℕ → E N → G N k) (D : ℕ → E N → E N →L[ℝ] E 1)
    (hp : ∀ i, Patch k (M ∩ V i) F (P i) (D i))
    {T : E N → G N k} {B : E N → E N →L[ℝ] E 1}
    (he : ∀ i, ∀ x ∈ disjointed (fun i => (V i : Set (E N))) i,
      T x = P i x ∧ B x = D i x) :
    ∀ᵐ y ∂euclideanVolume 1, NullMeasurableSet (fiber M F y) (H (↑(k-1) : ℝ)) ∧
      CountablyRectifiable (k-1) (fiber M F y) ∧
      ∀ᵐ x ∂(H (↑(k-1) : ℝ)).restrict (fiber M F y), KernelTangent (k-1) (fiber M F y) T B x := by
  filter_upwards [ae_all_iff.mpr fun i => (hp i).2.2.2.2.2] with y hy
  let R := fun i => fiber (M ∩ V i) F y
  have eq : (⋃ i, R i) = fiber M F y := by
    refine Set.Subset.antisymm (iUnion_subset fun i x hx => ⟨hx.1.1,hx.2⟩) ?_
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx.1)
    exact mem_iUnion.mpr ⟨i,⟨hx.1,hi⟩,hx.2⟩
  have hm : NullMeasurableSet (fiber M F y) (H (↑(k-1) : ℝ)) := by
    rw [← eq]
    exact NullMeasurableSet.iUnion fun i => (hy i).1
  refine ⟨hm,rectCover (fun i => (hy i).2.1) (EventuallyEq.of_eq eq),?_⟩
  apply (ae_restrict_iff'₀ hm).mpr
  filter_upwards [ae_all_iff.mpr fun i => (ae_restrict_iff'₀ (hy i).1).mp (hy i).2.2]
    with x hx h
  have hh := hc h.1
  rw [← iUnion_disjointed] at hh
  obtain ⟨i,hi⟩ := mem_iUnion.mp hh
  have hv : x ∈ V i := disjointed_le (fun j => (V j : Set (E N))) i hi
  obtain ⟨Q,hq,eh⟩ := hx i ⟨⟨h.1,hv⟩,h.2⟩
  have e : fiber (M ∩ V i) F y = fiber M F y ∩ V i :=
    Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [e] at hq
  refine ⟨Q,(LevelProof.local_iff ((V i).isOpen.mem_nhds hv) _).mp hq,?_⟩
  rw [(he i x hi).1,(he i x hi).2,eh]


/-- The Euclidean coarea theorem assumes ambient local finiteness. The
integer multiplicity only gives this inside U, hence use open patches. -/
theorem relativeCoarea (hk : 1 ≤ k) (hn : k ≤ N) (hm : NullMeasurableSet M (H k))
    (hr : CountablyRectifiable k M) (hf : LipschitzWith K F)
    (hs : M ⊆ U) {θ : E N → ℝ} (hi : LocallyIntegrableOn θ U ((H k).restrict M))
    (hu : ∀ᵐ x ∂(H k).restrict M, ∃ n : ℕ, 0 < n ∧ θ x = n) :
    ∃ T B, Patch k M F T B := by
  obtain ⟨V,_,hv,he⟩ := stages U
  have hc : M ⊆ ⋃ i, (V i : Set (E N)) := by
    intro x hx
    obtain ⟨n,h⟩ := he {x} isCompact_singleton (singleton_subset_iff.mpr (hs hx))
    exact mem_iUnion.mpr ⟨n,h (mem_singleton _)⟩
  have h1 : LocallyIntegrableOn (fun _ => (1:ℝ)) U ((H k).restrict M) := by
    refine hi.mono aestronglyMeasurable_const ?_
    filter_upwards [hu] with x hx
    obtain ⟨n,hp,eq⟩ := hx
    rw [eq,norm_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast hp
  have fin (i) : H k (M ∩ V i) < ⊤ := by
    have ht := (h1.integrableOn_compact_subset (hv i).2 (hv i).1).mono_set subset_closure
    rw [inter_comm,← Measure.restrict_apply (V i).isOpen.measurableSet]
    simpa using (integrableOn_const_iff (C := (1:ℝ)) (by simp)).mp ht
  choose P D hp using fun i => patchExists hk hn
    (hm.inter (V i).isOpen.measurableSet.nullMeasurableSet) (rectSubset inter_subset_left hr) hf (fin i)
  obtain ⟨T,B,ht,hb,ha,hd,eq⟩ := fields V hc hm P D hp
  exact ⟨T,B,ht,hb,ha,hd,glueTests V hc P D hp eq,glueGeometry V hc P D hp eq⟩


def line : ℝ ≃ₗᵢ[ℝ] E 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

@[simp] lemma line_eval (t : ℝ) (i : Fin 1) : line t i = t :=
  OrthonormalBasis.singleton_repr t i

lemma levelEq (t : ℝ) : fiber M F (line t) = M ∩ {x | F x 0 = t} := by
  ext x
  change (x ∈ M ∧ F x = line t) ↔ (x ∈ M ∧ F x 0 = t)
  refine and_congr_right fun _ => ⟨fun e => by rw [e,line_eval],fun e => ?_⟩
  ext i
  rw [line_eval,Subsingleton.elim i 0,e]

lemma realCoarea {T : E N → G N k} {B : E N → E N →L[ℝ] E 1}
    (h : Patch k M F T B) :
    Tests (((H k).restrict M).withDensity (J T B)) volume
      (fun t : ℝ => (H (↑(k-1) : ℝ)).restrict (M ∩ {x | F x 0 = t})) ∧
    ∀ᵐ t : ℝ, let R := M ∩ {x | F x 0 = t}
              NullMeasurableSet R (H (↑(k-1) : ℝ)) ∧ CountablyRectifiable (k-1) R ∧
              ∀ᵐ x ∂(H (↑(k-1) : ℝ)).restrict R, KernelTangent (k-1) R T B x := by
  have mp : MeasurePreserving line volume (euclideanVolume 1) := line.measurePreserving
  simp only [← levelEq]
  constructor
  · intro s hs
    obtain ⟨hm,he⟩ := h.2.2.2.2.1 s hs
    exact ⟨hm.comp_quasiMeasurePreserving mp.quasiMeasurePreserving,
      he.trans (mp.lintegral_comp_emb line.toHomeomorph.measurableEmbedding _).symm⟩
  · exact mp.quasiMeasurePreserving.ae h.2.2.2.2.2


lemma rowLine {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →L[ℝ] E 1) : rowJacobian A = ‖A‖ := by
  have h1 : Module.finrank ℝ (E 1) = 1 := by simp [E]
  let B := A.comp (ContinuousLinearMap.adjoint A)
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h1 B.toLinearMap
  have he : B = c • ContinuousLinearMap.id ℝ (E 1) :=
    ContinuousLinearMap.ext fun x => DFunLike.congr_fun hc x
  have hn := ContinuousLinearMap.norm_adjoint_comp_self (ContinuousLinearMap.adjoint A)
  rw [ContinuousLinearMap.adjoint_adjoint,LinearIsometryEquiv.norm_map] at hn
  have hp := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left
    (ContinuousLinearMap.adjoint A) (line 1)
  rw [ContinuousLinearMap.adjoint_adjoint] at hp
  change _ = RCLike.re (inner ℝ (B (line 1)) (line 1)) at hp
  rw [he] at hp
  simp [real_inner_smul_left] at hp
  have hpos : 0 ≤ c := hp ▸ sq_nonneg _
  change ‖B‖ = ‖A‖ * ‖A‖ at hn
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hpos,ContinuousLinearMap.norm_id,
    mul_one] at hn
  unfold rowJacobian
  rw [ContinuousLinearMap.adjoint_toLinearMap]
  change Real.sqrt (LinearMap.det B.toLinearMap) = _
  rw [hc,LinearMap.det_smul,h1,pow_one,LinearMap.det_id,mul_one,hn,
    Real.sqrt_mul_self (norm_nonneg _)]

lemma normScalar (A : E N →L[ℝ] E 1) : ‖scalar A‖ = ‖A‖ := by
  have eq (x : E N) : ‖scalar A x‖ = ‖A x‖ := by
    rw [← line.norm_map (scalar A x)]
    congr 1
    ext i
    rw [line_eval,Subsingleton.elim i 0]
    rfl
  exact le_antisymm ((scalar A).opNorm_le_bound (norm_nonneg _) fun x =>
    (eq x).trans_le (A.le_opNorm x)) (A.opNorm_le_bound (norm_nonneg _) fun x =>
    (eq x).symm.trans_le ((scalar A).le_opNorm x))

lemma normRestrict {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : G N k) (A : E N →L[ℝ] V) (h : A.comp P.val = A) :
    ‖A.comp (planeSubspace P).subtypeL‖ = ‖A‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    fun x => A.le_opNorm x.val) (A.opNorm_le_bound (norm_nonneg (A.comp (planeSubspace P).subtypeL)) fun x => ?_)
  have e : A (P.val x) = A x := DFunLike.congr_fun h x
  rw [← e]
  apply ((A.comp (planeSubspace P).subtypeL).le_opNorm ⟨P.val x,x,rfl⟩).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg (A.comp (planeSubspace P).subtypeL))
  change ‖P.val x‖ ≤ ‖x‖
  rw [plane_projection]
  exact Submodule.norm_starProjection_apply_le _ _

lemma jacLine {T : E N → G N k} {B : E N → E N →L[ℝ] E 1}
    (x : E N) (h : (B x).comp (T x).val = B x) :
    J T B x = ENNReal.ofReal ‖scalar (B x)‖ := by
  rw [J,rowLine,normRestrict _ _ h,normScalar]


open private frame_coeff span_frame flip_plane from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition
open private cast_kernel castWedge from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorBounds

lemma frameInPlane {P : G N k} {ξ : ExteriorVector N k} (h : OrientsPlane (m := k) ξ P) :
    ∃ (v : Fin k → E N) (s : ℝ), Orthonormal ℝ v ∧ |s| = 1 ∧
      Submodule.span ℝ (range v) = planeSubspace P ∧ ξ = s • frameVector v := by
  have hd : Module.finrank ℝ (planeSubspace P) = k := P.property.2
  let b := (stdOrthonormalBasis ℝ (planeSubspace P)).reindex (finCongr hd)
  let v : Fin k → E N := (planeSubspace P).subtypeₗᵢ ∘ b
  have hv : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry _
  obtain ⟨hu,u,hp,rfl⟩ := h
  change Fin k → E N at u
  obtain ⟨s,hs⟩ := frame_coeff P u hp b
  have hl : exteriorLength (m := k) (frameVector u) = 1 := hu.2
  rw [hs,length_smul,(orthonormal_unit hv).2,mul_one] at hl
  refine ⟨v,s,hv,hl,span_frame (fun i => (b i).property) ?_,hs⟩
  intro hz
  have eq := frame_norm hv
  exact one_ne_zero (eq.symm.trans ((congrArg Norm.norm hz).trans (norm_zero (E := ExteriorVector N k))))

private lemma contractionAux {d : ℕ} {n : ℤ} (e : 1+n = ↑d) (hn : n = ↑k)
    {P : G N d} {ξ : ExteriorVector N d} (h : OrientsPlane (m := d) ξ P)
    (l : E N →L[ℝ] ℝ) (hl : ‖l.comp (planeSubspace P).subtypeL‖ = 1) :
    let η := ξ.comp (castWedge d n e l)
    IsUnitSimple (m := n) η ∧
      (0 < n → ∀ Q : G N (exteriorArity N n), planeSubspace Q = planeSubspace P ⊓ l.ker →
        OrientsPlane (m := n) η Q) := by
  subst n
  obtain ⟨v,s,hv,hs,hp,rfl⟩ := frameInPlane h
  have hr : ‖l.comp (Submodule.span ℝ (range v)).subtypeL‖ = 1 := by rw [hp]; exact hl
  obtain ⟨hu,_,w,t,hw,ht,hker,he⟩ := cast_kernel d k e rfl l v s hv hs hr
  refine ⟨hu,fun hk Q hQ => ?_⟩
  have hwQ : OrientsPlane (m := k) (frameVector w) Q :=
    ⟨orthonormal_unit hw,w,hker.trans (by rw [hp,hQ]),rfl⟩
  have eq : (s • frameVector v).comp (castWedge d k e l) = t • frameVector w :=
    ContinuousLinearMap.ext fun a => he a
  rw [eq]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ht with rfl|rfl
  · rw [one_smul]; exact hwQ
  · rw [neg_one_smul ℝ (frameVector w)]; exact flip_plane (by omega) hwQ

lemma contractionPlane (hm : 1 ≤ m) {P : G N (exteriorArity N m)}
    {ξ : ExteriorVector N m} (h : OrientsPlane (m := m) ξ P)
    (A : E N →L[ℝ] E 1) (ha : A.comp P.val = A) (hne : A ≠ 0) :
    let η := contract (m := m) (‖scalar A‖⁻¹ • scalar A) ξ
    IsUnitSimple (m := m-1) η ∧
      (1 < m → ∀ Q : G N (exteriorArity N (m-1)),
        planeSubspace Q = planeSubspace P ⊓ A.ker → OrientsPlane (m := m-1) η Q) := by
  have hn : ‖scalar A‖ ≠ 0 := by rw [normScalar]; exact norm_ne_zero_iff.mpr hne
  let l := ‖scalar A‖⁻¹ • scalar A
  have hl : ‖l.comp (planeSubspace P).subtypeL‖ = 1 := by
    have he : l.comp P.val = l := by
      apply ContinuousLinearMap.ext
      intro x
      change ‖scalar A‖⁻¹ * (A (P.val x)) 0 = ‖scalar A‖⁻¹ * (A x) 0
      rw [show A (P.val x) = A x from DFunLike.congr_fun ha x]
    rw [normRestrict _ _ he]
    unfold l
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hn]
  have hker : l.ker = A.ker := by
    ext x
    change ‖scalar A‖⁻¹ * (A x) 0 = 0 ↔ A x = 0
    rw [mul_eq_zero,or_iff_right (inv_ne_zero hn)]
    refine ⟨fun hx => ?_,fun hx => by rw [hx]; rfl⟩
    ext i
    rw [Subsingleton.elim i 0,hx]
    rfl
  lift m to ℕ using (by omega : 0 ≤ m)
  obtain ⟨hu,ho⟩ := contractionAux (k := m-1) (d := m) (n := (m:ℤ)-1)
    (by omega) (by omega) h l hl
  exact ⟨hu,fun hh Q hQ => ho (by omega) Q (hQ.trans (by rw [hker]; rfl))⟩


open private wedgeEval from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorCalculus

private lemma wedgeLinearAux {n r : ℤ} (e : 1+n = r) :
    ∃ L : (E N →L[ℝ] ℝ) →L[ℝ] Covector N n →L[ℝ] Covector N r,
      ∀ l, L l = castWedge r n e l := by
  subst r
  cases n with
  | negSucc n => exact ⟨0,fun _ => rfl⟩
  | ofNat k =>
    let W := fun l : E N →L[ℝ] ℝ => wedgeNat (i := 1) (j := k) (oneCovector l)
    have test (a b : Covector N (↑(1+k : ℕ)))
        (h : ∀ v : Fin (k+1) → E N, a (v ∘ finCongr (Nat.add_comm 1 k)) =
          b (v ∘ finCongr (Nat.add_comm 1 k))) : a = b := by
      apply ContinuousAlternatingMap.ext
      intro v
      let i := finCongr (Nat.add_comm 1 k)
      have he : (v ∘ i.symm) ∘ i = v := funext fun j => congrArg v (i.symm_apply_apply j)
      exact (congrArg a he.symm).trans ((h (v ∘ i.symm)).trans (congrArg b he))
    let L : (E N →L[ℝ] ℝ) →ₗ[ℝ] Covector N k →L[ℝ] Covector N (↑(1+k : ℕ)) :=
      { toFun := W
        map_add' := by
          intro l r
          apply ContinuousLinearMap.ext
          intro b
          apply test
          intro v
          change W (l+r) b (v ∘ finCongr (Nat.add_comm 1 k)) = W l b (v ∘ finCongr (Nat.add_comm 1 k)) + W r b (v ∘ finCongr (Nat.add_comm 1 k))
          simp only [W,wedgeEval,add_apply,add_mul,mul_add,Finset.sum_add_distrib]
        map_smul' := by
          intro c l
          apply ContinuousLinearMap.ext
          intro b
          apply test
          intro v
          change W (c • l) b (v ∘ finCongr (Nat.add_comm 1 k)) = c * W l b (v ∘ finCongr (Nat.add_comm 1 k))
          simp only [W,wedgeEval,smul_apply,smul_eq_mul,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring }
    have hL : Continuous L := by
      exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := E N →L[ℝ] ℝ)
        (F' := Covector N k →L[ℝ] Covector N (↑(1+k : ℕ))) L
    refine ⟨⟨L,hL⟩,?_⟩
    intro l
    rfl

def wedgeL (N : ℕ) (m : ℤ) :
    (E N →L[ℝ] ℝ) →L[ℝ] Covector N (m-1) →L[ℝ] Covector N m :=
  (wedgeLinearAux (N := N) (n := m-1) (r := m) (by omega)).choose

lemma wedgeL_eq (m : ℤ) (l : E N →L[ℝ] ℝ) : wedgeL N m l = wedgeOne m l :=
  (wedgeLinearAux (N := N) (n := m-1) (r := m) (by omega)).choose_spec l

lemma orientationMeasurable {μ : Measure (E N)} {ξ : E N → ExteriorVector N m}
    {D : E N → E N →L[ℝ] E 1} (hd : Measurable D) (hx : AEStronglyMeasurable ξ μ) :
    AEStronglyMeasurable (orientation m D ξ) μ := by
  have hm : Measurable (fun x => scalar (D x)) :=
    (show Continuous (fun A : E N →L[ℝ] E 1 => scalar A) from
      continuous_const.clm_comp continuous_id).measurable.comp hd
  have hw : Continuous (fun p : ExteriorVector N m × (E N →L[ℝ] ℝ) =>
      p.1.comp (wedgeL N m p.2)) :=
    continuous_fst.clm_comp ((wedgeL N m).continuous.comp continuous_snd)
  have hh := hw.comp_aestronglyMeasurable (hx.prodMk (hm.norm.inv.smul hm).aestronglyMeasurable)
  simp only [wedgeL_eq] at hh
  exact hh


lemma chartBound {A : Set (E k)} {p : E k → E N} (hf : LipschitzWith K F)
    {a : E k} (ht : tangentConeAt ℝ A a = univ)
    {B : E k →L[ℝ] E N} {C : E k →L[ℝ] E 1}
    (hb : HasFDerivWithinAt p B A a) (hc : HasFDerivWithinAt (F ∘ p) C A a)
    (v : E k) : ‖C v‖ ≤ K * ‖B v‖ := by
  obtain ⟨ι,l,hl,c,d,hd,hs,hcd⟩ := exists_fun_of_mem_tangentConeAt
    (show v ∈ tangentConeAt ℝ A a by rw [ht]; trivial)
  apply le_of_tendsto_of_tendsto (hc.lim hd hs hcd).norm
    ((hb.lim hd hs hcd).norm.const_mul (K : ℝ))
  filter_upwards with i
  simp only [Function.comp_apply,norm_smul,← dist_eq_norm]
  rw [mul_left_comm (K : ℝ)]
  exact mul_le_mul_of_nonneg_left (hf.dist_le_mul _ _) (norm_nonneg _)

lemma fieldBound (hk : 1 ≤ k) (hn : k ≤ N) (hm : NullMeasurableSet M (H k))
    (hr : CountablyRectifiable k M) (hf : LipschitzWith K F)
    {T : E N → G N k} {D : E N → E N →L[ℝ] E 1} (h : Patch k M F T D) :
    ∀ᵐ x ∂(H k).restrict M, ‖D x‖ ≤ K := by
  have aux : ∀ᵐ x ∂(H k).restrict M, ‖(D x).comp (planeSubspace (T x)).subtypeL‖ ≤ K := by
    obtain ⟨s,hs,_,he⟩ := SurfaceArea.atlas hk hn hm hr
    rw [← Measure.restrict_congr_set he,ae_restrict_iUnion_iff]
    intro i
    obtain ⟨hsub,hm',A,p,L,R,ha,hp,eq,_,hb⟩ := hs i
    rw [eq] at hsub hm' ⊢
    apply pushH hp ha.nullMeasurableSet hm'.nullMeasurableSet
    rw [H_eq_euclideanVolume]
    apply (ae_restrict_iff' ha).mpr
    filter_upwards [h.2.2.1 (show MapsTo p A M from fun a h => hsub ⟨a,h,rfl⟩)
      hp.lipschitzOnWith hb,ChartDifferential.ae_cone A] with a h1 h2 hA
    obtain ⟨⟨B,hB⟩,⟨C,hC⟩,hh⟩ := h1 hA
    obtain ⟨_,he,hD⟩ := hh B C hB hC
    apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
    intro z
    obtain ⟨v,hv⟩ := (show z.val ∈ B.range from he.symm ▸ z.property)
    change ‖D (p a) z.val‖ ≤ K * ‖z.val‖
    change B v = z.val at hv
    rw [← hv,← ContinuousLinearMap.comp_apply,hD]
    exact chartBound hf (h2 hA) hB hC v
  filter_upwards [aux,h.2.2.2.1] with x hx ht
  rwa [normRestrict _ _ ht.2.2] at hx

lemma weightedLocal {μ : Measure (E N)} {θ : E N → ℝ} (hi : LocallyIntegrableOn θ U μ)
    {D : E N → E N →L[ℝ] E 1} (hd : Measurable D) (hb : ∀ᵐ x ∂μ, ‖D x‖ ≤ K) :
    LocallyIntegrableOn θ U (μ.withDensity fun x => ENNReal.ofReal ‖scalar (D x)‖) := by
  simp only [normScalar]
  apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
  intro L hl hL
  have ht := hi.integrableOn_compact_subset hl hL
  rw [IntegrableOn,restrict_withDensity hL.measurableSet,
    integrable_withDensity_iff_integrable_smul' hd.norm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul]
  refine Integrable.bdd_mul ht hd.norm.aestronglyMeasurable (c := (K:ℝ)) ?_
  simpa using (ae_restrict_of_ae (s := L) hb)

def weighted (M : Set (E N)) (k : ℕ) (D : E N → E N →L[ℝ] E 1) :=
  ((H k).restrict M).withDensity fun x => ENNReal.ofReal ‖scalar (D x)‖

lemma arity (N : ℕ) {m : ℤ} (hm : 0 ≤ m) : exteriorArity N m = m.toNat := by
  lift m to ℕ using hm
  rfl

lemma orientedLevel (hm : 1 ≤ m) (hn : m ≤ N)
    {R : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N m}
    {T : E N → G N (exteriorArity N m)} {D : E N → E N →L[ℝ] E 1}
    (hr : R ⊆ U) (hb : NullMeasurableSet R (H (exteriorArity N (m-1))))
    (hc : CountablyRectifiable (exteriorArity N (m-1)) R)
    (hi : LocallyIntegrableOn θ U ((H (exteriorArity N (m-1))).restrict R))
    (hz : AEStronglyMeasurable (orientation m D ξ) ((H (exteriorArity N (m-1))).restrict R))
    (hu : ∀ᵐ x ∂(H (exteriorArity N (m-1))).restrict R, D x ≠ 0 ∧
      (∃ n : ℕ, 0 < n ∧ θ x = n) ∧ OrientsPlane (m := m) (ξ x) (T x) ∧
      (D x).comp (T x).val = D x)
    (ht : ∀ᵐ x ∂(H (exteriorArity N (m-1))).restrict R,
      KernelTangent (exteriorArity N (m-1)) R T D x) :
    ∃ Q : Current U (m-1), HasLocallyFiniteMass Q ∧ level (m := m) Q R θ ξ D := by
  apply buildLevel hm hr hb hc hi hz
  · filter_upwards [hu] with x hx
    exact ⟨hx.1,hx.2.1,(contractionPlane hm hx.2.2.1 _ hx.2.2.2 hx.1).1⟩
  intro h
  have : Nonempty (G N (exteriorArity N (m-1))) :=
    FlatProof.planeDefault (by rw [arity N (by omega)]; omega)
  let P := fun x => Classical.epsilon fun Q : G N (exteriorArity N (m-1)) =>
    HasApproxTangent R x Q ∧ planeSubspace Q = planeSubspace (T x) ⊓ (D x).ker
  have hP : ∀ᵐ x ∂(H (exteriorArity N (m-1))).restrict R, HasApproxTangent R x (P x) ∧
      planeSubspace (P x) = planeSubspace (T x) ⊓ (D x).ker :=
    ht.mono fun _ hx => Classical.epsilon_spec hx
  refine ⟨by omega,by omega,hr,hb,hc,hi,hz,fun _ => hu.mono fun _ hx => hx.2.1,
    P,hP.mono fun _ hx => hx.1,?_⟩
  filter_upwards [hu,hP] with x hx hp
  exact (contractionPlane hm hx.2.2.1 _ hx.2.2.2 hx.1).2 h _ hp.2

theorem geometry {θ : E N → ℝ} {ξ : E N → ExteriorVector N m}
    (hc : OrientedCarrier true U m M θ ξ) (hf : LipschitzWith K F)
    {T : E N → G N (exteriorArity N m)} {D : E N → E N →L[ℝ] E 1}
    (hp : Patch (exteriorArity N m) M F T D) :
    let μ := weighted M (exteriorArity N m) D
    Tests μ volume (fun t : ℝ => (H (exteriorArity N (m-1))).restrict (M ∩ {x | F x 0 = t})) ∧
    (∀ᵐ t : ℝ, ∃ R : Current U (m-1), HasLocallyFiniteMass R ∧
      level (m := m) R (M ∩ {x | F x 0 = t}) θ ξ D) ∧
    ∀ β : TestForm U (m-1), Integrable (fun x => θ x * orientation m D ξ x (β x)) μ := by
  intro μ
  obtain ⟨hm,hn,hs,hM,hr,hi,hξ,hθ,P,hP,ho⟩ := hc
  have hk : 1 ≤ exteriorArity N m := by rw [arity N (by omega)]; omega
  have hk' : exteriorArity N m ≤ N := by rw [arity N (by omega)]; omega
  have hd := hp.2.1
  have hb := fieldBound hk hk' hM hr hf hp
  have hloc : LocallyIntegrableOn θ U μ := weightedLocal hi hd hb
  obtain ⟨ht,hg⟩ := realCoarea hp
  have e : exteriorArity N m - 1 = exteriorArity N (m-1) := by
    rw [arity N (m := m) (by omega),arity N (m := m-1) (by omega)]; omega
  have em : ((H (exteriorArity N m)).restrict M).withDensity (J T D) = μ :=
    withDensity_congr_ae (hp.2.2.2.1.mono fun x hx => jacLine x hx.2.2)
  rw [em,e] at ht
  rw [e] at hg
  have ha : ∀ᵐ x ∂μ, D x ≠ 0 ∧ (∃ n : ℕ, 0 < n ∧ θ x = n) ∧
      OrientsPlane (m := m) (ξ x) (T x) ∧ (D x).comp (T x).val = D x := by
    have hw : Measurable (fun x => ENNReal.ofReal ‖scalar (D x)‖) := by
      simp only [normScalar]
      exact hd.norm.ennreal_ofReal
    apply (ae_withDensity_iff hw).mpr
    change ∀ᵐ x ∂(H (exteriorArity N m)).restrict M, HasApproxTangent M x (P x) at hP
    filter_upwards [hθ rfl,hP,ho,hp.2.2.2.1] with x hx hxP hxo hxt hnz
    rw [hxt.2.1 _ hxP] at hxo
    exact ⟨fun hz => hnz (by simp [hz,scalar]),hx,hxo,hxt.2.2⟩
  have hz : AEStronglyMeasurable (orientation m D ξ) μ :=
    (orientationMeasurable hd hξ).mono_ac (withDensity_absolutelyContinuous _ _)
  refine ⟨ht,?_,?_⟩
  · filter_upwards [hg,fiberAE ht ha,fiberLocal ht hloc,fiberMeasurable ht hz]
      with t h1 h2 h3 h4
    exact orientedLevel hm hn (inter_subset_left.trans hs) h1.1 h1.2.1 h3 h4 h2 h1.2.2
  · apply pairingIntegrable hloc hz
    filter_upwards [ha] with x hx
    exact (massNorm_eq_norm (m := m-1) _).symm.trans
      (unit_mass (m := m-1) (contractionPlane hm hx.2.2.1 _ hx.2.2.2 hx.1).1)

end Local

section Limits
open scoped Function
variable {k : ℕ}

lemma sumLimit {μ : Measure (E k)} {A : Set (E k)} (s : ℕ → Set (E k))
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s)) (he : (⋃ i, s i) =ᵐ[μ] A)
    {g : ℕ → E k → ℝ} {b f : E k → ℝ}
    (hi : ∀ n, IntegrableOn (g n) A μ) (hf : IntegrableOn f A μ)
    (hb : IntegrableOn b A μ) (hc : ∀ n, ∀ᵐ x ∂μ.restrict A, ‖g n x‖ ≤ b x)
    (hl : ∀ i, Tendsto (fun n => ∫ x in s i, g n x ∂μ) atTop (𝓝 (∫ x in s i, f x ∂μ))) :
    Tendsto (fun n => ∫ x in A, g n x ∂μ) atTop (𝓝 (∫ x in A, f x ∂μ)) := by
  have eq := Measure.restrict_congr_set he
  unfold IntegrableOn at hi hf hb
  rw [← eq] at hf hb
  have hg (n) : IntegrableOn (g n) (⋃ i, s i) μ := by
    rw [IntegrableOn,eq]; exact hi n
  have bound (n i : ℕ) : ‖∫ x in s i, g n x ∂μ‖ ≤ ∫ x in s i, b x ∂μ := by
    apply (norm_integral_le_integral_norm _).trans
    have hsub := subset_iUnion s i
    have ha := hc n
    rw [← eq] at ha
    exact integral_mono_ae ((hg n).mono_set hsub).norm
      (Integrable.mono_measure hb (Measure.restrict_mono hsub le_rfl))
      (ae_mono (Measure.restrict_mono hsub le_rfl) ha)
  simp_rw [← eq,integral_iUnion hs hd hf,fun n => integral_iUnion hs hd (hg n)]
  exact tendsto_tsum_of_dominated_convergence (f := fun n i => ∫ x in s i, g n x ∂μ)
    (hasSum_integral_iUnion hs hd hb).summable hl (Eventually.of_forall bound)

/-- Truncate the parameter domain and all coefficients simultaneously. On each
part the weights are admissible L¹ tests. Domination is needed only for the
whole pairing because the individual coordinates need not have uniform bounds. -/
lemma expansionLimit {A : Set (E k)} (ha : MeasurableSet A)
    {g : ℕ → E k → ℝ} {b f : E k → ℝ}
    (hi : ∀ n, IntegrableOn (g n) A volume) (hf : IntegrableOn f A volume)
    (hb : IntegrableOn b A volume) (hc : ∀ n, ∀ᵐ x ∂volume.restrict A, ‖g n x‖ ≤ b x)
    (w : Fin k → E k → ℝ) (hw : ∀ i, AEMeasurable (w i) (volume.restrict A))
    (u : Fin k → ℕ → E k → ℝ) (v : Fin k → E k → ℝ)
    (hs : ∀ i, ∀ r : ℝ, MinorContinuity.WeakStar (Metric.ball 0 r) (u i) (v i))
    (eg : ∀ n, ∀ᵐ x ∂volume.restrict A, g n x = ∑ i, w i x * u i n x)
    (ef : ∀ᵐ x ∂volume.restrict A, f x = ∑ i, w i x * v i x) :
    Tendsto (fun n => ∫ x in A, g n x) atTop (𝓝 (∫ x in A, f x)) := by
  let W := fun i => (hw i).mk (w i)
  let L := fun n : ℕ => A ∩ Metric.ball (0 : E k) (n:ℝ) ∩ ⋂ i, {x | ‖W i x‖ ≤ (n:ℝ)}
  have hm (n) : MeasurableSet (L n) :=
    (ha.inter measurableSet_ball).inter (MeasurableSet.iInter fun i =>
      measurableSet_le (hw i).measurable_mk.norm measurable_const)
  have eq : (⋃ n, disjointed L n) = A := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ _ hx => hx.1.1) ?_
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (‖x‖ + ∑ i, ‖W i x‖)
    refine mem_iUnion.mpr ⟨n,⟨hx,Metric.mem_ball.mpr ?_⟩,mem_iInter.mpr fun i => ?_⟩
    · rw [dist_zero_right]
      exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hn
    · exact (Finset.single_le_sum (f := fun i => ‖W i x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)).trans ((le_add_of_nonneg_left (norm_nonneg x)).trans hn.le)
  refine sumLimit _ (MeasurableSet.disjointed hm) (disjoint_disjointed L)
    (EventuallyEq.of_eq eq) hi hf hb hc ?_
  intro n
  let S := disjointed L n
  have hS : MeasurableSet S := MeasurableSet.disjointed hm n
  have hsub : S ⊆ L n := disjointed_le L n
  have hA : S ⊆ A := fun x hx => (hsub hx).1.1
  let B := Metric.ball (0 : E k) (n:ℝ)
  have hB : S ⊆ B := fun x hx => (hsub hx).1.2
  have hSwi (i) : IntegrableOn (w i) S volume := by
    have hfin : volume S < ⊤ := (Metric.isBounded_ball.subset hB).measure_lt_top
    refine (integrableOn_const hfin.ne (C := (n:ℝ))).mono'
      ((hw i).mono_set hA).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS,ae_mono (Measure.restrict_mono hA le_rfl)
      (hw i).ae_eq_mk] with x hx ex
    rw [ex]
    exact mem_iInter.mp (hsub hx).2 i
  have H (i) := (hs i n).2 (S.indicator (w i))
    (((integrable_indicator_iff hS).mpr (hSwi i)).integrableOn)
  have HH (i) : (∀ j, IntegrableOn (fun x => w i x * u i j x) S volume) ∧
      IntegrableOn (fun x => w i x * v i x) S volume ∧
      Tendsto (fun j => ∫ x in S, w i x * u i j x) atTop (𝓝 (∫ x in S, w i x * v i x)) := by
    have hh := H i
    have ind (z : E k → ℝ) : (fun x => S.indicator (w i) x * z x) = S.indicator (fun x => w i x * z x) :=
      funext fun x => (indicator_mul_left S (w i) z).symm
    unfold B at hB
    simp only [ind,IntegrableOn,integrable_indicator_iff hS,integral_indicator hS,
      Measure.restrict_restrict hS,inter_eq_self_of_subset_left hB] at hh
    exact hh
  have sub := Measure.restrict_mono hA (le_refl (volume : Measure (E k)))
  have e (j) : (∫ x in S, g j x) = ∑ i, ∫ x in S, w i x * u i j x := by
    rw [integral_congr_ae (ae_mono sub (eg j))]
    exact integral_finsetSum _ fun i _ => (HH i).1 j
  have e' : (∫ x in S, f x) = ∑ i, ∫ x in S, w i x * v i x := by
    rw [integral_congr_ae (ae_mono sub ef)]
    exact integral_finsetSum _ fun i _ => (HH i).2.1
  change Tendsto (fun j => ∫ x in S, g j x) atTop (𝓝 (∫ x in S, f x))
  simp_rw [e,e']
  exact tendsto_finsetSum _ fun i _ => (HH i).2.2


open private jac_meas from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA
variable {A : Set (E k)} {p : E k → E N} {L : ℝ≥0}

def pullWeight (p : E k → E N) (a : E k) := (columnJacobianAtENNReal p a).toReal

lemma jacMeas (hp : LipschitzWith L p) :
    AEMeasurable (columnJacobianAtENNReal p) (volume.restrict A) := by
  have h := (jac_meas isOpen_univ (localLip hp)).ennreal_ofReal
  rw [Measure.restrict_univ] at h
  exact h.restrict

lemma chartTransfer (hk : 1 ≤ k) (hn : k ≤ N)
    (hp : LipschitzWith L p) (ha : MeasurableSet A) (hi : InjOn p A)
    (hm : MeasurableSet (p '' A)) {f : E N → ℝ} (hf : IntegrableOn f (p '' A) (H k)) :
    IntegrableOn (fun a => pullWeight p a * f (p a)) A volume ∧
    (∫ x in p '' A, f x ∂H k) = ∫ a in A, pullWeight p a * f (p a) := by
  let μ := (volume.restrict A).withDensity (columnJacobianAtENNReal p)
  have e : μ.map p = (H k).restrict (p '' A) := by
    ext s hs
    rw [Measure.map_apply hp.continuous.measurable hs]
    have he := (SurfaceArea.chartArea hk hn hp ha hi hm
      (g := s.indicator (fun _ => 1))
      ((measurable_const.indicator hs).comp hp.continuous.measurable).aemeasurable).2
    rw [lintegral_indicator_const hs,one_mul] at he
    rw [← he,withDensity_apply _ (hs.preimage hp.continuous.measurable),
      ← lintegral_indicator (hs.preimage hp.continuous.measurable)]
    apply lintegral_congr
    intro x
    by_cases h : p x ∈ s <;> simp [h]
  have h : Integrable f (μ.map p) := e.symm ▸ hf
  have hj := jacMeas (A := A) hp
  have ht : ∀ᵐ a ∂volume.restrict A, columnJacobianAtENNReal p a < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  refine ⟨(integrable_withDensity_iff_integrable_smul₀' hj ht (g := f ∘ p)).mp
    (h.comp_aemeasurable hp.continuous.measurable.aemeasurable),?_⟩
  rw [← e,integral_map hp.continuous.measurable.aemeasurable h.aestronglyMeasurable]
  exact integral_withDensity_eq_integral_toReal_smul₀ hj ht _

lemma chartLimit (hk : 1 ≤ k) (hn : k ≤ N)
    (hp : LipschitzWith L p) (ha : MeasurableSet A) (hi : InjOn p A)
    (hm : MeasurableSet (p '' A)) {g : ℕ → E N → ℝ} {f b : E N → ℝ}
    (hg : ∀ n, IntegrableOn (g n) (p '' A) (H k))
    (hf : IntegrableOn f (p '' A) (H k)) (hb : IntegrableOn b (p '' A) (H k))
    (hc : ∀ n, ∀ᵐ a ∂volume.restrict A, ‖g n (p a)‖ ≤ b (p a))
    (w : Fin k → E k → ℝ) (hw : ∀ i, AEMeasurable (w i) (volume.restrict A))
    (u : Fin k → ℕ → E k → ℝ) (v : Fin k → E k → ℝ)
    (hs : ∀ i, ∀ r : ℝ, MinorContinuity.WeakStar (Metric.ball 0 r) (u i) (v i))
    (eg : ∀ n, ∀ᵐ a ∂volume.restrict A, g n (p a) = ∑ i, w i a * u i n a)
    (ef : ∀ᵐ a ∂volume.restrict A, f (p a) = ∑ i, w i a * v i a) :
    Tendsto (fun n => ∫ x in p '' A, g n x ∂H k) atTop (𝓝 (∫ x in p '' A, f x ∂H k)) := by
  simp_rw [fun n => (chartTransfer hk hn hp ha hi hm (hg n)).2,
    (chartTransfer hk hn hp ha hi hm hf).2]
  refine expansionLimit ha (fun n => (chartTransfer hk hn hp ha hi hm (hg n)).1)
    (chartTransfer hk hn hp ha hi hm hf).1 (chartTransfer hk hn hp ha hi hm hb).1 ?_
    (fun i a => pullWeight p a * w i a)
    (fun i => (jacMeas hp).ennreal_toReal.mul (hw i)) u v hs ?_ ?_
  · intro n
    filter_upwards [hc n] with a h
    have h0 : 0 ≤ pullWeight p a := ENNReal.toReal_nonneg
    rw [norm_mul,Real.norm_eq_abs (pullWeight p a),abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left h h0
  · intro n
    filter_upwards [eg n] with a h
    simp only [h,Finset.mul_sum,mul_assoc]
  · filter_upwards [ef] with a h
    simp only [h,Finset.mul_sum,mul_assoc]


open private castWedge from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorBounds
open private wedgeEval from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorCalculus
private lemma wedgeCongrAux {n r : ℤ} (e : 1+n = r) (v : Fin (exteriorArity N r) → E N)
    {l l' : E N →L[ℝ] ℝ} (he : ∀ i, l (v i) = l' (v i)) (b : Covector N n) :
    castWedge r n e l b v = castWedge r n e l' b v := by
  subst r
  cases n with
  | negSucc k => rfl
  | ofNat k =>
    change Fin (1+k) → E N at v
    let i := finCongr (Nat.add_comm 1 k)
    let u := v ∘ i.symm
    have hv : v = u ∘ i := funext fun j => (congrArg v (i.symm_apply_apply j)).symm
    change wedgeNat (i := 1) (j := k) (oneCovector l) b v =
      wedgeNat (i := 1) (j := k) (oneCovector l') b v
    rw [hv]
    unfold i
    erw [wedgeEval (k := k) l b u,wedgeEval (k := k) l' b u]
    exact Finset.sum_congr rfl fun j _ => congrArg
      (fun z => (-1 : ℝ)^j.val * (z * b (j.removeNth u))) (he (i.symm j))

lemma wedgeCongr {ξ : ExteriorVector N m} {P : G N (exteriorArity N m)}
    (h : OrientsPlane (m := m) ξ P) {l l' : E N →L[ℝ] ℝ}
    (he : ∀ x ∈ planeSubspace P, l x = l' x) (b : Covector N (m-1)) :
    ξ (wedgeOne m l b) = ξ (wedgeOne m l' b) := by
  obtain ⟨_,v,hv,rfl⟩ := h
  exact wedgeCongrAux (r := m) (n := m-1) (by omega) v (l := l) (l' := l')
    (fun i => he _ (by rw [← hv]; exact Submodule.subset_span (mem_range_self _))) b

def component (R : E N →L[ℝ] E k) (i : Fin k) : E N →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp R

/-- The wedge only sees the restriction to the tangent. Express this
restriction in chart coordinates using a left inverse of the chart derivative. -/
lemma expandPair {ξ : ExteriorVector N m} {P : G N (exteriorArity N m)}
    (h : OrientsPlane (m := m) ξ P) {B : E k →L[ℝ] E N} {R : E N →L[ℝ] E k}
    (hr : B.comp R = B.range.starProjection) (hp : B.range = planeSubspace P)
    (l : E N →L[ℝ] ℝ) (b : Covector N (m-1)) (θ η : ℝ) :
    θ * (η * ξ (wedgeOne m l b)) =
      ∑ i, θ * ξ (wedgeOne m (component R i) b) *
        (η * l (B (EuclideanSpace.basisFun (Fin k) ℝ i))) := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let L := ∑ i, l (B (e i)) • component R i
  have eq (x) (hx : x ∈ planeSubspace P) : l x = L x := by
    have ex : B (R x) = x := (DFunLike.congr_fun hr x).trans
      (Submodule.starProjection_eq_self_iff.mpr (hp.symm ▸ hx))
    calc
      _ = l (B (R x)) := by rw [ex]
      _ = l (B (∑ i, R x i • e i)) := by
        have hsum := e.sum_repr (R x)
        simpa [e] using congrArg (fun z => l (B z)) hsum.symm
      _ = _ := by
        simp only [L,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
  rw [wedgeCongr h eq b,← wedgeL_eq]
  unfold L
  rw [map_sum,sum_apply,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul,smul_apply,wedgeL_eq,smul_eq_mul,e]
  ring

def integrand (m : ℤ) (θ : E N → ℝ) (ξ : E N → ExteriorVector N m)
    (β : E N → Covector N (m-1)) (c : E N → ℝ) (l : E N → E N →L[ℝ] ℝ) (x : E N) :=
  θ x * (c x * ξ x (wedgeOne m (l x) (β x)))

lemma intMeas {μ : Measure (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N m}
    (hθ : AEStronglyMeasurable θ μ) (hx : AEStronglyMeasurable ξ μ)
    (β : TestForm U (m-1)) {c : E N → ℝ} (hc : Measurable c)
    {l : E N → E N →L[ℝ] ℝ} (hl : Measurable l) :
    AEStronglyMeasurable (integrand m θ ξ β c l) μ := by
  have hw : Continuous (fun p : (E N →L[ℝ] ℝ) × Covector N (m-1) =>
      wedgeL N m p.1 p.2) := ((wedgeL N m).continuous.comp continuous_fst).clm_apply continuous_snd
  have hb := hw.comp_aestronglyMeasurable
    (hl.aestronglyMeasurable.prodMk (β.continuous.aestronglyMeasurable (μ := μ)))
  have he : Continuous (fun p : ExteriorVector N m × Covector N m => p.1 p.2) := by fun_prop
  have H := hθ.mul (hc.aestronglyMeasurable.mul (he.comp_aestronglyMeasurable (hx.prodMk hb)))
  simp only [wedgeL_eq] at H
  exact H

def derivTerm (η : ℝ → ℝ) (f : E k → E 1) (i : Fin k) (a : E k) :=
  η (f a 0) * fderiv ℝ f a (EuclideanSpace.basisFun (Fin k) ℝ i) 0

lemma termWeak {F : E N → E 1} {G : ℕ → E N → E 1}
    (hg : ∀ n, LipschitzWith K (G n))
    (hl : ∀ S, IsCompact S → TendstoUniformlyOn G F atTop S)
    (hp : LipschitzWith L p) {η : ℝ → ℝ} (hd : Continuous η) (hs : HasCompactSupport η)
    (i : Fin k) (r : ℝ) :
    MinorContinuity.WeakStar (Metric.ball 0 r) (fun n => derivTerm η (G n ∘ p) i)
      (derivTerm η (F ∘ p) i) := by
  have h : TendstoUniformlyOn (fun n => G n ∘ p) (F ∘ p) atTop (Metric.ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (hl _ ((isCompact_closedBall (0 : E k) r).image hp.continuous)) ε he] with n hn x hx
    exact hn _ (mem_image_of_mem _ (Metric.ball_subset_closedBall hx))
  have hw := MinorContinuity.first Metric.isOpen_ball Metric.isBounded_ball
    (fun n => ((hg n).comp hp).lipschitzOnWith) h 0 i
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hd
  have he : Continuous (fun x : E 1 => η (x 0)) :=
    hd.comp (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).continuous
  exact hw.mul (b := fun n x => η (G n (p x) 0)) (c := fun x => η (F (p x) 0))
    Metric.isOpen_ball (fun n => (he.comp ((hg n).comp hp).continuous).aestronglyMeasurable)
    (fun n x _ => hC _) (fun x hx => (he.tendsto _).comp (h.tendsto_at hx))


lemma pullAE {M : Set (E N)} (hm : NullMeasurableSet M (H k)) (ha : MeasurableSet A)
    (hs : MapsTo p A M) {R : ℝ≥0} (hb : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ R * dist (p x) (p y))
    {P : E N → Prop} (h : ∀ᵐ x ∂(H k).restrict M, P x) :
    ∀ᵐ a ∂volume.restrict A, P (p a) := by
  apply (ae_restrict_iff' ha).mpr
  filter_upwards [ChartDifferential.pull hb ((ae_restrict_iff'₀ hm).mp h)]
    with a he hx using he hx (hs hx)

lemma coeffMeas {μ : Measure (E k)} {θ : E k → ℝ} {ξ : E k → ExteriorVector N m}
    (hθ : AEStronglyMeasurable θ μ) (hx : AEStronglyMeasurable ξ μ)
    {β : E k → Covector N (m-1)} (hβ : Continuous β)
    {R : E k → E N →L[ℝ] E k} (hR : Measurable R) (i : Fin k) :
    AEMeasurable (fun a => θ a * ξ a (wedgeOne m (component (R a) i) (β a))) μ := by
  have hl : Measurable (fun a => component (R a) i) :=
    (show Continuous (fun r : E N →L[ℝ] E k => component r i) from
      continuous_const.clm_comp continuous_id).measurable.comp hR
  have hw : Continuous (fun p : (E N →L[ℝ] ℝ) × Covector N (m-1) =>
      wedgeL N m p.1 p.2) := ((wedgeL N m).continuous.comp continuous_fst).clm_apply continuous_snd
  have hh := hw.comp_aestronglyMeasurable
    (hl.aestronglyMeasurable.prodMk (hβ.aestronglyMeasurable (μ := μ)))
  have he : Continuous (fun p : ExteriorVector N m × Covector N m => p.1 p.2) := by fun_prop
  have H := (hθ.mul (he.comp_aestronglyMeasurable (hx.prodMk hh))).aemeasurable
  simp only [wedgeL_eq] at H
  exact H

def fieldPair (m : ℤ) (θ : E N → ℝ) (ξ : E N → ExteriorVector N m)
    (β : TestForm U (m-1)) (η : ℝ → ℝ) (F : E N → E 1) (D : E N → E N →L[ℝ] E 1) :=
  integrand m θ ξ β (fun x => η (F x 0)) (fun x => scalar (D x))

set_option maxHeartbeats 800000 in
lemma pieceLimit {M S : Set (E N)} (hk : 1 ≤ k) (hn : k ≤ N)
    (ek : exteriorArity N m = k) (hm : NullMeasurableSet M (H k))
    {θ : E N → ℝ} {ξ : E N → ExteriorVector N m}
    (hθ : AEStronglyMeasurable θ ((H k).restrict M))
    (hξ : AEStronglyMeasurable ξ ((H k).restrict M))
    (β : TestForm U (m-1)) {η : ℝ → ℝ} (hd : Continuous η) (hs : HasCompactSupport η)
    {F : E N → E 1} {G : ℕ → E N → E 1} (hf : LipschitzWith K F)
    (hg : ∀ n, LipschitzWith K (G n)) (hdg : ∀ n, Differentiable ℝ (G n))
    (hl : ∀ L, IsCompact L → TendstoUniformlyOn G F atTop L)
    {T : E N → A056.G N (exteriorArity N m)} {D : E N → E N →L[ℝ] E 1}
    (ho : ∀ᵐ x ∂(H k).restrict M, OrientsPlane (m := m) (ξ x) (T x))
    (ht : SurfaceAreaSpec.onCharts M F T D)
    (hS : S ⊆ M) (hpiece : SurfaceArea.Piece k S)
    (hg' : ∀ n, IntegrableOn (fieldPair m θ ξ β η (G n) (fderiv ℝ (G n))) M (H k))
    (hf' : IntegrableOn (fieldPair m θ ξ β η F D) M (H k))
    {b : E N → ℝ} (hb : IntegrableOn b M (H k))
    (hc : ∀ n, ∀ᵐ x ∂(H k).restrict M, ‖fieldPair m θ ξ β η (G n) (fderiv ℝ (G n)) x‖ ≤ b x) :
    Tendsto (fun n => ∫ x in S, fieldPair m θ ξ β η (G n) (fderiv ℝ (G n)) x ∂H k)
      atTop (𝓝 (∫ x in S, fieldPair m θ ξ β η F D x ∂H k)) := by
  subst k
  obtain ⟨hsm,A,p,L,C,ha,hp,rfl,dp,hinv⟩ := hpiece
  have hmap : MapsTo p A M := fun a hx => hS ⟨a,hx,rfl⟩
  obtain ⟨R,hR,eR⟩ := ChartDifferential.inverseField (exteriorArity N m) N
  let r := fun a => R (fderiv ℝ p a)
  let w := fun i a => θ (p a) * ξ (p a) (wedgeOne m (component (r a) i) (β (p a)))
  have pull {V : Type} [TopologicalSpace V] {v : E N → V}
      (hv : AEStronglyMeasurable v ((H (exteriorArity N m)).restrict M)) :
      AEStronglyMeasurable (v ∘ p) (volume.restrict A) :=
    (hv.stronglyMeasurable_mk.comp_measurable hp.continuous.measurable).aestronglyMeasurable.congr
      (EventuallyEq.symm (pullAE hm ha hmap hinv hv.ae_eq_mk))
  have hw (i) : AEMeasurable (w i) (volume.restrict A) :=
    coeffMeas (m := m) (pull hθ) (pull hξ) (β.continuous.comp hp.continuous)
      (hR.comp (measurable_fderiv ℝ p)) i
  refine chartLimit hk hn hp ha (ChartDifferential.invLip hinv).1.injOn hsm
    (fun n => (hg' n).mono_set hS) (hf'.mono_set hS) (hb.mono_set hS)
    (fun n => pullAE hm ha hmap hinv (hc n)) w hw
    (fun i n => derivTerm η (G n ∘ p) i) (derivTerm η (F ∘ p))
    (termWeak hg hl hp hd hs) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem ha,pullAE hm ha hmap hinv ho,
      ae_restrict_of_ae (ht hmap hp.lipschitzOnWith hinv)] with a ha' h1 h2
    have h3 := (dp a ha').1
    obtain ⟨_,⟨c,hc'⟩,hh⟩ := h2 ha'
    have eq := (hh _ _ h3.hasFDerivAt.hasFDerivWithinAt hc').2.1
    simp only [derivTerm,fderiv_comp a (hdg n (p a)) h3]
    exact expandPair h1 (eR _ (dp a ha').2) eq (scalar (fderiv ℝ (G n) (p a)))
      (β (p a)) (θ (p a)) (η (G n (p a) 0))
  · filter_upwards [ae_restrict_mem ha,pullAE hm ha hmap hinv ho,
      ae_restrict_of_ae (ht hmap hp.lipschitzOnWith hinv),
      ae_restrict_of_ae (μ := volume) (hf.comp hp).ae_differentiableAt] with a ha' h1 h2 df
    have h3 := (dp a ha').1
    obtain ⟨_,eq,hD⟩ := (h2 ha').2.2 _ _ h3.hasFDerivAt.hasFDerivWithinAt
      df.hasFDerivAt.hasFDerivWithinAt
    simp only [derivTerm,← hD]
    exact expandPair h1 (eR _ (dp a ha').2) eq (scalar (D (p a)))
      (β (p a)) (θ (p a)) (η (F (p a) 0))


lemma fieldBoundPair {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N m}
    (hc : OrientedCarrier true U m M θ ξ) (β : TestForm U (m-1))
    {η : ℝ → ℝ} (hd : Continuous η) (hs : HasCompactSupport η) (K : ℝ≥0) :
    let μ := (H (exteriorArity N m)).restrict M
    ∃ b : E N → ℝ, Integrable b μ ∧ ∀ {F : E N → E 1} {D : E N → E N →L[ℝ] E 1},
      Continuous F → Measurable D → (∀ᵐ x ∂μ, ‖D x‖ ≤ K) →
      Integrable (fieldPair m θ ξ β η F D) μ ∧
      ∀ᵐ x ∂μ, ‖fieldPair m θ ξ β η F D x‖ ≤ b x := by
  intro μ
  obtain ⟨_,_,hM,_,_,ht,hξ,_,P,_,ho⟩ := hc
  obtain ⟨B,hB⟩ := β.hasCompactSupport.exists_bound_of_continuous β.continuous
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hd
  have hC0 := (norm_nonneg _).trans (hC 0)
  have hθ := ht.aestronglyMeasurable
  rw [Measure.restrict_restrict U.isOpen.measurableSet,inter_eq_self_of_subset_right hM] at hθ
  let b := (tsupport β).indicator fun x => ‖θ x‖ * (C * (K * B))
  have hb : Integrable b μ := (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr
    ((ht.integrableOn_compact_subset β.tsupport_subset β.hasCompactSupport).norm.mul_const _)
  refine ⟨b,hb,?_⟩
  intro F D hf hD hk
  have hm : AEStronglyMeasurable (fieldPair m θ ξ β η F D) μ := by
    have hl : Measurable (fun x => scalar (D x)) :=
      (show Continuous (fun A : E N →L[ℝ] E 1 => scalar A) from
        continuous_const.clm_comp continuous_id).measurable.comp hD
    exact intMeas hθ hξ β (hd.comp ((EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).continuous.comp hf)).measurable hl
  suffices h : ∀ᵐ x ∂μ, ‖fieldPair m θ ξ β η F D x‖ ≤ b x from ⟨hb.mono' hm h,h⟩
  filter_upwards [hk,ho] with x hx hu
  unfold b fieldPair integrand
  by_cases he : x ∈ tsupport β
  · rw [indicator_of_mem he,norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul (hC _) _ (norm_nonneg _) hC0
    have hn := (massNorm_eq_norm (m := m) (ξ x)).symm.trans (unit_mass (m := m) hu.1)
    apply ((ξ x).le_opNorm _).trans
    rw [hn,one_mul]
    have hw := wedge_bound m (scalar (D x)) (β x)
    simp only [comass_eq_norm,normScalar] at hw
    exact hw.trans (mul_le_mul hx (hB x) (norm_nonneg _) K.coe_nonneg)
  · simp [he,image_eq_zero_of_notMem_tsupport he]

/-- Apply weak convergence on each bi-Lipschitz piece and sum using the
single integrable bound on the support of the test form. -/
theorem weakField {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N m}
    (hc : OrientedCarrier true U m M θ ξ) (β : TestForm U (m-1))
    {η : ℝ → ℝ} (hd : Continuous η) (hs : HasCompactSupport η)
    {F : E N → E 1} {G : ℕ → E N → E 1} (hf : LipschitzWith K F)
    (hg : ∀ n, LipschitzWith K (G n)) (hdg : ∀ n, Differentiable ℝ (G n))
    (hl : ∀ L, IsCompact L → TendstoUniformlyOn G F atTop L)
    {T : E N → A056.G N (exteriorArity N m)} {D : E N → E N →L[ℝ] E 1}
    (ht : Patch (exteriorArity N m) M F T D) :
    Tendsto (fun n => ∫ x in M, fieldPair m θ ξ β η (G n) (fderiv ℝ (G n)) x
      ∂H (exteriorArity N m)) atTop
      (𝓝 (∫ x in M, fieldPair m θ ξ β η F D x ∂H (exteriorArity N m))) := by
  obtain ⟨b,hb,hpair⟩ := fieldBoundPair hc β hd hs K
  obtain ⟨hm,hn,hM,hs',hr,hi,hξ,_,P,hP,ho⟩ := hc
  have hk : 1 ≤ exteriorArity N m := by rw [arity N (by omega)]; omega
  have hk' : exteriorArity N m ≤ N := by rw [arity N (by omega)]; omega
  have hθ := hi.aestronglyMeasurable
  rw [Measure.restrict_restrict U.isOpen.measurableSet,inter_eq_self_of_subset_right hM] at hθ
  have hg' (n) := hpair (hg n).continuous (measurable_fderiv ℝ (G n))
    (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ (hg n))
  have hf' := (hpair hf.continuous ht.2.1 (fieldBound hk hk' hs' hr hf ht)).1
  have hu : ∀ᵐ x ∂(H (exteriorArity N m)).restrict M, OrientsPlane (m := m) (ξ x) (T x) := by
    change ∀ᵐ x ∂(H (exteriorArity N m)).restrict M, HasApproxTangent M x (P x) at hP
    filter_upwards [ho,hP,ht.2.2.2.1] with x hx hx' he
    rwa [← he.2.1 _ hx']
  obtain ⟨s,hS,hd',he⟩ := SurfaceArea.atlas hk hk' hs' hr
  exact sumLimit s (fun i => (hS i).2.1) hd' he (fun n => (hg' n).1) hf' hb
    (fun n => (hg' n).2) fun i => pieceLimit hk hk' rfl hs' hθ hξ β hd hs hf hg hdg hl
      hu ht.2.2.1 (hS i).1 (hS i).2 (fun n => (hg' n).1) hf' hb (fun n => (hg' n).2)


lemma removeDensity {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N m}
    (β : TestForm U (m-1)) (η : ℝ → ℝ) (F : E N → E 1)
    {D : E N → E N →L[ℝ] E 1} (hd : Measurable D) :
    (∫ x, η (F x 0) * (θ x * orientation m D ξ x (β x))
      ∂weighted M (exteriorArity N m) D) =
    ∫ x in M, fieldPair m θ ξ β η F D x ∂H (exteriorArity N m) := by
  have hw : Measurable (fun x => ENNReal.ofReal ‖scalar (D x)‖) := by
    simp only [normScalar]
    exact hd.norm.ennreal_ofReal
  rw [weighted,integral_withDensity_eq_integral_toReal_smul hw
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  change (ENNReal.ofReal ‖scalar (D x)‖).toReal *
    (η (F x 0) * (θ x * ξ x (wedgeOne m (‖scalar (D x)‖⁻¹ • scalar (D x)) (β x)))) =
      θ x * (η (F x 0) * ξ x (wedgeOne m (scalar (D x)) (β x)))
  rw [ENNReal.toReal_ofReal (norm_nonneg _),← wedgeL_eq,← wedgeL_eq]
  by_cases h : scalar (D x) = 0
  · simp [h]
  rw [map_smul,smul_apply,map_smul,smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr h]

lemma lineLip {g : E N → ℝ} (h : LipschitzWith K g) : LipschitzWith K (line ∘ g) := by
  intro x y
  rw [Function.comp_apply,Function.comp_apply,line.isometry.edist_eq]
  exact h x y

lemma lineDeriv {g : E N → ℝ} (h : Differentiable ℝ g) (x : E N) :
    scalar (fderiv ℝ (line ∘ g) x) = fderiv ℝ g x := by
  have he := (line.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    (h x).hasFDerivAt).fderiv
  change fderiv ℝ (line ∘ g) x = _ at he
  rw [he]
  exact ContinuousLinearMap.ext fun y => line_eval _ _

open private approx from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalSlice

lemma extendApprox (f : U → ℝ) (hf : LipschitzWith K f) :
    ∃ (u : E N → ℝ) (g : ℕ → E N → ℝ), LipschitzWith K u ∧ (∀ x : U, u x = f x) ∧
      (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, LipschitzWith K (g n)) ∧
      ∀ L, IsCompact L → TendstoUniformlyOn g u atTop L := by
  classical
  let a : E N → ℝ := Function.extend Subtype.val f 0
  have ea (x : U) : a x = f x := Subtype.val_injective.extend_apply f 0 x
  have ha : LipschitzOnWith K a U := by
    intro x hx y hy
    rw [ea ⟨x,hx⟩,ea ⟨y,hy⟩]
    exact hf _ _
  obtain ⟨u,hu,eu,_⟩ := LipschitzExtension.extendScalar ha
  let W : Opens (E N) := ⊤
  obtain ⟨g,hd,hg,_,hl⟩ := approx (U := W) (fun x => u x) (K := K) (fun x y => hu x y)
  refine ⟨u,g,hu,fun x => (eu x.property).trans (ea x),fun n =>
    contDiffOn_univ.mp (hd n),fun n x y => hg n ⟨x,trivial⟩ ⟨y,trivial⟩,?_⟩
  intro L hL
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [hl L hL ε he] with n hn x hx
  exact hn ⟨x,trivial⟩ hx

end Limits

set_option maxHeartbeats 800000 in
theorem formula : IntegerSliceSpec.formula := by
  intro N U m K T h f hf M θ ξ hc he
  obtain ⟨u,g,hu,eu,hd,hg,hl⟩ := extendApprox f hf
  let F := line ∘ u
  have hF : LipschitzWith K F := lineLip hu
  have eF (x : U) : F x 0 = f x := (line_eval _ _).trans (eu x)
  have hm := hc.1
  have hn := hc.2.1
  have hk : 1 ≤ exteriorArity N m := by rw [arity N (by omega)]; omega
  have hk' : exteriorArity N m ≤ N := by rw [arity N (by omega)]; omega
  obtain ⟨P,D,hp⟩ := relativeCoarea hk hk' hc.2.2.2.1 hc.2.2.2.2.1 hF
    hc.2.2.1 hc.2.2.2.2.2.1 (hc.2.2.2.2.2.2.2.1 rfl)
  refine ⟨F,P,D,hF,eF,hp.2.2.1,hp.2.2.2.1.mono (fun _ hx => ⟨hx.1,hx.2.2⟩),?_⟩
  obtain ⟨hμ,hr,ha⟩ := geometry hc hF hp
  have ht (x : U) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    rw [← eu x]
    exact (hl _ (isCompact_singleton (x := x.val))).tendsto_at (mem_singleton _)
  refine formula_of_limit T h f hf hc he g (fun n => (hd n).contDiffOn)
    (fun n x y => hg n x y) ht (fun x => F x 0)
    ((EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).continuous.comp hF.continuous).measurable
    D _ hμ hr ha ?_
  intro β η hη hηc
  have dg (n) : Differentiable ℝ (g n) := (hd n).differentiable (by simp)
  have dl : Differentiable ℝ line := line.toContinuousLinearEquiv.toContinuousLinearMap.differentiable
  have hw := weakField hc β hη.continuous hηc hF (fun n => lineLip (hg n))
    (fun n => dl.comp (dg n))
    (fun L hL => line.isometry.uniformContinuous.comp_tendstoUniformlyOn (hl L hL)) hp
  rw [removeDensity β η F hp.2.1]
  apply hw.congr'
  filter_upwards with n
  apply integral_congr_ae
  filter_upwards with x
  unfold fieldPair integrand wedgeDifferential
  dsimp only
  rw [lineDeriv (dg n)]
  simp only [Function.comp_apply,line_eval]

theorem integer : IntegerSliceSpec.integer := integer_of_formula formula

end A056.IntegerSlice
