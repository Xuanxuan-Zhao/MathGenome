import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.RepresentingMeasures
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.CompatibleDualHaar
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import MathGenome.Internal.RealAnalysis.D11.Ch21.ModularWeightRadon
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.ConvolutionSquares
/-! Conditional constructions for the normalization of dual Haar measure. -/

noncomputable section

open MeasureTheory Set Filter
open scoped CompactlySupported ComplexConjugate ENNReal Pointwise
open AN06.Groups (fourierIntegral)
open Specs.FourierAN06.LCA
  (convolutionSquareValue convolutionSquareContinuousCompactProp
    convolutionSquareRepresentingMeasureProp existsFourierConvolutionSquarePositiveProp
    fourierConvolutionSquareProp)

namespace FourierAN06.LCA

universe u

section Densities

variable {X : Type u} [MeasurableSpace X]

open private integrable_bounded_measurable integrable_mul_of_bound
  withDensity_rnDeriv_variation measureToComplex_eq_withDensity_one
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.RepresentingMeasures

private theorem restrict_withDensityVec (m : Measure X) {f : X → ℂ}
    (hf : Integrable f m) {s : Set X} (hs : MeasurableSet s) :
    (m.withDensityᵥ f).restrict s = (m.restrict s).withDensityᵥ f := by
  ext t ht : 1
  rw [VectorMeasure.restrict_apply _ hs ht, withDensityᵥ_apply hf (ht.inter hs),
    withDensityᵥ_apply hf.restrict ht, Measure.restrict_restrict ht]

private theorem variation_measureToComplex (m : Measure X) [IsFiniteMeasure m] :
    (measureToComplex m).variation = m := by
  rw [measureToComplex_eq_withDensity_one, Measure.variation_withDensityᵥ (integrable_const _)]
  simp

private theorem integrable_realComplex_mul_of_bound
    {m : Measure X} {f : X → ℂ} {q : X → ℝ} (hf : Integrable f m)
    (hq : Measurable q) {C : ℝ} (hbound : ∀ x, ‖q x‖ ≤ C) :
    Integrable (fun x => (q x : ℂ) * f x) m :=
  integrable_mul_of_bound hf (Complex.continuous_ofReal.measurable.comp hq).aestronglyMeasurable
    (fun x => by simpa only [Complex.norm_real] using hbound x)

/-- Divide a cross-density identity on a set where the positive weight has
a strictly positive lower bound. -/
private theorem restrict_eq_withDensity_of_cross
    (p : Measure X) [IsFiniteMeasure p] (ν : ComplexMeasure X)
    {f : X → ℂ} {a : X → ℝ} {s : Set X} {ε : ℝ}
    (hf : Measurable f) (hfbound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (ha : Measurable a) (habound : ∃ C : ℝ, ∀ x, ‖a x‖ ≤ C)
    (hs : MeasurableSet s) (hε : 0 < ε) (hlower : ∀ x ∈ s, ε ≤ a x)
    (hcross : complexDensity (measureToComplex p) f =
      complexDensity ν (fun x => (a x : ℂ))) :
    let q := fun x => (max ε (a x))⁻¹
    let m := (p.restrict s).withDensity (fun x => ENNReal.ofReal (q x))
    Integrable f m ∧ ν.restrict s = m.withDensityᵥ f := by
  intro q m
  have hq : Measurable q := (measurable_const.max ha).inv
  have hqpos (x) : 0 < q x := inv_pos.mpr (hε.trans_le (le_max_left _ _))
  have hqbound (x) : ‖q x‖ ≤ ε⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (hqpos x)]
    exact inv_anti₀ hε (le_max_left _ _)
  have hqcomplex : Measurable (fun x => (q x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hq
  have hqcomplexBound (x) : ‖(q x : ℂ)‖ ≤ ε⁻¹ := by simpa using hqbound x
  have ha' : Measurable (fun x => (a x : ℂ)) := Complex.continuous_ofReal.measurable.comp ha
  obtain ⟨C, hC⟩ := hfbound
  have hfp : Integrable f p := integrable_bounded_measurable hf hC
  let v := ν.variation
  let d := ν.rnDeriv v
  have hd : Integrable d v := ν.integrable_rnDeriv _
  have hν : v.withDensityᵥ d = ν := withDensity_rnDeriv_variation ν
  have hda : Integrable (fun x => (a x : ℂ) * d x) v := by
    obtain ⟨A, hA⟩ := habound
    exact integrable_realComplex_mul_of_bound hd ha hA
  have hrestr := congrArg (fun η : ComplexMeasure X => η.restrict s) hcross
  rw [complexDensity_ofMeasure _ _ hfp, ← hν,
    complexDensity_withDensity _ _ _ hd ha' (by simpa using habound),
    restrict_withDensityVec _ hfp hs, restrict_withDensityVec _ hda hs] at hrestr
  have hdiv := congrArg (fun η : ComplexMeasure X => complexDensity η (fun x => (q x : ℂ))) hrestr
  change complexDensity ((p.restrict s).withDensityᵥ f) (fun x => (q x : ℂ)) =
    complexDensity ((v.restrict s).withDensityᵥ (fun x => (a x : ℂ) * d x))
      (fun x => (q x : ℂ)) at hdiv
  rw [complexDensity_withDensity _ _ _ hfp.restrict hqcomplex ⟨_, hqcomplexBound⟩,
    complexDensity_withDensity _ _ _ hda.restrict hqcomplex ⟨_, hqcomplexBound⟩] at hdiv
  have hqd : (fun x => (q x : ℂ) * ((a x : ℂ) * d x)) =ᵐ[v.restrict s] d :=
    (ae_restrict_iff' hs).2 (.of_forall fun x hx => by
      have ha0 := hε.trans_le (hlower x hx)
      have hqa : q x * a x = 1 := by
        change (max ε (a x))⁻¹ * a x = 1
        rw [max_eq_right (hlower x hx), inv_mul_cancel₀ ha0.ne']
      change (q x : ℂ) * ((a x : ℂ) * d x) = d x
      rw [← mul_assoc, ← Complex.ofReal_mul, hqa, Complex.ofReal_one, one_mul])
  rw [WithDensityᵥEq.congr_ae hqd, ← restrict_withDensityVec _ hd hs, hν] at hdiv
  have hweight : (fun x => (ENNReal.ofReal (q x)).toReal • f x) =
      fun x => (q x : ℂ) * f x := by
    funext x
    rw [ENNReal.toReal_ofReal (hqpos x).le, Complex.real_smul]
  have hqi := integrable_realComplex_mul_of_bound
    (m := p.restrict s) hfp.restrict hq hqbound
  have hqm : AEMeasurable (fun x => ENNReal.ofReal (q x)) (p.restrict s) :=
    hq.ennreal_ofReal.aemeasurable
  have hqtop : ∀ᵐ x ∂p.restrict s, ENNReal.ofReal (q x) < ∞ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  refine ⟨(integrable_withDensity_iff_integrable_smul₀' hqm hqtop).2
    (hweight.symm ▸ hqi), ?_⟩
  rw [← withDensityᵥ_smul_eq_withDensityᵥ_withDensity' hqm hqtop (hweight.symm ▸ hqi),
    hweight]
  exact hdiv.symm

end Densities

section Gluing

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [LocallyCompactSpace X] [BorelSpace X] in
private theorem regularMeasure_ext_on_cover {ι : Type*}
    {m n : Measure X} [m.Regular] [n.Regular] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = univ)
    (heq : ∀ i, m.restrict (U i) = n.restrict (U i)) : m = n := by
  have hK (K : Set X) (hK : IsCompact K) : m K = n K := by
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU (hcover ▸ subset_univ K)
    have h := (Measure.restrict_biUnion_finset_congr (s := s)).mpr (fun i _ => heq i)
    have hv := congrArg (fun p : Measure X => p K) h
    simpa only [Measure.restrict_eq_self _ hs] using hv
  apply Measure.OuterRegular.ext_isOpen
  intro V hV
  rw [hV.measure_eq_iSup_isCompact m, hV.measure_eq_iSup_isCompact n]
  exact iSup_congr fun K => iSup_congr fun _ => iSup_congr (hK K)

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [BorelSpace X] in
private theorem exists_finite_measure_patch {ι : Type*}
    {U : ι → Set X} (hU : ∀ i, MeasurableSet (U i)) (localMeasure : ι → Measure X)
    (hlocal : ∀ i, IsFiniteMeasure (localMeasure i))
    (hoverlap : ∀ i j, (localMeasure i).restrict (U i ∩ U j) =
      (localMeasure j).restrict (U i ∩ U j)) (s : Finset ι) :
    ∃ m : Measure X, IsFiniteMeasure m ∧
      ∀ i ∈ s, m.restrict (U i) = (localMeasure i).restrict (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, inferInstance, by simp⟩
  | insert j s _ ih =>
    obtain ⟨n, hn, hns⟩ := ih
    let V := ⋃ i ∈ s, U i
    have hV : MeasurableSet V := s.measurableSet_biUnion fun i _ => hU i
    let m := n.restrict V + (localMeasure j).restrict (U j \ V)
    let : IsFiniteMeasure n := hn
    let : IsFiniteMeasure (localMeasure j) := hlocal j
    refine ⟨m, inferInstanceAs (IsFiniteMeasure (n.restrict V + _)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with hij | his
    · subst i
      have hagree : n.restrict (U j ∩ V) = (localMeasure j).restrict (U j ∩ V) := by
        dsimp only [V]
        simp only [inter_iUnion]
        apply Measure.restrict_biUnion_finset_congr.mpr
        intro i hi
        have he := Measure.restrict_congr_mono
          (Set.inter_subset_right : U j ∩ U i ⊆ U i) (hns i hi)
        exact he.trans (by simpa only [inter_comm] using hoverlap i j)
      change (n.restrict V + (localMeasure j).restrict (U j \ V)).restrict (U j) = _
      rw [Measure.restrict_add, Measure.restrict_restrict (hU j), hagree,
        Measure.restrict_restrict (hU j), inter_eq_right.mpr sdiff_subset,
        ← Measure.restrict_union]
      · congr 1
        exact Set.inter_union_sdiff _ _
      · exact disjoint_left.mpr fun x hx hy => hy.2 hx.2
      · exact (hU j).diff hV
    · have hiV : U i ⊆ V := subset_biUnion_of_mem his
      change (n.restrict V + (localMeasure j).restrict (U j \ V)).restrict (U i) = _
      rw [Measure.restrict_add, Measure.restrict_restrict_of_subset hiV, hns i his,
        Measure.restrict_restrict (hU i),
        (disjoint_left.mpr fun x hx hy => hy.2 (hiV hx) :
          Disjoint (U i) (U j \ V)).inter_eq, Measure.restrict_empty, add_zero]

omit [T2Space X] [LocallyCompactSpace X] [BorelSpace X] in
private theorem integral_eq_of_restrict_eq (f : C_c(X, ℝ)) {m n : Measure X}
    {s : Set X} (hs : MeasurableSet s) (hfs : tsupport f ⊆ s)
    (heq : m.restrict s = n.restrict s) : ∫ x, f x ∂m = ∫ x, f x ∂n := by
  have hr (p : Measure X) : ∫ x in s, f x ∂p = ∫ x, f x ∂p := by
    rw [← integral_indicator hs]
    congr 1
    exact Set.indicator_eq_self.2 (subset_tsupport _ |>.trans hfs)
  rw [← hr m, ← hr n, heq]

private theorem restrict_eq_of_local_integral {m n : Measure X} [m.Regular] [n.Regular]
    {U : Set X} (hU : IsOpen U) (hn : n U ≠ ∞)
    (heq : ∀ f : C_c(X, ℝ), tsupport f ⊆ U → ∫ x, f x ∂m = ∫ x, f x ∂n) :
    m.restrict U = n.restrict U := by
  have hle (p q : Measure X) [p.Regular] [q.Regular]
      (hpq : ∀ f : C_c(X, ℝ), tsupport f ⊆ U → ∫ x, f x ∂p = ∫ x, f x ∂q)
      (K : Set X) (hKU : K ⊆ U) (hK : IsCompact K) : p K ≤ q K := by
    apply le_of_forall_gt
    intro r hr
    obtain ⟨V, hKV, hV, hVr⟩ := K.exists_isOpen_lt_of_lt r hr
    obtain ⟨g, hgOne, hgComp, hgSupp, hgBounds⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK (hV.inter hU)
        (subset_inter hKV hKU)
    let f : C_c(X, ℝ) := ⟨g, hgComp⟩
    let Lp := CompactlySupportedContinuousMap.integralPositiveLinearMap p
    let Lq := CompactlySupportedContinuousMap.integralPositiveLinearMap q
    have hp : p K ≤ ENNReal.ofReal (Lp f) := by
      rw [← RealRMK.rieszMeasure_integralPositiveLinearMap (μ := p)]
      exact RealRMK.rieszMeasure_le_of_eq_one Lp (f := f) (fun x => (hgBounds x).1) hK hgOne
    have hq : ENNReal.ofReal (Lq f) ≤ q (V ∩ U) := by
      rw [← RealRMK.rieszMeasure_integralPositiveLinearMap (μ := q)]
      exact RealRMK.le_rieszMeasure_tsupport_subset Lq (f := f) hgBounds hgSupp
    have hL : Lp f = Lq f := hpq f (hgSupp.trans inter_subset_right)
    exact (hp.trans (hL ▸ hq)).trans_lt ((measure_mono inter_subset_left).trans_lt hVr)
  have hK (K : Set X) (hKU : K ⊆ U) (hK : IsCompact K) : m K = n K :=
    (hle m n heq K hKU hK).antisymm (hle n m (fun f hf => (heq f hf).symm) K hKU hK)
  have hmu : m U = n U := by
    rw [hU.measure_eq_iSup_isCompact m, hU.measure_eq_iSup_isCompact n]
    exact iSup_congr fun K => iSup_congr fun hsub => iSup_congr (hK K hsub)
  have : (m.restrict U).Regular := Measure.Regular.restrict_of_measure_ne_top (hmu ▸ hn)
  have : (n.restrict U).Regular := Measure.Regular.restrict_of_measure_ne_top hn
  apply Measure.OuterRegular.ext_isOpen
  intro V hV
  rw [Measure.restrict_apply' hU.measurableSet, Measure.restrict_apply' hU.measurableSet]
  have hVU := hV.inter hU
  rw [hVU.measure_eq_iSup_isCompact m, hVU.measure_eq_iSup_isCompact n]
  exact iSup_congr fun K => iSup_congr fun hsub =>
    iSup_congr (hK K (hsub.trans inter_subset_right))

/-- Construct a regular measure from compatible finite regular restrictions. -/
private theorem exists_regularMeasure_of_open_cover {ι : Type*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = univ)
    (localMeasure : ι → Measure X)
    (hfinite : ∀ i, IsFiniteMeasure (localMeasure i))
    (hregular : ∀ i, (localMeasure i).Regular)
    (hoverlap : ∀ i j, (localMeasure i).restrict (U i ∩ U j) =
      (localMeasure j).restrict (U i ∩ U j)) :
    ∃ m : Measure X, m.Regular ∧
      ∀ i, m.restrict (U i) = (localMeasure i).restrict (U i) := by
  classical
  have hpatch (K : Set X) (hK : IsCompact K) :
      ∃ m : Measure X, IsFiniteMeasure m ∧ ∀ i,
        m.restrict (K ∩ U i) = (localMeasure i).restrict (K ∩ U i) := by
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU (hcover ▸ subset_univ K)
    obtain ⟨m, hmfin, hm⟩ :=
      exists_finite_measure_patch (fun i => (hU i).measurableSet) localMeasure hfinite hoverlap s
    refine ⟨m, hmfin, fun i => ?_⟩
    have he : ∀ j ∈ s, m.restrict (U j ∩ U i) = (localMeasure i).restrict (U j ∩ U i) :=
      fun j hj => (Measure.restrict_congr_mono inter_subset_left (hm j hj)).trans (hoverlap j i)
    have h := (Measure.restrict_biUnion_finset_congr (s := s)).mpr he
    simp only [← iUnion_inter] at h
    exact Measure.restrict_congr_mono (inter_subset_inter_left _ hs) h
  choose patch hpatchfin hpatchEq using hpatch
  have hcompare {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L) :
      (patch K hK).restrict K = (patch L hL).restrict K := by
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU (hcover ▸ subset_univ K)
    have he : ∀ i ∈ s, ((patch K hK).restrict K).restrict (U i) =
        ((patch L hL).restrict K).restrict (U i) := by
      intro i _
      rw [Measure.restrict_restrict (hU i).measurableSet, Measure.restrict_restrict (hU i).measurableSet,
        inter_comm (U i), hpatchEq K hK i]
      exact (Measure.restrict_congr_mono (inter_subset_inter_left _ hKL)
        (hpatchEq L hL i)).symm
    have h := (Measure.restrict_biUnion_finset_congr (s := s)).mpr he
    have hr := Measure.restrict_congr_mono hs h
    simpa only [Measure.restrict_restrict_of_subset (μ := patch K hK) Subset.rfl,
      Measure.restrict_restrict_of_subset (μ := patch L hL) Subset.rfl] using hr
  let I (f : C_c(X, ℝ)) := ∫ x, f x ∂patch (tsupport f) f.hasCompactSupport
  have hI (f : C_c(X, ℝ)) {K : Set X} (hK : IsCompact K) (hfK : tsupport f ⊆ K) :
      I f = ∫ x, f x ∂patch K hK :=
    integral_eq_of_restrict_eq f (isClosed_tsupport _).measurableSet Subset.rfl
      (hcompare f.hasCompactSupport hK hfK)
  let J : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := I
      map_add' := fun f g => by
        let K := tsupport f ∪ tsupport g
        have hK : IsCompact K := f.hasCompactSupport.union g.hasCompactSupport
        let : IsFiniteMeasure (patch K hK) := hpatchfin K hK
        have hfg : tsupport (f + g : C_c(X, ℝ)) ⊆ K := by
          intro x
          contrapose!
          intro hx
          apply notMem_tsupport_iff_eventuallyEq.mpr
          have hf := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (Or.inl h) : x ∉ tsupport f)
          have hg := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (Or.inr h) : x ∉ tsupport g)
          filter_upwards [hf, hg] with y hyf hyg
          change f y + g y = 0
          simp [show f y = 0 from hyf, show g y = 0 from hyg]
        rw [hI (f + g) hK hfg, hI f hK subset_union_left, hI g hK subset_union_right]
        exact integral_add f.integrable g.integrable
      map_smul' := fun a f => by
        rw [hI (a • f) f.hasCompactSupport]
        · exact integral_smul a f
        · exact tsupport_smul_subset_right (fun _ => a) f }
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    ⟨J, fun f g hfg => by
      change J f ≤ J g
      rw [← sub_nonneg, ← map_sub]
      exact integral_nonneg (fun x => sub_nonneg.mpr (hfg x))⟩
  let m := RealRMK.rieszMeasure Λ
  have : m.Regular := RealRMK.regular_rieszMeasure _
  refine ⟨m, inferInstance, fun i => ?_⟩
  let : (localMeasure i).Regular := hregular i
  let : IsFiniteMeasure (localMeasure i) := hfinite i
  apply restrict_eq_of_local_integral (hU i) (measure_ne_top _ _)
  intro f hf
  change (∫ x, f x ∂RealRMK.rieszMeasure Λ) = _
  rw [RealRMK.integral_rieszMeasure]
  change I f = _
  apply integral_eq_of_restrict_eq f (isClosed_tsupport _).measurableSet Subset.rfl
  have hr := hpatchEq (tsupport f) f.hasCompactSupport i
  rwa [inter_eq_left.mpr hf] at hr

/-- Control the total mass of a continuous nonnegative density by its mass
on compact sets, even when the underlying regular measure is not sigma-finite. -/
private theorem withDensity_enorm_univ_le_of_compacts (m : Measure X) [m.Regular]
    {f : X → ℂ} (hf : Continuous f) (C : ℝ≥0∞)
    (hcompact : ∀ K : Set X, IsCompact K → m.withDensity (fun x => ‖f x‖ₑ) K ≤ C) :
    m.withDensity (fun x => ‖f x‖ₑ) univ ≤ C := by
  let S : Set X := {x | 0 < ‖f x‖}
  have hS : IsOpen S := isOpen_lt continuous_const hf.norm
  let e : S → X := Subtype.val
  have he := hS.isOpenEmbedding_subtypeVal
  let n := m.comap e
  let : LocallyCompactSpace S := hS.locallyCompactSpace
  let : n.Regular := Measure.Regular.comap' m he
  let w := m.withDensity (fun x => ‖f x‖ₑ)
  let w' := n.withDensity (fun x => ENNReal.ofReal ‖f (e x)‖)
  have : w'.Regular := D11.Ch21.ModularWeightRadon.WeightedRegularity.regular
    (hf.comp continuous_subtype_val).norm (fun x => x.2)
  have hpres : MeasurePreserving e n (m.restrict S) :=
    ⟨he.measurableEmbedding.measurable, map_comap_subtype_coe hS.measurableSet m⟩
  have hz : w Sᶜ = 0 := by
    rw [withDensity_apply _ hS.measurableSet.compl, ← lintegral_indicator hS.measurableSet.compl]
    have hzero : Sᶜ.indicator (fun x => ‖f x‖ₑ) = 0 := by
      funext x
      by_cases hx : x ∈ Sᶜ
      · rw [indicator_of_mem hx, Pi.zero_apply, enorm_eq_zero]
        exact norm_eq_zero.mp (le_antisymm (le_of_not_gt hx) (norm_nonneg _))
      · simp [indicator_of_notMem hx]
    simp [hzero]
  have huw : w univ = w S := by
    rw [← measure_add_measure_compl hS.measurableSet, hz, add_zero]
  have hcalc (A : Set S) (hA : MeasurableSet A) : w' A = w (e '' A) := by
    have hEA : MeasurableSet (e '' A) := he.measurableEmbedding.measurableSet_image.mpr hA
    rw [withDensity_apply _ hA, withDensity_apply _ hEA]
    simp only [ofReal_norm]
    rw [hpres.setLIntegral_comp_emb he.measurableEmbedding (fun x => ‖f x‖ₑ) A,
      Measure.restrict_restrict_of_subset]
    rintro _ ⟨a, _, rfl⟩
    exact a.2
  have hImage : e '' univ = S := by
    rw [Set.image_univ]
    exact Subtype.range_val
  rw [huw, ← hImage, ← hcalc _ MeasurableSet.univ,
    isOpen_univ.measure_eq_iSup_isCompact w']
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
  rw [hcalc K hK.measurableSet]
  exact hcompact _ (hK.image continuous_subtype_val)

end Gluing

section GlobalDensities

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

/-- Local weighted identities extend to global finite complex measures. -/
private theorem global_density_of_restrict {ι : Type*}
    (m : Measure X) [m.Regular] (ν : ComplexMeasure X) [ν.variation.Regular]
    {f : X → ℂ} (hf : Continuous f)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = univ)
    (hloc : ∀ i, Integrable f (m.restrict (U i)) ∧
      ν.restrict (U i) = (m.restrict (U i)).withDensityᵥ f) :
    Integrable f m ∧ ν = m.withDensityᵥ f := by
  let w := m.withDensity (fun x => ‖f x‖ₑ)
  let v := ν.variation
  have : IsFiniteMeasure v := D11.Ch14.TotalVariation.complex_finite ν
  have hlocw (i : ι) : v.restrict (U i) = w.restrict (U i) := by
    have h := congrArg VectorMeasure.variation (hloc i).2
    rwa [VectorMeasure.variation_restrict (hU i).measurableSet,
      Measure.variation_withDensityᵥ (hloc i).1, ← restrict_withDensity (hU i).measurableSet] at h
  have hcomp (K : Set X) (hK : IsCompact K) : v K = w K := by
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU (hcover ▸ subset_univ K)
    have h := (Measure.restrict_biUnion_finset_congr (s := s)).mpr (fun i _ => hlocw i)
    simpa only [Measure.restrict_eq_self _ hs] using congrArg (fun p : Measure X => p K) h
  have hwle : w univ ≤ v univ :=
    withDensity_enorm_univ_le_of_compacts m hf _ (fun K hK =>
      (hcomp K hK).ge.trans (measure_mono (subset_univ K)))
  have hInt : Integrable f m := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    have hwint : w univ = ∫⁻ x, ‖f x‖ₑ ∂m := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [hasFiniteIntegral_iff_enorm, ← hwint]
    exact hwle.trans_lt (measure_lt_top v _)
  have hvw : v ≤ w := by
    intro E
    rw [← measure_toMeasurable (μ := w) E]
    refine (measure_mono (subset_toMeasurable w E)).trans ?_
    rw [(measurableSet_toMeasurable w E).measure_eq_iSup_isCompact_of_ne_top
      (measure_ne_top v _)]
    exact iSup_le (fun K => iSup_le (fun hKE => iSup_le (fun hK =>
      (hcomp K hK).le.trans (measure_mono hKE))))
  have hvwEq : v = w := Measure.eq_of_le_of_measure_univ_eq hvw ((hvw univ).antisymm hwle)
  let δ := ν - m.withDensityᵥ f
  have hδle : δ.variation ≤ v + v := by
    dsimp only [δ, v]
    apply VectorMeasure.variation_sub_le.trans
    rw [Measure.variation_withDensityᵥ hInt]
    change v + w ≤ v + v
    rw [← hvwEq]
  have : δ.variation.Regular :=
    (D11.Ch18.isRadon_iff_regular _).mp
      (D11.Ch19.finite_radon_of_le (v + v) _ ((D11.Ch18.isRadon_iff_regular _).mpr inferInstance) hδle)
  have hδ (i : ι) : δ.variation.restrict (U i) = 0 := by
    rw [← VectorMeasure.variation_restrict (hU i).measurableSet]
    dsimp only [δ]
    rw [VectorMeasure.restrict_sub, restrict_withDensityVec _ hInt (hU i).measurableSet,
      (hloc i).2, sub_self, VectorMeasure.variation_zero]
  have hzero : δ.variation = 0 :=
    regularMeasure_ext_on_cover hU hcover (fun i => by simpa using hδ i)
  exact ⟨hInt, sub_eq_zero.mp (VectorMeasure.variation_eq_zero.mp hzero)⟩

end GlobalDensities

private theorem map_withDensityVec {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) {e : X → Y} (he : MeasurableEmbedding e) {f : Y → ℂ}
    (hf : Integrable (f ∘ e) m) :
    (m.withDensityᵥ (f ∘ e)).map e = (m.map e).withDensityᵥ f := by
  ext s hs : 1
  rw [VectorMeasure.map_apply _ he.measurable hs, withDensityᵥ_apply hf (he.measurable hs),
    withDensityᵥ_apply (he.integrable_map_iff.mpr hf) hs, he.restrict_map, he.integral_map]
  rfl

section Fourier

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

local notation "D" => PontryaginDual G

private theorem integrableConvolutionSquare
    (hcc : convolutionSquareContinuousCompactProp.{u}) (h : C_c(G, ℂ)) :
    Integrable (convolutionSquareValue μ h) μ := by
  obtain ⟨hcont, hcomp, _⟩ := hcc μ h
  exact hcont.integrable_of_hasCompactSupport hcomp

private theorem exists_convolutionSquare_inverseComplex
    (hcc : convolutionSquareContinuousCompactProp.{u})
    (hrep : convolutionSquareRepresentingMeasureProp.{u}) (h : C_c(G, ℂ)) :
    ∃ (ν : Measure D) (_ : IsFiniteMeasure ν),
      ν.Regular ∧ convolutionSquareValue μ h = inversePositive ν ∧
        isComplexRadon (measureToComplex ν) ∧
        convolutionSquareValue μ h = inverseComplex (measureToComplex ν) ∧
        Integrable (inverseComplex (measureToComplex ν)) μ := by
  obtain ⟨ν, hfin, hreg, heq, _⟩ := hrep μ h
  let : IsFiniteMeasure ν := hfin
  let : ν.Regular := hreg
  have heq' : convolutionSquareValue μ h = inverseComplex (measureToComplex ν) :=
    heq.trans (inverseComplex_ofMeasure ν).symm
  exact ⟨ν, hfin, hreg, heq, isComplexRadon_ofMeasure ν, heq',
    heq' ▸ integrableConvolutionSquare μ hcc h⟩

theorem convolutionSquare_initialInversion_conditional
    (hcc : convolutionSquareContinuousCompactProp.{u})
    (hrep : convolutionSquareRepresentingMeasureProp.{u}) :
    Specs.FourierAN06.LCA.convolutionSquareInitialInversionProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ m hm h
  obtain ⟨ν, hfin, hreg, heq, hrad, hc, hint⟩ :=
    exists_convolutionSquare_inverseComplex μ hcc hrep h
  let : IsFiniteMeasure ν := hfin
  change IsCompatibleDualHaar μ m at hm
  obtain ⟨hI, hν⟩ := hm.2.2 (measureToComplex ν) hrad hint
  refine ⟨integrableConvolutionSquare μ hcc h, ν, hfin, hreg, heq, ?_, ?_⟩
  · rw [← hc] at hI
    exact hI
  · rw [← hc] at hν
    exact hν

open private norm_fourierIntegral_le_l1 regular_variation_of_isComplexRadon
  inverseComplex_withDensity withDensity_rnDeriv_variation integrable_mul_of_bound
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.RepresentingMeasures

/-- The density identity before translation invariance is imposed. -/
private def InitialInversion (m : Measure D) : Prop :=
  ∀ ν : ComplexMeasure D, isComplexRadon ν → Integrable (inverseComplex ν) μ →
    Integrable (fourierIntegral μ (inverseComplex ν)) m ∧
      ν = m.withDensityᵥ (fourierIntegral μ (inverseComplex ν))

/-- A finite positive Fourier–Stieltjes representative and a lower
bound for its Fourier transform on the associated open patch. -/
private structure PositiveFourierPatch where
  positiveMeasure : Measure D
  finite : IsFiniteMeasure positiveMeasure
  regular : positiveMeasure.Regular
  integrableInverse : Integrable (inverseComplex (measureToComplex positiveMeasure)) μ
  realFourier : ∀ χ, fourierIntegral μ (inverseComplex (measureToComplex positiveMeasure)) χ =
    ((fourierIntegral μ (inverseComplex (measureToComplex positiveMeasure)) χ).re : ℂ)
  lowerBound : ℝ
  lowerBound_pos : 0 < lowerBound

namespace PositiveFourierPatch

variable {μ} (P : PositiveFourierPatch μ)

attribute [local instance] PositiveFourierPatch.finite PositiveFourierPatch.regular

private def transform : D → ℂ :=
  fourierIntegral μ (inverseComplex (measureToComplex P.positiveMeasure))

private def carrier : Set D := {χ | P.lowerBound < (P.transform χ).re}

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
private theorem transform_continuous : Continuous P.transform :=
  continuous_fourierIntegral μ P.integrableInverse

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
private theorem carrier_open : IsOpen P.carrier :=
  isOpen_lt continuous_const (Complex.continuous_re.comp P.transform_continuous)

private def reciprocal (χ : D) : ℝ≥0∞ :=
  ENNReal.ofReal ((max P.lowerBound (P.transform χ).re)⁻¹)

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
private theorem reciprocal_measurable : Measurable P.reciprocal :=
  ((measurable_const.max (Complex.continuous_re.comp P.transform_continuous).measurable).inv).ennreal_ofReal

private def quotient : Measure D := (P.positiveMeasure.restrict P.carrier).withDensity P.reciprocal

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.Regular] in
private theorem quotient_le :
    P.quotient ≤ (ENNReal.ofReal P.lowerBound⁻¹) • P.positiveMeasure := by
  let C := ENNReal.ofReal P.lowerBound⁻¹
  have h : P.quotient ≤ C • P.positiveMeasure.restrict P.carrier := by
    rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun χ => ENNReal.ofReal_le_ofReal
      (inv_anti₀ P.lowerBound_pos (le_max_left P.lowerBound (P.transform χ).re)))
  refine h.trans (fun s => ?_)
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  gcongr
  exact Measure.restrict_le_self (μ := P.positiveMeasure)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.Regular] in
private theorem quotient_finite : IsFiniteMeasure P.quotient := by
  let : IsFiniteMeasure ((ENNReal.ofReal P.lowerBound⁻¹) • P.positiveMeasure) :=
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  exact isFiniteMeasure_of_le _ P.quotient_le

omit [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
private theorem quotient_regular : P.quotient.Regular := by
  let M := (ENNReal.ofReal P.lowerBound⁻¹) • P.positiveMeasure
  let : IsFiniteMeasure M := ⟨by
    rw [show M univ = ENNReal.ofReal P.lowerBound⁻¹ * P.positiveMeasure univ from rfl]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  let : M.Regular := Measure.Regular.smul ENNReal.ofReal_ne_top
  exact (D11.Ch18.isRadon_iff_regular _).mp
    (D11.Ch19.finite_radon_of_le M _ ((D11.Ch18.isRadon_iff_regular _).mpr inferInstance)
      P.quotient_le)

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
private theorem quotient_restrict : P.quotient.restrict P.carrier = P.quotient := by
  rw [quotient, restrict_withDensity P.carrier_open.measurableSet,
    Measure.restrict_restrict_of_subset Subset.rfl]

private theorem local_density (ν : ComplexMeasure D) (hν : isComplexRadon ν)
    (hνInt : Integrable (inverseComplex ν) μ) :
    let F := fourierIntegral μ (inverseComplex ν)
    Integrable F P.quotient ∧ ν.restrict P.carrier = P.quotient.withDensityᵥ F := by
  intro F
  have hcross := representing_measures μ ν (measureToComplex P.positiveMeasure)
    hν (isComplexRadon_ofMeasure _) hνInt P.integrableInverse
  have hreal : P.transform = fun χ => (↑(P.transform χ).re : ℂ) :=
    funext P.realFourier
  change complexDensity (measureToComplex P.positiveMeasure) F =
    complexDensity ν P.transform at hcross
  rw [hreal] at hcross
  refine restrict_eq_withDensity_of_cross P.positiveMeasure ν
    (continuous_fourierIntegral μ hνInt).measurable ⟨_, norm_fourierIntegral_le_l1 μ _⟩
    (Complex.continuous_re.comp P.transform_continuous).measurable ?_
    P.carrier_open.measurableSet P.lowerBound_pos (fun χ hχ => hχ.le) hcross
  refine ⟨∫ x, ‖inverseComplex (measureToComplex P.positiveMeasure) x‖ ∂μ, fun χ => ?_⟩
  exact (Complex.abs_re_le_norm (P.transform χ)).trans
    (norm_fourierIntegral_le_l1 μ (inverseComplex (measureToComplex P.positiveMeasure)) χ)

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
private theorem determine_restriction (m : Measure D) {s : Set D}
    (hs : MeasurableSet s) (hsP : s ⊆ P.carrier)
    (hint : Integrable P.transform (m.restrict s))
    (heq : (measureToComplex P.positiveMeasure).restrict s =
      (m.restrict s).withDensityᵥ P.transform) :
    m.restrict s = P.quotient.restrict s := by
  have hv := congrArg VectorMeasure.variation heq
  rw [VectorMeasure.variation_restrict hs, variation_measureToComplex,
    Measure.variation_withDensityᵥ hint] at hv
  rw [quotient, restrict_withDensity hs, Measure.restrict_restrict_of_subset hsP, hv,
    ← withDensity_mul _ P.transform_continuous.enorm.measurable P.reciprocal_measurable]
  have hAE : ((fun χ => ‖P.transform χ‖ₑ) * P.reciprocal) =ᵐ[m.restrict s] 1 := by
    refine (ae_restrict_iff' hs).2 (.of_forall fun χ hχ => ?_)
    have ha : 0 < (P.transform χ).re := P.lowerBound_pos.trans (hsP hχ)
    have hn : ‖P.transform χ‖ = (P.transform χ).re := by
      calc
        ‖P.transform χ‖ = ‖((P.transform χ).re : ℂ)‖ :=
          congrArg norm (P.realFourier χ)
        _ = _ := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
    change ‖P.transform χ‖ₑ * ENNReal.ofReal ((max P.lowerBound (P.transform χ).re)⁻¹) = 1
    have hq : max P.lowerBound (P.transform χ).re = (P.transform χ).re :=
      max_eq_right (hsP hχ).le
    rw [hq, ← ofReal_norm, hn, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
  exact ((withDensity_congr_ae hAE).trans withDensity_one).symm

private theorem quotient_agree (Q : PositiveFourierPatch μ) :
    P.quotient.restrict (P.carrier ∩ Q.carrier) =
      Q.quotient.restrict (P.carrier ∩ Q.carrier) := by
  have hs := P.carrier_open.measurableSet.inter Q.carrier_open.measurableSet
  have h := P.local_density (measureToComplex Q.positiveMeasure)
    (isComplexRadon_ofMeasure _) Q.integrableInverse
  apply Q.determine_restriction P.quotient hs inter_subset_right h.1.restrict
  have hr := congrArg (fun η : ComplexMeasure D => η.restrict (P.carrier ∩ Q.carrier)) h.2
  rwa [VectorMeasure.restrict_restrict _ hs P.carrier_open.measurableSet,
    inter_eq_left.mpr (inter_subset_left : P.carrier ∩ Q.carrier ⊆ P.carrier),
    restrict_withDensityVec _ h.1 hs] at hr

end PositiveFourierPatch

private theorem exists_positiveFourierPatch
    (hcc : convolutionSquareContinuousCompactProp.{u})
    (hrep : convolutionSquareRepresentingMeasureProp.{u})
    (hpos : existsFourierConvolutionSquarePositiveProp.{u})
    (hfour : fourierConvolutionSquareProp.{u}) (χ : D) :
    ∃ P : PositiveFourierPatch μ, χ ∈ P.carrier := by
  obtain ⟨h, hposh⟩ := hpos μ χ
  obtain ⟨p, hfin, hreg, _, _, he, hInt⟩ :=
    exists_convolutionSquare_inverseComplex μ hcc hrep h
  let : IsFiniteMeasure p := hfin
  have hpos' : 0 < (fourierIntegral μ (inverseComplex (measureToComplex p)) χ).re := by
    rw [← he]
    exact hposh
  have hfour' (ξ : D) : fourierIntegral μ (inverseComplex (measureToComplex p)) ξ =
      ((fourierIntegral μ (inverseComplex (measureToComplex p)) ξ).re : ℂ) := by
    rw [← he]
    have hh : fourierIntegral μ (convolutionSquareValue μ h) ξ =
        (‖fourierIntegral μ h ξ‖ ^ 2 : ℝ) := hfour μ h ξ
    rw [hh, Complex.ofReal_re]
  refine ⟨⟨p, hfin, hreg, hInt, hfour', _, half_pos hpos'⟩, ?_⟩
  exact half_lt_self hpos'

private theorem exists_regular_initialInversion
    (P : D → PositiveFourierPatch μ) (hP : ∀ χ, χ ∈ (P χ).carrier) :
    ∃ m : Measure D, m.Regular ∧ InitialInversion μ m := by
  have hCov : (⋃ χ, (P χ).carrier) = univ :=
    eq_univ_of_forall fun χ => mem_iUnion.mpr ⟨χ, hP χ⟩
  obtain ⟨m, hm, hmLoc⟩ :=
    exists_regularMeasure_of_open_cover (fun χ => (P χ).carrier)
      (fun χ => (P χ).carrier_open) hCov (fun χ => (P χ).quotient)
      (fun χ => (P χ).quotient_finite) (fun χ => (P χ).quotient_regular)
      (fun χ ξ => (P χ).quotient_agree (P ξ))
  let : m.Regular := hm
  refine ⟨m, hm, fun ν hν hInt => ?_⟩
  have : ν.variation.Regular := regular_variation_of_isComplexRadon ν hν
  apply global_density_of_restrict m ν (continuous_fourierIntegral μ hInt)
    (fun χ => (P χ).carrier) (fun χ => (P χ).carrier_open) hCov
  intro χ
  rw [hmLoc χ, (P χ).quotient_restrict]
  exact (P χ).local_density ν hν hInt

omit [μ.IsHaarMeasure] in
private theorem regular_initialInversion_unique
    (P : D → PositiveFourierPatch μ) (hP : ∀ χ, χ ∈ (P χ).carrier)
    (m n : Measure D) [m.Regular] [n.Regular]
    (hm : InitialInversion μ m) (hn : InitialInversion μ n) : m = n := by
  have hCov : (⋃ χ, (P χ).carrier) = univ :=
    eq_univ_of_forall fun χ => mem_iUnion.mpr ⟨χ, hP χ⟩
  have hlocal (a : Measure D) (ha : InitialInversion μ a) (χ : D) :
      a.restrict (P χ).carrier = (P χ).quotient.restrict (P χ).carrier := by
    let W := P χ
    let : IsFiniteMeasure W.positiveMeasure := W.finite
    let : W.positiveMeasure.Regular := W.regular
    obtain ⟨hI, hE⟩ := ha (measureToComplex W.positiveMeasure)
      (isComplexRadon_ofMeasure _) W.integrableInverse
    have hEq := congrArg (fun ν : ComplexMeasure D => ν.restrict W.carrier) hE
    rw [restrict_withDensityVec _ hI W.carrier_open.measurableSet] at hEq
    exact W.determine_restriction a W.carrier_open.measurableSet Subset.rfl hI.restrict hEq
  exact regularMeasure_ext_on_cover (fun χ => (P χ).carrier_open) hCov
    (fun χ => (hlocal m hm χ).trans (hlocal n hn χ).symm)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem inverseComplex_map_mulLeft (ν : ComplexMeasure D) (γ : D) (x : G) :
    inverseComplex (ν.map (Homeomorph.mulLeft γ)) x = characterEval x γ * inverseComplex ν x := by
  let e : D ≃ₜ D := Homeomorph.mulLeft γ
  let v := ν.variation
  let d := ν.rnDeriv v
  let g := d ∘ e.symm
  have hd : Integrable d v := ν.integrable_rnDeriv _
  have hν : v.withDensityᵥ d = ν := withDensity_rnDeriv_variation ν
  have hg : g ∘ e = d := funext fun ξ => by simp [g, Function.comp_def]
  have hg' : Integrable (g ∘ e) v := hg ▸ hd
  have he := e.measurableEmbedding
  have hgd : Integrable g (v.map e) := he.integrable_map_iff.mpr hg'
  have hmap : ν.map e = (v.map e).withDensityᵥ g := by
    rw [← map_withDensityVec v he hg', hg, hν]
  change inverseComplex (ν.map e) x = _
  rw [hmap, inverseComplex_withDensity _ hgd, he.integral_map, ← hν,
    inverseComplex_withDensity _ hd, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun ξ => by
    have hγξ : characterEval x (e ξ) = characterEval x γ * characterEval x ξ := by
      change ((γ x * ξ x : Circle) : ℂ) = (γ x : ℂ) * (ξ x : ℂ)
      exact Circle.coe_mul _ _
    have hgξ : g (e ξ) = d ξ := congrFun hg ξ
    dsimp only
    rw [hγξ, hgξ, mul_assoc]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.Regular] in
private theorem fourierIntegral_modulation (f : G → ℂ) (γ : D) :
    fourierIntegral μ (fun x => characterEval x γ * f x) =
      fun ξ => fourierIntegral μ f (γ⁻¹ * ξ) := by
  funext ξ
  unfold fourierIntegral
  apply integral_congr_ae
  exact .of_forall fun x => by
    have hξ : (((γ⁻¹ * ξ) x : Circle) : ℂ) = conj (γ x : ℂ) * (ξ x : ℂ) := by
      change (((γ x)⁻¹ * ξ x : Circle) : ℂ) = _
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
    change (γ x : ℂ) * f x * conj (ξ x : ℂ) = f x * conj (((γ⁻¹ * ξ) x : Circle) : ℂ)
    simp only [hξ, map_mul, starRingEnd_apply, star_star]
    ring

omit [T2Space G] [μ.IsHaarMeasure] [μ.Regular] in
private theorem initialInversion_map_mulLeft (m : Measure D) (hm : InitialInversion μ m)
    (γ : D) : InitialInversion μ (m.map (Homeomorph.mulLeft γ)) := by
  intro ν hν hνInt
  let e : D ≃ₜ D := Homeomorph.mulLeft γ
  let η := ν.map e.symm
  have hη : isComplexRadon η := by
    have : ν.variation.Regular := regular_variation_of_isComplexRadon ν hν
    apply (D11.Ch19.complexRadon_iff_variation η).mpr
    apply (D11.Ch18.isRadon_iff_regular _).mpr
    change (ν.map e.symm).variation.Regular
    rw [e.symm.measurableEmbedding.variation_map]
    exact Measure.Regular.map e.symm
  have hInv : inverseComplex η = fun x => characterEval x γ⁻¹ * inverseComplex ν x := by
    funext x
    change inverseComplex (ν.map (Homeomorph.mulLeft γ).symm) x = _
    rw [Homeomorph.mulLeft_symm, inverseComplex_map_mulLeft]
  have hηInt : Integrable (inverseComplex η) μ := by
    rw [hInv]
    apply integrable_mul_of_bound hνInt
      (Continuous.aestronglyMeasurable (by
        change Continuous (fun x : G => ((γ⁻¹ : D) x : ℂ))
        exact continuous_subtype_val.comp (map_continuous (γ⁻¹ : D))))
      (fun x => (norm_characterEval x γ⁻¹).le)
  have hFourier : fourierIntegral μ (inverseComplex η) =
      fourierIntegral μ (inverseComplex ν) ∘ e := by
    rw [hInv, fourierIntegral_modulation]
    simp only [inv_inv]
    rfl
  obtain ⟨hInt, hηEq⟩ := hm η hη hηInt
  rw [hFourier] at hInt hηEq
  have hmapback : η.map e = ν := by
    ext s hs : 1
    rw [VectorMeasure.map_apply _ e.continuous.measurable hs]
    change ν.map e.symm (e ⁻¹' s) = ν s
    rw [VectorMeasure.map_apply _ e.symm.continuous.measurable (e.continuous.measurable hs)]
    congr 1
    ext ξ
    simp
  refine ⟨e.measurableEmbedding.integrable_map_iff.mpr hInt, ?_⟩
  exact hmapback.symm.trans ((congrArg (fun θ : ComplexMeasure D => θ.map e) hηEq).trans
    (map_withDensityVec m e.measurableEmbedding hInt))

theorem existsUnique_compatibleDualHaar_conditional
    (hcc : convolutionSquareContinuousCompactProp.{u})
    (hrep : convolutionSquareRepresentingMeasureProp.{u})
    (hpos : existsFourierConvolutionSquarePositiveProp.{u})
    (hfour : fourierConvolutionSquareProp.{u}) :
    Specs.FourierAN06.LCA.existsUniqueCompatibleDualHaarProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _
  classical
  choose P hP using exists_positiveFourierPatch μ hcc hrep hpos hfour
  obtain ⟨m, hreg, hInv⟩ := exists_regular_initialInversion μ P hP
  let : m.Regular := hreg
  have : m.IsMulLeftInvariant := ⟨fun γ => by
    let e : PontryaginDual G ≃ₜ PontryaginDual G := Homeomorph.mulLeft γ
    let : (m.map e).Regular := Measure.Regular.map e
    exact regular_initialInversion_unique μ P hP (m.map e) m
      (initialInversion_map_mulLeft μ m hInv γ) hInv⟩
  have hm0 : m ≠ 0 := by
    intro h0
    let W := P 1
    let : IsFiniteMeasure W.positiveMeasure := W.finite
    let : W.positiveMeasure.Regular := W.regular
    have h := (hInv (measureToComplex W.positiveMeasure)
      (isComplexRadon_ofMeasure _) W.integrableInverse).2
    rw [h0] at h
    have hZeroDensity : (0 : Measure (PontryaginDual G)).withDensityᵥ W.transform = 0 := by
      ext s hs : 1
      rw [withDensityᵥ_apply (integrable_zero_measure (f := W.transform)) hs,
        Measure.restrict_zero, integral_zero_measure, zero_apply]
    have hp0 : W.positiveMeasure = 0 := by
      rw [← variation_measureToComplex W.positiveMeasure, h.trans hZeroDensity,
        VectorMeasure.variation_zero]
    have hInvZero : inverseComplex (measureToComplex W.positiveMeasure) = 0 := by
      rw [inverseComplex_ofMeasure]
      funext x
      change (∫ χ, characterEval x χ ∂W.positiveMeasure) = 0
      rw [hp0, integral_zero_measure]
    have hz : fourierIntegral μ (inverseComplex (measureToComplex W.positiveMeasure)) 1 = 0 := by
      rw [hInvZero]
      simp [AN06.Groups.fourierIntegral]
    exact (show W.lowerBound < (W.transform 1).re from hP 1).not_ge
      (by change (fourierIntegral μ (inverseComplex (measureToComplex W.positiveMeasure)) 1).re ≤ _
          rw [hz, Complex.zero_re]
          exact W.lowerBound_pos.le)
  obtain ⟨K, hK, hK0⟩ := Measure.Regular.exists_isCompact_not_null.mpr hm0
  let : m.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact K hK hK0
  have hHaar : m.IsHaarMeasure :=
    { toIsOpenPosMeasure := inferInstance
      toIsFiniteMeasureOnCompacts := inferInstance }
  have hCompatible : IsCompatibleDualHaar μ m := ⟨hHaar, hreg, hInv⟩
  refine ⟨m, hCompatible, fun n hn => ?_⟩
  change IsCompatibleDualHaar μ n at hn
  let : n.Regular := hn.2.1
  exact regular_initialInversion_unique μ P hP n m hn.2.2 hInv

end Fourier

end FourierAN06.LCA

universe v8_closure_5fa8bcba8ca975ea_u0
theorem _root_.«FourierAN06».«LCA».«convolutionSquare_initialInversion» : _root_.«Specs».«FourierAN06».«LCA».«convolutionSquareInitialInversionProp».{v8_closure_5fa8bcba8ca975ea_u0} :=
  @_root_.«FourierAN06».«LCA».«convolutionSquare_initialInversion_conditional».{v8_closure_5fa8bcba8ca975ea_u0} (@_root_.«FourierAN06».«LCA».«convolutionSquare_continuous_compact».{v8_closure_5fa8bcba8ca975ea_u0}) (@_root_.«FourierAN06».«LCA».«convolutionSquare_representingMeasure».{v8_closure_5fa8bcba8ca975ea_u0})
theorem _root_.«FourierAN06».«LCA».«existsUnique_compatibleDualHaar» : _root_.«Specs».«FourierAN06».«LCA».«existsUniqueCompatibleDualHaarProp».{v8_closure_5fa8bcba8ca975ea_u0} :=
  @_root_.«FourierAN06».«LCA».«existsUnique_compatibleDualHaar_conditional».{v8_closure_5fa8bcba8ca975ea_u0} (@_root_.«FourierAN06».«LCA».«convolutionSquare_continuous_compact».{v8_closure_5fa8bcba8ca975ea_u0}) (@_root_.«FourierAN06».«LCA».«convolutionSquare_representingMeasure».{v8_closure_5fa8bcba8ca975ea_u0}) (@_root_.«FourierAN06».«LCA».«exists_fourier_convolutionSquare_pos».{v8_closure_5fa8bcba8ca975ea_u0}) (@_root_.«FourierAN06».«LCA».«fourier_convolutionSquare».{v8_closure_5fa8bcba8ca975ea_u0})
