import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRealLine
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D01_04

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace A056.OT.Gap
open OTPotential

private def branch (x y : ℝ) : Prop :=
  (x < 0 ∧ y = x - 1) ∨ (0 < x ∧ y = x + 1) ∨ (x = 0 ∧ y ∈ Icc (-1) 1)

private lemma strong {x y : ℝ} (h : branch x y) (z : ℝ) :
    u x + y * (z - x) + (z - x)^2 / 2 ≤ u z := by
  unfold u
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩|⟨rfl,h₁,h₂⟩
  · rw [abs_of_neg h]
    linarith [neg_le_abs z]
  · rw [abs_of_pos h]
    linarith [le_abs_self z]
  · rw [abs_zero]
    rcases le_total 0 z with hz|hz
    · nlinarith [le_abs_self z]
    · nlinarith [neg_le_abs z]

private lemma support (x y : ℝ) : y ∈ subdifferential φ x ↔ branch x y := by
  simp only [subdifferential, mem_ofPred_eq, finiteDomain, φ,
    Real.inner_apply, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  constructor
  · intro h
    have ex : ∃ w, branch w y := by
      by_cases l : y < -1
      · exact ⟨y+1, Or.inl ⟨by linarith, by ring⟩⟩
      by_cases r : 1 < y
      · exact ⟨y-1, Or.inr (Or.inl ⟨by linarith, by ring⟩)⟩
      exact ⟨0, Or.inr (Or.inr ⟨rfl, le_of_not_gt l, le_of_not_gt r⟩)⟩
    obtain ⟨w,hw⟩ := ex
    have e : x = w := by
      by_contra hn
      nlinarith [strong hw x, h.2 w, sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    exact e.symm ▸ hw
  · intro h
    refine ⟨⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_⟩
    intro z
    linarith [strong h z, sq_nonneg (z-x)]

private lemma contact (x : ℝ) : T x ∈ subdifferential φ x := by
  rw [support]
  unfold T branch
  split_ifs with h
  · exact Or.inl ⟨h,rfl⟩
  rcases (le_of_not_gt h).eq_or_lt with he|he
  · subst x
    norm_num
  exact Or.inr (Or.inl ⟨he,rfl⟩)

private lemma proper : ProperConvex φ := by
  refine ⟨fun x => EReal.coe_ne_bot _, ⟨0,EReal.coe_ne_bot _,EReal.coe_ne_top _⟩, ?_⟩
  intro p hp q hq a b ha hb hab
  simp only [epigraph, mem_ofPred_eq, φ, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
  let x := a * p.1 + b * q.1
  have h (z : ℝ) : u x + T x * (z - x) ≤ u z := by
    linarith [strong ((support _ _).mp (contact x)) z, sq_nonneg (z-x)]
  calc
    u x = a * (u x + T x * (p.1-x)) + b * (u x + T x * (q.1-x)) := by
      have hx : x = a*p.1+b*q.1 := rfl
      linear_combination (T x * x - u x) * hab + T x * hx
    _ ≤ _ :=  add_le_add (mul_le_mul_of_nonneg_left ((h _).trans hp) ha)
      (mul_le_mul_of_nonneg_left ((h _).trans hq) hb)


private lemma image_formula (A : Set ℝ) (hA : MeasurableSet A) :
    MeasurableSet (subgradientImage φ A) ∧
    volume (subgradientImage φ A) = volume A + 2 * Measure.dirac 0 A := by
  let L := A ∩ Iio 0
  let R := A ∩ Ioi 0
  let M := (fun y : ℝ => y + 1) ⁻¹' L
  let P := (fun y : ℝ => y + -1) ⁻¹' R
  let G := {y : ℝ | 0 ∈ A ∧ y ∈ Icc (-1) 1}
  have hL : MeasurableSet L := hA.inter measurableSet_Iio
  have hR : MeasurableSet R := hA.inter measurableSet_Ioi
  have hM : MeasurableSet M := hL.preimage (by fun_prop)
  have hP : MeasurableSet P := hR.preimage (by fun_prop)
  have hG : MeasurableSet G := by
    by_cases ha : 0 ∈ A
    · rw [show G = Icc (-1) 1 by ext; simp [G,ha]]
      exact measurableSet_Icc
    · simp [G,ha]
  have e : subgradientImage φ A = M ∪ P ∪ G := by
    ext y
    simp only [subgradientImage, mem_iUnion, support, branch, M, P, L, R, G,
      mem_union, mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi, mem_ofPred_eq]
    constructor
    · rintro ⟨x,hx,⟨hl,rfl⟩|⟨hr,rfl⟩|⟨rfl,h⟩⟩
      · exact Or.inl (Or.inl (by simpa using And.intro hx hl))
      · exact Or.inl (Or.inr (by simpa using And.intro hx hr))
      · exact Or.inr ⟨hx,h⟩
    · rintro ((⟨ha,hl⟩|⟨ha,hr⟩)|⟨ha,h⟩)
      · exact ⟨_,ha,Or.inl ⟨hl,by ring⟩⟩
      · exact ⟨_,ha,Or.inr (Or.inl ⟨hr,by ring⟩)⟩
      · exact ⟨0,ha,Or.inr (Or.inr ⟨rfl,h⟩)⟩
  have d : Disjoint M P := by
    simp only [disjoint_left, M,P,L,R,mem_preimage,mem_inter_iff,mem_Iio,mem_Ioi]
    grind
  have dg : Disjoint (M ∪ P) G := by
    simp only [disjoint_left, M,P,L,R,G,mem_union,mem_ofPred_eq,mem_preimage,mem_inter_iff,
      mem_Iio,mem_Ioi,mem_Icc]
    grind
  have splitA : volume L + volume R = volume A := by
    have hd : Disjoint L R := by
      simp only [disjoint_left,L,R,mem_inter_iff,mem_Iio,mem_Ioi]
      grind
    have eq : L ∪ R = A \ {0} := by
      ext x
      simp only [L,R,mem_union,mem_inter_iff,mem_Iio,mem_Ioi,mem_sdiff,mem_singleton_iff]
      grind
    rw [← measure_union hd hR, eq, measure_sdiff_null (measure_singleton _)]
  rw [e]
  refine ⟨(hM.union hP).union hG, ?_⟩
  rw [measure_union dg hG, measure_union d hP, show volume M = volume L from
    measure_preimage_add_right volume 1 L, show volume P = volume R from
    measure_preimage_add_right volume (-1) R, splitA, Measure.dirac_apply' _ hA]
  by_cases ha : 0 ∈ A
  · have eg : G = Icc (-1) 1 := by ext; simp [G,ha]
    rw [eg, Real.volume_Icc]
    norm_num [indicator_of_mem ha]
  · have eg : G = ∅ := by ext; simp [G,ha]
    simp [eg,ha]

private lemma measT : Measurable T :=
  Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)

private lemma push (B : Set ℝ) (hB : MeasurableSet B) :
    volume (T ⁻¹' B ∩ source) = volume (B ∩ target) := by
  let A := (T ⁻¹' B ∩ source) \ {0}
  have ha : MeasurableSet A :=
    ((hB.preimage measT).inter measurableSet_Ioo).diff (measurableSet_singleton _)
  have e : subgradientImage φ A = B ∩ target := by
    ext y
    simp only [subgradientImage, mem_iUnion, support, branch, A, source, target, mem_sdiff,
      mem_singleton_iff, mem_inter_iff, mem_preimage, mem_union, mem_Ioo]
    constructor
    · rintro ⟨x,⟨⟨hb,hx⟩,hn⟩,⟨hl,rfl⟩|⟨hr,rfl⟩|⟨rfl,_⟩⟩
      · exact ⟨by simpa [T,hl] using hb,Or.inl (by constructor <;> linarith)⟩
      · exact ⟨by simpa [T,hr.not_gt] using hb,Or.inr (by constructor <;> linarith)⟩
      · contradiction
    · rintro ⟨hb,h|h⟩
      · refine ⟨y+1,⟨⟨?_,by constructor <;> linarith⟩,by linarith⟩,Or.inl ⟨by linarith,by ring⟩⟩
        simpa [T,show y+1<0 by linarith] using hb
      · refine ⟨y-1,⟨⟨?_,by constructor <;> linarith⟩,by linarith⟩,
          Or.inr (Or.inl ⟨by linarith,by ring⟩)⟩
        simpa [T,show ¬ y-1<0 by linarith] using hb
  rw [← e,(image_formula A ha).2,Measure.dirac_apply' _ ha,indicator_of_notMem
    (show (0 : ℝ) ∉ A by simp [A]),mul_zero,add_zero]
  exact (measure_sdiff_null (measure_singleton _)).symm


private lemma derivative (x : ℝ) (hx : x ≠ 0) : HasDerivAt u (T x) x := by
  have h : HasDerivAt (fun z : ℝ => z^2 / 2) x x := by
    convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
    norm_num
  rcases lt_or_gt_of_ne hx with hl|hr
  · rw [T, ite_eq_left hl]
    apply (h.sub (hasDerivAt_id' x)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hl] with z hz
    simp [u,abs_of_neg (show z < 0 from hz),sub_eq_add_neg]
  · rw [T, ite_eq_right hr.not_gt]
    apply (h.add (hasDerivAt_id' x)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with z hz
    simp [u,abs_of_pos (show 0 < z from hz)]

private lemma moment (μ : ProbabilityMeasure ℝ) (s : Set ℝ)
    (he : (μ : Measure ℝ) = uniform s) (hs : MeasurableSet s)
    (hb : ∀ x ∈ s, -2 ≤ x ∧ x ≤ 2) :
    Integrable (fun x => ‖x‖ ^ 2) (μ : Measure ℝ) ∧ HasFiniteMoment 2 μ := by
  have hm : (μ : Measure ℝ) ≪ volume.restrict s := by
    rw [he]
    exact Measure.smul_absolutelyContinuous
  have hi : Integrable (fun x => ‖x‖ ^ 2) (μ : Measure ℝ) := by
    refine (integrable_const (4:ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hm.ae_le (ae_restrict_mem hs)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,sq_abs]
    obtain ⟨h₁,h₂⟩ := hb x hx
    nlinarith
  refine ⟨hi,0,?_⟩
  simpa [dist_zero_left, Real.rpow_two] using hi

private lemma prob (s : Set ℝ) (h : volume s = 2) : IsProbabilityMeasure (uniform s) := by
  constructor
  rw [uniform,Measure.smul_apply,Measure.restrict_apply_univ,h,smul_eq_mul,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]


private lemma lsc : LowerSemicontinuous φ :=
  (continuous_coe_real_ereal.comp (show Continuous u by unfold u; fun_prop)).lowerSemicontinuous

private lemma opt (μ ν : ProbabilityMeasure ℝ)
    (hm : (μ : Measure ℝ) = uniform source) (hn : (ν : Measure ℝ) = uniform target) :
    IsOptimalMap cost μ ν T ∧
    (∀ S, IsOptimalMap cost μ ν S → S =ᵐ[(μ : Measure ℝ)] T) := by
  have ht : IsTransportMap μ ν T := by
    refine ⟨measT,ProbabilityMeasure.toMeasure_injective ?_⟩
    rw [ProbabilityMeasure.toMeasure_map,hm,hn]
    ext B hB
    rw [Measure.map_apply measT hB,uniform,uniform,Measure.smul_apply,Measure.smul_apply,
      Measure.restrict_apply (measT hB),Measure.restrict_apply hB,push B hB]
  obtain ⟨mi,mf⟩ := moment μ source hm measurableSet_Ioo (by
    intro x hx; obtain ⟨h,k⟩ := hx; constructor <;> linarith)
  obtain ⟨ni,nf⟩ := moment ν target hn (measurableSet_Ioo.union measurableSet_Ioo) (by
    intro x hx; rcases hx with ⟨h,k⟩|⟨h,k⟩ <;> constructor <;> linarith)
  have hg : ∀ᵐ z ∂(graphLaw μ T measT : Measure (ℝ × ℝ)), z.2 = T z.1 := by
    rw [graphLaw, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_id.prodMk measT).aemeasurable
      (measurableSet_eq_fun measurable_snd (measT.comp measurable_fst))).2
        (Filter.Eventually.of_forall fun _ => rfl)
  have ho : IsOptimalPlan cost μ ν (graphLaw μ T measT) := by
    refine RealLine.optimal_of_contact mi ni (graphLaw_mem_couplings ht) proper lsc ?_
    filter_upwards [hg] with z hz
    rw [hz]
    exact contact _
  have hac : (μ : Measure ℝ) ≪ volume := by
    rw [hm]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  obtain ⟨_,he,S,_,_,hu,_⟩ := RealLine.brenier mf nf hac
  have hc : IsCost cost := by
    have h : Continuous cost := continuous_coe_real_ereal.comp
      (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2)
    exact ⟨h.measurable,0,fun _ => EReal.coe_le_coe_iff.mpr
      (div_nonneg (sq_nonneg _) (by norm_num))⟩
  have hopt : IsOptimalMap cost μ ν T :=
    ⟨ht,(planCost_graphLaw hc μ measT).symm.trans (ho.2.trans he.symm)⟩
  exact ⟨hopt,fun R hr => (hu R hr).trans (hu T hopt).symm⟩

theorem exampleGap : Spec.exampleGap := by
  have hs : volume source = 2 := by norm_num [source,Real.volume_Ioo]
  have ht : volume target = 2 := by
    have hd : Disjoint (Ioo (-2 : ℝ) (-1)) (Ioo 1 2) := by
      simp only [disjoint_left,mem_Ioo]
      grind
    rw [target,measure_union hd measurableSet_Ioo,Real.volume_Ioo,Real.volume_Ioo]
    norm_num
  let μ : ProbabilityMeasure ℝ := ⟨uniform source,prob source hs⟩
  let ν : ProbabilityMeasure ℝ := ⟨uniform target,prob target ht⟩
  have hz : subdifferential φ 0 = Icc (-1) 1 := by
    ext y
    simp [support,branch]
  have hi : subgradientImage φ {0} = Icc (-1) 1 := by
    simp [subgradientImage,hz]
  have dis : Disjoint (Icc (-1 : ℝ) 1) target := by
    simp only [disjoint_left,mem_Icc,target,mem_union,mem_Ioo]
    grind
  refine ⟨⟨μ,ν,rfl,rfl,opt μ ν rfl rfl⟩,proper,lsc,derivative,hz,image_formula,?_,?_,?_⟩
  · rw [hi,Real.volume_Icc]
    norm_num
  · intro y hy
    exact indicator_of_notMem (disjoint_left.mp dis hy) _
  · rw [hi,uniform,Measure.smul_apply,Measure.restrict_apply measurableSet_Icc,
      dis.inter_eq,measure_empty,smul_zero]

end A056.OT.Gap
