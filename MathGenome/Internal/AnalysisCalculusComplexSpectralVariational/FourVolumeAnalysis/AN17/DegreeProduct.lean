import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CoordinateDegree
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DegreeProduct
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace FourVolumeAnalysis.AN17.Brouwer
open D04 Set MeasureTheory
open scoped ContDiff Topology
open private count_in_box from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C04_03

variable {m n k : ℕ} {F A : E m → E m} {G B : E n → E n}
  {U : Set (E m)} {V : Set (E n)} {y a : E m} {z b : E n}

private def regular (A : E m → E m) (U : Set (E m)) (a : E m) :=
  ∀ x ∈ U, A x = a → (fderiv ℝ A x).det ≠ 0

private lemma nearby (hf : admissible F U y) (hu : U.Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A a, approximation F U δ A → dist a y < δ → regular A U a →
      ∃ s : Finset (E m), (∀ x, x ∈ s ↔ x ∈ U ∧ A x = a) ∧
        (degree F U y : ℝ) = ∑ x ∈ s, Real.sign (fderiv ℝ A x).det := by
  classical
  by_cases hm : m = 0
  · subst m
    obtain ⟨x,hx⟩ := hu
    refine ⟨1,one_pos,fun A a _ _ _ => ⟨{x},?_,?_⟩⟩
    · intro t
      rw [Subsingleton.elim t x]
      simp [hx, Subsingleton.elim (A x) a]
    · rw [degree_conventions.2.2 rfl F U y hf ⟨x,hx⟩, Finset.sum_singleton,
        ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton]
      norm_num [Real.sign]
  have hn := Nat.one_le_iff_ne_zero.mpr hm
  have hd := div_pos (boundaryDistance_pos hf hn hu) (show (0:ℝ) < 4 by norm_num)
  obtain ⟨_,_,_,r,hr,_,hb⟩ := exists_testForm y hd
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
    (interior_mem_nhds.mpr (centeredBox_mem (y := y) hr))
  refine ⟨min ε _,lt_min hε hd,?_⟩
  intro A a hA ha h
  obtain ⟨hv,η,hη,hbnd⟩ := hA
  have hp : approximation F U (boundaryDistance F U y / 4) A :=
    ⟨hv,η,(lt_min_iff.mp hη).2,hbnd⟩
  obtain ⟨s,w,hw,he⟩ := count_in_box hf hn hu hp hr hb (z := a)
    (mem_interior_iff_mem_nhds.mp (hs (lt_min_iff.mp ha).1))
    (fun x hx he => (LinearMap.equivOfDetNeZero (fderiv ℝ A x).toLinearMap
      (h x hx he)).bijective)
  exact ⟨s.toFinset,fun x => s.mem_toFinset,(degree_integral hw).1.trans he⟩

private lemma chooseRegular (hf : admissible F U y) {δ : ℝ} (hd : 0 < δ) :
    ∃ A a, approximation F U δ A ∧ dist a y < δ ∧ regular A U a := by
  obtain ⟨A,W,ho,hs,hA,η,hη,hb⟩ :=
    smoothApproximation hf.2.1.isCompact_closure F hf.2.2.1 hd
  have hp : approximation F U δ A :=
    ⟨⟨W,ho,hs,hA⟩,η,hη,by simpa only [dist_eq_norm] using hb⟩
  by_cases hm : m = 0
  · subst m
    refine ⟨A,y,hp,by simpa,?_⟩
    intro x _ _
    rw [ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton]
    exact one_ne_zero
  let C := A '' {x ∈ closure U | (fderiv ℝ A x).det = 0}
  have hc : volume C = 0 := regularValuesEqualDimensions (Nat.one_le_iff_ne_zero.mpr hm)
    hf.2.1.isCompact_closure ho hs (hA.of_le (by simp))
  have ht : ¬ Metric.ball y δ ⊆ C := fun h =>
    (volume.measure_pos_of_mem_nhds (Metric.ball_mem_nhds y hd)).not_ge
      ((measure_mono h).trans_eq hc)
  obtain ⟨a,ha,hc'⟩ := Set.not_subset.mp ht
  exact ⟨A,a,hp,ha,fun x hx he h => hc' ⟨x,⟨subset_closure hx,h⟩,he⟩⟩

variable (S : (E m × E n) ≃L[ℝ] E k)

private lemma blockDet {x : E m} {t : E n} (hx : DifferentiableAt ℝ A x)
    (ht : DifferentiableAt ℝ B t) :
    (fderiv ℝ (S ∘ Prod.map A B ∘ S.symm) (S (x,t))).det =
      (fderiv ℝ A x).det * (fderiv ℝ B t).det := by
  let D := (fderiv ℝ A x).prodMap (fderiv ℝ B t)
  have h : HasFDerivAt (Prod.map A B) D (S.symm (S (x,t))) := by
    rw [S.symm_apply_apply]
    exact HasFDerivAt.prodMap (p := (x,t)) hx.hasFDerivAt ht.hasFDerivAt
  have hi : HasFDerivAt S.symm S.symm.toContinuousLinearMap (S (x,t)) :=
    S.symm.toContinuousLinearMap.hasFDerivAt
  have ho : HasFDerivAt S S.toContinuousLinearMap ((Prod.map A B ∘ S.symm) (S (x,t))) :=
    S.toContinuousLinearMap.hasFDerivAt
  rw [(ho.comp _ (h.comp _ hi)).fderiv]
  exact (LinearMap.det_conj D.toLinearMap S.toLinearEquiv).trans
    (LinearMap.det_prodMap (fderiv ℝ A x).toLinearMap (fderiv ℝ B t).toLinearMap)

private lemma approxProd {δ ε : ℝ} (he : 0 < ε)
    (hc : ∀ {p q}, dist p q < δ → dist (S p) (S q) < ε / 2)
    (hA : approximation F U δ A) (hB : approximation G V δ B) :
    approximation (S ∘ Prod.map F G ∘ S.symm) (S '' (U ×ˢ V)) ε
      (S ∘ Prod.map A B ∘ S.symm) := by
  obtain ⟨W,hw,hw',ha⟩ := hA.1
  obtain ⟨T,ht,ht',hb⟩ := hB.1
  have hcl : S '' closure (U ×ˢ V) = closure (S '' (U ×ˢ V)) :=
    S.toHomeomorph.image_closure _
  unfold approximation
  rw [← hcl, closure_prod_eq]
  refine ⟨⟨S '' (W ×ˢ T),S.toHomeomorph.isOpenMap _ (hw.prod ht),
    image_mono (Set.prod_mono hw' ht'),?_⟩,ε/2,half_lt_self he,?_⟩
  · apply S.contDiff.comp_contDiffOn
    apply (ha.prodMap hb).comp S.symm.contDiff.contDiffOn
    rintro _ ⟨p,hp,rfl⟩
    simpa using hp
  · rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    simp only [Function.comp_apply,S.symm_apply_apply,← dist_eq_norm]
    apply le_of_lt
    apply hc
    rw [Prod.dist_eq]
    exact max_lt (hA.mem_ball hx) (hB.mem_ball ht)

private lemma signProd {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    Real.sign (r*s) = Real.sign r * Real.sign s := by
  rcases hr.lt_or_gt with hr|hr <;> rcases hs.lt_or_gt with hs|hs
  · rw [Real.sign_of_neg hr,Real.sign_of_neg hs,Real.sign_of_pos (mul_pos_of_neg_of_neg hr hs)]
    norm_num
  · rw [Real.sign_of_neg hr,Real.sign_of_pos hs,Real.sign_of_neg (mul_neg_of_neg_of_pos hr hs),
      mul_one]
  · rw [Real.sign_of_pos hr,Real.sign_of_neg hs,Real.sign_of_neg (mul_neg_of_pos_of_neg hr hs),
      one_mul]
  · rw [Real.sign_of_pos hr,Real.sign_of_pos hs,Real.sign_of_pos (mul_pos hr hs),one_mul]

private lemma enlarge {δ ε : ℝ} (h : approximation F U δ A) (hle : δ ≤ ε) :
    approximation F U ε A := by
  obtain ⟨h,η,hη,hb⟩ := h
  exact ⟨h,η,hη.trans_le hle,hb⟩

/-- The product formula in any linear coordinates on the product space. -/
theorem degree_product {m n k : ℕ} (S : (E m × E n) ≃L[ℝ] E k)
    {F : E m → E m} {G : E n → E n} {U : Set (E m)} {V : Set (E n)}
    {y : E m} {z : E n} (hf : admissible F U y) (hg : admissible G V z) :
    admissible (S ∘ Prod.map F G ∘ S.symm) (S '' (U ×ˢ V)) (S (y,z)) ∧
    degree (S ∘ Prod.map F G ∘ S.symm) (S '' (U ×ˢ V)) (S (y,z)) =
      degree F U y * degree G V z := by
  classical
  have hp : admissible (S ∘ Prod.map F G ∘ S.symm) (S '' (U ×ˢ V)) (S (y,z)) := by
    apply admissible_coordinates S (hf.1.prod hg.1) (hf.2.1.prod hg.2.1)
    · rw [closure_prod_eq]
      exact hf.2.2.1.prodMap hg.2.2.1
    · rw [frontier_prod_eq]
      rintro ⟨⟨x,t⟩,hx,he⟩
      rcases hx with hx|hx
      · exact hg.2.2.2 ⟨t,hx.2,congrArg Prod.snd he⟩
      · exact hf.2.2.2 ⟨x,hx.1,congrArg Prod.fst he⟩
  refine ⟨hp,?_⟩
  rcases U.eq_empty_or_nonempty with rfl|hu
  · simp [degree_conventions.2.1]
  rcases V.eq_empty_or_nonempty with rfl|hv
  · simp [degree_conventions.2.1]
  obtain ⟨ε,he,hprod⟩ := nearby hp ((hu.prod hv).image S)
  obtain ⟨δ,hd,hc⟩ := Metric.uniformContinuous_iff.mp S.toContinuousLinearMap.uniformContinuous _ (half_pos he)
  obtain ⟨r,hr,hf'⟩ := nearby hf hu
  obtain ⟨s,hs,hg'⟩ := nearby hg hv
  obtain ⟨A,a,hA,ha,ra⟩ := chooseRegular hf (lt_min hd hr)
  obtain ⟨B,b,hB,hb,rb⟩ := chooseRegular hg (lt_min hd hs)
  obtain ⟨I,hI,eI⟩ := hf' A a (enlarge hA (min_le_right _ _)) (lt_min_iff.mp ha).2 ra
  obtain ⟨J,hJ,eJ⟩ := hg' B b (enlarge hB (min_le_right _ _)) (lt_min_iff.mp hb).2 rb
  have hAB := approxProd S he (fun h => hc h) (enlarge hA (min_le_left _ _)) (enlarge hB (min_le_left _ _))
  have hab : dist (S (a,b)) (S (y,z)) < ε := by
    apply lt_trans _ (half_lt_self he)
    apply hc
    rw [Prod.dist_eq]
    exact max_lt (lt_min_iff.mp ha).1 (lt_min_iff.mp hb).1
  have detEq : ∀ x ∈ U, ∀ t ∈ V,
      (fderiv ℝ (S ∘ Prod.map A B ∘ S.symm) (S (x,t))).det =
      (fderiv ℝ A x).det * (fderiv ℝ B t).det := fun x hx t ht =>
    blockDet S ((hA.smoothAt x (subset_closure hx)).differentiableAt (by simp))
      ((hB.smoothAt t (subset_closure ht)).differentiableAt (by simp))
  have reg : regular (S ∘ Prod.map A B ∘ S.symm) (S '' (U ×ˢ V)) (S (a,b)) := by
    rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩ h
    simp only [Function.comp_apply,S.symm_apply_apply,S.injective.eq_iff,
      Prod.map_apply,Prod.mk.injEq] at h
    rw [detEq x hx t ht]
    exact mul_ne_zero (ra x hx h.1) (rb t ht h.2)
  obtain ⟨K,hK,eK⟩ := hprod _ _ hAB hab reg
  have eqK : K = (I ×ˢ J).image S := by
    ext w
    rw [hK, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩,h⟩
      simp only [Function.comp_apply,S.symm_apply_apply,S.injective.eq_iff,
        Prod.map_apply,Prod.mk.injEq] at h
      exact ⟨(x,t),Finset.mem_product.mpr ⟨(hI x).mpr ⟨hx,h.1⟩,(hJ t).mpr ⟨ht,h.2⟩⟩,rfl⟩
    · rintro ⟨⟨x,t⟩,h,rfl⟩
      obtain ⟨hx,ht⟩ := Finset.mem_product.mp h
      obtain ⟨hu',ex⟩ := (hI x).mp hx
      obtain ⟨hv',et⟩ := (hJ t).mp ht
      exact ⟨⟨(x,t),⟨hu',hv'⟩,rfl⟩,by simp [ex,et]⟩
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul,eI,eJ,eK,eqK,Finset.sum_image S.injective.injOn,Finset.sum_product,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨hx,ex⟩ := (hI x).mp hx
  obtain ⟨ht,et⟩ := (hJ t).mp ht
  rw [detEq x hx t ht, signProd (ra x hx ex) (rb t ht et)]

end FourVolumeAnalysis.AN17.Brouwer
