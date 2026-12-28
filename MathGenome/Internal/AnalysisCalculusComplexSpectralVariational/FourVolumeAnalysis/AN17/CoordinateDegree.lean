import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C04_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CoordinateDegree

noncomputable section
namespace FourVolumeAnalysis.AN17.Brouwer
open D04 Forms Set MeasureTheory
open scoped ContDiff Topology
universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {n : ℕ}

theorem admissible_coordinates (S : X ≃L[ℝ] E n) {F : X → X} {U : Set X} {y : X}
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hc : ContinuousOn F (closure U))
    (hy : y ∉ F '' frontier U) :
    admissible (S ∘ F ∘ S.symm) (S '' U) (S y) := by
  have hcl : S '' closure U = closure (S '' U) := S.toHomeomorph.image_closure U
  have hfr : S '' frontier U = frontier (S '' U) := S.toHomeomorph.image_frontier U
  refine ⟨S.toHomeomorph.isOpenMap _ ho,
    ((hb.isCompact_closure.image S.continuous).isBounded.subset (image_mono subset_closure)),
    ?_, ?_⟩
  · rw [← hcl]
    apply S.continuous.comp_continuousOn
    apply hc.comp S.symm.continuous.continuousOn
    rintro _ ⟨x,hx,rfl⟩
    simpa using hx
  · rw [← hfr]
    rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact hy ⟨x,hx,by simpa using S.injective he⟩

variable {F G : E n → E n} {U : Set (E n)} {y : E n}

private lemma substitution (S : E n ≃L[ℝ] E n) (hu : MeasurableSet U) (a : E n → ℝ) :
    (∫ z in S '' U, a z) =
      ∫ x in U, |S.toContinuousLinearMap.det| * a (S x) := by
  have hd : ∀ x ∈ U, HasFDerivWithinAt S S.toContinuousLinearMap U x :=
    fun x _ => S.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
  exact integral_image_eq_integral_abs_det_fderiv_smul volume hu hd S.injective.injOn a

private lemma jac_pos (S : E n ≃L[ℝ] E n) : 0 < |S.toContinuousLinearMap.det| :=
  abs_pos.mpr S.toLinearEquiv.isUnit_det'.ne_zero

private lemma conj_det (S : E n ≃L[ℝ] E n) {x : E n} (hg : DifferentiableAt ℝ G x) :
    (fderiv ℝ (S ∘ G ∘ S.symm) (S x)).det = (fderiv ℝ G x).det := by
  have h : HasFDerivAt G (fderiv ℝ G x) (S.symm (S x)) := by
    rw [S.symm_apply_apply]
    exact hg.hasFDerivAt
  have hi : HasFDerivAt S.symm S.symm.toContinuousLinearMap (S x) :=
    S.symm.toContinuousLinearMap.hasFDerivAt
  have ho : HasFDerivAt S S.toContinuousLinearMap ((G ∘ S.symm) (S x)) :=
    S.toContinuousLinearMap.hasFDerivAt
  rw [(ho.comp (S x) (h.comp (S x) hi)).fderiv]
  exact LinearMap.det_conj (fderiv ℝ G x).toLinearMap S.toLinearEquiv

private lemma form_of_density {a : E n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hi : (∫ x, a x) = 1) :
    ∃ w : field n n, smooth w ∧ integral univ w = 1 ∧ tsupport w ⊆ tsupport a ∧ top w = a := by
  let b := AN02.Forms.equiv n n (volumeForm n)
  let w : field n n := fun x => a x • b
  have hb : b (standardBasis n) = 1 := by
    change b.toAlternatingMap (standardBasis n) = 1
    rw [show b.toAlternatingMap = _ from AN02.Forms.volumeDet n, Module.Basis.det_self]
  have ht : top w = a := by
    funext x
    simp [w, top, AN02.Forms.coefficient, hb]
  refine ⟨w,ha.smul contDiff_const,by rwa [Forms.integral, ht, setIntegral_univ],?_,ht⟩
  apply closure_mono
  intro x hx h
  exact hx (by simp [w,h])

private lemma compatible_forms (S : E n ≃L[ℝ] E n) (y : E n) {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) :
    ∃ w v, testForm y d w ∧ testForm (S y) e v ∧
      ∀ x, |S.toContinuousLinearMap.det| * top v (S x) = top w x := by
  obtain ⟨_,_,_,r,hr,_,br⟩ := exists_testForm y hd
  obtain ⟨_,_,_,t,ht,_,bt⟩ := exists_testForm (S y) he
  have hn : centeredBox y r ∩ S ⁻¹' centeredBox (S y) t ∈ 𝓝 y :=
    Filter.inter_mem (centeredBox_mem hr) (S.continuousAt (centeredBox_mem ht))
  obtain ⟨a,ha,_,_,hs,hi⟩ := smoothDensity volume y hn
  let b := fun z => a (S.symm z) / |S.toContinuousLinearMap.det|
  have hb : ContDiff ℝ ∞ b := (ha.comp S.symm.contDiff).div_const _
  have heq (x) : |S.toContinuousLinearMap.det| * b (S x) = a x := by
    simp [b, mul_div_cancel₀ _ (jac_pos S).ne']
  have hj := substitution S MeasurableSet.univ b
  simp only [image_univ, S.surjective.range_eq, heq, setIntegral_univ, hi] at hj
  obtain ⟨w,hw,iw,sw,tw⟩ := form_of_density ha hi
  obtain ⟨v,hv,iv,sv,tv⟩ := form_of_density hb hj
  refine ⟨w,v,⟨hw,iw,r,hr,sw.trans (hs.trans inter_subset_left),br⟩,
    ⟨hv,iv,t,ht,sv.trans ?_,bt⟩,by rw [tw,tv]; exact heq⟩
  have hsub : tsupport b ⊆ S.symm ⁻¹' tsupport a := by
    apply closure_minimal _ ((isClosed_tsupport a).preimage S.symm.continuous)
    intro z hz
    apply subset_closure
    intro h
    exact hz (by simp [b,h])
  intro z hz
  have h : S (S.symm z) ∈ centeredBox (S y) t := (hs (hsub hz)).2
  rwa [S.apply_symm_apply] at h

private lemma conjugate_approximation (S : E n ≃L[ℝ] E n) {e : ℝ}
    (hu : U.Nonempty)
    (hg : approximation F U (e / (‖S.toContinuousLinearMap‖ + 1)) G) :
    approximation (S ∘ F ∘ S.symm) (S '' U) e (S ∘ G ∘ S.symm) := by
  obtain ⟨⟨V,ho,hs,hd⟩,η,hη,hb⟩ := hg
  have hcl : S '' closure U = closure (S '' U) := S.toHomeomorph.image_closure U
  have hp : 0 < ‖S.toContinuousLinearMap‖ + 1 := by positivity
  have hη' := (lt_div_iff₀ hp).mp hη
  have hn := (norm_nonneg _).trans (hb hu.some (subset_closure hu.some_mem))
  refine ⟨⟨S.symm ⁻¹' V,ho.preimage S.symm.continuous,?_,
    S.contDiff.comp_contDiffOn (hd.comp S.symm.contDiff.contDiffOn (mapsTo_preimage _ _))⟩,
    ‖S.toContinuousLinearMap‖ * η,by nlinarith,?_⟩
  · rw [← hcl]
    rintro _ ⟨x,hx,rfl⟩
    simpa using hs hx
  · rw [← hcl]
    rintro _ ⟨x,hx,rfl⟩
    simp only [Function.comp_apply,S.symm_apply_apply,← map_sub]
    exact (S.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _))

theorem degree_conjugate (S : E n ≃L[ℝ] E n) {F : E n → E n} {U : Set (E n)} {y : E n}
    (hf : admissible F U y) :
    degree (S ∘ F ∘ S.symm) (S '' U) (S y) = degree F U y := by
  by_cases hu : U.Nonempty
  · have hu' := hu.image S
    by_cases hz : n = 0
    · simp [degree,hz,hu,hu']
    have hn := Nat.one_le_iff_ne_zero.mpr hz
    have hf' := admissible_coordinates S hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
    let e := boundaryDistance (S ∘ F ∘ S.symm) (S '' U) (S y) / 4
    have he : 0 < e := div_pos (boundaryDistance_pos hf' hn hu') (by norm_num)
    obtain ⟨G,_,hc,hg,_⟩ := exists_choice hf hn hu (e / (‖S.toContinuousLinearMap‖ + 1))
      (by positivity)
    obtain ⟨w,v,hw,hv,hrel⟩ := compatible_forms S y (d := boundaryDistance F U y / 4)
      (div_pos (boundaryDistance_pos hf hn hu) (by norm_num)) he
    have c : choice F U y G w := ⟨hf,hn,hu,hc.2.2.2.1,hw⟩
    have c' : choice (S ∘ F ∘ S.symm) (S '' U) (S y) (S ∘ G ∘ S.symm) v :=
      ⟨hf',hn,hu',conjugate_approximation S hu hg,hv⟩
    apply Int.cast_injective (α := ℝ)
    rw [(degree_integral c').1,(degree_integral c').2,(degree_integral c).1,
      (degree_integral c).2,substitution S hf.1.measurableSet]
    apply setIntegral_congr_fun hf.1.measurableSet
    intro x hx
    have hd := (hg.smoothAt x (subset_closure hx)).differentiableAt (by simp)
    simp only [conj_det S hd, Function.comp_apply,S.symm_apply_apply,← mul_assoc,hrel]
  · rw [not_nonempty_iff_eq_empty.mp hu,image_empty,degree_conventions.2.1,
      degree_conventions.2.1]

def finiteDegree (F : X → X) (U : Set X) (y : X) : ℤ :=
  let S : X ≃L[ℝ] E (Module.finrank ℝ X) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  degree (S ∘ F ∘ S.symm) (S '' U) (S y)

theorem finiteDegree_eq (S : X ≃L[ℝ] E n) {F : X → X} {U : Set X} {y : X}
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hc : ContinuousOn F (closure U))
    (hy : y ∉ F '' frontier U) :
    finiteDegree F U y = degree (S ∘ F ∘ S.symm) (S '' U) (S y) := by
  have hn : Module.finrank ℝ X = n := S.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  subst n
  let T : X ≃L[ℝ] E (Module.finrank ℝ X) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have h := degree_conjugate (S.symm.trans T) (admissible_coordinates S ho hb hc hy)
  have him : (S.symm.trans T) '' (S '' U) = T '' U := by
    rw [image_image]
    simp
  rw [him] at h
  have heq : (S.symm.trans T) ∘ (S ∘ F ∘ S.symm) ∘ (S.symm.trans T).symm =
      T ∘ F ∘ T.symm := by
    funext x
    simp
  rw [heq,ContinuousLinearEquiv.trans_apply,S.symm_apply_apply] at h
  exact h

end FourVolumeAnalysis.AN17.Brouwer
