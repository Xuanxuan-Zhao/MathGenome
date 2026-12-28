import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WeylIntervals
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.GraphFredholm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_06

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open SpectralRepresentation Metric
open ExpandedFA.Fredholm.DefinitionsSpec
namespace FourVolumeAnalysis.AN09
open GraphFredholm
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : Operator ℂ H H} {E : ProjectionValuedMeasure ℂ H} {z : ℂ}

private theorem proj_sub (C : BoundedRealization E) {B D : Set ℂ}
    (hb : MeasurableSet B) (hd : MeasurableSet D) (hs : D ⊆ B) :
    E (B \ D) = E B - E D := by
  classical
  have he : (B \ D).indicator (fun _ => (1 : ℂ)) =
      B.indicator (fun _ => (1 : ℂ)) - D.indicator (fun _ => (1 : ℂ)) := by
    funext w
    by_cases h : w ∈ D
    · simp [h, hs h]
    · by_cases hw : w ∈ B <;> simp [hw,h]
  rw [← integral_indicator_one C _ (hb.diff hd), he,
    C.sub _ _ (BorelNormSpectrum.bounded_indicator B hb (BorelNormSpectrum.bounded_const 1))
      (BorelNormSpectrum.bounded_indicator D hd (BorelNormSpectrum.bounded_const 1)),
    integral_indicator_one C _ hb, integral_indicator_one C _ hd]

private def coord (A : Operator ℂ H H) : graphL2 A →L[ℂ] H :=
  (WithLp.fstL 2 ℂ H H).comp (graphL2 A).subtypeL

private theorem ker_image (h : Resolves A E) (z : ℂ) :
    ((shift A z).ker.map (coord A).toLinearMap) = (E {z}).range := by
  have he := pvmIntegral_eigenspace E id measurable_id z
  rw [(resolves_iff_coordinate A E).mp h] at he
  ext x
  change (∃ p, p ∈ (shift A z).ker ∧ coord A p = x) ↔ x ∈ Set.range (E {w | id w = z})
  rw [← he]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨y, rfl⟩ := (graphTests A).1.2 p
    exact ⟨y.property, sub_eq_zero.mp hp⟩
  · rintro ⟨hx, hy⟩
    exact ⟨graphPoint A ⟨x,hx⟩, sub_eq_zero.mpr hy, rfl⟩

private theorem coord_inj (A : Operator ℂ H H) : Function.Injective (coord A) := by
  intro p q
  obtain ⟨x, rfl⟩ := (graphTests A).1.2 p
  obtain ⟨y, rfl⟩ := (graphTests A).1.2 q
  exact fun h => congrArg (graphPoint A) (Subtype.ext h)

private theorem range_mono {B D : Set ℂ} (hb : MeasurableSet B)
    (hd : MeasurableSet D) (hs : D ⊆ B) : (E D).range ≤ (E B).range := by
  rintro _ ⟨y, rfl⟩
  refine ⟨E D y, ?_⟩
  change (E B * E D) y = _
  rw [E.inter _ _ hb hd, Set.inter_eq_right.mpr hs]
  rfl

/- The bounded reciprocal off the ball solves the shifted equation there.
Both the reciprocal and its product with the coordinate are bounded. -/
private theorem outside_range (h : Resolves A E) {r : ℝ} (hr : 0 < r) (y : H) :
    y - E (ball z r) y ∈ (shift A z).range := by
  classical
  obtain ⟨C, he, _⟩ := h
  let B := ball z r
  have hb : MeasurableSet B := measurableSet_ball
  let g := Bᶜ.indicator (fun w => (w - z)⁻¹)
  let a := Bᶜ.indicator (fun _ => (1 : ℂ))
  have hd (w : ℂ) (hw : w ∉ B) : r ≤ ‖w - z‖ := by
    simpa [B, mem_ball, dist_eq_norm] using hw
  have hg : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable g := by
    refine ⟨(measurable_id.sub measurable_const).inv.indicator hb.compl, r⁻¹, fun w => ?_⟩
    by_cases hw : w ∈ B
    · simp [g, hw, hr.le]
    · simpa [g, hw] using inv_anti₀ hr (hd w hw)
  have ha := BorelNormSpectrum.bounded_indicator Bᶜ hb.compl (BorelNormSpectrum.bounded_const 1)
  have eq : id * g = a + z • g := by
    funext w
    by_cases hw : w ∈ B
    · simp [a,g,hw]
    · have hn := norm_pos_iff.mp (hr.trans_le (hd w hw))
      simp only [Pi.mul_apply, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        g, a, Set.indicator_of_mem (Set.mem_compl hw)]
      field_simp [hn]
      ring
  have hp : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (id * g) := by
    rw [eq]
    exact ha.add (hg.smul z)
  have hgr : (C.integral g y, C.integral (id * g) y) ∈ A.graph := by
    rw [← he]
    exact bounded_product_graph C measurable_id hg hp y
  let x : A.domain := ⟨_, LinearPMap.mem_domain_of_mem_graph hgr⟩
  refine ⟨graphPoint A x, ?_⟩
  have hc : E Bᶜ = 1 - E B := by
    simpa [Set.compl_eq_univ_sdiff, E.univ] using
      proj_sub C MeasurableSet.univ hb (Set.subset_univ B)
  change A x - z • (x : H) = _
  rw [A.mem_graph_snd_inj (A.mem_graph x) hgr rfl, eq,
    C.add _ _ ha (hg.smul z), C.smul _ _ hg, integral_indicator_one C _ hb.compl, hc]
  exact add_sub_cancel_right (y - E B y) (z • C.integral g y)

/- Membership in the range is detected by the projection onto the finite block.
This also gives representatives for the cokernel in that block. -/
private theorem of_finite_ball (h : Resolves A E) {r : ℝ} (hr : 0 < r)
    (hf : FiniteDimensional ℂ (E (ball z r)).range) : IsFredholmValue (shift A z) := by
  let T := shift A z
  let P := E (ball z r)
  have hout : ∀ y, y - P y ∈ T.range := outside_range h hr
  have : FiniteDimensional ℂ P.range := hf
  refine ⟨?_, ?_, ?_⟩
  · have he : (T.range : Set H) = P ⁻¹' (↑(P.range ⊓ T.range : Submodule ℂ H) : Set H) := by
      ext y
      constructor
      · intro hy
        exact ⟨⟨y,rfl⟩, by simpa using T.range.sub_mem hy (hout y)⟩
      · intro hy
        have hm : P y ∈ T.range := hy.2
        simpa using T.range.add_mem (hout y) hm
    have : FiniteDimensional ℂ ↥(P.range ⊓ T.range : Submodule ℂ H) :=
      Submodule.finiteDimensional_of_le inf_le_left
    rw [show ((shift A z).range : Set H) = _ from he]
    exact (Submodule.closed_of_finiteDimensional _).preimage P.continuous
  · have : FiniteDimensional ℂ (T.ker.map (coord A).toLinearMap) := by
      rw [show T = shift A z from rfl, ker_image h]
      exact Submodule.finiteDimensional_of_le (range_mono measurableSet_ball
        (measurableSet_singleton z) (Set.singleton_subset_iff.mpr (mem_ball_self hr)) (E := E))
    exact (Submodule.equivMapOfInjective _ (coord_inj A) T.ker).symm.finiteDimensional
  · apply FiniteDimensional.of_surjective (T.range.mkQ.comp P.range.subtype)
    intro v
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective T.range v
    exact ⟨⟨P y,y,rfl⟩, ((Submodule.Quotient.eq T.range).mpr (hout y)).symm⟩

private theorem residual (h : Resolves A E) {r : ℝ} (hr : 0 < r)
    {D : Set ℂ} (hd : MeasurableSet D) (hs : D ⊆ ball z r) (y : H) :
    ∃ p : graphL2 A, coord A p = E D y ∧ ‖shift A z p‖ ≤ r * ‖y‖ := by
  classical
  obtain ⟨C, he, _⟩ := h
  have hb (w : ℂ) (hw : w ∈ D) : ‖w‖ ≤ ‖z‖ + r := by
    have hh := mem_ball.mp (hs hw)
    rw [dist_eq_norm] at hh
    linarith [norm_sub_norm_le w z]
  let f := D.indicator (id : ℂ → ℂ)
  have hf : BorelNormSpectrum.BM f := by
    refine ⟨measurable_id.indicator hd, ‖z‖ + r, fun w => ?_⟩
    by_cases hw : w ∈ D
    · simpa [f,hw] using hb w hw
    · simp [f,hw,add_nonneg (norm_nonneg z) hr.le]
  let g := D.indicator (fun w => w - z)
  have hg0 (w : ℂ) : ‖g w‖ ≤ r := by
    by_cases hw : w ∈ D
    · simpa [g,hw,dist_eq_norm] using (mem_ball.mp (hs hw)).le
    · simp [g,hw,hr.le]
  have hg : BorelNormSpectrum.BM g :=
    ⟨(measurable_id.sub measurable_const).indicator hd, r, hg0⟩
  have hi : C.integral g = C.integral f - z • E D := by
    have ha := BorelNormSpectrum.bounded_indicator D hd (BorelNormSpectrum.bounded_const 1)
    have eq : g = f - z • D.indicator (fun _ => 1) := by
      funext w
      by_cases hw : w ∈ D <;> simp [f,g,hw]
    rw [eq, C.sub _ _ hf (ha.smul z), C.smul _ _ ha, integral_indicator_one C _ hd]
  have ht : (E D y, C.integral f y) ∈ A.graph := by
    rw [← he]
    exact localized_graph C measurable_id hd hb y
  let x : A.domain := ⟨_, LinearPMap.mem_domain_of_mem_graph ht⟩
  refine ⟨graphPoint A x, rfl, ?_⟩
  have hh := (C.integral g).le_of_opNorm_le (C.bound g r hg hr.le hg0) y
  rw [hi] at hh
  rw [shift_graphPoint, A.mem_graph_snd_inj (A.mem_graph x) ht rfl]
  exact hh

/- Lift the residual of each localized vector through the closed range.
The lift differs from that vector by a kernel element, annihilated by the
punctured ball projection. Its norm would therefore be strictly below one. -/
private theorem gap_of_closed (h : Resolves A E) (hc : A.IsClosed)
    (hcl : _root_.IsClosed ((shift A z).range : Set H)) :
    ∃ r : ℝ, 0 < r ∧ E (ball z r \ {z}) = 0 := by
  let T := shift A z
  let := graphComplete A hc
  let : CompleteSpace T.range := hcl.completeSpace_coe
  have sur : Function.Surjective T.rangeRestrict := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨K,hK,lift⟩ := T.rangeRestrict.exists_preimage_norm_le sur
  obtain ⟨r,hr,hsmall⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1) K
  let D := ball z r \ {z}
  have hd : MeasurableSet D := measurableSet_ball.diff (measurableSet_singleton z)
  refine ⟨r,hr,?_⟩
  by_contra hn
  have hnorm := BorelNormSpectrum.projection_norm_eq_one E hd hn
  suffices ‖E D‖ ≤ K * r by exact hsmall.not_ge (hnorm ▸ this)
  apply (E D).opNorm_le_bound (mul_nonneg hK.le hr.le)
  intro y
  obtain ⟨p,hp,hb⟩ := residual h hr hd Set.sdiff_subset y
  obtain ⟨q,hq,hl⟩ := lift (T.rangeRestrict p)
  have hk : coord A (p-q) ∈ (E {z}).range := by
    rw [← ker_image h]
    refine ⟨p-q, ?_, rfl⟩
    change T (p-q) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val hq).symm
  have hz : E D (coord A (p-q)) = 0 := by
    obtain ⟨x,hx⟩ := hk
    rw [← hx]
    change (E D * E {z}) x = 0
    have hs : D ∩ {z} = ∅ := by ext w; simp [D]
    obtain ⟨C,_⟩ := h
    have hem := proj_sub C hd hd (Set.Subset.refl D)
    rw [sdiff_self, sub_self] at hem
    change E ∅ = 0 at hem
    rw [E.inter _ _ hd (measurableSet_singleton z),hs,hem]
    rfl
  rw [map_sub, hp, map_sub, sub_eq_zero] at hz
  have he : E D y = E D (coord A q) := by
    change (E D * E D) y = _ at hz
    rwa [E.inter _ _ hd hd, Set.inter_self] at hz
  rw [he]
  calc
    _ ≤ ‖E D‖ * ‖coord A q‖ := (E D).le_opNorm _
    _ ≤ ‖q‖ := by rw [hnorm,one_mul]; exact WithLp.norm_fst_le H q.val
    _ ≤ K * ‖shift A z p‖ := hl
    _ ≤ K * r * ‖y‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hK.le

private theorem of_gap (h : Resolves A E) {r : ℝ} (hr : 0 < r)
    (hg : E (ball z r \ {z}) = 0) (hf : FiniteDimensional ℂ (shift A z).ker) :
    FiniteDimensional ℂ (E (ball z r)).range := by
  have C := Classical.choose h
  rw [proj_sub C measurableSet_ball (measurableSet_singleton z)
    (Set.singleton_subset_iff.mpr (mem_ball_self hr)), sub_eq_zero] at hg
  rw [hg, ← ker_image h]
  exact (Submodule.equivMapOfInjective _ (coord_inj A) (shift A z).ker).finiteDimensional

private theorem ball_criterion (h : Resolves A E) (hc : A.IsClosed) (z : ℂ) :
    let T := shift A z
    let small := ∃ r : ℝ, 0 < r ∧ FiniteDimensional ℂ (E (ball z r)).range
    (IsFredholmValue T ↔ small) ∧
    (small ↔ z ∉ operatorSpectrum A ∨
      (z ∈ operatorSpectrum A ∧
       (∃ r : ℝ, 0 < r ∧ ∀ w ∈ operatorSpectrum A, dist w z < r → w = z) ∧
       Nontrivial T.ker ∧ FiniteDimensional ℂ T.ker)) := by
  intro T small
  have hs := support_of_resolves A E (isClosed_operatorSpectrum A) h
  have he : IsFredholmValue T ↔ small := by
    constructor
    · intro hf
      obtain ⟨r,hr,hg⟩ := gap_of_closed h hc hf.1
      exact ⟨r,hr,of_gap h hr hg hf.2.1⟩
    · rintro ⟨r,hr,hf⟩
      exact of_finite_ball h hr hf
  refine ⟨he, ?_⟩
  constructor
  · intro hm
    by_cases hz : z ∈ operatorSpectrum A
    · have hf := he.mpr hm
      obtain ⟨r,hr,hg⟩ := gap_of_closed h hc hf.1
      refine Or.inr ⟨hz, ⟨r,hr,?_⟩, ?_, hf.2.1⟩
      · intro w hw hdist
        by_contra hn
        exact hs.2.2 _ (isOpen_ball.sdiff isClosed_singleton)
          ⟨w, ⟨mem_ball.mpr hdist,hn⟩,hw⟩ hg
      · apply Submodule.nontrivial_iff_ne_bot.mpr
        intro hbot
        have hk := ker_image h z
        change T.ker.map _ = _ at hk
        rw [hbot, Submodule.map_bot] at hk
        have hz0 : E {z} = 0 := by
          exact ContinuousLinearMap.coe_injective (LinearMap.range_eq_bot.mp hk.symm)
        obtain ⟨C,_⟩ := h
        rw [proj_sub C measurableSet_ball (measurableSet_singleton z)
          (Set.singleton_subset_iff.mpr (mem_ball_self hr)), hz0, sub_zero] at hg
        exact hs.2.2 _ isOpen_ball ⟨z,mem_ball_self hr,hz⟩ hg
    · exact Or.inl hz
  · rintro (hz | ⟨_,⟨r,hr,hi⟩,_,hf⟩)
    · obtain ⟨r,hr,hsb⟩ := Metric.isOpen_iff.mp hs.1.isOpen_compl z hz
      have hz0 := null_subset hs.1.isOpen_compl.measurableSet measurableSet_ball hsb hs.2.1
      refine ⟨r,hr,?_⟩
      rw [hz0, LinearMap.range_eq_bot.mpr (by rfl)]
      infer_instance
    · refine ⟨r,hr,of_gap h hr ?_ hf⟩
      exact null_subset hs.1.isOpen_compl.measurableSet
        (measurableSet_ball.diff (measurableSet_singleton z))
        (fun w hw hw' => hw.2 (hi w hw' (mem_ball.mp hw.1))) hs.2.1

/-- The Fredholm and discrete spectrum characterizations of finite spectral
intervals for a self-adjoint operator (AN09-D01-05). -/
theorem weylIntervals : WeylSpec.intervals.{u} := by
  intro H _ _ _ A ha
  have hc : A.IsClosed := ha.2.symm ▸ LinearPMap.adjoint_isClosed ha.1
  have hn : SymmetricSpec.normal A := by
    refine ⟨hc,ha.1,?_⟩
    rw [← ha.2]
  obtain ⟨hi,_,_,_,hs⟩ := normalSpectralRepresentation A hn
  obtain ⟨_,F,hF,_⟩ := hs ha
  refine ⟨hn,F,hF,?_⟩
  intro t
  have he (r : ℝ) : F (Set.Ioo (t-r) (t+r)) =
      NormalSpectralSpec.measureValue A hn (ball (t : ℂ) r) := by
    rw [← hF _ measurableSet_ball, ← Real.ball_eq_Ioo]
    congr 1
    ext x
    simp only [Set.mem_preimage, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  intro T small
  have eq : small = (∃ r : ℝ, 0 < r ∧ FiniteDimensional ℂ
      (NormalSpectralSpec.measureValue A hn (ball (t : ℂ) r)).range) := by
    unfold small
    apply congrArg Exists
    funext r
    rw [he]
  rw [eq]
  exact ball_criterion ((resolves_iff_coordinate A (NormalSpectralSpec.measureValue A hn)).mpr hi) hc t

end FourVolumeAnalysis.AN09
