import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTVelocity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTVelocityRiesz
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTSeparatedTests

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
namespace A056.OT.Dynamic
open A056.Transport A056.Separated
variable {n : ℕ}

private def testValue (v : Velocity n) (J : ℝ × E n → Jet n) (z : ℝ × E n) :=
  (J z).2.1 + (J z).2.2.1 (v z)

private lemma joint (v : Velocity n) {φ : ℝ × E n → ℝ} (h : ContDiff ℝ ∞ φ)
    (z : ℝ × E n) : testValue v (jet φ) z = fderiv ℝ φ z (1, v z) := by
  have d := (h.differentiable (by simp) z).hasFDerivAt
  have t := d.comp z.1 ((hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk
    (hasFDerivAt_const z.2 z.1 (𝕜 := ℝ)))
  have x := d.comp z.2 ((hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) z.2))
  have et : deriv (fun s => φ (s,z.2)) z.1 = fderiv ℝ φ z (1,0) := by
    exact t.hasDerivAt.deriv
  have ex : fderiv ℝ (fun y => φ (z.1,y)) z.2 (v z) = fderiv ℝ φ z (0,v z) :=
    DFunLike.congr_fun x.fderiv (v z)
  simp only [testValue,jet,et,ex,← map_add,Prod.mk_add_mk,add_zero,zero_add]

private lemma estimate (v : Velocity n) {J L : ℝ × E n → Jet n} {ε : ℝ}
    (z : ℝ × E n) (h : dist (J z) (L z) < ε) :
    ‖testValue v J z - testValue v L z‖ ≤ ε * (1 + ‖v z‖) := by
  simp only [Prod.dist_eq,max_lt_iff,dist_eq_norm] at h
  unfold testValue
  rw [add_sub_add_comm, ← sub_apply, mul_add,mul_one]
  exact (norm_add_le _ _).trans (add_le_add h.2.1.le
    (((J z).2.2.1 - (L z).2.2.1).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right h.2.2.1.le (norm_nonneg _))))

private lemma zeroLimit {α : Type} [MeasurableSpace α] {M : Measure α}
    {F B : α → ℝ} (hf : AEStronglyMeasurable F M) (hb : Integrable B M)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ G : α → ℝ, Integrable G M ∧
      (∫ z, G z ∂M) = 0 ∧ ∀ z, ‖F z - G z‖ ≤ ε * B z) :
    Integrable F M ∧ (∫ z, F z ∂M) = 0 := by
  have hi : Integrable F M := by
    obtain ⟨G,hg,_,h⟩ := approx 1 one_pos
    have hs : Integrable (F - G) M :=
      (hb.const_mul 1).mono' (hf.sub hg.aestronglyMeasurable) (Eventually.of_forall h)
    simpa using hs.add hg
  refine ⟨hi,norm_le_zero_iff.mp ?_⟩
  have ht : Tendsto (fun ε : ℝ => ε * ∫ z, B z ∂M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mul_const (∫ z, B z ∂M)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨G,hg,hzero,h⟩ := approx ε hε
  have he := norm_integral_le_of_norm_le (f := fun z => F z - G z)
    (hb.const_mul ε) (Eventually.of_forall h)
  rwa [integral_sub hi hg,hzero,sub_zero,integral_const_mul] at he

theorem velocity : Spec.velocity := by
  intro n a b hab μ K hK m hm f hf hac
  have : IsMarkovKernel K := hK.2.1
  let M := Measure.compProd (volume.restrict (Icc a b)) K
  obtain ⟨v,hv,hL,_,_,_,hs,sep⟩ := velocityRiesz hab μ K hK hm f hf hac
  refine ⟨v,⟨hK,hv,?_,?_⟩,hs⟩
  · have hi := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
    have ht := hi.lintegral_lt_top
    rw [Measure.lintegral_compProd (hv.norm.pow_const 2).ennreal_ofReal] at ht
    exact ht
  intro φ hφ hc hu
  change Integrable (fun z => fderiv ℝ φ z (1,v z)) M ∧
    (∫ z, fderiv ℝ φ z (1,v z) ∂M) = 0
  have cont : Continuous (fun p : (ℝ × E n) × E n => fderiv ℝ φ p.1 (1,p.2)) :=
    ((hφ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      (continuous_const.prodMk continuous_snd)
  refine zeroLimit (B := fun z => 1 + ‖v z‖)
    (cont.measurable.comp (measurable_id.prodMk hv)).aestronglyMeasurable
    ((integrable_const _).add (hL.integrable one_le_two).norm) ?_
  obtain ⟨T,X,cT,hT,cX,_,approx⟩ := approximate isOpen_Ioo φ hφ hc hu
  intro ε hε
  obtain ⟨J,hJ,he⟩ := approx ε hε
  have valid : Integrable (testValue v J) M ∧ (∫ z, testValue v J z ∂M) = 0 := by
    clear he
    induction hJ using Submodule.span_induction with
    | mem j hj =>
      obtain ⟨c,g,dc,sc,dg,sg,rfl⟩ := hj
      have ht := sep c g dc (cT.of_isClosed_subset (isClosed_tsupport _) sc)
        (sc.trans hT) dg (cX.of_isClosed_subset (isClosed_tsupport _) sg)
      unfold testValue
      simpa [testValue,productJet,real_inner_smul_right,inner_gradient_right,M] using ht
    | zero => unfold testValue; simp
    | add j k _ _ hj hk =>
      have e : testValue v (j + k) = testValue v j + testValue v k := by
        funext z
        simp [testValue,add_add_add_comm]
      rw [e]
      exact ⟨hj.1.add hk.1,by rw [integral_add' hj.1 hk.1,hj.2,hk.2,add_zero]⟩
    | smul r j _ hj =>
      have e : testValue v (r • j) = r • testValue v j := by
        funext z
        simp [testValue,mul_add]
      rw [e]
      exact ⟨hj.1.smul r,by simp only [Pi.smul_apply,integral_smul,hj.2,smul_zero]⟩
  refine ⟨_,valid.1,valid.2,fun z => ?_⟩
  rw [← joint v hφ z,norm_sub_rev]
  exact estimate v z (he z)

end A056.OT.Dynamic
