import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D01_EXHAUST
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_REGULARIZATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanSard
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Set Topology SmoothManifolds.Ch04
open scoped ContDiff
namespace FourVolumes.AN05
namespace Exhaust
variable {n : ℕ} {D : Set (Cn n)} {u : Cn n → ℝ}
open private Hess traceH Q Qpos Qsum traceCriterion perturb leviTrace from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI

lemma smoothQ : ContDiff ℝ ∞ (Q (n := n)) := by
  have he : Q (n := n) = fun v => ∑ j, Complex.normSq (v j) := by
    funext v
    simp [Qsum, Complex.normSq_eq_norm_sq]
  rw [he]
  apply ContDiff.sum
  intro j _
  simp only [Complex.normSq_apply]
  have hr := Complex.reCLM.contDiff (n := ∞) |>.comp (contDiff_apply ℝ (fun _ : Fin n => ℂ) j)
  have hi := Complex.imCLM.contDiff (n := ∞) |>.comp (contDiff_apply ℝ (fun _ : Fin n => ℂ) j)
  exact (hr.mul hr).add (hi.mul hi)

lemma kernel : ∃ ρ : Cn n → ℝ, IsRadialMollifier ρ := by
  let g := fun x : Cn n => expNegInvGlue (1 - Q x)
  have hg : ContDiff ℝ ∞ g := expNegInvGlue.contDiff.comp (contDiff_const.sub smoothQ)
  have hs : Function.support g ⊆ euclideanBall 0 1 := by
    intro x hx
    simp only [euclideanBall, mem_setOf_eq, euclideanDist, sub_zero]
    by_contra! h
    exact hx (expNegInvGlue.zero_of_nonpos (by unfold Q; nlinarith))
  have hk : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (Radial.compact 0 zero_le_one) (fun x hx => (show euclideanDist x 0 < 1 from hs hx).le)
  let m := ∫ x, g x
  have hp : 0 < m := hg.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hk
    (fun x => expNegInvGlue.nonneg _) (x := 0)
    (expNegInvGlue.pos_of_pos (by simp [Qsum])).ne'
  refine ⟨fun x => m⁻¹ * g x, contDiff_const.mul hg, fun x =>
    mul_nonneg (inv_nonneg.mpr hp.le) (expNegInvGlue.nonneg _), ?_, ?_, ?_⟩
  · intro x y h
    simp only [g,Q,h]
  · exact fun x hx => hs (fun h => hx (by simp [h]))
  · rw [lebesgueVolume, integral_const_mul]
    exact inv_mul_cancel₀ hp.ne'

lemma level (ho : IsOpen D) (hu : ContDiffOn ℝ ∞ u D) (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ x ∈ D, u x = t → fderiv ℝ u x ≠ 0 := by
  let m := Module.finrank ℝ (Cn n)
  let e : (Fin m → ℝ) ≃L[ℝ] Cn n :=
    (Module.finBasis ℝ (Cn n)).equivFun.symm.toContinuousLinearEquiv
  let f := fun x : Fin m → ℝ => fun _ : Fin 1 => u (e x)
  have hf : ContDiffOn ℝ ∞ f (e ⁻¹' D) := contDiffOn_pi.mpr fun _ =>
    hu.comp e.contDiff.contDiffOn (fun _ h => h)
  have hzero := euclidean_sard m 1 _ f (ho.preimage e.continuous) hf
  let W := (fun y : Fin 1 → ℝ => y 0) ⁻¹' Ioo a b
  have hw : 0 < volume W := (isOpen_Ioo.preimage (continuous_apply 0)).measure_pos _
    ⟨fun _ => (a+b)/2, by change a < (a+b)/2 ∧ (a+b)/2 < b; constructor <;> linarith⟩
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp (show ¬ W ⊆ f '' criticalSet (e ⁻¹' D) f from
    fun hs => (hw.trans_le (measure_mono hs)).ne hzero.symm)
  refine ⟨y 0,hy,fun x hx hxy hd => hn ⟨e.symm x, ⟨by simpa using hx, ?_⟩, ?_⟩⟩
  · have h := (hu.differentiableOn (by simp) x hx).differentiableAt (ho.mem_nhds hx)
    have h' : HasFDerivAt u (0 : Cn n →L[ℝ] ℝ) (e (e.symm x)) := by
      rw [e.apply_symm_apply, ← hd]
      exact h.hasFDerivAt
    have hz : HasFDerivAt f (0 : (Fin m → ℝ) →L[ℝ] (Fin 1 → ℝ)) (e.symm x) := by
      have hh : HasFDerivAt (u ∘ e) (0 : (Fin m → ℝ) →L[ℝ] ℝ) (e.symm x) := by
        simpa using h'.comp (e.symm x) e.hasFDerivAt
      exact hasFDerivAt_pi.mpr (fun _ : Fin 1 => hh)
    rw [hz.fderiv]
    intro surj
    obtain ⟨w,hw⟩ := surj (fun _ => 1)
    simpa using congrFun hw 0
  · funext i
    rw [Subsingleton.elim i 0]
    simp [f,hxy]

lemma approx (hu : IsContinuousPSHExhaustion D u) {K : Set (Cn n)}
    (hk : IsCompact K) (hne : K.Nonempty) (hs : K ⊆ D) :
    ∃ (U : Set (Cn n)) (f : Cn n → ℝ), IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ x ∈ K, |u x - f x| < 1) ∧
      ∀ x ∈ U, ∀ v : Cn n, v ≠ 0 → 0 < traceH f x v := by
  obtain ⟨ρ,hρ⟩ := kernel (n := n)
  have H := (regularization hu.2.1 (fun x hx =>
    ⟨x,mem_connectedComponentIn hx, EReal.coe_ne_bot _⟩)).2 hρ
  obtain ⟨hsmall, hc⟩ := H.2.2 K hk hs
  have ht := (hc (continuous_coe_real_ereal.comp_continuousOn (hu.1.mono hs))).2
    (fun x _ => EReal.coe_ne_bot _)
  obtain ⟨ε,⟨he,hkε⟩,herr⟩ := ((eventually_mem_nhdsWithin.and hsmall).and
    (Metric.tendstoUniformlyOn_iff.mp ht (1/2) (by norm_num))).exists
  let g := Regularization.conv (fun x => (u x : EReal)) ρ ε
  let U := smoothingRegion D ε
  have ho := Regularization.region_open hu.2.1.1 (show 0 < ε from he)
  have hg : ContDiffOn ℝ ∞ g U := (H.1 ε he).1
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hne smoothQ.continuous.continuousOn
  have hq : 0 ≤ Q y := sq_nonneg _
  let c := (1/2) / (Q y + 1)
  have hp : 0 < c := by unfold c; positivity
  refine ⟨U,g - (-c) • Q,ho,hkε,hg.sub (contDiff_const.smul smoothQ).contDiffOn,?_,?_⟩
  · intro x hx
    have h : |u x - g x| < 1/2 := by
      simpa only [g,Regularization.conv,EReal.toReal_coe,Real.dist_eq] using herr x hx
    have hle : Q x ≤ Q y := hmax hx
    have hcx : c * Q x < 1/2 := by
      calc
        _ < c * (Q y + 1) := mul_lt_mul_of_pos_left (by linarith) hp
        _ = _ := div_mul_cancel₀ _ (by linarith)
    have hn := mul_nonneg hp.le (show 0 ≤ Q x from sq_nonneg _)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_lt] at h ⊢
    constructor <;> linarith
  · intro x hx v hv
    have hg2 : ContDiffOn ℝ 2 g U := hg.of_le (by simp)
    rw [perturb (hg2.contDiffAt (ho.mem_nhds hx))]
    have ht' := (traceCriterion ho hg2).mp (H.1 ε he).2 x hx v hv
    have hpos := Qpos v hv
    nlinarith


lemma step (hu : IsContinuousPSHExhaustion D u) (a : ℝ)
    (hne : {x ∈ D | u x ≤ a}.Nonempty) :
    ∃ G : Set (Cn n), {x ∈ D | u x ≤ a} ⊆ G ∧
      closure G ⊆ {x ∈ D | u x < a + 4} ∧ IsCompact (closure G) ∧
      ∃ r : Cn n → ℝ, IsDefiningFunction ∞ G r ∧
        ∀ z ∈ frontier G, ∀ v : Cn n, v ≠ 0 →
          (leviForm r z v).im = 0 ∧ 0 < (leviForm r z v).re := by
  let A := D ∩ u ⁻¹' Iio (a+4)
  have ha : IsOpen A := hu.1.isOpen_inter_preimage hu.2.1.1 isOpen_Iio
  have hsub : {x ∈ D | u x ≤ a} ⊆ A :=
    fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 (by change a < a+4; linarith)⟩
  obtain ⟨K,hk,hs,hak⟩ := hu.2.2 (a+4)
  obtain ⟨U,f,ho,hku,hf,herr,hpos⟩ := approx hu hk (hne.mono (hsub.trans hak)) hs
  obtain ⟨t,⟨ht,ht'⟩,hreg⟩ := level ho hf (a+1) (a+3) (by linarith)
  let G := A ∩ f ⁻¹' Iio t
  have hau : A ⊆ U := Subset.trans hak hku
  have hg : IsOpen G := (hf.continuousOn.mono hau).isOpen_inter_preimage ha isOpen_Iio
  have hgk : closure G ⊆ K := closure_minimal (fun x hx => hak hx.1) hk.isClosed
  have hle (x) (hx : x ∈ closure G) : f x ≤ t := by
    have hc := hf.continuousOn.continuousAt (ho.mem_nhds (hku (hgk hx)))
    have h : f '' G ⊆ Iic t := by
      rintro _ ⟨z,hz,rfl⟩
      exact (show f z < t from hz.2).le
    exact closure_minimal h isClosed_Iic (hc.continuousWithinAt.mem_closure_image hx)
  have hga : closure G ⊆ A := by
    intro x hx
    refine ⟨hs (hgk hx),show u x < a+4 from ?_⟩
    linarith [(abs_lt.mp (herr x (hgk hx))).2,hle x hx]
  refine ⟨G,?_,hga,hk.of_isClosed_subset isClosed_closure hgk,fun x => f x - t,⟨hg,?_⟩,?_⟩
  · intro x hx
    refine ⟨hsub hx,show f x < t from ?_⟩
    linarith [(abs_lt.mp (herr x (hak (hsub hx)))).1,show u x ≤ a from hx.2]
  · intro x hx
    have hxa := hga hx.1
    have he : f x = t := (hle x hx.1).eq_or_lt.resolve_right fun h =>
      hx.2 (mem_interior_iff_mem_nhds.mpr <| hg.mem_nhds (show x ∈ G from ⟨hxa,h⟩))
    refine ⟨sub_eq_zero.mpr he,?_,A,ha,hxa,(hf.mono hau).sub contDiffOn_const,?_⟩
    · rw [fderiv_sub_const]
      exact hreg x (hau hxa) he
    · intro y hy
      exact ⟨fun h => sub_neg.mpr h.2, fun h => ⟨hy,sub_neg.mp h⟩⟩
  · intro x hx v hv
    have hxu := hau (hga hx.1)
    have hd : ContDiffAt ℝ 2 (fun y => f y - t) x :=
      ((hf.contDiffAt (ho.mem_nhds hxu)).sub contDiffAt_const).of_le (by simp)
    have he : fderiv ℝ (fun y => f y - t) = fderiv ℝ f := funext fun _ => fderiv_sub_const _
    have he' : traceH (fun y => f y - t) x v = traceH f x v := by
      unfold traceH Hess
      rw [he]
    rw [leviTrace hd,he']
    simp [hpos x hxu v hv]

end Exhaust

theorem smoothSubdomains : Expected.smoothSubdomains := by
  intro n D hd hp
  obtain ⟨p,hpD⟩ := hd.2.nonempty
  obtain ⟨u,hu⟩ := hp
  let a := fun i : ℕ => u p + 4 * i
  have hne (i : ℕ) : {x ∈ D | u x ≤ a i}.Nonempty :=
    ⟨p,hpD,by unfold a; simp⟩
  choose G hlow hhigh hcompact hbd using fun i => Exhaust.step hu (a i) (hne i)
  refine ⟨G,Set.Subset.antisymm (iUnion_subset fun i x hx =>
    (hhigh i (subset_closure hx)).1) ?_, fun i =>
    ⟨(hne i).mono (hlow i),hcompact i,fun x hx => (hhigh i hx).1,?_,hbd i⟩⟩
  · intro x hx
    obtain ⟨i,hi⟩ := exists_nat_gt (u x - u p)
    exact mem_iUnion.mpr ⟨i,hlow i ⟨hx,by unfold a; linarith [Nat.cast_nonneg (α := ℝ) i]⟩⟩
  · intro x hx
    obtain ⟨hD,hx'⟩ := hhigh i hx
    refine hlow (i+1) ⟨hD,?_⟩
    unfold a at *
    push_cast
    linarith

end FourVolumes.AN05
