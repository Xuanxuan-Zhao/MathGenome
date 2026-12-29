import Mathlib.Analysis.InnerProductSpace.Calculus
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_PULLBACK
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SmoothMax
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_REGULARIZATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff
namespace FourVolumes.AN05
open private traceH Hess traceCriterion from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
open private Test testLine ofTest from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
namespace Pullback
variable {m n : ℕ} {U : Set (Cn m)} {D : Set (Cn n)}
  {F : Cn m → Cn n} {u : Cn n → EReal}

private lemma kernel (n : ℕ) : ∃ ρ : Cn n → ℝ, IsRadialMollifier ρ := by
  let k := fun x : Cn n => Real.smoothTransition (1 - euclideanLength x ^ 2)
  have hk : ContDiff ℝ ∞ k := by
    apply Real.smoothTransition.contDiff.comp
    apply contDiff_const.sub
    simp only [euclideanLength, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply ContDiff.sum
    intro j _
    exact (contDiff_apply ℝ (fun _ => ℂ) j).norm_sq ℂ
  have hs : Function.support k ⊆ euclideanBall 0 1 := by
    intro x hx
    change k x ≠ 0 at hx
    change euclideanLength (x - 0) < 1
    rw [sub_zero]
    by_contra! h
    exact hx (Real.smoothTransition.zero_of_nonpos (by nlinarith))
  have hc : HasCompactSupport k := by
    apply (Radial.compact 0 zero_le_one).of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (hs.trans (fun x hx => (show euclideanDist x 0 < 1 from hx).le))
      (Radial.compact 0 zero_le_one).isClosed
  have hn : 0 ≤ k := fun x => Real.smoothTransition.nonneg _
  let c := ∫ x, k x
  have hp : 0 < c := hk.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn
    (x := 0) (by simp [k, euclideanLength])
  refine ⟨fun x => c⁻¹ * k x, contDiff_const.mul hk, fun x => mul_nonneg
    (inv_nonneg.mpr hp.le) (hn x), fun x y h => by simp only [k,h], ?_, ?_⟩
  · intro x hx
    exact hs (show k x ≠ 0 from fun h => hx (by simp [h]))
  · rw [lebesgueVolume, integral_const_mul]
    exact inv_mul_cancel₀ hp.ne'

-- Differentiate the directional derivative, keeping the inner differential complex-linear.
private lemma second {g : ℂ → Cn n} {x : ℂ} {f : Cn n → ℝ}
    (hg : ContDiffAt ℂ 2 g x) (hf : ContDiffAt ℝ 2 f (g x)) (v : ℂ) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x v v =
      fderiv ℝ f (g x) (fderiv ℂ (fderiv ℂ g) x v v) +
      Hess f (g x) (fderiv ℂ g x v) (fderiv ℂ g x v) := by
  have e : (fun y => fderiv ℝ (f ∘ g) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (g y) (fderiv ℂ g y v) := by
    filter_upwards [hg.eventually (by simp), hg.continuousAt.eventually
      (hf.eventually (by simp))] with y hy hz
    rw [((hz.differentiableAt (by decide)).hasFDerivAt.comp y
      ((hy.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ)).fderiv]
    rfl
  have dg := (hg.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ
  have ddf := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by decide)).hasFDerivAt.comp x dg
  have ddg := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜 := ℂ))
  have hc := hf.comp x (hg.restrict_scalars ℝ)
  have lhs := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))
  have rhs := ddf.clm_apply (ddg.restrictScalars ℝ)
  have eq := congrArg (fun A : ℂ →L[ℝ] ℝ => A v)
    (lhs.fderiv.symm.trans (e.fderiv_eq.trans rhs.fderiv))
  simpa [Hess] using eq

private lemma lap {g : ℂ → Cn n} {x : ℂ} {f : Cn n → ℝ}
    (hg : ContDiffAt ℂ 2 g x) (hf : ContDiffAt ℝ 2 f (g x)) :
    Δ (f ∘ g) x = traceH f (g x) (fderiv ℂ g x 1) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (f ∘ g)) x 1 1 +
    fderiv ℝ (fderiv ℝ (f ∘ g)) x Complex.I Complex.I = _
  rw [second hg hf, second hg hf, traceH]
  have e (A : ℂ →L[ℂ] Cn n) : A Complex.I = Complex.I • A 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have ee (A : ℂ →L[ℂ] ℂ →L[ℂ] Cn n) :
      A Complex.I Complex.I = -(A 1 1) := by
    rw [e, ← smul_apply, ← map_smul, smul_eq_mul, Complex.I_mul_I, map_neg,
      neg_apply]
  rw [ee, map_neg, e (fderiv ℂ g x)]
  abel

lemma smooth {f : Cn n → ℝ} (ho : IsOpen U) (hd : DifferentiableOn ℂ F U)
    (hm : MapsTo F U D) (hf : ContDiffOn ℝ 2 f D)
    (hp : IsPlurisubharmonicOn D (fun y => ↑(f y))) :
    IsPlurisubharmonicOn U (fun z => ↑(f (F z))) := by
  refine ⟨ho, ⟨(continuous_coe_real_ereal.comp_continuousOn
    (hf.continuousOn.comp hd.continuousOn hm)).upperSemicontinuousOn,
    fun _ _ => EReal.coe_ne_top _⟩, ?_⟩
  intro a v _ L t _
  have hl : Differentiable ℂ L := by unfold L; fun_prop
  let S := connectedComponentIn (L ⁻¹' U) t
  have hs : IsOpen S := (ho.preimage hl.continuous).connectedComponentIn
  have hL : MapsTo L S U := connectedComponentIn_subset _ _
  have hg : ContDiffOn ℂ 2 (F ∘ L) S :=
    (hd.comp hl.differentiableOn hL).contDiffOn hs
  apply (subharmonic_iff_laplacian_nonneg hs
    (hf.comp (hg.restrict_scalars ℝ) (hm.comp hL))).mpr
  intro x hx
  have hy := hm (hL hx)
  rw [lap (hg.contDiffAt (hs.mem_nhds hx)) (hf.contDiffAt (hp.1.mem_nhds hy))]
  by_cases h : fderiv ℂ (F ∘ L) x 1 = 0
  · simp [h, traceH]
  exact (traceCriterion hp.1 hf).mp hp _ hy _ h

private lemma restrictPSH (hu : IsPlurisubharmonicOn D u) {B : Set (Cn n)}
    (hb : IsOpen B) (hs : B ⊆ D) : IsPlurisubharmonicOn B u := by
  apply ofTest hb ⟨hu.2.1.1.mono hs, fun _ hx => hu.2.1.2 _ (hs hx)⟩
  intro b d hd a ha
  exact ⟨D, hu.1, hs ha, fun _ hr hr' => testLine hu b d hd a hr hr'⟩

private lemma localLimit (ho : IsOpen U) (hd : DifferentiableOn ℂ F U)
    (hu : IsPlurisubharmonicOn D u) {x : Cn m} (hx : x ∈ U) (hy : F x ∈ D)
    (hf : u (F x) ≠ ⊥) :
    ∃ G : Set (Cn m), IsOpen G ∧ x ∈ G ∧
      ∃ w, IsPlurisubharmonicOn G w ∧ EqOn w (u ∘ F) G := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hu.1 _ hy
  let B := ball (F x) r
  have hb : F x ∈ B := mem_ball_self hr
  have hp := restrictPSH hu isOpen_ball hs
  have hn : ∀ y ∈ B, ∃ a ∈ connectedComponentIn B y, u a ≠ ⊥ := by
    intro y h
    exact ⟨F x, (convex_ball (F x) r).isPreconnected.subset_connectedComponentIn
      h (Subset.refl B) hb, hf⟩
  obtain ⟨ρ,hρ⟩ := kernel n
  obtain ⟨hsm,hlim,hK⟩ := (regularization hp hn).2 hρ
  obtain ⟨δ,hδ,hsub⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)
    (hK _ isCompact_singleton (singleton_subset_iff.mpr hb)).1).exists
  have hpos : 0 < δ := hδ
  let G := U ∩ F ⁻¹' smoothingRegion B δ
  have hg : IsOpen G := hd.continuousOn.isOpen_inter_preimage ho
    (Regularization.region_open isOpen_ball hpos)
  refine ⟨G, hg, ⟨hx, hsub (mem_singleton _)⟩, ?_⟩
  obtain ⟨e, he, he', ht⟩ := exists_seq_strictAnti_tendsto' hpos
  have ht' : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun i => (he' i).1⟩
  have hm (i : ℕ) : MapsTo F G (smoothingRegion B (e i)) := by
    rintro z ⟨_,s,hds,hball⟩
    exact ⟨s, (he' i).2.trans hds, hball⟩
  have hB : MapsTo F G B := by
    intro z hz
    obtain ⟨s,hds,hball⟩ := hz.2
    apply hball
    simpa [euclideanBall,euclideanDist,euclideanLength] using hpos.trans hds
  let p := fun i z => (Regularization.conv u ρ (e i) (F z) : EReal)
  have hps (i) : IsPlurisubharmonicOn G (p i) := by
    obtain ⟨hc,hq⟩ := hsm _ (he' i).1
    exact smooth hg (hd.mono inter_subset_left) (hm i) (hc.of_le (by simp)) hq
  have ha (z) (hz : z ∈ G) : Antitone (fun i => p i z) := by
    intro i j hij
    exact EReal.coe_le_coe_iff.mpr ((hlim _ (hB hz)).1
      ⟨(he' j).1,hm j hz⟩ ⟨(he' i).1,hm i hz⟩ (he.antitone hij))
  refine ⟨_, pshDecreasing p hps ha, ?_⟩
  intro z hz
  exact tendsto_nhds_unique (tendsto_atTop_iInf (ha z hz)) ((hlim _ (hB hz)).2.comp ht')

end Pullback

theorem holomorphicPullback : Specs.holomorphicPullback := by
  intro m n U D F u hF hm hu
  have hd : DifferentiableOn ℂ F U :=
    differentiableOn_pi.mpr fun j => (holomorphicIff hF.1).mp (hF.2 j)
  apply ofTest hF.1 ⟨hu.2.1.1.comp hd.continuousOn hm,fun _ hx => hu.2.1.2 _ (hm hx)⟩
  intro b d hd' a ha
  by_cases h : u (F (b + a • d)) = ⊥
  · refine ⟨U,hF.1,ha,?_⟩
    intro r _ _ f _ _
    exact (show (u ∘ F) (b + a • d) = ⊥ from h).trans_le bot_le
  obtain ⟨G,hg,hx,w,hw,he⟩ := Pullback.localLimit hF.1 hd hu ha (hm ha) h
  refine ⟨G,hg,hx,?_⟩
  intro r hr hs f hc hf
  apply (he hx).symm.trans_le
  apply testLine hw b d hd' a hr hs f hc
  intro z hz
  exact (he (hs (sphere_subset_closedBall hz))).trans_le (hf z hz)

theorem pullbackAndSmoothMax : Specs.pullbackAndSmoothMax :=
  ⟨holomorphicPullback, smoothMax⟩

end FourVolumes.AN05
