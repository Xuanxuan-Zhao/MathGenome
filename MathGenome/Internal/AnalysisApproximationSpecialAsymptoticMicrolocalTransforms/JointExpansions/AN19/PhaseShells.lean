import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.Tannery
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DistributionOrder
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_NONSTATIONARY
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseShells
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Shells

variable {d N : ℕ} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}

/- The compact parameter set t + ‖v‖ = 1 includes the two limiting frequency regimes. -/
private abbrev Params (d N : ℕ) := (E d × E N) × ℝ × E d

private def domain (K : Set (E d × E N)) : Set (Params d N) :=
  K ×ˢ {p | 0 ≤ p.1 ∧ p.1 + ‖p.2‖ = 1}

private lemma compactDomain {K : Set (E d × E N)} (hK : IsCompact K) :
    IsCompact (domain K) := by
  apply hK.prod
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : E d) 1)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq (continuous_fst.add continuous_snd.norm) continuous_const)
  · rintro ⟨t,v⟩ ⟨ht,h⟩
    change 0 ≤ t at ht
    change t + ‖v‖ = 1 at h
    exact ⟨⟨ht, by change t ≤ 1; linarith [norm_nonneg v]⟩,
      Metric.mem_closedBall.mpr (by simp; linarith)⟩

private lemma smoothJets (h : IsPhase Ω φ) (p : Params d N) (hp : p.1 ∈ Ω) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun r : Params d N =>
      iteratedFDeriv ℝ j (normalized φ r.2.1 r.2.2) r.1) p := by
  induction j generalizing p with
  | zero =>
    apply (continuousMultilinearCurryFin0 ℝ (E d × E N) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p
      (f := fun r : Params d N => normalized φ r.2.1 r.2.2 r.1)
    exact (contDiffAt_snd.fst.mul ((h.2.1.contDiffAt (h.1.1.mem_nhds hp)).comp p
      contDiffAt_fst)).sub (contDiffAt_fst.fst.inner ℝ contDiffAt_snd.snd)
  | succ j ih =>
    have hd : ContDiffAt ℝ ∞ (fun r : Params d N =>
        fderiv ℝ (iteratedFDeriv ℝ j (normalized φ r.2.1 r.2.2)) r.1) p := by
      apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_fst (by simp)
      exact (ih p hp).comp (p,p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j+1) => E d × E N) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p hd

private def slope (φ : E d × E N → ℝ) (p : Params d N) :=
  ‖fderiv ℝ (normalized φ p.2.1 p.2.2) p.1‖

private lemma slopeCont (h : IsPhase Ω φ) (p : Params d N) (hp : p.1 ∈ Ω) :
    ContinuousAt (slope φ) p := by
  simpa only [norm_iteratedFDeriv_one, slope] using! (smoothJets h p hp 1).continuousAt.norm

private lemma stationary (h : NondegeneratePhase Ω φ) {q : E d × E N} (hq : q ∈ Ω)
    {t : ℝ} {v : E d} (ht : 0 ≤ t) (he : t + ‖v‖ = 1)
    (hz : slope φ (q,t,v) = 0) :
    0 < t ∧ 0 < ‖v‖ ∧ q ∈ criticalSet Ω φ ∧
      ∀ z, t * (phaseLift φ q).2 z = dot z v := by
  have hd := ((h.1.2.1.contDiffAt (h.1.1.1.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt
  let L := (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ (E d) (E N))
  have hf : normalized φ t v = fun p => t * φ p - L p := by
    ext p
    exact congrArg (t * φ p - ·) (real_inner_comm _ _)
  change ‖fderiv ℝ (normalized φ t v) q‖ = 0 at hz
  erw [hf, ((hd.const_mul t).sub L.hasFDerivAt).fderiv, norm_eq_zero, sub_eq_zero] at hz
  have eq (p : E d × E N) : t * fderiv ℝ φ q p = dot p.1 v := by
    exact (DFunLike.congr_fun hz p).trans (real_inner_comm p.1 v)
  have tp : 0 < t := by
    by_contra! hh
    have ht0 := le_antisymm hh ht
    have e := eq (v,0)
    simp [ht0, dot] at e
    nlinarith
  have hc : q ∈ criticalSet Ω φ := by
    refine ⟨hq, fun j => (mul_eq_zero.mp ?_).resolve_left tp.ne'⟩
    exact (eq (0,EuclideanSpace.single j 1)).trans (inner_zero_left _)
  have ez (z : E d) : t * (phaseLift φ q).2 z = dot z v := by
    unfold phaseLift
    dsimp
    erw [(hd.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)).fderiv]
    exact eq (z,0)
  refine ⟨tp, norm_pos_iff.mpr ?_, hc, ez⟩
  intro hv
  apply (h.2 q hc).2
  ext z
  exact (mul_eq_zero.mp ((ez z).trans (by simp [dot,hv]))).resolve_left tp.ne'

theorem phaseEstimates : Expected.phaseEstimates := by
  intro d N Ω φ h K hs hk
  constructor
  · intro j
    obtain ⟨B,hB⟩ := (compactDomain hk).exists_bound_of_continuousOn
      (f := fun r => iteratedFDeriv ℝ j (normalized φ r.2.1 r.2.2) r.1)
      (fun p hp => (smoothJets h.1 p (hs hp.1) j).continuousAt.continuousWithinAt)
    exact ⟨B,fun q hq t ht v hv => hB (q,t,v) ⟨hq,ht,hv⟩⟩
  let F : Params d N → ℝ := fun p => slope φ p + min p.2.1 ‖p.2.2‖
  have hf : ContinuousOn F (domain K) := fun p hp =>
    ((slopeCont h.1 p (hs hp.1)).add (continuous_snd.fst.min
      continuous_snd.snd.norm).continuousAt).continuousWithinAt
  have pos : ∀ p ∈ domain K, 0 < F p := by
    rintro ⟨q,t,v⟩ ⟨hq,ht,he⟩
    change 0 < slope φ (q,t,v) + min t ‖v‖
    rcases (show 0 ≤ slope φ (q,t,v) from norm_nonneg _).eq_or_lt with hz|hz
    · obtain ⟨ht',hv',_⟩ := stationary h (hs hq) ht he hz.symm
      exact add_pos_of_nonneg_of_pos hz.le (lt_min ht' hv')
    · exact add_pos_of_pos_of_nonneg hz (le_min ht (norm_nonneg _))
  obtain ⟨b,hb,hb'⟩ := (compactDomain hk).exists_forall_le' hf pos
  refine ⟨b/2, by linarith, ?_⟩
  intro q hq t ht v hv hor
  have H : b ≤ ‖fderiv ℝ (normalized φ t v) q‖ + min t ‖v‖ :=
    hb' (q,t,v) ⟨hq,ht,hv⟩
  linarith [min_le_iff.mpr hor]

private lemma dilate (h : IsPhase Ω φ) {q : E d × E N} (hq : q ∈ Ω)
    {r : ℝ} (hr : 0 < r) (z : E d) (u : E N) :
    fderiv ℝ φ (q.1,r • q.2) (z,r • u) = r * fderiv ℝ φ q (z,u) := by
  let L := (ContinuousLinearMap.fst ℝ (E d) (E N)).prod
    (r • ContinuousLinearMap.snd ℝ (E d) (E N))
  have hd (p) (hp : p ∈ Ω) := ((h.2.1.contDiffAt (h.1.1.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt
  have eq : φ ∘ L =ᶠ[𝓝 q] fun p => r * φ p :=
    (h.1.1.eventually_mem hq).mono fun p hp => h.2.2 p hp r hr
  have H := ((hd (L q) ((h.1.2 q hq).2 r hr)).comp q L.hasFDerivAt).unique
    (((hd q hq).const_mul r).congr_of_eventuallyEq eq)
  exact DFunLike.congr_fun H (z,u)

private lemma lift_apply (h : IsPhase Ω φ) {q : E d × E N} (hq : q ∈ Ω) (z : E d) :
    (phaseLift φ q).2 z = fderiv ℝ φ q (z,0) := by
  have hd := ((h.2.1.contDiffAt (h.1.1.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt
  unfold phaseLift
  dsimp
  erw [(hd.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)).fderiv]
  rfl

private lemma scaleCritical {a : E d × E N → ℂ} (h : IsPhase Ω φ)
    {q : E d × E N} (hq : q ∈ criticalSet Ω φ ∩ phaseEssentialSupport a)
    {r : ℝ} (hr : 0 < r) :
    (q.1,r • q.2) ∈ criticalSet Ω φ ∩ phaseEssentialSupport a := by
  refine ⟨⟨(h.1.2 q hq.1.1).2 r hr, ?_⟩, smul_ne_zero hr.ne' hq.2.1, ?_⟩
  · intro j
    have e := dilate h hq.1.1 hr 0 (EuclideanSpace.single j 1)
    rw [show ((0 : E d),r • EuclideanSpace.single j (1 : ℝ)) = r • ((0 : E d),EuclideanSpace.single j (1 : ℝ)) by simp [Prod.smul_mk], map_smul, smul_eq_mul] at e
    exact (mul_left_cancel₀ hr.ne' e).trans (hq.1.2 j)
  · rintro ⟨V,hV,hp,hb⟩
    apply hq.2.2
    refine ⟨V,hV,?_,hb⟩
    simpa [inv_smul_smul₀ hr.ne'] using (hV.2 _ hp).2 r⁻¹ (inv_pos.mpr hr)

private def defect (ξ v : E d) := ‖‖ξ‖ • v - ‖v‖ • ξ‖

private lemma noZero {a : E d × E N → ℂ} {x ξ : E d}
    (h : NondegeneratePhase Ω φ) (hx : ξ ≠ 0) (ho : outside Ω φ a x ξ)
    {q : E d × E N} (hq : q ∈ Ω) (ha : q ∈ phaseEssentialSupport a)
    (he : q.1 = x) {t : ℝ} {v : E d} (ht : 0 ≤ t) (hv : t + ‖v‖ = 1)
    (hd : defect ξ v = 0) : slope φ (q,t,v) ≠ 0 := by
  intro hz
  obtain ⟨tp,vp,hc,hl⟩ := stationary h hq ht hv hz
  have hr := div_pos (mul_pos tp (norm_pos_iff.mpr hx)) vp
  apply ho _ (scaleCritical h.1 ⟨hc,ha⟩ hr) he
  intro z
  rw [lift_apply h.1 ((h.1.1.2 q hq).2 _ hr)]
  have e := dilate h.1 hq hr z 0
  rw [smul_zero, ← lift_apply h.1 hq] at e
  rw [e]
  have eq := congrArg (dot z) (sub_eq_zero.mp (norm_eq_zero.mp hd))
  simp only [dot, real_inner_smul_right] at eq
  rw [div_mul_eq_mul_div, div_eq_iff vp.ne', mul_comm t, mul_assoc, hl]
  exact eq.trans (mul_comm _ _)

private lemma distanceFunction (S : Set (E d × E N)) :
    ∃ f : E d × E N → ℝ, Continuous f ∧ (∀ q, 0 ≤ f q) ∧
      ∀ q, f q = 0 ↔ q ∈ closure S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, by simp⟩
  exact ⟨fun q => Metric.infDist q S, Metric.continuous_infDist_pt S,
    fun _ => Metric.infDist_nonneg, fun _ => (Metric.mem_closure_iff_infDist_zero hs).symm⟩

private lemma cone {ξ : E d} (hx : ξ ≠ 0) {c : ℝ} (hc : 0 < c) :
    JointAnalysis.AN11.IsOpenCone {v | defect ξ v < c * ‖v‖} ∧
      defect ξ ξ < c * ‖ξ‖ := by
  refine ⟨⟨isOpen_lt (by unfold defect; fun_prop) (by fun_prop), by simp [defect], ?_⟩, ?_⟩
  · intro v hv t ht
    change defect ξ v < c * ‖v‖ at hv
    change defect ξ (t • v) < c * ‖t • v‖
    unfold defect
    rw [norm_smul, Real.norm_of_nonneg ht.le, smul_comm ‖ξ‖ t, ← smul_smul,
        ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, mul_left_comm c]
    exact mul_lt_mul_of_pos_left hv ht
  · simpa [defect] using mul_pos hc (norm_pos_iff.mpr hx)

/- The sum of four nonnegative terms has a positive minimum. The last three terms measure distance from the essential support, displacement in the base, and angular error. -/
theorem separation : Expected.separation := by
  intro d N Ω φ a x ξ h hx ho K hs hk
  obtain ⟨f,hf,hn,hz⟩ := distanceFunction (phaseEssentialSupport a)
  let F : Params d N → ℝ := fun p =>
    slope φ p + f p.1 + dist p.1.1 x + defect ξ p.2.2
  have hF : ContinuousOn F (domain K) := by
    intro p hp
    exact ((((slopeCont h.1 p (hs hp.1)).add (hf.comp continuous_fst).continuousAt).add
      (continuous_fst.fst.dist continuous_const).continuousAt).add
      (show Continuous (fun r : Params d N => defect ξ r.2.2) by
        unfold defect; fun_prop).continuousAt).continuousWithinAt
  have pos : ∀ p ∈ domain K, 0 < F p := by
    rintro ⟨q,t,v⟩ ⟨hq,ht,hv⟩
    change 0 < slope φ (q,t,v) + f q + dist q.1 x + defect ξ v
    have h1 : 0 ≤ slope φ (q,t,v) := norm_nonneg _
    have h2 := hn q
    have h3 : 0 ≤ dist q.1 x := dist_nonneg
    have h4 : 0 ≤ defect ξ v := norm_nonneg _
    by_contra! hle
    have ha : q ∈ phaseEssentialSupport a := by
      refine ⟨(h.1.1.2 q (hs hq)).1, ?_⟩
      rintro ⟨V,hV,hqV,hb⟩
      obtain ⟨p,hp,hpV⟩ := mem_closure_iff.mp ((hz q).mp (by linarith)) V hV.1 hqV
      exact hpV.2 ⟨V,hV,hp,hb⟩
    exact noZero h hx ho (hs hq) ha (dist_eq_zero.mp (by linarith))
      (t := t) (v := v) ht hv (by linarith) (by linarith)
  obtain ⟨b,hb,hb'⟩ := (compactDomain hk).exists_forall_le' hF pos
  have hc : 0 < b/4 := by linarith
  refine ⟨{q | f q < b/4}, isOpen_lt hf continuous_const,
    fun q hq => ((hz q).mpr (subset_closure hq.2)).trans_lt hc,
    Metric.ball x (b/4), Metric.ball_mem_nhds x hc,
    _, (cone hx hc).1, (cone hx hc).2, b/4, hc, ?_⟩
  intro q hq hqx t ht v hv he
  have hq' : f q < b/4 := hq.2
  have hd := lt_of_lt_of_le (show defect ξ v < b/4 * ‖v‖ from hv)
    (mul_le_of_le_one_right hc.le (show ‖v‖ ≤ 1 by linarith))
  have lo : b ≤ ‖fderiv ℝ (normalized φ t v) q‖ + f q + dist q.1 x + defect ξ v :=
    hb' (q,t,v) ⟨hq.1,ht,he⟩
  linarith [Metric.mem_ball.mp hqx]

section jets
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {g : X → ℂ}

private lemma partialSmooth (hs : IsOpen S) (hg : ContDiffOn ℝ ∞ g S) (l : List X) :
    ContDiffOn ℝ ∞ (partials l g) S := by
  induction l with
  | nil => exact hg
  | cons z l ih =>
    exact (ih.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const

private lemma permPartial (hs : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    {l l' : List X} (hp : l.Perm l') :
    Set.EqOn (partials l g) (partials l' g) S := by
  induction hp with
  | nil => exact Set.eqOn_refl _ _
  | cons z _ ih =>
    intro x hx
    exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      ((hs.eventually_mem hx).mono fun _ h => ih h)) z
  | swap z w l =>
    intro x hx
    have h := (partialSmooth hs hg l).contDiffAt (hs.mem_nhds hx)
    have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    change fderiv ℝ (fun y => fderiv ℝ (partials l g) y z) x w =
      fderiv ℝ (fun y => fderiv ℝ (partials l g) y w) x z
    rw [fderiv_clm_apply hd (differentiableAt_const z), fderiv_clm_apply hd (differentiableAt_const w)]
    simp
    exact h.isSymmSndFDerivAt (by simp) w z
  | trans _ _ h1 h2 => exact h1.trans h2

private lemma asPartial (hs : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    {j : ℕ} (v : Fin j → X) :
    Set.EqOn (fun x => iteratedFDeriv ℝ j g x v) (partials (List.ofFn v) g) S := by
  induction j with
  | zero => simp [partials]; exact Set.eqOn_refl _ _
  | succ j ih =>
    intro x hx
    have h := (hg.contDiffAt (hs.mem_nhds hx)).iteratedFDeriv_right
      (m := ∞) (i := j) (by simp)
    dsimp only
    rw [(h.differentiableAt (by simp)).iteratedFDeriv_succ_apply_left', List.ofFn_succ]
    exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      ((hs.eventually_mem hx).mono fun _ h' => ih (Fin.tail v) h')) (v 0)

/- Repeated Banach–Steinhaus converts estimates in fixed directions into operator norm bounds. -/
private lemma boundedJets [CompleteSpace X] {ι : Type} {j : ℕ}
    (T : ι → X [×j]→L[ℝ] ℂ)
    (h : ∀ v, ∃ C, ∀ i, ‖T i v‖ ≤ C) : ∃ C, ∀ i, ‖T i‖ ≤ C := by
  induction j with
  | zero =>
    obtain ⟨C,hC⟩ := h 0
    exact ⟨C,fun i => by rw [← (continuousMultilinearCurryFin0 ℝ X ℂ).norm_map]; exact hC i⟩
  | succ j ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => X) ℂ
    obtain ⟨C,hC⟩ := banach_steinhaus (g := fun i => L (T i))
      (fun x => ih (fun i => L (T i) x) fun v => h (Fin.cons x v))
    exact ⟨C,fun i => (L.norm_map _).symm.trans_le (hC i)⟩

end jets

private def mixedList (v : List (E d)) (w : List (E N)) :=
  v.map (fun x => (x,(0 : E N))) ++ w.map (fun t => ((0 : E d),t))

private lemma arbitraryPartials {ι : Type} {S : Set (E d × E N)} (hs : IsOpen S)
    {g : ι → E d × E N → ℂ} {q : ι → E d × E N}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) S) (hq : ∀ i, q i ∈ S)
    (hb : ∀ v w, ∃ C, ∀ i, ‖partials (mixedList v w) (g i) (q i)‖ ≤ C)
    (l : List (E d × E N)) (v : List (E d)) (w : List (E N)) :
    ∃ C, ∀ i, ‖partials (l ++ mixedList v w) (g i) (q i)‖ ≤ C := by
  induction l generalizing v w with
  | nil => exact hb v w
  | cons p l ih =>
    obtain ⟨B,hB⟩ := ih (p.1 :: v) w
    obtain ⟨C,hC⟩ := ih v (p.2 :: w)
    refine ⟨B+C, fun i => ?_⟩
    have perm (z : E d × E N) (l₁ l₂ : List (E d × E N)) :=
      permPartial hs (hg i) (List.perm_middle (a := z) (l₁ := l₁) (l₂ := l₂)).symm (hq i)
    change ‖fderiv ℝ (partials (l ++ mixedList v w) (g i)) (q i) p‖ ≤ _
    rw [show p = (p.1,(0 : E N)) + ((0 : E d),p.2) by simp, map_add]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact (congrArg norm (perm (p.1,0) l (mixedList v w))).trans_le (hB i)
    · have e := perm (0,p.2) (l ++ v.map (fun x => (x,0))) (w.map (fun t => (0,t)))
      simp only [List.append_assoc] at e
      exact (congrArg norm e).trans_le (hC i)

private def dilation (d N : ℕ) (R : ℝ) : E d × E N →L[ℝ] E d × E N :=
  (ContinuousLinearMap.fst ℝ (E d) (E N)).prod (R • ContinuousLinearMap.snd ℝ (E d) (E N))

private def scaled (a : E d × E N → ℂ) (μ R : ℝ) :=
  (R ^ (-μ) : ℝ) • (a ∘ dilation d N R)

variable {U : Opens (E d)} {μ : ℝ} {a : E d × E N → ℂ}

private lemma scaledMixed (ha : phaseSymbol U μ a) {R : ℝ} (hr : 0 < R)
    (v : List (E d)) (w : List (E N)) :
    Set.EqOn (partials (mixedList v w) (scaled a μ R))
      (fun q => (R ^ ((w.length : ℝ) - μ) : ℝ) •
        partials (mixedList v w) a (dilation d N R q)) ((U : Set (E d)) ×ˢ Set.univ) := by
  have ho := U.isOpen.prod (isOpen_univ (X := E N))
  have step (v' : List (E d)) (w' : List (E N))
      (ih : Set.EqOn (partials (mixedList v' w') (scaled a μ R))
        (fun q => (R ^ ((w'.length : ℝ) - μ) : ℝ) •
          partials (mixedList v' w') a (dilation d N R q)) ((U : Set (E d)) ×ˢ Set.univ))
      (p : E d × E N) {q} (hq : q ∈ (U : Set (E d)) ×ˢ Set.univ) :
      partials (p :: mixedList v' w') (scaled a μ R) q =
      (R ^ ((w'.length : ℝ) - μ) : ℝ) •
        fderiv ℝ (partials (mixedList v' w') a) (dilation d N R q) (dilation d N R p) := by
    have hd := (((partialSmooth ho ha.1 (mixedList v' w')).contDiffAt
      (ho.mem_nhds (show dilation d N R q ∈ (U : Set (E d)) ×ˢ Set.univ from
        ⟨hq.1,trivial⟩))).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (((hd.comp q (dilation d N R).hasFDerivAt).const_smul
      (R ^ ((w'.length : ℝ) - μ) : ℝ)).congr_of_eventuallyEq
        ((ho.eventually_mem hq).mono fun _ h => ih h)).fderiv p
  induction v with
  | cons z v ih =>
    intro q hq
    have e := step v w ih (z,0) hq
    rw [show dilation d N R (z,0) = (z,0) by simp [dilation]] at e
    exact e
  | nil =>
    induction w with
    | nil => intro q hq; simp [scaled,mixedList,partials]
    | cons u w ih =>
      intro q hq
      have e := step [] w ih (0,u) hq
      rw [show dilation d N R (0,u) = R • ((0 : E d),u) by simp [dilation,Prod.smul_mk],
        map_smul, smul_smul, ← Real.rpow_add_one hr.ne'] at e
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_right_comm]
      exact e

private lemma weightRatio {K : Set (E d × E N)} (hk : IsCompact K)
    (hn : ∀ p ∈ K, p.2 ≠ 0) (s : ℝ) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ q ∈ K, (rho (R • q.2) / R) ^ s ≤ C := by
  let F : ℝ × (E d × E N) → ℝ := fun p => Real.sqrt (p.1 ^ 2 + ‖p.2.2‖ ^ 2)
  have hF : Continuous F := by unfold F; fun_prop
  have hs : ContinuousOn (fun p => F p ^ s) (Set.Icc (0 : ℝ) 1 ×ˢ K) := by
    intro p hp
    have h : 0 < F p := Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr (hn _ hp.2)) _))
    exact ((Real.continuousAt_rpow_const _ s (.inl h.ne')).comp hF.continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn hs
  refine ⟨C, fun R hR q hq => ?_⟩
  have hr : 0 < R := zero_lt_one.trans_le hR
  have e : rho (R • q.2) / R = F (R⁻¹,q) := by
    simp only [rho,F,norm_smul, Real.norm_of_nonneg hr.le]
    rw [show Real.sqrt (1 + (R * ‖q.2‖) ^ 2) / R =
      Real.sqrt ((1 + (R * ‖q.2‖) ^ 2) / R ^ 2) by
        rw [Real.sqrt_div (by positivity),Real.sqrt_sq hr.le]]
    congr 1
    rw [add_div, one_div, inv_pow, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')]
  rw [e]
  exact (le_abs_self _).trans (hC (R⁻¹,q) ⟨⟨inv_nonneg.mpr hr.le,
    inv_le_one_of_one_le₀ hR⟩,hq⟩)

/- First scale the ordered derivatives from phaseBounds. Symmetry then allows arbitrary lists of directions. -/
theorem rescaling : Expected.rescaling := by
  intro d N U μ a ha K hs hk j
  let I := {p : ℝ × (E d × E N) // 1 ≤ p.1 ∧ p.2 ∈ K}
  let q : I → E d × E N := fun i => i.val.2
  let g : I → E d × E N → ℂ := fun i => scaled a μ i.val.1
  have ho := U.isOpen.prod (isOpen_univ (X := E N))
  have hg (i : I) : ContDiffOn ℝ ∞ (g i) ((U : Set (E d)) ×ˢ Set.univ) :=
    contDiffOn_const.smul (ha.1.comp (dilation d N i.val.1).contDiff.contDiffOn
      (fun _ hp => ⟨hp.1,trivial⟩))
  have hq (i : I) : q i ∈ (U : Set (E d)) ×ˢ Set.univ :=
    ⟨(hs i.property.2).1,trivial⟩
  have hb (v : List (E d)) (w : List (E N)) :
      ∃ C, ∀ i, ‖partials (mixedList v w) (g i) (q i)‖ ≤ C := by
    obtain ⟨B,hB,hB'⟩ := ha.2 (Prod.fst '' K) (by
      rintro _ ⟨p,hp,rfl⟩; exact (hs hp).1) (hk.image continuous_fst) v w
    obtain ⟨C,hC⟩ := weightRatio hk (fun _ hp => (hs hp).2) (μ - w.length)
    refine ⟨B*C,fun i => ?_⟩
    let R := i.val.1
    have hr : 0 < R := zero_lt_one.trans_le i.property.1
    have hi := hB' (dilation d N R (q i)) ⟨⟨q i,i.property.2,rfl⟩,trivial⟩
    change ‖partials (mixedList v w) (scaled a μ R) (q i)‖ ≤ _
    rw [scaledMixed ha hr v w (hq i), norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    apply (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hr.le _)).trans
    have e := hC R i.property.1 (q i) i.property.2
    rw [Real.div_rpow (show 0 ≤ rho (R • (q i).2) from Real.sqrt_nonneg _) hr.le] at e
    rw [← neg_sub, Real.rpow_neg hr.le, mul_comm, mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left e hB
  obtain ⟨B,hB⟩ := boundedJets (fun i => iteratedFDeriv ℝ j (g i) (q i)) (by
    intro v
    obtain ⟨C,hC⟩ := arbitraryPartials ho hg hq hb (List.ofFn v) [] []
    refine ⟨C,fun i => ?_⟩
    have e := asPartial ho (hg i) v (hq i)
    exact (congrArg norm e).trans_le (by simpa [mixedList] using hC i))
  exact ⟨B,fun R hr p hp => hB ⟨(R,p),hr,hp⟩⟩

section coordinates
open JointExpansions.AN15.Transport
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

private lemma jetOfNorm {f : Space k → ℂ} {y : Space k}
    (hf : ContDiffAt ℝ ∞ f y) {B : ℝ} {n : ℕ}
    (hb : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f y‖ ≤ B) : jetBound B y n f := by
  have hy : ‖f y‖ ≤ B := by simpa using hb 0 (Nat.zero_le n)
  induction n generalizing f with
  | zero => exact hy
  | succ n ih =>
    refine ⟨hy,fun i => ?_⟩
    have hd := hf.fderiv_right (m := ∞) (by simp)
    have h (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (partialD i f) y‖ ≤ B := by
      apply (norm_iteratedFDeriv_clm_apply_const (c := Pi.single i (1 : ℝ))
        hd (n := j) (by simp)).trans
      rw [norm_iteratedFDeriv_fderiv, Pi.norm_single, norm_one, one_mul]
      exact hb _ (Nat.succ_le_succ hj)
    exact ih (hd.clm_apply contDiffAt_const) h (by simpa using h 0 (Nat.zero_le _))

private lemma pullBound (e : Space k ≃L[ℝ] X) {g : X → ℂ} {y : Space k}
    {S : Set X} (hs : IsOpen S) (hg : ContDiffOn ℝ ∞ g S) (hy : e y ∈ S) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (g ∘ e) y‖ ≤
      ‖iteratedFDeriv ℝ j g (e y)‖ * ‖e.toContinuousLinearMap‖ ^ j := by
  have ho := hs.preimage e.toContinuousLinearMap.continuous
  have he := e.toContinuousLinearMap.iteratedFDerivWithin_comp_right
    hg hs.uniqueDiffOn ho.uniqueDiffOn (x := y) hy (i := j) (by simp)
  erw [iteratedFDerivWithin_of_isOpen j ho (show y ∈ _ from hy),
    iteratedFDerivWithin_of_isOpen j hs hy] at he
  erw [he]
  simpa using (iteratedFDeriv ℝ j g (e y)).norm_compContinuousLinearMap_le
    (fun _ => e.toContinuousLinearMap)

variable [FiniteDimensional ℝ X]

private lemma lowerEnergy (e : Space k ≃L[ℝ] X) (c B : ℝ) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : X →L[ℝ] ℝ, c ≤ ‖L‖ → ‖L‖ ≤ B →
      δ ^ 2 ≤ ∑ i, ‖L (e (Pi.single i 1))‖ ^ 2 := by
  let K := Metric.closedBall (0 : X →L[ℝ] ℝ) B ∩ {L | c ≤ ‖L‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  let F := fun L : X →L[ℝ] ℝ => ∑ i, ‖L (e (Pi.single i 1))‖ ^ 2
  have hp : ∀ L ∈ K, 0 < F L := by
    intro L hL
    by_contra! hneg
    have h0 : L.comp e.toContinuousLinearMap = 0 := by
      apply ContinuousLinearMap.coe_injective
      apply (Pi.basisFun ℝ (Fin k)).ext
      intro i
      have hi := (Finset.single_le_sum (f := fun i => ‖L (e (Pi.single i 1))‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hneg
      rw [Pi.basisFun_apply]
      change L (e (Pi.single i 1)) = 0
      exact norm_eq_zero.mp (by nlinarith)
    have hl : L = 0 := by
      ext z
      obtain ⟨y,rfl⟩ := e.surjective z
      exact DFunLike.congr_fun h0 y
    have := hc.trans_le hL.2
    simp [hl] at this
  obtain ⟨b,hb,hl⟩ := hk.exists_forall_le' (f := F) (by unfold F; fun_prop) hp
  exact ⟨Real.sqrt b,Real.sqrt_pos.mpr hb,fun L h1 h2 => by
    rw [Real.sq_sqrt hb.le]; exact hl L ⟨by simpa using h2,h1⟩⟩

variable [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] in
private lemma integralCoordinates (e : Space k ≃L[ℝ] X) (ν : Measure X) [ν.IsAddHaarMeasure] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : X → ℂ, ‖∫ x, f x ∂ν‖ = D * ‖∫ y, f (e y)‖ := by
  let μ := ν.map e.symm
  have : μ.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν
  let D := μ.addHaarScalarFactor volume
  refine ⟨D,D.property, fun f => ?_⟩
  have he : (∫ y, f (e y) ∂μ) = ∫ x, f x ∂ν := by
    have h := e.symm.toHomeomorph.measurableEmbedding.integral_map
      (μ := ν) (fun y => f (e y))
    simpa [μ] using h
  rw [← he, Measure.isAddLeftInvariant_eq_smul μ volume, integral_smul_nnreal_measure,
    NNReal.smul_def, norm_smul]
  exact congrArg (· * ‖∫ y, f (e y)‖) (Real.norm_of_nonneg D.property)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private lemma pullJet (e : Space k ≃L[ℝ] X) {S : Set X} (hs : IsOpen S)
    {g : X → ℂ} (hg : ContDiffOn ℝ ∞ g S) {y : Space k} (hy : e y ∈ S)
    {B : ℝ} {n m : ℕ} (hn : n ≤ m)
    (hb : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g (e y)‖ ≤ B) :
    jetBound (B * max 1 ‖e.toContinuousLinearMap‖ ^ m) y n (g ∘ e) := by
  apply jetOfNorm ((hg.contDiffAt (hs.mem_nhds hy)).comp y e.contDiff.contDiffAt)
  intro j hj
  apply (pullBound e hs hg hy j).trans
  exact mul_le_mul (hb j hj) ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) j).trans
    (pow_le_pow_right₀ (le_max_left _ _) (hj.trans hn))) (by positivity)
      ((norm_nonneg _).trans (hb j hj))

/- Transport AN15 to a finite-dimensional normed space with any additive Haar measure. The choice of linear coordinates only changes the uniform constants. -/
theorem uniformIBP (ν : Measure X) [ν.IsAddHaarMeasure] {K : Set X} (hk : IsCompact K)
    (n : ℕ) (c B : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : X → ℝ) (b : X → ℂ) (S : Set X), IsOpen S →
      ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ b → tsupport b ⊆ K →
      (∀ x ∈ tsupport b, x ∈ S ∧ c ≤ ‖fderiv ℝ φ x‖ ∧
        (∀ j ≤ n+1, ‖iteratedFDeriv ℝ j φ x‖ ≤ B) ∧
        ∀ j ≤ n, ‖iteratedFDeriv ℝ j b x‖ ≤ B) →
      ∀ r : ℝ, 1 ≤ r →
        ‖∫ x, Complex.exp (Complex.I * r * (φ x : ℂ)) * b x ∂ν‖ ≤ C * (r ^ n)⁻¹ := by
  let k := Module.finrank ℝ X
  let e : Space k ≃L[ℝ] X := ContinuousLinearEquiv.ofFinrankEq (by simp [Space,k])
  obtain ⟨D,hD,eq⟩ := integralCoordinates e ν
  obtain ⟨δ,hδ,hE⟩ := lowerEnergy e c B hc
  obtain ⟨C,hC,h⟩ := JointExpansions.AN15.nonstationaryUniform (e ⁻¹' K)
    (e.toHomeomorph.isCompact_preimage.mpr hk) n δ
    (B * max 1 ‖e.toContinuousLinearMap‖ ^ (n+1)) hδ
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro φ b S hs hp hb ht hj r hr
  rw [eq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  let f := Complex.ofRealCLM ∘ φ
  have hf : ContDiffOn ℝ ∞ f S := Complex.ofRealCLM.contDiff.comp_contDiffOn hp
  refine h (f ∘ e) (b ∘ e) (hb.comp e.contDiff)
    ((tsupport_comp_subset_preimage b e.continuous).trans (Set.preimage_mono ht)) ?_ r hr
  intro y hy
  obtain ⟨hyS,hc',hp',hb'⟩ := hj _ (tsupport_comp_subset_preimage b e.continuous hy)
  refine ⟨?_, le_rfl, ?_, ?_, pullJet e isOpen_univ hb.contDiffOn (Set.mem_univ _)
    (Nat.le_succ n) hb'⟩
  · filter_upwards [e.continuous.continuousAt.eventually (hs.eventually_mem hyS)] with z hz
    exact (hf.contDiffAt (hs.mem_nhds hz)).comp z e.contDiff.contDiffAt
  · have hd := ((hp.contDiffAt (hs.mem_nhds hyS)).differentiableAt (by simp)).hasFDerivAt
    have hh := hE _ hc' (by simpa using hp' 1 (Nat.le_add_left _ _))
    apply hh.trans
    apply Finset.sum_le_sum
    intro i _
    unfold partialD
    have de := (Complex.ofRealCLM.hasFDerivAt.comp (e y) hd).comp y e.hasFDerivAt
    erw [de.fderiv]
    simp
  · have hj' := pullJet e hs hf hyS (B := B) (le_refl (n+1)) (by
      intro j hj
      have he := Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left (hp _ hyS) hs.uniqueDiffOn
        hyS (i := j) (by simp)
      rw [iteratedFDerivWithin_of_isOpen j hs hyS, iteratedFDerivWithin_of_isOpen j hs hyS] at he
      exact he.trans_le (hp' j hj))
    exact hj'.2

end coordinates

section uniform
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type} {K : Set X} {n : ℕ} {f g : ι → X → ℂ}

private def jets (K : Set X) (n : ℕ) (f : ι → X → ℂ) : Prop :=
  ∀ j ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C

private lemma jets.mul (hf : jets K n f) (hg : jets K n g) {S : Set X}
    (hs : IsOpen S) (hk : K ⊆ S) (h : ∀ i, ContDiffOn ℝ ∞ (f i) S)
    (h' : ∀ i, ContDiffOn ℝ ∞ (g i) S) :
    jets K n (fun i x => f i x * g i x) := by
  intro j hj
  have b (l : ℕ) (hl : l < j+1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K,
      (j.choose l : ℝ) * ‖iteratedFDeriv ℝ l (f i) x‖ *
      ‖iteratedFDeriv ℝ (j-l) (g i) x‖ ≤ C := by
    obtain ⟨A,ha,ha'⟩ := hf l (by omega)
    obtain ⟨B,hb,hb'⟩ := hg (j-l) (by omega)
    refine ⟨(j.choose l : ℝ) * A * B,by positivity,fun i x hx => ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ha' i x hx) (by positivity))
      (hb' i x hx) (by positivity) (by positivity)
  choose! C hC hC' using b
  refine ⟨∑ l ∈ Finset.range (j+1), C l,Finset.sum_nonneg
    (fun l hl => hC l (Finset.mem_range.mp hl)),fun i x hx => ?_⟩
  have e := norm_iteratedFDerivWithin_mul_le (h i) (h' i) hs.uniqueDiffOn
    (hk hx) (n := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ hs (hk hx)] at e
  apply e.trans
  apply Finset.sum_le_sum
  intro l hl
  rw [iteratedFDerivWithin_of_isOpen _ hs (hk hx),
    iteratedFDerivWithin_of_isOpen _ hs (hk hx)]
  exact hC' l (Finset.mem_range.mp hl) i x hx

private lemma jets.common (hf : jets K n f) :
    ∃ B : ℝ, ∀ i, ∀ x ∈ K, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B := by
  unfold jets at hf
  choose! C hC hC' using hf
  refine ⟨∑ l ∈ Finset.range (n+1), C l, fun i x hx j hj => (hC' j hj i x hx).trans ?_⟩
  exact Finset.single_le_sum (f := C) (fun l hl => hC l (by simpa using hl)) (by simpa)

end uniform

private def shellAmp (a : E d × E N → ℂ) (μ R : ℝ) (ψ : E N → ℂ) (f : E d → ℂ)
    (p : E d × E N) := scaled a μ R p * ψ p.2 * f p.1

private lemma shellSupport (h : data U Ω φ μ a) {ψ : E N → ℂ} (hp : annular ψ) :
    ∃ K ⊆ Ω, IsCompact K ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : E d → ℂ,
      tsupport (shellAmp a μ R ψ f) ⊆ K := by
  obtain ⟨L,hl,hs,ha⟩ := h.2.2.1
  let F : (E d × E N) × E N → E d × E N := fun p => (p.1.1,‖p.2‖ • p.1.2)
  have hn (u : E N) (hu : u ∈ tsupport ψ) : u ≠ 0 := by
    rintro rfl
    exact (notMem_tsupport_iff_eventuallyEq.mpr hp.2.2) hu
  have hk := (hl.prod (show IsCompact (tsupport ψ) from hp.2.1)).image
    (show Continuous F by unfold F; fun_prop)
  refine ⟨F '' (L ×ˢ tsupport ψ),?_,hk,?_⟩
  · rintro _ ⟨⟨q,u⟩,⟨hq,hu⟩,rfl⟩
    exact (h.2.1.1.1.2 q (hs hq)).2 _ (norm_pos_iff.mpr (hn u hu))
  · intro R hR f
    apply closure_minimal _ hk.isClosed
    intro p hne
    change scaled a μ R p * ψ p.2 * f p.1 ≠ 0 at hne
    have hu := subset_tsupport ψ (show p.2 ∈ Function.support ψ from
      right_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hr := zero_lt_one.trans_le hR
    have hm : (p.1,R • p.2) ∈ tsupport a := by
      apply subset_tsupport
      intro he
      exact left_ne_zero_of_mul (left_ne_zero_of_mul hne) (by
        change (R ^ (-μ) : ℝ) • a (p.1,R • p.2) = 0
        rw [he,smul_zero])
    refine ⟨(_,p.2),⟨ha _ hm (smul_ne_zero hr.ne' (hn _ hu)),hu⟩,?_⟩
    simp only [F,norm_smul,Real.norm_of_nonneg hr.le,smul_smul]
    rw [mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hn _ hu)),
      one_mul, inv_mul_cancel₀ hr.ne',one_smul]

private lemma smoothShell (h : data U Ω φ μ a) {ψ : E N → ℂ} (hp : annular ψ)
    {R : ℝ} (hr : 1 ≤ R) {f : E d → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (shellAmp a μ R ψ f) := by
  obtain ⟨K,hs,_,hk⟩ := shellSupport h hp
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hm : p ∈ tsupport (shellAmp a μ R ψ f)
  · have hu := h.1 (hs (hk R hr f hm))
    have ha := h.2.2.2.1.1.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds
      (show dilation d N R p ∈ (U : Set (E d)) ×ˢ Set.univ from ⟨hu.1,trivial⟩))
    exact ((contDiffAt_const.smul (ha.comp p (dilation d N R).contDiff.contDiffAt)).mul
      (hp.1.contDiffAt.comp p contDiffAt_snd)).mul (hf.contDiffAt.comp p contDiffAt_fst)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hm)

private lemma shellIntegrable (h : data U Ω φ μ a) {ψ : E N → ℂ} (hp : annular ψ)
    {R : ℝ} (hr : 1 ≤ R) {f : E d → ℂ} (hf : ContDiff ℝ ∞ f) :
    Integrable (fun p : E d × E N => Complex.exp (Complex.I * R * (φ p : ℂ)) *
      shellAmp a μ R ψ f p) (volume.prod volume) := by
  let b := shellAmp a μ R ψ f
  let g := fun p => Complex.exp (Complex.I * R * (φ p : ℂ)) * b p
  obtain ⟨K,hs,hk,ht⟩ := shellSupport h hp
  have ht' : tsupport b ⊆ K := ht R hr f
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hm : p ∈ tsupport b
    · have hc := h.2.1.1.2.1.continuousOn.continuousAt
        (h.2.1.1.1.1.mem_nhds (hs (ht' hm)))
      exact (continuousAt_const.mul hc.ofReal).cexp.mul
        (smoothShell h hp hr hf).continuous.continuousAt
    · apply (show ContinuousAt (fun _ : E d × E N => (0 : ℂ)) p from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hm] with q hq
      simp [g,show b q = 0 from hq]
  have hgc : HasCompactSupport g := hk.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mul_subset_right.trans ht')
  exact hg.integrable_of_hasCompactSupport hgc

/- The change of frequency variable contributes R^N. The scaled amplitude absorbs R^(-μ). -/
private lemma piece_eq (h : data U Ω φ μ a) {ψ : E N → ℂ} (hp : annular ψ)
    {R : ℝ} (hr : 1 ≤ R) {f : E d → ℂ} (hf : ContDiff ℝ ∞ f) :
    piece φ a ψ R f = phaseFactor d N * ((R ^ (μ + N) : ℝ) : ℂ) *
      ∫ p : E d × E N, Complex.exp (Complex.I * R * (φ p : ℂ)) * shellAmp a μ R ψ f p
        ∂(volume.prod volume) := by
  let b := shellAmp a μ R ψ f
  let g := fun p => Complex.exp (Complex.I * R * (φ p : ℂ)) * b p
  obtain ⟨K,hs,hk,ht⟩ := shellSupport h hp
  have ht' : tsupport b ⊆ K := ht R hr f
  rw [integral_prod g (shellIntegrable h hp hr hf),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hR := zero_lt_one.trans_le hr
  let G := fun t : E N => Complex.exp (Complex.I * (φ (x,t) : ℂ)) * (a (x,t) * ψ (R⁻¹ • t))
  have hg' : (∫ t, G t) = (R ^ N : ℝ) • ∫ u, G (R • u) := by
    simpa [smul_inv_smul₀ hR.ne', E] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
        (fun u => G (R • u)) hR.le
  change phaseFactor (Module.finrank ℝ (E d)) N * (∫ t, G t) * f x = _
  rw [hg',show Module.finrank ℝ (E d) = d by simp [E], Complex.real_smul,
    ← integral_const_mul,← integral_const_mul,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [G,g,b,shellAmp,scaled,Pi.smul_apply,Function.comp_apply,Complex.real_smul,
    inv_smul_smul₀ hR.ne',show dilation d N R (x,u) = (x,R • u) from rfl]
  by_cases hz : a (x,R • u) * ψ u * f x = 0
  · simp only [mul_eq_zero] at hz
    rcases hz with ((hz|hz)|hz) <;> simp [hz]
  have hm : (x,u) ∈ tsupport (shellAmp a μ R ψ f) := by
    apply subset_tsupport
    change (R ^ (-μ) : ℝ) • a (x,R • u) * ψ u * f x ≠ 0
    rw [smul_mul_assoc,smul_mul_assoc]
    exact smul_ne_zero (Real.rpow_pos_of_pos hR _).ne' hz
  rw [h.2.1.1.2.2 (x,u) (hs (ht' hm)) R hR, Complex.ofReal_mul, ← mul_assoc Complex.I,
    Real.rpow_add hR,Real.rpow_natCast,Real.rpow_neg hR.le]
  push_cast
  have hn : ((R ^ μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hR μ).ne'
  field_simp


private lemma shellJets {ι : Type} (h : data U Ω φ μ a)
    {K : Set (E d × E N)} (hk : IsCompact K) (hs : K ⊆ Ω) (M : ℕ)
    {R : ι → ℝ} (hr : ∀ i, 1 ≤ R i)
    {ψ : ι → E N → ℂ} (hp : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hp' : jets K M (fun i p => ψ i p.2))
    {f : ι → E d → ℂ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {A : ℝ} (hA : 0 ≤ A) (hf' : ∀ i j, j ≤ M → ∀ x, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ A) :
    jets K M (fun i => shellAmp a μ (R i) (ψ i) (f i)) := by
  have hu := hs.trans h.1
  have ho := U.isOpen.prod (isOpen_univ (X := E N))
  have h1 : jets K M (fun i => scaled a μ (R i)) := by
    intro j _
    obtain ⟨B,hB⟩ := rescaling h.2.2.2.1 K
      (fun p hq => ⟨(hu hq).1,(h.2.1.1.1.2 _ (hs hq)).1⟩) hk j
    exact ⟨max B 0, le_max_right _ _, fun i x hx => (hB _ (hr i) x hx).trans (le_max_left _ _)⟩
  have h2 : jets K M (fun i p => f i p.1) := by
    intro j hj
    let L := ContinuousLinearMap.fst ℝ (E d) (E N)
    refine ⟨A * ‖L‖ ^ j, by positivity, fun i p _ => ?_⟩
    change ‖iteratedFDeriv ℝ j (f i ∘ L) p‖ ≤ _
    rw [L.iteratedFDeriv_comp_right (hf i) p (by simp)]
    apply ((iteratedFDeriv ℝ j (f i) (L p)).norm_compContinuousLinearMap_le (fun _ => L)).trans
    simpa using mul_le_mul_of_nonneg_right (hf' i j hj (L p))
      (pow_nonneg (norm_nonneg L) j)
  have hs' (i) : ContDiffOn ℝ ∞ (scaled a μ (R i)) ((U : Set (E d)) ×ˢ Set.univ) :=
    contDiffOn_const.smul (h.2.2.2.1.1.comp (dilation d N (R i)).contDiff.contDiffOn
      (fun _ hp => ⟨hp.1,trivial⟩))
  exact (h1.mul hp' ho hu hs' (fun i => (hp i).comp contDiff_snd |>.contDiffOn)).mul
    h2 ho hu (fun i => (hs' i).mul ((hp i).comp contDiff_snd).contDiffOn)
      (fun i => ((hf i).comp contDiff_fst).contDiffOn)

private lemma familyEstimate {I : Type} (h : data U Ω φ μ a)
    {K : Set (E d × E N)} (hk : IsCompact K) (hs : K ⊆ Ω) (M : ℕ)
    {R : I → ℝ} (hr' : ∀ i, 1 ≤ R i)
    {ψ : I → E N → ℂ} (hp' : ∀ i, annular (ψ i))
    {f : I → E d → ℂ} (hf' : ∀ i, ContDiff ℝ ∞ (f i))
    (ht' : ∀ i, tsupport (shellAmp a μ (R i) (ψ i) (f i)) ⊆ K)
    (hj : jets K M (fun i => shellAmp a μ (R i) (ψ i) (f i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖piece φ a (ψ i) (R i) (f i)‖ ≤ C * R i ^ (μ + N - M) := by
  obtain ⟨B,hB⟩ := hj.common
  obtain ⟨_,c,hc,hl⟩ := phaseEstimates h.2.1 K hs hk
  have hφ : jets K (M+1) (fun _ : Unit => Complex.ofRealLI ∘ φ) := by
    intro j _
    obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j
      (Complex.ofRealLI ∘ φ)) (fun p hq =>
        (((Complex.ofRealCLM.contDiff.comp_contDiffOn h.2.1.1.2.1).contDiffAt
          (h.2.1.1.1.1.mem_nhds (hs hq))).iteratedFDeriv_right
            (m := ∞) (by simp)).continuousAt.continuousWithinAt)
    exact ⟨max D 0,le_max_right _ _,fun _ p hq => (hD p hq).trans (le_max_left _ 0)⟩
  obtain ⟨D,hD⟩ := hφ.common
  obtain ⟨C,hC,hi⟩ := uniformIBP (volume.prod volume) hk M c (max D B) hc
  refine ⟨‖phaseFactor d N‖ * C,mul_nonneg (norm_nonneg _) hC,?_⟩
  intro i
  have hr := hr' i
  have hf := hf' i
  have hp := hp' i
  have hR := zero_lt_one.trans_le hr
  have e := hi φ (shellAmp a μ (R i) (ψ i) (f i)) Ω h.2.1.1.1.1 h.2.1.1.2.1
    (smoothShell h hp hr hf) (ht' i) (by
      intro p hq
      have hm := ht' i hq
      refine ⟨hs hm,?_,?_,fun j hj =>
        (hB i p hm j hj).trans (le_max_right _ _)⟩
      · have he : normalized φ 1 0 = φ := by ext; simp [normalized,dot]
        simpa only [he] using hl p hm 1 zero_le_one 0 (by simp) (.inr (by simpa using hc.le))
      · intro j hj
        have he := Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left
          (h.2.1.1.2.1 _ (hs hm)) h.2.1.1.1.1.uniqueDiffOn (hs hm) (i := j) (by simp)
        rw [iteratedFDerivWithin_of_isOpen _ h.2.1.1.1.1 (hs hm),
          iteratedFDerivWithin_of_isOpen _ h.2.1.1.1.1 (hs hm)] at he
        exact he.symm.trans_le ((hD () p hm j hj).trans (le_max_left _ _))) (R i) hr
  rw [piece_eq h hp hr hf,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hR.le _),Real.rpow_sub hR,Real.rpow_natCast]
  apply (mul_le_mul_of_nonneg_left e (by positivity)).trans
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

private lemma pairingUnit (h : data U Ω φ μ a) {ψ : E N → ℂ} (hp : annular ψ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : E d → ℂ, ContDiff ℝ ∞ f →
      (∀ j ≤ M, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ 1) →
      ‖piece φ a ψ R f‖ ≤ C * R ^ (μ + N - M) := by
  let I := {p : ℝ × (E d → ℂ) // 1 ≤ p.1 ∧ ContDiff ℝ ∞ p.2 ∧
    ∀ j ≤ M, ∀ x, ‖iteratedFDeriv ℝ j p.2 x‖ ≤ 1}
  obtain ⟨K,hs,hk,ht⟩ := shellSupport h hp
  have hj := shellJets (ι := I) h hk hs M (R := fun i => i.val.1) (fun i => i.property.1)
    (ψ := fun _ => ψ) (fun _ => hp.1) (by
      intro j _
      obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
        (((hp.1.comp contDiff_snd).continuous_iteratedFDeriv (m := j) (by simp)).continuousOn)
      exact ⟨max B 0,le_max_right _ _,fun _ p hq => (hB p hq).trans (le_max_left _ _)⟩)
    (f := fun i => i.val.2) (fun i => i.property.2.1) zero_le_one (fun i => i.property.2.2)
  obtain ⟨C,hC,hb⟩ := familyEstimate (I := I) h hk hs M (R := fun i => i.val.1)
    (fun i => i.property.1) (ψ := fun _ => ψ) (fun _ => hp) (f := fun i => i.val.2)
    (fun i => i.property.2.1) (fun i => ht _ i.property.1 _) hj
  exact ⟨C,hC,fun R hr f hf hf' => hb ⟨(R,f),hr,hf,hf'⟩⟩

theorem pairing : Expected.pairing := by
  intro d N U Ω φ μ a h ψ hp M
  obtain ⟨C,hC,hb⟩ := pairingUnit h hp M
  refine ⟨C,hC,?_⟩
  intro R hr f A ha hf
  rcases ha.eq_or_lt with h0|hA
  · subst A
    have hz : (⇑f) = (0 : E d → ℂ) := by
      ext x
      simpa using hf 0 (Nat.zero_le _) x
    simp [hz,piece]
  have hs : ContDiff ℝ ∞ (⇑f) := f.contDiff
  have he := hb R hr (A⁻¹ • (⇑f)) (contDiff_const.smul hs) (by
    intro j hj x
    rw [iteratedFDeriv_const_smul_apply (hs.contDiffAt.of_le (by simp)),
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
    exact (inv_mul_le_iff₀ hA).mpr (by simpa using hf j hj x))
  have eq : piece φ a ψ R (A⁻¹ • (⇑f)) = A⁻¹ • piece φ a ψ R f := by
    simp only [piece,Pi.smul_apply,mul_smul_comm,integral_smul]
  rw [eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hA.le)] at he
  exact ((inv_mul_le_iff₀ hA).mp he).trans_eq (mul_comm _ _)

private lemma shellLinear (h : data U Ω φ μ a) {ψ : E N → ℂ} (hp : annular ψ)
    {R : ℝ} (hr : 1 ≤ R) (f g : TestSpace U) :
    piece φ a ψ R (⇑(f + g)) = piece φ a ψ R f + piece φ a ψ R g := by
  rw [piece_eq h hp hr (f+g).contDiff, piece_eq h hp hr f.contDiff, piece_eq h hp hr g.contDiff,
    ← mul_add, ← integral_add (shellIntegrable h hp hr f.contDiff) (shellIntegrable h hp hr g.contDiff)]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp [shellAmp,mul_add]

private lemma testBound (f : TestSpace U) (M : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j ≤ M, ∀ x, ‖iteratedFDeriv ℝ j (⇑f) x‖ ≤ A := by
  have h (j : ℕ) := (f.contDiff.continuous_iteratedFDeriv (m := j) (by simp)
    ).bounded_above_of_compact_support (f.hasCompactSupport.iteratedFDeriv j)
  choose C hC using h
  have hn (j : ℕ) := (norm_nonneg _).trans (hC j 0)
  refine ⟨∑ l ∈ Finset.range (M+1), C l, Finset.sum_nonneg (fun i _ => hn i),
    fun j hj x => (hC j x).trans ?_⟩
  exact Finset.single_le_sum (f := C) (fun l _ => hn l) (by simpa)

open P102.U4 (FixedSupport stageInclusion coordinateSupSeminorm)

private lemma stageBound {L : Compacts (E d)} (hl : (L : Set (E d)) ⊆ U)
    (M : ℕ) (f : FixedSupport d ℂ L) (j : ℕ) (hj : j ≤ M) (x : E d) :
    ‖iteratedFDeriv ℝ j (⇑(stageInclusion ℂ hl f)) x‖ ≤
      (max 1 (d : ℝ)) ^ M * coordinateSupSeminorm ℂ L M f := by
  apply le_trans (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top
    ℂ (f := f) (x := x) (i := j))
  apply (P102.U4.orderSeminormComparison d ℂ L j f).2.trans
  exact mul_le_mul ((pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right 1 _) j).trans
    (pow_le_pow_right₀ (le_max_left 1 _) hj))
      (Seminorm.le_finset_sup_apply (by simpa : j ∈ Finset.range (M+1)))
      (apply_nonneg _ _) (by positivity)

/- Choose M greater than μ + N to sum the estimates in a single test seminorm on each compact stage. -/
theorem annularDistribution (h : data U Ω φ μ a) {ψ : E N → ℂ} (hp : annular ψ) :
    ∃ u : DistributionSpace U, ∀ f : TestSpace U,
      HasSum (fun j : ℕ => piece φ a ψ ((2 : ℝ)^j) f) (u f) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (μ + (N : ℝ))
  obtain ⟨C,hC,hb⟩ := pairing h ψ hp M
  let r := (2 : ℝ) ^ (μ + N - M)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hlt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs := summable_geometric_of_lt_one hr hlt
  let F := fun (f : TestSpace U) (j : ℕ) => piece φ a ψ ((2 : ℝ)^j) f
  have hR (j : ℕ) : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  have est (f : TestSpace U) (A : ℝ) (ha : 0 ≤ A)
      (hf : ∀ j ≤ M, ∀ x, ‖iteratedFDeriv ℝ j (⇑f) x‖ ≤ A) (j : ℕ) :
      ‖F f j‖ ≤ C * r ^ j * A := by
    unfold r
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm _ (j : ℝ),
      Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact hb _ (hR j) f A ha hf
  have summ (f : TestSpace U) : Summable (F f) := by
    obtain ⟨A,ha,hf⟩ := testBound f M
    exact Summable.of_norm_bounded ((hs.mul_left C).mul_right A) (est f A ha hf)
  let T : TestSpace U →ₗ[ℂ] ℂ := {
    toFun := fun f => ∑' j, F f j
    map_add' := fun f g => by
      rw [← (summ f).tsum_add (summ g)]
      exact tsum_congr fun j => shellLinear h hp (hR j) f g
    map_smul' := fun c f => by
      change (∑' j, F (c • f) j) = c • ∑' j, F f j
      rw [smul_eq_mul, ← tsum_mul_left]
      apply tsum_congr
      intro j
      simp [F,piece,mul_left_comm,integral_const_mul] }
  have ht : Continuous T := by
    apply ((distributionOrder d U).1 T).mpr
    intro L hl
    refine ⟨M,(∑' j : ℕ, C * r^j) * (max 1 (d : ℝ))^M,
      mul_nonneg (tsum_nonneg (fun j => mul_nonneg hC (pow_nonneg hr _))) (by positivity),?_⟩
    intro f
    rw [mul_assoc]
    exact tsum_of_norm_bounded ((hs.mul_left C).hasSum.mul_right _)
      (est _ _ (mul_nonneg (by positivity) (apply_nonneg _ _)) (stageBound hl M f))
  exact ⟨⟨T,ht⟩,fun f => (summ f).hasSum⟩

/- Use a measurable extension of the phase for compact-frequency integrals. The weight kills any difference off the cone, almost everywhere in frequency. -/
private def wave (Ω : Set (E d × E N)) (φ : E d × E N → ℝ) (p : E d × E N) :=
  Complex.exp (Complex.I * ((Ω.indicator φ p : ℝ) : ℂ))

private def weight (a : E d × E N → ℂ) (χ : E N → ℂ) (f : E d → ℂ)
    (p : E d × E N) := a p * χ p.2 * f p.1

private lemma weightInt (h : data U Ω φ μ a) {χ : E N → ℂ} (hc : Continuous χ)
    (hk : HasCompactSupport χ) (f : TestSpace U) :
    Integrable (weight a χ f) (volume.prod volume) := by
  have hh : HasCompactSupport (weight a χ f) := by
    apply HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.prod hk)
    intro p hp
    change a p * χ p.2 * f p.1 ≠ 0 at hp
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul hp),
      subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp))⟩
  apply Continuous.integrable_of_hasCompactSupport _ hh
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hm : p.1 ∈ tsupport f
  · have ha := h.2.2.2.1.1.continuousOn.continuousAt ((U.isOpen.prod isOpen_univ).mem_nhds
      (show p ∈ (U : Set (E d)) ×ˢ Set.univ from ⟨f.tsupport_subset hm,trivial⟩))
    exact (ha.mul (hc.continuousAt.comp continuousAt_snd)).mul
      (f.continuous.continuousAt.comp continuousAt_fst)
  · apply (show ContinuousAt (fun _ : E d × E N => (0 : ℂ)) p from
      continuousAt_const).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.mp hm)]
      with q hq
    simp [weight,show f q.1 = 0 from hq]

private lemma waveInt (h : data U Ω φ μ a) {χ : E N → ℂ} (hc : Continuous χ)
    (hk : HasCompactSupport χ) (f : TestSpace U) :
    Integrable (fun p => wave Ω φ p * weight a χ f p) (volume.prod volume) := by
  have hm : Measurable (Ω.indicator φ) := by
    classical
    exact h.2.1.1.2.1.continuousOn.measurable_piecewise continuous_zero.continuousOn
      h.2.1.1.1.1.measurableSet
  have hw : Measurable (wave Ω φ) := by unfold wave; fun_prop
  have hw' := weightInt h hc hk f
  refine hw'.mono (hw.aestronglyMeasurable.mul hw'.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun p => by simp [wave,Complex.norm_exp]

private lemma aeWave (h : data U Ω φ μ a) :
    ∀ᵐ t : E N, ∀ x ∈ U, a (x,t) ≠ 0 →
      wave Ω φ (x,t) = Complex.exp (Complex.I * (φ (x,t) : ℂ)) := by
  by_cases hn : N = 0
  · subst N
    exact Eventually.of_forall fun t x hx he => (he (by
      rw [Subsingleton.elim t 0]; exact h.2.2.2.2 rfl x hx)).elim
  have : NeZero N := ⟨hn⟩
  filter_upwards [show ∀ᵐ t : E N, t ≠ 0 by simp [ae_iff]] with t ht
  intro x hx ha
  obtain ⟨K,_,hs,hk⟩ := h.2.2.1
  have he := (h.2.1.1.1.2 _ (hs (hk (x,t) (subset_tsupport _ ha) ht))).2 ‖t‖
    (norm_pos_iff.mpr ht)
  have hm : (x,t) ∈ Ω := by simpa [smul_inv_smul₀ (norm_ne_zero_iff.mpr ht)] using he
  simp only [wave, Set.indicator_of_mem hm]

private lemma compactPiece (h : data U Ω φ μ a) {χ : E N → ℂ} (hc : Continuous χ)
    (hk : HasCompactSupport χ) (f : TestSpace U) :
    piece φ a χ 1 f = phaseFactor d N *
      ∫ p, wave Ω φ p * weight a χ f p ∂(volume.prod volume) := by
  rw [integral_prod _ (waveInt h hc hk f), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [phaseCutoffKernel,inv_one,one_smul,show Module.finrank ℝ (E d) = d by simp [E],
    euclideanVolume,mul_assoc,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards [aeWave h] with t ht
  by_cases hx : x ∈ U
  · by_cases ha : a (x,t) = 0
    · simp [weight,ha]
    simp [weight,ht x hx ha,mul_assoc]
  simp [weight,image_eq_zero_of_notMem_tsupport (fun hh => hx (f.tsupport_subset hh))]

private lemma compactDistribution (h : data U Ω φ μ a) {χ : E N → ℂ}
    (hc : Continuous χ) (hk : HasCompactSupport χ) :
    ∃ u : DistributionSpace U, ∀ f : TestSpace U, u f = piece φ a χ 1 f := by
  let T : TestSpace U →ₗ[ℂ] ℂ := {
    toFun := fun f => piece φ a χ 1 f
    map_add' := fun f g => by
      rw [compactPiece h hc hk,compactPiece h hc hk,compactPiece h hc hk,← mul_add,
        ← integral_add (waveInt h hc hk f) (waveInt h hc hk g)]
      congr 1
      apply integral_congr_ae
      filter_upwards with p
      simp [weight,mul_add]
    map_smul' := fun c f => by simp [piece,mul_left_comm,integral_const_mul] }
  have ht : Continuous T := by
    apply ((distributionOrder d U).1 T).mpr
    intro L hl
    let S := (L : Set (E d)) ×ˢ tsupport χ
    have hs : IsCompact S := L.isCompact.prod hk
    obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (f := fun p => a p * χ p.2)
      ((h.2.2.2.1.1.continuousOn.mono (Set.prod_mono hl (Set.subset_univ _))).mul
        (hc.comp continuous_snd).continuousOn)
    let ν : Measure (E d × E N) := volume.prod volume
    refine ⟨0, ‖phaseFactor d N‖ * (max B 0 * ν.real S),by positivity,?_⟩
    intro f
    let v := stageInclusion ℂ hl f
    change ‖piece φ a χ 1 v‖ ≤ _
    rw [compactPiece h hc hk v,norm_mul,mul_assoc ‖phaseFactor d N‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [mul_right_comm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (by
      intro p hp
      by_cases hm : p.2 ∈ tsupport χ
      · have hx : p.1 ∉ tsupport f := fun he => hp ⟨f.tsupport_subset he,hm⟩
        have hv : v p.1 = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [weight,hv]
      simp [weight,image_eq_zero_of_notMem_tsupport hm])]
    apply norm_setIntegral_le_of_norm_le_const hs.measure_lt_top
    intro p hp
    have hv : ‖v p.1‖ ≤ coordinateSupSeminorm ℂ L 0 f := by
      simpa [v] using stageBound hl 0 f 0 le_rfl p.1
    rw [norm_mul,show ‖wave Ω φ p‖ = 1 by simp [wave,Complex.norm_exp],one_mul]
    unfold weight
    rw [norm_mul]
    exact mul_le_mul ((hB p hp).trans (le_max_left _ _)) hv (norm_nonneg _) (le_max_right _ _)
  exact ⟨⟨T,ht⟩, fun _ => rfl⟩

private lemma piece_sub (h : data U Ω φ μ a) {χ τ : E N → ℂ}
    (hc : Continuous χ) (hk : HasCompactSupport χ) (ht : Continuous τ) (hl : HasCompactSupport τ)
    (f : TestSpace U) : piece φ a (fun u => χ u - τ u) 1 f =
      piece φ a χ 1 f - piece φ a τ 1 f := by
  erw [compactPiece h (hc.sub ht) (hk.sub hl),compactPiece h hc hk,compactPiece h ht hl,
    ← mul_sub,← integral_sub (waveInt h hc hk f) (waveInt h ht hl f)]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp [weight,mul_sub,sub_mul]

private lemma zoomSupport {χ : E N → ℂ} (hk : HasCompactSupport χ) {r : ℝ} (hr : r ≠ 0) :
    HasCompactSupport (fun t => χ (r • t)) :=
  hk.comp_homeomorph (Homeomorph.smul (Units.mk0 r hr))

private def delta (χ : E N → ℂ) (u : E N) := χ ((2 : ℝ)⁻¹ • u) - χ u

private lemma delta_annular {χ : E N → ℂ} (hc : FrequencyCutoff χ) :
    annular (delta χ) := by
  refine ⟨(hc.1.comp (show ContDiff ℝ ∞ (fun u : E N => (2 : ℝ)⁻¹ • u) by fun_prop)).sub hc.1,
    (zoomSupport hc.2.1 (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)).sub hc.2.1,?_⟩
  have he : Tendsto (fun u : E N => (2 : ℝ)⁻¹ • u) (𝓝 0) (𝓝 0) := by
    simpa using! ((continuous_const (y := (2 : ℝ)⁻¹)).smul continuous_id :
      Continuous (fun u : E N => (2 : ℝ)⁻¹ • u)).tendsto 0
  filter_upwards [hc.2.2,he.eventually hc.2.2] with u hu hu'
  exact sub_eq_zero.mpr (hu'.trans hu.symm)

private lemma fixedLimit (h : data U Ω φ μ a) {χ : E N → ℂ}
    (hc : Continuous χ) (hk : HasCompactSupport χ)
    {b : ℕ → E N → ℂ} (hb : ∀ i, Continuous (b i))
    (hl : ∀ t, t ≠ 0 → Tendsto (fun i => b i t) atTop (𝓝 1))
    {C : ℝ} (_hC : 0 ≤ C) (hu : ∀ i t, t ≠ 0 → ‖b i t‖ ≤ C) (f : TestSpace U) :
    Tendsto (fun i => piece φ a (χ * b i) 1 f) atTop (𝓝 (piece φ a χ 1 f)) := by
  have eq (i) := compactPiece h (hc.mul (hb i)) hk.mul_right f
  simp_rw [eq,compactPiece h hc hk f]
  apply tendsto_const_nhds.mul
  have hae : ∀ᵐ t : E N, t ≠ 0 ∨ N = 0 := by
    by_cases hn : N = 0
    · simp [hn]
    have : NeZero N := ⟨hn⟩
    simp [hn,ae_iff]
  have hzero (p : E d × E N) (hn : N = 0) (he : ¬ p.2 ≠ 0) :
      ∀ τ, weight a τ f p = 0 := by
    intro τ
    by_cases hm : p.1 ∈ U
    · have ha : a p = 0 := by simpa [← not_not.mp he] using h.2.2.2.2 hn p.1 hm
      simp [weight,ha]
    simp [weight,image_eq_zero_of_notMem_tsupport (fun hh => hm (f.tsupport_subset hh))]
  have hae' := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (E d)))).ae hae
  have hi := waveInt h hc hk f
  refine tendsto_integral_of_dominated_convergence
    (fun p => ‖wave Ω φ p * weight a χ f p‖ * C)
    (fun i => (waveInt h (hc.mul (hb i)) hk.mul_right f).aestronglyMeasurable)
    (hi.norm.mul_const C) ?_ ?_
  · intro i
    filter_upwards [hae'] with p hp
    by_cases he : p.2 ≠ 0
    · have e : wave Ω φ p * weight a (χ * b i) f p =
          wave Ω φ p * weight a χ f p * b i p.2 := by simp [weight]; ring
      rw [e,norm_mul]
      exact mul_le_mul_of_nonneg_left (hu _ _ he) (norm_nonneg _)
    simp [hzero p (hp.resolve_left he) he]
  · filter_upwards [hae'] with p hp
    by_cases he : p.2 ≠ 0
    · simpa [weight] using
        (tendsto_const_nhds (x := wave Ω φ p)).mul
          (((tendsto_const_nhds (x := a p)).mul
            ((tendsto_const_nhds (x := χ p.2)).mul (hl _ he))).mul
            (tendsto_const_nhds (x := f p.1)))
    simp [hzero p (hp.resolve_left he) he]

private def zoom (χ : E N → ℂ) (R : ℝ) (t : E N) := χ (R⁻¹ • t)

private lemma zoom_eq (φ : E d × E N → ℝ) (a : E d × E N → ℂ)
    (χ : E N → ℂ) (R : ℝ) (f : E d → ℂ) :
    piece φ a (zoom χ R) 1 f = piece φ a χ R f := by
  simp only [piece,phaseCutoffKernel,zoom, inv_one,one_smul]

private lemma scaledLimit {χ : E N → ℂ} (hc : FrequencyCutoff χ)
    (t : E N) : Tendsto (fun j : ℕ => zoom χ (2^j) t) atTop (𝓝 1) := by
  have he : Tendsto (fun j : ℕ => ((2 : ℝ)^j)⁻¹ • t) atTop (𝓝 0) := by
    simpa [inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).smul (tendsto_const_nhds (x := t))
  exact tendsto_const_nhds.congr' ((he.eventually hc.2.2).mono fun j hj => hj.symm)

private lemma telescope (h : data U Ω φ μ a) {χ : E N → ℂ} (hc : FrequencyCutoff χ)
    {b : E N → ℂ} (hb : Continuous b) (hk : HasCompactSupport b) (f : TestSpace U)
    (hs : Summable (fun j : ℕ => piece φ a (zoom (delta χ) (2^j) * b) 1 f)) :
    (∑' j : ℕ, piece φ a (zoom (delta χ) (2^j) * b) 1 f) =
      piece φ a b 1 f - piece φ a (χ * b) 1 f := by
  let G := fun j : ℕ => piece φ a (zoom χ (2^j) * b) 1 f
  obtain ⟨C,hC⟩ := hc.1.continuous.bounded_above_of_compact_support hc.2.1
  have hz (j : ℕ) : Continuous (zoom χ (2^j)) :=
    hc.1.continuous.comp (show Continuous (fun t : E N => ((2 : ℝ)^j)⁻¹ • t) by fun_prop)
  have hg : Tendsto G atTop (𝓝 (piece φ a b 1 f)) := by
    have he := fixedLimit h hb hk hz (fun t _ => scaledLimit hc t)
      (C := max C 0) (le_max_right _ _) (fun i t _ => (hC _).trans (le_max_left _ _)) f
    simpa only [G, mul_comm b] using he
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  have h0 : G 0 = piece φ a (χ * b) 1 f := by simp [G,show zoom χ 1 = χ by ext; simp [zoom]]
  rw [← h0]
  apply (hg.sub (tendsto_const_nhds (x := G 0))).congr'
  filter_upwards with n
  change G n - G 0 = _
  rw [← Finset.sum_range_sub G]
  apply Finset.sum_congr rfl
  intro j _
  unfold G
  rw [← piece_sub h ((hz _).mul hb) hk.mul_left ((hz _).mul hb) hk.mul_left f]
  congr 2
  ext t
  simp [zoom,delta,pow_succ,mul_inv_rev,smul_smul,sub_mul]

private lemma regJets {b : ℕ → E N → ℂ} (hb : regularizers b)
    {K : Set (E d × E N)} (hk : IsCompact K) (hn : ∀ p ∈ K, p.2 ≠ 0)
    (M : ℕ) :
    jets K M (fun i : ℕ × ℕ => fun p => b i.1 (((2 : ℝ)^i.2) • p.2)) := by
  obtain ⟨c,hc,hc'⟩ := hk.exists_forall_le' (f := fun p => ‖p.2‖)
    continuous_snd.norm.continuousOn (fun p hp => norm_pos_iff.mpr (hn p hp))
  intro j _
  obtain ⟨C,hC⟩ := hb.2.2 j
  let L := ContinuousLinearMap.snd ℝ (E d) (E N)
  refine ⟨(max C 0 / c ^ j) * ‖L‖ ^ j,by positivity,?_⟩
  rintro ⟨i,k⟩ p hp
  let R := (2 : ℝ)^k
  have hr : 0 < R := by unfold R; positivity
  let g : E N → ℂ := fun u => b i (R • u)
  have hg : ContDiff ℝ ∞ g := (hb.1 i).1.comp
    (show ContDiff ℝ ∞ (fun u : E N => R • u) by fun_prop)
  change ‖iteratedFDeriv ℝ j (g ∘ L) p‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg p (by simp)]
  apply ((iteratedFDeriv ℝ j g (L p)).norm_compContinuousLinearMap_le (fun _ => L)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hv := hc.trans_le (hc' p hp)
  have he := hC i (R * ‖p.2‖) (mul_pos hr hv) (‖p.2‖⁻¹ • p.2)
    (by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hv.ne'])
  rw [show (fun u => b i ((R * ‖p.2‖) • u)) = (fun u => g (‖p.2‖ • u)) by
    ext u; simp only [g,smul_smul],
    iteratedFDeriv_comp_const_smul _ (hg.of_le (by simp : (j : ℕ∞ω) ≤ ∞))] at he
  dsimp only at he
  rw [smul_inv_smul₀ hv.ne',norm_smul,Real.norm_of_nonneg (by positivity)] at he
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hc' p hp) j)
    (norm_nonneg _)).trans (he.trans (le_max_left _ _))

/- The bound is summable in the shell index and uniform in the regularizer index. -/
private lemma majorant (h : data U Ω φ μ a) {ψ : E N → ℂ} (hp : annular ψ)
    {b : ℕ → E N → ℂ} (hb : regularizers b) (f : TestSpace U) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ i j : ℕ, ‖piece φ a (zoom ψ (2^j) * b i) 1 f‖ ≤ g j := by
  obtain ⟨K,hs,hk,ht⟩ := shellSupport h hp
  obtain ⟨M,hM⟩ := exists_nat_gt (μ + (N : ℝ))
  let R := fun i : ℕ × ℕ => (2 : ℝ)^i.2
  have hr (i) : 1 ≤ R i := one_le_pow₀ (by norm_num)
  let g := fun (i : ℕ × ℕ) (u : E N) => b i.1 (R i • u)
  have hg (i) : ContDiff ℝ ∞ (g i) := (hb.1 i.1).1.comp
    (show ContDiff ℝ ∞ (fun u : E N => R i • u) by fun_prop)
  have hann (i) : annular (ψ * g i) := by
    refine ⟨hp.1.mul (hg i),hp.2.1.mul_right,?_⟩
    filter_upwards [hp.2.2] with u hu
    simp [hu]
  have ht' (i) : tsupport (shellAmp a μ (R i) (ψ * g i) f) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro p hn
    apply ht _ (hr i) f
    apply subset_tsupport
    simp only [Function.mem_support,shellAmp,Pi.mul_apply,Ne,mul_eq_zero] at hn ⊢
    tauto
  have hj : jets K M (fun _ : ℕ × ℕ => fun p => ψ p.2) := by
    intro j _
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
      (((hp.1.comp contDiff_snd).continuous_iteratedFDeriv (m := j) (by simp)).continuousOn)
    exact ⟨max B 0,le_max_right _ _,fun _ p hq => (hB p hq).trans (le_max_left _ _)⟩
  have hg' := regJets hb hk (fun p hq => (h.2.1.1.1.2 _ (hs hq)).1) M
  obtain ⟨A,hA,hf⟩ := testBound f M
  have hj' := shellJets h hk hs M hr (fun i => (hann i).1)
    (hj.mul hg' isOpen_univ (Set.subset_univ _) (fun _ => (hp.1.comp contDiff_snd).contDiffOn)
      (fun i => ((hg i).comp contDiff_snd).contDiffOn)) (f := fun _ => ⇑f)
      (fun _ => f.contDiff) hA (fun _ => hf)
  obtain ⟨C,_,hc⟩ := familyEstimate h hk hs M hr hann (f := fun _ => ⇑f)
    (fun _ => f.contDiff) ht' hj'
  let r := (2 : ℝ) ^ (μ + N - M)
  have hlt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨_,(summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hlt).mul_left C,?_⟩
  intro i j
  have e : zoom ψ (2^j) * b i = zoom (ψ * g (i,j)) (R (i,j)) := by
    ext u
    simp [zoom,g,R,smul_inv_smul₀ (show (2 : ℝ)^j ≠ 0 by positivity)]
  rw [e,zoom_eq]
  change _ ≤ C * r ^ j
  unfold r
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm _ (j : ℝ),
    Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact hc (i,j)

private lemma regLimit (h : data U Ω φ μ a) {χ : E N → ℂ} (hc : FrequencyCutoff χ)
    {b : ℕ → E N → ℂ} (hb : regularizers b) (f : TestSpace U) :
    Tendsto (fun i => piece φ a (b i) 1 f) atTop
      (𝓝 ((∑' j : ℕ, piece φ a (delta χ) (2^j) f) + piece φ a χ 1 f)) := by
  obtain ⟨g,hg,hg'⟩ := majorant h (delta_annular hc) hb f
  obtain ⟨C,hC⟩ := hb.2.2 0
  have hu (i) (t : E N) (ht : t ≠ 0) : ‖b i t‖ ≤ max C 0 := by
    have hN := norm_pos_iff.mpr ht
    have he := hC i ‖t‖ hN (‖t‖⁻¹ • t) (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hN.ne'])
    simpa [smul_inv_smul₀ hN.ne'] using he.trans (le_max_left _ 0)
  have hlim (τ : E N → ℂ) (ht : Continuous τ) (hk : HasCompactSupport τ) :=
    fixedLimit h ht hk (fun i => (hb.1 i).1.continuous) hb.2.1 (le_max_right _ _) hu f
  have hd := delta_annular hc
  have he (j : ℕ) : Tendsto
      (fun i => piece φ a (zoom (delta χ) (2^j) * b i) 1 f) atTop
      (𝓝 (piece φ a (delta χ) (2^j) f)) := by
    rw [← zoom_eq]
    exact hlim _ (hd.1.continuous.comp
      (show Continuous (fun t : E N => ((2 : ℝ)^j)⁻¹ • t) by fun_prop))
      (zoomSupport hd.2.1 (by positivity))
  have hsum := tendsto_tsum_of_dominated_convergence
    (f := fun i j => piece φ a (zoom (delta χ) (2^j) * b i) 1 f)
    hg he (Eventually.of_forall hg')
  apply (hsum.add (hlim χ hc.1.continuous hc.2.1)).congr'
  filter_upwards with i
  exact sub_eq_iff_eq_add.mp (telescope h hc (hb.1 i).1.continuous (hb.1 i).2 f
    (Summable.of_norm_bounded hg (hg' i))).symm |>.symm

private lemma scaledReg {χ : E N → ℂ} (hc : FrequencyCutoff χ)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hl : Tendsto r atTop (𝓝 0)) :
    regularizers (fun i t => χ (r i • t)) := by
  refine ⟨fun i => ⟨hc.1.comp (show ContDiff ℝ ∞ (fun t : E N => r i • t) by fun_prop),
    zoomSupport hc.2.1 (hr i).ne'⟩,?_,?_⟩
  · intro t _
    have he : Tendsto (fun i => r i • t) atTop (𝓝 0) := by
      simpa using hl.smul (tendsto_const_nhds (x := t))
    exact tendsto_const_nhds.congr' ((he.eventually hc.2.2).mono fun _ h => h.symm)
  intro j
  have hj := hc.1.continuous_iteratedFDeriv (m := j) (by simp)
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport χ) from hc.2.1).exists_bound_of_continuousOn
    (f := fun t => ‖t‖ ^ j * ‖iteratedFDeriv ℝ j χ t‖)
    (((continuous_norm.pow j).mul hj.norm).continuousOn)
  refine ⟨max C 0,fun i R hR u hu => ?_⟩
  have hp := mul_pos (hr i) hR
  simp only [smul_smul,iteratedFDeriv_comp_const_smul _ (hc.1.of_le
    (by simp : (j : ℕ∞ω) ≤ ∞)), norm_smul, Real.norm_of_nonneg (pow_nonneg hp.le j)]
  by_cases hm : (r i * R) • u ∈ tsupport χ
  · have he := (le_abs_self _).trans (hC _ hm)
    rw [norm_smul,Real.norm_of_nonneg hp.le, hu, mul_one] at he
    exact he.trans (le_max_left _ _)
  have hz : iteratedFDeriv ℝ j χ ((r i * R) • u) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hm (tsupport_iteratedFDeriv_subset _ h)
  simp [hz]

private lemma existsCut (N : ℕ) : ∃ χ : E N → ℂ, FrequencyCutoff χ := by
  let c : ContDiffBump (0 : E N) := ⟨1,2,by norm_num,by norm_num⟩
  refine ⟨Complex.ofRealCLM ∘ c, Complex.ofRealCLM.contDiff.comp c.contDiff,
    c.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM),?_⟩
  filter_upwards [c.eventuallyEq_one] with x hx
  simp [show c x = 1 from hx]

theorem convergence : Expected.convergence := by
  intro d N U Ω φ μ a h
  obtain ⟨χ,hc⟩ := existsCut N
  obtain ⟨v,hv⟩ := compactDistribution h hc.1.continuous hc.2.1
  obtain ⟨u,hu⟩ := annularDistribution h (delta_annular hc)
  let K := u + v
  have reg (b) (hb : regularizers b) (f : TestSpace U) :
      Tendsto (fun i => piece φ a (b i) 1 f) atTop (𝓝 (K f)) := by
    have he := regLimit h hc hb f
    rw [(hu f).tsum_eq, ← hv f] at he
    exact he
  refine ⟨K,?_,reg,?_⟩
  · intro τ ht f
    apply tendsto_iff_seq_tendsto.mpr
    intro r hr
    let s := fun i => if 0 < r i then r i else 1
    have hs : ∀ i, 0 < s i := fun i => by unfold s; split <;> simp_all only [zero_lt_one]
    have he : r =ᶠ[atTop] s := by
      filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
      simp [s,show 0 < r i from hi]
    apply (reg _ (scaledReg ht hs ((hr.mono_right nhdsWithin_le_nhds).congr' he)) f).congr'
    filter_upwards [he] with i hi
    simp [piece,phaseCutoffKernel,hi]
  · intro τ ht f
    let r := fun i : ℕ => (2⁻¹ : ℝ)^i
    have hb := scaledReg hc (r := r) (fun i => by unfold r; positivity)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have he := tendsto_nhds_unique (reg _ hb f) (regLimit h ht hb f)
    obtain ⟨w,hw⟩ := annularDistribution h (delta_annular ht)
    rw [he,add_sub_cancel_right]
    exact (hw f).summable.hasSum

private def direction (p : E d × E N) := (p.1,‖p.2‖⁻¹ • p.2)

private lemma dir_cont {p : E d × E N} (hp : p.2 ≠ 0) : ContinuousAt direction p :=
  continuousAt_fst.prodMk (continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.mpr hp)
    |>.smul continuousAt_snd)

private lemma mask {K L W : Set (E d × E N)}
    (hk : IsCompact K) (hn : ∀ p ∈ K, p.2 ≠ 0) (hl : IsCompact L)
    (hw : IsOpen W) (hs : L ∩ phaseEssentialSupport a ⊆ W) :
    ∃ m : E d × E N → ℂ, ContDiff ℝ ∞ m ∧
      (∀ p ∈ tsupport m, direction p ∈ L → direction p ∈ W) ∧
      ∀ p ∈ K ∩ tsupport (fun p => 1 - m p), p ∉ phaseEssentialSupport a := by
  let S := K ∩ closure (phaseEssentialSupport a)
  have hS : IsCompact S := hk.inter_right isClosed_closure
  have hm : direction ⁻¹' (W ∪ Lᶜ) ∈ 𝓝ˢ S := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro p ⟨hp,he⟩
    have ht := hn _ hp
    apply (dir_cont ht).preimage_mem_nhds
    apply (hw.union hl.isClosed.isOpen_compl).mem_nhds
    by_cases hL : direction p ∈ L
    · left
      refine hs ⟨hL,smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr ht)) ht,?_⟩
      rintro ⟨V,hV,hpV,hb⟩
      have hp' : p ∈ V := by
        simpa [direction,smul_inv_smul₀ (norm_ne_zero_iff.mpr ht)] using
          (hV.2 _ hpV).2 ‖p.2‖ (norm_pos_iff.mpr ht)
      obtain ⟨q,hq,hq'⟩ := mem_closure_iff.mp he V hV.1 hp'
      exact hq'.2 ⟨V,hV,hq,hb⟩
    exact Or.inr hL
  obtain ⟨P,hP,hSP,hc⟩ := hS.exists_isOpen_closure_subset hm
  obtain ⟨Q,hQ,hSQ,hQ'⟩ := hS.exists_isOpen_closure_subset
    (mem_nhdsSet_iff_forall.mpr fun p hp => hP.mem_nhds (hSP hp))
  obtain ⟨m,hm,_,hm',he⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hP isClosed_closure hQ'
  refine ⟨Complex.ofRealCLM ∘ m,Complex.ofRealCLM.contDiff.comp hm,?_,?_⟩
  · intro p hp hl'
    have hsub : tsupport (Complex.ofRealCLM ∘ m) ⊆ closure P := by
      rw [← hm']
      apply closure_mono
      intro q hq
      exact fun he => hq (by simp [show m q = 0 from he])
    exact (show direction p ∈ W ∪ Lᶜ from hc (hsub hp)).resolve_right (not_not.mpr hl')
  · rintro p ⟨hp,ht⟩ he'
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
    filter_upwards [hQ.mem_nhds (hSQ ⟨hp,subset_closure he'⟩)] with q hq
    simp [(he q).mp (subset_closure hq)]

private lemma activeDirection {L : Set (E d × E N)}
    (ha : ∀ q ∈ tsupport a, q.2 ≠ 0 → direction q ∈ L)
    {R : ℝ} (hr : 0 < R) {ψ : E N → ℂ} {f : E d → ℂ} {p : E d × E N}
    (hp : p ∈ tsupport (shellAmp a μ R ψ f)) (hn : p.2 ≠ 0) : direction p ∈ L := by
  have hm : dilation d N R p ∈ tsupport a := by
    apply tsupport_comp_subset_preimage a (dilation d N R).continuous
    exact tsupport_smul_subset_right (fun _ => (R ^ (-μ) : ℝ)) _ (tsupport_mul_subset_left (tsupport_mul_subset_left hp))
  have he := ha _ hm (smul_ne_zero hr.ne' hn)
  change (p.1,‖R • p.2‖⁻¹ • R • p.2) ∈ L at he
  rw [norm_smul,Real.norm_of_nonneg hr.le,mul_inv_rev, mul_smul,inv_smul_smul₀ hr.ne'] at he
  exact he

private lemma derivNorm (h : IsPhase Ω φ) {p : E d × E N} (hp : p ∈ Ω)
    (t : ℝ) (v : E d) (z : E d) (u : E N) :
    fderiv ℝ (normalized φ t v) p (z,u) = t * fderiv ℝ φ p (z,u) - dot z v := by
  have hd := ((h.2.1.contDiffAt (h.1.1.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt
  let L := (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ (E d) (E N))
  have hf : normalized φ t v = fun q => t * φ q - L q := by
    ext q
    exact congrArg (t * φ q - ·) (real_inner_comm _ _)
  erw [hf, ((hd.const_mul t).sub L.hasFDerivAt).fderiv]
  exact congrArg (t * fderiv ℝ φ p (z,u) - ·) (real_inner_comm z v)

/- Rescale p to the unit sphere and renormalize the parameters by D = t ‖p.2‖ + ‖v‖. This keeps the direction of v fixed as the annular profile varies. -/
private lemma slopeDir (h : IsPhase Ω φ) {p : E d × E N} (hp : p ∈ Ω)
    (t : ℝ) (v : E d) {D : ℝ} (hD : 0 < D) :
    D * ‖fderiv ℝ (normalized φ (t * ‖p.2‖ / D) (D⁻¹ • v)) (direction p)‖ ≤
      ‖fderiv ℝ (normalized φ t v) p‖ * max 1 ‖p.2‖ := by
  have hr := norm_pos_iff.mpr (h.1.2 _ hp).1
  have hd : direction p ∈ Ω := (h.1.2 _ hp).2 _ (inv_pos.mpr hr)
  rw [← Real.norm_of_nonneg hD.le, ← norm_smul]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  rintro ⟨z,u⟩
  have e := dilate h hp (inv_pos.mpr hr) z (‖p.2‖ • u)
  rw [inv_smul_smul₀ hr.ne'] at e
  have eq : D * fderiv ℝ (normalized φ (t * ‖p.2‖ / D) (D⁻¹ • v)) (direction p) (z,u) =
      fderiv ℝ (normalized φ t v) p (z,‖p.2‖ • u) := by
    rw [derivNorm h hd,derivNorm h hp]
    unfold direction dot
    rw [e,real_inner_smul_right]
    field_simp
  rw [Real.norm_of_nonneg hD.le,smul_apply,smul_eq_mul,eq,mul_assoc]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change max ‖z‖ ‖‖p.2‖ • u‖ ≤ max 1 ‖p.2‖ * max ‖z‖ ‖u‖
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  exact max_le ((le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _)))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))

private lemma slopeLower (h : IsPhase Ω φ) {K : Set (E d × E N)} (hk : IsCompact K)
    (hs : K ⊆ Ω) {Γ : Set (E d)} (hΓ : JointAnalysis.AN11.IsOpenCone Γ)
    {c : ℝ} (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ p ∈ K, (∀ t : ℝ, 0 ≤ t → ∀ v ∈ Γ, t + ‖v‖ = 1 →
      c ≤ ‖fderiv ℝ (normalized φ t v) (direction p)‖) →
      ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Γ, t + ‖v‖ = 1 →
      b ≤ ‖fderiv ℝ (normalized φ t v) p‖ := by
  obtain ⟨b,hb,hl⟩ := hk.exists_forall_le'
    (f := fun p => min 1 ‖p.2‖ * c / max 1 ‖p.2‖)
    (by fun_prop (disch := intros; positivity)) (by
      intro p hp
      have := norm_pos_iff.mpr (h.1.2 p (hs hp)).1
      positivity)
  refine ⟨b,hb,?_⟩
  intro p hp he t ht v hv hv'
  let D := t * ‖p.2‖ + ‖v‖
  have hd : min 1 ‖p.2‖ ≤ D := by
    calc
      _ = (t + ‖v‖) * min 1 ‖p.2‖ := by rw [hv',one_mul]
      _ ≤ D := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
          (mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _))
  have hD := (lt_min zero_lt_one (norm_pos_iff.mpr (h.1.2 p (hs hp)).1)).trans_le hd
  have hh := he (t * ‖p.2‖ / D) (by positivity) _ (hΓ.2.2 v hv _ (inv_pos.mpr hD)) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, ← add_div, div_self hD.ne'])
  apply (hl p hp).trans
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul hd hh hc.le hD.le).trans (slopeDir h (hs hp) t v hD)

private lemma rapidScaled (h : data U Ω φ μ a) {K : Set (E d × E N)}
    (hk : IsCompact K) (hs : K ⊆ Ω) (he : ∀ p ∈ K, p ∉ phaseEssentialSupport a) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ p ∈ K, ‖scaled a μ R p‖ * R ^ M ≤ C := by
  have hn (p) (hp : p ∈ K) := (h.2.1.1.1.2 _ (hs hp)).1
  obtain ⟨c,hc,hc'⟩ := hk.exists_forall_le' (f := fun p => ‖p.2‖)
    continuous_snd.norm.continuousOn (fun p hp => norm_pos_iff.mpr (hn p hp))
  obtain ⟨B,hB⟩ := rescaling h.2.2.2.1 K (fun p hp =>
    ⟨(h.1 (hs hp)).1,hn p hp⟩) hk 0
  obtain ⟨D,hD⟩ := weightRatio hk hn (μ - M)
  refine hk.induction_on (p := fun S => ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ,
    1 ≤ R → ∀ p ∈ S, ‖scaled a μ R p‖ * R ^ M ≤ C) ?_ ?_ ?_ ?_
  · exact ⟨0,le_rfl,by simp⟩
  · rintro S T hst ⟨C,hC,hb⟩
    exact ⟨C,hC,fun R hr p hp => hb R hr p (hst hp)⟩
  · rintro S T ⟨A,ha,ha'⟩ ⟨B,hb,hb'⟩
    refine ⟨max A B,ha.trans (le_max_left _ _),?_⟩
    rintro R hr p (hp|hp)
    · exact (ha' R hr p hp).trans (le_max_left _ _)
    · exact (hb' R hr p hp).trans (le_max_right _ _)
  intro p hp
  obtain ⟨V,hV,hpV,hv⟩ : ∃ V, PhaseCone V ∧ p ∈ V ∧ ∀ m : ℝ, phaseBounds (V ∩ {q | 1 ≤ ‖q.2‖}) m a := by
    by_contra hnot
    exact he p hp ⟨hn p hp,hnot⟩
  obtain ⟨A,ha,ha'⟩ := hv (μ - M) [] []
  refine ⟨K ∩ V,inter_mem_nhdsWithin _ (hV.1.mem_nhds hpV),
    max (max B 0 * (c⁻¹)^M) (A*D),le_trans (by positivity) (le_max_left _ _),?_⟩
  rintro R hr q ⟨hq,hqV⟩
  have hr' := zero_lt_one.trans_le hr
  by_cases hm : 1 ≤ ‖R • q.2‖
  · apply le_trans _ (le_max_right _ _)
    have e := ha' (q.1,R • q.2) ⟨(hV.2 q hqV).2 R hr',hm⟩
    simp only [partials,List.map_nil,List.nil_append,List.foldr_nil,List.length_nil,
      Nat.cast_zero,sub_zero] at e
    have hw := hD R hr q hq
    rw [Real.div_rpow (show 0 ≤ rho (R • q.2) from Real.sqrt_nonneg _) hr'.le,
      Real.rpow_sub hr',Real.rpow_natCast] at hw
    change ‖(R ^ (-μ) : ℝ) • a (q.1,R • q.2)‖ * R ^ M ≤ _
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hr'.le _),Real.rpow_neg hr'.le]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity))
      (pow_nonneg hr'.le M)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hw ha)
    rw [div_div_eq_mul_div]
    exact le_of_eq (by ring)
  · apply le_trans _ (le_max_left _ _)
    have hb : ‖scaled a μ R q‖ ≤ B := by simpa only [norm_iteratedFDeriv_zero] using! hB R hr q hq
    rw [norm_smul, Real.norm_of_nonneg hr'.le] at hm
    have hr'' : R ≤ c⁻¹ := by
      rw [← one_div,le_div_iff₀ hc]
      exact (mul_le_mul_of_nonneg_left (hc' q hq) hr'.le).trans (not_le.mp hm).le
    exact mul_le_mul (hb.trans (le_max_left _ _)) (pow_le_pow_left₀ hr'.le hr'' _)
      (by positivity) (le_max_right _ _)

private def osc (φ : E d × E N → ℝ) (t : ℝ) (v : E d) (r : ℝ)
    (b : E d × E N → ℂ) :=
  ∫ p, Complex.exp (Complex.I * r * (normalized φ t v p : ℂ)) * b p ∂(volume.prod volume)

private lemma normalizedSmooth (h : IsPhase Ω φ) (t : ℝ) (v : E d) :
    ContDiffOn ℝ ∞ (normalized φ t v) Ω :=
  (contDiffOn_const.mul h.2.1).sub (contDiffOn_fst.inner ℝ contDiffOn_const)

private lemma maskedIBP (h : data U Ω φ μ a) {ψ : E N → ℂ}
    (hp : annular ψ) (f : TestSpace U) {K : Set (E d × E N)}
    (hk : IsCompact K) (hs : K ⊆ Ω)
    (ht : ∀ R : ℝ, 1 ≤ R → tsupport (shellAmp a μ R ψ f) ⊆ K)
    {m : E d × E N → ℂ} (hm : ContDiff ℝ ∞ m) (M : ℕ)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 0 ≤ t →
      ∀ v : E d, t + ‖v‖ = 1 → ∀ r : ℝ, 1 ≤ r →
      (∀ p ∈ tsupport (shellAmp a μ R ψ f), p ∈ tsupport m →
        c ≤ ‖fderiv ℝ (normalized φ t v) p‖) →
      ‖osc φ t v r (shellAmp a μ R ψ f * m)‖ * r^M ≤ C := by
  let I := Set.Ici (1 : ℝ)
  obtain ⟨A,hA,hf⟩ := testBound f M
  have hj := shellJets (ι := ↥I) h hk hs M (R := Subtype.val) (fun i => i.property)
    (ψ := fun _ => ψ) (fun _ => hp.1) (by
      intro j _
      obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
        (((hp.1.comp contDiff_snd).continuous_iteratedFDeriv (m := j) (by simp)).continuousOn)
      exact ⟨max B 0,le_max_right _ _,fun _ p hq => (hB p hq).trans (le_max_left _ _)⟩)
    (f := fun _ => ⇑f) (fun _ => f.contDiff) hA (fun _ => hf)
  have hm' : jets K M (fun _ : ↥I => m) := by
    intro j _
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
      (hm.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
    exact ⟨max B 0,le_max_right _ _,fun _ p hq => (hB p hq).trans (le_max_left _ _)⟩
  obtain ⟨B,hB⟩ := (hj.mul hm' isOpen_univ (Set.subset_univ _)
    (fun i => (smoothShell h hp i.property f.contDiff).contDiffOn) (fun _ => hm.contDiffOn)).common
  have hd := (phaseEstimates h.2.1 K hs hk).1
  choose D hD using hd
  obtain ⟨L,hL⟩ := (Set.finite_Iic (M+1)).image D |>.bddAbove
  obtain ⟨C,hC,hi⟩ := uniformIBP (volume.prod volume) hk M c (max L B) hc
  refine ⟨C,hC,?_⟩
  intro R hr t ht' v hv r hr' hgrad
  rw [← le_div_iff₀ (pow_pos (zero_lt_one.trans_le hr') _),div_eq_mul_inv]
  apply hi _ _ Ω h.2.1.1.1.1 (normalizedSmooth h.2.1.1 t v)
    ((smoothShell h hp hr f.contDiff).mul hm) (tsupport_mul_subset_left.trans (ht R hr)) _ r hr'
  intro p hq
  have hp' := ht R hr (tsupport_mul_subset_left hq)
  exact ⟨hs hp',hgrad p (tsupport_mul_subset_left hq) (tsupport_mul_subset_right hq),
    fun j hj' => (hD j p hp' t ht' v hv).trans ((hL ⟨j,hj',rfl⟩).trans (le_max_left _ _)),
    fun j hj' => (hB ⟨R,hr⟩ p hp' j hj').trans (le_max_right _ _)⟩

/- For t bounded below, rapid decay in R suffices since R = t r. For small t use nonstationarity on the entire rescaled support. -/
private lemma rapidIBP (h : data U Ω φ μ a) {ψ : E N → ℂ}
    (hp : annular ψ) (f : TestSpace U) {K : Set (E d × E N)}
    (hk : IsCompact K) (hs : K ⊆ Ω)
    (ht : ∀ R : ℝ, 1 ≤ R → tsupport (shellAmp a μ R ψ f) ⊆ K)
    {m : E d × E N → ℂ} (hm : ContDiff ℝ ∞ m) (M : ℕ)
    (he : ∀ p ∈ K ∩ tsupport m, p ∉ phaseEssentialSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 0 ≤ t →
      ∀ v : E d, t + ‖v‖ = 1 → ∀ r : ℝ, 1 ≤ r → t * r = R →
      ‖osc φ t v r (shellAmp a μ R ψ f * m)‖ * r^M ≤ C := by
  obtain ⟨_,c,hc,hl⟩ := phaseEstimates h.2.1 K hs hk
  obtain ⟨A,hA,ha⟩ := maskedIBP h hp f hk hs ht hm M hc
  have hk' := hk.inter_right (isClosed_tsupport m)
  obtain ⟨B,hB,hb⟩ := rapidScaled h hk' (Set.inter_subset_left.trans hs) he M
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn
    (f := fun p => ψ p.2 * f p.1 * m p) (((hp.1.continuous.comp continuous_snd).mul
      (f.continuous.comp continuous_fst)).mul hm.continuous).continuousOn
  let ν : Measure (E d × E N) := volume.prod volume
  refine ⟨max A (B * max D 0 * (c⁻¹)^M * ν.real K), hA.trans (le_max_left _ _),?_⟩
  intro R hr t ht' v hv r hr' heq
  by_cases ht'' : t ≤ c
  · apply le_trans _ (le_max_left _ _)
    exact ha R hr t ht' v hv r hr' fun p hq _ =>
      hl p (ht R hr hq) t ht' v hv (Or.inl ht'')
  apply le_trans _ (le_max_right _ _)
  have hR := zero_lt_one.trans_le hr
  have hpos := zero_lt_one.trans_le hr'
  have hrr : r ≤ R * c⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hc, ← heq,mul_comm r]
    exact mul_le_mul_of_nonneg_right (not_le.mp ht'').le hpos.le
  let G := fun p => Complex.exp (Complex.I * r * (normalized φ t v p : ℂ)) *
    (shellAmp a μ R ψ f * m) p
  change ‖∫ p, G p ∂ν‖ * r ^ M ≤ _
  rw [← Real.norm_of_nonneg (pow_nonneg hpos.le M),← Complex.norm_real,
    ← norm_mul,← integral_mul_const,← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := K) (by
        intro p hq
        have hz := image_eq_zero_of_notMem_tsupport (fun he' => hq (ht R hr he'))
        simp [G,hz])]
  apply norm_setIntegral_le_of_norm_le_const hk.measure_lt_top
  intro p hq
  by_cases hm' : p ∈ tsupport m
  · have e : (shellAmp a μ R ψ f * m) p = scaled a μ R p * (ψ p.2 * f p.1 * m p) := by
      simp [shellAmp,mul_assoc]
    unfold G
    rw [norm_mul,norm_mul,e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hpos.le _)]
    simp only [Complex.norm_exp,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left ((hD p hq).trans (le_max_left _ 0))
      (norm_nonneg _)) (pow_le_pow_left₀ hpos.le hrr M) (by positivity) (by positivity)).trans
    rw [mul_pow, ← mul_assoc, mul_right_comm ‖scaled a μ R p‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb R hr p ⟨hq,hm'⟩)
      (le_max_right _ _)) (by positivity)
  · simp only [G,Pi.mul_apply,image_eq_zero_of_notMem_tsupport hm',mul_zero,zero_mul,norm_zero]
    positivity

private lemma osc_split (h : data U Ω φ μ a) {ψ : E N → ℂ}
    (hp : annular ψ) (f : TestSpace U) {m : E d × E N → ℂ} (hm : ContDiff ℝ ∞ m)
    {R : ℝ} (hr : 1 ≤ R) (t : ℝ) (v : E d) (r : ℝ) :
    osc φ t v r (shellAmp a μ R ψ f) =
      osc φ t v r (shellAmp a μ R ψ f * m) +
      osc φ t v r (shellAmp a μ R ψ f * (fun p => 1 - m p)) := by
  let b := shellAmp a μ R ψ f
  let g := fun p => Complex.exp (Complex.I * r * (normalized φ t v p : ℂ)) * b p
  obtain ⟨K,hs,hk,ht⟩ := shellSupport h hp
  have ht' : tsupport b ⊆ K := ht R hr f
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hx : p ∈ tsupport b
    · have hc := (normalizedSmooth h.2.1.1 t v).continuousOn.continuousAt
        (h.2.1.1.1.1.mem_nhds (hs (ht' hx)))
      exact (continuousAt_const.mul hc.ofReal).cexp.mul
        (smoothShell h hp hr f.contDiff).continuous.continuousAt
    · apply (show ContinuousAt (fun _ : E d × E N => (0 : ℂ)) p from
        continuousAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with q hq
      simp [g,show b q = 0 from hq]
  have hgc : HasCompactSupport g := hk.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mul_subset_right.trans ht')
  unfold osc
  simp only [Pi.mul_apply,← mul_assoc]
  erw [← integral_add ((hg.mul hm.continuous).integrable_of_hasCompactSupport hgc.mul_right)
    ((hg.mul ((continuous_const (y := (1 : ℂ))).sub hm.continuous)).integrable_of_hasCompactSupport hgc.mul_right)]
  apply integral_congr_ae
  filter_upwards with p
  simp [g,b]; ring

private lemma localTest {x : E d} (hx : x ∈ U) {V : Set (E d)} (hv : V ∈ 𝓝 x) :
    ∃ f : TestSpace U, (∀ᶠ y in 𝓝 x, f y = 1) ∧ tsupport f ⊆ V := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (U.isOpen.mem_nhds hx) hv)
  let c : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
  have hsub : tsupport (Complex.ofRealCLM ∘ c) ⊆ (U : Set (E d)) ∩ V := by
    apply Set.Subset.trans _ hs
    rw [show Metric.closedBall x r = tsupport c from c.tsupport_eq.symm]
    apply closure_mono
    intro y hy
    exact fun he => hy (by simp [show c y = 0 from he])
  refine ⟨⟨_,Complex.ofRealCLM.contDiff.comp c.contDiff,
    c.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM),
    hsub.trans Set.inter_subset_left⟩,?_,hsub.trans Set.inter_subset_right⟩
  filter_upwards [c.eventuallyEq_one] with y hy
  change Complex.ofRealCLM (c y) = 1
  simp [show c y = 1 from hy]

private lemma fourierPiece (h : data U Ω φ μ a) {ψ : E N → ℂ}
    (hp : annular ψ) (f : TestSpace U) {R : ℝ} (hr : 1 ≤ R)
    (ζ : E d) {r : ℝ} (hr' : 0 < r) :
    piece φ a ψ R (fun y => Complex.exp (-Complex.I * dot y ζ) * f y) =
      phaseFactor d N * ((R ^ (μ + N) : ℝ) : ℂ) *
        osc φ (R/r) (r⁻¹ • ζ) r (shellAmp a μ R ψ f) := by
  rw [piece_eq h hp hr (f := fun y => Complex.exp (-Complex.I * dot y ζ) * f y) ((((contDiff_const (c := -Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_id.inner ℝ (contDiff_const (c := ζ))))).cexp).mul f.contDiff)]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  have he : Complex.I * (r : ℂ) * (normalized φ (R/r) (r⁻¹ • ζ) p : ℂ) =
      Complex.I * R * (φ p : ℂ) + -Complex.I * dot p.1 ζ := by
    unfold normalized dot
    rw [real_inner_smul_right]
    push_cast
    have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
    field_simp
    <;> ring
  rw [he,Complex.exp_add]
  unfold shellAmp
  ring

/- Choose the spatial cutoff and the direction cone before choosing the annular profile or decay order. -/
theorem fourierEstimate : Expected.fourierEstimate := by
  intro d N U Ω φ μ a h x hx ξ hξ hout
  obtain ⟨L,hl,hlΩ,ha⟩ := h.2.2.1
  obtain ⟨W,hw,hw',V,hv,Γ,hΓ,hξΓ,c,hc,hlow⟩ :=
    separation a x ξ h.2.1 hξ hout L hlΩ hl
  obtain ⟨f,hf,hf'⟩ := localTest hx hv
  refine ⟨f,hf,Γ,hΓ,hξΓ,?_⟩
  intro ψ hp M
  obtain ⟨K,hs,hk,ht⟩ := shellSupport h hp
  have hn (p) (hq : p ∈ K) := (h.2.1.1.1.2 p (hs hq)).1
  obtain ⟨m,hm,hm',he⟩ := mask hk hn hl hw hw'
  obtain ⟨b,hb,hdir⟩ := slopeLower h.2.1.1 hk hs hΓ hc
  obtain ⟨A,hA,hgood⟩ := maskedIBP h hp f hk hs (fun R hr => ht R hr f) hm M hb
  obtain ⟨B,hB,hbad⟩ := rapidIBP h hp f hk hs (fun R hr => ht R hr f)
    (m := fun p => 1 - m p) (contDiff_const.sub hm) M he
  refine ⟨‖phaseFactor d N‖ * (A + B) * 2^M,by positivity,?_⟩
  intro R hr ζ hζ
  let r := R + ‖ζ‖
  have hr' : 1 ≤ r := hr.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hr0 := zero_lt_one.trans_le hr'
  have hR := zero_lt_one.trans_le hr
  let t := R / r
  let v := r⁻¹ • ζ
  have ht0 : 0 ≤ t := div_nonneg hR.le hr0.le
  have htv : t + ‖v‖ = 1 := by
    unfold t v
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,← add_div,
      div_self hr0.ne']
  have hvΓ : v ∈ Γ := hΓ.2.2 ζ hζ _ (inv_pos.mpr hr0)
  have ha' := hgood R hr t ht0 v htv r hr' (by
    intro p hp' hp''
    have hK := ht R hr f hp'
    have hL := activeDirection ha hR hp' (hn p hK)
    apply hdir p hK _ t ht0 v hvΓ htv
    apply hlow _ ⟨hL,hm' p hp'' hL⟩
    apply hf'
    change p.1 ∈ tsupport f
    have ht1 : p ∈ tsupport (fun q : E d × E N => f q.1) := tsupport_mul_subset_right hp'
    exact tsupport_comp_subset_preimage f continuous_fst ht1)
  have hb' := hbad R hr t ht0 v htv r hr' (div_mul_cancel₀ _ hr0.ne')
  have hi : ‖osc φ t v r (shellAmp a μ R ψ f)‖ * r ^ M ≤ A+B := by
    rw [osc_split h hp f hm hr]
    exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr0.le M)).trans
      (by rw [add_mul]; exact add_le_add ha' hb')
  rw [fourierPiece h hp f hr ζ hr0,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hR.le _),← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have hwgt : (1 + R + ‖ζ‖) ^ M ≤ 2 ^ M * r ^ M := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    unfold r at *
    linarith
  apply (mul_le_mul_of_nonneg_left hwgt (by positivity)).trans
  calc
    _ = ‖phaseFactor d N‖ * (‖osc φ t v r (shellAmp a μ R ψ f)‖ * r^M) *
        2^M * R^(μ + N) := by unfold t v; ring
    _ ≤ _ := by gcongr

end JointExpansions.AN19.Shells
