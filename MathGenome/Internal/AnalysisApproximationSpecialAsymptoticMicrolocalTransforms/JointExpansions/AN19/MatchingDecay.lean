import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
import Mathlib.Analysis.Calculus.ParametricIntegral
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MatchingDecay
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace JointExpansions.AN19.MatchingDecay
variable {x w y n m : ℕ} {P : Patch x w y n m} {K : Set (Point x w y n m)}

def middle (P : Patch x w y n m) (p : Point x w y n m) :=
  p.1 • firstY P p + (1-p.1) • secondY P p

lemma interior_scale (hk : localized P K) {p} (hp : p ∈ K)
    (h : middle P p = 0)
    (hl : p.1 ≠ 0 → left p ∈ criticalSet P.Ω P.φ)
    (hr : 1-p.1 ≠ 0 → right p ∈ criticalSet P.Λ P.ψ) :
    0 < p.1 ∧ 0 < 1-p.1 := by
  obtain ⟨⟨a,b⟩,_,l,r⟩ := hk.2 p hp
  unfold middle at h
  constructor
  · apply lt_of_le_of_ne a
    intro e
    apply r (hr (by rw [← e]; simp))
    simpa [← e] using h
  · apply lt_of_le_of_ne (sub_nonneg.mpr b)
    intro e
    have he := sub_eq_zero.mp e.symm
    apply l (hl (by rw [← he]; simp))
    simpa [← he] using h

lemma gradient_apply {p : Point x w y n m} (hp : valid P p) (z : Fiber y n m) :
    gradient P p z =
    p.1 * fderiv ℝ P.φ (left p) ((0,z.1),z.2.1) +
    (1-p.1) * fderiv ℝ P.ψ (right p) ((z.1,0),z.2.2) := by
  have l := ((P.phase₁.1.2.1.contDiffAt (P.phase₁.1.1.1.mem_nhds hp.1)).differentiableAt
    (by simp)).hasFDerivAt
  have r := ((P.phase₂.1.2.1.contDiffAt (P.phase₂.1.1.1.mem_nhds hp.2)).differentiableAt
    (by simp)).hasFDerivAt
  have d := hasFDerivAt_id (𝕜 := ℝ) p.2.2
  have a := ((hasFDerivAt_const p.2.1.1 p.2.2 (𝕜 := ℝ)).prodMk d.fst).prodMk d.snd.fst
  have b := (d.fst.prodMk (hasFDerivAt_const p.2.1.2 p.2.2 (𝕜 := ℝ))).prodMk d.snd.snd
  unfold gradient
  erw [(((l.comp p.2.2 a).const_mul p.1).add ((r.comp p.2.2 b).const_mul (1-p.1))).fderiv]
  rfl

lemma gradient_zero (hk : localized P K) {p} (hp : p ∈ K)
    (h : gradient P p = 0) : isMatch P p := by
  have hv := (hk.2 p hp).2.1
  have eq (z) := (gradient_apply hv z).symm.trans (DFunLike.congr_fun h z)
  have hl : p.1 ≠ 0 → left p ∈ criticalSet P.Ω P.φ := by
    intro ht
    refine ⟨hv.1,fun j => (mul_eq_zero.mp ?_).resolve_left ht⟩
    simpa only [phasePartial, show ((0,0),0) = (0 : (E y × E w) × E m) from rfl, map_zero,mul_zero,add_zero] using! eq (0,EuclideanSpace.single j 1,0)
  have hr : 1-p.1 ≠ 0 → right p ∈ criticalSet P.Λ P.ψ := by
    intro ht
    refine ⟨hv.2,fun j => (mul_eq_zero.mp ?_).resolve_left ht⟩
    simpa only [phasePartial, show ((0,0),0) = (0 : (E x × E y) × E n) from rfl, map_zero,mul_zero,zero_add] using! eq (0,0,EuclideanSpace.single j 1)
  have hm : middle P p = 0 := by
    have l := ((P.phase₁.1.2.1.contDiffAt (P.phase₁.1.1.1.mem_nhds hv.1)).differentiableAt
      (by simp)).hasFDerivAt
    have r := ((P.phase₂.1.2.1.contDiffAt (P.phase₂.1.1.1.mem_nhds hv.2)).differentiableAt
      (by simp)).hasFDerivAt
    have d := hasFDerivAt_id (𝕜 := ℝ) p.2.2.1
    ext z
    unfold middle firstY secondY
    erw [(l.comp p.2.2.1 (((hasFDerivAt_const _ _).prodMk d).prodMk
      (hasFDerivAt_const p.2.2.2.1 p.2.2.1))).fderiv,
      (r.comp p.2.2.1 ((d.prodMk (hasFDerivAt_const _ _)).prodMk
      (hasFDerivAt_const p.2.2.2.2 p.2.2.1))).fderiv]
    exact eq (z,0,0)
  obtain ⟨a,b⟩ := interior_scale hk hp hm hl hr
  exact ⟨hl a.ne',hr b.ne',hm⟩

lemma combined_smooth {p : Point x w y n m} (hp : valid P p) :
    ContDiffAt ℝ ∞ (combined P) p := by
  apply ContDiffAt.add
  · apply contDiffAt_fst.mul
    apply (P.phase₁.1.2.1.contDiffAt (P.phase₁.1.1.1.mem_nhds hp.1)).comp p (f := left)
    unfold left
    fun_prop
  · apply (contDiffAt_const.sub contDiffAt_fst).mul
    apply (P.phase₂.1.2.1.contDiffAt (P.phase₂.1.1.1.mem_nhds hp.2)).comp p (f := right)
    unfold right
    fun_prop

lemma grad_smooth {p : Point x w y n m} (hp : valid P p) :
    ContDiffAt ℝ ∞ (gradient P) p := by
  unfold gradient
  apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_snd.snd (by simp)
  exact (combined_smooth hp).comp (p,p.2.2)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))

lemma compact_matches (hk : localized P K) :
    IsCompact {p ∈ K | isMatch P p} := by
  let F := fun p : Point x w y n m =>
    (middle P p,(fun j => phasePartial P.φ j (left p)),(fun j => phasePartial P.ψ j (right p)))
  have hc : ContinuousOn F K := by
    intro p hp
    have hv := (hk.2 p hp).2.1
    have l := P.phase₁.1.2.1.contDiffAt (P.phase₁.1.1.1.mem_nhds hv.1)
    have r := P.phase₂.1.2.1.contDiffAt (P.phase₂.1.1.1.mem_nhds hv.2)
    have a : ContDiffAt ℝ ∞ (firstY P) p := by
      unfold firstY
      apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_snd.snd.fst (by simp)
      exact l.comp (p,p.2.2.1) ((contDiffAt_fst.snd.fst.fst.prodMk contDiffAt_snd).prodMk
        contDiffAt_fst.snd.snd.snd.fst)
    have b : ContDiffAt ℝ ∞ (secondY P) p := by
      unfold secondY
      apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_snd.snd.fst (by simp)
      exact r.comp (p,p.2.2.1) ((contDiffAt_snd.prodMk contDiffAt_fst.snd.fst.snd).prodMk
        contDiffAt_fst.snd.snd.snd.snd)
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.prodMk ((continuous_fst.continuousAt.smul a.continuousAt).add
      ((continuous_const.sub continuous_fst).continuousAt.smul b.continuousAt)) ?_
    apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr
      intro j
      exact ((l.fderiv_right (m := ∞) (by simp)).continuousAt.comp
        (f := left) (by unfold left; fun_prop)).clm_apply continuousAt_const
    · apply continuousAt_pi.mpr
      intro j
      exact ((r.fderiv_right (m := ∞) (by simp)).continuousAt.comp
        (f := right) (by unfold right; fun_prop)).clm_apply continuousAt_const
  have e : {p ∈ K | isMatch P p} = K ∩ F ⁻¹' {0} := by
    ext p
    constructor
    · rintro ⟨h,⟨_,a⟩,⟨_,b⟩,c⟩
      exact ⟨h,Prod.ext c (Prod.ext (funext a) (funext b))⟩
    · rintro ⟨h,hf⟩
      change F p = 0 at hf
      have hv := (hk.2 p h).2.1
      exact ⟨h,⟨hv.1,congrFun (congrArg (fun q => q.2.1) hf)⟩,
        ⟨hv.2,congrFun (congrArg (fun q => q.2.2) hf)⟩,congrArg Prod.fst hf⟩
  rw [e]
  exact hk.1.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hk.1.isClosed
    isClosed_singleton) inter_subset_left

theorem geometry : Expected.geometry := by
  intro x w y n m P K hk
  constructor
  · let A := fun p : Point x w y n m => p.1 * ‖(left p).2‖
    let B := fun p : Point x w y n m => (1-p.1) * ‖(right p).2‖
    have ha : Continuous A := by unfold A left; fun_prop
    have hb : Continuous B := by unfold B right; fun_prop
    let D := {p ∈ K | isMatch P p}
    have pos (p) (hp : p ∈ D) : 0 < p.1 ∧ 0 < 1-p.1 ∧ 0 < A p ∧ 0 < B p := by
      obtain ⟨a,b⟩ := interior_scale hk hp.1 hp.2.2.2 (fun _ => hp.2.1) (fun _ => hp.2.2.1)
      exact ⟨a,b,mul_pos a (norm_pos_iff.mpr (P.phase₁.1.1.2 _ hp.2.1.1).1),
        mul_pos b (norm_pos_iff.mpr (P.phase₂.1.1.2 _ hp.2.2.1.1).1)⟩
    let F := fun p : Point x w y n m => min (min p.1 (1-p.1)) (min (B p / A p) (A p / B p))
    have hf : ContinuousOn F D :=
      fun p hp => ContinuousAt.continuousWithinAt (f := F) (x := p) <| (continuous_fst.min ((continuous_const (y := (1:ℝ))).sub continuous_fst)).continuousAt.min
        ((hb.continuousAt.div ha.continuousAt (pos p hp).2.2.1.ne').min
          (ha.continuousAt.div hb.continuousAt (pos p hp).2.2.2.ne'))
    obtain ⟨c,hc,hl⟩ := (compact_matches hk).exists_forall_le' hf (a := 0) (by
      intro p hp
      obtain ⟨a,b,u,v⟩ := pos p hp
      exact lt_min (lt_min a b) (lt_min (div_pos v u) (div_pos u v)))
    refine ⟨{p | c/2 < p.1 ∧ c/2 < 1-p.1 ∧ c/2 * A p < B p ∧ c/2 * B p < A p},
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const (continuous_const.sub continuous_fst)).inter
        ((isOpen_lt (continuous_const.mul ha) hb).inter (isOpen_lt (continuous_const.mul hb) ha))),
      ?_,c/2,half_pos hc,fun _ h => h⟩
    intro p hp
    have H : c/2 < F p := (half_lt_self hc).trans_le (hl p hp)
    simp only [F,lt_min_iff] at H
    exact ⟨H.1.1,H.1.2,(lt_div_iff₀ (pos p hp).2.2.1).mp H.2.1,
      (lt_div_iff₀ (pos p hp).2.2.2).mp H.2.2⟩
  · intro W hw hW
    exact (hk.1.diff hw).exists_forall_le'
      (f := fun p => ‖gradient P p‖)
      (fun p h => (grad_smooth (hk.2 p h.1).2.1).continuousAt.norm.continuousWithinAt)
      (fun p h => norm_pos_iff.mpr fun e => h.2 (hW ⟨h.1,gradient_zero hk h.1 e⟩))

lemma smooth_sum {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : ℕ × ℕ → Z → ℂ) (h : ∀ i, ContDiff ℝ ∞ (f i))
    (hd : ∀ j M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ × ℕ, ∀ z,
      ‖iteratedFDeriv ℝ j (f i) z‖ ≤ C * (((2:ℝ)^i.1 + 2^i.2)^M)⁻¹) :
    (∀ j : ℕ, ∃ B : ℕ × ℕ → ℝ, Summable B ∧ ∀ i z,
      ‖iteratedFDeriv ℝ j (f i) z‖ ≤ B i) ∧
    ContDiff ℝ ∞ (fun z => ∑' i, f i z) := by
  have H (j : ℕ) : ∃ B : ℕ × ℕ → ℝ, Summable B ∧ ∀ i z,
      ‖iteratedFDeriv ℝ j (f i) z‖ ≤ B i := by
    obtain ⟨C,hc,hC⟩ := hd j 2
    have g := summable_geometric_of_lt_one (show (0:ℝ) ≤ 2⁻¹ by norm_num)
      (show (2:ℝ)⁻¹ < 1 by norm_num)
    have hg : 0 ≤ fun i : ℕ => ((2:ℝ)⁻¹)^i := fun i => by
      change 0 ≤ ((2:ℝ)⁻¹)^i
      positivity
    refine ⟨_,(g.mul_of_nonneg g hg hg).mul_left C,?_⟩
    intro i z
    apply (hC i z).trans
    apply mul_le_mul_of_nonneg_left _ hc
    rw [inv_pow,inv_pow,← mul_inv]
    apply inv_anti₀ (by positivity)
    rw [sq]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
  refine ⟨H,?_⟩
  choose B hB hb using H
  exact contDiff_tsum (v := B) h (fun k _ => hB k) (fun k i z _ => hb k i z)

section integral
variable {Z H F : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure H} [IsLocallyFiniteMeasure μ]

def baseD (f : Z × H → F) (p : Z × H) :=
  fderiv ℝ (fun z => f (z,p.2)) p.1

omit [MeasurableSpace H] [BorelSpace H] [CompleteSpace F] in
lemma baseD_smooth {f : Z × H → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (baseD f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  unfold baseD
  apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_fst (by simp)
  exact hf.contDiffAt.comp (p,p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)

omit [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [CompleteSpace F] in
lemma support_baseD (f : Z × H → F) : tsupport (baseD f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra he
  have e := (notMem_tsupport_iff_eventuallyEq.mp he).comp_tendsto
    (continuousAt_id.prodMk_nhds (continuousAt_const (y := p.2)))
  apply hp
  exact e.fderiv_eq.trans (fderiv_const_apply _)

omit [CompleteSpace F] in
lemma section_int {f : Z × H → F} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (z : Z) :
    Integrable (fun h => f (z,h)) μ := by
  apply (hf.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  exact (hk.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal (fun h hh => ⟨(z,h),subset_closure hh,rfl⟩)
      (hk.image continuous_snd).isClosed

lemma integral_baseD {f : Z × H → F} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (z : Z) :
    HasFDerivAt (fun z => ∫ h, f (z,h) ∂μ) (∫ h, baseD f (z,h) ∂μ) z := by
  have hd := baseD_smooth hf
  have hc := hk.image continuous_snd
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z h => f (z,h))
    (F' := fun z h => baseD f (z,h)) (bound := (Prod.snd '' tsupport f).indicator (fun _ => C))
    Filter.univ_mem (Filter.Eventually.of_forall fun w => (section_int hf hk w (μ := μ)).1)
    (section_int hf hk z) (section_int hd (hk.of_isClosed_subset (isClosed_tsupport _)
      (support_baseD f)) z (μ := μ)).1 (Filter.Eventually.of_forall ?_)
    ((integrableOn_const hc.measure_lt_top.ne).integrable_indicator hc.measurableSet)
    (Filter.Eventually.of_forall ?_)
  · intro h w _
    by_cases hw : (w,h) ∈ tsupport f
    · rw [indicator_of_mem (show h ∈ Prod.snd '' tsupport f from ⟨_,hw,rfl⟩)]
      exact hC _ hw
    · rw [image_eq_zero_of_notMem_tsupport (fun e => hw (support_baseD f e)),norm_zero]
      by_cases he : h ∈ Prod.snd '' tsupport f
      · rw [indicator_of_mem he]
        obtain ⟨p,hp,_⟩ := he
        exact (norm_nonneg _).trans (hC _ hp)
      · rw [indicator_of_notMem he]
  · intro h w _
    exact ((hf.comp (f := fun z => (z,h)) (by fun_prop)).differentiable (by simp) w).hasFDerivAt


lemma smooth_integral {f : Z × H → F} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun z => ∫ h, f (z,h) ∂μ) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing F with
  | zero =>
    apply contDiff_zero.mpr
    exact continuous_iff_continuousAt.mpr fun z =>
      (integral_baseD (μ := μ) hf hk z).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (integral_baseD hf hk z).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (fun z => ∫ h, f (z,h) ∂μ) =
        fun z => ∫ h, baseD f (z,h) ∂μ from funext fun z => (integral_baseD hf hk z).fderiv]
    exact ih (baseD_smooth hf) (hk.of_isClosed_subset (isClosed_tsupport _) (support_baseD f))
end integral

variable {μ ν : ℝ} {a : (E x × E y) × E n → ℂ} {b : (E y × E w) × E m → ℂ}
  {χ : Point x w y n m → ℂ}

def region (χ : Point x w y n m → ℂ) := tsupport χ ∩ {p | p.1 ∈ Icc (0:ℝ) 1}

set_option maxHeartbeats 800000 in
lemma shell_smooth (ha : phaseSymbol P.U μ a) (hb : phaseSymbol P.V ν b)
    (hc : ContDiff ℝ ∞ χ) (hk : localized P (region χ)) (i : ℕ × ℕ) :
    ContDiff ℝ ∞ (shell P a b χ i) := by
  let R := (2:ℝ)^i.1
  let S := (2:ℝ)^i.2
  let t := R/(R+S)
  have hr : 0 < R := by unfold R; positivity
  have hs : 0 < S := by unfold S; positivity
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hr.le (by positivity),
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hs.le)⟩
  let L := fun q : Base x w × Fiber y n m => (t,q)
  let f := fun q : Base x w × Fiber y n m =>
      Complex.exp (Complex.I * ↑(R+S) * ↑(combined P (L q))) *
        (χ (L q) * a ((q.1.1,q.2.1),R • q.2.2.1) * b ((q.2.1,q.1.2),S • q.2.2.2))
  have hL : ContDiff ℝ ∞ L := contDiff_const.prodMk contDiff_id
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : L q ∈ tsupport χ
    · have hv := (hk.2 (L q) ⟨hq,ht⟩).2.1
      have hφ := (combined_smooth hv).comp q hL.contDiffAt
      have h₁ := ha.1.contDiffAt ((P.uOpen.prod isOpen_univ).mem_nhds
        (show ((q.1.1,q.2.1),R • q.2.2.1) ∈ P.U ×ˢ univ from ⟨(P.sub₁ hv.1).1,trivial⟩))
      have h₂ := hb.1.contDiffAt ((P.vOpen.prod isOpen_univ).mem_nhds
        (show ((q.2.1,q.1.2),S • q.2.2.2) ∈ P.V ×ˢ univ from ⟨(P.sub₂ hv.2).1,trivial⟩))
      unfold f
      apply ContDiffAt.mul
      · apply ContDiffAt.cexp
        exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q hφ)
      · apply ContDiffAt.mul
        · apply ContDiffAt.mul (hc.comp hL).contDiffAt
          apply h₁.comp q (f := fun r : Base x w × Fiber y n m => ((r.1.1,r.2.1),R • r.2.2.1))
          fun_prop
        · apply h₂.comp q (f := fun r : Base x w × Fiber y n m => ((r.2.1,r.1.2),S • r.2.2.2))
          fun_prop
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hq).comp_tendsto
        (hL.continuous.tendsto q)] with r h
      change χ (L r) = 0 at h
      simp [f,h]
  have hfk : HasCompactSupport f := by
    apply (hk.1.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (hk.1.image continuous_snd).isClosed
    intro q hq
    refine ⟨L q,⟨subset_closure ?_,ht⟩,rfl⟩
    intro he
    apply hq
    simp [f,he]
  exact contDiff_const.mul (smooth_integral (μ := volume) hf hfk)

open private partialSmooth asPartial boundedJets jets jets.mul jets.common from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open Shells

section families
variable {X Y I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {D L : Set X} {f g : I → X → ℂ}

structure Bounded (D L : Set X) (f : I → X → ℂ) : Prop where
  op : IsOpen D
  sub : L ⊆ D
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) D
  bound : ∀ n, jets L n f

lemma Bounded.mul (hf : Bounded D L f) (hg : Bounded D L g) :
    Bounded D L (fun i x => f i x * g i x) :=
  ⟨hf.op,hf.sub,fun i => (hf.smooth i).mul (hg.smooth i),
    fun n => jets.mul (hf.bound n) (hg.bound n) hf.op hf.sub hf.smooth hg.smooth⟩

lemma Bounded.add (hf : Bounded D L f) (hg : Bounded D L g) :
    Bounded D L (fun i => f i + g i) := by
  refine ⟨hf.op,hf.sub,fun i => (hf.smooth i).add (hg.smooth i),?_⟩
  intro n j hj
  obtain ⟨A,ha,hA⟩ := hf.bound n j hj
  obtain ⟨B,hb,hB⟩ := hg.bound n j hj
  refine ⟨A+B,add_nonneg ha hb,fun i p hp => ?_⟩
  have hm := hf.op.mem_nhds (hf.sub hp)
  rw [iteratedFDeriv_add_apply (((hf.smooth i).contDiffAt hm).of_le (by simp))
    (((hg.smooth i).contDiffAt hm).of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hA i p hp) (hB i p hp))

lemma Bounded.deriv (hf : Bounded D L f) (v : X) :
    Bounded D L (fun i p => fderiv ℝ (f i) p v) := by
  have h i := (hf.smooth i).fderiv_of_isOpen hf.op (m := ∞) (by simp)
  refine ⟨hf.op,hf.sub,fun i => (h i).clm_apply contDiffOn_const,?_⟩
  intro n j hj
  obtain ⟨A,ha,hA⟩ := hf.bound (j+1) (j+1) le_rfl
  refine ⟨‖v‖*A,by positivity,fun i p hp => ?_⟩
  apply (norm_iteratedFDeriv_clm_apply_const ((h i).contDiffAt
    (hf.op.mem_nhds (hf.sub hp))) (by simp)).trans
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hA i p hp) (norm_nonneg _)

lemma Bounded.fixed {u : X → ℂ} (ho : IsOpen D) (hs : L ⊆ D) (hk : IsCompact L)
    (hu : ContDiffOn ℝ ∞ u D) : Bounded D L (fun _ : I => u) := by
  refine ⟨ho,hs,fun _ => hu,?_⟩
  intro n j _
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j u)
    (fun p hp => (((hu.contDiffAt (ho.mem_nhds (hs hp))).iteratedFDeriv_right
      (m := ∞) (by simp)).continuousAt.continuousWithinAt))
  exact ⟨max 0 C,le_max_left _ _,fun _ p hp => (hC p hp).trans (le_max_right _ _)⟩

lemma linear_bound {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : X →L[ℝ] Y) {u : Y → G} {p : X} {S : Set Y}
    (hs : IsOpen S) (hu : ContDiffOn ℝ ∞ u S) (hp : e p ∈ S) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (u ∘ e) p‖ ≤ ‖iteratedFDeriv ℝ j u (e p)‖ * ‖e‖ ^ j := by
  have ho := hs.preimage e.continuous
  have he := e.iteratedFDerivWithin_comp_right hu hs.uniqueDiffOn ho.uniqueDiffOn
    (x := p) hp (i := j) (by simp)
  erw [iteratedFDerivWithin_of_isOpen j ho (show p ∈ _ from hp),
    iteratedFDerivWithin_of_isOpen j hs hp] at he
  rw [he]
  simpa using (iteratedFDeriv ℝ j u (e p)).norm_compContinuousLinearMap_le (fun _ => e)

lemma partial_linear (e : X →L[ℝ] Y) {u : Y → ℂ} {S : Set Y}
    (hs : IsOpen S) (hu : ContDiffOn ℝ ∞ u S) (l : List X) :
    EqOn (partials l (u ∘ e)) (partials (l.map e) u ∘ e) (e ⁻¹' S) := by
  induction l with
  | nil => exact Set.eqOn_refl _ _
  | cons v l ih =>
    intro p hp
    have h := ((partialSmooth hs hu (l.map e)).contDiffAt (hs.mem_nhds hp)).differentiableAt
      (by simp)
    exact DFunLike.congr_fun ((h.hasFDerivAt.comp p e.hasFDerivAt).congr_of_eventuallyEq
      (((hs.preimage e.continuous).eventually_mem hp).mono fun _ h => ih h)).fderiv v

end families

section scaled
variable {X Z I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {U : Set Z} {u : Z × E n → ℂ} {D L : Set X}

omit [FiniteDimensional ℝ Z] in
lemma symbol_pull {d : ℕ} (e : E d ≃L[ℝ] Z) (ho : IsOpen U)
    (hu : phaseSymbol U μ u) :
    phaseSymbol (e ⁻¹' U) μ (u ∘ (e.prodCongr (ContinuousLinearEquiv.refl ℝ (E n)))) := by
  let T := (e.prodCongr (ContinuousLinearEquiv.refl ℝ (E n))).toContinuousLinearMap
  refine ⟨hu.1.comp T.contDiff.contDiffOn (fun p hp => ⟨hp.1,trivial⟩),?_⟩
  intro K hs hk v w
  obtain ⟨C,hc,hC⟩ := hu.2 (e '' K) (image_subset_iff.mpr hs)
    (hk.image e.continuous) (v.map e) w
  refine ⟨C,hc,fun p hp => ?_⟩
  have h := partial_linear T (ho.prod isOpen_univ) hu.1
    (v.map (fun z => (z,0)) ++ w.map (fun z => (0,z))) 
    (show T p ∈ U ×ˢ univ from ⟨hs hp.1,trivial⟩)
  have he := hC (T p) ⟨⟨p.1,hp.1,rfl⟩,trivial⟩
  simp only [List.map_append,List.map_map,Function.comp_def,T,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_apply,map_zero] at h he
  exact (congrArg norm h).trans_le he

lemma scaled_bound (ho : IsOpen D) (hs : L ⊆ D) (hk : IsCompact L)
    (hU : IsOpen U) (hu : phaseSymbol U μ u) (A : X →L[ℝ] Z × E n)
    (ha : ∀ p ∈ D, (A p).1 ∈ U ∧ (A p).2 ≠ 0)
    (R : I → ℝ) (hr : ∀ i, 1 ≤ R i) :
    Bounded D L (fun i p => (R i ^ (-μ) : ℝ) • u ((A p).1,R i • (A p).2)) := by
  let d := Module.finrank ℝ Z
  let e : E d ≃L[ℝ] Z := ContinuousLinearEquiv.ofFinrankEq (by simp [E,d])
  let V : TopologicalSpace.Opens (E d) := ⟨e ⁻¹' U,hU.preimage e.continuous⟩
  let T := e.prodCongr (ContinuousLinearEquiv.refl ℝ (E n))
  let B := T.symm.toContinuousLinearMap.comp A
  have hb (p) (hp : p ∈ D) : B p ∈ (V : Set (E d)) ×ˢ {t | t ≠ 0} := by
    change e (e.symm (A p).1) ∈ U ∧ (A p).2 ≠ 0
    rw [e.apply_symm_apply]
    exact ha p hp
  have h : phaseSymbol V μ (u ∘ T) := symbol_pull e hU hu
  let g := fun i (q : E d × E n) => (R i ^ (-μ) : ℝ) • (u ∘ T) (q.1,R i • q.2)
  have hg (i) : ContDiffOn ℝ ∞ (g i) ((V : Set (E d)) ×ˢ univ) :=
    (contDiffOn_const (c := (R i ^ (-μ) : ℝ))).smul (h.1.comp (s := (V : Set (E d)) ×ˢ univ) (f := fun q : E d × E n => (q.1,R i • q.2))
      (by fun_prop) (fun p hp => ⟨hp.1,trivial⟩))
  have eq : (fun i p => (R i ^ (-μ) : ℝ) • u ((A p).1,R i • (A p).2)) =
      fun i => g i ∘ B := by
    ext i p
    change _ = _ • u (e (e.symm (A p).1),R i • (A p).2)
    rw [e.apply_symm_apply]
  rw [eq]
  refine ⟨ho,hs,fun i => (hg i).comp B.contDiff.contDiffOn
    (fun p hp => ⟨(hb p hp).1,trivial⟩),?_⟩
  intro k j _
  obtain ⟨C,hC⟩ := rescaling (U := V) h (B '' L)
    (image_subset_iff.mpr (fun p hp => hb p (hs hp))) (hk.image B.continuous) j
  refine ⟨max 0 C * ‖B‖ ^ j,by positivity,fun i p hp => ?_⟩
  apply (linear_bound B (V.isOpen.prod isOpen_univ) (hg i)
    (p := p) ⟨(hb p (hs hp)).1,trivial⟩ j).trans
  exact mul_le_mul_of_nonneg_right ((hC (R i) (hr i) _ ⟨p,hp,rfl⟩).trans
    (le_max_right _ _)) (by positivity)
end scaled

def domain (P : Patch x w y n m) := {p | valid P p}

lemma domain_open (P : Patch x w y n m) : IsOpen (domain P) :=
  (P.phase₁.1.1.1.preimage (show Continuous (left (w := w) (m := m)) by
    unfold left; fun_prop)).inter (P.phase₂.1.1.1.preimage
      (show Continuous (right (x := x) (n := n)) by unfold right; fun_prop))

lemma local_sub (hk : localized P K) : K ⊆ domain P := fun p h => (hk.2 p h).2.1

lemma phase_smooth (P : Patch x w y n m) : ContDiffOn ℝ ∞ (combined P) (domain P) :=
  fun _ hp => (combined_smooth hp).contDiffWithinAt

section restrict
variable {Z H G : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
lemma restrict_bound {D : Set (ℝ × Z × H)} (ho : IsOpen D)
    {f : ℝ × Z × H → G} (hf : ContDiffOn ℝ ∞ f D)
    {t : ℝ} {z : Z} {h : H} (hp : (t,z,h) ∈ D) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun u => f (t,z,u)) h‖ ≤ ‖iteratedFDeriv ℝ j f (t,z,h)‖ := by
  let e := (ContinuousLinearMap.inr ℝ ℝ (Z × H)).comp (ContinuousLinearMap.inr ℝ Z H)
  let p : ℝ × Z × H := (t,z,0)
  have he : ‖e‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖((0:ℝ),(0:Z),u)‖ ≤ _
    simp [Prod.norm_def]
  have eq (u : H) : p + e u = (t,z,u) := by simp [p,e,Prod.mk_add_mk]
  have ht : ContDiffOn ℝ ∞ (fun q => f (p+q)) ((fun q => p+q) ⁻¹' D) :=
    hf.comp (contDiffOn_const.add contDiffOn_id) (fun _ h => h)
  have b := linear_bound e (ho.preimage (continuous_const.add continuous_id)) ht
    (p := h) (show p + e h ∈ D from (eq h).symm ▸ hp) j
  rw [iteratedFDeriv_comp_add_left,eq] at b
  simp only [Function.comp_def,eq] at b
  exact b.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he))
end restrict

abbrev Idx := ℕ × ℕ
def R (i : Idx) := (2:ℝ)^i.1
def S (i : Idx) := (2:ℝ)^i.2
def rate (i : Idx) := R i + S i
def ratio (i : Idx) := R i / rate i
lemma r1 (i : Idx) : 1 ≤ R i := one_le_pow₀ (by norm_num)
lemma s1 (i : Idx) : 1 ≤ S i := one_le_pow₀ (by norm_num)
lemma rate1 (i : Idx) : 1 ≤ rate i := by unfold rate; linarith [r1 i,s1 i]
lemma ratio_mem (i : Idx) : ratio i ∈ Icc (0:ℝ) 1 := by
  have h := zero_lt_one.trans_le (rate1 i)
  exact ⟨div_nonneg (zero_le_one.trans (r1 i)) h.le,
    (div_le_one h).mpr (le_add_of_nonneg_right (zero_le_one.trans (s1 i)))⟩

variable {f : Idx → Point x w y n m → ℂ}

structure Weight (P : Patch x w y n m) (χ : Point x w y n m → ℂ)
    (f : Idx → Point x w y n m → ℂ) : Prop extends Bounded (domain P) (region χ) f where
  supp : ∀ i, tsupport (f i) ⊆ tsupport χ

lemma slice_support {Z : Type} [TopologicalSpace Z] {g : Z → ℂ}
    {L : Z → Point x w y n m} (hl : Continuous L) (ht : ∀ z, (L z).1 ∈ Icc (0:ℝ) 1)
    (hk : localized P (region χ)) (hg : ∀ z, g z ≠ 0 → L z ∈ tsupport χ) :
    tsupport g ⊆ L ⁻¹' region χ :=
  closure_minimal (fun z h => ⟨hg z h,ht z⟩) (hk.1.isClosed.preimage hl)

lemma slice_smooth {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Z → ℂ}
    {L : Z → Point x w y n m} (hl : ContDiff ℝ ∞ L) (hk : localized P (region χ))
    (hg : tsupport g ⊆ L ⁻¹' region χ) (hu : ContDiffOn ℝ ∞ g (L ⁻¹' domain P)) :
    ContDiff ℝ ∞ g := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z ∈ tsupport g
  · exact hu.contDiffAt (((domain_open P).preimage hl.continuous).mem_nhds
      (local_sub hk (hg h)))
  exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp h)

def integrand (P : Patch x w y n m) (f : Idx → Point x w y n m → ℂ)
    (i : Idx) (q : Base x w × Fiber y n m) :=
  Complex.exp (Complex.I * (rate i : ℂ) * (combined P (ratio i,q) : ℂ)) * f i (ratio i,q)

lemma integrand_reg (hk : localized P (region χ)) (hf : Weight P χ f) (i : Idx) :
    ContDiff ℝ ∞ (integrand P f i) ∧ HasCompactSupport (integrand P f i) := by
  let L := fun q : Base x w × Fiber y n m => (ratio i,q)
  have hl : ContDiff ℝ ∞ L := contDiff_const.prodMk contDiff_id
  have ht : tsupport (integrand P f i) ⊆ L ⁻¹' region χ := by
    apply slice_support hl.continuous (fun _ => ratio_mem i) hk
    intro q h
    apply hf.supp i
    apply subset_closure
    exact right_ne_zero_of_mul h
  refine ⟨slice_smooth hl hk ht ?_,(hk.1.image continuous_snd).of_isClosed_subset
    (isClosed_tsupport _) (fun q h => ⟨L q,ht h,rfl⟩)⟩
  unfold integrand
  apply ContDiffOn.mul
  · apply ContDiffOn.cexp
    apply ContDiffOn.mul contDiffOn_const
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((phase_smooth P).comp hl.contDiffOn (fun _ h => h))
  exact (hf.smooth i).comp hl.contDiffOn (fun _ h => h)

lemma fiberHaar : (volume : Measure (Fiber y n m)).IsAddHaarMeasure := by
  have : (volume : Measure (E n × E m)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (E y)) (volume : Measure (E n × E m))

set_option maxHeartbeats 240000 in
lemma value_decay (hk : localized P (region χ)) (hn : ∀ p ∈ region χ, ¬isMatch P p)
    (hf : Weight P χ f) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, ‖∫ h, integrand P f i (z,h)‖ ≤ C * (rate i ^ M)⁻¹ := by
  obtain ⟨c,hc,hg⟩ := (geometry P _ hk).2 ∅ isOpen_empty
    (fun p h => (hn p h.1 h.2).elim)
  obtain ⟨A,hA⟩ := jets.common (hf.bound M)
  have hph (j : ℕ) := hk.1.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ j (combined P)) (fun p hp =>
      ((combined_smooth (hk.2 p hp).2.1).iteratedFDeriv_right (m := ∞)
        (by simp)).continuousAt.continuousWithinAt)
  choose B hB using hph
  let D := ∑ j ∈ Finset.range (M+2), |B j|
  have : (volume : Measure (Fiber y n m)).IsAddHaarMeasure := fiberHaar (y := y) (n := n) (m := m)
  obtain ⟨C,hC,h⟩ := uniformIBP (volume : Measure (Fiber y n m))
    (hk.1.image (show Continuous (fun p : Point x w y n m => p.2.2) from continuous_snd.snd)) M c (max D A) hc
  refine ⟨C,hC,fun i z => ?_⟩
  let L := fun u : Fiber y n m => (ratio i,z,u)
  have hl : ContDiff ℝ ∞ L := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have ht : tsupport (f i ∘ L) ⊆ L ⁻¹' region χ :=
    slice_support hl.continuous (fun _ => ratio_mem i) hk
      (fun u hu => hf.supp i (subset_closure hu))
  refine h (combined P ∘ L) (f i ∘ L) (L ⁻¹' domain P)
    ((domain_open P).preimage hl.continuous)
    ((phase_smooth P).comp hl.contDiffOn (fun _ h => h))
    (slice_smooth hl hk ht ((hf.smooth i).comp hl.contDiffOn (fun _ h => h)))
    (fun u hu => ⟨L u,ht hu,rfl⟩) ?_ (rate i) (rate1 i)
  intro u hu
  have hp : L u ∈ region χ := ht hu
  have hv := local_sub hk hp
  refine ⟨hv,hg (L u) ⟨hp,notMem_empty _⟩,?_,?_⟩
  · intro j hj
    apply (restrict_bound (t := ratio i) (z := z) (h := u) (domain_open P) (phase_smooth P) hv j).trans
    apply le_max_of_le_left
    exact (hB j (L u) hp).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun k => |B k|) (fun k _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))))
  · intro j hj
    exact (restrict_bound (t := ratio i) (z := z) (h := u) (domain_open P) (hf.smooth i) hv j).trans
      ((hA i (L u) hp j hj).trans (le_max_right _ _))

def shift (P : Patch x w y n m) (v : Base x w) (f : Idx → Point x w y n m → ℂ)
    (i : Idx) (p : Point x w y n m) :=
  (Complex.I * (fderiv ℝ (Complex.ofRealCLM ∘ combined P) p (0,v,0))) * f i p +
    (rate i : ℂ)⁻¹ * fderiv ℝ (f i) p (0,v,0)

lemma Bounded.scale {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {D L : Set X}
    {g : Idx → X → ℂ} (hg : Bounded D L g) (a : Idx → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    Bounded D L (fun i p => a i * g i p) := by
  refine ⟨hg.op,hg.sub,fun i => contDiffOn_const.mul (hg.smooth i),?_⟩
  intro n j hj
  obtain ⟨C,hc,hC⟩ := hg.bound n j hj
  refine ⟨C,hc,fun i p hp => ?_⟩
  change ‖iteratedFDeriv ℝ j (a i • g i) p‖ ≤ C
  rw [iteratedFDeriv_const_smul_apply (((hg.smooth i).contDiffAt
    (hg.op.mem_nhds (hg.sub hp))).of_le (by simp)),norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (hC i p hp)

lemma Weight.shifted (hf : Weight P χ f) (hk : localized P (region χ)) (v : Base x w) :
    Weight P χ (shift P v f) := by
  have hp := Bounded.fixed (I := Idx) (domain_open P) (local_sub hk) hk.1
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (phase_smooth P))
  have h := ((hp.deriv (0,v,0)).scale (fun _ => Complex.I) (by simp)).mul hf.toBounded
  have g := (hf.toBounded.deriv (0,v,0)).scale (fun i => (rate i : ℂ)⁻¹) (by
    intro i
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (rate1 i))]
    exact inv_le_one_of_one_le₀ (rate1 i))
  refine ⟨h.add g,fun i => closure_minimal ?_ (isClosed_tsupport _)⟩
  intro p hp'
  by_contra hn
  have e := notMem_tsupport_iff_eventuallyEq.mp (mt (@hf.supp i p) hn)
  apply hp'
  simp [shift,e.eq_of_nhds,e.fderiv_eq]

open Filter Topology
set_option maxHeartbeats 500000 in
lemma diff_integrand (hk : localized P (region χ)) (hf : Weight P χ f) (i : Idx)
    (z v : Base x w) (h : Fiber y n m) :
    baseD (integrand P f i) (z,h) v =
      (rate i : ℂ) * integrand P (shift P v f) i (z,h) := by
  let p : Point x w y n m := (ratio i,z,h)
  let L := fun u : Base x w => (ratio i,u,h)
  have dl := (hasFDerivAt_const (ratio i) z (𝕜 := ℝ)).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const h z))
  by_cases hp : p ∈ tsupport χ
  · have hd := (domain_open P).mem_nhds (local_sub hk (show p ∈ region χ from ⟨hp,ratio_mem i⟩))
    have da := (((hf.smooth i).contDiffAt hd).differentiableAt (by simp)).hasFDerivAt
    have db := (((Complex.ofRealCLM.contDiff.comp_contDiffOn (phase_smooth P)).contDiffAt hd
      ).differentiableAt (by simp)).hasFDerivAt
    have d := (((db.comp z dl).const_mul (Complex.I * (rate i : ℂ))).cexp.mul (da.comp z dl))
    have hr := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (rate1 i)).ne'
    unfold baseD
    erw [d.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,zero_apply,
      ContinuousLinearMap.id_apply,Function.comp_apply,integrand,shift,id_eq,Complex.ofRealCLM_apply]
    field_simp
    ring
  · have he := notMem_tsupport_iff_eventuallyEq.mp (mt (@hf.supp i p) hp)
    have e : (fun u => integrand P f i (u,h)) =ᶠ[nhds z] fun _ => 0 := by
      filter_upwards [he.comp_tendsto (show Filter.Tendsto L (nhds z) (nhds p) from
        dl.continuousAt)] with u hu
      change f i (ratio i,u,h) = 0 at hu
      simp [integrand,hu]
    have e' := image_eq_zero_of_notMem_tsupport (mt (@(hf.shifted hk v).supp i p) hp)
    unfold baseD
    erw [e.fderiv_eq,fderiv_const_apply]
    change 0 = _ * (_ * shift P v f i p)
    rw [e',mul_zero,mul_zero]

def Poly (A : Idx → ℂ) : Prop :=
  ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖A i‖ ≤ C * rate i ^ k

lemma Poly.mul {A B} (ha : Poly A) (hb : Poly B) : Poly (fun i => A i * B i) := by
  obtain ⟨k,C,hc,hC⟩ := ha
  obtain ⟨l,D,hd,hD⟩ := hb
  refine ⟨k+l,C*D,mul_nonneg hc hd,fun i => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm C D]
  exact mul_le_mul (hC i) (hD i) (norm_nonneg _) ((norm_nonneg _).trans (hC i))

lemma poly_rate : Poly (fun i => (rate i : ℂ)) := by
  refine ⟨1,1,zero_le_one,fun i => ?_⟩
  simp [Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (rate1 i))]

def Represents (P : Patch x w y n m) (χ : Point x w y n m → ℂ) (g : Idx → Base x w → ℂ) :=
  ∃ A f, Poly A ∧ Weight P χ f ∧ ∀ i z, g i z = A i * ∫ h, integrand P f i (z,h)

variable {g : Idx → Base x w → ℂ}

lemma Represents.diff (hg : Represents P χ g) (hk : localized P (region χ)) (v : Base x w) :
    Represents P χ (fun i z => fderiv ℝ (g i) z v) := by
  obtain ⟨A,f,hA,hf,eq⟩ := hg
  refine ⟨_,_,hA.mul poly_rate,hf.shifted hk v,fun i z => ?_⟩
  obtain ⟨hs,ht⟩ := integrand_reg hk hf i
  have d := (integral_baseD (μ := volume) hs ht z).const_mul (A i)
  dsimp only
  rw [funext (eq i),d.fderiv,smul_apply,smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply (section_int (baseD_smooth hs)
    (ht.of_isClosed_subset (isClosed_tsupport _) (support_baseD _)) z)]
  simp_rw [diff_integrand hk hf i z v]
  rw [integral_const_mul,mul_assoc]

lemma Represents.all (hg : Represents P χ g) (hk : localized P (region χ)) (l : List (Base x w)) :
    Represents P χ (fun i => partials l (g i)) := by
  induction l with
  | nil => exact hg
  | cons v l ih => exact ih.diff hk v

lemma Represents.rapid (hg : Represents P χ g) (hk : localized P (region χ))
    (hn : ∀ p ∈ region χ, ¬isMatch P p) (M : ℕ) :
    ∃ C : ℝ, ∀ i z, rate i ^ M * ‖g i z‖ ≤ C := by
  obtain ⟨A,f,⟨k,D,hd,hD⟩,hf,eq⟩ := hg
  obtain ⟨C,hc,hC⟩ := value_decay hk hn hf (M+k)
  refine ⟨D*C,fun i z => ?_⟩
  have hr := zero_lt_one.trans_le (rate1 i)
  rw [eq,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (hD i) (hC i z) (norm_nonneg _)
    (by positivity)) (pow_nonneg hr.le M)).trans
  rw [pow_add]
  exact le_of_eq (by field_simp)

lemma Represents.bounds (hg : Represents P χ g) (hk : localized P (region χ))
    (hn : ∀ p ∈ region χ, ¬isMatch P p) (hs : ∀ i, ContDiff ℝ ∞ (g i)) (j M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, ‖iteratedFDeriv ℝ j (g i) z‖ ≤ C * (rate i ^ M)⁻¹ := by
  obtain ⟨C,hC⟩ := boundedJets (j := j) (fun q : Idx × Base x w =>
      (rate q.1 ^ M : ℝ) • iteratedFDeriv ℝ j (g q.1) q.2) (by
    intro v
    obtain ⟨D,hD⟩ := (hg.all hk (List.ofFn v)).rapid hk hn M
    refine ⟨D,fun q => ?_⟩
    have eq := asPartial isOpen_univ (hs q.1).contDiffOn v (mem_univ q.2)
    dsimp only at eq
    rw [smul_apply,norm_smul,Real.norm_of_nonneg
      (pow_nonneg (zero_le_one.trans (rate1 q.1)) _),eq]
    exact hD q.1 q.2)
  refine ⟨max 0 C,le_max_left _ _,fun i z => ?_⟩
  have H := hC (i,z)
  dsimp only at H
  have hr := zero_lt_one.trans_le (rate1 i)
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hr.le _),mul_comm] at H
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hr _)]
  exact H.trans (le_max_right _ _)

def proj₁ (x w y n m : ℕ) : Point x w y n m →L[ℝ] (E x × E y) × E n :=
  LinearMap.toContinuousLinearMap
    { toFun := left
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def proj₂ (x w y n m : ℕ) : Point x w y n m →L[ℝ] (E y × E w) × E m :=
  LinearMap.toContinuousLinearMap
    { toFun := right
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def amplitude (χ : Point x w y n m → ℂ) (a : (E x × E y) × E n → ℂ)
    (b : (E y × E w) × E m → ℂ) (μ ν : ℝ) (i : Idx) (p : Point x w y n m) :=
  χ p * ((R i ^ (-μ) : ℝ) • a ((left p).1,R i • (left p).2)) *
    ((S i ^ (-ν) : ℝ) • b ((right p).1,S i • (right p).2))

lemma amplitude_weight (ha : phaseSymbol P.U μ a) (hb : phaseSymbol P.V ν b)
    (hc : ContDiff ℝ ∞ χ) (hk : localized P (region χ)) :
    Weight P χ (amplitude χ a b μ ν) := by
  have h₁ := scaled_bound (domain_open P) (local_sub hk) hk.1 P.uOpen ha
    (proj₁ x w y n m) (fun p hp => ⟨(P.sub₁ hp.1).1,(P.phase₁.1.1.2 _ hp.1).1⟩) R r1
  have h₂ := scaled_bound (domain_open P) (local_sub hk) hk.1 P.vOpen hb
    (proj₂ x w y n m) (fun p hp => ⟨(P.sub₂ hp.2).1,(P.phase₂.1.1.2 _ hp.2).1⟩) S s1
  have h₀ := Bounded.fixed (I := Idx) (domain_open P) (local_sub hk) hk.1 hc.contDiffOn
  refine ⟨(h₀.mul h₁).mul h₂,fun i => closure_minimal ?_ (isClosed_tsupport _)⟩
  intro p hp
  apply subset_closure
  intro e
  apply hp
  simp [amplitude,e]

lemma poly_pow (T : Idx → ℝ) (ht : ∀ i, 1 ≤ T i) (hle : ∀ i, T i ≤ rate i) (u : ℝ) :
    Poly (fun i => ((T i ^ u : ℝ) : ℂ)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt u
  refine ⟨k,1,zero_le_one,fun i => ?_⟩
  have h := zero_le_one.trans (ht i)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg h _),one_mul]
  apply (Real.rpow_le_rpow_of_exponent_le (ht i) hk.le).trans
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ h (hle i) _

def factor (x w y n m : ℕ) (μ ν : ℝ) (i : Idx) :=
  phaseFactor (x+y) n * phaseFactor (y+w) m * ((R i ^ n * S i ^ m : ℝ) : ℂ) *
    ((R i ^ μ : ℝ) : ℂ) * ((S i ^ ν : ℝ) : ℂ)

lemma factor_poly (x w y n m : ℕ) (μ ν : ℝ) : Poly (factor x w y n m μ ν) := by
  have hr := poly_pow R r1 (fun i => le_add_of_nonneg_right (zero_le_one.trans (s1 i)))
  have hs := poly_pow S s1 (fun i => le_add_of_nonneg_left (zero_le_one.trans (r1 i)))
  have h₀ (z : ℂ) : Poly (fun _ => z) := ⟨0,‖z‖,norm_nonneg _,by simp⟩
  have h := (((h₀ (phaseFactor (x+y) n * phaseFactor (y+w) m)).mul
    ((hr n).mul (hs m))).mul (hr μ)).mul (hs ν)
  unfold factor
  simpa only [factor,Real.rpow_natCast,Complex.ofReal_mul] using h

lemma shell_rep (ha : phaseSymbol P.U μ a) (hb : phaseSymbol P.V ν b)
    (hc : ContDiff ℝ ∞ χ) (hk : localized P (region χ)) :
    Represents P χ (shell P a b χ) := by
  refine ⟨_,_,factor_poly x w y n m μ ν,amplitude_weight ha hb hc hk,fun i z => ?_⟩
  have cancel (t u : ℝ) (ht : 1 ≤ t) : ((t ^ u : ℝ) : ℂ) * ↑(t ^ (-u)) = 1 := by
    rw [← Complex.ofReal_mul,← Real.rpow_add (zero_lt_one.trans_le ht),add_neg_cancel,
      Real.rpow_zero,Complex.ofReal_one]
  unfold shell
  dsimp only
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with h
  unfold factor integrand amplitude
  simp only [Complex.real_smul,left,right,ratio,rate,R,S]
  have h₁ := cancel (R i) μ (r1 i)
  have h₂ := cancel (S i) ν (s1 i)
  unfold R at h₁
  unfold S at h₂
  conv_lhs => rw [← one_mul (_ * _),← h₁,← one_mul (_ * _),← h₂]
  ring

theorem decay : Expected.decay := by
  intro x w y n m P μ ν a b ha hb χ hc K hk hn
  have hs := shell_smooth ha hb hc hk
  have hd := (shell_rep ha hb hc hk).bounds hk hn hs
  exact ⟨hs,hd,smooth_sum _ hs hd⟩


/-- The phase after the two annular substitutions is the original sum. -/
lemma phase_identity (i : Idx) (z : Base x w) (h : Fiber y n m)
    (hv : valid P (ratio i,z,h)) :
    rate i * combined P (ratio i,z,h) =
      P.φ ((z.1,h.1),R i • h.2.1) + P.ψ ((h.1,z.2),S i • h.2.2) := by
  have hr := zero_lt_one.trans_le (r1 i)
  have hs := zero_lt_one.trans_le (s1 i)
  have e₁ := P.phase₁.1.2.2 _ hv.1 (R i) hr
  have e₂ := P.phase₂.1.2.2 _ hv.2 (S i) hs
  simp only [left,right] at e₁ e₂
  rw [e₁,e₂]
  simp only [combined,left,right,ratio,rate]
  field_simp
  ring

end JointExpansions.AN19.MatchingDecay
