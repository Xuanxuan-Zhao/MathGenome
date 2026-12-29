import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_12
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C06_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.JetReduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
open Set Filter
open scoped Topology

noncomputable section
namespace FourVolumes.EQ02.C06_12
open C06_12Spec
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {T I J : Set ℝ} {U : Set (ℝ × V)} {f : ℝ → V → ℝ}
    {u p a v q b : ℝ → ℝ} {s t : ℝ}

private lemma pair_cont {X : Type} [TopologicalSpace X] {g h : X → ℝ}
    {S : Set X} (hg : ContinuousOn g S) (hh : ContinuousOn h S) :
    ContinuousOn (fun x => pair (g x) (h x)) S := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact hg
  · exact hh

private lemma coord (x y : V) (i : Fin 2) : ‖x i - y i‖ ≤ ‖x - y‖ :=
  PiLp.norm_apply_le (x-y) i

private lemma norm_pair (x y z w : ℝ) :
    ‖pair x y - pair z w‖ ≤ ‖x-z‖ + ‖y-w‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖x-z‖ ^ 2 + ‖y-w‖ ^ 2) ≤ _
  apply Real.sqrt_le_iff.mpr
  exact ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), by
    nlinarith [mul_nonneg (norm_nonneg (x-z)) (norm_nonneg (y-w))]⟩

private def F (f : ℝ → V → ℝ) (r : ℝ) (x : V) := pair (x 1) (f r x)

private lemma field_lip (hf : Regular T U f) : LocalStateLipschitzOnTime T U (F f) := by
  rintro ⟨⟨t,x⟩,d⟩ hx
  obtain ⟨A,hA,B,hB,hT,hU,L,hL,hl⟩ := hf.2.2.2 t x hx
  refine ⟨(hf.2.1.1 hx).1,A,hA,B,hB,univ,Filter.univ_mem,hT,
    fun z hz => hU hz.1,1+L,add_nonneg zero_le_one hL,?_⟩
  intro r hr y hy z hz _ _
  rw [add_mul,one_mul]
  exact (norm_pair _ _ _ _).trans (add_le_add (coord y z 1) (hl r hr y hy z hz))

private lemma jet_deriv (h : Path U I u p a) (ht : t ∈ I) :
    HasDerivWithinAt (fun r => pair (u r) (p r)) (pair (p t) (a t)) I t := by
  have H : HasDerivWithinAt (fun r => ![u r,p r]) ![p t,a t] I t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · exact (h.2.2 t ht).1
    · exact (h.2.2 t ht).2
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  exact (e.toContinuousLinearMap.hasFDerivAt).comp_hasDerivWithinAt t H

private lemma unique (h : SolutionInterval I) : UniqueDiffOn ℝ I := by
  have hc := convex_iff_ordConnected.mpr h.1
  exact uniqueDiffOn_convex hc (hc.nontrivial_iff_nonempty_interior.mp h.2)

theorem path_jet (h : Path U I u p a) (ht : t ∈ I) :
    pair (u t) (p t) = WithLp.toLp 2 (Jet.jet 1 I u t) := by
  ext i
  fin_cases i
  · rfl
  · exact ((h.2.2 t ht).1.derivWithin (unique h.1 t ht)).symm

private lemma curve (h : Path U I u p a) :
    BarrierCurve U I (fun r => pair (u r) (p r)) :=
  ⟨h.1,h.2.1,fun _ hr => (jet_deriv h hr).differentiableWithinAt⟩

private lemma forward (hf : Regular T U f) (hm : IncreasingY U f)
    (hu : Path U I u p a) (hv : Path U J v q b)
    (hi : s ∈ I) (hj : s ∈ J) (hit : t ∈ I) (hjt : t ∈ J)
    (hst : s ≤ t) (h0 : u s ≤ v s) (h1 : p s ≤ q s)
    (hr : ∀ r ∈ Icc s t, a r - f r (pair (u r) (p r)) ≤ b r - f r (pair (v r) (q r))) :
    u t ≤ v t ∧ p t ≤ q t := by
  have hF : BarrierField T U (F f) :=
    ⟨hf.1,hf.2.1,pair_cont (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
      continuous_snd).continuousOn) hf.2.2.1⟩
  have hM : QuasimonotoneField U (F f) := by
    intro r x y hx hy h i he
    fin_cases i
    · exact h 1
    · exact hm r x y hx hy (h 0) he
  have H : ComponentLE (pair (u t) (p t)) (pair (v t) (q t)) := by
    refine C06_06.comparison.2 hF hM (field_lip hf) (curve hu) (curve hv)
      hi hj hit hjt hst ?_ ?_
    · intro i
      fin_cases i
      · exact h0
      · exact h1
    intro r h i
    have ri := hu.1.1.out hi hit h
    have rj := hv.1.1.out hj hjt h
    unfold barrierResidual
    rw [(jet_deriv hu ri).derivWithin (unique hu.1 r ri),
        (jet_deriv hv rj).derivWithin (unique hv.1 r rj)]
    fin_cases i
    · change p r - p r ≤ q r - q r
      simp
    · exact hr r h
  exact ⟨H 0,H 1⟩

private def rev (s r : ℝ) := s-r
private def reflect (x : V) := pair (x 0) (-x 1)
private def back (s : ℝ) (z : ℝ × V) := (rev s z.1, reflect z.2)

private lemma rev_interval (s : ℝ) (h : SolutionInterval I) :
    SolutionInterval (rev s ⁻¹' I) := by
  constructor
  · apply ordConnected_def.mpr
    intro x hx y hy z hz
    exact h.1.out (show rev s y ∈ I from hy) (show rev s x ∈ I from hx)
      (show rev s z ∈ Icc _ _ from ⟨sub_le_sub_left hz.2 _,sub_le_sub_left hz.1 _⟩)
  obtain ⟨x,hx,y,hy,hne⟩ := h.2
  exact ⟨s-x,by simpa [rev] using hx,s-y,by simpa [rev] using hy,by simpa using hne⟩

private lemma rev_cont (s : ℝ) : Continuous (rev s) := continuous_const.sub continuous_id

private lemma reflect_cont : Continuous reflect := by
  apply continuousOn_univ.mp
  exact pair_cont (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousOn
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).neg.continuousOn

private lemma rev_regular (s : ℝ) (hf : Regular T U f) :
    Regular (rev s ⁻¹' T) (back s ⁻¹' U) (fun r x => f (rev s r) (reflect x)) := by
  have hc : Continuous (back s) :=
    ((rev_cont s).comp continuous_fst).prodMk (reflect_cont.comp continuous_snd)
  refine ⟨rev_interval s hf.1,⟨fun z hz => ⟨(hf.2.1.1 hz).1,mem_univ _⟩,?_⟩,
    hf.2.2.1.comp hc.continuousOn (mapsTo_preimage _ _),?_⟩
  · intro z hz
    have H : MapsTo (back s) ((rev s ⁻¹' T) ×ˢ univ) (T ×ˢ univ) :=
      fun _ h => ⟨h.1,mem_univ _⟩
    exact (hc.continuousWithinAt.tendsto_nhdsWithin H) (hf.2.1.2 (back s z) hz)
  intro r x hx
  obtain ⟨A,hA,B,hB,hT,hU,L,hL,hl⟩ := hf.2.2.2 (rev s r) (reflect x) hx
  refine ⟨rev s ⁻¹' A, ((rev_cont s).continuousWithinAt.tendsto_nhdsWithin
    (mapsTo_preimage _ _)) hA, reflect ⁻¹' B, reflect_cont.continuousAt hB,
    preimage_mono hT, fun z hz => hU ⟨hz.1,hz.2⟩, L*2,mul_nonneg hL (by exact zero_le_two),?_⟩
  intro t ht y hy z hz
  rw [mul_assoc,two_mul]
  refine (hl _ ht _ hy _ hz).trans (mul_le_mul_of_nonneg_left
    ((norm_pair _ _ _ _).trans (add_le_add (coord y z 0) ?_)) hL)
  rw [neg_sub_neg, norm_sub_rev]
  exact coord y z 1

private lemma reflect_pair (x y : ℝ) : reflect (pair x (-y)) = pair x y := by
  change pair x (- -y) = _
  rw [neg_neg]

private lemma rev_path (s : ℝ) (h : Path U I u p a) :
    Path (back s ⁻¹' U) (rev s ⁻¹' I) (u ∘ rev s)
      (fun r => -p (rev s r)) (a ∘ rev s) := by
  refine ⟨rev_interval s h.1,?_,?_⟩
  · intro r hr
    change (rev s r, reflect (pair (u (rev s r)) (-p (rev s r)))) ∈ U
    rw [reflect_pair]
    exact h.2.1 _ hr
  intro r hr
  have hd : HasDerivWithinAt (rev s) (-1) (rev s ⁻¹' I) r :=
    (hasDerivWithinAt_id r _).const_sub s
  obtain ⟨H,K⟩ := h.2.2 (rev s r) hr
  constructor
  · simpa using H.comp r hd (mapsTo_preimage _ _)
  · simpa [Function.comp_def] using (K.comp r hd (mapsTo_preimage _ _)).fun_neg

theorem comparison : C06_12Spec.comparison := by
  intro T I J U f u p a v q b s t hf hm hu hv hi hj hit hjt h0 hr
  constructor
  · intro hst h1
    rw [uIcc_of_le hst] at hr
    exact forward hf hm hu hv hi hj hit hjt hst h0 h1 hr
  intro hts h1
  rw [uIcc_of_ge hts] at hr
  have Hm : IncreasingY (back s ⁻¹' U) (fun r x => f (rev s r) (reflect x)) := by
    intro r x y hx hy he hp
    exact hm _ _ _ hx hy he (congrArg Neg.neg hp)
  have H := forward (s := 0) (t := s-t) (rev_regular s hf) Hm (rev_path s hu) (rev_path s hv)
    (by simpa [rev] using hi) (by simpa [rev] using hj)
    (by simpa [rev] using hit) (by simpa [rev] using hjt)
    (sub_nonneg.mpr hts) (by simpa [rev] using h0) (by simpa [rev] using h1)
    (by
      intro r h
      simp only [Function.comp_apply, reflect_pair]
      exact hr (rev s r) ⟨by unfold rev; linarith [h.2],sub_le_self _ h.1⟩)
  simpa [rev] using H

theorem oscillator : C06_12Spec.oscillator := by
  have hI : SolutionInterval univ := ⟨ordConnected_univ,0,mem_univ _,1,mem_univ _,zero_ne_one⟩
  refine ⟨⟨hI,⟨by simp,fun _ _ => univ_mem⟩,
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_snd).neg.continuousOn,
    ?_⟩,?_,⟨hI,fun _ _ => mem_univ _,?_⟩,⟨hI,fun _ _ => mem_univ _,?_⟩,
    by simp,fun _ h => Real.cos_neg_of_pi_div_two_lt_of_lt h.1 h.2,?_⟩
  · intro t x _
    refine ⟨univ,univ_mem,univ,univ_mem,Subset.rfl,subset_univ _,1,zero_le_one,?_⟩
    intro r _ y _ z _
    rw [one_mul,neg_sub_neg,norm_sub_rev]
    exact coord y z 0
  · intro h
    have H : -(0 : ℝ) ≤ -1 :=
      h 0 (pair 0 0) (pair 1 0) (mem_univ _) (mem_univ _) zero_le_one rfl
    linarith
  · intro r _
    exact ⟨(hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt,
      (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt⟩
  · intro r _
    exact ⟨(Real.hasDerivAt_sin r).hasDerivWithinAt,(Real.hasDerivAt_cos r).hasDerivWithinAt⟩
  · intro r h
    rw [← Real.sin_sub_two_pi r]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h.2) (by linarith [h.1])

end FourVolumes.EQ02.C06_12
