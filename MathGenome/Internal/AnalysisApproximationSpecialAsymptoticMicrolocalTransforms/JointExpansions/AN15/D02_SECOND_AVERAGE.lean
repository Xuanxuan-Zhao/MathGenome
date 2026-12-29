import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D02_SECOND_AVERAGE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.SecondTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.Continuation
import Mathlib.Analysis.ODE.Gronwall
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN15.Averaging.Second
open Set JointExpansions.AN15.ODE Metric
open private unc lip from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.SecondTransform
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma flow {T L : ℝ} {F : ℝ → E → E} (hT : 0 < T)
    (hc : Continuous (Function.uncurry F)) (hb : ∀ t x, ‖F t x‖ ≤ L)
    (hl : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x-y‖) (a : E) :
    ∃ x, SolvesIVP 0 T 0 F a x := by
  let := FiniteDimensional.proper ℝ E
  have hL := (norm_nonneg _).trans (hb 0 a)
  let U : Set (ℝ × E) := Icc 0 T ×ˢ univ
  have hr : RelativeField T U F := by
    refine ⟨⟨univ,isOpen_univ,(inter_univ _).symm⟩, hc.continuousOn, ?_⟩
    intro s x _
    exact ⟨1,1,L,one_pos,one_pos,hL,fun p h => ⟨h.1.2,mem_univ _⟩,
      fun t _ y _ z _ => hl t y z⟩
  obtain ⟨J,x,_,_,_,hx,_,ext⟩ := continuation T U F a hr ⟨⟨le_rfl,hT.le⟩,mem_univ _⟩
  have hJ : T ∈ J := by
    apply ext (Icc 0 T ×ˢ closedBall a (L*T)) (isCompact_Icc.prod (isCompact_closedBall _ _))
      (prod_mono Subset.rfl (subset_univ _))
    intro t ht
    obtain ⟨_,ha,_,hd⟩ := (hx t ht.1 ht.2).1
    refine ⟨ht.1,?_⟩
    rw [mem_closedBall, dist_eq_norm, ← ha]
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun s _ => hb s (x s)) t (right_mem_Icc.mpr ht.1.1)
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.1.2 hL)
  exact ⟨x,(hx T (right_mem_Icc.mpr hT.le) hJ).1⟩

private lemma comparison {T L C ε : ℝ} (hL : 0 < L) (hC : 0 < C) (he : 0 < ε)
    {A : E → E} (hl : ∀ x y, ‖A x - A y‖ ≤ L * ‖x-y‖)
    {a : E} {X z : ℝ → E} (hX : SolvesIVP 0 T 0 (fun _ => A) a X)
    (hz : ∀ t ∈ Icc 0 (T/ε^2), ∃ q, HasDerivWithinAt z q (Icc 0 (T/ε^2)) t ∧
      ‖q - ε^2 • A (z t)‖ ≤ C * ε^3)
    (hi : ‖z 0 - a‖ ≤ C * ε) (t : ℝ) (ht : t ∈ Icc 0 (T/ε^2)) :
    ‖z t - X (ε^2*t)‖ ≤ (C * Real.exp (L*T) + C/L * Real.exp (L*T)) * ε := by
  let I := Icc 0 (T/ε^2)
  let e := fun s => z s - X (ε^2*s)
  have hm : MapsTo (fun s => ε^2*s) I (Icc 0 T) := by
    intro s hs
    exact ⟨mul_nonneg (sq_nonneg _) hs.1, by
      dsimp only; rw [mul_comm]; exact (le_div_iff₀ (pow_pos he 2)).mp hs.2⟩
  have hd : ∀ s ∈ I, ∃ v, HasDerivWithinAt e v I s ∧
      ‖v‖ ≤ ε^2 * L * ‖e s‖ + C * ε^3 := by
    intro s hs
    obtain ⟨q,hq,hr⟩ := hz s hs
    have ds : HasDerivWithinAt (fun r : ℝ => ε^2*r) (ε^2) I s := by
      simpa using ((hasDerivAt_id' s).const_mul (ε^2)).hasDerivWithinAt (s := I)
    have dX := (hX.2.2.2 _ (hm hs)).scomp s ds hm
    refine ⟨_,hq.sub dX,?_⟩
    change ‖q - ε^2 • A (X (ε^2*s))‖ ≤ _
    rw [add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub q (ε^2 • A (z s)) _).trans
      (add_le_add hr ?_)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl _ _) (sq_nonneg _)
  choose! v dv bv using hd
  have hi' : ‖e 0‖ ≤ C * ε := by simpa [e,hX.2.1] using hi
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := e) (f' := v) (a := 0) (b := T/ε^2)
    (fun s hs => (dv s hs).continuousWithinAt)
    (fun s hs => (dv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) hi' (fun s hs => bv s (Ico_subset_Icc_self hs)) t ht
  rw [sub_zero] at hg
  refine (hg.trans (gronwallBound_mono (by positivity) (by positivity)
    (by positivity) ht.2)).trans ?_
  rw [gronwallBound_of_K_ne_0 (by positivity : ε^2*L ≠ 0)]
  dsimp only
  rw [show ε^2 * L * (T / ε^2) = L*T by field_simp]
  calc
    _ ≤ C*ε * Real.exp (L*T) + C*ε^3/(ε^2*L) * Real.exp (L*T) := by
      gcongr
      linarith
    _ = _ := by field_simp

private lemma fastFlow {P B ε T : ℝ} {f g : ℝ → E → E}
    {df dg : ℝ → E → E →L[ℝ] E} (hf : Regular P B f df) (hg : Regular P B g dg)
    (he : 0 < ε) (hT : 0 < T) (a : E) :
    ∃ x, SolvesIVP 0 (T/ε^2) 0 (fun t y => ε • f t y + ε^2 • g t y) a x := by
  apply flow (L := ε*B + ε^2*B) (by positivity)
  · exact (continuous_const.smul (unc hf.1.1)).add (continuous_const.smul (unc hg.1.1))
  · intro t x
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg he.le, Real.norm_of_nonneg (sq_nonneg _)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.1 t x) he.le)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.1 t x) (sq_nonneg _))
  · intro t x y
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub, add_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg he.le, Real.norm_of_nonneg (sq_nonneg _),
      mul_assoc, mul_assoc (ε^2)]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (lip hf.2.2.1 hf.2.2.2.2 t x y) he.le)
      (mul_le_mul_of_nonneg_left (lip hg.2.2.1 hg.2.2.2.2 t x y) (sq_nonneg _))

theorem secondAverage : secondAverageType := by
  intro E _ _ _ P B f g df dg hp hf hg hz
  let := FiniteDimensional.proper ℝ E
  obtain ⟨hu,_,⟨K,d,hH⟩,C,hC,η,hη,htr⟩ := transform hp hf hg hz
  refine ⟨hu,?_⟩
  intro A T hT
  let L := K + 1
  have hK := (norm_nonneg _).trans (hH.2.2.2.1 0 0)
  have hL : 0 < L := by unfold L; linarith
  have hKL : K ≤ L := by unfold L; linarith
  have hA := properties hp hH.1
  have hd := Averaging.lift hp isOpen_univ hH.1 hH.2.1 hH.2.2.1
  have hb : ∀ x, ‖A x‖ ≤ L := fun x =>
    (hA.2.2.2.2.1 x (mem_univ _) K (fun t _ => hH.2.2.2.1 t x)).1.trans hKL
  have hl : ∀ x y, ‖A x - A y‖ ≤ L * ‖x-y‖ := by
    intro x y
    apply (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := mean P d) (fun z h => (hd.2.2.1 z h).hasFDerivWithinAt) _ (mem_univ y) (mem_univ x)
    intro z h
    exact (hd.2.1.2.2.2.2.1 z h K (fun t _ => hH.2.2.2.2 t z)).1.trans hKL
  constructor
  · intro a
    exact flow (F := fun _ => A) hT ((continuousOn_univ.mp hA.1).comp continuous_snd) (fun _ => hb) (fun _ => hl) a
  refine ⟨C + (C * Real.exp (L*T) + C/L * Real.exp (L*T)), by positivity, η,hη,?_⟩
  intro ε he hη' F a
  refine ⟨fastFlow hf.1 hg.1 he hT a,?_⟩
  intro x X hx hX t ht
  obtain ⟨Y,Z,_,_,hm,hdz⟩ := htr ε he hη'
  let z := fun s => Z (s,Y (s,x s))
  have hr : ∀ s ∈ Icc 0 (T/ε^2), ∃ q, HasDerivWithinAt z q (Icc 0 (T/ε^2)) s ∧
      ‖q - ε^2 • A (z s)‖ ≤ C * ε^3 := by
    intro s hs
    obtain ⟨_,q,_,hq,_,hbq⟩ := hdz x _ s (hx.2.2.2 s hs)
    exact ⟨q,hq,hbq⟩
  have hi : ‖z 0 - a‖ ≤ C * ε := by
    rw [← hx.2.1]
    exact hm _ _
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z t) _).trans
    (add_le_add ?_ (comparison hL hC he hl hX hr hi t ht))
  rw [norm_sub_rev]
  exact hm _ _

end JointExpansions.AN15.Averaging.Second
