import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_UNIFORM_REAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_STATIONARY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.CubicExpansion

open Set MeasureTheory Filter Topology
open scoped ContDiff
open Specs.JointExpansions.AN15 (realCubicPhase airyPair cubicLeading uniformRealSpec)
open Specs.JointExpansions.AN15.Division
noncomputable section
namespace JointExpansions.AN15
namespace RealFold
open Stationary
abbrev V := Space 1

def e : V ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]

abbrev P := e.toContinuousLinearEquiv.toContinuousLinearMap
def phase (z : ℝ) (x : V) := realCubicPhase z (e x)

lemma grad (z : ℝ) (x : V) :
    HasFDerivAt (phase z) ((e x ^ 2 - z) • P) x := by
  have h : HasDerivAt (realCubicPhase z) (e x ^ 2 - z) (e x) := by
    unfold realCubicPhase
    convert (((hasDerivAt_id' (e x)).pow 3).div_const 3).sub
      ((hasDerivAt_id' (e x)).const_mul z) using 1
    · rfl
    · norm_num
  exact h.comp_hasFDerivAt x P.hasFDerivAt

lemma crit (z : ℝ) (x : V) : fderiv ℝ (phase z) x = 0 ↔ e x ^ 2 = z := by
  rw [(grad z x).fderiv, smul_eq_zero, sub_eq_zero]
  have h : P ≠ 0 := by
    intro he
    have he' : e (e.symm 1) = 0 := DFunLike.congr_fun he (e.symm 1)
    simp at he'
  simp [h]

lemma transGrad (z : ℝ) (x y : V) :
    fderiv ℝ (fun w => phase z (x+w)) y = (e (x+y)^2-z) • P := by
  simpa [Function.comp_def] using ((grad z (x+y)).comp y ((hasFDerivAt_id y).const_add x)).fderiv

lemma second (z : ℝ) (x u v : V) :
    hess (fun w => phase z (x+w)) 0 u v = 2 * e x * e u * e v := by
  unfold hess
  rw [funext (transGrad z x)]
  have h : HasFDerivAt (fun y => e (x+y)) P (0 : V) := by
    simp_rw [map_add]
    exact P.hasFDerivAt.const_add _
  rw [((((h.pow 2).sub_const z).smul_const P)).fderiv]
  simp [P, smul_eq_mul]

lemma regular (z : ℝ) (x : V) (hx : e x ^ 2 = z) (hz : z ≠ 0) :
    RegularCenter (fun y => phase z (x+y)) := by
  refine ⟨by rw [transGrad]; simp [hx], fun u v => by rw [second, second]; ring, ?_⟩
  let H := hess (fun w => phase z (x+w)) 0
  have hi : Function.Injective H.toLinearMap := by
    intro u v huv
    have hh : H u (e.symm 1) = H v (e.symm 1) := DFunLike.congr_fun huv _
    simp [H, second] at hh
    exact hh.resolve_right (by intro he; subst x; simp at hx; exact hz hx.symm)
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq H.toLinearMap hi
    (InnerProductSpace.toDual ℝ V).toLinearEquiv.finrank_eq).toContinuousLinearEquiv, rfl⟩

lemma matrix (z : ℝ) (x : V) :
    HessMatrix (phase z) x = fun _ _ => 2 * e x := by
  let H := HessMatrix (phase z) x
  have hh := hess_inner (phase z) x (e.symm 1) (e.symm 1)
  rw [← e.inner_map_map, second, e.apply_symm_apply] at hh
  have he : e (H.toEuclideanLin (e.symm 1)) = H 0 0 := by
    change (∑ j : Fin 1, H 0 j * (e.symm 1) j) = _
    rw [Fin.sum_univ_one]
    change H 0 0 * e (e.symm 1) = _
    simp
  change inner ℝ (e (H.toEuclideanLin (e.symm 1))) 1 = _ at hh
  rw [he] at hh
  ext i j
  fin_cases i; fin_cases j
  simpa [H] using hh

open CubicTail
open Expansion (Smooth slice Cut mon amp)
variable {R d r z Z : ℝ} {F : A} {χ : ℝ → ℂ}

def liftAmp (F : A) (z : ℝ) : V → ℂ := slice F z ∘ e

lemma admiss (h : Smooth R d F) (hd : |z| < d) (hz : z ≠ 0) :
    Admissible (phase z) (liftAmp F z) := by
  have hs : ContDiff ℝ ∞ (slice F z) := contDiff_iff_contDiffAt.mpr fun t =>
    (h.sm z t hd).comp (f := fun t : ℝ => (z,t)) t (contDiffAt_const.prodMk contDiffAt_id)
  have hc : HasCompactSupport (slice F z) := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Icc (-R) R)
    intro t ht
    by_contra hn
    exact ht (h.off z t (lt_of_not_ge (mt abs_le.mp hn)))
  refine ⟨hs.comp P.contDiff, hc.comp_homeomorph e.toHomeomorph, ?_, ?_⟩
  · intro x _
    apply Eventually.of_forall
    intro y
    exact (((P.contDiff.pow 3).div_const 3).sub (contDiff_const.mul P.contDiff)).contDiffAt
  · exact fun x hx => regular z x ((crit z x).mp hx.2) hz

lemma osc_eq (F : A) (z L : ℝ) :
    Stationary.osc (phase z) (liftAmp F z) L = Expansion.osc F z L :=
  e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun t => E z L t * slice F z t)

lemma negative (h : Smooth R d F) (hd : |z| < d) (hz : z < 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ‖Expansion.osc F z L‖ ≤ C * L ^ (-(1 : ℝ)/2 - ↑(n+1 : ℕ)) := by
  obtain ⟨⟨S,p,hs,_⟩,he⟩ := stationary _ _ (admiss h hd hz.ne)
  obtain ⟨C,hC,_,hb⟩ := he S p hs (n+1) (by omega)
  have hem : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hm : x ∈ critical (phase z) (liftAmp F z) := hs ▸ (show x ∈ (S : Set V) from hx)
    exact hz.not_ge ((crit z x).mp hm.2 ▸ sq_nonneg (e x))
  subst S
  exact ⟨C,hC,fun L hL => by simpa [osc_eq] using hb L hL⟩

lemma positive (h : Smooth R d F) (hd : |z| < d) (hz : 0 < z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ‖Expansion.osc F z L -
        (cubicLeading z L (Real.sqrt z) (slice F z (Real.sqrt z)) +
         cubicLeading z L (-Real.sqrt z) (slice F z (-Real.sqrt z)))‖ ≤
        C * L ^ (-(1 : ℝ)/2 - 1) := by
  classical
  obtain ⟨⟨S,p,hs,_⟩,he⟩ := stationary _ _ (admiss h hd hz.ne')
  obtain ⟨C,hC,hp,hb⟩ := he S p hs 1 le_rfl
  refine ⟨C,hC,fun L hL => ?_⟩
  let g := fun x : V => cubicLeading z L (e x) (liftAmp F z x)
  have heq : (∑ j ∈ S.attach, mainTerm (phase z) (liftAmp F z) 1 L j (p j j.property)) =
      ∑ x ∈ S, g x := by
    rw [← Finset.sum_attach S g]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [mainTerm]
    rw [Matrix.det_fin_one, matrix]
    simp [quadraticOpIterate, hp j, g, cubicLeading, phase, realCubicPhase]
  let u := e.symm (Real.sqrt z)
  let v := e.symm (-Real.sqrt z)
  have huv : u ≠ v := by
    have := Real.sqrt_pos.mpr hz
    intro h
    have hh : Real.sqrt z = -Real.sqrt z := e.symm.injective h
    linarith
  have mem (x : V) : x ∈ ({u,v} : Finset V) ↔ fderiv ℝ (phase z) x = 0 := by
    rw [crit, ← Real.sq_sqrt hz.le, sq_eq_sq_iff_eq_or_eq_neg]
    simp [u,v, ← e.eq_symm_apply]
  have hsum : ∑ x ∈ S, g x = g u + g v := by
    rw [← Finset.sum_pair huv]
    apply Finset.sum_subset
    · intro x hx
      apply (mem x).mpr
      rw [← Finset.mem_coe, hs] at hx
      exact hx.2
    intro x hx hn
    have ht : x ∉ tsupport (liftAmp F z) := by
      intro ht
      apply hn
      rw [← Finset.mem_coe, hs]
      exact ⟨ht,(mem x).mp hx⟩
    simp [g, image_eq_zero_of_notMem_tsupport ht, cubicLeading]
  have hh := hb L hL
  rw [osc_eq,heq,hsum] at hh
  simpa [g,u,v,liftAmp] using hh

lemma pair (h : Cut χ r R) (hr : Z < r^2) (hz : |z| ≤ Z) (hzp : 0 < z)
    (a b : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ‖airyPair a b z L -
        (cubicLeading z L (Real.sqrt z) (a + b * Real.sqrt z) +
         cubicLeading z L (-Real.sqrt z) (a + b * ↑(-Real.sqrt z)))‖ ≤
        C * L ^ (-(1 : ℝ)/2 - 1) := by
  obtain ⟨δ,hδ,hδr⟩ := exists_between hr
  let f := fun p : ℂ × ℂ => a + b * p.1
  have hf : AnalyticOnNhd ℂ f (domain R δ) :=
    fun p _ => analyticAt_const.add (analyticAt_const.mul analyticAt_fst)
  have hf' : divides R δ f (fun _ => a) (fun _ => b) (fun _ => 0) :=
    ⟨fun _ _ => analyticAt_const, fun _ _ => analyticAt_const, fun _ _ => analyticAt_const,
      by intros; simp [f]⟩
  obtain ⟨D,hD,hb⟩ := Expansion.stepBound (b := fun _ => 0) h hδ hδr hf'
    (by intro; simp) (fun _ _ => analyticAt_const) 1
  obtain ⟨C,hC,hc⟩ := positive (Expansion.ampSm h.sm h.supp hf) (hz.trans_lt hδ) hzp
  have ht : Real.sqrt z ≤ r := Real.sqrt_le_iff.mpr ⟨h.pos.le, (le_abs_self z).trans (hz.trans hr.le)⟩
  have hp := h.one (Real.sqrt z) (by simpa [abs_of_nonneg (Real.sqrt_nonneg z)] using ht)
  have hn := h.one (-Real.sqrt z) (by simpa [abs_of_nonneg (Real.sqrt_nonneg z)] using ht)
  refine ⟨D+C,add_nonneg hD hC,fun L hL => ?_⟩
  have hl : 0 < L := by linarith
  have err : ‖airyPair a b z L - Expansion.osc (amp χ f) z L‖ ≤ D * L ^ (-(1 : ℝ)/2 - 1) := by
    rw [norm_sub_rev]
    have hi := hb z L hz hL
    have zero : Expansion.osc (amp χ (fun _ => 0)) z L = 0 := by
      simp [Expansion.osc, slice, amp]
    simp only [zero, mul_zero, sub_zero] at hi
    apply hi.trans
    calc
      _ = D * L ^ ((-1/3 : ℝ) - ↑(1+1 : ℕ)) := by
        rw [Real.rpow_sub_natCast hl.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hD
  rw [add_mul]
  rw [← dist_eq_norm_sub]
  apply (dist_triangle _ (Expansion.osc (amp χ f) z L) _).trans
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  apply add_le_add err
  simpa only [slice, amp, f, hp, hn, one_mul] using hc L hL

end RealFold

theorem uniformReal : uniformRealSpec := by
  intro R η r Z a χ hr hR hZ hη hzr ha hc hs hone
  obtain ⟨d,hd,hdη,hdR,f,U,V,G,h0,hf,he⟩ :=
    cubicExpansion R η r Z a χ hr hR hZ hη hzr ha hc hs hone
  refine ⟨d,hd,hdη,hdR,f,U,V,G,h0,hf,he,fun z hz => ⟨?_,?_⟩⟩
  · intro hp
    have div := (hf 0).2.1.1.2.2.2
    rw [h0] at div
    have val (x : ℝ) (hx : x^2 = z) : a (x,z) = U 0 z + V 0 z * x := by
      have ht : |x| < R := by
        have hlt := (le_abs_self z).trans_lt (hz.trans_lt hzr)
        exact abs_lt.mpr (by constructor <;> nlinarith)
      have hv := div x z (by simpa using ht) (by simpa using hz.trans_lt hd)
      have heq : (x:ℂ)^2 = z := by exact_mod_cast hx
      simpa only [heq, sub_self, zero_mul, add_zero] using hv
    rw [val _ (Real.sq_sqrt hp.le), val (-Real.sqrt z) (by rw [neg_sq,Real.sq_sqrt hp.le])]
    exact RealFold.pair ⟨hr,hR,hc,hs,hone⟩ hzr hz hp _ _
  · exact fun hn => RealFold.negative (Expansion.ampSm hc hs ha) (hz.trans_lt hη) hn

end JointExpansions.AN15
