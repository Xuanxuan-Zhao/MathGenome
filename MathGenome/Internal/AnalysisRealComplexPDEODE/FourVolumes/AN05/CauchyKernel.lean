import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CauchyKernel
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
open Complex Real Metric Set
namespace FourVolumes.AN05
variable {n : ℕ}

private def restRadius (r : Polyradius (n+1)) : Polyradius n :=
  ⟨r.val ∘ Fin.succ, fun j => r.property j.succ⟩

private lemma consContinuous (w : ℂ) :
    Continuous (fun y : Cn n => (Fin.cons w y : Cn (n+1))) := by
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using (continuous_const (X := Cn n) (y := w))
  | succ j => simp only [Fin.cons_succ]; exact continuous_apply j

lemma torusIntegrable_of_boundary {g : Cn n → ℂ} {a : Cn n} {r : Polyradius n}
    (hg : ContinuousOn g (distinguishedBoundary a r)) :
    TorusIntegrable g a r.val := by
  have ht : Continuous (torusMap a r.val) :=
    continuous_pi fun j => (continuous_circleMap (a j) (r.val j)).comp (continuous_apply j)
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  refine hg.comp ht.continuousOn ?_
  intro θ _ j
  rw [← dist_eq_norm]
  exact mem_sphere.mp (circleMap_mem_sphere (a j) (r.property j).le (θ j))

lemma orderedCircleIntegral_eq_torus {g : Cn n → ℂ} {a : Cn n} {r : Polyradius n}
    (hg : ContinuousOn g (distinguishedBoundary a r)) :
    orderedCircleIntegral a r.val g = torusIntegral g a r.val := by
  induction n with
  | zero => rw [orderedCircleIntegral, torusIntegral_dim0]
  | succ n ih =>
    rw [orderedCircleIntegral, torusIntegral_succ (torusIntegrable_of_boundary hg)]
    apply circleIntegral.integral_congr (r.property 0).le
    intro w hw
    apply ih (r := restRadius r)
    refine hg.comp (consContinuous w).continuousOn ?_
    intro y hy j
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_zero, ← dist_eq_norm] using mem_sphere.mp hw
    | succ j => simp only [Fin.cons_succ]; exact hy j

lemma continuousOn_cauchyIntegrand {f : Cn n → ℂ} {a z : Cn n} {r : Polyradius n}
    (hf : ContinuousOn f (closedPolydisc a r)) (hz : z ∈ polydisc a r) :
    ContinuousOn (cauchyIntegrand f z) (distinguishedBoundary a r) := by
  refine (hf.mono (fun w hw j => (hw j).le)).div ?_ ?_
  · exact (continuous_finsetProd _ fun j _ =>
      (continuous_apply j).sub continuous_const).continuousOn
  · intro w hw
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact sub_ne_zero.mpr fun e => (hz j).ne (e ▸ hw j)

private lemma firstCircle {f : Cn (n+1) → ℂ} {a z : Cn (n+1)}
    {r : Polyradius (n+1)} {U : Set (Cn (n+1))}
    (hU : closedPolydisc a r ⊆ U) (hf : SeparatelyHolomorphicOn f U)
    (hz : z ∈ polydisc a r) :
    (∮ w in C(a 0, r.val 0), (w - z 0)⁻¹ * f (Fin.cons w (z ∘ Fin.succ))) =
      (2 * π * I : ℂ) * f z := by
  have hd : DifferentiableOn ℂ (fun w => f (Fin.cons w (z ∘ Fin.succ)))
      (closedBall (a 0) (r.val 0)) := by
    intro w hw
    have hm : Fin.cons w (z ∘ Fin.succ) ∈ U := by
      apply hU
      intro j
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero, ← dist_eq_norm] using mem_closedBall.mp hw
      | succ j => simp only [Fin.cons_succ, Function.comp_apply]; exact (hz j.succ).le
    have d := hf.2 _ hm 0
    simp only [Fin.update_cons_zero, Fin.cons_zero] at d
    exact d.differentiableWithinAt
  have h0 : z 0 ∈ ball (a 0) (r.val 0) := by
    rw [mem_ball, dist_eq_norm]
    exact hz 0
  have e : (Fin.cons (z 0) (z ∘ Fin.succ) : Cn (n+1)) = z := Fin.cons_self_tail z
  simpa only [smul_eq_mul, e] using hd.circleIntegral_sub_inv_smul h0

private lemma consKernel (f : Cn (n+1) → ℂ) (z : Cn (n+1)) (w : ℂ) (y : Cn n) :
    cauchyIntegrand f z (Fin.cons w y) =
      (w - z 0)⁻¹ * cauchyIntegrand (fun x => f (Fin.cons w x)) (z ∘ Fin.succ) y := by
  simp only [cauchyIntegrand, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Function.comp_apply, div_eq_mul_inv, mul_inv_rev]
  ring

theorem torusCauchyKernel {a : Cn n} {r : Polyradius n} {U : Set (Cn n)}
    {f : Cn n → ℂ} {z : Cn n} (hU : closedPolydisc a r ⊆ U)
    (hc : ContinuousOn f U) (hf : SeparatelyHolomorphicOn f U) (hz : z ∈ polydisc a r) :
    torusIntegral (cauchyIntegrand f z) a r.val = (2 * π * I : ℂ)^n * f z := by
  induction n with
  | zero =>
    rw [torusIntegral_dim0, Subsingleton.elim a z]
    simp [cauchyIntegrand]
  | succ n ih =>
    rw [torusIntegral_succ (torusIntegrable_of_boundary
      (continuousOn_cauchyIntegrand (hc.mono hU) hz))]
    trans ∮ w in C(a 0, r.val 0),
      (2 * π * I : ℂ)^n * ((w - z 0)⁻¹ * f (Fin.cons w (z ∘ Fin.succ)))
    · apply circleIntegral.integral_congr (r.property 0).le
      intro w hw
      let e : Cn n → Cn (n+1) := fun y => Fin.cons w y
      have hV : closedPolydisc (a ∘ Fin.succ) (restRadius r) ⊆ e ⁻¹' U := by
        intro y hy
        apply hU
        intro j
        cases j using Fin.cases with
        | zero =>
          simp only [e, Fin.cons_zero, ← dist_eq_norm]
          exact (mem_sphere.mp hw).le
        | succ j =>
          simp only [e, Fin.cons_succ]
          exact hy j
      have hs : SeparatelyHolomorphicOn (fun y => f (e y)) (e ⁻¹' U) := by
        refine ⟨hf.1.preimage (consContinuous w), ?_⟩
        intro y hy j
        have d := hf.2 (e y) hy j.succ
        simp only [e, Fin.cons_succ, ← Fin.cons_update] at d
        exact d
      have ht := ih (f := fun y => f (e y)) hV (hc.comp (consContinuous w).continuousOn (mapsTo_preimage e U))
        hs (z := z ∘ Fin.succ) (fun j => hz j.succ)
      simp only [consKernel, torusIntegral_const_mul]
      change (w - z 0)⁻¹ * torusIntegral (cauchyIntegrand (fun y => f (e y))
        (z ∘ Fin.succ)) (a ∘ Fin.succ) (restRadius r).val = _
      rw [ht]
      unfold e
      ring
    · rw [circleIntegral.integral_const_mul, firstCircle hU hf hz, pow_succ, ← mul_assoc]

theorem productCauchyKernel {a : Cn n} {r : Polyradius n} {U : Set (Cn n)}
    {f : Cn n → ℂ} {z : Cn n} (hU : closedPolydisc a r ⊆ U)
    (hc : ContinuousOn f U) (hf : SeparatelyHolomorphicOn f U) (hz : z ∈ polydisc a r) :
    f z = 1 / (2 * π * I : ℂ)^n * orderedCircleIntegral a r.val (cauchyIntegrand f z) ∧
    orderedCircleIntegral a r.val (cauchyIntegrand f z) =
      torusIntegral (cauchyIntegrand f z) a r.val := by
  have eq := orderedCircleIntegral_eq_torus (continuousOn_cauchyIntegrand (hc.mono hU) hz)
  refine ⟨?_, eq⟩
  rw [eq, torusCauchyKernel hU hc hf hz, ← mul_assoc, div_mul_cancel₀, one_mul]
  simp [Real.pi_ne_zero]

end FourVolumes.AN05
