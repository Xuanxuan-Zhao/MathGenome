import Mathlib.Analysis.Calculus.Deriv.Pow
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_02
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

open Specs.FourVolumes.EQ02.D03_02 Set Filter Real
open scoped Topology Matrix
noncomputable section
namespace FourVolumes.EQ02.D03_02

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I : Set ℝ} {s t : ℝ}

omit [FiniteDimensional ℝ E] in
private lemma conserved {g : ℝ → E} (hI : SolutionInterval I)
    (hg : ∀ u ∈ I, HasDerivWithinAt g 0 I u) (hs : s ∈ I) (ht : t ∈ I) : g t = g s := by
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : E)) (C := 0) hg (by simp)
    (convex_iff_ordConnected.mpr hI.1) hs ht
  simpa [sub_eq_zero] using b

private lemma globalSol {f : ℝ → E → E} {x : ℝ → E}
    (hc : ContinuousOn (Function.uncurry f) (domain E))
    (hd : ∀ t ≥ 0, HasDerivAt x (f t (x t)) t) :
    MaximalClassicalSolution (domain E) f (Ici 0) x := by
  have cx : ContinuousOn x (Ici 0) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  exact ⟨⟨⟨ordConnected_Ici, 0, by simp, 1, by simp, zero_ne_one⟩,
    fun _ hu => ⟨hu, trivial⟩, cx,
    hc.comp (continuousOn_id.prodMk cx) (fun _ hu => ⟨hu, trivial⟩),
    fun u hu => (hd u hu).hasDerivWithinAt⟩, fun _ _ hy _ u hu => (hy.2.1 u hu).1⟩

private lemma reference {f : ℝ → E → E}
    (hc : ContinuousOn (Function.uncurry f) (domain E)) (hz : ∀ t, f t 0 = 0) :
    StabilityReference (domain E) f 0 := by
  refine ⟨⟨Subset.rfl, fun _ _ => self_mem_nhdsWithin⟩, hc, (globalSol hc (x := 0) ?_).1⟩
  intro u _
  simp [hz]

private lemma full {f : ℝ → E → E} {x y : ℝ → E}
    (hx : MaximalClassicalSolution (domain E) f I x)
    (hy : MaximalClassicalSolution (domain E) f (Ici 0) y)
    (he : EqOn x y I) : I = Ici 0 := by
  have sub : I ⊆ Ici 0 := fun u hu => (hx.1.2.1 u hu).1
  exact Subset.antisymm sub (hx.2 _ _ hy.1 ⟨sub, he.symm⟩)

private lemma sc : ContinuousOn (Function.uncurry scalar) (domain ℝ) := by
  apply continuous_snd.neg.continuousOn.div (continuous_const.add continuous_fst).continuousOn
  exact fun p hp => (add_pos_of_pos_of_nonneg zero_lt_one hp.1).ne'

private lemma scalarSol (s a : ℝ) :
    MaximalClassicalSolution (domain ℝ) scalar (Ici 0) (decay s a) := by
  apply globalSol sc
  intro u hu
  have hn : 1 + u ≠ 0 := by positivity
  apply ((hasDerivAt_const u ((1+s)*a)).div ((hasDerivAt_id' u).const_add 1) hn).congr_deriv
  simp only [scalar, decay]
  field_simp
  ring

private lemma start (hs : 0 ≤ s) (a : ℝ) : decay s a s = a := by
  unfold decay
  field_simp

private lemma scalarEq {x : ℝ → ℝ} (hx : ClassicalSolution (domain ℝ) scalar I x)
    (hs : s ∈ I) : EqOn x (decay s (x s)) I := by
  have h : ∀ u ∈ I, HasDerivWithinAt (fun v => (1+v)*x v) 0 I u := by
    intro u hu
    have hu0 : 0 ≤ u := (hx.2.1 u hu).1
    apply (((hasDerivAt_id' u).const_add 1).hasDerivWithinAt.mul (hx.2.2.2.2 u hu)).congr_deriv
    simp only [scalar]
    field_simp
    ring
  intro u hu
  have hu0 : 0 ≤ u := (hx.2.1 u hu).1
  exact (eq_div_iff (by positivity : 1+u ≠ 0)).2
    ((mul_comm _ _).trans (conserved hx.1 h hs hu))

theorem scalarExample : Specs.FourVolumes.EQ02.D03_02.scalarExample := by
  refine ⟨reference sc (by simp [scalar]), fun s hs a => ⟨scalarSol s a, start hs a, ?_⟩, ?_, ?_, ?_⟩
  · rintro I x ⟨hx, hi, rfl⟩
    exact scalarEq hx hi
  · intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro s hs I x hx hi ha
    have eq := scalarEq hx.1 hi
    have hI := full hx (scalarSol _ _) eq
    subst I
    refine ⟨Ici_subset_Ici.mpr hs, ?_⟩
    intro t ht
    have ht0 := hs.trans ht
    rw [eq (show t ∈ Ici (0 : ℝ) from ht0), decay, norm_div, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1+s), Real.norm_of_nonneg (by positivity : 0 ≤ 1+t)]
    exact lt_of_le_of_lt ((div_le_iff₀ (by positivity)).2 (by
      rw [mul_comm ‖x s‖]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) ha
  · intro I x hx
    obtain ⟨s, hs⟩ := hx.1.1.2.nonempty
    have eq := scalarEq hx.1 hs
    have hI := full hx (scalarSol _ _) eq
    subst I
    exact ⟨rfl, ((tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).const_div_atTop
      ((1+s)*x s)).congr' (eventuallyEq_of_mem (eventually_ge_atTop 0) eq.symm)⟩
  · rintro ⟨r, hr, h⟩
    obtain ⟨T, hT, b⟩ := h (r/4) (by positivity)
    have c := (b T hT _ _ (scalarSol T (r/2)) hT (by
      rw [start hT, Real.norm_of_nonneg (by positivity : 0 ≤ r/2)]
      linarith)).2 (T+T) le_rfl
    rw [decay, Real.norm_of_nonneg (by positivity)] at c
    have := (div_lt_iff₀ (by positivity)).1 c
    linarith

private def N : V →L[ℝ] V :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ))

private lemma action (t : ℝ) (v : V) : triangular t v = (-2 : ℝ) • v + t • N v := by
  ext i
  fin_cases i <;> simp [triangular, A, dotProduct, Fin.sum_univ_two, N]

private lemma formula (s : ℝ) (v : V) (t : ℝ) :
    transfer s v t = exp (-2*(t-s)) • (v + ((t^2-s^2)/2) • N v) := by
  ext i
  fin_cases i <;> simp [transfer, U, dotProduct, Fin.sum_univ_two, N]
  ring

private lemma nil (v : V) : N (N v) = 0 := by
  simp [N]

private lemma tc : ContinuousOn (Function.uncurry triangular) (domain V) := by
  change ContinuousOn (fun p : ℝ × V => triangular p.1 p.2) _
  simp only [action]
  apply Continuous.continuousOn
  have h : Continuous (fun p : ℝ × V => p.2) := continuous_snd
  have k : Continuous (fun p : ℝ × V => p.1) := continuous_fst
  exact ((continuous_const (y := (-2 : ℝ))).smul h).add (k.smul (N.continuous.comp h))

private lemma dq (s t : ℝ) :
    HasDerivAt (fun u : ℝ => (u^2-s^2)/2) t t := by
  apply ((((hasDerivAt_id' t).pow 2).sub_const (s^2)).div_const 2).congr_deriv
  norm_num

private lemma triSol (s : ℝ) (v : V) :
    MaximalClassicalSolution (domain V) triangular (Ici 0) (transfer s v) := by
  apply globalSol tc
  intro u _
  rw [show transfer s v = _ from funext (formula s v)]
  have de := (((hasDerivAt_id' u).sub_const s).const_mul (-2)).exp
  apply (de.smul (((dq s u).smul_const (N v)).const_add v)).congr_deriv
  simp only [action, map_smul, map_add, nil, smul_zero, add_zero]
  module

private lemma triStart (s : ℝ) (v : V) : transfer s v s = v := by simp [formula]

private lemma triEq {x : ℝ → V} (hx : ClassicalSolution (domain V) triangular I x)
    (hs : s ∈ I) : EqOn x (transfer s (x s)) I := by
  let g := fun u => exp (2*(u-s)) • (x u - ((u^2-s^2)/2) • N (x u))
  have h : ∀ u ∈ I, HasDerivWithinAt g 0 I u := by
    intro u hu
    have dx := hx.2.2.2.2 u hu
    have dn := N.hasFDerivAt.comp_hasDerivWithinAt u dx
    have de := (((hasDerivAt_id' u).sub_const s).const_mul 2).exp
    apply (de.hasDerivWithinAt.smul (dx.sub ((dq s u).hasDerivWithinAt.smul dn))).congr_deriv
    simp only [Pi.sub_apply, Function.comp_apply, action, map_smul, map_add, nil, smul_zero,
      add_zero]
    rw [show ((fun w : ℝ => (w^2-s^2)/2) • (N ∘ x)) u = ((u^2-s^2)/2) • N (x u) from rfl]
    module
  intro u hu
  have e : g u = x s := (conserved hx.1 h hs hu).trans (by simp [g])
  rw [formula, ← e]
  unfold g
  simp only [map_smul, map_sub, nil, smul_zero, sub_zero]
  rw [smul_comm ((u^2-s^2)/2) (exp _), ← smul_add, sub_add_cancel, smul_smul,
    ← Real.exp_add, show -2*(u-s)+2*(u-s) = 0 by ring, Real.exp_zero, one_smul]

private lemma bound (hs : 0 ≤ s) (ht : s ≤ t) :
    1 + (t^2-s^2)/2 ≤ (s+3)*exp (t-s) := by
  have e := Real.add_one_le_exp (t-s)
  have h := Real.add_one_le_exp ((t-s)/2)
  have sqh := pow_le_pow_left₀ (by linarith) h 2
  rw [sq (exp _), ← Real.exp_add, add_halves] at sqh
  nlinarith [mul_le_mul_of_nonneg_left e hs]

private lemma rate (hs : 0 ≤ s) (ht : s ≤ t) (v : V) :
    ‖transfer s v t‖ ≤ (s+3) * exp (-1*(t-s)) * ‖v‖ := by
  have hn : ‖N v‖ ≤ ‖v‖ := by
    simpa [N, norm_smul, EuclideanSpace.single, PiLp.norm_single] using
      (PiLp.norm_apply_le v 1)
  have hq : 0 ≤ (t^2-s^2)/2 := by nlinarith
  rw [formula, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ exp (-2*(t-s)) * ((1+(t^2-s^2)/2)*‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_of_nonneg hq, add_mul, one_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hn hq) _
    _ ≤ exp (-2*(t-s)) * ((s+3)*exp (t-s)*‖v‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bound hs ht) (norm_nonneg _))
        (exp_pos _).le
    _ = _ := by
      rw [show -1*(t-s) = -2*(t-s)+(t-s) by ring, Real.exp_add]
      ring

private lemma unstable : ¬ UniformlyStable (domain V) triangular := by
  intro h
  obtain ⟨δ, hd, b⟩ := h 1 zero_lt_one
  let s := exp 2 / (δ/2)
  have hs : 0 ≤ s := by unfold s; positivity
  let v : V := EuclideanSpace.single 1 (δ/2)
  have hv : ‖v‖ < δ := by
    simp only [v, EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg
      (by positivity : 0 ≤ δ/2)]
    linarith
  have c := (b s hs _ _ (triSol s v) hs (by rwa [triStart])).2 (s+1) (by linarith)
  have d := (PiLp.norm_apply_le (transfer s v (s+1)) 0).trans_lt c
  rw [Real.norm_eq_abs] at d
  have e : transfer s v (s+1) 0 = exp (-2) * ((s+1/2)*(δ/2)) := by
    rw [formula, show s+1-s = 1 by ring]
    simp [N, v]
    ring_nf
    simp
  rw [e] at d
  have k := (le_abs_self _).trans_lt d
  rw [Real.exp_neg, inv_mul_lt_iff₀ (exp_pos _), mul_one] at k
  have he : s*(δ/2) = exp 2 := div_mul_cancel₀ _ (by positivity)
  linarith

theorem triangularExample : Specs.FourVolumes.EQ02.D03_02.triangularExample := by
  refine ⟨reference tc (by simp [action]), ?_, ?_, unstable⟩
  · intro s hs v
    refine ⟨triSol s v, triStart s v, ?_⟩
    rintro I x ⟨hx, hi, rfl⟩
    exact triEq hx hi
  · intro s hs
    refine ⟨s+3, by positivity, ?_⟩
    intro r _ I x hx hi _
    have eq := triEq hx.1 hi
    have hI := full hx (triSol _ _) eq
    subst I
    refine ⟨Ici_subset_Ici.mpr hs, ?_⟩
    intro t ht
    rw [eq (show t ∈ Ici (0 : ℝ) from hs.trans ht)]
    exact rate hs ht (x s)

end FourVolumes.EQ02.D03_02
