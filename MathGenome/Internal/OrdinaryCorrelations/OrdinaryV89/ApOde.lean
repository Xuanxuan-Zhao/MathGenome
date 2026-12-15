import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApOde
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod

open scoped Matrix.Norms.L2Operator
open NormedSpace
open Specs.OrdinaryV89.ApOde hiding normalConvergence continuousFlow matrixIVP
  continuousMatrixIVP companionSystem scalarIVP continuousScalarIVP

namespace OrdinaryV89.ApOde

noncomputable section

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

local instance : NormedAlgebra ℚ (Matrix ι ι 𝕜) :=
  NormedAlgebra.restrictScalars ℚ 𝕜 _

private theorem hasSum_flow (M : Matrix ι ι 𝕜) (t : ℝ) :
    HasSum (term M t) (flow M t) :=
  exp_series_hasSum_exp' ((t : 𝕜) • M)

private theorem realExpSeries (x : ℝ) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * x ^ k) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using exp_series_hasSum_exp' (𝕂 := ℝ) x

private theorem norm_term_le (M : Matrix ι ι 𝕜) (t : ℝ) (k : ℕ) :
    ‖term M t k‖ ≤ (k.factorial : ℝ)⁻¹ * (|t| * ‖M‖) ^ k := by
  rw [term, norm_smul, norm_inv, RCLike.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    simpa only [norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs] using
      (norm_pow_le' ((t : 𝕜) • M) (Nat.succ_pos k))

theorem normalConvergence :
    Specs.OrdinaryV89.ApOde.normalConvergence := by
  intro 𝕜 ι _ _ _
  refine ⟨hasSum_flow, ?_⟩
  intro T R hT hR
  let b (k : ℕ) := (k.factorial : ℝ)⁻¹ * (T * R) ^ k
  have hb : Summable b := (realExpSeries (T * R)).summable
  have hbound (k : ℕ) (p : ℝ × Matrix ι ι 𝕜) (ht : |p.1| ≤ T) (hM : ‖p.2‖ ≤ R) :
      ‖term p.2 p.1 k‖ ≤ b k := by
    refine (norm_term_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul ht hM (norm_nonneg _) hT) k
  refine ⟨b, hb, hbound, ?_⟩
  simpa only [(hasSum_flow _ _).tsum_eq] using
    (tendstoUniformlyOn_tsum_nat (f := fun k (p : ℝ × Matrix ι ι 𝕜) => term p.2 p.1 k)
      (s := {p | |p.1| ≤ T ∧ ‖p.2‖ ≤ R}) hb (fun k p hp => hbound k p hp.1 hp.2))

theorem continuousFlow :
    Specs.OrdinaryV89.ApOde.continuousFlow := by
  intro 𝕜 ι _ _ _
  change Continuous (fun p : ℝ × Matrix ι ι 𝕜 => exp ((p.1 : 𝕜) • p.2))
  apply exp_continuous.comp
  have ht : Continuous (fun p : ℝ × Matrix ι ι 𝕜 => (p.1 : 𝕜)) :=
    RCLike.continuous_ofReal.comp continuous_fst
  exact ht.smul (continuous_snd : Continuous (Prod.snd : ℝ × Matrix ι ι 𝕜 → _))

private theorem norm_flow_le (M : Matrix ι ι 𝕜) (t : ℝ) :
    ‖flow M t‖ ≤ Real.exp (|t| * ‖M‖) := by
  rw [← (hasSum_flow M t).tsum_eq, ← (realExpSeries (|t| * ‖M‖)).tsum_eq]
  have hb := (realExpSeries (|t| * ‖M‖)).summable
  have hs := hb.of_nonneg_of_le (fun k => norm_nonneg _) (norm_term_le M t)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (norm_term_le M t) hb)

private abbrev opEquiv :
    Matrix ι ι 𝕜 ≃⋆ₐ[𝕜] (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) :=
  Matrix.toEuclideanCLM

private abbrev op (M : Matrix ι ι 𝕜) :
    EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι :=
  opEquiv (𝕜 := 𝕜) (ι := ι) M

private theorem op_continuous : Continuous (opEquiv (𝕜 := 𝕜) (ι := ι)) := by
  let e : Matrix ι ι 𝕜 →ₗᵢ[𝕜] (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) :=
    ⟨(opEquiv (𝕜 := 𝕜) (ι := ι)).toAlgEquiv.toLinearEquiv.toLinearMap, fun _ => rfl⟩
  exact e.continuous

private theorem op_flow (M : Matrix ι ι 𝕜) (t : ℝ) :
    op (flow M t) = exp ((t : 𝕜) • op M) := by
  change opEquiv (𝕜 := 𝕜) (ι := ι) (exp ((t : 𝕜) • M)) = _
  rw [map_exp (opEquiv (𝕜 := 𝕜) (ι := ι)) op_continuous, map_smul]

private theorem flow_zero (M : Matrix ι ι 𝕜) : flow M 0 = 1 := by
  simp [flow]

private theorem solution_solves (M : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    Solves M (solution M v) := by
  intro t
  let ev := ContinuousLinearMap.apply 𝕜 (EuclideanSpace 𝕜 ι) v
  have hd := ev.hasFDerivAt.comp_hasDerivAt (t : 𝕜) (hasDerivAt_exp_smul_const' (op M) (t : 𝕜))
  have hcast : HasDerivAt (fun s : ℝ => (s : 𝕜)) (1 : 𝕜) t := by
    simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t)
  have h := hd.scomp t hcast
  simp only [one_smul] at h
  change HasDerivAt (fun s : ℝ => (exp ((s : 𝕜) • op M)) v)
    (op M ((exp ((t : 𝕜) • op M)) v)) t at h
  change HasDerivAt (fun s : ℝ => op (flow M s) v)
    (op M (op (flow M t) v)) t
  simpa only [← op_flow] using h

private theorem solution_zero (M : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    solution M v 0 = v := by
  simp [solution, flow_zero]

private theorem solution_unique (M : Matrix ι ι 𝕜) {u : ℝ → EuclideanSpace 𝕜 ι}
    (hu : Solves M u) : u = solution M (u 0) := by
  let A := (op M).restrictScalars ℝ
  exact ODE_solution_unique_univ
    (v := fun _ => A) (s := fun _ => Set.univ)
    (fun _ => A.lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hu t, Set.mem_univ _⟩)
    (fun t => ⟨solution_solves M (u 0) t, Set.mem_univ _⟩)
    (solution_zero M (u 0)).symm

theorem matrixIVP : Specs.OrdinaryV89.ApOde.matrixIVP := by
  intro 𝕜 ι _ _ _ M v
  constructor
  · intro u
    constructor
    · rintro ⟨hu, h0⟩
      simpa only [h0] using solution_unique M hu
    · rintro rfl
      exact ⟨solution_solves M v, solution_zero M v⟩
  · intro t
    exact ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (flow M t)).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (norm_flow_le M t) (norm_nonneg v))

theorem continuousMatrixIVP :
    Specs.OrdinaryV89.ApOde.continuousMatrixIVP := by
  intro 𝕜 ι _ _ _
  have hf : Continuous (fun p : Matrix ι ι 𝕜 × EuclideanSpace 𝕜 ι × ℝ =>
      flow p.1 p.2.2) :=
    (continuousFlow (𝕜 := 𝕜) (ι := ι)).comp (continuous_snd.snd.prodMk continuous_fst)
  have hp : Continuous (fun p : Matrix ι ι 𝕜 × EuclideanSpace 𝕜 ι × ℝ =>
      (flow p.1 p.2.2, p.2.1)) := hf.prodMk continuous_snd.fst
  have ha := Matrix.continuous_uncurry_toEuclideanCLM (n := ι) (𝕜 := 𝕜)
  change Continuous (fun p : Matrix ι ι 𝕜 × EuclideanSpace 𝕜 ι × ℝ =>
    Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (flow p.1 p.2.2) p.2.1)
  have h := ha.comp hp
  exact h

omit [DecidableEq ι] in
private theorem hasDerivAt_euclidean {u : ℝ → EuclideanSpace 𝕜 ι}
    {v : EuclideanSpace 𝕜 ι} {t : ℝ} :
    HasDerivAt u v t ↔ ∀ i, HasDerivAt (fun x => (u x).ofLp i) (v.ofLp i) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => 𝕜)
  constructor
  · intro h
    have hd : HasDerivAt (fun x => e (u x)) (e v) t :=
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
    exact hasDerivAt_pi.mp hd
  · intro h
    have hd : HasDerivAt (fun x => e (u x)) (e v) t := hasDerivAt_pi.mpr h
    have he : HasDerivAt (fun x => e.symm (e (u x))) (e.symm (e v)) t :=
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
    simpa only [e.symm_apply_apply] using he

private theorem companion_apply_next {n : ℕ} (a : Fin (n + 1) → 𝕜)
    (v : EuclideanSpace 𝕜 (Fin (n + 1))) (i : Fin (n + 1)) (hi : i.val < n) :
    (op (companion a) v).ofLp i = v.ofLp ⟨i.val + 1, by omega⟩ := by
  simp only [op, opEquiv, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_apply_eq_sum]
  let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  rw [Finset.sum_eq_single j]
  · simp [companion, hi, j]
  · intro k _ hkj
    have hk : k.val ≠ i.val + 1 := fun he => hkj (Fin.ext he)
    simp [companion, hi, hk]
  · simp

private theorem companion_apply_last {n : ℕ} (a : Fin (n + 1) → 𝕜)
    (v : EuclideanSpace 𝕜 (Fin (n + 1))) :
    (op (companion a) v).ofLp (Fin.last n) = -∑ j, a j * v.ofLp j := by
  simp only [op, opEquiv, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_apply_eq_sum]
  simp [companion, ← Finset.sum_neg_distrib]

theorem companionSystem : Specs.OrdinaryV89.ApOde.companionSystem := by
  intro 𝕜 _ n a f
  constructor
  · rintro ⟨hd, htop⟩ t
    apply hasDerivAt_euclidean.mpr
    intro i
    by_cases hi : i.val < n
    · rw [companion_apply_next a _ i hi]
      simpa only [jet, WithLp.ofLp_toLp, iteratedDeriv_succ] using (hd i.val hi t).hasDerivAt
    · have he : i = Fin.last n := Fin.ext (by simpa using (show i.val = n by omega))
      subst i
      rw [companion_apply_last]
      exact htop t
  · intro h
    constructor
    · intro j hj t
      exact (hasDerivAt_euclidean.mp (h t) ⟨j, by omega⟩).differentiableAt
    · intro t
      have ht := hasDerivAt_euclidean.mp (h t) (Fin.last n)
      rwa [companion_apply_last] at ht

private theorem jet_of_system {n : ℕ} {a : Fin (n + 1) → 𝕜}
    {u : ℝ → EuclideanSpace 𝕜 (Fin (n + 1))} (hu : Solves (companion a) u) :
    jet n (fun t => (u t).ofLp 0) = u := by
  have hcoord (j : ℕ) (hj : j ≤ n) :
      iteratedDeriv j (fun t => (u t).ofLp 0) = fun t => (u t).ofLp ⟨j, by omega⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iteratedDeriv_succ, ih (by omega)]
      funext t
      let i : Fin (n + 1) := ⟨j, by omega⟩
      have hi : i.val < n := by dsimp [i]; omega
      have hd := hasDerivAt_euclidean.mp (hu t) i
      rw [companion_apply_next a _ i hi] at hd
      exact hd.deriv
  funext t
  apply WithLp.ofLp_injective
  funext j
  exact congrFun (hcoord j.val (by omega)) t

theorem scalarIVP : Specs.OrdinaryV89.ApOde.scalarIVP := by
  intro 𝕜 _ n a v
  have hjet : jet n (scalarSolution a v) = solution (companion a) v :=
    jet_of_system (solution_solves (companion a) v)
  refine ⟨?_, hjet⟩
  intro f
  constructor
  · rintro ⟨hf, h0⟩
    have he := ((matrixIVP (𝕜 := 𝕜) (ι := Fin (n + 1)) (companion a) v).1 _).mp
      ⟨(companionSystem (𝕜 := 𝕜) n a f).mp hf, h0⟩
    funext t
    exact congrArg (fun z : EuclideanSpace 𝕜 (Fin (n + 1)) => z.ofLp 0) (congrFun he t)
  · rintro rfl
    constructor
    · apply (companionSystem (𝕜 := 𝕜) n a _).mpr
      rw [hjet]
      exact solution_solves _ _
    · rw [hjet, solution_zero]

theorem continuousScalarIVP : Specs.OrdinaryV89.ApOde.continuousScalarIVP := by
  intro 𝕜 _ n
  have he (p : (Fin (n + 1) → 𝕜) × EuclideanSpace 𝕜 (Fin (n + 1)) × ℝ) :
      jet n (scalarSolution p.1 p.2.1) p.2.2 = solution (companion p.1) p.2.1 p.2.2 :=
    congrFun (scalarIVP (𝕜 := 𝕜) n p.1 p.2.1).2 p.2.2
  simp only [he]
  have hc : Continuous (companion (𝕜 := 𝕜) (n := n)) := by
    refine continuous_matrix fun i j => ?_
    by_cases hi : i.val < n
    · simpa only [companion, ite_eq_left hi] using
        (continuous_const (y := (if j.val = i.val + 1 then (1 : 𝕜) else 0)))
    · simp only [companion, ite_eq_right hi]
      exact continuous_neg.comp (continuous_apply j)
  have hp : Continuous (fun p : (Fin (n + 1) → 𝕜) × EuclideanSpace 𝕜 (Fin (n + 1)) × ℝ =>
      (companion p.1, p.2)) := (hc.comp continuous_fst).prodMk continuous_snd
  have h := (continuousMatrixIVP (𝕜 := 𝕜) (ι := Fin (n + 1))).comp hp
  exact h

end

end OrdinaryV89.ApOde
