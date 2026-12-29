import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TransportSymbols
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open scoped ContDiff Topology Interval
open Set Filter MeasureTheory
namespace JointExpansions.AN19.Transport
set_option maxHeartbeats 800000

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem smoothAvg (F : X → ℝ → Y) (h : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun x => ∫ r in (0:ℝ)..1, F x r) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing Y with
  | _ =>
    let G := fun x r => fderiv ℝ (fun y => F y r) x
    have hg : ContDiff ℝ ∞ (Function.uncurry G) := by
      apply ContDiff.fderiv (f := fun q : X × ℝ => fun y => F y q.2)
        (m := ∞) _ contDiff_fst (by simp)
      exact h.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hd (x : X) : HasFDerivAt (fun y => ∫ r in (0:ℝ)..1, F y r)
        (∫ r in (0:ℝ)..1, G x r) x := by
      obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod (show IsCompact (uIcc (0:ℝ) 1) from isCompact_uIcc)).exists_bound_of_continuousOn
        hg.continuous.continuousOn
      have hc (y : X) : Continuous (F y) :=
        h.continuous.comp (continuous_const.prodMk continuous_id)
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F := F) (F' := G)
        (bound := fun _ => C) (Metric.closedBall_mem_nhds x zero_lt_one)
        (Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
        ((hc x).intervalIntegrable _ _)
      · have : Continuous (G x) := hg.continuous.comp (continuous_const.prodMk continuous_id)
        exact this.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        exact fun y hy => hC (y,r) ⟨hy, uIoc_subset_uIcc hr⟩
      · exact intervalIntegrable_const
      · exact Eventually.of_forall fun r y _ =>
          ((h.differentiable (by simp)).comp (differentiable_id.prodMk
            (differentiable_const r)) y).hasFDerivAt
    have diff := fun x => (hd x).differentiableAt
    first
    | exact contDiff_zero.mpr (Differentiable.continuous diff)
    | rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨diff, by simp, ?_⟩
      rw [show fderiv ℝ (fun x => ∫ r in (0:ℝ)..1, F x r) =
        fun x => ∫ r in (0:ℝ)..1, G x r from funext fun x => (hd x).fderiv]
      rename_i ih _ _ _
      exact ih G hg
end

variable {d : ℕ} {p : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {a : Phase d → ℂ} {b : ℝ → Phase d → ℂ}

private theorem slice {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Phase d → Y} (h : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ ∞ (f t) := h.comp (contDiff_const.prodMk contDiff_id)

private theorem normCont {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : ℝ → Phase d → Y) (h : ContDiff ℝ ∞ (Function.uncurry f)) (k : ℕ) :
    Continuous (fun q : ℝ × Phase d => ‖iteratedFDeriv ℝ k (f q.1) q.2‖) := by
  induction k generalizing Y with
  | zero => simp only [norm_iteratedFDeriv_zero]; exact h.continuous.norm
  | succ k ih =>
    simp only [← norm_iteratedFDeriv_fderiv]
    apply ih (fun t => fderiv ℝ (f t))
    apply ContDiff.fderiv (f := fun q : ℝ × Phase d => f q.1)
      (m := ∞) _ contDiff_snd (by simp)
    exact h.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)

private theorem slab (hc : HasCompactSupport p) (h : ContDiff ℝ ∞ (Function.uncurry b))
    (ha : IsSemiSymbol (fun _ => a)) (he : ∀ t z, z ∉ tsupport p → b t z = a z) :
    boundedOnSlabs b := by
  refine ⟨h, fun T k => ?_⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -T) (b := T) |>.prod (show IsCompact (tsupport p) from hc)).exists_bound_of_continuousOn
    (normCont b h k).continuousOn
  obtain ⟨D,hD⟩ := ha.2 k
  refine ⟨max C D, fun t ht z => ?_⟩
  by_cases hz : z ∈ tsupport p
  · apply le_max_of_le_left
    exact (le_abs_self _).trans (hC (t,z) ⟨abs_le.mp ht,hz⟩)
  have eq : b t =ᶠ[𝓝 z] a := by
    filter_upwards [(isClosed_tsupport p).isOpen_compl.mem_nhds hz] with w hw
    exact he t w hw
  rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
  exact le_max_of_le_right (hD ⟨1,by simp⟩ z)

private theorem zeroSym : IsSemiSymbol (d := d) (fun _ _ => 0) := by
  refine ⟨fun _ => contDiff_const, fun k => ⟨0,fun _ z => ?_⟩⟩
  cases k with
  | zero => simp
  | succ k => simp

private def dt (f : ℝ → Phase d → ℂ) (t : ℝ) (z : Phase d) :=
  fderiv ℝ (Function.uncurry f) (t,z) (1,0)

private lemma smoothDt (h : ContDiff ℝ ∞ (Function.uncurry b)) :
    ContDiff ℝ ∞ (Function.uncurry (dt b)) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma timeDer (h : ContDiff ℝ ∞ (Function.uncurry b)) (t : ℝ) (z : Phase d) :
    HasDerivAt (fun s => b s z) (dt b t z) t :=
  ((h.differentiable (by simp) (t,z)).hasFDerivAt.comp_hasDerivAt (l := Function.uncurry b) (f := fun s => (s,z)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z)))

private lemma timeZero (h : ContDiff ℝ ∞ (Function.uncurry b))
    (he : ∀ t z, z ∉ tsupport p → b t z = a z) (t : ℝ) (z : Phase d)
    (hz : z ∉ tsupport p) : dt b t z = 0 := by
  apply (timeDer h t z).unique
  simp_rw [he _ z hz]
  exact hasDerivAt_const _ _

private lemma divide (h : ContDiff ℝ ∞ (Function.uncurry b))
    (he : ∀ t z, z ∉ tsupport p → b t z = a z) :
    ∃ g : ℝ → Phase d → ℂ, ContDiff ℝ ∞ (Function.uncurry g) ∧
      (∀ t z, z ∉ tsupport p → g t z = 0) ∧ (∀ z, g 0 z = dt b 0 z) ∧
      ∀ s z, b s z - b 0 z = s • g s z := by
  refine ⟨fun s z => ∫ r in (0:ℝ)..1, dt b (s*r) z, ?_, ?_, ?_, ?_⟩
  · apply smoothAvg (fun q : ℝ × Phase d => fun r => dt b (q.1*r) q.2)
    exact (smoothDt h).comp (((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst))
  · intro t z hz
    simp [timeZero h he _ z hz]
  · intro z
    simp
  · intro s z
    rw [intervalIntegral.smul_integral_comp_mul_left (fun x => dt b x z), mul_zero, mul_one]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => timeDer h x z)
      (((smoothDt h).continuous.comp (continuous_id.prodMk (continuous_const (y := z)))).intervalIntegrable _ _)).symm

private lemma regular (hc : HasCompactSupport p) (h : ContDiff ℝ ∞ (Function.uncurry b))
    (ha : IsSemiSymbol (fun _ => a)) (he : ∀ t z, z ∉ tsupport p → b t z = a z)
    {v : ℝ → Phase d → ℂ} (hv : ∀ t z, HasDerivAt (fun s => b s z) (v t z) t) :
    evolves b v := by
  have eq : v = dt b := funext fun t => funext fun z => (hv t z).unique (timeDer h t z)
  subst v
  refine ⟨slab hc h ha he, slab hc (smoothDt h) zeroSym (timeZero h he), hv, fun t k => ?_⟩
  let f := fun s z => b (t+s) z
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    h.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  obtain ⟨g,hg,eg,g0,fg⟩ := divide hf (p := p) (a := a) (fun s z => he (t+s) z)
  obtain ⟨r,hr,er,_,gr⟩ := divide hg (p := p) (a := fun _ => 0) eg
  obtain ⟨C,hC⟩ := (slab hc hr zeroSym er).2 1 k
  refine ⟨C, fun s hs z => ?_⟩
  have e (w : Phase d) : g 0 w = dt b t w := by
    rw [g0]
    apply (timeDer hf 0 w).unique
    simpa [f, Function.comp_def] using
      (timeDer h (t+0) w).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
  have ef : (fun w => b (t+s) w - b t w - s • dt b t w) = fun w => s^2 • r s w := by
    funext w
    have eq := fg s w
    simp only [f,add_zero] at eq
    rw [eq, ← e, ← smul_sub, gr, smul_smul, sq]
  rw [ef, iteratedFDeriv_const_smul_apply' ((slice hr s).of_le
    (show (k : ℕ∞ω) ≤ ∞ by simp)).contDiffAt, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg s), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC s hs z) (sq_nonneg s)

private def tensor (p : Phase d → ℝ) (b : ℝ → Phase d → ℂ) (n : ℕ) (t : ℝ) :=
  (weylLambda^[n]) (fun x y => (p x : ℂ) * b t y)

private lemma tensorSmooth (hp : ContDiff ℝ ∞ p) (hb : ContDiff ℝ ∞ (Function.uncurry b))
    (n : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × Phase d × Phase d => tensor p b n q.1 q.2.1 q.2.2) := by
  induction n with
  | zero =>
    exact ((Complex.ofRealCLM.contDiff.comp hp).comp (contDiff_fst.comp contDiff_snd)).mul
      (hb.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  | succ n ih =>
    have mixed (u v : Phase d) :
        ContDiff ℝ ∞ (fun q : ℝ × Phase d × Phase d =>
          fderiv ℝ (fun x => fderiv ℝ (tensor p b n q.1 x) q.2.2 u) q.2.1 v) := by
      apply ContDiff.fderiv_apply (f := fun q : ℝ × Phase d × Phase d =>
        fun x => fderiv ℝ (tensor p b n q.1 x) q.2.2 u) (m := ∞) _
        (contDiff_fst.comp contDiff_snd) contDiff_const (by simp)
      apply ContDiff.fderiv_apply (f := fun r : (ℝ × Phase d × Phase d) × Phase d =>
        tensor p b n r.1.1 r.2) (m := ∞) _
        ((contDiff_snd.comp contDiff_snd).comp contDiff_fst) contDiff_const (by simp)
      exact ih.comp (((contDiff_fst.comp contDiff_fst).comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
    simp only [tensor,Function.iterate_succ_apply',weylLambda]
    apply ContDiff.sum
    intro i _
    exact (mixed _ _).sub (mixed _ _)

private lemma coeffSmooth (hp : ContDiff ℝ ∞ p) (hb : ContDiff ℝ ∞ (Function.uncurry b))
    (j : ℕ) : ContDiff ℝ ∞ (fun q : ℝ × Phase d => coefficient p j (b q.1) q.2) := by
  unfold coefficient
  dsimp only
  apply contDiff_const.mul
  apply contDiff_const.mul
  exact (tensorSmooth hp hb (2*j+1)).comp (f := fun q : ℝ × Phase d => (q.1,q.2,q.2))
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_snd))

private lemma coeffZero {f : Phase d → ℂ} {z : Phase d}
    (hz : z ∉ tsupport p ∨ z ∉ tsupport f) (j : ℕ) : coefficient p j f z = 0 := by
  let U := (tsupport p)ᶜ
  let V := (tsupport f)ᶜ
  have aux (n : ℕ) (x y : Phase d) (h : x ∈ U ∨ y ∈ V) :
      (weylLambda^[n]) (fun r s => (p r : ℂ) * f s) x y = 0 := by
    induction n generalizing x y with
    | zero =>
      rcases h with h|h <;> simp [image_eq_zero_of_notMem_tsupport h]
    | succ n ih =>
      let A := (weylLambda^[n]) (fun r s => (p r : ℂ) * f s)
      have e (u v : Phase d) : fderiv ℝ (fun r => fderiv ℝ (A r) y u) x v = 0 := by
        have ex : ∀ᶠ r in 𝓝 x, r ∈ U ∨ y ∈ V := by
          rcases h with h|h
          · filter_upwards [(isClosed_tsupport p).isOpen_compl.mem_nhds h] with r hr using Or.inl hr
          · exact Eventually.of_forall fun _ => Or.inr h
        have eq : (fun r => fderiv ℝ (A r) y u) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [ex] with r hr
          have ey : A r =ᶠ[𝓝 y] fun _ => 0 := by
            rcases hr with hr|hr
            · exact Eventually.of_forall fun s => ih r s (.inl hr)
            · filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hr] with s hs using ih r s (.inr hs)
          rw [ey.fderiv_eq, fderiv_const_apply]
          rfl
        rw [eq.fderiv_eq, fderiv_const_apply]
        rfl
      rw [Function.iterate_succ_apply']
      change weylLambda A x y = 0
      simp [weylLambda,e]
  simp [coefficient,weylLambdaPower,aux _ z z hz]

theorem principal (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a) (z : Phase d) :
    coefficient p 0 a z = fderiv ℝ a z (hamiltonField p z) := by
  have e (u v : Phase d) :
      fderiv ℝ (fun x => fderiv ℝ (fun y => (p x : ℂ)*a y) z u) z v =
        (fderiv ℝ p z v : ℂ) * fderiv ℝ a z u := by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp z
      (hp.differentiable (by simp) z).hasFDerivAt
    simp only [fderiv_const_mul (ha.differentiable (by simp) z),
      smul_apply, smul_eq_mul]
    change fderiv ℝ (fun x => (Complex.ofRealCLM ∘ p) x * fderiv ℝ a z u) z v = _
    rw [fderiv_mul_const (c := Complex.ofRealCLM ∘ p) hd.differentiableAt, hd.fderiv,
      smul_apply, smul_eq_mul, mul_comm]
    rfl
  have eq : coefficient p 0 a z = weylLambdaPower 1 (fun w => (p w : ℂ)) a z := by
    simp [coefficient]
    field_simp [Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [eq, hamiltonField, prod_mk_sum, map_sum]
  change weylLambda (fun x y => (p x : ℂ)*a y) z z = _
  unfold weylLambda
  apply Finset.sum_congr rfl
  intro i _
  let u : E d := EuclideanSpace.single i 1
  have pair (r s : ℝ) : (r • u, -s • u) = r • (u,(0:E d)) - s • ((0:E d),u) := by
    ext <;> simp
  dsimp only
  rw [pair]
  simp only [e, map_sub, map_smul, Complex.real_smul]
  rfl

private def solve (Φ : ℝ → Phase d → Phase d) (a : Phase d → ℂ) (F : ℝ → Phase d → ℂ)
    (t : ℝ) (z : Phase d) : ℂ :=
  a (Φ t z) + ∫ s in (0:ℝ)..t, F s (Φ (-s) (Φ t z))

variable {F : ℝ → Phase d → ℂ}

private lemma solveSmooth (hf : IsCompactHamiltonFlow p Φ) (ha : ContDiff ℝ ∞ a)
    (h : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry (solve Φ a F)) := by
  let g := fun q : ℝ × Phase d => fun r : ℝ => F (q.1*r) (Φ (-(q.1*r)) (Φ q.1 q.2))
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    have hm : ContDiff ℝ ∞ (fun q : (ℝ × Phase d) × ℝ => q.1.1*q.2) :=
      (contDiff_fst.comp contDiff_fst).mul contDiff_snd
    exact h.comp (hm.prodMk (hf.1.comp (hm.neg.prodMk (hf.1.comp contDiff_fst))))
  have eq : Function.uncurry (solve Φ a F) = fun q : ℝ × Phase d =>
      a (Φ q.1 q.2) + q.1 • ∫ r in (0:ℝ)..1, g q r := by
    funext q
    simp only [Function.uncurry, solve, g]
    rw [intervalIntegral.smul_integral_comp_mul_left (fun s => F s (Φ (-s) (Φ q.1 q.2))),
      mul_zero,mul_one]
  rw [eq]
  exact (ha.comp hf.1).add (contDiff_fst.smul (smoothAvg g hg))

private lemma inverse (hf : IsCompactHamiltonFlow p Φ) (t : ℝ) (z : Phase d) :
    Φ (-t) (Φ t z) = z := by
  rw [← hf.2.2.2.1,neg_add_cancel,hf.2.1]

private lemma solutionDer (hp : ContDiff ℝ ∞ p) (hf : IsCompactHamiltonFlow p Φ)
    (ha : ContDiff ℝ ∞ a) (h : ContDiff ℝ ∞ (Function.uncurry F)) (t : ℝ) (z : Phase d) :
    HasDerivAt (fun s => solve Φ a F s z)
      (coefficient p 0 (solve Φ a F t) z + F t z) t := by
  let B := solve Φ a F
  have hb := solveSmooth hf ha h
  let L := fderiv ℝ (Function.uncurry B) (t,z)
  let v := hamiltonField p z
  have l : HasFDerivAt (Function.uncurry B) L (t,z) :=
    (hb.differentiable (by simp) _).hasFDerivAt
  have sp : fderiv ℝ (B t) z v = L (0,v) := by
    have e := l.comp (f := fun w => (t,w)) z
      ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id _))
    change fderiv ℝ (Function.uncurry B ∘ fun w => (t,w)) z v = _
    rw [e.fderiv]
    rfl
  have path : HasDerivAt (fun s => Φ (t-s) z) (-v) t := by
    simpa [Function.comp_def,hf.2.1,v] using
      (hf.2.2.1 z (t-t)).scomp t ((hasDerivAt_id' t).const_sub t)
  have ch : HasDerivAt (fun s => B s (Φ (t-s) z)) (L (1,-v)) t :=
    l.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk path) (by simp [hf.2.1])
  have eq : (fun s => B s (Φ (t-s) z)) = fun s =>
      a (Φ t z) + ∫ r in (0:ℝ)..s, F r (Φ (-r) (Φ t z)) := by
    funext s
    simp only [B,solve,← hf.2.2.2.1,add_sub_cancel]
  rw [eq] at ch
  have cg : Continuous (fun r => F r (Φ (-r) (Φ t z))) :=
    h.continuous.comp (continuous_id.prodMk (hf.1.continuous.comp
      (continuous_id.neg.prodMk continuous_const)))
  have e := ch.unique ((intervalIntegral.integral_hasDerivAt_right
    (cg.intervalIntegrable 0 t) cg.aestronglyMeasurable.stronglyMeasurableAtFilter
    cg.continuousAt).const_add _)
  simp only [inverse hf] at e
  rw [principal hp (slice hb t), sp, ← e, ← map_add,
    show ((0:ℝ),v) + (1,-v) = (1,0) by simp]
  exact timeDer hb t z

private def initial (a : Phase d → ℂ) (j : ℕ) : Phase d → ℂ :=
  if j = 0 then a else fun _ => 0

private def series (p : Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (a : Phase d → ℂ) :
    ℕ → ℝ → Phase d → ℂ :=
  Nat.lt_wfRel.wf.fix (C := fun _ => ℝ → Phase d → ℂ) fun j prev =>
    solve Φ (initial a j) (forcing p (fun i => if h : i < j then prev i h else 0) j)

private lemma series_eq (p : Phase d → ℝ) (Φ : ℝ → Phase d → Phase d)
    (a : Phase d → ℂ) (j : ℕ) :
    series p Φ a j = solve Φ (initial a j) (forcing p (series p Φ a) j) := by
  conv => lhs; unfold series; rw [WellFounded.fix_eq]
  congr 1
  funext t z
  apply Finset.sum_congr rfl
  intro i hi
  have lt : j-1-i < j := by have := Finset.mem_range.mp hi; omega
  dsimp only
  rw [dite_eq_left lt]
  rfl

private lemma series_prop (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (hf : IsCompactHamiltonFlow p Φ) (ha : IsSemiSymbol (fun _ => a)) (j : ℕ) :
    evolves (series p Φ a j) (fun t z => coefficient p 0 (series p Φ a j t) z +
      forcing p (series p Φ a) j t z) ∧
    ∀ t, tsupport (series p Φ a j t) ⊆ Φ t ⁻¹' tsupport a := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hinit : IsSemiSymbol (fun _ => initial a j) := by
      unfold initial
      split
      · exact ha
      · exact zeroSym
    have ai := hinit.1 ⟨1,by simp⟩
    have hs : ContDiff ℝ ∞ (Function.uncurry (forcing p (series p Φ a) j)) := by
      unfold Function.uncurry forcing
      apply ContDiff.sum
      intro i hi
      have lt : j-1-i < j := by have := Finset.mem_range.mp hi; omega
      exact coeffSmooth hp (ih _ lt).1.1.1 (i+1)
    rw [series_eq p Φ a j]
    constructor
    · apply regular hc (solveSmooth hf ai hs) hinit _ (solutionDer hp hf ai hs)
      intro t z hz
      have fix := fun s => hf.2.2.2.2.1 s z hz
      simp [solve,fix,forcing,coeffZero (Or.inl hz)]
    · intro t
      apply closure_minimal _ ((isClosed_tsupport a).preimage (slice hf.1 t).continuous)
      intro z hz
      by_contra hn
      change Φ t z ∉ tsupport a at hn
      have eq (s : ℝ) : forcing p (series p Φ a) j s (Φ (-s) (Φ t z)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have lt : j-1-i < j := by have := Finset.mem_range.mp hi; omega
        apply coeffZero
        right
        intro he
        have hm := (ih _ lt).2 s he
        rw [mem_preimage, ← hf.2.2.2.1, add_neg_cancel, hf.2.1] at hm
        exact hn hm
      apply hz
      simp [solve,eq,initial]
      split
      · exact image_eq_zero_of_notMem_tsupport hn
      · rfl

theorem symbols : Expected.symbols := by
  intro d p hp hc Φ hf a ha
  refine ⟨series p Φ a, ?_, ?_, ?_, fun j => (series_prop hp hc hf ha j).1⟩
  · intro t z
    rw [series_eq]
    simp [solve,initial,forcing]
  · intro j z
    rw [series_eq]
    simp [solve,initial]
  · intro j t z hz
    exact ⟨Φ t z,(series_prop hp hc hf ha j).2 t hz,inverse hf t z⟩

end JointExpansions.AN19.Transport
