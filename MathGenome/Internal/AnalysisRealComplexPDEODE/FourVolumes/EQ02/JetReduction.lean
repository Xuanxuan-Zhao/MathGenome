import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.JetReduction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Topology

open Set
noncomputable section
namespace FourVolumes.EQ02.Jet
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {U : Set (ℝ × (Fin (n+1) → E))} {G : ℝ → (Fin (n+1) → E) → E}
  {I J : Set ℝ} {y : ℝ → E} {Y Z : ℝ → Fin (n+1) → E}

private theorem uniqueTime (h : SolutionInterval I) : UniqueDiffOn ℝ I := by
  have hc := convex_iff_ordConnected.mpr h.1
  exact uniqueDiffOn_convex hc (hc.nontrivial_iff_nonempty_interior.mp h.2)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem continuous_field (hg : ContinuousOn (Function.uncurry G) U) :
    ContinuousOn (Function.uncurry (field G)) U := by
  apply continuousOn_pi.mpr
  intro i
  by_cases h : i.val + 1 < n+1
  · simp only [Function.uncurry, field, dite_eq_left h]
    exact ((continuous_apply _).comp continuous_snd).continuousOn
  · simp only [Function.uncurry, field, dite_eq_right h]
    exact hg

theorem lift (hg : ContinuousOn (Function.uncurry G) U) (hy : Higher U G I y) :
    ClassicalSolution U (field G) I (jet n I y) := by
  obtain ⟨hi, hu, hd, he⟩ := hy
  have hc : ContinuousOn (jet n I y) I :=
    continuousOn_pi.mpr fun i => (hd i.val (Nat.le_of_lt_succ i.isLt)).continuousOn
  refine ⟨hi, hu, hc, (continuous_field hg).comp (continuousOn_id.prodMk hc) hu, ?_⟩
  intro t ht
  apply hasDerivWithinAt_pi.mpr
  intro i
  have hl := Nat.le_of_lt_succ i.isLt
  have d : HasDerivWithinAt (D I y i.val) (D I y (i.val+1) t) I t :=
    (hd i.val hl t ht).hasDerivWithinAt
  change HasDerivWithinAt (D I y i.val) (field G t (jet n I y t) i) I t
  unfold field
  split
  · exact d
  · have eq : i.val = n := by omega
    rw [eq] at d ⊢
    rw [he t ht] at d
    exact d

/-- Recover the derivatives even when the given representative agrees
with the first coordinate only on the interval. -/
theorem recover (h : ClassicalSolution U (field G) I Y) (e : EqOn y (first Y) I) :
    Higher U G I y ∧ EqOn (jet n I y) Y I := by
  obtain ⟨hi, hu, _, _, hd⟩ := h
  have step (i : Fin (n+1)) (t : ℝ) (ht : t ∈ I) :=
    hasDerivWithinAt_pi.mp (hd t ht) i
  have coord (k : ℕ) (hk : k ≤ n) :
      EqOn (D I y k) (fun t => Y t ⟨k, Nat.lt_succ_of_le hk⟩) I := by
    induction k with
    | zero => exact e
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      intro t ht
      have d := (step ⟨k, Nat.lt_succ_of_le hk'⟩ t ht).congr_of_mem
        (fun _ hx => ih hk' hx) ht
      have eq := d.derivWithin (uniqueTime hi t ht)
      simp only [field, dite_eq_left (Nat.lt_succ_of_le hk)] at eq
      exact eq
  have ej : EqOn (jet n I y) Y I := by
    intro t ht
    exact funext fun i => coord i.val (Nat.le_of_lt_succ i.isLt) ht
  refine ⟨⟨hi, ?_, ?_, ?_⟩, ej⟩
  · intro t ht
    rw [ej ht]
    exact hu t ht
  · intro k hk t ht
    exact ((step ⟨k, Nat.lt_succ_of_le hk⟩ t ht).congr_of_mem
      (fun _ hx => coord k hk hx) ht).differentiableWithinAt
  · intro t ht
    rw [ej ht]
    have d := (step ⟨n, Nat.lt_succ_self n⟩ t ht).congr_of_mem
      (fun _ hx => coord n le_rfl hx) ht
    have eq := d.derivWithin (uniqueTime hi t ht)
    simp only [field, dite_eq_right (lt_irrefl (n+1))] at eq
    exact eq

private theorem restrictSystem (hi : SolutionInterval I) (sub : I ⊆ J)
    (h : ClassicalSolution U (field G) J Y) :
    ClassicalSolution U (field G) I Y := by
  obtain ⟨_, hu, hc, hf, hd⟩ := h
  exact ⟨hi, fun t ht => hu t (sub ht), hc.mono sub, hf.mono sub,
    fun t ht => (hd t (sub ht)).mono sub⟩

private theorem replaceSystem (h : ClassicalSolution U (field G) I Y) (e : EqOn Z Y I) :
    ClassicalSolution U (field G) I Z := by
  obtain ⟨hi, hu, hc, hf, hd⟩ := h
  refine ⟨hi, ?_, hc.congr e, hf.congr (fun {t} ht => congrArg (field G t) (e ht)), ?_⟩
  · intro t ht
    rw [e ht]
    exact hu t ht
  · intro t ht
    rw [e ht]
    exact (hd t ht).congr_of_mem (fun _ hx => e hx) ht

theorem reduction : Reduction.{u} := by
  intro E _ _ _ n U G _ hg
  refine ⟨continuous_field hg, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro I y
    exact ⟨lift hg, fun h => (recover (y := y) h (fun _ _ => rfl)).1⟩
  · intro I Y h
    exact recover h (fun _ _ => rfl)
  · intro I Y s ξ
    constructor
    · rintro ⟨h, hs, he⟩
      obtain ⟨hy, eq⟩ := recover (y := first Y) h (fun _ _ => rfl)
      exact ⟨hy, eq, hs, (eq hs).trans he⟩
    · rintro ⟨hy, eq, hs, he⟩
      exact ⟨replaceSystem (lift hg hy) eq.symm, hs, (eq hs).symm.trans he⟩
  · intro I J hi sub
    refine ⟨?_, fun _ => restrictSystem hi sub⟩
    intro y hy
    exact recover (restrictSystem hi sub (lift hg hy)) (fun _ _ => rfl)
  · intro I y J z hy hz
    constructor
    · rintro ⟨sub, e⟩
      have h := restrictSystem hy.1 sub (lift hg hz)
      exact ⟨sub, (recover (y := y) h e.symm).2.symm⟩
    · rintro ⟨sub, e⟩
      exact ⟨sub, fun _ ht => congrFun (e ht) 0⟩
  · intro I Y J Z hY hZ
    constructor
    · rintro ⟨sub, e⟩
      exact ⟨sub, fun _ ht => congrFun (e ht) 0⟩
    · rintro ⟨sub, e⟩
      have a := (recover (y := first Y) hY (fun _ _ => rfl)).2
      have b := (recover (y := first Y) (restrictSystem hY.1 sub hZ) e.symm).2
      exact ⟨sub, b.symm.trans a⟩

end FourVolumes.EQ02.Jet
