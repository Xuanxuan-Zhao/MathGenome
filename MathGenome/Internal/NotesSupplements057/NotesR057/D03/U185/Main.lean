import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U185.Main
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

open Filter SingleVariableAnalysis Asymptotics
open scoped Topology
namespace NotesR057.D03.U185

local notation "L" => 𝓝[>] (0 : ℝ)

private theorem powers {m n : ℕ} (h : m < n) :
    (fun x : ℝ => x ^ n) =o[L] (fun x => x ^ m) :=
  (isLittleO_pow_pow h).mono nhdsWithin_le_nhds

private theorem positive : ∀ᶠ x in L, 0 < x := self_mem_nhdsWithin

theorem scale : scaleSpec := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro j
    filter_upwards [positive] with x hx
    unfold φ
    split_ifs <;> simp [hx.ne']
  · intro j
    rw [scalarLittleO_iff_isLittleO]
    unfold φ
    match j with
    | 0 => simpa using powers (show 0 < 2 by decide)
    | 1 => simpa using powers (show 2 < 5 by decide)
    | k + 2 => simpa using powers (show k + 2 + 3 < k + 2 + 1 + 3 by omega)

theorem expansion : expansionSpec := by
  intro m
  rw [HasScalarExpansionThrough, scalarLittleO_iff_isLittleO]
  cases m with
  | zero =>
    unfold φ
    simpa [AsymptoticPartialSum, u] using powers (show 0 < 2 by decide)
  | succ m =>
    apply (isLittleO_zero _ _).congr _ (fun _ => rfl)
    intro x
    simp only [AsymptoticPartialSum, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq']
    simp [u, φ]

-- Dividing by the indicated power isolates a constant with limit zero.
private theorem vanish (a : ℝ) (n : ℕ)
    (h : (fun x : ℝ => a * x ^ n) =o[L] (fun x => x ^ n)) : a = 0 := by
  have ht : Tendsto (fun _ : ℝ => a) L (𝓝 0) := by
    apply h.tendsto_div_nhds_zero.congr'
    filter_upwards [positive] with x hx
    exact mul_div_cancel_right₀ _ (pow_ne_zero n hx.ne')
  exact tendsto_nhds_unique tendsto_const_nhds ht

theorem obstruction : obstructionSpec := by
  intro A B C h
  rw [scalarLittleO_iff_isLittleO] at h
  have p := powers (show 4 < 5 by decide)
  have r : (fun x : ℝ => x ^ 4 - A - B * x ^ 2) =o[L] (fun x => x ^ 4) := by
    exact ((h.trans p).add (p.const_mul_left C)).congr (by intro x; ring) (fun _ => rfl)
  have hA : A = 0 := by
    apply vanish A 0
    have q := powers (show 0 < 4 by decide)
    exact ((q.sub ((powers (show 0 < 2 by decide)).const_mul_left B)).sub
      (r.trans q)).congr (by intro x; ring) (fun _ => rfl)
  subst A
  have hB : B = 0 := by
    apply vanish B 2
    have q := powers (show 2 < 4 by decide)
    exact (q.sub (r.trans q)).congr (by intro x; ring) (fun _ => rfl)
  subst B
  exact one_ne_zero (vanish 1 4 (by simpa using r))

theorem operations : operationsSpec := by
  have hm : u * u = (fun t => t ^ 4) := by funext t; simp [u]; ring
  have hc : u ∘ u = (fun t => t ^ 4) := by funext t; simp [u]; ring
  refine ⟨hm, hc, fun a => ?_⟩
  rw [hm, hc]
  unfold HasScalarExpansionThrough φ
  apply And.intro <;>
    simpa [asymptoticPartialSum_succ,
      asymptoticPartialSum_zero] using obstruction (a 0) (a 1) (a 2)

theorem center : centerSpec := by
  intro b
  refine ⟨?_, by simp [spike], ?_⟩
  · intro m ε hε
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z ≠ 0 := hz
    simp [spike, hn, hε.le]
  · intro h
    rw [scalarLittleO_iff_isLittleO] at h
    simp [spike] at h

end NotesR057.D03.U185
