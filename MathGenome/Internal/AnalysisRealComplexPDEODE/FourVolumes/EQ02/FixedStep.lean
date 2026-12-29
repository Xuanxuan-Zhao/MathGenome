import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Stability
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.FixedStep

open Set D13Unified Specs.FourVolumes.EQ02.FixedStep
open scoped Matrix Matrix.Norms.Operator
noncomputable section
namespace FourVolumes.EQ02.FixedStep

variable {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
local notation "E" => EuclideanSpace 𝕂 (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) 𝕂
variable {s t : ℝ}

private abbrev coord : E ≃L[ℝ] (Fin n → 𝕂) :=
  PiLp.continuousLinearEquiv 2 ℝ _

private abbrev op (L : M) := (Matrix.toEuclideanLin L).toContinuousLinearMap

private lemma nt : future.carrier.Nontrivial :=
  ⟨0, (le_refl (0 : ℝ)), 1, (zero_le_one : (0 : ℝ) ≤ 1), zero_ne_one⟩

local notation "euc" => coord (𝕂 := 𝕂) (n := n)
local notation "D" => (Set.prod (Ici (0 : ℝ)) (univ : Set E))
private abbrev fieldOf (A : ℝ → M) := fun t x => Matrix.toEuclideanLin (A t) x
private abbrev flow (A : ℝ → M) (s : ℝ) (v : E) (t : ℝ) :=
  op (evolution future A t s) v

private lemma global {A : ℝ → M} (hA : ContinuousOn A (Ici 0)) (hs : 0 ≤ s) (v : E) :
    MaximalClassicalSolution D (fieldOf A) (Ici 0) (flow A s v) ∧ flow A s v s = v := by
  obtain ⟨⟨hc, hd⟩, _, hi⟩ := (C04_02.transport future A nt hA s hs).2.2.1 (euc v)
  let y := fun t => evolution future A t s *ᵥ euc v
  have cy : ContinuousOn y (Ici 0) := hc.continuousOn
  have cm : Continuous (fun p : M × (Fin n → 𝕂) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  refine ⟨⟨⟨⟨ordConnected_Ici, nt⟩, fun t ht => ⟨ht, trivial⟩,
    (euc).symm.continuous.comp_continuousOn cy,
    (euc).symm.continuous.comp_continuousOn
      (cm.comp_continuousOn (hA.prodMk cy)), ?_⟩,
    fun J z hz _ t ht => (hz.2.1 t ht).1⟩, congrArg (euc).symm hi⟩
  intro t ht
  have dy : HasDerivWithinAt y (A t *ᵥ y t) (Ici 0) t := by
    simpa [y] using hd t ht
  exact (euc).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t dy

private lemma branch {A : ℝ → M} (hA : ContinuousOn A (Ici 0)) {I : Set ℝ} {x : ℝ → E}
    (hx : MaximalClassicalSolution D (fieldOf A) I x) (hs : s ∈ I) :
    Ici s ⊆ I ∧ ∀ t ≥ s, x t = flow A s (x s) t := by
  have sub : I ⊆ Ici (0 : ℝ) := fun t ht => (hx.1.2.1 t ht).1
  obtain ⟨hy, hi⟩ := global hA (sub hs) (x s)
  let J : TimeInterval := ⟨I, ⟨s, hs⟩, hx.1.1.1⟩
  obtain ⟨_, _, _, _, hu, _⟩ :=
    Ch07.VariationConstants.variation_of_constants 𝕂 n J A 0 s (euc (x s)) hs
      (hA.mono sub) continuousOn_const
  have un (z : ℝ → E) (hz : ClassicalSolution D (fieldOf A) I z) (iz : z s = x s) :=
    hu (euc ∘ z) ((euc).continuous.comp_continuousOn hz.2.2.1) (congrArg euc iz)
      (by
        intro t ht
        rw [Pi.zero_apply, add_zero]
        exact (euc).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hz.2.2.2.2 t ht))
  have yr : ClassicalSolution D (fieldOf A) I (flow A s (x s)) :=
    ⟨hx.1.1, fun t ht => hy.1.2.1 t (sub ht), hy.1.2.2.1.mono sub,
      hy.1.2.2.2.1.mono sub, fun t ht => (hy.1.2.2.2.2 t (sub ht)).mono sub⟩
  have eq : EqOn (flow A s (x s)) x I := fun _ ht =>
    (euc).injective ((un _ yr hi ht).trans (un _ hx.1 rfl ht).symm)
  have inc := hx.2 _ _ hy.1 ⟨sub, eq⟩
  have fut : Ici s ⊆ I := (Ici_subset_Ici.mpr (sub hs)).trans inc
  exact ⟨fut, fun _ ht => (eq (fut ht)).symm⟩

private lemma submul (L N : M) : ‖op (L * N)‖ ≤ ‖op L‖ * ‖op N‖ := by
  have he : op (L * N) = (op L).comp (op N) := by
    apply ContinuousLinearMap.ext
    intro x
    apply (euc).injective
    exact (Matrix.mulVec_mulVec ((euc) x) L N).symm
  rw [he]
  exact ContinuousLinearMap.opNorm_comp_le _ _

private lemma scale {L : M} {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (h : ∀ x : E, ‖x‖ = r → ‖op L x‖ < r * b) : ‖op L‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hb
  intro x hx
  have hn : ‖r • x‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hx, mul_one]
  have hh := h _ hn
  change ‖((op L).restrictScalars ℝ) (r • x)‖ < r * b at hh
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hh
  exact (le_of_mul_le_mul_left hh.le hr)

private lemma decay {A : ℝ → M} (hA : ContinuousOn A (Ici 0))
    {B T : ℝ} (hB : 1 ≤ B) (hT : 0 < T)
    (bd : ∀ s ≥ 0, ∀ t ≥ s, ‖op (evolution future A t s)‖ ≤ B)
    (half : ∀ s ≥ 0, ‖op (evolution future A (s + T) s)‖ ≤ 1 / 2)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    ‖op (evolution future A t s)‖ ≤ 2 * B * Real.exp (-(Real.log 2 / T) * (t - s)) := by
  let a := Real.log 2 / T
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) hT
  have he : Real.exp (a * T) = 2 := by
    unfold a
    rw [div_mul_cancel₀ _ hT.ne', Real.exp_log (by norm_num)]
  obtain ⟨k, hk⟩ := exists_nat_gt ((t - s) / T)
  have bound := (div_lt_iff₀ hT).mp hk
  clear hk
  induction k generalizing s with
  | zero => simp at bound; linarith
  | succ k ih =>
    push_cast at bound
    by_cases h : t < s + T
    · have he' : 1 / 2 ≤ Real.exp (-a * (t - s)) := by
        rw [one_div, ← he, ← Real.exp_neg, Real.exp_le_exp]
        nlinarith
      apply (bd s hs t ht).trans
      calc
        B = 2 * B * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he' (by linarith)
    · have hr := le_of_not_gt h
      have h0 := add_nonneg hs hT.le
      have step := ih h0 hr (by linarith)
      have comp := ((C04_02.transport future A nt hA s hs).2.2.2 t
        (hs.trans ht)).2.2.1 (s + T) h0
      rw [← comp]
      apply (submul _ _).trans
      apply (mul_le_mul step (half s hs) (norm_nonneg _) ((norm_nonneg _).trans step)).trans
      change 2 * B * Real.exp (-a * (t - (s + T))) * (1 / 2) ≤ 2 * B * Real.exp (-a * (t - s))
      rw [show -a * (t - (s + T)) = -a * (t - s) + a * T by ring, Real.exp_add, he]
      exact le_of_eq (by ring)

theorem bounds : Specs.FourVolumes.EQ02.FixedStep.bounds := by
  intro K _ m A hA h
  obtain ⟨δ, hδ, stab⟩ := h.1 1 zero_lt_one
  obtain ⟨r, hr, attr⟩ := h.2
  obtain ⟨w, hw, wait⟩ := attr (r / 2 * (1 / 2)) (by positivity)
  let B := max 1 (1 / (δ / 2))
  have hb : 1 ≤ B := le_max_left _ _
  have bd : ∀ s ≥ 0, ∀ t ≥ s, ‖op (evolution future A t s)‖ ≤ B := by
    intro s hs t ht
    apply le_trans _ (le_max_right _ _)
    apply scale (show 0 < δ / 2 by positivity) (by positivity)
    intro x hx
    obtain ⟨sol, hi⟩ := global hA hs x
    have H := (stab s hs _ _ sol hs (by rw [hi, hx]; linarith)).2 t ht
    rw [mul_one_div_cancel (by positivity : δ / 2 ≠ 0)]
    exact H
  have half : ∀ s ≥ 0, ‖op (evolution future A (s + (w + 1)) s)‖ ≤ 1 / 2 := by
    intro s hs
    apply scale (show 0 < r / 2 by positivity) (by norm_num)
    intro x hx
    obtain ⟨sol, hi⟩ := global hA hs x
    exact (wait s hs _ _ sol hs (by rw [hi, hx]; linarith)).2 _ (by linarith)
  have hw' : 0 < w + 1 := by linarith
  exact ⟨B, w + 1, hb, hw', fun s hs => ⟨half s hs, fun t ht =>
    ⟨bd s hs t ht, decay hA hb hw' bd half hs ht⟩⟩⟩

theorem stability_iff : Specs.FourVolumes.EQ02.FixedStep.stability_iff := by
  intro K _ m A hA
  constructor
  · intro h
    obtain ⟨B, T, hB, hT, hb⟩ := bounds A hA h
    exact ⟨2 * B, Real.log 2 / T, by linarith,
      div_pos (Real.log_pos (by norm_num)) hT, fun s hs t ht => ((hb s hs).2 t ht).2⟩
  rintro ⟨C, a, hC, ha, est⟩
  constructor
  · intro ε hε
    refine ⟨ε / C, by positivity, ?_⟩
    intro s hs I x hx hi small
    obtain ⟨inc, eq⟩ := branch hA hx hi
    refine ⟨inc, fun t ht => ?_⟩
    have he : Real.exp (-a * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr ht))
    rw [eq t ht]
    apply lt_of_le_of_lt ((op (evolution future A t s)).le_opNorm (x s))
    have hc : ‖op (evolution future A t s)‖ ≤ C :=
      (est s hs t ht).trans (mul_le_of_le_one_right hC.le he)
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_lt
      ((lt_div_iff₀' hC).mp small)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro ε hε
    let T := max 0 (-Real.log (ε / C) / a)
    refine ⟨T, le_max_left _ _, ?_⟩
    intro s hs I x hx hi small
    obtain ⟨inc, eq⟩ := branch hA hx hi
    refine ⟨inc, fun t ht => ?_⟩
    have hst : T ≤ t - s := by linarith
    have hts : s ≤ t := sub_nonneg.mp ((le_max_left _ _).trans hst)
    have hlog := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hst)
    have he : Real.exp (-a * (t - s)) ≤ ε / C :=
      (Real.le_log_iff_exp_le (by positivity)).mp (by linarith)
    rw [eq t hts]
    apply lt_of_le_of_lt ((op (evolution future A t s)).le_opNorm (x s))
    have hc : ‖op (evolution future A t s)‖ ≤ ε :=
      (est s hs t hts).trans ((le_div_iff₀' hC).mp he)
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right hε small)

end FourVolumes.EQ02.FixedStep
