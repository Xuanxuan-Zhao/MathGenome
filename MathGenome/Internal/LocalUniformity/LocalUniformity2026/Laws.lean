import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Laws
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Loglaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Sequences

open Filter Finset
open scoped BigOperators Topology

namespace LocalUniformity.Laws

noncomputable section
open LawsSpec

abbrev sample := LawsSpec.sample
abbrev atomMass := LawsSpec.atomMass

theorem sample_sign : sampleSignStatement := by
  classical
  intro A S P n s
  unfold LawsSpec.sample
  have h := LocalUniformity.liouville_eq_parity (A * n + (s.val + 1)) (by omega)
  rcases neg_one_pow_eq_or (R := ℂ) (ArithmeticFunction.cardFactors (A * n + (s.val + 1)))
    with hp | hp
  · simp [h.trans hp]
  · norm_num [h.trans hp]

private theorem atomMass_nonneg (A : ℕ) (X ω : ℝ) (h : LogAdmissible X ω)
    (S : Finset ℕ) (P : Finset Prime) (a : Pattern S P) :
    0 ≤ atomMass A X ω S P a := by
  classical
  have hpos := (Loglaw.probability X ω h).1
  apply sum_nonneg
  intro n _
  split <;> positivity

private theorem atomMass_le_one (A : ℕ) (X ω : ℝ) (h : LogAdmissible X ω)
    (S : Finset ℕ) (P : Finset Prime) (a : Pattern S P) :
    atomMass A X ω S P a ≤ 1 := by
  classical
  obtain ⟨_, hnonneg, hsum⟩ := Loglaw.probability X ω h
  rw [← hsum]
  apply sum_le_sum
  intro n hn
  split
  · exact le_rfl
  · exact hnonneg n hn

private theorem sum_atomMass (A : ℕ) (X ω : ℝ) (h : LogAdmissible X ω)
    (S : Finset ℕ) (P : Finset Prime) :
    ∑ a : Pattern S P, atomMass A X ω S P a = 1 := by
  classical
  simp only [atomMass, LawsSpec.atomMass]
  rw [Finset.sum_comm]
  simpa using (Loglaw.probability X ω h).2.2

private theorem restrict_sample (A n : ℕ) {S T : Finset ℕ} {P Q : Finset Prime}
    (hS : S ⊆ T) (hP : P ⊆ Q) :
    restrict hS hP (sample A T Q n) = sample A S P n := rfl

private theorem sum_restrict_atomMass (A : ℕ) (X ω : ℝ)
    {S T : Finset ℕ} {P Q : Finset Prime}
    (hS : S ⊆ T) (hP : P ⊆ Q) (a : Pattern S P) :
    (∑ b : Pattern T Q, if restrict hS hP b = a then atomMass A X ω T Q b else 0) =
      atomMass A X ω S P a := by
  classical
  simp only [atomMass, LawsSpec.atomMass]
  simp_rw [ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  calc
    _ = ∑ b : Pattern T Q, if sample A T Q n = b then
          (if sample A S P n = a then (n : ℝ)⁻¹ / LoglawSpec.harmonicMass X ω else 0)
        else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : sample A T Q n = b
      · subst b
        simp [restrict_sample]
      · simp [hb]
    _ = _ := by simp

private theorem extract_atom_limits (A : ℕ) (X ω : ℕ → ℝ)
    (hadm : ∀ k, LogAdmissible (X k) (ω k)) :
    ∃ (φ : ℕ → ℕ) (μ : Family), StrictMono φ ∧
      (∀ S P a, Tendsto (fun k => atomMass A (X (φ k)) (ω (φ k)) S P a)
        atTop (𝓝 (μ S P a))) := by
  classical
  -- Take one subsequence for the countable product of all atom masses.
  let W := (S : Finset ℕ) → (P : Finset Prime) → Pattern S P → Set.Icc (0 : ℝ) 1
  let w (k : ℕ) : W := fun S P a =>
    ⟨atomMass A (X k) (ω k) S P a,
      atomMass_nonneg A (X k) (ω k) (hadm k) S P a,
      atomMass_le_one A (X k) (ω k) (hadm k) S P a⟩
  obtain ⟨v, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq w
  refine ⟨φ, fun S P a => (v S P a).val, hφ, fun S P a => ?_⟩
  exact continuous_subtype_val.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hv S) P) a)

private theorem harmonicMass_tendsto (X ω : ℕ → ℝ)
    (hadm : ∀ k, LogAdmissible (X k) (ω k)) (hω : Tendsto ω atTop atTop) :
    Tendsto (fun k => LoglawSpec.harmonicMass (X k) (ω k)) atTop atTop := by
  obtain ⟨C, _, hC⟩ := Loglaw.massEstimate
  apply tendsto_atTop_mono (f := fun k => Real.log (ω k) - C) _
    (tendsto_atTop_add_const_right _ (-C) (Real.tendsto_log_atTop.comp hω))
  intro k
  have := (abs_le.mp (hC (X k) (ω k) (hadm k))).1
  linarith

private theorem cast_weighted_indicator (X ω : ℝ) (E : ℕ → Prop) [DecidablePred E] :
    ((∑ n ∈ logWindow X ω, if E n then (n : ℝ)⁻¹ / LoglawSpec.harmonicMass X ω else 0) : ℝ) =
      (LoglawSpec.harmonicExpectation X ω (fun n => if E n then 1 else 0)).re := by
  unfold LoglawSpec.harmonicExpectation
  rw [Finset.sum_div]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  split <;> rename_i h
  · rw [one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_div, Complex.ofReal_re]
  · simp

private theorem shifted_atom_event (A j n : ℕ) (S : Finset ℕ) (P : Finset Prime)
    (a : Pattern S P) :
    sample A (S.map (addOffset (A * j))) P n = shiftPattern A j a ↔
      sample A S P (n + j) = a := by
  classical
  let e := Finset.equivMap (f := addOffset (A * j)) (s := S)
  have hsign (s : S) :
      (sample A (S.map (addOffset (A * j))) P n).1 (e s) = (sample A S P (n+j)).1 s := by
    have he : (e s).val = s.val + A * j := rfl
    have harg : A * n + ((e s).val + 1) = A * (n + j) + (s.val + 1) := by
      rw [he, Nat.mul_add]
      omega
    simp only [sample, LawsSpec.sample, harg]
  simp only [Prod.ext_iff]
  constructor
  · rintro ⟨hS, hP⟩
    refine ⟨funext fun s => ?_, funext fun p => ?_⟩
    · rw [← hsign s, congrFun hS (e s)]
      change a.1 (e.symm (e s)) = a.1 s
      rw [e.symm_apply_apply]
    · have hr : (n : ZMod p.val.val) = a.2 p - (j : ZMod p.val.val) := congrFun hP p
      change ((n + j : ℕ) : ZMod p.val.val) = a.2 p
      rw [Nat.cast_add, hr, sub_add_cancel]
  · rintro ⟨hS, hP⟩
    refine ⟨funext fun s => ?_, funext fun p => ?_⟩
    · obtain ⟨s, rfl⟩ := e.surjective s
      rw [hsign, congrFun hS s]
      change a.1 s = a.1 (e.symm (e s))
      rw [e.symm_apply_apply]
    · have hr : ((n + j : ℕ) : ZMod p.val.val) = a.2 p := congrFun hP p
      change (n : ZMod p.val.val) = a.2 p - (j : ZMod p.val.val)
      rw [← hr, Nat.cast_add, add_sub_cancel_right]

private theorem shifted_atom_bound (A j : ℕ) (S : Finset ℕ) (P : Finset Prime)
    (a : Pattern S P) :
    ∃ C : ℝ, ∀ X ω : ℝ, LogAdmissible X ω →
      |atomMass A X ω (S.map (addOffset (A * j))) P (shiftPattern A j a) -
        atomMass A X ω S P a| ≤ C / LoglawSpec.harmonicMass X ω := by
  classical
  let u : ArithmeticSequence := fun n => if sample A S P n = a then 1 else 0
  have hu : OneBounded u := by
    intro n _
    unfold u
    split <;> simp
  obtain ⟨C, _, hC⟩ := Loglaw.shift j
  refine ⟨C, fun X ω h => ?_⟩
  have he : atomMass A X ω S P a = (LoglawSpec.harmonicExpectation X ω u).re :=
    cast_weighted_indicator X ω _
  have he' : atomMass A X ω (S.map (addOffset (A * j))) P (shiftPattern A j a) =
      (LoglawSpec.harmonicExpectation X ω (fun n => u (n + j))).re := by
    simp only [atomMass, LawsSpec.atomMass]
    simp_rw [shifted_atom_event]
    exact cast_weighted_indicator X ω _
  rw [he', he, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (hC X ω u h hu)

private theorem tendsto_residues (A : ℕ) (X ω : ℕ → ℝ)
    (hadm : ∀ k, LogAdmissible (X k) (ω k)) (hω : Tendsto ω atTop atTop)
    (P : Finset Prime) (a : Pattern ∅ P) :
    Tendsto (fun k => atomMass A (X k) (ω k) ∅ P a) atTop
      (𝓝 (∏ p : P, (p.val.val : ℝ)⁻¹)) := by
  classical
  let p : P → ℕ := fun i => i.val.val
  have huf := Loglaw.primeResidues p (fun i => i.val.property)
    (fun _ _ h => Subtype.ext (Subtype.ext h)) a.2
  have he (n : ℕ) : sample A ∅ P n = a ↔ ∀ i : P, (n : ZMod (p i)) = a.2 i := by
    rw [Prod.ext_iff]
    exact ⟨fun h i => congrFun h.2 i,
      fun h => ⟨funext fun i => (Finset.notMem_empty i.val i.property).elim, funext h⟩⟩
  have hc (k : ℕ) : atomMass A (X k) (ω k) ∅ P a =
      (LoglawSpec.harmonicExpectation (X k) (ω k)
        (fun n => if ∀ i : P, (n : ZMod (p i)) = a.2 i then 1 else 0)).re := by
    simp only [atomMass, LawsSpec.atomMass]
    simp_rw [he]
    exact cast_weighted_indicator _ _ _
  have hp : (∏ i : P, (p i : ℂ)⁻¹).re = ∏ i : P, (p i : ℝ)⁻¹ := by
    have hcast : (∏ i : P, (p i : ℂ)⁻¹) = (↑(∏ i : P, (p i : ℝ)⁻¹) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨cutoff, hcutoff⟩ := huf ε hε
  filter_upwards [hω.eventually_ge_atTop cutoff] with k hk
  change dist (atomMass A (X k) (ω k) ∅ P a) (∏ i : P, (p i : ℝ)⁻¹) < ε
  rw [Real.dist_eq, hc, ← hp, ← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans_lt
  simpa only [abs_of_nonneg (norm_nonneg _)] using
    hcutoff (X k, ω k) (hadm k) hk

theorem exists_finite_law_subsequence : subsequenceStatement := by
  classical
  intro A X ω _ hadm hω
  obtain ⟨φ, μ, hφ, hμ⟩ := extract_atom_limits A X ω hadm
  have hωφ := hω.comp hφ.tendsto_atTop
  have hadmφ (k : ℕ) := hadm (φ k)
  refine ⟨φ, μ, hφ, hμ, ?_, ?_, ?_, ?_, ?_⟩
  · intro S P a
    exact ge_of_tendsto' (hμ S P a) fun k => atomMass_nonneg A _ _ (hadmφ k) S P a
  · intro S P
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Pattern S P)) (fun a _ => hμ S P a)
    have heq (k : ℕ) : (∑ a : Pattern S P, atomMass A (X (φ k)) (ω (φ k)) S P a) = 1 :=
      sum_atomMass A _ _ (hadmφ k) S P
    simp_rw [heq] at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds
  · intro S T P Q hS hP a
    have ht (b : Pattern T Q) :
        Tendsto (fun k => if restrict hS hP b = a then atomMass A (X (φ k)) (ω (φ k)) T Q b
          else 0) atTop (𝓝 (if restrict hS hP b = a then μ T Q b else 0)) := by
      by_cases hb : restrict hS hP b = a
      · simpa only [ite_eq_left hb] using (hμ T Q b)
      · simpa only [ite_eq_right hb] using
          (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Pattern T Q)) (fun b _ => ht b)
    simp_rw [sum_restrict_atomMass] at hsum
    exact tendsto_nhds_unique hsum (hμ S P a)
  · intro j S P a
    obtain ⟨C, hC⟩ := shifted_atom_bound A j S P a
    have hm := harmonicMass_tendsto (X ∘ φ) (ω ∘ φ) hadmφ hωφ
    have hd := (hμ (S.map (addOffset (A * j))) P (shiftPattern A j a)).dist (hμ S P a)
    have hz : Tendsto (fun k => dist
        (atomMass A (X (φ k)) (ω (φ k)) (S.map (addOffset (A * j))) P (shiftPattern A j a))
        (atomMass A (X (φ k)) (ω (φ k)) S P a)) atTop (𝓝 0) :=
      tendsto_const_nhds.squeeze (hm.const_div_atTop C) (fun _ => dist_nonneg)
        (fun k => by simpa only [Real.dist_eq, Function.comp_apply] using hC _ _ (hadmφ k))
    exact dist_eq_zero.mp (tendsto_nhds_unique hd hz)
  · intro P a
    exact tendsto_nhds_unique (hμ ∅ P a) (tendsto_residues A (X ∘ φ) (ω ∘ φ) hadmφ hωφ P a)

end
end LocalUniformity.Laws
