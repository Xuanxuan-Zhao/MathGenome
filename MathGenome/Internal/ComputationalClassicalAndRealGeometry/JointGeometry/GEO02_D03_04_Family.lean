import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_06_Identities
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_04_Family
import Mathlib.Tactic.Ring

namespace JointGeometry.Groebner

open MvPolynomial
open scoped MonomialOrder

universe u

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin (n + 1)) K
local notation "G" => Specs.JointGeometry.Groebner.quadraticChain (n := n) (K := K)
local notation "H" => Specs.JointGeometry.Groebner.quadraticChainLexBasis (n := n) (K := K)

private noncomputable abbrev chainRelation (i : Fin n) : P :=
  X i.castSucc - X i.succ ^ 2

private noncomputable abbrev lexRelation (i : Fin n) : P :=
  X i.castSucc - X (Fin.last n) ^ (2 ^ (n - (i : ℕ)))

private theorem chainRelation_mem (i : Fin n) :
    chainRelation (K := K) i ∈ G :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

private theorem lexRelation_mem (i : Fin n) :
    lexRelation (K := K) i ∈ H :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

private theorem lastRelation (m : ℕ) :
    lexRelation (K := K) (Fin.last m) = chainRelation (Fin.last m) := by
  have hs : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last _
  change X (Fin.last m).castSucc - X (Fin.last (m + 1)) ^ (2 ^ (m + 1 - m)) =
    X (Fin.last m).castSucc - X (Fin.last m).succ ^ 2
  rw [hs, show m + 1 - m = 1 by omega, pow_one]

private theorem relationStep (i : Fin n) :
    lexRelation (K := K) i.castSucc =
      chainRelation i.castSucc +
        (X i.succ.castSucc + X (Fin.last (n + 1)) ^ (2 ^ (n - (i : ℕ)))) *
          lexRelation i.succ := by
  have hexp : n + 1 - (i : ℕ) = (n - (i : ℕ)) + 1 := by omega
  have hs : n + 1 - ((i : ℕ) + 1) = n - (i : ℕ) := by omega
  simp only [lexRelation, chainRelation, Fin.val_castSucc, Fin.val_succ, hexp, hs,
    Fin.castSucc_succ]
  rw [pow_succ (2 : ℕ), pow_mul]
  ring

private theorem span_chain_eq_span_basis :
    Ideal.span {g : P | g ∈ G} = Ideal.span {g : P | g ∈ H} := by
  cases n with
  | zero => simp [Specs.JointGeometry.Groebner.quadraticChain,
      Specs.JointGeometry.Groebner.quadraticChainLexBasis]
  | succ n =>
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro g hg
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
      clear hg
      change chainRelation i ∈ _
      induction i using Fin.lastCases with
      | last =>
        rw [← lastRelation]
        exact Ideal.subset_span (lexRelation_mem _)
      | cast i =>
        have h₁ : lexRelation i.castSucc ∈ Ideal.span {g : MvPolynomial (Fin (n + 2)) K |
            g ∈ Specs.JointGeometry.Groebner.quadraticChainLexBasis} :=
          Ideal.subset_span (lexRelation_mem i.castSucc)
        have h₂ : lexRelation i.succ ∈ Ideal.span {g : MvPolynomial (Fin (n + 2)) K |
            g ∈ Specs.JointGeometry.Groebner.quadraticChainLexBasis} :=
          Ideal.subset_span (lexRelation_mem i.succ)
        have hs := relationStep (K := K) i
        rw [eq_sub_of_add_eq (Eq.symm hs)]
        exact Ideal.sub_mem _ h₁ (Ideal.mul_mem_left _ _ h₂)
    · apply Ideal.span_le.mpr
      intro g hg
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
      clear hg
      change lexRelation i ∈ _
      induction i using Fin.reverseInduction with
      | last =>
        rw [lastRelation]
        exact Ideal.subset_span (chainRelation_mem _)
      | cast i ih =>
        rw [relationStep]
        exact Ideal.add_mem _ (Ideal.subset_span (chainRelation_mem _))
          (Ideal.mul_mem_left _ _ ih)

private theorem lex_X_pow_lt_X {a b : Fin (n + 1)} (hab : a < b) (e : ℕ) :
    MonomialOrder.lex.degree (X b ^ e : P) ≺[MonomialOrder.lex]
      MonomialOrder.lex.degree (X a : P) := by
  classical
  rw [X_pow_eq_monomial, MonomialOrder.degree_monomial, ite_eq_right one_ne_zero,
    MonomialOrder.degree_X, MonomialOrder.lex_lt_iff]
  refine ⟨a, fun j hj => ?_, ?_⟩
  · simp [(ne_of_lt hj).symm, (ne_of_lt (hj.trans hab)).symm]
  · simp [ne_of_gt hab]

private theorem lexRelation_degree (i : Fin n) :
    MonomialOrder.lex.degree (lexRelation (K := K) i) = Finsupp.single i.castSucc 1 := by
  rw [lexRelation, MonomialOrder.degree_sub_of_lt (lex_X_pow_lt_X (Fin.castSucc_lt_last i) _),
    MonomialOrder.degree_X]

private theorem lexRelation_monic (i : Fin n) :
    MonomialOrder.lex.leadingCoeff (lexRelation (K := K) i) = 1 := by
  rw [lexRelation, MonomialOrder.leadingCoeff_sub_of_lt (lex_X_pow_lt_X (Fin.castSucc_lt_last i) _),
    MonomialOrder.leadingCoeff_X]

private theorem distinct_leader_not_le {a b : Fin (n + 1)} (hab : a ≠ b) :
    ¬ (Finsupp.single b 1 : Fin (n + 1) →₀ ℕ) ≤ Finsupp.single a 1 := by
  intro h
  have hb := h b
  simp [hab] at hb

private theorem basis_reduced :
    isReducedGroebnerBasis MonomialOrder.lex (Ideal.span {g : P | g ∈ H}) H := by
  classical
  let m : MonomialOrder (Fin (n + 1)) := MonomialOrder.lex
  let B : List P := H
  let index : Fin B.length → Fin n := Fin.cast (by simp [B,
    Specs.JointGeometry.Groebner.quadraticChainLexBasis])
  have hget (i : Fin B.length) : B.get i = lexRelation (index i) :=
    List.get_ofFn _ _
  have hmonic (i : Fin B.length) : m.leadingCoeff (B.get i) = 1 := by
    rw [hget]
    exact lexRelation_monic _
  have hdegree (i : Fin B.length) : m.degree (B.get i) =
      Finsupp.single (index i).castSucc 1 := by
    rw [hget]
    exact lexRelation_degree _
  have hne {i j : Fin B.length} (hij : i ≠ j) : (index i).castSucc ≠ (index j).castSucc :=
    fun h => hij (Fin.ext (congrArg (fun a : Fin (n + 1) => a.val) h))
  have hGB := (buchberger_iff_boundedPairs m B hmonic).mpr (by
    intro i j
    by_cases hij : i = j
    · subst j
      refine ⟨0, ?_, ?_⟩
      · simp [Specs.JointGeometry.Groebner.criticalPolynomialValue,
          MonomialOrder.sPolynomial_self]
      · simp
    · refine ⟨_, productCriterion m B i j (hmonic i) (hmonic j) ?_⟩
      rw [hdegree, hdegree]
      ext a
      by_cases ha : a = (index i).castSucc
      · subst a
        simp [Finsupp.inf_apply, (hne hij).symm]
      · simp [Finsupp.inf_apply, Finsupp.single_apply, Ne.symm ha])
  change isReducedGroebnerBasis m (Ideal.span {g : P | g ∈ B}) B
  refine ⟨hGB, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact lexRelation_monic i
  · intro i j hij
    rw [hdegree, hdegree]
    exact distinct_leader_not_le (hne hij)
  · intro g hg a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    have hlead : m.leadingTerm (lexRelation (K := K) i) = X i.castSucc := by
      rw [MonomialOrder.leadingTerm, lexRelation_degree, lexRelation_monic, X]
    rw [hlead, show lexRelation (K := K) i - X i.castSucc =
        -(X (Fin.last n) ^ (2 ^ (n - (i : ℕ)))) by simp [lexRelation],
      support_neg, X_pow_eq_monomial, support_monomial, ite_eq_right one_ne_zero,
      Finset.mem_singleton] at ha
    change monomial a (1 : K) ∉ initialIdeal m _
    have hinit : leadingMonomialIdeal m B = initialIdeal m (Ideal.span {g : P | g ∈ B}) := hGB.2
    rw [← hinit, monomial_mem_leadingMonomialIdeal_iff]
    rintro ⟨j, hj⟩
    rw [hdegree, ha] at hj
    have hj' := hj (index j).castSucc
    simp at hj'

private theorem degree_X_sub_X_pow {a b : Fin (n + 1)} (hab : a ≠ b)
    {e : ℕ} (he : 1 ≤ e) : totalDegree (X a - X b ^ e : P) = e := by
  classical
  apply le_antisymm
  · exact (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_X_pow, max_eq_right he])
  · have hne : Finsupp.single b e ≠ (Finsupp.single a 1 : Fin (n + 1) →₀ ℕ) := by
      intro h
      have ha := congrArg (fun z : Fin (n + 1) →₀ ℕ => z a) h
      simp [Ne.symm hab] at ha
    have hs : Finsupp.single b e ∈ (X a - X b ^ e : P).support := by
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_X_pow]
      simp [Ne.symm hne]
    simpa using le_totalDegree hs

/-- The triangular quadratic input has a lex reduced basis of maximum degree
`2 ^ n` in `n + 1` variables. -/
theorem quadraticChainFamily (hn : 0 < n) :
    let I := Ideal.span {g : P | g ∈ G}
    I = Ideal.span {g : P | g ∈ H} ∧
      isReducedGroebnerBasis MonomialOrder.lex I H ∧
      (∀ g ∈ G, totalDegree g = 2) ∧
      (∀ h ∈ H, totalDegree h ≤ 2 ^ n) ∧
      ∃ h ∈ H, totalDegree h = 2 ^ n := by
  dsimp only
  have hdeg (i : Fin n) : totalDegree (lexRelation (K := K) i) = 2 ^ (n - (i : ℕ)) :=
    degree_X_sub_X_pow (ne_of_lt (Fin.castSucc_lt_last i))
      (Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
  refine ⟨span_chain_eq_span_basis, ?_, ?_, ?_, ?_⟩
  · rw [span_chain_eq_span_basis]
    exact basis_reduced
  · intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact degree_X_sub_X_pow (ne_of_lt Fin.castSucc_lt_succ) (by decide)
  · intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact (hdeg i).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  · let i : Fin n := ⟨0, hn⟩
    exact ⟨lexRelation i, lexRelation_mem i, by simpa [i] using hdeg i⟩

end JointGeometry.Groebner
