import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_WordDefs
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Operations

namespace JointGeometry.Word

open Relation

variable {σ : Type*} {rules : List (Word σ × Word σ)} {x y : Word σ}

private theorem binomial_mem_of_step (h : Step rules x y) :
    binomial (x, y) ∈ ruleIdeal rules := by
  obtain ⟨r, hr, a, h | h⟩ := h
  all_goals
    have hg : binomial r ∈ ruleIdeal rules :=
      Ideal.subset_span ⟨r, hr, rfl⟩
    have hm := Ideal.mul_mem_left (ruleIdeal rules) (monomial a) hg
    change monomial a * (monomial r.1 - monomial r.2) ∈ ruleIdeal rules at hm
    rw [mul_sub] at hm
    simp only [monomial, Specs.JointGeometry.WordDefs.monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, add_comm a] at hm
    rcases h with ⟨rfl, rfl⟩
    change monomial _ - monomial _ ∈ ruleIdeal rules
  · exact hm
  · rw [← neg_sub]
    exact (ruleIdeal rules).neg_mem hm

private theorem binomial_mem_of_path {vertices : List (Word σ)}
    (h : Path rules x y vertices) : binomial (x, y) ∈ ruleIdeal rules := by
  induction vertices generalizing x with
  | nil => cases h.1
  | cons a rest ih =>
    have hx : a = x := Option.some.inj h.1
    subst x
    cases rest with
    | nil =>
      have hy : a = y := Option.some.inj h.2.1
      subst y
      change monomial a - monomial a ∈ ruleIdeal rules
      rw [sub_self]
      exact (ruleIdeal rules).zero_mem
    | cons b rest =>
      have hc := List.isChain_cons_cons.mp h.2.2
      have hab := binomial_mem_of_step hc.1
      have hby := ih ⟨rfl, h.2.1, hc.2⟩
      have hsum := (ruleIdeal rules).add_mem hab hby
      change (monomial a - monomial b) + (monomial b - monomial y) ∈ ruleIdeal rules at hsum
      rw [sub_add_sub_cancel] at hsum
      exact hsum

private theorem length_add (a b : Word σ) : length (a + b) = length a + length b := by
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private def restrictedStep (rules : List (Word σ × Word σ)) (P : Word σ → Prop)
    (a b : Word σ) : Prop :=
  Step rules a b ∧ P a ∧ P b

private theorem restrictedStep_symm {P : Word σ → Prop} {a b : Word σ}
    (h : restrictedStep rules P a b) : restrictedStep rules P b a := by
  obtain ⟨⟨r, hr, w, hw⟩, ha, hb⟩ := h
  exact ⟨⟨r, hr, w, hw.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩, hb, ha⟩

private theorem path_of_reach {P : Word σ → Prop}
    (h : ReflTransGen (restrictedStep rules P) x y) (hx : P x) :
    ∃ vertices, Path rules x y vertices ∧ ∀ w ∈ vertices, P w := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[y], ⟨rfl, rfl, List.IsChain.singleton y⟩, by simpa⟩
  | @head a b hab _ ih =>
    obtain ⟨vertices, hp, hP⟩ := ih hab.2.2
    cases vertices with
    | nil => cases hp.1
    | cons c rest =>
      have hcb : c = b := Option.some.inj hp.1
      subst c
      exact ⟨a :: b :: rest, ⟨rfl, hp.2.1, hp.2.2.cons_cons hab.1⟩, by
        simpa only [List.forall_mem_cons] using And.intro hx hP⟩

/-- The sum of the coefficients in the component of the initial word detects
whether the other endpoint is reachable. -/
private theorem reach_of_representation {P : Word σ → Prop}
    (h : Fin rules.length → MvPolynomial σ ℚ)
    (hP : ∀ j (a : Word σ), a ∈ (h j).support →
      P ((rules.get j).1 + a) ∧ P ((rules.get j).2 + a))
    (heq : binomial (x, y) = ∑ j, h j * binomial (rules.get j)) :
    ReflTransGen (restrictedStep rules P) x y := by
  classical
  let reachable := ReflTransGen (restrictedStep rules P) x
  let weight : Word σ → ℚ := fun w => if reachable w then 1 else 0
  let componentSum : MvPolynomial σ ℚ →ₗ[ℚ] ℚ :=
    (Finsupp.linearCombination ℚ weight).comp (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have hmono (a : Word σ) (c : ℚ) :
      componentSum (MvPolynomial.monomial a c) = c * weight a := by
    change Finsupp.linearCombination ℚ weight (Finsupp.single a c) = _
    exact Finsupp.linearCombination_single (v := weight) ℚ c a
  have hcancel (j : Fin rules.length) :
      componentSum (h j * binomial (rules.get j)) = 0 := by
    conv_lhs => rw [(h j).as_sum]
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro a ha
    let r := rules.get j
    obtain ⟨h₁, h₂⟩ := hP j a ha
    have he : restrictedStep rules P (r.1 + a) (r.2 + a) :=
      ⟨⟨r, List.get_mem rules j, a, Or.inl ⟨rfl, rfl⟩⟩, h₁, h₂⟩
    have hw : weight (r.1 + a) = weight (r.2 + a) := by
      have hequiv : reachable (r.1 + a) ↔ reachable (r.2 + a) :=
        ⟨fun hh => hh.tail he, fun hh => hh.tail (restrictedStep_symm he)⟩
      simp only [weight, hequiv]
    change componentSum (MvPolynomial.monomial a ((h j).coeff a) *
      (MvPolynomial.monomial r.1 1 - MvPolynomial.monomial r.2 1)) = 0
    rw [mul_sub, map_sub]
    simp only [MvPolynomial.monomial_mul_monomial, mul_one, add_comm a, hmono, hw, sub_self]
  by_contra hy
  have hx : reachable x := ReflTransGen.refl
  have hz := congrArg componentSum heq
  change componentSum (MvPolynomial.monomial x 1 - MvPolynomial.monomial y 1) =
    componentSum (∑ j, h j * binomial (rules.get j)) at hz
  rw [map_sum, Finset.sum_eq_zero (fun j _ => hcancel j), map_sub, hmono, hmono] at hz
  simp [weight, hx, show ¬ reachable y from hy] at hz

/-- Membership in the ideal of rule binomials is equivalent to joining. -/
theorem binomial_mem_ruleIdeal_iff_joined (rules : List (Word σ × Word σ)) (x y : Word σ) :
    binomial (x, y) ∈ ruleIdeal rules ↔ Joined rules x y := by
  constructor
  · intro hm
    have hrange : (binomial '' {r | r ∈ rules}) =
        Set.range (fun j : Fin rules.length => binomial (rules.get j)) := by
      ext p
      constructor
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨rules.get j, List.get_mem rules j, rfl⟩
    change binomial (x, y) ∈ Ideal.span (binomial '' {r | r ∈ rules}) at hm
    rw [hrange] at hm
    obtain ⟨h, heq⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
    have reach := reach_of_representation (P := fun _ => True) h
      (fun _ _ _ => ⟨trivial, trivial⟩) heq.symm
    obtain ⟨vertices, hp, _⟩ := path_of_reach reach trivial
    exact ⟨vertices, hp⟩
  · rintro ⟨vertices, hp⟩
    exact binomial_mem_of_path hp

/-- Bounds on the multiplier degrees and rule lengths bound every word on a
joining path between distinct endpoints. -/
theorem bounded_path_of_representation (rules : List (Word σ × Word σ))
    (x y : Word σ) (D d : ℕ) (h : Fin rules.length → MvPolynomial σ ℚ)
    (hr : ∀ r ∈ rules, length r.1 ≤ d ∧ length r.2 ≤ d)
    (hh : ∀ j, (h j).totalDegree ≤ D)
    (heq : binomial (x, y) = ∑ j, h j * binomial (rules.get j))
    (hne : x ≠ y) :
    ∃ vertices, Path rules x y vertices ∧ ∀ w ∈ vertices, length w ≤ D + d := by
  have reach := reach_of_representation (P := fun w => length w ≤ D + d) h
    (fun j a ha => by
      obtain ⟨h₁, h₂⟩ := hr (rules.get j) (List.get_mem rules j)
      have hl : length a ≤ D := (MvPolynomial.le_totalDegree ha).trans (hh j)
      simpa only [length_add, add_comm D d] using
        And.intro (Nat.add_le_add h₁ hl) (Nat.add_le_add h₂ hl)) heq
  obtain ⟨_, hfirst, _⟩ := reach.cases_head.resolve_left hne
  exact path_of_reach reach hfirst.2.1

end JointGeometry.Word
