import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Generation, minimality and evaluation of finite positivity certificates. -/

namespace JointGeometry.GEO13

open scoped BigOperators

section Ring

variable {A : Type*} [CommRing A]

private theorem sum_mem_of_closed {S : Set A} (h0 : (0 : A) ∈ S)
    (hadd : ∀ ⦃a b : A⦄, a ∈ S → b ∈ S → a + b ∈ S)
    {ι : Type*} (s : Finset ι) (f : ι → A) (hf : ∀ i ∈ s, f i ∈ S) :
    (∑ i ∈ s, f i) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hadd (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem sq_mem_sumOfSquares (a : A) : a ^ 2 ∈ sumOfSquares A :=
  ⟨1, fun _ => a, by simp⟩

theorem zero_mem_sumOfSquares : (0 : A) ∈ sumOfSquares A :=
  ⟨0, Fin.elim0, by simp⟩

theorem one_mem_sumOfSquares : (1 : A) ∈ sumOfSquares A := by
  simpa using sq_mem_sumOfSquares (1 : A)

private theorem sum_sq_mem_sumOfSquares {ι : Type*} [Fintype ι] (f : ι → A) :
    (∑ i, f i ^ 2) ∈ sumOfSquares A := by
  let e := Fintype.equivFin ι
  refine ⟨_, fun i => f (e.symm i), ?_⟩
  simpa using e.sum_comp (fun i => f (e.symm i) ^ 2)

theorem add_mem_sumOfSquares ⦃a b : A⦄ (ha : a ∈ sumOfSquares A)
    (hb : b ∈ sumOfSquares A) : a + b ∈ sumOfSquares A := by
  obtain ⟨m, p, rfl⟩ := ha
  obtain ⟨n, q, rfl⟩ := hb
  simpa [Fintype.sum_sum_type] using sum_sq_mem_sumOfSquares (Sum.elim p q)

theorem sq_mul_mem_sumOfSquares (p : A) {a : A} (ha : a ∈ sumOfSquares A) :
    p ^ 2 * a ∈ sumOfSquares A := by
  obtain ⟨m, q, rfl⟩ := ha
  exact ⟨m, fun i => p * q i, by simp [Finset.mul_sum, mul_pow]⟩

theorem mul_mem_sumOfSquares ⦃a b : A⦄ (ha : a ∈ sumOfSquares A)
    (hb : b ∈ sumOfSquares A) : a * b ∈ sumOfSquares A := by
  obtain ⟨m, p, rfl⟩ := ha
  rw [Finset.sum_mul]
  exact sum_mem_of_closed zero_mem_sumOfSquares add_mem_sumOfSquares _ _
    (fun i _ => sq_mul_mem_sumOfSquares (p i) hb)

theorem isPreordering_sumOfSquares : IsPreordering (sumOfSquares A) :=
  ⟨sq_mem_sumOfSquares, add_mem_sumOfSquares, mul_mem_sumOfSquares⟩

theorem IsPreordering.toIsQuadraticModule {P : Set A} (hP : IsPreordering P) :
    IsQuadraticModule P :=
  ⟨by simpa using hP.1 (1 : A), hP.2.1, fun p _ ha => hP.2.2 (hP.1 p) ha⟩

theorem IsQuadraticModule.zero_mem {M : Set A} (hM : IsQuadraticModule M) :
    (0 : A) ∈ M := by
  simpa using hM.2.2 0 hM.1

theorem IsQuadraticModule.sumOfSquares_mul_mem {M : Set A} (hM : IsQuadraticModule M)
    {a b : A} (ha : a ∈ sumOfSquares A) (hb : b ∈ M) : a * b ∈ M := by
  obtain ⟨m, q, rfl⟩ := ha
  rw [Finset.sum_mul]
  exact sum_mem_of_closed hM.zero_mem hM.2.1 _ _ (fun i _ => hM.2.2 (q i) hb)

theorem IsQuadraticModule.sumOfSquares_subset {M : Set A} (hM : IsQuadraticModule M) :
    sumOfSquares A ⊆ M := by
  intro a ha
  simpa using hM.sumOfSquares_mul_mem ha hM.1

variable {k : ℕ} (g : Fin k → A)

theorem sumOfSquares_subset_generatedQuadraticModule :
    sumOfSquares A ⊆ generatedQuadraticModule g := by
  intro a ha
  exact ⟨a, ha, fun _ => 0, fun _ => zero_mem_sumOfSquares, by simp⟩

theorem sumOfSquares_mul_mem_generatedQuadraticModule (i : Fin k) {a : A}
    (ha : a ∈ sumOfSquares A) : a * g i ∈ generatedQuadraticModule g := by
  classical
  refine ⟨0, zero_mem_sumOfSquares, fun j => if j = i then a else 0, ?_, ?_⟩
  · intro j
    change (if j = i then a else 0) ∈ sumOfSquares A
    split
    · exact ha
    · exact zero_mem_sumOfSquares
  · rw [zero_add, Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi]
    · simp

theorem generatedQuadraticModule_isLeast :
    IsLeast {M : Set A | IsQuadraticModule M ∧ Set.range g ⊆ M}
      (generatedQuadraticModule g) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact sumOfSquares_subset_generatedQuadraticModule g one_mem_sumOfSquares
  · rintro a b ⟨p, hp, σ, hσ, rfl⟩ ⟨q, hq, τ, hτ, rfl⟩
    refine ⟨p + q, add_mem_sumOfSquares hp hq, fun i => σ i + τ i,
      fun i => add_mem_sumOfSquares (hσ i) (hτ i), ?_⟩
    simp only [add_mul, Finset.sum_add_distrib]
    ac_rfl
  · rintro p a ⟨q, hq, σ, hσ, rfl⟩
    refine ⟨p ^ 2 * q, sq_mul_mem_sumOfSquares p hq, fun i => p ^ 2 * σ i,
      fun i => sq_mul_mem_sumOfSquares p (hσ i), ?_⟩
    simp only [mul_add, Finset.mul_sum, mul_assoc]
  · rintro _ ⟨i, rfl⟩
    simpa using sumOfSquares_mul_mem_generatedQuadraticModule g i one_mem_sumOfSquares
  · intro M hM a ha
    obtain ⟨hc, hg⟩ := hM
    obtain ⟨p, hp, σ, hσ, rfl⟩ := ha
    exact hc.2.1 (hc.sumOfSquares_subset hp)
      (sum_mem_of_closed hc.zero_mem hc.2.1 _ _
        (fun i _ => hc.sumOfSquares_mul_mem (hσ i) (hg ⟨i, rfl⟩)))

theorem sumOfSquares_mul_prod_mem_generatedPreordering (s : Finset (Fin k)) {a : A}
    (ha : a ∈ sumOfSquares A) : a * (∏ i ∈ s, g i) ∈ generatedPreordering g := by
  classical
  refine ⟨fun t => if t = s then a else 0, ?_, ?_⟩
  · intro t
    change (if t = s then a else 0) ∈ sumOfSquares A
    split
    · exact ha
    · exact zero_mem_sumOfSquares
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hbs
      simp [hbs]
    · simp

theorem sumOfSquares_subset_generatedPreordering : sumOfSquares A ⊆ generatedPreordering g := by
  intro a ha
  simpa using sumOfSquares_mul_prod_mem_generatedPreordering g ∅ ha

private theorem add_mem_generatedPreordering ⦃a b : A⦄
    (ha : a ∈ generatedPreordering g) (hb : b ∈ generatedPreordering g) :
    a + b ∈ generatedPreordering g := by
  obtain ⟨σ, hσ, rfl⟩ := ha
  obtain ⟨τ, hτ, rfl⟩ := hb
  exact ⟨fun s => σ s + τ s, fun s => add_mem_sumOfSquares (hσ s) (hτ s),
    by simp only [add_mul, Finset.sum_add_distrib]⟩

private theorem mul_squarefree_terms_mem (s t : Finset (Fin k)) {a b : A}
    (ha : a ∈ sumOfSquares A) (hb : b ∈ sumOfSquares A) :
    (a * ∏ i ∈ s, g i) * (b * ∏ i ∈ t, g i) ∈ generatedPreordering g := by
  have hprod := Finset.prod_union_inter (s₁ := s) (s₂ := t) (f := g)
  have hsplit := Finset.prod_sdiff (f := g) (Finset.inter_subset_union (s := s) (t := t))
  have heq : (a * ∏ i ∈ s, g i) * (b * ∏ i ∈ t, g i) =
      ((∏ i ∈ s ∩ t, g i) ^ 2 * (a * b)) * ∏ i ∈ (s ∪ t) \ (s ∩ t), g i := by
    calc
      _ = (a * b) * ((∏ i ∈ s, g i) * ∏ i ∈ t, g i) := by ac_rfl
      _ = _ := by rw [← hprod, ← hsplit]; ring
  rw [heq]
  exact sumOfSquares_mul_prod_mem_generatedPreordering g _
    (sq_mul_mem_sumOfSquares _ (mul_mem_sumOfSquares ha hb))

theorem generatedPreordering_isLeast :
    IsLeast {P : Set A | IsPreordering P ∧ Set.range g ⊆ P} (generatedPreordering g) := by
  refine ⟨⟨⟨?_, add_mem_generatedPreordering g, ?_⟩, ?_⟩, ?_⟩
  · exact fun a => sumOfSquares_subset_generatedPreordering g (sq_mem_sumOfSquares a)
  · rintro a b ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
    have h0 := sumOfSquares_subset_generatedPreordering g zero_mem_sumOfSquares
    rw [Finset.sum_mul]
    refine sum_mem_of_closed h0 (add_mem_generatedPreordering g) _ _ fun s _ => ?_
    rw [Finset.mul_sum]
    exact sum_mem_of_closed h0 (add_mem_generatedPreordering g) _ _
      (fun t _ => mul_squarefree_terms_mem g s t (hσ s) (hτ t))
  · rintro _ ⟨i, rfl⟩
    simpa using sumOfSquares_mul_prod_mem_generatedPreordering g {i} one_mem_sumOfSquares
  · intro P hP a ha
    obtain ⟨hc, hg⟩ := hP
    obtain ⟨σ, hσ, rfl⟩ := ha
    have hq := hc.toIsQuadraticModule
    refine sum_mem_of_closed hq.zero_mem hc.2.1 _ _ fun s hs => ?_
    clear hs
    refine hc.2.2 (hq.sumOfSquares_subset (hσ s)) ?_
    induction s using Finset.cons_induction with
    | empty => simpa using hq.1
    | cons i s hi ih =>
      rw [Finset.prod_cons]
      exact hc.2.2 (hg ⟨i, rfl⟩) ih

theorem generatedPreordering_empty (g : Fin 0 → A) :
    generatedPreordering g = sumOfSquares A := by
  apply Set.Subset.antisymm _ (sumOfSquares_subset_generatedPreordering g)
  exact (generatedPreordering_isLeast g).2
    ⟨isPreordering_sumOfSquares, by rintro _ ⟨i, _⟩; exact Fin.elim0 i⟩

theorem generatedPreordering_eq_quadraticModule_products {k m : ℕ} (g : Fin k → A)
    (e : Fin m ≃ {s : Finset (Fin k) // s.Nonempty}) :
    generatedPreordering g = generatedQuadraticModule (fun j => ∏ i ∈ (e j).val, g i) := by
  let products := fun j => ∏ i ∈ (e j).val, g i
  have hM : IsQuadraticModule (generatedQuadraticModule products) :=
    (generatedQuadraticModule_isLeast products).1.1
  apply Set.Subset.antisymm
  · rintro a ⟨σ, hσ, rfl⟩
    refine sum_mem_of_closed hM.zero_mem hM.2.1 _ _ fun s _ => ?_
    by_cases hs : s.Nonempty
    · have hj : products (e.symm ⟨s, hs⟩) ∈ generatedQuadraticModule products :=
        (generatedQuadraticModule_isLeast products).1.2 ⟨_, rfl⟩
      exact hM.sumOfSquares_mul_mem (hσ s) (by simpa [products] using hj)
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simpa [he] using hM.sumOfSquares_subset (hσ s)
  · have hT : IsPreordering (generatedPreordering g) := (generatedPreordering_isLeast g).1.1
    apply (generatedQuadraticModule_isLeast products).2
    refine ⟨hT.toIsQuadraticModule, ?_⟩
    rintro x ⟨j, rfl⟩
    simpa [products] using
      sumOfSquares_mul_prod_mem_generatedPreordering g (e j).val one_mem_sumOfSquares

theorem adjoin_preordering_isLeast {P : Set A} (hP : IsPreordering P) (a : A) :
    IsLeast {Q : Set A | IsPreordering Q ∧ insert a P ⊆ Q}
      {x : A | ∃ p ∈ P, ∃ q ∈ P, x = p + a * q} := by
  have h0 : (0 : A) ∈ P := hP.toIsQuadraticModule.zero_mem
  have h1 : (1 : A) ∈ P := hP.toIsQuadraticModule.1
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro p
    exact ⟨p ^ 2, hP.1 p, 0, h0, by simp⟩
  · rintro _ _ ⟨p, hp, q, hq, rfl⟩ ⟨r, hr, s, hs, rfl⟩
    exact ⟨p + r, hP.2.1 hp hr, q + s, hP.2.1 hq hs, by ring⟩
  · rintro _ _ ⟨p, hp, q, hq, rfl⟩ ⟨r, hr, s, hs, rfl⟩
    refine ⟨p * r + a ^ 2 * (q * s), hP.2.1 (hP.2.2 hp hr) (hP.2.2 (hP.1 a) (hP.2.2 hq hs)),
      p * s + q * r, hP.2.1 (hP.2.2 hp hs) (hP.2.2 hq hr), by ring⟩
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨0, h0, 1, h1, by simp⟩
    · exact ⟨x, hx, 0, h0, by simp⟩
  · rintro Q ⟨hQ, hPQ⟩ _ ⟨p, hp, q, hq, rfl⟩
    exact hQ.2.1 (hPQ (Set.mem_insert_of_mem _ hp))
      (hQ.2.2 (hPQ (Set.mem_insert _ _)) (hPQ (Set.mem_insert_of_mem _ hq)))

end Ring

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) R)

private theorem eval_nonneg_isPreordering (x : Fin n → R) :
    IsPreordering {f : MvPolynomial (Fin n) R | 0 ≤ MvPolynomial.eval x f} := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    change 0 ≤ MvPolynomial.eval x (f ^ 2)
    rw [map_pow]
    exact sq_nonneg _
  · intro f h hf hh
    change 0 ≤ MvPolynomial.eval x (f + h)
    rw [map_add]
    exact add_nonneg hf hh
  · intro f h hf hh
    change 0 ≤ MvPolynomial.eval x (f * h)
    rw [map_mul]
    exact mul_nonneg hf hh

theorem eval_nonneg_of_mem_generatedPreordering {x : Fin n → R} {f : MvPolynomial (Fin n) R}
    (hx : x ∈ basicClosedSet g) (hf : f ∈ generatedPreordering g) :
    0 ≤ MvPolynomial.eval x f := by
  refine (generatedPreordering_isLeast g).2 ⟨eval_nonneg_isPreordering x, ?_⟩ hf
  rintro _ ⟨i, rfl⟩
  exact hx i

theorem eval_nonneg_of_mem_generatedQuadraticModule {x : Fin n → R} {f : MvPolynomial (Fin n) R}
    (hx : x ∈ basicClosedSet g) (hf : f ∈ generatedQuadraticModule g) :
    0 ≤ MvPolynomial.eval x f := by
  refine (generatedQuadraticModule_isLeast g).2
    ⟨(eval_nonneg_isPreordering x).toIsQuadraticModule, ?_⟩ hf
  rintro _ ⟨i, rfl⟩
  exact hx i

theorem basicClosedSet_products {k m : ℕ} (g : Fin k → MvPolynomial (Fin n) R)
    (e : Fin m ≃ {s : Finset (Fin k) // s.Nonempty}) :
    basicClosedSet (fun j => ∏ i ∈ (e j).val, g i) = basicClosedSet g := by
  ext x
  constructor
  · intro hx i
    have hi := hx (e.symm ⟨{i}, Finset.singleton_nonempty i⟩)
    simpa using hi
  · intro hx j
    change 0 ≤ MvPolynomial.eval x (∏ i ∈ (e j).val, g i)
    rw [map_prod]
    exact Finset.prod_nonneg (fun i _ => hx i)

end OrderedField

end JointGeometry.GEO13
