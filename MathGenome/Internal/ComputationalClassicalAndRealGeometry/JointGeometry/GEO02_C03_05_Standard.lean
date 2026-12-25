import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_05_Standard

/-! # The standard monomial basis and its finite enumeration -/

universe u v

namespace JointGeometry.Groebner

open MvPolynomial
open scoped BigOperators

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin n) K
local notation "E" => Fin n →₀ ℕ

abbrev standardExponents (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal P) : Set E :=
  Specs.JointGeometry.Groebner.standardExponentsValue m I
abbrev leaderBoxBound := @Specs.JointGeometry.Groebner.leaderBoxBoundValue
abbrev enumerateStandardExponents := @Specs.JointGeometry.Groebner.enumerateStandardExponentsValue

variable (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) (G : List (MvPolynomial (Fin n) K))

private theorem monomial_mem_initial_iff (hG : isGroebnerBasis m I G) (a : E) :
    monomial a (1 : K) ∈ initialIdeal m I ↔ ∃ k : Fin G.length, m.degree (G.get k) ≤ a :=
  by
    have he : leadingMonomialIdeal m G = initialIdeal m I := hG.2
    rw [← he]
    exact monomial_mem_leadingMonomialIdeal_iff m G a

private theorem standardSupport_iff (hG : isGroebnerBasis m I G) (f : P) :
    hasIndivisibleSupport m G f ↔ ∀ a ∈ f.support, a ∈ standardExponents m I := by
  simp only [hasIndivisibleSupport, Specs.JointGeometry.Groebner.hasIndivisibleSupportValue,
    standardExponents, Specs.JointGeometry.Groebner.standardExponentsValue, Set.mem_ofPred_eq,
    monomial_mem_initial_iff m I G hG, not_exists]

private theorem monomial_eq_smul (a : E) (c : K) :
    monomial a c = c • monomial a (1 : K) := by
  rw [smul_monomial, smul_eq_mul, mul_one]

/-- The classes of standard monomials form a basis, with no finiteness hypothesis. -/
theorem existsStandardMonomialBasis (hG : isGroebnerBasis m I G) :
    ∃ b : Module.Basis (standardExponents m I) K (P ⧸ I),
      ∀ a : standardExponents m I, b a = Ideal.Quotient.mk I (monomial a.1 (1 : K)) := by
  classical
  let q := Ideal.Quotient.mkₐ K I
  let w : standardExponents m I → P ⧸ I := fun a => q (monomial a.1 (1 : K))
  have hq (a : E) (c : K) : q (monomial a c) = c • q (monomial a (1 : K)) := by
    rw [monomial_eq_smul, map_smul]
  have hind : LinearIndependent K w := by
    apply linearIndependent_iff'.2
    intro s c hc a ha
    let f : P := ∑ j ∈ s, monomial j.1 (c j)
    have hf : f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (show q f = 0 from
      calc
        q f = ∑ j ∈ s, q (monomial j.1 (c j)) := map_sum q _ _
        _ = ∑ j ∈ s, c j • w j := Finset.sum_congr rfl fun j _ => hq j.1 (c j)
        _ = 0 := hc)
    have hs : ∀ d ∈ f.support, d ∈ standardExponents m I := by
      intro d hd
      by_contra h
      apply (mem_support_iff.mp hd)
      rw [coeff_sum]
      apply Finset.sum_eq_zero
      intro j _
      have hne : j.1 ≠ d := fun he => h (he ▸ j.2)
      simp [coeff_monomial, hne]
    have hz := eq_zero_of_mem_of_indivisibleSupport m I G hG hf
      ((standardSupport_iff m I G hG f).2 hs)
    have hcoeff : f.coeff a.1 = c a := by
      rw [coeff_sum, Finset.sum_eq_single a]
      · simp [coeff_monomial]
      · intro j _ hja
        have hne : j.1 ≠ a.1 := fun he => hja (Subtype.ext he)
        simp [coeff_monomial, hne]
      · exact fun h => (h ha).elim
    simpa [hz] using hcoeff.symm
  have hspan : ⊤ ≤ Submodule.span K (Set.range w) := by
    intro z _
    obtain ⟨r, ⟨hr, hs⟩, _⟩ := existsUniqueNormalForm m I G hG z
    have hstd := (standardSupport_iff m I G hG r).1 hs
    change q r = z at hr
    rw [← hr, r.as_sum, map_sum]
    apply Submodule.sum_mem
    intro a ha
    rw [hq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, hstd a ha⟩, rfl⟩)
  exact ⟨Module.Basis.mk hind hspan, Module.Basis.mk_apply _ _⟩

/-- The quotient is finite-dimensional precisely when every variable has a
positive pure power in the initial ideal. -/
theorem finiteDimensional_iff_purePowers (hG : isGroebnerBasis m I G) :
    FiniteDimensional K (P ⧸ I) ↔
      ∀ i : Fin n, ∃ e : ℕ, 0 < e ∧ (X i : P) ^ e ∈ initialIdeal m I := by
  classical
  obtain ⟨b, _⟩ := existsStandardMonomialBasis m I G hG
  simp only [X_pow_eq_monomial]
  constructor
  · intro hfinite i
    by_contra! h
    let f : ℕ → standardExponents m I := fun k =>
      ⟨Finsupp.single i (k + 1), h (k + 1) (Nat.zero_lt_succ k)⟩
    have : Finite (standardExponents m I) := Module.Finite.finite_basis b
    have : Finite ℕ := Finite.of_injective f (by
      intro a d he
      have he' := congrArg (fun x : standardExponents m I => x.1 i) he
      simpa [f] using he')
    exact not_finite ℕ
  · intro h
    choose e _ hp using h
    have hb (a : standardExponents m I) (i : Fin n) : a.1 i < e i := by
      apply lt_of_not_ge
      intro ha
      obtain ⟨j, hj⟩ := (monomial_mem_initial_iff m I G hG _).1 (hp i)
      exact a.2 ((monomial_mem_initial_iff m I G hG _).2
        ⟨j, hj.trans (Finsupp.single_le_iff.2 ha)⟩)
    have : Finite (standardExponents m I) :=
      Finite.of_injective (fun a i => (⟨a.1 i, hb a i⟩ : Fin (e i))) (by
        intro a d he
        exact Subtype.ext (Finsupp.ext fun i => congrArg (fun f => (f i).val) he))
    exact b.finiteDimensional_of_finite

/-- The unit ideal is detected by a constant leader and has the empty basis. -/
theorem unitIdeal_standardMonomials (hG : isGroebnerBasis m I G) :
    (I = ⊤ ↔ ∃ g ∈ G, m.degree g = 0) ∧
    (I = ⊤ → IsEmpty (standardExponents m I) ∧ Subsingleton (P ⧸ I)) := by
  have h1 (h : I = ⊤) : monomial (0 : E) (1 : K) ∈ initialIdeal m I := by
    apply Ideal.subset_span
    refine ⟨1, h ▸ Submodule.mem_top, one_ne_zero, ?_⟩
    simp [Specs.JointGeometry.Groebner.leadingMonomialValue]
  constructor
  · constructor
    · intro h
      obtain ⟨j, hj⟩ := (monomial_mem_initial_iff m I G hG 0).1 (h1 h)
      exact ⟨_, G.get_mem j, le_antisymm hj zero_le⟩
    · rintro ⟨g, hg, hd⟩
      have hc := m.leadingCoeff_ne_zero_iff.mpr (hG.1 g hg).1
      have hm := (hG.1 g hg).2
      rw [m.eq_C_of_degree_eq_zero hd] at hm
      apply I.eq_top_iff_one.mpr
      simpa [← map_mul, hc] using I.mul_mem_left (C (m.leadingCoeff g)⁻¹) hm
  · intro h
    have hinit : initialIdeal m I = ⊤ := (initialIdeal m I).eq_top_iff_one.mpr (by simpa using h1 h)
    refine ⟨⟨fun a => a.2 ?_⟩, ?_⟩
    · change monomial a.1 (1 : K) ∈ initialIdeal m I
      rw [hinit]
      exact Submodule.mem_top
    · constructor
      intro a b
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq.mpr (h ▸ Submodule.mem_top)

private noncomputable abbrev leaderExponents : List (Fin n → ℕ) :=
  G.map fun g i => m.degree g i

private abbrev leaderDivides := @Specs.JointGeometry.Groebner.leaderDividesValue

private theorem leaderDivides_iff (hG : isGroebnerBasis m I G) (a : E) :
    leaderDivides (leaderExponents m G) (fun i => a i) = true ↔
      monomial a (1 : K) ∈ initialIdeal m I := by
  rw [monomial_mem_initial_iff m I G hG]
  simp only [leaderDivides, Specs.JointGeometry.Groebner.leaderDividesValue,
    List.any_eq_true, leaderExponents, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, h⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hg
    exact ⟨k, Finsupp.le_def.mpr h⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, ⟨_, G.get_mem k, rfl⟩, Finsupp.le_def.mp hk⟩

private theorem leaderBoxBound_pos (L : List (Fin n → ℕ)) : 0 < leaderBoxBound L :=
  Nat.zero_lt_succ _

private theorem apply_lt_leaderBoxBound (L : List (Fin n → ℕ))
    {d : Fin n → ℕ} (hd : d ∈ L) (i : Fin n) : d i < leaderBoxBound L := by
  have h1 : d i ≤ Finset.univ.sup d := Finset.le_sup (Finset.mem_univ i)
  have h2 : Finset.univ.sup d ≤ L.toFinset.sup (fun d => Finset.univ.sup d) :=
    Finset.le_sup (List.mem_toFinset.mpr hd)
  exact Nat.lt_succ_of_le (h1.trans h2)

private theorem powerTest_iff (hG : isGroebnerBasis m I G) (i : Fin n) :
    leaderDivides (leaderExponents m G)
      (fun j => if j = i then leaderBoxBound (leaderExponents m G) else 0) = true ↔
      (X i : P) ^ leaderBoxBound (leaderExponents m G) ∈ initialIdeal m I := by
  rw [X_pow_eq_monomial, ← leaderDivides_iff m I G hG]
  simp only [Finsupp.single_apply, eq_comm]

private theorem finiteDimensional_iff_powerTest (hG : isGroebnerBasis m I G) :
    FiniteDimensional K (P ⧸ I) ↔
      ∀ i : Fin n, leaderDivides (leaderExponents m G)
        (fun j => if j = i then leaderBoxBound (leaderExponents m G) else 0) = true := by
  simp only [powerTest_iff m I G hG, finiteDimensional_iff_purePowers m I G hG, X_pow_eq_monomial]
  constructor
  · intro h i
    obtain ⟨e, _, he⟩ := h i
    obtain ⟨k, hk⟩ := (monomial_mem_initial_iff m I G hG _).1 he
    apply (monomial_mem_initial_iff m I G hG _).2
    refine ⟨k, Finsupp.le_def.mpr fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      rw [Finsupp.single_eq_same]
      have hmem : (fun j => m.degree (G.get k) j) ∈ leaderExponents m G :=
        List.mem_map.mpr ⟨G.get k, G.get_mem k, rfl⟩
      exact (apply_lt_leaderBoxBound _ hmem i).le
    · simpa [Finsupp.single_apply, hj] using (Finsupp.le_def.mp hk j)
  · intro h i
    exact ⟨_, leaderBoxBound_pos _, h i⟩

private theorem initialIdeal_eq_top_of_unitTest (hG : isGroebnerBasis m I G)
    (hu : leaderDivides (leaderExponents m G) 0 = true) : initialIdeal m I = ⊤ := by
  have h := (leaderDivides_iff m I G hG (0 : E)).1 hu
  exact (initialIdeal m I).eq_top_iff_one.mpr (by simpa using h)

/-- The executable test fails exactly for infinite-dimensional quotients. -/
theorem enumerateStandardExponents_eq_none_iff (hG : isGroebnerBasis m I G) :
    enumerateStandardExponents (leaderExponents m G) = none ↔
      ¬ FiniteDimensional K (P ⧸ I) := by
  rw [finiteDimensional_iff_powerTest m I G hG]
  by_cases hu : leaderDivides (leaderExponents m G) 0 = true
  · have ht := initialIdeal_eq_top_of_unitTest m I G hG hu
    have hp (i : Fin n) := (powerTest_iff m I G hG i).2 (ht ▸ Submodule.mem_top)
    simp [enumerateStandardExponents, Specs.JointGeometry.Groebner.enumerateStandardExponentsValue,
      hu, hp]
  · by_cases hp : ∀ i : Fin n, leaderDivides (leaderExponents m G)
          (fun j => if j = i then leaderBoxBound (leaderExponents m G) else 0) = true
    · simp [enumerateStandardExponents, Specs.JointGeometry.Groebner.enumerateStandardExponentsValue,
        hu, hp]
    · simp [enumerateStandardExponents, Specs.JointGeometry.Groebner.enumerateStandardExponentsValue,
        hu, hp]

/-- Successful enumeration returns exactly the standard exponents and certifies
the computed pure-power bounds. -/
theorem enumerateStandardExponents_eq_some (hG : isGroebnerBasis m I G)
    (s : Finset (Fin n → ℕ)) (hs : enumerateStandardExponents (leaderExponents m G) = some s) :
    (∀ a : E, (fun i => a i) ∈ s ↔ a ∈ standardExponents m I) ∧
    ∀ i : Fin n, (X i : P) ^ leaderBoxBound (leaderExponents m G) ∈ initialIdeal m I := by
  let L := leaderExponents m G
  let B := leaderBoxBound L
  change Specs.JointGeometry.Groebner.enumerateStandardExponentsValue L = some s at hs
  unfold Specs.JointGeometry.Groebner.enumerateStandardExponentsValue at hs
  change (if leaderDivides L 0 = true then some ∅ else
    if ∀ i : Fin n, leaderDivides L (fun j => if j = i then B else 0) = true then
      some (((Finset.univ : Finset (Fin n → Fin B)).image fun a i => (a i).val).filter
        fun a => leaderDivides L a = false)
    else none) = some s at hs
  split at hs
  · rename_i hu
    obtain rfl := Option.some.inj hs
    have ht := initialIdeal_eq_top_of_unitTest m I G hG hu
    refine ⟨fun a => ?_, fun i => ht ▸ Submodule.mem_top⟩
    change (fun i => a i) ∈ (∅ : Finset (Fin n → ℕ)) ↔
      monomial a (1 : K) ∉ initialIdeal m I
    simp [ht]
  · split at hs
    · rename_i hp
      obtain rfl := Option.some.inj hs
      have hpow (i : Fin n) : (X i : P) ^ B ∈ initialIdeal m I :=
        (powerTest_iff m I G hG i).1 (hp i)
      refine ⟨fun a => ?_, hpow⟩
      rw [Finset.mem_filter]
      have htest : leaderDivides L (fun i => a i) = false ↔ a ∈ standardExponents m I := by
        rw [← Bool.not_eq_true, leaderDivides_iff m I G hG]
        rfl
      rw [htest]
      refine ⟨And.right, fun ha => ⟨?_, ha⟩⟩
      have hlt (i : Fin n) : a i < B := by
        apply lt_of_not_ge
        intro hi
        have hm := hpow i
        rw [X_pow_eq_monomial] at hm
        obtain ⟨k, hk⟩ := (monomial_mem_initial_iff m I G hG _).1 hm
        exact ha ((monomial_mem_initial_iff m I G hG _).2
          ⟨k, hk.trans (Finsupp.single_le_iff.2 hi)⟩)
      exact Finset.mem_image.mpr ⟨fun i => ⟨a i, hlt i⟩, Finset.mem_univ _, rfl⟩
    · contradiction

end JointGeometry.Groebner
