import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Basis
import Mathlib.Algebra.MvPolynomial.Funext
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bch
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.NilpotentBCH
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.Ring

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
open scoped BigOperators
open MvPolynomial

namespace LocalUniformity.Basis

noncomputable section

universe w

variable {ι : Type w} [Fintype ι]

private def fallingVariable {R : Type*} [CommRing R] (i : ι) (n : ℕ) :
    MvPolynomial ι R := ∏ k ∈ Finset.range n, (X i - C (k : R))

private def falling {R : Type*} [CommRing R] (a : ι →₀ ℕ) :
    MvPolynomial ι R := ∏ i, fallingVariable i (a i)

private def weight (a : ι →₀ ℕ) : ℕ := ∑ i, a i

private theorem weight_eq_sum (a : ι →₀ ℕ) :
    weight a = a.sum (fun _ n => n) :=
  (Finsupp.sum_fintype a (fun _ n => n) (fun _ => rfl)).symm

private theorem falling_step (a : ι →₀ ℕ) (i : ι) :
    falling (R := ℝ) (a + Finsupp.single i 1) =
      falling a * (X i - C (a i : ℝ)) := by
  classical
  unfold falling
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => fallingVariable j (a j)) (Finset.mem_univ i)]
  have h : (∏ j ∈ Finset.univ.erase i, fallingVariable (R := ℝ) j ((a + Finsupp.single i (1 : ℕ) : ι →₀ ℕ) j)) =
      ∏ j ∈ Finset.univ.erase i, fallingVariable (R := ℝ) j (a j) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h]
  simp [fallingVariable, Finset.prod_range_succ, mul_assoc]

private def fallingSpan (D : ℕ) : Submodule ℝ (MvPolynomial ι ℝ) :=
  Submodule.span ℝ (falling '' {a | weight a ≤ D})

private theorem falling_mem {a : ι →₀ ℕ} {D : ℕ} (h : weight a ≤ D) :
    falling a ∈ fallingSpan D :=
  Submodule.subset_span ⟨a, h, rfl⟩

private theorem mul_X_mem_fallingSpan {p : MvPolynomial ι ℝ} {D : ℕ}
    (hp : p ∈ fallingSpan D) (i : ι) :
    p * X i ∈ fallingSpan (D + 1) := by
  classical
  refine Submodule.span_induction (p := fun p _ => p * X i ∈ fallingSpan (D + 1))
    ?_ (by simp) ?_ ?_ hp
  · rintro _ ⟨a, ha, rfl⟩
    change weight a ≤ D at ha
    have hs : weight (a + Finsupp.single i 1) = weight a + 1 := by
      simp [weight, Finset.sum_add_distrib]
    have he : falling (R := ℝ) a * X i =
        falling (a + Finsupp.single i 1) + (a i : ℝ) • falling a := by
      rw [falling_step, MvPolynomial.smul_eq_C_mul]
      ring
    rw [he]
    exact add_mem (falling_mem (by omega)) (Submodule.smul_mem _ _ (falling_mem (by omega)))
  · intro x y _ _ hx hy
    rw [add_mul]
    exact add_mem hx hy
  · intro r x _ hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx

private theorem monomial_mem_fallingSpan (a : ι →₀ ℕ) (r : ℝ) :
    monomial a r ∈ fallingSpan (weight a) := by
  classical
  induction a using Finsupp.induction with
  | zero =>
    have h : falling (R := ℝ) (0 : ι →₀ ℕ) = 1 := by simp [falling, fallingVariable]
    rw [← C_apply, ← mul_one (C r), ← h, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (falling_mem le_rfl)
  | single_add i n a _ hn ih =>
    clear hn
    rw [add_comm, monomial_add_single]
    have he (m : ℕ) : weight (a + Finsupp.single i m) = weight a + m := by
      simp [weight, Finset.sum_add_distrib]
    rw [he]
    clear he
    induction n with
    | zero => simpa using ih
    | succ n ihn =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
      exact mul_X_mem_fallingSpan ihn _

private theorem mem_fallingSpan_of_totalDegree (p : MvPolynomial ι ℝ) {D : ℕ}
    (h : p.totalDegree ≤ D) : p ∈ fallingSpan D := by
  classical
  nth_rw 1 [p.as_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hweight : weight a ≤ D := (weight_eq_sum a ▸ le_totalDegree ha).trans h
  exact Submodule.span_mono (Set.image_mono (fun b hb => le_trans hb hweight))
    (monomial_mem_fallingSpan a (p.coeff a))

private def denominator (a : ι →₀ ℕ) : ℕ := ∏ i, (a i).factorial

private def newton (a : ι →₀ ℕ) : MvPolynomial ι ℝ :=
  (denominator a : ℝ)⁻¹ • falling a

private theorem denominator_ne_zero (a : ι →₀ ℕ) : (denominator a : ℝ) ≠ 0 := by
  exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)

private theorem newton_eval_nat (a : ι →₀ ℕ) (b : ι → ℕ) :
    (newton a).eval (fun i => (b i : ℝ)) = (∏ i, (b i).choose (a i) : ℕ) := by
  classical
  have he (i : ι) :
      (fallingVariable (R := ℝ) i (a i)).eval (fun j => (b j : ℝ)) =
        ((a i).factorial : ℝ) * ((b i).choose (a i) : ℝ) := by
    simp only [fallingVariable, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  unfold newton falling
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_prod, he, Finset.prod_mul_distrib, Nat.cast_prod]
  have hd : ∏ i, ((a i).factorial : ℝ) = (denominator a : ℝ) := by simp [denominator]
  rw [hd]
  rw [← mul_assoc, inv_mul_cancel₀ (denominator_ne_zero a), one_mul]

private theorem eval_newton_zero {a b : ι →₀ ℕ} (h : ¬ a ≤ b) :
    (newton a).eval (fun i => (b i : ℝ)) = 0 := by
  classical
  change ¬ (∀ i, a i ≤ b i) at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [newton_eval_nat, Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)]
  simp

private theorem falling_cast (a : ι →₀ ℕ) :
    map (Int.castRingHom ℝ) (falling (R := ℤ) a) = falling (R := ℝ) a := by
  simp [falling, fallingVariable, map_prod, map_sub, MvPolynomial.map_X]

/-- Express the polynomial in the product Newton basis and recover the
coefficients from its values on the nonnegative integer grid. -/
theorem factorialDenominators_conditional :
    BasisSpec.factorialDenominatorsStatement.{w} := by
  classical
  intro ι _ p D hp hz index
  let lattice : AddSubgroup ℝ := (Int.castAddHom ℝ).range
  have hpSpan := mem_fallingSpan_of_totalDegree p hp
  change p ∈ Submodule.span ℝ (falling '' {a | weight a ≤ D}) at hpSpan
  obtain ⟨c, hc, he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hpSpan
  rw [Finsupp.linearCombination_apply] at he
  change (∑ a ∈ c.support, c a • falling a) = p at he
  have hcDegree {a} (ha : a ∈ c.support) : weight a ≤ D :=
    (Finsupp.mem_supported ℝ c).mp hc ha
  let b (a : ι →₀ ℕ) : ℝ := c a * (denominator a : ℝ)
  have hterm (a : ι →₀ ℕ) : b a • newton a = c a • falling a := by
    rw [newton, smul_smul]
    congr 1
    simp [b, mul_assoc, mul_inv_cancel₀ (denominator_ne_zero a)]
  have hnewton : (∑ a ∈ c.support, b a • newton a) = p := by
    simpa only [hterm] using he
  have integralNewton : ∀ a, b a ∈ lattice := by
    intro a
    induction h : weight a using Nat.strong_induction_on generalizing a with
    | h n ih =>
      by_cases ha : a ∈ c.support
      · have evalp : p.eval (fun i => (a i : ℝ)) ∈ lattice := by
          obtain ⟨m, hm⟩ := hz (fun i => (a i : ℤ))
          exact ⟨m, by simpa using hm.symm⟩
        rw [← hnewton, map_sum, ← Finset.sum_erase_add _ _ ha] at evalp
        simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          newton_eval_nat, Nat.choose_self, Finset.prod_const_one, Nat.cast_one, mul_one] at evalp
        have other : (∑ x ∈ c.support.erase a, b x * (newton x).eval
            (fun i => (a i : ℝ))) ∈ lattice := by
          apply AddSubgroup.sum_mem
          intro x hx
          by_cases hxa : x ≤ a
          · have hlt : weight x < weight a := by
              apply Finset.sum_lt_sum (fun i _ => hxa i)
              obtain ⟨i, hi⟩ : ∃ i, x i ≠ a i := by
                by_contra! hEq
                exact Finset.ne_of_mem_erase hx (Finsupp.ext hEq)
              exact ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hxa i) hi⟩
            obtain ⟨m, hm⟩ := ih (weight x) (h ▸ hlt) x rfl
            rw [newton_eval_nat, ← show (m : ℝ) = b x from hm]
            refine ⟨m * (∏ i, (a i).choose (x i) : ℕ), ?_⟩
            change ((m * (↑(∏ i, (a i).choose (x i)) : ℤ) : ℤ) : ℝ) = _
            push_cast
            rfl
          · rw [eval_newton_zero hxa, mul_zero]
            exact lattice.zero_mem
        have e : (∑ x ∈ c.support.erase a, b x * (newton x).eval
            (fun i => (a i : ℝ))) + b a ∈ lattice := by
          simpa only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
            newton_eval_nat] using evalp
        simpa using lattice.sub_mem e other
      · simp [b, Finsupp.notMem_support_iff.mp ha, lattice.zero_mem]
  rw [← he, coeff_sum, Finset.mul_sum]
  apply exists_congr (fun _ => eq_comm) |>.mpr
  change (∑ a ∈ c.support, (D.factorial : ℝ) * (c a • falling a).coeff index) ∈ lattice
  apply AddSubgroup.sum_mem
  intro a ha
  obtain ⟨q, hq⟩ : denominator a ∣ D.factorial :=
    (Nat.prod_factorial_dvd_factorial_sum Finset.univ a).trans
      (Nat.factorial_dvd_factorial (hcDegree ha))
  obtain ⟨m, hm⟩ := integralNewton a
  refine ⟨(q : ℤ) * m * (falling (R := ℤ) a).coeff index, ?_⟩
  have hcast : ((falling (R := ℤ) a).coeff index : ℝ) = (falling (R := ℝ) a).coeff index := by
    rw [← falling_cast, coeff_map]
    rfl
  have hm' : (m : ℝ) = c a * (denominator a : ℝ) := hm
  change (((q : ℤ) * m * (falling (R := ℤ) a).coeff index : ℤ) : ℝ) = _
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hm', hcast, coeff_smul, smul_eq_mul,
    hq, Nat.cast_mul]
  ring


universe u v

section LieGroup

variable {N : NilpotentLieGroup.{u, v}}

private theorem exp_zero_of_integerPower
    (hpow : BchSpec.integerPowerStatement.{u, v}) : N.exp 0 = 1 := by
  simpa [NilpotentLieGroup.realPower] using hpow N (1 : N.G) (0 : ℤ)

private theorem lowerCentral_le_layer {k : ℕ} (L : BchSpec.LieFiltration N k) (n : ℕ) :
    (LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra n : Set N.Algebra) ⊆
      (L.layer (n + 1) : Set N.Algebra) := by
  let I (m : ℕ) : LieIdeal ℝ N.Algebra :=
    { (L.layer m).toSubmodule with
      lie_mem := fun {x y} hy => by
        simpa using L.bracket_mem 0 m (by rw [L.layer_zero]; trivial : x ∈ L.layer 0) hy }
  change LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra n ≤ I (n + 1)
  induction n with
  | zero => simp [I, L.layer_one]
  | succ n ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro x _ y hy
    have hx : x ∈ L.layer 1 := by rw [L.layer_one]; trivial
    simpa [I, Nat.add_comm 1] using L.bracket_mem 1 (n + 1) hx (ih hy)

private theorem lowerCentral_eq_bot {k : ℕ} (L : BchSpec.LieFiltration N k) :
    N.lowerCentral (k + 1) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hm := lowerCentral_le_layer L k
    (show x ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra k by
      simpa [NilpotentLieGroup.lowerCentral] using hx)
  simpa only [SetLike.mem_coe, L.trivial (k + 1) (by omega), LieSubalgebra.mem_bot,
    LieSubmodule.mem_bot] using hm

private theorem exp_zsmul
    (hleft : Function.LeftInverse N.log N.exp)
    (hpow : BchSpec.integerPowerStatement.{u, v}) (V : N.Algebra) (z : ℤ) :
    N.exp ((z : ℝ) • V) = (N.exp V) ^ z := by
  simpa [NilpotentLieGroup.realPower, hleft V] using hpow N (N.exp V) z

private theorem exp_line_add
    (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v}) (V : N.Algebra) (x y : ℝ) :
    N.exp ((x + y) • V) = N.exp (x • V) * N.exp (y • V) := by
  have hexp : Continuous N.exp := (hd N).2.2.1.continuous
  let f : ℝ × ℝ → N.G := fun q => N.exp ((q.1 + q.2) • V)
  let g : ℝ × ℝ → N.G := fun q => N.exp (q.1 • V) * N.exp (q.2 • V)
  have hf : Continuous f :=
    hexp.comp ((continuous_fst.add continuous_snd).smul continuous_const)
  have hg : Continuous g :=
    (hexp.comp (continuous_fst.smul continuous_const)).mul
      (hexp.comp (continuous_snd.smul continuous_const))
  have hr : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have hall : f = g := by
    apply (hr.prodMap hr).equalizer hf hg
    funext q
    obtain ⟨a, b⟩ := q
    change N.exp (((a : ℝ) + (b : ℝ)) • V) =
      N.exp ((a : ℝ) • V) * N.exp ((b : ℝ) • V)
    let r : ℝ := ((a.den : ℝ) * (b.den : ℝ))⁻¹
    let m : ℤ := a.num * (b.den : ℤ)
    let n : ℤ := b.num * (a.den : ℤ)
    have hda : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_nz
    have hdb : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_nz
    have ha : (a : ℝ) = (m : ℝ) * r := by
      rw [Rat.cast_def]
      simp only [m, r, Int.cast_mul, Int.cast_natCast]
      field_simp
    have hb : (b : ℝ) = (n : ℝ) * r := by
      rw [Rat.cast_def]
      simp only [n, r, Int.cast_mul, Int.cast_natCast]
      field_simp
    rw [ha, hb, ← add_mul, ← Int.cast_add, mul_smul, mul_smul, mul_smul]
    simp only [exp_zsmul (hd N).1 hpow, zpow_add]
  exact congrFun hall (x, y)

private theorem compactSpace_of_bot_lattice {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hc : CompactSpace (G ⧸ (⊥ : Subgroup G))) : CompactSpace G := by
  let := hc
  have hq : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) :=
    QuotientGroup.isOpenQuotientMap_mk
  have hinj : Function.Injective (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) := by
    intro x y h
    have he : x⁻¹ * y = 1 := Subgroup.mem_bot.mp (QuotientGroup.eq.mp h)
    exact inv_mul_eq_one.mp he
  let e := (Equiv.ofBijective _ ⟨hinj, hq.surjective⟩).toHomeomorphOfContinuousOpen
    hq.continuous hq.isOpenMap
  refine ⟨?_⟩
  rw [← e.symm.surjective.range_eq]
  exact isCompact_range e.symm.continuous

private theorem nontrivial_intersection
    (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v}) {H Γ : Subgroup N.G}
    {S : LieSubalgebra ℝ N.Algebra}
    (hS : N.exp '' (S : Set N.Algebra) = (H : Set N.G))
    (hne : H ≠ ⊥) (hΓ : IsLattice (Γ.subgroupOf H)) :
    ∃ g : N.G, g ∈ Γ ∧ g ∈ H ∧ g ≠ 1 := by
  by_contra! hall
  have hbot : Γ.subgroupOf H = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    exact Subtype.ext (hall g hg g.property)
  have hquot := hΓ.2
  rw [hbot] at hquot
  let := compactSpace_of_bot_lattice hquot
  have hlog (g : H) : N.log g ∈ S := by
    have hg : (g : N.G) ∈ N.exp '' (S : Set N.Algebra) := hS.symm ▸ g.property
    obtain ⟨x, hx, he⟩ := hg
    simpa [← he, (hd N).1 x] using hx
  let f : H → S.toSubmodule := fun g => ⟨N.log g, hlog g⟩
  have hf : Continuous f :=
    ((hd N).2.2.2.continuous.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective f := by
    intro x
    have hx : N.exp x ∈ H := by
      change N.exp x ∈ (H : Set N.G)
      rw [← hS]
      exact Set.mem_image_of_mem _ x.property
    exact ⟨⟨N.exp x, hx⟩, Subtype.ext ((hd N).1 x)⟩
  have hcompact : IsCompact (Set.univ : Set S.toSubmodule) := by
    rw [← hsurj.range_eq]
    exact isCompact_range hf
  have hnontrivial : Nontrivial S.toSubmodule := by
    have hsome : ¬ ∀ g ∈ H, g = (1 : N.G) :=
      fun h => hne ((Subgroup.eq_bot_iff_forall (H := H)).mpr h)
    obtain ⟨g, hg, hg1⟩ := not_forall₂.mp hsome
    let x := f ⟨g, hg⟩
    have hx : x ≠ 0 := by
      intro hx0
      have ez : N.log g = 0 := congrArg Subtype.val hx0
      apply hg1
      rw [← (hd N).2.1 g, ez, exp_zero_of_integerPower hpow]
    exact ⟨⟨x, 0, hx⟩⟩
  let T : Submodule ℝ N.Model := S.toSubmodule
  have : Nontrivial T := hnontrivial
  have hC : CompactSpace T := ⟨hcompact⟩
  exact (not_compactSpace_iff.mpr (RealNormedSpace.noncompactSpace T)) hC

private theorem last_nontrivial_layer_central {k : ℕ} (M : FilteredNilmanifold N k)
    (hN : (⊤ : Subgroup N.G) ≠ ⊥) :
    ∃ p, M.layer p ≠ ⊥ ∧ M.layer p ≤ Subgroup.center N.G ∧
      ∀ i, M.layer i ≠ ⊥ → M.layer p ≤ M.layer i := by
  classical
  let p := Nat.findGreatest (fun i => M.layer i ≠ ⊥) k
  have pk : p ≤ k := Nat.findGreatest_le _
  have hp : M.layer p ≠ ⊥ :=
    Nat.findGreatest_spec (P := fun i => M.layer i ≠ ⊥) (Nat.zero_le k)
      (by simpa [M.layer_zero] using hN)
  have hlast (i : ℕ) (hi : p < i) : M.layer i = ⊥ := by
    by_cases hik : i ≤ k
    · by_contra h
      exact Nat.findGreatest_is_greatest hi hik h
    · exact M.trivial i (by omega)
  refine ⟨p, hp, ?_, ?_⟩
  · intro g hg
    rw [Subgroup.mem_center_iff]
    intro x
    have hx : x ∈ M.layer 1 := by rw [M.layer_one]; trivial
    have hcomm := M.commutator_le 1 p (Subgroup.commutator_mem_commutator hx hg)
    rw [hlast (1 + p) (by omega), Subgroup.mem_bot] at hcomm
    exact commutatorElement_eq_one_iff_mul_comm.mp hcomm
  · intro i hi
    have hip : i ≤ p := le_of_not_gt (fun h => hi (hlast i h))
    exact M.decreasing hip

/-- Select a primitive lattice direction in the last nontrivial filtration layer. -/
theorem exists_primitive_central_direction
    (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hsub : BchSpec.subgroupStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v})
    {k : ℕ} (M : FilteredNilmanifold N k) (hN : (⊤ : Subgroup N.G) ≠ ⊥) :
    ∃ (V : N.Algebra), V ≠ 0 ∧
      (∀ t : ℝ, N.exp (t • V) ∈ Subgroup.center N.G) ∧
      (∀ i, M.layer i ≠ ⊥ → ∀ t : ℝ, N.exp (t • V) ∈ M.layer i) ∧
      (∀ t : ℝ, N.exp (t • V) ∈ M.lattice ↔ ∃ z : ℤ, (z : ℝ) = t) := by
  obtain ⟨p, hp, cp, lp⟩ := last_nontrivial_layer_central M hN
  obtain ⟨S, _, hS⟩ := hsub N (M.layer p) (M.closed p) (M.connected p)
  obtain ⟨g, hgΓ, hgp, hg⟩ :=
    nontrivial_intersection hd hpow hS hp (M.rational p)
  let X := N.log g
  have hX : X ≠ 0 := by
    intro h
    apply hg
    rw [← (hd N).2.1 g]
    change N.exp X = 1
    rw [h, exp_zero_of_integerPower hpow]
  have hXS : X ∈ S := by
    change g ∈ (M.layer p : Set N.G) at hgp
    rw [← hS] at hgp
    obtain ⟨y, hy, hy'⟩ := hgp
    simpa [X, ← hy', (hd N).1 y] using hy
  let e (t : ℝ) : N.G := N.exp (t • X)
  have eadd (s t) : e (s + t) = e s * e t := exp_line_add hd hpow X s t
  have ezero : e 0 = 1 := by simp [e, exp_zero_of_integerPower hpow]
  have eneg (t) : e (-t) = (e t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← eadd, neg_add_cancel, ezero]
  let P : AddSubgroup ℝ :=
    { carrier := {t | e t ∈ M.lattice}
      zero_mem' := show e 0 ∈ M.lattice by rw [ezero]; exact M.lattice.one_mem
      add_mem' := fun {a b} ha hb => show e (a + b) ∈ M.lattice by
        rw [eadd]; exact M.lattice.mul_mem ha hb
      neg_mem' := fun {a} ha => show e (-a) ∈ M.lattice by
        rw [eneg]; exact M.lattice.inv_mem ha }
  let f : P → M.lattice := fun t => ⟨e t, t.property⟩
  have hexp : Continuous N.exp := (hd N).2.2.1.continuous
  have he : Continuous e := hexp.comp (continuous_id.smul continuous_const)
  have hf : Continuous f := (he.comp continuous_subtype_val).subtype_mk _
  have hfinj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    exact smul_left_injective ℝ hX ((hd N).1.injective (congrArg Subtype.val h))
  let := M.isLattice.1
  have hdP : DiscreteTopology P := DiscreteTopology.of_continuous_injective hf hfinj
  have hcyc : IsAddCyclic P := AddSubgroup.isAddCyclic_iff_discreteTopology.mpr hdP
  obtain ⟨a, ha⟩ := P.isAddCyclic_iff_exists_zmultiples_eq_top.mp hcyc
  have haMem (t : ℝ) : t ∈ P ↔ ∃ z : ℤ, (z : ℝ) * (a : ℝ) = t := by
    rw [← ha]
    simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  have hane : (a : ℝ) ≠ 0 := by
    intro h
    have h1 : (1 : ℝ) ∈ P := by
      change e 1 ∈ M.lattice
      simpa [e, X, (hd N).2.1 g] using hgΓ
    obtain ⟨z, hz⟩ := (haMem 1).mp h1
    simp [h] at hz
  refine ⟨(a : ℝ) • X, smul_ne_zero hane hX, ?_, ?_, ?_⟩
  · intro t
    apply cp
    change N.exp _ ∈ (M.layer p : Set N.G)
    rw [← hS]
    exact Set.mem_image_of_mem _ (S.smul_mem _ (S.smul_mem _ hXS))
  · intro i hi t
    apply lp i hi
    change N.exp _ ∈ (M.layer p : Set N.G)
    rw [← hS]
    exact Set.mem_image_of_mem _ (S.smul_mem _ (S.smul_mem _ hXS))
  · intro t
    rw [← mul_smul]
    change t * (a : ℝ) ∈ P ↔ _
    rw [haMem]
    exact exists_congr (fun z => ⟨mul_right_cancel₀ hane, fun hz => congrArg (· * a) hz⟩)

end LieGroup

open scoped Pointwise in
/-- A quotient preserves a lattice when nearby points have compactly bounded lifts
and the kernel has a compact set of representatives modulo its lattice. -/
theorem lattice_map_of_compact_lifts
    {G Q : Type*} [Group G] [Group Q] [TopologicalSpace G] [TopologicalSpace Q]
    [IsTopologicalGroup G] [IsTopologicalGroup Q] [T1Space G] [T1Space Q]
    (π : G →* Q) (hπ : Function.Surjective π) (hπc : Continuous π)
    {Γ : Subgroup G} (hΓ : IsLattice Γ)
    {U : Set Q} (hU : IsOpen U) (hU1 : (1 : Q) ∈ U)
    {K : Set G} (hK : IsCompact K)
    (hlift : ∀ y ∈ U, ∃ g ∈ K, π g = y)
    {D : Set G} (hD : IsCompact D)
    (hker : ∀ x : G, π x = 1 → ∃ r ∈ D, ∃ δ ∈ Γ, π δ = 1 ∧ x = r * δ) :
    IsLattice (Γ.map π) := by
  let := hΓ.1
  let := hΓ.2
  constructor
  · let S := (K * D) ∩ (Γ : Set G)
    have hS : S.Finite := by
      apply (hK.mul hD |>.inter_right Subgroup.isClosed_of_discreteTopology).finite
      exact (SetLike.isDiscrete_iff_discreteTopology.mpr hΓ.1).mono Set.inter_subset_right
    have hcover : (Γ.map π : Set Q) ∩ U ⊆ π '' S := by
      intro y hy
      obtain ⟨γ, hγ, he⟩ := Subgroup.mem_map.mp hy.1
      obtain ⟨g, hg, hgy⟩ := hlift y hy.2
      have hx : π (g⁻¹ * γ) = 1 := by
        rw [map_mul, map_inv, he, hgy, inv_mul_cancel]
      obtain ⟨r, hr, δ, hδ, hδker, hxδ⟩ := hker _ hx
      have hprod : g * r = γ * δ⁻¹ := by
        have h := congrArg (fun x => g * x * δ⁻¹) hxδ
        simpa [mul_assoc] using h.symm
      refine ⟨g * r, ⟨Set.mem_mul.mpr ⟨g, hg, r, hr, rfl⟩,
        hprod ▸ Γ.mul_mem hγ (Γ.inv_mem hδ)⟩, ?_⟩
      rw [hprod, map_mul, map_inv, hδker, inv_one, mul_one, he]
    have hfinite : (π '' S \ {1}).Finite := (hS.image π).subset Set.sdiff_subset
    apply discreteTopology_of_isOpen_singleton_one
    have hopen : IsOpen (U \ (π '' S \ {1})) := hU.sdiff hfinite.isClosed
    have heq : (Subtype.val : Γ.map π → Q) ⁻¹' (U \ (π '' S \ {1})) = {1} := by
      ext y
      constructor
      · intro hy
        have hyU : (y : Q) ∈ U := hy.1
        have hyS := hcover ⟨y.property, hyU⟩
        have hy1 : (y : Q) ∈ ({1} : Set Q) := by
          by_contra hn
          exact hy.2 ⟨hyS, hn⟩
        exact Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp hy1))
      · intro hy
        have hy1 : y = 1 := hy
        subst y
        exact ⟨hU1, fun h => h.2 rfl⟩
    rw [← heq]
    exact hopen.preimage continuous_subtype_val
  · let b : G ⧸ Γ → Q ⧸ Γ.map π := Quotient.map' π (fun x y h => by
      have he : x⁻¹ * y ∈ Γ := QuotientGroup.eq.mp (Quotient.sound h)
      apply Quotient.exact
      apply QuotientGroup.eq.mpr
      simpa using Subgroup.mem_map_of_mem π he)
    have hb : Continuous b := by
      apply (QuotientGroup.isOpenQuotientMap_mk (N := Γ)).continuous_comp_iff.mp
      exact QuotientGroup.continuous_mk.comp hπc
    have hs : Function.Surjective b := by
      intro z
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
      obtain ⟨x, rfl⟩ := hπ y
      exact ⟨QuotientGroup.mk x, rfl⟩
    exact ⟨hs.range_eq ▸ isCompact_range hb⟩


section LieGroup

variable {N : NilpotentLieGroup.{u, v}}

/-- The central-line quotient in the dimension induction retains discreteness
and cocompactness of the projected lattice. -/
theorem lattice_map_central_line
    (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v})
    (hq : BchSpec.quotientStatement.{u, v})
    (V : N.Algebra) (I : LieIdeal ℝ N.Algebra) (H : Subgroup N.G) [H.Normal]
    (hI : (I : Set N.Algebra) = Set.range (fun t : ℝ => t • V))
    (hH : (H : Set N.G) = N.exp '' (I : Set N.Algebra))
    {Γ : Subgroup N.G} (hΓ : IsLattice Γ)
    (hperiod : ∀ z : ℤ, N.exp ((z : ℝ) • V) ∈ Γ) :
    IsLattice (Γ.map (QuotientGroup.mk' H)) := by
  obtain ⟨e, he, -⟩ := hq N I H hH
  let : TopologicalSpace (N.Algebra ⧸ I) :=
    inferInstanceAs (TopologicalSpace (N.Algebra ⧸ I.toSubmodule))
  let : FiniteDimensional ℝ N.Algebra := N.finiteDimensional
  obtain ⟨J, hJ⟩ := I.toSubmodule.exists_isCompl
  let s : (N.Algebra ⧸ I) →ₗ[ℝ] N.Algebra :=
    J.subtype.comp (I.toSubmodule.quotientEquivOfIsCompl J hJ).toLinearMap
  have hcont : Continuous s := by
    exact (QuotientAddGroup.isOpenQuotientMap_mk
      (N := I.toSubmodule.toAddSubgroup)).continuous_comp_iff.mp
        (s.comp I.toSubmodule.mkQ).continuous_of_finiteDimensional
  let lift (y : N.G ⧸ H) : N.G := N.exp (s (e y))
  have hexp : Continuous N.exp := (hd N).2.2.1.continuous
  have hliftc : Continuous lift := hexp.comp (hcont.comp e.continuous)
  have hlift (y : N.G ⧸ H) : QuotientGroup.mk' H (lift y) = y := by
    apply e.injective
    rw [show QuotientGroup.mk' H (lift y) = QuotientGroup.mk (lift y) from rfl,
      he, show N.log (lift y) = s (e y) from (hd N).1 _]
    change Submodule.Quotient.mk
      ((I.toSubmodule.quotientEquivOfIsCompl J hJ) (e y) : N.Algebra) = e y
    rw [← Submodule.quotientEquivOfIsCompl_symm_apply _ _ hJ, LinearEquiv.symm_apply_apply]
  let expHomeo : N.Model ≃ₜ N.G :=
    ⟨⟨N.exp, N.log, (hd N).1, (hd N).2.1⟩, hexp, (hd N).2.2.2.continuous⟩
  let : LocallyCompactSpace N.G := expHomeo.symm.isOpenEmbedding.locallyCompactSpace
  have hclosed : IsClosed (H : Set N.G) := by
    have hp : (H : Set N.G) = N.log ⁻¹' (I : Set N.Algebra) := by
      rw [hH]
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa [(hd N).1 a] using ha
      · intro hx
        exact ⟨N.log x, hx, (hd N).2.1 x⟩
    rw [hp]
    exact I.toSubmodule.closed_of_finiteDimensional.preimage (hd N).2.2.2.continuous
  let : T1Space (N.G ⧸ H) := QuotientGroup.t1Space_iff.mpr hclosed
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : N.G ⧸ H)
  let D := (fun t : ℝ => N.exp (t • V)) '' Set.Icc 0 1
  have hD : IsCompact D := isCompact_Icc.image (hexp.comp (continuous_id.smul continuous_const))
  refine lattice_map_of_compact_lifts (QuotientGroup.mk' H) QuotientGroup.mk_surjective
    QuotientGroup.continuous_mk hΓ isOpen_interior (mem_interior_iff_mem_nhds.mpr hK1)
    (hK.image hliftc) ?_ hD ?_
  · intro y hy
    exact ⟨lift y, Set.mem_image_of_mem _ (interior_subset hy), hlift y⟩
  · intro x hx
    have hxH : x ∈ (H : Set N.G) := (QuotientGroup.eq_one_iff x).mp hx
    rw [hH] at hxH
    obtain ⟨X, hX, rfl⟩ := hxH
    rw [hI] at hX
    obtain ⟨t, rfl⟩ := hX
    have heq : N.exp ((⌊t⌋ : ℝ) • V) ∈ (H : Set N.G) := by
      rw [hH]
      apply Set.mem_image_of_mem
      rw [hI]
      exact ⟨(⌊t⌋ : ℝ), rfl⟩
    refine ⟨N.exp (Int.fract t • V), ⟨Int.fract t, ⟨Int.fract_nonneg t,
      (Int.fract_lt_one t).le⟩, rfl⟩, N.exp ((⌊t⌋ : ℝ) • V),
      hperiod _, (QuotientGroup.eq_one_iff _).mpr heq, ?_⟩
    rw [← exp_line_add hd hpow, Int.fract_add_floor]

end LieGroup

section ChartIntegrality

variable {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}

private theorem orderedChart_exp (B : AdaptedIntegralBasis M d) (t : Fin d → ℝ) :
    B.orderedChart (orderedExponential (fun i => B.basis i) t) = t :=
  (Equiv.ofBijective _ B.bijective).symm_apply_apply t

private theorem orderedChart_is_integral (B : AdaptedIntegralBasis M d)
    {g : N.G} (hg : g ∈ M.lattice) :
    ∃ z : Fin d → ℤ, ∀ j, B.orderedChart g j = (z j : ℝ) := by
  change g ∈ (M.lattice : Set N.G) at hg
  rw [← B.integral] at hg
  obtain ⟨z, rfl⟩ := hg
  exact ⟨z, fun j => congrFun (orderedChart_exp B _) j⟩

private theorem orderedExponential_mem_lattice (B : AdaptedIntegralBasis M d) (z : Fin d → ℤ) :
    orderedExponential (fun i => B.basis i) (fun i => (z i : ℝ)) ∈ M.lattice := by
  change _ ∈ (M.lattice : Set N.G)
  rw [← B.integral]
  exact ⟨z, rfl⟩

/-- Any polynomial representing an ordered-coordinate commutator has rational
ordinary coefficients, with factorial denominator in its total degree. The same
argument works for every group word that preserves the lattice. -/
theorem factorial_denominator_of_lattice_word
    {ι : Type w} [Fintype ι] (B : AdaptedIntegralBasis M d)
    (f : (ι → ℝ) → N.G)
    (hf : ∀ z : ι → ℤ, f (fun i => (z i : ℝ)) ∈ M.lattice)
    (j : Fin d) (p : MvPolynomial ι ℝ)
    (hp : ∀ t, p.eval t = B.orderedChart (f t) j) (a : ι →₀ ℕ) :
    ∃ n : ℤ, (p.totalDegree.factorial : ℝ) * p.coeff a = (n : ℝ) := by
  apply factorialDenominators_conditional p p.totalDegree le_rfl _ a
  intro z
  obtain ⟨v, hv⟩ := orderedChart_is_integral B (hf z)
  exact ⟨v j, (hp _).trans (hv j)⟩

private theorem rational_of_factorial_mul_eq_int {x : ℝ} {D : ℕ} {n : ℤ}
    (h : (D.factorial : ℝ) * x = (n : ℝ)) : ∃ r : ℚ, (r : ℝ) = x := by
  refine ⟨(n : ℚ) / (D.factorial : ℚ), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact (div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero D)).mpr (by simpa [mul_comm] using h.symm)

private theorem prod_ofFn_eq_at_index {G : Type*} [Monoid G] {n : ℕ}
    (a : Fin n → G) (j : Fin n) (h : ∀ i, i ≠ j → a i = 1) :
    (List.ofFn a).prod = a j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ ?_ j h
    · intro h
      rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
      exact h i.succ (Fin.succ_ne_zero _)
    · intro k hk
      rw [hk 0 (Ne.symm (Fin.succ_ne_zero _)), one_mul]
      exact ih (fun i => a i.succ) k (fun i hi => hk i.succ (by simpa using hi))

open scoped commutatorElement in
/-- Rationality reduces to identifying the coefficient of the bivariate
commutator for each pair of basis vectors. -/
theorem rational_bracket_of_mixed_coefficient
    (hpow : BchSpec.integerPowerStatement.{u, v})
    (B : AdaptedIntegralBasis M d) (i j l : Fin d) (p : MvPolynomial Bool ℝ)
    (hp : ∀ t : Bool → ℝ, p.eval t =
      B.orderedChart ⁅N.exp (t false • B.basis i), N.exp (t true • B.basis j)⁆ l)
    (hcoeff : p.coeff (Finsupp.single false 1 + Finsupp.single true 1) =
      B.basis.repr ⁅B.basis i, B.basis j⁆ l) :
    ∃ r : ℚ, (r : ℝ) = B.basis.repr ⁅B.basis i, B.basis j⁆ l := by
  let f (t : Bool → ℝ) := ⁅N.exp (t false • B.basis i), N.exp (t true • B.basis j)⁆
  have hpow_mem (k : Fin d) (z : ℤ) : N.exp ((z : ℝ) • B.basis k) ∈ M.lattice := by
    classical
    let w : Fin d → ℤ := fun j => if j = k then z else 0
    have h := orderedExponential_mem_lattice B w
    have he : orderedExponential (fun i => B.basis i) (fun i => (w i : ℝ)) =
        N.exp ((z : ℝ) • B.basis k) := by
      unfold orderedExponential
      have hf (i : Fin d) (hi : i ≠ k) :
          N.exp ((w i : ℝ) • B.basis i) = 1 := by
        simp [w, hi, exp_zero_of_integerPower hpow]
      rw [prod_ofFn_eq_at_index _ k hf]
      simp [w]
    rwa [he] at h
  have hf (z : Bool → ℤ) : f (fun b => (z b : ℝ)) ∈ M.lattice := by
    have hi := hpow_mem i (z false)
    have hj := hpow_mem j (z true)
    exact M.lattice.mul_mem (M.lattice.mul_mem (M.lattice.mul_mem hi hj)
      (M.lattice.inv_mem hi)) (M.lattice.inv_mem hj)
  obtain ⟨n, hn⟩ := factorial_denominator_of_lattice_word B f hf l p hp
    (Finsupp.single false 1 + Finsupp.single true 1)
  rw [hcoeff] at hn
  exact rational_of_factorial_mul_eq_int hn

end ChartIntegrality

section Tails

variable {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}

private theorem mem_tail_iff_coords (B : Module.Basis (Fin d) ℝ N.Algebra)
    (n : ℕ) (x : N.Algebra) :
    x ∈ basisTail (fun i => B i) n ↔ ∀ i : Fin d, i.val < n → B.repr x i = 0 := by
  classical
  constructor
  · intro hx
    apply Submodule.span_induction (p := fun x _ => ∀ i : Fin d, i.val < n → B.repr x i = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, hj, rfl⟩ i hi
      have hj' : n ≤ j.val := hj
      have hji : j ≠ i := by intro e; subst j; omega
      simp [hji]
    · simp
    · intro a b _ _ ha hb i hi
      simp [ha i hi, hb i hi]
    · intro r a _ ha i hi
      simp [ha i hi]
  · intro hx
    rw [← B.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : n ≤ i.val
    · exact (basisTail (fun i => B i) n).smul_mem _
        (Submodule.subset_span ⟨i, hi, rfl⟩)
    · simp [hx i (by omega)]

/-- Every successive quotient of the ideal tails is central. Nilpotence forces
the action on each one-dimensional quotient to be zero. -/
theorem bracket_mem_next_tail
    (hfil : BchSpec.logarithmFiltrationStatement.{u, v})
    (B : AdaptedIntegralBasis M d) (j : Fin d) (x : N.Algebra) :
    ∀ y ∈ basisTail (fun i => B.basis i) j.val,
      ⁅x, y⁆ ∈ basisTail (fun i => B.basis i) (j.val + 1) := by
  obtain ⟨L, _⟩ := hfil N k M.toFilteredLieGroup
  let T (n : ℕ) := basisTail (fun i => B.basis i) n
  let A := LieModule.toEnd ℝ N.Algebra N.Algebra x
  let f : N.Algebra →ₗ[ℝ] ℝ := B.basis.coord j
  have hf (z : N.Algebra) : f z = B.basis.repr z j := rfl
  let eigenvalue := f (A (B.basis j))
  have hj : B.basis j ∈ T j.val := Submodule.subset_span ⟨j, by exact Nat.le_refl j.val, rfl⟩
  have htri (y : N.Algebra) (hy : y ∈ T j.val) : f (A y) = f y * eigenvalue := by
    let w := y - f y • B.basis j
    have hw : w ∈ T (j.val + 1) := by
      apply (mem_tail_iff_coords B.basis _ _).mpr
      intro i hi
      by_cases e : i = j
      · subst i
        simp [w, hf]
      · have hil : i.val < j.val := by
          have hne : i.val ≠ j.val := fun he => e (Fin.ext he)
          omega
        have hyi := (mem_tail_iff_coords B.basis _ _).mp hy i hil
        simp [w, hyi, Ne.symm e]
    have hw' : f (A w) = 0 :=
      (mem_tail_iff_coords B.basis _ _).mp (B.ideal_tail _ x w hw) j (by omega)
    have he : f (A w) = f (A y) - f y * eigenvalue := by
      rw [show w = y - f y • B.basis j from rfl, A.map_sub, f.map_sub, A.map_smul, f.map_smul]
      rfl
    exact sub_eq_zero.mp (he.symm.trans hw')
  have hit (n : ℕ) : (A^[n]) (B.basis j) ∈ T j.val := by
    induction n with
    | zero => exact hj
    | succ n ih => rw [Function.iterate_succ_apply']; exact B.ideal_tail _ x _ ih
  have hpow (n : ℕ) : f ((A^[n]) (B.basis j)) = eigenvalue ^ n := by
    induction n with
    | zero => simp [hf]
    | succ n ih => rw [Function.iterate_succ_apply', htri _ (hit n), ih, pow_succ]
  have hkill : (A^[k]) (B.basis j) = 0 := by
    have hm := LieModule.iterate_toEnd_mem_lowerCentralSeries ℝ N.Algebra N.Algebra x (B.basis j) k
    have hbot : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra k = ⊥ := by
      simpa [NilpotentLieGroup.lowerCentral] using lowerCentral_eq_bot L
    simpa [A, hbot] using hm
  have heigen : eigenvalue = 0 := by
    have hh := hpow k
    rw [hkill, map_zero] at hh
    by_contra hn
    exact pow_ne_zero _ hn hh.symm
  intro y hy
  apply (mem_tail_iff_coords B.basis _ _).mpr
  intro i hi
  by_cases e : i = j
  · subst i
    exact (htri y hy).trans (by simp [heigen])
  · have hil : i.val < j.val := by
      have hne : i.val ≠ j.val := fun he => e (Fin.ext he)
      omega
    exact (mem_tail_iff_coords B.basis _ _).mp (B.ideal_tail _ x y hy) i hil

end Tails

/-- In dimension zero both charts consist of their empty tuple. -/
theorem adaptedIntegralBasis_of_subsingleton
    {N : NilpotentLieGroup.{u, v}} [Subsingleton N.G]
    (hd : BchSpec.diffeomorphismStatement.{u, v}) {k : ℕ}
    (M : FilteredNilmanifold N k) :
    Nonempty (AdaptedIntegralBasis M 0) := by
  let : Subsingleton N.Algebra := (hd N).1.injective.subsingleton
  let B : Module.Basis (Fin 0) ℝ N.Algebra := Module.Basis.empty _
  refine ⟨⟨B, ?_, ?_, ?_, ?_⟩⟩
  · intro j X Z hZ
    rwa [Subsingleton.elim ⁅X, Z⁆ Z]
  · intro i
    refine ⟨0, le_rfl, ?_⟩
    ext X
    constructor
    · intro _
      rw [Subsingleton.elim X 0]
      exact Submodule.zero_mem _
    · intro _
      change N.exp X ∈ M.layer i
      rw [Subsingleton.elim (N.exp X) 1]
      exact (M.layer i).one_mem
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun g =>
      ⟨Fin.elim0, Subsingleton.elim _ g⟩⟩
  · ext g
    constructor
    · intro _
      have hg : g = 1 := Subsingleton.elim _ _
      rw [hg]
      exact M.lattice.one_mem
    · intro _
      exact ⟨Fin.elim0, Subsingleton.elim _ _⟩

section CentralIdeal

variable {N : NilpotentLieGroup.{u, v}}

/-- A line whose exponentials are central is a Lie ideal. -/
theorem central_line_lie_ideal
    (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v})
    (hsub : BchSpec.subalgebraStatement.{u, v})
    (hb : BchSpec.bracketBridgeStatement.{u, v}) (V : N.Algebra)
    (hV : ∀ t : ℝ, N.exp (t • V) ∈ Subgroup.center N.G) :
    ∃ I : LieIdeal ℝ N.Algebra, (I : Set N.Algebra) = Set.range (fun t : ℝ => t • V) := by
  let W := Submodule.span ℝ ({V} : Set N.Algebra)
  let S : LieSubalgebra ℝ N.Algebra :=
    { W with
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
        simp [smul_lie, lie_smul] }
  obtain ⟨H, hH, _, _⟩ := hsub N S
  have hTop : ((⊤ : Subgroup N.G) : Set N.G) =
      N.exp '' ((⊤ : LieSubalgebra ℝ N.Algebra) : Set N.Algebra) := by
    ext g
    simp only [Subgroup.coe_top, Set.mem_univ, true_iff]
    exact ⟨N.log g, trivial, (hd N).2.1 g⟩
  have hBot : ((⊥ : Subgroup N.G) : Set N.G) =
      N.exp '' ((⊥ : LieIdeal ℝ N.Algebra) : Set N.Algebra) := by
    ext g
    simp [exp_zero_of_integerPower hpow]
  have hcent : H ≤ Subgroup.center N.G := by
    intro x hx
    change x ∈ (H : Set N.G) at hx
    rw [hH] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact hV t
  have hle : ⁅(⊤ : Subgroup N.G), H⁆ ≤ ⊥ := by
    simpa using Subgroup.commutator_mono_right (H := (⊤ : Subgroup N.G)) hcent
  let I : LieIdeal ℝ N.Algebra :=
    { W with
      lie_mem := fun {x y} hy => by
        have hz := (hb N ⊤ H ⊥ ⊤ S ⊥ hTop hH hBot).mp hle
          (LieSubalgebra.mem_top x) (show y ∈ S from hy)
        rw [LieSubmodule.mem_bot] at hz
        exact hz ▸ W.zero_mem }
  exact ⟨I, Submodule.span_singleton_eq_range ℝ V⟩

end CentralIdeal

section PolynomialLaw

open LieAlgebrasAndRepresentations
open scoped LocalUniformity.BchPolynomialSpec

variable {N : NilpotentLieGroup.{u, v}} {d : ℕ} {σ : Type w}
  (B : Module.Basis (Fin d) ℝ N.Algebra)

def HasPolynomialCoordinates (f : (σ → ℝ) → N.Algebra) : Prop :=
  ∀ j : Fin d, ∃ p : MvPolynomial σ ℝ, ∀ t, p.eval t = B.repr (f t) j

private theorem polynomial_zero : HasPolynomialCoordinates B (σ := σ) (fun _ => 0) :=
  fun _ => ⟨0, by simp⟩

private theorem polynomial_add {f g : (σ → ℝ) → N.Algebra}
    (hf : HasPolynomialCoordinates B f) (hg : HasPolynomialCoordinates B g) :
    HasPolynomialCoordinates B (fun t => f t + g t) := by
  intro j
  obtain ⟨p, hp⟩ := hf j
  obtain ⟨q, hq⟩ := hg j
  exact ⟨p + q, fun t => by simp [hp t, hq t]⟩

private theorem polynomial_rat_smul {f : (σ → ℝ) → N.Algebra}
    (hf : HasPolynomialCoordinates B f) (r : ℚ) :
    HasPolynomialCoordinates B (fun t => r • f t) := by
  intro j
  obtain ⟨p, hp⟩ := hf j
  refine ⟨C (r : ℝ) * p, fun t => ?_⟩
  change (C (r : ℝ) * p).eval t = B.repr ((r : ℝ) • f t) j
  simp [hp t]

private theorem polynomial_bracket {f g : (σ → ℝ) → N.Algebra}
    (hf : HasPolynomialCoordinates B f) (hg : HasPolynomialCoordinates B g) :
    HasPolynomialCoordinates B (fun t => ⁅f t, g t⁆) := by
  classical
  choose p hp using hf
  choose q hq using hg
  intro l
  refine ⟨∑ i, ∑ j, p i * q j * C (B.repr ⁅B i, B j⁆ l), fun t => ?_⟩
  simp only [map_sum, map_mul, eval_C, hp, hq]
  let c := B.coord l
  calc
    _ = c ⁅(∑ i, B.repr (f t) i • B i), (∑ j, B.repr (g t) j • B j)⁆ := by
      rw [sum_lie_sum]
      simp only [smul_lie, lie_smul, map_sum, map_smul, smul_eq_mul]
      simp [c, mul_assoc, mul_left_comm]
    _ = _ := by rw [B.sum_repr, B.sum_repr]; rfl

private theorem word_polynomial {τ : Type*} {f : τ → (σ → ℝ) → N.Algebra}
    (hf : ∀ a, HasPolynomialCoordinates B (f a)) (a : NilpotentBCH.Word τ) :
    HasPolynomialCoordinates B (fun t => a.eval (k := ℚ) (fun i => f i t)) := by
  induction a with
  | letter i => exact hf i
  | bracket a b ha hb => exact polynomial_bracket B ha hb

private theorem bch_polynomial_coordinates {f g : (σ → ℝ) → N.Algebra}
    (hf : HasPolynomialCoordinates B f) (hg : HasPolynomialCoordinates B g) (s : ℕ) :
    HasPolynomialCoordinates B (fun t => BchPolynomialSpec.lawValue s (f t) (g t)) := by
  change HasPolynomialCoordinates B (fun t =>
    (NilpotentBCH.truncatedPolynomial ℚ s).eval (NilpotentBCH.inputMap (f t) (g t)))
  have hinput (a : FormalBCH.Two ℚ) :
      HasPolynomialCoordinates B (fun t => NilpotentBCH.inputMap (f t) (g t) a) :=
    polynomial_add B (polynomial_rat_smul B hf (a 0)) (polynomial_rat_smul B hg (a 1))
  generalize NilpotentBCH.truncatedPolynomial ℚ s = p
  induction p with
  | nil => exact polynomial_zero B
  | cons x xs ih =>
    exact polynomial_add B
      (polynomial_rat_smul B (word_polynomial B hinput x.2) x.1) ih

/-- In logarithmic coordinates multiplication is polynomial as soon as the
coordinate law is available at a valid class cutoff. -/
theorem log_mul_has_polynomial_coordinates
    (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hcoord : BchSpec.coordinateLawStatement.{u, v})
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    {f g : (σ → ℝ) → N.Algebra}
    (hf : HasPolynomialCoordinates B f) (hg : HasPolynomialCoordinates B g) :
    HasPolynomialCoordinates B (fun t => N.log (N.exp (f t) * N.exp (g t))) := by
  have h (t : σ → ℝ) : N.log (N.exp (f t) * N.exp (g t)) =
      BchPolynomialSpec.lawValue s (f t) (g t) := by
    rw [hcoord N s hs, (hd N).1 (f t), (hd N).1 (g t)]
  simpa only [h] using bch_polynomial_coordinates B hf hg s

/-- The logarithm of the ordered exponential has polynomial coordinate
functions. The coordinatewise triangular constraint is handled separately. -/
theorem log_orderedExponential_has_polynomial_coordinates
    (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v})
    (hcoord : BchSpec.coordinateLawStatement.{u, v})
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) :
    HasPolynomialCoordinates B (fun t : Fin d → ℝ =>
      N.log (orderedExponential (fun i => B i) t)) := by
  classical
  have hprod (l : List (Fin d)) : HasPolynomialCoordinates B (fun t : Fin d → ℝ =>
      N.log (l.map (fun i => N.exp (t i • B i))).prod) := by
    induction l with
    | nil =>
      have hz : N.log 1 = 0 := by
        rw [← exp_zero_of_integerPower hpow]
        exact (hd N).1 0
      simpa [hz] using (polynomial_zero B (σ := Fin d))
    | cons i l ih =>
      have hi : HasPolynomialCoordinates B (fun t : Fin d → ℝ => t i • B i) := by
        intro j
        exact ⟨X i * C (B.repr (B i) j), fun t => by
          by_cases hij : i = j <;> simp [hij]⟩
      have hright (g : N.G) : N.exp (N.log g) = g := (hd N).2.1 g
      simpa only [hright,
        List.map_cons, List.prod_cons] using
        log_mul_has_polynomial_coordinates B hd hcoord s hs hi ih
  simpa only [orderedExponential, List.ofFn_eq_map] using hprod (List.finRange d)

end PolynomialLaw

section PolynomialSupport

open scoped Pointwise

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

private def Supported (rank : σ → ℕ) (limit degree : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∀ a ∈ p.support, degree ≤ weight a ∧ ∀ i, a i ≠ 0 → rank i < limit

private theorem Supported.weaken {rank : σ → ℕ} {l l' n n' : ℕ} {p : MvPolynomial σ ℝ}
    (h : Supported rank l n p) (hl : l ≤ l') (hn : n' ≤ n) : Supported rank l' n' p :=
  fun a ha => ⟨hn.trans (h a ha).1, fun i hi => ((h a ha).2 i hi).trans_le hl⟩

private theorem supported_zero (rank : σ → ℕ) (l n : ℕ) : Supported rank l n 0 := by
  simp [Supported]

private theorem Supported.add {rank : σ → ℕ} {l n : ℕ} {p q : MvPolynomial σ ℝ}
    (hp : Supported rank l n p) (hq : Supported rank l n q) : Supported rank l n (p + q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with hp' | hq'
  · exact hp a hp'
  · exact hq a hq'

private theorem Supported.smul {rank : σ → ℕ} {l n : ℕ} {p : MvPolynomial σ ℝ}
    (hp : Supported rank l n p) (r : ℝ) : Supported rank l n (r • p) :=
  fun a ha => hp a (support_smul ha)

private theorem Supported.mul {rank : σ → ℕ} {l m n : ℕ} {p q : MvPolynomial σ ℝ}
    (hp : Supported rank l m p) (hq : Supported rank l n q) :
    Supported rank l (m + n) (p * q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul p q ha)
  obtain ⟨hbw, hbi⟩ := hp b hb
  obtain ⟨hcw, hci⟩ := hq c hc
  refine ⟨?_, ?_⟩
  · simpa [weight, Finset.sum_add_distrib] using Nat.add_le_add hbw hcw
  · intro i hi
    by_cases hbi' : b i = 0
    · exact hci i (by simpa [Finsupp.add_apply, hbi'] using hi)
    · exact hbi i hbi'

private theorem supported_one (rank : σ → ℕ) (l : ℕ) : Supported rank l 0 1 := by
  classical
  intro a ha
  have : a = 0 := by simpa using ha
  subst a
  simp

private theorem Supported.pow {rank : σ → ℕ} {l m : ℕ} {p : MvPolynomial σ ℝ}
    (hp : Supported rank l m p) (n : ℕ) : Supported rank l (n * m) (p ^ n) := by
  induction n with
  | zero => simpa using supported_one rank l
  | succ n ih => simpa [pow_succ, Nat.succ_mul] using ih.mul hp

private theorem supported_X (rank : σ → ℕ) {l : ℕ} {i : σ} (hi : rank i < l) :
    Supported rank l 1 (X i) := by
  classical
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst a
  refine ⟨by simp [weight_eq_sum], ?_⟩
  intro j hj
  by_cases h : i = j
  · rwa [← h]
  · simp [h] at hj

private theorem supported_sum {α : Type*} (rank : σ → ℕ) (l n : ℕ)
    (s : Finset α) (p : α → MvPolynomial σ ℝ)
    (hp : ∀ i ∈ s, Supported rank l n (p i)) : Supported rank l n (∑ i ∈ s, p i) := by
  classical
  intro a ha
  obtain ⟨i, hi, hia⟩ := Finset.mem_biUnion.mp (support_sum ha)
  exact hp i hi a hia

private theorem supported_prod {α : Type*} (rank : σ → ℕ) (l : ℕ)
    (s : Finset α) (n : α → ℕ) (p : α → MvPolynomial σ ℝ)
    (hp : ∀ i ∈ s, Supported rank l (n i) (p i)) :
    Supported rank l (∑ i ∈ s, n i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supported_one rank l
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hp i (Finset.mem_insert_self _ _)).mul (ih fun a ha => hp a (Finset.mem_insert_of_mem ha))

private theorem supported_aeval {rank : σ → ℕ} {rank' : τ → ℕ} {l l' n : ℕ}
    {p : MvPolynomial σ ℝ} (hp : Supported rank l n p)
    (q : σ → MvPolynomial τ ℝ) (hq : ∀ i, rank i < l → Supported rank' l' 1 (q i)) :
    Supported rank' l' n (MvPolynomial.aeval q p) := by
  classical
  rw [p.as_sum, map_sum]
  refine supported_sum _ _ _ _ _ (fun a ha => ?_)
  rw [aeval_monomial]
  change Supported rank' l' n (C (p.coeff a) * _)
  rw [← smul_eq_C_mul]
  obtain ⟨haw, hai⟩ := hp a ha
  refine Supported.smul (Supported.weaken ?_ le_rfl haw) _
  have h := supported_prod rank' l' a.support a (fun i => q i ^ a i)
    (fun i hi => by
      simpa using (hq i (hai i (Finsupp.mem_support_iff.mp hi))).pow (a i))
  simpa [Finsupp.prod, weight_eq_sum, Finsupp.sum] using h

omit [Fintype σ] [Fintype τ] in
private theorem eval_substitute (p : MvPolynomial σ ℝ) (q : σ → MvPolynomial τ ℝ)
    (t : τ → ℝ) :
    (MvPolynomial.aeval q p).eval t = p.eval (fun i => (q i).eval t) := by
  change MvPolynomial.aeval t (MvPolynomial.aeval q p) = _
  rw [MvPolynomial.comp_aeval_apply]
  rfl

private theorem eval_agree_on_earlier {rank : σ → ℕ} {l n : ℕ} {p : MvPolynomial σ ℝ}
    (hp : Supported rank l n p) (x y : σ → ℝ) (h : ∀ i, rank i < l → x i = y i) :
    p.eval x = p.eval y := by
  classical
  rw [p.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [eval_monomial, Finsupp.prod]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [h i ((hp a ha).2 i (Finsupp.mem_support_iff.mp hi))]

end PolynomialSupport

section TriangularSubstitution

variable {σ : Type*} [Fintype σ] {d : ℕ}

private abbrev Corrections (rank : σ → ℕ) (p : Fin d → MvPolynomial σ ℝ) : Prop :=
  ∀ j, Supported rank j.val 2 (p j)

private abbrev UpperSupport (rank : σ → ℕ) (p : Fin d → MvPolynomial σ ℝ) : Prop :=
  ∀ j, Supported rank (j.val + 1) 1 (p j)

private theorem Supported.neg {rank : σ → ℕ} {l n : ℕ} {p : MvPolynomial σ ℝ}
    (hp : Supported rank l n p) : Supported rank l n (-p) := by
  intro a ha
  exact hp a (by simpa using ha)

private theorem corrections_add (rank : σ → ℕ) {p q : Fin d → MvPolynomial σ ℝ}
    (hp : Corrections rank p) (hq : Corrections rank q) :
    Corrections rank (fun j => p j + q j) :=
  fun j => (hp j).add (hq j)

private theorem Supported.of_correction {rank : σ → ℕ} {j : Fin d}
    {p : MvPolynomial σ ℝ} (hp : Supported rank j.val 2 p) :
    Supported rank (j.val + 1) 1 p := hp.weaken (by omega) (by omega)

private def solveTriangular (P : Fin d → MvPolynomial (Fin d) ℝ)
    (input : Fin d → MvPolynomial σ ℝ) (j : Fin d) : MvPolynomial σ ℝ :=
  input j - MvPolynomial.aeval (fun i => if _h : i < j then solveTriangular P input i else 0) (P j)
termination_by j.val
decreasing_by exact _h

private theorem solve_correction (rank : σ → ℕ) (P : Fin d → MvPolynomial (Fin d) ℝ)
    (hP : Corrections Fin.val P) (input : Fin d → MvPolynomial σ ℝ)
    (hinput : UpperSupport rank input) (j : Fin d) :
    Supported rank j.val 2 (solveTriangular P input j - input j) := by
  induction j using Fin.strong_induction_on with
  | h j ih =>
    rw [solveTriangular, sub_right_comm, sub_self, zero_sub]
    apply Supported.neg
    apply supported_aeval (hP j)
    intro i hij
    change i < j at hij
    rw [dite_eq_left hij]
    have hh := (ih i hij).of_correction.add (hinput i)
    have he : solveTriangular P input i - input i + input i = solveTriangular P input i :=
      sub_add_cancel _ _
    rw [he] at hh
    exact hh.weaken (by omega) le_rfl

omit [Fintype σ] in
private theorem solve_eval (P : Fin d → MvPolynomial (Fin d) ℝ)
    (hP : Corrections Fin.val P) (input : Fin d → MvPolynomial σ ℝ)
    (t : σ → ℝ) (x : Fin d → ℝ)
    (hx : ∀ j, (input j).eval t = x j + (P j).eval x) (j : Fin d) :
    (solveTriangular P input j).eval t = x j := by
  induction j using Fin.strong_induction_on with
  | h j ih =>
    rw [solveTriangular, map_sub, eval_substitute, hx]
    have he : (P j).eval (fun i =>
        (if _h : i < j then solveTriangular P input i else 0).eval t) = (P j).eval x := by
      apply eval_agree_on_earlier (hP j)
      intro i hi
      change i < j at hi
      rw [dite_eq_left hi, ih i hi]
    rw [he, add_sub_cancel_right]

end TriangularSubstitution

section TriangularBCH

open LieAlgebrasAndRepresentations
open scoped LocalUniformity.BchPolynomialSpec

variable {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
variable {σ : Type*} [Fintype σ]

private def Represents (B : AdaptedIntegralBasis M d) (p : Fin d → MvPolynomial σ ℝ)
    (f : (σ → ℝ) → N.Algebra) : Prop :=
  ∀ t j, (p j).eval t = B.basis.repr (f t) j

omit [Fintype σ] in
private theorem Represents.add {B : AdaptedIntegralBasis M d} {p q : Fin d → MvPolynomial σ ℝ}
    {f g : (σ → ℝ) → N.Algebra} (hp : Represents B p f) (hq : Represents B q g) :
    Represents B (fun j => p j + q j) (fun t => f t + g t) := by
  intro t j
  simp [hp t j, hq t j]

omit [Fintype σ] in
private theorem Represents.rat_smul {B : AdaptedIntegralBasis M d}
    {p : Fin d → MvPolynomial σ ℝ} {f : (σ → ℝ) → N.Algebra}
    (hp : Represents B p f) (a : ℚ) :
    Represents B (fun j => (a : ℝ) • p j) (fun t => a • f t) := by
  intro t j
  change ((a : ℝ) • p j).eval t = B.basis.repr ((a : ℝ) • f t) j
  rw [smul_eq_C_mul, map_mul, eval_C, hp t j]
  simp

private theorem bracket_coord_zero (hfil : BchSpec.logarithmFiltrationStatement.{u, v})
    (B : AdaptedIntegralBasis M d) (i j l : Fin d) (h : ¬ (i < l ∧ j < l)) :
    B.basis.repr ⁅B.basis i, B.basis j⁆ l = 0 := by
  have hr (a b : Fin d) (hab : l ≤ b) :
      B.basis.repr ⁅B.basis a, B.basis b⁆ l = 0 := by
    have hm : B.basis b ∈ basisTail (fun m => B.basis m) b.val :=
      Submodule.subset_span ⟨b, by exact Nat.le_refl b.val, rfl⟩
    exact (mem_tail_iff_coords B.basis _ _).mp
      (bracket_mem_next_tail hfil B b (B.basis a) _ hm) l (Nat.lt_succ_of_le hab)
  by_cases hi : i < l
  · exact hr i j (le_of_not_gt fun hj => h ⟨hi, hj⟩)
  · rw [← lie_skew, map_neg, Finsupp.neg_apply, hr j i (le_of_not_gt hi), neg_zero]

private def bracketCoordinates (B : AdaptedIntegralBasis M d)
    (p q : Fin d → MvPolynomial σ ℝ) (l : Fin d) : MvPolynomial σ ℝ :=
  ∑ i, ∑ j, (B.basis.repr ⁅B.basis i, B.basis j⁆ l) • (p i * q j)

omit [Fintype σ] in
private theorem Represents.bracket {B : AdaptedIntegralBasis M d} {p q : Fin d → MvPolynomial σ ℝ}
    {f g : (σ → ℝ) → N.Algebra} (hp : Represents B p f) (hq : Represents B q g) :
    Represents B (bracketCoordinates B p q) (fun t => ⁅f t, g t⁆) := by
  intro t l
  simp only [bracketCoordinates, smul_eq_C_mul, map_sum, map_mul, eval_C, hp t, hq t]
  let c := B.basis.coord l
  calc
    _ = c ⁅(∑ i, B.basis.repr (f t) i • B.basis i), (∑ j, B.basis.repr (g t) j • B.basis j)⁆ := by
      rw [sum_lie_sum]
      simp [smul_lie, lie_smul, c, mul_left_comm, mul_comm]
    _ = _ := by rw [B.basis.sum_repr, B.basis.sum_repr]; rfl

private theorem bracket_corrections (hfil : BchSpec.logarithmFiltrationStatement.{u, v})
    (B : AdaptedIntegralBasis M d) (rank : σ → ℕ) {p q : Fin d → MvPolynomial σ ℝ}
    (hp : UpperSupport rank p) (hq : UpperSupport rank q) :
    Corrections rank (bracketCoordinates B p q) := by
  classical
  intro l
  apply supported_sum
  intro i _
  apply supported_sum
  intro j _
  by_cases h : i < l ∧ j < l
  · exact ((hp i).weaken (Nat.succ_le_of_lt h.1) le_rfl |>.mul
      ((hq j).weaken (Nat.succ_le_of_lt h.2) le_rfl)).smul _
  · simp only [bracket_coord_zero hfil B i j l h, zero_smul]
    exact supported_zero _ _ _

private theorem word_supported (hfil : BchSpec.logarithmFiltrationStatement.{u, v})
    (B : AdaptedIntegralBasis M d) (rank : σ → ℕ) {τ : Type*}
    {f : τ → (σ → ℝ) → N.Algebra}
    (hf : ∀ a, ∃ p, Represents B p (f a) ∧ UpperSupport rank p) (w : NilpotentBCH.Word τ) :
    ∃ p, Represents B p (fun t => w.eval (k := ℚ) (fun a => f a t)) ∧ UpperSupport rank p := by
  induction w with
  | letter a => exact hf a
  | bracket a b ha hb =>
    obtain ⟨p, hp, hs⟩ := ha
    obtain ⟨q, hq, hs'⟩ := hb
    exact ⟨bracketCoordinates B p q, hp.bracket hq,
      fun l => (bracket_corrections hfil B rank hs hs' l).of_correction⟩

private def bracketPart {A τ : Type*} [LieRing A] [LieAlgebra ℝ A] (input : τ → A) :
    NilpotentBCH.Polynomial ℚ τ → A
  | [] => 0
  | (_, .letter _) :: tail => bracketPart input tail
  | (c, .bracket a b) :: tail =>
    c • ⁅a.eval (k := ℚ) input, b.eval (k := ℚ) input⁆ + bracketPart input tail

private theorem word_on_line {A τ : Type*} [LieRing A] [LieAlgebra ℝ A] (x : A) (r : τ → ℚ)
    (w : NilpotentBCH.Word τ) :
    ∃ c : ℚ, w.eval (k := ℚ) (fun a => r a • x) = c • x := by
  induction w with
  | letter a => exact ⟨r a, rfl⟩
  | bracket a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    refine ⟨0, ?_⟩
    rw [NilpotentBCH.Word.eval, hc, hd, smul_lie, lie_smul, lie_self, smul_zero, smul_zero, zero_smul]

private theorem eval_axis_split {A : Type*} [LieRing A] [LieAlgebra ℝ A] (x y : A)
    (p : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)) :
    p.eval (NilpotentBCH.inputMap x y) =
    p.eval (NilpotentBCH.inputMap x 0) + p.eval (NilpotentBCH.inputMap 0 y) +
      bracketPart (NilpotentBCH.inputMap x y) p := by
  have hx : ⇑(NilpotentBCH.inputMap (k := ℚ) x 0) = fun a => a 0 • x := by
    ext a
    change a 0 • x + a 1 • (0 : A) = _
    simp
  have hy : ⇑(NilpotentBCH.inputMap (k := ℚ) 0 y) = fun a => a 1 • y := by
    ext a
    change a 0 • (0 : A) + a 1 • y = _
    simp
  induction p with
  | nil => simp [NilpotentBCH.Polynomial.eval, bracketPart]
  | cons head p ih =>
    obtain ⟨c, a | ⟨a, b⟩⟩ := head
    · simp only [NilpotentBCH.Polynomial.eval, List.map_cons, List.sum_cons,
        NilpotentBCH.Word.eval, bracketPart] at ih ⊢
      rw [ih]
      change c • (a 0 • x + a 1 • y) + _ = _
      simp only [hx, hy, smul_add]
      abel
    · have ha (i : Fin 2) (z : A) :
          ⁅a.eval (k := ℚ) (fun r : FormalBCH.Two ℚ => r i • z),
            b.eval (k := ℚ) (fun r : FormalBCH.Two ℚ => r i • z)⁆ = 0 := by
        obtain ⟨c₁, hc₁⟩ := word_on_line z (fun r : FormalBCH.Two ℚ => r i) a
        obtain ⟨c₂, hc₂⟩ := word_on_line z (fun r : FormalBCH.Two ℚ => r i) b
        rw [hc₁, hc₂, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      simp only [NilpotentBCH.Polynomial.eval, List.map_cons, List.sum_cons, bracketPart,
        NilpotentBCH.Word.eval, hx, hy, ha, smul_zero, zero_add] at ih ⊢
      rw [ih]
      abel

private theorem bracket_part_supported (hfil : BchSpec.logarithmFiltrationStatement.{u, v})
    (B : AdaptedIntegralBasis M d) (rank : σ → ℕ) {τ : Type*}
    {f : τ → (σ → ℝ) → N.Algebra}
    (hf : ∀ a, ∃ p, Represents B p (f a) ∧ UpperSupport rank p)
    (l : NilpotentBCH.Polynomial ℚ τ) :
    ∃ p, Represents B p (fun t => bracketPart (fun a => f a t) l) ∧ Corrections rank p := by
  induction l with
  | nil =>
    exact ⟨fun _ => 0, fun _ _ => by simp [bracketPart], fun _ => supported_zero _ _ _⟩
  | cons head l ih =>
    obtain ⟨c, a | ⟨a, b⟩⟩ := head
    · exact ih
    · obtain ⟨p, hp, hps⟩ := word_supported hfil B rank hf a
      obtain ⟨q, hq, hqs⟩ := word_supported hfil B rank hf b
      obtain ⟨r, hr, hrs⟩ := ih
      exact ⟨_, (hp.bracket hq |>.rat_smul c).add hr, fun j =>
        (bracket_corrections hfil B rank hps hqs j |>.smul (c : ℝ)).add (hrs j)⟩

private theorem mul_corrections (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v}) (hcoord : BchSpec.coordinateLawStatement.{u, v})
    (hfil : BchSpec.logarithmFiltrationStatement.{u, v})
    (B : AdaptedIntegralBasis M d) (rank : σ → ℕ) {p q : Fin d → MvPolynomial σ ℝ}
    {f g : (σ → ℝ) → N.Algebra} (hp : Represents B p f) (hq : Represents B q g)
    (hps : UpperSupport rank p) (hqs : UpperSupport rank q)
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) :
    ∃ r, Corrections rank r ∧ Represents B (fun j => p j + q j + r j)
      (fun t => N.log (N.exp (f t) * N.exp (g t))) := by
  let P := NilpotentBCH.truncatedPolynomial ℚ s
  have haxis (x : N.Algebra) :
      P.eval (NilpotentBCH.inputMap x 0) = x ∧ P.eval (NilpotentBCH.inputMap 0 x) = x := by
    have H (x y : N.Algebra) :
        P.eval (NilpotentBCH.inputMap x y) = N.log (N.exp x * N.exp y) := by
      rw [hcoord N s hs, (hd N).1 x, (hd N).1 y]
      rfl
    exact ⟨by rw [H, exp_zero_of_integerPower hpow, mul_one, (hd N).1 x],
      by rw [H, exp_zero_of_integerPower hpow, one_mul, (hd N).1 x]⟩
  have hf (a : FormalBCH.Two ℚ) : ∃ z, Represents B z
      (fun t => NilpotentBCH.inputMap (f t) (g t) a) ∧ UpperSupport rank z :=
    ⟨_, (hp.rat_smul (a 0)).add (hq.rat_smul (a 1)), fun j =>
      ((hps j).smul _).add ((hqs j).smul _)⟩
  obtain ⟨r, hr, hrs⟩ := bracket_part_supported hfil B rank hf P
  refine ⟨r, hrs, fun t j => ?_⟩
  change (p j + q j + r j).eval t = B.basis.repr (N.log (N.exp (f t) * N.exp (g t))) j
  rw [hcoord N s hs, (hd N).1 (f t), (hd N).1 (g t)]
  change (p j + q j + r j).eval t = B.basis.repr (P.eval (NilpotentBCH.inputMap (f t) (g t))) j
  rw [eval_axis_split, (haxis (f t)).1, (haxis (g t)).2]
  simp [hp t j, hq t j, hr t j]

end TriangularBCH

section ChartLaws

variable {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}

private theorem ordered_exp_correction (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v}) (hc : BchSpec.coordinateLawStatement.{u, v})
    (hf : BchSpec.logarithmFiltrationStatement.{u, v}) (B : AdaptedIntegralBasis M d)
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) :
    ∃ P : Fin d → MvPolynomial (Fin d) ℝ, Corrections Fin.val P ∧
      ∀ t j, B.basis.repr (N.log (orderedExponential (fun i => B.basis i) t)) j =
        t j + (P j).eval t := by
  classical
  let W (l : List (Fin d)) (j : Fin d) : MvPolynomial (Fin d) ℝ :=
    (l.count j : ℝ) • X j
  have Wsup (l : List (Fin d)) : UpperSupport Fin.val (W l) :=
    fun j => (supported_X Fin.val (Nat.lt_succ_self j.val)).smul _
  have hright (g : N.G) : N.exp (N.log g) = g := (hd N).2.1 g
  have logOne : N.log (1 : N.G) = 0 := by rw [← exp_zero_of_integerPower hpow]; exact (hd N).1 0
  have h (l : List (Fin d)) : ∃ P, Corrections Fin.val P ∧
      Represents B (fun j => W l j + P j)
        (fun t => N.log (l.map (fun i => N.exp (t i • B.basis i))).prod) := by
    induction l with
    | nil => exact ⟨fun _ => 0, fun _ => supported_zero _ _ _, fun t j => by simp [W, logOne]⟩
    | cons i l ih =>
      obtain ⟨P, hPs, hP⟩ := ih
      let e (j : Fin d) : MvPolynomial (Fin d) ℝ := if i = j then X j else 0
      have he : Represents B e (fun t => t i • B.basis i) := by
        intro t j
        by_cases hij : i = j
        · subst j
          simp [e]
        · simp [e, hij]
      have hes : UpperSupport Fin.val e := by
        intro j
        by_cases hij : i = j
        · simpa [e, hij] using supported_X Fin.val (Nat.lt_succ_self j.val)
        · simpa [e, hij] using supported_zero Fin.val (j.val + 1) 1
      obtain ⟨Q, hQs, hQ⟩ := mul_corrections hd hpow hc hf B Fin.val he hP hes
        (fun j => (Wsup l j).add (hPs j).of_correction) s hs
      refine ⟨fun j => P j + Q j, corrections_add _ hPs hQs, fun t j => ?_⟩
      have hW : W (i :: l) j = e j + W l j := by
        by_cases hij : i = j
        · subst j
          simp [W, e, add_smul, add_comm]
        · simp [W, e, hij]
      change (W (i :: l) j + (P j + Q j)).eval t = _
      rw [hW]
      simp only [← add_assoc]
      simpa only [← add_assoc, hright, List.map_cons, List.prod_cons] using hQ t j
  obtain ⟨P, hPs, hP⟩ := h (List.finRange d)
  refine ⟨P, hPs, fun t j => ?_⟩
  simpa [orderedExponential, List.ofFn_eq_map, W, List.count_finRange] using (hP t j).symm

private theorem forward_chart_substitute {σ : Type*} [Fintype σ]
    (B : AdaptedIntegralBasis M d) (rank : σ → ℕ)
    (P : Fin d → MvPolynomial (Fin d) ℝ) (hP : Corrections Fin.val P)
    (hForward : ∀ t j, B.basis.repr (N.log (orderedExponential (fun i => B.basis i) t)) j =
      t j + (P j).eval t)
    (q : Fin d → MvPolynomial σ ℝ) (hq : UpperSupport rank q) :
    ∃ r, Corrections rank r ∧ Represents B (fun j => q j + r j) (fun t =>
      N.log (orderedExponential (fun i => B.basis i) (fun i => (q i).eval t))) := by
  refine ⟨fun j => MvPolynomial.aeval q (P j), fun j => supported_aeval (hP j) q ?_, ?_⟩
  · intro i hi
    exact (hq i).weaken hi le_rfl
  · intro t j
    rw [hForward, map_add, eval_substitute]

private theorem chart_from_log_polynomials {α : Type*} [Fintype α]
    (B : AdaptedIntegralBasis M d) (P : Fin d → MvPolynomial (Fin d) ℝ)
    (hP : Corrections Fin.val P)
    (hForward : ∀ t j, B.basis.repr (N.log (orderedExponential (fun i => B.basis i) t)) j =
      t j + (P j).eval t)
    {g : (α × Fin d → ℝ) → N.G} {p l : Fin d → MvPolynomial (α × Fin d) ℝ}
    (hp : Represents B p (fun t => N.log (g t)))
    (hl : UpperSupport (fun x => x.2.val) l)
    (hpl : Corrections (fun x => x.2.val) (fun j => p j - l j)) :
    BasisSpec.IsTriangularPolynomial (fun t j => (l j).eval t)
      (fun t => B.orderedChart (g t)) := by
  have hps : UpperSupport (fun x : α × Fin d => x.2.val) p := by
    intro j
    simpa only [sub_add_cancel] using (hpl j).of_correction.add (hl j)
  intro j
  refine ⟨solveTriangular P p j - p j + (p j - l j), ?_, ?_⟩
  · intro a ha
    have h := ((solve_correction _ P hP p hps j).add (hpl j)) a ha
    exact ⟨by simpa only [weight_eq_sum] using h.1, h.2⟩
  · intro t
    have hx : ∀ i, (p i).eval t =
        B.orderedChart (g t) i + (P i).eval (B.orderedChart (g t)) := by
      intro i
      rw [hp t i, ← hForward]
      have he : orderedExponential (fun z => B.basis z) (B.orderedChart (g t)) = g t :=
        (Equiv.ofBijective _ B.bijective).apply_symm_apply (g t)
      rw [he]
    have hsolve := solve_eval P hP p t (B.orderedChart (g t)) hx j
    simp only [map_add, map_sub, hsolve]
    ring

private theorem chart_linear_substitution {α : Type*} [Fintype α]
    (B : AdaptedIntegralBasis M d) (P : Fin d → MvPolynomial (Fin d) ℝ)
    (hP : Corrections Fin.val P)
    (hForward : ∀ t j, B.basis.repr (N.log (orderedExponential (fun i => B.basis i) t)) j =
      t j + (P j).eval t)
    (a : α) :
    ∃ R : Fin d → MvPolynomial (α × Fin d) ℝ, Corrections (fun x => x.2.val) R ∧
      Represents B (fun j => X (a, j) + R j) (fun t =>
        N.log (orderedExponential (fun i => B.basis i) (fun i => t (a, i)))) := by
  obtain ⟨R, hRs, hR⟩ :=
    forward_chart_substitute B (fun x : α × Fin d => x.2.val) P hP hForward
      (fun j => X (a, j)) (fun j => supported_X _ (Nat.lt_succ_self j.val))
  exact ⟨R, hRs, fun t j => by simpa using hR t j⟩

theorem triangularChartLaws_conditional
    (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v})
    (hc : BchSpec.coordinateLawStatement.{u, v})
    (hf : BchSpec.logarithmFiltrationStatement.{u, v}) :
    BasisSpec.triangularChartLawsStatement.{u, v} := by
  intro N k d M B
  obtain ⟨L, _⟩ := hf N k M.toFilteredLieGroup
  have hs := lowerCentral_eq_bot L
  obtain ⟨P, hP, hForward⟩ := ordered_exp_correction hd hpow hc hf B k hs
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨R, hRs, hR⟩ := chart_linear_substitution B P hP hForward ()
    intro j
    refine ⟨R j, ?_, fun t => ?_⟩
    · intro a ha
      have h := hRs j a ha
      exact ⟨by simpa only [weight_eq_sum] using h.1, h.2⟩
    · simpa using (hR t j).symm
  · let l (j : Fin d) : MvPolynomial (Unit × Fin d) ℝ := X ((), j)
    have hp : Represents B l (fun t =>
        N.log (N.exp (B.basis.equivFun.symm (fun j => t ((), j))))) := by
      intro t j
      change (X ((), j)).eval t = B.basis.repr (N.log (N.exp (B.basis.equivFun.symm _))) j
      rw [(hd N).1 (B.basis.equivFun.symm _), eval_X]
      simpa only [Module.Basis.equivFun_apply] using
        (congrFun (B.basis.equivFun.apply_symm_apply (fun i => t ((), i))) j).symm
    simpa only [l, eval_X] using
      chart_from_log_polynomials B P hP hForward hp
        (fun j => supported_X _ (Nat.lt_succ_self j.val))
        (fun j => by simpa only [l, sub_self] using supported_zero _ j.val 2)
  · let E := orderedExponential (fun i => B.basis i)
    obtain ⟨R, hRs, hR⟩ := chart_linear_substitution B P hP hForward false
    obtain ⟨S, hSs, hS⟩ := chart_linear_substitution B P hP hForward true
    have h₁ := fun (j : Fin d) => (supported_X (fun x : Bool × Fin d => x.2.val)
      (i := (false, j)) (Nat.lt_succ_self j.val))
    have h₂ := fun (j : Fin d) => (supported_X (fun x : Bool × Fin d => x.2.val)
      (i := (true, j)) (Nat.lt_succ_self j.val))
    obtain ⟨T, hTs, hT⟩ :=
      mul_corrections hd hpow hc hf B (fun x : Bool × Fin d => x.2.val) hR hS
        (fun j => (h₁ j).add (hRs j).of_correction)
        (fun j => (h₂ j).add (hSs j).of_correction) k hs
    have hright (g : N.G) : N.exp (N.log g) = g := (hd N).2.1 g
    have hp : Represents B (fun j => (X (false, j) + R j) + (X (true, j) + S j) + T j)
        (fun t => N.log (E (fun i => t (false, i)) * E (fun i => t (true, i)))) := by
      simpa only [hright] using hT
    have hpl : Corrections (fun x : Bool × Fin d => x.2.val)
        (fun j => (X (false, j) + R j) + (X (true, j) + S j) + T j -
          (X (false, j) + X (true, j))) := by
      intro j
      have he : (X (false, j) + R j) + (X (true, j) + S j) + T j -
          (X (false, j) + X (true, j)) = R j + S j + T j := by ring
      dsimp only
      rw [he]
      exact ((hRs j).add (hSs j)).add (hTs j)
    simpa only [map_add, eval_X, E] using
      chart_from_log_polynomials B P hP hForward hp (fun j => (h₁ j).add (h₂ j)) hpl
  · obtain ⟨R, hRs, hR⟩ := chart_linear_substitution B P hP hForward ()
    let E := orderedExponential (fun i => B.basis i)
    have hinv (g : N.G) : N.log g⁻¹ = -N.log g := by
      have hh := hpow N g (-1 : ℤ)
      simp only [NilpotentLieGroup.realPower, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
        zpow_neg, zpow_one] at hh
      rw [← hh, (hd N).1 (-N.log g)]
    have hp : Represents B (fun j => -(X ((), j) + R j))
        (fun t => N.log ((E (fun i => t ((), i)))⁻¹)) := by
      intro t j
      change (-(X ((), j) + R j)).eval t = B.basis.repr (N.log ((E _)⁻¹)) j
      simp only [hinv, map_neg, Finsupp.neg_apply]
      exact congrArg Neg.neg (hR t j)
    have hpl : Corrections (fun x : Unit × Fin d => x.2.val)
        (fun j => -(X ((), j) + R j) - (-X ((), j))) := by
      intro j
      simpa only [neg_add, add_sub_cancel_left] using (hRs j).neg
    simpa only [map_neg, eval_X, E] using
      chart_from_log_polynomials B P hP hForward hp
        (fun j => (supported_X (fun x : Unit × Fin d => x.2.val)
          (i := ((), j)) (Nat.lt_succ_self j.val)).neg) hpl

end ChartLaws

section LowBCH
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebrasAndRepresentations
open scoped LocalUniformity.BchPolynomialSpec

private theorem bch_first_terms {A : Type*} [LieRing A] [LieAlgebra ℝ A] (x y : A) :
    let part := fun n =>
      (NilpotentBCH.coefficientPolynomial ℚ n).eval (NilpotentBCH.inputMap x y)
    part 0 = 0 ∧ part 1 = x + y ∧ part 2 = (2 : ℝ)⁻¹ • ⁅x, y⁆ := by
  classical
  let X₁ : FormalBCH.Two ℚ := Pi.single 0 1
  let X₂ : FormalBCH.Two ℚ := Pi.single 1 1
  let W₁ : NilpotentBCH.Word (FormalBCH.Two ℚ) := .letter X₁
  let W₂ : NilpotentBCH.Word (FormalBCH.Two ℚ) := .letter X₂
  let P₁ : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ) := [(1, W₁), (1, W₂)]
  let P₂ : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ) := [((2 : ℚ)⁻¹, .bracket W₁ W₂)]
  have hTensor₁ : P₁.eval (TensorAlgebra.ι ℚ) =
      PowerSeries.coeff 1 (FormalBCH.universalBCH ℚ).val := by
    rw [FormalBCH.cubic_spec ℚ 1 (by decide)]
    norm_num [FormalBCH.cubic, FormalBCH.X, FormalBCH.Y, FormalBCH.letter_coeff,
      Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_smul,
      map_add, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_succ, P₁, W₁, W₂, X₁, X₂,
      NilpotentBCH.Polynomial.eval, NilpotentBCH.Word.eval]
  have hTensor₂ : P₂.eval (TensorAlgebra.ι ℚ) =
      PowerSeries.coeff 2 (FormalBCH.universalBCH ℚ).val := by
    rw [FormalBCH.cubic_spec ℚ 2 (by decide)]
    norm_num [FormalBCH.cubic, FormalBCH.X, FormalBCH.Y, FormalBCH.letter_coeff,
      Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_smul,
      map_add, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_succ, P₂, W₁, W₂, X₁, X₂,
      NilpotentBCH.Polynomial.eval, NilpotentBCH.Word.eval, LieRing.of_associative_ring_bracket]
  have hz : NilpotentBCH.coefficientPolynomial ℚ 0 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have hh := (NilpotentBCH.coefficient_spec ℚ 0).1 a ha
    exact (Nat.ne_of_gt (NilpotentBCH.Word.length_pos a.2)) hh
  have h₁ := NilpotentBCH.Polynomial.eval_eq_of_tensor_eq (NilpotentBCH.inputMap x y)
    _ P₁ ((NilpotentBCH.coefficient_spec ℚ 1).2.trans hTensor₁.symm)
  have h₂ := NilpotentBCH.Polynomial.eval_eq_of_tensor_eq (NilpotentBCH.inputMap x y)
    _ P₂ ((NilpotentBCH.coefficient_spec ℚ 2).2.trans hTensor₂.symm)
  have e₁ : NilpotentBCH.inputMap (k := ℚ) x y X₁ = x := by
    change (X₁ 0) • x + (X₁ 1) • y = x
    simp [X₁]
  have e₂ : NilpotentBCH.inputMap (k := ℚ) x y X₂ = y := by
    change (X₂ 0) • x + (X₂ 1) • y = y
    simp [X₂]
  refine ⟨by simp [hz, NilpotentBCH.Polynomial.eval], ?_, ?_⟩
  · simpa [P₁, W₁, W₂, NilpotentBCH.Polynomial.eval, NilpotentBCH.Word.eval, e₁, e₂] using h₁
  · refine h₂.trans ?_
    simp only [P₂, W₁, W₂, NilpotentBCH.Polynomial.eval, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, NilpotentBCH.Word.eval, e₁, e₂]
    change (((2 : ℚ)⁻¹ : ℚ) : ℝ) • ⁅x, y⁆ = (2 : ℝ)⁻¹ • ⁅x, y⁆
    norm_num

end LowBCH

section HigherDegrees

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

private abbrev High (n : ℕ) (p : MvPolynomial σ ℝ) := Supported (fun _ => 0) 1 n p

private theorem high_of_supported {rank : σ → ℕ} {l n : ℕ} {p : MvPolynomial σ ℝ}
    (hp : Supported rank l n p) : High n p :=
  fun a ha => ⟨(hp a ha).1, fun _ _ => Nat.zero_lt_succ 0⟩

private theorem Supported.sub {rank : σ → ℕ} {l n : ℕ} {p q : MvPolynomial σ ℝ}
    (hp : Supported rank l n p) (hq : Supported rank l n q) :
    Supported rank l n (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

private theorem high_mul_sub {m n : ℕ} {a b c d : MvPolynomial σ ℝ}
    (hac : High (m + 1) (a - c)) (hbd : High (n + 1) (b - d))
    (hc : High m c) (hb : High n b) : High (m + n + 1) (a * b - c * d) := by
  have h : a * b - c * d = (a - c) * b + c * (b - d) := by ring
  rw [h]
  exact (hac.mul hb).weaken le_rfl (by omega) |>.add
    ((hc.mul hbd).weaken le_rfl (by omega))

private theorem high_pow_sub {a b : MvPolynomial σ ℝ}
    (hab : High 2 (a - b)) (ha : High 1 a) (hb : High 1 b) (n : ℕ) :
    High (n + 1) (a ^ n - b ^ n) := by
  induction n with
  | zero => simpa using (supported_zero (fun _ : σ => 0) 1 1)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hh : High n (b ^ n) := by simpa using hb.pow n
    exact high_mul_sub ih hab hh ha

private theorem high_prod_sub {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (p q : ι → MvPolynomial σ ℝ)
    (hp : ∀ i ∈ s, High (m i) (p i)) (hq : ∀ i ∈ s, High (m i) (q i))
    (hpq : ∀ i ∈ s, High (m i + 1) (p i - q i)) :
    High ((∑ i ∈ s, m i) + 1) ((∏ i ∈ s, p i) - ∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (supported_zero (fun _ : σ => 0) 1 1)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    have hp' := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    have hq' := fun j hj => hq j (Finset.mem_insert_of_mem hj)
    exact high_mul_sub (hpq i (Finset.mem_insert_self _ _))
      (ih hp' hq' fun j hj => hpq j (Finset.mem_insert_of_mem hj))
      (hq i (Finset.mem_insert_self _ _)) (supported_prod _ 1 s m p hp')

private theorem high_substitution_difference {p : MvPolynomial τ ℝ} (hp : High 2 p)
    (a b : τ → MvPolynomial σ ℝ) (ha : ∀ i, High 1 (a i))
    (hb : ∀ i, High 1 (b i)) (hab : ∀ i, High 2 (a i - b i)) :
    High 3 (MvPolynomial.aeval a p - MvPolynomial.aeval b p) := by
  classical
  rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine supported_sum _ _ _ _ _ (fun e he => ?_)
  rw [aeval_monomial, aeval_monomial]
  change High 3 (C (p.coeff e) * _ - C (p.coeff e) * _)
  rw [← mul_sub, ← smul_eq_C_mul]
  simp only [Finsupp.prod]
  have hd := high_prod_sub e.support e (fun i => a i ^ e i) (fun i => b i ^ e i)
    (fun i _ => by simpa using (ha i).pow (e i))
    (fun i _ => by simpa using (hb i).pow (e i))
    (fun i _ => high_pow_sub (hab i) (ha i) (hb i) (e i))
  have hh := (hp e he).1
  rw [weight_eq_sum] at hh
  exact (hd.weaken le_rfl (by change 3 ≤ e.sum (fun _ n => n) + 1; omega)).smul _

private theorem coeff_zero_of_high {p : MvPolynomial σ ℝ} {n : ℕ} (hp : High n p)
    (a : σ →₀ ℕ) (ha : weight a < n) : p.coeff a = 0 := by
  apply notMem_support_iff.mp
  intro hm
  exact (Nat.not_le_of_lt ha) (hp a hm).1

end HigherDegrees

section BCHQuadratic

open LieAlgebrasAndRepresentations
open scoped LocalUniformity.BchPolynomialSpec

variable {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
variable {σ : Type*} [Fintype σ]

private theorem bracket_high (B : AdaptedIntegralBasis M d) {p q : Fin d → MvPolynomial σ ℝ}
    (m n : ℕ) (hp : ∀ j, High m (p j)) (hq : ∀ j, High n (q j)) :
    ∀ j, High (m + n) (bracketCoordinates B p q j) := by
  intro l
  apply supported_sum
  intro i _
  apply supported_sum
  intro j _
  exact ((hp i).mul (hq j)).smul _

private theorem word_high (B : AdaptedIntegralBasis M d) {τ : Type*}
    {f : τ → (σ → ℝ) → N.Algebra}
    (hf : ∀ a, ∃ p, Represents B p (f a) ∧ ∀ j, High 1 (p j)) (w : NilpotentBCH.Word τ) :
    ∃ p, Represents B p (fun t => w.eval (k := ℚ) (fun a => f a t)) ∧
      ∀ j, High w.length (p j) := by
  induction w with
  | letter a => exact hf a
  | bracket a b ha hb =>
    obtain ⟨p, hp, hs⟩ := ha
    obtain ⟨q, hq, hs'⟩ := hb
    exact ⟨bracketCoordinates B p q, hp.bracket hq, bracket_high B a.length b.length hs hs'⟩

private theorem bch_high_tail (B : AdaptedIntegralBasis M d) {τ : Type*}
    {f : τ → (σ → ℝ) → N.Algebra}
    (hf : ∀ a, ∃ p, Represents B p (f a) ∧ ∀ j, High 1 (p j))
    (l : NilpotentBCH.Polynomial ℚ τ) (hl : ∀ a ∈ l, 3 ≤ a.2.length) :
    ∃ p, Represents B p (fun t => l.eval (fun a => f a t)) ∧ ∀ j, High 3 (p j) := by
  induction l with
  | nil =>
    exact ⟨fun _ => 0, fun _ _ => by simp [NilpotentBCH.Polynomial.eval],
      fun _ => supported_zero _ _ _⟩
  | cons a l ih =>
    obtain ⟨p, hp, hps⟩ := word_high B hf a.2
    obtain ⟨q, hq, hqs⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    exact ⟨_, (hp.rat_smul a.1).add hq, fun j =>
      ((hps j).weaken le_rfl (hl a (List.mem_cons_self ..)) |>.smul (a.1 : ℝ)).add (hqs j)⟩

private theorem mul_quadratic (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hcoord : BchSpec.coordinateLawStatement.{u, v})
    (B : AdaptedIntegralBasis M d) {p q : Fin d → MvPolynomial σ ℝ}
    {f g : (σ → ℝ) → N.Algebra} (hp : Represents B p f) (hq : Represents B q g)
    (hps : ∀ j, High 1 (p j)) (hqs : ∀ j, High 1 (q j))
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) (hs₂ : 2 ≤ s) :
    ∃ r : Fin d → MvPolynomial σ ℝ, (∀ j, High 3 (r j)) ∧
      Represents B (fun j => p j + q j + (2 : ℝ)⁻¹ • bracketCoordinates B p q j + r j)
        (fun t => N.log (N.exp (f t) * N.exp (g t))) := by
  let tail := ((List.range (s - 2)).map (3 + ·)).flatMap (NilpotentBCH.coefficientPolynomial ℚ)
  have ht : ∀ a ∈ tail, 3 ≤ a.2.length := by
    intro a ha
    obtain ⟨n, hn, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hn
    rw [(NilpotentBCH.coefficient_spec ℚ _).1 a ha]
    omega
  have hinput (a : FormalBCH.Two ℚ) : ∃ z, Represents B z
      (fun t => NilpotentBCH.inputMap (f t) (g t) a) ∧ ∀ j, High 1 (z j) :=
    ⟨_, (hp.rat_smul (a 0)).add (hq.rat_smul (a 1)), fun j =>
      ((hps j).smul _).add ((hqs j).smul _)⟩
  obtain ⟨r, hr, hrs⟩ := bch_high_tail B hinput tail ht
  refine ⟨r, hrs, fun t j => ?_⟩
  have hw : s + 1 = 3 + (s - 2) := by omega
  have hsList : NilpotentBCH.truncatedPolynomial ℚ s =
      NilpotentBCH.truncatedPolynomial ℚ 2 ++ tail := by
    unfold NilpotentBCH.truncatedPolynomial tail
    rw [hw, List.range_add, List.flatMap_append]
  change (p j + q j + (2 : ℝ)⁻¹ • bracketCoordinates B p q j + r j).eval t =
    B.basis.repr (N.log (N.exp (f t) * N.exp (g t))) j
  rw [hcoord N s hs, (hd N).1 (f t), (hd N).1 (g t)]
  change _ = B.basis.repr ((NilpotentBCH.truncatedPolynomial ℚ s).eval
    (NilpotentBCH.inputMap (f t) (g t))) j
  rw [hsList, NilpotentBCH.Polynomial.eval_append]
  have low := bch_first_terms (f t) (g t)
  dsimp only at low
  have hlow : (NilpotentBCH.truncatedPolynomial ℚ 2).eval
      (NilpotentBCH.inputMap (f t) (g t)) =
      f t + g t + (2 : ℝ)⁻¹ • ⁅f t, g t⁆ := by
    change NilpotentBCH.product (k := ℚ) (1+1) (f t) (g t) = _
    rw [NilpotentBCH.product_succ 1, NilpotentBCH.product_succ 0, low.2.1, low.2.2]
    have hz : NilpotentBCH.product (k := ℚ) 0 (f t) (g t) = 0 := by
      simpa [NilpotentBCH.product, NilpotentBCH.truncatedPolynomial] using low.1
    rw [hz, zero_add]
  rw [hlow]
  have he (a : ℝ) (p : MvPolynomial σ ℝ) : (a • p).eval t = a * p.eval t := by
    rw [smul_eq_C_mul, map_mul, eval_C]
  simp only [map_add, he, hp t j, hq t j, hp.bracket hq t j, hr t j, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

end BCHQuadratic

section RationalBrackets

variable {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
variable {σ : Type*} [Fintype σ]

private theorem solve_high (P : Fin d → MvPolynomial (Fin d) ℝ)
    (hP : Corrections Fin.val P) (p : Fin d → MvPolynomial σ ℝ)
    (hp : ∀ j, High 1 (p j)) (j : Fin d) :
    High 2 (solveTriangular P p j - p j) := by
  induction j using Fin.strong_induction_on with
  | h j ih =>
    rw [solveTriangular, sub_right_comm, sub_self, zero_sub]
    apply Supported.neg
    apply supported_aeval (hP j)
    intro i hi
    change i < j at hi
    rw [dite_eq_left hi]
    have hi' := (ih i hi).weaken le_rfl (show 1 ≤ 2 by decide) |>.add (hp i)
    rwa [sub_add_cancel] at hi'

private theorem ordered_chart_polynomials
    (B : AdaptedIntegralBasis M d) (P : Fin d → MvPolynomial (Fin d) ℝ)
    (hP : Corrections Fin.val P)
    (hForward : ∀ t j, B.basis.repr (N.log (orderedExponential (fun i => B.basis i) t)) j =
      t j + (P j).eval t)
    (g : (σ → ℝ) → N.G) (p : Fin d → MvPolynomial σ ℝ)
    (hp : Represents B p (fun t => N.log (g t))) :
    ∃ a : Fin d → MvPolynomial σ ℝ,
      (∀ t j, (a j).eval t = B.orderedChart (g t) j) ∧
      (∀ j, p j = a j + MvPolynomial.aeval a (P j)) ∧
      ((∀ j, High 1 (p j)) → ∀ j, High 2 (a j - p j)) := by
  have hEq (t : σ → ℝ) (i : Fin d) :
      (p i).eval t = B.orderedChart (g t) i + (P i).eval (B.orderedChart (g t)) := by
    rw [hp t i, ← hForward]
    have he : orderedExponential (fun z => B.basis z) (B.orderedChart (g t)) = g t :=
      (Equiv.ofBijective _ B.bijective).apply_symm_apply (g t)
    rw [he]
  let a := solveTriangular P p
  have ha (t : σ → ℝ) (j : Fin d) : (a j).eval t = B.orderedChart (g t) j :=
    solve_eval P hP p t (B.orderedChart (g t)) (hEq t) j
  refine ⟨a, ha, fun j => MvPolynomial.funext (fun t => ?_), solve_high P hP p⟩
  simp only [map_add, eval_substitute, ha, hEq]

private theorem integer_single_exp (B : AdaptedIntegralBasis M d)
    (hpow : BchSpec.integerPowerStatement.{u, v}) (i : Fin d) (n : ℤ) :
    N.exp ((n : ℝ) • B.basis i) ∈ M.lattice := by
  classical
  let w : Fin d → ℤ := fun j => if j = i then n else 0
  have h := orderedExponential_mem_lattice B w
  have he : orderedExponential (fun i => B.basis i) (fun i => (w i : ℝ)) =
      N.exp ((n : ℝ) • B.basis i) := by
    unfold orderedExponential
    have hf (j : Fin d) (hj : j ≠ i) :
        N.exp ((w j : ℝ) • B.basis j) = 1 := by
      simp [w, hj, exp_zero_of_integerPower hpow]
    rw [prod_ofFn_eq_at_index _ i hf]
    simp [w]
  rwa [he] at h

theorem rationalBrackets_conditional
    (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v})
    (hc : BchSpec.coordinateLawStatement.{u, v})
    (hf : BchSpec.logarithmFiltrationStatement.{u, v}) :
    BasisSpec.rationalBracketsStatement.{u, v} := by
  classical
  intro N k d M B i j l
  obtain ⟨L, _⟩ := hf N k M.toFilteredLieGroup
  let s := max k 2
  have hs : N.lowerCentral (s + 1) = ⊥ := by
    have h := LieModule.antitone_lowerCentralSeries (R := ℝ)
      (L := N.Algebra) (M := N.Algebra) (show k ≤ s from le_max_left _ _)
    have hk : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra k = ⊥ :=
      by simpa [NilpotentLieGroup.lowerCentral] using lowerCentral_eq_bot L
    simpa [NilpotentLieGroup.lowerCentral, hk] using h
  obtain ⟨P, hP, hForward⟩ := ordered_exp_correction hd hpow hc hf B s hs
  let f (t : Bool → ℝ) := t false • B.basis i
  let g (t : Bool → ℝ) := t true • B.basis j
  let p (l : Fin d) : MvPolynomial Bool ℝ := if i = l then X false else 0
  let q (l : Fin d) : MvPolynomial Bool ℝ := if j = l then X true else 0
  have hp : Represents B p f := by
    intro t l
    by_cases h : i = l <;> simp [p, f, h]
  have hq : Represents B q g := by
    intro t l
    by_cases h : j = l <;> simp [q, g, h]
  have hps (l : Fin d) : High 1 (p l) := by
    dsimp only [p]
    split_ifs with h
    · exact supported_X _ (Nat.zero_lt_succ 0)
    · exact supported_zero _ _ _
  have hqs (l : Fin d) : High 1 (q l) := by
    dsimp only [q]
    split_ifs with h
    · exact supported_X _ (Nat.zero_lt_succ 0)
    · exact supported_zero _ _ _
  obtain ⟨r, hrs, hr⟩ := mul_quadratic hd hc B hp hq hps hqs s hs (le_max_right _ _)
  obtain ⟨r', hrs', hr'⟩ := mul_quadratic hd hc B hq hp hqs hps s hs (le_max_right _ _)
  let u (l : Fin d) := p l + q l + (2 : ℝ)⁻¹ • bracketCoordinates B p q l + r l
  let v (l : Fin d) := q l + p l + (2 : ℝ)⁻¹ • bracketCoordinates B q p l + r' l
  have hu (l : Fin d) : High 1 (u l) :=
    (((hps l).add (hqs l)).add
      ((bracket_high B 1 1 hps hqs l).weaken le_rfl (by decide) |>.smul _)).add
        ((hrs l).weaken le_rfl (by decide))
  have hv (l : Fin d) : High 1 (v l) :=
    (((hqs l).add (hps l)).add
      ((bracket_high B 1 1 hqs hps l).weaken le_rfl (by decide) |>.smul _)).add
        ((hrs' l).weaken le_rfl (by decide))
  let A (t : Bool → ℝ) := N.exp (f t) * N.exp (g t)
  let D (t : Bool → ℝ) := N.exp (g t) * N.exp (f t)
  obtain ⟨a, ha, haEq, haHigh⟩ := ordered_chart_polynomials B P hP hForward A u hr
  obtain ⟨b, hb, hbEq, hbHigh⟩ := ordered_chart_polynomials B P hP hForward D v hr'
  let e : Bool →₀ ℕ := Finsupp.single false 1 + Finsupp.single true 1
  have he : weight e = 2 := by simp [e, weight, Finset.sum_add_distrib]
  let c (l : Fin d) := B.basis.repr ⁅B.basis i, B.basis j⁆ l
  let mixed (l : Fin d) : MvPolynomial Bool ℝ := monomial e (c l)
  have heval (t : Bool → ℝ) (l : Fin d) : (mixed l).eval t = t false * t true * c l := by
    simp [mixed, e, eval_monomial, Finsupp.prod_fintype, mul_comm]
  have hdiff (l : Fin d) : u l - v l = mixed l + (r l - r' l) := by
    apply MvPolynomial.funext
    intro t
    have hx : (bracketCoordinates B p q l).eval t = t false * t true * c l := by
      rw [hp.bracket hq t l]
      simp [f, g, c, smul_lie, lie_smul, mul_assoc, mul_left_comm]
    have hy : (bracketCoordinates B q p l).eval t = -(t false * t true * c l) := by
      rw [hq.bracket hp t l]
      dsimp only [f, g]
      rw [smul_lie, lie_smul]
      have hskew : ⁅B.basis j, B.basis i⁆ = -⁅B.basis i, B.basis j⁆ :=
        (lie_skew (B.basis j) (B.basis i)).symm
      rw [hskew]
      simp only [map_smul, map_neg, Finsupp.smul_apply, Finsupp.neg_apply, smul_eq_mul, c]
      ring
    have hsmul (x : ℝ) (p : MvPolynomial Bool ℝ) : (x • p).eval t = x * p.eval t := by
      rw [smul_eq_C_mul, map_mul, eval_C]
    simp only [u, v, map_sub, map_add, hsmul, heval t l, hx, hy]
    ring
  have hmixed (l : Fin d) : High 2 (mixed l) := by
    intro a ha
    have h : a = e := by
      apply Finset.mem_singleton.mp
      exact support_monomial_subset ha
    exact ⟨by simp [h, he], fun _ _ => Nat.zero_lt_succ 0⟩
  have hab (l : Fin d) : High 2 (a l - b l) := by
    have h : a l - b l = (a l - u l) + (u l - v l) - (b l - v l) := by ring
    rw [h, hdiff]
    exact ((haHigh hu l).add ((hmixed l).add
      (((hrs l).sub (hrs' l)).weaken le_rfl (by decide)))).sub (hbHigh hv l)
  have ha₁ (l : Fin d) : High 1 (a l) := by
    simpa only [sub_add_cancel] using ((haHigh hu l).weaken le_rfl (show 1 ≤ 2 by decide)).add (hu l)
  have hb₁ (l : Fin d) : High 1 (b l) := by
    simpa only [sub_add_cancel] using ((hbHigh hv l).weaken le_rfl (show 1 ≤ 2 by decide)).add (hv l)
  have hSub := high_substitution_difference (high_of_supported (hP l)) a b ha₁ hb₁ hab
  have hAB : a l - b l = mixed l + (r l - r' l) -
      (MvPolynomial.aeval a (P l) - MvPolynomial.aeval b (P l)) := by
    rw [← hdiff, haEq, hbEq]
    ring
  have hcoeff : (a l - b l).coeff e = c l := by
    rw [hAB, coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_zero_of_high ((hrs l).sub (hrs' l)) e (by simp [he]),
      coeff_zero_of_high hSub e (by simp [he]), add_zero, sub_zero]
    simp [mixed, coeff_monomial]
  have hinteger (z : Bool → ℤ) : ∃ n : ℤ, (a l - b l).eval (fun t => (z t : ℝ)) = (n : ℝ) := by
    have hi := integer_single_exp B hpow i (z false)
    have hj := integer_single_exp B hpow j (z true)
    obtain ⟨na, hna⟩ := orderedChart_is_integral B (M.lattice.mul_mem hi hj)
    obtain ⟨nb, hnb⟩ := orderedChart_is_integral B (M.lattice.mul_mem hj hi)
    exact ⟨na l - nb l, by rw [map_sub, ha, hb, Int.cast_sub]; exact congrArg₂ (· - ·) (hna l) (hnb l)⟩
  obtain ⟨n, hn⟩ := factorialDenominators_conditional (a l - b l) _ le_rfl hinteger e
  rw [hcoeff] at hn
  exact rational_of_factorial_mul_eq_int hn

end RationalBrackets

section AlgebraicCoordinates

open LieAlgebrasAndRepresentations
open scoped LocalUniformity.BchPolynomialSpec

variable {A G : Type*} [LieRing A] [LieAlgebra ℝ A] [Group G]

private theorem word_in_commuting_pair (x y : A) (h : ⁅x, y⁆ = 0)
    (w : NilpotentBCH.Word (FormalBCH.Two ℚ)) :
    ∃ a b : ℚ, w.eval (k := ℚ) (NilpotentBCH.inputMap x y) = a • x + b • y := by
  induction w with
  | letter i => exact ⟨i 0, i 1, rfl⟩
  | bracket a b ha hb =>
    obtain ⟨r, s, he⟩ := ha
    obtain ⟨t, u, hf⟩ := hb
    have h' : ⁅y, x⁆ = 0 := by rw [← lie_skew, h, neg_zero]
    refine ⟨0, 0, ?_⟩
    simp [NilpotentBCH.Word.eval, he, hf, lie_add, add_lie, lie_smul, smul_lie, h, h']

private theorem bracketPart_eq_zero_of_commute (x y : A) (h : ⁅x, y⁆ = 0)
    (p : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)) :
    bracketPart (NilpotentBCH.inputMap x y) p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨r, a | ⟨a, b⟩⟩ := a
    · exact ih
    · obtain ⟨r₁, r₂, ha⟩ := word_in_commuting_pair x y h a
      obtain ⟨s₁, s₂, hb⟩ := word_in_commuting_pair x y h b
      have h' : ⁅y, x⁆ = 0 := by rw [← lie_skew, h, neg_zero]
      simp [bracketPart, ih, ha, hb, lie_add, add_lie, lie_smul, smul_lie, h, h']

private theorem exp_add_of_commuting (e : A ≃ G) (s : ℕ) (hzero : e 0 = 1)
    (hmul : ∀ x y, e (BchPolynomialSpec.lawValue s x y) = e x * e y)
    (x y : A) (h : ⁅x, y⁆ = 0) :
    e (x + y) = e x * e y := by
  have h1 (x : A) : BchPolynomialSpec.lawValue s x 0 = x := by
    apply e.injective
    rw [hmul, hzero, mul_one]
  have h2 (x : A) : BchPolynomialSpec.lawValue s 0 x = x := by
    apply e.injective
    rw [hmul, hzero, one_mul]
  have hsum : BchPolynomialSpec.lawValue s x y = x + y := by
    let p := NilpotentBCH.truncatedPolynomial ℚ s
    change p.eval (NilpotentBCH.inputMap x y) = _
    rw [eval_axis_split, bracketPart_eq_zero_of_commute x y h, add_zero]
    exact congrArg₂ (· + ·) (h1 x) (h2 y)
  rw [← hsum, hmul]

private theorem quotient_law_natural (I : LieIdeal ℝ A) (s : ℕ) (x y : A) :
    I.toSubmodule.mkQ (BchPolynomialSpec.lawValue s x y) =
      BchPolynomialSpec.lawValue (L := A ⧸ I) s (I.toSubmodule.mkQ x) (I.toSubmodule.mkQ y) := by
  let π : A →ₗ⁅ℚ⁆ A ⧸ I :=
    { toFun := I.toSubmodule.mkQ
      map_add' := map_add _
      map_smul' := fun r x => show I.toSubmodule.mkQ ((r : ℝ) • x) =
        (r : ℝ) • I.toSubmodule.mkQ x from map_smul _ _ _
      map_lie' := fun {_ _} => rfl }
  exact NilpotentBCH.product_naturality_same_cutoff s π x y

private def centralLineIdeal (V : A) (hV : ∀ x : A, ⁅x, V⁆ = 0) : LieIdeal ℝ A :=
  { Submodule.span ℝ {V} with
    lie_mem := by
      intro x y hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      simp [lie_smul, hV] }

private def expCentralLine (e : A ≃ G) (s : ℕ) (he₀ : e 0 = 1)
    (he : ∀ x y, e (BchPolynomialSpec.lawValue s x y) = e x * e y)
    (V : A) : Subgroup G where
  carrier := Set.range (fun t : ℝ => e (t • V))
  one_mem' := ⟨0, by simp [he₀]⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x + y, ?_⟩
    change e ((x + y) • V) = e (x • V) * e (y • V)
    rw [add_smul, exp_add_of_commuting e s he₀ he]
    simp [smul_lie, lie_smul]
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨-x, ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← exp_add_of_commuting e s he₀ he, ← add_smul, neg_add_cancel, zero_smul, he₀]
    simp [smul_lie, lie_smul]

private theorem expCentralLine_mem_center (e : A ≃ G) (s : ℕ) (he₀ : e 0 = 1)
    (he : ∀ x y, e (BchPolynomialSpec.lawValue s x y) = e x * e y)
    (V : A) (hV : ∀ x : A, ⁅x, V⁆ = 0) :
    expCentralLine e s he₀ he V ≤ Subgroup.center G := by
  rintro a ⟨t, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨x, rfl⟩ := e.surjective g
  have h₁ : ⁅x, t • V⁆ = 0 := by simp [lie_smul, hV]
  have h₂ : ⁅t • V, x⁆ = 0 := by rw [← lie_skew, h₁, neg_zero]
  rw [← exp_add_of_commuting e s he₀ he _ _ h₁, ← exp_add_of_commuting e s he₀ he _ _ h₂, add_comm]

end AlgebraicCoordinates

section LiftBasis

variable {A A' G G' : Type*} [AddCommGroup A] [AddCommGroup A'] [Module ℝ A] [Module ℝ A']
  [Group G] [Group G']

private def orderedProduct (e : A → G) {d : ℕ} (Y : Fin d → A) (t : Fin d → ℝ) : G :=
  (List.ofFn (fun i => e (t i • Y i))).prod

private theorem orderedProduct_snoc (e : A → G) {d : ℕ} (Y : Fin d → A) (V : A)
    (t : Fin (d + 1) → ℝ) :
    orderedProduct e (Fin.snoc Y V) t = orderedProduct e Y (Fin.init t) *
      e (t (Fin.last d) • V) := by
  unfold orderedProduct
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
  simp [Fin.init]

private theorem orderedProduct_map (e : A → G) (e' : A' → G') (π : G →* G')
    (p : A →ₗ[ℝ] A') (h : ∀ x, π (e x) = e' (p x)) {d : ℕ}
    (Y : Fin d → A) (t : Fin d → ℝ) :
    π (orderedProduct e Y t) = orderedProduct e' (fun i => p (Y i)) t := by
  simp only [orderedProduct, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  exact (h (t i • Y i)).trans (congrArg e' (map_smul p (t i) (Y i)))

private theorem orderedProduct_mem (e : A → G) {d : ℕ} (Y : Fin d → A)
    (Γ : Subgroup G) (t : Fin d → ℝ) (h : ∀ i, e (t i • Y i) ∈ Γ) :
    orderedProduct e Y t ∈ Γ := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
  exact h i

private theorem orderedProduct_lift (e : A → G) (e' : A' → G')
    (π : G →* G') (p : A →ₗ[ℝ] A') (h : ∀ x, π (e x) = e' (p x))
    (Γ : Subgroup G) {d : ℕ} (Y : Fin d → A) (V : A)
    (hV : ∀ a, π a = 1 ↔ ∃ t : ℝ, e (t • V) = a)
    (hVuniq : Function.Injective fun t : ℝ => e (t • V))
    (hVΓ : ∀ t : ℝ, e (t • V) ∈ Γ ↔ ∃ z : ℤ, (z : ℝ) = t)
    (hY : ∀ i (z : ℤ), e ((z : ℝ) • Y i) ∈ Γ)
    (hq : Function.Bijective (orderedProduct e' (fun i => p (Y i))))
    (hqΓ : Set.range (fun z : Fin d → ℤ => orderedProduct e' (fun i => p (Y i))
        (fun i => (z i : ℝ))) = (Γ.map π : Set G')) :
    Function.Bijective (orderedProduct e (Fin.snoc Y V)) ∧
      Set.range (fun z : Fin (d + 1) → ℤ => orderedProduct e (Fin.snoc Y V)
        (fun i => (z i : ℝ))) = (Γ : Set G) := by
  have hpi (t : Fin (d + 1) → ℝ) :
      π (orderedProduct e (Fin.snoc Y V) t) =
        orderedProduct e' (fun i => p (Y i)) (Fin.init t) := by
    rw [orderedProduct_snoc, map_mul, (hV _).mpr ⟨_, rfl⟩, mul_one]
    exact orderedProduct_map e e' π p h Y _
  constructor
  · constructor
    · intro x y he
      have he' := congrArg π he
      rw [hpi, hpi] at he'
      have hinit := hq.1 he'
      have hlast : x (Fin.last d) = y (Fin.last d) := by
        rw [orderedProduct_snoc, orderedProduct_snoc, hinit] at he
        exact hVuniq (mul_left_cancel he)
      rw [← Fin.snoc_init_self (q := x), ← Fin.snoc_init_self (q := y), hinit, hlast]
    · intro a
      obtain ⟨t, ht⟩ := hq.2 (π a)
      have hker : π ((orderedProduct e Y t)⁻¹ * a) = 1 := by
        rw [map_mul, map_inv, orderedProduct_map e e' π p h, ht, inv_mul_cancel]
      obtain ⟨u, hu⟩ := (hV _).mp hker
      refine ⟨Fin.snoc t u, ?_⟩
      rw [orderedProduct_snoc, Fin.init_snoc, Fin.snoc_last, hu, mul_inv_cancel_left]
  · apply Set.Subset.antisymm
    · rintro a ⟨z, rfl⟩
      change orderedProduct e (Fin.snoc Y V) (fun i => (z i : ℝ)) ∈ Γ
      rw [orderedProduct_snoc]
      exact Γ.mul_mem (orderedProduct_mem e Y Γ _ (fun i => hY i (z i.castSucc)))
        ((hVΓ _).mpr ⟨z (Fin.last d), rfl⟩)
    · intro a ha
      have hw : π a ∈ (Γ.map π : Set G') := Subgroup.mem_map_of_mem π ha
      rw [← hqΓ] at hw
      obtain ⟨t, ht⟩ := hw
      dsimp only at ht
      let F := orderedProduct e Y (fun i => (t i : ℝ))
      have hF : F ∈ Γ := orderedProduct_mem e Y Γ _ (fun i => hY i (t i))
      have hker : π (F⁻¹ * a) = 1 := by
        rw [map_mul, map_inv, orderedProduct_map e e' π p h, ht, inv_mul_cancel]
      obtain ⟨u, hu⟩ := (hV _).mp hker
      obtain ⟨m, hm⟩ := (hVΓ u).mp (hu ▸ Γ.mul_mem (Γ.inv_mem hF) ha : e (u • V) ∈ Γ)
      refine ⟨Fin.snoc t m, ?_⟩
      change orderedProduct e (Fin.snoc Y V) (fun i => ((((Fin.snoc t m : Fin (d + 1) → ℤ) i) : ℤ) : ℝ)) = a
      rw [orderedProduct_snoc]
      simp only [Fin.snoc_last]
      rw [hm, hu]
      have hinit : Fin.init (fun i => (((Fin.snoc t m : Fin (d + 1) → ℤ) i) : ℝ)) =
          (fun i => (t i : ℝ)) := by
        funext i
        change (((Fin.snoc t m : Fin (d + 1) → ℤ) i.castSucc) : ℝ) = _
        rw [Fin.snoc_castSucc]
      rw [hinit]
      change F * (F⁻¹ * a) = a
      exact mul_inv_cancel_left F a

private theorem lift_linear_basis {d : ℕ} (p : A →ₗ[ℝ] A') (b : Module.Basis (Fin d) ℝ A')
    (Y : Fin d → A) (hY : ∀ i, p (Y i) = b i)
    (V : A) (hV : V ≠ 0) (hker : LinearMap.ker p = Submodule.span ℝ {V}) :
    ∃ B : Module.Basis (Fin (d + 1)) ℝ A, (fun i => B i) = Fin.snoc Y V := by
  let Z : Fin (d + 1) → A := Fin.snoc Y V
  have hV0 : p V = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_span_singleton_self V)
  have hlin : LinearIndependent ℝ Z := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_castSucc] at hc
    have hd := congrArg p hc
    simp only [map_add, map_sum, map_smul, hY, Z, Fin.snoc_castSucc, Fin.snoc_last,
      hV0, smul_zero, add_zero, map_zero] at hd
    have hAll := Fintype.linearIndependent_iff.mp b.linearIndependent _ hd
    have hz : ∑ j : Fin d, c j.castSucc • Z j.castSucc = 0 := by
      exact Finset.sum_eq_zero fun j _ => by rw [hAll j, zero_smul]
    rw [hz, zero_add, show Z (Fin.last d) = V by simp [Z]] at hc
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (smul_eq_zero.mp hc).resolve_right hV
    · exact hAll j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range Z) := by
    intro x _
    let y := ∑ j : Fin d, b.repr (p x) j • Y j
    have hy : p y = p x := by simp [y, map_sum, map_smul, hY, b.sum_repr]
    have hxy : x - y ∈ Submodule.span ℝ {V} := by
      rw [← hker, LinearMap.mem_ker, map_sub, hy, sub_self]
    have hV' : V ∈ Submodule.span ℝ (Set.range Z) := by
      apply Submodule.subset_span
      exact ⟨Fin.last d, Fin.snoc_last _ _⟩
    have hy' : y ∈ Submodule.span ℝ (Set.range Z) := by
      apply Submodule.sum_mem
      intro j _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.castSucc, Fin.snoc_castSucc _ _ _⟩)
    have hx' := Submodule.add_mem (Submodule.span ℝ (Set.range Z))
      (((Submodule.span_singleton_le_iff_mem V _).mpr hV') hxy) hy'
    rwa [sub_add_cancel] at hx'
  exact ⟨Module.Basis.mk hlin hspan, funext fun i => Module.Basis.mk_apply hlin hspan i⟩

end LiftBasis

section AbstractQuotient

open scoped LocalUniformity.BchPolynomialSpec

variable {A G : Type*} [LieRing A] [LieAlgebra ℝ A] [Group G]
  [TopologicalSpace A] [TopologicalSpace G]

private theorem central_quotient_coordinates
    (e : A ≃ₜ G) (s : ℕ) (he₀ : e 0 = 1)
    (he : ∀ x y, e (BchPolynomialSpec.lawValue s x y) = e x * e y)
    (V : A) (hV : ∀ x : A, ⁅x, V⁆ = 0) :
    let I := centralLineIdeal V hV
    let H := expCentralLine e.toEquiv s he₀ he V
    let _ : H.Normal := Subgroup.normal_of_le_center
      (expCentralLine_mem_center e.toEquiv s he₀ he V hV)
    ∃ q : (A ⧸ I.toSubmodule) ≃ₜ (G ⧸ H),
      (∀ x : A, q (I.toSubmodule.mkQ x) = QuotientGroup.mk (e x)) ∧
      q 0 = 1 ∧
      (∀ x y : A ⧸ I.toSubmodule,
       q (BchPolynomialSpec.lawValue (L := A ⧸ I) s x y) = q x * q y) := by
  dsimp only
  let I := centralLineIdeal V hV
  let H := expCentralLine e.toEquiv s he₀ he V
  let : H.Normal := Subgroup.normal_of_le_center
    (expCentralLine_mem_center e.toEquiv s he₀ he V hV)
  have hrel (x y : A) : I.toSubmodule.quotientRel x y ↔ QuotientGroup.leftRel H (e x) (e y) := by
    rw [Submodule.quotientRel_def, QuotientGroup.leftRel_apply]
    change x - y ∈ Submodule.span ℝ {V} ↔ ∃ t : ℝ, e (t • V) = (e x)⁻¹ * e y
    constructor
    · intro h
      have h' : y - x ∈ Submodule.span ℝ {V} := by
        simpa only [neg_sub] using (Submodule.span ℝ {V}).neg_mem h
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h'
      have hbr : ⁅x, t • V⁆ = 0 := by simp [lie_smul, hV]
      have hAdd := exp_add_of_commuting e.toEquiv s he₀ he x (t • V) hbr
      change e (x + t • V) = e x * e (t • V) at hAdd
      rw [ht, show x + (y - x) = y by abel] at hAdd
      exact ⟨t, (congrArg e ht).trans ((inv_mul_eq_iff_eq_mul).mpr hAdd).symm⟩
    · rintro ⟨t, ht⟩
      have hbr : ⁅x, t • V⁆ = 0 := by simp [lie_smul, hV]
      have hadd := exp_add_of_commuting e.toEquiv s he₀ he x (t • V) hbr
      change e (x + t • V) = e x * e (t • V) at hadd
      rw [ht, mul_inv_cancel_left] at hadd
      have hg := e.injective hadd
      apply Submodule.mem_span_singleton.mpr
      refine ⟨-t, ?_⟩
      rw [neg_smul, ← hg]
      abel
  let q : (A ⧸ I.toSubmodule) ≃ₜ (G ⧸ H) := Homeomorph.Quotient.congr e hrel
  change ∃ q : (A ⧸ I.toSubmodule) ≃ₜ (G ⧸ H), _
  have hq (x : A) : q (I.toSubmodule.mkQ x) = QuotientGroup.mk (e x) := rfl
  refine ⟨q, hq, ?_, ?_⟩
  · simpa [he₀] using hq (0 : A)
  · intro x y
    obtain ⟨a, rfl⟩ := I.toSubmodule.mkQ_surjective x
    obtain ⟨b, rfl⟩ := I.toSubmodule.mkQ_surjective y
    rw [← quotient_law_natural I s a b, hq, hq, hq, he, QuotientGroup.mk_mul]

end AbstractQuotient

section ProjectLayer

variable {G Q : Type*} [Group G] [Group Q] [TopologicalSpace G] [TopologicalSpace Q]
  [IsTopologicalGroup G] [IsTopologicalGroup Q] [T1Space G] [T1Space Q]

private theorem map_lattice_of_layer (π : G →* Q) (hπ : Continuous π)
    {Γ H : Subgroup G} (hΓ : IsLattice (Γ.subgroupOf H))
    (hH : IsClosed (H : Set G)) (hkerH : π.ker ≤ H)
    {U : Set Q} (hU : IsOpen U) (hU1 : (1 : Q) ∈ U)
    {K : Set G} (hK : IsCompact K) (hlift : ∀ y ∈ U, ∃ g ∈ K, π g = y)
    {D : Set G} (hD : IsCompact D)
    (hker : ∀ x : G, π x = 1 → ∃ r ∈ D, ∃ δ ∈ Γ, π δ = 1 ∧ x = r * δ) :
    IsLattice ((Γ.map π).subgroupOf (H.map π)) := by
  let p : H →* H.map π :=
    (π.comp H.subtype).codRestrict (H.map π) (fun x => Subgroup.mem_map_of_mem π x.property)
  have hpc : Continuous p := (hπ.comp continuous_subtype_val).subtype_mk _
  have hps : Function.Surjective p := by
    intro y
    obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp y.property
    exact ⟨⟨g, hg⟩, Subtype.ext he⟩
  have hpEq : (Γ.subgroupOf H).map p = (Γ.map π).subgroupOf (H.map π) := by
    ext x
    constructor
    · rintro ⟨g, hg, he⟩
      have e : π g = (x : Q) := congrArg Subtype.val he
      exact ⟨g, hg, e⟩
    · intro hx
      obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp (show (x : Q) ∈ Γ.map π from hx)
      obtain ⟨z, hz, hz'⟩ := Subgroup.mem_map.mp x.property
      have hgu : z⁻¹ * g ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, he, hz', inv_mul_cancel]
      have hgal : g ∈ H := by
        have hh := H.mul_mem hz (hkerH hgu)
        rwa [mul_inv_cancel_left] at hh
      exact ⟨⟨g, hgal⟩, hg, Subtype.ext he⟩
  rw [← hpEq]
  have hclosed : Topology.IsClosedEmbedding ((↑) : H → G) :=
    hH.isClosedEmbedding_subtypeVal
  refine lattice_map_of_compact_lifts p hps hpc hΓ
    (hU.preimage continuous_subtype_val) hU1 (hclosed.isCompact_preimage hK) ?_
    (hclosed.isCompact_preimage hD) ?_
  · intro y hy
    obtain ⟨g, hg, he⟩ := hlift (y : Q) hy
    obtain ⟨z, hz, hz'⟩ := Subgroup.mem_map.mp y.property
    have hgu : z⁻¹ * g ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, hz', inv_mul_cancel]
    have hgal : g ∈ H := by
      have hh := H.mul_mem hz (hkerH hgu)
      rwa [mul_inv_cancel_left] at hh
    exact ⟨⟨g, hgal⟩, hg, Subtype.ext he⟩
  · intro x hx
    have hx' : π x = 1 := congrArg Subtype.val hx
    obtain ⟨r, hr, δ, hδ, hδker, hxd⟩ := hker (x : G) hx'
    have hdH : δ ∈ H := hkerH hδker
    have hrH : r ∈ H := by
      have hm := H.mul_mem x.property (H.inv_mem hdH)
      simpa [hxd, mul_assoc] using hm
    exact ⟨⟨r, hrH⟩, hr, ⟨δ, hdH⟩, hδ, Subtype.ext hδker, Subtype.ext hxd⟩

end ProjectLayer

section LiftTail

variable {A A' : Type*} [AddCommGroup A] [AddCommGroup A'] [Module ℝ A] [Module ℝ A']

private def tailSpan {d : ℕ} (Y : Fin d → A) (k : ℕ) : Submodule ℝ A :=
  Submodule.span ℝ (Y '' {i | k ≤ i.val})

private theorem tail_snoc_eq_comap {d : ℕ} (p : A →ₗ[ℝ] A')
    (Y : Fin d → A) (V : A) (hker : LinearMap.ker p = Submodule.span ℝ {V})
    (j : ℕ) (hj : j ≤ d) :
    tailSpan (Fin.snoc Y V) j = (tailSpan (fun i => p (Y i)) j).comap p := by
  have hV : p V = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_span_singleton_self V)
  have hkerLe : LinearMap.ker p ≤ tailSpan (Fin.snoc Y V) j := by
    rw [hker, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨Fin.last d, hj, Fin.snoc_last _ _⟩
  have hmap : (tailSpan (Fin.snoc Y V) j).map p = tailSpan (fun i => p (Y i)) j := by
    unfold tailSpan
    rw [Submodule.map_span]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro z ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) i hi
      · intro _
        rw [Fin.snoc_last, hV]
        exact Submodule.zero_mem _
      · intro hi
        rw [Fin.snoc_castSucc]
        exact Submodule.subset_span ⟨i, hi, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨i.castSucc, hi, rfl⟩, by rw [Fin.snoc_castSucc]⟩
  rw [← hmap, Submodule.comap_map_eq_self hkerLe]

private theorem tailSpan_at_end {d : ℕ} (Y : Fin d → A) :
    tailSpan Y d = ⊥ := by
  have h : {i : Fin d | d ≤ i.val} = (∅ : Set (Fin d)) := by
    ext i
    simp [not_le.mpr i.isLt]
  simp [tailSpan, h]

end LiftTail

section AbstractQuotientLattice

open scoped LocalUniformity.BchPolynomialSpec

variable {A G : Type*} [LieRing A] [LieAlgebra ℝ A] [Group G]
  [TopologicalSpace A] [TopologicalSpace G] [IsTopologicalAddGroup A]
  [ContinuousSMul ℝ A] [T2Space A] [FiniteDimensional ℝ A] [IsTopologicalGroup G]

private theorem central_quotient_compact_lifts
    (e : A ≃ₜ G) (s : ℕ) (he₀ : e 0 = 1)
    (he : ∀ x y, e (BchPolynomialSpec.lawValue s x y) = e x * e y)
    (V : A) (hV : ∀ x : A, ⁅x, V⁆ = 0)
    (Γ : Subgroup G) (hΓ : ∀ z : ℤ, e ((z : ℝ) • V) ∈ Γ) :
    let H := expCentralLine e.toEquiv s he₀ he V
    let _ : H.Normal := Subgroup.normal_of_le_center
      (expCentralLine_mem_center e.toEquiv s he₀ he V hV)
    ∃ U : Set (G ⧸ H), IsOpen U ∧ (1 : G ⧸ H) ∈ U ∧
      ∃ K : Set G, IsCompact K ∧
        (∀ y ∈ U, ∃ g ∈ K, QuotientGroup.mk' H g = y) ∧
      ∃ D : Set G, IsCompact D ∧
        ∀ x : G, QuotientGroup.mk' H x = 1 →
          ∃ r ∈ D, ∃ δ ∈ Γ, QuotientGroup.mk' H δ = 1 ∧ x = r * δ := by
  let I := centralLineIdeal V hV
  let H := expCentralLine e.toEquiv s he₀ he V
  let : H.Normal := Subgroup.normal_of_le_center
    (expCentralLine_mem_center e.toEquiv s he₀ he V hV)
  obtain ⟨q, hq, _, _⟩ := central_quotient_coordinates e s he₀ he V hV
  obtain ⟨J, hJ⟩ := I.toSubmodule.exists_isCompl
  let f : (A ⧸ I.toSubmodule) →ₗ[ℝ] A :=
    J.subtype.comp (I.toSubmodule.quotientEquivOfIsCompl J hJ).toLinearMap
  have hfc : Continuous f :=
    I.toSubmodule.isOpenQuotientMap_mkQ.continuous_comp_iff.mp
      (f.comp I.toSubmodule.mkQ).continuous_of_finiteDimensional
  let lift (y : G ⧸ H) : G := e (f (q.symm y))
  have hLift (y : G ⧸ H) : QuotientGroup.mk' H (lift y) = y := by
    rw [show QuotientGroup.mk' H (lift y) = QuotientGroup.mk (lift y) from rfl, ← hq]
    change q (Submodule.Quotient.mk
      ((I.toSubmodule.quotientEquivOfIsCompl J hJ) (q.symm y) : A)) = y
    rw [← Submodule.quotientEquivOfIsCompl_symm_apply _ _ hJ, LinearEquiv.symm_apply_apply,
      q.apply_symm_apply]
  have hliftc : Continuous lift := e.continuous.comp (hfc.comp q.symm.continuous)
  let : LocallyCompactSpace A := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ A
  let : LocallyCompactSpace G := e.symm.isOpenEmbedding.locallyCompactSpace
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G ⧸ H)
  let D := (fun t : ℝ => e (t • V)) '' Set.Icc 0 1
  have hD : IsCompact D := isCompact_Icc.image (e.continuous.comp (continuous_id.smul continuous_const))
  refine ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hK1,
    lift '' K, hK.image hliftc, ?_, D, hD, ?_⟩
  · intro y hy
    exact ⟨lift y, Set.mem_image_of_mem _ (interior_subset hy), hLift y⟩
  · intro x hx
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, e (t • V) = x := (QuotientGroup.eq_one_iff x).mp hx
    have hMem : e ((⌊t⌋ : ℝ) • V) ∈ H := ⟨(⌊t⌋ : ℝ), rfl⟩
    refine ⟨e (Int.fract t • V), ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      rfl⟩, e ((⌊t⌋ : ℝ) • V), hΓ _, (QuotientGroup.eq_one_iff _).mpr hMem, ?_⟩
    have hcomm : ⁅Int.fract t • V, (⌊t⌋ : ℝ) • V⁆ = 0 := by simp [smul_lie, lie_smul]
    have hadd := exp_add_of_commuting e.toEquiv s he₀ he _ _ hcomm
    change e ((Int.fract t • V) + (⌊t⌋ : ℝ) • V) =
      e (Int.fract t • V) * e ((⌊t⌋ : ℝ) • V) at hadd
    rwa [← add_smul, Int.fract_add_floor] at hadd

end AbstractQuotientLattice

section AbstractPrimitiveLine

open scoped LocalUniformity.BchPolynomialSpec

variable {A G : Type*} [LieRing A] [LieAlgebra ℝ A] [Group G]
  [TopologicalSpace A] [TopologicalSpace G] [IsTopologicalAddGroup A]
  [ContinuousSMul ℝ A] [T2Space A] [FiniteDimensional ℝ A] [IsTopologicalGroup G]

private theorem nonzero_log_in_lattice (e : A ≃ₜ G) (e₀ : e 0 = 1)
    (S : Submodule ℝ A) (H Γ : Subgroup G)
    (he : e '' (S : Set A) = (H : Set G)) (hS : S ≠ ⊥)
    (hΓ : IsLattice (Γ.subgroupOf H)) :
    ∃ x : A, x ∈ S ∧ x ≠ 0 ∧ e x ∈ Γ := by
  by_contra! hall
  have hbot : Γ.subgroupOf H = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro y hy
    have hyS : (y : G) ∈ e '' (S : Set A) := he ▸ y.property
    obtain ⟨x, hx, hx'⟩ := hyS
    have hzero : x = 0 := by
      by_contra hne
      exact hall x hx hne (hx'.symm ▸ hy)
    exact Subtype.ext (by simpa [hzero, e₀] using hx'.symm)
  have hQ := hΓ.2
  rw [hbot] at hQ
  let := compactSpace_of_bot_lattice hQ
  let q : H → S := fun h => ⟨e.symm h, by
    have hh : (h : G) ∈ e '' (S : Set A) := he ▸ h.property
    obtain ⟨x, hx, hxe⟩ := hh
    simpa [← hxe] using hx⟩
  have hq : Continuous q := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hqs : Function.Surjective q := by
    intro x
    have hx : e x ∈ (H : Set G) := he ▸ Set.mem_image_of_mem e x.property
    exact ⟨⟨e x, hx⟩, Subtype.ext (e.symm_apply_apply x)⟩
  obtain ⟨x, hx, hx₀⟩ := S.ne_bot_iff.mp hS
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ
    (show (⟨x, hx⟩ : S) ≠ 0 from fun h => hx₀ (congrArg Subtype.val h))
  have hcont : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hsurj : Function.Surjective ℓ := by
    intro r
    exact ⟨r • ⟨x, hx⟩, by rw [map_smul, hℓ, smul_eq_mul, mul_one]⟩
  have hc : IsCompact (Set.univ : Set ℝ) := by
    rw [← (hsurj.comp hqs).range_eq]
    exact isCompact_range (hcont.comp hq)
  exact (not_compactSpace_iff.mpr (RealNormedSpace.noncompactSpace ℝ)) ⟨hc⟩

omit [IsTopologicalAddGroup A] [T2Space A] [FiniteDimensional ℝ A] [IsTopologicalGroup G] in
private theorem primitive_from_lattice (e : A ≃ₜ G) (s : ℕ) (he₀ : e 0 = 1)
    (he : ∀ x y, e (BchPolynomialSpec.lawValue s x y) = e x * e y)
    (Γ : Subgroup G) (hΓ : DiscreteTopology Γ) {X : A} (hX : X ≠ 0)
    (hXΓ : e X ∈ Γ) :
    ∃ a : ℝ, a ≠ 0 ∧
      ∀ t : ℝ, e (t • (a • X)) ∈ Γ ↔ ∃ z : ℤ, (z : ℝ) = t := by
  let f (t : ℝ) := e (t • X)
  have h₀ : f 0 = 1 := by simp [f, he₀]
  have hadd (a b : ℝ) : f (a + b) = f a * f b := by
    dsimp only [f]
    rw [add_smul]
    exact exp_add_of_commuting e.toEquiv s he₀ he _ _ (by simp [smul_lie, lie_smul])
  have hneg (a : ℝ) : f (-a) = (f a)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hadd, neg_add_cancel, h₀])
  let P : AddSubgroup ℝ :=
    { carrier := {t | f t ∈ Γ}
      zero_mem' := show f 0 ∈ Γ by rw [h₀]; exact Γ.one_mem
      add_mem' := fun {a b} ha hb => show f (a + b) ∈ Γ by rw [hadd]; exact Γ.mul_mem ha hb
      neg_mem' := fun {a} ha => show f (-a) ∈ Γ by rw [hneg]; exact Γ.inv_mem ha }
  let F : P → Γ := fun t => ⟨f t, t.property⟩
  have hcont : Continuous f := e.continuous.comp (continuous_id.smul continuous_const)
  have hF : Continuous F := (hcont.comp continuous_subtype_val).subtype_mk _
  have hFinj : Function.Injective F := by
    intro a b h
    exact Subtype.ext (smul_left_injective ℝ hX (e.injective (congrArg Subtype.val h)))
  let := hΓ
  have hdP : DiscreteTopology P := DiscreteTopology.of_continuous_injective hF hFinj
  obtain ⟨a, ha⟩ := (P.isAddCyclic_iff_exists_zmultiples_eq_top).mp
    (AddSubgroup.isAddCyclic_iff_discreteTopology.mpr hdP)
  have hm (t : ℝ) : t ∈ P ↔ ∃ z : ℤ, (z : ℝ) * a = t := by
    rw [← ha]
    simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  have hane : a ≠ 0 := by
    intro h
    have h1 : (1 : ℝ) ∈ P := by change f 1 ∈ Γ; simpa [f] using hXΓ
    obtain ⟨n, hn⟩ := (hm 1).mp h1
    simp [h] at hn
  refine ⟨a, hane, fun t => ?_⟩
  rw [← mul_smul]
  change t * a ∈ P ↔ _
  rw [hm]
  exact exists_congr (fun _ => ⟨mul_right_cancel₀ hane, fun hh => congrArg (· * a) hh⟩)

end AbstractPrimitiveLine

/-- The induction retains only the linear and topological data of exponential
coordinates. Quotienting a central line preserves these data without chart
or tangent bundle identifications. -/
private structure BasisProblem where
  A : Type u
  G : Type v
  [lie : LieRing A]
  [algebra : LieAlgebra ℝ A]
  [group : Group G]
  [topA : TopologicalSpace A]
  [topG : TopologicalSpace G]
  [addTop : IsTopologicalAddGroup A]
  [smulTop : ContinuousSMul ℝ A]
  [hausA : T2Space A]
  [groupTop : IsTopologicalGroup G]
  [hausG : T2Space G]
  [finite : FiniteDimensional ℝ A]
  exp : A ≃ₜ G
  cutoff : ℕ
  exp_zero : exp 0 = 1
  mul : ∀ x y, exp (BchPolynomialSpec.lawValue cutoff x y) = exp x * exp y
  lattice : Subgroup G
  isLattice : IsLattice lattice
  degree : ℕ
  layer : ℕ → LieSubalgebra ℝ A
  groupLayer : ℕ → Subgroup G
  groupLayer_eq : ∀ i, (groupLayer i : Set G) = exp '' (layer i : Set A)
  layer_one : layer 1 = ⊤
  antitone : Antitone layer
  terminal : ∀ i, degree < i → layer i = ⊥
  bracket_mem : ∀ i j {x y}, x ∈ layer i → y ∈ layer j → ⁅x, y⁆ ∈ layer (i + j)
  rational : ∀ i, IsLattice (lattice.subgroupOf (groupLayer i))

attribute [instance] BasisProblem.lie BasisProblem.algebra BasisProblem.group
  BasisProblem.topA BasisProblem.topG BasisProblem.addTop BasisProblem.smulTop
  BasisProblem.hausA BasisProblem.groupTop BasisProblem.hausG BasisProblem.finite

namespace BasisProblem

private def HasIntegralBasis (P : BasisProblem.{u, v}) : Prop :=
  ∃ (d : ℕ) (B : Module.Basis (Fin d) ℝ P.A),
    (∀ (n : ℕ) (x y : P.A), y ∈ tailSpan (fun i => B i) n → ⁅x, y⁆ ∈ tailSpan (fun i => B i) n) ∧
    (∀ i, ∃ n ≤ d, (P.layer i).toSubmodule = tailSpan (fun i => B i) n) ∧
    Function.Bijective (orderedProduct P.exp (fun i => B i)) ∧
    Set.range (fun z : Fin d → ℤ => orderedProduct P.exp (fun i => B i) (fun i => (z i : ℝ))) =
      (P.lattice : Set P.G)

private theorem nonzero_last_layer (P : BasisProblem.{u, v}) (hne : ¬ Subsingleton P.A) :
    ∃ p, P.layer p ≠ ⊥ ∧ (∀ x : P.A, ∀ y ∈ P.layer p, ⁅x, y⁆ = 0) ∧
      (∀ i, P.layer i ≠ ⊥ → P.layer p ≤ P.layer i) := by
  classical
  have h₁ : P.layer 1 ≠ ⊥ := by
    intro h
    have hz (x : P.A) : x = 0 := by
      have hx : x ∈ P.layer 1 := P.layer_one ▸ LieSubalgebra.mem_top x
      exact (LieSubalgebra.mem_bot x).mp (h ▸ hx)
    exact hne ⟨fun x y => (hz x).trans (hz y).symm⟩
  have hk : 1 ≤ P.degree := le_of_not_gt (fun h => h₁ (P.terminal 1 h))
  let p := Nat.findGreatest (fun i => P.layer i ≠ ⊥) P.degree
  have hp : P.layer p ≠ ⊥ :=
    Nat.findGreatest_spec (P := fun i => P.layer i ≠ ⊥) hk h₁
  have hgt (i : ℕ) (h : p < i) : P.layer i = ⊥ := by
    by_cases h' : i ≤ P.degree
    · by_contra! hn
      exact Nat.findGreatest_is_greatest h h' hn
    · exact P.terminal i (by omega)
  refine ⟨p, hp, ?_, ?_⟩
  · intro x y hy
    have hx : x ∈ P.layer 1 := P.layer_one ▸ LieSubalgebra.mem_top x
    have hb := P.bracket_mem 1 p hx hy
    rw [hgt _ (by omega)] at hb
    exact (LieSubalgebra.mem_bot _).mp hb
  · intro i hi
    exact P.antitone (le_of_not_gt (fun h => hi (hgt i h)))

private theorem primitive_in_layers (P : BasisProblem.{u, v}) (hne : ¬ Subsingleton P.A) :
    ∃ V : P.A, V ≠ 0 ∧ (∀ x : P.A, ⁅x, V⁆ = 0) ∧
      (∀ i, P.layer i ≠ ⊥ → V ∈ P.layer i) ∧
      (∀ t : ℝ, P.exp (t • V) ∈ P.lattice ↔ ∃ z : ℤ, (z : ℝ) = t) := by
  obtain ⟨p, hp, hc, hl⟩ := P.nonzero_last_layer hne
  obtain ⟨X, hXp, hX, hXΓ⟩ := nonzero_log_in_lattice P.exp P.exp_zero
    (P.layer p).toSubmodule (P.groupLayer p) P.lattice (P.groupLayer_eq p).symm
    (fun h => hp (LieSubalgebra.toSubmodule_injective h)) (P.rational p)
  obtain ⟨a, ha, hline⟩ :=
    primitive_from_lattice P.exp P.cutoff P.exp_zero P.mul P.lattice P.isLattice.1 hX hXΓ
  refine ⟨a • X, smul_ne_zero ha hX, ?_, ?_, hline⟩
  · intro x
    simp [lie_smul, hc x X hXp]
  · intro i hi
    exact (P.layer i).smul_mem a (hl i hi hXp)

private theorem trivial_basis (P : BasisProblem.{u, v}) (h : Subsingleton P.A) :
    P.HasIntegralBasis := by
  let := h
  let : Subsingleton P.G := P.exp.symm.injective.subsingleton
  let B : Module.Basis (Fin 0) ℝ P.A := Module.Basis.empty _
  refine ⟨0, B, ?_, ?_, ?_, ?_⟩
  · intro n x y hy
    simpa only [Subsingleton.elim ⁅x, y⁆ y] using hy
  · intro i
    exact ⟨0, le_rfl, Subsingleton.elim _ _⟩
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun g => ⟨Fin.elim0, Subsingleton.elim _ g⟩⟩
  · ext g
    constructor
    · intro _
      have hg : g = 1 := Subsingleton.elim _ _
      rw [hg]
      exact P.lattice.one_mem
    · intro _
      exact ⟨Fin.elim0, Subsingleton.elim _ _⟩

end BasisProblem

namespace BasisProblem

private theorem induction_step (P : BasisProblem.{u, v}) (hne : ¬ Subsingleton P.A)
    (ih : ∀ Q : BasisProblem.{u, v},
      Module.finrank ℝ Q.A < Module.finrank ℝ P.A → Q.HasIntegralBasis) :
    P.HasIntegralBasis := by
  classical
  obtain ⟨V, hV, hcent, hlayers, hperiod⟩ := P.primitive_in_layers hne
  let I := centralLineIdeal V hcent
  let Z := expCentralLine P.exp.toEquiv P.cutoff P.exp_zero P.mul V
  let : Z.Normal := Subgroup.normal_of_le_center
    (expCentralLine_mem_center P.exp.toEquiv P.cutoff P.exp_zero P.mul V hcent)
  let π := QuotientGroup.mk' Z
  have hkernel (g : P.G) : π g = 1 ↔ ∃ t : ℝ, P.exp (t • V) = g :=
    QuotientGroup.eq_one_iff g
  have hZclosed : IsClosed (Z : Set P.G) := by
    have hz : (Z : Set P.G) = P.exp.symm ⁻¹' (I.toSubmodule : Set P.A) := by
      ext g
      change (∃ t : ℝ, P.exp (t • V) = g) ↔ P.exp.symm g ∈ Submodule.span ℝ {V}
      rw [Submodule.mem_span_singleton]
      exact exists_congr (fun _ => ⟨fun h => (P.exp.symm_apply_apply _).symm.trans (congrArg P.exp.symm h),
        fun h => (congrArg P.exp h).trans (P.exp.apply_symm_apply _)⟩)
    rw [hz]
    exact I.toSubmodule.closed_of_finiteDimensional.preimage P.exp.symm.continuous
  let : IsClosed (Z : Set P.G) := hZclosed
  let : TopologicalSpace (P.A ⧸ I) :=
    inferInstanceAs (TopologicalSpace (P.A ⧸ I.toSubmodule))
  let : IsClosed (I.toSubmodule : Set P.A) := I.toSubmodule.closed_of_finiteDimensional
  let : IsTopologicalAddGroup (P.A ⧸ I) :=
    inferInstanceAs (IsTopologicalAddGroup (P.A ⧸ I.toSubmodule))
  let : ContinuousSMul ℝ (P.A ⧸ I) :=
    inferInstanceAs (ContinuousSMul ℝ (P.A ⧸ I.toSubmodule))
  let : T2Space (P.A ⧸ I) := inferInstanceAs (T2Space (P.A ⧸ I.toSubmodule))
  let p : P.A →ₗ⁅ℝ⁆ P.A ⧸ I :=
    { I.toSubmodule.mkQ with map_lie' := fun {_ _} => rfl }
  have hp : Function.Surjective p := I.toSubmodule.mkQ_surjective
  obtain ⟨q, hq, hq0, hmul⟩ :=
    central_quotient_coordinates P.exp P.cutoff P.exp_zero P.mul V hcent
  have hqp (x : P.A) : π (P.exp x) = q (p x) := (hq x).symm
  obtain ⟨U, hU, hU1, K, hK, hLift, D, hD, hred⟩ :=
    central_quotient_compact_lifts P.exp P.cutoff P.exp_zero P.mul V hcent P.lattice
      (fun z => (hperiod _).mpr ⟨z, rfl⟩)
  have hΓ : IsLattice (P.lattice.map π) :=
    lattice_map_of_compact_lifts π QuotientGroup.mk_surjective QuotientGroup.continuous_mk
      P.isLattice hU hU1 hK hLift hD hred
  have hLayers (i : ℕ) :
      (P.groupLayer i |>.map π : Set (P.G ⧸ Z)) = q '' ((P.layer i).map p : Set (P.A ⧸ I)) := by
    ext z
    constructor
    · rintro ⟨g, hg, rfl⟩
      change g ∈ (P.groupLayer i : Set P.G) at hg
      rw [P.groupLayer_eq] at hg
      obtain ⟨x, hx, rfl⟩ := hg
      exact ⟨p x, ⟨x, hx, rfl⟩, (hqp x).symm⟩
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨P.exp x, ?_, hqp x⟩
      rw [P.groupLayer_eq]
      exact ⟨x, hx, rfl⟩
  have hR (i : ℕ) : IsLattice ((P.lattice.map π).subgroupOf ((P.groupLayer i).map π)) := by
    by_cases hbot : P.layer i = ⊥
    · have hG : P.groupLayer i = ⊥ := by
        apply SetLike.coe_injective
        rw [P.groupLayer_eq, hbot]
        ext x
        simp [P.exp_zero]
      rw [hG, Subgroup.map_bot]
      exact ⟨Subsingleton.discreteTopology, inferInstance⟩
    · have hkerle : π.ker ≤ P.groupLayer i := by
        intro g hg
        obtain ⟨t, rfl⟩ := (hkernel g).mp hg
        change P.exp (t • V) ∈ (P.groupLayer i : Set P.G)
        rw [P.groupLayer_eq]
        exact ⟨_, (P.layer i).smul_mem t (hlayers i hbot), rfl⟩
      have hClosed : IsClosed (P.groupLayer i : Set P.G) := by
        rw [P.groupLayer_eq]
        exact P.exp.isClosedMap _ (P.layer i).toSubmodule.closed_of_finiteDimensional
      exact map_lattice_of_layer π QuotientGroup.continuous_mk (P.rational i) hClosed hkerle
        hU hU1 hK hLift hD hred
  let Q : BasisProblem.{u, v} :=
    { A := P.A ⧸ I
      G := P.G ⧸ Z
      exp := q
      cutoff := P.cutoff
      exp_zero := hq0
      mul := hmul
      lattice := P.lattice.map π
      isLattice := hΓ
      degree := P.degree
      layer := fun i => (P.layer i).map p
      groupLayer := fun i => (P.groupLayer i).map π
      groupLayer_eq := hLayers
      layer_one := by
        rw [P.layer_one]
        ext x
        obtain ⟨y, rfl⟩ := hp x
        exact ⟨fun _ => LieSubalgebra.mem_top _, fun _ => ⟨y, LieSubalgebra.mem_top _, rfl⟩⟩
      antitone := fun i j hij _ ⟨x, hx, he⟩ => ⟨x, P.antitone hij hx, he⟩
      terminal := by
        intro i hi
        rw [P.terminal i hi]
        ext x
        simp [LieSubalgebra.mem_map, LieSubalgebra.mem_bot, eq_comm]
      bracket_mem := by
        intro i j x y hx hy
        obtain ⟨x, hx, rfl⟩ := hx
        obtain ⟨y, hy, rfl⟩ := hy
        exact ⟨⁅x, y⁆, P.bracket_mem i j hx hy, p.map_lie ..⟩
      rational := hR }
  have hDim : Module.finrank ℝ Q.A < Module.finrank ℝ P.A := by
    have h := I.toSubmodule.finrank_quotient_add_finrank
    have hI : Module.finrank ℝ I.toSubmodule = 1 := finrank_span_singleton hV
    rw [hI] at h
    change Module.finrank ℝ (P.A ⧸ I.toSubmodule) < Module.finrank ℝ P.A
    omega
  obtain ⟨d, B, hIdeal, hTail, hBij, hInt⟩ := ih Q hDim
  have hLiftBasis (i : Fin d) : ∃ g ∈ P.lattice, π g = q (B i) := by
    let z : Fin d → ℤ := fun j => if j = i then 1 else 0
    have hz : q (B i) ∈ (P.lattice.map π : Set (P.G ⧸ Z)) := by
      change q (B i) ∈ (Q.lattice : Set Q.G)
      rw [← hInt]
      refine ⟨z, ?_⟩
      change orderedProduct q (fun j => B j) (fun j => (z j : ℝ)) = _
      unfold orderedProduct
      have hall (j : Fin d) (hj : j ≠ i) : q ((z j : ℝ) • B j) = 1 := by
        simp [z, hj, hq0]
      rw [prod_ofFn_eq_at_index _ i hall]
      simp [z]
    exact Subgroup.mem_map.mp hz
  choose g hg hgQ using hLiftBasis
  let Y (i : Fin d) := P.exp.symm (g i)
  have hY (i : Fin d) : p (Y i) = B i := by
    apply q.injective
    rw [← hqp, P.exp.apply_symm_apply, hgQ]
  have hYΓ (i : Fin d) (n : ℤ) : P.exp ((n : ℝ) • Y i) ∈ P.lattice := by
    let f : Multiplicative ℝ →* P.G :=
      { toFun := fun t => P.exp (t.toAdd • Y i)
        map_one' := by simpa using P.exp_zero
        map_mul' := fun x y => by
          change P.exp ((x.toAdd + y.toAdd) • Y i) =
            P.exp (x.toAdd • Y i) * P.exp (y.toAdd • Y i)
          rw [add_smul]
          exact exp_add_of_commuting P.exp.toEquiv P.cutoff P.exp_zero P.mul _ _
            (by simp [smul_lie, lie_smul]) }
    have hn := map_zpow f (Multiplicative.ofAdd (1 : ℝ)) n
    change P.exp ((n • (1 : ℝ)) • Y i) = P.exp ((1 : ℝ) • Y i) ^ n at hn
    rw [zsmul_eq_mul, mul_one, one_smul, P.exp.apply_symm_apply] at hn
    rw [hn]
    exact P.lattice.zpow_mem (hg i) n
  have hker : LinearMap.ker p.toLinearMap = Submodule.span ℝ {V} :=
    I.toSubmodule.ker_mkQ
  obtain ⟨B', hB'⟩ := lift_linear_basis p.toLinearMap B Y hY V hV hker
  have hVinj : Function.Injective fun t : ℝ => P.exp (t • V) :=
    P.exp.injective.comp (smul_left_injective ℝ hV)
  have hEq : (fun i => p.toLinearMap (Y i)) = fun i => B i := funext hY
  have hbij' : Function.Bijective (orderedProduct q (fun i => p.toLinearMap (Y i))) := by
    rw [hEq]
    exact hBij
  have hInt' : Set.range (fun z : Fin d → ℤ => orderedProduct q
      (fun i => p.toLinearMap (Y i)) (fun i => (z i : ℝ))) = (P.lattice.map π : Set (P.G ⧸ Z)) := by
    rw [hEq]
    exact hInt
  obtain ⟨hBij', hIntegral'⟩ :=
    orderedProduct_lift P.exp q π p.toLinearMap hqp P.lattice Y V hkernel hVinj hperiod hYΓ hbij' hInt'
  have hComap (n : ℕ) (hn : n ≤ d) :
      tailSpan (fun i => B' i) n = (tailSpan (fun i => B i) n).comap p.toLinearMap := by
    rw [hB', tail_snoc_eq_comap p.toLinearMap Y V hker n hn, hEq]
  have hBot (n : ℕ) (hn : d < n) : tailSpan (fun i => B' i) n = ⊥ := by
    have h : {i : Fin (d + 1) | n ≤ i.val} = (∅ : Set (Fin (d + 1))) := by
      ext i
      have hi := i.isLt
      simp [not_le.mpr (show i.val < n by omega)]
    simp [tailSpan, h]
  refine ⟨d + 1, B', ?_, ?_, ?_, ?_⟩
  · intro n x y hy
    by_cases hn : n ≤ d
    · rw [hComap n hn] at hy ⊢
      change p y ∈ tailSpan (fun i => B i) n at hy
      change p ⁅x, y⁆ ∈ tailSpan (fun i => B i) n
      rw [p.map_lie]
      exact hIdeal n (p x) (p y) hy
    · rw [hBot n (by omega)] at hy ⊢
      simp [(Submodule.mem_bot ℝ).mp hy]
  · intro i
    by_cases hbot : P.layer i = ⊥
    · exact ⟨d + 1, le_rfl, by rw [hbot, hBot _ (by omega)]; rfl⟩
    · obtain ⟨n, hn, he⟩ := hTail i
      refine ⟨n, hn.trans (Nat.le_succ d), ?_⟩
      rw [hComap n hn, ← he]
      have hle : LinearMap.ker p.toLinearMap ≤ (P.layer i).toSubmodule := by
        rw [hker, Submodule.span_singleton_le_iff_mem]
        exact hlayers i hbot
      exact (Submodule.comap_map_eq_self hle).symm
  · rw [hB']
    exact hBij'
  · rw [hB']
    exact hIntegral'

private theorem exists_basis (P : BasisProblem.{u, v}) : P.HasIntegralBasis := by
  classical
  induction h : Module.finrank ℝ P.A using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hP : Subsingleton P.A
    · exact P.trivial_basis hP
    · exact P.induction_step hP (fun Q hQ => ih _ (h ▸ hQ) Q rfl)

end BasisProblem

theorem adaptedIntegralBasis_conditional
    (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v})
    (hc : BchSpec.coordinateLawStatement.{u, v})
    (hf : BchSpec.logarithmFiltrationStatement.{u, v}) :
    BasisSpec.adaptedIntegralBasisStatement.{u, v} := by
  intro N k M
  obtain ⟨L, hL⟩ := hf N k M.toFilteredLieGroup
  let e : N.Algebra ≃ₜ N.G :=
    ⟨⟨N.exp, N.log, (hd N).1, (hd N).2.1⟩, (hd N).2.2.1.continuous,
      (hd N).2.2.2.continuous⟩
  let P : BasisProblem.{u, v} :=
    { A := N.Algebra
      G := N.G
      finite := N.finiteDimensional
      exp := e
      cutoff := k
      exp_zero := exp_zero_of_integerPower hpow
      mul := fun x y => by
        change N.exp _ = _
        have h := hc N k (lowerCentral_eq_bot L) (N.exp x) (N.exp y)
        rw [(hd N).1 x, (hd N).1 y] at h
        exact (congrArg N.exp h.symm).trans ((hd N).2.1 _)
      lattice := M.lattice
      isLattice := M.isLattice
      degree := k
      layer := L.layer
      groupLayer := M.layer
      groupLayer_eq := fun i => (hL i).2.symm
      layer_one := L.layer_one
      antitone := L.decreasing
      terminal := L.trivial
      bracket_mem := L.bracket_mem
      rational := M.rational }
  obtain ⟨d, B, hI, hT, hBij, hInt⟩ := P.exists_basis
  refine ⟨d, ⟨B, hI, ?_, hBij, hInt⟩⟩
  intro i
  obtain ⟨n, hn, he⟩ := hT i
  exact ⟨n, hn, (hL i).1.symm.trans (congrArg (fun S : Submodule ℝ N.Algebra => (S : Set N.Algebra)) he)⟩

/-- Integer chart inputs give integer-valued corrections for the group laws.
Each correction therefore has rational coefficients with denominator dividing
the factorial of its total degree. -/
theorem orderedChartLaw_denominators
    (hd : BchSpec.diffeomorphismStatement.{u, v})
    (hpow : BchSpec.integerPowerStatement.{u, v})
    (hc : BchSpec.coordinateLawStatement.{u, v})
    (hf : BchSpec.logarithmFiltrationStatement.{u, v})
    {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (j : Fin d) :
    let E := orderedExponential (fun i => B.basis i)
    (∃ p : MvPolynomial (Bool × Fin d) ℝ,
      (∀ t, B.orderedChart (E (fun i => t (false, i)) * E (fun i => t (true, i))) j =
        t (false, j) + t (true, j) + p.eval t) ∧
      (∀ a ∈ p.support, 2 ≤ a.sum (fun _ n => n) ∧ ∀ i, a i ≠ 0 → i.2 < j) ∧
      (∀ a, ∃ n : ℤ, (p.totalDegree.factorial : ℝ) * p.coeff a = (n : ℝ))) ∧
    (∃ p : MvPolynomial (Unit × Fin d) ℝ,
      (∀ t, B.orderedChart ((E (fun i => t ((), i)))⁻¹) j = -t ((), j) + p.eval t) ∧
      (∀ a ∈ p.support, 2 ≤ a.sum (fun _ n => n) ∧ ∀ i, a i ≠ 0 → i.2 < j) ∧
      (∀ a, ∃ n : ℤ, (p.totalDegree.factorial : ℝ) * p.coeff a = (n : ℝ))) := by
  obtain ⟨_, _, hm, hi⟩ := triangularChartLaws_conditional hd hpow hc hf B
  constructor
  · obtain ⟨p, hs, hp⟩ := hm j
    refine ⟨p, hp, hs, ?_⟩
    apply factorialDenominators_conditional p _ le_rfl
    intro z
    let g₀ := orderedExponential (fun i => B.basis i) (fun i => (z (false, i) : ℝ))
    let g₁ := orderedExponential (fun i => B.basis i) (fun i => (z (true, i) : ℝ))
    have hg₀ : g₀ ∈ M.lattice := orderedExponential_mem_lattice B (fun i => z (false, i))
    have hg₁ : g₁ ∈ M.lattice := orderedExponential_mem_lattice B (fun i => z (true, i))
    obtain ⟨w, hw⟩ := orderedChart_is_integral B (M.lattice.mul_mem hg₀ hg₁)
    have h := hp (fun i => (z i : ℝ))
    change B.orderedChart (g₀ * g₁) j = _ at h
    rw [hw j] at h
    exact ⟨w j - (z (false, j) + z (true, j)), by push_cast; linarith⟩
  · obtain ⟨p, hs, hp⟩ := hi j
    refine ⟨p, hp, hs, ?_⟩
    apply factorialDenominators_conditional p _ le_rfl
    intro z
    let g := orderedExponential (fun i => B.basis i) (fun i => (z ((), i) : ℝ))
    have hg : g ∈ M.lattice := orderedExponential_mem_lattice B (fun i => z ((), i))
    obtain ⟨w, hw⟩ := orderedChart_is_integral B (M.lattice.inv_mem hg)
    have h := hp (fun i => (z i : ℝ))
    change B.orderedChart g⁻¹ j = _ at h
    rw [hw j] at h
    exact ⟨w j + z ((), j), by push_cast; linarith⟩

end

end LocalUniformity.Basis

universe v8_closure_22e48b3a905d821f_u0 v8_closure_22e48b3a905d821f_u1
theorem _root_.«LocalUniformity».«Basis».«adaptedIntegralBasis» : _root_.«LocalUniformity».«BasisSpec».«adaptedIntegralBasisStatement».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1} :=
  @_root_.«LocalUniformity».«Basis».«adaptedIntegralBasis_conditional».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1} (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1}) (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1})
theorem _root_.«LocalUniformity».«Basis».«factorialDenominators» : _root_.«LocalUniformity».«BasisSpec».«factorialDenominatorsStatement».{v8_closure_22e48b3a905d821f_u0} :=
  @_root_.«LocalUniformity».«Basis».«factorialDenominators_conditional».{v8_closure_22e48b3a905d821f_u0}
theorem _root_.«LocalUniformity».«Basis».«rationalBrackets» : _root_.«LocalUniformity».«BasisSpec».«rationalBracketsStatement».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1} :=
  @_root_.«LocalUniformity».«Basis».«rationalBrackets_conditional».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1} (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1}) (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1})
theorem _root_.«LocalUniformity».«Basis».«triangularChartLaws» : _root_.«LocalUniformity».«BasisSpec».«triangularChartLawsStatement».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1} :=
  @_root_.«LocalUniformity».«Basis».«triangularChartLaws_conditional».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1} (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1}) (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_22e48b3a905d821f_u0, v8_closure_22e48b3a905d821f_u1})
