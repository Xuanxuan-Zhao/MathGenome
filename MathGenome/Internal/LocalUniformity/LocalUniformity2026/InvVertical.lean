import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvVertical
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositiveApproximation
import Batteries.Tactic.OpenPrivate

open scoped BigOperators NNReal
open Function Set

namespace LocalUniformity.InvVertical

noncomputable section

universe u v
open InvVerticalSpec InvPolySpec InvSizeSpec

private theorem one_le_Q {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : 1 ≤ Q A C :=
  Real.one_le_exp (by unfold power; positivity)

private theorem Q_mono {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} (h : C ≤ D) :
    Q A C ≤ Q A D := (InvSize.boundsMonotone A C D hA h).2

private theorem ceil_Q_pos {A : ℝ} (C : ℕ) : 1 ≤ ⌈Q A C⌉₊ :=
  Nat.one_le_ceil_iff.mpr (Real.exp_pos _)

private theorem budget_le_Q (C t : ℕ) {A : ℝ} (hA : 2 ≤ A) {d : ℕ}
    (hd : (d : ℝ) ≤ A ^ C) :
    (RationalOpsSpec.iteratedBudget d ⌈Q A C⌉₊ t : ℝ) ≤ Q A ((C + 3) * (3 * t + 1)) := by
  let M := ⌈Q A C⌉₊
  have hM : 1 ≤ M := ceil_Q_pos C
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hq : 1 ≤ Q A C := one_le_Q hA C
  have hceil : (M : ℝ) < Q A C + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hM2 : (M : ℝ) ≤ 2 * Q A C := by linarith
  have hlog : Real.log (2 * (M : ℝ)) ≤ 4 * A ^ C := by
    calc
      Real.log (2 * (M : ℝ)) ≤ Real.log (4 * Q A C) := by
        apply Real.log_le_log (by positivity)
        linarith
      _ = Real.log 4 + A ^ C := by
        rw [Q, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp, power]
      _ ≤ _ := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
        have ha : 1 ≤ A ^ C := one_le_pow₀ (by linarith : 1 ≤ A)
        linarith
  have hbound : (d : ℝ) + 2 + Real.log (2 * (M : ℝ)) ≤ A ^ (C + 3) := by
    rw [pow_add]
    have ha : 1 ≤ A ^ C := one_le_pow₀ (by linarith : 1 ≤ A)
    have hcube : (8 : ℝ) ≤ A ^ 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ A ^ 3 := by gcongr
    calc
      _ ≤ 7 * A ^ C := by linarith
      _ ≤ A ^ C * A ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ A ^ C)]
  refine (RationalOps.iteratedGrowth d M t 0 hM (Nat.zero_le _)).2.trans ?_
  unfold Q power
  rw [pow_mul]
  apply Real.exp_le_exp.mpr
  gcongr
  exact add_nonneg (by positivity) (Real.log_nonneg (by linarith))

private theorem height_mono {x S T : ℝ} (h : RationalEntryHeightAtMost x S) (hST : S ≤ T) :
    RationalEntryHeightAtMost x T := by
  obtain ⟨q, hq, hh⟩ := h
  exact ⟨q, hq, hh.trans hST⟩

private theorem height_abs {x H : ℝ} (h : RationalEntryHeightAtMost x H) : |x| ≤ H := by
  obtain ⟨q, rfl, hq⟩ := h
  refine le_trans ?_ hq
  unfold rationalHeight
  calc
    |(q : ℝ)| = |(q.num : ℝ) / (q.den : ℝ)| := by rw [Rat.cast_def]
    _ ≤ _ := ?_
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (q.den : ℝ) from Nat.cast_nonneg _)]
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hh : |(q.num : ℝ)| ≤ (max q.num.natAbs q.den : ℕ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast le_max_left q.num.natAbs q.den
  exact (div_le_self (abs_nonneg _) hden).trans hh

private theorem height_int (z : ℤ) {H : ℝ} (hH : 1 ≤ H) (hz : |(z : ℝ)| ≤ H) :
    RationalEntryHeightAtMost (z : ℝ) H := by
  refine ⟨z, Rat.cast_intCast z, ?_⟩
  rw [rationalHeight, Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one, max_le_iff]
  refine ⟨?_, hH⟩
  simpa only [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs, Int.cast_abs] using hz

private theorem height_sum_mul {e : ℕ} {A : ℝ} {C : ℕ} (hA : 2 ≤ A)
    (he : (e : ℝ) ≤ A ^ C) {x y : Fin e → ℝ}
    (hx : ∀ i, RationalEntryHeightAtMost (x i) (Q A C))
    (hy : ∀ i, RationalEntryHeightAtMost (y i) (Q A C)) :
    RationalEntryHeightAtMost (∑ i, x i * y i) (Q A ((C + 3) * 4)) := by
  let M := ⌈Q A C⌉₊
  have hM : 1 ≤ M := ceil_Q_pos C
  choose x' hxx hx' using hx
  choose y' hyy hy' using hy
  refine ⟨∑ i, x' i * y' i, by push_cast; simp_rw [hxx, hyy], ?_⟩
  have hxy (i : Fin e) : RationalOpsSpec.height (x' i * y' i) ≤ M * M := by
    refine ((RationalOps.arithmetic (x' i) (y' i)).1).trans (Nat.mul_le_mul ?_ ?_)
    · exact_mod_cast (hx' i).trans (Nat.le_ceil _)
    · exact_mod_cast (hy' i).trans (Nat.le_ceil _)
  have hs := (RationalOps.sumProduct (fun i => x' i * y' i) (M * M) (one_le_mul_of_one_le_of_one_le hM hM) hxy).1
  rw [Fintype.card_fin] at hs
  have hb := (RationalOps.iteratedGrowth e M 0 e hM le_rfl).1.2.2.1
  have hM0 : M ≤ RationalOpsSpec.iteratedBudget e M 0 := by
    unfold RationalOpsSpec.iteratedBudget
    simpa using Nat.le_mul_of_pos_left M (show 0 < e + 2 by omega)
  have hsum : RationalOpsSpec.sumBound e (M * M) ≤
      RationalOpsSpec.iteratedBudget e M 1 := by
    refine le_trans ?_ hb
    unfold RationalOpsSpec.sumBound
    gcongr
  exact (show (rationalHeight (∑ i, x' i * y' i) : ℝ) ≤
      (RationalOpsSpec.iteratedBudget e M 1 : ℕ) by exact_mod_cast hs.trans hsum).trans
      (budget_le_Q C 1 hA he)

open private LocalUniformity.Bch.law_of_lie_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

private theorem exp_add_of_lie_eq_zero (N : NilpotentLieGroup.{u,v}) {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) {x y : N.Algebra} (hxy : ⁅x, y⁆ = 0) :
    N.exp (x + y) = N.exp x * N.exp y := by
  have ht : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  rw [← LocalUniformity.Bch.law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality ht hxy]
  exact BchPolynomial.exponential N s hs x y

private theorem central_exp (N : NilpotentLieGroup.{u,v}) {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) {z : N.Algebra} (hz : ∀ x : N.Algebra, ⁅z, x⁆ = 0)
    (g : N.G) : Commute (N.exp z) g := by
  obtain ⟨x, rfl⟩ := (Bch.diffeomorphism N).2.1.surjective g
  change N.exp z * N.exp x = N.exp x * N.exp z
  rw [← exp_add_of_lie_eq_zero N hs (hz x),
    ← exp_add_of_lie_eq_zero N hs (show ⁅x, z⁆ = 0 by rw [← lie_skew, hz, neg_zero]), add_comm]

private theorem orderedExponential_eq_exp_sum (N : NilpotentLieGroup.{u,v}) {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) (hab : ∀ x y : N.Algebra, ⁅x, y⁆ = 0)
    {e : ℕ} (b : Module.Basis (Fin e) ℝ N.Algebra) (t : Fin e → ℝ) :
    orderedExponential b t = N.exp (b.equivFun.symm t) := by
  have hlist (l : List N.Algebra) : (l.map N.exp).prod = N.exp l.sum := by
    induction l with
    | nil => exact (ExpDerivative.exponential N).1.1.symm
    | cons z l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.sum_cons, exp_add_of_lie_eq_zero N hs (hab _ _)]
  conv_rhs => rw [← b.sum_equivFun (b.equivFun.symm t), b.equivFun.apply_symm_apply]
  unfold orderedExponential
  rw [← List.sum_ofFn, ← hlist, List.map_ofFn]
  rfl

theorem periodBasis :
    periodBasisStatement.{u,v} := by
  intro s k C
  obtain ⟨t, ht⟩ := Grids.subgroupGrids.{u,v} s k
  let D₀ := max C ((C + 3) * (3 * t + 1))
  let D := ((D₀ + 3) * 4 + 3) * 4
  refine ⟨D, ?_⟩
  intro A N d e X B T a hA hs hT hbounds
  obtain ⟨hd, hB, ha⟩ := hbounds
  have hed : e ≤ d := by
    simpa only [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis B.basis,
      Fintype.card_fin] using Submodule.finrank_le T
  let S : LieSubalgebra ℝ N.Algebra :=
    { toSubmodule := T
      lie_mem' := fun {x y} hx _ => by
        change ⁅x, y⁆ ∈ T
        rw [hT.1 ⟨x, hx⟩ y]
        exact T.zero_mem }
  let M := ⌈Q A C⌉₊
  let H := GridsSpec.budget d M t
  have hM : 1 ≤ M := ceil_Q_pos C
  have hBQ : (H : ℝ) ≤ Q A D₀ :=
    (budget_le_Q C t hA hd).trans (Q_mono hA (le_max_right _ _))
  obtain ⟨U, _, _, _, _, P, Y, f, L, b, _, _, hP, hexp, hlat, _, hab, hcontrol⟩ :=
    ht N d M X B S e a hs hM (fun i j l => height_mono (hB i j l) (Nat.le_ceil _))
      (fun i j => height_mono (ha i j) (Nat.le_ceil _))
  obtain ⟨c, hbc, _⟩ := hcontrol.2.2.2
  let p : Module.Basis (Fin e) ℝ T := c.basis.map L.toLinearEquiv
  have hpAb : ∀ (x y : P.Algebra), ⁅x, y⁆ = 0 := by
    intro x y
    apply L.injective
    change L ⁅x, y⁆ = L 0
    rw [LieEquiv.map_lie, map_zero]
    apply Subtype.ext
    exact hT.1 (L x) (L y)
  have hintegral (Z : T) :
      N.exp (Z : N.Algebra) ∈ X.lattice ↔ P.exp (L.symm Z) ∈ Y.lattice := by
    have hh : (f (P.exp (L.symm Z)) : N.G) = N.exp (Z : N.Algebra) := by
      rw [hexp]
      exact congrArg (fun w : S => N.exp (w : N.Algebra)) (L.apply_symm_apply Z)
    rw [← hh, ← Subgroup.mem_subgroupOf, ← hlat, Subgroup.mem_map_equiv]
    simp
  have hp : IsPeriodBasis (X := X) p := by
    intro Z
    rw [hintegral, ← SetLike.mem_coe, ← c.integral]
    constructor
    · rintro ⟨z, hz⟩ i
      change orderedExponential c.basis (fun j => (z j : ℝ)) = _ at hz
      rw [orderedExponential_eq_exp_sum P hP hpAb] at hz
      have h := (Bch.diffeomorphism P).1.injective hz
      refine ⟨z i, ?_⟩
      change c.basis.repr (L.symm Z) i = _
      rw [← h]
      exact congrFun (c.basis.equivFun.apply_symm_apply (fun j => (z j : ℝ))) i
    · intro h
      have hc (i : Fin e) : ∃ z : ℤ, c.basis.repr (L.symm Z) i = (z : ℝ) := h i
      choose z hz using hc
      refine ⟨z, ?_⟩
      change orderedExponential c.basis (fun j => (z j : ℝ)) = _
      rw [orderedExponential_eq_exp_sum P hP hpAb]
      congr 1
      apply c.basis.equivFun.injective
      ext i
      exact (congrFun (c.basis.equivFun.apply_symm_apply (fun j => (z j : ℝ))) i).trans (hz i).symm
  let R : Module.Basis (Fin e) ℝ T := b.map L.toLinearEquiv
  have he : (e : ℝ) ≤ A ^ D₀ := by
    refine (show (e : ℝ) ≤ d by exact_mod_cast hed).trans (hd.trans ?_)
    exact (InvSize.boundsMonotone A C D₀ hA (le_max_left _ _)).1
  have hC0 := Q_mono hA (show C ≤ D₀ from le_max_left _ _)
  have hDD := Q_mono hA (show (D₀ + 3) * 4 ≤ D by dsimp [D]; omega)
  have haR (i j : Fin e) : RationalEntryHeightAtMost (a.repr (R i) j) (Q A D₀) :=
    height_mono (hab.1 i j) hBQ
  have hRa (i j : Fin e) : RationalEntryHeightAtMost (R.repr (a i) j) (Q A D₀) :=
    height_mono (hab.2 i j) hBQ
  have hRp (i j : Fin e) : RationalEntryHeightAtMost (R.repr (p i) j) (Q A D₀) :=
    height_mono (by
      have h : R.repr (p i) = b.repr (c.basis i) := by
        change b.repr (L.toLinearEquiv.symm (L.toLinearEquiv (c.basis i))) = _
        rw [LinearEquiv.symm_apply_apply]
      rw [h]
      exact hbc.1 i j) hBQ
  have hpR (i j : Fin e) : RationalEntryHeightAtMost (p.repr (R i) j) (Q A D₀) :=
    height_mono (by
      have h : p.repr (R i) = c.basis.repr (b i) := by
        change c.basis.repr (L.toLinearEquiv.symm (L.toLinearEquiv (b i))) = _
        rw [LinearEquiv.symm_apply_apply]
      rw [h]
      exact hbc.2 i j) hBQ
  have compose (b₀ b₁ b₂ : Module.Basis (Fin e) ℝ T)
      (h₀ : ∀ i j, RationalEntryHeightAtMost (b₀.repr (b₁ i) j) (Q A D₀))
      (h₁ : ∀ i j, RationalEntryHeightAtMost (b₁.repr (b₂ i) j) (Q A D₀)) (i j : Fin e) :
      RationalEntryHeightAtMost (b₀.repr (b₂ i) j) (Q A ((D₀ + 3) * 4)) := by
    have heq : b₀.repr (b₂ i) j = ∑ l, b₁.repr (b₂ i) l * b₀.repr (b₁ l) j := by
      simpa only [mul_comm] using (b₀.sum_repr_mul_repr b₁ (b₂ i) j).symm
    rw [heq]
    exact height_sum_mul hA he (h₁ i) (fun l => h₀ l j)
  have hap (i j : Fin e) := compose a R p haR hRp i j
  have hpa (i j : Fin e) := compose p R a hpR hRa i j
  let D₁ := (D₀ + 3) * 4
  have h01 : D₀ ≤ D₁ := by dsimp [D₁]; omega
  have he₁ := he.trans (InvSize.boundsMonotone A D₀ D₁ hA h01).1
  -- The final matrix is the product of the ambient reference matrix and the change of basis.
  have hBp (i : Fin e) (j : Fin d) :
      RationalEntryHeightAtMost (B.basis.repr (p i : N.Algebra) j) (Q A ((D₁ + 3) * 4)) := by
    have heq : B.basis.repr (p i : N.Algebra) j =
        ∑ l, a.repr (p i) l * B.basis.repr (a l : N.Algebra) j := by
      let F := B.basis.coord j ∘ₗ T.subtype
      have h := congrArg (fun z : T => F z) (a.sum_repr (p i))
      change F (∑ l, a.repr (p i) l • a l) = F (p i) at h
      simp only [map_sum, map_smul, smul_eq_mul] at h
      exact h.symm
    rw [heq]
    exact height_sum_mul hA he₁ (hap i) (fun l => height_mono (ha l j)
      (hC0.trans (Q_mono hA h01)))
  exact ⟨p, hp, fun i j => height_mono (hap i j) hDD,
    fun i j => height_mono (hpa i j) hDD, fun i j => hBp i j⟩

private theorem power_le_Q {A : ℝ} (_hA : 2 ≤ A) (C : ℕ) :
    power A C ≤ Q A C := by
  dsimp [Q]
  linarith [Real.add_one_le_exp (power A C)]

private theorem Q_mul_three {A : ℝ} (hA : 2 ≤ A) (C : ℕ) :
    Q A C * Q A C * Q A C ≤ Q A (C + 2) := by
  unfold Q power
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, pow_add]
  have hpow : 0 ≤ A ^ C := by positivity
  have ha : (3 : ℝ) ≤ A ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ha hpow]

private theorem two_le_Q {A : ℝ} (hA : 2 ≤ A) {C : ℕ} (hC : 1 ≤ C) : 2 ≤ Q A C := by
  refine le_trans ?_ (power_le_Q hA C)
  exact hA.trans (by simpa [power] using pow_le_pow_right₀ (by linarith : 1 ≤ A) hC)

private theorem linear_eval_bound {V : Type u} [AddCommGroup V] [Module ℝ V]
    {e : ℕ} (a : Module.Basis (Fin e) ℝ V) (η : V →ₗ[ℝ] ℝ) (z : V)
    {A : ℝ} {C : ℕ} (hA : 2 ≤ A)
    (he : (e : ℝ) ≤ A ^ C) (hη : ∀ i, |η (a i)| ≤ Q A C)
    (hz : ∀ i, |a.repr z i| ≤ Q A C) :
    |η z| ≤ Q A (C + 2) := by
  have heq : η z = ∑ i, a.repr z i * η (a i) := by
    have h := congrArg (fun x => η x) (a.sum_repr z)
    change η (∑ i, a.repr z i • a i) = η z at h
    simpa only [map_sum, map_smul, smul_eq_mul] using h.symm
  rw [heq]
  calc
    _ ≤ ∑ i, |a.repr z i * η (a i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin e, Q A C * Q A C :=
      Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hz i) (hη i) (abs_nonneg _) ((one_le_Q hA C).trans' zero_le_one)
    _ = (e : ℝ) * (Q A C * Q A C) := by simp
    _ ≤ Q A (C + 2) := by
      rw [← mul_assoc]
      refine le_trans ?_ (Q_mul_three hA C)
      have h : (e : ℝ) ≤ Q A C := he.trans (power_le_Q hA C)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        ((one_le_Q hA C).trans' zero_le_one)) ((one_le_Q hA C).trans' zero_le_one)

private theorem additivePhase_eq_one {x : ℝ} :
    additivePhase x = 1 ↔ ∃ z : ℤ, x = (z : ℝ) := by
  have h : additivePhase x = 1 ↔ Circle.exp (2 * Real.pi * x) = 1 :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [h, Circle.exp_eq_one]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_⟩
    rw [hz, mul_comm (z : ℝ)]
  · rintro ⟨z, rfl⟩
    exact ⟨z, mul_comm _ _⟩

private theorem fixed_of_central_mem {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {X : FilteredNilmanifold N k} {g : N.G} (hc : ∀ h, Commute g h)
    (hg : g ∈ X.lattice) (x : X.Quotient) : g • x = x := by
  induction x using QuotientGroup.induction_on with
  | H h =>
    change (QuotientGroup.mk (g * h) : X.Quotient) = QuotientGroup.mk h
    rw [eq_comm, QuotientGroup.eq, (hc h).eq, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hg

private theorem integral_of_equivariance {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    {X : FilteredNilmanifold N k} {T : Submodule ℝ N.Algebra}
    {F : X.Quotient → ℂ} {η : T →ₗ[ℝ] ℝ}
    (hs : N.lowerCentral (s + 1) = ⊥)
    (hc : ∀ (Z : T) (x : N.Algebra), ⁅(Z : N.Algebra), x⁆ = 0)
    (hF : ∀ (Z : T) (x : X.Quotient),
      F (N.exp (Z : N.Algebra) • x) = additivePhase (η Z) * F x)
    (hne : ∃ x, F x ≠ 0) : IntegralFrequency X η := by
  obtain ⟨x, hx⟩ := hne
  intro Z hZ
  have h := hF Z x
  rw [fixed_of_central_mem (central_exp N hs (hc Z)) hZ x] at h
  -- Cancel the nonzero value at the chosen point.
  apply additivePhase_eq_one.mp
  exact (mul_right_cancel₀ hx (show 1 * F x = additivePhase (η Z) * F x by
    simpa only [one_mul] using h)).symm

theorem transport :
    transportStatement.{u,v} := by
  intro s l C
  obtain ⟨Dp, hp⟩ := periodBasis s l C
  let C₀ := max C Dp
  let C₁ := C₀ + 2
  let C₂ := C₁ + 2
  let D := (C₂ + 3) * 4
  refine ⟨D, ?_⟩
  intro A N P k d e f X Y B T U a b J η F G hA hs hU hB he hη hJ hF hLift hne
  have hG (z : U) (y : Y.Quotient) :
      G (P.exp (z : P.Algebra) • y) = additivePhase ((η.comp J) z) * G y := by
    obtain ⟨x, hx, hz⟩ := hLift z y
    rw [hz, hF.2.2, hx, LinearMap.comp_apply]
  have hint := integral_of_equivariance hs hU.1 hG hne
  refine ⟨⟨hU.1, hint, hG⟩, ?_⟩
  obtain ⟨p, hperiod, hbp, hpb, _⟩ := hp A P d f Y B U b hA hs hU hB
  have hfd : f ≤ d := by
    simpa only [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis B.basis,
      Fintype.card_fin] using Submodule.finrank_le U
  have hef : (f : ℝ) ≤ A ^ C := (show (f : ℝ) ≤ d by exact_mod_cast hfd).trans hB.1
  have habs₁ (i : Fin f) : |(η.comp J) (b i)| ≤ Q A C₁ := by
    apply linear_eval_bound a η (J (b i)) hA
    · exact he.trans (InvSize.boundsMonotone A C C₀ hA (le_max_left _ _)).1
    · exact fun j => (height_abs (hη j)).trans (Q_mono hA (le_max_left _ _))
    · exact fun j => (hJ i j).trans (Q_mono hA (le_max_left _ _))
  have hC₁ : C ≤ C₁ := (le_max_left C Dp).trans (Nat.le_add_right C₀ 2)
  have hDp : Dp ≤ C₁ := (le_max_right C Dp).trans (Nat.le_add_right C₀ 2)
  have hC₂ : C ≤ C₂ := hC₁.trans (Nat.le_add_right C₁ 2)
  have hpint (i : Fin f) : RationalEntryHeightAtMost ((η.comp J) (p i)) (Q A C₂) := by
    have hper : P.exp (p i : P.Algebra) ∈ Y.lattice := (hperiod (p i)).2 (fun j => by
      by_cases h : i = j
      · subst j
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Module.Basis.repr_self, Ne.symm h]⟩)
    obtain ⟨z, hz⟩ := hint (p i) hper
    have hbnd : |(η.comp J) (p i)| ≤ Q A C₂ :=
      linear_eval_bound b (η.comp J) (p i) hA
        (hef.trans (InvSize.boundsMonotone A C C₁ hA hC₁).1) habs₁
        (fun j => (height_abs (hbp i j)).trans (Q_mono hA hDp))
    rw [hz] at hbnd ⊢
    exact height_int z (one_le_Q hA _) hbnd
  intro i
  have heq : (η.comp J) (b i) = ∑ j, p.repr (b i) j * (η.comp J) (p j) := by
    have h := congrArg (fun z => (η.comp J) z) (p.sum_repr (b i))
    change (η.comp J) (∑ j, p.repr (b i) j • p j) = (η.comp J) (b i) at h
    simpa only [map_sum, map_smul, smul_eq_mul] using h.symm
  rw [heq]
  exact height_sum_mul hA (hef.trans (InvSize.boundsMonotone A C C₂ hA hC₂).1)
    (fun j => height_mono (hpb i j) (Q_mono hA (hDp.trans (Nat.le_add_right C₁ 2)))) hpint

open private basis_respectsFiltration chainDistance_le_stepCost quotientDistance_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem central_quotient_isometry {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d) {g : N.G}
    (hg : ∀ x, Commute g x) (x y : X.Quotient) :
    B.quotientDistance (g • x) (g • y) = B.quotientDistance x y := by
  have hdist (a b : N.G) : B.chainDistance (g * a) (g * b) = B.chainDistance a b := by
    rw [(hg a).eq, (hg b).eq]
    exact ChainMetric.chainDistance_mul_right B a b g
  unfold AdaptedIntegralBasis.quotientDistance
  congr 1
  ext r
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨g⁻¹ * a, g⁻¹ * b, ?_, ?_, ?_⟩
    · change g⁻¹ • (QuotientGroup.mk a : X.Quotient) = x
      simp [ha]
    · change g⁻¹ • (QuotientGroup.mk b : X.Quotient) = y
      simp [hb]
    · simpa using hdist (g⁻¹ * a) (g⁻¹ * b)
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨g * a, g * b, ?_, ?_, (hdist a b).symm⟩
    · change g • (QuotientGroup.mk a : X.Quotient) = g • x
      rw [ha]
    · change g • (QuotientGroup.mk b : X.Quotient) = g • y
      rw [hb]

private theorem displacement_le_chart {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d) (g : N.G) (x : X.Quotient) :
    B.quotientDistance (g • x) x ≤ ‖B.orderedChart g‖ := by
  induction x using QuotientGroup.induction_on with
  | H h =>
    change B.quotientDistance (QuotientGroup.mk (g * h)) (QuotientGroup.mk h) ≤ _
    refine (quotientDistance_le B (g * h) h).trans ((chainDistance_le_stepCost B _ _).trans ?_)
    unfold AdaptedIntegralBasis.stepCost
    simp

set_option maxHeartbeats 1000000 in
private theorem chart_local_bound {N : NilpotentLieGroup.{u,v}} {k d s M : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d)
    {D C : ℕ}
    (hc : ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ) (F : FilteredLieGroup N k)
      (b : Module.Basis (Fin d) ℝ N.Algebra), N.lowerCentral (s + 1) = ⊥ →
      1 ≤ M → ChartSpec.RationalBasis b M → ChartSpec.RespectsFiltration b F →
      let toLog := fun x => ChartSpec.logCoords b (orderedExponential (fun i => b i) x)
      ∃ toOrdered : (Fin d → ℝ) → Fin d → ℝ,
      Function.LeftInverse toOrdered toLog ∧ Function.RightInverse toOrdered toLog ∧
      ChartSpec.BoundedMap d M D C toLog ∧ ChartSpec.BoundedMap d M D C toOrdered ∧
      toLog 0 = 0 ∧ toOrdered 0 = 0)
    (hs : N.lowerCentral (s + 1) = ⊥) (hM : 1 ≤ M)
    (hB : ChartSpec.RationalBasis B.basis M) (g : N.G)
    (hg : ‖ChartSpec.logCoords B.basis g‖ ≤ (M : ℝ)) :
    ‖B.orderedChart g‖ ≤
      (RationalOpsSpec.iteratedBudget d M C : ℝ) * ‖ChartSpec.logCoords B.basis g‖ := by
  obtain ⟨f, hf, _, _, ⟨p, _, _, _, _, hder⟩, _, hzero⟩ :=
    hc N d M X.toFilteredLieGroup B.basis hs hM hB (basis_respectsFiltration B)
  have hfg : f (ChartSpec.logCoords B.basis g) = B.orderedChart g := by
    obtain ⟨t, rfl⟩ := B.bijective.2 g
    exact (hf t).trans (B.orderedChart.apply_symm_apply t).symm
  let K : ℝ := RationalOpsSpec.iteratedBudget d M C
  let S := Metric.closedBall (0 : Fin d → ℝ) (M : ℝ)
  have hall (x : Fin d → ℝ) : ∃ L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ), x ∈ S →
      HasFDerivWithinAt f L S x ∧ ‖L‖ ≤ K := by
    by_cases hx : x ∈ S
    · obtain ⟨_, L, hL, hLK⟩ := hder x (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx)
      exact ⟨L, fun _ => ⟨hL.hasFDerivWithinAt, hLK⟩⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose L hL using hall
  have h0 : (0 : Fin d → ℝ) ∈ S := Metric.mem_closedBall_self (Nat.cast_nonneg _)
  have hg' : ChartSpec.logCoords B.basis g ∈ S := by simpa [S, Metric.mem_closedBall, dist_zero_right]
  have hh' := (convex_closedBall (0 : Fin d → ℝ) (M : ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := L) (fun x hx => (hL x hx).1) (fun x hx => (hL x hx).2) h0 hg'
  simpa only [hzero, sub_zero, hfg, K] using hh'

open MeasureTheory
open PositiveApproximationSpec AN06.Fourier.TorusSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def torusMk {e : ℕ} (t : Fin e → ℝ) : UnitTorus e :=
  fun i => (t i : PositiveApproximationSpec.Circle)

private theorem torusMk_add {e : ℕ} (t u : Fin e → ℝ) :
    torusMk (t + u) = torusMk t + torusMk u := by
  funext i
  apply AddCircle.coe_add

private theorem torusMk_sub {e : ℕ} (t u : Fin e → ℝ) :
    torusMk (t - u) = torusMk t - torusMk u := by
  funext i
  apply AddCircle.coe_sub

private theorem torusMk_surjective (e : ℕ) : Surjective (@torusMk e) := by
  intro t
  choose r hr using fun i => QuotientAddGroup.mk_surjective (t i)
  exact ⟨r, funext hr⟩

private theorem torus_small_lift {e : ℕ} (t : UnitTorus e) :
    ∃ r : Fin e → ℝ, torusMk r = t ∧ ‖r‖ ≤ ‖t‖ ∧ ‖r‖ ≤ 1 := by
  obtain ⟨x, rfl⟩ := torusMk_surjective e t
  let r : Fin e → ℝ := fun i => x i - (round (x i) : ℝ)
  have hr : torusMk r = torusMk x := by
    funext i
    change ((x i - (round (x i) : ℝ) : ℝ) : PositiveApproximationSpec.Circle) = (x i : ℝ)
    rw [AddCircle.coe_sub, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨round (x i), by simp [zsmul_eq_mul]⟩
  have hn (i : Fin e) : ‖r i‖ = ‖torusMk x i‖ := by
    rw [Real.norm_eq_abs]
    exact (UnitAddCircle.norm_eq (x := x i)).symm
  exact ⟨r, hr, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    (fun i => (hn i).trans_le (norm_le_pi_norm _ i)), (pi_norm_le_iff_of_nonneg zero_le_one).2
    (fun i => (hn i).trans_le ((AddCircle.norm_le_half_period (1 : ℝ) (x := torusMk x i) one_ne_zero).trans (by norm_num)))⟩

section TorusAction

variable {N : NilpotentLieGroup.{u,v}} {k d s e : ℕ} {X : FilteredNilmanifold N k}
  {T : Submodule ℝ N.Algebra} (b : Module.Basis (Fin e) ℝ T)

private def translate (t : Fin e → ℝ) (x : X.Quotient) : X.Quotient :=
  N.exp (b.equivFun.symm t : T) • x

private def torusAction (t : UnitTorus e) (x : X.Quotient) : X.Quotient :=
  translate b ((torusMk_surjective e t).choose) x

variable (hs : N.lowerCentral (s + 1) = ⊥)
  (hT : ∀ (Z : T) (W : N.Algebra), ⁅(Z : N.Algebra), W⁆ = 0)
  (hb : IsPeriodBasis (X := X) b)

include hs hT in
private theorem translate_add (t u : Fin e → ℝ) (x : X.Quotient) :
    translate b (t + u) x = translate b t (translate b u x) := by
  unfold translate
  rw [map_add, Submodule.coe_add, exp_add_of_lie_eq_zero N hs (hT _ _), mul_smul]

include hs hT hb in
private theorem translate_eq_of_mk_eq {t u : Fin e → ℝ} (ht : torusMk t = torusMk u)
    (x : X.Quotient) : translate b t x = translate b u x := by
  have ht0 : torusMk (t - u) = 0 := by rw [torusMk_sub, ht, sub_self]
  have hp : N.exp (b.equivFun.symm (t - u) : T) ∈ X.lattice := by
    apply (hb _).2
    intro i
    have hi := congrFun ht0 i
    change ((t i - u i : ℝ) : PositiveApproximationSpec.Circle) = 0 at hi
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hi
    refine ⟨z, ?_⟩
    change (b.equivFun (b.equivFun.symm (t - u))) i = _
    rw [LinearEquiv.apply_symm_apply]
    simpa [zsmul_eq_mul] using hz.symm
  have hfix : translate b (t - u) x = x :=
    fixed_of_central_mem (central_exp N hs (hT _)) hp x
  conv_lhs => rw [← sub_add_cancel t u, add_comm, translate_add b hs hT, hfix]

include hs hT hb in
private theorem torusAction_mk (t : Fin e → ℝ) (x : X.Quotient) :
    torusAction b (torusMk t) x = translate b t x :=
  translate_eq_of_mk_eq b hs hT hb (torusMk_surjective e (torusMk t)).choose_spec x

include hs hT hb in
private theorem torusAction_zero (x : X.Quotient) : torusAction b 0 x = x := by
  change torusAction b (torusMk 0) x = x
  rw [torusAction_mk b hs hT hb, translate, map_zero, Submodule.coe_zero,
    (ExpDerivative.exponential N).1.1, one_smul]

include hs hT hb in
private theorem torusAction_add (t u : UnitTorus e) (x : X.Quotient) :
    torusAction b (t + u) x = torusAction b t (torusAction b u x) := by
  obtain ⟨t, rfl⟩ := torusMk_surjective e t
  obtain ⟨u, rfl⟩ := torusMk_surjective e u
  rw [← torusMk_add]
  simp only [torusAction_mk b hs hT hb, translate_add b hs hT]

include hs hT in
private theorem torusAction_commute (t : UnitTorus e) (g : N.G) (x : X.Quotient) :
    torusAction b t (g • x) = g • torusAction b t x := by
  unfold torusAction translate
  rw [← mul_smul, ← mul_smul, (central_exp N hs (hT _ ) g).eq]

include hs hT in
private theorem torusAction_isometry (B : AdaptedIntegralBasis X d) (t : UnitTorus e)
    (x y : X.Quotient) :
    B.quotientDistance (torusAction b t x) (torusAction b t y) = B.quotientDistance x y :=
  central_quotient_isometry B (central_exp N hs (hT _)) x y

include hs hT hb in
private theorem torusAction_orbit_bound (B : AdaptedIntegralBasis X d)
    {K : ℝ} (hK : 0 ≤ K)
    (hgeom : ∀ r : Fin e → ℝ, ‖r‖ ≤ 1 → ‖B.orderedChart (N.exp (b.equivFun.symm r : T))‖ ≤ K * ‖r‖)
    {H L : ℝ} (hL : 0 ≤ L) {F : X.Quotient → ℂ} (hF : ObservableBounds B H L F)
    (x : X.Quotient) (t u : UnitTorus e) :
    ‖F (torusAction b t x) - F (torusAction b u x)‖ ≤ L * K * ‖t - u‖ := by
  obtain ⟨r, hr, hn, hr1⟩ := torus_small_lift (t - u)
  have htu : torusAction b t x = translate b r (torusAction b u x) := by
    conv_lhs => rw [← sub_add_cancel t u, torusAction_add b hs hT hb, ← hr, torusAction_mk b hs hT hb]
  calc
    _ ≤ L * B.quotientDistance (torusAction b t x) (torusAction b u x) := hF.2 _ _
    _ ≤ L * ‖B.orderedChart (N.exp (b.equivFun.symm r : T))‖ := by
      apply mul_le_mul_of_nonneg_left _ hL
      rw [htu, translate]
      exact displacement_le_chart B _ _
    _ ≤ L * (K * ‖r‖) := mul_le_mul_of_nonneg_left (hgeom r hr1) hL
    _ ≤ L * K * ‖t - u‖ := by rw [mul_assoc]; gcongr

end TorusAction

private def modeFrequency {N : NilpotentLieGroup.{u,v}} {T : Submodule ℝ N.Algebra}
    {e : ℕ} (b : Module.Basis (Fin e) ℝ T) (j : Frequency e) : T →ₗ[ℝ] ℝ :=
  ∑ i, (j i : ℝ) • b.coord i

private theorem modeFrequency_apply {N : NilpotentLieGroup.{u,v}} {T : Submodule ℝ N.Algebra}
    {e : ℕ} (b : Module.Basis (Fin e) ℝ T) (j : Frequency e) (z : T) :
    modeFrequency b j z = ∑ i, (j i : ℝ) * b.repr z i := by
  simp [modeFrequency, LinearMap.sum_apply, Module.Basis.coord_apply]

private theorem modeFrequency_integral {N : NilpotentLieGroup.{u,v}} {k e : ℕ}
    {X : FilteredNilmanifold N k} {T : Submodule ℝ N.Algebra}
    (b : Module.Basis (Fin e) ℝ T) (hb : IsPeriodBasis (X := X) b) (j : Frequency e) :
    IntegralFrequency X (modeFrequency b j) := by
  intro z hz
  choose m hm using (hb z).1 hz
  refine ⟨∑ i, j i * m i, ?_⟩
  simp only [modeFrequency_apply, hm, Int.cast_sum, Int.cast_mul]

private theorem phase_add (x y : ℝ) :
    additivePhase (x + y) = additivePhase x * additivePhase y := by
  unfold additivePhase
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_eq_implies_integer_difference {x y : ℝ}
    (h : additivePhase x = additivePhase y) : ∃ m : ℤ, x - y = m := by
  apply additivePhase_eq_one.mp
  have he := phase_add (x - y) y
  rw [sub_add_cancel, h] at he
  apply mul_right_cancel₀ (show additivePhase y ≠ 0 from Complex.exp_ne_zero _)
  simpa only [one_mul] using he.symm

private theorem frequency_eq_on_intersection {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {X : FilteredNilmanifold N k} {T U : Submodule ℝ N.Algebra}
    {η : T →ₗ[ℝ] ℝ} {ξ : U →ₗ[ℝ] ℝ} {F : X.Quotient → ℂ}
    (hη : HasVerticalFrequency X η F) (hξ : HasVerticalFrequency X ξ F)
    (hne : ∃ x, F x ≠ 0) (Z : T) (W : U) (hZW : (Z : N.Algebra) = (W : N.Algebra)) :
    η Z = ξ W := by
  obtain ⟨x, hx⟩ := hne
  by_contra hne'
  let c : ℝ := 1 / (2 * (η Z - ξ W))
  have he₁ := hη.2.2 (c • Z) x
  have he₂ := hξ.2.2 (c • W) x
  rw [Submodule.coe_smul, hZW, ← Submodule.coe_smul] at he₁
  obtain ⟨m, hm⟩ := phase_eq_implies_integer_difference (mul_right_cancel₀ hx (he₁.symm.trans he₂))
  have hm' : (1 / 2 : ℝ) = m := by
    simp only [map_smul, smul_eq_mul] at hm
    rw [← mul_sub] at hm
    rw [← hm]
    dsimp [c]
    field_simp [sub_ne_zero.mpr hne']
  have h0 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have h1 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < (1 : ℝ) by linarith)
  omega

private theorem mode_mk {N : NilpotentLieGroup.{u,v}} {T : Submodule ℝ N.Algebra} {e : ℕ}
    (b : Module.Basis (Fin e) ℝ T) (j : Frequency e) (r : Fin e → ℝ) :
    mode 1 e j (torusMk r) = additivePhase (modeFrequency b j (b.equivFun.symm r)) := by
  have he : ∀ i, b.repr (b.equivFun.symm r) i = r i :=
    congrFun (b.equivFun.apply_symm_apply r)
  change AN06.Fourier.mode 1 e j (fun i => (r i : PositiveApproximationSpec.Circle)) = _
  rw [modeFrequency_apply, AN06.Fourier.mode_formula, additivePhase]
  simp_rw [he]
  congr 1
  push_cast
  ring

open private AN06.Fourier.mode_sub AN06.Fourier.mode_norm
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.FejerKernel

private theorem mode_zero (e : ℕ) (j : Frequency e) : mode 1 e j 0 = 1 := by
  change (∏ i, fourier (j i) (0 : PositiveApproximationSpec.Circle)) = 1
  simp [fourier_apply]

private theorem mode_translate_neg {e : ℕ} (j : Frequency e) (t u : UnitTorus e) :
    mode 1 e (-j) t = mode 1 e j u * mode 1 e (-j) (t + u) := by
  have h : mode 1 e (-j) (t + u - u) = mode 1 e (-j) (t + u) * mode 1 e (-(-j)) u :=
    AN06.Fourier.mode_sub e (-j) (t + u) u
  simpa only [add_sub_cancel_right, neg_neg, mul_comm] using h

private theorem mode_norm {e : ℕ} (j : Frequency e) (t : UnitTorus e) :
    ‖mode 1 e j t‖ = 1 := AN06.Fourier.mode_norm e j t

section Modes

variable {N : NilpotentLieGroup.{u,v}} {k d s e : ℕ} {X : FilteredNilmanifold N k}
  {T : Submodule ℝ N.Algebra} (b : Module.Basis (Fin e) ℝ T) (F : X.Quotient → ℂ)

private def component (n : ℕ) (j : Frequency e) (x : X.Quotient) : ℂ :=
  (∏ i, (weight n (j i) : ℂ)) * coefficient 1 e (fun t => F (torusAction b t x)) j

private theorem weight_norm_le (n : ℕ) (j : Frequency e) :
    ‖∏ i, (weight n (j i) : ℂ)‖ ≤ 1 := by
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  apply max_le zero_le_one
  exact sub_le_self _ (by positivity)

private theorem component_equivariant (hs : N.lowerCentral (s + 1) = ⊥)
    (hT : ∀ (Z : T) (W : N.Algebra), ⁅(Z : N.Algebra), W⁆ = 0) (hb : IsPeriodBasis (X := X) b)
    (n : ℕ) (j : Frequency e) (z : T) (x : X.Quotient) :
    component b F n j (N.exp (z : N.Algebra) • x) =
      additivePhase (modeFrequency b j z) * component b F n j x := by
  classical
  have hzx : (N.exp (z : N.Algebra) • x) = torusAction b (torusMk (b.equivFun z)) x := by
    rw [torusAction_mk b hs hT hb, translate, LinearEquiv.symm_apply_apply]
  let u := torusMk (b.equivFun z)
  have hu : mode 1 e j u = additivePhase (modeFrequency b j z) := by
    rw [show u = torusMk (b.equivFun z) from rfl, mode_mk, LinearEquiv.symm_apply_apply]
  let : (haar 1 e).IsAddRightInvariant :=
    Measure.pi.isAddRightInvariant (fun _ : Fin e => circleHaar)
  unfold component coefficient
  rw [hzx, ← hu]
  simp_rw [← torusAction_add b hs hT hb]
  have he (t : UnitTorus e) :
      F (torusAction b (t + u) x) * mode 1 e (-j) t =
      mode 1 e j u * (F (torusAction b (t + u) x) * mode 1 e (-j) (t + u)) := by
    rw [mode_translate_neg j t u]
    ring
  change (∏ i, (weight n (j i) : ℂ)) * (∫ t, F (torusAction b (t + u) x) *
    mode 1 e (-j) t ∂haar 1 e) = _
  simp only [he, integral_const_mul]
  have hshift : (∫ t, F (torusAction b (t + u) x) * mode 1 e (-j) (t + u) ∂haar 1 e) =
      ∫ t, F (torusAction b t x) * mode 1 e (-j) t ∂haar 1 e :=
    integral_add_right_eq_self (μ := haar 1 e)
      (fun t => F (torusAction b t x) * mode 1 e (-j) t) u
  rw [hshift]
  ring

private theorem component_preserves (hs : N.lowerCentral (s + 1) = ⊥)
    (hT : ∀ (Z : T) (W : N.Algebra), ⁅(Z : N.Algebra), W⁆ = 0)
    {U : Submodule ℝ N.Algebra} {ξ : U →ₗ[ℝ] ℝ} (hξ : HasVerticalFrequency X ξ F)
    (n : ℕ) (j : Frequency e) : HasVerticalFrequency X ξ (component b F n j) := by
  refine ⟨hξ.1, hξ.2.1, ?_⟩
  intro z x
  unfold component coefficient
  simp_rw [torusAction_commute b hs hT, hξ.2.2]
  simp_rw [mul_assoc, integral_const_mul]
  ring

private theorem component_bounds (B : AdaptedIntegralBasis X d)
    {H L : ℝ} (hF : ObservableBounds B H L F)
    (hs : N.lowerCentral (s + 1) = ⊥)
    (hT : ∀ (Z : T) (W : N.Algebra), ⁅(Z : N.Algebra), W⁆ = 0)
    (hcont : ∀ x : X.Quotient, Continuous (fun t : UnitTorus e => F (torusAction b t x)))
    (n : ℕ) (j : Frequency e) : ObservableBounds B H L (component b F n j) := by
  let : IsProbabilityMeasure (haar 1 e) := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  let w : ℂ := ∏ i, (weight n (j i) : ℂ)
  have hw : ‖w‖ ≤ 1 := weight_norm_le n j
  have hin (x : X.Quotient) : Integrable (fun t : UnitTorus e =>
      F (torusAction b t x) * mode 1 e (-j) t) (haar 1 e) :=
    ((hcont x).mul (mode 1 e (-j)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  constructor
  · intro x
    change ‖w * (∫ t, F (torusAction b t x) * mode 1 e (-j) t ∂haar 1 e)‖ ≤ H
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
    rw [one_mul]
    simpa using norm_integral_le_of_norm_le_const (μ := haar 1 e)
      (ae_of_all _ fun t => by rw [norm_mul, mode_norm, mul_one]; exact hF.1 _)
  · intro x y
    change ‖w * (∫ t, F (torusAction b t x) * mode 1 e (-j) t ∂haar 1 e) -
      w * (∫ t, F (torusAction b t y) * mode 1 e (-j) t ∂haar 1 e)‖ ≤ _
    rw [← mul_sub, ← integral_sub (hin x) (hin y), norm_mul]
    refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
    rw [one_mul]
    simpa using norm_integral_le_of_norm_le_const (μ := haar 1 e)
      (ae_of_all _ fun t => by
        rw [← sub_mul, norm_mul, mode_norm, mul_one]
        exact (hF.2 _ _).trans_eq (congrArg (L * ·) (torusAction_isometry b hs hT B t x y)))

end Modes

private theorem Q_pow_le {A : ℝ} (hA : 2 ≤ A) (C D j : ℕ) (hj : j ≤ 2 ^ D) :
    Q A C ^ j ≤ Q A (C + D) := by
  unfold Q power
  rw [← Real.exp_nat_mul, Real.exp_le_exp, pow_add, mul_comm (A ^ C) (A ^ D)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (show (j : ℝ) ≤ (2 : ℝ) ^ D by exact_mod_cast hj).trans ?_
  gcongr

private theorem ceil_Q_count {A : ℝ} (hA : 2 ≤ A) (R : ℕ) :
    (2 * (⌈Q A R⌉₊ : ℝ) + 1) ≤ Q A (max 1 R + 3) := by
  have h₁ := one_le_Q hA R
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ Q A R from zero_le_one.trans h₁)
  have h₃ := Q_mono hA (show R ≤ max 1 R from le_max_right _ _)
  have h₄ := two_le_Q hA (show 1 ≤ max 1 R from le_max_left _ _)
  refine le_trans ?_ (Q_pow_le hA (max 1 R) 3 4 (by decide))
  calc
    _ ≤ 5 * Q A R := by linarith
    _ ≤ 5 * Q A (max 1 R) := by gcongr
    _ ≤ Q A (max 1 R) ^ 4 := by
      have h : (8 : ℝ) ≤ Q A (max 1 R) ^ 3 := by
        calc
          (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ Q A (max 1 R) ^ 3 := by gcongr
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

private theorem rate_le (n : ℕ) :
    rate n ≤ 4 / Real.sqrt (n + 1 : ℝ) := by
  let x : ℝ := n + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show 0 < 2 * x by positivity))
  rw [Real.log_sqrt (by positivity)] at hlog
  have hsq : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)
  have hs := Real.sq_sqrt hx.le
  change Real.log (2 * x) / x ≤ 4 / Real.sqrt x
  apply (div_le_div_iff₀ hx (Real.sqrt_pos.2 hx)).2
  nlinarith [mul_le_mul_of_nonneg_right (show Real.log (2 * x) ≤ 4 * Real.sqrt x by linarith)
    (Real.sqrt_nonneg x)]

private theorem choose_cutoff (C P : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ R : ℕ, ∀ (A L : ℝ) (e : ℕ), 2 ≤ A → 0 ≤ L → L ≤ Q A C → (e : ℝ) ≤ A ^ C →
      K * (e : ℝ) * L * rate ⌈Q A R⌉₊ ≤ precision A P := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 4 * K ≤ (2 : ℝ) ^ j :=
    ((Filter.tendsto_atTop.1
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))) (4 * K)).exists
  let Z := max j (max C P)
  refine ⟨Z + 3, ?_⟩
  intro A L e hA hL hLC he
  have hQ : 0 < Q A Z := Real.exp_pos _
  have hconst : 4 * K ≤ Q A Z :=
    hj.trans ((show (2 : ℝ) ^ j ≤ A ^ j by gcongr).trans
      ((power_le_Q hA j).trans (Q_mono hA (le_max_left _ _))))
  have hCP : C ≤ Z := (le_max_left C P).trans (le_max_right _ _)
  have hP : P ≤ Z := (le_max_right C P).trans (le_max_right _ _)
  have heQ : (e : ℝ) ≤ Q A Z :=
    (he.trans (power_le_Q hA C)).trans (Q_mono hA hCP)
  have hn : Q A (Z + 3) ≤ (⌈Q A (Z + 3)⌉₊ : ℝ) + 1 :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hs : Q A Z ^ 4 ≤ Real.sqrt ((⌈Q A (Z + 3)⌉₊ : ℝ) + 1) := by
    -- Only four factors are needed below. Squaring the bound uses eight.
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
    exact (Q_pow_le hA Z 3 8 (by decide)).trans hn
  have hprod : 4 * K * (e : ℝ) * L * Q A P ≤ Q A Z ^ 4 := by
    have hLC' := hLC.trans (Q_mono hA hCP)
    have hPQ := Q_mono hA hP
    rw [show Q A Z ^ 4 = Q A Z * Q A Z * Q A Z * Q A Z by ring]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul hconst heQ (Nat.cast_nonneg _) hQ.le) hLC' hL (mul_nonneg hQ.le hQ.le))
      hPQ (Real.exp_pos _).le (mul_nonneg (mul_nonneg hQ.le hQ.le) hQ.le)
  have hspos : 0 < Real.sqrt ((⌈Q A (Z + 3)⌉₊ : ℝ) + 1) := by positivity
  calc
    _ ≤ K * (e : ℝ) * L * (4 / Real.sqrt ((⌈Q A (Z + 3)⌉₊ : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (rate_le _) (by positivity)
    _ ≤ precision A P := by
      unfold precision
      apply (le_div_iff₀ (Real.exp_pos _)).2
      change K * (e : ℝ) * L * (4 / Real.sqrt ((⌈Q A (Z + 3)⌉₊ : ℝ) + 1)) * Q A P ≤ 1
      rw [show K * (e : ℝ) * L * (4 / Real.sqrt ((⌈Q A (Z + 3)⌉₊ : ℝ) + 1)) * Q A P =
        (4 * K * (e : ℝ) * L * Q A P) / Real.sqrt ((⌈Q A (Z + 3)⌉₊ : ℝ) + 1) by ring]
      exact (div_le_one hspos).2 (hprod.trans hs)

private theorem logCoords_period_bound {N : NilpotentLieGroup.{u,v}} {k d e : ℕ}
    {X : FilteredNilmanifold N k} {T : Submodule ℝ N.Algebra}
    (B : AdaptedIntegralBasis X d) (b : Module.Basis (Fin e) ℝ T)
    {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ i j, |B.basis.repr (b i : N.Algebra) j| ≤ H)
    (r : Fin e → ℝ) :
    ‖ChartSpec.logCoords B.basis (N.exp (b.equivFun.symm r : T))‖ ≤ (e : ℝ) * H * ‖r‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  change ‖B.basis.repr (N.log (N.exp (b.equivFun.symm r : T))) j‖ ≤ _
  rw [(Bch.diffeomorphism N).1, Real.norm_eq_abs]
  let f := B.basis.coord j ∘ₗ T.subtype
  have heq : B.basis.repr (b.equivFun.symm r : T) j = ∑ i, r i * B.basis.repr (b i : N.Algebra) j := by
    have he := congrArg (fun x : T => f x) (b.sum_equivFun (b.equivFun.symm r))
    change f (∑ i, (b.equivFun (b.equivFun.symm r)) i • b i) = f (b.equivFun.symm r) at he
    rw [LinearEquiv.apply_symm_apply] at he
    simp only [map_sum, map_smul, smul_eq_mul] at he
    exact he.symm
  rw [heq]
  calc
    _ ≤ ∑ i, |r i * B.basis.repr (b i : N.Algebra) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin e, H * ‖r‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hb i j) (norm_le_pi_norm r i) (abs_nonneg _) hH
    _ = _ := by simp [mul_assoc]

private theorem frequencyBox_card (e n : ℕ) :
    (frequencyBox e n).card = (2 * n + 1) ^ e := by
  unfold frequencyBox
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

private theorem frequencyBox_entry_bound {e n : ℕ} {j : Frequency e}
    (hj : j ∈ frequencyBox e n) (i : Fin e) : |(j i : ℝ)| ≤ n := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hj i)
  exact abs_le.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

set_option maxHeartbeats 1400000 in
theorem expansion :
    expansionStatement.{u,v} := by
  classical
  intro s k C P
  obtain ⟨Dc, tc, hchart⟩ := Chart.coordinateChanges.{u,v} s k
  obtain ⟨Dp, hp⟩ := periodBasis s k C
  obtain ⟨Cf, hCf, hFejer⟩ := PositiveApproximation.approximation
  let Cb := max C Dp
  let Cm := Cb + 2
  let Cg := (Cm + 3) * (3 * tc + 1)
  let Cl := max Cm (max C Cg)
  obtain ⟨R, hcut⟩ := choose_cutoff (Cl + 2) P Cf hCf
  let Cr := max 1 R + 3
  let Cj := max Cr Cb
  let D := max (Cr + C) ((Cj + 3) * 4)
  refine ⟨D, ?_⟩
  intro A N d e X B T a F hA hs hT hB hF
  obtain ⟨b, hperiod, _, hba, hb⟩ := hp A N d e X B T a hA hs hT hB
  have he : (e : ℝ) ≤ A ^ C := by
    have hed : e ≤ d := by
      simpa only [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis B.basis,
        Fintype.card_fin] using Submodule.finrank_le T
    exact (show (e : ℝ) ≤ d by exact_mod_cast hed).trans hB.1
  let M := ⌈Q A Cm⌉₊
  have hM : 1 ≤ M := ceil_Q_pos Cm
  have hC_Cm : C ≤ Cm := (le_max_left C Dp).trans (Nat.le_add_right Cb 2)
  have hB' : ChartSpec.RationalBasis B.basis M := fun i j l =>
    height_mono (hB.2.1 i j l) ((Q_mono hA hC_Cm).trans (Nat.le_ceil _))
  let K₀ := (RationalOpsSpec.iteratedBudget d M tc : ℝ)
  have hK₀ : 0 ≤ K₀ := Nat.cast_nonneg _
  have hK₀Q : K₀ ≤ Q A Cg :=
    budget_le_Q Cm tc hA (hB.1.trans (InvSize.boundsMonotone A C Cm hA hC_Cm).1)
  let K₁ := (e : ℝ) * Q A Dp
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁, Q]; positivity
  have hK₁Q : K₁ ≤ Q A Cm := by
    calc
      K₁ ≤ Q A Cb ^ 2 := by
        rw [pow_two]
        exact mul_le_mul ((he.trans (power_le_Q hA C)).trans (Q_mono hA (le_max_left _ _)))
          (Q_mono hA (le_max_right _ _)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ ≤ _ := Q_pow_le hA Cb 2 2 (by decide)
  have hgeo (r : Fin e → ℝ) (hr : ‖r‖ ≤ 1) :
      ‖B.orderedChart (N.exp (b.equivFun.symm r : T))‖ ≤ K₀ * K₁ * ‖r‖ := by
    have hlog := logCoords_period_bound B b (Real.exp_pos _).le (fun i j => height_abs (hb i j)) r
    have hlog' : ‖ChartSpec.logCoords B.basis (N.exp (b.equivFun.symm r : T))‖ ≤ (M : ℝ) := by
      refine hlog.trans ((mul_le_mul_of_nonneg_left hr hK₁).trans ?_)
      rw [mul_one]
      exact hK₁Q.trans (Nat.le_ceil _)
    exact (chart_local_bound B hchart hs hM hB' _ hlog').trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog hK₀)
  let L : ℝ≥0 := ⟨Q A C * (K₀ * K₁), mul_nonneg (Real.exp_pos _).le (mul_nonneg hK₀ hK₁)⟩
  have hL : (L : ℝ) ≤ Q A (Cl + 2) := by
    have hL₁ := Q_mono hA (show C ≤ Cl from (le_max_left C Cg).trans (le_max_right _ _))
    have hL₂ := hK₀Q.trans (Q_mono hA (show Cg ≤ Cl from (le_max_right C Cg).trans (le_max_right _ _)))
    have hL₃ := hK₁Q.trans (Q_mono hA (show Cm ≤ Cl from le_max_left _ _))
    change Q A C * (K₀ * K₁) ≤ _
    rw [← mul_assoc]
    exact (mul_le_mul (mul_le_mul hL₁ hL₂ hK₀ (Real.exp_pos _).le) hL₃ hK₁
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans (Q_mul_three hA Cl)
  have hLips (x : X.Quotient) : LipschitzWith L (fun t : UnitTorus e => F (torusAction b t x)) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro t u
    rw [dist_eq_norm, dist_eq_norm]
    exact torusAction_orbit_bound b hs hT.1 hperiod B (mul_nonneg hK₀ hK₁) hgeo
      (Real.exp_pos _).le hF x t u
  let n := ⌈Q A R⌉₊
  let J := frequencyBox e n
  let m := J.card
  let f : Fin m ≃ ↥J := (Finset.equivFin J).symm
  let η : Fin m → T →ₗ[ℝ] ℝ := fun i => modeFrequency b (f i)
  let G : Fin m → X.Quotient → ℂ := fun i => component b F n (f i)
  have hn : (2 * (n : ℝ) + 1) ≤ Q A Cr := ceil_Q_count hA R
  have hm₀ : (m : ℝ) ≤ Q A (Cr + C) := by
    change ((J.card : ℕ) : ℝ) ≤ _
    rw [frequencyBox_card]
    push_cast
    refine (pow_le_pow_left₀ (by positivity) hn e).trans ?_
    simp only [Q, ← Real.exp_nat_mul, Real.exp_le_exp, power]
    calc
      (e : ℝ) * A ^ Cr ≤ A ^ C * A ^ Cr := mul_le_mul_of_nonneg_right he (by positivity)
      _ = A ^ (Cr + C) := by rw [← pow_add, add_comm C Cr]
  have hvert (i : Fin m) : HasVerticalFrequency X (η i) (G i) :=
    ⟨hT.1, modeFrequency_integral b hperiod _, component_equivariant b F hs hT.1 hperiod _ _⟩
  refine ⟨m, η, G, (hm₀.trans (Q_mono hA (le_max_left _ _))), ?_, ?_, ?_⟩
  · intro x
    let orbit : UnitTorus e → ℂ := fun t => F (torusAction b t x)
    have hint : Integrable orbit (haar 1 e) :=
      (hLips x).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpoly := PositiveApproximation.polynomial e n orbit hint (0 : UnitTorus e)
    simp only [mode_zero, mul_one] at hpoly
    have hsum : (∑ i, G i x) = mean e n orbit 0 := by
      rw [hpoly]
      change (∑ i : Fin m, component b F n (f i) x) = ∑ j ∈ J, component b F n j x
      exact (Equiv.sum_comp f (fun j : ↥J => component b F n j x)).trans
        (Finset.sum_coe_sort J (fun j => component b F n j x))
    have hApprox := hFejer e n orbit L (hLips x) 0
    have hz : orbit 0 = F x := by dsimp [orbit]; rw [torusAction_zero b hs hT.1 hperiod]
    rw [hsum, ← hz, norm_sub_rev]
    refine hApprox.trans (hcut A L e hA L.coe_nonneg hL ?_)
    exact he.trans (InvSize.boundsMonotone A C (Cl + 2) hA
      (((le_max_left C Cg).trans (le_max_right Cm (max C Cg))).trans (Nat.le_add_right Cl 2))).1
  · intro i
    refine ⟨hvert i, ?_, component_bounds b F B hF hs hT.1 (fun x => (hLips x).continuous) _ _⟩
    intro j
    change RationalEntryHeightAtMost (modeFrequency b (f i) (a j)) (Q A D)
    rw [modeFrequency_apply]
    have he' : (e : ℝ) ≤ A ^ Cj :=
      he.trans (InvSize.boundsMonotone A C Cj hA
        ((le_max_left C Dp).trans (le_max_right Cr Cb))).1
    refine height_mono (height_sum_mul hA he' (fun l => ?_) (fun l => ?_))
      (Q_mono hA (le_max_right _ _))
    · apply height_int _ (one_le_Q hA _)
      refine (frequencyBox_entry_bound (f i).property l).trans ?_
      exact (show (n : ℝ) ≤ 2 * (n : ℝ) + 1 by linarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]).trans
        (hn.trans (Q_mono hA (le_max_left _ _)))
    · exact height_mono (hba j l) (Q_mono hA ((le_max_right _ _).trans (le_max_right Cr Cb)))
  · intro U ξ hξ i
    have hg := component_preserves b F hs hT.1 hξ n (f i)
    exact ⟨hg, fun hne z w hzw => frequency_eq_on_intersection (hvert i) hg hne z w hzw⟩

private theorem weightedMean_norm_le {Y : Type v} {n : ℕ} {x : Fin n → Y}
    {w : Fin n → ℂ} {F : Y → ℂ} {W S : ℝ} (hW : 0 ≤ W) (hS : 0 ≤ S)
    (hw : ∀ i, ‖w i‖ ≤ W) (hF : ∀ i, ‖F (x i)‖ ≤ S) :
    ‖weightedMean x w F‖ ≤ W * S := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [weightedMean, mul_nonneg hW hS]
  unfold weightedMean
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hn)).2
  calc
    _ ≤ ∑ i, ‖w i * F (x i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, W * S := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hw i) (hF i) (norm_nonneg _) hW
    _ = _ := by simp [mul_comm]

private theorem weightedMean_sub {Y : Type v} {n : ℕ} (x : Fin n → Y)
    (w : Fin n → ℂ) (F G : Y → ℂ) :
    weightedMean x w (fun y => F y - G y) = weightedMean x w F - weightedMean x w G := by
  simp only [weightedMean, mul_sub, Finset.sum_sub_distrib, sub_div]

private theorem weightedMean_sum {Y : Type v} {m n : ℕ} (x : Fin n → Y) (w : Fin n → ℂ)
    (G : Fin m → Y → ℂ) :
    weightedMean x w (fun y => ∑ j, G j y) = ∑ j, weightedMean x w (G j) := by
  simp only [weightedMean, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]

set_option maxHeartbeats 900000 in
theorem retention :
    retentionStatement.{u,v} := by
  classical
  intro s k C P E
  let R := max P (max 2 E + 3)
  obtain ⟨D₀, hExp⟩ := expansion s k C R
  let J := max 2 (max E D₀)
  let D := J + 3
  refine ⟨D, ?_⟩
  intro A N d e X B T a F hA hs hT hB hF
  obtain ⟨m, η, G, hm, happ, hcomp, hpres⟩ := hExp A N d e X B T a F hA hs hT hB hF
  have hJD : D₀ ≤ D := (le_max_right E D₀).trans ((le_max_right 2 (max E D₀)).trans (Nat.le_add_right J 3))
  have hprec : precision A R ≤ precision A P := by
    unfold precision
    exact one_div_le_one_div_of_le (Real.exp_pos _) (Q_mono hA (le_max_left _ _))
  refine ⟨m, η, G, ⟨hm.trans (Q_mono hA hJD), fun x => (happ x).trans hprec,
    fun i => ⟨(hcomp i).1, fun j => height_mono ((hcomp i).2.1 j) (Q_mono hA hJD), (hcomp i).2.2⟩,
    hpres⟩, ?_⟩
  intro n x w hw hlarge
  by_contra! hsmall
  let μ := weightedMean x w F
  let M := fun i => weightedMean x w (G i)
  have hμ : precision A E ≤ ‖μ‖ := hlarge
  have hq (t : ℕ) : 0 < Q A t := Real.exp_pos _
  have hfour {Z : ℕ} (hZ : 2 ≤ Z) : 4 ≤ Q A Z := by
    refine le_trans ?_ (power_le_Q hA Z)
    calc
      (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      _ ≤ A ^ (2 : ℕ) := by gcongr
      _ ≤ power A Z := pow_le_pow_right₀ (by linarith) hZ
  have hscale_error : 4 * Q A E * Q A E ≤ Q A R := by
    let Z := max 2 E
    have heZ := Q_mono hA (show E ≤ Z from le_max_right _ _)
    calc
      _ ≤ Q A Z * Q A Z * Q A Z :=
        mul_le_mul (mul_le_mul (hfour (le_max_left _ _)) heZ (hq E).le (hq Z).le) heZ
          (hq E).le (mul_nonneg (hq Z).le (hq Z).le)
      _ ≤ Q A (Z + 2) := Q_mul_three hA Z
      _ ≤ Q A R := Q_mono hA ((Nat.add_le_add_left (by decide : 2 ≤ 3) Z).trans (le_max_right _ _))
  have hscale_modes : 4 * (m : ℝ) * Q A E ≤ Q A D := by
    have hm' := hm.trans (Q_mono hA (show D₀ ≤ J from (le_max_right _ _).trans (le_max_right _ _)))
    have he' := Q_mono hA (show E ≤ J from (le_max_left E D₀).trans (le_max_right _ _))
    calc
      _ ≤ Q A J * Q A J * Q A J :=
        mul_le_mul (mul_le_mul (hfour (le_max_left _ _)) hm' (Nat.cast_nonneg _) (hq J).le) he'
          (hq E).le (mul_nonneg (hq J).le (hq J).le)
      _ ≤ Q A (J + 2) := Q_mul_three hA J
      _ ≤ Q A D := Q_mono hA (Nat.add_le_add_left (by decide) J)
  have hden : 0 < 4 * Q A E := mul_pos (by norm_num) (hq E)
  have herr : ‖μ - ∑ i, M i‖ ≤ 1 / (4 * Q A E) := by
    change ‖weightedMean x w F - ∑ i, weightedMean x w (G i)‖ ≤ _
    rw [← weightedMean_sum, ← weightedMean_sub]
    refine (weightedMean_norm_le (hq E).le (one_div_nonneg.mpr (hq R).le) hw (fun i => happ (x i))).trans ?_
    rw [mul_one_div]
    apply (div_le_div_iff₀ (hq R) hden).2
    linarith
  have hmodes : ‖∑ i, M i‖ ≤ 1 / (4 * Q A E) := by
    have hsmall' (i : Fin m) : ‖M i‖ ≤ precision A D := (lt_of_not_ge (hsmall i)).le
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hsmall' i).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, precision, mul_one_div]
    apply (div_le_div_iff₀ (hq D) hden).2
    linarith
  have htriangle : ‖μ‖ ≤ ‖μ - ∑ i, M i‖ + ‖∑ i, M i‖ := by
    simpa only [sub_add_cancel] using norm_add_le (μ - ∑ i, M i) (∑ i, M i)
  have hquarter : 0 < 1 / (4 * Q A E) := one_div_pos.mpr hden
  have heq : 1 / (4 * Q A E) = precision A E / 4 := by unfold precision; ring
  rw [heq] at hquarter herr hmodes
  linarith

section CosetMaps

variable {N P : NilpotentLieGroup.{u,v}} {k l : ℕ}
  {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}

/-- The map on right cosets induced by a homomorphism and translations on either side.
For restriction with a right translation the source lattice is checked after conjugation. -/
def cosetMap (f : P.G →* N.G) (a r : N.G)
    (hf : ∀ γ ∈ Y.lattice, r⁻¹ * f γ * r ∈ X.lattice) : Y.Quotient → X.Quotient :=
  Quotient.lift (fun y => QuotientGroup.mk (a * f y * r)) (by
    intro y z h
    have h' : y⁻¹ * z ∈ Y.lattice :=
      QuotientGroup.eq.mp (Quotient.sound h : (QuotientGroup.mk y : Y.Quotient) = QuotientGroup.mk z)
    apply QuotientGroup.eq.mpr
    convert hf _ h' using 1
    rw [map_mul, map_inv]
    group)

theorem cosetMap_smul (f : P.G →* N.G) (a r : N.G)
    (hf : ∀ γ ∈ Y.lattice, r⁻¹ * f γ * r ∈ X.lattice)
    (g : P.G) (ha : Commute a (f g)) (y : Y.Quotient) :
    cosetMap (Y := Y) (X := X) f a r hf (g • y) = f g • cosetMap f a r hf y := by
  induction y using QuotientGroup.induction_on with
  | H y =>
    change (QuotientGroup.mk (a * f (g * y) * r) : X.Quotient) =
      QuotientGroup.mk (f g * (a * f y * r))
    congr 1
    rw [map_mul, ← mul_assoc a, ha.eq]
    simp [mul_assoc]

theorem cosetMap_surjective (f : P.G →* N.G) (a r : N.G)
    (hf : ∀ γ ∈ Y.lattice, r⁻¹ * f γ * r ∈ X.lattice) (hsurj : Surjective f) :
    Surjective (cosetMap (Y := Y) (X := X) f a r hf) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨y, hy⟩ := hsurj (a⁻¹ * x * r⁻¹)
    refine ⟨QuotientGroup.mk y, ?_⟩
    change (QuotientGroup.mk (a * f y * r) : X.Quotient) = QuotientGroup.mk x
    rw [hy]
    congr 1
    group

theorem equivariantLift_restriction {s : ℕ} {T : Submodule ℝ N.Algebra}
    {U : Submodule ℝ P.Algebra} (J : U →ₗ[ℝ] T) (F : X.Quotient → ℂ)
    (f : P.G →* N.G) (a r : N.G)
    (hf : ∀ γ ∈ Y.lattice, r⁻¹ * f γ * r ∈ X.lattice)
    (hs : N.lowerCentral (s + 1) = ⊥)
    (hT : ∀ (Z : T) (W : N.Algebra), ⁅(Z : N.Algebra), W⁆ = 0)
    (hJ : ∀ z : U, f (P.exp (z : P.Algebra)) = N.exp (J z : N.Algebra)) :
    EquivariantLift (Y := Y) J F (F ∘ cosetMap f a r hf) := by
  intro z y
  refine ⟨cosetMap f a r hf y, rfl, ?_⟩
  have hcomm : Commute a (f (P.exp (z : P.Algebra))) := by
    rw [hJ]
    exact (central_exp N hs (hT (J z)) a).symm
  change F (cosetMap f a r hf (P.exp (z : P.Algebra) • y)) = _
  rw [cosetMap_smul f a r hf _ hcomm, hJ]

theorem equivariantLift_descent {T : Submodule ℝ N.Algebra}
    {U : Submodule ℝ P.Algebra} (J : U →ₗ[ℝ] T) (G : Y.Quotient → ℂ)
    (f : N.G →* P.G) (hsurj : Surjective f)
    (hf : ∀ γ ∈ X.lattice, (1 : P.G)⁻¹ * f γ * 1 ∈ Y.lattice)
    (hJ : ∀ z : U, f (N.exp (J z : N.Algebra)) = P.exp (z : P.Algebra)) :
    EquivariantLift (X := X) J (G ∘ cosetMap f 1 1 hf) G := by
  intro z y
  obtain ⟨x, hx⟩ := cosetMap_surjective f 1 1 hf hsurj y
  refine ⟨x, (congrArg G hx).symm, ?_⟩
  change G (P.exp (z : P.Algebra) • y) = G (cosetMap f 1 1 hf (N.exp (J z : N.Algebra) • x))
  rw [cosetMap_smul f 1 1 hf _ (Commute.one_left _), hJ, hx]

end CosetMaps

end

end LocalUniformity.InvVertical
