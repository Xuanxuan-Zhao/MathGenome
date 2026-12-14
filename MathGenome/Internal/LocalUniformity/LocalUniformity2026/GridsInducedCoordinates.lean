import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsInducedCoordinates
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.BchPolynomial
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.DiscreteSubset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace LocalUniformity.GridsInducedCoordinates

open GridsSpec GridsInducedCoordinatesSpec
open scoped BigOperators Manifold ContDiff Matrix

universe u v

private theorem fromCoords_eq_equivFun_symm {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (x : Fin d → ℝ) :
    ChartSpec.fromCoords b x = b.equivFun.symm x := by
  simp [ChartSpec.fromCoords]

private theorem coordinateGrids_iff {N : NilpotentLieGroup.{u,v}} {d inner outer : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (Γ : Subgroup N.G)
    (hexp : Function.Bijective N.exp) :
    HasLogarithmicGrids b Γ outer inner ↔
      0 < inner ∧ 0 < outer ∧ Grid d inner ⊆ expCoords b ⁻¹' (Γ : Set N.G) ∧
        expCoords b ⁻¹' (Γ : Set N.G) ⊆ DenominatorGrid d outer := by
  have hlog : Function.LeftInverse N.log N.exp := Function.leftInverse_invFun hexp.1
  have hexplog : Function.RightInverse N.log N.exp := Function.rightInverse_invFun hexp.2
  have hcoord (x : Fin d → ℝ) : ChartSpec.logCoords b (expCoords b x) = x := by
    change b.equivFun (N.log (N.exp (b.equivFun.symm x))) = x
    rw [hlog, b.equivFun.apply_symm_apply]
  constructor
  · rintro ⟨ho, hi, hinner, houter⟩
    refine ⟨hi, ho, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      change expCoords b _ ∈ Γ
      simpa only [expCoords, fromCoords_eq_equivFun_symm] using hinner z
    · intro x hx
      obtain ⟨z, hz⟩ := houter (expCoords b x) hx
      rw [hcoord] at hz
      have hq : (outer : ℝ) ≠ 0 := by positivity
      intro i
      exact ⟨z i, by rw [hz i, mul_comm, div_mul_cancel₀ _ hq]⟩
  · rintro ⟨hi, ho, hinner, houter⟩
    refine ⟨ho, hi, ?_, ?_⟩
    · intro z
      rw [fromCoords_eq_equivFun_symm]
      exact hinner ⟨z, rfl⟩
    · intro g hg
      have he : expCoords b (ChartSpec.logCoords b g) = g := by
        change N.exp (b.equivFun.symm (b.equivFun (N.log g))) = g
        rw [b.equivFun.symm_apply_apply, hexplog]
      have hz := houter (show ChartSpec.logCoords b g ∈ expCoords b ⁻¹' (Γ : Set N.G) from
        show expCoords b (ChartSpec.logCoords b g) ∈ Γ from he.symm ▸ hg)
      choose z hz using hz
      have hq : (outer : ℝ) ≠ 0 := by positivity
      exact ⟨z, fun i => (eq_div_iff hq).mpr (by rw [mul_comm]; exact hz i)⟩

theorem inputHeight_le_budget {d M C : ℕ} (hM : 1 ≤ M) : M ≤ budget d M C := by
  have hbase : 0 < (d + 2) * M := by positivity
  have hexp : 1 ≤ (d + 2) ^ (3 * C) := Nat.one_le_pow _ _ (by omega)
  exact (Nat.le_mul_of_pos_left M (by omega : 0 < d + 2)).trans (by
    change (d + 2) * M ≤ ((d + 2) * M) ^ ((d + 2) ^ (3 * C))
    simpa using Nat.pow_le_pow_right hbase hexp)

theorem budgetBounds : budgetStatement := by
  have bound (d M C : ℕ) (hM : 1 ≤ M) :
      (budget d M C : ℝ) ≤
        Real.exp ((1 + (d : ℝ) + Real.log (2 * (M : ℝ))) ^ (6 * C + 4 : ℕ)) := by
    let T := 1 + (d : ℝ) + Real.log (2 * (M : ℝ))
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hl : (1 / 2 : ℝ) ≤ Real.log (2 * (M : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
      rw [Real.log_inv] at h
      exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) (by linarith))
    have hT : 1 ≤ T := by dsimp [T]; linarith
    have hd : (d : ℝ) + 2 ≤ T ^ 2 := by
      have hd0 : (0 : ℝ) ≤ d := by positivity
      dsimp [T]
      nlinarith [sq_nonneg ((d : ℝ) + Real.log (2 * (M : ℝ)))]
    refine (RationalOps.exponentialBudget d M ((d + 2) ^ (3 * C)) hM).trans
      (Real.exp_le_exp.mpr ?_)
    push_cast
    rw [add_comm (d : ℝ) 1]
    change ((d : ℝ) + 2) ^ (3 * C) * T ≤ T ^ (6 * C + 4)
    calc
      _ ≤ (T ^ 2) ^ (3 * C) * T := by gcongr
      _ = T ^ (6 * C + 1) := by rw [← pow_mul, ← pow_succ]; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ hT (by omega)
  refine ⟨bound, ?_, ?_⟩
  · intro d C
    refine ⟨(d + 2) * ((d + 2) ^ (3 * C)), ?_⟩
    intro M hM
    change ((d + 2) * M) ^ ((d + 2) ^ (3 * C)) ≤ _
    rw [pow_mul (2 * M)]
    apply Nat.pow_le_pow_left
    have hb : 2 ≤ 2 * M := by omega
    have h : d + 2 ≤ (2 * M) ^ (d + 1) := by
      induction d with
      | zero => simpa using hb
      | succ d ih =>
        rw [show d + 1 + 1 = (d + 1) + 1 by omega, pow_succ]
        have hh := Nat.mul_le_mul ih hb
        omega
    calc
      (d + 2) * M ≤ (2 * M) ^ (d + 1) * (2 * M) := by
        exact Nat.mul_le_mul h (by omega)
      _ = (2 * M) ^ (d + 2) := by simp only [pow_succ]
  · intro C a b
    refine ⟨(max a b + 2) * (6 * C + 4), ?_⟩
    intro t d M ht hM hd hMexp
    refine (bound d M C hM).trans (Real.exp_le_exp.mpr ?_)
    rw [pow_mul]
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hlogM := Real.log_le_log (show (0 : ℝ) < M by linarith) hMexp
    rw [Real.log_exp] at hlogM
    have hlog2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hlog : 0 ≤ Real.log (2 * (M : ℝ)) :=
      Real.log_nonneg (by linarith)
    apply pow_le_pow_left₀ (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity)]
    have ha' := pow_le_pow_right₀ (show 1 ≤ t by linarith) (le_max_left a b)
    have hb' := pow_le_pow_right₀ (show 1 ≤ t by linarith) (le_max_right a b)
    have h1 : 1 ≤ t ^ max a b := one_le_pow₀ (by linarith)
    rw [pow_add]
    have h4 : 4 ≤ t ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ t ^ max a b by positivity)]

private theorem respectsFiltration {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d) :
    ChartSpec.RespectsFiltration B.basis X.toFilteredLieGroup := by
  intro i
  obtain ⟨j, _, hj⟩ := B.adapted_tail i
  exact ⟨{l | j ≤ (l : ℕ)}, hj⟩

private theorem eval_integer_denominator {d q : ℕ} (hq : 0 < q)
    (p : MvPolynomial (Fin d) ℚ)
    (hc : ∀ a, ∃ z : ℤ, p.coeff a = (z : ℚ) / q) (z : Fin d → ℤ) :
    ∃ n : ℤ, (q : ℝ) * ChartSpec.eval p (fun i => (z i : ℝ)) = (n : ℝ) := by
  classical
  choose c hc using hc
  refine ⟨∑ a ∈ p.support, c a * ∏ i ∈ a.support, z i ^ a i, ?_⟩
  unfold ChartSpec.eval
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro a ha
  rw [hc a]
  change (q : ℝ) * ((((c a : ℚ) / q : ℚ) : ℝ) * _) = _
  push_cast
  field_simp

private theorem eval_on_grid {d q : ℕ} (hq : 0 < q) (p : MvPolynomial (Fin d) ℚ)
    (hc : ∀ a, ∃ z : ℤ, p.coeff a = (z : ℚ) / q)
    (hzero : ChartSpec.eval p 0 = 0) (z : Fin d → ℤ) :
    ∃ n : ℤ, ChartSpec.eval p (fun i => (q : ℝ) * (z i : ℝ)) = (n : ℝ) := by
  classical
  have h0 : p.coeff 0 = 0 := by
    unfold ChartSpec.eval at hzero
    rw [MvPolynomial.eval₂_zero_apply] at hzero
    change ((p.coeff 0 : ℚ) : ℝ) = 0 at hzero
    exact_mod_cast hzero
  unfold ChartSpec.eval
  rw [MvPolynomial.eval₂_eq]
  have hterms : ∀ a ∈ p.support, ∃ n : ℤ,
      (p.coeff a : ℝ) * (∏ i ∈ a.support, ((q : ℝ) * (z i : ℝ)) ^ a i) = (n : ℝ) := by
    intro a ha
    have hane : a ≠ 0 := by
      rintro rfl
      exact (MvPolynomial.mem_support_iff.mp ha) h0
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hane
    obtain ⟨n, hn⟩ := hc a
    have hpos : a i ≠ 0 := Finsupp.mem_support_iff.mp hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    refine ⟨n * ((q : ℤ) * z i) ^ m * z i *
      ∏ j ∈ a.support.erase i, ((q : ℤ) * z j) ^ a j, ?_⟩
    rw [← Finset.mul_prod_erase _ _ hi, hm, pow_succ, hn]
    push_cast
    field_simp
  choose n hn using fun a : p.support => hterms a a.property
  refine ⟨∑ a ∈ p.support.attach, n a, ?_⟩
  rw [← Finset.sum_attach p.support]
  push_cast
  exact Finset.sum_congr rfl (fun a _ => hn a)

private theorem exp_neg (N : NilpotentLieGroup.{u,v}) (x : N.Algebra) :
    N.exp (-x) = (N.exp x)⁻¹ := by
  have h := (ExpDerivative.oneParameter N x).2 (-1) 1
  have h1 : N.exp 0 = 1 := (ExpDerivative.exponential N).1.1
  norm_num [h1] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem ambientGridsFromChart.{a,b} : ambientGridsStatement.{a,b} := by
  intro s k
  obtain ⟨D, C, hchart⟩ := Chart.coordinateChanges.{a,b} s k
  refine ⟨C, ?_⟩
  intro N d M X B hs hM hB
  let E := orderedExponential (fun j => B.basis j)
  let toLog := fun x => ChartSpec.logCoords B.basis (E x)
  obtain ⟨toOrdered, hleft, hright, hlog, hord, _, hord0⟩ :=
    hchart N d M X.toFilteredLieGroup B.basis hs hM hB (respectsFiltration B)
  change Function.LeftInverse toOrdered toLog at hleft
  change Function.RightInverse toOrdered toLog at hright
  have hlogInj : Function.Injective (ChartSpec.logCoords B.basis) := by
    intro g h heq
    obtain ⟨x, rfl⟩ := B.bijective.2 g
    obtain ⟨y, rfl⟩ := B.bijective.2 h
    exact congrArg E (hleft.injective heq)
  have hexp : Function.Bijective N.exp :=
    ⟨(Bch.diffeomorphism N).1.injective, (Bch.diffeomorphism N).2.1.surjective⟩
  have hLogExp : Function.LeftInverse N.log N.exp := Function.leftInverse_invFun hexp.1
  have hInv (x : Fin d → ℝ) : ChartSpec.logCoords B.basis (expCoords B.basis x) = x := by
    change B.basis.equivFun (N.log (N.exp (B.basis.equivFun.symm x))) = x
    rw [hLogExp, B.basis.equivFun.apply_symm_apply]
  obtain ⟨p, _, _, ⟨q₀, hq₀, hq₀B, hc₀⟩, hp, _⟩ := hlog
  obtain ⟨p', _, _, ⟨q₁, hq₁, hq₁B, hc₁⟩, hp', _⟩ := hord
  have houter : ∀ g ∈ X.lattice, ChartSpec.logCoords B.basis g ∈ DenominatorGrid d q₀ := by
    intro g hg
    change g ∈ (X.lattice : Set N.G) at hg
    rw [← B.integral] at hg
    obtain ⟨z, rfl⟩ := hg
    intro i
    change ∃ m : ℤ, (q₀ : ℝ) * toLog (fun j => (z j : ℝ)) i = (m : ℝ)
    change ∀ x i, toLog x i = ChartSpec.eval (p i) x at hp
    rw [hp]
    exact eval_integer_denominator hq₀ (p i) (hc₀ i) z
  refine ⟨q₁, q₀, hq₁B, hq₀B, (coordinateGrids_iff _ _ hexp).mpr
    ⟨hq₁, hq₀, ?_, ?_⟩, houter⟩
  · rintro _ ⟨z, rfl⟩
    let x : Fin d → ℝ := fun i => (q₁ : ℝ) * (z i : ℝ)
    have hcoord : ∀ i, ∃ n : ℤ, toOrdered x i = (n : ℝ) := by
      intro i
      rw [hp']
      apply eval_on_grid hq₁ (p' i) (hc₁ i)
      rw [← hp', hord0]
      rfl
    choose n hn using hcoord
    have heq : expCoords B.basis x = E (fun i => (n i : ℝ)) := by
      apply hlogInj
      rw [hInv]
      change x = toLog (fun i => (n i : ℝ))
      rw [← funext hn, hright]
    change expCoords B.basis x ∈ X.lattice
    rw [heq]
    change E (fun i => (n i : ℝ)) ∈ (X.lattice : Set N.G)
    rw [← B.integral]
    exact ⟨n, rfl⟩
  · intro x hx
    have h := houter (expCoords B.basis x) hx
    rwa [hInv] at h

/-- A common denominator for the entries of a rational linear map. -/
private theorem linearMap_commonDenominator {d e M : ℕ}
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (hM : 1 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) M) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ^ (e * d) ∧
      ∃ z : Fin e → Fin d → ℤ,
        ∀ x i, (q : ℝ) * L x i = ∑ j, (z i j : ℝ) * x j := by
  classical
  choose a ha hb using hL
  let f : Fin e × Fin d → ℚ := fun ij => a ij.1 ij.2
  have hden (ij : Fin e × Fin d) : (f ij).den ≤ M := by
    apply (le_max_right (f ij).num.natAbs (f ij).den).trans
    exact_mod_cast hb ij.1 ij.2
  obtain ⟨q, hqB, hq, hqf⟩ := RationalOps.commonDenominator f M hM hden
  choose w hw using hqf
  simp only [Fintype.card_prod, Fintype.card_fin] at hqB
  refine ⟨q, hq, hqB, fun i j => w (i, j), ?_⟩
  intro x i
  have hx : (∑ j, x j • (Pi.single j (1 : ℝ))) = x := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [← hx]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := hw (i, j)
  change a i j = _ at h
  rw [← ha i j, h]
  push_cast
  field_simp

/-- An integral matrix numerator carries the scaled input grid into the input
spacing grid after its denominator cancels. -/
theorem map_innerGrid {d e q m : ℕ} (hq : 0 < q)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (z : Fin e → Fin d → ℤ)
    (hL : ∀ x i, (q : ℝ) * L x i = ∑ j, (z i j : ℝ) * x j) :
    Grid d (q * m) ⊆ L ⁻¹' Grid e m := by
  rintro _ ⟨y, rfl⟩
  refine ⟨fun i => ∑ j, z i j * y j, ?_⟩
  funext i
  have h := hL (fun j => ((q * m : ℕ) : ℝ) * (y j : ℝ)) i
  have hq' : (q : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hq'
  rw [h]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A rational linear map multiplies the denominator of an outer grid
by a common denominator of its entries. -/
theorem map_outerGrid {d e q m : ℕ}
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (z : Fin e → Fin d → ℤ)
    (hL : ∀ x i, (q : ℝ) * L x i = ∑ j, (z i j : ℝ) * x j) :
    DenominatorGrid d m ⊆ L ⁻¹' DenominatorGrid e (q * m) := by
  classical
  intro x hx i
  choose y hy using (show ∀ j, ∃ n : ℤ, (m : ℝ) * x j = (n : ℝ) from hx)
  refine ⟨∑ j, z i j * y j, ?_⟩
  push_cast
  rw [mul_comm (q : ℝ), mul_assoc, hL, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hy]
  ring

/-- A rational coordinate injection has a left inverse with controlled entry
heights, including for zero-dimensional source. -/
theorem bounded_coordinate_leftInverse {d e M : ℕ}
    (L : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L) (hM : 1 ≤ M)
    (h : ∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) M) :
    ∃ J : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ), Function.LeftInverse J L ∧
      ∀ i j, RationalEntryHeightAtMost (J (Pi.single j 1) i) (RationalOpsSpec.inverseBound e M : ℕ) := by
  classical
  choose a ha hb using h
  let A : Matrix (Fin d) (Fin e) ℚ := a
  obtain ⟨S, hS, hASA, _⟩ := RationalOps.section A M hM (fun i j => by exact_mod_cast hb i j)
  let B := A.map (Rat.castHom ℝ)
  let T := S.map (Rat.castHom ℝ)
  have hB (x : Fin e → ℝ) : B *ᵥ x = L x := by
    have hx : (∑ j, x j • (Pi.single j (1 : ℝ))) = x := by
      ext j
      simp [Pi.single_apply]
    conv_rhs => rw [← hx]
    ext i
    simp only [Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    change (a i j : ℝ) * x j = x j * L (Pi.single j 1) i
    rw [ha, mul_comm]
  have hBTB : B * T * B = B := by
    have hh := congrArg (fun A : Matrix (Fin d) (Fin e) ℚ => A.map (Rat.castHom ℝ)) hASA
    rw [Matrix.map_mul, Matrix.map_mul] at hh
    exact hh
  refine ⟨T.mulVecLin, ?_, ?_⟩
  · intro x
    apply hL
    rw [← hB, ← hB x]
    change B *ᵥ (T *ᵥ (B *ᵥ x)) = B *ᵥ x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBTB]
  · intro i j
    refine ⟨S i j, ?_, ?_⟩
    · change (S i j : ℝ) = (T *ᵥ Pi.single j 1) i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, T]
    · change (RationalOpsSpec.height (S i j) : ℝ) ≤ (RationalOpsSpec.inverseBound e M : ℕ)
      exact_mod_cast (show RationalOpsSpec.height (S i j) ≤ RationalOpsSpec.inverseBound e M by
        simpa using hS i j)

/-- Rational quotient matrices retain their kernel and section after casting
to the reals. Column lifts of the complementary projection give the
reverse kernel inclusion over the reals. -/
theorem rational_quotient_matrices {d e M : ℕ} (A : Matrix (Fin d) (Fin e) ℚ)
    (hM : 1 ≤ M) (hA : RationalOpsSpec.MatrixBounded M A) :
    ∃ (r : ℕ) (Q : Matrix (Fin r) (Fin d) ℚ) (J : Matrix (Fin d) (Fin r) ℚ),
      r ≤ d ∧
      Function.RightInverse (J.map (Rat.castHom ℝ)).mulVecLin
        (Q.map (Rat.castHom ℝ)).mulVecLin ∧
      LinearMap.ker (Q.map (Rat.castHom ℝ)).mulVecLin =
        LinearMap.range (A.map (Rat.castHom ℝ)).mulVecLin ∧
      let P := RationalOpsSpec.projectionBound e M (RationalOpsSpec.inverseBound e M)
      RationalOpsSpec.MatrixBounded (RationalOpsSpec.sumBound d
        (P * RationalOpsSpec.inverseBound r P)) Q ∧ RationalOpsSpec.MatrixBounded P J := by
  classical
  obtain ⟨r, Q, J, hr, hQJ, hker, hQ, hJ⟩ := RationalOps.quotient A M hM hA
  have hQA : Q * A = 0 := by
    ext i j
    have hz : A *ᵥ Pi.single j (1 : ℚ) ∈ LinearMap.ker Q.mulVecLin :=
      hker ▸ ⟨Pi.single j 1, rfl⟩
    have hi := congrFun (LinearMap.mem_ker.mp hz) i
    change (Q *ᵥ (A *ᵥ Pi.single j (1 : ℚ))) i = 0 at hi
    rw [Matrix.mulVec_mulVec] at hi
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  let K : Matrix (Fin d) (Fin d) ℚ := 1 - J * Q
  have hQK : Q * K = 0 := by
    dsimp [K]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQJ, Matrix.one_mul, sub_self]
  have hKcol (j : Fin d) : ∃ x : Fin e → ℚ, A *ᵥ x = K.col j := by
    have hx : K.col j ∈ LinearMap.ker Q.mulVecLin := by
      apply LinearMap.mem_ker.mpr
      funext i
      exact congrFun (congrFun hQK i) j
    rw [hker] at hx
    exact hx
  choose W hW using hKcol
  let R : Matrix (Fin e) (Fin d) ℚ := fun i j => W j i
  have hAR : A * R = K := by
    ext i j
    exact congrFun (hW j) i
  let Q' := Q.map (Rat.castHom ℝ)
  let J' := J.map (Rat.castHom ℝ)
  let A' := A.map (Rat.castHom ℝ)
  let R' := R.map (Rat.castHom ℝ)
  have hQJ' : Q' * J' = 1 := by
    have h := congrArg (fun B : Matrix (Fin r) (Fin r) ℚ => B.map (Rat.castHom ℝ)) hQJ
    rw [Matrix.map_mul] at h
    exact h.trans (by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  have hQA' : Q' * A' = 0 := by
    have h := congrArg (fun B : Matrix (Fin r) (Fin e) ℚ => B.map (Rat.castHom ℝ)) hQA
    rw [Matrix.map_mul] at h
    exact h.trans (by ext i j; simp)
  have hAR' : A' * R' = 1 - J' * Q' := by
    have h := congrArg (fun B : Matrix (Fin d) (Fin d) ℚ => B.map (Rat.castHom ℝ)) hAR
    rw [Matrix.map_mul] at h
    refine h.trans ?_
    change (1 - J * Q).map (Rat.castHom ℝ) = _
    rw [Matrix.map_sub, Matrix.map_mul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    intro a b
    exact map_sub (Rat.castHom ℝ) a b
  refine ⟨r, Q, J, by simpa using hr, ?_, ?_, ?_⟩
  · intro x
    change Q' *ᵥ (J' *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hQJ', Matrix.one_mulVec]
  · ext x
    constructor
    · intro hx
      have hz : Q' *ᵥ x = 0 := LinearMap.mem_ker.mp hx
      refine ⟨R' *ᵥ x, ?_⟩
      change A' *ᵥ (R' *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, hAR', Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero, sub_zero]
    · rintro ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      change Q' *ᵥ (A' *ᵥ y) = 0
      rw [Matrix.mulVec_mulVec, hQA', Matrix.zero_mulVec]
  · simpa only [Fintype.card_fin] using And.intro hQ hJ

/-- Both inclusions for a restriction follow from the inclusion matrix
and a rational left inverse. -/
theorem restrict_coordinateGrids {d e M inner outer : ℕ}
    (L : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (J : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ))
    (hJL : Function.LeftInverse J L) (hM : 1 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) M)
    (hJ : ∀ i j, RationalEntryHeightAtMost (J (Pi.single j 1) i) M)
    (A : Set (Fin d → ℝ)) (hi : 0 < inner) (ho : 0 < outer)
    (hinner : Grid d inner ⊆ A) (houter : A ⊆ DenominatorGrid d outer) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q ≤ M ^ (d * e) * inner ∧ r ≤ M ^ (d * e) * outer ∧
      Grid e q ⊆ L ⁻¹' A ∧ L ⁻¹' A ⊆ DenominatorGrid e r := by
  obtain ⟨a, ha, haB, z, hz⟩ := linearMap_commonDenominator L hM hL
  obtain ⟨c, hc, hcB, w, hw⟩ := linearMap_commonDenominator J hM hJ
  rw [mul_comm e d] at hcB
  refine ⟨a * inner, c * outer, Nat.mul_pos ha hi, Nat.mul_pos hc ho,
    Nat.mul_le_mul_right _ haB, Nat.mul_le_mul_right _ hcB, ?_, ?_⟩
  · intro x hx
    exact hinner (map_innerGrid ha L z hz hx)
  · intro x hx
    have h : J (L x) ∈ DenominatorGrid e (c * outer) :=
      map_outerGrid J w hw (houter hx)
    rwa [hJL] at h

/-- Both inclusions for a projected set use the projection matrix and a
rational right inverse. -/
theorem project_coordinateGrids {d e M inner outer : ℕ}
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (J : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hJL : Function.RightInverse J L) (hM : 1 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) M)
    (hJ : ∀ i j, RationalEntryHeightAtMost (J (Pi.single j 1) i) M)
    (A : Set (Fin d → ℝ)) (hi : 0 < inner) (ho : 0 < outer)
    (hinner : Grid d inner ⊆ A) (houter : A ⊆ DenominatorGrid d outer) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q ≤ M ^ (d * e) * inner ∧ r ≤ M ^ (d * e) * outer ∧
      Grid e q ⊆ L '' A ∧ L '' A ⊆ DenominatorGrid e r := by
  obtain ⟨a, ha, haB, z, hz⟩ := linearMap_commonDenominator L hM hL
  obtain ⟨c, hc, hcB, w, hw⟩ := linearMap_commonDenominator J hM hJ
  rw [mul_comm e d] at haB
  refine ⟨c * inner, a * outer, Nat.mul_pos hc hi, Nat.mul_pos ha ho,
    Nat.mul_le_mul_right _ hcB, Nat.mul_le_mul_right _ haB, ?_, ?_⟩
  · intro x hx
    exact ⟨J x, hinner (map_innerGrid hc J w hw hx), hJL x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact map_outerGrid L z hz (houter hx)

/-- Discreteness follows from the outer grid and a continuous injective chart. -/
theorem discrete_of_outerGrid {G : Type v} [TopologicalSpace G] {d q : ℕ}
    (hq : 0 < q) (coords : G → Fin d → ℝ) (hc : Continuous coords)
    (hi : Function.Injective coords) (A : Set G)
    (hA : ∀ g ∈ A, coords g ∈ DenominatorGrid d q) :
    DiscreteTopology A := by
  have he : Topology.IsEmbedding (fun z : Fin d → ℤ => fun i => (z i : ℝ)) :=
    Topology.IsEmbedding.piMap (fun _ => Int.isClosedEmbedding_coe_real.isEmbedding)
  have hd := he.isInducing.isDiscrete_range
  let f := fun g => fun i => (q : ℝ) * coords g i
  have hf : Continuous f := continuous_pi fun i =>
    continuous_const.mul ((continuous_apply i).comp hc)
  have hfi : Function.Injective f := by
    intro g h hgh
    apply hi
    funext i
    exact mul_left_cancel₀ (by positivity : (q : ℝ) ≠ 0) (congrFun hgh i)
  have hsub : A ⊆ f ⁻¹' Set.range (fun z : Fin d → ℤ => fun i => (z i : ℝ)) := by
    intro g hg
    choose z hz using (show ∀ i, ∃ z : ℤ, (q : ℝ) * coords g i = (z : ℝ) from hA g hg)
    exact ⟨z, (funext hz).symm⟩
  exact isDiscrete_iff_discreteTopology.mp ((hd.preimage hf.continuousOn hfi).mono hsub)

/-- A quotient map sends a compact coset space onto a compact coset
space whenever the target subgroup contains the image of the source subgroup. -/
theorem compact_quotient_of_surjective {G : Type u} {P : Type v} [Group G] [Group P]
    [TopologicalSpace G] [TopologicalSpace P] (f : G →* P) (hf : Continuous f)
    (hs : Function.Surjective f) (Γ : Subgroup G) (Λ : Subgroup P)
    (hΓ : CompactSpace (G ⧸ Γ)) (hΛ : Γ ≤ Λ.comap f) :
    CompactSpace (P ⧸ Λ) := by
  let g : G ⧸ Γ → P ⧸ Λ := Quotient.map' f fun x y h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    have hh := hΛ h
    change f (x⁻¹ * y) ∈ Λ at hh
    simpa only [map_mul, map_inv] using hh
  have hgc : Continuous g := (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp hf)
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := hs p
    exact ⟨QuotientGroup.mk x, rfl⟩
  exact isCompact_univ_iff.mp <| by
    rw [← Set.range_eq_univ.mpr hgs, ← Set.image_univ]
    exact isCompact_univ.image hgc

/-- This applies to each projected filtration layer, even when its
intersection with the projected lattice is larger than the projection
of the original intersection. -/
theorem compact_projectedLayer {G : Type u} {P : Type v} [Group G] [Group P]
    [TopologicalSpace G] [TopologicalSpace P] (f : G →* P) (hf : Continuous f)
    (Γ H : Subgroup G) (h : IsLattice (Γ.subgroupOf H)) :
    CompactSpace ((H.map f) ⧸ (Γ.map f).subgroupOf (H.map f)) := by
  let fH : H →* H.map f :=
    (f.comp H.subtype).codRestrict _ (fun x => ⟨x, x.property, rfl⟩)
  exact compact_quotient_of_surjective fH
    (hf.comp continuous_subtype_val |>.subtype_mk _)
    (fun y => by obtain ⟨x, hx, hxy⟩ := y.property; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
    (Γ.subgroupOf H) ((Γ.map f).subgroupOf (H.map f)) h.2
    (fun x hx => ⟨x, hx, rfl⟩)

section Tail

open LieAlgebrasAndRepresentations.NilpotentBCH
open scoped LocalUniformity.BchPolynomialSpec

private theorem tail_le {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) {j l : ℕ} (h : j ≤ l) :
    basisTail (fun i => b i) l ≤ basisTail (fun i => b i) j := by
  apply Submodule.span_mono
  exact Set.image_mono (fun i (hi : l ≤ (i : ℕ)) => h.trans hi)

/-- Right multiplication by an exponential in tail j shifts that tail's
first coordinate additively, with all BCH corrections in tail j+1. -/
theorem bch_tail_correction {N : NilpotentLieGroup.{u,v}} {d k s : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (j : ℕ) (x y : N.Algebra) (hy : y ∈ basisTail (fun i => b i) j) :
    BchPolynomialSpec.lawValue s x y - (x + y) ∈ basisTail (fun i => b i) (j + 1) := by
  let T := basisTail (fun i => b i) j
  let U := basisTail (fun i => b i) (j + 1)
  have hUT : U ≤ T := tail_le b (Nat.le_succ j)
  have hbr (a a' z z' : N.Algebra) (ha : a - a' ∈ T) (hz : z - z' ∈ T) :
      ⁅a, z⁆ - ⁅a', z'⁆ ∈ U := by
    have h₁ := hflag.1 j a (z - z') hz
    have h₂ := U.neg_mem (hflag.1 j z' (a - a') ha)
    have h₂' : ⁅a - a', z'⁆ ∈ U := by simpa only [lie_skew (a - a') z'] using h₂
    convert U.add_mem h₁ h₂' using 1
    rw [lie_sub, sub_lie]
    abel
  let A (x y : N.Algebra) (w : Word (LieAlgebrasAndRepresentations.FormalBCH.Two ℚ)) :=
    w.eval (k := ℚ) (inputMap x y)
  have hdiff (x : N.Algebra) (w) : A x y w - A x 0 w ∈ T := by
    induction w with
    | letter a =>
      change (a 0 : ℝ) • x + (a 1 : ℝ) • y - ((a 0 : ℝ) • x + (a 1 : ℝ) • 0) ∈ T
      simpa using T.smul_mem (a 1 : ℝ) hy
    | bracket w₁ w₂ h₁ h₂ =>
      exact hUT (hbr _ _ _ _ h₁ h₂)
  have hmixed (w) : (A x y w - A x 0 w) - (A 0 y w - A 0 0 w) ∈ U := by
    cases w with
    | letter a =>
      change ((a 0 : ℝ) • x + (a 1 : ℝ) • y - ((a 0 : ℝ) • x + (a 1 : ℝ) • 0)) -
        ((a 0 : ℝ) • 0 + (a 1 : ℝ) • y - ((a 0 : ℝ) • 0 + (a 1 : ℝ) • 0)) ∈ U
      simp
    | bracket w₁ w₂ =>
      exact U.sub_mem (hbr _ _ _ _ (hdiff x w₁) (hdiff x w₂))
        (hbr _ _ _ _ (hdiff 0 w₁) (hdiff 0 w₂))
  let P := BchPolynomialSpec.polynomialValue s
  have hpoly (p : Polynomial ℚ (LieAlgebrasAndRepresentations.FormalBCH.Two ℚ)) :
      ((p.eval (inputMap x y) - p.eval (inputMap x 0)) -
        (p.eval (inputMap 0 y) - p.eval (inputMap (0 : N.Algebra) 0))) ∈ U := by
    induction p with
    | nil => change 0 - 0 - (0 - 0) ∈ U; simp
    | cons c p ih =>
      change (((c.1 : ℝ) • A x y c.2 + LieAlgebrasAndRepresentations.NilpotentBCH.Polynomial.eval (inputMap x y) p) -
        ((c.1 : ℝ) • A x 0 c.2 + LieAlgebrasAndRepresentations.NilpotentBCH.Polynomial.eval (inputMap x 0) p)) -
        (((c.1 : ℝ) • A 0 y c.2 + LieAlgebrasAndRepresentations.NilpotentBCH.Polynomial.eval (inputMap 0 y) p) -
          ((c.1 : ℝ) • A 0 0 c.2 + LieAlgebrasAndRepresentations.NilpotentBCH.Polynomial.eval (inputMap (0 : N.Algebra) 0) p)) ∈ U
      have hterm := U.smul_mem (c.1 : ℝ) (hmixed c.2)
      simp only [smul_sub] at hterm
      convert U.add_mem hterm ih using 1; abel
  have h := hpoly P
  change (BchPolynomialSpec.lawValue s x y - BchPolynomialSpec.lawValue s x 0) -
    (BchPolynomialSpec.lawValue s 0 y - BchPolynomialSpec.lawValue s 0 0) ∈ U at h
  have hnil : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have hunit := (BchPolynomial.group s hnil).2.1
  rw [(hunit x).2, (hunit y).1, (hunit 0).1, sub_zero, sub_sub] at h
  exact h

theorem mem_tail_iff {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (j : ℕ) (x : N.Algebra) :
    x ∈ basisTail (fun i => b i) j ↔ ∀ i : Fin d, (i : ℕ) < j → b.repr x i = 0 := by
  rw [basisTail, b.mem_span_image]
  constructor
  · intro h i hi
    by_contra hzero
    have hh : j ≤ (i : ℕ) := h (Finsupp.mem_support_iff.mpr hzero)
    omega
  · intro h i hi
    by_contra hh
    exact (Finsupp.mem_support_iff.mp hi) (h i (by simpa using hh))

/-- An adapted integral basis supplies the central reference flag used by
the subgroup and quotient coordinate constructions. -/
theorem adaptedIntegralBasis_isAdaptedFlag {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d) :
    IsAdaptedFlag X.toFilteredLieGroup B.basis := by
  refine ⟨?_, B.adapted_tail⟩
  intro j x y hy
  by_cases hj : j < d
  · exact Basis.bracket_mem_next_tail Bch.logarithmFiltration B ⟨j, hj⟩ x y hy
  · have hy0 : y = 0 := by
      apply B.basis.equivFun.injective
      funext i
      exact ((mem_tail_iff B.basis j y).mp hy i (by omega)).trans (by simp)
    simp [hy0]

private theorem log_mul_exp {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) (hexp : Function.Bijective N.exp)
    (g : N.G) (y : N.Algebra) :
    N.log (g * N.exp y) = BchPolynomialSpec.lawValue s (N.log g) y := by
  have hr : Function.RightInverse N.log N.exp := Function.rightInverse_invFun hexp.2
  have hl : Function.LeftInverse N.log N.exp := Function.leftInverse_invFun hexp.1
  rw [← hr g, ← BchPolynomial.exponential N s hs, hl, hr]

private theorem logCoords_tail_mul {N : NilpotentLieGroup.{u,v}} {d k s j : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (g h : N.G)
    (hy : ∀ i : Fin d, (i : ℕ) < j → ChartSpec.logCoords b h i = 0)
    (i : Fin d) (hi : (i : ℕ) ≤ j) :
    ChartSpec.logCoords b (g * h) i =
      ChartSpec.logCoords b g i + ChartSpec.logCoords b h i := by
  have hr : Function.RightInverse N.log N.exp := Function.rightInverse_invFun hexp.2
  have hh := (mem_tail_iff b _ _).mp
    (bch_tail_correction hflag hs j (N.log g) (N.log h) ((mem_tail_iff b j _).mpr hy))
    i (by omega)
  change b.repr (N.log (g * h)) i = _
  rw [← hr h, log_mul_exp hs hexp, hr]
  simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply, sub_eq_zero] at hh
  exact hh

private theorem logCoords_mul_single {N : NilpotentLieGroup.{u,v}} {d k s : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (g : N.G) (j i : Fin d) (hi : i ≤ j) (t : ℝ) :
    ChartSpec.logCoords b (g * N.exp (t • b j)) i =
      ChartSpec.logCoords b g i + (Pi.single j t : Fin d → ℝ) i := by
  have hl : Function.LeftInverse N.log N.exp := Function.leftInverse_invFun hexp.1
  have hcoord : ChartSpec.logCoords b (N.exp (t • b j)) = Pi.single j t := by
    ext l
    unfold ChartSpec.logCoords
    rw [hl, map_smul, Finsupp.smul_apply, b.repr_self]
    by_cases h : l = j
    · subst l; simp
    · simp [h]
  have hzero (l : Fin d) (hl : (l : ℕ) < (j : ℕ)) :
      ChartSpec.logCoords b (N.exp (t • b j)) l = 0 := by
    rw [hcoord]
    have hn : l ≠ j := fun h => by subst l; exact lt_irrefl _ hl
    simp [hn]
  rw [logCoords_tail_mul hflag hs hexp _ _ hzero i hi, hcoord]

private theorem continuous_expCoords {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) : Continuous (expCoords b) :=
  (ExpDerivative.smoothExponential N).continuous.comp
    b.equivFun.symm.toContinuousLinearEquiv.continuous

private theorem expCoords_eq_single {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (i : Fin d) (t : ℝ) :
    expCoords b (Pi.single i t) = N.exp (t • b i) := by
  unfold expCoords
  congr 1
  apply b.equivFun.injective
  rw [b.equivFun.apply_symm_apply]
  ext j
  change (Pi.single i t : Fin d → ℝ) j = b.repr (t • b i) j
  rw [map_smul, Finsupp.smul_apply, b.repr_self]
  by_cases h : j = i
  · subst j; simp
  · simp [h]

private theorem expCoords_logCoords {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (hexp : Function.Bijective N.exp) (g : N.G) :
    expCoords b (ChartSpec.logCoords b g) = g := by
  change N.exp (b.equivFun.symm (b.equivFun (N.log g))) = g
  rw [b.equivFun.symm_apply_apply]
  exact Function.rightInverse_invFun hexp.2 g

private theorem logCoords_expCoords {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (hexp : Function.Bijective N.exp) (x : Fin d → ℝ) :
    ChartSpec.logCoords b (expCoords b x) = x := by
  change b.equivFun (N.log (N.exp (b.equivFun.symm x))) = x
  have hl : Function.LeftInverse N.log N.exp := Function.leftInverse_invFun hexp.1
  rw [hl, b.equivFun.apply_symm_apply]

/-- Right multiplication by the inner-grid points bounds all coordinates
from the chosen index onward and preserves the earlier coordinates. -/
theorem reduce_grid_tail {N : NilpotentLieGroup.{u,v}} {d k s q : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (hq : 0 < q) (Γ : Subgroup N.G)
    (hinner : Grid d q ⊆ expCoords b ⁻¹' (Γ : Set N.G)) (j : ℕ) (g : N.G) :
    ∃ a ∈ Γ, (∀ i : Fin d, (i : ℕ) < j →
        ChartSpec.logCoords b (g * a) i = ChartSpec.logCoords b g i) ∧
      (∀ i : Fin d, j ≤ (i : ℕ) → ChartSpec.logCoords b (g * a) i ∈ Set.Ico 0 (q : ℝ)) := by
  have hred (n : ℕ) (hn : n ≤ d) :
      ∃ a ∈ Γ, (∀ i : Fin d, (i : ℕ) < j →
          ChartSpec.logCoords b (g * a) i = ChartSpec.logCoords b g i) ∧
        (∀ i : Fin d, j ≤ (i : ℕ) → (i : ℕ) < n →
          ChartSpec.logCoords b (g * a) i ∈ Set.Ico 0 (q : ℝ)) := by
    induction n with
    | zero =>
      refine ⟨1, Γ.one_mem, by simp, fun _ _ h => by omega⟩
    | succ n ih =>
      obtain ⟨a, ha, hfix, hprev⟩ := ih (by omega)
      by_cases hjn : n < j
      · exact ⟨a, ha, hfix, fun i hi hlt => by omega⟩
      let i : Fin d := ⟨n, by omega⟩
      have hiVal : (i : ℕ) = n := rfl
      let x := ChartSpec.logCoords b (g * a) i
      let m : ℤ := ⌊x / (q : ℝ)⌋
      let t : ℝ := (q : ℝ) * (-(m : ℝ))
      let h := expCoords b (Pi.single i t)
      have hh : h ∈ Γ := by
        apply hinner
        refine ⟨Pi.single i (-m), ?_⟩
        funext l
        by_cases hli : l = i <;> simp [hli, t]
      have hstep (l : Fin d) (hl : (l : ℕ) ≤ n) :
          ChartSpec.logCoords b (g * (a * h)) l =
            ChartSpec.logCoords b (g * a) l + (Pi.single i t : Fin d → ℝ) l := by
        rw [← mul_assoc]
        dsimp [h]
        rw [expCoords_eq_single]
        exact logCoords_mul_single hflag hs hexp _ _ _ (by change (l : ℕ) ≤ (i : ℕ); omega) _
      refine ⟨a * h, Γ.mul_mem ha hh, ?_, ?_⟩
      · intro l hl
        have hli : l ≠ i := fun h => by subst l; omega
        rw [hstep l (by omega)]
        simpa [hli] using hfix l hl
      · intro l hl hlt
        rw [hstep l (by omega)]
        by_cases hli : l = i
        · subst l
          rw [Pi.single_eq_same]
          change x + t ∈ Set.Ico 0 (q : ℝ)
          have hq' : (0 : ℝ) < q := by positivity
          have hlo := (le_div_iff₀ hq').mp (Int.floor_le (x / q))
          have hhi := (div_lt_iff₀ hq').mp (Int.lt_floor_add_one (x / q))
          dsimp [t]
          exact ⟨by linarith, by linarith⟩
        · have hlt' : (l : ℕ) < n := by
            by_contra! hl'
            exact hli (Fin.ext (by omega))
          simpa [hli] using hprev l hl hlt'
  obtain ⟨a, ha, hfix, hbox⟩ := hred d le_rfl
  exact ⟨a, ha, hfix, fun i hi => hbox i hi i.isLt⟩

/-- Every coset in a tail layer meets the logarithmic box of side q. -/
theorem compact_tailQuotient {N : NilpotentLieGroup.{u,v}} {d k s q j : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (hq : 0 < q) (Γ H : Subgroup N.G)
    (hinner : Grid d q ⊆ expCoords b ⁻¹' (Γ : Set N.G))
    (hH : ∀ g : N.G, g ∈ H ↔ ∀ i : Fin d, (i : ℕ) < j → ChartSpec.logCoords b g i = 0) :
    CompactSpace (H ⧸ Γ.subgroupOf H) := by
  classical
  let K : Set (Fin d → ℝ) := Set.Icc 0 (fun _ => (q : ℝ)) ∩
    ⋂ i : Fin d, ⋂ _ : (i : ℕ) < j, (fun x : Fin d → ℝ => x i) ⁻¹' {0}
  have hK : IsCompact K := isCompact_Icc.inter_right <| isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_singleton.preimage (continuous_apply i)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → H := fun x =>
    ⟨expCoords b x, (hH _).mpr fun i hi => by
      rw [logCoords_expCoords b hexp]
      exact Set.mem_iInter.mp (Set.mem_iInter.mp x.property.2 i) hi⟩
  have hf : Continuous f :=
    ((continuous_expCoords b).comp continuous_subtype_val).subtype_mk _
  let π : H → H ⧸ Γ.subgroupOf H := QuotientGroup.mk
  have hred (g : H) : ∃ g' : H, π g' = π g ∧
      ∀ i : Fin d, ChartSpec.logCoords b g' i ∈ Set.Icc 0 (q : ℝ) := by
    obtain ⟨a, ha, hfix, hbox⟩ := reduce_grid_tail hflag hs hexp hq Γ hinner j g
    have hg' : (g : N.G) * a ∈ H := (hH _).mpr fun i hi =>
      (hfix i hi).trans ((hH _).mp g.property i hi)
    have haH : a ∈ H := by
      simpa using H.mul_mem (H.inv_mem g.property) hg'
    let a' : H := ⟨a, haH⟩
    refine ⟨g * a', QuotientGroup.mk_mul_of_mem g ha, fun i => ?_⟩
    by_cases hi : (i : ℕ) < j
    · change ChartSpec.logCoords b ((g : N.G) * a) i ∈ _
      rw [(hH _).mp hg' i hi]
      exact ⟨le_rfl, by positivity⟩
    · exact Set.Ico_subset_Icc_self (hbox i (by omega))
  have hfSurj : Function.Surjective (π ∘ f) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g', hg', hbox⟩ := hred g
    let p : K := ⟨ChartSpec.logCoords b g', ⟨
      ⟨fun i => (hbox i).1, fun i => (hbox i).2⟩,
      Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => (hH _).mp g'.property i hi⟩⟩
    have hp : f p = g' := Subtype.ext (expCoords_logCoords b hexp _)
    exact ⟨p, (congrArg π hp).trans hg'⟩
  exact isCompact_univ_iff.mp <| by
    rw [← Set.range_eq_univ.mpr hfSurj, ← Set.image_univ]
    exact isCompact_univ.image (QuotientGroup.continuous_mk.comp hf)

/-- In each tail the scaled first coordinate of the lattice is cyclic,
generated by a positive integer no larger than the product of the two spacings. -/
theorem tail_coordinate_generator {N : NilpotentLieGroup.{u,v}} {d k s inner outer : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (Γ : Subgroup N.G)
    (hgrids : HasLogarithmicGrids b Γ outer inner) (j : Fin d) :
    ∃ (m : ℕ) (g : N.G), 0 < m ∧ m ≤ outer * inner ∧ g ∈ Γ ∧
      (∀ i < j, ChartSpec.logCoords b g i = 0) ∧
      (outer : ℝ) * ChartSpec.logCoords b g j = m ∧
      ∀ h ∈ Γ, (∀ i < j, ChartSpec.logCoords b h i = 0) →
        ∃ n : ℤ, ChartSpec.logCoords b h j = n * ChartSpec.logCoords b g j := by
  have hpair := (coordinateGrids_iff _ _ hexp).mp hgrids
  have hlogInv (g : N.G) : N.log g⁻¹ = -N.log g := by
    have hr : Function.RightInverse N.log N.exp := Function.rightInverse_invFun hexp.2
    apply hexp.1
    rw [hr, exp_neg, hr]
  let Z : AddSubgroup ℤ :=
    { carrier := {n | ∃ g ∈ Γ, (∀ i < j, ChartSpec.logCoords b g i = 0) ∧
          (outer : ℝ) * ChartSpec.logCoords b g j = (n : ℝ)}
      zero_mem' := by
        refine ⟨1, Γ.one_mem, ?_⟩
        have h1 : N.exp 0 = 1 := (ExpDerivative.exponential N).1.1
        have h : N.log 1 = 0 := hexp.1 ((Function.rightInverse_invFun hexp.2) 1 |>.trans h1.symm)
        simp [ChartSpec.logCoords, h]
      add_mem' := by
        rintro a c ⟨g, hg, hg0, hga⟩ ⟨h, hh, hh0, hhc⟩
        refine ⟨g * h, Γ.mul_mem hg hh, ?_, ?_⟩
        · intro i hi
          rw [logCoords_tail_mul hflag hs hexp g h hh0 i hi.le, hg0 i hi, hh0 i hi, add_zero]
        · rw [logCoords_tail_mul hflag hs hexp g h hh0 j le_rfl, mul_add, hga, hhc]
          push_cast
          rfl
      neg_mem' := by
        rintro a ⟨g, hg, hg0, hga⟩
        refine ⟨g⁻¹, Γ.inv_mem hg, ?_, ?_⟩
        · intro i hi
          have h := hg0 i hi
          simpa [ChartSpec.logCoords, hlogInv] using h
        · change (outer : ℝ) * b.repr (N.log g⁻¹) j = ((-a : ℤ) : ℝ)
          rw [hlogInv, map_neg, Finsupp.neg_apply, mul_neg]
          exact_mod_cast congrArg Neg.neg hga }
  have hp : ((outer * inner : ℕ) : ℤ) ∈ Z := by
    refine ⟨expCoords b (Pi.single j (inner : ℝ)), ?_, ?_, ?_⟩
    · apply hpair.2.2.1
      refine ⟨Pi.single j (1 : ℤ), ?_⟩
      funext i
      by_cases h : i = j <;> simp [h]
    · intro i hi
      rw [logCoords_expCoords b hexp]
      simp [hi.ne]
    · rw [logCoords_expCoords b hexp, Pi.single_eq_same]
      push_cast
      rfl
  let : IsAddCyclic Z := Z.isAddCyclic
  obtain ⟨a, ha⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic Z)
  have hgen : AddSubgroup.zmultiples (a : ℤ) = Z := by
    have hmap := congrArg (AddSubgroup.map Z.subtype) ha
    change AddSubgroup.zmultiples (Z.subtype a) = Z
    simpa only [AddMonoidHom.map_zmultiples, AddSubgroup.map_top, AddSubgroup.range_subtype] using hmap
  let m := (a : ℤ).natAbs
  have hm : AddSubgroup.zmultiples (m : ℤ) = Z := (Int.zmultiples_natAbs _).trans hgen
  have hdiv : (m : ℤ) ∣ ((outer * inner : ℕ) : ℤ) := by
    exact Int.mem_zmultiples_iff.mp (hm.symm ▸ hp)
  have hpn : 0 < outer * inner := Nat.mul_pos hpair.2.1 hpair.1
  have hd : m ∣ outer * inner := by exact_mod_cast hdiv
  have hpos : 0 < m := Nat.pos_of_dvd_of_pos hd hpn
  have hmZ : (m : ℤ) ∈ Z := hm ▸ AddSubgroup.mem_zmultiples _
  obtain ⟨g, hg, hg0, hgm⟩ := hmZ
  refine ⟨m, g, hpos, Nat.le_of_dvd hpn hd, hg, hg0, by exact_mod_cast hgm, ?_⟩
  intro h hh hh0
  have hx : ChartSpec.logCoords b h ∈ DenominatorGrid d outer := by
    apply hpair.2.2.2
    change expCoords b (ChartSpec.logCoords b h) ∈ Γ
    rwa [expCoords_logCoords b hexp]
  obtain ⟨a', ha'⟩ := hx j
  have haZ : a' ∈ Z := ⟨h, hh, hh0, ha'⟩
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hm.symm ▸ haZ)
  have hq : (outer : ℝ) ≠ 0 := by obtain ⟨_, h, _⟩ := hpair; positivity
  refine ⟨n, mul_left_cancel₀ hq ?_⟩
  calc
    (outer : ℝ) * ChartSpec.logCoords b h j = a' := ha'
    _ = (n : ℝ) * (m : ℝ) := by exact_mod_cast hn.symm
    _ = _ := by rw [← Int.cast_natCast, ← hgm]; ring

private theorem logCoords_nonneg_height {d outer inner : ℕ}
    (houter : 0 < outer) (hinner : 0 < inner)
    {x : Fin d → ℝ} (hx : x ∈ DenominatorGrid d outer)
    (hsize : ∀ i, x i ∈ Set.Icc 0 (inner : ℝ)) (i : Fin d) :
    RationalEntryHeightAtMost (x i) (inner * outer ^ 2 : ℕ) := by
  obtain ⟨n, hn⟩ := hx i
  have ho : (0 : ℝ) < outer := by positivity
  have hn0 : 0 ≤ n := by exact_mod_cast hn ▸ mul_nonneg ho.le (hsize i).1
  have hnB : n ≤ ((inner * outer : ℕ) : ℤ) := by
    have h := mul_le_mul_of_nonneg_left (hsize i).2 ho.le
    rw [hn] at h
    exact_mod_cast (by simpa [mul_comm] using h : (n : ℝ) ≤ (inner : ℝ) * (outer : ℝ))
  have hnAbs : n.natAbs ≤ inner * outer := by
    exact_mod_cast (show (n.natAbs : ℤ) ≤ ((inner * outer : ℕ) : ℤ) by omega)
  let z : ℚ := (n : ℚ) * (outer : ℚ)⁻¹
  refine ⟨z, ?_, ?_⟩
  · dsimp [z]
    push_cast
    rw [← div_eq_mul_inv, div_eq_iff ho.ne']
    linarith [hn]
  · have h₁ : RationalOpsSpec.height (n : ℚ) ≤ inner * outer := by
      simp only [RationalOpsSpec.height, Rat.num_intCast, Rat.den_intCast, max_le_iff]
      exact ⟨hnAbs, Nat.mul_pos hinner houter⟩
    have h₂ : RationalOpsSpec.height (outer : ℚ) ≤ outer := by
      simpa [RationalOpsSpec.height] using (Nat.succ_le_of_lt houter)
    have h := (RationalOps.arithmetic (n : ℚ) (outer : ℚ)⁻¹).1.trans <|
      Nat.mul_le_mul h₁ ((RationalOps.arithmetic (outer : ℚ) 0).2.2.2.trans h₂)
    have hh : RationalOpsSpec.height z ≤ inner * outer ^ 2 := by
      simpa only [z, pow_two, mul_assoc] using h
    exact_mod_cast hh

/-- The independently rounded primitive generators have a common entry-height
bound, with no repeated growth in the dimension. -/
theorem bounded_tail_generators {N : NilpotentLieGroup.{u,v}} {d k s inner outer : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (Γ : Subgroup N.G)
    (hgrids : HasLogarithmicGrids b Γ outer inner) :
    ∃ v : Fin d → N.Algebra,
      (∀ j, N.exp (v j) ∈ Γ) ∧
      (∀ j i, i < j → b.repr (v j) i = 0) ∧
      (∀ j, 0 < b.repr (v j) j) ∧
      (∀ j i, RationalEntryHeightAtMost (b.repr (v j) i) (inner * outer ^ 2 : ℕ)) ∧
      ∀ j g, g ∈ Γ → (∀ i < j, ChartSpec.logCoords b g i = 0) →
        ∃ n : ℤ, ChartSpec.logCoords b g j = n * b.repr (v j) j := by
  have hpair := (coordinateGrids_iff _ _ hexp).mp hgrids
  classical
  have build (j : Fin d) :
      ∃ v : N.Algebra, N.exp v ∈ Γ ∧ (∀ i < j, b.repr v i = 0) ∧
        0 < b.repr v j ∧
        (∀ i, RationalEntryHeightAtMost (b.repr v i) (inner * outer ^ 2 : ℕ)) ∧
        ∀ g ∈ Γ, (∀ i < j, ChartSpec.logCoords b g i = 0) →
          ∃ n : ℤ, ChartSpec.logCoords b g j = n * b.repr v j := by
    obtain ⟨m, g, hm, hmB, hg, hg0, hgj, hgen⟩ :=
      tail_coordinate_generator hflag hs hexp Γ hgrids j
    obtain ⟨a, ha, hfix, hbox⟩ :=
      reduce_grid_tail hflag hs hexp hpair.1 Γ hpair.2.2.1 ((j : ℕ) + 1) g
    have he : (ChartSpec.logCoords b (g * a)) j = ChartSpec.logCoords b g j :=
      hfix j (Nat.lt_succ_self _)
    have ho : (0 : ℝ) < outer := by obtain ⟨_, hh, _⟩ := hpair; positivity
    have hgjpos : 0 < ChartSpec.logCoords b g j := by
      apply pos_of_mul_pos_left _ ho.le
      rw [mul_comm, hgj]
      positivity
    have hgjB : ChartSpec.logCoords b g j ≤ (inner : ℝ) := by
      apply le_of_mul_le_mul_left _ ho
      rw [hgj]
      exact_mod_cast hmB
    have houter : ChartSpec.logCoords b (g * a) ∈ DenominatorGrid d outer := by
      apply hpair.2.2.2
      change expCoords b (ChartSpec.logCoords b (g * a)) ∈ Γ
      rw [expCoords_logCoords b hexp]
      exact Γ.mul_mem hg ha
    have hsize (i : Fin d) : ChartSpec.logCoords b (g * a) i ∈ Set.Icc 0 (inner : ℝ) := by
      by_cases hl : i < j
      · rw [hfix i (by omega), hg0 i hl]
        exact ⟨le_rfl, by positivity⟩
      · by_cases heq : i = j
        · subst i
          rw [he]
          exact ⟨hgjpos.le, hgjB⟩
        · apply Set.Ico_subset_Icc_self
          exact hbox i (by
            have hh : i ≠ j := heq
            have := Fin.val_ne_of_ne hh
            omega)
    refine ⟨N.log (g * a), ?_, fun i hi => (hfix i (by omega)).trans (hg0 i hi), ?_,
      logCoords_nonneg_height hpair.2.1 hpair.1 houter hsize, ?_⟩
    · rw [show N.exp (N.log (g * a)) = g * a from Function.rightInverse_invFun hexp.2 _]
      exact Γ.mul_mem hg ha
    · change 0 < ChartSpec.logCoords b (g * a) j
      rwa [he]
    · intro h hh hh0
      change ∃ n : ℤ, ChartSpec.logCoords b h j = n * ChartSpec.logCoords b (g * a) j
      rw [he]
      exact hgen h hh hh0
  choose v hv using build
  exact ⟨v, fun j => (hv j).1, fun j => (hv j).2.1, fun j => (hv j).2.2.1,
    fun j => (hv j).2.2.2.1, fun j => (hv j).2.2.2.2⟩

private theorem triangular_coordinates {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (v : Fin d → N.Algebra)
    (ht : ∀ j i, i < j → b.repr (v j) i = 0)
    (hdiag : ∀ i, b.repr (v i) i ≠ 0) (x : Fin d → ℝ) (j : ℕ)
    (hx : ∀ i : Fin d, (i : ℕ) < j → b.repr (∑ l, x l • v l) i = 0) :
    ∀ i : Fin d, (i : ℕ) < j → x i = 0 := by
  suffices hh : ∀ n : ℕ, ∀ i : Fin d, (i : ℕ) = n → (i : ℕ) < j → x i = 0 by
    exact fun i => hh i i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi hij
    have h := hx i hij
    simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    have he : ∑ l, x l * b.repr (v l) i = x i * b.repr (v i) i := by
      apply Finset.sum_eq_single i
      · intro l _ hli
        by_cases hlt : l < i
        · rw [ih l (by omega) l rfl (by omega), zero_mul]
        · have hil : i < l := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hli)
          rw [ht l i hil, mul_zero]
      · simp
    rw [he] at h
    exact (mul_eq_zero.mp h).resolve_right (hdiag i)

private theorem triangular_basis {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (v : Fin d → N.Algebra)
    (ht : ∀ j i, i < j → b.repr (v j) i = 0)
    (hdiag : ∀ i, b.repr (v i) i ≠ 0) :
    ∃ A : Module.Basis (Fin d) ℝ N.Algebra, (∀ i, A i = v i) ∧
      ∀ j, basisTail (fun i => A i) j = basisTail (fun i => b i) j := by
  have hli : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx i
    apply triangular_coordinates b v ht hdiag x d _ i i.isLt
    intro l _
    rw [hx, map_zero, Finsupp.zero_apply]
  have hc : Fintype.card (Fin d) = Module.finrank ℝ N.Algebra :=
    (Module.finrank_eq_card_basis b).symm
  let A := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hc).ge
  have hAv (i : Fin d) : A i = v i := Module.Basis.mk_apply _ _ _
  refine ⟨A, hAv, fun j => le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change A i ∈ _
    rw [hAv]
    exact (mem_tail_iff b _ _).mpr fun l hl => ht i l (by change (l : ℕ) < (i : ℕ); exact hl.trans_le hi)
  · intro x hx
    apply (mem_tail_iff A _ _).mpr
    apply triangular_coordinates b v ht hdiag (A.equivFun x) j
    have hvx : ∑ l, A.equivFun x l • v l = x := by
      change ∑ l, A.repr x l • v l = x
      simpa only [hAv] using A.sum_repr x
    rw [hvx]
    exact (mem_tail_iff b j x).mp hx

private theorem exp_int_smul (N : NilpotentLieGroup.{u,v}) (x : N.Algebra) (z : ℤ) :
    N.exp ((z : ℝ) • x) = (N.exp x) ^ z := by
  let p : ℝ →+ Additive N.G :=
    { toFun := fun t => Additive.ofMul (N.exp (t • x))
      map_zero' := by
        rw [zero_smul, show N.exp 0 = 1 from (ExpDerivative.exponential N).1.1]
        rfl
      map_add' := (ExpDerivative.oneParameter N x).2 }
  have h := congrArg Additive.toMul (p.map_zsmul z (1 : ℝ))
  change N.exp ((z • (1 : ℝ)) • x) = (N.exp ((1 : ℝ) • x)) ^ z at h
  simpa [zsmul_eq_mul] using h

/-- The primitive tail generators recover the actual subgroup by ordered
integer powers. -/
theorem integral_of_tail_generators {N : NilpotentLieGroup.{u,v}} {d k s : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (Γ : Subgroup N.G)
    (v : Fin d → N.Algebra) (hv : ∀ j, N.exp (v j) ∈ Γ)
    (ht : ∀ j i, i < j → b.repr (v j) i = 0)
    (hgen : ∀ j g, g ∈ Γ → (∀ i < j, ChartSpec.logCoords b g i = 0) →
      ∃ n : ℤ, ChartSpec.logCoords b g j = n * b.repr (v j) j) :
    Set.range (fun z : Fin d → ℤ => orderedExponential v (fun i => (z i : ℝ))) =
      (Γ : Set N.G) := by
  have hpowers (i : Fin d) (n : ℤ) : N.exp ((n : ℝ) • v i) ∈ Γ := by
    rw [exp_int_smul]
    exact Γ.zpow_mem (hv i) _
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    apply Subgroup.list_prod_mem
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hpowers i (z i)
  · intro g hg
    let p (n : ℕ) (hn : n ≤ d) (z : Fin n → ℤ) :=
      (List.ofFn (fun i => N.exp ((z i : ℝ) • v (Fin.castLE hn i)))).prod
    have hlogExp : Function.LeftInverse N.log N.exp := Function.leftInverse_invFun hexp.1
    have hstep (n : ℕ) (hn : n ≤ d) :
        ∃ (z : Fin n → ℤ) (r : N.G), r ∈ Γ ∧ p n hn z * r = g ∧
          ∀ i : Fin d, (i : ℕ) < n → ChartSpec.logCoords b r i = 0 := by
      induction n with
      | zero =>
        exact ⟨Fin.elim0, g, hg, by simp [p], fun _ h => by omega⟩
      | succ n ih =>
        obtain ⟨z, r, hr, hz, hr0⟩ := ih (by omega)
        let j : Fin d := ⟨n, by omega⟩
        have hj : (j : ℕ) = n := rfl
        obtain ⟨a, ha⟩ := hgen j r hr hr0
        let w := (- (a : ℝ)) • v j
        let r' := N.exp w * r
        have hwr : N.exp w = (N.exp ((a : ℝ) • v j))⁻¹ := by
          dsimp [w]
          rw [neg_smul, exp_neg]
        have hnew (i : Fin d) (hi : (i : ℕ) ≤ n) :
            ChartSpec.logCoords b r' i =
              -(a : ℝ) * b.repr (v j) i + ChartSpec.logCoords b r i := by
          have hji : (i : ℕ) ≤ (j : ℕ) := by omega
          rw [logCoords_tail_mul hflag hs hexp (N.exp w) r hr0 i hji]
          unfold ChartSpec.logCoords
          rw [hlogExp]
          simp [w, smul_eq_mul]
        refine ⟨Fin.snoc z a, r', Γ.mul_mem (hwr ▸ Γ.inv_mem (hpowers j a)) hr,
          ?_, fun i hi => ?_⟩
        · have hp : p (n + 1) hn (Fin.snoc z a) =
              p n (by omega) z * N.exp ((a : ℝ) • v j) := by
            dsimp [p]
            rw [List.ofFn_succ_last, List.prod_append]
            have heq : Fin.castLE hn (Fin.last n) = j := Fin.ext rfl
            simp [Fin.snoc_castSucc, Fin.snoc_last, heq]
          rw [hp]
          dsimp [r']
          rw [hwr, mul_assoc, mul_inv_cancel_left, hz]
        · rw [hnew i (by omega)]
          by_cases hlt : (i : ℕ) < n
          · rw [ht j i hlt, hr0 i hlt, mul_zero, zero_add]
          · have heq : i = j := Fin.ext (by omega)
            subst i
            rw [ha]
            ring
    obtain ⟨z, r, hr, hp, hr0⟩ := hstep d le_rfl
    have hri : r = 1 := by
      have h := congrArg (expCoords b) (show ChartSpec.logCoords b r = 0 from
        funext fun i => hr0 i i.isLt)
      rw [expCoords_logCoords b hexp] at h
      simpa [expCoords, show N.exp 0 = 1 from (ExpDerivative.exponential N).1.1] using h
    rw [hri, mul_one] at hp
    exact ⟨z, hp⟩

private noncomputable def expCoordsHomeomorph {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (hexp : Function.Bijective N.exp) :
    (Fin d → ℝ) ≃ₜ N.G :=
  (⟨expCoords b, ChartSpec.logCoords b, logCoords_expCoords b hexp,
      expCoords_logCoords b hexp⟩ : (Fin d → ℝ) ≃ N.G).toHomeomorphOfContinuousOpen
    (continuous_expCoords b)
    ((ExpDerivative.localInverse N).isOpenMap.comp
      b.equivFun.symm.toContinuousLinearEquiv.toHomeomorph.isOpenMap)

/-- The connected subgroup on a Lie subalgebra, with its topology inherited
from the given exponential homeomorphism. -/
theorem exponential_subgroup {N : NilpotentLieGroup.{u,v}} {s d : ℕ}
    (_b : Module.Basis (Fin d) ℝ N.Algebra) (_hs : N.lowerCentral (s + 1) = ⊥)
    (_hexp : Function.Bijective N.exp) (S : LieSubalgebra ℝ N.Algebra) :
    ∃ U : Subgroup N.G, (U : Set N.G) = N.exp '' (S : Set N.Algebra) ∧
      IsClosed (U : Set N.G) ∧ IsConnected (U : Set N.G) :=
  Bch.subalgebra N S

/-- The actual group quotient by the exponential of an ideal has the
logarithmic topology of the vector-space quotient. -/
theorem exponential_ideal_quotient {N : NilpotentLieGroup.{u,v}} {d s : ℕ}
    (_b : Module.Basis (Fin d) ℝ N.Algebra) (_hs : N.lowerCentral (s + 1) = ⊥)
    (_hexp : Function.Bijective N.exp) (I : LieIdeal ℝ N.Algebra) :
    letI : TopologicalSpace (N.Algebra ⧸ I) :=
      inferInstanceAs (TopologicalSpace (N.Algebra ⧸ I.toSubmodule))
    ∃ (U : Subgroup N.G), U.Normal ∧ (U : Set N.G) = N.exp '' (I : Set N.Algebra) ∧
      ∃ e : (N.G ⧸ U) ≃ₜ (N.Algebra ⧸ I),
        ∀ g : N.G, e (QuotientGroup.mk g) = I.mkQ (N.log g) := by
  obtain ⟨U, hImage, hU, _, _⟩ := Bch.ideal N I
  let : U.Normal := hU
  obtain ⟨e, he, _⟩ := Bch.quotient N I U hImage
  exact ⟨U, hU, hImage, e, he⟩

/-- The two linear quotient grids are grids for the image of the given
lattice. A continuous injective coordinate map on the actual group quotient
then turns its outer grid into discreteness. -/
theorem lattice_image_in_quotient_coordinates {N : NilpotentLieGroup.{u,v}}
    {d e k M inner outer : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (X : FilteredNilmanifold N k)
    (hexp : Function.Bijective N.exp) (hM : 1 ≤ M)
    (hgrid : HasLogarithmicGrids b X.lattice outer inner)
    (U : Subgroup N.G) [U.Normal] (coords : N.G ⧸ U → Fin e → ℝ)
    (hcont : Continuous coords) (hinj : Function.Injective coords)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (J : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hJL : Function.RightInverse J L)
    (hL : ∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) M)
    (hJ : ∀ i j, RationalEntryHeightAtMost (J (Pi.single j 1) i) M)
    (he : ∀ x, coords (QuotientGroup.mk (expCoords b x)) = L x) :
    let π := QuotientGroup.mk' U
    IsLattice (X.lattice.map π) ∧
      (∀ i, IsLattice ((X.lattice.map π).subgroupOf ((X.layer i).map π))) ∧
      ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q ≤ M ^ (d * e) * inner ∧ r ≤ M ^ (d * e) * outer ∧
        Grid e q ⊆ coords '' (X.lattice.map π : Set (N.G ⧸ U)) ∧
        coords '' (X.lattice.map π : Set (N.G ⧸ U)) ⊆ DenominatorGrid e r := by
  have hpair := (coordinateGrids_iff _ _ hexp).mp hgrid
  let π := QuotientGroup.mk' U
  have hπ : Continuous π := QuotientGroup.continuous_mk
  let A := expCoords b ⁻¹' (X.lattice : Set N.G)
  have hA : coords '' (X.lattice.map π : Set (N.G ⧸ U)) = L '' A := by
    ext y
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have hx : ChartSpec.logCoords b g ∈ A := by
        change expCoords b (ChartSpec.logCoords b g) ∈ X.lattice
        rwa [expCoords_logCoords b hexp]
      refine ⟨ChartSpec.logCoords b g, hx, ?_⟩
      rw [← he, expCoords_logCoords b hexp]
      rfl
    · rintro ⟨x, hx, rfl⟩
      exact ⟨π (expCoords b x), ⟨expCoords b x, hx, rfl⟩, he x⟩
  obtain ⟨q, r, hq, hr, hqB, hrB, hi, ho⟩ :=
    project_coordinateGrids L J hJL hM hL hJ A hpair.1 hpair.2.1 hpair.2.2.1 hpair.2.2.2
  rw [← hA] at hi ho
  refine ⟨⟨?_, ?_⟩, ?_, q, r, hq, hr, hqB, hrB, hi, ho⟩
  · exact discrete_of_outerGrid hr coords hcont hinj _ fun g hg => ho ⟨g, hg, rfl⟩
  · exact compact_quotient_of_surjective π hπ (QuotientGroup.mk'_surjective U)
      X.lattice (X.lattice.map π) X.isLattice.2 (Subgroup.le_comap_map _ _)
  · intro i
    refine ⟨?_, compact_projectedLayer π hπ X.lattice (X.layer i) (X.rational i)⟩
    apply discrete_of_outerGrid hr (fun g : (X.layer i).map π => coords (g : N.G ⧸ U))
      (hcont.comp continuous_subtype_val) (hinj.comp Subtype.val_injective)
    intro g hg
    exact ho ⟨g, hg, rfl⟩

/-- The actual projected lattice and its intersections with the projected
filtration layers are lattices. This uses rationality of the given ideal
and the two ambient grids. -/
theorem quotient_lattice_from_grids {N : NilpotentLieGroup.{u,v}}
    {d e k s M inner outer : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (X : FilteredNilmanifold N k)
    (hs : N.lowerCentral (s + 1) = ⊥) (hexp : Function.Bijective N.exp) (hM : 1 ≤ M)
    (hgrid : HasLogarithmicGrids b X.lattice outer inner)
    (I : LieIdeal ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ I)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i : N.Algebra) j) M) :
    ∃ (U : Subgroup N.G) (_ : U.Normal),
      (U : Set N.G) = N.exp '' (I : Set N.Algebra) ∧
      let π := QuotientGroup.mk' U
      IsLattice (X.lattice.map π) ∧
        (∀ i, IsLattice ((X.lattice.map π).subgroupOf ((X.layer i).map π))) := by
  let : TopologicalSpace (N.Algebra ⧸ I) :=
    inferInstanceAs (TopologicalSpace (N.Algebra ⧸ I.toSubmodule))
  obtain ⟨U, hn, hu, E, hE⟩ := exponential_ideal_quotient b hs hexp I
  let : U.Normal := hn
  choose A hA hAB using ha
  let A' : Matrix (Fin d) (Fin e) ℚ := fun i j => A j i
  have hA' : RationalOpsSpec.MatrixBounded M A' := fun i j => by exact_mod_cast hAB j i
  obtain ⟨r, Q, J, hr, hQJ, hker, hQ, hJ⟩ := rational_quotient_matrices A' hM hA'
  let Ar := (A'.map (Rat.castHom ℝ)).mulVecLin
  let L := (Q.map (Rat.castHom ℝ)).mulVecLin
  let R := (J.map (Rat.castHom ℝ)).mulVecLin
  let T := L.comp b.equivFun.toLinearMap
  have hAr (x : Fin e → ℝ) : b.equivFun (a.equivFun.symm x : N.Algebra) = Ar x := by
    have hx := a.sum_repr (a.equivFun.symm x)
    have hx' : ∑ j, x j • a j = a.equivFun.symm x := by
      convert hx using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [show a.repr (a.equivFun.symm x) j = a.equivFun (a.equivFun.symm x) j from rfl,
        a.equivFun.apply_symm_apply]
    rw [← hx']
    funext i
    change b.repr (I.toSubmodule.subtype (∑ j, x j • a j)) i = (Ar x) i
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    change (∑ j, x j * b.repr (a j : N.Algebra) i) = ∑ j, (A j i : ℝ) * x j
    apply Finset.sum_congr rfl
    intro j _
    rw [hA, mul_comm]
  have hk : LinearMap.ker T = I.toSubmodule := by
    ext x
    change L (b.equivFun x) = 0 ↔ x ∈ I
    change b.equivFun x ∈ LinearMap.ker L ↔ _
    rw [hker]
    constructor
    · rintro ⟨y, hy⟩
      have h : (a.equivFun.symm y : N.Algebra) = x := b.equivFun.injective ((hAr y).trans hy)
      exact h ▸ (a.equivFun.symm y).property
    · intro hx
      refine ⟨a.equivFun ⟨x, hx⟩, ?_⟩
      rw [← hAr, a.equivFun.symm_apply_apply]
  let Q₀ := I.toSubmodule.liftQ T hk.ge
  have hQ₀ : Function.Injective Q₀ := by
    apply LinearMap.ker_eq_bot.mp
    exact I.toSubmodule.ker_liftQ_eq_bot' T hk.symm
  let C : N.G ⧸ U → Fin r → ℝ := fun g => Q₀ (E g)
  have hlin : Continuous T := T.continuous_of_finiteDimensional
  have hQc : Continuous Q₀ := isQuotientMap_quotient_mk'.continuous_iff.mpr hlin
  have hCe (x : Fin d → ℝ) : C (QuotientGroup.mk (expCoords b x)) = L x := by
    dsimp [C]
    rw [hE]
    change T (N.log (expCoords b x)) = L x
    exact congrArg L (logCoords_expCoords b hexp x)
  let P := RationalOpsSpec.projectionBound e M (RationalOpsSpec.inverseBound e M)
  let H := max M (max P (RationalOpsSpec.sumBound d (P * RationalOpsSpec.inverseBound r P)))
  have hH : 1 ≤ H := hM.trans (le_max_left ..)
  have hhL (i : Fin r) (j : Fin d) : RationalEntryHeightAtMost (L (Pi.single j 1) i) H := by
    refine ⟨Q i j, ?_, ?_⟩
    · change (Q i j : ℝ) = ((Q.map (Rat.castHom ℝ)) *ᵥ Pi.single j 1) i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · change (RationalOpsSpec.height (Q i j) : ℝ) ≤ (H : ℝ)
      exact_mod_cast (hQ i j).trans ((le_max_right P _).trans (le_max_right M _))
  have hhR (i : Fin d) (j : Fin r) : RationalEntryHeightAtMost (R (Pi.single j 1) i) H := by
    refine ⟨J i j, ?_, ?_⟩
    · change (J i j : ℝ) = ((J.map (Rat.castHom ℝ)) *ᵥ Pi.single j 1) i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · change (RationalOpsSpec.height (J i j) : ℝ) ≤ (H : ℝ)
      exact_mod_cast (hJ i j).trans ((le_max_left P _).trans (le_max_right M _))
  obtain ⟨hLat, hLayers, _⟩ := lattice_image_in_quotient_coordinates b X hexp hH hgrid
    U C (hQc.comp E.continuous) (hQ₀.comp E.injective) L R hQJ hhL hhR hCe
  exact ⟨U, hn, hu, hLat, hLayers⟩

/-- Transfer the ambient grids to the actual exponential subgroup in the
supplied subalgebra basis. The outer grid also makes the actual intersection
discrete in the subgroup topology. -/
theorem subgroup_grids_in_given_basis {N : NilpotentLieGroup.{u,v}} {d e s M inner outer : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (Γ : Subgroup N.G)
    (S : LieSubalgebra ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ S)
    (hM : 1 ≤ M) (hgrid : HasLogarithmicGrids b Γ outer inner)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i : N.Algebra) j) M) :
    ∃ U : Subgroup N.G, (U : Set N.G) = N.exp '' (S : Set N.Algebra) ∧
      IsClosed (U : Set N.G) ∧ IsConnected (U : Set N.G) ∧ DiscreteTopology (Γ.subgroupOf U) ∧
      let H := max M (RationalOpsSpec.inverseBound e M)
      ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q ≤ H ^ (d * e) * inner ∧ r ≤ H ^ (d * e) * outer ∧
        (∀ x ∈ Grid e q, N.exp (a.equivFun.symm x : S) ∈ Γ) ∧
        ∀ x, N.exp (a.equivFun.symm x : S) ∈ Γ → x ∈ DenominatorGrid e r := by
  have hpair := (coordinateGrids_iff _ _ hexp).mp hgrid
  obtain ⟨U, hu, huc, hun⟩ := exponential_subgroup b hs hexp S
  let E := expCoordsHomeomorph b hexp
  have hdisc : DiscreteTopology (Γ.subgroupOf U) := by
    apply discrete_of_outerGrid hpair.2.1 (fun g : U => ChartSpec.logCoords b (g : N.G))
      (E.symm.continuous.comp continuous_subtype_val) (E.symm.injective.comp Subtype.val_injective)
    intro g hg
    apply hpair.2.2.2
    change expCoords b (ChartSpec.logCoords b g) ∈ Γ
    rwa [expCoords_logCoords b hexp]
  let L : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    b.equivFun.toLinearMap.comp (S.toSubmodule.subtype.comp a.equivFun.symm.toLinearMap)
  have hLinj : Function.Injective L :=
    b.equivFun.injective.comp (Subtype.val_injective.comp a.equivFun.symm.injective)
  have hL (i : Fin d) (j : Fin e) :
      RationalEntryHeightAtMost (L (Pi.single j 1) i) M := by
    have hj : a.equivFun.symm (Pi.single j 1) = a j := by
      apply a.equivFun.injective
      rw [a.equivFun.apply_symm_apply]
      funext i
      change (Pi.single j 1 : Fin e → ℝ) i = a.repr (a j) i
      rw [a.repr_self]
      by_cases h : i = j <;> simp [h]
    change RationalEntryHeightAtMost
      (b.repr (a.equivFun.symm (Pi.single j 1) : N.Algebra) i) M
    rw [hj]
    exact ha j i
  obtain ⟨J, hJL, hJ⟩ := bounded_coordinate_leftInverse L hLinj hM hL
  let H := max M (RationalOpsSpec.inverseBound e M)
  have hhM : 1 ≤ H := hM.trans (le_max_left ..)
  have hL' (i : Fin d) (j : Fin e) : RationalEntryHeightAtMost (L (Pi.single j 1) i) H := by
    obtain ⟨r, hr, hh⟩ := hL i j
    exact ⟨r, hr, hh.trans (by exact_mod_cast le_max_left M (RationalOpsSpec.inverseBound e M))⟩
  have hJ' (i : Fin e) (j : Fin d) : RationalEntryHeightAtMost (J (Pi.single j 1) i) H := by
    obtain ⟨r, hr, hh⟩ := hJ i j
    exact ⟨r, hr, hh.trans (by exact_mod_cast le_max_right M (RationalOpsSpec.inverseBound e M))⟩
  have hexpL (x : Fin e → ℝ) : expCoords b (L x) = N.exp (a.equivFun.symm x : S) := by
    change N.exp (b.equivFun.symm (b.equivFun (a.equivFun.symm x : S))) = _
    rw [b.equivFun.symm_apply_apply]
  refine ⟨U, hu, huc, hun, hdisc, ?_⟩
  obtain ⟨q, r, hq, hr, hqB, hrB, hinner, houter⟩ :=
    restrict_coordinateGrids L J hJL hhM hL' hJ' (expCoords b ⁻¹' (Γ : Set N.G))
      hpair.1 hpair.2.1 hpair.2.2.1 hpair.2.2.2
  refine ⟨q, r, hq, hr, hqB, hrB, ?_, ?_⟩
  · intro x hx
    rw [← hexpL]
    exact hinner hx
  · intro x hx
    apply houter
    change expCoords b (L x) ∈ Γ
    rwa [hexpL]

private theorem respectsFlag {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) : ChartSpec.RespectsFiltration b F := by
  intro i
  obtain ⟨j, _, hj⟩ := hflag.2 i
  exact ⟨{l | j ≤ (l : ℕ)}, hj⟩

/-- The prescribed grids make the subgroup a lattice in the given group
and its intersection a lattice in each prescribed filtration layer. -/
theorem filteredLatticeOfGrids {N : NilpotentLieGroup.{u,v}} {d k s inner outer : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (Γ : Subgroup N.G)
    (hgrids : HasLogarithmicGrids b Γ outer inner) :
    ∃ Y : FilteredNilmanifold N k, Y.lattice = Γ ∧ Y.toFilteredLieGroup = F := by
  have hpair := (coordinateGrids_iff _ _ hexp).mp hgrids
  let e := expCoordsHomeomorph b hexp
  have hLayer (i : ℕ) : IsLattice (Γ.subgroupOf (F.layer i)) := by
    obtain ⟨j, _, hj⟩ := hflag.2 i
    have hH (g : N.G) :
        g ∈ F.layer i ↔ ∀ l : Fin d, (l : ℕ) < j → ChartSpec.logCoords b g l = 0 := by
      change g ∈ F.layer i ↔ ∀ l : Fin d, (l : ℕ) < j → b.repr (N.log g) l = 0
      rw [← mem_tail_iff b j]
      change g ∈ F.layer i ↔ N.log g ∈ (basisTail (fun l => b l) j : Set N.Algebra)
      rw [← hj]
      change g ∈ F.layer i ↔ N.exp (N.log g) ∈ F.layer i
      rw [show N.exp (N.log g) = g from Function.rightInverse_invFun hexp.2 g]
    refine ⟨?_, compact_tailQuotient hflag hs hexp hpair.1 Γ (F.layer i) hpair.2.2.1 hH⟩
    apply discrete_of_outerGrid hpair.2.1 (fun g : F.layer i => ChartSpec.logCoords b g)
      (e.symm.continuous.comp continuous_subtype_val)
      (e.symm.injective.comp Subtype.val_injective)
    intro g hg
    have hh : ChartSpec.logCoords b g ∈ expCoords b ⁻¹' (Γ : Set N.G) := by
      change expCoords b (ChartSpec.logCoords b g) ∈ Γ
      rwa [expCoords_logCoords b hexp]
    exact hpair.2.2.2 hh
  have hΓ : IsLattice Γ := by
    have h0 := hLayer 0
    rw [F.layer_zero] at h0
    -- Use the same rounding directly on the ambient type.
    refine ⟨?_, ?_⟩
    · apply discrete_of_outerGrid hpair.2.1 (ChartSpec.logCoords b)
        e.symm.continuous e.symm.injective
      intro g hg
      apply hpair.2.2.2
      change expCoords b (ChartSpec.logCoords b g) ∈ Γ
      rwa [expCoords_logCoords b hexp]
    · exact compact_quotient_of_surjective (⊤ : Subgroup N.G).subtype
        continuous_subtype_val (fun g => ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩)
        (Γ.subgroupOf ⊤) Γ h0.2 le_rfl
  exact ⟨⟨Γ, hΓ, F.layer, F.layer_zero, F.layer_one, F.decreasing, F.trivial,
    F.commutator_le, F.closed, F.connected, hLayer⟩, rfl, rfl⟩

theorem boundedInverseBasis {N : NilpotentLieGroup.{u,v}} {d M : ℕ}
    (b a : Module.Basis (Fin d) ℝ N.Algebra) (hM : 1 ≤ M)
    (h : ∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) M) :
    ∀ i j, RationalEntryHeightAtMost (a.repr (b i) j) (RationalOpsSpec.inverseBound d M : ℕ) := by
  classical
  choose r heq hh using h
  let A : Matrix (Fin d) (Fin d) ℚ := fun i j => r j i
  have hA : A.map (Rat.castHom ℝ) = b.toMatrix a := by
    ext i j
    exact heq j i
  have hAB := RationalOps.section A M hM (fun i j => by exact_mod_cast hh j i)
  obtain ⟨S, hS, hASA, _⟩ := hAB
  let U := b.toMatrix a
  let V := a.toMatrix b
  let T := S.map (Rat.castHom ℝ)
  have hUV : U * V = 1 := b.toMatrix_mul_toMatrix_flip a
  have hVU : V * U = 1 := a.toMatrix_mul_toMatrix_flip b
  have hUTU : U * T * U = U := by
    have hh := congrArg (fun A : Matrix (Fin d) (Fin d) ℚ => A.map (Rat.castHom ℝ)) hASA
    rw [Matrix.map_mul, Matrix.map_mul, hA] at hh
    exact hh
  have hUT : U * T = 1 := calc
    U * T = (U * T * U) * V := by rw [Matrix.mul_assoc (U * T), hUV, mul_one]
    _ = 1 := by rw [hUTU, hUV]
  have hTV : T = V := calc
    T = V * (U * T) := by rw [← Matrix.mul_assoc, hVU, one_mul]
    _ = V := by rw [hUT, mul_one]
  intro i j
  refine ⟨S j i, ?_, ?_⟩
  · exact congrFun (congrFun hTV j) i
  · change (RationalOpsSpec.height (S j i) : ℝ) ≤ (RationalOpsSpec.inverseBound d M : ℕ)
    exact_mod_cast (show RationalOpsSpec.height (S j i) ≤ RationalOpsSpec.inverseBound d M by
      simpa using hS j i)

private theorem budget_start {d M : ℕ} (hM : 1 ≤ M) : M ^ 3 ≤ budget d M 1 := by
  have hb : 0 < (d + 2) * M := by positivity
  change M ^ 3 ≤ ((d + 2) * M) ^ ((d + 2) ^ 3)
  exact (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _).trans
    (Nat.pow_le_pow_right hb ((by decide : 3 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left (by omega) _)))

theorem iteratedBudget_comp {d M C D : ℕ} (hM : 1 ≤ M) :
    budget d (budget d M C) D ≤ budget d M (C + D + 1) := by
  let B := (d + 2) * M
  let e := (d + 2) ^ (3 * C)
  let f := (d + 2) ^ (3 * D)
  have hB : 0 < B := by dsimp [B]; positivity
  have he : 1 ≤ e := Nat.one_le_pow _ _ (by omega)
  change ((d + 2) * B ^ e) ^ f ≤ B ^ ((d + 2) ^ (3 * (C + D + 1)))
  calc
    _ ≤ (B ^ (e + 1)) ^ f := by
      rw [pow_succ, mul_comm (B ^ e) B]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hM)) _
    _ = B ^ ((e + 1) * f) := by rw [pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right hB
      rw [show 3 * (C + D + 1) = 3 * C + 3 + 3 * D by omega, pow_add, pow_add]
      change (e + 1) * f ≤ (e * (d + 2) ^ 3) * f
      have h : 2 ≤ (d + 2) ^ 3 :=
        (by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left (by omega) _)
      have hmul := Nat.mul_le_mul_left e h
      exact Nat.mul_le_mul_right _ (by omega)

theorem adaptedBasisFromGridsFromChart.{a,b} : adaptedBasisFromGridsStatement.{a,b} := by
  intro s k
  obtain ⟨D, C, hc⟩ := Chart.coordinateChanges.{a,b} s k
  refine ⟨15, ?_⟩
  intro N d M F Γ b hs hM hb hf inner outer hi ho hgrid
  have hexp : Function.Bijective N.exp :=
    ⟨(Bch.diffeomorphism N).1.injective, (Bch.diffeomorphism N).2.1.surjective⟩
  obtain ⟨Y, hYΓ, hY⟩ := filteredLatticeOfGrids hf hs hexp Γ hgrid
  obtain ⟨v, hv, htail, hpos, hvHeight, hgen⟩ := bounded_tail_generators hf hs hexp Γ hgrid
  obtain ⟨a, ha, hat⟩ := triangular_basis b v htail (fun i => (hpos i).ne')
  have hF : IsAdaptedFlag Y.toFilteredLieGroup a := by
    rw [hY]
    simpa only [IsAdaptedFlag, hat] using hf
  let H₁ := budget d M 1
  let H₂ := budget d M 2
  let H := budget d M 15
  have h₁ : ∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) H₁ := by
    intro i j
    obtain ⟨r, hcast, hh⟩ := hvHeight i j
    rw [ha]
    refine ⟨r, hcast, hh.trans ?_⟩
    exact_mod_cast (show inner * outer ^ 2 ≤ H₁ from
      (Nat.mul_le_mul hi (Nat.pow_le_pow_left ho _)).trans
        (by simpa only [pow_succ, mul_comm M] using budget_start (d := d) hM))
  have hM₁ : 1 ≤ H₁ := hM.trans (inputHeight_le_budget (C := 1) hM)
  obtain ⟨hh, _⟩ := RationalOps.iteratedGrowth d M 1 d hM le_rfl
  have h₁₂ : H₁ ≤ H₂ := hh.1
  have hInv : RationalOpsSpec.inverseBound d H₁ ≤ H₂ := hh.2.2.2.2.1
  have hforward : ∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) H₂ := by
    intro i j
    obtain ⟨r, hr, h⟩ := h₁ i j
    exact ⟨r, hr, h.trans (by exact_mod_cast h₁₂)⟩
  have hback : ∀ i j, RationalEntryHeightAtMost (a.repr (b i) j) H₂ := by
    intro i j
    obtain ⟨r, hr, h⟩ := boundedInverseBasis b a hM₁ h₁ i j
    exact ⟨r, hr, h.trans (by exact_mod_cast hInv)⟩
  have hM₂ : 1 ≤ H₂ := hM₁.trans h₁₂
  have haRat : ChartSpec.RationalBasis a (budget d H₂ 11) :=
    Chart.transport N N d d H₂ b a LinearMap.id LinearMap.id hM₂
      (fun i j l => by
        obtain ⟨r, hr, h⟩ := hb i j l
        exact ⟨r, hr, h.trans (by exact_mod_cast inputHeight_le_budget (d := d) (C := 2) hM)⟩)
      hforward hback (fun _ _ => rfl)
  have hHa : budget d H₂ 11 ≤ H := by
    have hc' := iteratedBudget_comp (d := d) (C := 2) (D := 11) hM
    exact hc'.trans (RationalOps.iteratedGrowth d M 14 d hM le_rfl).1.1
  have h₂H : H₂ ≤ H := (inputHeight_le_budget (C := 11) hM₂).trans hHa
  have haH : ChartSpec.RationalBasis a H := by
    intro i j l
    obtain ⟨r, hr, h⟩ := haRat i j l
    exact ⟨r, hr, h.trans (by exact_mod_cast hHa)⟩
  have hH1 : 1 ≤ H := hM₂.trans h₂H
  obtain ⟨_, hlA, hrA, _⟩ := hc N d H Y.toFilteredLieGroup a hs hH1 haH (respectsFlag hF)
  have hLog : Function.Bijective (ChartSpec.logCoords a) :=
    ⟨by
      intro g h heq
      rw [← expCoords_logCoords a hexp g, ← expCoords_logCoords a hexp h, heq],
      fun x => ⟨expCoords a x, logCoords_expCoords a hexp x⟩⟩
  have hOrdered : Function.Bijective (orderedExponential (fun i => a i)) := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact hlA.injective (congrArg (ChartSpec.logCoords a) hxy)
    · intro g
      obtain ⟨x, hx⟩ := hrA.surjective (ChartSpec.logCoords a g)
      exact ⟨x, hLog.1 hx⟩
  have hInt := integral_of_tail_generators hf hs hexp Γ v hv htail hgen
  let B : AdaptedIntegralBasis Y d :=
    { basis := a
      ideal_tail := fun j x z hz => tail_le a (Nat.le_succ j) (hF.1 j x z hz)
      adapted_tail := hF.2
      bijective := hOrdered
      integral := by simpa only [hYΓ, ha] using hInt }
  refine ⟨Y, B, hYΓ, fun i => congrArg (fun F : FilteredLieGroup N k => F.layer i) hY,
    hat, ⟨?_, ?_⟩, haH⟩
  · intro i j
    obtain ⟨r, hr, h⟩ := hforward i j
    exact ⟨r, hr, h.trans (by exact_mod_cast h₂H)⟩
  · intro i j
    obtain ⟨r, hr, h⟩ := hback i j
    exact ⟨r, hr, h.trans (by exact_mod_cast h₂H)⟩

end Tail

section SmoothRealization

open LieAlgebrasAndRepresentations Function Topology
open scoped LocalUniformity.BchPolynomialSpec

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem contDiff_bchLaw {A : Type*} [LieRing A] [LieAlgebra ℝ A]
    (c : A ≃ₗ[ℝ] V) (s : ℕ) :
    ContDiff ℝ ∞ (fun p : V × V =>
      c (BchPolynomialSpec.lawValue s (c.symm p.1) (c.symm p.2))) := by
  let ad : V →ₗ[ℝ] V →ₗ[ℝ] V :=
    { toFun := fun x => c.toLinearMap.comp ((LieAlgebra.ad ℝ A (c.symm x)).comp c.symm.toLinearMap)
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro r x; ext z; simp }
  let bracket : V →L[ℝ] V →L[ℝ] V :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp ad).toContinuousLinearMap
  have word (w : NilpotentBCH.Word (FormalBCH.Two ℚ)) :
      ContDiff ℝ ∞ (fun p : V × V => c (w.eval (k := ℚ) (NilpotentBCH.inputMap (c.symm p.1) (c.symm p.2)))) := by
    induction w with
    | letter i =>
      change ContDiff ℝ ∞ (fun p : V × V => c ((i 0 : ℝ) • c.symm p.1 + (i 1 : ℝ) • c.symm p.2))
      simpa only [map_add, map_smul, LinearEquiv.apply_symm_apply] using
        (contDiff_fst.const_smul (i 0 : ℝ)).add (contDiff_snd.const_smul (i 1 : ℝ))
    | bracket x y hx hy =>
      convert (bracket.contDiff.comp hx).clm_apply hy using 1
      funext p
      simp [bracket, ad, NilpotentBCH.Word.eval]
  change ContDiff ℝ ∞ (fun p : V × V =>
    c ((NilpotentBCH.truncatedPolynomial ℚ s).eval (k := ℚ) (NilpotentBCH.inputMap (c.symm p.1) (c.symm p.2))))
  generalize NilpotentBCH.truncatedPolynomial ℚ s = P
  induction P with
  | nil => simpa [NilpotentBCH.Polynomial.eval] using (contDiff_const (c := (0 : V)))
  | cons x xs ih =>
    change ContDiff ℝ ∞ (fun p : V × V =>
      c ((x.1 : ℝ) • x.2.eval (k := ℚ) (NilpotentBCH.inputMap (c.symm p.1) (c.symm p.2)) +
        NilpotentBCH.Polynomial.eval (NilpotentBCH.inputMap (c.symm p.1) (c.symm p.2)) xs))
    simpa only [map_add, map_smul] using ((word x.2).const_smul (x.1 : ℝ)).add ih

variable {G : Type v} [TopologicalSpace G] [Group G] [Group.IsNilpotent G]

/-- Smooth multiplication in global coordinates gives a Lie-group structure
on the underlying group with its given topology. -/
private noncomputable abbrev groupFromGlobalChart (e : V ≃ₜ G)
    (hmul : ContDiff ℝ ∞ (fun p : V × V => e.symm (e p.1 * e p.2)))
    (hinv : ∀ x, e (-x) = (e x)⁻¹) : NilpotentLieGroup.{u,v} := by
  let h := e.symm.isOpenEmbedding
  letI := h.singletonChartedSpace
  letI : IsManifold 𝓘(ℝ, V) ∞ G := h.isManifold_singleton
  have he : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e.symm := contMDiff_isOpenEmbedding h
  letI : LieGroup 𝓘(ℝ, V) ∞ G := {
    contMDiff_mul := by
      apply ContMDiff.of_comp_isOpenEmbedding h
      have hp := (he.comp contMDiff_fst).prodMk_space (he.comp contMDiff_snd)
      apply (hmul.contMDiff.comp hp).congr
      intro p
      simp
    contMDiff_inv := by
      apply ContMDiff.of_comp_isOpenEmbedding h
      apply (contDiff_id.neg.contMDiff.comp he).congr
      intro g
      change e.symm g⁻¹ = -e.symm g
      rw [show g⁻¹ = e (-e.symm g) by rw [hinv, e.apply_symm_apply], e.symm_apply_apply] }
  letI : T2Space G := e.symm.isEmbedding.t2Space
  letI : SecondCountableTopology G := e.symm.isEmbedding.secondCountableTopology
  letI : SimplyConnectedSpace G := e.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance
  exact { Model := V, G := G }

set_option backward.isDefEq.respectTransparency false in
private theorem globalChart_exponential (e : V ≃ₜ G)
    (hmul : ContDiff ℝ ∞ (fun p : V × V => e.symm (e p.1 * e p.2)))
    (hinv : ∀ x, e (-x) = (e x)⁻¹)
    (hzero : e 0 = 1)
    (hradial : ∀ (x : V) (t r : ℝ), e ((t + r) • x) = e (t • x) * e (r • x)) :
    let P := groupFromGlobalChart e hmul hinv
    ∃ D : V ≃ₗ[ℝ] P.Algebra, ∀ x, P.exp (D x) = e x := by
  dsimp only
  let P := groupFromGlobalChart e hmul hinv
  change ∃ D : V ≃ₗ[ℝ] P.Algebra, _
  let := e.symm.isOpenEmbedding.singletonChartedSpace
  let : LieGroup 𝓘(ℝ, V) ∞ G := P.lieGroup
  have he : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e := by
    apply ContMDiff.of_comp_isOpenEmbedding e.symm.isOpenEmbedding
    convert (contMDiff_id : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (id : V → V)) using 1
    exact funext e.symm_apply_apply
  have he' : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e.symm :=
    contMDiff_isOpenEmbedding e.symm.isOpenEmbedding
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  let D₀ : V →ₗ[ℝ] P.Algebra := (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e 0).toLinearMap
  let D₁ : P.Algebra →ₗ[ℝ] V := (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (e 0)).toLinearMap
  have h₁ : LeftInverse D₁ D₀ := by
    intro x
    have h := mfderiv_comp_apply (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
      (0 : V) ((he'.mdifferentiable hne) (e 0)) ((he.mdifferentiable hne) 0) x
    have hcomp : (e.symm : G → V) ∘ e = id := funext e.symm_apply_apply
    rw [hcomp, mfderiv_id] at h
    exact h.symm
  have h₂ : RightInverse D₁ D₀ := by
    intro x
    have h := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
      (e 0) ((he.mdifferentiable hne) 0) ((he'.mdifferentiable hne) (e 0)) (e.symm_apply_apply 0) x
    have hcomp : (e : V → G) ∘ e.symm = id := funext e.apply_symm_apply
    rw [hcomp, mfderiv_id] at h
    exact h.symm
  let D : V ≃ₗ[ℝ] P.Algebra :=
    { D₀ with invFun := D₁, left_inv := h₁, right_inv := h₂ }
  have heD : P.IsExponential (fun z => e (D.symm z)) := by
    refine ⟨by simpa only [map_zero] using hzero, ?_⟩
    intro z
    obtain ⟨x, rfl⟩ := D.surjective z
    have hcurveD (r : ℝ) : D.symm (r • D x) = r • x := by rw [map_smul, D.symm_apply_apply]
    simp only [hcurveD]
    have hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (fun t : ℝ => e (t • x)) :=
      he.comp (contDiff_id.smul contDiff_const).contMDiff
    refine ⟨hr.of_le (by simp), ?_⟩
    intro t
    have hl : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (fun g : G => e (t • x) * g) := by
      exact contMDiff_const.mul contMDiff_id
    let m : ℝ →L[ℝ] V := (1 : ℝ →L[ℝ] ℝ).smulRight x
    have hm (a : ℝ) : m a = a • x := by simp [m]
    have hcurve : (fun r : ℝ => e (r • x)) = (e : V → G) ∘ m := funext fun r => by simp [hm]
    have hinit : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun r : ℝ => e (r • x)) 0 (1 : ℝ) = D x := by
      have hc := mfderiv_comp_apply_of_eq (I' := 𝓘(ℝ, V)) (y := (0 : V)) (0 : ℝ)
        ((he.mdifferentiable hne) 0) (m.contDiff.contMDiff.mdifferentiableAt hne) (by simp [hm]) (1 : ℝ)
      have hm' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) m 0 (1 : ℝ) = x := by
        rw [m.hasFDerivAt.hasMFDerivAt.mfderiv]
        exact (hm 1).trans (one_smul ℝ x)
      exact (congrArg (fun f => (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) f 0 (1 : ℝ) : V)) hcurve).trans
        (hc.trans (congrArg D₀ hm'))
    have hshift {a : ℝ} : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => a + r) 0 (1 : ℝ) = (1 : ℝ) := by
      have h : HasFDerivAt (fun r : ℝ => a + r) (0 + ContinuousLinearMap.id ℝ ℝ) 0 :=
        (hasFDerivAt_const a 0).add (hasFDerivAt_id (0 : ℝ))
      rw [h.hasMFDerivAt.mfderiv]
      change ((0 : ℝ →L[ℝ] ℝ) + ContinuousLinearMap.id ℝ ℝ) 1 = 1
      simp
    have heq : (fun r : ℝ => e (t • x) * e (r • x)) =
        (fun r : ℝ => e ((t + r) • x)) := funext fun r => (hradial x t r).symm
    have hleft := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
      (0 : ℝ) ((hl.mdifferentiable hne) 1) ((hr.mdifferentiable hne) 0) (by rw [zero_smul, hzero]) (1 : ℝ)
    have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => t + r) :=
      contMDiff_const.add contMDiff_id
    have hright := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, V))
      (0 : ℝ) ((hr.mdifferentiable hne) t)
      (ht.mdifferentiable hne 0) (add_zero t) (1 : ℝ)
    rw [hinit] at hleft
    rw [hshift] at hright
    have hfun : (fun r : ℝ => e (D.symm (r • D x))) = (fun r : ℝ => e (r • x)) :=
      funext fun r => congrArg e (hcurveD r)
    have hval := congrArg (fun f : ℝ → G => (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) f t (1 : ℝ) : V)) hfun
    have hinvariant := congrArg (fun g : G => (mulInvariantVectorField (D x) g : V))
      (congrFun hfun t)
    exact hval.trans (hright.symm.trans ((congrArg
      (fun f => (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) f 0 (1 : ℝ) : V)) heq.symm).trans
        (hleft.trans hinvariant.symm)))
  refine ⟨D, fun x => ?_⟩
  have h := congrFun ((ExpDerivative.exponential P).2 _ heD) (D x)
  simpa only [D.symm_apply_apply] using h.symm

private theorem coefficient_bch_scale {A : Type*} [LieRing A] [LieAlgebra ℝ A]
    (n : ℕ) (x y : A) (t : ℝ) :
    (NilpotentBCH.coefficientPolynomial ℚ n).eval (NilpotentBCH.inputMap (t • x) (t • y)) =
    t ^ n • (NilpotentBCH.coefficientPolynomial ℚ n).eval (NilpotentBCH.inputMap x y) := by
  have hw (w : NilpotentBCH.Word (FormalBCH.Two ℚ)) :
      w.eval (k := ℚ) (NilpotentBCH.inputMap (t • x) (t • y)) =
        t ^ w.length • w.eval (k := ℚ) (NilpotentBCH.inputMap x y) := by
    induction w with
    | letter a =>
      change (a 0 : ℝ) • (t • x) + (a 1 : ℝ) • (t • y) =
        t ^ 1 • ((a 0 : ℝ) • x + (a 1 : ℝ) • y)
      rw [pow_one, smul_add, smul_comm (a 0 : ℝ) t, smul_comm (a 1 : ℝ) t]
    | bracket a b ha hb =>
      simp only [NilpotentBCH.Word.eval, NilpotentBCH.Word.length,
        ha, hb, smul_lie, lie_smul, pow_add, mul_smul]
      exact smul_comm _ _ _
  have hp := (NilpotentBCH.coefficient_spec ℚ n).1
  generalize NilpotentBCH.coefficientPolynomial ℚ n = p at hp ⊢
  induction p with
  | nil => simp [NilpotentBCH.Polynomial.eval]
  | cons a w ih =>
    have ha : a.2.length = n := hp a (by simp)
    have htail : NilpotentBCH.Polynomial.Homogeneous (k := ℚ) w n :=
      fun b hb => hp b (List.mem_cons_of_mem _ hb)
    change (a.1 : ℝ) • a.2.eval (NilpotentBCH.inputMap (t • x) (t • y)) +
        NilpotentBCH.Polynomial.eval (NilpotentBCH.inputMap (t • x) (t • y)) w =
      t ^ n • ((a.1 : ℝ) • a.2.eval (NilpotentBCH.inputMap x y) +
        NilpotentBCH.Polynomial.eval (NilpotentBCH.inputMap x y) w)
    rw [hw, ha, ih htail, smul_add, smul_comm (a.1 : ℝ) (t ^ n)]

private theorem bchLaw_eq_sum {A : Type*} [LieRing A] [LieAlgebra ℝ A]
    (n : ℕ) (x y : A) :
    BchPolynomialSpec.lawValue n x y =
      ∑ i ∈ Finset.range (n + 1),
        (NilpotentBCH.coefficientPolynomial ℚ i).eval (NilpotentBCH.inputMap x y) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    change NilpotentBCH.Polynomial.eval _ ((List.range 1).flatMap (NilpotentBCH.coefficientPolynomial ℚ)) = _
    rw [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact NilpotentBCH.product_succ n x y

/-- The bracket is determined by the quadratic coefficient of the BCH law
on pairs of radial inputs. -/
private theorem linearEquiv_preserves_bracket_of_bch
    {A B : Type*} [LieRing A] [LieAlgebra ℝ A] [LieRing B] [LieAlgebra ℝ B]
    (D : A ≃ₗ[ℝ] B) (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : ∀ x y, D (BchPolynomialSpec.lawValue m x y) =
      BchPolynomialSpec.lawValue n (D x) (D y)) (x y : A) :
    D ⁅x, y⁆ = ⁅D x, D y⁆ := by
  let a i := (NilpotentBCH.coefficientPolynomial ℚ i).eval (NilpotentBCH.inputMap x y)
  let b i := (NilpotentBCH.coefficientPolynomial ℚ i).eval (NilpotentBCH.inputMap (D x) (D y))
  let basis := Module.Basis.ofVectorSpace ℝ B
  apply basis.repr.injective
  ext j
  let f : B →ₗ[ℝ] ℝ := basis.coord j
  let p : Polynomial ℝ := ∑ i ∈ Finset.range (m + 1), Polynomial.monomial i (f (D (a i)))
  let q : Polynomial ℝ := ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (f (b i))
  have hpq : p = q := by
    apply Polynomial.funext
    intro t
    have ht := congrArg f (h (t • x) (t • y))
    simp only [map_smul, bchLaw_eq_sum, coefficient_bch_scale, map_sum, smul_eq_mul] at ht
    simpa [p, q, a, b, Polynomial.eval_finsetSum, mul_comm] using ht
  have hcoeff : f (D (a 2)) = f (b 2) := by
    have hp := congrArg (fun P : Polynomial ℝ => P.coeff 2) hpq
    simpa [p, q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      show 2 < m + 1 by omega, show 2 < n + 1 by omega] using hp
  have ha : a 2 = (2 : ℝ)⁻¹ • ⁅x, y⁆ := (BchPolynomial.firstTerms x y).2.2
  have hb : b 2 = (2 : ℝ)⁻¹ • ⁅D x, D y⁆ := (BchPolynomial.firstTerms (D x) (D y)).2.2
  rw [ha, hb, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hcoeff
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) hcoeff

/-- A nilpotent BCH model identifies the tangent Lie algebra and exponential
of the group defined by its global chart. -/
private theorem realizeBchGroup {A : Type u} [LieRing A] [LieAlgebra ℝ A]
    (c : A ≃ₗ[ℝ] V) (e : V ≃ₜ G) (s : ℕ)
    (hs : LieModule.lowerCentralSeries ℝ A A s = ⊥)
    (hmul : ∀ x y, e (c (BchPolynomialSpec.lawValue s x y)) = e (c x) * e (c y))
    (hinv : ∀ x, e (-x) = (e x)⁻¹)
    (hzero : e 0 = 1)
    (hradial : ∀ (x : V) (t r : ℝ), e ((t + r) • x) = e (t • x) * e (r • x)) :
    ∃ (P : NilpotentLieGroup.{u,v}) (f : P.G ≃* G) (L : P.Algebra ≃ₗ⁅ℝ⁆ A),
      Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
      ∀ z, f (P.exp z) = e (c (L z)) := by
  have hm : ContDiff ℝ ∞ (fun p : V × V => e.symm (e p.1 * e p.2)) := by
    convert contDiff_bchLaw c s using 1
    funext ⟨x, y⟩
    rw [← c.apply_symm_apply x, ← c.apply_symm_apply y, ← hmul, e.symm_apply_apply]
    simp
  let P := groupFromGlobalChart e hm hinv
  let : ChartedSpace V G := P.charts
  let : LieGroup 𝓘(ℝ, V) ∞ G := P.lieGroup
  let : LieGroup 𝓘(ℝ, V) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨D, hD⟩ := globalChart_exponential e hm hinv hzero hradial
  change ∀ x, P.exp (D x) = e x at hD
  let E : A ≃ₗ[ℝ] P.Algebra := c.trans D
  have hE (x : A) : P.exp (E x) = e (c x) := hD _
  have heq : Function.Injective P.exp := by
    intro x y h
    obtain ⟨x, rfl⟩ := D.surjective x
    obtain ⟨y, rfl⟩ := D.surjective y
    rw [hD, hD] at h
    exact congrArg D (e.injective h)
  let : LieRing.IsNilpotent P.Algebra := ExpDerivative.nilpotentAlgebra P
  obtain ⟨t, ht⟩ := LieModule.IsNilpotent.nilpotent (R := ℝ) (L := P.Algebra)
    (M := P.Algebra)
  have hfront : LieModule.lowerCentralSeries ℝ A A (max s 2) = ⊥ :=
    bot_unique ((LieModule.antitone_lowerCentralSeries ℝ A A (le_max_left s 2)).trans hs.le)
  have hback : LieModule.lowerCentralSeries ℝ P.Algebra P.Algebra (max t 2) = ⊥ :=
    bot_unique ((LieModule.antitone_lowerCentralSeries ℝ P.Algebra P.Algebra
      (le_max_left t 2)).trans ht.le)
  have hE' (x y : A) : E (BchPolynomialSpec.lawValue (max s 2) x y) =
      BchPolynomialSpec.lawValue (max t 2) (E x) (E y) := by
    have hsame : BchPolynomialSpec.lawValue s x y =
        BchPolynomialSpec.lawValue (max s 2) x y :=
      BchPolynomial.naturality s (max s 2) hs hfront (LieHom.id : A →ₗ⁅ℝ⁆ A) x y
    apply heq
    rw [← hsame, hE, hmul, BchPolynomial.exponential P (max t 2), hE, hE]
    simpa only [NilpotentLieGroup.lowerCentral, Nat.add_sub_cancel] using hback
  let L : A ≃ₗ⁅ℝ⁆ P.Algebra :=
    { E with map_lie' := fun {x y} =>
        linearEquiv_preserves_bracket_of_bch E _ _ (le_max_right ..) (le_max_right ..) hE' x y }
  have hlcs : P.lowerCentral (s + 1) = ⊥ := by
    change LieModule.lowerCentralSeries ℝ P.Algebra P.Algebra (s + 1 - 1) = ⊥
    rw [Nat.add_sub_cancel, ← LieIdeal.lowerCentralSeries_map_eq s L.surjective, hs]
    exact LieIdeal.map_eq_bot_iff.mpr bot_le
  refine ⟨P, MulEquiv.refl G, L.symm, continuous_id, continuous_id, hlcs, ?_⟩
  intro z
  change P.exp z = e (c (L.symm z))
  have hL : E (L.symm z) = z := L.apply_symm_apply z
  simpa only [hL] using hE (L.symm z)

end SmoothRealization

/-- Smooth realization of the actual exponential subgroup of a Lie
subalgebra, with its original subspace topology. -/
theorem realizeExponentialSubgroup {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) (S : LieSubalgebra ℝ N.Algebra)
    (U : Subgroup N.G) (hU : (U : Set N.G) = N.exp '' (S : Set N.Algebra)) :
    ∃ (P : NilpotentLieGroup.{u,v}) (f : P.G ≃* U) (L : P.Algebra ≃ₗ⁅ℝ⁆ S),
      Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
      ∀ z, (f (P.exp z) : N.G) = N.exp (L z : S) := by
  obtain ⟨hleft, hright, hExp, hLog⟩ := Bch.diffeomorphism N
  let E : N.Algebra ≃ₜ N.G :=
    ⟨⟨N.exp, N.log, hleft, hright⟩, hExp.continuous, hLog.continuous⟩
  let e : S ≃ₜ U := (E.isEmbedding.homeomorphImage (S : Set N.Algebra)).trans
    (Homeomorph.setCongr hU.symm)
  have he (x : S) : (e x : N.G) = N.exp x := rfl
  have hSS : LieModule.lowerCentralSeries ℝ S S s = ⊥ := by
    apply LieIdeal.bot_of_map_eq_bot (f := S.incl) Subtype.val_injective
    exact bot_unique ((LieIdeal.map_lowerCentralSeries_le (f := S.incl) s).trans
      (by simpa [NilpotentLieGroup.lowerCentral] using hs.le))
  have hmul (x y : S) : e (BchPolynomialSpec.lawValue s x y) = e x * e y := by
    apply Subtype.ext
    simp only [he, Subgroup.coe_mul]
    rw [show (BchPolynomialSpec.lawValue s x y : S).val =
      BchPolynomialSpec.lawValue s x.val y.val from
        BchPolynomial.naturality s s hSS (by simpa [NilpotentLieGroup.lowerCentral] using hs) S.incl x y]
    exact BchPolynomial.exponential N s hs x y
  have hinv (x : S) : e (-x) = (e x)⁻¹ :=
    Subtype.ext (exp_neg N x)
  have hzero : e 0 = 1 := Subtype.ext (ExpDerivative.exponential N).1.1
  have hradial (x : S) (t r : ℝ) : e ((t + r) • x) = e (t • x) * e (r • x) :=
    Subtype.ext ((ExpDerivative.oneParameter N x).2 t r)
  let : NormedAddCommGroup N.Algebra := inferInstanceAs (NormedAddCommGroup N.Model)
  let : NormedSpace ℝ N.Algebra := inferInstanceAs (NormedSpace ℝ N.Model)
  let : FiniteDimensional ℝ N.Algebra := N.finiteDimensional
  obtain ⟨P, f, L, hf, hfs, hp, h⟩ :=
    realizeBchGroup (V := S) (LinearEquiv.refl ℝ S) e s hSS hmul hinv hzero hradial
  exact ⟨P, f, L, hf, hfs, hp, fun z => congrArg Subtype.val (h z)⟩


/-- Smooth realization of the actual group quotient, with the quotient topology
and the exponential induced by the ambient exponential. -/
theorem realizeExponentialQuotient {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) (I : LieIdeal ℝ N.Algebra)
    (U : Subgroup N.G) [U.Normal] (hU : (U : Set N.G) = N.exp '' (I : Set N.Algebra)) :
    ∃ (P : NilpotentLieGroup.{u,v}) (f : P.G ≃* (N.G ⧸ U))
      (L : (N.Algebra ⧸ I) ≃ₗ⁅ℝ⁆ P.Algebra),
      Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
      ∀ z, f (P.exp (L (I.mkQ z))) = QuotientGroup.mk (N.exp z) := by
  let : NormedAddCommGroup N.Algebra := inferInstanceAs (NormedAddCommGroup N.Model)
  let : NormedSpace ℝ N.Algebra := inferInstanceAs (NormedSpace ℝ N.Model)
  let : FiniteDimensional ℝ N.Algebra := N.finiteDimensional
  let : TopologicalSpace (N.Algebra ⧸ I) :=
    inferInstanceAs (TopologicalSpace (N.Algebra ⧸ I.toSubmodule))
  obtain ⟨W, hW⟩ := I.toSubmodule.exists_isCompl
  let c : (N.Algebra ⧸ I) ≃ₗ[ℝ] W := I.toSubmodule.quotientEquivOfIsCompl W hW
  have hc : Continuous c := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact (c.toLinearMap.comp I.toSubmodule.mkQ).continuous_of_finiteDimensional
  have hcs : Continuous c.symm := by
    change Continuous ((I.toSubmodule.mkQ : N.Algebra → (N.Algebra ⧸ I)) ∘ W.subtype)
    exact I.toSubmodule.continuous_mkQ.comp continuous_subtype_val
  let C : (N.Algebra ⧸ I) ≃ₜ W := ⟨c.toEquiv, hc, hcs⟩
  obtain ⟨E, hE, hE_mul⟩ := Bch.quotient N I U hU
  let e : W ≃ₜ (N.G ⧸ U) := C.symm.trans E.symm
  have he (x : N.Algebra ⧸ I) : e (c x) = E.symm x := by
    change E.symm (c.symm (c x)) = _
    rw [c.symm_apply_apply]
  have hEk (x : N.Algebra) : e (c (I.mkQ x)) = QuotientGroup.mk (N.exp x) := by
    rw [he]
    apply E.injective
    rw [E.apply_symm_apply, hE, (Bch.diffeomorphism N).1]
  have hV : LieModule.lowerCentralSeries ℝ (N.Algebra ⧸ I) (N.Algebra ⧸ I) s = ⊥ := by
    let Q : N.Algebra →ₗ⁅ℝ⁆ (N.Algebra ⧸ I) := { I.toSubmodule.mkQ with map_lie' := by intros; rfl }
    have hQ : Function.Surjective Q := I.toSubmodule.mkQ_surjective
    rw [← LieIdeal.lowerCentralSeries_map_eq s hQ]
    have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
      simpa [NilpotentLieGroup.lowerCentral] using hs
    rw [hs', LieIdeal.map_eq_bot_iff]
    exact bot_le
  have hmul (x y : N.Algebra ⧸ I) :
      e (c (BchPolynomialSpec.lawValue s x y)) = e (c x) * e (c y) := by
    simp only [he]
    apply E.injective
    rw [hE_mul s hs, E.apply_symm_apply, E.apply_symm_apply, E.apply_symm_apply]
  have hsurj : Function.Surjective (fun x : N.Algebra => c (I.mkQ x)) :=
    c.surjective.comp I.toSubmodule.mkQ_surjective
  have hinv (x : W) : e (-x) = (e x)⁻¹ := by
    obtain ⟨x, rfl⟩ := hsurj x
    change e (-(c (I.mkQ x))) = (e (c (I.mkQ x)))⁻¹
    rw [← map_neg, ← map_neg, hEk, hEk, exp_neg, QuotientGroup.mk_inv]
  have hzero : e 0 = 1 := by
    rw [← map_zero c, ← map_zero I.mkQ, hEk, (ExpDerivative.exponential N).1.1]
    rfl
  have hradial (x : W) (t r : ℝ) : e ((t + r) • x) = e (t • x) * e (r • x) := by
    obtain ⟨x, rfl⟩ := hsurj x
    change e ((t + r) • c (I.mkQ x)) = e (t • c (I.mkQ x)) * e (r • c (I.mkQ x))
    simp only [← map_smul, hEk, (ExpDerivative.oneParameter N x).2, QuotientGroup.mk_mul]
  obtain ⟨P, f, L, hf, hfs, hp, h⟩ := realizeBchGroup c e s hV hmul hinv hzero hradial
  refine ⟨P, f, L.symm, hf, hfs, hp, fun z => ?_⟩
  rw [h, L.apply_symm_apply]
  exact hEk z

section TailSelection

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Greedy selection in decreasing index order preserves the span of every
suffix of the original family. -/
private theorem select_independent_tails {d : ℕ} (v : Fin d → A) :
    ∃ S : Finset (Fin d), LinearIndepOn K v (S : Set (Fin d)) ∧
      ∀ j : ℕ, Submodule.span K (v '' ((S : Set (Fin d)) ∩ {i | j ≤ i.val})) =
        Submodule.span K (v '' {i | j ≤ i.val}) := by
  classical
  suffices h : ∀ n ≤ d, ∃ S : Finset (Fin d),
      (∀ i ∈ S, d - n ≤ i.val) ∧ LinearIndepOn K v (S : Set (Fin d)) ∧
      ∀ j, d - n ≤ j → Submodule.span K (v '' ((S : Set (Fin d)) ∩ {i | j ≤ i.val})) =
        Submodule.span K (v '' {i | j ≤ i.val}) by
    obtain ⟨S, _, hi, hs⟩ := h d le_rfl
    exact ⟨S, hi, fun j => hs j (by omega)⟩
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨∅, by simp, ?_, ?_⟩
    · simp
    · intro j hj
      have h : {i : Fin d | j ≤ i.val} = ∅ := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        omega
      simp [h]
  | succ n ih =>
    intro hn
    obtain ⟨S, hS, hi, ht⟩ := ih (by omega)
    let j := d - (n + 1)
    let a : Fin d := ⟨j, by dsimp [j]; omega⟩
    have hnext : d - n = j + 1 := by dsimp [j]; omega
    have hSnext : ∀ i ∈ S, j + 1 ≤ i.val := by simpa only [hnext] using hS
    have heq : {i : Fin d | j ≤ i.val} = insert a {i | j + 1 ≤ i.val} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
      change _ ↔ (i.val = j ∨ _)
      omega
    have hinter : ((S : Set (Fin d)) ∩ {i | j + 1 ≤ i.val}) = S := by
      exact Set.inter_eq_left.mpr hSnext
    have hbase : Submodule.span K (v '' (S : Set (Fin d))) =
        Submodule.span K (v '' {i | j + 1 ≤ i.val}) := by
      have hh := ht (j + 1) (by omega)
      rwa [hinter] at hh
    by_cases ha : v a ∈ Submodule.span K (v '' (S : Set (Fin d)))
    · refine ⟨S, fun i hi' => (Nat.le_succ j).trans (hSnext i hi'), hi, fun l hl => ?_⟩
      obtain rfl | hlt := Nat.eq_or_lt_of_le hl
      · have hs' : ((S : Set (Fin d)) ∩ {i | j ≤ i.val}) = S :=
          Set.inter_eq_left.mpr (fun i hi' => (Nat.le_succ j).trans (hSnext i hi'))
        rw [hs', heq, Set.image_insert_eq, Submodule.span_insert, ← hbase]
        exact (sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha))).symm
      · exact ht l (by omega)
    · refine ⟨insert a S, ?_, ?_, fun l hl => ?_⟩
      · intro i h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact le_rfl
        · exact (Nat.le_succ j).trans (hSnext i h)
      · simpa only [Finset.coe_insert] using hi.insert ha
      · simp only [Finset.coe_insert]
        obtain rfl | hlt := Nat.eq_or_lt_of_le hl
        · have hs' : insert a (S : Set (Fin d)) ∩ {i | j ≤ i.val} = insert a (S : Set (Fin d)) := by
            apply Set.inter_eq_left.mpr
            intro i h
            rcases Set.mem_insert_iff.mp h with rfl | h
            · exact (le_rfl : j ≤ a.val)
            · exact (Nat.le_succ j).trans (hSnext i h)
          rw [hs', heq, Set.image_insert_eq, Set.image_insert_eq, Submodule.span_insert,
            Submodule.span_insert, hbase]
        · have hs' : insert a (S : Set (Fin d)) ∩ {i | l ≤ i.val} =
              (S : Set (Fin d)) ∩ {i | l ≤ i.val} := by
            ext i
            by_cases h : i = a
            · subst i
              have hh : ¬ l ≤ a.val := by change ¬ l ≤ j; omega
              simp [hh]
            · simp [h]
          rw [hs']
          exact ht l (by omega)

/-- A linear image has a basis obtained from the original basis in its original
order, with every original tail still spanning a tail in the image. -/
theorem orderedBasisOfSurjective {d : ℕ} (v : Fin d → A)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ (r : ℕ) (p : Fin r ↪o Fin d) (b : Module.Basis (Fin r) K A),
      r ≤ d ∧ (∀ i, b i = v (p i)) ∧
      ∀ j : ℕ, Submodule.span K (b '' {i | j ≤ (p i).val}) =
        Submodule.span K (v '' {i | j ≤ i.val}) := by
  obtain ⟨S, hS, ht⟩ := select_independent_tails (K := K) v
  let o := S.orderIsoOfFin rfl
  let p := S.orderEmbOfFin rfl
  have hspan : Submodule.span K (v '' (S : Set (Fin d))) = ⊤ := by
    simpa [hv] using ht 0
  have hind : LinearIndependent K (fun i => v (p i)) := hS.comp o o.toEquiv.injective
  have hp : Set.range (fun i => v (p i)) = v '' (S : Set (Fin d)) := by
    change Set.range (v ∘ p) = _
    rw [Set.range_comp, S.range_orderEmbOfFin rfl]
  let b := Module.Basis.mk hind (by rw [hp, hspan])
  have hb (i) : b i = v (p i) := Module.Basis.mk_apply _ _ i
  refine ⟨S.card, p, b, by simpa using S.card_le_univ, hb, fun j => ?_⟩
  rw [← ht j]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, hb]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨p i, ⟨S.orderEmbOfFin_mem rfl i, hi⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hij⟩, rfl⟩
    have hp' : i ∈ Set.range p := by
      rw [S.range_orderEmbOfFin rfl]
      exact hi
    obtain ⟨l, rfl⟩ := hp'
    exact ⟨l, hij, rfl⟩

end TailSelection

/-- A quotient admits a section which lifts all original coordinate tails
simultaneously. Its basis lifts are themselves ambient basis vectors. -/
theorem quotientBasisWithSection {N P : NilpotentLieGroup.{u,v}} {d : ℕ}
    (a : Module.Basis (Fin d) ℝ N.Algebra) (L : N.Algebra →ₗ[ℝ] P.Algebra)
    (hL : Function.Surjective L) :
    ∃ (r : ℕ) (p : Fin r ↪o Fin d) (b : Module.Basis (Fin r) ℝ P.Algebra)
      (J : P.Algebra →ₗ[ℝ] N.Algebra),
      r ≤ d ∧ Function.RightInverse J L ∧ (∀ i, J (b i) = a (p i)) ∧
      (∀ i, b i = L (a (p i))) ∧
      ∀ j, ∃ l ≤ r,
        (basisTail (fun i => a i) j).map L = basisTail (fun i => b i) l ∧
        ∀ x ∈ basisTail (fun i => b i) l, J x ∈ basisTail (fun i => a i) j := by
  classical
  have hspan : Submodule.span ℝ (Set.range (fun i => L (a i))) = ⊤ := by
    change Submodule.span ℝ (Set.range (L ∘ a)) = _
    rw [Set.range_comp, ← Submodule.map_span, a.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr hL]
  obtain ⟨r, p, b, hr, hb, ht⟩ := orderedBasisOfSurjective (K := ℝ) (fun i => L (a i)) hspan
  let J := b.constr ℝ (fun i => a (p i))
  have hJ (i) : J (b i) = a (p i) := b.constr_basis ℝ _ i
  have hJL : L.comp J = LinearMap.id := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.id_apply, hJ, hb]
  refine ⟨r, p, b, J, hr, fun x => LinearMap.congr_fun hJL x, hJ, hb, fun j => ?_⟩
  let S : Set ℕ := {n | ∃ i : Fin r, i.val = n ∧ j ≤ (p i).val}
  have htail : ∃ l ≤ r, {i : Fin r | j ≤ (p i).val} = {i : Fin r | l ≤ i.val} := by
    by_cases hs : S.Nonempty
    · let l := Nat.find hs
      obtain ⟨i, hi, hj⟩ := Nat.find_spec hs
      have hmin (i : Fin r) (h : j ≤ (p i).val) : l ≤ i.val := Nat.find_min' hs ⟨i, rfl, h⟩
      refine ⟨l, by omega, ?_⟩
      ext k
      refine ⟨hmin k, fun hk => hj.trans ?_⟩
      change l ≤ k.val at hk
      change i.val = l at hi
      have hle : i ≤ k := by change i.val ≤ k.val; omega
      exact p.monotone hle
    · refine ⟨r, le_rfl, ?_⟩
      ext i
      constructor
      · intro hi
        exact False.elim (hs ⟨i.val, i, rfl, hi⟩)
      · intro hi
        exact False.elim ((Nat.not_le_of_lt i.isLt) hi)
  obtain ⟨l, hl, he⟩ := htail
  refine ⟨l, hl, ?_, ?_⟩
  · rw [basisTail, Submodule.map_span, ← Set.image_comp]
    change Submodule.span ℝ ((fun i => L (a i)) '' {i | j ≤ i.val}) = _
    rw [← ht j, he]
    rfl
  · intro x hx
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
      rw [map_add]
      exact Submodule.add_mem _ hx hy) (fun r x _ hx => by
      rw [map_smul]
      exact Submodule.smul_mem _ r hx) hx
    rintro _ ⟨i, hi, rfl⟩
    rw [hJ]
    have hd : i ∈ {i : Fin r | j ≤ (p i).val} := he.symm ▸ hi
    exact Submodule.subset_span ⟨p i, hd, rfl⟩

/-- An injective linear map admits coordinates obtained by choosing an
increasing subsequence of the ambient coordinate functionals. In these
coordinates the inverse images of the ambient tails are again tails. -/
theorem subgroupBasisWithPivotTails {N P : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (a : Module.Basis (Fin d) ℝ N.Algebra)
    (a₀ : Module.Basis (Fin e) ℝ P.Algebra) (L : P.Algebra →ₗ[ℝ] N.Algebra)
    (hL : Function.Injective L) :
    ∃ (p : Fin e ↪o Fin d) (b : Module.Basis (Fin e) ℝ P.Algebra),
      (∀ x i, b.repr x i = a.repr (L x) (p i)) ∧
      ∀ j, ∃ l ≤ e,
        (∀ i : Fin e, l ≤ i.val ↔ j ≤ (p i).val) ∧
        (basisTail (fun i => a i) j).comap L = basisTail (fun i => b i) l := by
  let : Module.Free ℝ P.Algebra := Module.Free.of_basis a₀
  let : Module.Finite ℝ P.Algebra := Module.Finite.of_basis a₀
  let v (i : Fin d) := L.dualMap (a.dualBasis i.rev)
  have hv : Submodule.span ℝ (Set.range v) = ⊤ := by
    have h : Set.range v = L.dualMap '' Set.range a.dualBasis := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨a.dualBasis i.rev, ⟨i.rev, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i.rev, by simp [v]⟩
    rw [h, ← Submodule.map_span, a.dualBasis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr (LinearMap.dualMap_surjective_of_injective hL)]
  obtain ⟨r, p₀, D, _, hD, ht⟩ := orderedBasisOfSurjective (K := ℝ) v hv
  have hr : r = e := by
    have h₁ := Module.finrank_eq_card_basis D
    have h₂ := Module.finrank_eq_card_basis a₀.dualBasis
    simpa using h₁.symm.trans h₂
  subst r
  let p : Fin e ↪o Fin d :=
    OrderEmbedding.ofStrictMono (fun i => (p₀ i.rev).rev)
      ((Fin.rev_strictAnti.comp_strictMono p₀.strictMono).comp Fin.rev_strictAnti)
  let B := D.dualBasis.map (Module.evalEquiv ℝ P.Algebra).symm
  let b := B.reindex Fin.revPerm
  have hb (x : P.Algebra) (i : Fin e) : b.repr x i = a.repr (L x) (p i) := by
    change ((B.reindex Fin.revPerm).repr x) i = _
    rw [Module.Basis.repr_reindex_apply, Module.Basis.map_repr, LinearEquiv.symm_symm]
    change D.dualBasis.repr (Module.evalEquiv ℝ P.Algebra x) i.rev = _
    rw [Module.Basis.dualBasis_repr, Module.evalEquiv_apply, Module.Dual.eval_apply]
    change D i.rev x = _
    rw [hD]
    exact a.dualBasis_apply _ _
  refine ⟨p, b, hb, fun j => ?_⟩
  let T : Set ℕ := {n | ∃ i : Fin e, i.val = n ∧ j ≤ (p i).val}
  have hcut : ∃ l ≤ e, ∀ i : Fin e, l ≤ i.val ↔ j ≤ (p i).val := by
    by_cases h : T.Nonempty
    · let l := Nat.find h
      obtain ⟨i, hi, hj⟩ := Nat.find_spec h
      change i.val = l at hi
      refine ⟨l, by omega, fun k => ⟨?_, fun hk => Nat.find_min' h ⟨k, rfl, hk⟩⟩⟩
      intro hk
      have hik : i ≤ k := by change i.val ≤ k.val; omega
      exact hj.trans (p.monotone hik)
    · refine ⟨e, le_rfl, fun i => ⟨fun hi => False.elim (i.isLt.not_ge hi), fun hi => ?_⟩⟩
      exact False.elim (h ⟨i.val, i, rfl, hi⟩)
  obtain ⟨l, hl, hh⟩ := hcut
  refine ⟨l, hl, hh, ?_⟩
  ext x
  change L x ∈ basisTail (fun i => a i) j ↔ x ∈ basisTail (fun i => b i) l
  rw [mem_tail_iff, mem_tail_iff]
  constructor
  · intro hx i hi
    rw [hb]
    exact hx (p i) (by have h := (hh i).mpr; omega)
  · intro hx i hi
    let f : Module.Dual ℝ P.Algebra := L.dualMap (a.dualBasis i)
    have hrev (k : Fin d) : d - j ≤ k.val ↔ (k.rev : Fin d).val < j := by
      simp only [Fin.val_rev]
      omega
    have hf : f ∈ Submodule.span ℝ (v '' {i : Fin d | d - j ≤ i.val}) := by
      refine Submodule.subset_span ⟨i.rev, (hrev i.rev).mpr (by simpa using hi), ?_⟩
      simp [f, v]
    rw [← ht (d - j)] at hf
    rw [← Module.Basis.dualBasis_apply]
    change f x = 0
    have hvanish (g : Module.Dual ℝ P.Algebra)
        (hg : g ∈ Submodule.span ℝ (D '' {k : Fin e | d - j ≤ (p₀ k).val})) : g x = 0 := by
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨k, hk, rfl⟩ := hg
        have hk' : (p (k.rev) : ℕ) < j := by simpa [p] using (hrev (p₀ k)).mp hk
        have hk'' : (k.rev : ℕ) < l := by have h := (hh k.rev).mp; omega
        have hz := hx k.rev hk''
        rw [hb] at hz
        rw [hD]
        simpa [v, p, Module.Basis.dualBasis_apply] using hz
      | zero => rfl
      | add g h _ _ hg hh => exact (LinearMap.add_apply g h x).trans (by rw [hg, hh, add_zero])
      | smul r g _ hg => exact (LinearMap.smul_apply r g x).trans (by rw [hg, smul_zero])
    exact hvanish f hf

theorem subgroupBasisByCoordinates {N P : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (a : Module.Basis (Fin d) ℝ N.Algebra)
    (a₀ : Module.Basis (Fin e) ℝ P.Algebra) (L : P.Algebra →ₗ[ℝ] N.Algebra)
    (hL : Function.Injective L) :
    ∃ (p : Fin e ↪o Fin d) (b : Module.Basis (Fin e) ℝ P.Algebra),
      (∀ x i, b.repr x i = a.repr (L x) (p i)) ∧
      ∀ j, ∃ l ≤ e,
        (basisTail (fun i => a i) j).comap L = basisTail (fun i => b i) l := by
  obtain ⟨p, b, hb, ht⟩ := subgroupBasisWithPivotTails a a₀ L hL
  exact ⟨p, b, hb, fun j => by
    obtain ⟨l, hl, _, htail⟩ := ht j
    exact ⟨l, hl, htail⟩⟩

private theorem entryHeight_mono {x : ℝ} {M H : ℕ} (h : M ≤ H)
    (hx : RationalEntryHeightAtMost x M) : RationalEntryHeightAtMost x H := by
  obtain ⟨q, hq, hheight⟩ := hx
  exact ⟨q, hq, hheight.trans (by exact_mod_cast h)⟩

private theorem inverseBound_mono {n M H : ℕ} (h : M ≤ H) :
    RationalOpsSpec.inverseBound n M ≤ RationalOpsSpec.inverseBound n H := by
  unfold RationalOpsSpec.inverseBound RationalOpsSpec.detBound
  gcongr

private theorem sumBound_mono {n M H : ℕ} (h : M ≤ H) :
    RationalOpsSpec.sumBound n M ≤ RationalOpsSpec.sumBound n H := by
  unfold RationalOpsSpec.sumBound
  gcongr

private theorem budget_mono_depth {d M c C : ℕ} (hM : 1 ≤ M) (h : c ≤ C) :
    budget d M c ≤ budget d M C := by
  apply Nat.pow_le_pow_right (by change 0 < (d + 2) * M; positivity)
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 3 h)

private theorem height_zero_or_one {x : ℝ} (h : x = 0 ∨ x = 1) :
    RationalEntryHeightAtMost x ((1 : ℕ) : ℝ) := by
  rcases h with rfl | rfl
  · exact ⟨0, by norm_num, by norm_num [rationalHeight]⟩
  · exact ⟨1, by norm_num, by norm_num [rationalHeight]⟩

private theorem basis_entry_height {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (a : Module.Basis (Fin d) ℝ N.Algebra) (i j : Fin d) :
    RationalEntryHeightAtMost (a.repr (a i) j) ((1 : ℕ) : ℝ) := by
  apply height_zero_or_one
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  split <;> simp

private theorem entryHeight_sum_mul {n M : ℕ} (hM : 1 ≤ M) (x y : Fin n → ℝ)
    (hx : ∀ i, RationalEntryHeightAtMost (x i) M)
    (hy : ∀ i, RationalEntryHeightAtMost (y i) M) :
    RationalEntryHeightAtMost (∑ i, x i * y i) (RationalOpsSpec.sumBound n (M * M) : ℕ) := by
  classical
  choose q hq hQ using hx
  choose r hr hR using hy
  have hh (i : Fin n) : RationalOpsSpec.height (q i * r i) ≤ M * M := by
    refine (RationalOps.arithmetic (q i) (r i)).1.trans (Nat.mul_le_mul ?_ ?_)
    · exact_mod_cast hQ i
    · exact_mod_cast hR i
  refine ⟨∑ i, q i * r i, ?_, ?_⟩
  · push_cast
    simp only [hq, hr]
  · change (RationalOpsSpec.height (∑ i, q i * r i) : ℝ) ≤ _
    exact_mod_cast (show RationalOpsSpec.height (∑ i, q i * r i) ≤
      RationalOpsSpec.sumBound n (M * M) from
        by simpa using (RationalOps.sumProduct (fun i => q i * r i) (M * M)
          (Nat.mul_pos hM hM) hh).1)

private theorem basis_equivFun_symm_single {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (i : Fin d) :
    b.equivFun.symm (Pi.single i 1) = b i := by
  apply b.equivFun.injective
  ext j
  simp [Pi.single_apply]

theorem controlledSubgroupBasis.{a,b} : controlledSubgroupBasisStatement.{a,b} := by
  intro N P d e k M F a a₀ L hL hM hf ha hL₀
  obtain ⟨p, b, hp, ht⟩ := subgroupBasisWithPivotTails a a₀ L.toLinearMap hL
  have he : e ≤ d := by simpa using Fintype.card_le_of_injective p p.injective
  let T := budget d M 1
  let U := budget d M 2
  let H := budget d M 16
  have hMT : M ≤ T := inputHeight_le_budget hM
  have hTU : T ≤ U := budget_mono_depth hM (by decide)
  have hUH : U ≤ H := budget_mono_depth hM (by decide)
  have hT : 1 ≤ T := hM.trans hMT
  have hU : 1 ≤ U := hT.trans hTU
  let J := b.equivFun.symm.toLinearMap.comp (LinearMap.pi fun i => a.coord (p i))
  have hJ (x : N.Algebra) (i : Fin e) : b.repr (J x) i = a.repr x (p i) :=
    congrFun (b.equivFun.apply_symm_apply _) i
  have hJL : Function.LeftInverse J L := by
    intro x
    apply b.equivFun.injective
    funext i
    exact (hJ (L x) i).trans (hp x i).symm
  have hchange (i j : Fin e) : RationalEntryHeightAtMost (b.repr (a₀ i) j) M := by
    rw [hp]
    exact hL₀ i (p j)
  have hinv (i j : Fin e) : RationalEntryHeightAtMost (a₀.repr (b i) j) T :=
    entryHeight_mono
      ((inverseBound_mono (inputHeight_le_budget (d := d) (C := 0) hM)).trans
        (RationalOps.iteratedGrowth d M 0 e hM he).1.2.2.2.2.1)
      (boundedInverseBasis b a₀ hM hchange i j)
  have hLift (i : Fin e) (j : Fin d) : RationalEntryHeightAtMost (a.repr (L (b i)) j) U := by
    have hsum : a.repr (L (b i)) j =
        ∑ l, a₀.repr (b i) l * a.repr (L (a₀ l)) j := by
      conv_lhs => rw [← a₀.sum_repr (b i)]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hsum]
    exact entryHeight_mono (RationalOps.iteratedGrowth d M 1 e hM he).1.2.2.1
      (entryHeight_sum_mul hT _ _ (hinv i) (fun l => entryHeight_mono hMT (hL₀ l j)))
  have hProj (i : Fin d) (j : Fin e) : RationalEntryHeightAtMost (b.repr (J (a i)) j) ((1 : ℕ) : ℝ) := by
    rw [hJ]
    exact basis_entry_height a i (p j)
  have hRat := Chart.transport N P d e U a b L.toLinearMap J hU
    (fun i j l => entryHeight_mono (hMT.trans hTU) (ha i j l))
    hLift (fun i j => entryHeight_mono hU (hProj i j))
    (fun x y => by
      change J ⁅L x, L y⁆ = _
      rw [← L.map_lie, hJL])
  have hRatH : ChartSpec.RationalBasis b H := fun i j l =>
    entryHeight_mono ((iteratedBudget_comp (d := d) (C := 2) (D := 11) hM).trans
      (budget_mono_depth hM (by decide))) (hRat i j l)
  refine ⟨p, b, J, he, hp, hJL, fun i j => entryHeight_mono hUH (hLift i j),
    fun i j => entryHeight_mono (hU.trans hUH) (hProj i j),
    ⟨fun i j => entryHeight_mono (hTU.trans hUH) (hinv i j),
      fun i j => entryHeight_mono (hMT.trans (hTU.trans hUH)) (hchange i j)⟩,
    hRatH, ?_, ?_⟩
  · intro j x y hy
    by_cases hj : j < e
    · let i : Fin e := ⟨j, hj⟩
      obtain ⟨l, _, hcut, htail⟩ := ht (p i).val
      have hly : y ∈ basisTail (fun s => b s) l := tail_le b ((hcut i).mpr le_rfl) hy
      have hLy : L y ∈ basisTail (fun s => a s) (p i).val := by
        rw [← htail] at hly
        exact hly
      have hbr := hf.1 (p i).val (L x) (L y) hLy
      rw [mem_tail_iff] at hbr ⊢
      intro s hs
      rw [hp]
      change a.repr (L ⁅x, y⁆) (p s) = 0
      rw [L.map_lie]
      exact hbr (p s) (Nat.lt_succ_of_le (p.monotone (show s ≤ i from by
        change s.val ≤ j
        omega)))
    · have hy0 : y = 0 := by
        apply b.equivFun.injective
        funext i
        exact ((mem_tail_iff b j y).mp hy i (by omega)).trans (by simp)
      simp [hy0]
  · intro j
    obtain ⟨l, hl, _, ht⟩ := ht j
    exact ⟨l, hl, ht⟩

theorem controlledQuotientBasis.{a,b} : controlledQuotientBasisStatement.{a,b} := by
  intro N P d e k M F a L A hL hM he hf ha hA hker
  obtain ⟨r, p, b, J, hr, hJL, hJ, hb, ht⟩ := quotientBasisWithSection a L.toLinearMap hL
  obtain ⟨n, Q, _, hn, _, hQker, hQ, _⟩ := rational_quotient_matrices A hM hA
  let B := RationalOpsSpec.projectionBound e M (RationalOpsSpec.inverseBound e M)
  let H (j : ℕ) := budget d M j
  have hMH : ∀ j, M ≤ H j := fun _ => inputHeight_le_budget hM
  have hH : ∀ j, 1 ≤ H j := fun j => hM.trans (hMH j)
  have hInc : ∀ j, H j ≤ H (j + 1) := fun _ => budget_mono_depth hM (Nat.le_succ _)
  have hGrowth (j m : ℕ) (hm : m ≤ d) : RationalOpsSpec.BoundsAt m (H j) (H (j + 1)) :=
    (RationalOps.iteratedGrowth d M j m hM hm).1
  have hInv : RationalOpsSpec.inverseBound e M ≤ H 1 :=
    (inverseBound_mono (hMH 0)).trans (hGrowth 0 e he).2.2.2.2.1
  have hB : B ≤ H 2 := by
    unfold B RationalOpsSpec.projectionBound
    exact (Nat.mul_le_mul_left 2 (sumBound_mono (Nat.mul_le_mul (hMH 1) hInv))).trans
      (hGrowth 1 e he).2.2.2.2.2.1
  have hInvB : RationalOpsSpec.inverseBound n B ≤ H 3 :=
    (inverseBound_mono hB).trans (hGrowth 2 n hn).2.2.2.2.1
  have hQheight : RationalOpsSpec.MatrixBounded (H 4) Q := fun i j =>
    (hQ i j).trans ((sumBound_mono (Nat.mul_le_mul (hB.trans (hInc 2)) hInvB)).trans
      (hGrowth 3 d le_rfl).2.2.1)
  let C := (Q.map (Rat.castHom ℝ)).mulVecLin
  let T : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    C.comp (a.equivFun.toLinearMap.comp (J.comp b.equivFun.symm.toLinearMap))
  have hTinj : Function.Injective T := by
    apply T.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : a.equivFun (J (b.equivFun.symm x)) ∈ LinearMap.ker C := hx
    rw [hQker] at hx'
    have heq := (hker _).mpr hx'
    rw [a.equivFun.symm_apply_apply] at heq
    change L.toLinearMap (J (b.equivFun.symm x)) = 0 at heq
    rw [hJL] at heq
    exact b.equivFun.symm.injective (heq.trans (map_zero _).symm)
  have hC (i : Fin n) (j : Fin d) : RationalEntryHeightAtMost (C (Pi.single j 1) i) (H 4) := by
    refine ⟨Q i j, ?_, ?_⟩
    · change (Q i j : ℝ) = ((Q.map (Rat.castHom ℝ)) *ᵥ Pi.single j 1) i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · change (RationalOpsSpec.height (Q i j) : ℝ) ≤ _
      exact_mod_cast hQheight i j
  have hTb (j : Fin r) : T (Pi.single j 1) = C (Pi.single (p j) 1) := by
    change C (a.equivFun (J (b.equivFun.symm (Pi.single j 1)))) = _
    rw [basis_equivFun_symm_single, hJ, ← basis_equivFun_symm_single a (p j),
      a.equivFun.apply_symm_apply]
  obtain ⟨V, hVT, hV⟩ := bounded_coordinate_leftInverse T hTinj (hH 4)
    (fun i j => by rw [hTb]; exact hC i (p j))
  have hProj (i : Fin d) (j : Fin r) : RationalEntryHeightAtMost (b.repr (L (a i)) j) (H 6) := by
    have hCT : T (b.equivFun (L (a i))) = C (Pi.single i 1) := by
      change C (a.equivFun (J (b.equivFun.symm (b.equivFun (L (a i)))))) = _
      rw [b.equivFun.symm_apply_apply, ← sub_eq_zero, ← map_sub]
      change a.equivFun (J (L (a i))) - Pi.single i 1 ∈ LinearMap.ker C
      rw [hQker]
      apply (hker _).mp
      rw [← a.equivFun.apply_symm_apply (Pi.single i 1), ← map_sub,
        a.equivFun.symm_apply_apply, basis_equivFun_symm_single, map_sub]
      exact sub_eq_zero.mpr (hJL _)
    have hsum : b.repr (L (a i)) j =
        ∑ l, C (Pi.single i 1) l * V (Pi.single l 1) j := by
      change b.equivFun (L (a i)) j = _
      rw [← hVT (b.equivFun (L (a i))), hCT]
      have hexpand (x : Fin n → ℝ) : (∑ l, x l • Pi.single l (1 : ℝ)) = x := by
        ext l
        simp [Pi.single_apply]
      conv_lhs => rw [← hexpand (C (Pi.single i 1))]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    exact entryHeight_mono (hGrowth 5 n hn).2.2.1
      (entryHeight_sum_mul (hH 5) _ _ (fun l => entryHeight_mono (hInc 4) (hC l i))
        (fun l => entryHeight_mono (hGrowth 4 r hr).2.2.2.2.1 (hV j l)))
  have hLift (i : Fin r) (j : Fin d) : RationalEntryHeightAtMost (a.repr (J (b i)) j) ((1 : ℕ) : ℝ) := by
    rw [hJ]
    exact basis_entry_height a (p i) j
  have hRat := Chart.transport N P d r (H 6) a b J L.toLinearMap (hH 6)
    (fun i j l => entryHeight_mono (hMH 6) (ha i j l))
    (fun i j => entryHeight_mono (hH 6) (hLift i j)) hProj
    (fun x y => by
      change L ⁅J x, J y⁆ = _
      rw [L.map_lie]
      exact congrArg₂ (fun x y : P.Algebra => ⁅x, y⁆) (hJL x) (hJL y))
  have hRatH : ChartSpec.RationalBasis b (H 22) := fun i j l =>
    entryHeight_mono ((iteratedBudget_comp (d := d) (C := 6) (D := 11) hM).trans
      (budget_mono_depth hM (by decide))) (hRat i j l)
  refine ⟨r, p, b, J, hr, hJL, hJ, hb,
    fun i j => entryHeight_mono (budget_mono_depth hM (by decide)) (hProj i j),
    fun i j => entryHeight_mono (hH 22) (hLift i j), hRatH, ?_, ht⟩
  intro j x y hy
  by_cases hj : j < r
  · let i : Fin r := ⟨j, hj⟩
    let t := (p i).val
    obtain ⟨l, _, htail, _⟩ := ht t
    have hbi : b i ∈ basisTail (fun s => b s) l := by
      rw [← htail, hb]
      exact Submodule.mem_map.mpr ⟨a (p i), Submodule.subset_span ⟨p i, show t ≤ (p i).val from le_rfl, rfl⟩, rfl⟩
    have hlj : l ≤ j := by
      by_contra! hh
      have hz := (mem_tail_iff b l (b i)).mp hbi i hh
      simp at hz
    have hy' := tail_le b hlj hy
    rw [← htail] at hy'
    obtain ⟨y₀, hy₀, hy_eq⟩ := Submodule.mem_map.mp hy'
    have hbr := hf.1 t (J x) y₀ hy₀
    obtain ⟨l', _, htail', hsection⟩ := ht (t + 1)
    have hjl' : j + 1 ≤ l' := by
      by_contra! hh
      have hmem : b i ∈ basisTail (fun s => b s) l' :=
        Submodule.subset_span ⟨i, show l' ≤ i.val from Nat.le_of_lt_succ hh, rfl⟩
      have hz := hsection (b i) hmem
      rw [hJ] at hz
      have hc := (mem_tail_iff a (t + 1) (a (p i))).mp hz (p i) (Nat.lt_succ_self t)
      simp at hc
    apply tail_le b hjl'
    rw [← htail']
    refine Submodule.mem_map.mpr ⟨⁅J x, y₀⁆, hbr, ?_⟩
    change L ⁅J x, y₀⁆ = _
    rw [L.map_lie]
    exact congrArg₂ (fun x y : P.Algebra => ⁅x, y⁆) (hJL x) hy_eq
  · have hy0 : y = 0 := by
      apply b.equivFun.injective
      funext i
      exact ((mem_tail_iff b j y).mp hy i (by omega)).trans (by simp)
    simp [hy0]

private theorem gridTransfer_le_budget {d e M m : ℕ} (hM : 1 ≤ M) (he : e ≤ d)
    (hm : m ≤ M) : M ^ (d * e) * m ≤ budget d M 1 := by
  have hexp : d * e + 1 ≤ (d + 2) ^ 3 := by
    calc
      d * e + 1 ≤ d * d + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left d he) 1
      _ ≤ (d + 2)^2 := by nlinarith
      _ ≤ (d + 2)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    M ^ (d * e) * m ≤ M ^ (d * e) * M := Nat.mul_le_mul_left _ hm
    _ = M ^ (d * e + 1) := (pow_succ _ _).symm
    _ ≤ M ^ ((d + 2) ^ 3) := Nat.pow_le_pow_right hM hexp
    _ ≤ budget d M 1 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _

theorem logarithmicGrids_comap.{a,b} : logarithmicGrids_comapStatement.{a,b} := by
  intro N P d e M inner outer a b Γ f L J hJL hM he hi ho hL hJ hf hg
  have hN : Function.Bijective N.exp :=
    ⟨(Bch.diffeomorphism N).1.injective, (Bch.diffeomorphism N).2.1.surjective⟩
  have hP : Function.Bijective P.exp :=
    ⟨(Bch.diffeomorphism P).1.injective, (Bch.diffeomorphism P).2.1.surjective⟩
  obtain ⟨hi', ho', hinner, houter⟩ := (coordinateGrids_iff a Γ hN).mp hg
  obtain ⟨q, r, hq, hr, hqB, hrB, hqi, hro⟩ :=
    restrict_coordinateGrids L J hJL hM hL hJ _ hi' ho' hinner houter
  refine ⟨q, r, hqB.trans (gridTransfer_le_budget hM he hi),
    hrB.trans (gridTransfer_le_budget hM he ho), (coordinateGrids_iff b _ hP).mpr
      ⟨hq, hr, ?_, ?_⟩⟩
  · intro x hx
    change f (expCoords b x) ∈ Γ
    rw [hf]
    exact hqi hx
  · intro x hx
    apply hro
    change expCoords a (L x) ∈ Γ
    rw [← hf]
    exact hx

theorem logarithmicGrids_map.{a,b} : logarithmicGrids_mapStatement.{a,b} := by
  intro N P d e M inner outer a b Γ f L J hJL hM he hi ho hL hJ hf hg
  have hN : Function.Bijective N.exp :=
    ⟨(Bch.diffeomorphism N).1.injective, (Bch.diffeomorphism N).2.1.surjective⟩
  have hP : Function.Bijective P.exp :=
    ⟨(Bch.diffeomorphism P).1.injective, (Bch.diffeomorphism P).2.1.surjective⟩
  obtain ⟨hi', ho', hinner, houter⟩ := (coordinateGrids_iff a Γ hN).mp hg
  obtain ⟨q, r, hq, hr, hqB, hrB, hqi, hro⟩ :=
    project_coordinateGrids L J hJL hM hL hJ _ hi' ho' hinner houter
  have hImage : L '' (expCoords a ⁻¹' (Γ : Set N.G)) = expCoords b ⁻¹' (Γ.map f : Set P.G) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨expCoords a y, hy, hf y⟩
    · rintro ⟨g, hg, heq⟩
      let y := ChartSpec.logCoords a g
      have hy : expCoords a y = g := expCoords_logCoords a hN g
      refine ⟨y, ?_, ?_⟩
      · change expCoords a y ∈ Γ
        rwa [hy]
      · have hxy : expCoords b (L y) = expCoords b x := by
          rw [← hf, hy]
          exact heq
        simpa only [logCoords_expCoords b hP] using congrArg (ChartSpec.logCoords b) hxy
  rw [hImage] at hqi hro
  exact ⟨q, r, hqB.trans (gridTransfer_le_budget hM he hi),
    hrB.trans (gridTransfer_le_budget hM he ho), (coordinateGrids_iff b _ hP).mpr
      ⟨hq, hr, hqi, hro⟩⟩

end LocalUniformity.GridsInducedCoordinates
