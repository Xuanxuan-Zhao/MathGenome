import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Coef
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Pi
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.Coef

open CoefSpec Polynomial NewtonGridSpec BchSpec

universe u v

noncomputable section

def height.{a,b} : heightType.{a,b} := @CoefSpec.height.{a,b}

private theorem polynomialOf_eval (p : ℝ[X]) : polynomialOf (fun t => p.eval t) = p := by
  apply Function.leftInverse_invFun
  intro p q hpq
  apply Polynomial.eq_of_infinite_eval_eq
  exact Set.infinite_univ.mono (fun t _ => congrFun hpq t)

private theorem polynomialOf_eq {f : ℝ → ℝ} (p : ℝ[X])
    (hp : ∀ t, p.eval t = f t) : polynomialOf f = p := by
  rw [← funext hp, polynomialOf_eval]

private theorem coeffHeight_le {d k : ℕ} {H B : ℝ} {p : Fin d → ℝ[X]} :
    coefficientHeight k H p ≤ B ↔
      1 ≤ B ∧ ∀ j ≤ k, ∀ l, |(p l).coeff j * H ^ j| ≤ B := by
  rw [coefficientHeight, max_le_iff]
  constructor
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun j hj l => ?_⟩
    let jl : Fin (k + 1) × Fin d := (⟨j, by omega⟩, l)
    have hh := Finset.le_sup (f := fun ji : Fin (k + 1) × Fin d =>
      Real.toNNReal |(p ji.2).coeff ji.1 * H ^ (ji.1 : ℕ)|) (Finset.mem_univ jl)
    have hh' := NNReal.coe_le_coe.mpr hh
    rw [Real.coe_toNNReal _ (abs_nonneg _)] at hh'
    exact hh'.trans h
  · rintro ⟨hB, h⟩
    refine ⟨hB, ?_⟩
    let b := Real.toNNReal B
    have hb : (b : ℝ) = B := Real.coe_toNNReal B (by linarith)
    rw [← hb]
    exact_mod_cast (show _ ≤ b from Finset.sup_le (fun ji _ => by
      apply NNReal.coe_le_coe.mp
      rw [hb, Real.coe_toNNReal _ (abs_nonneg _)]
      exact h ji.1 (Nat.le_of_lt_succ ji.1.isLt) ji.2))

private theorem logPolynomial_spec {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {V : Type u} [AddCommGroup V] [Module ℝ V]
    (F : FilteredLieGroup N k) (b : Module.Basis (Fin d) ℝ V)
    (P : N.Algebra →ₗ[ℝ] V) (f : ℝ → N.G) (hf : F.IsAdapted f) (l : Fin d) :
    (logPolynomial b P f l).natDegree ≤ k ∧
      ∀ t, (logPolynomial b P f l).eval t = b.repr (P (N.log (f t))) l := by
  obtain ⟨p, rfl⟩ := hf
  let q : ℝ[X] := ∑ i : Fin (k + 1), monomial (i : ℕ) (b.repr (P (p.coefficient i)) l)
  have hq (t : ℝ) : q.eval t = b.repr (P (N.log (p.eval t))) l := by
    rw [FilteredLieGroup.AdaptedPolynomial.eval, (Bch.diffeomorphism N).1 _]
    simp [q, map_sum, map_smul, smul_eq_mul, eval_finsetSum, eval_monomial, mul_comm]
  have he : logPolynomial b P p.eval l = q := polynomialOf_eq _ hq
  rw [he]
  exact ⟨natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_monomial_le (m := (i : ℕ)) _).trans (Nat.le_of_lt_succ i.isLt)), hq⟩

private theorem coeff_scale (p : ℝ[X]) (s : ℝ) (j : ℕ) :
    (p.comp (C s * X)).coeff j = p.coeff j * s ^ j := by
  classical
  have hterm (i : ℕ) (c : ℝ) :
      (monomial i c).comp (C s * X) = monomial i (c * s ^ i) := by
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
  by_cases hj : j ≤ p.natDegree
  · conv_lhs => rw [p.as_sum_range]
    rw [comp, eval₂_finsetSum, finsetSum_coeff, Finset.sum_eq_single j]
    · change ((monomial j (p.coeff j)).comp _).coeff j = _
      simp [hterm]
    · intro i _ hi
      change ((monomial i (p.coeff i)).comp _).coeff j = 0
      rw [hterm, coeff_monomial, ite_eq_right hi]
    · simp [hj]
  · have hdeg : (p.comp (C s * X)).natDegree ≤ p.natDegree := by
      refine natDegree_comp_le.trans ?_
      have hlin : (C s * X).natDegree ≤ 1 :=
        natDegree_mul_le.trans (by simp)
      simpa using Nat.mul_le_mul_left p.natDegree hlin
    rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.lt_of_not_ge hj)),
      coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj), zero_mul]

private theorem log_inv (N : NilpotentLieGroup.{u,v}) (g : N.G) :
    N.log g⁻¹ = -N.log g := by
  have h := Bch.integerPower N g (-1)
  have h' : N.exp (-N.log g) = g⁻¹ := by
    simpa [NilpotentLieGroup.realPower] using h
  rw [← h', (Bch.diffeomorphism N).1]

theorem inverse : inverseStatement.{u,v} := by
  intro N k d F b H f _ hf
  have hp (l : Fin d) :
      logPolynomial b LinearMap.id f⁻¹ l = -(logPolynomial b LinearMap.id f l) := by
    apply polynomialOf_eq
    intro t
    simp [eval_neg, (logPolynomial_spec F b LinearMap.id f hf l).2,
      log_inv]
  simp only [CoefSpec.height, coefficientHeight, hp, coeff_neg, neg_mul, abs_neg]

theorem dilation : dilationStatement.{u,v} := by
  intro N k d F b H s f _ hf
  have hp (l : Fin d) : logPolynomial b LinearMap.id (fun t => f (s * t)) l =
      (logPolynomial b LinearMap.id f l).comp (C s * X) := by
    apply polynomialOf_eq
    intro t
    simp [eval_comp, (logPolynomial_spec F b LinearMap.id f hf l).2]
  let A := CoefSpec.height k b H f
  have hA := (coeffHeight_le.mp (le_refl A))
  have hs : 1 ≤ max 1 |s| := le_max_left _ _
  apply coeffHeight_le.mpr
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs) hA.1, fun j hj l => ?_⟩
  rw [hp, coeff_scale, mul_right_comm, abs_mul, abs_pow]
  rw [mul_comm (max 1 |s| ^ k)]
  apply mul_le_mul (hA.2 j hj l) _ (by positivity) (by linarith [hA.1])
  calc
    |s| ^ j ≤ max 1 |s| ^ j := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    _ ≤ max 1 |s| ^ k := pow_le_pow_right₀ hs hj

private theorem gridCoefficients {d k b₀ m : ℕ} (p : Fin d → ℝ[X])
    (hb : 0 < b₀) (hm : 0 < m) (hp : ∀ l, (p l).natDegree ≤ k)
    (hgrid : ∀ (z : ℤ) l, (b₀ : ℝ) * (p l).eval ((m : ℝ) * z) ∈ integerLattice) :
    GridCoefficientBounds k b₀ m p := by
  classical
  let c (j : ℕ) (l : Fin d) : ℝ := (p l).coeff j * (m : ℝ) ^ j
  have hseries (z : ℝ) (l : Fin d) :
      evalCoefficients k c z l = (p l).eval ((m : ℝ) * z) := by
    conv_rhs => rw [(p l).as_sum_range' (k + 1) (Nat.lt_succ_of_le (hp l))]
    simp only [evalCoefficients, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c,
      eval_finsetSum, eval_monomial, mul_pow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcoeff : ∀ j ≤ k, ∀ l, ∃ z : ℤ,
      ((b₀ * k.factorial * m ^ j : ℕ) : ℝ) * (p l).coeff j = (z : ℝ) := by
    intro j hj l
    obtain ⟨z, hz⟩ := NewtonGrids.coefficientDenominators k d b₀ 1 c hb (by decide)
      (by simpa only [Nat.cast_one, one_mul, hseries] using hgrid) j hj l
    refine ⟨z, ?_⟩
    change (z : ℝ) = ((b₀ * 1 ^ k * k.factorial : ℕ) : ℝ) * c j l at hz
    rw [hz]
    push_cast
    dsimp [c]
    ring
  refine ⟨hcoeff, ?_⟩
  intro H M hheight hH t l
  have hM := (coeffHeight_le.mp hheight).1
  have hb' : (0 : ℝ) < b₀ := by exact_mod_cast hb
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  let L : ℝ := (b₀ : ℝ) * k.factorial
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hb) hk'
  have hH' : L * M * m < H := by
    push_cast at hH
    convert hH using 1
    dsimp [L]
    ring
  have hH₀ : 0 < H := lt_of_le_of_lt (by positivity : 0 ≤ L * M * m) hH'
  have hzero (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) : (p l).coeff j = 0 := by
    obtain ⟨z, hz⟩ := hcoeff j hjk l
    by_contra hn
    have hz₀ : z ≠ 0 := by
      intro hz₀
      rw [hz₀, Int.cast_zero] at hz
      exact hn ((mul_eq_zero.mp hz).resolve_left (by positivity))
    have hzabs : (1 : ℝ) ≤ |(z : ℝ)| := by
      rw [← Int.cast_abs]
      have hh : (0 : ℤ) < |z| := abs_pos.mpr hz₀
      exact_mod_cast (show (1 : ℤ) ≤ |z| by omega)
    have hr : L * M < H / m := (lt_div_iff₀ (by linarith)).mpr hH'
    have hr₁ : 1 ≤ H / (m : ℝ) :=
      (one_le_mul_of_one_le_of_one_le hL hM).trans hr.le
    have hg : L * |(p l).coeff j * H ^ j| = |(z : ℝ)| * (H / m) ^ j := by
      have hz' : (z : ℝ) = L * (m : ℝ) ^ j * (p l).coeff j := by
        rw [← hz]
        dsimp [L]
        push_cast
        ring
      rw [hz', abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ L),
        abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ j), abs_of_nonneg (by positivity : 0 ≤ H ^ j),
        div_pow]
      field_simp
    have hbound := mul_le_mul_of_nonneg_left ((coeffHeight_le.mp hheight).2 j hjk l)
      (by positivity : 0 ≤ L)
    rw [hg] at hbound
    have hpow : H / (m : ℝ) ≤ (H / (m : ℝ)) ^ j := by
      simpa using pow_le_pow_right₀ hr₁ (show 1 ≤ j from hj)
    exact (not_lt_of_ge ((hpow.trans (le_mul_of_one_le_left (by positivity) hzabs)).trans hbound)) hr
  have hconst : p l = C ((p l).coeff 0) := by
    ext j
    by_cases hj : j = 0
    · simp [hj]
    · simp only [coeff_C, ite_eq_right hj]
      by_cases hjk : j ≤ k
      · exact hzero j (Nat.pos_of_ne_zero hj) hjk
      · exact coeff_eq_zero_of_natDegree_lt ((hp l).trans_lt (Nat.lt_of_not_ge hjk))
  rw [hconst, eval_C, eval_C]

private theorem projectedGrid {N : NilpotentLieGroup.{u,v}} {k d b₀ : ℕ}
    {V : Type u} [AddCommGroup V] [Module ℝ V]
    (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (b : Module.Basis (Fin d) ℝ V) (P : N.Algebra →ₗ[ℝ] V) (hb : 0 < b₀)
    (houter : ∀ g ∈ Λ, ∀ l, (b₀ : ℝ) * b.repr (P (N.log g)) l ∈ integerLattice)
    (m : ℕ) (f : ℝ → N.G) (hm : 0 < m) (hf : F.OnGrid (m : ℝ) Λ f) :
    GridCoefficientBounds k b₀ m (logPolynomial b P f) ∧
      (∀ H M : ℝ, coefficientHeight k H (logPolynomial b P f) ≤ M →
        ((b₀ * k.factorial * m : ℕ) : ℝ) * M < H →
        ∀ t, P (N.log (f t)) = P (N.log (f 0))) := by
  have hpoly l := logPolynomial_spec F b P f hf.1 l
  have hgrid := gridCoefficients (logPolynomial b P f) hb hm
    (fun l => (hpoly l).1) (fun z l => by rw [(hpoly l).2]; exact houter _ (hf.2 z) l)
  refine ⟨hgrid, fun H M hM hH t => b.repr.injective ?_⟩
  ext l
  simpa only [(hpoly l).2] using hgrid.2 H M hM hH t l

private theorem ambientOuter {N : NilpotentLieGroup.{u,v}} {d b₀ inner : ℕ}
    {Λ : Subgroup N.G} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (h : GridsSpec.HasLogarithmicGrids b Λ b₀ inner) :
    ∀ g ∈ Λ, ∀ l, (b₀ : ℝ) * b.repr (N.log g) l ∈ integerLattice := by
  intro g hg l
  obtain ⟨w, hw⟩ := h.2.2.2 g hg
  refine ⟨w l, ?_⟩
  change (w l : ℝ) = (b₀ : ℝ) * ChartSpec.logCoords b g l
  rw [hw]
  have hb : (b₀ : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  field_simp

theorem ambientGrid : ambientGridStatement.{u,v} := by
  intro N k d X Λ b A hA
  obtain ⟨b₀, inner, hb₀, _, houter⟩ := hA.2.2.2.2.2.2.2.1
  refine ⟨b₀, houter.1, hb₀, fun m f hm hf => ?_⟩
  obtain ⟨hgrid, hconst⟩ := projectedGrid X.toFilteredLieGroup Λ b LinearMap.id houter.1
    (ambientOuter houter) m f hm hf
  exact ⟨hgrid, fun H M hM hH t =>
    (Bch.diffeomorphism N).2.1.injective (hconst H M hM hH t)⟩

theorem quotientGrid : quotientGridStatement.{u,v} := by
  intro N k e F Λ I b A hA
  obtain ⟨b₀, inner, hbpos, _, hb₀, _, _, houter⟩ := hA
  refine ⟨b₀, hbpos, hb₀, projectedGrid F Λ b I.mkQ hbpos ?_⟩
  intro g hg l
  obtain ⟨z, hz⟩ := houter _ ⟨g, hg, rfl⟩ l
  exact ⟨z, hz.symm⟩


private theorem coeff_affine_pow (q r : ℝ) (n j : ℕ) :
    ((C q * X + C r) ^ n).coeff j = q ^ j * r ^ (n - j) * (n.choose j : ℝ) := by
  rw [add_pow, finsetSum_coeff]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single j]
    · simp only [mul_pow, ← C_pow, ← C_eq_natCast, coeff_C_mul,
        coeff_mul_C, coeff_X_pow_self]
      ring
    · intro i _ hi
      simp only [mul_pow, ← C_pow, ← C_eq_natCast, coeff_C_mul, coeff_mul_C, coeff_X_pow,
        ite_eq_right hi.symm, zero_mul, mul_zero]
    · simp [hj]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj), Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : j ≠ i := by have := Finset.mem_range.mp hi; omega
    simp only [mul_pow, ← C_pow, ← C_eq_natCast, coeff_C_mul, coeff_mul_C, coeff_X_pow,
      ite_eq_right hne, zero_mul, mul_zero]

private theorem abs_coeff_affine_pow_le (q r : ℝ) (n j : ℕ) :
    |((C q * X + C r) ^ n).coeff j| ≤ (|q| + |r|) ^ n := by
  rw [coeff_affine_pow, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.choose j)]
  by_cases hj : j ≤ n
  · rw [add_pow]
    exact Finset.single_le_sum (f := fun i => |q| ^ i * |r| ^ (n - i) * (n.choose i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj), show 0 ≤ (|q| + |r|) ^ n by positivity]

theorem liftedError : liftedErrorStatement.{u,v} := by
  intro k
  refine ⟨k + 1, by positivity, ?_⟩
  intro N d F b H B y M T q E hH hB hM hy hq hqT hE
  rintro ⟨c, hc, he⟩
  let S := 1 + M + 2 * T
  have hS : 1 ≤ S := by dsimp [S]; linarith
  have hqS : |q| + |-y| ≤ S := by
    rw [abs_of_pos hq, abs_neg]
    dsimp [S]
    linarith
  have hpol (l : Fin d) :
      (logPolynomial b LinearMap.id E l).comp (C H * X) =
        ∑ i : Fin (k + 1), C (c i l) * (C q * X + C (-y)) ^ (i : ℕ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    change _ = _
    simp only [eval_comp, eval_mul, eval_C, eval_X, eval_finsetSum, eval_pow, eval_add]
    rw [(logPolynomial_spec F b LinearMap.id E hE l).2, LinearMap.id_apply, he]
    apply Finset.sum_congr rfl
    intro i _
    have hx : q * (H * t) / H - y = q * t + -y := by field_simp; ring
    rw [hx, mul_comm]
  apply coeffHeight_le.mpr
  constructor
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hB) (one_le_pow₀ hS)
  · intro j hj l
    rw [← coeff_scale, hpol, finsetSum_coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show ((k : ℝ) + 1) * B * (1 + M + 2 * T) ^ k =
        ∑ _ : Fin (k + 1), B * S ^ k by simp [S, add_mul, mul_assoc]]
    apply Finset.sum_le_sum
    intro i _
    rw [coeff_C_mul, abs_mul]
    refine mul_le_mul (hc i l) ?_ (abs_nonneg _) (by linarith)
    calc
      |((C q * X + C (-y)) ^ (i : ℕ)).coeff j| ≤ (|q| + |-y|) ^ (i : ℕ) :=
        abs_coeff_affine_pow_le q (-y) i j
      _ ≤ S ^ (i : ℕ) := pow_le_pow_left₀ (by positivity) hqS _
      _ ≤ S ^ k := pow_le_pow_right₀ hS (Nat.le_of_lt_succ i.isLt)


open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
open private idealProjection quotient_cutoff law_of_lie_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

private theorem nat_le_base_pow {R : ℝ} (hR : 2 ≤ R) (n : ℕ) :
    (n : ℝ) ≤ R ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : 1 ≤ R ^ n := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ]
    nlinarith

private theorem localProductBound (k d : ℕ) :
    ∃ J : ℕ, 0 < J ∧ ∀ {N : NilpotentLieGroup.{u,v}} (b : Module.Basis (Fin d) ℝ N.Algebra)
      (A R : ℝ), 2 ≤ R → A ≤ R → N.lowerCentral (k + 1) = ⊥ →
      (∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) A) →
      ∀ (n : ℕ) (x y : N.Algebra),
        (∀ l, |b.repr x l| ≤ R ^ n) → (∀ l, |b.repr y l| ≤ R ^ n) →
        ∀ l, |b.repr (N.log (N.exp x * N.exp y)) l| ≤ R ^ ((n + d + 4) * J) := by
  obtain ⟨D, C, hChart⟩ := Chart.multiplication.{u,v} k
  let J := (d + 2) ^ (3 * C)
  refine ⟨J, by dsimp [J]; positivity, ?_⟩
  intro N b A R hR hAR hk hstr n x y hx hy l
  let U : ℝ := R ^ (n + 1)
  let M := ⌈U⌉₊
  have hR₁ : 1 ≤ R := by linarith
  have hU : R ≤ U := by
    simpa [U] using pow_le_pow_right₀ hR₁ (show 1 ≤ n + 1 by omega)
  have hUM : U ≤ (M : ℝ) := Nat.le_ceil _
  have hM : 1 ≤ M := by exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) by linarith)
  have hB : ChartSpec.RationalBasis b M := fun i j l => by
    obtain ⟨r, hr, hrA⟩ := hstr i j l
    exact ⟨r, hr, hrA.trans (hAR.trans (hU.trans hUM))⟩
  obtain ⟨⟨_, _, _, _, _, hbound⟩, _⟩ := hChart N d M b hk hM hB
  let p : Fin 2 × Fin d → ℝ := fun i => if i.1 = 0 then b.repr x i.2 else b.repr y i.2
  have hpn : ‖p‖ ≤ (M : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hpow : R ^ n ≤ U := pow_le_pow_right₀ hR₁ (by omega)
    rw [Real.norm_eq_abs]
    dsimp [p]
    split_ifs
    · exact (hx i.2).trans (hpow.trans hUM)
    · exact (hy i.2).trans (hpow.trans hUM)
  have he₀ : ChartSpec.fromCoords b (fun i => p (0, i)) = x := by simp [p, ChartSpec.fromCoords]
  have he₁ : ChartSpec.fromCoords b (fun i => p (1, i)) = y := by simp [p, ChartSpec.fromCoords]
  have hs := (hbound p hpn).1
  dsimp only at hs
  rw [he₀, he₁] at hs
  have hcoord := ((pi_norm_le_iff_of_nonneg (by positivity)).mp hs) l
  have hceil : (M : ℝ) ≤ R ^ (n + 2) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ U by dsimp [U]; positivity)
    have hUno : 1 ≤ U := hR₁.trans hU
    calc
      (M : ℝ) ≤ U + 1 := hlt.le
      _ ≤ U * R := by nlinarith
      _ = R ^ (n + 2) := by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
  have hbudget : (RationalOpsSpec.iteratedBudget d M C : ℝ) ≤ R ^ ((n + d + 4) * J) := by
    simp only [RationalOpsSpec.iteratedBudget, Nat.cast_pow, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat]
    rw [pow_mul (R : ℝ)]
    apply pow_le_pow_left₀ (by positivity)
    calc
      ((d : ℝ) + 2) * M ≤ R ^ (n + 2) * R ^ (d + 2) := by
        rw [mul_comm]
        apply mul_le_mul hceil
          (by simpa using nat_le_base_pow hR (d + 2)) (by positivity) (by positivity)
      _ = R ^ (n + d + 4) := by rw [← pow_add]; congr 1; omega
  exact (by simpa [ChartSpec.logCoords, Real.norm_eq_abs] using hcoord :
    |b.repr (N.log (N.exp x * N.exp y)) l| ≤ _).trans hbudget

private theorem repr_zero_outside {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    (F : FilteredLieGroup N k) (L : LieFiltration N k)
    (b : Module.Basis (Fin d) ℝ N.Algebra)
    (hL : ∀ j, (L.layer j : Set N.Algebra) = F.lieLayer j)
    (hb : ChartSpec.RespectsFiltration b F) {j : ℕ} {x : N.Algebra} {l : Fin d}
    (hx : x ∈ L.layer j) (hl : b l ∉ L.layer j) :
    b.repr x l = 0 := by
  obtain ⟨S, hS⟩ := hb j
  have hxS : x ∈ Submodule.span ℝ (b '' S) := by
    change x ∈ (Submodule.span ℝ (b '' S) : Set N.Algebra)
    rw [← hS, ← hL]
    exact hx
  by_contra hn
  have hs : l ∈ S := b.repr_support_subset_of_mem_span S hxS (Finsupp.mem_support_iff.mpr hn)
  apply hl
  change b l ∈ (L.layer j : Set N.Algebra)
  rw [hL, hS]
  exact Submodule.subset_span ⟨l, hs, rfl⟩

private theorem log_mul_truncate {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (L : LieFiltration N k) (j : ℕ) (g h : N.G) (y : N.Algebra)
    (hy : N.log h - y ∈ L.layer j) :
    N.log (g * h) - (N.log (g * N.exp y) + (N.log h - y)) ∈ L.layer (j + 1) := by
  let I : LieIdeal ℝ N.Algebra :=
    { (L.layer (j + 1)).toSubmodule with
      lie_mem := fun {x z} hz => by
        have hx : x ∈ L.layer 0 := L.layer_zero.symm ▸ LieSubalgebra.mem_top x
        simpa using L.bracket_mem 0 (j + 1) hx hz }
  let P := idealProjection I
  let z := N.log h - y
  have hcut := lowerCentral_trivial L
  have hcut' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra k = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hcut
  have hcutI := quotient_cutoff I hcut'
  let law := BchPolynomialSpec.lawValue k (L := N.Algebra ⧸ I)
  have hcentral (a : N.Algebra ⧸ I) : law a (P z) = a + P z := by
    apply law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality hcutI
    have hsurj : Function.Surjective P := Quot.mk_surjective
    obtain ⟨x, rfl⟩ := hsurj a
    rw [← LieHom.map_lie]
    apply (Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr
    have hx : x ∈ L.layer 1 := L.layer_one.symm ▸ LieSubalgebra.mem_top x
    change ⁅x, z⁆ ∈ L.layer (j + 1)
    simpa only [Nat.add_comm 1 j] using L.bracket_mem 1 j hx hy
  have hmul (a b : N.G) : P (N.log (a * b)) = law (P (N.log a)) (P (N.log b)) := by
    rw [Bch.coordinateLaw N k hcut]
    exact BchPolynomial.naturality k k hcut' hcutI P _ _
  suffices hz : P (N.log (g * h) - (N.log (g * N.exp y) + z)) = 0 from
    (Submodule.Quotient.mk_eq_zero I.toSubmodule).mp hz
  rw [map_sub, map_add, hmul, hmul, (Bch.diffeomorphism N).1, sub_eq_zero]
  have hsplit : P (N.log h) = P y + P z := by simp [z, map_sub, add_sub_cancel]
  rw [hsplit, ← hcentral (P y)]
  have ha : ∀ x y z, law (law x y) z = law x (law y z) := (BchPolynomial.group k hcutI).1
  rw [← ha, hcentral]

/-- The triangular increment adds one bounded term at a time on each successive layer. -/
private theorem listProductBound (k d n : ℕ) :
    ∃ C : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} (F : FilteredLieGroup N k)
      (b : Module.Basis (Fin d) ℝ N.Algebra) (A R : ℝ),
      2 ≤ R → A ≤ R → ChartSpec.RespectsFiltration b F →
      (∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) A) →
      ∀ (a : ℕ), (a : ℝ) ≤ R → ∀ (g : List N.G), g.length ≤ a →
      (∀ x ∈ g, ∀ l, |b.repr (N.log x) l| ≤ R ^ n) →
      ∀ l, |b.repr (N.log g.prod) l| ≤ R ^ C := by
  classical
  obtain ⟨J, hJ, hbinary⟩ := localProductBound.{u,v} k d
  let power : ℕ → ℕ := Nat.rec n (fun _ r => (max n r + d + 4) * J + 1)
  refine ⟨power (k + 1), ?_⟩
  intro N F b A R hR hAR hb hstr a ha
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  have hcut := lowerCentral_trivial L
  have hR₀ : 0 ≤ R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hlog : N.log (1 : N.G) = 0 := by
    calc
      N.log 1 = N.log (N.exp 0) := congrArg N.log (ExpDerivative.exponential N).1.1.symm
      _ = 0 := (Bch.diffeomorphism N).1 _
  have hclaim (j : ℕ) :
      ∀ (g : List N.G), g.length ≤ a →
        (∀ x ∈ g, ∀ l, |b.repr (N.log x) l| ≤ R ^ n) →
        ∀ l, b l ∉ L.layer j → |b.repr (N.log g.prod) l| ≤ R ^ power j := by
    induction j with
    | zero =>
      intro g _ _ l hl
      exact (hl (L.layer_zero.symm ▸ LieSubalgebra.mem_top _)).elim
    | succ j ih =>
      let B := (max n (power j) + d + 4) * J
      suffices hs : ∀ (g : List N.G), g.length ≤ a →
        (∀ x ∈ g, ∀ l, |b.repr (N.log x) l| ≤ R ^ n) →
        ∀ l, b l ∉ L.layer (j + 1) →
        |b.repr (N.log g.prod) l| ≤ (g.length : ℝ) * R ^ B by
        intro g hg hsmall l hl
        exact (hs g hg hsmall l hl).trans (by
          change _ ≤ R ^ (B + 1)
          rw [pow_succ, mul_comm (R ^ B) R]
          exact mul_le_mul_of_nonneg_right ((by exact_mod_cast hg : (g.length : ℝ) ≤ a).trans ha)
            (by positivity))
      intro g
      induction g with
      | nil => simp [hlog]
      | cons x xs ihs =>
        intro hlen hsmall l hl
        have hlen' : xs.length ≤ a := by simp at hlen; omega
        have hsmall' : ∀ g ∈ xs, ∀ l, |b.repr (N.log g) l| ≤ R ^ n :=
          fun g hg => hsmall g (List.mem_cons_of_mem _ hg)
        let y := b.equivFun.symm (fun i => if b i ∈ L.layer j then 0 else b.repr (N.log xs.prod) i)
        have hy (i : Fin d) :
            b.repr y i = if b i ∈ L.layer j then 0 else b.repr (N.log xs.prod) i := by
          rw [← b.equivFun_apply]
          exact congrFun (b.equivFun.apply_symm_apply _) i
        have hy_mem : N.log xs.prod - y ∈ L.layer j := by
          rw [← b.sum_repr (N.log xs.prod - y)]
          apply (L.layer j).toSubmodule.sum_mem
          intro i _
          simp only [map_sub, Finsupp.sub_apply, hy]
          by_cases hi : b i ∈ L.layer j
          · exact (L.layer j).smul_mem _ hi
          · simp [hi]
        have hy_bound (i : Fin d) : |b.repr y i| ≤ R ^ max n (power j) := by
          rw [hy]
          split_ifs with hi
          · simp [hR₀]
          · exact (ih xs hlen' hsmall' i hi).trans (pow_le_pow_right₀ hR₁ (le_max_right _ _))
        have hx_bound (i : Fin d) : |b.repr (N.log x) i| ≤ R ^ max n (power j) :=
          (hsmall x List.mem_cons_self i).trans (pow_le_pow_right₀ hR₁ (le_max_left _ _))
        have hΔ := log_mul_truncate L j x xs.prod y hy_mem
        have hsum := repr_zero_outside F L b (fun j => (hL j).1) hb hΔ hl
        have hcorrect : b.repr (N.log (x * xs.prod)) l =
            b.repr (N.log (x * N.exp y)) l + b.repr (N.log xs.prod) l - b.repr y l := by
          simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at hsum
          linarith
        have hterm := hbinary b A R hR hAR hcut hstr (max n (power j)) _ _ hx_bound hy_bound l
        rw [(Bch.diffeomorphism N).2.1] at hterm
        rw [List.prod_cons, hcorrect, hy, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul]
        by_cases hi : b l ∈ L.layer j
        · simp only [ite_eq_left hi, sub_zero]
          exact (abs_add_le _ _).trans (by linarith [ihs hlen' hsmall' l hl])
        · simp only [ite_eq_right hi, add_sub_cancel_right]
          rw [one_mul]
          exact hterm.trans (le_add_of_nonneg_left (show 0 ≤ (xs.length : ℝ) * R ^ B by positivity))
  intro g hg hsmall l
  apply hclaim (k + 1) g hg hsmall l
  rw [L.trivial (k + 1) (by omega), LieSubalgebra.mem_bot]
  exact b.ne_zero l


private theorem eval_scaled_le {d k : ℕ} {H A R : ℝ} (p : Fin d → ℝ[X])
    (hp : ∀ l, (p l).natDegree ≤ k) (hheight : coefficientHeight k H p ≤ A)
    (hR : 2 ≤ R) (hA : A ≤ R) (i : Fin (k + 1)) (l : Fin d) :
    |(p l).eval (H * (i : ℕ))| ≤ R ^ (k * (k + 1) + 1 + (k + 1)) := by
  have hR₁ : 1 ≤ R := by linarith
  conv_lhs => rw [(p l).as_sum_range' (k + 1) (Nat.lt_succ_of_le (hp l))]
  simp only [eval_finsetSum, eval_monomial]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (k + 1), R ^ (k * (k + 1) + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hi : (i : ℝ) ≤ R ^ (k + 1) := by
        have hi' : (i : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast i.isLt.le
        exact hi'.trans (nat_le_base_pow hR (k + 1))
      have hipow : (i : ℝ) ^ j ≤ R ^ (k * (k + 1)) := by
        calc
          _ ≤ (R ^ (k + 1)) ^ j := pow_le_pow_left₀ (by positivity) hi _
          _ ≤ (R ^ (k + 1)) ^ k := pow_le_pow_right₀ (one_le_pow₀ hR₁) hjk
          _ = _ := by rw [← pow_mul, Nat.mul_comm]
      rw [mul_pow, ← mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i : ℝ) ^ j),
        pow_succ, mul_comm (R ^ _) R]
      exact mul_le_mul (((coeffHeight_le.mp hheight).2 j hjk l).trans hA) hipow
        (by positivity) (by linarith)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add R _ (k + 1)]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (nat_le_base_pow hR (k + 1)) (by positivity)

private theorem height_le_of_samples (k : ℕ) :
    ∃ L : ℕ, ∀ {d : ℕ} (p : Fin d → ℝ[X]) (H Q R : ℝ),
      2 ≤ R → 1 ≤ Q → (∀ l, (p l).natDegree ≤ k) →
      (∀ (i : Fin (k + 1)) l, |(p l).eval (H * (i : ℕ))| ≤ Q) →
      coefficientHeight k H p ≤ Q * R ^ L := by
  classical
  let v (i : Fin (k + 1)) : ℝ := (i : ℕ)
  have hv : Set.InjOn v (↑(Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))) := by
    intro i _ j _ hij
    change ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) at hij
    exact Fin.ext (by exact_mod_cast hij)
  let b := Lagrange.basis Finset.univ v
  obtain ⟨L, hL⟩ := exists_nat_gt (∑ j ∈ Finset.range (k + 1), ∑ i, |(b i).coeff j|)
  refine ⟨L, ?_⟩
  intro d p H Q R hR hQ hp hs
  apply coeffHeight_le.mpr
  refine ⟨one_le_mul_of_one_le_of_one_le hQ (one_le_pow₀ (by linarith)), fun j hj l => ?_⟩
  let P := (p l).comp (C H * X)
  have hdeg : P.natDegree ≤ k := by
    have hlin : (C H * X : ℝ[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul (hp l) hlin)
  have hid := Lagrange.eq_interpolate (f := P) hv (by
    simpa using (degree_le_natDegree.trans_lt (show (P.natDegree : WithBot ℕ) < (k + 1 : ℕ) by
      exact_mod_cast (Nat.lt_succ_of_le hdeg))))
  rw [← coeff_scale]
  change |P.coeff j| ≤ _
  rw [hid, Lagrange.interpolate_apply, finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, Q * |(b i).coeff j| := by
      apply Finset.sum_le_sum
      intro i _
      rw [coeff_C_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [P, v, eval_comp] using hs i l)
        (abs_nonneg _)
    _ ≤ Q * R ^ L := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      refine (Finset.single_le_sum (f := fun j => ∑ i, |(b i).coeff j|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans ?_
      exact hL.le.trans (nat_le_base_pow hR L)

theorem product : productStatement.{u,v} := by
  intro k d
  obtain ⟨D, hD⟩ := listProductBound.{u,v} k d (k * (k + 1) + 1 + (k + 1))
  obtain ⟨L, hL⟩ := height_le_of_samples k
  refine ⟨D + L, ?_⟩
  intro N X Λ b A H hmodel hH a ha f hf
  let h := fun i => CoefSpec.height k b H (f i)
  let M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, ha⟩⟩) h
  let R := 2 * A * a * M
  have hM (i : Fin a) : h i ≤ M := Finset.le_sup' h (Finset.mem_univ i)
  have hM₁ : 1 ≤ M :=
    ((coeffHeight_le.mp (le_refl (h ⟨0, ha⟩))).1).trans (hM ⟨0, ha⟩)
  have hA := hmodel.1
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hAM : A ≤ 2 * A * a := by nlinarith
  have hbase : 2 * A * a ≤ R := le_mul_of_one_le_right (by positivity) hM₁
  have hR : 2 ≤ R := (by nlinarith : (2 : ℝ) ≤ 2 * A * a).trans hbase
  have hRM : M ≤ R := le_mul_of_one_le_left (by linarith) (by nlinarith)
  have hRa : (a : ℝ) ≤ R := (by nlinarith : (a : ℝ) ≤ 2 * A * a).trans hbase
  let g (t : ℝ) := (List.ofFn fun i => f i t).prod
  have hg : X.IsAdapted g := by
    have hGroup := Word.adaptedGroup N k X.toFilteredLieGroup
    have hall (fs : List (ℝ → N.G)) (hs : ∀ x ∈ fs, X.IsAdapted x) : X.IsAdapted fs.prod := by
      induction fs with
      | nil => exact hGroup.1
      | cons x xs ih =>
        exact hGroup.2.1 _ _ (hs _ List.mem_cons_self)
          (ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)))
    have he : g = (List.ofFn f).prod := by
      funext t
      rw [Pi.list_prod_apply, List.map_ofFn]
      rfl
    rw [he]
    exact hall _ (by simpa only [List.forall_mem_ofFn_iff] using hf)
  have hgpol l := logPolynomial_spec X.toFilteredLieGroup b LinearMap.id g hg l
  change coefficientHeight k H (logPolynomial b LinearMap.id g) ≤ R ^ (D + L)
  rw [pow_add]
  refine hL _ H (R ^ D) R hR (one_le_pow₀ (by linarith)) (fun l => (hgpol l).1) ?_
  intro i l
  rw [(hgpol l).2, LinearMap.id_apply]
  apply hD X.toFilteredLieGroup b A R hR (hAM.trans hbase)
    hmodel.2.2.2.1 hmodel.2.2.2.2.1 a hRa _ (by simp) _ l
  intro x hx j
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
  have hpoly s := logPolynomial_spec X.toFilteredLieGroup b LinearMap.id (f r) (hf r) s
  simpa only [(hpoly j).2, LinearMap.id_apply] using
    eval_scaled_le (logPolynomial b LinearMap.id (f r)) (fun s => (hpoly s).1)
      (le_refl (h r)) hR ((hM r).trans hRM) i j


private theorem filtrationQuotientBasis {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    (F : FilteredLieGroup N k) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (hb : ChartSpec.RespectsFiltration b F) (j : ℕ) :
    ∃ (I : LieIdeal ℝ N.Algebra) (e : ℕ)
      (a : Module.Basis (Fin e) ℝ (N.Algebra ⧸ I)) (ι : Fin e ↪ Fin d),
      (I : Set N.Algebra) = F.lieLayer j ∧
      (∀ x l, a.repr (I.mkQ x) l = b.repr x (ι l)) := by
  classical
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  let I : LieIdeal ℝ N.Algebra :=
    { (L.layer j).toSubmodule with
      lie_mem := fun {x z} hz => by
        have hx : x ∈ L.layer 0 := L.layer_zero.symm ▸ LieSubalgebra.mem_top x
        simpa using L.bracket_mem 0 j hx hz }
  let J := {i : Fin d // b i ∉ L.layer j}
  let e := Fintype.card J
  let σ : Fin e ≃ J := (Fintype.equivFin J).symm
  let ι : Fin e ↪ Fin d := σ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let proj : N.Algebra →ₗ[ℝ] (Fin e → ℝ) := LinearMap.pi (fun l => b.coord (ι l))
  have hker : I.toSubmodule = LinearMap.ker proj := by
    ext x
    constructor
    · intro hx
      apply LinearMap.mem_ker.mpr
      ext l
      exact repr_zero_outside F L b (fun j => (hL j).1) hb hx (σ l).2
    · intro hx
      have hx' := LinearMap.mem_ker.mp hx
      rw [← b.sum_repr x]
      apply I.toSubmodule.sum_mem
      intro l _
      by_cases hl : b l ∈ L.layer j
      · exact (L.layer j).smul_mem _ hl
      · have hz₀ : b.repr x (ι (σ.symm ⟨l, hl⟩)) = 0 := congrFun hx' _
        have hz : b.repr x l = 0 := by simpa [ι] using hz₀
        rw [hz, zero_smul]
        exact I.toSubmodule.zero_mem
  let E₀ := I.toSubmodule.liftQ proj hker.le
  have hsurj : Function.Surjective E₀ := by
    intro w
    let cs (i : Fin d) := if hi : b i ∉ L.layer j then w (σ.symm ⟨i, hi⟩) else 0
    refine ⟨I.mkQ (b.equivFun.symm cs), ?_⟩
    ext l
    change b.repr (b.equivFun.symm cs) (ι l) = w l
    rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp [cs, ι, (σ l).2]
  let E : (N.Algebra ⧸ I) ≃ₗ[ℝ] (Fin e → ℝ) := LinearEquiv.ofBijective E₀
    ⟨LinearMap.ker_eq_bot.mp (I.toSubmodule.ker_liftQ_eq_bot' proj hker), hsurj⟩
  exact ⟨I, e, Module.Basis.ofEquivFun E, ι, (hL j).1, fun _ _ => rfl⟩

theorem filtrationGrid : filtrationGridStatement.{u,v} := by
  intro N k d X Λ b A hA
  obtain ⟨b₀, inner, hib, _, houter⟩ := hA.2.2.2.2.2.2.2.1
  refine ⟨b₀, houter.1, hib, fun m f hm hf =>
    (projectedGrid X.toFilteredLieGroup Λ b LinearMap.id houter.1
      (ambientOuter houter) m f hm hf).1, fun j => ?_⟩
  obtain ⟨I, e, a, ι, hI, ha⟩ := filtrationQuotientBasis X.toFilteredLieGroup b hA.2.2.2.1 j
  refine ⟨I, e, a, ι, hI, ha, projectedGrid X.toFilteredLieGroup Λ a I.mkQ houter.1 ?_⟩
  intro g hg l
  rw [ha]
  exact ambientOuter houter g hg (ι l)

end

end LocalUniformity.Coef
