import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FixedPrime
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Padic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Compatible
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Batteries.Tactic.OpenPrivate

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Function

namespace LocalUniformity.FixedPrime

noncomputable section

abbrev derivativeNumerator := FixedPrimeSpec.derivativeNumerator
abbrev meanLocalNorm := @FixedPrimeSpec.meanLocalNorm

theorem numerator_nonzero : FixedPrimeSpec.numeratorNonzeroStatement := by
  classical
  intro j h
  let a : Fin (j + 1) → ℤ := Fin.cases 0 (fun _ => 1)
  have hEval := congrArg (MvPolynomial.eval a) h
  simp only [FixedPrimeSpec.derivativeNumerator, map_sum, map_mul, map_prod, map_add,
    MvPolynomial.eval_X, map_zero] at hEval
  have hsum (ω : CubeVertex j) (hω : ω ≠ ∅) :
      ∑ i ∈ ω, a i.succ > 0 := by
    have hcard := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hω)
    simpa [a] using (show (0 : ℤ) < (ω.card : ℤ) by exact_mod_cast hcard)
  have hone : (∑ ω : CubeVertex j,
        (MvPolynomial.eval a) (if Even ω.card then 1 else -1) *
          ∏ ω' ∈ Finset.univ.erase ω, (a 0 + ∑ i ∈ ω', a i.succ)) =
      ∏ ω' ∈ (Finset.univ.erase (∅ : CubeVertex j)), (∑ i ∈ ω', a i.succ) := by
    rw [Finset.sum_eq_single (∅ : CubeVertex j)]
    · simp [a]
    · intro ω _ hω
      rw [Finset.prod_eq_zero (i := (∅ : CubeVertex j))]
      · simp
      · exact Finset.mem_erase.mpr ⟨Ne.symm hω, Finset.mem_univ _⟩
      · simp [a]
    · simp
  rw [hone] at hEval
  have hpos : 0 < ∏ ω' ∈ (Finset.univ.erase (∅ : CubeVertex j)), ∑ i ∈ ω', a i.succ :=
    Finset.prod_pos fun ω' hω' => hsum ω' (Finset.mem_erase.mp hω').1
  exact hpos.ne' hEval

/-- The independent choices of the conductor and length cutoffs in the limiting argument. -/
private theorem fixed_prime_of_bound (hbound : FixedPrimeSpec.fixedPrimeBoundStatement) :
    FixedPrimeSpec.fixedPrimeStatement := by
  intro j hj p hp ε hε
  obtain ⟨C, hC, hbound⟩ := hbound j hj
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have htail : Tendsto (fun n : ℕ => (2 : ℝ) ^ j / (p : ℝ) ^ n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity) (inv_lt_one_of_one_lt₀ hp')
    simpa only [inv_pow, ← div_eq_mul_inv, mul_zero] using h.const_mul ((2 : ℝ) ^ j)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))
  let M := max 1 m
  have hM : (2 : ℝ) ^ j / (p : ℝ) ^ (M + 1) < ε / 3 :=
    hm _ (by dsimp [M]; omega)
  have hroots := Compatible.Results.rootProportionRealLimit p (j + 1) (derivativeNumerator j)
    (numerator_nonzero j)
  obtain ⟨l, hl⟩ := eventually_atTop.mp (hroots.eventually
    (gt_mem_nhds (show 0 < ε / (3 * C) by positivity)))
  let ℓ := max 1 l
  have hℓ := hl ℓ (le_max_right _ _)
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * C * (p : ℝ) ^ ℓ / ε)
  refine ⟨2 * (ℓ + M) + 2, max 1 n, ?_⟩
  intro q hq ξ hξ he N hN f hf τ atZero hz
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN)
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast (le_max_right 1 n).trans hN
  have hlength : C * ((p : ℝ) ^ ℓ / (N : ℝ)) < ε / 3 := by
    rw [← mul_div_assoc, div_lt_iff₀ (show (0 : ℝ) < N by exact_mod_cast hNpos)]
    have hh := (div_lt_iff₀ hε).mp (hn.trans_le hnN)
    linarith only [hh]
  have hroot : C * (Compatible.rootProportion p (j + 1) (derivativeNumerator j) ℓ).toReal
      < ε / 3 := by
    have hh := (lt_div_iff₀ (show 0 < 3 * C by positivity)).mp hℓ
    linarith only [hh]
  refine lt_of_le_of_lt (hbound p M ℓ N (le_max_left _ _) (le_max_left _ _) hNpos
    ξ hξ he f hf τ atZero hz) ?_
  rw [mul_add]
  linarith only [hM, hroot, hlength]

variable {p : ℕ} [Fact p.Prime]

private theorem residue_eq_zero_iff_dvd (a : ℕ) (x : ℤ_[p]) :
    Compatible.residue p a x = 0 ↔ (p : ℤ_[p]) ^ a ∣ x := by
  rw [← RingHom.mem_ker]
  change x ∈ RingHom.ker (PadicInt.toZModPow a) ↔ _
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private theorem last_layer_nontrivial {e : ℕ} (he : 0 < e)
    (χ : DirichletCharacter ℂ (p ^ e)) (hχ : χ.IsPrimitive) :
    ∃ t : ℤ_[p], χ (Compatible.residue p e (1 + (p : ℤ_[p]) ^ (e - 1) * t)) ≠ 1 := by
  classical
  have hp : p.Prime := Fact.out
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let hd : p ^ (e - 1) ∣ p ^ e := pow_dvd_pow _ (Nat.sub_le _ _)
  by_contra! hall
  have hf : χ.FactorsThrough (p ^ (e - 1)) := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
    intro u hu
    obtain ⟨x, hx⟩ := Compatible.Results.residueSurjective p e (u : ZMod (p ^ e))
    have hu' : ZMod.cast (u : ZMod (p ^ e)) = (1 : ZMod (p ^ (e - 1))) := by
      have := congrArg Units.val (MonoidHom.mem_ker.mp hu)
      simpa [ZMod.unitsMap, ZMod.castHom_apply] using this
    have hlow : Compatible.residue p (e - 1) x = 1 :=
      (Compatible.Results.residueCompatible p (e - 1) e (Nat.sub_le _ _) x).symm.trans (hx ▸ hu')
    have hzero : Compatible.residue p (e - 1) (x - 1) = 0 := by
      simp [hlow]
    obtain ⟨t, ht⟩ := (residue_eq_zero_iff_dvd _ _).mp hzero
    have heq : 1 + (p : ℤ_[p]) ^ (e - 1) * t = x := by rw [← ht]; ring
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    simpa [MulChar.toUnitHom_eq, heq, hx] using hall t
  have hpows : p ^ e ∣ p ^ (e - 1) := by
    have h := χ.conductor_dvd_of_mem_conductorSet hf
    change χ.conductor = p ^ e at hχ
    rwa [hχ] at h
  have hlt : p ^ (e - 1) < p ^ e :=
    pow_lt_pow_right₀ hp.one_lt (by omega)
  exact (not_lt_of_ge (Nat.le_of_dvd (pow_pos hp.pos _) hpows)) hlt

private def principalCharacter {e : ℕ} (χ : DirichletCharacter ℂ (p ^ e)) (s : ℕ)
    (t : ℤ_[p]) : ℂ :=
  χ (Compatible.residue p e (1 + (p : ℤ_[p]) ^ s * t))

private theorem principalCharacter_add {e s : ℕ} (χ : DirichletCharacter ℂ (p ^ e))
    (hs : e ≤ s + s) (u v : ℤ_[p]) :
    principalCharacter χ s (u + v) = principalCharacter χ s u * principalCharacter χ s v := by
  have hsq : Compatible.residue p e ((p : ℤ_[p]) ^ s * (p : ℤ_[p]) ^ s) = 0 := by
    rw [← pow_add, residue_eq_zero_iff_dvd]
    exact pow_dvd_pow _ hs
  have heq : Compatible.residue p e (1 + (p : ℤ_[p]) ^ s * (u + v)) =
      Compatible.residue p e ((1 + (p : ℤ_[p]) ^ s * u) * (1 + (p : ℤ_[p]) ^ s * v)) := by
    rw [show (1 + (p : ℤ_[p]) ^ s * u) * (1 + (p : ℤ_[p]) ^ s * v) =
      1 + (p : ℤ_[p]) ^ s * (u + v) +
        ((p : ℤ_[p]) ^ s * (p : ℤ_[p]) ^ s) * (u * v) by ring]
    symm
    calc
      _ = Compatible.residue p e (1 + (p : ℤ_[p]) ^ s * (u + v)) +
          Compatible.residue p e ((p : ℤ_[p]) ^ s * (p : ℤ_[p]) ^ s) *
            Compatible.residue p e (u * v) := by
              rw [map_add, map_mul]
      _ = _ := by rw [hsq, zero_mul, add_zero]
  simp only [principalCharacter, heq, map_mul]

private theorem principalCharacter_nontrivial_mul {e s : ℕ}
    (χ : DirichletCharacter ℂ (p ^ e)) (hχ : χ.IsPrimitive) (hs : s < e)
    {d : ℤ_[p]} (hd : Compatible.residue p (e - s) d ≠ 0) :
    ∃ t : ℤ_[p], principalCharacter χ s (d * t) ≠ 1 := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (map_zero _)
  obtain ⟨n, u, hn, hu⟩ := Compatible.Results.unitDecomposition p d hd0
  have hnlt : n < e - s := by
    by_contra! h
    apply hd
    apply (Compatible.Results.valuationResidue p d (e - s)).mp
    rw [hn]
    exact_mod_cast h
  obtain ⟨t, ht⟩ := last_layer_nontrivial (p := p) (e := e) (by omega) χ hχ
  refine ⟨(p : ℤ_[p]) ^ (e - 1 - (s + n)) * (↑u⁻¹ * t), ?_⟩
  unfold principalCharacter
  convert ht using 3
  rw [hu]
  congr 1
  calc
    (p : ℤ_[p]) ^ s *
        ((p : ℤ_[p]) ^ n * ↑u *
          ((p : ℤ_[p]) ^ (e - 1 - (s + n)) * (↑u⁻¹ * t))) =
        (p : ℤ_[p]) ^ (s + n + (e - 1 - (s + n))) * (↑u * ↑u⁻¹) * t := by
          simp only [pow_add]
          ring
    _ = (p : ℤ_[p]) ^ (e - 1) * t := by
      rw [show s + n + (e - 1 - (s + n)) = e - 1 by omega]
      simp


private theorem integral_principalCharacter_mul_eq_zero {e s : ℕ}
    (χ : DirichletCharacter ℂ (p ^ e)) (hχ : χ.IsPrimitive)
    (hs : s < e) (hss : e ≤ s + s) {d : ℤ_[p]}
    (hd : Compatible.residue p (e - s) d ≠ 0) :
    (∫ y : ℤ_[p], principalCharacter χ s (d * y) ∂Compatible.haar p) = 0 := by
  obtain ⟨t, ht⟩ := principalCharacter_nontrivial_mul χ hχ hs hd
  let μ := Compatible.haar p
  let g (y : ℤ_[p]) := principalCharacter χ s (d * y)
  have htrans : (∫ y, g (t + y) ∂μ) = ∫ y, g y ∂μ :=
    integral_add_left_eq_self (μ := μ) g t
  have heq (y : ℤ_[p]) : g (t + y) = g t * g y := by
    unfold g
    rw [mul_add, principalCharacter_add χ hss]
  simp_rw [heq, integral_const_mul] at htrans
  have hzero : (g t - 1) * (∫ y, g y ∂μ) = 0 := by
    rw [sub_mul, one_mul, htrans, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ht)

private theorem scaled_numerator_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a w σ : ι → ℤ_[p]) (v : ℤ_[p]) (hw : ∀ i, w i * a i = v) :
    (∑ i, σ i * w i) * (∏ i, a i) =
      v * (∑ i, σ i * ∏ k ∈ Finset.univ.erase i, a k) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.prod_erase_mul _ a hi]
  calc
    _ = σ i * (w i * a i) * ∏ k ∈ Finset.univ.erase i, a k := by ring
    _ = _ := by rw [hw i]; ring

private theorem numerator_residue_of_scaled {ℓ M : ℕ} {v d z : ℤ_[p]}
    (h : d * z = (p : ℤ_[p]) ^ M * v)
    (hd : Compatible.residue p (ℓ + M) d = 0) :
    Compatible.residue p ℓ v = 0 := by
  rcases (residue_eq_zero_iff_dvd _ _).mp hd with ⟨t, ht⟩
  apply (residue_eq_zero_iff_dvd _ _).mpr
  refine ⟨t * z, ?_⟩
  apply mul_left_cancel₀ (show (p : ℤ_[p]) ^ M ≠ 0 from pow_ne_zero _ (NeZero.ne _))
  rw [← h, ht, pow_add]
  ring


private theorem one_add_pow_mul_isUnit {s : ℕ} (hs : 0 < s) (v : ℤ_[p]) :
    IsUnit (1 + (p : ℤ_[p]) ^ s * v) := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have hdiv : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ s * v := by
    exact dvd_mul_of_dvd_left (by simpa only [pow_one] using
      (pow_dvd_pow (p : ℤ_[p]) (show 1 ≤ s by omega))) _
  intro h
  have h1 := dvd_sub h hdiv
  rw [add_sub_cancel_right] at h1
  have hz := (residue_eq_zero_iff_dvd 1 (1 : ℤ_[p])).mpr (by simpa using h1)
  have hp : p.Prime := Fact.out
  let : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ 1)) := by
    simpa only [pow_one] using (inferInstance : Nontrivial (ZMod p))
  exact one_ne_zero ((map_one (Compatible.residue p 1)).symm.trans hz)

private theorem valuation_unit (u : ℤ_[p]ˣ) : (u : ℤ_[p]).valuation = 0 := by
  by_contra! h
  have hmem := (PadicInt.mem_span_pow_iff_le_valuation (u : ℤ_[p]) u.ne_zero 1).mpr
    (Nat.pos_of_ne_zero h)
  rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p] at hmem
  exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit hmem

private theorem factor_at_unit_mul_pow {q : ℕ} (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ : ℝ) (atZero : ℂ) (n : ℕ) (u : ℤ_[p]ˣ) :
    PadicSpec.localFactor ξ f τ p atZero ((p : ℤ_[p]) ^ n * u) =
      PadicSpec.localCoefficient ξ f τ p n *
        PadicSpec.localCharacter ξ p (Compatible.residue p (q.factorization p) u) := by
  have hn : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have hx : (p : ℤ_[p]) ^ n * (u : ℤ_[p]) ≠ 0 := mul_ne_zero hn u.ne_zero
  have hv : ((p : ℤ_[p]) ^ n * (u : ℤ_[p])).valuation = n := by
    rw [PadicInt.valuation_p_pow_mul _ _ u.ne_zero, valuation_unit u, add_zero]
  have hu : (PadicInt.unitCoeff hx : ℤ_[p]) = u := by
    have heq := PadicInt.unitCoeff_spec hx
    rw [hv, mul_comm (PadicInt.unitCoeff hx : ℤ_[p])] at heq
    exact (mul_left_cancel₀ hn heq).symm
  simp only [PadicSpec.localFactor, dite_eq_right hx, hv, hu]

private theorem factor_shift {q : ℕ} (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ : ℝ) (atZero : ℂ)
    {s M n : ℕ} (hs : 0 < s) (hn : n ≤ M) (u : ℤ_[p]ˣ) (y : ℤ_[p]) :
    let x := (p : ℤ_[p]) ^ n * (u : ℤ_[p])
    let w := (p : ℤ_[p]) ^ (M - n) * (↑u⁻¹ : ℤ_[p])
    PadicSpec.localFactor ξ f τ p atZero (x + (p : ℤ_[p]) ^ (s + M) * y) =
      PadicSpec.localFactor ξ f τ p atZero x *
        principalCharacter (PadicSpec.localCharacter ξ p) s (w * y) := by
  dsimp only
  let w := (p : ℤ_[p]) ^ (M - n) * (↑u⁻¹ : ℤ_[p])
  let v := (one_add_pow_mul_isUnit hs (w * y)).unit
  have hv : (v : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ s * (w * y) := IsUnit.unit_spec _
  have hw : (u : ℤ_[p]) * w = (p : ℤ_[p]) ^ (M - n) := by
    dsimp [w]
    rw [mul_left_comm, Units.mul_inv, mul_one]
  have heq : (p : ℤ_[p]) ^ n * (u : ℤ_[p]) + (p : ℤ_[p]) ^ (s + M) * y =
      (p : ℤ_[p]) ^ n * ↑(u * v) := by
    rw [Units.val_mul, hv]
    calc
      _ = (p : ℤ_[p]) ^ n * (u : ℤ_[p]) +
          ((p : ℤ_[p]) ^ s * ((p : ℤ_[p]) ^ n * ((u : ℤ_[p]) * w))) * y := by
        rw [hw, ← pow_add, Nat.add_sub_of_le hn, ← pow_add]
      _ = _ := by ring
  rw [heq, factor_at_unit_mul_pow, factor_at_unit_mul_pow]
  simp only [principalCharacter, Units.val_mul, hv, map_mul, w, mul_assoc]

private theorem conjugate_principalCharacter {e s : ℕ} (χ : DirichletCharacter ℂ (p ^ e))
    (hs : 0 < s) (hss : e ≤ s + s) (v : ℤ_[p]) :
    conjugate (principalCharacter χ s v) = principalCharacter χ s (-v) := by
  have hp : p.Prime := Fact.out
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let u := (one_add_pow_mul_isUnit hs v).unit.map (Compatible.residue p e).toMonoidHom
  have hu : (u : ZMod (p ^ e)) = Compatible.residue p e (1 + (p : ℤ_[p]) ^ s * v) := by
    simp [u]
  have hnorm : ‖principalCharacter χ s v‖ = 1 := by
    unfold principalCharacter
    rw [← hu]
    exact χ.unit_norm_eq_one u
  have hp0 : principalCharacter χ s v ≠ 0 := by
    intro h
    simp [h] at hnorm
  apply mul_left_cancel₀ hp0
  rw [← principalCharacter_add χ hss, add_neg_cancel]
  change _ * (starRingEnd ℂ) _ = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  simp [principalCharacter]


private def cubeSign {j : ℕ} (ω : CubeVertex j) : ℤ_[p] :=
  if Even ω.card then 1 else -1

private theorem principalCharacter_sum {e s : ℕ} (χ : DirichletCharacter ℂ (p ^ e))
    (hss : e ≤ s + s) {ι : Type*} (S : Finset ι) (a : ι → ℤ_[p]) :
    principalCharacter χ s (∑ i ∈ S, a i) = ∏ i ∈ S, principalCharacter χ s (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [principalCharacter]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, principalCharacter_add χ hss, ih]

private theorem cube_integrand_shift {j q : ℕ} (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ : ℝ) (atZero : ℂ) (c : CubeDataSpec.CubeTuple j) (x : ℤ_[p])
    {s M : ℕ} (hs : 0 < s) (hss : q.factorization p ≤ s + s)
    (n : CubeVertex j → ℕ) (u : CubeVertex j → ℤ_[p]ˣ)
    (hn : ∀ ω, n ω ≤ M)
    (hu : ∀ ω, x + (CubeSpec.position c.1 c.2 ω : ℤ) =
      (p : ℤ_[p]) ^ n ω * (u ω : ℤ_[p]))
    (y : ℤ_[p]) :
    let b := PadicSpec.localFactor ξ f τ p atZero
    let w (ω : CubeVertex j) := (p : ℤ_[p]) ^ (M - n ω) * (↑(u ω)⁻¹ : ℤ_[p])
    PadicSpec.localCubeIntegrand p b c (x + (p : ℤ_[p]) ^ (s + M) * y) =
      PadicSpec.localCubeIntegrand p b c x *
        principalCharacter (PadicSpec.localCharacter ξ p) s ((∑ ω, cubeSign ω * w ω) * y) := by
  classical
  dsimp only
  rw [Finset.sum_mul, principalCharacter_sum _ hss]
  unfold PadicSpec.localCubeIntegrand
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro ω _
  rw [add_right_comm x, hu ω, factor_shift ξ f τ atZero hs (hn ω) (u ω) y, ← hu ω]
  by_cases hω : Even ω.card
  · simp [CubeSpec.conjugateAt, cubeSign, hω]
  · simp only [CubeSpec.conjugateAt, cubeSign, ite_eq_right hω, neg_mul, one_mul]
    have hmul (a b : ℂ) : conjugate (a * b) = conjugate a * conjugate b :=
      map_mul (starRingEnd ℂ) a b
    rw [hmul, conjugate_principalCharacter _ hs hss]

private theorem eval_numerator {j : ℕ} (c : CubeDataSpec.CubeTuple j) (x : ℤ_[p]) :
    let z : Fin (j + 1) → ℤ_[p] := Fin.cases (x + (c.1 : ℤ)) (fun i => (c.2 i : ℤ))
    let a (ω : CubeVertex j) : ℤ_[p] := x + (CubeSpec.position c.1 c.2 ω : ℤ)
    (derivativeNumerator j).eval₂ (Int.castRingHom ℤ_[p]) z =
      ∑ ω : CubeVertex j, cubeSign ω * ∏ ω' ∈ Finset.univ.erase ω, a ω' := by
  classical
  dsimp only
  simp only [derivativeNumerator, FixedPrimeSpec.derivativeNumerator,
    ← MvPolynomial.coe_eval₂Hom, map_sum, map_mul, map_prod, map_add]
  apply Finset.sum_congr rfl
  intro ω _
  congr 1
  · by_cases hω : Even ω.card
    · simp [cubeSign, hω]
    · simp only [cubeSign, ite_eq_right hω]
      exact map_neg (MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) _) 1 |>.trans (by simp)
  · apply Finset.prod_congr rfl
    intro ω' _
    simp [CubeSpec.position, add_assoc]

private theorem retained_cube_average_zero {j q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (hξ : ξ.IsPrimitive) (f : ArithmeticSequence) (τ : ℝ) (atZero : ℂ)
    (c : CubeDataSpec.CubeTuple j) (x : ℤ_[p])
    {ℓ M : ℕ} (hℓ : 1 ≤ ℓ) (he : 2 * (ℓ + M) + 2 ≤ q.factorization p)
    (hret : ∀ ω : CubeVertex j,
      Compatible.residue p (M + 1) (x + (CubeSpec.position c.1 c.2 ω : ℤ)) ≠ 0)
    (hP : Compatible.residue p ℓ
      ((derivativeNumerator j).eval₂ (Int.castRingHom ℤ_[p])
        (Fin.cases (x + (c.1 : ℤ)) (fun i => (c.2 i : ℤ)))) ≠ 0) :
    let b := PadicSpec.localFactor ξ f τ p atZero
    (∫ y : ℤ_[p], PadicSpec.localCubeIntegrand p b c
        (x + (p : ℤ_[p]) ^ (q.factorization p - ℓ) * y) ∂Compatible.haar p) = 0 := by
  classical
  let a (ω : CubeVertex j) : ℤ_[p] := x + (CubeSpec.position c.1 c.2 ω : ℤ)
  have ha (ω : CubeVertex j) : a ω ≠ 0 := by
    intro hz
    apply hret ω
    change Compatible.residue p (M + 1) (a ω) = 0
    rw [hz, map_zero]
  choose n u hnval hu using fun ω => Compatible.Results.unitDecomposition p (a ω) (ha ω)
  have hn (ω : CubeVertex j) : n ω ≤ M := by
    by_contra! h
    apply hret ω
    change Compatible.residue p (M + 1) (a ω) = 0
    apply (Compatible.Results.valuationResidue p (a ω) (M + 1)).mp
    rw [hnval ω]
    exact_mod_cast (show M + 1 ≤ n ω by omega)
  let w (ω : CubeVertex j) := (p : ℤ_[p]) ^ (M - n ω) * (↑(u ω)⁻¹ : ℤ_[p])
  let d := ∑ ω, cubeSign ω * w ω
  have hw (ω : CubeVertex j) : w ω * a ω = (p : ℤ_[p]) ^ M := by
    rw [hu ω]
    calc
      _ = ((p : ℤ_[p]) ^ (n ω + (M - n ω))) *
          ((u ω : ℤ_[p]) * (↑(u ω)⁻¹ : ℤ_[p])) := by
        simp only [w, pow_add]
        ring
      _ = _ := by rw [Nat.add_sub_of_le (hn ω), Units.mul_inv, mul_one]
  have hd : Compatible.residue p (ℓ + M) d ≠ 0 := by
    intro hdz
    apply hP
    apply numerator_residue_of_scaled (d := d) (z := ∏ ω, a ω) _ hdz
    rw [eval_numerator]
    exact scaled_numerator_eq a w cubeSign _ hw
  let e := q.factorization p
  let s := e - (ℓ + M)
  have hs : 0 < s := by dsimp [s, e]; omega
  have hss : e ≤ s + s := by dsimp [s, e]; omega
  have hsM : s + M = e - ℓ := by dsimp [s, e]; omega
  have hes : e - s = ℓ + M := by dsimp [s, e]; omega
  have hslt : s < e := by dsimp [s, e]; omega
  dsimp only
  change (∫ y : ℤ_[p], PadicSpec.localCubeIntegrand p (PadicSpec.localFactor ξ f τ p atZero) c
    (x + (p : ℤ_[p]) ^ (e - ℓ) * y) ∂Compatible.haar p) = 0
  rw [← hsM]
  simp_rw [cube_integrand_shift ξ f τ atZero c x hs hss n u hn hu, integral_const_mul]
  rw [integral_principalCharacter_mul_eq_zero _ (Padic.local_character ξ hξ p).1
    hslt hss (by rwa [hes]), mul_zero]

private def residuePairs {j m : ℕ} [NeZero m] (N : ℕ) (R : Finset (Fin (j + 1) → ZMod m)) :
    Finset (CubeDataSpec.CubeTuple j × ZMod m) := by
  classical
  exact (CubeDataSpec.cubes j N ×ˢ Finset.univ).filter fun (c, z) =>
    (Fin.cases z (fun i => (c.2 i : ZMod m))) ∈ R

private theorem residuePairs_card {j m N : ℕ} [NeZero m] (hm : 0 < m)
    (R : Finset (Fin (j + 1) → ZMod m)) :
    (residuePairs N R).card ≤ R.card * (N * (2 * N / m + 1) ^ j) := by
  classical
  let L := (N : ℤ)
  let D := (2 * N / m : ℕ)
  let bases := Finset.Icc (1 : ℤ) L
  let quotients := Finset.Icc (0 : ℤ) (D : ℤ)
  let box := R ×ˢ (bases ×ˢ Fintype.piFinset (fun _ : Fin j => quotients))
  let code (cz : CubeDataSpec.CubeTuple j × ZMod m) :
      (Fin (j + 1) → ZMod m) × (ℤ × (Fin j → ℤ)) :=
    (Fin.cases cz.2 (fun i => (cz.1.2 i : ZMod m)),
      (cz.1.1, fun i : Fin j => (cz.1.2 i + L) / (m : ℤ)))
  have hbases : bases.card = N := by simp [bases, L, Int.card_Icc]
  have hquotients : quotients.card = D + 1 := by
    change (Finset.Icc (0 : ℤ) (D : ℤ)).card = D + 1
    rw [Int.card_Icc]
    simp only [sub_zero, ← Int.natCast_succ, Int.toNat_natCast, Nat.succ_eq_add_one]
  have hbox : box.card = R.card * (N * (2 * N / m + 1) ^ j) := by
    simp [box, Finset.card_product, hbases, hquotients, D]
  rw [← hbox]
  refine Finset.card_le_card_of_injOn code ?_ ?_
  · intro cz hcz
    have hmemb := Finset.mem_filter.mp hcz
    have hc : cz.1 ∈ CubeDataSpec.cubes j N := (Finset.mem_product.mp hmemb.1).1
    have hb := CubeData.mem_cubes.mp hc ∅
    simp only [CubeSpec.position, Finset.sum_empty, add_zero] at hb
    refine Finset.mem_product.mpr ⟨hmemb.2, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr hb, Fintype.mem_piFinset.mpr fun i => ?_⟩⟩
    have hi := abs_le.mp (CubeData.shift_bound hc i)
    apply Finset.mem_Icc.mpr
    change 0 ≤ (cz.1.2 i + L) / (m : ℤ) ∧ (cz.1.2 i + L) / (m : ℤ) ≤ (D : ℤ)
    have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
    rw [show (D : ℤ) = (2 * L) / (m : ℤ) by simp [D, L, Int.natCast_ediv]]
    exact ⟨Int.ediv_nonneg (by dsimp [L]; omega) hm'.le,
      Int.ediv_le_ediv hm' (by dsimp [L]; omega)⟩
  · intro x _ y _ he
    have hz : x.2 = y.2 := by
      simpa [code] using congrArg (fun a => a.1 0) he
    have hb : x.1.1 = y.1.1 := congrArg (fun a => a.2.1) he
    refine Prod.ext (Prod.ext hb (funext fun i => ?_)) hz
    have hr : (x.1.2 i : ZMod m) = (y.1.2 i : ZMod m) := by
      simpa [code] using congrArg (fun a => a.1 i.succ) he
    have hq : (x.1.2 i + L) / (m : ℤ) = (y.1.2 i + L) / (m : ℤ) :=
      congrArg (fun a => a.2.2 i) he
    have hrem : (x.1.2 i + L) % (m : ℤ) = (y.1.2 i + L) % (m : ℤ) := by
      apply (ZMod.intCast_eq_intCast_iff' _ _ m).mp
      push_cast
      rw [hr]
    have hx := Int.mul_ediv_add_emod (x.1.2 i + L) (m : ℤ)
    have hy := Int.mul_ediv_add_emod (y.1.2 i + L) (m : ℤ)
    rw [hq, hrem, hy] at hx
    omega


open private residue_eval from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Compatible

private theorem translated_cylinder (a : ℕ) (t : ℤ_[p]) (r : ZMod (p ^ a)) :
    (Compatible.haar p).real {x | Compatible.residue p a (x + t) = r} =
      ((p : ℝ) ^ a)⁻¹ := by
  let S : Set ℤ_[p] := Compatible.residue p a ⁻¹' {r}
  have hS : MeasurableSet S :=
    (Compatible.Results.residue_continuous p a).measurable (measurableSet_singleton _)
  have hmap := Compatible.Results.haarTranslation p t
  have hmass := Compatible.Results.cylinderMass p a r
  have heq : Compatible.haar p {x | Compatible.residue p a (x + t) = r} =
      Compatible.haar p S := by
    have h := congrArg (fun μ : Measure ℤ_[p] => μ S) hmap
    have hm : Measurable (fun x : ℤ_[p] => t + x) := measurable_const.add measurable_id
    rw [Measure.map_apply hm hS] at h
    change Compatible.haar p {x | Compatible.residue p a (t + x) = r} = Compatible.haar p S at h
    simpa only [add_comm t] using h
  rw [measureReal_def, heq]
  simp [S, hmass]

private def rootFiber {j m : ℕ} [NeZero m]
    (R : Finset (Fin (j + 1) → ZMod m)) (c : CubeDataSpec.CubeTuple j) :
    Finset (ZMod m) := by
  classical
  exact Finset.univ.filter fun z => Fin.cases z (fun i => (c.2 i : ZMod m)) ∈ R

set_option maxHeartbeats 500000 in
private theorem rootFiber_mass {j : ℕ} (a : ℕ) [NeZero (p ^ a)]
    (R : Finset (Fin (j + 1) → ZMod (p ^ a))) (c : CubeDataSpec.CubeTuple j) :
    (Compatible.haar p).real
      {x | Compatible.residue p a (x + (c.1 : ℤ)) ∈ rootFiber R c} =
      ((rootFiber R c).card : ℝ) / (p : ℝ) ^ a := by
  classical
  let g (x : ℤ_[p]) := Compatible.residue p a (x + (c.1 : ℤ))
  let T (r : rootFiber R c) : Set ℤ_[p] := {x | g x = r}
  have hT : {x | g x ∈ rootFiber R c} = ⋃ r, T r := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, T]
    constructor
    · intro hx
      exact ⟨⟨g x, hx⟩, rfl⟩
    · rintro ⟨r, hr⟩
      rw [hr]
      exact r.property
  have hmeas (r : rootFiber R c) : MeasurableSet (T r) :=
    ((Compatible.Results.residue_continuous p a).measurable.comp
      (measurable_id.add_const _)) (measurableSet_singleton _)
  have hdis : Pairwise (Disjoint on T) := by
    intro r s hrs
    refine Set.disjoint_left.mpr fun x hr hs => hrs (Subtype.ext ?_)
    exact hr.symm.trans hs
  change (Compatible.haar p).real {x | g x ∈ rootFiber R c} = _
  rw [hT, measureReal_iUnion_fintype hdis hmeas]
  calc
    _ = ∑ _ : ↥(rootFiber R c), ((p : ℝ) ^ a)⁻¹ := by
      apply Finset.sum_congr rfl
      intro r _
      exact translated_cylinder a (c.1 : ℤ) (r : ZMod (p ^ a))
    _ = _ := by simp [div_eq_mul_inv]

private theorem norm_integral_le_of_translated_support (F : ℤ_[p] → ℂ)
    (hF : Measurable F) (hbound : ∀ x, ‖F x‖ ≤ 1) (t : ℤ_[p])
    (S : Set ℤ_[p]) (hS : MeasurableSet S)
    (hvanish : ∀ x ∉ S, (∫ y : ℤ_[p], F (x + t * y) ∂Compatible.haar p) = 0) :
    ‖∫ x, F x ∂Compatible.haar p‖ ≤ (Compatible.haar p).real S := by
  let μ := Compatible.haar p
  let G (x y : ℤ_[p]) := F (x + t * y)
  have hG : Integrable (Function.uncurry G) (μ.prod μ) := by
    have hm : Measurable (Function.uncurry G) :=
      hF.comp (measurable_fst.add (measurable_const.mul measurable_snd))
    exact ⟨hm.aestronglyMeasurable, .of_bounded (ae_of_all _ fun x => hbound _)⟩
  have htranslate (y : ℤ_[p]) : (∫ x, G x y ∂μ) = ∫ x, F x ∂μ :=
    integral_add_right_eq_self (μ := μ) F (t * y)
  have hEq : (∫ x, ∫ y, G x y ∂μ ∂μ) = ∫ x, F x ∂μ := by
    rw [integral_integral_swap hG]
    simp_rw [htranslate]
    simp [μ]
  let A (x : ℤ_[p]) := ∫ y, G x y ∂μ
  have hInd : S.indicator A = A := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simpa [hx, A, G, μ] using (hvanish x hx).symm
  rw [← hEq]
  change ‖∫ x, A x ∂μ‖ ≤ μ.real S
  rw [← hInd, integral_indicator hS]
  simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const (μ := μ)
    (measure_lt_top μ S) (C := 1) (f := A) (fun x _ => by
      have hn := norm_integral_le_of_norm_le_const (μ := μ)
        (f := G x) (ae_of_all μ (fun y => hbound (x + t * y)))
      simpa [μ, A] using hn)

private theorem local_cube_bound_by_root {j q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (hξ : ξ.IsPrimitive) (f : ArithmeticSequence) (hf : OneBounded f)
    (τ : ℝ) (atZero : ℂ) (hz : ‖atZero‖ ≤ 1)
    (c : CubeDataSpec.CubeTuple j) {ℓ M : ℕ}
    (hℓ : 1 ≤ ℓ) (he : 2 * (ℓ + M) + 2 ≤ q.factorization p)
    [NeZero (p ^ ℓ)]
    (R : Finset (Fin (j + 1) → ZMod (p ^ ℓ)))
    (hR : (↑R : Set (Fin (j + 1) → ZMod (p ^ ℓ))) =
      Compatible.residueZeros p (j + 1) (derivativeNumerator j) ℓ) :
    ‖PadicSpec.localCubeIntegral p (PadicSpec.localFactor ξ f τ p atZero) c‖ ≤
      (2 : ℝ) ^ j / (p : ℝ) ^ (M + 1) + ((rootFiber R c).card : ℝ) / (p : ℝ) ^ ℓ := by
  classical
  let b := PadicSpec.localFactor ξ f τ p atZero
  let F := PadicSpec.localCubeIntegrand p b c
  let t := (p : ℤ_[p]) ^ (q.factorization p - ℓ)
  let B (ω : CubeVertex j) : Set ℤ_[p] :=
    {x | Compatible.residue p (M + 1) (x + (CubeSpec.position c.1 c.2 ω : ℤ)) = 0}
  let Z : Set ℤ_[p] := {x | Compatible.residue p ℓ (x + (c.1 : ℤ)) ∈ rootFiber R c}
  let S := (⋃ ω, B ω) ∪ Z
  have hb : Measurable b := Padic.local_factor_measurable ξ f τ p atZero
  have hbn : ∀ x, ‖b x‖ ≤ 1 := Padic.local_factor_bound ξ f hf τ p atZero hz
  have hF : Measurable F := by
    apply Finset.measurable_fun_prod
    intro ω _
    have h := hb.comp (measurable_id.add_const ((CubeSpec.position c.1 c.2 ω : ℤ) : ℤ_[p]))
    unfold CubeSpec.conjugateAt
    split_ifs
    · exact h
    · exact continuous_star.measurable.comp h
  have hFn (x : ℤ_[p]) : ‖F x‖ ≤ 1 := by
    simp only [F, PadicSpec.localCubeIntegrand, norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro ω _
    unfold CubeSpec.conjugateAt
    split_ifs <;> simpa [conjugate] using hbn (x + (CubeSpec.position c.1 c.2 ω : ℤ))
  have hS : MeasurableSet S := by
    apply MeasurableSet.union
    · apply MeasurableSet.iUnion
      intro ω
      exact ((Compatible.Results.residue_continuous p (M + 1)).measurable.comp
        (measurable_id.add_const _)) (measurableSet_singleton _)
    · exact ((Compatible.Results.residue_continuous p ℓ).measurable.comp
        (measurable_id.add_const _)) (rootFiber R c).measurableSet
  have hvanish (x : ℤ_[p]) (hx : x ∉ S) : (∫ y, F (x + t * y) ∂Compatible.haar p) = 0 := by
    have hxB (ω : CubeVertex j) : x ∉ B ω :=
      fun h => hx (Or.inl (Set.mem_iUnion.mpr ⟨ω, h⟩))
    have hxZ : x ∉ Z := fun h => hx (Or.inr h)
    apply retained_cube_average_zero ξ hξ f τ atZero c x hℓ he hxB
    intro hpzero
    apply hxZ
    change Compatible.residue p ℓ (x + (c.1 : ℤ)) ∈ rootFiber R c
    rw [rootFiber, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change Fin.cases (Compatible.residue p ℓ (x + (c.1 : ℤ)))
      (fun i => (c.2 i : ZMod (p ^ ℓ))) ∈ (↑R : Set (Fin (j + 1) → ZMod (p ^ ℓ)))
    rw [hR]
    rw [residue_eval] at hpzero
    have hcoords :
        Fin.cases (Compatible.residue p ℓ (x + (c.1 : ℤ))) (fun i => (c.2 i : ZMod (p ^ ℓ))) =
          fun i => Compatible.residue p ℓ
            (Fin.cases (x + (c.1 : ℤ)) (fun i => (c.2 i : ℤ)) i) := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · simp
    rw [hcoords]
    exact hpzero
  calc
    _ ≤ (Compatible.haar p).real S := norm_integral_le_of_translated_support F hF hFn t S hS hvanish
    _ ≤ (Compatible.haar p).real (⋃ ω, B ω) + (Compatible.haar p).real Z :=
      measureReal_union_le _ _
    _ ≤ _ := by
      apply add_le_add
      · refine (measureReal_iUnion_fintype_le B).trans_eq ?_
        simp_rw [show ∀ ω, (Compatible.haar p).real (B ω) = ((p : ℝ) ^ (M + 1))⁻¹ from
          fun ω => translated_cylinder _ (CubeSpec.position c.1 c.2 ω : ℤ) 0]
        simp [div_eq_mul_inv]
      · exact (rootFiber_mass ℓ R c).le


private theorem sum_rootFiber_card {j m : ℕ} [NeZero m] (N : ℕ)
    (R : Finset (Fin (j + 1) → ZMod m)) :
    (∑ c ∈ CubeDataSpec.cubes j N, (rootFiber R c).card) = (residuePairs N R).card := by
  classical
  let S := residuePairs N R
  have hm : (↑S : Set (CubeDataSpec.CubeTuple j × ZMod m)).MapsTo Prod.fst
      (CubeDataSpec.cubes j N) := by
    intro cz hc
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro c hc
  symm
  refine Finset.card_nbij' Prod.snd (fun z => (c, z)) ?_ ?_ ?_ ?_
  · intro cz hcz
    have he := (Finset.mem_filter.mp hcz).2
    have hr := (Finset.mem_filter.mp (Finset.mem_filter.mp hcz).1).2
    change cz.2 ∈ rootFiber R c
    change Fin.cases cz.2 (fun i => (cz.1.2 i : ZMod m)) ∈ R at hr
    rw [rootFiber, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa only [he] using hr⟩
  · intro z hz
    have hr := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, Finset.mem_univ _⟩, hr⟩
  · intro cz hcz
    exact Prod.ext (Finset.mem_filter.mp hcz).2.symm rfl
  · intro z _
    rfl

private theorem residuePairs_proportion {j m N : ℕ} [NeZero m] (hm : 0 < m)
    (hN : 0 < N) (hmN : m ≤ N) (R : Finset (Fin (j + 1) → ZMod m)) :
    ((residuePairs N R).card : ℝ) / ((CubeDataSpec.cubes j N).card * (m : ℝ)) ≤
      (3 : ℝ) ^ j * (j + 1 : ℝ) ^ (j + 1) * (R.card / (m : ℝ) ^ (j + 1)) := by
  let A : ℝ := (CubeDataSpec.cubes j N).card
  have hA : (N : ℝ) ^ (j + 1) ≤ (j + 1 : ℝ) ^ (j + 1) * A := by
    dsimp [A]
    exact_mod_cast (CubeData.cube_count j N hN).1
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hA' : 0 < A := by
    have hpos := (pow_pos hN' (j + 1)).trans_le hA
    have hAn : 0 ≤ A := Nat.cast_nonneg _
    by_contra! hh
    have he := le_antisymm hh hAn
    simp [he] at hpos
  have hdiv : (↑(2 * N / m : ℕ) : ℝ) + 1 ≤ 3 * (N : ℝ) / m := by
    have h := Nat.div_mul_le_self (2 * N) m
    have hh : (↑(2 * N / m : ℕ) : ℝ) * m ≤ 2 * (N : ℝ) := by exact_mod_cast h
    have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
    apply (le_div_iff₀ hm').mpr
    rw [add_mul, one_mul]
    linarith only [hh, hmN']
  have hcount : ((residuePairs N R).card : ℝ) ≤
      (R.card : ℝ) * ((N : ℝ) * ((↑(2 * N / m : ℕ) : ℝ) + 1) ^ j) := by
    exact_mod_cast residuePairs_card hm R
  apply (div_le_iff₀ (mul_pos hA' hm')).mpr
  calc
    _ ≤ (R.card : ℝ) * ((N : ℝ) * (3 * (N : ℝ) / (m : ℝ)) ^ j) := by
      apply hcount.trans
      gcongr
    _ = (3 : ℝ) ^ j * (R.card / (m : ℝ) ^ (j + 1)) * ((N : ℝ) ^ (j + 1) * m) := by
      simp only [div_pow, mul_pow, pow_succ _ j]
      field_simp
    _ ≤ (3 : ℝ) ^ j * (R.card / (m : ℝ) ^ (j + 1)) *
        (((j + 1 : ℝ) ^ (j + 1) * A) * m) := by gcongr
    _ = _ := by dsimp [A]; ring

theorem fixed_prime_bound : FixedPrimeSpec.fixedPrimeBoundStatement := by
  classical
  intro j _
  let C : ℝ := (3 : ℝ) ^ j * (j + 1 : ℝ) ^ (j + 1)
  have hC : 1 ≤ C := by
    dsimp [C]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) j]))
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro p hp M ℓ N _ hℓ hN q hq ξ hξ he f hf τ atZero hz
  let m := p ^ ℓ
  have hm : 0 < m := pow_pos hp.out.pos _
  have : NeZero m := ⟨hm.ne'⟩
  let A := CubeDataSpec.cubes j N
  let b := PadicSpec.localFactor ξ f τ p atZero
  have hA : 0 < A.card := by
    have hh := (pow_pos hN (j + 1)).trans_le (CubeData.cube_count j N hN).1
    by_contra! h
    have hzero : A.card = 0 := by omega
    change 0 < (j + 1) ^ (j + 1) * A.card at hh
    simp [hzero] at hh
  have hAr : (0 : ℝ) < A.card := by exact_mod_cast hA
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  let P := Compatible.residueZeros p (j + 1) (derivativeNumerator j) ℓ
  let R := (Set.toFinite P).toFinset
  have hR : (↑R : Set (Fin (j + 1) → ZMod m)) = P := Set.Finite.coe_toFinset _
  have hcard : Nat.card P = R.card := by
    rw [← hR, Nat.card_eq_fintype_card]
    exact Fintype.card_coe R
  have hroot : (Compatible.rootProportion p (j + 1) (derivativeNumerator j) ℓ).toReal =
      (R.card : ℝ) / (m : ℝ) ^ (j + 1) := by
    change (((Nat.card P : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) ^ (ℓ * (j + 1))).toReal = _
    rw [hcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, pow_mul]
    simp [m]
  let tail : ℝ := (2 : ℝ) ^ j / (p : ℝ) ^ (M + 1)
  change meanLocalNorm (j := j) p N b ≤ tail + C * (_ + _)
  rw [hroot, ← show (m : ℝ) = (p : ℝ) ^ ℓ by simp [m]]
  by_cases hmN : m ≤ N
  · have hpoint (c : CubeDataSpec.CubeTuple j) : ‖PadicSpec.localCubeIntegral p b c‖ ≤
        tail + ((rootFiber R c).card : ℝ) / (m : ℝ) :=
      by simpa [m, b, tail] using local_cube_bound_by_root ξ hξ f hf τ atZero hz c hℓ he R hR
    change Finset.expect A (fun c => ‖PadicSpec.localCubeIntegral p b c‖) ≤ _
    calc
      _ ≤ Finset.expect A (fun c => tail + ((rootFiber R c).card : ℝ) / (m : ℝ)) := by
        simp only [Finset.expect_eq_sum_div_card]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hpoint c) hAr.le
      _ = tail + ((residuePairs N R).card : ℝ) / ((A.card : ℝ) * m) := by
        rw [Finset.expect_add_distrib, Finset.expect_const (Finset.card_pos.mp hA),
          Finset.expect_eq_sum_div_card, ← Finset.sum_div, ← Nat.cast_sum]
        change tail + _ = _
        dsimp only [A]
        rw [sum_rootFiber_card, div_div, mul_comm (m : ℝ)]
      _ ≤ _ := by
        have hpairs := residuePairs_proportion hm hN hmN R
        change _ ≤ C * _ at hpairs
        change _ ≤ tail + C * (_ + (m : ℝ) / N)
        rw [mul_add]
        have hn : 0 ≤ C * ((m : ℝ) / N) := by positivity
        linarith only [hpairs, hn]
  · have hb := Padic.local_factor_measurable ξ f τ p atZero
    have hn := Padic.local_factor_bound ξ f hf τ p atZero hz
    have hnorm (c : CubeDataSpec.CubeTuple j) : ‖PadicSpec.localCubeIntegral p b c‖ ≤ 1 :=
      (Padic.local_cube p b hb hn c).2
    have hmean : meanLocalNorm (j := j) p N b ≤ 1 := by
      change Finset.expect A (fun c => ‖PadicSpec.localCubeIntegral p b c‖) ≤ 1
      calc
        _ ≤ Finset.expect A (fun _ => (1 : ℝ)) := by
          simp only [Finset.expect_eq_sum_div_card]
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hnorm c) hAr.le
        _ = 1 := Finset.expect_const (Finset.card_pos.mp hA) _
    have hratio : 1 ≤ (m : ℝ) / N := by
      apply (le_div_iff₀ hNreal).mpr
      rw [one_mul]
      exact_mod_cast le_of_not_ge hmN
    calc
      _ ≤ 1 := hmean
      _ ≤ C * ((m : ℝ) / N) := one_le_mul_of_one_le_of_one_le hC hratio
      _ ≤ _ := by
        rw [mul_add]
        have ht : 0 ≤ tail := by dsimp [tail]; positivity
        have hR0 : 0 ≤ C * (R.card / (m : ℝ) ^ (j + 1)) := by positivity
        linarith only [ht, hR0]

theorem fixed_prime : FixedPrimeSpec.fixedPrimeStatement :=
  fixed_prime_of_bound fixed_prime_bound


end

end LocalUniformity.FixedPrime
