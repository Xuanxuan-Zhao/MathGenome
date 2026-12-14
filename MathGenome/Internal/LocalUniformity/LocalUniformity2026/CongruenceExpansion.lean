import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CongruenceExpansion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalSquare
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ginv
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.NumberTheory.Bertrand
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Induction

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gram
open scoped BigOperators ContDiff Topology ComplexConjugate ENNReal FourierTransform
open Set Filter MeasureTheory
open LocalUniformity.CongruenceExpansionSpec

namespace LocalUniformity.CongruenceExpansion

open private angular_eq_inv from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ginv

private abbrev PowRoots (G : Type*) [Monoid G] (m : ℕ) := {x : G // x ^ m = 1}

private def rootsCongr {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) (m : ℕ) :
    PowRoots G m ≃ PowRoots H m :=
  e.toEquiv.subtypeEquiv fun x => by
    change x ^ m = 1 ↔ (e x) ^ m = 1
    rw [← map_pow, ← map_one e, e.injective.eq_iff]

private theorem kernelSize_eq_units (m n : ℕ) [NeZero n] :
    kernelSize m n = Nat.card (PowRoots (ZMod n)ˣ m) := by
  unfold kernelSize
  exact Nat.card_congr (rootsCongr (MulChar.mulEquiv_units (ZMod n) ℂ).some m)

private theorem cyclic_root_bound (G : Type*) [Group G] [Finite G] [IsCyclic G]
    {m : ℕ} (hm : 0 < m) : Nat.card (PowRoots G m) ≤ m := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le hm

private theorem roots_bound_of_cyclic_subgroup {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) [IsCyclic H] {m : ℕ} (hm : 0 < m) :
    Nat.card (PowRoots G m) ≤ H.index * m := by
  let K := (powMonoidHom (α := G) m).ker
  change Nat.card K ≤ H.index * m
  rw [← H.relIndex_mul_card K]
  apply Nat.mul_le_mul
  · exact Nat.le_of_dvd (Nat.card_pos (α := G ⧸ H)) (H.relIndex_dvd_index_of_normal K)
  · refine (Nat.card_le_card_of_injective (β := PowRoots H m)
        (fun z : (H ⊓ K : Subgroup G) => ⟨⟨z.1, z.2.1⟩, Subtype.ext z.2.2⟩)
        (fun x y h => Subtype.ext (congrArg (fun z : PowRoots H m => z.1.1) h))).trans ?_
    exact cyclic_root_bound H hm

private theorem two_power_root_bound (k m : ℕ) (hm : 0 < m) :
    Nat.card (PowRoots (ZMod (2 ^ k))ˣ m) ≤ 2 * m := by
  have : NeZero (2 ^ k : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  by_cases hk : k ≤ 2
  · let := (ZMod.isCyclic_units_two_pow_iff k).mpr hk
    exact (cyclic_root_bound _ hm).trans (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  let g : (ZMod (2 ^ (j + 2)))ˣ :=
    ZMod.unitOfCoprime 5 ((show Nat.Coprime 5 2 by decide).pow_right _)
  let H := Subgroup.zpowers g
  have hc : Nat.card H = 2 ^ j := by
    rw [Nat.card_zpowers, ← orderOf_units]
    exact ZMod.orderOf_five j
  have hi := H.card_mul_index
  have ht : (2 ^ (j + 2)).totient = 2 ^ j * 2 := by
    rw [Nat.totient_prime_pow_succ Nat.prime_two (j + 1)]
    simp [pow_succ]
  rw [hc, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ht] at hi
  have hindex : H.index = 2 := Nat.eq_of_mul_eq_mul_left (by positivity) hi
  simpa [hindex] using (roots_bound_of_cyclic_subgroup H hm)

private theorem kernelSize_mul {n r : ℕ} (h : n.Coprime r) (hn : n ≠ 0) (hr : r ≠ 0)
    (m : ℕ) : kernelSize m (n * r) = kernelSize m n * kernelSize m r := by
  have : NeZero n := ⟨hn⟩
  have : NeZero r := ⟨hr⟩
  have : NeZero (n * r) := ⟨mul_ne_zero hn hr⟩
  simp only [kernelSize_eq_units, ← Nat.card_prod]
  let e := (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans
    .prodUnits
  refine (Nat.card_congr (rootsCongr e m)).trans (Nat.card_congr ?_)
  exact (Equiv.subtypeEquivRight (fun x => by exact Prod.ext_iff)).trans Equiv.subtypeProdEquivProd

theorem kernelBound_conditional : kernelBoundStatement := by
  intro m n hm hn
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [kernelSize_eq_units]
    by_cases hk : k = 0
    · subst k
      simp only [pow_zero, Nat.primeFactors_one, Finset.card_empty]
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype_le _).trans (by rw [ZMod.card_units_eq_totient, pow_zero, Nat.totient_one])
    rw [Nat.primeFactors_prime_pow hk hp, Finset.card_singleton, pow_one]
    by_cases hp2 : p = 2
    · subst p
      exact two_power_root_bound k m hm
    · let := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
      exact (cyclic_root_bound _ hm).trans (by omega)
  | coprime n r hn' hr' h ih₁ ih₂ =>
    have hn₀ : n ≠ 0 := by omega
    have hr₀ : r ≠ 0 := by omega
    rw [kernelSize_mul h hn₀ hr₀, Nat.primeFactors_mul hn₀ hr₀,
      Finset.card_union_of_disjoint h.disjoint_primeFactors, pow_add]
    exact Nat.mul_le_mul (ih₁ (by omega)) (ih₂ (by omega))

private theorem kernelSize_pos (m n : ℕ) [NeZero n] : 0 < kernelSize m n := by
  rw [kernelSize_eq_units]
  have : Nonempty (PowRoots (ZMod n)ˣ m) := ⟨⟨1, one_pow _⟩⟩
  exact Nat.card_pos

private theorem two_pow_mul_totient_ge (n : ℕ) :
    n ≤ 2 ^ n.primeFactors.card * n.totient := by
  classical
  let s := n.primeFactors
  have hs : 0 < ∏ p ∈ s, (p - 1) := Finset.prod_pos fun p hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hprod : (∏ p ∈ s, p) ≤ 2 ^ s.card * ∏ p ∈ s, (p - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h := Nat.mul_le_mul_left n.totient hprod
  rw [Nat.totient_mul_prod_primeFactors n] at h
  apply Nat.le_of_mul_le_mul_right _ hs
  simpa [s, mul_left_comm, mul_comm, mul_assoc] using h

private theorem primeFactors_pow_le (M n : ℕ) (hM : 1 ≤ M) (hn : 0 < n) :
    (M : ℝ) ^ n.primeFactors.card ≤ (M : ℝ) ^ (M ^ 2) * Real.sqrt n := by
  classical
  let s := n.primeFactors
  let r := s.filter (fun p => p < M ^ 2)
  have hr : r.card ≤ M ^ 2 := by
    rw [← Finset.card_range (M ^ 2)]
    exact Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have hMreal : (1 : ℝ) ≤ M := by exact_mod_cast hM
  calc
    (M : ℝ) ^ s.card = ∏ p ∈ s, (M : ℝ) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ s, (if p < M ^ 2 then (M : ℝ) else 1) * Real.sqrt (p : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      split_ifs with hpM
      · apply le_mul_of_one_le_right (by positivity)
        apply Real.one_le_sqrt.mpr
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      · rw [one_mul]
        have hMp : (M : ℝ) ^ 2 ≤ p := by exact_mod_cast (not_lt.mp hpM)
        have h := Real.sqrt_le_sqrt hMp
        rwa [Real.sqrt_sq (by positivity : 0 ≤ (M : ℝ))] at h
    _ = (M : ℝ) ^ r.card * Real.sqrt (∏ p ∈ s, (p : ℝ)) := by
      rw [Finset.prod_mul_distrib, Real.sqrt_prod s (fun _ _ => by positivity)]
      congr 1
      rw [← Finset.prod_filter, Finset.prod_const]
    _ ≤ (M : ℝ) ^ (M ^ 2) * Real.sqrt n := by
      apply mul_le_mul (pow_le_pow_right₀ hMreal hr) _ (Real.sqrt_nonneg _) (by positivity)
      apply Real.sqrt_le_sqrt
      have h := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
      rw [← Nat.cast_prod]
      exact_mod_cast h

theorem totientRatio_conditional : totientRatioStatement := by
  intro m hm
  let M : ℕ := 4 * m
  have hM : 1 ≤ M := by dsimp [M]; omega
  let C : ℝ := (M : ℝ) ^ (M ^ 2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C⁻¹, inv_pos.mpr hC, fun n hn => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hK : 0 < (kernelSize m n : ℝ) := by exact_mod_cast kernelSize_pos m n
  have hT : (n : ℝ) ≤ (2 : ℝ) ^ n.primeFactors.card * (n.totient : ℝ) := by
    exact_mod_cast two_pow_mul_totient_ge n
  have hKm : (kernelSize m n : ℝ) ≤ (2 * (m : ℝ)) ^ n.primeFactors.card := by
    exact_mod_cast kernelBound_conditional m n hm hn
  have hbound := primeFactors_pow_le M n hM hn
  change (M : ℝ) ^ n.primeFactors.card ≤ C * Real.sqrt n at hbound
  have hcombined : (2 : ℝ) ^ n.primeFactors.card * kernelSize m n ≤ C * Real.sqrt n := by
    apply le_trans (mul_le_mul_of_nonneg_left hKm (by positivity))
    rw [← mul_pow]
    have he : (M : ℝ) = 2 * (2 * (m : ℝ)) := by dsimp [M]; push_cast; ring
    rw [← he]
    exact hbound
  have htpos : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hpow : 0 < (2 : ℝ) ^ n.primeFactors.card := by positivity
  rw [← div_eq_inv_mul, le_div_iff₀ hK, div_mul_eq_mul_div, div_le_iff₀ hC]
  apply le_of_mul_le_mul_right _ hpow
  have h₁ := mul_le_mul_of_nonneg_left hcombined (Real.sqrt_nonneg (n : ℝ))
  have h₂ := mul_le_mul_of_nonneg_left hT hC.le
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  nlinarith only [h₁, h₂, congrArg (C * ·) hs]

private theorem cutoff_exists : ∃ Φ : ℝ → ℝ, GramSpec.Cutoff Φ := by
  let b : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, b.nonneg', ?_⟩
  · rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -(3 / 4 : ℝ) ≤ _ ∧ _ ≤ 3 / 4 at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    apply le_of_eq
    symm
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(1 / 2 : ℝ) ≤ _ ∧ _ ≤ 1 / 2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem primeBand_nonempty {T : ℝ} (hT : 2 ≤ T) (l r : Bool) :
    (GramSpec.primeBand T l r).Nonempty := by
  let u := ⌊T⌋₊
  have hu : 2 ≤ u := Nat.le_floor hT
  obtain ⟨p, hp, hup, hpu⟩ := Nat.bertrand (n := u) (by omega)
  have hne : p ≠ 2 * u := by
    intro he
    rw [he] at hp
    exact Nat.not_prime_mul (by decide) (by omega) hp
  have hbelow : T < (p : ℝ) := by
    have hT' := Nat.lt_floor_add_one T
    have hcast : (u : ℝ) + 1 ≤ p := by exact_mod_cast (show u + 1 ≤ p by omega)
    exact hT'.trans_le hcast
  have habove : (p : ℝ) < 2 * T := by
    have hu' := Nat.floor_le (show 0 ≤ T by linarith)
    have hp' : (p : ℝ) < 2 * u := by exact_mod_cast lt_of_le_of_ne hpu hne
    linarith
  refine ⟨p, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor habove.le⟩, hp⟩
  · cases l <;> cases r <;> simp [hbelow, habove, hbelow.le, habove.le]

private theorem eventually_two_le {Δ A₁ : ℝ} (hΔ : 0 < Δ) (hA : 100 ≤ A₁)
    {T : ℝ → ℝ} (hT : ∀ᶠ N in atTop, 0 < T N)
    (hk : Tendsto (fun N => GramSpec.kappa Δ N (T N) * Real.log N ^ (2 * A₁))
      atTop (𝓝 0)) :
    ∀ᶠ N in atTop, 2 ≤ T N := by
  have hr : 0 < WidthSpec.rho0 Δ := by
    unfold WidthSpec.rho0
    positivity
  let c : ℝ := (2 : ℝ) ^ (-WidthSpec.rho0 Δ)
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [hT, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hk.eventually_lt_const hc] with N hTN hlog hh
  by_contra! hlt
  have hpow : c ≤ T N ^ (-WidthSpec.rho0 Δ) :=
    Real.rpow_le_rpow_of_nonpos hTN hlt.le (by linarith)
  have hlogpow : 1 ≤ Real.log N ^ (2 * A₁) :=
    Real.one_le_rpow hlog (by linarith)
  have hk' : c ≤ GramSpec.kappa Δ N (T N) := by
    unfold GramSpec.kappa
    calc
      c ≤ Real.log N * T N ^ (-WidthSpec.rho0 Δ) :=
        hpow.trans (le_mul_of_one_le_left (by positivity) hlog)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  exact hh.not_ge (hk'.trans (le_mul_of_one_le_right (hc.le.trans hk') hlogpow))

private noncomputable def phase (t z : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I)

private theorem norm_phase (t z : ℝ) : ‖phase t z‖ = 1 := by
  rw [phase, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private theorem phase_add (t a b : ℝ) : phase t (a + b) = phase t a * phase t b := by
  rw [phase, phase, phase, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem conj_phase (t z : ℝ) : conj (phase t z) = phase t (-z) := by
  rw [phase, phase, ← Complex.exp_conj]
  simp

private theorem twist_eq_phase {p : ℕ} (hp : 0 < p) (t : ℝ) :
    GramSpec.twist p t = phase t (Real.log p) := by
  rw [GramSpec.twist, phase, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  congr 1
  ring

private noncomputable def positionalSum {k n : ℕ} (x : Fin k → ℝ)
    (a : Fin k → (ZMod n)ˣ) (χ : DirichletCharacter ℂ n) (t : ℝ) : ℂ :=
  ∑ i, χ (a i : ZMod n) * phase t (Real.log (x i))

private theorem norm_character_eq_one {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (a : (ZMod n)ˣ) : ‖χ (a : ZMod n)‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity a)

private theorem norm_character_le_one {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (a : ZMod n) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · simpa only [ha.unit_spec] using (norm_character_eq_one χ ha.unit).le
  · simp [χ.map_nonunit ha]

private theorem character_sum {n : ℕ} [NeZero n]
    [Fintype (DirichletCharacter ℂ n)] (a b : (ZMod n)ˣ) :
    (∑ χ : DirichletCharacter ℂ n, χ (a : ZMod n) * conj (χ (b : ZMod n))) =
      if a = b then (n.totient : ℂ) else 0 := by
  classical
  let e := MulChar.mulCharEquiv (ZMod n) ℂ
  have hw (χ : DirichletCharacter ℂ n) :
      χ (a : ZMod n) * conj (χ (b : ZMod n)) = e.symm (a * b⁻¹) χ := by
    rw [MulChar.mulCharEquiv_symm_apply_apply, Units.val_mul, map_mul]
    congr 1
    rw [show (conj (χ (b : ZMod n))) = star (χ (b : ZMod n)) from rfl,
      MulChar.star_apply']
    rw [MulChar.inv_apply_eq_inv', ← MulChar.coe_toUnitHom χ b,
      ← MulChar.coe_toUnitHom χ b⁻¹, map_inv, Units.val_inv_eq_inv_val]
  simp_rw [hw]
  split_ifs with hab
  · subst b
    simp only [mul_inv_cancel, map_one]
    rw [MulChar.sum_one_eq_card_units]
    norm_cast
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (toUnits (G := DirichletCharacter ℂ n)).toEquiv,
      Nat.card_congr (MulChar.mulEquiv_units (ZMod n) ℂ).some.toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  · apply MulChar.sum_eq_zero_of_ne_one
    rw [← map_one e.symm, e.symm.injective.ne_iff]
    exact fun h => hab (mul_inv_eq_one.mp h)

private theorem sum_pow_pullback {n : ℕ} [NeZero n] [Fintype (DirichletCharacter ℂ n)]
    (m : ℕ) (f : DirichletCharacter ℂ n → ℝ≥0∞) :
    (∑ χ, f (χ⁻¹ ^ m)) ≤ kernelSize m n * ∑ χ, f χ := by
  classical
  rw [← Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ n)) (fun χ => f (χ⁻¹ ^ m))]
  simp only [Equiv.inv_apply, inv_inv]
  let powMap := powMonoidHom (α := DirichletCharacter ℂ n) m
  change (∑ χ, f (powMap χ)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to' (g := powMap) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) f, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro χ _
  simp only [Finset.sum_const, nsmul_eq_mul]
  by_cases hχ : χ ∈ Set.range powMap
  · have hone : (1 : DirichletCharacter ℂ n) ∈ Set.range powMap := ⟨1, map_one powMap⟩
    rw [MonoidHom.card_fiber_eq_of_mem_range powMap hχ hone]
    have hcard : (Finset.univ.filter fun ψ => powMap ψ = 1).card = kernelSize m n := by
      rw [kernelSize, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [hcard]
  · have hfilter : (Finset.univ.filter fun ψ => powMap ψ = χ) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun ψ _ h => hχ ⟨ψ, h⟩
    simp [hfilter]

private theorem prime_mem_band {T : ℝ} {l r : Bool} {p : ℕ}
    (hp : p ∈ GramSpec.primeBand T l r) :
    p.Prime ∧ T ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * T := by
  have hg := Finset.mem_filter.mp hp
  refine ⟨(Finset.mem_filter.mp hg.1).2, ?_, ?_⟩
  · cases l
    · exact hg.2.1.le
    · exact hg.2.1
  · have htop := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg.1).1).2
    exact (show (p : ℝ) ≤ (⌊2 * T⌋₊ : ℝ) by exact_mod_cast htop).trans
      (Nat.floor_le (by
        have hpos : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg.1).1).1
        by_contra! hh
        simp [Nat.floor_of_nonpos hh.le] at htop
        omega))

private theorem bandSum_one_eq {n : ℕ} [NeZero n] (T : ℝ) (l r : Bool)
    (χ : DirichletCharacter ℂ n) (t : ℝ) :
    GramSpec.bandSum T l r (fun _ => 1) χ t =
      ∑ p ∈ GramSpec.primeBand T l r, χ p * phase t (Real.log p) := by
  unfold GramSpec.bandSum
  apply Finset.sum_congr rfl
  intro p hp
  rw [one_mul, twist_eq_phase (prime_mem_band hp).1.pos]

private theorem bandSum_norm_le {n : ℕ} [NeZero n] (T : ℝ) (l r : Bool)
    (χ : DirichletCharacter ℂ n) (t : ℝ) :
    ‖GramSpec.bandSum T l r (fun _ => 1) χ t‖ ≤ (GramSpec.primeBand T l r).card := by
  rw [bandSum_one_eq]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by
      rw [norm_mul, norm_phase, mul_one]
      exact norm_character_le_one _ _ :
      ∑ p ∈ GramSpec.primeBand T l r, ‖χ p * phase t (Real.log p)‖ ≤
        ∑ _p ∈ GramSpec.primeBand T l r, (1 : ℝ))

private theorem positionalSum_norm_le {n k : ℕ} [NeZero n]
    (x : Fin k → ℝ) (a : Fin k → (ZMod n)ˣ) (χ : DirichletCharacter ℂ n) (t : ℝ) :
    ‖positionalSum x a χ t‖ ≤ k := by
  unfold positionalSum
  simpa [norm_mul, norm_phase, norm_character_eq_one] using
    (norm_sum_le Finset.univ (fun i => χ (a i : ZMod n) * phase t (Real.log (x i))))

private theorem positionalSum_continuous {n k : ℕ}
    (x : Fin k → ℝ) (a : Fin k → (ZMod n)ˣ) (χ : DirichletCharacter ℂ n) :
    Continuous (positionalSum x a χ) := by
  unfold positionalSum phase
  fun_prop

private theorem bandSum_continuous {n : ℕ} [NeZero n] (T : ℝ) (l r : Bool)
    (χ : DirichletCharacter ℂ n) :
    Continuous (GramSpec.bandSum T l r (fun _ => 1) χ) := by
  have he : GramSpec.bandSum T l r (fun _ => 1) χ =
      fun t => ∑ p ∈ GramSpec.primeBand T l r, χ p * phase t (Real.log p) :=
    funext (bandSum_one_eq T l r χ)
  rw [he]
  unfold phase
  fun_prop

private theorem split_integral {N s k p : ℝ} (_hN : 0 ≤ N) (_hs : 0 ≤ s)
    (hk : 0 ≤ k) (_hp : 0 ≤ p) (Z Q : ℝ → ℂ) (hZ : Continuous Z) (hQ : Continuous Q)
    (hZ' : ∀ t, ‖Z t‖ ≤ k) (hQ' : ∀ t, ‖Q t‖ ≤ p) :
    let E := {t | |t| ≤ N ∧ p * s ≤ ‖Q t‖}
    (∫ t in Icc (-N) N, ‖Z t * Q t‖ ^ 2) ≤
      (p * s) ^ 2 * (∫ t in Icc (-N) N, ‖Z t‖ ^ 2) +
        (k * p) ^ 2 * (volume E).toReal := by
  dsimp only
  let I := Icc (-N) N
  let E := {t | |t| ≤ N ∧ p * s ≤ ‖Q t‖}
  let F := fun t => ‖Z t * Q t‖ ^ 2
  have hEI : E ⊆ I := fun t ht => abs_le.mp ht.1
  have hEm : MeasurableSet E :=
    (isClosed_le continuous_abs continuous_const).measurableSet.inter
      (isClosed_le continuous_const hQ.norm).measurableSet
  have hF : IntegrableOn F I :=
    ((hZ.mul hQ).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  change (∫ t in I, F t) ≤ (p * s) ^ 2 * (∫ t in I, ‖Z t‖ ^ 2) + _
  have he := eq_sub_iff_add_eq.mp (setIntegral_sdiff hEm hF hEI)
  rw [← he]
  apply add_le_add
  · have hzI : IntegrableOn (fun t => (p * s) ^ 2 * ‖Z t‖ ^ 2) I :=
      ((continuous_const.mul (hZ.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc)
    calc
      _ ≤ ∫ t in I \ E, (p * s) ^ 2 * ‖Z t‖ ^ 2 := by
        apply setIntegral_mono_on (hF.mono_set sdiff_subset) (hzI.mono_set sdiff_subset)
          (measurableSet_Icc.diff hEm)
        intro t ht
        have htq : ‖Q t‖ ≤ p * s :=
          le_of_lt (lt_of_not_ge (fun h => ht.2 ⟨abs_le.mpr ht.1, h⟩))
        dsimp only [F]
        rw [norm_mul, mul_pow, mul_comm ((p * s) ^ 2)]
        gcongr
      _ ≤ ∫ t in I, (p * s) ^ 2 * ‖Z t‖ ^ 2 :=
        setIntegral_mono_set hzI (Eventually.of_forall fun _ => by positivity)
          (Eventually.of_forall sdiff_subset)
      _ = _ := integral_const_mul _ _
  · have hvol : volume E ≠ (⊤ : ℝ≥0∞) := ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne
      (measure_mono hEI)
    calc
      _ ≤ ∫ _t in E, (k * p) ^ 2 := by
        apply setIntegral_mono_on (hF.mono_set hEI) (integrableOn_const hvol) hEm
        intro t _
        dsimp only [F]
        rw [norm_mul]
        gcongr <;> apply_rules [hZ', hQ']
      _ = _ := by simp [Measure.real, mul_comm, E]

private theorem log_gap {x y N L T C₀ : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hT : 0 < T)
    (hx : L * N * T ≤ x) (hy : L * N * T ≤ y) (hd : |x - y| ≤ C₀ * T) :
    |N * (Real.log x - Real.log y)| ≤ C₀ / L := by
  have hb : 0 < L * N * T := by positivity
  have hx' := hb.trans_le hx
  have hy' := hb.trans_le hy
  have h (u v : ℝ) (hv : L * N * T ≤ v) (hu' : 0 < u)
      (hd' : u - v ≤ C₀ * T) : N * (Real.log u - Real.log v) ≤ C₀ / L := by
    have hv' := hb.trans_le hv
    have hh := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    rw [Real.log_div hu'.ne' hv'.ne'] at hh
    have hmul := (le_div_iff₀ hv').mp (show Real.log u - Real.log v ≤ (u - v) / v by
      rwa [sub_div, div_self hv'.ne'])
    by_cases hz : 0 ≤ Real.log u - Real.log v
    · rw [le_div_iff₀ hL]
      have hle := (mul_le_mul_of_nonneg_left hv hz).trans (hmul.trans hd')
      apply le_of_mul_le_mul_right _ hT
      convert hle using 1
      ring
    · have hC : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hd) hT
      exact (mul_nonpos_of_nonneg_of_nonpos hN.le (le_of_not_ge hz)).trans (by positivity)
  rw [abs_le]
  refine ⟨?_, h x y hy hx' (abs_le.mp hd).2⟩
  linarith [h y x hx hy' (by linarith [(abs_le.mp hd).1])]

private theorem pointwise_character_weight {n k : ℕ} [NeZero n]
    [Fintype (DirichletCharacter ℂ n)] (m : ℕ) (hm : 0 < m) (a : Fin k → (ZMod n)ˣ)
    (i j : Fin k) (p q : ℕ) :
    (∑ χ : DirichletCharacter ℂ n,
      (χ (a i : ZMod n) * (χ⁻¹ ^ m : DirichletCharacter ℂ n) p) *
        conj (χ (a j : ZMod n) * (χ⁻¹ ^ m : DirichletCharacter ℂ n) q)) =
      if Nat.Coprime (p * q) n ∧
          (q : ZMod n) ^ m * (a i : ZMod n) = (p : ZMod n) ^ m * (a j : ZMod n)
        then (n.totient : ℂ) else 0 := by
  classical
  simp only [Nat.coprime_mul_iff_left]
  by_cases hp : Nat.Coprime p n
  · by_cases hq : Nat.Coprime q n
    · let u := ZMod.unitOfCoprime p hp
      let v := ZMod.unitOfCoprime q hq
      have hc (χ : DirichletCharacter ℂ n) (j : Fin k) (w : (ZMod n)ˣ) :
          χ (a j : ZMod n) * (χ⁻¹ ^ m : DirichletCharacter ℂ n) (w : ZMod n) =
            χ ((a j * (w ^ m)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
        rw [Units.val_mul, map_mul, MulChar.pow_apply' _ hm.ne', MulChar.inv_apply_eq_inv',
          ← MulChar.coe_toUnitHom χ w, ← MulChar.coe_toUnitHom χ (w ^ m)⁻¹,
          map_inv, map_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]
      have hu : (u : ZMod n) = p := ZMod.coe_unitOfCoprime _ _
      have hv : (v : ZMod n) = q := ZMod.coe_unitOfCoprime _ _
      simp_rw [← hu, ← hv, hc, character_sum]
      have he : a i * (u ^ m)⁻¹ = a j * (v ^ m)⁻¹ ↔
          (v : ZMod n) ^ m * (a i : ZMod n) = (u : ZMod n) ^ m * (a j : ZMod n) := by
        rw [mul_inv_eq_mul_inv_iff_mul_eq_mul, ← Units.val_inj]
        simp [mul_comm]
      exact if_congr (he.trans (and_iff_right ⟨hp, hq⟩).symm) rfl rfl
    · have hq' : ¬ IsUnit (q : ZMod n) := fun h => hq ((ZMod.isUnit_iff_coprime q n).mp h)
      simp [hq, MulChar.map_nonunit _ hq']
  · have hp' : ¬ IsUnit (p : ZMod n) := fun h => hp ((ZMod.isUnit_iff_coprime p n).mp h)
    simp [hp, MulChar.map_nonunit _ hp']

private theorem weighted_fourier_bound {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (c : ι → ℂ) (W : SchwartzMap ℝ ℝ) (hW : ∀ x, 0 ≤ W x)
    (hfreq : tsupport (GinvSpec.angularFourier fun t => (W t : ℂ)) ⊆ Icc (-1 : ℝ) 1)
    {N : ℝ} (hN : 0 < N) :
    ‖∑ i ∈ s, ∑ j ∈ s, (W (N * (z i - z j)) : ℂ) * (c i * conj (c j))‖ ≤
      ((∫ t : ℝ, W t) / (2 * Real.pi) / N) *
        ∫ t in Icc (-N) N, ‖∑ i ∈ s, c i * phase (-t) (z i)‖ ^ 2 := by
  let K := GinvSpec.angularFourier (fun t => (W t : ℂ))
  let Wc := W.postcompCLM Complex.ofRealCLM
  have hWc (t : ℝ) : Wc t = (W t : ℂ) := by simp [Wc, SchwartzMap.postcompCLM_apply]
  have hK (w : ℝ) : ‖K w‖ ≤ ∫ t : ℝ, W t := by
    unfold K GinvSpec.angularFourier
    apply (norm_integral_le_integral_norm _).trans_eq
    change (∫ t : ℝ, ‖(W t : ℂ) * phase t w‖) = _
    congr 1
    funext t
    simp [norm_phase, Complex.norm_real, abs_of_nonneg (hW t)]
  have hzero (t : ℝ) (ht : t ∉ Icc (-N) N) : K (N⁻¹ * t) = 0 := by
    by_contra hc
    have hm := hfreq (subset_closure hc)
    apply ht
    change -(1 : ℝ) ≤ N⁻¹ * t ∧ N⁻¹ * t ≤ 1 at hm
    change -N ≤ t ∧ t ≤ N
    rw [← abs_le] at hm ⊢
    rwa [abs_mul, abs_of_pos (inv_pos.mpr hN), inv_mul_le_iff₀ hN, mul_one] at hm
  have hrepr (d : ℝ) : (W (N * d) : ℂ) =
      ((1 / (2 * Real.pi) / N : ℝ) : ℂ) *
        ∫ t in Icc (-N) N, K (N⁻¹ * t) * phase (-t) d := by
    have hi := (Ginv.schwartzInversion Wc (N * d)).2
    simp_rw [hWc] at hi
    change (W (N * d) : ℂ) = _ at hi
    rw [hi]
    have he (y : ℝ) :
        K y * Complex.exp (-(↑(N * d) : ℂ) * (y : ℂ) * Complex.I) =
          (fun t => K (N⁻¹ * t) * phase (-t) d) (N * y) := by
      dsimp only
      rw [show N⁻¹ * (N * y) = y by rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]]
      congr 1
      unfold phase
      push_cast
      congr 1
      ring
    change (1 / (2 * Real.pi) : ℝ) • (∫ w : ℝ, K w *
      Complex.exp (- (↑(N * d) : ℂ) * (w : ℂ) * Complex.I)) = _
    simp_rw [he]
    rw [Measure.integral_comp_mul_left (fun t => K (N⁻¹ * t) * phase (-t) d) N, abs_of_pos (inv_pos.mpr hN), smul_smul]
    have hsupport : (∫ t in Icc (-N) N, K (N⁻¹ * t) * phase (-t) d) =
        ∫ t : ℝ, K (N⁻¹ * t) * phase (-t) d :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by simp [hzero t ht])
    rw [← hsupport]
    simp [div_eq_mul_inv, Complex.real_smul]
  have hcont : Continuous K := by
    have he : K = fun w => (𝓕⁻ Wc : SchwartzMap ℝ ℂ) (w / (2 * Real.pi)) := by
      funext w
      rw [SchwartzMap.fourierInv_coe]
      change GinvSpec.angularFourier _ _ = _
      rw [← angular_eq_inv]
      congr 1
    rw [he]
    exact (𝓕⁻ Wc : SchwartzMap ℝ ℂ).continuous.comp (by fun_prop)
  have hInt (d : ℝ) : IntegrableOn (fun t => K (N⁻¹ * t) * phase (-t) d) (Icc (-N) N) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold phase
    fun_prop
  have hpInt (i j : ι) : IntegrableOn
      (fun t => K (N⁻¹ * t) * (c i * conj (c j) * phase (-t) (z i - z j)))
      (Icc (-N) N) := by
    have he : (fun t => K (N⁻¹ * t) * (c i * conj (c j) * phase (-t) (z i - z j))) =
        fun t => (K (N⁻¹ * t) * phase (-t) (z i - z j)) * (c i * conj (c j)) := by
      funext t
      ring
    rw [he]
    exact (hInt (z i - z j)).mul_const _
  have hsq (t : ℝ) : K (N⁻¹ * t) * (‖∑ i ∈ s, c i * phase (-t) (z i)‖ ^ 2 : ℝ) =
      ∑ i ∈ s, ∑ j ∈ s, K (N⁻¹ * t) *
        (c i * conj (c j) * phase (-t) (z i - z j)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, conj_phase, sub_eq_add_neg, phase_add]
    ring
  rw [show (∑ i ∈ s, ∑ j ∈ s, (W (N * (z i - z j)) : ℂ) * (c i * conj (c j))) =
      ((1 / (2 * Real.pi) / N : ℝ) : ℂ) *
        ∫ t in Icc (-N) N, K (N⁻¹ * t) * (‖∑ i ∈ s, c i * phase (-t) (z i)‖ ^ 2 : ℝ) by
    simp_rw [hsq, hrepr]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hpInt i j),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hpInt i j), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (fun t => K (N⁻¹ * t) * (c i * conj (c j) * phase (-t) (z i - z j))) =
      (fun t => (K (N⁻¹ * t) * phase (-t) (z i - z j)) * (c i * conj (c j))) by
        funext t; ring, integral_mul_const]
    ring]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [show ((∫ t : ℝ, W t) / (2 * Real.pi) / N) =
    (1 / (2 * Real.pi) / N) * (∫ t : ℝ, W t) by ring, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [show (∫ t : ℝ, W t) * (∫ t in Icc (-N) N, ‖∑ i ∈ s, c i * phase (-t) (z i)‖ ^ 2) =
    ∫ t in Icc (-N) N, (∫ u : ℝ, W u) * ‖∑ i ∈ s, c i * phase (-t) (z i)‖ ^ 2 by
      rw [integral_const_mul]]
  apply setIntegral_mono_on
  · apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold phase
    fun_prop
  · apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold phase
    fun_prop
  · exact measurableSet_Icc
  · intro t _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    gcongr
    exact hK _

private theorem spectral_record_bound (L C₀ : ℝ) (hL : 0 < L) (_hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ} [NeZero n] [Fintype (DirichletCharacter ℂ n)]
      (m : ℕ) (_hm : 0 < m) (x : Fin k → ℝ) (a : Fin k → (ZMod n)ˣ)
      (T N : ℝ) (l r : Bool), 0 < T → 0 < N →
      (∀ i, L * N ≤ x i) →
      (recordCount m n k x a T C₀ l r : ℝ) ≤
      C / (N * n.totient) * ∑ χ : DirichletCharacter ℂ n,
        ∫ t in Icc (-N) N,
          ‖positionalSum x a χ t * GramSpec.bandSum T l r (fun _ => 1) (χ⁻¹ ^ m) t‖ ^ 2 := by
  classical
  obtain ⟨W, hW, hWmajor, hWfreq⟩ := PositionalSquare.bandlimitedMajorant (-(C₀ / L)) (C₀ / L)
  let Cw := (∫ t : ℝ, W t) / (2 * Real.pi)
  have hCw : 0 ≤ Cw := div_nonneg (integral_nonneg hW) (by positivity)
  refine ⟨1 + Cw, by linarith, ?_⟩
  intro n k _ _ m hm x a T N l r hT hN hx
  have hnφ : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  let P := GramSpec.primeBand T l r
  let R := (Finset.univ : Finset (Fin k)).product P
  let z (u : Fin k × ℕ) := Real.log (x u.1) + Real.log (u.2 : ℝ)
  let c (χ : DirichletCharacter ℂ n) (u : Fin k × ℕ) :=
    χ (a u.1 : ZMod n) * (χ⁻¹ ^ m : DirichletCharacter ℂ n) u.2
  let H (χ : DirichletCharacter ℂ n) :=
    ∑ u ∈ R, ∑ v ∈ R, (W (N * (z u - z v)) : ℂ) * (c χ u * conj (c χ v))
  let admissible (i j : Fin k) (p q : ℕ) :=
    Nat.Coprime (p * q) n ∧
      (q : ZMod n) ^ m * (a i : ZMod n) = (p : ZMod n) ^ m * (a j : ZMod n)
  have hrec : (recordCount m n k x a T C₀ l r : ℝ) * n.totient ≤
      ∑ u ∈ R, ∑ v ∈ R,
        W (N * (z u - z v)) * (if admissible u.1 v.1 u.2 v.2 then (n.totient : ℝ) else 0) := by
    let G (i j : Fin k) (p q : ℕ) : ℝ :=
      if |(p : ℝ) * x i - (q : ℝ) * x j| ≤ C₀ * T ∧ admissible i j p q
        then n.totient else 0
    have he : (recordCount m n k x a T C₀ l r : ℝ) * n.totient =
        ∑ u ∈ R, ∑ v ∈ R, G u.1 v.1 u.2 v.2 := by
      unfold recordCount
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      simp only [Finset.product_eq_sprod, Finset.sum_product, R, G, admissible, P]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    rw [he]
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro v hv
    by_cases hh : admissible u.1 v.1 u.2 v.2
    · simp only [G, hh, and_true, ite_true]
      split_ifs with hd
      · have hpx := (prime_mem_band (Finset.mem_product.mp hu).2).2.1
        have hq := (prime_mem_band (Finset.mem_product.mp hv).2).2.1
        have hxp (i : Fin k) : 0 < x i := (mul_pos hL hN).trans_le (hx i)
        have h₁ : L * N * T ≤ (u.2 : ℝ) * x u.1 := by
          simpa [mul_comm] using mul_le_mul (hx u.1) hpx hT.le (hxp u.1).le
        have h₂ : L * N * T ≤ (v.2 : ℝ) * x v.1 := by
          simpa [mul_comm] using mul_le_mul (hx v.1) hq hT.le (hxp v.1).le
        have hgap := log_gap hN hL hT h₁ h₂ hd
        have harg : N * (z u - z v) ∈ Icc (-(C₀ / L)) (C₀ / L) := by
          dsimp [z]
          rw [← Real.log_mul (hxp u.1).ne' (hT.trans_le hpx).ne',
            ← Real.log_mul (hxp v.1).ne' (hT.trans_le hq).ne']
          simpa only [Set.mem_Icc, mul_comm (x u.1), mul_comm (x v.1)] using abs_le.mp hgap
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hWmajor _ harg) hnφ.le
      · exact mul_nonneg (hW _) hnφ.le
    · simp [G, hh]
  have hchar : (∑ χ, H χ).re =
      ∑ u ∈ R, ∑ v ∈ R,
        W (N * (z u - z v)) * (if admissible u.1 v.1 u.2 v.2 then (n.totient : ℝ) else 0) := by
    unfold H
    rw [Finset.sum_comm]
    apply (map_sum Complex.reCLM.toLinearMap.toAddMonoidHom _ _).trans
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply (map_sum Complex.reCLM.toLinearMap.toAddMonoidHom _ _).trans
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.mul_sum]
    rw [pointwise_character_weight m hm a]
    dsimp only [admissible]
    split_ifs <;> simp
  have hprod (χ : DirichletCharacter ℂ n) (t : ℝ) :
      (∑ u ∈ R, c χ u * phase t (z u)) =
        positionalSum x a χ t * GramSpec.bandSum T l r (fun _ => 1) (χ⁻¹ ^ m) t := by
    rw [bandSum_one_eq, positionalSum, Finset.sum_mul]
    simp only [R, Finset.product_eq_sprod, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp only [c, z, phase_add]
    ring
  have hinter (χ : DirichletCharacter ℂ n) :
      (∫ t in Icc (-N) N,
        ‖positionalSum x a χ (-t) * GramSpec.bandSum T l r (fun _ => 1) (χ⁻¹ ^ m) (-t)‖ ^ 2) =
      ∫ t in Icc (-N) N,
        ‖positionalSum x a χ t * GramSpec.bandSum T l r (fun _ => 1) (χ⁻¹ ^ m) t‖ ^ 2 := by
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (show -N ≤ N by linarith)]
    rw [intervalIntegral.integral_comp_neg (fun t =>
      ‖positionalSum x a χ t * GramSpec.bandSum T l r (fun _ => 1) (χ⁻¹ ^ m) t‖ ^ 2), neg_neg]
  have hb := calc
    (recordCount m n k x a T C₀ l r : ℝ) * n.totient ≤ (∑ χ, H χ).re := hrec.trans_eq hchar.symm
    _ ≤ ‖∑ χ, H χ‖ := Complex.re_le_norm _
    _ ≤ ∑ χ, ‖H χ‖ := norm_sum_le _ _
    _ ≤ ∑ χ : DirichletCharacter ℂ n, (Cw / N) *
        ∫ t in Icc (-N) N,
          ‖positionalSum x a χ t * GramSpec.bandSum T l r (fun _ => 1) (χ⁻¹ ^ m) t‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro χ _
      rw [← hinter χ]
      simpa only [hprod] using weighted_fourier_bound R z (c χ) W hW hWfreq hN
  rw [← Finset.mul_sum] at hb
  rw [show (1 + Cw) / (N * (n.totient : ℝ)) =
    ((1 + Cw) / N) / (n.totient : ℝ) by rw [div_div]]
  rw [div_mul_eq_mul_div, le_div_iff₀ hnφ]
  refine hb.trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact div_le_div_of_nonneg_right (by linarith) hN.le
  · exact Finset.sum_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)

private theorem card_characters (n : ℕ) [NeZero n] [Fintype (DirichletCharacter ℂ n)] :
    Fintype.card (DirichletCharacter ℂ n) = n.totient := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (MulChar.mulEquiv_units (ZMod n) ℂ).some.toEquiv,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private theorem positional_mean_bound (L U : ℝ) (hL : 0 < L) (hLU : L ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ} [NeZero n] (x : Fin k → ℝ) (a : Fin k → (ZMod n)ˣ)
      (N : ℝ), 1 ≤ N → (∀ i, L * N ≤ x i ∧ x i ≤ U * N) →
      (∀ i j, i ≠ j → 1 ≤ |x i - x j|) →
      ∀ χ : DirichletCharacter ℂ n,
      (∫ t in Icc (-N) N, ‖positionalSum x a χ t‖ ^ 2) ≤ C * N * k := by
  classical
  obtain ⟨C, hC, h⟩ := PositionalSquare.positionalMeanSquare L U hL hLU
  refine ⟨2 * C, by positivity, ?_⟩
  intro n k _ x a N hN hx hsep χ
  have hloc (y : ℝ) :
      (Finset.univ.filter (fun i : Fin k => x i ∈ Ico y (y + 1))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hne
    have hxi := (Finset.mem_filter.mp hi).2
    have hxj := (Finset.mem_filter.mp hj).2
    exact (not_lt_of_ge (hsep i j hne))
      (abs_lt.mpr ⟨by linarith [hxi.1, hxj.2], by linarith [hxi.2, hxj.1]⟩)
  have hh := h Finset.univ x (fun i => χ (a i : ZMod n)) N 1 0 N
    (by linarith) hN (fun i _ => hx i) hloc
  simp only [zero_sub, zero_add, Nat.cast_one, mul_one, norm_character_eq_one, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  rw [show 2 * C * N * (k : ℝ) = C * (N + N) * k by ring]
  exact hh

private theorem aggregate_integral {n k : ℕ} [NeZero n] [Fintype (DirichletCharacter ℂ n)]
    (m : ℕ) (T N S Cmean Cgram : ℝ) (l r : Bool)
    (x : Fin k → ℝ) (a : Fin k → (ZMod n)ˣ)
    (hN : 0 ≤ N) (hS : 0 < S) (hCgram : 0 < Cgram)
    (hmean : ∀ χ, (∫ t in Icc (-N) N, ‖positionalSum x a χ t‖ ^ 2) ≤ Cmean * N * k)
    (hgram : (∑ χ : DirichletCharacter ℂ n,
        volume (GramSpec.largeValueSet T N S 100 l r (fun _ => 1) χ)) ≤
        ENNReal.ofReal (Cgram * S ^ (200 : ℕ))) :
    let p : ℝ := (GramSpec.primeBand T l r).card
    (∑ χ : DirichletCharacter ℂ n, ∫ t in Icc (-N) N,
        ‖positionalSum x a χ t * GramSpec.bandSum T l r (fun _ => 1) (χ⁻¹ ^ m) t‖ ^ 2) ≤
      (n.totient : ℝ) * (p / S ^ (100 : ℕ)) ^ 2 * (Cmean * N * k) +
        ((k : ℝ) * p) ^ 2 * ((kernelSize m n : ℝ) * (Cgram * S ^ (200 : ℕ))) := by
  classical
  dsimp only
  let p : ℝ := (GramSpec.primeBand T l r).card
  let E := fun χ : DirichletCharacter ℂ n =>
    volume (GramSpec.largeValueSet T N S 100 l r (fun _ => 1) χ)
  have hfin (χ : DirichletCharacter ℂ n) : E χ ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne
      (measure_mono fun _ ht => abs_le.mp ht.1)
  have hstep : (kernelSize m n : ℝ≥0∞) * ∑ χ, E χ ≤
      (kernelSize m n : ℝ≥0∞) * ENNReal.ofReal (Cgram * S ^ (200 : ℕ)) := by
    gcongr
  have hsum := (sum_pow_pullback m E).trans hstep
  have hh : (∑ χ : DirichletCharacter ℂ n, (E (χ⁻¹ ^ m)).toReal) ≤
      (kernelSize m n : ℝ) * (Cgram * S ^ (200 : ℕ)) := by
    rw [← ENNReal.toReal_sum (fun χ _ => hfin (χ⁻¹ ^ m))]
    have hprod : (kernelSize m n : ℝ≥0∞) * ENNReal.ofReal (Cgram * S ^ (200 : ℕ)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    have hnonneg : 0 ≤ Cgram * S ^ (200 : ℕ) := by positivity
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hnonneg] using
      ENNReal.toReal_mono hprod hsum
  have habs : S ^ (-(100 : ℝ)) = (S ^ (100 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hS.le]
    norm_num
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ n, ((p / S ^ (100 : ℕ)) ^ 2 * (Cmean * N * k) +
          ((k : ℝ) * p) ^ 2 * (E (χ⁻¹ ^ m)).toReal) := by
      apply Finset.sum_le_sum
      intro χ _
      have h := split_integral hN (show 0 ≤ S ^ (-(100 : ℝ)) by positivity)
        (Nat.cast_nonneg k) (show 0 ≤ p by positivity) _ _
        (positionalSum_continuous x a χ) (bandSum_continuous T l r (χ⁻¹ ^ m))
        (positionalSum_norm_le x a χ) (bandSum_norm_le T l r (χ⁻¹ ^ m))
      dsimp only at h
      change _ ≤ (p * S ^ (-(100 : ℝ))) ^ 2 *
        (∫ t in Icc (-N) N, ‖positionalSum x a χ t‖ ^ 2) +
          ((k : ℝ) * p) ^ 2 * (E (χ⁻¹ ^ m)).toReal at h
      rw [habs, ← div_eq_mul_inv] at h
      exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hmean χ) (sq_nonneg _)) _)
    _ = (n.totient : ℝ) * (p / S ^ (100 : ℕ)) ^ 2 * (Cmean * N * k) +
        ((k : ℝ) * p) ^ 2 * (∑ χ : DirichletCharacter ℂ n, (E (χ⁻¹ ^ m)).toReal) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.card_univ,
        card_characters n, nsmul_eq_mul, ← mul_assoc]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hh (sq_nonneg _)) _

private theorem density_comparison
    {p k N φ K S D A B C c nsqrt R : ℝ}
    (hp : 0 < p) (hk : 0 < k) (hN : 0 < N) (hφ : 0 < φ) (hK : 0 < K) (hS : 0 < S)
    (hD : 0 < D) (hc : 0 < c)
    (hsmall : 2 * A * B * D ≤ S ^ (200 : ℕ))
    (hratio : c * nsqrt ≤ φ / K)
    (hlow : k * p ^ 2 / D ≤ R)
    (hupper : R ≤ A / (N * φ) *
      (φ * (p / S ^ (100 : ℕ)) ^ 2 * (B * N * k) +
        (k * p) ^ 2 * (K * (C * S ^ (200 : ℕ))))) :
    nsqrt * N / k ≤ (2 * A * C / c) * D * S ^ (200 : ℕ) := by
  let g : ℝ := S ^ (200 : ℕ)
  have hg : 0 < g := by positivity
  have hsq : (S ^ (100 : ℕ)) ^ 2 = g := by rw [← pow_mul]
  have hcombined := hlow.trans hupper
  rw [div_pow, hsq] at hcombined
  have hscaled : 1 ≤ A * B * D / g + A * C * D * g * (K * k / (N * φ)) := by
    have hfactor : 0 < k * p ^ 2 / D := by positivity
    apply le_of_mul_le_mul_left _ hfactor
    rw [mul_one]
    convert hcombined using 1
    field_simp
    ring
  have hfirst : A * B * D / g ≤ 1 / 2 := (div_le_iff₀ hg).mpr (by linarith)
  have hsecond : 1 / 2 ≤ A * C * D * g * (K * k / (N * φ)) := by linarith
  have he : c * (nsqrt * N / k) ≤ (N * φ) / (K * k) := by
    calc
      _ = (N / k) * (c * nsqrt) := by ring
      _ ≤ (N / k) * (φ / K) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  have hh : (N * φ) / (K * k) ≤ 2 * A * C * D * g := by
    apply (div_le_iff₀ (mul_pos hK hk)).mpr
    have hu := (le_div_iff₀ (mul_pos hN hφ)).mp (show 1 / 2 ≤
      A * C * D * g * (K * k) / (N * φ) by simpa [mul_div_assoc] using hsecond)
    linarith
  have hfinal := (le_div_iff₀ hc).mpr (by simpa [mul_comm c] using he.trans hh)
  exact hfinal.trans_eq (by dsimp [g]; ring)

/-- The expansion estimate uses the aggregate large-value bound at exponent 100. -/
theorem congruenceExpansion_conditional
    (largeValues : GramSpec.largeValueMeasureStatement) : congruenceExpansionStatement := by
  classical
  intro Δ hΔ hΔ' A₁ B L U C₀ hA₁ hB hL hLU hC₀ m hm
  let B' := max B 1
  obtain ⟨Φ, hΦ⟩ := cutoff_exists
  obtain ⟨Cgram, hCgram, hgram⟩ := largeValues Δ hΔ hΔ' Φ hΦ A₁ 100 B'
    hA₁ (by norm_num) hA₁ (le_trans zero_le_one (le_max_right _ _))
  obtain ⟨Cgeom, hCgeom, hgeom⟩ := spectral_record_bound L C₀ hL hC₀
  obtain ⟨Cmean, hCmean, hmean⟩ := positional_mean_bound L U hL hLU
  obtain ⟨c, hc, hratio⟩ := totientRatio_conditional m hm
  refine ⟨2 * Cgeom * Cgram / c, by positivity, ?_⟩
  intro T D n k x a hdata hD hkappa
  have hT2 := eventually_two_le hΔ hA₁ (hdata.mono fun _ hh => hh.1) hkappa
  have hparam : ∀ᶠ N : ℝ in atTop, 2 ≤ T N ∧ 0 ≤ N ∧ 0 < n N ∧
      (n N : ℝ) ≤ N ^ B' ∧ N ≤ N ^ B' := by
    filter_upwards [hdata, hT2, eventually_ge_atTop (1 : ℝ)] with N hd hT hN
    refine ⟨hT, by linarith, hd.2.2.1, hd.2.2.2.1.trans ?_, ?_⟩
    · exact Real.rpow_le_rpow_of_exponent_le hN (le_max_left _ _)
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN (le_max_right B (1 : ℝ))
  have he := hgram T id n (by simpa only [id_eq] using hparam) hkappa
  have hD' : ∀ᶠ N : ℝ in atTop, D N ≤ Real.log N := by
    simpa only [Real.rpow_one] using hD 1 zero_lt_one
  filter_upwards [hdata, hT2, he, hD', eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * Cgeom * Cmean))] with
    N hd hT heN hdlog hN hlog
  rcases hd with ⟨hTp, hdN, hn, _, hk, hx, hxsep⟩
  have : NeZero (n N) := ⟨hn.ne'⟩
  let := Fintype.ofFinite (DirichletCharacter ℂ (n N))
  have hlog1 : 1 ≤ Real.log N := (le_max_left _ _).trans hlog
  have hlogp : 0 < Real.log N := zero_lt_one.trans_le hlog1
  have hsmall : 2 * Cgeom * Cmean * D N ≤ Real.log N ^ (200 : ℕ) := by
    calc
      _ ≤ 2 * Cgeom * Cmean * Real.log N := mul_le_mul_of_nonneg_left hdlog (by positivity)
      _ ≤ Real.log N ^ (2 : ℕ) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlog) hlogp.le
      _ ≤ _ := pow_le_pow_right₀ hlog1 (by decide)
  intro l r hlow
  let p : ℝ := (GramSpec.primeBand (T N) l r).card
  have hp : 0 < p := by
    dsimp [p]
    exact_mod_cast Finset.card_pos.mpr (primeBand_nonempty hT l r)
  have hlarge : (∑ χ : DirichletCharacter ℂ (n N),
      volume (GramSpec.largeValueSet (T N) N (Real.log N) 100 l r (fun _ => 1) χ)) ≤
      ENNReal.ofReal (Cgram * Real.log N ^ (200 : ℕ)) := by
    have hh := heN l r (fun _ => 1) (fun _ _ => by simp)
    rw [tsum_fintype] at hh
    norm_num at hh
    exact hh
  have hupper := (hgeom m hm (x N) (a N) (T N) N l r hTp (by linarith)
    (fun i => (hx i).1)).trans
    (mul_le_mul_of_nonneg_left
      (aggregate_integral m (T N) N (Real.log N) Cmean Cgram l r (x N) (a N)
        (by linarith) hlogp hCgram (hmean (x N) (a N) N hN hx hxsep) hlarge)
      (by positivity))
  exact density_comparison hp (by exact_mod_cast hk) (by linarith)
    (by exact_mod_cast Nat.totient_pos.mpr hn) (by exact_mod_cast kernelSize_pos m (n N))
    hlogp (by linarith) hc hsmall (hratio (n N) hn) hlow hupper

end LocalUniformity.CongruenceExpansion

theorem _root_.«LocalUniformity».«CongruenceExpansion».«congruenceExpansion» : _root_.«LocalUniformity».«CongruenceExpansionSpec».«congruenceExpansionStatement» :=
  @_root_.«LocalUniformity».«CongruenceExpansion».«congruenceExpansion_conditional» (@_root_.«LocalUniformity».«Gram».«largeValueMeasure»)
theorem _root_.«LocalUniformity».«CongruenceExpansion».«kernelBound» : _root_.«LocalUniformity».«CongruenceExpansionSpec».«kernelBoundStatement» :=
  @_root_.«LocalUniformity».«CongruenceExpansion».«kernelBound_conditional»
theorem _root_.«LocalUniformity».«CongruenceExpansion».«totientRatio» : _root_.«LocalUniformity».«CongruenceExpansionSpec».«totientRatioStatement» :=
  @_root_.«LocalUniformity».«CongruenceExpansion».«totientRatio_conditional»
