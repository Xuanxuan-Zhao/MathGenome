import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridMerge
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolynomialCRT
import Mathlib.Data.Fintype.Pigeonhole
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.GridMerge

open GridMergeSpec NewtonGridSpec

universe u v
noncomputable section

open private idealProjection quotient_cutoff lawGroup quotientHom law_of_lie_eq_zero
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
open private scalarPolynomial scalarPolynomial_eval scalarPolynomial_degree
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.NewtonGrids

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ}

/-- Compare the errors in each lower central quotient. Once the lattice
difference vanishes in one quotient, it is central in the next. -/
private theorem errors_eq_at_sample (X : FilteredNilmanifold N k)
    (Λ : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra) {H : ℝ}
    (hmodel : GridDSpec.ControlledModel X Λ b H)
    {a₁ a₂ g γ₁ γ₂ : N.G} (h₁ : γ₁ ∈ Λ) (h₂ : γ₂ ∈ Λ)
    (heq : a₁ * g * γ₁ = a₂ * g * γ₂)
    (hclose : ∀ i, |b.repr (N.log a₁ - N.log a₂) i| < (1 : ℝ) / ((d + 1) * H ^ 2)) :
    a₁ = a₂ := by
  let δ := γ₂ * γ₁⁻¹
  have hδ : δ ∈ Λ := Λ.mul_mem h₂ (Λ.inv_mem h₁)
  have ha : a₁ = a₂ * (g * δ * g⁻¹) := by
    calc
      a₁ = (a₁ * g * γ₁) * γ₁⁻¹ * g⁻¹ := by group
      _ = _ := by rw [heq]; dsimp [δ]; group
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ N.Algebra N.Algebra).mp
    (ExpDerivative.nilpotentAlgebra N)
  have hcut : N.lowerCentral (s + 1) = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have hz (j : ℕ) : N.log δ ∈ N.lowerCentral (j + 1) := by
    induction j with
    | zero =>
        simp [NilpotentLieGroup.lowerCentral]
    | succ j ih =>
        let I := N.lowerCentral (j + 2)
        let : Group (N.Algebra ⧸ I) := lawGroup BchPolynomial.group s (quotient_cutoff I hs)
        let q := quotientHom Bch.coordinateLaw BchPolynomial.naturality N I s hcut (fun _ _ => rfl)
        have hq (x : N.G) : q x = I.mkQ (N.log x) := rfl
        have central (x : N.G) : ⁅q x, q δ⁆ = 0 := by
          rw [hq, hq]
          change ⁅idealProjection I (N.log x), idealProjection I (N.log δ)⁆ = 0
          rw [← LieHom.map_lie]
          apply (Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr
          change ⁅N.log x, N.log δ⁆ ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra (j + 1)
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (by
            simpa [NilpotentLieGroup.lowerCentral] using ih)
        have commute : Commute (q g) (q δ) := by
          change BchPolynomialSpec.lawValue s (q g) (q δ) =
            BchPolynomialSpec.lawValue s (q δ) (q g)
          rw [law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality
            (quotient_cutoff I hs) (central g),
            law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality
              (quotient_cutoff I hs) (show ⁅q δ, q g⁆ = 0 by
                rw [← lie_skew, central g, neg_zero]), add_comm]
        have hqa : q a₁ = q a₂ + q δ := by
          calc
            q a₁ = q a₂ * q δ := by
              conv_lhs => rw [ha]
              simp only [map_mul, map_inv, commute.eq]
              group
            _ = _ := law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality
              (quotient_cutoff I hs) (central a₂)
        have hdifference : q δ = I.mkQ (N.log a₁ - N.log a₂) := by
          rw [map_sub, ← hq, ← hq, hqa, add_sub_cancel_left]
        obtain ⟨e, c, _, _, hprojection, _, _, _, hgrids⟩ := hmodel.2.2.2.2.2.2.2.2 (j + 2)
        obtain ⟨outer, inner, houter, _, houterH, _, _, hgrid⟩ := hgrids
        have hgridδ := hgrid _ ⟨δ, hδ, rfl⟩
        have hzero : q δ = 0 := by
          apply c.repr.injective
          ext l
          have hterm (i : Fin d) : |c.repr (I.mkQ (b i)) l| ≤ H := by
            obtain ⟨r, hr, hrH⟩ := hprojection i l
            rw [← hr, Rat.cast_def, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r.den)]
            have hden : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
            have hnum : |(r.num : ℝ)| ≤ H := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]
              exact (Nat.cast_le.mpr (le_max_left _ _)).trans hrH
            exact (div_le_self (abs_nonneg _) hden).trans hnum
          let W := N.log a₁ - N.log a₂
          have hsum : c.repr (q δ) l =
              ∑ i : Fin d, b.repr W i * c.repr (I.mkQ (b i)) l := by
            rw [hdifference]
            change c.repr (I.mkQ W) l = _
            conv_lhs => rw [← b.sum_repr W]
            simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
          have hH : 2 ≤ H := hmodel.1
          have hradius : 0 < (1 : ℝ) / ((d + 1) * H ^ 2) := by positivity
          have habs : |c.repr (q δ) l| ≤ (d : ℝ) * (1 / ((d + 1) * H ^ 2) * H) := by
            rw [hsum]
            apply (Finset.abs_sum_le_sum_abs _ _).trans
            calc
              _ ≤ ∑ _i : Fin d, 1 / ((d + 1) * H ^ 2) * H := by
                apply Finset.sum_le_sum
                intro i _
                rw [abs_mul]
                exact mul_le_mul (hclose i).le (hterm i) (abs_nonneg _) hradius.le
              _ = _ := by simp [nsmul_eq_mul]
          obtain ⟨z, hz⟩ := hgridδ l
          change (outer : ℝ) * c.repr (q δ) l = (z : ℝ) at hz
          have hzlt : |(z : ℝ)| < 1 := by
            rw [← hz, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ outer)]
            calc
              _ ≤ H * ((d : ℝ) * (1 / ((d + 1) * H ^ 2) * H)) :=
                mul_le_mul houterH habs (abs_nonneg _) (by positivity)
              _ = (d : ℝ) / ((d : ℝ) + 1) := by field_simp
              _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          have hzi : |z| < 1 := by exact_mod_cast hzlt
          have hz0 : z = 0 := by
            rw [abs_lt] at hzi
            omega
          rw [hz0, Int.cast_zero] at hz
          simpa using (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast houter.ne')
        exact (Submodule.Quotient.mk_eq_zero I.toSubmodule).mp hzero
  have hδlog : N.log δ = 0 := by simpa [hcut] using hz s
  have hδone : δ = 1 := by
    rw [← (Bch.diffeomorphism N).2.1 δ, hδlog, (ExpDerivative.exponential N).1.1]
  simpa [hδone] using ha


private theorem coefficient_pigeonhole {S : Finset ℕ} {B D : ℝ}
    (hD : 0 < D)
    (a : ℕ → Fin (k + 1) → Fin d → ℝ)
    (ha : ∀ s ∈ S, ∀ j i, |a s j i| ≤ B)
    (hcount : (⌊2 * B * D⌋₊ + 1) ^ ((k + 1) * d) < S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ j i, |a p j i - a q j i| < 1 / D := by
  classical
  let M := ⌊2 * B * D⌋₊ + 1
  let shifted (s : ℕ) (j : Fin (k + 1)) (i : Fin d) := (a s j i + B) * D
  have hnon (s : S) (j i) : 0 ≤ shifted s j i :=
    mul_nonneg (by linarith [(abs_le.mp (ha s s.property j i)).1]) hD.le
  let code (s : S) (j : Fin (k + 1)) (i : Fin d) : Fin M :=
    ⟨⌊shifted s j i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (ha s s.property j i)).2]) hD.le))⟩
  have hcard : Fintype.card (Fin (k + 1) → Fin d → Fin M) < Fintype.card S := by
    simpa [Fintype.card_fun, ← pow_mul, Nat.mul_comm d (k + 1), M] using hcount
  obtain ⟨p, q, hpq, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcard
  refine ⟨p, p.property, q, q.property, fun h => hpq (Subtype.ext h), fun j i => ?_⟩
  have hfloor : ⌊shifted p j i⌋₊ = ⌊shifted q j i⌋₊ :=
    congrArg Fin.val (congrFun (congrFun hc j) i)
  have hp₀ := Nat.floor_le (hnon p j i)
  have hq₀ := Nat.floor_le (hnon q j i)
  have hp₁ := Nat.lt_floor_add_one (shifted p j i)
  have hq₁ := Nat.lt_floor_add_one (shifted q j i)
  rw [hfloor] at hp₀ hp₁
  rw [abs_lt]
  constructor
  · rw [← neg_div, div_lt_iff₀ hD]
    dsimp [shifted] at hp₀ hq₁
    nlinarith only [hp₀, hq₁]
  · rw [lt_div_iff₀ hD]
    dsimp [shifted] at hp₁ hq₀
    nlinarith only [hp₁, hq₀]

private theorem evaluation_close (b : Module.Basis (Fin d) ℝ N.Algebra)
    (a e : Fin (k + 1) → N.Algebra) {D t : ℝ}
    (ht : |t| ≤ 1) (h : ∀ j i, |b.repr (a j) i - b.repr (e j) i| < 1 / D)
    (i : Fin d) :
    |b.repr ((∑ j : Fin (k + 1), t ^ (j : ℕ) • a j) -
      ∑ j : Fin (k + 1), t ^ (j : ℕ) • e j) i| ≤ ((k : ℝ) + 1) / D := by
  simp only [map_sub, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.sub_apply,
    Finsupp.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin (k + 1), 1 / D := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) ht) (h j i).le
        (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

private theorem interpolation (b : Module.Basis (Fin d) ℝ N.Algebra)
    (a e : Fin (k + 1) → N.Algebra) (f : Fin (k + 1) → ℝ) (hf : Function.Injective f)
    (heq : ∀ n, (∑ j : Fin (k + 1), (f n) ^ (j : ℕ) • a j) =
      ∑ j : Fin (k + 1), (f n) ^ (j : ℕ) • e j) (t : ℝ) :
    (∑ j : Fin (k + 1), t ^ (j : ℕ) • a j) =
      ∑ j : Fin (k + 1), t ^ (j : ℕ) • e j := by
  apply b.repr.injective
  ext i
  let A (j : ℕ) := if hj : j < k + 1 then b.repr (a ⟨j, hj⟩) i else 0
  let E (j : ℕ) := if hj : j < k + 1 then b.repr (e ⟨j, hj⟩) i else 0
  have hA (x : ℝ) : (scalarPolynomial k A).eval x =
      b.repr (∑ j : Fin (k + 1), x ^ (j : ℕ) • a j) i := by
    rw [scalarPolynomial_eval]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, evalCoefficients]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun j _ => by simp only [A, dite_eq_left j.isLt, Fin.eta])
  have hE (x : ℝ) : (scalarPolynomial k E).eval x =
      b.repr (∑ j : Fin (k + 1), x ^ (j : ℕ) • e j) i := by
    rw [scalarPolynomial_eval]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, evalCoefficients]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun j _ => by simp only [E, dite_eq_left j.isLt, Fin.eta])
  have hpoly : scalarPolynomial k A = scalarPolynomial k E := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hf
    · intro j
      rw [hA, hE, heq]
    · simpa using Nat.lt_succ_of_le (max_le (scalarPolynomial_degree k A)
        (scalarPolynomial_degree k E))
  rw [← hA, ← hE, hpoly]

private theorem grid_samples {L x h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (hlong : ((k : ℝ) + 1) * L ≤ h) :
    ∃ (z : Fin (k + 1) → ℤ) (t : Fin (k + 1) → ℝ),
      Function.Injective t ∧ (∀ j, |t j| ≤ 1) ∧ (∀ j, x + h * t j = L * (z j : ℝ)) := by
  let m : ℤ := ⌈x / L⌉
  let z := fun j : Fin (k + 1) => m + (j.val : ℤ)
  let t := fun j : Fin (k + 1) => (L * (z j : ℝ) - x) / h
  have hleft : x ≤ L * (m : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hL).mp (Int.le_ceil (x / L))
  have hright : L * (m : ℝ) < x + L := by
    calc
      _ = (m : ℝ) * L := mul_comm _ _
      _ < (x / L + 1) * L := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one _) hL
      _ = _ := by field_simp
  have hz (j : Fin (k + 1)) : (z j : ℝ) = (m : ℝ) + (j.val : ℝ) := by simp [z]
  refine ⟨z, t, ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have he := (div_left_inj' hh.ne').mp hij
    rw [hz, hz] at he
    have he' := (mul_right_inj' hL.ne').mp (sub_left_inj.mp he)
    exact_mod_cast (add_left_cancel he' : (i.val : ℝ) = (j.val : ℝ))
  · intro j
    dsimp [t]
    rw [hz, abs_le, le_div_iff₀ hh, div_le_iff₀ hh, mul_add, one_mul]
    have hj : (j.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    constructor
    · linarith only [hleft, hh, mul_nonneg hL.le (Nat.cast_nonneg j.val)]
    · nlinarith only [hright, hlong, mul_le_mul_of_nonneg_left hj hL.le]
  · intro j
    dsimp [t]
    field_simp
    ring


theorem merge : mergeStatement.{u,v} := by
  classical
  intro k d
  let A : ℕ := 4 * (k + 1) * (d + 1) + 1
  let K : ℕ := (A + 3) * ((k + 1) * d + 1)
  refine ⟨(K : ℝ), by positivity, ?_⟩
  intro C hC N X Λ b H B T I S f g E γ hmodel hB hT hI _ _ hdata
  dsimp only
  intro hcases
  have change_variable (t : ℝ) : I.v + I.length * ((t - I.v) / I.length) = t := by
    field_simp
    ring
  have finish {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
      (hE : E p = E q) : ∃ s ∈ S, X.OnGrid 1 Λ (γ s) := by
    obtain ⟨hpprime, _, _, hpgrid, hip⟩ := hdata p hp
    obtain ⟨hqprime, _, _, hqgrid, hiq⟩ := hdata q hq
    have hγ : γ p = γ q := by
      funext t
      apply mul_left_cancel (a := E q t * g t)
      rw [← hiq, ← hE, hip]
    have hcop := (Nat.coprime_primes hpprime.1 hqprime.1).2 hpq
    have hgrid := (PolynomialCRT.gcdGrid X.toFilteredLieGroup Λ p q (γ p)
      hpprime.1.pos hqprime.1.pos).2 ⟨hpgrid, hγ.symm ▸ hqgrid⟩
    rw [hcop.gcd_eq_one, Nat.cast_one] at hgrid
    exact ⟨p, hp, hgrid⟩
  rcases hcases with ⟨hcard, hlong⟩ | ⟨rfl, hcard⟩
  · let R := H * max 1 B
    let D : ℝ := 2 * ((k : ℝ) + 1) * ((d : ℝ) + 1) * H ^ 2
    have hH := hmodel.1
    have hD : 0 < D := by dsimp [D]; positivity
    have hHR : H ≤ R := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    have hBR : B ≤ R := (le_max_right _ _).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
    have hR : 2 ≤ R := hH.trans hHR
    have hAr : (A : ℝ) = 4 * ((k : ℝ) + 1) * ((d : ℝ) + 1) + 1 := by
      norm_num [A]
    have hApow : (A : ℝ) ≤ R ^ A := by
      have hn : (A : ℝ) ≤ (2 : ℝ) ^ A := by exact_mod_cast A.lt_two_pow_self.le
      exact hn.trans (pow_le_pow_left₀ (by norm_num) hR _)
    have hpow : R ^ K ≤ R ^ C := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hC
    have hsize : (⌊2 * B * D⌋₊ + 1 : ℕ) ^ ((k + 1) * d) < S.card := by
      have hM : ((⌊2 * B * D⌋₊ + 1 : ℕ) : ℝ) ≤ R ^ (A + 3) := by
        have hBD : B * H ^ 2 ≤ R ^ 3 := by
          rw [show R ^ 3 = R * R ^ 2 by ring]
          exact mul_le_mul hBR (pow_le_pow_left₀ (by positivity) hHR 2) (by positivity) (by positivity)
        have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ (by linarith)
        calc
          _ ≤ 2 * B * D + 1 := by
            push_cast
            exact add_le_add (Nat.floor_le (show 0 ≤ 2 * B * D by positivity)) le_rfl
          _ ≤ (A : ℝ) * R ^ 3 := by
            rw [hAr]
            dsimp [D]
            nlinarith only [hR3, mul_le_mul_of_nonneg_left hBD
              (show 0 ≤ 4 * ((k : ℝ) + 1) * ((d : ℝ) + 1) by positivity)]
          _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_right hApow (by positivity)
      have hnatpow : (R ^ (A + 3)) ^ ((k + 1) * d) ≤ R ^ K := by
        rw [← pow_mul]
        apply pow_le_pow_right₀ (by linarith)
        exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hbound : (((⌊2 * B * D⌋₊ + 1 : ℕ) ^ ((k + 1) * d) : ℕ) : ℝ) ≤ R ^ K := by
        rw [Nat.cast_pow]
        exact (pow_le_pow_left₀ (by positivity) hM _).trans hnatpow
      exact_mod_cast (hbound.trans hpow).trans_lt hcard
    have hexists : ∀ s : ℕ, ∃ a : Fin (k + 1) → N.Algebra,
        s ∈ S → (∀ j i, |b.repr (a j) i| ≤ B) ∧
          ∀ t : ℝ, N.log (E s (I.v + I.length * t)) =
            ∑ j : Fin (k + 1), t ^ (j : ℕ) • a j := by
      intro s
      by_cases hs : s ∈ S
      · obtain ⟨a, ha, he⟩ := (hdata s hs).2.2.1
        exact ⟨a, fun _ => ⟨ha, he⟩⟩
      · exact ⟨0, fun h => (hs h).elim⟩
    choose a ha using hexists
    obtain ⟨p, hp, q, hq, hpq, hclose⟩ :=
      coefficient_pigeonhole hD (fun s j i => b.repr (a s j) i)
        (fun s hs => (ha s hs).1) hsize
    obtain ⟨hpprime, _, _, hpgrid, hip⟩ := hdata p hp
    obtain ⟨hqprime, _, _, hqgrid, hiq⟩ := hdata q hq
    let L : ℝ := (p : ℝ) * (q : ℝ)
    have hL : 0 < L := by
      dsimp [L]
      exact mul_pos (Nat.cast_pos.mpr hpprime.1.pos) (Nat.cast_pos.mpr hqprime.1.pos)
    have hLT : L ≤ 4 * T ^ 2 := by
      calc
        _ ≤ (2 * T) * (2 * T) := mul_le_mul hpprime.2.2.le hqprime.2.2.le
          (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    have hAK : A ≤ K := by
      dsimp [K]
      exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hlen : ((k : ℝ) + 1) * L ≤ I.length := by
      calc
        _ ≤ ((k : ℝ) + 1) * (4 * T ^ 2) :=
          mul_le_mul_of_nonneg_left hLT (by positivity)
        _ ≤ (A : ℝ) * T ^ 2 := by
          rw [hAr]
          nlinarith only [mul_nonneg (show 0 ≤ 4 * ((k : ℝ) + 1) * d by positivity)
            (sq_nonneg T), sq_nonneg T]
        _ ≤ R ^ C * T ^ 2 := mul_le_mul_of_nonneg_right
          (hApow.trans ((pow_le_pow_right₀ (by linarith) hAK).trans hpow)) (sq_nonneg T)
        _ ≤ _ := hlong
    obtain ⟨z, t, ht, htu, hzt⟩ := grid_samples (x := I.v) hL hI hlen
    have hsample (j : Fin (k + 1)) : E p (I.v + I.length * t j) = E q (I.v + I.length * t j) := by
      apply errors_eq_at_sample X Λ b hmodel (g := g (I.v + I.length * t j))
        (γ₁ := γ p (I.v + I.length * t j)) (γ₂ := γ q (I.v + I.length * t j))
      · rw [hzt]
        simpa [L, Int.cast_mul, ← mul_assoc] using hpgrid.2 ((q : ℤ) * z j)
      · rw [hzt]
        simpa [L, Int.cast_mul, ← mul_assoc, mul_comm (q : ℝ) (p : ℝ)] using
          hqgrid.2 ((p : ℤ) * z j)
      · exact (hip _).symm.trans (hiq _)
      · intro i
        rw [(ha p hp).2, (ha q hq).2]
        apply (evaluation_close b (a p) (a q) (htu j) hclose i).trans_lt
        have hden : 0 < ((d : ℝ) + 1) * H ^ 2 := by positivity
        have hratio : ((k : ℝ) + 1) / D = 1 / (2 * (((d : ℝ) + 1) * H ^ 2)) := by
          dsimp [D]
          field_simp
        rw [hratio]
        exact one_div_lt_one_div_of_lt hden (by linarith)
    apply finish hp hq hpq
    funext x
    apply (Bch.diffeomorphism N).2.1.injective
    rw [← change_variable x, (ha p hp).2, (ha q hq).2]
    apply interpolation b (a p) (a q) t ht
    intro j
    rw [← (ha p hp).2, ← (ha q hq).2, hsample]
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    apply finish hp hq hpq
    have hone (s : ℕ) (hs : s ∈ S) (t : ℝ) : E s t = 1 := by
      obtain ⟨a, ha, he⟩ := (hdata s hs).2.2.1
      have hzero (j : Fin (k + 1)) : a j = 0 := by
        apply b.repr.injective
        ext i
        simpa using abs_nonpos_iff.mp (ha j i)
      have hlog : N.log (E s t) = 0 := by
        rw [← change_variable t, he]
        simp [hzero]
      rw [← (Bch.diffeomorphism N).2.1 (E s t), hlog, (ExpDerivative.exponential N).1.1]
    funext t
    rw [hone p hp, hone q hq]

end
end LocalUniformity.GridMerge
