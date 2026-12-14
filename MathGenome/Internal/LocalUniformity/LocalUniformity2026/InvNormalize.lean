import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvNormalize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import Mathlib.Algebra.MvPolynomial.Funext

open scoped BigOperators
open LocalUniformity.InvPolySpec LocalUniformity.InvSizeSpec

namespace LocalUniformity.InvNormalize

open InvNormalizeSpec
open private idealProjection quotient_cutoff law_of_lie_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
open private law_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.BchPolynomial

universe u v

noncomputable section

private theorem q_mono {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} (h : C ≤ D) :
    Q A C ≤ Q A D := (InvSize.boundsMonotone A C D hA h).2

private theorem q_one_le {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : 1 ≤ Q A C :=
  Real.one_le_exp (pow_nonneg (by linarith) _)

private theorem q_mul_le {A : ℝ} (hA : 2 ≤ A) (C D : ℕ) :
    Q A C * Q A D ≤ Q A (max C D + 1) := by
  rw [Q, Q, Q, ← Real.exp_add, Real.exp_le_exp, power, power, power, pow_succ]
  have hC := (InvSize.boundsMonotone A C (max C D) hA (le_max_left ..)).1
  have hD := (InvSize.boundsMonotone A D (max C D) hA (le_max_right ..)).1
  unfold power at hC hD
  nlinarith [mul_nonneg (show 0 ≤ A - 2 by linarith)
    (pow_nonneg (show 0 ≤ A by linarith) (max C D))]

private theorem ceil_q_le {A : ℝ} (hA : 2 ≤ A) (E : ℕ) :
    (⌈Q A E⌉₊ : ℝ) ≤ Q A (E + 1) := by
  have h0 : (2 : ℝ) ≤ Q A 0 := by
    rw [Q, power, pow_zero, ← one_add_one_eq_two]
    exact Real.add_one_le_exp 1
  have hq := q_one_le hA E
  calc
    (⌈Q A E⌉₊ : ℝ) ≤ Q A E + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ Q A E * Q A 0 := by nlinarith
    _ ≤ Q A (E + 1) := by simpa using q_mul_le hA E 0

variable {N : NilpotentLieGroup.{u,v}} {k r d : ℕ} {M : FilteredNilmanifold N k}

private theorem constantAdapted (a : N.G) :
    IsAdapted M.toFilteredLieGroup (fun _ : Fin r → ℝ => a) := by
  classical
  refine ⟨⟨fun β => if β.val = 0 then N.log a else 0, ?_⟩, ?_⟩
  · intro β
    split
    · rename_i h
      change N.exp (N.log a) ∈ M.layer (totalDegree β.val)
      rw [(Bch.diffeomorphism N).2.1, h, show totalDegree (0 : Fin r → ℕ) = 0 by simp [totalDegree],
        M.layer_zero]
      exact Subgroup.mem_top a
    · change N.exp 0 ∈ M.layer _
      rw [(ExpDerivative.exponential N).1.1]
      exact Subgroup.one_mem _
  · funext x
    let z : MultiIndex r k := ⟨0, by simp [totalDegree]⟩
    change N.exp (∑ β : MultiIndex r k, monomial β.val x •
      (if β.val = 0 then N.log a else 0)) = a
    rw [Finset.sum_eq_single z]
    · simpa [z, monomial] using (Bch.diffeomorphism N).2.1 a
    · intro β _ hb
      rw [ite_eq_right (fun he => hb (Subtype.ext he)), smul_zero]
    · simp

private theorem exp_central {s : ℕ} (hs : N.lowerCentral (s + 1) = ⊥)
    (Z : N.Algebra) (hZ : ∀ X : N.Algebra, ⁅Z, X⁆ = 0) (a : N.G) :
    N.exp Z * a = a * N.exp Z := by
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  apply (Bch.diffeomorphism N).2.1.injective
  rw [Bch.coordinateLaw N s hs, Bch.coordinateLaw N s hs, (Bch.diffeomorphism N).1 Z]
  rw [law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality hs' (hZ _),
    law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality hs' (by rw [← lie_skew, hZ, neg_zero]),
    add_comm]

private theorem horizontal_log_mul {s : ℕ} (hs : N.lowerCentral (s + 1) = ⊥)
    (a b : N.G) :
    horizontalProjection N (N.log (a * b)) =
      horizontalProjection N (N.log a) + horizontalProjection N (N.log b) := by
  let I := N.lowerCentral 2
  let L := idealProjection I
  have hlie (x y : N.Algebra) : ⁅L x, L y⁆ = 0 := by
    rw [← LieHom.map_lie]
    apply (Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr
    change ⁅x, y⁆ ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra 1
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  change L (N.log (a * b)) = L (N.log a) + L (N.log b)
  rw [Bch.coordinateLaw N s hs,
    BchPolynomial.naturality s s hs' (quotient_cutoff I hs') L,
    law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality
      (quotient_cutoff I hs') (hlie _ _)]

private theorem eval_monomial_index (β : Fin r → ℕ) (a : ℝ) (x : Fin r → ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) a) =
      a * monomial β x := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  · rfl
  · simp

private theorem sum_monomial_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : MultiIndex r k → V)
    (h : ∀ x : Fin r → ℝ, ∑ β, monomial β.val x • a β = ∑ β, monomial β.val x • b β) :
    a = b := by
  classical
  let B := Module.Basis.ofVectorSpace ℝ V
  funext γ
  apply B.repr.injective
  ext j
  let L := B.coord j
  let I : MultiIndex r k → Fin r →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm β.val
  have hI : Function.Injective I := fun _ _ he =>
    Subtype.ext (Finsupp.equivFunOnFinite.symm.injective he)
  let p (c : MultiIndex r k → V) : MvPolynomial (Fin r) ℝ :=
    ∑ β, MvPolynomial.monomial (I β) (L (c β))
  have hev (c : MultiIndex r k → V) (x : Fin r → ℝ) :
      MvPolynomial.eval x (p c) = L (∑ β, monomial β.val x • c β) := by
    simp only [p, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro β _
    rw [eval_monomial_index, mul_comm]
  have he : p a = p b := MvPolynomial.funext (fun x => by rw [hev, hev, h])
  have hc (c : MultiIndex r k → V) : (p c).coeff (I γ) = L (c γ) := by
    simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hI.eq_iff]
    simp
  simpa only [hc, L, Module.Basis.coord_apply] using
    congrArg (fun p : MvPolynomial (Fin r) ℝ => p.coeff (I γ)) he

private theorem horizontal_coefficients_of_constant {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥)
    {p q : AdaptedPolynomial M.toFilteredLieGroup r} {a b : N.G}
    (hp : ∀ x, p.eval x = a * q.eval x * b) (β : MultiIndex r k)
    (hβ : 0 < totalDegree β.val) :
    horizontalProjection N (q.coefficient β) = horizontalProjection N (p.coefficient β) := by
  classical
  let π := horizontalProjection N
  let h := π (N.log a) + π (N.log b)
  let z : MultiIndex r k := ⟨0, by simp [totalDegree]⟩
  let c (β : MultiIndex r k) := π (q.coefficient β) + if β = z then h else 0
  have he := sum_monomial_injective (fun β => π (p.coefficient β)) c (fun x => by
    have hsumeq : ∑ β : MultiIndex r k,
        monomial β.val x • (if β = z then h else 0) = h := by
      rw [Finset.sum_eq_single z]
      · rw [ite_eq_left rfl]
        simp [z, monomial]
      · intro γ _ hg
        simp [hg]
      · simp
    have hh := congrArg (fun g => π (N.log g)) (hp x)
    simp only [AdaptedPolynomial.eval, π, horizontal_log_mul hs] at hh
    rw [(Bch.diffeomorphism N).1 (p.logPolynomial x),
      (Bch.diffeomorphism N).1 (q.logPolynomial x)] at hh
    simpa only [c, smul_add, Finset.sum_add_distrib, hsumeq, h,
      ← map_smul, ← map_sum, AdaptedPolynomial.logPolynomial, π,
      add_assoc, add_comm, add_left_comm] using hh)
  have hn : β ≠ z := by
    intro hb
    simp [hb, z, totalDegree] at hβ
  simpa [c, hn] using (congrFun he β).symm


private theorem q_to_budget (C b : ℕ) :
    ∃ D : ℕ, ∀ (A : ℝ) (d H : ℕ), 2 ≤ A → ControlledCount A C d →
      1 ≤ H → (H : ℝ) ≤ Q A C → (GridsSpec.budget d H b : ℝ) ≤ Q A D := by
  obtain ⟨D, hD⟩ := Grids.budget.2.2 b C C
  exact ⟨D, fun A d H hA hd hH hHA => hD A d H hA hH hd hHA⟩

theorem initialReduction : initialReductionStatement.{u,v} := by
  intro s k r C
  obtain ⟨b, hbox⟩ := Grids.fundamentalBox.{u,v} s k
  obtain ⟨t, htrans⟩ := ChainMetric.translationComparison.{u,v} s k
  obtain ⟨E, hE⟩ := q_to_budget C b
  obtain ⟨L, hL⟩ := q_to_budget (max C (E + 1)) t
  let D := max E (max C L + 1)
  refine ⟨D, ?_⟩
  intro N d M B A H hA hd hH hHA hB hs p f hf
  obtain ⟨hboxLaws, hboxBounds, _⟩ := hbox N d H M B hs hH hB
  obtain ⟨a, ⟨ha, hqa⟩, _⟩ := hboxLaws.2.2.2.1 (QuotientGroup.mk (p.eval 0))
  have hγ : a⁻¹ * p.eval 0 ∈ M.lattice := QuotientGroup.eq.mp hqa
  let γ : M.lattice := ⟨a⁻¹ * p.eval 0, hγ⟩
  have hz : p.eval 0 = a * (γ : N.G) := by simp [γ]
  obtain ⟨p₀, hp₀⟩ := Bracket.product
    (Bracket.product (constantAdapted (M := M) (r := r) a⁻¹) ⟨p, rfl⟩)
    (constantAdapted (M := M) (r := r) (γ : N.G)⁻¹)
  have he (x : Fin r → ℝ) : p.eval x = a * p₀.eval x * (γ : N.G) := by
    rw [congrFun hp₀ x]
    simp [mul_assoc]
  have hzero : p₀.eval 0 = 1 := by
    rw [congrFun hp₀ 0, hz]
    simp
  obtain ⟨hal, hac⟩ := hboxBounds a ha
  have hEA := hE A d H hA hd hH hHA
  let H' := max H ⌈Q A E⌉₊
  have hH' : 1 ≤ H' := hH.trans (le_max_left ..)
  have hHH' : (H : ℝ) ≤ (H' : ℝ) := by exact_mod_cast (le_max_left H ⌈Q A E⌉₊)
  have haH' : ‖ChartSpec.logCoords B.basis a‖ ≤ (H' : ℝ) :=
    hal.trans (hEA.trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right H ⌈Q A E⌉₊))))
  have hH'A : (H' : ℝ) ≤ Q A (max C (E + 1)) := by
    simp only [H', Nat.cast_max]
    exact max_le (hHA.trans (q_mono hA (le_max_left ..)))
      ((ceil_q_le hA E).trans (q_mono hA (le_max_right ..)))
  have hB' : ChartSpec.RationalBasis B.basis H' := by
    intro i j l
    obtain ⟨n, hn, hheight⟩ := hB i j l
    exact ⟨n, hn, hheight.trans hHH'⟩
  have hd' : ControlledCount A (max C (E + 1)) d :=
    hd.trans ((InvSize.boundsMonotone A C _ hA (le_max_left ..)).1)
  have htA := hL A d H' hA hd' hH' hH'A
  have ht := (htrans N d H' M B hs hH' hB' a haH').2
  have hLip : Q A C * (GridsSpec.budget d H' t : ℝ) ≤ Q A D :=
    (mul_le_mul_of_nonneg_left htA (Real.exp_nonneg _)).trans
      ((q_mul_le hA C L).trans (q_mono hA (le_max_right ..)))
  have hCD : Q A C ≤ Q A D := q_mono hA (by dsimp [D]; omega)
  have hED : Q A E ≤ Q A D := q_mono hA (le_max_left ..)
  refine ⟨p₀, a, ⟨hal.trans (hEA.trans hED), hac.trans (hEA.trans hED), ⟨γ, he⟩, hzero,
      ⟨fun x => (hf.1 _).trans hCD, ?_⟩, ?_, ?_⟩,
      fun β hβ => horizontal_coefficients_of_constant hs he β hβ⟩
  · intro x y
    have hdist : 0 ≤ B.quotientDistance x y := by
      obtain ⟨m, _, hm⟩ := (ChainMetric.quotientMetric N k d M B).1
      rw [← hm x y]
      exact @dist_nonneg _ m.toPseudoMetricSpace x y
    calc
      _ ≤ Q A C * B.quotientDistance (a • x) (a • y) := hf.2 _ _
      _ ≤ Q A C * ((GridsSpec.budget d H' t : ℝ) * B.quotientDistance x y) :=
        mul_le_mul_of_nonneg_left (ht x y).1 (Real.exp_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hLip hdist
  · intro n
    rw [he]
    change f (QuotientGroup.mk (a * p₀.eval _) : M.Quotient) = _
    rw [QuotientGroup.mk_mul_of_mem _ γ.property]
  · intro T η hη
    refine ⟨hη.1, hη.2.1, fun Z x => ?_⟩
    change f (a • (N.exp (Z : N.Algebra) • x)) = _
    rw [← mul_smul, ← exp_central hs _ (hη.1 Z) a, mul_smul]
    exact hη.2.2 Z (a • x)


/-- Adapted Lie polynomials with all coefficients below a given total degree zero. -/
private def VanishesBelow (L : BchSpec.LieFiltration N k) (m : ℕ)
    (f : (Fin r → ℝ) → N.Algebra) : Prop :=
  ∃ c : MultiIndex r k → N.Algebra,
    (∀ β, c β ∈ L.layer (totalDegree β.val)) ∧
    (∀ β, totalDegree β.val < m → c β = 0) ∧
    ∀ x, (∑ β, monomial β.val x • c β) = f x

private def vanishingSubmodule (L : BchSpec.LieFiltration N k) (m : ℕ) :
    Submodule ℝ ((Fin r → ℝ) → N.Algebra) where
  carrier := {f | VanishesBelow L m f}
  zero_mem' := ⟨fun _ => 0, fun _ => (L.layer _).zero_mem, fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro f g ⟨c, hc, hcm, hec⟩ ⟨d, hd, hdm, hed⟩
    exact ⟨fun β => c β + d β, fun β => (L.layer _).add_mem (hc β) (hd β),
      fun β hβ => by simp [hcm β hβ, hdm β hβ],
      fun x => by simp [smul_add, Finset.sum_add_distrib, hec, hed]⟩
  smul_mem' := by
    rintro a f ⟨c, hc, hcm, hec⟩
    refine ⟨fun β => a • c β, fun β => (L.layer _).smul_mem a (hc β),
      fun β hβ => by simp [hcm β hβ], fun x => ?_⟩
    change _ = a • f x
    rw [← hec x, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => smul_comm _ _ _

open private degree_add monomial_add from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket

private theorem vanishing_monomial (L : BchSpec.LieFiltration N k) (m : ℕ)
    (β : Fin r → ℕ) (v : N.Algebra) (hv : v ∈ L.layer (totalDegree β))
    (hm : totalDegree β < m → v = 0) :
    (fun x => monomial β x • v) ∈ vanishingSubmodule L m := by
  classical
  by_cases hβ : totalDegree β ≤ k
  · let b : MultiIndex r k := ⟨β, hβ⟩
    refine ⟨fun γ => if γ = b then v else 0, ?_, ?_, fun x => ?_⟩
    · intro γ
      change (if γ = b then v else 0) ∈ _
      split_ifs with h
      · subst γ
        exact hv
      · exact (L.layer _).zero_mem
    · intro γ hg
      change (if γ = b then v else 0) = 0
      split_ifs with h
      · subst γ
        exact hm hg
      · rfl
    · rw [Finset.sum_eq_single b]
      · change monomial β x • (if b = b then v else 0) = _
        rw [ite_eq_left rfl]
      · intro γ _ hg
        simp [hg]
      · simp
  · rw [L.trivial _ (by omega), LieSubalgebra.mem_bot] at hv
    subst v
    simp only [smul_zero]
    exact (vanishingSubmodule (r := r) L m).zero_mem

local instance pointwiseLieRing {X L : Type*} [LieRing L] : LieRing (X → L) where
  bracket f g x := ⁅f x, g x⁆
  add_lie f g h := funext fun x => add_lie (f x) (g x) (h x)
  lie_add f g h := funext fun x => lie_add (f x) (g x) (h x)
  lie_self f := funext fun x => lie_self (f x)
  leibniz_lie f g h := funext fun x => leibniz_lie (f x) (g x) (h x)

local instance pointwiseLieAlgebra {X L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    LieAlgebra ℝ (X → L) where
  lie_smul a f g := funext fun x => lie_smul a (f x) (g x)

private theorem vanishing_bracket {L : BchSpec.LieFiltration N k} {m n : ℕ}
    {f g : (Fin r → ℝ) → N.Algebra}
    (hf : f ∈ vanishingSubmodule L m) (hg : g ∈ vanishingSubmodule L n) :
    ⁅f, g⁆ ∈ vanishingSubmodule L (m + n) := by
  obtain ⟨c, hc, hcm, hec⟩ := hf
  obtain ⟨d, hd, hdn, hed⟩ := hg
  have he : ⁅f, g⁆ = ∑ β : MultiIndex r k, ∑ γ : MultiIndex r k,
      (fun x => monomial (β.val + γ.val) x • ⁅c β, d γ⁆) := by
    funext x
    simp only [Finset.sum_apply]
    change ⁅f x, g x⁆ = _
    rw [← hec x, ← hed x, sum_lie]
    simp only [lie_sum, smul_lie, lie_smul, smul_smul, monomial_add, mul_comm (monomial _ _) (monomial _ _)]
  rw [he]
  apply Submodule.sum_mem
  intro β _
  apply Submodule.sum_mem
  intro γ _
  apply vanishing_monomial
  · rw [degree_add]
    exact L.bracket_mem _ _ (hc β) (hd γ)
  · rw [degree_add]
    intro h
    by_cases hb : totalDegree β.val < m
    · rw [hcm β hb, zero_lie]
    · rw [hdn γ (by omega), lie_zero]

private theorem vanishing_mono {L : BchSpec.LieFiltration N k} {m n : ℕ} (h : m ≤ n) :
    vanishingSubmodule (r := r) L n ≤ vanishingSubmodule L m := by
  rintro f ⟨c, hc, hcn, he⟩
  exact ⟨c, hc, fun β hβ => hcn β (hβ.trans_le h), he⟩

private def positivePolynomials (L : BchSpec.LieFiltration N k) :
    LieSubalgebra ℝ ((Fin r → ℝ) → N.Algebra) where
  toSubmodule := vanishingSubmodule L 1
  lie_mem' hf hg := vanishing_mono (by decide : 1 ≤ 1 + 1) (vanishing_bracket hf hg)

private def highDegreeIdeal (L : BchSpec.LieFiltration N k) (m : ℕ) :
    LieIdeal ℝ (positivePolynomials (r := r) L) where
  toSubmodule := (vanishingSubmodule L m).comap (positivePolynomials L).incl.toLinearMap
  lie_mem := by
    intro f g hg
    exact vanishing_mono (by omega : m ≤ 1 + m) (vanishing_bracket f.property hg)

private def polynomialEval (L : BchSpec.LieFiltration N k) (x : Fin r → ℝ) :
    positivePolynomials (r := r) L →ₗ⁅ℝ⁆ N.Algebra where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

private theorem positive_cutoff (L : BchSpec.LieFiltration N k) {s : ℕ}
    (hs : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥) :
    LieModule.lowerCentralSeries ℝ (positivePolynomials (r := r) L)
      (positivePolynomials (r := r) L) s = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [LieSubmodule.mem_bot]
  ext x
  have hm := LieIdeal.map_lowerCentralSeries_le s (f := polynomialEval L x)
    (LieIdeal.mem_map (f := polynomialEval L x) hf)
  rw [hs, LieSubmodule.mem_bot] at hm
  exact hm

private theorem eval_zero_eq (p : AdaptedPolynomial M.toFilteredLieGroup r) :
    p.logPolynomial 0 = p.coefficient ⟨0, by simp [totalDegree]⟩ := by
  classical
  let z : MultiIndex r k := ⟨0, by simp [totalDegree]⟩
  change (∑ β : MultiIndex r k, monomial β.val 0 • p.coefficient β) = p.coefficient z
  rw [Finset.sum_eq_single z]
  · simp [z, monomial]
  · intro β _ hb
    have he : ∃ i, β.val i ≠ 0 := by
      by_contra! h
      exact hb (Subtype.ext (funext h))
    obtain ⟨i, hi⟩ := he
    have hmon : monomial β.val 0 = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hmon, zero_smul]
  · simp

private theorem zero_degree_iff (β : Fin r → ℕ) : totalDegree β = 0 ↔ β = 0 := by
  simp [totalDegree, Finset.sum_eq_zero_iff, funext_iff]

private theorem logPolynomial_zero_of_eval_zero (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (hp : p.eval 0 = 1) : p.logPolynomial 0 = 0 :=
  (Bch.diffeomorphism N).1.injective (hp.trans (ExpDerivative.exponential N).1.1.symm)

/-- Right multiplication by a homogeneous correction acts additively through its degree. -/
private theorem coefficients_right_correction {s m : ℕ} (hs : N.lowerCentral (s + 1) = ⊥)
    (hm : 0 < m) (p q u : AdaptedPolynomial M.toFilteredLieGroup r)
    (hp : p.eval 0 = 1) (hq : ∀ β, totalDegree β.val < m → q.coefficient β = 0)
    (hu : ∀ x, u.eval x = p.eval x * q.eval x) :
    ∀ β, totalDegree β.val ≤ m →
      u.coefficient β = p.coefficient β + q.coefficient β := by
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  have hmem (a : AdaptedPolynomial M.toFilteredLieGroup r) (β : MultiIndex r k) :
      a.coefficient β ∈ L.layer (totalDegree β.val) := by
    rw [← SetLike.mem_coe, (hL _).1]
    exact a.mem_layer β
  let U := positivePolynomials (r := r) L
  let f : U := ⟨p.logPolynomial, ⟨p.coefficient, hmem p, fun β hb => by
    have he := (zero_degree_iff β.val).mp (by omega : totalDegree β.val = 0)
    rw [show β = ⟨0, by simp [totalDegree]⟩ from Subtype.ext he, ← eval_zero_eq,
      logPolynomial_zero_of_eval_zero p hp], fun _ => rfl⟩⟩
  have hqM : q.logPolynomial ∈ vanishingSubmodule L m :=
    ⟨q.coefficient, hmem q, hq, fun _ => rfl⟩
  let g : U := ⟨q.logPolynomial, vanishing_mono hm hqM⟩
  let I := highDegreeIdeal (r := r) L (1 + m)
  let J := idealProjection I
  have hbr : ⁅J f, J g⁆ = 0 := by
    rw [← LieHom.map_lie]
    exact (Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr
      (vanishing_bracket f.property hqM)
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have hsU : LieModule.lowerCentralSeries ℝ U U s = ⊥ := positive_cutoff L hs'
  have hJ := BchPolynomial.naturality s s hsU (quotient_cutoff I hsU) J f g
  rw [law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality
    (quotient_cutoff I hsU) hbr, ← map_add] at hJ
  have hdiff : BchPolynomialSpec.lawValue s f g - (f + g) ∈ I :=
    (Submodule.Quotient.mk_eq_zero I.toSubmodule).mp (by
      change J (BchPolynomialSpec.lawValue s f g - (f + g)) = 0
      rw [map_sub, hJ, sub_self])
  obtain ⟨c, _, hcm, hce⟩ := hdiff
  have hcu (x : Fin r → ℝ) :
      (∑ β : MultiIndex r k, monomial β.val x • c β) =
        u.logPolynomial x - (p.logPolynomial x + q.logPolynomial x) := by
    rw [hce x]
    change polynomialEval L x (BchPolynomialSpec.lawValue s f g) - _ = _
    rw [BchPolynomial.naturality s s hsU hs' (polynomialEval L x)]
    change BchPolynomialSpec.lawValue s (p.logPolynomial x) (q.logPolynomial x) -
      (p.logPolynomial x + q.logPolynomial x) = _
    congr 1
    apply (Bch.diffeomorphism N).1.injective
    rw [BchPolynomial.exponential N s hs]
    exact (hu x).symm
  have hc := sum_monomial_injective c (fun β =>
      u.coefficient β - (p.coefficient β + q.coefficient β)) (fun x => by
    simpa only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      AdaptedPolynomial.logPolynomial] using hcu x)
  intro β hβ
  have he := hcm β (by omega)
  rw [hc] at he
  exact sub_eq_zero.mp he


open private repr_fromCoords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem fromCoords_repr (b : Module.Basis (Fin d) ℝ N.Algebra)
    (v : Fin d → ℝ) (i : Fin d) :
    b.repr (ChartSpec.fromCoords b v) i = v i := by
  exact congrFun (repr_fromCoords b v) i

private theorem round_in_layer (B : AdaptedIntegralBasis M d) {j P : ℕ}
    (hP : 0 < P) (v : N.Algebra) (hv : v ∈ M.lieLayer j) :
    ∃ z : Fin d → ℤ,
      let w := ChartSpec.fromCoords B.basis (fun i => (P : ℝ) * (z i : ℝ))
      w ∈ M.lieLayer j ∧ ∀ i, |B.basis.repr (v + w) i| ≤ (P : ℝ) := by
  let z (i : Fin d) := -⌊B.basis.repr v i / (P : ℝ)⌋
  obtain ⟨l, _, hl⟩ := B.adapted_tail j
  have hzero := (GridsInducedCoordinates.mem_tail_iff B.basis l v).mp
    (by rwa [hl] at hv)
  have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
  refine ⟨z, ?_, ?_⟩
  · rw [hl]
    apply (GridsInducedCoordinates.mem_tail_iff B.basis l _).mpr
    intro i hi
    rw [fromCoords_repr]
    simp [z, hzero i hi]
  · intro i
    simp only [map_add, Finsupp.add_apply, fromCoords_repr, z, Int.cast_neg]
    let b := B.basis.repr v i
    have hlo := (le_div_iff₀ hPr).mp (Int.floor_le (b / P))
    have hhi := (div_lt_iff₀ hPr).mp (Int.lt_floor_add_one (b / P))
    change |b + (P : ℝ) * - (⌊b / (P : ℝ)⌋ : ℝ)| ≤ (P : ℝ)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private def integralCoords (b : Module.Basis (Fin d) ℝ N.Algebra) (z : Fin d → ℤ) :
    N.Algebra :=
  ChartSpec.fromCoords b (fun i => (z i : ℝ))

private theorem integralCoords_add (b : Module.Basis (Fin d) ℝ N.Algebra)
    (a c : Fin d → ℤ) : integralCoords b (a + c) = integralCoords b a + integralCoords b c := by
  apply b.repr.injective
  ext i
  simp [integralCoords, fromCoords_repr]

private theorem integralCoords_zero (b : Module.Basis (Fin d) ℝ N.Algebra) :
    integralCoords b 0 = 0 := by
  simp [integralCoords, ChartSpec.fromCoords]

private theorem horizontal_prod_coeff {s : ℕ} (hs : N.lowerCentral (s + 1) = ⊥)
    (p q u : AdaptedPolynomial M.toFilteredLieGroup r)
    (hu : ∀ x, u.eval x = p.eval x * q.eval x) :
    ∀ β, horizontalProjection N (u.coefficient β - p.coefficient β) =
      horizontalProjection N (q.coefficient β) := by
  let π := horizontalProjection N
  have he := sum_monomial_injective (fun β => π (u.coefficient β))
    (fun β => π (p.coefficient β) + π (q.coefficient β)) (fun x => by
    have h := congrArg (fun g => π (N.log g)) (hu x)
    simp only [AdaptedPolynomial.eval, π, horizontal_log_mul hs] at h
    rw [(Bch.diffeomorphism N).1 (u.logPolynomial x),
      (Bch.diffeomorphism N).1 (p.logPolynomial x),
      (Bch.diffeomorphism N).1 (q.logPolynomial x)] at h
    simpa only [smul_add, Finset.sum_add_distrib, ← map_smul, ← map_sum,
      AdaptedPolynomial.logPolynomial] using h)
  intro β
  change π (u.coefficient β - p.coefficient β) = _
  rw [map_sub, congrFun he β]
  abel

private theorem homogeneous_correction (B : AdaptedIntegralBasis M d) {m P O : ℕ}
    (hm : 0 < m)
    (hGrid : GridsSpec.HasLogarithmicGrids B.basis M.lattice O P)
    (p : AdaptedPolynomial M.toFilteredLieGroup r) :
    ∃ q : AdaptedPolynomial M.toFilteredLieGroup r,
      (∀ β, totalDegree β.val < m → q.coefficient β = 0) ∧
      (∀ β, ∃ z : Fin d → ℤ, q.coefficient β = integralCoords B.basis z) ∧
      (∀ β, totalDegree β.val = m → ∀ i, |B.basis.repr (p.coefficient β + q.coefficient β) i| ≤ P) ∧
      (∀ n : Fin r → ℤ, q.eval (fun i => (n i : ℝ)) ∈ M.lattice) ∧ q.eval 0 = 1 := by
  classical
  choose z hz using fun β : MultiIndex r k =>
    round_in_layer B hGrid.2.1 _ (p.mem_layer β)
  let w (β : MultiIndex r k) : Fin d → ℤ :=
    if totalDegree β.val = m then z β else 0
  let q : AdaptedPolynomial M.toFilteredLieGroup r :=
    ⟨fun β => ChartSpec.fromCoords B.basis (fun i => (P : ℝ) * (w β i : ℝ)), ?_⟩
  · refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
    · intro β hβ
      simp [q, w, ne_of_lt hβ, ChartSpec.fromCoords]
    · intro β
      exact ⟨fun i => (P : ℤ) * w β i, by simp [q, integralCoords]⟩
    · intro β hβ i
      simpa [q, w, hβ] using (hz β).2 i
    · intro n
      let t (β : MultiIndex r k) : ℤ := ∏ i, n i ^ β.val i
      let u (i : Fin d) : ℤ := ∑ β, t β * w β i
      convert hGrid.2.2.1 u using 1
      apply congrArg N.exp
      apply B.basis.repr.injective
      ext i
      have hv (β : MultiIndex r k) : monomial β.val (fun i => (n i : ℝ)) = (t β : ℝ) := by
        simp [monomial, t]
      simp only [AdaptedPolynomial.logPolynomial, q, map_sum, Finsupp.finsetSum_apply,
        map_smul, Finsupp.smul_apply, fromCoords_repr, smul_eq_mul, hv, u, Int.cast_sum,
        Int.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      ring
    · change N.exp (q.logPolynomial 0) = 1
      rw [eval_zero_eq]
      simpa [q, w, totalDegree, Nat.ne_of_lt hm, ChartSpec.fromCoords] using
        (ExpDerivative.exponential N).1.1
  · intro β
    by_cases h : totalDegree β.val = m
    · simpa [w, h] using (hz β).1
    · have hz' : (0 : N.Algebra) ∈ M.lieLayer (totalDegree β.val) := by
        change N.exp 0 ∈ M.layer _
        rw [(ExpDerivative.exponential N).1.1]
        exact Subgroup.one_mem _
      simpa [w, h, ChartSpec.fromCoords] using hz'


/-- Normalize one degree at a time. Ordinary monomials are integer-valued on
the whole integer grid, and all BCH brackets with a correction have higher
degree because the current trajectory has zero constant logarithmic term. -/
private theorem reduce_coefficients {s O P : ℕ} (hs : N.lowerCentral (s + 1) = ⊥)
    (B : AdaptedIntegralBasis M d)
    (hGrid : GridsSpec.HasLogarithmicGrids B.basis M.lattice O P)
    (p : AdaptedPolynomial M.toFilteredLieGroup r) (hp : p.eval 0 = 1) :
    ∃ (u v : AdaptedPolynomial M.toFilteredLieGroup r), u.eval 0 = 1 ∧
      (∀ x, u.eval x = p.eval x * v.eval x) ∧
      (∀ n : Fin r → ℤ, v.eval (fun i => (n i : ℝ)) ∈ M.lattice) ∧
      (∀ β j, |B.basis.repr (u.coefficient β) j| ≤ (P : ℝ)) ∧
      ∀ β, ∃ z : Fin d → ℤ, horizontalProjection N (u.coefficient β - p.coefficient β) =
        horizontalProjection N (integralCoords B.basis z) := by
  let π := horizontalProjection N
  have h (m : ℕ) :
      ∃ (u v : AdaptedPolynomial M.toFilteredLieGroup r), u.eval 0 = 1 ∧
        (∀ x, u.eval x = p.eval x * v.eval x) ∧
        (∀ n : Fin r → ℤ, v.eval (fun i => (n i : ℝ)) ∈ M.lattice) ∧
        (∀ β : MultiIndex r k, totalDegree β.val ≤ m →
          ∀ j, |B.basis.repr (u.coefficient β) j| ≤ (P : ℝ)) ∧
        ∀ β, ∃ z : Fin d → ℤ, π (u.coefficient β - p.coefficient β) =
          π (integralCoords B.basis z) := by
    induction m with
    | zero =>
      obtain ⟨v, hv⟩ := constantAdapted (M := M) (r := r) (1 : N.G)
      refine ⟨p, v, hp, ?_, ?_, ?_, ?_⟩
      · intro x
        rw [congrFun hv x, mul_one]
      · intro n
        rw [congrFun hv _]
        exact Subgroup.one_mem _
      · intro β hβ j
        have e := (zero_degree_iff β.val).mp (Nat.eq_zero_of_le_zero hβ)
        rw [show β = ⟨0, by simp [totalDegree]⟩ from Subtype.ext e, ← eval_zero_eq,
          logPolynomial_zero_of_eval_zero p hp]
        simp
      · intro β
        exact ⟨0, by simp [integralCoords_zero]⟩
    | succ m ih =>
      obtain ⟨u, v, hu0, hu, hv, hbound, hrat⟩ := ih
      obtain ⟨q, hqlow, hqrat, hqbound, hqint, hq0⟩ :=
        homogeneous_correction B (Nat.succ_pos m) hGrid u
      obtain ⟨u', hu'⟩ := Bracket.product ⟨u, rfl⟩ ⟨q, rfl⟩
      obtain ⟨v', hv'⟩ := Bracket.product ⟨v, rfl⟩ ⟨q, rfl⟩
      have hstep (x : Fin r → ℝ) : u'.eval x = u.eval x * q.eval x := congrFun hu' x
      refine ⟨u', v', by rw [hstep, hu0, hq0, mul_one], ?_, ?_, ?_, ?_⟩
      · intro x
        rw [hstep, hu, congrFun hv' x, mul_assoc]
      · intro n
        rw [congrFun hv' _]
        exact Subgroup.mul_mem _ (hv n) (hqint n)
      · intro β hβ j
        rw [coefficients_right_correction hs (Nat.succ_pos m) u q u' hu0 hqlow hstep β hβ]
        by_cases hb : totalDegree β.val = m + 1
        · exact hqbound β hb j
        · rw [hqlow β (by omega), add_zero]
          exact hbound β (by omega) j
      · intro β
        obtain ⟨a, ha⟩ := hrat β
        obtain ⟨b, hb⟩ := hqrat β
        refine ⟨b + a, ?_⟩
        calc
          _ = π (u'.coefficient β - u.coefficient β) + π (u.coefficient β - p.coefficient β) := by
            rw [← map_add]
            congr 1
            abel
          _ = _ := by rw [horizontal_prod_coeff hs u q u' hstep β, ha, hb,
            integralCoords_add, map_add]
  obtain ⟨u, v, h0, hu, hv, hb, hr⟩ := h k
  exact ⟨u, v, h0, hu, hv, fun β => hb β β.property, hr⟩

open private clear from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem horizontal_denominator (B : AdaptedIntegralBasis M d)
    {A : ℝ} {C m : ℕ} (hA : 2 ≤ A)
    (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ))
    (hc : ControlledHorizontalCoordinates B A C c) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A ((C + C + 3) * 4) ∧
      ∀ (z : Fin d → ℤ) (i : Fin m), ∃ a : ℤ,
        (q : ℝ) * c (horizontalProjection N (integralCoords B.basis z)) i = (a : ℝ) := by
  classical
  have hcard : ControlledCount A (C + C) (Fintype.card (Fin m × Fin d)) := by
    change (Fintype.card (Fin m × Fin d) : ℝ) ≤ A ^ (C + C)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, pow_add]
    exact mul_le_mul hc.2.1 hc.1 (by positivity) (by positivity)
  choose T hT ht using hc.2.2
  obtain ⟨q, a, hq, hb, ha⟩ := clear hA hcard (fun i : Fin m × Fin d => T i.1 i.2)
    (fun i => (Nat.cast_le.mpr (le_max_right _ _)).trans
      ((ht i.1 i.2).trans (q_mono hA (by omega))))
  refine ⟨q, hq, hb, fun z i => ⟨∑ j, z j * a (i, j), ?_⟩⟩
  simp only [integralCoords, ChartSpec.fromCoords, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg (fun x : ℚ => (x : ℝ)) (ha (i,j))
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, hT] at h
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [h]
  field_simp

theorem normalization : normalizationStatement.{u,v} := by
  intro s k r C
  obtain ⟨E, hinit⟩ := initialReduction.{u,v} s k r C
  obtain ⟨b, hgrid⟩ := Grids.ambientGrids.{u,v} s k
  obtain ⟨L, hL⟩ := q_to_budget C b
  let D := max E (max L ((C + C + 3) * 4))
  refine ⟨D, ?_⟩
  intro N d M B A H hA hd hH hHA hB hs p f hf
  obtain ⟨p₀, a, ⟨hal, hac, ⟨γ, hfact⟩, h0, hf', _, hfreq⟩, hhor⟩ :=
    hinit B A H hA hd hH hHA hB hs p f hf
  obtain ⟨P, O, hP, _, hGrid, _⟩ := hgrid N d H M B hs hH hB
  obtain ⟨u, v, hu0, hu, hv, hbound, hrat⟩ := reduce_coefficients hs B hGrid p₀ h0
  obtain ⟨w, hw⟩ := Bracket.product (Bracket.inverse ⟨v, rfl⟩)
    (constantAdapted (M := M) (r := r) (γ : N.G))
  have he (x : Fin r → ℝ) : p.eval x = a * u.eval x * w.eval x := by
    rw [hfact, hu, congrFun hw x]
    simp [mul_assoc]
  have hwint (n : Fin r → ℤ) : w.eval (fun i => (n i : ℝ)) ∈ M.lattice := by
    rw [congrFun hw _]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hv n)) γ.property
  have hED : Q A E ≤ Q A D := q_mono hA (le_max_left ..)
  have hPD : (P : ℝ) ≤ Q A D :=
    (Nat.cast_le.mpr hP).trans ((hL A d H hA hd hH hHA).trans
      (q_mono hA (by dsimp [D]; omega)))
  refine ⟨u, w, a, hal.trans hED, hac.trans hED, he, hwint, hu0,
    fun β j => (hbound β j).trans hPD, ⟨fun x => (hf'.1 x).trans hED, ?_⟩, ?_, hfreq, ?_⟩
  · intro x y
    have hdist : 0 ≤ B.quotientDistance x y := by
      obtain ⟨m, _, hm⟩ := (ChainMetric.quotientMetric N k d M B).1
      rw [← hm x y]
      exact @dist_nonneg _ m.toPseudoMetricSpace x y
    exact (hf'.2 x y).trans (mul_le_mul_of_nonneg_right hED hdist)
  · intro n
    rw [he]
    change f (QuotientGroup.mk (a * u.eval _) : M.Quotient) = _
    rw [QuotientGroup.mk_mul_of_mem _ (hwint n)]
  · intro m c hc
    obtain ⟨q, hq, hqbd, hqclear⟩ := horizontal_denominator B hA c hc
    refine ⟨q, hq, hqbd.trans (q_mono hA (by dsimp [D]; omega)), ?_⟩
    intro β hβ j
    obtain ⟨z, hz⟩ := hrat β
    rw [map_sub, ← hhor β hβ, ← map_sub, hz]
    exact hqclear z j

end
end LocalUniformity.InvNormalize
