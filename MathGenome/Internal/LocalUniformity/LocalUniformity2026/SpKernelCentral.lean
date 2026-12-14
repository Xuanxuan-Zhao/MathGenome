import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernelCentral
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernelEstimates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpCommutator
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpKernelEstimates
open Filter
open scoped ContDiff

namespace LocalUniformity.SpKernelCentral

open SpInvariantSpec SpInterpolateSpec SpKernelSpec SpKernelCharacterSpec

universe w u v

noncomputable section

open private root_nilpotency window_scales logArgument logArgument_smooth
  logArgument_deriv_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate
open private law_of_lie_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
open private fromCoords_repr rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem add_exponential {G : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : G.lowerCentral (s + 1) = ⊥) {x y : G.Algebra} (hxy : ⁅x, y⁆ = 0) :
    G.exp (x + y) = G.exp x * G.exp y := by
  rw [← BchPolynomial.exponential G s hs]
  exact congrArg G.exp
    (law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality hs hxy).symm

/-- When the reference direction differs from a central vector by a small
vector, the exact split puts that difference into the left correction. -/
theorem central_factorization {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) {W Z : N.Algebra} (hZ : ⁅Z, W⁆ = 0)
    (P L : N.G) (κ ℓ : ℝ) :
    P * (L * N.exp ((κ * ℓ) • W)) =
      (P * L * N.exp ((κ * ℓ) • (W - Z))) * N.exp (ℓ • (κ • Z)) := by
  have hWZ : ⁅W, Z⁆ = 0 := by rw [← lie_skew, hZ, neg_zero]
  have hcomm : ⁅(κ * ℓ) • (W - Z), ℓ • (κ • Z)⁆ = 0 := by
    simp [smul_lie, lie_smul, sub_lie, hWZ, lie_self]
  rw [mul_assoc (P * L), ← add_exponential hs hcomm, smul_smul ℓ,
    mul_comm ℓ κ, ← smul_add, sub_add_cancel, mul_assoc]


/-- A scalar product costs only the usual finite Leibniz factor for a fixed
derivative order. The bounds on lower jets may include order zero. -/
private theorem jet_product_bound {f g : ℝ → ℝ} {t : ℝ} {j : ℕ} {P Q : ℝ}
    (hf : ContDiffAt ℝ j f t) (hg : ContDiffAt ℝ j g t)
    (hP : 0 ≤ P)
    (hfb : ∀ k ≤ j, |iteratedDeriv k f t| ≤ P)
    (hgb : ∀ k ≤ j, |iteratedDeriv k g t| ≤ Q) :
    |iteratedDeriv j (fun x => f x * g x) t| ≤
      (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) * (P * Q) := by
  rw [iteratedDeriv_fun_mul hf hg, Finset.sum_mul, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [norm_mul, norm_mul, Real.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hfb k hk') (hgb (j - k) (Nat.sub_le ..)) (abs_nonneg _) hP)
    (by positivity)

/-- Polynomial substitution preserves bounded jets quantitatively, with the
coefficient bound entering linearly. The constant depends only on the variable
set, the degree, and the derivative order. -/
private theorem polynomial_substitution_jet_bound {I : Type} [Fintype I]
    (D j : ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ (p : MvPolynomial I ℚ) (F : I → ℝ → ℝ) (t M P : ℝ),
        0 ≤ M → 1 ≤ P → p.totalDegree ≤ D →
        (∀ a, |(p.coeff a : ℝ)| ≤ M) →
        (∀ i, ContDiffAt ℝ j (F i) t) →
        (∀ i k, k ≤ j → |iteratedDeriv k (F i) t| ≤ P) →
        |iteratedDeriv j (fun x => ChartSpec.eval p (fun i => F i x)) t| ≤ C * M * P ^ D := by
  classical
  let S := ∑ n ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)
  have hS : 1 ≤ S := by
    have hi : 0 ∈ Finset.range (j + 1) := by simp
    have h := Finset.single_le_sum (s := Finset.range (j + 1))
      (f := fun n => ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ))
      (fun n _ => Finset.sum_nonneg fun k _ => by positivity) hi
    simpa using h
  let C := (D + 1 : ℝ) ^ Fintype.card I * S ^ D
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro p F t M P hM hP hp hcoeff hF hFb
  have hprod : ∀ l : List I,
      ContDiffAt ℝ j (fun x => (l.map fun i => F i x).prod) t ∧
      ∀ n ≤ j,
        |iteratedDeriv n (fun x => (l.map fun i => F i x).prod) t| ≤ (S * P) ^ l.length := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
      refine ⟨contDiffAt_const, fun n _ => ?_⟩
      cases n with
      | zero => simp [iteratedDeriv_zero]
      | succ n => simp [iteratedDeriv_succ']
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      refine ⟨(hF i).mul ih.1, fun n hn => ?_⟩
      have hb :=
        jet_product_bound ((hF i).of_le (by exact_mod_cast hn))
          (ih.1.of_le (by exact_mod_cast hn)) (by positivity : 0 ≤ P)
          (fun k hk => hFb i k (hk.trans hn)) (fun k hk => ih.2 k (hk.trans hn))
      have hh : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) ≤ S :=
        Finset.single_le_sum (s := Finset.range (j + 1)) (f := fun n =>
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ))
          (fun n _ => Finset.sum_nonneg fun k _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      exact hb.trans ((mul_le_mul_of_nonneg_right hh (by positivity)).trans
        (by rw [pow_succ]; ring_nf; rfl))
  have hmonomial (a : I →₀ ℕ) : ∃ l : List I,
      l.length = a.sum (fun _ n => n) ∧ ∀ x, (l.map fun i => F i x).prod = a.prod (fun i n => F i x ^ n) := by
    classical
    obtain ⟨l, hl⟩ := Quotient.exists_rep a.toMultiset
    change (l : Multiset I) = a.toMultiset at hl
    refine ⟨l, ?_, ?_⟩
    · change (Multiset.card (l : Multiset I)) = _
      rw [hl]
      exact Finsupp.card_toMultiset a
    · intro x
      change (Multiset.map (fun i => F i x) (l : Multiset I)).prod = _
      rw [hl]
      rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
      exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  have hpmon (a : I →₀ ℕ) (ha : a ∈ p.support) :
      ContDiffAt ℝ j (fun x => a.prod (fun i n => F i x ^ n)) t ∧
      |iteratedDeriv j (fun x => a.prod (fun i n => F i x ^ n)) t| ≤ (S * P) ^ D := by
    obtain ⟨l, hl, h⟩ := hmonomial a
    have heq := funext h
    rw [← heq]
    refine ⟨(hprod l).1, ((hprod l).2 j le_rfl).trans ?_⟩
    have hdeg : l.length ≤ D := hl ▸ (MvPolynomial.le_totalDegree ha).trans hp
    exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hS hP) hdeg
  let J := Finset.univ (α := I → Fin (D + 1))
  have hcard : p.support.card ≤ (D + 1) ^ Fintype.card I := by
    have heqCard : J.card = (D + 1) ^ Fintype.card I := by simp [J]
    rw [← heqCard]
    apply Finset.card_le_card_of_injOn (s := p.support) (t := J)
      (fun a i => ⟨a i % (D + 1), Nat.mod_lt _ (by omega)⟩)
    · simp [J]
    · intro a ha a' ha' heq
      ext i
      have hle (a : I →₀ ℕ) (ha : a ∈ p.support) : a i ≤ D :=
        ((MvPolynomial.le_degreeOf_of_mem_support i ha).trans
          (MvPolynomial.degreeOf_le_totalDegree p i)).trans hp
      have hv := congrArg Fin.val (congrFun heq i)
      simpa only [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle a ha)),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle a' ha'))] using hv
  have hfun : (fun x => ChartSpec.eval p (fun i => F i x)) =
      fun x => ∑ a ∈ p.support, (p.coeff a : ℝ) * a.prod (fun i n => F i x ^ n) := by
    funext x
    rfl
  rw [hfun, iteratedDeriv_fun_sum (fun a ha => contDiffAt_const.mul (hpmon a ha).1)]
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ p.support, M * (S * P) ^ D := by
      apply Finset.sum_le_sum
      intro a ha
      rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hcoeff a) (hpmon a ha).2 (abs_nonneg _) hM
    _ = (p.support.card : ℝ) * (M * (S * P) ^ D) := by simp
    _ ≤ (D + 1 : ℝ) ^ Fintype.card I * (M * (S * P) ^ D) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = C * M * P ^ D := by simp only [C, mul_pow]; ring


/-- Quantitative BCH closure for a product of controlled left factors. -/
private theorem bch_jet_control (d s : ℕ) :
    ∃ D E : ℕ, ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι} {J : ι → Type*}
      (F G : (i : ι) → J i → ℝ → (R.group i).G) (a : ℕ) (b : ℕ → ℕ),
      R.dimension = d → R.filtrationDegree = s → Tendsto R.scale l atTop →
      (∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (logScale R i ^ a)) →
      Monotone b → ControlledWith l R b F → ControlledWith l R b G →
      ControlledWith l R (fun j => (a + 2) * E + D * b j + 1)
        (fun i u t => F i u t * G i u t) := by
  obtain ⟨D, C₀, hchart⟩ := Chart.multiplication.{u,v} s
  obtain ⟨E, hbudget⟩ := Grids.budget.2.1 d C₀
  refine ⟨D, E, ?_⟩
  intro ι R l J F G a b hd hs hN hstructure hb hF hG C hC j
  obtain ⟨K, hK, hpoly⟩ := polynomial_substitution_jet_bound (I := Fin 2 × Fin d) D j
  have hFjet := (eventually_all (ι := Fin (j + 1))).mpr fun n => hF C hC n
  have hGjet := (eventually_all (ι := Fin (j + 1))).mpr fun n => hG C hC n
  have hlarge : ∀ᶠ i in l, max 2 K ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop _
  filter_upwards [hFjet, hGjet, hstructure, hlarge] with i hF hG hstructure hS
  intro u t ht m
  let S := logScale R i
  let M := ⌈S ^ a⌉₊
  have hS₂ : 2 ≤ S := (le_max_left ..).trans hS
  have hS₁ : 1 ≤ S := by linarith
  have hM : 1 ≤ M := by exact_mod_cast (one_le_pow₀ hS₁ (n := a)).trans (Nat.le_ceil (S ^ a))
  have hRat : ChartSpec.RationalBasis (R.basis i).basis M := by
    intro j k m
    obtain ⟨q, hq, hh⟩ := hstructure j k m
    exact ⟨q, hq, hh.trans (Nat.le_ceil _)⟩
  have hnil : (R.group i).lowerCentral (s + 1) = ⊥ := hs ▸ root_nilpotency R i
  subst d
  obtain ⟨p, hdeg, hcoef, _, hEval, _⟩ :=
    (hchart (R.group i) R.dimension M (R.basis i).basis hnil hM hRat).1
  have hsize : (2 : ℝ) * M ≤ S ^ (a + 2) := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ S ^ a by positivity)).le
    have hbound : (4 : ℝ) ≤ S ^ 2 := by
      calc
        (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS₂ 2
    rw [pow_add]
    exact (by linarith [one_le_pow₀ hS₁ (n := a)] : (2 : ℝ) * M ≤ S ^ a * 4).trans
      (mul_le_mul_of_nonneg_left hbound (by positivity))
  have hbudget' : (RationalOpsSpec.iteratedBudget R.dimension M C₀ : ℝ) ≤ S ^ ((a + 2) * E) := by
    have hc : (GridsSpec.budget R.dimension M C₀ : ℝ) ≤ (2 * (M : ℝ)) ^ E := by
      exact_mod_cast hbudget M hM
    rw [pow_mul]
    exact hc.trans (pow_le_pow_left₀ (by positivity) hsize _)
  let z : Fin 2 × Fin R.dimension → ℝ → ℝ := fun nm x =>
    Fin.cases (ChartSpec.logCoords (R.basis i).basis (F i u x))
      (fun _ => ChartSpec.logCoords (R.basis i).basis (G i u x)) nm.1 nm.2
  have heq : (fun x => ChartSpec.logCoords (R.basis i).basis (F i u x * G i u x) m) =
      fun x => ChartSpec.eval (p m) (fun nm => z nm x) := by
    funext x
    rw [← hEval (fun nm => z nm x) m]
    change _ = ChartSpec.logCoords (R.basis i).basis
      ((R.group i).exp (ChartSpec.fromCoords (R.basis i).basis
        (ChartSpec.logCoords (R.basis i).basis (F i u x))) *
      (R.group i).exp (ChartSpec.fromCoords (R.basis i).basis
        (ChartSpec.logCoords (R.basis i).basis (G i u x)))) m
    have hfrom (g : (R.group i).G) :
        ChartSpec.fromCoords (R.basis i).basis (ChartSpec.logCoords (R.basis i).basis g) =
          (R.group i).log g := fromCoords_repr _ _
    rw [hfrom, hfrom, (Bch.diffeomorphism (R.group i)).2.1, (Bch.diffeomorphism (R.group i)).2.1]
  have hsm (nm : Fin 2 × Fin R.dimension) : ContDiffAt ℝ j (z nm) t := by
    rcases nm with ⟨n, m⟩
    fin_cases n
    · exact (hF ⟨j, Nat.lt_succ_self j⟩ u t ht m).1
    · exact (hG ⟨j, Nat.lt_succ_self j⟩ u t ht m).1
  have hjet (nm : Fin 2 × Fin R.dimension) (n : ℕ) (hn : n ≤ j) :
      |iteratedDeriv n (z nm) t| ≤ S ^ b j := by
    rcases nm with ⟨j₀, m⟩
    fin_cases j₀
    · exact (hF ⟨n, Nat.lt_succ_of_le hn⟩ u t ht m).2.trans (pow_le_pow_right₀ hS₁ (hb hn))
    · exact (hG ⟨n, Nat.lt_succ_of_le hn⟩ u t ht m).2.trans (pow_le_pow_right₀ hS₁ (hb hn))
  have hcoeff (ν : Fin 2 × Fin R.dimension →₀ ℕ) :
      |((p m).coeff ν : ℝ)| ≤ S ^ ((a + 2) * E) := by
    rw [← Real.norm_eq_abs]
    exact (rational_norm_le_height _).trans ((by exact_mod_cast hcoef m ν :
      (RationalOpsSpec.height ((p m).coeff ν) : ℝ) ≤
        (RationalOpsSpec.iteratedBudget R.dimension M C₀ : ℝ)).trans hbudget')
  rw [heq]
  constructor
  · change ContDiffAt ℝ j
      (fun x => ∑ ν ∈ (p m).support, ((p m).coeff ν : ℝ) * ν.prod (fun n k => z n x ^ k)) t
    apply ContDiffAt.sum
    intro ν hν
    apply contDiffAt_const.mul
    unfold Finsupp.prod
    exact contDiffAt_prod fun n _ => (hsm n).pow _
  · refine (hpoly (p m) z t _ _ (by positivity) (one_le_pow₀ hS₁)
      (hdeg m) hcoeff hsm hjet).trans ?_
    have hKS : K ≤ S := (le_max_right ..).trans hS
    change _ ≤ S ^ ((a + 2) * E + D * b j + 1)
    rw [pow_succ, pow_add, mul_comm D (b j), pow_mul S (b j) D]
    calc
      _ ≤ S * S ^ ((a + 2) * E) * (S ^ b j) ^ D := by gcongr
      _ = _ := by ring

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

private theorem enlarge_budget {J : ι → Type*} {b b' : ℕ → ℕ}
    {g : (i : ι) → J i → ℝ → (R.group i).G}
    (hN : Tendsto R.scale l atTop) (hb : ∀ j, b j ≤ b' j)
    (hg : ControlledWith l R b g) : ControlledWith l R b' g := by
  intro C hC j
  filter_upwards [hg C hC j, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with
    i hi hS a t ht m
  exact ⟨(hi a t ht m).1, (hi a t ht m).2.trans (pow_le_pow_right₀ hS (hb j))⟩

private theorem list_jet_control (d k : ℕ) :
    ∀ f : ℕ, ∃ c : ℕ, 0 < c ∧
      ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}
        {a : ℕ} {b : ℕ → ℕ} {F : (i : ι) → Fin f → ℝ → (R.group i).G},
        R.dimension = d → R.filtrationDegree = k → Tendsto R.scale l atTop →
        (∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (logScale R i ^ a)) →
        Monotone b → ControlledWith l R b F →
        ControlledWith l R (fun j => c * (1 + a + b j))
          (fun i (_ : Unit) t => (List.ofFn (fun n => F i n t)).prod) := by
  obtain ⟨p, q, hmul⟩ := bch_jet_control.{w,u,v} d k
  intro f
  induction f with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    intro ι R l a b F hd hk hN hHeight hb hF C hC j
    filter_upwards [(Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 0] with i hi u t ht m
    have h₁ : (R.group i).log 1 = 0 :=
      (congrArg (R.group i).log (ExpDerivative.exponential (R.group i)).1.1).symm.trans
        ((Bch.diffeomorphism (R.group i)).1 0)
    simp [ChartSpec.logCoords, h₁, contDiffAt_const]
    exact pow_nonneg (show 0 ≤ logScale R i from hi) _
  | succ f ih =>
    obtain ⟨c, hc, ih⟩ := ih
    refine ⟨2 * q + p * c + 1, by omega, ?_⟩
    intro ι R l a b F hd hk hN hHeight hb hF
    let B := fun j => c * (1 + a + b j)
    have hB : Monotone B := fun i j hij =>
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (hb hij) _)
    have hhead : ControlledWith l R b (fun i (_ : Unit) => F i 0) := by
      intro C hC j
      exact (hF C hC j).mono fun i hi _ => hi 0
    have htail : ControlledWith l R b (fun i (v : Fin f) => F i v.succ) := by
      intro C hC j
      exact (hF C hC j).mono fun i hi v => hi v.succ
    have hp := hmul _ _ a B hd hk hN hHeight hB
      (enlarge_budget hN (fun j => (show b j ≤ 1 + a + b j by omega).trans
        (Nat.le_mul_of_pos_left _ hc)) hhead)
      (ih hd hk hN hHeight hb htail)
    have hBudget (j : ℕ) : (a + 2) * q + p * B j + 1 ≤
        (2 * q + p * c + 1) * (1 + a + b j) := by
      dsimp [B]
      nlinarith [Nat.mul_le_mul_right q (show a + 2 ≤ 2 * (1 + a + b j) by omega)]
    simpa only [List.ofFn_succ, List.prod_cons] using enlarge_budget hN hBudget hp

private def flowTime (R : RootData.{w,u,v} ι) (U : ι → ℝ) (i : ι) (t : ℝ) :=
  R.scale i / U i * Real.log (t / R.root i)

/-- Control the extra left factor directly in log coordinates, where it is a
scalar logarithmic time multiplied by a fixed coordinate of the defect. -/
private theorem defect_flow_control {A : DescentData R} {D a : ℕ} {U : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U)
    (X : (i : ι) → (R.group i).Algebra)
    (hX : ∀ᶠ i in l, ‖(R.basis i).basis.equivFun (X i)‖ ≤ logScale R i ^ a) :
    ControlledWith l R (fun _ => a + (SpScaleSpec.K0 D + 2))
      (fun i (_ : Unit) t => (R.group i).exp (flowTime R U i t • X i)) := by
  intro C hC j
  obtain ⟨K, hK, hw⟩ := window_scales hR hU hC (by norm_num : 0 < (1 : ℝ))
  let J : ℝ := 2 * K * (j.factorial : ℝ)
  have hlarge := (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop (max 1 J)
  filter_upwards [hw, hX, hlarge, hR.1.eventually_ge_atTop 1] with i hw hx hS hN
  intro _ t ht n
  obtain ⟨hS₁, hUpos, _, hP, hUinv, _, _, hy, ht'⟩ := hw
  obtain ⟨ht₁, hKt, hLog⟩ := ht' t ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have htime : |iteratedDeriv j (flowTime R U i) t| ≤ logScale R i ^ (SpScaleSpec.K0 D + 2) := by
    cases j with
    | zero => exact hLog.trans hP
    | succ j =>
      have hinv : |R.scale i / U i| / t ≤ K * (U i)⁻¹ := by
        rw [abs_of_pos (div_pos (zero_lt_one.trans_le hN) hUpos), div_eq_mul_inv (R.scale i) (U i)]
        calc
          _ = (R.scale i / t) * (U i)⁻¹ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht₀).2 hKt) (inv_nonneg.mpr hUpos.le)
      have hJ : 2 * K * (j.factorial : ℝ) ≤ logScale R i := by
        refine le_trans ?_ ((le_max_right 1 J).trans hS)
        dsimp [J]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (Nat.le_succ j))
          (by positivity)
      calc
        _ ≤ |R.scale i / U i| / t * (j.factorial : ℝ) :=
          logArgument_deriv_bound _ hy ht₁ j
        _ ≤ (K * (2 * logScale R i ^ SpScaleSpec.K0 D)) * (j.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (hinv.trans (mul_le_mul_of_nonneg_left hUinv (by linarith))) (by positivity)
        _ = (2 * K * (j.factorial : ℝ)) * logScale R i ^ SpScaleSpec.K0 D := by ring
        _ ≤ logScale R i ^ 2 * logScale R i ^ SpScaleSpec.K0 D := by
          have hSS : logScale R i ≤ logScale R i ^ 2 := by
            nth_rw 1 [← pow_one (logScale R i)]
            exact pow_le_pow_right₀ hS₁ (by decide)
          exact mul_le_mul_of_nonneg_right (hJ.trans hSS)
            (pow_nonneg (zero_le_one.trans hS₁) _)
        _ = logScale R i ^ (SpScaleSpec.K0 D + 2) := by rw [Nat.add_comm, pow_add]
  have heq : (fun s => ChartSpec.logCoords (R.basis i).basis
      ((R.group i).exp (flowTime R U i s • X i)) n) =
      fun s => (R.basis i).basis.equivFun (X i) n * flowTime R U i s := by
    funext s
    unfold ChartSpec.logCoords
    rw [(Bch.diffeomorphism (R.group i)).1, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [heq]
  refine ⟨contDiffAt_const.mul ((logArgument_smooth _ hy ht₀).of_le (by simp)), ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul, pow_add]
  refine mul_le_mul ?_ htime (abs_nonneg _) (pow_nonneg (zero_le_one.trans hS₁) _)
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ n).trans hx


/-- The central branch only needs the quantitative estimates premise. Its
hypothesis supplies the centre and the reference already chosen on this branch. -/
theorem central_conditional
    (estimates : SpKernelEstimatesSpec.estimatesStatement.{w,u,v}) :
    SpKernelCentralSpec.centralStatement.{w,u,v} := by
  intro d k m f
  obtain ⟨c, cW, hc, hcpos, hcW, hest⟩ := estimates d k m
  obtain ⟨p, hp, hprod⟩ := list_jet_control.{w,u,v} d k (f + 2)
  let C := fun j => p * (c j + 5) + 1
  refine ⟨C, fun j => by dsimp [C]; positivity, ?_⟩
  intro ι l R A D a H HZ U b ref hd hk hf hA hU hb hStateMono hb0 hcentral
  subst f
  obtain ⟨hcorrection, _⟩ := hest l R A D H U b hd hk hA hU hb hb0
  obtain ⟨_, hfactor, _, hheights⟩ := hb
  have hN := hA.1.1
  let T := fun j => c j * (1 + b 0 + SpScaleSpec.K0 D)
  let M := fun j => b j + T j + (a + (SpScaleSpec.K0 D + 2))
  let target := fun j => C j * (1 + a + b j + SpScaleSpec.K0 D)
  have hT : Monotone T := fun i j hij => Nat.mul_le_mul_right _ (hc hij)
  have hM : Monotone M := fun i j hij =>
    Nat.add_le_add_right (Nat.add_le_add (hStateMono hij) (hT hij)) _
  let W₀ := fun i => (ref i).elim 0 (W A U i)
  let F := fun i t => (ref i).elim 1 (fun e => L₁ A U i e t)
  let good (i : ι) (Z : (R.group i).Algebra) (B : Subgroup (R.group i).G) : Prop :=
    (R.basis i).subgroupHeightAtMost B (logScale R i ^ a) ∧
    (∀ x y : B, x * y = y * x) ∧
    (∀ t : ℝ, (R.group i).exp (t • Z) ∈ B) ∧
    ‖(R.basis i).basis.equivFun ((R.scale i / U i) • Z)‖ ≤ R.scale i ^ HZ ∧
    ‖(R.basis i).basis.equivFun (W₀ i - Z)‖ ≤ logScale R i ^ a ∧
    ∃ e : ↥(A.retained i), ref i = some e ∧
      ∀ x, (R.group i).exp x ∈ A.subgroup i → ⁅Z, x⁆ = 0
  obtain ⟨_, hgeom⟩ := hA.2.1.2
  have hchosen : ∀ᶠ i in l, ∃ Z B, good i Z B := by
    filter_upwards [hcentral, hgeom] with i hi hgeom
    obtain ⟨e, he, Z, B, hZ, hB, hHeight, hAb, hDiff, hSize⟩ := hi
    obtain ⟨_, S, _, _, _, hS, _⟩ := hgeom
    have hm (x : (R.group i).Algebra) : (R.group i).exp x ∈ A.subgroup i ↔ x ∈ S := by
      change (R.group i).exp x ∈ (A.subgroup i : Set (R.group i).G) ↔ _
      rw [hS]
      constructor
      · rintro ⟨y, hy, hxy⟩
        rwa [((Bch.diffeomorphism (R.group i)).1.injective hxy)] at hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    refine ⟨Z, B, hHeight, hAb, ?_, hSize, ?_, e, he, hZ.2⟩
    · intro t
      change (R.group i).exp (t • Z) ∈ (B : Set (R.group i).G)
      rw [hB]
      exact ⟨t • Z, ⟨(hm _).2 (S.smul_mem t ((hm Z).1 hZ.1)),
        fun x hx => by rw [smul_lie, hZ.2 x hx, smul_zero]⟩, rfl⟩
    · simpa only [W₀, he, Option.elim_some] using hDiff
  classical
  have hall (i : ι) : ∃ Z B, (∃ Z' B', good i Z' B') → good i Z B := by
    by_cases hi : ∃ Z B, good i Z B
    · obtain ⟨Z, B, h⟩ := hi
      exact ⟨Z, B, fun _ => h⟩
    · exact ⟨0, ⊥, fun h => (hi h).elim⟩
  choose Z B hZB using hall
  have hdata : ∀ᶠ i in l, good i (Z i) (B i) := hchosen.mono hZB
  let E := fun i t => (R.group i).exp (flowTime R U i t • (W₀ i - Z i))
  let P := fun i t => (List.ofFn fun j => A.factor i j t).prod
  have hF : ControlledWith l R T (fun i (_ : Unit) => F i) := by
    intro Q hQ j
    filter_upwards [hcorrection Q hQ j, hcentral] with i hi hc _ t ht n
    obtain ⟨e, he, _⟩ := hc
    simpa only [F, he, Option.elim_some] using hi e t ht n
  have hE := defect_flow_control hA.1 hU (fun i => W₀ i - Z i)
    (hdata.mono fun _ hi => hi.2.2.2.2.1)
  let factors (i : ι) (n : Fin (A.factorCount + 2)) (t : ℝ) :=
    Fin.snoc (α := fun _ => (R.group i).G)
      (Fin.snoc (α := fun _ => (R.group i).G) (fun j => A.factor i j t) (F i t)) (E i t) n
  have hFactors : ControlledWith l R M factors := by
    have h₁ := enlarge_budget hN (b' := M) (fun j => by dsimp [M]; omega) hfactor
    have h₂ := enlarge_budget hN (b' := M) (fun j => by dsimp [M]; omega) hF
    have h₃ := enlarge_budget hN (b' := M) (fun j => by dsimp [M]; omega) hE
    intro Q hQ j
    filter_upwards [h₁ Q hQ j, h₂ Q hQ j, h₃ Q hQ j] with i h₁ h₂ h₃ n t ht z
    refine Fin.lastCases ?_ (fun n => ?_) n
    · simpa only [factors, Fin.snoc_last] using h₃ () t ht z
    · refine Fin.lastCases ?_ (fun n => ?_) n
      · simpa only [factors, Fin.snoc_castSucc, Fin.snoc_last] using h₂ () t ht z
      · simpa only [factors, Fin.snoc_castSucc] using h₁ n t ht z
  have hbudget (j : ℕ) : p * (1 + b 0 + M j) ≤ target j := by
    have hb₀ : b 0 ≤ b j := hStateMono (Nat.zero_le _)
    let S := 1 + a + b j + SpScaleSpec.K0 D
    have h₁ : T j ≤ c j * S := Nat.mul_le_mul_left _ (by dsimp [S]; omega)
    have h₂ : 1 + b 0 + b j + (a + (SpScaleSpec.K0 D + 2)) ≤ 5 * S := by
      dsimp [S]
      omega
    calc
      _ ≤ p * ((c j + 5) * S) := by
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul]
        dsimp [M]
        omega
      _ ≤ target j := by
        change p * ((c j + 5) * S) ≤ (p * (c j + 5) + 1) * S
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have hprod := enlarge_budget hN hbudget
    (hprod hd hk hN (hheights.mono fun _ h => h.1) hM hFactors)
  refine ⟨fun i => (R.scale i / U i) • Z i, B, fun i t => P i t * F i t * E i t, ?_, ?_, ?_⟩
  · simpa only [factors, List.ofFn_succ_last, List.prod_append, List.prod_singleton,
      Fin.snoc_castSucc, Fin.snoc_last, P] using hprod
  · filter_upwards [hdata, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with i hi hS
    obtain ⟨hHeight, hAb, hExp, hSize, hDiff, e, he, hZ⟩ := hi
    have hbound : logScale R i ^ a ≤ logScale R i ^ target 0 := by
      apply pow_le_pow_right₀ hS
      calc
        a ≤ 1 + a + b 0 + SpScaleSpec.K0 D := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by dsimp [C]; positivity)
    obtain ⟨hRat, V, n, v, hv, hc⟩ := hHeight
    exact ⟨⟨hRat, V, n, v, hv, fun j k => by
      obtain ⟨q, hq, h⟩ := hc j k
      exact ⟨q, hq, h.trans hbound⟩⟩, hAb, fun t => by rw [smul_smul]; exact hExp _,
      hSize, e, Z i, hZ, by simpa only [W₀, he, Option.elim_some] using hDiff.trans hbound, rfl⟩
  · intro Q hQ
    obtain ⟨_, _, hw⟩ := window_scales hA.1 hU hQ (by norm_num : 0 < (1 : ℝ))
    have hsub := SpInterpolate.subgroup_factors l R A U hA
    have hsplit := SpInterpolate.factorization l R A D U hA.1 hU
    filter_upwards [hdata, hA.2.2.2.2.2.2.2, hw, hsub, hsplit] with i hi hstate hw hs hsplit t ht
    obtain ⟨_, _, _, _, _, e, he, hZ⟩ := hi
    have ht₀ : 0 < t := zero_lt_one.trans_le ((hw.2.2.2.2.2.2.2.2 t ht).1)
    have hZW : ⁅Z i, W A U i e⁆ = 0 := hZ _ (by simpa only [one_smul] using (hs e 1).1)
    have htraj := (hstate.2.2.1 t).2
    simpa only [htraj, hsplit e t ht₀, F, E, W₀, he, Option.elim_some, flowTime, P] using
      central_factorization (root_nilpotency R i) hZW (P i t) (L₁ A U i e t)
        (R.scale i / U i) (Real.log (t / R.root i))

end

end LocalUniformity.SpKernelCentral

universe v8_closure_8fe0bb0f8a7b1307_u0 v8_closure_8fe0bb0f8a7b1307_u1 v8_closure_8fe0bb0f8a7b1307_u2
theorem _root_.«LocalUniformity».«SpKernelCentral».«central» : _root_.«LocalUniformity».«SpKernelCentralSpec».«centralStatement».{v8_closure_8fe0bb0f8a7b1307_u0, v8_closure_8fe0bb0f8a7b1307_u1, v8_closure_8fe0bb0f8a7b1307_u2} :=
  @_root_.«LocalUniformity».«SpKernelCentral».«central_conditional».{v8_closure_8fe0bb0f8a7b1307_u0, v8_closure_8fe0bb0f8a7b1307_u1, v8_closure_8fe0bb0f8a7b1307_u2} (@_root_.«LocalUniformity».«SpKernelEstimates».«estimates».{v8_closure_8fe0bb0f8a7b1307_u0, v8_closure_8fe0bb0f8a7b1307_u1, v8_closure_8fe0bb0f8a7b1307_u2})
