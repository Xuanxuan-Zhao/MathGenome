import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernelEstimates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpCommutator
import Mathlib.Tactic.Group
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped BigOperators ContDiff Matrix Topology

namespace LocalUniformity.SpKernelEstimates

open SpInvariantSpec SpInterpolateSpec SpKernelSpec SpGapsSpec SpCommutatorSpec
open SpKernelEstimatesSpec

universe w u v

noncomputable section

open private logArgument logArgument_smooth logArgument_deriv_bound window_scales
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate

/-- The normalized logarithmic time has order-zero size (O(r/U)).
Each positive derivative uses the smaller bound (O_j(1/U)). -/
theorem normalized_time_bounds {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}
    {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U)
    (C : ℝ) (hC : 0 < C) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
      1 ≤ R.radius i ∧ 0 < U i ∧ (U i)⁻¹ ≤ 2 * logScale R i ^ SpScaleSpec.K0 D ∧
      ∀ t ∈ window R i C,
        let τ := fun t => R.scale i / U i * Real.log (t / R.root i)
        ContDiffAt ℝ j τ t ∧
        |iteratedDeriv j τ t| ≤ K * (R.radius i / U i) := by
  obtain ⟨L, hL, hwindow⟩ := window_scales hR hU hC (by norm_num : 0 < (1 : ℝ))
  obtain ⟨K₀, hh⟩ := hR.2.1
  obtain ⟨K₁, hsel⟩ := hU
  let K := L * (j.factorial : ℝ) + max 1 K₁
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hwindow, hh, hsel] with i hwin hi hS
  obtain ⟨_, hupos, _, _, huinv, _, _, hy, hwin⟩ := hwin
  have hr : 1 ≤ R.radius i := hi.1.2.2.2.2.1
  have hN : 0 < R.scale i := zero_lt_one.trans hi.1.2.1
  have hsmall : U i ≤ max 1 K₁ * R.radius i :=
    hS.1.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith))
  refine ⟨hr, hupos, huinv, fun t ht => ?_⟩
  obtain ⟨ht1, htL, hτ⟩ := hwin t ht
  have ht0 := zero_lt_one.trans_le ht1
  let κ := R.scale i / U i
  change ContDiffAt ℝ j (logArgument κ (R.root i)) t ∧
    |iteratedDeriv j (logArgument κ (R.root i)) t| ≤ K * (R.radius i / U i)
  refine ⟨(logArgument_smooth κ hy ht0).of_le (by simp), ?_⟩
  cases j with
  | zero =>
    rw [iteratedDeriv_zero]
    refine hτ.trans ?_
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hupos).2
    simp only [K, Nat.factorial_zero, Nat.cast_one, mul_one, add_mul,
      div_mul_cancel₀ _ hupos.ne']
    linarith
  | succ n =>
    have hκ : |κ| / t ≤ L * (U i)⁻¹ := by
      rw [abs_of_pos (div_pos hN hupos)]
      apply (div_le_iff₀ ht0).2
      rw [div_eq_mul_inv, mul_right_comm]
      exact mul_le_mul_of_nonneg_right htL (by positivity)
    refine (logArgument_deriv_bound κ hy ht1 n).trans ?_
    refine (mul_le_mul_of_nonneg_right hκ (by positivity)).trans ?_
    have hK : L * (n.factorial : ℝ) ≤ K := by
      apply le_add_of_le_of_nonneg ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
        (by linarith)
    rw [div_eq_mul_inv]
    calc
      _ = (L * (n.factorial : ℝ)) * (U i)⁻¹ := by ring
      _ ≤ (K * R.radius i) * (U i)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hK.trans (le_mul_of_one_le_right (by dsimp [K]; positivity) hr)
      _ = _ := by ring


section ScalarControl

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

/-- Scalar analogue of the logarithmic coordinate bounds. -/
def ScalarControlled (R : RootData.{w,u,v} ι) (l : Filter ι) (b : ℕ → ℕ)
    (F : ι → ℝ → ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ j : ℕ, ∀ᶠ i in l, ∀ t ∈ window R i C,
    ContDiffAt ℝ j (F i) t ∧ |iteratedDeriv j (F i) t| ≤ logScale R i ^ b j

theorem scalar_character_time {A : DescentData R} {D : ℕ} {U μ : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U)
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hμ : ∀ᶠ i in l, |μ i| ≤ K₁ * (U i / R.radius i)) :
    ScalarControlled R l (fun _ => 1)
      (fun i t => μ i * (R.scale i / U i * Real.log (t / R.root i))) := by
  intro C hC j
  obtain ⟨K, hK, htime⟩ := normalized_time_bounds hR hU C hC j
  have hlog := (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop (K₁ * K)
  filter_upwards [htime, hμ, hlog] with i hi hμi hlogi
  intro t ht
  obtain ⟨hr, hu, _, htime⟩ := hi
  obtain ⟨hs, hb⟩ := htime t ht
  refine ⟨contDiffAt_const.mul hs, ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul, pow_one]
  calc
    _ ≤ (K₁ * (U i / R.radius i)) * (K * (R.radius i / U i)) :=
      mul_le_mul hμi hb (abs_nonneg _) (by positivity)
    _ = K₁ * K := by
      have hr' : R.radius i ≠ 0 := by linarith
      field_simp
    _ ≤ _ := hlogi

theorem exp_scalar_control {v : (i : ι) → (R.group i).Algebra} {F : ι → ℝ → ℝ}
    {b : ℕ → ℕ} {q : ℕ}
    (hF : ScalarControlled R l b F)
    (hv : ∀ᶠ i in l, ‖(R.basis i).basis.equivFun (v i)‖ ≤ logScale R i ^ q)
    (hS : ∀ᶠ i in l, 0 ≤ logScale R i) :
    ControlledWith l R (fun j => q + b j)
      (fun i (_ : Unit) t => (R.group i).exp (F i t • v i)) := by
  intro C hC j
  filter_upwards [hF C hC j, hv, hS] with i hF hv hS
  intro _ t ht m
  obtain ⟨hsm, hb⟩ := hF t ht
  have hef : (fun s => ChartSpec.logCoords (R.basis i).basis ((R.group i).exp (F i s • v i)) m) =
      fun s => (R.basis i).basis.equivFun (v i) m * F i s := by
    funext s
    unfold ChartSpec.logCoords
    rw [(Bch.diffeomorphism (R.group i)).1, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [hef]
  refine ⟨contDiffAt_const.mul hsm, ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul, pow_add]
  refine mul_le_mul ?_ hb (abs_nonneg _) (by positivity)
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ m).trans hv

theorem linear_log_control {b : ℕ → ℕ} {q : ℕ}
    (hR : IsRootScale l R) (G : (i : ι) → ℝ → (R.group i).G)
    (χ : (i : ι) → (R.group i).Algebra →ₗ[ℝ] ℝ)
    (hG : ControlledWith l R b (fun i (_ : Unit) => G i))
    (hχ : ∀ᶠ i in l, ∀ m, |χ i ((R.basis i).basis m)| ≤ logScale R i ^ q) :
    ScalarControlled R l (fun j => q + b j + 1)
      (fun i t => χ i ((R.group i).log (G i t))) := by
  intro C hC j
  have hlog := (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop (max 1 (R.dimension : ℝ))
  filter_upwards [hG C hC j, hχ, hlog] with i hG hχ hS
  intro t ht
  let f := fun m s => ChartSpec.logCoords (R.basis i).basis (G i s) m
  let a := fun m => χ i ((R.basis i).basis m)
  have hF : (fun s => χ i ((R.group i).log (G i s))) = fun s => ∑ m, a m * f m s := by
    funext s
    have h := congrArg (χ i) ((R.basis i).basis.sum_repr ((R.group i).log (G i s))).symm
    simpa only [map_sum, map_smul, smul_eq_mul, a, f, ChartSpec.logCoords, mul_comm] using h
  have hdiff : ∀ m, ContDiffAt ℝ j (fun s => a m * f m s) t :=
    fun m => contDiffAt_const.mul (hG () t ht m).1
  rw [hF]
  refine ⟨ContDiffAt.sum fun m _ => hdiff m, ?_⟩
  rw [iteratedDeriv_fun_sum fun m _ => hdiff m]
  have hS₁ : (0 : ℝ) ≤ logScale R i := zero_le_one.trans ((le_max_left ..).trans hS)
  have hterm (m : Fin R.dimension) :
      |iteratedDeriv j (fun s => a m * f m s) t| ≤ logScale R i ^ (q + b j) := by
    rw [iteratedDeriv_const_mul_field, abs_mul, pow_add]
    exact mul_le_mul (hχ m) (hG () t ht m).2 (abs_nonneg _) (by positivity)
  rw [← Real.norm_eq_abs, pow_succ]
  calc
    _ ≤ ∑ m, ‖iteratedDeriv j (fun s => a m * f m s) t‖ := norm_sum_le _ _
    _ ≤ ∑ _m : Fin R.dimension, logScale R i ^ (q + b j) := by
      apply Finset.sum_le_sum
      intro m _
      simpa only [Real.norm_eq_abs] using hterm m
    _ = logScale R i ^ (q + b j) * (R.dimension : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right ..).trans hS) (by positivity)



end ScalarControl

/-- A scalar product costs only the usual finite Leibniz factor for a fixed
derivative order. The bounds on lower jets may include order zero. -/
theorem jet_product_bound {f g : ℝ → ℝ} {t : ℝ} {j : ℕ} {P Q : ℝ}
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
theorem polynomial_substitution_jet_bound {I : Type} [Fintype I]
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


section GroupControl

open private fromCoords_repr rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
open private root_nilpotency from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate
open private logCoords_inv iteratedDeriv_dilate from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInvariant

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι} {J : ι → Type*}

/-- Quantitative BCH closure for a product of controlled left factors. -/
theorem controlled_mul (d s : ℕ) :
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

theorem controlled_inv {b : ℕ → ℕ} {F : (i : ι) → J i → ℝ → (R.group i).G}
    (hF : ControlledWith l R b F) :
    ControlledWith l R b (fun i a t => (F i a t)⁻¹) := by
  intro C hC j
  filter_upwards [hF C hC j] with i hi
  intro a t ht m
  simp only [logCoords_inv]
  exact ⟨(hi a t ht m).1.neg, by simpa only [iteratedDeriv_fun_neg, abs_neg] using (hi a t ht m).2⟩


theorem controlled_dilate {b : ℕ → ℕ} {F : (i : ι) → J i → ℝ → (R.group i).G}
    (hF : ControlledWith l R b F) (hR : Tendsto R.scale l atTop)
    (δ : (i : ι) → J i → ℝ)
    (hδ : ∀ C : ℝ, 0 < C → ∃ K C' : ℝ, 0 < K ∧ 0 < C' ∧ ∀ᶠ i in l,
      ∀ a : J i, |δ i a| ≤ K ∧ ∀ t ∈ window R i C, δ i a * t ∈ window R i C') :
    ControlledWith l R (fun j => b j + 1) (fun i a t => F i a (δ i a * t)) := by
  intro C hC j
  obtain ⟨K, C', hK, hC', hwin⟩ := hδ C hC
  have hlog : ∀ᶠ i in l, max 1 (K ^ j) ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hR).eventually_ge_atTop _
  filter_upwards [hF C' hC' j, hwin, hlog] with i hi hwin hS
  intro a t ht m
  let f := fun s => ChartSpec.logCoords (R.basis i).basis (F i a s) m
  have h := hi a (δ i a * t) ((hwin a).2 t ht) m
  have hS₀ : 0 ≤ logScale R i := zero_le_one.trans ((le_max_left ..).trans hS)
  refine ⟨h.1.comp t (contDiffAt_const.mul contDiffAt_id), ?_⟩
  change |iteratedDeriv j (fun s => f (δ i a * s)) t| ≤ _
  rw [iteratedDeriv_dilate, abs_mul, abs_pow, pow_succ, mul_comm (logScale R i ^ b j)]
  exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) (hwin a).1 j).trans
    ((le_max_right ..).trans hS)) h.2 (abs_nonneg _) hS₀

end GroupControl

section QuantitativeInterpolation

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

open private logCoords_mul_bound sample_in_window root_nilpotency from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate

theorem controlledWith_mono {J : ι → Type*} {b b' : ℕ → ℕ}
    {g : (i : ι) → J i → ℝ → (R.group i).G}
    (hN : Tendsto R.scale l atTop) (hb : ∀ j, b j ≤ b' j)
    (hg : ControlledWith l R b g) : ControlledWith l R b' g := by
  intro C hC j
  filter_upwards [hg C hC j, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with
    i hi hS a t ht m
  exact ⟨(hi a t ht m).1, (hi a t ht m).2.trans (pow_le_pow_right₀ hS (hb j))⟩

theorem controlledWith_controlled {J : ι → Type*} {b : ℕ → ℕ}
    {g : (i : ι) → J i → ℝ → (R.group i).G} (hg : ControlledWith l R b g) :
    Controlled l R g := fun C hC j => ⟨b j, hg C hC j⟩

/-- Errors evaluated at a fixed number of iterates stay within one enlargement
of the root window and use the original order-zero budget. -/
theorem sampledError_bound {A : DescentData R} {D b : ℕ} {U : ι → ℝ}
    {B : ℕ → ℕ} (hb : B 0 ≤ b)
    (hR : IsRootScale l R) (hU : IsSelected l A D U)
    (hE : ControlledWith l R B (fun i (e : ↥(A.retained i)) => A.error i e)) (q : ℕ) :
    ∀ᶠ i in l, ∀ (e : ↥(A.retained i)) (j : ℕ), j ≤ q →
      ‖ChartSpec.logCoords (R.basis i).basis
        (A.error i e (R.root i * Real.exp (U i / R.scale i * ((j : ℝ) * sigma A U i e))))‖ ≤
        logScale R i ^ b := by
  obtain ⟨K, hK, hwin⟩ := sample_in_window hR hU q
  have hS := (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop 1
  filter_upwards [hE K hK 0, hwin, hS] with i he hw hSi
  intro e j hj
  apply (pi_norm_le_iff_of_nonneg (pow_nonneg (zero_le_one.trans hSi) b)).2
  intro m
  have h := (he e _ (hw e j hj) m).2.trans (pow_le_pow_right₀ hSi hb)
  simpa only [iteratedDeriv_zero, Real.norm_eq_abs, Function.comp_apply, logScale] using h

/-- The BCH bound iterated at the diagonal sample points. The exponent grows by
a structural factor for each sample, independently of the original exponent. -/
theorem diagonalSample_bound (d k : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧
      ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}
        {A : DescentData R} {D m H : ℕ} {U : ι → ℝ} {b : ℕ → ℕ},
        R.dimension = d → R.filtrationDegree = k →
        IsDescentState l R A → IsSelected l A D U →
        StateBounds l R A b m H → 1 ≤ b 0 →
        ∀ q : ℕ, ∀ᶠ i in l, ∀ (e : ↥(A.retained i)) (j : ℕ), j ≤ q →
          ‖ChartSpec.logCoords (R.basis i).basis (L₀ A U i e ((j : ℝ) * sigma A U i e))‖ ≤
            logScale R i ^ (b 0 * c ^ q) := by
  obtain ⟨c, hmul⟩ := logCoords_mul_bound.{u,v} d k
  refine ⟨max 1 c, le_max_left .., ?_⟩
  intro ι R l A D m H U b hd hk hA hU hB hb q
  subst d
  subst k
  have hiter := SpInterpolate.exact_iteration l R A D U hA hU
  have hLarge := (Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop (R.dimension + 2 : ℝ)
  induction q with
  | zero =>
    filter_upwards [hB.2.2.2, hiter] with i hB hi e j hj
    have : j = 0 := by omega
    subst j
    simpa only [hi e 0, iteratedError, one_mul, pow_zero, mul_one] using hB.2.2
  | succ q ih =>
    filter_upwards [ih, hB.2.2.2, hiter, hLarge,
      sampledError_bound (b := b 0) le_rfl hA.1 hU hB.2.2.1 q] with i hi hB he hS hErr
    let a := b 0 * max 1 c ^ q
    have ha : b 0 ≤ a := Nat.le_mul_of_pos_right _ (by positivity)
    have hS₁ : 1 ≤ logScale R i := by
      change (R.dimension + 2 : ℝ) ≤ logScale R i at hS
      linarith [Nat.cast_nonneg (α := ℝ) R.dimension]
    have hExp : a ≤ b 0 * max 1 c ^ (q + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    intro e j hj
    by_cases hj' : j ≤ q
    · exact (hi e j hj').trans (pow_le_pow_right₀ hS₁ hExp)
    have heq : j = q + 1 := by omega
    subst j
    let x := A.error i e (R.root i * Real.exp (U i / R.scale i * ((q : ℝ) * sigma A U i e)))
    let y := L₀ A U i e ((q : ℝ) * sigma A U i e)
    have hprod : L₀ A U i e (((q + 1 : ℕ) : ℝ) * sigma A U i e) = x * y := by
      rw [he e (q + 1)]
      unfold x y
      rw [he e q, iteratedError, mul_assoc]
    rw [hprod]
    change (R.dimension + 2 : ℝ) ≤ logScale R i at hS
    have hdQ : (R.dimension + 2 : ℝ) ≤ logScale R i ^ a :=
      hS.trans (by simpa only [pow_one] using pow_le_pow_right₀ hS₁ (hb.trans ha))
    have hRat : (R.basis i).structureConstantsHeightAtMost (logScale R i ^ a) := by
      intro j k m
      obtain ⟨q, hq, hqB⟩ := hB.1 j k m
      exact ⟨q, hq, hqB.trans (pow_le_pow_right₀ hS₁ ha)⟩
    have hh := hmul (R.group i) (R.basis i).basis x y _ hdQ (root_nilpotency R i)
      hRat ((hErr e q le_rfl).trans (pow_le_pow_right₀ hS₁ ha)) (hi e q le_rfl)
    rw [← pow_mul] at hh
    refine hh.trans (pow_le_pow_right₀ hS₁ ?_)
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (le_max_right ..)

end QuantitativeInterpolation

section InterpolationBudget

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

open private exponentialPolynomial_jet rescale_exponentialPolynomial norm_derivative_comp_at
  logArgument logArgument_smooth logArgument_deriv_bound window_scales
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate

/-- Translate the scalar sampling bound into a fixed exponent for each jet,
keeping the full cost of the selected scale explicitly. -/
theorem controlledInterpolation {A : DescentData R} {D J M b : ℕ} {U : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U)
    (hPoly : ∀ᶠ i in l, ∀ e (m : Fin R.dimension),
      ExponentialPolynomial J M (U i / R.scale i)
        (fun x => ChartSpec.logCoords (R.basis i).basis (L₀ A U i e x) m))
    (hSample : ∀ᶠ i in l, ∀ e (j : ℕ), j < (M + 1) * (J + 1) →
      ‖ChartSpec.logCoords (R.basis i).basis (L₀ A U i e ((j : ℝ) * sigma A U i e))‖ ≤
        logScale R i ^ b) :
    ControlledWith l R
      (fun j => b + (SpScaleSpec.K0 D + 2) * ((M + 1) * (J + 1) - 1) +
        (SpScaleSpec.K0 D + 1) * j + 1) (L₁ A U) := by
  intro C hC j
  obtain ⟨η, hη, hScalar⟩ := SpInterpolate.scalar_interpolation J M
  obtain ⟨K, hK, hwindow⟩ := window_scales hR hU hC hη
  obtain ⟨K₀, hsel⟩ := hU
  choose F hFpos hF using hScalar
  let F₀ := ∑ a : Fin (j + 1), F a
  have hF₀ (a : ℕ) (ha : a ≤ j) : F a ≤ F₀ :=
    Finset.single_le_sum (f := fun a : Fin (j + 1) => F a) (fun i _ => (hFpos i).le)
      (Finset.mem_univ ⟨a, Nat.lt_succ_of_le ha⟩)
  let n := b + (SpScaleSpec.K0 D + 2) * ((M + 1) * (J + 1) - 1)
  let k := SpScaleSpec.K0 D + 1
  have hlarge := (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop
    (max (2 * K * (j.factorial : ℝ)) ((j.factorial : ℝ) * F₀))
  filter_upwards [hPoly, hSample, hwindow, hsel, hlarge, hR.1.eventually_ge_atTop (1 : ℝ)]
    with i hp hs hw hsel hl hN
  have hN : 0 < R.scale i := zero_lt_one.trans_le hN
  obtain ⟨hS, hposU, hP, hP', hUinv, hδ, hδP, hy, hw⟩ := hw
  intro e t ht m
  let f := fun x => ChartSpec.logCoords (R.basis i).basis (L₀ A U i e x) m
  let κ := R.scale i / U i
  let P := 1 + K * R.radius i / U i
  let τ := logArgument κ (R.root i)
  let S := logScale R i
  change 1 ≤ S at hS
  change P ≤ S ^ (SpScaleSpec.K0 D + 2) at hP'
  change max (2 * K * (j.factorial : ℝ)) ((j.factorial : ℝ) * F₀) ≤ S at hl
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  let σ := sigma A U i e
  have hσ : 1 ≤ σ := (hsel.2 e).1
  have hσ₂ : σ ≤ 2 := (hsel.2 e).2
  obtain ⟨ht₁, htK, hx⟩ := hw t ht
  have ht₀ := zero_lt_one.trans_le ht₁
  have hf := hp e m
  have hfsm := (exponentialPolynomial_jet hf).1
  have hg := rescale_exponentialPolynomial hf σ
  have hδ₁ : |σ * (U i / R.scale i)| ≤ 2 * (U i / R.scale i) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hσ₂ (by positivity)
  have hx' : |τ t / σ| ≤ P := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hσ)]
    exact (div_le_self (abs_nonneg _) hσ).trans hx
  have houter (a : ℕ) (ha : a ≤ j) : |iteratedDeriv a f (τ t)| ≤ F₀ * S ^ n := by
    have hbnd := hF a (σ * (U i / R.scale i)) (S ^ b) P _ (hδ₁.trans hδ)
      (by positivity) hP ((mul_le_mul_of_nonneg_right hδ₁ (zero_le_one.trans hP)).trans hδP)
      hg (fun z hz => by
        rw [mul_comm σ]
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm _ m).trans (hs e z hz)) (τ t / σ) hx'
    have hsc := congrFun (iteratedDeriv_comp_const_mul
      (hfsm.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl a).le) σ) (τ t / σ)
    have hxσ : σ * (τ t / σ) = τ t := by field_simp
    rw [hsc, hxσ, abs_mul, abs_of_pos (pow_pos (zero_lt_one.trans_le hσ) _)] at hbnd
    refine (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hσ)).trans (hbnd.trans ?_)
    unfold n
    rw [pow_add, pow_mul]
    have hout : 0 ≤ F₀ := (hFpos a).le.trans (hF₀ a ha)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hF₀ a ha) (by positivity))
      (pow_le_pow_left₀ (zero_le_one.trans hP) hP' _) (by positivity)
      (mul_nonneg hout (by positivity))).trans (by rw [mul_assoc])
  have hinner (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ j) :
      |iteratedDeriv a τ t| ≤ (S ^ k) ^ a := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have ha'' : (a.factorial : ℝ) ≤ j.factorial := by
      exact_mod_cast Nat.factorial_le (by omega : a ≤ j)
    have hdiv : |κ| / t ≤ K * (U i)⁻¹ := by
      rw [abs_of_pos (div_pos hN hposU)]
      apply (div_le_iff₀ ht₀).2
      rw [div_eq_mul_inv, mul_right_comm]
      exact mul_le_mul_of_nonneg_right htK (inv_nonneg.2 hposU.le)
    calc
      _ ≤ |κ| / t * (a.factorial : ℝ) := logArgument_deriv_bound κ hy ht₁ a
      _ ≤ (K * (2 * S ^ SpScaleSpec.K0 D)) * (j.factorial : ℝ) :=
        mul_le_mul (hdiv.trans (mul_le_mul_of_nonneg_left hUinv (zero_le_one.trans hK))) ha''
          (by positivity) (by positivity)
      _ ≤ S ^ k := by
        unfold k
        rw [pow_succ]
        convert mul_le_mul_of_nonneg_left ((le_max_left ..).trans hl)
          (pow_nonneg (zero_le_one.trans hS) (SpScaleSpec.K0 D)) using 1; ring
      _ ≤ _ := by
        simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ hS : 1 ≤ S ^ k) ha
  have hτ : ContDiffOn ℝ ∞ τ (Set.Ioi 0) :=
    fun s hs => (logArgument_smooth κ hy hs).contDiffWithinAt
  change ContDiffAt ℝ j (fun s => f (τ s)) t ∧ _
  refine ⟨(hfsm.contDiffAt.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j).le).comp t
    ((logArgument_smooth κ hy ht₀).of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j).le), ?_⟩
  refine (norm_derivative_comp_at ht₀ hfsm hτ (F₀ * S ^ n) (S ^ k) houter hinner).trans ?_
  change _ ≤ S ^ (n + k * j + 1)
  calc
    _ = S ^ n * (S ^ k) ^ j * ((j.factorial : ℝ) * F₀) := by ring
    _ ≤ S ^ n * (S ^ k) ^ j * S :=
      mul_le_mul_of_nonneg_left ((le_max_right ..).trans hl) (by positivity)
    _ = S ^ (n + k * j + 1) := by rw [pow_succ S (n + k * j), pow_add S n, pow_mul S k j]

end InterpolationBudget

section HeightEnvelopes

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

/-- Any fixed logarithmic power is absorbed by one power of the real scale.
The power of the real scale can therefore be fixed before the height budget. -/
theorem eventually_logPower_le_scale (hN : Tendsto R.scale l atTop) (b : ℕ) :
    ∀ᶠ i in l, logScale R i ^ b ≤ R.scale i := by
  have h := ((isLittleO_log_rpow_rpow_atTop (b : ℝ)
    (s := 1) (by norm_num)).comp_tendsto hN).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 0,
    hN.eventually_ge_atTop 0] with i hi hS hN
  change 0 ≤ Real.log (R.scale i) at hS
  simpa only [Function.comp_apply, Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hS b), abs_of_nonneg hN, one_mul, logScale] using hi

theorem heightEnvelope (d C : ℕ) :
    ∃ c : ℕ, ∀ (S : ℝ) (b M : ℕ), max 2 (d + 2 : ℝ) ≤ S →
      1 ≤ M → (M : ℝ) ≤ 2 * S ^ b →
      (GridsSpec.budget d M C : ℝ) ≤ S ^ (c * (1 + b)) := by
  refine ⟨2 * (d + 2) ^ (3 * C), ?_⟩
  intro S b M hS hM hMS
  have hS₁ : 1 ≤ S := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left ..).trans hS)
  have hS₂ : (d + 2 : ℝ) ≤ S := (le_max_right ..).trans hS
  have hbound : (d + 2 : ℝ) * (M : ℝ) ≤ S ^ (2 * (1 + b)) := by
    calc
      _ ≤ S * (2 * S ^ b) := mul_le_mul hS₂ hMS (by positivity) (by linarith)
      _ ≤ S * (S * S ^ b) := by gcongr; exact (le_max_left ..).trans hS
      _ = S ^ (2 + b) := by rw [pow_add, pow_two]; ring
      _ ≤ _ := pow_le_pow_right₀ hS₁ (by omega)
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  push_cast
  calc
    _ ≤ (S ^ (2 * (1 + b))) ^ ((d + 2) ^ (3 * C)) :=
      pow_le_pow_left₀ (by positivity) hbound _
    _ = _ := by rw [← pow_mul]; congr 1; ring

end HeightEnvelopes

section DirectionSize

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

open private root_nilpotency sample_in_window logCoords_mul_bound logCoords_inv_norm
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate
open private eventually_radius_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInvariant

set_option maxHeartbeats 600000 in
/-- Evaluate the unshifted ordinary polynomial using its original coefficients. -/
theorem logPolynomial_eval_bound {m H p : ℕ} {g : (i : ι) → ℝ → (R.group i).G}
    (hN : Tendsto R.scale l atTop) (hg : LogPolynomialWith l R m H g) :
    ∀ᶠ i in l, ∀ t : ℝ, |t| ≤ R.scale i ^ p →
      ‖ChartSpec.logCoords (R.basis i).basis (g i t)‖ ≤ R.scale i ^ (p * m + H + 1) := by
  filter_upwards [hg, hN.eventually_ge_atTop (m + 1 : ℝ)] with i ⟨X, hX, hpoly⟩ hN t ht
  have hN₁ : 1 ≤ R.scale i := by linarith [Nat.cast_nonneg (α := ℝ) m]
  change ‖(R.basis i).basis.equivFun ((R.group i).log (g i t))‖ ≤ _
  rw [hpoly, map_sum]
  calc
    _ ≤ ∑ j : Fin (m + 1), ‖(R.basis i).basis.equivFun (t ^ (j : ℕ) • X j)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (m + 1), R.scale i ^ (p * m + H) := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_pow, pow_add, pow_mul]
      have htj := (pow_le_pow_left₀ (abs_nonneg _) ht (j : ℕ)).trans
        (pow_le_pow_right₀ (one_le_pow₀ hN₁) (Nat.lt_succ_iff.mp j.isLt))
      exact mul_le_mul htj (hX j) (norm_nonneg _) (by positivity)
    _ = (m + 1 : ℝ) * R.scale i ^ (p * m + H) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [pow_succ, mul_comm (m + 1 : ℝ)]
      exact mul_le_mul_of_nonneg_left hN (by positivity)

set_option maxHeartbeats 800000 in
theorem directionSize_bound (d k m : ℕ) :
    ∃ c : ℕ, ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}
      {A : DescentData R} {D H : ℕ} {U : ι → ℝ} {b : ℕ → ℕ},
      R.dimension = d → R.filtrationDegree = k →
      IsDescentState l R A → IsSelected l A D U → StateBounds l R A b m H →
      ∀ᶠ i in l, ∀ e : ↥(A.retained i),
        ‖(R.basis i).basis.equivFun (W A U i e)‖ ≤ R.scale i ^ (c * (1 + H)) := by
  obtain ⟨c, hmul⟩ := logCoords_mul_bound.{u,v} d k
  let c₀ := max 1 c
  refine ⟨c₀ * c₀ * (2 * m + 1), ?_⟩
  intro ι R l A D H U b hd hk hA hU hb
  subst d
  subst k
  obtain ⟨L, hL, hsample⟩ := sample_in_window hA.1 hU 1
  obtain ⟨K, hroot⟩ := hA.1.2.1
  have herror := sampledError_bound (b := b 0) le_rfl hA.1 hU hb.2.2.1 0
  obtain ⟨_, hsel⟩ := hU
  have hs := eventually_logPower_le_scale hA.1.1 (b 0)
  have hLarge := hA.1.1.eventually_ge_atTop
    (max (R.dimension + 2 : ℝ) (K + L))
  filter_upwards [hroot, hsel, hsample, herror, hs, hLarge, hb.2.2.2,
    logPolynomial_eval_bound (p := 2) hA.1.1 hb.1, eventually_radius_le hA.1 1 zero_le_one,
    hA.2.2.2.2.2.2.2] with i hroot hsel hsample herror hs hlarge hB hP hr hrec e
  let N := R.scale i
  let B := (R.basis i).basis
  let a := 2 * m + H + 1
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hN := hroot.1.2.1
  have hN₁ : 1 ≤ N := hN.le
  have hN₀ : 0 < N := zero_lt_one.trans hN
  have hy : 0 < R.root i :=
    (div_pos hN₀ (zero_lt_one.trans_le hroot.1.1)).trans_le hroot.2.1
  let t₁ := R.root i * Real.exp (U i / R.scale i * sigma A U i e)
  have ht₁ : |t₁ - R.root i| ≤ L * R.radius i := by simpa [t₁, window] using hsample e 1 le_rfl
  have ht : |t₁| ≤ N ^ 2 := by
    calc
      _ ≤ |t₁ - R.root i| + |R.root i| := by
        simpa only [sub_add_cancel] using abs_add_le (t₁ - R.root i) (R.root i)
      _ ≤ L * R.radius i + K * N := add_le_add ht₁ (by rw [abs_of_pos hy]; exact hroot.2.2)
      _ ≤ L * N + K * N := add_le_add_left
        (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hr) hL.le) _
      _ ≤ N ^ 2 := by
        rw [← add_mul, pow_two]
        exact mul_le_mul_of_nonneg_right ((add_comm K L ▸ (le_max_right ..).trans hlarge)) hN₀.le
  let x := (A.g i (R.root i))⁻¹
  let y := (A.error i e (R.root i))⁻¹
  let z := A.g i t₁
  have hNσ : 1 ≤ sigma A U i e := (hsel.2 e).1
  have hU : 0 < U i :=
    (div_pos (Real.rpow_pos_of_pos (Real.log_pos hN) _) (by norm_num)).trans_le hsel.1.2.2.1
  have hγ : (x * y) * z = A.latticeConstant i e := by
    have hh := ((hrec.2.2.2 e e.property).2 (R.root i)).2
    have hdil : dilation R i (A.center i) (A.sign i) e =
        Real.exp (U i / R.scale i * sigma A U i e) := by
      unfold dilation sigma normalizedGap
      congr 1
      field_simp
    rw [hdil, mul_comm (Real.exp _)] at hh
    unfold x y z t₁
    rw [hh]
    group
  have hx : ‖ChartSpec.logCoords B x‖ ≤ N := by
    dsimp only [x]
    rw [logCoords_inv_norm i]
    exact hB.2.2.trans hs
  have hy₁ : ‖ChartSpec.logCoords B y‖ ≤ N := by
    dsimp only [y]
    rw [logCoords_inv_norm i]
    exact (by simpa using herror e 0 le_rfl :
      ‖ChartSpec.logCoords B (A.error i e (R.root i))‖ ≤ _).trans hs
  have hlift (n : ℕ) (hn : 1 ≤ n) : N ≤ N ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ hN₁ hn
  have hmul' (n : ℕ) (hn : 1 ≤ n) (g g' : (R.group i).G)
      (hg : ‖ChartSpec.logCoords B g‖ ≤ N ^ n) (hg' : ‖ChartSpec.logCoords B g'‖ ≤ N ^ n) :
      ‖ChartSpec.logCoords B (g * g')‖ ≤ N ^ (n * c₀) := by
    rw [pow_mul]
    refine (hmul (R.group i) B g g' _ ((le_max_left ..).trans (hlarge.trans (hlift n hn)))
      (root_nilpotency R i) ?_ hg hg').trans (pow_le_pow_right₀ (one_le_pow₀ hN₁) (le_max_right ..))
    intro j k m
    obtain ⟨q, hq, hq₀⟩ := hB.1 j k m
    exact ⟨q, hq, hq₀.trans (hs.trans (hlift n hn))⟩
  have hac : a ≤ a * c₀ := Nat.le_mul_of_pos_right _ (by dsimp [c₀]; positivity)
  have hh := hmul' (a * c₀) (ha.trans hac) (x * y) z
    (hmul' a ha x y (hx.trans (hlift a ha)) (hy₁.trans (hlift a ha)))
    ((hP t₁ ht).trans (pow_le_pow_right₀ hN₁ hac))
  rw [hγ] at hh
  rw [W, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ((mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hNσ)).trans hh).trans
    (pow_le_pow_right₀ hN₁ ?_)
  have ha' : a ≤ (2 * m + 1) * (1 + H) := by dsimp [a]; nlinarith
  calc
    a * c₀ * c₀ ≤ ((2 * m + 1) * (1 + H)) * c₀ * c₀ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha')
    _ = _ := by ring

end DirectionSize

section InterpolationDegrees

open MvPolynomial

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

open private root_nilpotency substitution_degree eval_exponentialPolynomial
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate
open private fromCoords_repr from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

/-- Substitute polynomial coordinates into the universal multiplication
polynomial. This records degrees in the two variables before the specialization
to time and the exponential of time. -/
theorem bch_substitute_two {N : NilpotentLieGroup.{u,v}} {d p ℓ : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (Q : MvPolynomial (Fin 2 × Fin d) ℚ)
    (hQ : Q.totalDegree ≤ p) (m : Fin d)
    (heval : ∀ z : Fin 2 × Fin d → ℝ,
      ChartSpec.logCoords B
        (N.exp (ChartSpec.fromCoords B (fun j => z (0, j))) *
         N.exp (ChartSpec.fromCoords B (fun j => z (1, j)))) m = ChartSpec.eval Q z)
    (F : Fin 2 × Fin d → MvPolynomial (Fin 2) ℝ) (hF : ∀ a, (F a).totalDegree ≤ ℓ) :
    ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ ℓ * p ∧
      ∀ (z : Fin 2 → ℝ) (g g' : N.G),
        (∀ j, eval z (F (0, j)) = ChartSpec.logCoords B g j) →
        (∀ j, eval z (F (1, j)) = ChartSpec.logCoords B g' j) →
        ChartSpec.logCoords B (g * g') m = eval z q := by
  let q := eval₂ (MvPolynomial.C.comp (Rat.castHom ℝ)) F Q
  refine ⟨q, (substitution_degree _ _ _ hF).trans (Nat.mul_le_mul_left _ hQ), ?_⟩
  intro z g g' hg hg'
  let v := fun j => eval z (F j)
  have hq : eval z q = ChartSpec.eval Q v := by
    unfold q ChartSpec.eval v
    change eval₂Hom (RingHom.id ℝ) z (eval₂ _ _ _) = _
    rw [eval₂_comp_left]
    congr 1
    ext r
    simp
  have hb (g : N.G) : ChartSpec.fromCoords B (ChartSpec.logCoords B g) = N.log g :=
    fromCoords_repr B _
  rw [hq, ← heval v, show (fun j => v (0, j)) = ChartSpec.logCoords B g from funext hg,
    show (fun j => v (1, j)) = ChartSpec.logCoords B g' from funext hg', hb, hb,
    (Bch.diffeomorphism N).2.1, (Bch.diffeomorphism N).2.1]

theorem interpolationDegrees (k m : ℕ) :
    ∃ J : ℕ, ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι} {A : DescentData R}
      (U : ι → ℝ) (b H : ℕ), R.filtrationDegree = k → Tendsto R.scale l atTop →
      LogPolynomialWith l R m H A.g →
      (∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b)) →
      ∀ᶠ i in l, ∀ e (j : Fin R.dimension),
        ExponentialPolynomial J J (U i / R.scale i)
          (fun x => ChartSpec.logCoords (R.basis i).basis (L₀ A U i e x) j) := by
  obtain ⟨p, C, hmul⟩ := Chart.multiplication.{u,v} k
  refine ⟨max 1 m * p, ?_⟩
  intro ι R l A U b H hk hN hpoly hrat
  subst k
  filter_upwards [hpoly, hrat, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with
    i ⟨X, _, hX⟩ hr hS e j
  let B := (R.basis i).basis
  let N := R.group i
  let M := ⌈logScale R i ^ b⌉₊
  have hS : 1 ≤ logScale R i := hS
  have hM : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by positivity)
  have hRat : ChartSpec.RationalBasis B M := by
    intro j k m
    obtain ⟨q, hq, hq₀⟩ := hr j k m
    exact ⟨q, hq, hq₀.trans (Nat.le_ceil _)⟩
  obtain ⟨Q, hQ, _, _, heval, _⟩ := (hmul N R.dimension M B (root_nilpotency R i) hM hRat).1
  let f₀ (a : Fin R.dimension) : MvPolynomial (Fin 2) ℝ :=
    ∑ j : Fin (m + 1), MvPolynomial.C (R.root i ^ (j : ℕ) * B.repr (X j) a) *
      MvPolynomial.X 1 ^ (j : ℕ)
  let f₁ (a : Fin R.dimension) : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (-B.repr (W A U i e) a) * MvPolynomial.X 0
  let F (a : Fin 2 × Fin R.dimension) := Fin.cases (motive := fun _ => MvPolynomial (Fin 2) ℝ) (f₀ a.2) (fun _ => f₁ a.2) a.1
  have hF (a : Fin 2 × Fin R.dimension) : (F a).totalDegree ≤ max 1 m := by
    rcases a with ⟨n, a⟩
    fin_cases n
    · change (f₀ a).totalDegree ≤ _
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, totalDegree_X_pow]
      exact (Nat.lt_succ_iff.mp j.isLt).trans (le_max_right ..)
    · exact (totalDegree_mul _ _).trans (by simpa using (le_max_left 1 m))
  obtain ⟨q, hq, he⟩ := bch_substitute_two B (Q j) (hQ j) j (fun z => heval z j) F hF
  have heq (x : ℝ) : ChartSpec.logCoords B (L₀ A U i e x) j =
      eval (Fin.cases x (fun _ => Real.exp (U i / R.scale i * x))) q := by
    let y := Real.exp (U i / R.scale i * x)
    let z : Fin 2 → ℝ := Fin.cases x (fun _ => y)
    change ChartSpec.logCoords B (A.g i (R.root i * y) *
      N.exp ((-x) • W A U i e)) j = eval z q
    apply he
    · intro a
      change eval z (f₀ a) = B.repr (N.log (A.g i (R.root i * y))) a
      rw [hX]
      simp only [f₀, map_sum, map_mul, map_pow, eval_C, eval_X, map_smul,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_pow]
      exact Finset.sum_congr rfl fun j _ => by change _ * y ^ _ = _; ring
    · intro a
      change eval z (f₁ a) = B.repr (N.log (N.exp ((-x) • W A U i e))) a
      rw [(Bch.diffeomorphism N).1]
      simp [f₁, z, mul_comm]
  rw [funext heq]
  exact eval_exponentialPolynomial q _ hq (U i / R.scale i)

end InterpolationDegrees

section Assembly

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

theorem controlledBy_relabel {I J : ι → Type*} {b : ℕ → ℕ}
    {F : (i : ι) → I i → ℝ → (R.group i).G}
    (hF : ControlledWith l R b F) (label : (i : ι) → J i → I i) :
    ControlledWith l R b (fun i j => F i (label i j)) := by
  intro C hC j
  exact (hF C hC j).mono fun i hi u => hi (label i u)

open private root_nilpotency from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate

/-- A bounded list product uses a structural number of applications of BCH. -/
theorem controlledListProduct (d k f : ℕ) :
    ∃ c : ℕ, ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}
      {a : ℕ} {b : ℕ → ℕ} {F : (i : ι) → Fin f → ℝ → (R.group i).G},
      R.dimension = d → R.filtrationDegree = k → Tendsto R.scale l atTop →
      (∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (logScale R i ^ a)) →
      Monotone b → ControlledWith l R b F →
      ControlledWith l R (fun j => c * (1 + a + b j))
        (fun i (_ : Unit) t => (List.ofFn (fun n => F i n t)).prod) := by
  obtain ⟨D, E, hmul⟩ := controlled_mul.{w,u,v} d k
  induction f with
  | zero =>
    refine ⟨1, ?_⟩
    intro ι R l a b F hd hk hN hHeight hMono hF C hC j
    filter_upwards [(Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 0] with i hi u t₀ ht m
    have heq : (fun s => ChartSpec.logCoords (R.basis i).basis
        ((List.ofFn (fun n => F i n s)).prod) m) = fun _ => (0 : ℝ) := by
      funext t
      have h₁ : (R.group i).log 1 = 0 :=
        (congrArg (R.group i).log (ExpDerivative.exponential (R.group i)).1.1).symm.trans
          ((Bch.diffeomorphism (R.group i)).1 0)
      simp [ChartSpec.logCoords, h₁]
    rw [heq]
    change 0 ≤ logScale R i at hi
    refine ⟨contDiffAt_const, ?_⟩
    have hzero : iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) t₀ = 0 := by simp
    rw [hzero, abs_zero]
    exact pow_nonneg hi _
  | succ f ih =>
    obtain ⟨c₀, ih⟩ := ih
    let c := max 1 c₀
    refine ⟨2 * E + D * c + 1, ?_⟩
    intro ι R l a b F hd hk hN hHeight hMono hF
    let B := fun j => c * (1 + a + b j)
    have hB : Monotone B := fun i j hij =>
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (hMono hij) _)
    have hF₀ := controlledBy_relabel hF (fun _ (_ : Unit) => (0 : Fin (f + 1)))
    have hF₁ := ih (F := fun i j => F i j.succ) hd hk hN hHeight hMono
      (controlledBy_relabel hF (fun _ (j : Fin f) => j.succ))
    have hF₀' : ControlledWith l R B (fun i (_ : Unit) => F i 0) := by
      refine controlledWith_mono hN (fun j => ?_) hF₀
      calc
        b j ≤ 1 + a + b j := by omega
        _ ≤ c * (1 + a + b j) := Nat.le_mul_of_pos_left _ (by dsimp [c]; positivity)
    have hF₁' := controlledWith_mono hN (fun j => Nat.mul_le_mul_right (1 + a + b j)
      (le_max_right 1 c₀)) hF₁
    have hP := hmul _ _ a B hd hk hN hHeight hB hF₀' hF₁'
    have hBudget (j : ℕ) : (a + 2) * E + D * B j + 1 ≤
        (2 * E + D * c + 1) * (1 + a + b j) := by
      dsimp [B]
      nlinarith [Nat.mul_le_mul_right E (show a + 2 ≤ 2 * (1 + a + b j) by omega)]
    simpa only [List.ofFn_succ, List.prod_cons] using controlledWith_mono hN hBudget hP

theorem logTime_control {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U) :
    ScalarControlled R l (fun _ => SpScaleSpec.K0 D + 2)
      (fun i t => R.scale i / U i * Real.log (t / R.root i)) := by
  intro C hC j
  obtain ⟨K, hK, htime⟩ := normalized_time_bounds hR hU C hC j
  obtain ⟨L, hroot⟩ := hR.2.1
  have hlarge := (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop (max 1 (2 * K * L))
  filter_upwards [htime, hroot, hlarge] with i hi hr hl t ht
  obtain ⟨_, hU, hInv, hderiv⟩ := hi
  obtain ⟨hsm, hderiv⟩ := hderiv t ht
  have hS : 1 ≤ logScale R i := (le_max_left ..).trans hl
  have hr := hr.1.2.2.2.2.2.1
  change R.radius i ≤ L * logScale R i at hr
  refine ⟨hsm, hderiv.trans ?_⟩
  calc
    _ ≤ K * ((L * logScale R i) * (2 * logScale R i ^ SpScaleSpec.K0 D)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hr hInv (inv_nonneg.mpr hU.le) (by linarith [hK])) hK.le
    _ = (2 * K * L) * logScale R i ^ (SpScaleSpec.K0 D + 1) := by rw [pow_succ]; ring
    _ ≤ _ := by
      change max 1 (2 * K * L) ≤ logScale R i at hl
      change _ ≤ logScale R i ^ ((SpScaleSpec.K0 D + 1) + 1)
      rw [pow_succ (logScale R i) (SpScaleSpec.K0 D + 1), mul_comm _ (logScale R i)]
      exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans hl)
        (pow_nonneg (zero_le_one.trans hS) _)

end Assembly

section UniformInterpolation

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

/-- Uniform interpolation takes structural exponents from the finite-degree
construction and the sample bound before introducing any scale parameters. -/
theorem interpolationBudget (d k m : ℕ) :
    ∃ c : ℕ → ℕ, Monotone c ∧ ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}
      {A : DescentData R} {D H : ℕ} {U : ι → ℝ} {b : ℕ → ℕ},
      R.dimension = d → R.filtrationDegree = k → IsDescentState l R A →
      IsSelected l A D U → StateBounds l R A b m H → 1 ≤ b 0 →
      ControlledWith l R (fun j => c j * (1 + b 0 + SpScaleSpec.K0 D)) (L₁ A U) := by
  obtain ⟨J, hp⟩ := interpolationDegrees.{w,u,v} k m
  obtain ⟨c₀, _, hc₀⟩ := diagonalSample_bound.{w,u,v} d k
  let n := (J + 1) * (J + 1)
  let c := fun j => c₀ ^ n + 2 * (n - 1) + j + 1
  refine ⟨c, fun p q hpq => by dsimp [c]; omega, ?_⟩
  intro ι R l A D H U b hd hk hA hU hB hb
  have hpoly := hp U (b 0) H hk hA.1.1 hB.1 (hB.2.2.2.mono fun _ hi => hi.1)
  have hsample := hc₀ hd hk hA hU hB hb n
  have h := controlledInterpolation hA.1 hU hpoly
    (hSample := hsample.mono fun _ hi e j hj => hi e j hj.le)
  refine controlledWith_mono hA.1.1 (fun j => ?_) h
  change b 0 * c₀ ^ n + (SpScaleSpec.K0 D + 2) * (n - 1) +
    (SpScaleSpec.K0 D + 1) * j + 1 ≤ c j * (1 + b 0 + SpScaleSpec.K0 D)
  dsimp [c]
  let a := 1 + b 0 + SpScaleSpec.K0 D
  have h₁ := Nat.mul_le_mul_right (c₀ ^ n) (show b 0 ≤ a by dsimp [a]; omega)
  have h₂ := Nat.mul_le_mul_right (n - 1) (show SpScaleSpec.K0 D + 2 ≤ 2 * a by dsimp [a]; omega)
  have h₃ := Nat.mul_le_mul_right j (show SpScaleSpec.K0 D + 1 ≤ a by dsimp [a]; omega)
  change _ ≤ (c₀ ^ n + 2 * (n - 1) + j + 1) * a
  nlinarith [show 1 ≤ a by dsimp [a]; omega]

end UniformInterpolation

section CommutatorBudget

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

open private logCoords_mul_bound logCoords_inv_norm sample_in_window root_nilpotency
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate
open private conjugation_polynomial polynomial_derivative from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpCommutator

private def crossSample (A : DescentData R) (U : ι → ℝ) (i : ι)
    (e₀ e : ↥(A.retained i)) (j : ℕ) : (R.group i).G :=
  A.latticeConstant i e ^ j *
    (R.group i).exp ((-((j : ℝ) * sigma A U i e)) • W A U i e₀)

private theorem crossSample_eq (A : DescentData R) (U : ι → ℝ) (i : ι)
    (e₀ e : ↥(A.retained i)) (j : ℕ) (hσ : 0 < sigma A U i e) :
    crossSample A U i e₀ e j =
      (L₀ A U i e ((j : ℝ) * sigma A U i e))⁻¹ *
        L₀ A U i e₀ ((j : ℝ) * sigma A U i e) := by
  have hscalar : -((j : ℝ) * sigma A U i e) * (sigma A U i e)⁻¹ = -(j : ℝ) := by
    field_simp
  have hpower : (R.group i).exp ((-((j : ℝ) * sigma A U i e)) • W A U i e) =
      (A.latticeConstant i e ^ j)⁻¹ := by
    rw [W, smul_smul, hscalar]
    simpa [NilpotentLieGroup.realPower] using
      Bch.integerPower (R.group i) (A.latticeConstant i e) (-(j : ℤ))
  simp only [crossSample, L₀, hpower]
  group

private theorem conjugation_eq_crossSamples (A : DescentData R) (U : ι → ℝ) (i : ι)
    (e₀ e : ↥(A.retained i)) (j : ℕ) :
    let a := (R.group i).exp ((j : ℝ) • (sigma A U i e • W A U i e₀))
    a * discrepancy A U i e₀ e * a⁻¹ =
      (crossSample A U i e₀ e (j + 1))⁻¹ * crossSample A U i e₀ e j := by
  let G := R.group i
  let X := sigma A U i e • W A U i e₀
  have hinv (t : ℝ) : G.exp ((-t) • X) = (G.exp (t • X))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← (ExpDerivative.oneParameter G X).2, neg_add_cancel, zero_smul,
      (ExpDerivative.exponential G).1.1]
  dsimp only [crossSample, discrepancy]
  simp only [← smul_smul, ← neg_mul]
  change G.exp ((j : ℝ) • X) * (G.exp X * (A.latticeConstant i e)⁻¹) *
      (G.exp ((j : ℝ) • X))⁻¹ =
    (A.latticeConstant i e ^ (j + 1) * G.exp ((-((j + 1 : ℕ) : ℝ)) • X))⁻¹ *
      (A.latticeConstant i e ^ j * G.exp ((-(j : ℝ)) • X))
  rw [hinv, hinv, mul_inv_rev, inv_inv, Nat.cast_add, Nat.cast_one,
    (ExpDerivative.oneParameter G X).2, one_smul, pow_succ']
  group

private theorem crossCorrection_bound {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U) (q : ℕ)
    {a : ℕ → ℕ} (hL : ControlledWith l R a (L₁ A U)) :
    ∀ᶠ i in l, ∀ (e₀ e : ↥(A.retained i)) (j : ℕ), j ≤ q →
      ‖ChartSpec.logCoords (R.basis i).basis
        (L₀ A U i e₀ ((j : ℝ) * sigma A U i e))‖ ≤ logScale R i ^ a 0 := by
  obtain ⟨K, hK, hwin⟩ := sample_in_window hR hU q
  obtain ⟨_, hscales⟩ := hR.2.1
  obtain ⟨_, hselection⟩ := hU
  filter_upwards [hwin, hL K hK 0, hscales, hselection,
    (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop 0] with i hw hl hs hu hS
  have hN := zero_lt_one.trans hs.1.2.1
  have hy := (div_pos hN (zero_lt_one.trans_le hs.1.1)).trans_le hs.2.1
  have hUpos : 0 < U i :=
    (div_pos (Real.rpow_pos_of_pos (Real.log_pos hs.1.2.1) _) (by norm_num)).trans_le
      hu.1.2.2.1
  intro e₀ e j hj
  let x := (j : ℝ) * sigma A U i e
  let t := R.root i * Real.exp (U i / R.scale i * x)
  have ht : t / R.root i = Real.exp (U i / R.scale i * x) := by simp [t, hy.ne']
  have harg : R.scale i / U i * Real.log (t / R.root i) = x := by
    rw [ht, Real.log_exp]
    field_simp
  have heq : L₁ A U i e₀ t = L₀ A U i e₀ x := by rw [L₁, harg]
  change ‖ChartSpec.logCoords (R.basis i).basis (L₀ A U i e₀ x)‖ ≤ _
  rw [← heq]
  apply (pi_norm_le_iff_of_nonneg (pow_nonneg hS _)).2
  intro m
  simpa only [iteratedDeriv_zero, Real.norm_eq_abs, Function.comp_apply, logScale] using
    (hl e₀ t (hw e j hj) m).2

/-- Bound the two products in the conjugation identity by two fixed powers
of the common budget for the diagonal and cross correction samples. -/
private theorem conjugationSample_bound (d k : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧
    ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}
      {A : DescentData R} {D p q : ℕ} {U : ι → ℝ},
      R.dimension = d → R.filtrationDegree = k → IsRootScale l R →
      IsSelected l A D U → 1 ≤ p →
      (∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (logScale R i ^ p)) →
      (∀ᶠ i in l, ∀ (e₀ e : ↥(A.retained i)) (j : ℕ), j ≤ q + 1 →
        ‖ChartSpec.logCoords (R.basis i).basis
          (L₀ A U i e₀ ((j : ℝ) * sigma A U i e))‖ ≤ logScale R i ^ p) →
      ∀ᶠ i in l, ∀ (e₀ e : ↥(A.retained i)) (j : ℕ), j ≤ q →
        let a := (R.group i).exp ((j : ℝ) • (sigma A U i e • W A U i e₀))
        ‖ChartSpec.logCoords (R.basis i).basis (a * discrepancy A U i e₀ e * a⁻¹)‖ ≤
          logScale R i ^ (p * M * M) := by
  obtain ⟨M, hmul⟩ := logCoords_mul_bound.{u,v} d k
  let K := max 1 M
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨K, hK, ?_⟩
  intro ι R l A D p q U hd hk hR hU hp hheight hsamples
  subst d
  subst k
  obtain ⟨_, hsel⟩ := hU
  filter_upwards [hheight, hsamples, hsel,
    (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop (R.dimension + 2 : ℝ)] with
      i hheight hsamples hsel hlarge
  let S := logScale R i
  change (R.dimension + 2 : ℝ) ≤ S at hlarge
  have hS : 1 ≤ S := by linarith [Nat.cast_nonneg (α := ℝ) R.dimension]
  let B := (R.basis i).basis
  have hprod (n : ℕ) (hn : p ≤ n) (x y : (R.group i).G)
      (hx : ‖ChartSpec.logCoords B x‖ ≤ S ^ n) (hy : ‖ChartSpec.logCoords B y‖ ≤ S ^ n) :
      ‖ChartSpec.logCoords B (x * y)‖ ≤ S ^ (n * K) := by
    have hQ : (R.dimension + 2 : ℝ) ≤ S ^ n := hlarge.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hS (hp.trans hn))
    have hRat : (R.basis i).structureConstantsHeightAtMost (S ^ n) := by
      intro j k m
      obtain ⟨z, hz, hzheight⟩ := hheight j k m
      exact ⟨z, hz, hzheight.trans (pow_le_pow_right₀ hS hn)⟩
    rw [pow_mul]
    exact (hmul (R.group i) B x y _ hQ (root_nilpotency R i) hRat hx hy).trans
      (pow_le_pow_right₀ (one_le_pow₀ hS) (le_max_right ..))
  intro e₀ e j hj
  have hcross (n : ℕ) (hn : n ≤ q + 1) :
      ‖ChartSpec.logCoords B (crossSample A U i e₀ e n)‖ ≤ S ^ (p * K) := by
    rw [crossSample_eq A U i e₀ e n (zero_lt_one.trans_le (hsel.2 e).1)]
    apply hprod p le_rfl
    · rw [logCoords_inv_norm i]
      exact hsamples e e n hn
    · exact hsamples e₀ e n hn
  dsimp only
  rw [conjugation_eq_crossSamples A U i e₀ e j]
  apply hprod (p * K) (Nat.le_mul_of_pos_right _ (by omega))
  · rw [logCoords_inv_norm i]
    exact hcross (j + 1) (by omega)
  · exact hcross j (by omega)

/-- Interpolate the log of the adjoint orbit at fixed integer nodes. The
constant sample controls the discrepancy and the first jet controls the bracket. -/
private theorem discrepancy_bound_from_samples {A : DescentData R} {D k p : ℕ}
    {U : ι → ℝ} (hk : R.filtrationDegree = k) (hR : IsRootScale l R)
    (hU : IsSelected l A D U)
    (hSamples : ∀ᶠ i in l, ∀ (e₀ e : ↥(A.retained i)) (j : ℕ), j ≤ k + 1 →
      let a := (R.group i).exp ((j : ℝ) • (sigma A U i e • W A U i e₀))
      ‖ChartSpec.logCoords (R.basis i).basis (a * discrepancy A U i e₀ e * a⁻¹)‖ ≤
        logScale R i ^ p) :
    ∀ᶠ i in l, ∀ e₀ e : ↥(A.retained i),
      let g := discrepancy A U i e₀ e
      ‖ChartSpec.logCoords (R.basis i).basis g‖ +
        ‖(R.basis i).basis.equivFun ⁅W A U i e₀, (R.group i).log g⁆‖ ≤
        logScale R i ^ (p + 1) := by
  let s := k + 1
  obtain ⟨η, hη, hInterp⟩ := SpInterpolate.scalar_interpolation s 0
  obtain ⟨C, hC, hjet⟩ := hInterp 1
  obtain ⟨_, hsel⟩ := hU
  filter_upwards [hSamples, hsel,
    (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop (1 + C)] with i hi hs hS
  intro e₀ e
  let G := R.group i
  let B := (R.basis i).basis
  let g := discrepancy A U i e₀ e
  let S := logScale R i
  let σ := sigma A U i e
  let X := σ • W A U i e₀
  have hσ : 1 ≤ σ := (hs.2 e).1
  have hS₀ : 0 ≤ S := by
    change 1 + C ≤ S at hS
    linarith
  have hnil : G.lowerCentral (s + 2) = ⊥ := by
    have hroot := root_nilpotency R i
    rw [hk] at hroot
    change G.lowerCentral s = ⊥ at hroot
    rw [(ExpDerivative.lowerCentral G).2 (s + 1) (by omega),
      (ExpDerivative.lowerCentral G).2 s (by dsimp [s]; omega), hroot,
      LieSubmodule.lie_bot, LieSubmodule.lie_bot]
  have hg : ‖ChartSpec.logCoords B g‖ ≤ S ^ p := by
    simpa [G, B, X, g, S, (ExpDerivative.exponential (R.group i)).1.1] using
      hi e₀ e 0 (Nat.zero_le s)
  have hbracket : ‖B.equivFun ⁅W A U i e₀, G.log g⁆‖ ≤ C * S ^ p := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro m
    let f := fun t : ℝ =>
      ChartSpec.logCoords B (G.exp (t • X) * g * (G.exp (t • X))⁻¹) m
    let a := fun j : ℕ =>
      B.equivFun (((1 / (j.factorial : ℝ)) • ((LieAlgebra.ad ℝ G.Algebra X) ^ j)
        (G.log g))) m
    have hf : f = fun t => ∑ j : Fin (s + 1), a j * t ^ (j : ℕ) :=
      conjugation_polynomial G B s hnil X g m
    have hp : ExponentialPolynomial s 0 0 f := by
      refine ⟨fun j _ => a j, fun t => ?_⟩
      rw [hf]
      simp
    have hsample (j : ℕ) (hj : j < (0 + 1) * (s + 1)) : |f j| ≤ S ^ p := by
      have hj' : j ≤ s := by simpa using (show j < s + 1 by simpa using hj)
      exact (norm_le_pi_norm _ m).trans (hi e₀ e j hj')
    have hd := hjet 0 (S ^ p) 1 f (by simpa using hη.le) (by positivity) le_rfl
      (by simp) hp hsample 0 (by simp)
    rw [hf, polynomial_derivative (by dsimp [s]; omega) a] at hd
    have ha₁ : a 1 = σ * B.equivFun ⁅W A U i e₀, G.log g⁆ m := by
      simp [a, X, LieAlgebra.ad_apply]
    rw [ha₁, abs_mul, abs_of_nonneg (zero_le_one.trans hσ)] at hd
    rw [Real.norm_eq_abs]
    simpa only [one_pow, mul_one] using (le_mul_of_one_le_left (abs_nonneg _) hσ).trans hd
  change ‖ChartSpec.logCoords B g‖ + ‖B.equivFun ⁅W A U i e₀, G.log g⁆‖ ≤ S ^ (p + 1)
  calc
    _ ≤ S ^ p + C * S ^ p := add_le_add hg hbracket
    _ = S ^ p * (1 + C) := by ring
    _ ≤ S ^ (p + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hS (pow_nonneg hS₀ _)

end CommutatorBudget

theorem estimates : estimatesStatement.{w,u,v} := by
  intro d k m
  obtain ⟨cL, hcL, hL⟩ := interpolationBudget.{w,u,v} d k m
  obtain ⟨cG, _, hG⟩ := conjugationSample_bound.{w,u,v} d k
  obtain ⟨cW, hW⟩ := directionSize_bound.{w,u,v} d k m
  let cS := cL 0 + 1
  let c := fun j => cL j + cS * cG * cG + 1
  refine ⟨c, cW + 1, ?_, fun j => by dsimp [c]; omega, by omega, ?_⟩
  · exact fun j j' hj => Nat.add_le_add_right (Nat.add_le_add_right (hcL hj) _) _
  intro ι l R A D H U b hd hk hA hU hB hb
  let budget := 1 + b 0 + SpScaleSpec.K0 D
  let p := cS * budget
  have hbudget : 1 ≤ budget := by dsimp [budget]; omega
  have hBudget_le : budget ≤ p :=
    Nat.le_mul_of_pos_left _ (by dsimp [cS]; omega)
  have hp : 1 ≤ p := hbudget.trans hBudget_le
  have hbp : b 0 ≤ p := (show b 0 ≤ budget by dsimp [budget]; omega).trans hBudget_le
  have hLp : cL 0 * budget ≤ p := Nat.mul_le_mul_right _ (by dsimp [cS]; omega)
  have hS := (Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop 1
  have hcorr := hL hd hk hA hU hB hb
  have hcross := crossCorrection_bound hA.1 hU (k + 2) hcorr
  have hheight : ∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (logScale R i ^ p) := by
    filter_upwards [hS, hB.2.2.2] with i hi hRat j k m
    obtain ⟨z, hz, hzh⟩ := hRat.1 j k m
    exact ⟨z, hz, hzh.trans (pow_le_pow_right₀ hi hbp)⟩
  have hconj := hG (q := k + 1) hd hk hA.1 hU hp hheight
    (by
      filter_upwards [hS, hcross] with i hi hcross e₀ e j hj
      exact (hcross e₀ e j hj).trans (pow_le_pow_right₀ hi hLp))
  have hdiscr := discrepancy_bound_from_samples hk hA.1 hU hconj
  refine ⟨controlledWith_mono hA.1.1 (fun j => ?_) hcorr, ?_⟩
  · exact Nat.mul_le_mul_right _ (by dsimp [c]; omega)
  filter_upwards [hS, hdiscr, hW hd hk hA hU hB, hA.1.1.eventually_ge_atTop 1] with
    i hi hdiscr hW hN
  refine ⟨fun e₀ => (hW e₀).trans (pow_le_pow_right₀ hN (Nat.mul_le_mul_right _ (by omega))),
    fun e₀ e => (hdiscr e₀ e).trans (pow_le_pow_right₀ hi ?_)⟩
  change p * cG * cG + 1 ≤ c 0 * budget
  calc
    p * cG * cG + 1 = (cS * cG * cG) * budget + 1 := by dsimp [p]; ring
    _ ≤ (cS * cG * cG) * budget + budget := Nat.add_le_add_left hbudget _
    _ = (cS * cG * cG + 1) * budget := by ring
    _ ≤ c 0 * budget := Nat.mul_le_mul_right _ (by dsimp [c]; omega)

end

end LocalUniformity.SpKernelEstimates
