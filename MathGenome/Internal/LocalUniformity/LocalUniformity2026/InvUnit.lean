import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvUnit
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.GroupTheory.GroupAction.OfQuotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.Basic

open scoped BigOperators ComplexConjugate

namespace LocalUniformity.InvUnit

open InvSizeSpec InvUnitSpec

universe u v

private theorem sum_conjugate_mul_self {m : ℕ} (z : EuclideanSpace ℂ (Fin m))
    (hz : ‖z‖ = 1) : ∑ j, conjugate (z j) * z j = 1 := by
  simp only [conjugate, Complex.star_def, Complex.conj_mul']
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin m => ℂ) z
  rw [hz, one_pow] at h
  exact_mod_cast h.symm

theorem insertion : insertionStatement.{u} := by
  intro X m F Θ hΘ x
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_conjugate_mul_self _ (hΘ x), mul_one]

theorem repeatedInsertion : repeatedInsertionStatement.{u} := by
  intro n c
  refine ⟨c + n, ?_⟩
  intro A hA X m F Θ hm hΘ
  constructor
  · rw [Fintype.card_pi]
    push_cast
    simp only [Fintype.card_fin]
    have hprod : ∏ i : Fin n, (m i : ℝ) ≤ ∏ _i : Fin n, Q A c :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hm i)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    refine hprod.trans ?_
    unfold Q power
    rw [← Real.exp_nat_mul, pow_add]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (n : ℝ)]
    gcongr
    have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
    exact hn.trans (pow_le_pow_left₀ (by norm_num) hA _)
  · intro x
    calc
      F x = F x * ∏ i, ∑ j, conjugate (Θ i x j) * Θ i x j := by
        simp only [sum_conjugate_mul_self _ (hΘ _ x), Finset.prod_const_one, mul_one]
      _ = _ := by
        rw [Finset.prod_univ_sum]
        simp only [Fintype.piFinset_univ, Finset.mul_sum,
          Finset.prod_mul_distrib, mul_assoc]


open private stepCost_nonneg chainDistance_nonneg quotientDistance_nonneg
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

section Subgroups

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}

open scoped commutatorElement

private theorem central_exp_commutes (T : Submodule ℝ N.Algebra)
    (hT : ∀ (Z : T) (X : N.Algebra), ⁅(Z : N.Algebra), X⁆ = 0)
    (S : LieSubalgebra ℝ N.Algebra) (hS : S.toSubmodule = T)
    (U : Subgroup N.G) (hU : (U : Set N.G) = N.exp '' (S : Set N.Algebra))
    (g : U) (h : N.G) : Commute (g : N.G) h := by
  have everything : ((⊤ : Subgroup N.G) : Set N.G) =
      N.exp '' ((⊤ : LieSubalgebra ℝ N.Algebra) : Set N.Algebra) := by
    change Set.univ = N.exp '' Set.univ
    rw [Set.image_univ, (Bch.diffeomorphism N).2.1.surjective.range_eq]
  have trivial : ((⊥ : Subgroup N.G) : Set N.G) =
      N.exp '' ((⊥ : LieIdeal ℝ N.Algebra) : Set N.Algebra) := by
    simp [Set.image_singleton, (ExpDerivative.exponential N).1.1]
  have hc : ⁅U, (⊤ : Subgroup N.G)⁆ ≤ ⊥ :=
    (Bch.bracketBridge N U ⊤ ⊥ S ⊤ ⊥ hU everything trivial).mpr (by
      intro x y hx hy
      have hxT : x ∈ T := by
        rw [← hS]
        exact hx
      change ⁅x, y⁆ ∈ (⊥ : LieIdeal ℝ N.Algebra)
      rw [hT ⟨x, hxT⟩ y]
      exact (⊥ : LieIdeal ℝ N.Algebra).zero_mem)
  exact commutatorElement_eq_one_iff_commute.mp <| Subgroup.mem_bot.mp <|
    hc (Subgroup.commutator_mem_commutator g.property (Subgroup.mem_top h))

end Subgroups

open InvExtensionSpec

private theorem one_le_Q {A : ℝ} (hA : 2 ≤ A) (c : ℕ) : 1 ≤ Q A c := by
  unfold Q power
  exact Real.one_le_exp (pow_nonneg (by linarith) _)

private theorem Q_mono {A : ℝ} (hA : 2 ≤ A) {c C : ℕ} (h : c ≤ C) :
    Q A c ≤ Q A C := (InvSize.boundsMonotone A c C hA h).2

private theorem Q_mul_le {A : ℝ} (hA : 2 ≤ A) (c : ℕ) : Q A c * Q A c ≤ Q A (c + 1) := by
  unfold Q power
  rw [← Real.exp_add, pow_succ]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ A) c) (sub_nonneg.mpr hA)]

open private model_box_reps ceil_Q_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension

private theorem controlled_translation (s k c : ℕ) :
    ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
      ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (M : FilteredNilmanifold N k)
        (B : AdaptedIntegralBasis M d),
      N.lowerCentral (s + 1) = ⊥ → ControlledModel B A c →
      ∀ x : M.Quotient, ∃ a : N.G, QuotientGroup.mk a = x ∧
        ∀ y z : M.Quotient,
          B.quotientDistance (a • y) (a • z) ≤ Q A C * B.quotientDistance y z ∧
          B.quotientDistance y z ≤ Q A C * B.quotientDistance (a • y) (a • z) := by
  obtain ⟨R, hR⟩ := model_box_reps.{u,v} Grids.budget Grids.fundamentalBox s k c
  obtain ⟨D, hD⟩ := ChainMetric.translationComparison.{u,v} s k
  let p := max c (max 0 R + 1)
  obtain ⟨C, hC⟩ := Grids.budget.2.2 D c p
  refine ⟨C, ?_⟩
  intro A hA N d M B hs hmodel x
  obtain ⟨reps, _⟩ := hR A hA N d M B hs hmodel
  obtain ⟨a, ha, hlog⟩ := reps x
  obtain ⟨hd, H, hH, hHA, hrat⟩ := hmodel
  let K := max H ⌈Q A R⌉₊
  have hHK : H ≤ K := le_max_left _ _
  have hK : 1 ≤ K := hH.trans hHK
  have hKA : (K : ℝ) ≤ Q A p := by
    dsimp only [K]
    rw [Nat.cast_max]
    exact max_le (hHA.trans (Q_mono hA (le_max_left _ _)))
      ((ceil_Q_bound hA R).trans (Q_mono hA (le_max_right _ _)))
  have hrat' : ChartSpec.RationalBasis B.basis K := fun i j l =>
    let ⟨q, hq, hh⟩ := hrat i j l
    ⟨q, hq, hh.trans (by exact_mod_cast hHK)⟩
  have hlog' : ‖ChartSpec.logCoords B.basis a‖ ≤ (K : ℝ) :=
    hlog.trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right H ⌈Q A R⌉₊))
  have hbound : ChainMetricSpec.budget d K D ≤ Q A C := hC A d K hA hK hd hKA
  refine ⟨a, ha, fun y z => ?_⟩
  obtain ⟨h₁, h₂⟩ := (hD N d K M B hs hK hrat' a hlog').2 y z
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hbound (quotientDistance_nonneg B _ _)),
    h₂.trans (mul_le_mul_of_nonneg_right hbound (quotientDistance_nonneg B _ _))⟩

private theorem orbitComparison_from_subgroup
    (hsubgroup : InvExtensionSpec.subgroupStatement.{u,v}) :
    orbitComparisonStatement.{u,v} := by
  intro s k c
  obtain ⟨C₁, htranslate⟩ := controlled_translation s k c
  obtain ⟨C₂, hsubgroup⟩ := hsubgroup s k c
  let C := max C₁ C₂
  refine ⟨C + 1, ?_⟩
  intro A hA N d e X B T a hs hmodel hcentral
  let S : LieSubalgebra ℝ N.Algebra :=
    { toSubmodule := T
      lie_mem' := by
        intro x y hx hy
        change ⁅x, y⁆ ∈ T
        rw [hcentral.2.2 ⟨x, hx⟩ y]
        exact T.zero_mem }
  obtain ⟨U, P, Y, E, f, L, hU, -, -, -, hL, -, hE, hlat, hcompare⟩ :=
    hsubgroup A hA N d e X B S a hs hmodel hcentral.2.1
  let F := U.subtype.comp f.toMonoidHom
  have hcomm : ∀ g : P.G, ∀ h : N.G, Commute (F g) h :=
    fun g h => central_exp_commutes T hcentral.2.2 S rfl U hU (f g) h
  have hC₁ : Q A C₁ ≤ Q A C := Q_mono hA (le_max_left _ _)
  have hC₂ : Q A C₂ ≤ Q A C := Q_mono hA (le_max_right _ _)
  have hC : Q A C ≤ Q A (C + 1) := Q_mono hA (Nat.le_succ _)
  have hModelE : ControlledModel E A (C + 1) := by
    obtain ⟨he, m, hm, hmQ, hrat⟩ := hE
    have hp := (InvSize.boundsMonotone A C₂ (C + 1) hA
      ((le_max_right C₁ C₂).trans (Nat.le_succ C))).1
    exact ⟨he.trans hp, m, hm, hmQ.trans (hC₂.trans hC), hrat⟩
  refine ⟨P, Y, E, F, L.toLinearEquiv, U.subtype_injective.comp f.injective, hL,
    hcomm, hlat, hModelE, ?_⟩
  intro g h x
  obtain ⟨p, hpx, hshift⟩ := htranslate A hA N d X B hs hmodel x
  have hcomp := hcompare.2 (QuotientGroup.mk g) (QuotientGroup.mk h)
  change
    B.quotientDistance (QuotientGroup.mk (F g)) (QuotientGroup.mk (F h)) ≤
      Q A C₂ * E.quotientDistance (QuotientGroup.mk g) (QuotientGroup.mk h) ∧
    E.quotientDistance (QuotientGroup.mk g) (QuotientGroup.mk h) ≤
      Q A C₂ * B.quotientDistance (QuotientGroup.mk (F g)) (QuotientGroup.mk (F h))
    at hcomp
  have hrewrite (w : P.G) : F w • x = p • (QuotientGroup.mk (F w) : X.Quotient) := by
    rw [← hpx]
    change (QuotientGroup.mk (F w * p) : X.Quotient) = QuotientGroup.mk (p * F w)
    rw [(hcomm w p).eq]
  simp only [hrewrite]
  obtain ⟨hshiftF, hshiftB⟩ := hshift (QuotientGroup.mk (F g)) (QuotientGroup.mk (F h))
  have hprod₁ : Q A C₁ * Q A C₂ ≤ Q A (C + 1) :=
    (mul_le_mul hC₁ hC₂ (Real.exp_pos _).le (Real.exp_pos _).le).trans (Q_mul_le hA C)
  have hprod₂ : Q A C₂ * Q A C₁ ≤ Q A (C + 1) := by rwa [mul_comm]
  constructor
  · exact hcomp.2.trans <| (mul_le_mul_of_nonneg_left hshiftB (Real.exp_pos _).le).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hprod₂ (quotientDistance_nonneg B _ _)
  · exact hshiftF.trans <| (mul_le_mul_of_nonneg_left hcomp.1 (Real.exp_pos _).le).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hprod₁ (quotientDistance_nonneg E _ _)

theorem orbitComparison : orbitComparisonStatement.{u,v} :=
  orbitComparison_from_subgroup InvExtension.subgroup

section Averaging

open MeasureTheory MeasureTheory.Measure

/-- Project a bounded extension of a character on a single orbit. Since the
extension already agrees on that orbit, its projection is exactly one at the
chosen base point. -/
private theorem projectOrbitCharacter
    {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ]
    {X : Type v} [TopologicalSpace X] [MulAction G X]
    (D : X → X → ℝ) (hiso : ∀ (g : G) x y, D (g • x) (g • y) = D x y)
    (hact : ∀ x : X, Continuous (fun g : G => g • x))
    (χ : G →* ℂ) (hχ : Continuous χ) (hχnorm : ∀ g, ‖χ g‖ = 1)
    (x₀ : X) (F : X → ℂ) (hF : Continuous F)
    (hF₀ : ∀ g : G, F (g • x₀) = χ g)
    (b L : ℝ) (hb : ∀ x, ‖F x‖ ≤ b)
    (hL : ∀ x y, ‖F x - F y‖ ≤ L * D x y) :
    ∃ P : X → ℂ, P x₀ = 1 ∧ (∀ x, ‖P x‖ ≤ b) ∧
      (∀ x y, ‖P x - P y‖ ≤ L * D x y) ∧
      ∀ (g : G) (x : X), P (g • x) = χ g * P x := by
  let f (x : X) (g : G) := χ g⁻¹ * F (g • x)
  let P (x : X) := ∫ g, f x g ∂μ
  have hf (x : X) : Integrable (f x) μ :=
    ((hχ.comp continuous_inv).mul (hF.comp (hact x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinv (g : G) : χ g⁻¹ * χ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · apply integral_eq_const
    exact Filter.Eventually.of_forall (fun g => by dsimp only [f]; rw [hF₀, hinv])
  · intro x
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f x) (C := b)
      (Filter.Eventually.of_forall fun g => by
        simpa only [f, norm_mul, hχnorm, one_mul] using hb (g • x))
    simpa using h
  · intro x y
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun g => f x g - f y g) (C := L * D x y)
      (Filter.Eventually.of_forall fun g => by
        simpa only [f, ← mul_sub, norm_mul, hχnorm, one_mul, hiso] using hL (g • x) (g • y))
    rw [integral_sub (hf x) (hf y)] at h
    simpa using h
  · intro g x
    have heq (z : G) : f (g • x) z = χ g * f x (g * z) := by
      have hinv' : χ g * χ g⁻¹ = 1 := (mul_comm _ _).trans (hinv g)
      simp only [f, smul_smul, mul_inv_rev, map_mul]
      rw [mul_comm z g, show χ g * ((χ z⁻¹ * χ g⁻¹) * F ((g * z) • x)) =
        χ z⁻¹ * ((χ g * χ g⁻¹) * F ((g * z) • x)) by ring, hinv', one_mul]
    simp only [P, heq, integral_const_mul, integral_mul_left_eq_self]

/-- Assemble a finite family of scalar sections with a common transformation rule.
A coordinate of magnitude at least one half suffices for normalization. -/
private theorem normalizeSections
    {G : Type u} {X : Type v} [SMul G X] {m : ℕ}
    (D : X → X → ℝ) (χ : G → ℂ) (hχ : ∀ g, ‖χ g‖ = 1)
    (P : Fin m → X → ℂ) (L : ℝ)
    (hlip : ∀ j x y, ‖P j x - P j y‖ ≤ L * D x y)
    (hcover : ∀ x, ∃ j, 1 / 2 ≤ ‖P j x‖)
    (hfreq : ∀ j g x, P j (g • x) = χ g * P j x) :
    ∃ Θ : X → EuclideanSpace ℂ (Fin m),
      (∀ x, ‖Θ x‖ = 1) ∧
      (∀ x y, ‖Θ x - Θ y‖ ≤ (4 * m * L) * D x y) ∧
      ∀ g x j, Θ (g • x) j = χ g * Θ x j := by
  let V (x : X) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun j => P j x)
  have hV (x : X) : 1 / 2 ≤ ‖V x‖ := by
    obtain ⟨j, hj⟩ := hcover x
    exact hj.trans (PiLp.norm_apply_le (V x) j)
  have hn (x : X) : 0 < ‖V x‖ := by linarith [hV x]
  have hVfreq (g : G) (x : X) : V (g • x) = χ g • V x := by
    ext j
    exact hfreq j g x
  let Θ (x : X) := ‖V x‖⁻¹ • V x
  have hinv (x : X) : ‖V x‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (hn x) (by norm_num : (0 : ℝ) < 2)]
    norm_num
    exact hV x
  refine ⟨Θ, ?_, ?_, ?_⟩
  · intro x
    simp [Θ, norm_smul, ne_of_gt (hn x)]
  · intro x y
    have hd (j : Fin m) : ‖(V x - V y) j‖ ≤ L * D x y := hlip j x y
    have hsum : ‖V x - V y‖ ≤ ∑ j, ‖(V x - V y) j‖ := by
      apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
    have hdiff : ‖V x - V y‖ ≤ (m : ℝ) * (L * D x y) :=
      hsum.trans (by simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hd j))
    have hscale :
        Θ x - Θ y = ‖V x‖⁻¹ • (V x - V y) +
          (‖V x‖⁻¹ - ‖V y‖⁻¹) • V y := by
      dsimp [Θ]
      module
    have hc :
        |‖V x‖⁻¹ - ‖V y‖⁻¹| * ‖V y‖ = ‖V x‖⁻¹ * |‖V x‖ - ‖V y‖| := by
      calc
        _ = |(‖V x‖⁻¹ - ‖V y‖⁻¹) * ‖V y‖| := by rw [abs_mul, abs_of_pos (hn y)]
        _ = |‖V x‖⁻¹ * (‖V y‖ - ‖V x‖)| := by
          congr 1
          field_simp [ne_of_gt (hn x), ne_of_gt (hn y)]
        _ = _ := by rw [abs_mul, abs_of_pos (inv_pos.mpr (hn x)), abs_sub_comm]
    rw [hscale]
    calc
      _ ≤ ‖‖V x‖⁻¹ • (V x - V y)‖ +
          ‖(‖V x‖⁻¹ - ‖V y‖⁻¹) • V y‖ := norm_add_le _ _
      _ = ‖V x‖⁻¹ * ‖V x - V y‖ + ‖V x‖⁻¹ * |‖V x‖ - ‖V y‖| := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hn x)), hc]
      _ ≤ 2 * ‖V x - V y‖ + 2 * ‖V x - V y‖ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (hinv x) (norm_nonneg _))
          (mul_le_mul (hinv x) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by norm_num))
      _ ≤ _ := by linarith only [hdiff]
  · intro g x j
    have hnorm : ‖V (g • x)‖ = ‖V x‖ := by rw [hVfreq, norm_smul, hχ, one_mul]
    change (‖V (g • x)‖⁻¹ : ℝ) • P j (g • x) = χ g * ((‖V x‖⁻¹ : ℝ) • P j x)
    rw [hnorm, hfreq]
    simp only [Complex.real_smul]
    ring

end Averaging

open private law_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.BchPolynomial

private theorem central_exp_add {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) (S : LieSubalgebra ℝ N.Algebra)
    (hS : ∀ x y : S, ⁅x, y⁆ = 0) (x y : S) :
    N.exp ((x + y : S) : N.Algebra) = N.exp (x : N.Algebra) * N.exp (y : N.Algebra) := by
  have ht : LieModule.lowerCentralSeries ℝ S S 1 = ⊥ := by
    rw [show (1 : ℕ) = 0 + 1 by decide, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero]
    apply le_antisymm _ bot_le
    change _ ≤ (⊥ : Submodule ℝ S)
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro z ⟨a, _, b, _, rfl⟩
    exact hS a b
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have heq := BchPolynomial.naturality 1 s ht hs' S.incl x y
  rw [law_one] at heq
  exact congrArg N.exp heq |>.trans (BchPolynomial.exponential N s hs _ _)

private theorem phase_norm (x : ℝ) : ‖additivePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (x y : ℝ) : additivePhase (x + y) = additivePhase x * additivePhase y := by
  unfold additivePhase
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_int (m : ℤ) : additivePhase (m : ℝ) = 1 := by
  unfold additivePhase
  rw [show (↑(2 * Real.pi * (m : ℝ)) : ℂ) * Complex.I = m * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

private theorem phase_sub_one (x : ℝ) : ‖additivePhase x - 1‖ ≤ (2 * Real.pi) * |x| := by
  unfold additivePhase
  rw [mul_comm _ Complex.I]
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x))

private theorem quotient_net (s k c p : ℕ) :
    ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
      ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (M : FilteredNilmanifold N k)
        (B : AdaptedIntegralBasis M d),
      N.lowerCentral (s + 1) = ⊥ → InvExtensionSpec.ControlledModel B A c →
      ∃ (m : ℕ) (center : Fin m → M.Quotient), (m : ℝ) ≤ Q A C ∧
        ∀ x, ∃ j, B.quotientDistance x (center j) ≤ precision A p := by
  classical
  obtain ⟨C, hC⟩ := InvExtension.product.{u,v} 1 s k c p
  refine ⟨C, ?_⟩
  intro A hA N d M B hs hM
  obtain ⟨m, _, w, hm, _, _, hw, _, hsmall, _, _⟩ :=
    hC A hA (fun _ => N) (fun _ => d) (fun _ => M) (fun _ => B)
      (fun _ => ⟨hs, hM⟩)
  have hm' : (m 0 : ℝ) ≤ Q A C := by
    simpa [Fintype.card_pi, Fin.prod_univ_one] using hm
  let center (j : Fin (m 0)) : M.Quotient :=
    if h : ∃ y, w 0 j y ≠ 0 then Classical.choose h else QuotientGroup.mk 1
  refine ⟨m 0, center, hm', ?_⟩
  intro x
  have hex : ∃ j, w 0 j x ≠ 0 := by
    by_contra! h
    simpa [h] using hw 0 x
  obtain ⟨j, hj⟩ := hex
  have hj' : w 0 j (center j) ≠ 0 := by
    let h : ∃ y, w 0 j y ≠ 0 := ⟨x, hj⟩
    simpa only [center, dif_pos h] using Classical.choose_spec h
  let ind (i : Fin 1) : Fin (m i) := (Fin.fin_one_eq_zero i).symm ▸ j
  have h0 : ind 0 = j := rfl
  have h := hsmall ind (fun _ => x) (fun _ => center j)
    (by simpa only [Fin.prod_univ_one, h0] using hj)
    (by simpa only [Fin.prod_univ_one, h0] using hj')
  refine ⟨j, ?_⟩
  simpa only [pi_norm_const, Real.norm_eq_abs, abs_of_nonneg (quotientDistance_nonneg B _ _)] using h

open private MultiplicationBounds.right from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension

open private matrix_coordinates subgroup_coordinate_matrices controlledModel_mono
  budget_ge_height budget_positive ceil_Q_bound Q_mul_bound Q_pow_card_bound
  power_le_Q coset_small_match quotient_bound_from_matches short_chain_log
  model_local_bounds multiplication_bounds logCoords_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension

private theorem linear_frequency_bound {V : Type u} [AddCommGroup V] [Module ℝ V]
    {e : ℕ} (a : Module.Basis (Fin e) ℝ V) (η : V →ₗ[ℝ] ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hη : ∀ j, |η (a j)| ≤ K) (v : V) :
    |η v| ≤ ((e : ℝ) * K) * ‖a.equivFun v‖ := by
  have hp : η v = ∑ j, a.repr v j * η (a j) := by
    have hh := congrArg η (a.sum_repr v)
    simpa only [map_sum, map_smul, smul_eq_mul] using hh.symm
  rw [hp]
  calc
    _ ≤ ∑ j, |a.repr v j * η (a j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin e, (K * ‖a.equivFun v‖) := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hη j) (norm_le_pi_norm (a.equivFun v) j) (abs_nonneg _) hK)
    _ = _ := by simp [mul_assoc]

private theorem controlled_central_realization (s k c : ℕ) :
    ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
      ∀ (N : NilpotentLieGroup.{u,v}) (d e : ℕ) (M : FilteredNilmanifold N k)
        (B : AdaptedIntegralBasis M d) (T : Submodule ℝ N.Algebra)
        (a : Module.Basis (Fin e) ℝ T) (η : T →ₗ[ℝ] ℝ),
      N.lowerCentral (s + 1) = ⊥ → InvExtensionSpec.ControlledModel B A c →
      ControlledCentralBasis B A c a → (∀ j, |η (a j)| ≤ Q A c) →
      ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
        (E : AdaptedIntegralBasis Y e) (f : P.G →* N.G)
        (L : P.Algebra ≃ₗ[ℝ] T),
        P.lowerCentral (s + 1) = ⊥ ∧ Function.Injective f ∧
        (∀ z, f (P.exp z) = N.exp (L z : N.Algebra)) ∧
        (∀ z g, Commute (f z) g) ∧
        ∃ hlat : Y.lattice = M.lattice.comap f,
          InvExtensionSpec.ControlledModel E A C ∧
          InvExtensionSpec.embeddingComparison B E f hlat.le (Q A C) ∧
          ∀ v, |η (L v)| ≤ Q A C * ‖E.basis.equivFun v‖ := by
  obtain ⟨r, hgrid⟩ := Grids.subgroupGrids.{u,v} s k
  let mExp := max c (max 0 c + 1)
  obtain ⟨p, hp⟩ := Grids.budget.2.2 r c mExp
  obtain ⟨p₁, hp₁⟩ := Grids.budget.2.2 1 c p
  obtain ⟨p₂, hp₂⟩ := Grids.budget.2.2 1 c p₁
  obtain ⟨p₃, hp₃⟩ := Grids.budget.2.2 1 c p₂
  let jExp := c + p + p₂ + p₃
  obtain ⟨iExp, hinj⟩ := InvExtension.injection.{u,v} s s k k jExp
  let C := max (max iExp jExp) (2 + (max c p + 1))
  refine ⟨C, ?_⟩
  intro A hA N d e M B T a η hs hB hT hη
  obtain ⟨hd, M₀, hM₀, hM₀A, hB₀⟩ := hB
  let H₀ := max M₀ ⌈Q A c⌉₊
  have hH₀ : 1 ≤ H₀ := hM₀.trans (le_max_left _ _)
  have hH₀A : (H₀ : ℝ) ≤ Q A mExp := by
    rw [show H₀ = max M₀ ⌈Q A c⌉₊ by rfl, Nat.cast_max]
    exact max_le (hM₀A.trans (Q_mono hA (le_max_left _ _)))
      ((ceil_Q_bound hA c).trans (Q_mono hA (le_max_right _ _)))
  have hBH : ChartSpec.RationalBasis B.basis H₀ := fun i j l =>
    let ⟨q, hq, hh⟩ := hB₀ i j l
    ⟨q, hq, hh.trans (by exact_mod_cast le_max_left M₀ ⌈Q A c⌉₊)⟩
  let S : LieSubalgebra ℝ N.Algebra :=
    { toSubmodule := T
      lie_mem' := fun {x y} hx _ => by
        change ⁅x, y⁆ ∈ T
        rw [hT.2.2 ⟨x, hx⟩ y]
        exact T.zero_mem }
  have haH (i j) : RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) H₀ :=
    let ⟨q, hq, hh⟩ := hT.2.1 i j
    ⟨q, hq, hh.trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right M₀ ⌈Q A c⌉₊))⟩
  obtain ⟨U, hU, _, _, _, P, Y, f, L, b, _, _, hP, hexp, hΓ, _, hab, hY⟩ :=
    hgrid N d H₀ M B S e a hs hH₀ hBH haH
  obtain ⟨_, _, _, E, hbE, hE⟩ := hY
  let H := GridsSpec.budget d H₀ r
  have hH := budget_positive d H₀ r hH₀
  have hHA := hp A d H₀ hA hH₀ hd hH₀A
  have h₁ := hp₁ A d H hA hH hd hHA
  have h₂ := hp₂ A d (GridsSpec.budget d H 1) hA (budget_positive d H 1 hH) hd h₁
  have h₃ := hp₃ A d (GridsSpec.budget d (GridsSpec.budget d H 1) 1) hA
    (budget_positive d (GridsSpec.budget d H 1) 1 (budget_positive d H 1 hH)) hd h₂
  have he : e ≤ d := by
    have hh := LinearMap.finrank_le_finrank_of_injective (f := S.incl.toLinearMap) Subtype.coe_injective
    have hS : Module.finrank ℝ S = e := Module.finrank_eq_card_basis (a : Module.Basis (Fin e) ℝ S) |>.trans (Fintype.card_fin e)
    simpa only [hS, Module.finrank_eq_card_basis B.basis, Fintype.card_fin] using hh
  have haH' (i j) : RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) H :=
    let ⟨q, hq, hh⟩ := haH i j
    ⟨q, hq, hh.trans (by exact_mod_cast budget_ge_height d H₀ r hH₀)⟩
  obtain ⟨hFwd, J, hJ, hBack⟩ := subgroup_coordinate_matrices B E S a b L hH he haH' hab hbE
  let g := U.subtype.comp f.toMonoidHom
  have hg : Function.Injective g := Subtype.coe_injective.comp f.injective
  have hlat : Y.lattice = M.lattice.comap g := by
    ext x
    have hh := Subgroup.mem_map_iff_mem (K := Y.lattice) (f := f.toMonoidHom) f.injective
      (x := x)
    rw [hΓ] at hh
    exact hh.symm
  have hE' : InvExtensionSpec.ControlledModel E A jExp :=
    controlledModel_mono E hA (by dsimp [jExp]; omega) (c := max c p) ⟨hT.1.trans (pow_le_pow_right₀ (by linarith) (le_max_left _ _)), H, hH, hHA.trans (Q_mono hA (le_max_right _ _)), hE⟩
  have hcompare := hinj A hA N P d e M Y B E hs hP
    (controlledModel_mono B hA (by dsimp [jExp]; omega) ⟨hd, M₀, hM₀, hM₀A, hB₀⟩)
    hE' g (S.incl.comp L.toLieHom) hg hexp
    (fun i j => let ⟨q, hq, hh⟩ := hFwd i j
                ⟨q, hq, hh.trans (h₂.trans (Q_mono hA (by dsimp [jExp]; omega)))⟩)
    ⟨J, hJ, fun i j => let ⟨q, hq, hh⟩ := hBack i j
                      ⟨q, hq, hh.trans (h₃.trans (Q_mono hA (by dsimp [jExp]; omega)))⟩⟩ hlat
  have hCI : iExp ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCJ : jExp ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨P, Y, E, g, L.toLinearEquiv, hP, hg, hexp,
    fun z y => central_exp_commutes T hT.2.2 S rfl U hU (f z) y, hlat,
    controlledModel_mono E hA hCJ hE', ⟨hcompare.1, fun x y => ?_⟩, ?_⟩
  · exact ⟨(hcompare.2 x y).1.trans (mul_le_mul_of_nonneg_right (Q_mono hA hCI)
      (quotientDistance_nonneg E _ _)), (hcompare.2 x y).2.trans
      (mul_le_mul_of_nonneg_right (Q_mono hA hCI) (quotientDistance_nonneg B _ _))⟩
  · intro v
    obtain ⟨D₁, hD₁, hD₁'⟩ := matrix_coordinates b a L.toLinearEquiv.toLinearMap
      (fun i j => by
        have hh := hab.1 i j
        rw [Module.Basis.map_apply] at hh
        exact hh)
    obtain ⟨D₂, hD₂, hD₂'⟩ := matrix_coordinates E.basis b (LinearMap.id (R := ℝ)) hbE.1
    let K := Q A (max c p + 1)
    have heQ := hT.1.trans (power_le_Q hA c)
    have hK (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ Q A p) : (e : ℝ) * x ≤ K :=
      (mul_le_mul heQ hx' hx (Real.exp_pos _).le).trans (Q_mul_bound hA c p)
    have hbound₁ : ‖a.equivFun (L v)‖ ≤ K * ‖b.equivFun v‖ := by
      have hh := RationalOps.realSize D₁ H hD₁ (b.equivFun v)
      rw [Fintype.card_fin, hD₁'] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (hK H (Nat.cast_nonneg _) hHA) (norm_nonneg _))
    have hbound₂ : ‖b.equivFun v‖ ≤ K * ‖E.basis.equivFun v‖ := by
      have hh := RationalOps.realSize D₂ H hD₂ (E.basis.equivFun v)
      rw [Fintype.card_fin, hD₂', LinearMap.id_apply] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (hK H (Nat.cast_nonneg _) hHA) (norm_nonneg _))
    have hηK : (e : ℝ) * Q A c ≤ Q A (max c c + 1) :=
      (mul_le_mul_of_nonneg_right heQ (Real.exp_pos _).le).trans (Q_mul_bound hA c c)
    have hηK' : (e : ℝ) * Q A c ≤ K := hηK.trans (Q_mono hA (by omega))
    have hK₀ : 0 ≤ K := (Real.exp_pos _).le
    calc
      _ ≤ ((e : ℝ) * Q A c) * ‖a.equivFun (L v)‖ :=
        linear_frequency_bound a η (Real.exp_pos _).le hη _
      _ ≤ K * (K * (K * ‖E.basis.equivFun v‖)) :=
        mul_le_mul hηK' (hbound₁.trans (mul_le_mul_of_nonneg_left hbound₂ hK₀)) (norm_nonneg _) hK₀
      _ = (K * K * K) * ‖E.basis.equivFun v‖ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hh := Q_pow_card_bound hA hK₀ (le_refl K) (a := max c p + 1)
          (c := 2) (d := 3) (by nlinarith : (3 : ℝ) ≤ A ^ 2)
        rw [show K * K * K = K ^ 3 by ring]
        exact hh.trans (Q_mono hA (by dsimp [C]; omega))

private theorem intrinsic_phase_bound (s k c : ℕ) :
    ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
      ∀ (P : NilpotentLieGroup.{u,v}) (e : ℕ) (Y : FilteredNilmanifold P k)
        (E : AdaptedIntegralBasis Y e) (φ : P.Algebra →ₗ[ℝ] ℝ) (χ : P.G →* ℂ),
      P.lowerCentral (s + 1) = ⊥ → InvExtensionSpec.ControlledModel E A c →
      (∀ z, |φ z| ≤ Q A c * ‖E.basis.equivFun z‖) →
      (∀ g, χ g = additivePhase (φ (P.log g))) →
      (∀ g ∈ Y.lattice, χ g = 1) →
      ∀ g h : P.G, ‖χ g - χ h‖ ≤ Q A C *
        E.quotientDistance (QuotientGroup.mk g) (QuotientGroup.mk h) := by
  obtain ⟨p, hp⟩ := model_local_bounds.{u,v} Grids.budget s k c
  obtain ⟨q, hq⟩ := multiplication_bounds.{u,v} Grids.budget s k c 0
  let C₀ := max 3 (max c (max p q))
  let C := 3 + C₀
  refine ⟨C, ?_⟩
  intro A hA P e Y E φ χ hs hmodel hφ hχ hΓ g h
  let H := Q A C₀
  have hH : 1 ≤ H := one_le_Q hA _
  have hH₀ : 0 < H := Real.exp_pos _
  have hw (i : ℕ) (hi : i ≤ C₀) : Q A i ≤ H := Q_mono hA hi
  have hπ : 2 * Real.pi ≤ H := by
    have h3 : (8 : ℝ) ≤ A ^ 3 := (by norm_num : (8 : ℝ) ≤ 2 ^ (3 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) hA _)
    exact (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8).trans
      (h3.trans ((power_le_Q hA 3).trans (hw 3 (le_max_left _ _))))
  obtain ⟨hstep, _⟩ := hp A hA P e Y E hs hmodel
  have hprod := hq A hA P e Y E hs hmodel
  let log := ChartSpec.logCoords E.basis
  have hm (x y : P.G) (hx : ‖log x‖ ≤ 1) (hy : ‖log y‖ ≤ 1) :
      ‖log (x * y) - log y‖ ≤ H * ‖log x‖ := by
    have hz : ‖log (1 : P.G)‖ ≤ Q A 0 := by
      change ‖ChartSpec.logCoords E.basis (1 : P.G)‖ ≤ _
      rw [logCoords_one, norm_zero]
      exact (Real.exp_pos _).le
    have hh := MultiplicationBounds.right hprod x 1 y (hx.trans (one_le_Q hA _)) hz (hy.trans (one_le_Q hA _))
    rw [one_mul, logCoords_one, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hw q (by dsimp [C₀]; omega)) (norm_nonneg _))
  have hshort (u : P.G) (ε : ℝ) (hε : E.chainDistance 1 u < ε) (hε' : H ^ 2 * ε ≤ 1) :
      ‖log u‖ ≤ H ^ 2 * ε := by
    simp only [pow_two] at hε' ⊢
    exact short_chain_log E hH hH
      (fun x y hxy => (hstep x y hxy).trans
        (mul_le_mul_of_nonneg_right (hw p (by dsimp [C₀]; omega)) (stepCost_nonneg E x y)))
      hm u hε hε'
  have hbudget : 2 * H ^ 4 ≤ Q A C := by
    have h8 : (8 : ℝ) ≤ A ^ 3 := (by norm_num : (8 : ℝ) ≤ 2 ^ (3 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) hA _)
    have hb := Q_pow_card_bound hA hH₀.le (le_refl H) (a := C₀) (c := 3) (d := 8) h8
    refine le_trans ?_ hb
    have hh : 2 ≤ H ^ 4 := by
      have hp' : (2 : ℝ) ≤ H := by linarith [Real.pi_gt_three]
      exact hp'.trans (by simpa using pow_le_pow_right₀ hH (show 1 ≤ 4 by decide))
    calc
      _ ≤ H ^ 4 * H ^ 4 := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have hn (x : P.G) : ‖χ x‖ = 1 := hχ x ▸ phase_norm _
  have hdia : ‖χ g - χ h‖ ≤ 2 := by simpa [hn, one_add_one_eq_two] using norm_sub_le (χ g) (χ h)
  apply le_trans _ (mul_le_mul_of_nonneg_right hbudget (quotientDistance_nonneg E _ _))
  apply quotient_bound_from_matches (by positivity : 0 ≤ 2 * H ^ 4)
    (r := (H ^ 4)⁻¹) (by rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]) hdia
  intro ε hε hε'
  obtain ⟨γ, hγ⟩ := coset_small_match E g h hε
  let u := g * (γ : P.G) * h⁻¹
  have heu : H ^ 4 * ε ≤ 1 := by
    calc
      _ ≤ H ^ 4 * (H ^ 4)⁻¹ := mul_le_mul_of_nonneg_left hε' (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hε₀ : 0 ≤ ε := (chainDistance_nonneg E _ _).trans hγ.le
  have hlog := hshort u ε hγ
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH (show 2 ≤ 4 by decide)) hε₀).trans heu)
  have heq : χ u * χ h = χ g := by
    dsimp only [u]
    rw [← map_mul, show g * (γ : P.G) * h⁻¹ * h = g * γ by group, map_mul,
      hΓ γ γ.2, mul_one]
  rw [← heq, ← sub_one_mul, norm_mul, hn, mul_one, hχ u]
  calc
    _ ≤ (2 * Real.pi) * |φ (P.log u)| := phase_sub_one _
    _ ≤ H * (H * (H ^ 2 * ε)) := mul_le_mul hπ
      ((hφ _).trans ((mul_le_mul_of_nonneg_right (hw c (by dsimp [C₀]; omega))
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hlog hH₀.le))) (abs_nonneg _) hH₀.le
    _ ≤ _ := by nlinarith only [mul_nonneg (pow_nonneg hH₀.le 4) hε₀]

open private quotientDistance_le_of_lift from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem central_translation_isometry {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (z : N.G)
    (hz : ∀ p, Commute z p) (x y : M.Quotient) :
    B.quotientDistance (z • x) (z • y) = B.quotientDistance x y := by
  have hle (a : N.G) (ha : ∀ p, Commute a p) (x y : M.Quotient) :
      B.quotientDistance (a • x) (a • y) ≤ B.quotientDistance x y := by
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective y
    change B.quotientDistance (QuotientGroup.mk (a * p)) (QuotientGroup.mk (a * q)) ≤ _
    simpa only [one_mul] using quotientDistance_le_of_lift B B (a * ·) 1 zero_le_one
      (fun p γ => by rw [← mul_assoc, QuotientGroup.mk_mul_of_mem _ γ.2])
      (fun p q => by rw [(ha p).eq, (ha q).eq, ChainMetric.chainDistance_mul_right, one_mul])
      p q
  refine le_antisymm (hle z hz x y) ?_
  simpa only [smul_smul, inv_mul_cancel, one_smul] using
    hle z⁻¹ (fun p => (hz p).inv_left) (z • x) (z • y)

private theorem continuous_of_quotient_bound {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    {L : ℝ} (hL : 0 ≤ L) (h : ∀ x y, ‖F x - F y‖ ≤ L * B.quotientDistance x y) :
    Continuous F := by
  obtain ⟨⟨m, hm, hd⟩, _⟩ := ChainMetric.quotientMetric N k d M B
  change @Continuous M.Quotient ℂ (inferInstance : TopologicalSpace M.Quotient) _ F
  rw [← hm]
  letI := m
  have hlip : LipschitzWith ⟨L, hL⟩ F := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, hd x y]
    exact h x y
  exact hlip.continuous

open MeasureTheory MeasureTheory.Measure

set_option maxHeartbeats 1000000 in
theorem existsUnitVector : existsUnitVectorStatement.{u,v} := by
  classical
  intro s k c
  obtain ⟨C₁, hreal⟩ := controlled_central_realization.{u,v} s k c
  obtain ⟨C₂, hphase⟩ := intrinsic_phase_bound.{u,v} s k C₁
  obtain ⟨C₃, hshift⟩ := controlled_translation s k c
  let b := max (max C₂ C₁ + 1) C₃ + 1
  let p := max 3 b + 1
  obtain ⟨C₄, hnet⟩ := quotient_net.{u,v} s k c p
  let C := max 4 (max C₄ b + 1) + 1
  refine ⟨C, ?_⟩
  intro A hA N d e M B T a η hs hmodel hT hη hint
  obtain ⟨P, Y, E, f, L, hP, hf, hfexp, hcomm, hlat, hmodelE, hcmp, hηE⟩ :=
    hreal A hA N d e M B T a η hs hmodel hT hint
  letI : CommGroup P.G :=
    { P.group with mul_comm := fun g h => hf (by rw [map_mul, map_mul, (hcomm g (f h)).eq]) }
  letI : Y.lattice.Normal := inferInstance
  letI : DiscreteTopology Y.lattice := Y.isLattice.1
  letI : CompactSpace Y.Quotient := Y.isLattice.2
  letI : T1Space Y.Quotient := QuotientGroup.t1Space_iff.mpr Y.lattice.isClosed_of_discreteTopology
  letI : T2Space Y.Quotient := inferInstance
  letI : MeasurableSpace Y.Quotient := borel _
  letI : BorelSpace Y.Quotient := ⟨rfl⟩
  let whole : TopologicalSpace.PositiveCompacts Y.Quotient :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := haarMeasure whole
  letI : IsProbabilityMeasure μ := ⟨haarMeasure_self (K₀ := whole)⟩
  let φ := η.comp L.toLinearMap
  let S : LieSubalgebra ℝ N.Algebra :=
    { toSubmodule := T
      lie_mem' := fun {x y} hx _ => by
        change ⁅x, y⁆ ∈ T
        rw [hT.2.2 ⟨x, hx⟩ y]
        exact T.zero_mem }
  have hS (x y : S) : ⁅x, y⁆ = 0 := by
    apply Subtype.ext
    exact hT.2.2 x y
  have hfLog (g : P.G) : f g = N.exp (L (P.log g) : N.Algebra) :=
    (congrArg f ((Bch.diffeomorphism P).2.1 g)).symm.trans (hfexp (P.log g))
  have hlogmul (g h : P.G) : P.log (g * h) = P.log g + P.log h := by
    apply L.injective
    apply Subtype.coe_injective
    apply (Bch.diffeomorphism N).1.injective
    change N.exp (L (P.log (g * h)) : N.Algebra) =
      N.exp (L (P.log g + P.log h) : N.Algebra)
    rw [← hfLog, map_add]
    exact (f.map_mul g h).trans (by
      rw [hfLog g, hfLog h]
      exact (central_exp_add hs S hS (L (P.log g)) (L (P.log h))).symm)
  let ψ : P.G →* ℂ :=
    { toFun := fun g => additivePhase (φ (P.log g))
      map_one' := by
        rw [show P.log 1 = 0 from (ExpDerivative.exponential P).1.1 ▸ (Bch.diffeomorphism P).1 0,
          map_zero]
        exact_mod_cast phase_int 0
      map_mul' := fun g h => by simp only [hlogmul, map_add, phase_add] }
  have hψΓ (g : P.G) (hg : g ∈ Y.lattice) : ψ g = 1 := by
    have hm : N.exp (L (P.log g) : N.Algebra) ∈ M.lattice := by
      rw [← hfLog]
      exact Subgroup.mem_comap.mp (hlat ▸ hg)
    obtain ⟨n, hn⟩ := hη (L (P.log g)) hm
    change additivePhase (η (L (P.log g))) = 1
    rw [hn, phase_int]
  let χ : Y.Quotient →* ℂ := QuotientGroup.lift Y.lattice ψ hψΓ
  have hχmk (g : P.G) : χ (QuotientGroup.mk g) = ψ g := rfl
  have hχnorm (q : Y.Quotient) : ‖χ q‖ = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact phase_norm _
  have hχcont : Continuous χ := by
    rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    exact (by
      unfold additivePhase
      continuity : Continuous (fun x : ℝ => additivePhase x)).comp
      (φ.continuous_of_finiteDimensional.comp (Bch.diffeomorphism P).2.2.2.continuous)
  let τ : P.G →* Function.End M.Quotient := MulAction.toEndHom.comp f
  have hτ (g : P.G) (hg : g ∈ Y.lattice) : τ g = 1 := by
    funext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change (QuotientGroup.mk (f g * x) : M.Quotient) = QuotientGroup.mk x
    rw [(hcomm g x).eq, QuotientGroup.mk_mul_of_mem]
    exact Subgroup.mem_comap.mp (hlat ▸ hg)
  letI : MulAction Y.Quotient M.Quotient := MulAction.ofEndHom (QuotientGroup.lift Y.lattice τ hτ)
  have hsmul (g : P.G) (x : M.Quotient) : (QuotientGroup.mk g : Y.Quotient) • x = f g • x := rfl
  have hact (x : M.Quotient) : Continuous (fun z : Y.Quotient => z • x) := by
    rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    have hfcont : Continuous f := by
      change Continuous (fun g : P.G => f g)
      simp_rw [hfLog]
      exact (Bch.diffeomorphism N).2.2.1.continuous.comp
        ((L.toLinearMap.continuous_of_finiteDimensional.comp
          (Bch.diffeomorphism P).2.2.2.continuous).subtype_val)
    change Continuous (fun g : P.G => (QuotientGroup.mk g : Y.Quotient) • x)
    simp only [hsmul]
    exact hfcont.smul (continuous_const (y := x))
  have hiso (z : Y.Quotient) (x y : M.Quotient) :
      B.quotientDistance (z • x) (z • y) = B.quotientDistance x y := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    simpa only [hsmul] using central_translation_isometry B (f g) (hcomm g) x y
  let K := Q A b
  have hK : 1 ≤ K := one_le_Q hA _
  have hK₀ : 0 < K := Real.exp_pos _
  have hcharacter (x : M.Quotient) (z w : Y.Quotient) :
      ‖χ z - χ w‖ ≤ K * B.quotientDistance (z • x) (w • x) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective w
    obtain ⟨t, ht, htrans⟩ := hshift A hA N d M B hs hmodel x
    have heq (u : P.G) : f u • x = t • (QuotientGroup.mk (f u) : M.Quotient) := by
      rw [← ht]
      change (QuotientGroup.mk (f u * t) : M.Quotient) = QuotientGroup.mk (t * f u)
      rw [(hcomm u t).eq]
    let g₀ : M.Quotient := QuotientGroup.mk (f g)
    let h₀ : M.Quotient := QuotientGroup.mk (f h)
    have hb : E.quotientDistance (QuotientGroup.mk g) (QuotientGroup.mk h) ≤
        Q A C₁ * B.quotientDistance g₀ h₀ :=
      (hcmp.2 (QuotientGroup.mk g) (QuotientGroup.mk h)).2
    have hf' := hphase A hA P e Y E φ ψ hP hmodelE hηE (fun _ => rfl) hψΓ g h
    have hK' : Q A C₂ * Q A C₁ * Q A C₃ ≤ K :=
      (mul_le_mul_of_nonneg_right (Q_mul_bound hA C₂ C₁) (Real.exp_pos _).le).trans
        (Q_mul_bound hA (max C₂ C₁ + 1) C₃)
    simp only [hsmul, hχmk, heq]
    calc
      _ ≤ Q A C₂ * E.quotientDistance (QuotientGroup.mk g) (QuotientGroup.mk h) := hf'
      _ ≤ Q A C₂ * (Q A C₁ * B.quotientDistance g₀ h₀) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ ≤ Q A C₂ * (Q A C₁ * (Q A C₃ * B.quotientDistance (t • g₀) (t • h₀))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (htrans g₀ h₀).2 (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ _ := by
        simp only [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hK' (quotientDistance_nonneg B _ _)
  obtain ⟨m, center, hm, hcover⟩ := hnet A hA N d M B hs hmodel
  have hsection (x₀ : M.Quotient) :
      ∃ P : M.Quotient → ℂ, P x₀ = 1 ∧
        (∀ x y, ‖P x - P y‖ ≤ (2 * K) * B.quotientDistance x y) ∧
        ∀ (g : Y.Quotient) x, P (g • x) = χ g * P x := by
    let S₀ := Set.range (fun g : Y.Quotient => g • x₀)
    have hi : Function.Injective (fun g : Y.Quotient => g • x₀) := by
      intro z w
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective w
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x₀
      intro he
      simp only [hsmul] at he
      apply hcmp.1
      change (QuotientGroup.mk (f g * t) : M.Quotient) = QuotientGroup.mk (f h * t) at he
      rw [(hcomm g t).eq, (hcomm h t).eq] at he
      change t • (QuotientGroup.mk (f g) : M.Quotient) =
        t • (QuotientGroup.mk (f h) : M.Quotient) at he
      change (QuotientGroup.mk (f g) : M.Quotient) = QuotientGroup.mk (f h)
      simpa only [smul_smul, inv_mul_cancel, one_smul] using congrArg (t⁻¹ • ·) he
    let F₀ (x : S₀) := χ (Classical.choose x.2)
    have hF₀ (g : Y.Quotient) : F₀ ⟨g • x₀, ⟨g, rfl⟩⟩ = χ g :=
      congrArg χ (hi (Classical.choose_spec (show g • x₀ ∈ S₀ from ⟨g, rfl⟩)))
    obtain ⟨F, hF, hFbound, hFlip⟩ := InvExtension.extension N k d M B S₀ F₀ 1 K
      zero_le_one hK₀.le (fun x => (hχnorm _).le) (fun x y => by
        rw [dist_eq_norm]
        have hh := hcharacter x₀ (Classical.choose x.2) (Classical.choose y.2)
        have hx : Classical.choose x.2 • x₀ = (x : M.Quotient) := Classical.choose_spec x.2
        have hy : Classical.choose y.2 • x₀ = (y : M.Quotient) := Classical.choose_spec y.2
        rw [hx, hy] at hh
        exact hh)
    have hFlip' (x y : M.Quotient) : ‖F x - F y‖ ≤ (2 * K) * B.quotientDistance x y :=
      dist_eq_norm (F x) (F y) ▸ hFlip x y
    obtain ⟨P, hP₀, _, hPlip, hPeq⟩ := projectOrbitCharacter μ B.quotientDistance hiso hact
      χ hχcont hχnorm x₀ F (continuous_of_quotient_bound B F (by positivity) hFlip')
      (fun g => (hF ⟨g • x₀, ⟨g, rfl⟩⟩).trans (hF₀ g)) 2 (2 * K)
      (by simpa only [mul_one] using hFbound) hFlip'
    exact ⟨P, hP₀, hPlip, hPeq⟩
  choose sectionFn hP₀ hPlip hPeq using (fun j : Fin m => hsection (center j))
  have h4 : (4 : ℝ) ≤ Q A 3 := by
    have hh : (4 : ℝ) ≤ A ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hA 3]
    exact hh.trans (power_le_Q hA 3)
  have hmesh : (2 * K) * precision A p ≤ 1 / 2 := by
    have hh : 4 * K ≤ Q A p :=
      (mul_le_mul_of_nonneg_right h4 hK₀.le).trans (Q_mul_bound hA 3 b)
    unfold precision
    rw [mul_one_div]
    apply (div_le_iff₀ (show 0 < Q A p from Real.exp_pos _)).mpr
    linarith only [hh]
  obtain ⟨Θ, hunit, hlip, heq⟩ := normalizeSections B.quotientDistance χ hχnorm sectionFn (2 * K)
    hPlip (fun x => by
      obtain ⟨j, hj⟩ := hcover x
      have hh := (hPlip j x (center j)).trans ((mul_le_mul_of_nonneg_left hj (by positivity)).trans hmesh)
      rw [hP₀ j] at hh
      have hb := norm_sub_norm_le (1 : ℂ) (sectionFn j x)
      rw [norm_one, norm_sub_rev] at hb
      exact ⟨j, by linarith⟩) hPeq
  refine ⟨m, Θ, ⟨hm.trans (Q_mono hA (by dsimp [C]; omega)), ?_⟩, hunit,
    hT.2.2, hη, ?_⟩
  · refine ⟨1, 4 * m * (2 * K), zero_le_one, by positivity, ?_, fun x => (hunit x).le, hlip⟩
    have hbase : (m : ℝ) * K ≤ Q A (max C₄ b + 1) :=
      (mul_le_mul_of_nonneg_right hm hK₀.le).trans (Q_mul_bound hA C₄ b)
    let W := Q A (max C₄ b + 1)
    have h16 : (16 : ℝ) ≤ Q A 4 :=
      ((by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℕ)).trans
        (pow_le_pow_left₀ (by norm_num) hA _)).trans (power_le_Q hA 4)
    calc
      _ ≤ 16 * W := by dsimp only [W] at *; nlinarith [one_le_Q hA (max C₄ b + 1)]
      _ ≤ _ := (mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le).trans (Q_mul_bound hA _ _)
  · intro z x j
    let g := P.exp (L.symm z)
    have hg : f g = N.exp (z : N.Algebra) := by rw [show g = P.exp (L.symm z) by rfl, hfexp, L.apply_symm_apply]
    have hch : χ (QuotientGroup.mk g) = additivePhase (η z) := by
      change additivePhase (η (L (P.log (P.exp (L.symm z))))) = _
      rw [(Bch.diffeomorphism P).1 _, L.apply_symm_apply]
    simpa only [hsmul, hg, hch] using heq (QuotientGroup.mk g) x j

end LocalUniformity.InvUnit
