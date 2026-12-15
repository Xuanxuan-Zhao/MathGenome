import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticExchange
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticEnergy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticNormCharacter
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoisson
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSecondPoissonExpand
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticExchange

open LocalUniformity.Eisenstein CompletedSpec FixedSpec CoeffSpec
open FirstPoissonGroupedSpec (pairedIndices inclusionDivisors)
open Spec
open Classical

open private idealMul idealNorm_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private columnIndices_finite pairedIndices_equiv goodSquarefree_mul norm_sextic_le
  norm_idealMobius_le majorant_sq_summable sextic_sq_indicator
  idealCount_linear sum_paired_diagonal inclusionDivisors_finite from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoisson
open private mobius_mul_squarefree mobius_norm_one mul_star_of_norm_one dual_summand_support
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSecondPoissonExpand
open private unitIdeal generator_unitIdeal normalizedGaussUnit from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private sextic_inv from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pair
open private arch_norm arch_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar
open private eulerDensity_eq primes prime_mem_primes q_top from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveKernel

noncomputable section

private abbrev Columns {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (D : PositiveScale) :=
  RowsSpec.columnIndices (exclusions ψ) (2 * D.val) (fun _ => True)

private theorem valid {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ValidExclusions (moduli ψ) (exclusions ψ) :=
  SexticNormCharacter.valid_exclusions ψ

private theorem norm_twist_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (n : NonzeroIdeal) : ‖twist ψ v n‖ ≤ 1 := by
  rw [twist, norm_mul, arch_norm, mul_one]
  exact ψ.norm_le_one _

private theorem norm_column_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (W : SexticEnergy.Spec.weightValue) (D : PositiveScale) (n : NonzeroIdeal)
    (hn : IsGood (exclusions ψ) n.val) (z : Integer) :
    ‖originalColumn ψ v W D n z‖ ≤ ‖W.val ((idealNorm n : ℝ) / D.val)‖ := by
  simp only [originalColumn, norm_mul, norm_star]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  calc
    _ ≤ (1 : ℝ) * 1 * 1 := by
      gcongr
      · exact norm_idealMobius_le n
      · exact norm_twist_le ψ v n
      · exact norm_sextic_le ⟨valid ψ, hn⟩ z
    _ = 1 := by norm_num

private theorem sum_columns {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (W : SexticEnergy.Spec.weightValue) (D : PositiveScale) (z : Integer)
    [Fintype (Columns ψ D)] :
    SexticEnergy.Spec.idealSumValue ψ v W D z =
      ∑ n : Columns ψ D, originalColumn ψ v W D n.val z := by
  let e : Columns ψ D → SquarefreeGoodIdeal (exclusions ψ) :=
    fun n => ⟨⟨n.val, n.property.1.1⟩, n.property.1.2⟩
  rw [SexticEnergy.Spec.idealSumValue, tsum_eq_sum (s := Finset.univ.map
    (⟨e, fun x y h => Subtype.ext (congrArg (fun n => n.val.val) h)⟩ :
      Columns ψ D ↪ SquarefreeGoodIdeal (exclusions ψ)))]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro n _
    change (idealMobius n.val : ℂ) * characterSequence ψ (idealNorm n.val) *
      LocalUniformity.archimedeanTwist v (idealNorm n.val) * star (sexticSymbol n.val z) *
        W.val ((idealNorm n.val : ℝ) / D.val) = originalColumn ψ v W D n.val z
    simp only [originalColumn, twist, mul_assoc]
  · intro n hn
    have hcut : 2 * D.val < (idealNorm n.val.val : ℝ) := by
      apply lt_of_not_ge
      intro h
      exact hn (Finset.mem_map.mpr
        ⟨⟨n.val.val, ⟨n.val.property, n.property⟩, h, trivial⟩, Finset.mem_univ _, rfl⟩)
    have hW : W.val ((idealNorm n.val.val : ℝ) / D.val) = 0 := by
      by_contra h
      have hs := W.property.2 h
      have hle : (idealNorm n.val.val : ℝ) / D.val ≤ 2 := hs.2
      exact hcut.not_ge ((div_le_iff₀ D.property).mp hle)
    simp [hW]

theorem absolute_convergence : Spec.absoluteConvergence := by
  intro q _ ψ v W D Φ f CΦ hD hΦ
  let : Fintype (Columns ψ D) := (columnIndices_finite (exclusions ψ) _ _).fintype
  obtain ⟨C, hC, hrad⟩ := SexticIdealSizes.radial_sum Φ f CΦ hΦ
  apply Summable.norm
  apply majorant_sq_summable (hrad D.val (by linarith)).1
    (fun z => hΦ.2.2.1 _ (div_nonneg (sq_nonneg _) D.property.le))
  intro z
  rw [sum_columns]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ =>
    norm_column_le ψ v W D n.val n.property.1.1 z))

private theorem grouped_energy {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (W : SexticEnergy.Spec.weightValue) (D : PositiveScale)
    {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hD : 2 ≤ D.val) (hΦ : SexticIdeals.Spec.majorantValue Φ f CΦ) :
    (SexticEnergy.Spec.energyValue ψ v W Φ D : ℂ) =
      ∑ᶠ p : Pairs ψ D, ∑' z : Integer,
        (Φ (PairSpec.integralNorm z / D.val) : ℂ) *
          (originalColumn ψ v W D (idealMul (p.val.1,p.val.2.1)) z *
           star (originalColumn ψ v W D (idealMul (p.val.1,p.val.2.2)) z)) := by
  let X := Columns ψ D
  let : Fintype X := (columnIndices_finite (exclusions ψ) _ _).fintype
  let e := pairedIndices_equiv (valid ψ) (2 * D.val)
  let : Fintype (Pairs ψ D) := Fintype.ofEquiv (X × X) e.symm
  let w (z : Integer) : ℂ := Φ (PairSpec.integralNorm z / D.val)
  let u (n : X) (z : Integer) := originalColumn ψ v W D n.val z
  let A (p : X × X) (z : Integer) := w z * (u p.1 z * star (u p.2 z))
  obtain ⟨C, hC, hrad⟩ := SexticIdealSizes.radial_sum Φ f CΦ hΦ
  have hw : Summable w := Complex.ofRealCLM.summable (hrad D.val (by linarith)).1
  have hs (p : X × X) : Summable (A p) := by
    apply (hw.norm.mul_right
      (‖W.val ((idealNorm p.1.val : ℝ) / D.val)‖ *
        ‖W.val ((idealNorm p.2.val : ℝ) / D.val)‖)).of_norm_bounded
    intro z
    simp only [A, norm_mul, norm_star, u]
    gcongr
    · exact norm_column_le ψ v W D p.1.val p.1.property.1.1 z
    · exact norm_column_le ψ v W D p.2.val p.2.property.1.1 z
  have hpoint (z : Integer) :
      w z * ((‖SexticEnergy.Spec.idealSumValue ψ v W D z‖ ^ 2 : ℝ) : ℂ) =
        ∑ p : X × X, A p z := by
    rw [sum_columns, Complex.ofReal_pow, ← Complex.mul_conj', Fintype.sum_prod_type]
    change w z * ((∑ n : X, u n z) * star (∑ n : X, u n z)) = _
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum, A]
    exact Finset.sum_comm
  rw [SexticEnergy.Spec.energyValue, Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul]
  change (∑' z : Integer, w z * ((‖SexticEnergy.Spec.idealSumValue ψ v W D z‖ ^ 2 : ℝ) : ℂ)) = _
  simp_rw [hpoint]
  rw [Summable.tsum_finsetSum (fun p _ => hs p), finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

private theorem twist_mul {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (g b : NonzeroIdeal) : twist ψ v (idealMul (g,b)) = twist ψ v g * twist ψ v b := by
  simp only [twist, idealNorm_mul, characterSequence, LocalUniformity.characterSequence,
    Nat.cast_mul, map_mul, arch_mul v (ZCount.ideal_norm_pos g) (ZCount.ideal_norm_pos b)]
  ring

private theorem norm_twist_good {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) (v : ℝ) (g : NonzeroIdeal) (hg : IsGood (exclusions ψ) g.val) :
    ‖twist ψ v g‖ = 1 := by
  obtain ⟨hv, M, hm, hM, hfinite, _, _, ⟨ξ, hξ⟩, _⟩ :=
    SexticNormCharacter.fixed_residue_data ψ hψ
  let : Finite (PrimaryResidues M hm) := hfinite
  rw [twist, norm_mul, arch_norm, mul_one]
  change ‖ψ (idealNorm g : ZMod q)‖ = 1
  rw [← hξ g hg]
  exact ξ.norm_apply _

private theorem column_factor {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (W : SexticEnergy.Spec.weightValue) (D : PositiveScale) (g b : NonzeroIdeal)
    (hs : Squarefree (idealMul (g,b))) (z : Integer) :
    originalColumn ψ v W D (idealMul (g,b)) z =
      ((idealMobius g : ℂ) * twist ψ v g * star (sexticSymbol g z)) *
        (columnWeight ψ v W D g b * (idealMobius b : ℂ) * star (sexticSymbol b z)) := by
  rw [originalColumn, mobius_mul_squarefree rfl hs, Int.cast_mul, twist_mul, idealNorm_mul,
    Nat.cast_mul, show sexticSymbol (idealMul (g,b)) z = sexticSymbol g z * sexticSymbol b z
      from Symbols.symbol_mul_denominator 6 1 g b _ z rfl]
  simp only [columnWeight, star_mul]
  ring

private theorem block_identity {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) (v : ℝ) (W : SexticEnergy.Spec.weightValue) (D : PositiveScale)
    {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ f CΦ)
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3)
    (hM : AdmissibleModulus (moduli ψ) (exclusions ψ) M) (p : Pairs ψ D) :
    (∑' z : Integer, (Φ (PairSpec.integralNorm z / D.val) : ℂ) *
        (originalColumn ψ v W D (idealMul (p.val.1,p.val.2.1)) z *
         star (originalColumn ψ v W D (idealMul (p.val.1,p.val.2.2)) z))) =
      block ψ v W D (M := M) (hm := hm) f (fun F => ∑' h, F h) p := by
  obtain ⟨⟨g,b,c⟩, hg,hb,hc,hgb,hgc,hbc,_,_⟩ := p
  let w := columnWeight ψ v W D g b * star (columnWeight ψ v W D g c)
  let A := PairSpec.coefficient false b * star (PairSpec.coefficient false c)
  let P (z : Integer) := if principal z ⊔ g.val = ⊤ then
    PairSpec.pairing b c (-1) z * (Φ (PairSpec.integralNorm z / D.val) : ℂ) else 0
  have hpoint (z : Integer) :
      (Φ (PairSpec.integralNorm z / D.val) : ℂ) *
        (originalColumn ψ v W D (idealMul (g,b)) z *
          star (originalColumn ψ v W D (idealMul (g,c)) z)) = (w * A) * P z := by
    rw [column_factor ψ v W D g b (goodSquarefree_mul (valid ψ) hg hb hgb).2,
      column_factor ψ v W D g c (goodSquarefree_mul (valid ψ) hg hc hgc).2]
    let a := (idealMobius g : ℂ) * twist ψ v g
    have ha : a * star a = 1 := mul_star_of_norm_one (by
      rw [show a = (idealMobius g : ℂ) * twist ψ v g from rfl, norm_mul,
        mobius_norm_one hg.2, norm_twist_good ψ hψ v g hg.1, mul_one])
    calc
      _ = (a * star a) * (sexticSymbol g z * star (sexticSymbol g z)) *
            ((w * A) * (PairSpec.pairing b c (-1) z *
              (Φ (PairSpec.integralNorm z / D.val) : ℂ))) := by
        simp only [a, w, A, PairSpec.coefficient, Bool.false_eq_true, ite_false,
          PairSpec.pairing, sextic_inv b ⟨valid ψ,hb.1⟩, sextic_inv c ⟨valid ψ,hc.1⟩,
          star_mul, star_star]
        ring
      _ = _ := by
        rw [ha, one_mul, sextic_sq_indicator ⟨valid ψ,hg.1⟩, sup_comm g.val (principal z)]
        by_cases hz : principal z ⊔ g.val = ⊤ <;> simp [P, hz]
  change (∑' z : Integer, (Φ (PairSpec.integralNorm z / D.val) : ℂ) *
    (originalColumn ψ v W D (idealMul (g,b)) z *
      star (originalColumn ψ v W D (idealMul (g,c)) z))) = _
  simp_rw [hpoint]
  rw [tsum_mul_left, mul_assoc w]
  have hex := (ZFixed.representatives (moduli ψ) (exclusions ψ) M hm (valid ψ) hM).2.1
  have hp := Pair.interchange (moduli ψ) (exclusions ψ) b c g
    ⟨valid ψ,hb.1⟩ ⟨valid ψ,hc.1⟩ ⟨valid ψ,hg.1⟩ hb.2 hc.2 hbc
    ((sup_comm b.val g.val).trans hgb) ((sup_comm c.val g.val).trans hgc)
    M hm hM _ _ (Classical.epsilon_spec (hex b hb.1)) (Classical.epsilon_spec (hex c hc.1))
    false D.val D.property (fun s => (Φ s : ℂ)) f hΦ.2.2.2.2.1
  change A * (∑' z, P z) = _ at hp
  rw [hp]
  simp only [block, w, PairSpec.coefficient, PairSpec.exponent, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, dualFrequency, mul_assoc]

theorem energy_expansion : Spec.energyExpansion := by
  intro q _ ψ hψ v W D Φ f CΦ hD hΦ M hm hM
  rw [grouped_energy ψ v W D hD hΦ]
  exact finsum_congr (block_identity ψ hψ v W D hΦ M hm hM)

theorem mobius_density : Spec.mobiusDensity := by
  intro g hg
  change (∑ᶠ e : NonzeroIdeal, if g.val ≤ e.val then
    (idealMobius e : ℝ) / SieveKernelSpec.q e.val else 0) ∈ Set.Icc (0 : ℝ) 1
  rw [ZSieveKernel.eulerDensity_divisor_sum g hg, eulerDensity_eq]
  have hb (p : Ideal Integer) (hp : p ∈ primes g) :
      0 ≤ 1 - (SieveKernelSpec.q p)⁻¹ ∧ 1 - (SieveKernelSpec.q p)⁻¹ ≤ 1 := by
    have h : (1 : ℝ) ≤ SieveKernelSpec.q p := by
      let P : NonzeroIdeal := ⟨p, (prime_mem_primes hp).ne_zero⟩
      change (1 : ℝ) ≤ (idealNorm P : ℝ)
      exact_mod_cast (ZCount.ideal_norm_pos P : 1 ≤ idealNorm P)
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h), sub_le_self _ (by positivity)⟩
  exact ⟨Finset.prod_nonneg fun p hp => (hb p hp).1,
    Finset.prod_le_one₀ (fun p hp => (hb p hp).1) (fun p hp => (hb p hp).2)⟩

private def density (g : NonzeroIdeal) : ℝ :=
  ∑ᶠ e : NonzeroIdeal, if g.val ≤ e.val then (idealMobius e : ℝ) / (idealNorm e : ℝ) else 0

private theorem complex_density (g : NonzeroIdeal) :
    (∑ᶠ e : NonzeroIdeal, if g.val ≤ e.val then (idealMobius e : ℂ) / (idealNorm e : ℂ) else 0) =
      (density g : ℂ) := by
  unfold density
  have hs : (Function.support (fun e : NonzeroIdeal =>
      if g.val ≤ e.val then (idealMobius e : ℝ) / (idealNorm e : ℝ) else 0)).Finite :=
    (inclusionDivisors_finite g).subset (fun e he => by
      by_contra h
      exact he (ite_eq_right h))
  change _ = Complex.ofRealHom _
  rw [map_finsum Complex.ofRealHom hs]
  apply finsum_congr
  intro e
  by_cases h : g.val ≤ e.val <;> simp [h]

private theorem block_at_zero {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue) (D : PositiveScale) (f : SchwartzMap ℂ ℂ)
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3)
    (hM : AdmissibleModulus (moduli ψ) (exclusions ψ) M) (p : Pairs ψ D) :
    block ψ v W D (M := M) (hm := hm) f (fun F => F 0) p =
      if p.val.2.1.val = ⊤ ∧ p.val.2.2.val = ⊤ then
        (D.val : ℂ) * RadialSpec.profile (fourier f) 0 *
          ((‖W.val ((idealNorm p.val.1 : ℝ) / D.val)‖ ^ 2 : ℝ) : ℂ) *
          (density p.val.1 : ℂ)
      else 0 := by
  obtain ⟨⟨g,b,c⟩, hg,hb,hc,hgb,hgc,hbc,_,_⟩ := p
  have hz := Pair.zero_frequency (moduli ψ) (exclusions ψ) b c
    ⟨valid ψ,hb.1⟩ ⟨valid ψ,hc.1⟩ true
  change PairSpec.pairing b c 1 0 = _ at hz
  simp only [block, dualFrequency, hz, PairSpec.integralNorm, map_zero, normSquared,
    norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
  by_cases h : b.val = ⊤ ∧ c.val = ⊤
  · have hb' : b = unitIdeal := Subtype.ext h.1
    have hc' : c = unitIdeal := Subtype.ext h.2
    subst b c
    have hq : idealNorm unitIdeal = 1 := by
      have hq' : (idealNorm unitIdeal : ℝ) = 1 := q_top
      exact_mod_cast hq'
    have ha : aValue unitIdeal = 1 := by
      simp [aValue, generator_unitIdeal, normalizedGaussUnit unitIdeal rfl, angular]
    obtain ⟨G, R, hG, _, hG1, _⟩ := ZFixed.phases (moduli ψ) (exclusions ψ) M hm (valid ψ) hM
    have hp : PairSpec.phaseAt (M := M) (hm := hm) (exclusions ψ) 1 = 1 := by
      unfold PairSpec.phaseAt
      have hs := Classical.epsilon_spec
        ((ZFixed.representatives (moduli ψ) (exclusions ψ) M hm (valid ψ) hM).2.2 1)
      exact (hG _ _ hs.1 hs.2).symm.trans hG1
    have ht : twist ψ v unitIdeal = 1 := by
      simp [twist, hq, characterSequence, LocalUniformity.characterSequence,
        LocalUniformity.archimedeanTwist]
    have hsum :
        (∑ᶠ e : NonzeroIdeal, if g.val ≤ e.val then
          ((idealMobius e : ℂ) / (idealNorm e : ℂ)) * RadialSpec.profile (fourier f) 0 else 0) =
          (density g : ℂ) * RadialSpec.profile (fourier f) 0 := by
      let m (e : NonzeroIdeal) : ℂ :=
        if g.val ≤ e.val then (idealMobius e : ℂ) / (idealNorm e : ℂ) else 0
      have hs : (Function.support m).Finite := (inclusionDivisors_finite g).subset (fun e he => by
        by_contra hne
        exact he (ite_eq_right hne))
      rw [← complex_density]
      change _ = (∑ᶠ e, m e) * _
      rw [finsum_mul' m _ hs]
      apply finsum_congr
      intro e
      dsimp only [m]
      by_cases he : g.val ≤ e.val
      · rw [ite_eq_left he, ite_eq_left he]
      · rw [ite_eq_right he, ite_eq_right he, zero_mul]
    simp only [ite_eq_left h, one_mul, hq, Nat.cast_one, mul_one, Real.sqrt_one, div_one, ha,
      star_one, columnWeight, ht, div_self', hp, PairSpec.pairing,
      Symbols.symbol_unit_denominator 6 unitIdeal _ _ rfl, hsum]
    let w := W.val ((idealNorm g : ℝ) / D.val)
    have hw : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      change w * (starRingEnd ℂ) w = _
      simpa only [Complex.ofReal_pow] using Complex.mul_conj' w
    change w * star w * (D.val : ℂ) * _ = _
    rw [hw]
    ring
  · simp [h, finsum_zero]

theorem zero_frequency_bound : Spec.zeroFrequencyBound := by
  intro q _ ψ v Φ f CΦ hΦ B
  obtain ⟨K, hK, hcount⟩ := idealCount_linear
  let P := ‖RadialSpec.profile (fourier f) 0‖
  refine ⟨1 + 2 * K * P * (B 0) ^ 2, by dsimp [P]; positivity, ?_⟩
  intro W D hW hD M hm hM
  simp_rw [block_at_zero ψ v W D f M hm hM]
  rw [sum_paired_diagonal (valid ψ) (2 * D.val) (fun g =>
    (D.val : ℂ) * RadialSpec.profile (fourier f) 0 *
      ((‖W.val ((idealNorm g : ℝ) / D.val)‖ ^ 2 : ℝ) : ℂ) * (density g : ℂ))]
  let X := Columns ψ D
  let : Fintype X := (columnIndices_finite (exclusions ψ) _ _).fintype
  rw [finsum_eq_sum_of_fintype]
  have hbound (x : ℝ) : ‖W.val x‖ ≤ B 0 := by
    simpa only [norm_iteratedFDeriv_zero] using (hW 0 x (Set.mem_univ _)).2 0 le_rfl
  have hterm (g : X) :
      ‖(D.val : ℂ) * RadialSpec.profile (fourier f) 0 *
          ((‖W.val ((idealNorm g.val : ℝ) / D.val)‖ ^ 2 : ℝ) : ℂ) * (density g.val : ℂ)‖
        ≤ D.val * P * (B 0) ^ 2 := by
    have hd : density g.val ∈ Set.Icc (0 : ℝ) 1 := mobius_density _ g.property.1.2
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg D.property.le,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hd.1]
    calc
      _ ≤ D.val * P * (B 0) ^ 2 * 1 := by
        gcongr <;> first | exact hd.1 | exact hd.2 | exact hbound _
      _ = _ := mul_one _
  have hcard : (Fintype.card X : ℝ) ≤ K * (2 * D.val) := by
    let : Finite (idealsUpTo (2 * D.val)) := ZCount.ideals_up_to_finite _
    have hc := Nat.card_le_card_of_injective
      (fun n : X => (⟨n.val, n.property.2.1⟩ : idealsUpTo (2 * D.val)))
      (fun a b h => Subtype.ext (congrArg (fun n : idealsUpTo (2 * D.val) => n.val) h))
    rw [Nat.card_eq_fintype_card] at hc
    exact (show (Fintype.card X : ℝ) ≤ Nat.card (idealsUpTo (2 * D.val)) by
      exact_mod_cast hc).trans (hcount _ (by linarith))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun g _ => hterm g)).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ ≤ (K * (2 * D.val)) * (D.val * P * (B 0) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (by dsimp [P]; positivity)
    _ ≤ _ := by nlinarith [sq_nonneg D.val]

/-- Compact Fourier support makes the lattice sum finite for each divisor and column pair. -/
theorem dual_frequency_support {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ f CΦ)
    (D : PositiveScale) (b c e : NonzeroIdeal) :
    (Function.support (dualFrequency f D b c e)).Finite :=
  dual_summand_support (show FirstPoissonSpec.BandlimitedMajorant Φ f CΦ from hΦ)
    D.property b c e

/-- The exchange formula can be split before summing over common column divisors. -/
theorem block_split {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue) (D : PositiveScale)
    {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ f CΦ)
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3) (p : Pairs ψ D) :
    block ψ v W D (M := M) (hm := hm) f (fun F => ∑' h, F h) p =
      block ψ v W D (M := M) (hm := hm) f (fun F => F 0) p +
      block ψ v W D (M := M) (hm := hm) f (fun F => ∑' h, if h = 0 then 0 else F h) p := by
  obtain ⟨⟨g,b,c⟩, hp⟩ := p
  simp only [block, ← mul_add]
  congr 1
  let factor (e : NonzeroIdeal) := ((idealMobius e : ℂ) / (idealNorm e : ℂ)) *
    PairSpec.pairing b c (-1) (normalizedGenerator e)
  let zero (e : NonzeroIdeal) := if g.val ≤ e.val then factor e * dualFrequency f D b c e 0 else 0
  let nonzero (e : NonzeroIdeal) := if g.val ≤ e.val then
    factor e * (∑' h, if h = 0 then 0 else dualFrequency f D b c e h) else 0
  change _ = (∑ᶠ e, zero e) + (∑ᶠ e, nonzero e)
  have hs (F : NonzeroIdeal → ℂ) :
      (Function.support fun e => if g.val ≤ e.val then F e else 0).Finite :=
    (inclusionDivisors_finite g).subset (fun e he => by
      by_contra hn
      exact he (ite_eq_right hn))
  rw [← finsum_add_distrib (hs _) (hs _)]
  apply finsum_congr
  intro e
  let F := dualFrequency f D b c e
  have hF := dual_frequency_support hΦ D b c e
  have hS : Summable F := summable_of_ne_finset_zero (s := hF.toFinset)
    (fun h hh => by simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hh)
  change (if g.val ≤ e.val then factor e * (∑' h, F h) else 0) =
    (if g.val ≤ e.val then factor e * F 0 else 0) +
    (if g.val ≤ e.val then factor e * (∑' h, if h = 0 then 0 else F h) else 0)
  rw [hS.tsum_eq_add_tsum_ite (0 : Integer)]
  by_cases he : g.val ≤ e.val
  · simp only [ite_eq_left he, mul_add]
  · simp only [ite_eq_right he, add_zero]

end
end OrdinaryV89.SexticExchange
