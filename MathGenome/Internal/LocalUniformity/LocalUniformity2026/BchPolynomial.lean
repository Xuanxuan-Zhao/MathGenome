import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.BchPolynomial
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.NilpotentBCH
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.LeviConjugacy
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.NilpotentFaithfulTruncation
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative
noncomputable section

namespace LocalUniformity.BchPolynomial

open BchPolynomialSpec LieAlgebrasAndRepresentations
open scoped BchPolynomialSpec

universe u v w

def polynomial_conditional : polynomialType := polynomialValue

def law_conditional : lawType.{u} := lawValue

theorem length_conditional : lengthStatement := by
  intro s a ha
  exact ⟨NilpotentBCH.Word.length_pos _, NilpotentBCH.truncatedPolynomial_length_le s a ha⟩

section RestrictScalars

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

private def rationalIdeal (I : LieIdeal ℝ L) : LieIdeal ℚ L where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  smul_mem' q _ hx := I.smul_mem (q : ℝ) hx
  lie_mem := I.lie_mem

private theorem rationalSeries_le (s : ℕ) :
    LieModule.lowerCentralSeries ℚ L L s ≤
      rationalIdeal (LieModule.lowerCentralSeries ℝ L L s) := by
  induction s with
  | zero => exact fun x hx => LieSubmodule.mem_top x
  | succ s ih =>
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ]
    apply (LieSubmodule.lie_le_iff _ _ _).mpr
    intro x _ y hy
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (ih hy :
      y ∈ LieModule.lowerCentralSeries ℝ L L s)

private theorem rationalSeries_eq_bot (s : ℕ)
    (hs : LieModule.lowerCentralSeries ℝ L L s = ⊥) :
    Specs.LieAlgebrasAndRepresentations.DerivedLowerSeries.lowerCentralSeries_value
      ℚ L (s + 1) = ⊥ := by
  change LieModule.lowerCentralSeries ℚ L L (s + 1 - 1) = ⊥
  rw [Nat.add_sub_cancel]
  apply eq_bot_iff.mpr
  intro x hx
  have hx' : x ∈ LieModule.lowerCentralSeries ℝ L L s := rationalSeries_le s hx
  rw [hs] at hx'
  simpa only [LieSubmodule.mem_bot] using hx'

end RestrictScalars

theorem group_conditional : groupStatement.{u} := by
  intro L _ _ s hs
  exact NilpotentBCH.group_spec s (rationalSeries_eq_bot s hs)

private def rationalHom {L : Type u} {M : Type v}
    [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    (f : L →ₗ⁅ℝ⁆ M) : L →ₗ⁅ℚ⁆ M where
  toFun := f
  map_add' := f.map_add
  map_smul' q x := f.map_smul (q : ℝ) x
  map_lie' := f.map_lie _ _

theorem naturality_conditional : naturalityStatement.{u,v} := by
  intro L M _ _ _ _ s t hs ht f x y
  exact NilpotentBCH.naturality_spec s t
    (rationalSeries_eq_bot s hs) (rationalSeries_eq_bot t ht)
    (rationalHom f) x y

section FirstTerms

open NilpotentBCH
attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev generator₁ : FormalBCH.Two ℚ := Pi.single 0 1
private abbrev generator₂ : FormalBCH.Two ℚ := Pi.single 1 1

private def linearPart : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ) :=
  [(1, .letter generator₁), (1, .letter generator₂)]

private def quadraticPart : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ) :=
  [((2 : ℚ)⁻¹, .bracket (.letter generator₁) (.letter generator₂))]

private theorem tensorCoefficientZero :
    (coefficientPolynomial ℚ 0).eval (TensorAlgebra.ι ℚ) = 0 := by
  rw [(coefficient_spec ℚ 0).2, FormalBCH.cubic_spec ℚ 0 (by decide)]
  norm_num [FormalBCH.cubic, FormalBCH.X, FormalBCH.Y, FormalBCH.letter_coeff,
    PowerSeries.coeff_mul, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul,
    Subalgebra.coe_smul, PowerSeries.coeff_smul]
  simp [← PowerSeries.coeff_zero_eq_constantCoeff, FormalBCH.letter_coeff]

private theorem tensorCoefficientOne :
    (coefficientPolynomial ℚ 1).eval (TensorAlgebra.ι ℚ) =
      linearPart.eval (TensorAlgebra.ι ℚ) := by
  rw [(coefficient_spec ℚ 1).2, FormalBCH.cubic_spec ℚ 1 (by decide)]
  norm_num [linearPart, NilpotentBCH.Polynomial.eval, Word.eval, FormalBCH.cubic, FormalBCH.X,
    FormalBCH.Y, FormalBCH.letter_coeff, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_succ, Subalgebra.coe_add, Subalgebra.coe_sub,
    Subalgebra.coe_mul, Subalgebra.coe_smul, PowerSeries.coeff_smul]

private theorem tensorCoefficientTwo :
    (coefficientPolynomial ℚ 2).eval (TensorAlgebra.ι ℚ) =
      quadraticPart.eval (TensorAlgebra.ι ℚ) := by
  rw [(coefficient_spec ℚ 2).2, FormalBCH.cubic_spec ℚ 2 (by decide)]
  norm_num [quadraticPart, NilpotentBCH.Polynomial.eval, Word.eval, LieRing.of_associative_ring_bracket,
    FormalBCH.cubic, FormalBCH.X, FormalBCH.Y, FormalBCH.letter_coeff,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Subalgebra.coe_add,
    Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_smul, PowerSeries.coeff_smul]

theorem firstTerms_conditional : firstTermsStatement.{u} := by
  intro L _ _ x y
  dsimp only
  have h0 := NilpotentBCH.Polynomial.eval_eq_of_tensor_eq (inputMap (k := ℚ) x y)
    (coefficientPolynomial ℚ 0) [] tensorCoefficientZero
  have h1 := NilpotentBCH.Polynomial.eval_eq_of_tensor_eq (inputMap (k := ℚ) x y)
    (coefficientPolynomial ℚ 1) linearPart tensorCoefficientOne
  have h2 := NilpotentBCH.Polynomial.eval_eq_of_tensor_eq (inputMap (k := ℚ) x y)
    (coefficientPolynomial ℚ 2) quadraticPart tensorCoefficientTwo
  refine ⟨h0, ?_, ?_⟩
  · simpa [linearPart, NilpotentBCH.Polynomial.eval, Word.eval, inputMap, Pi.single_apply] using h1
  · have hs : (2 : ℚ)⁻¹ • ⁅x, y⁆ = (2 : ℝ)⁻¹ • ⁅x, y⁆ := by
      change ((↑((2 : ℚ)⁻¹) : ℝ) • ⁅x, y⁆) = _
      norm_num
    simpa [quadraticPart, NilpotentBCH.Polynomial.eval, Word.eval, inputMap, Pi.single_apply,
      hs] using h2

end FirstTerms


section ExponentialComparison

open scoped Manifold ContDiff

variable (N : NilpotentLieGroup.{u,v})

local notation "IN" => 𝓘(ℝ, N.Model)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem leftTranslationDerivative (a b g : N.G)
    (w : TangentSpace IN g) :
    mfderiv IN IN (fun k : N.G => a * k) (b * g)
      (mfderiv IN IN (fun k : N.G => b * k) g w) =
    mfderiv IN IN (fun k : N.G => (a * b) * k) g w := by
  have ha : MDifferentiableAt IN IN (fun k : N.G => a * k) (b * g) :=
    (contMDiff_mul_left (I := IN) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hb : MDifferentiableAt IN IN (fun k : N.G => b * k) g :=
    (contMDiff_mul_left (I := IN) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  rw [← mfderiv_comp_apply g ha hb]
  have h : (fun k : N.G => a * k) ∘ (fun k : N.G => b * k) =
      (fun k : N.G => (a * b) * k) := funext (fun k => (mul_assoc a b k).symm)
  rw [h]

private theorem integralCurveOfVelocity (y : N.Algebra) (γ : ℝ → N.G)
    (hγ : MDifferentiable IR IN γ)
    (hvel : ∀ t, mfderiv IR IN γ t ((NormedSpace.fromTangentSpace t).symm 1) = mulInvariantVectorField y (γ t)) :
    IsMIntegralCurve (I := IN) γ (mulInvariantVectorField y) := by
  intro t
  have heq : mfderiv IR IN γ t =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField y (γ t)) := by
    apply ContinuousLinearMap.ext_ring
    change mfderiv IR IN γ t ((NormedSpace.fromTangentSpace t).symm 1) = _
    change _ = (1 : ℝ) • mulInvariantVectorField y (γ t)
    exact (hvel t).trans (one_smul ℝ _).symm
  rw [← heq]
  exact (hγ t).hasMFDerivAt

/-- A curve in exponential coordinates gives the product once it satisfies the
finite polynomial equation for the left velocity. -/
theorem exponential_eq_of_leftVelocity
    (hexp : ExpDerivativeSpec.exponentialStatement.{u,v})
    (hsmooth : ExpDerivativeSpec.smoothExponentialStatement.{u,v})
    (hlog : ExpDerivativeSpec.logarithmicDerivativeStatement.{u,v})
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) (x y : N.Algebra)
    (Z : ℝ → N.Model) (V : ℝ → N.Model)
    (hZ : ∀ t, HasDerivAt Z (V t) t)
    (hzero : Z 0 = x)
    (hvelocity : ∀ t, (∑ j ∈ Finset.range s,
      ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
        ((LieAlgebra.ad ℝ N.Algebra (Z t)) ^ j) (V t)) = y) :
    ∀ t : ℝ, N.exp (Z t) = N.exp x * N.exp (t • y) := by
  let γ : ℝ → N.G := fun t => N.exp (Z t)
  let η : ℝ → N.G := fun t => N.exp (t • y)
  have hγ : MDifferentiable IR IN γ := fun t =>
    ((hsmooth N).contMDiffAt.mdifferentiableAt (by simp)).comp t
      (hZ t).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hη : MDifferentiable IR IN η := ((hexp N).1.2 y).1.mdifferentiable (by simp)
  have hηvel (t : ℝ) : mfderiv IR IN η t ((NormedSpace.fromTangentSpace t).symm 1) = mulInvariantVectorField y (η t) :=
    ((hexp N).1.2 y).2 t
  have hγvel (t : ℝ) : mfderiv IR IN γ t ((NormedSpace.fromTangentSpace t).symm 1) = mulInvariantVectorField y (γ t) := by
    have hder := (hZ t).hasFDerivAt.hasMFDerivAt
    have he : MDifferentiableAt IN IN (fun z : N.Model => N.exp z) (Z t) :=
      (hsmooth N).contMDiffAt.mdifferentiableAt (by simp)
    have hChain : mfderiv IR IN γ t ((NormedSpace.fromTangentSpace t).symm 1) =
        mfderiv IN IN (fun z : N.Model => N.exp z) (Z t) (V t) := by
      rw [show γ = (fun z : N.Model => N.exp z) ∘ Z from rfl,
        mfderiv_comp_apply t he hder.mdifferentiableAt, hder.mfderiv]
      have hone : (ContinuousLinearMap.toSpanSingleton ℝ (V t))
          (((NormedSpace.fromTangentSpace t).symm 1) : TangentSpace IR t) = V t := by
        change (1 : ℝ) • V t = V t
        exact one_smul ℝ _
      exact congrArg (fun w : N.Model =>
        mfderiv IN IN (fun z : N.Model => N.exp z) (Z t) w) hone
    have hLeft : mfderiv IN IN (fun g : N.G => (γ t)⁻¹ * g) (γ t)
        (mfderiv IR IN γ t ((NormedSpace.fromTangentSpace t).symm 1)) = y := by
      rw [hChain]
      exact (hlog N s hs (Z t) (V t)).trans (hvelocity t)
    rw [← hLeft]
    unfold mulInvariantVectorField
    have h := leftTranslationDerivative N (γ t) (γ t)⁻¹ (γ t)
      (mfderiv IR IN γ t ((NormedSpace.fromTangentSpace t).symm 1))
    change (show N.Model →L[ℝ] N.Model from
      mfderiv IN IN (fun k : N.G => γ t * k) ((γ t)⁻¹ * γ t)) _ =
        (show N.Model →L[ℝ] N.Model from
          mfderiv IN IN (fun k : N.G => (γ t * (γ t)⁻¹) * k) (γ t)) _ at h
    have he : (fun k : N.G => (γ t * (γ t)⁻¹) * k) = id := by
      funext k
      rw [mul_inv_cancel, one_mul, id_eq]
    rw [he, mfderiv_id] at h
    have hbase : ((γ t)⁻¹ * γ t : N.G) = 1 := inv_mul_cancel _
    have hmap := congrArg (fun g : N.G => (show N.Model →L[ℝ] N.Model from
      mfderiv IN IN (fun k : N.G => γ t * k) g)) hbase
    rw [hmap] at h
    exact h.symm
  have hleft (a : N.G) (g : N.G) :
      MDifferentiableAt IN IN (fun k : N.G => a * k) g :=
    (contMDiff_mul_left (I := IN) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  let δ : ℝ → N.G := fun t => N.exp x * η t
  have hδ : MDifferentiable IR IN δ := fun t => (hleft _ _).comp t (hη t)
  have hδvel (t : ℝ) : mfderiv IR IN δ t ((NormedSpace.fromTangentSpace t).symm 1) = mulInvariantVectorField y (δ t) := by
    rw [show δ = (fun g : N.G => N.exp x * g) ∘ η from rfl,
      mfderiv_comp_apply t (hleft _ _) (hη t), hηvel]
    unfold mulInvariantVectorField
    have h := leftTranslationDerivative N (N.exp x) (η t) 1 y
    have hmap := congrArg (fun g : N.G => (show N.Model →L[ℝ] N.Model from
      mfderiv IN IN (fun k : N.G => N.exp x * k) g)) (mul_one (η t))
    change (show N.Model →L[ℝ] N.Model from
      mfderiv IN IN (fun k : N.G => N.exp x * k) (η t * 1)) _ = _ at h
    rw [hmap] at h
    exact h
  have hv := (contMDiff_mulInvariantVectorField (I := IN) y).of_le
    (show 1 ≤ minSmoothness ℝ 2 from le_trans (by norm_num) le_minSmoothness)
  have hstart : γ 0 = δ 0 := by simp [γ, δ, η, hzero, (hexp N).1.1]
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hv
    (integralCurveOfVelocity N y γ hγ hγvel) (integralCurveOfVelocity N y δ hδ hδvel) hstart
  exact congrFun h

end ExponentialComparison


section PolynomialCurves

open NilpotentBCH

variable (N : NilpotentLieGroup.{u,v})

local instance (priority := 100) : LieRing N.Model := inferInstanceAs (LieRing N.Algebra)
local instance (priority := 100) : LieAlgebra ℝ N.Model := inferInstanceAs (LieAlgebra ℝ N.Algebra)

private theorem word_hasDerivAt {ι : Type w} (w : Word ι)
    (f : ℝ → ι → N.Model) (df : ι → N.Model) (t : ℝ)
    (hf : ∀ i, HasDerivAt (fun r => f r i) (df i) t) :
    HasDerivAt (fun r => w.eval (k := ℚ) (f r)) (w.curve (k := ℚ) (f t) df 1) t := by
  induction w with
  | letter i => simpa only [Word.eval, Word.curve, Nat.one_ne_zero, ↓reduceIte] using hf i
  | bracket a b ha hb =>
    let B : N.Model →L[ℝ] N.Model →L[ℝ] N.Model := (LieModule.toEnd ℝ N.Model N.Model).toContinuousBilinearMap
    have h := B.hasDerivAt_of_bilinear (fun _ => ha) (fun _ => hb)
    have hB (x y : N.Model) : B x y = ⁅x, y⁆ := rfl
    simpa [hB, Word.eval, Word.curve, Finset.Nat.antidiagonal_succ,
      Word.curve_zero, add_comm] using h

private theorem polynomial_hasDerivAt {ι : Type w}
    (P : NilpotentBCH.Polynomial ℚ ι) (f : ℝ → ι → N.Model) (df : ι → N.Model) (t : ℝ)
    (hf : ∀ i, HasDerivAt (fun r => f r i) (df i) t) :
    HasDerivAt (fun r => P.eval (f r)) (P.directionalDerivative (f t) df) t := by
  induction P with
  | nil => simpa [NilpotentBCH.Polynomial.eval, NilpotentBCH.Polynomial.directionalDerivative,
      NilpotentBCH.Polynomial.curve] using hasDerivAt_const t (0 : N.Model)
  | cons aw P ih =>
    have h := (word_hasDerivAt N aw.2 f df t hf).const_smul (aw.1 : ℝ)
    exact h.add ih

/-- The coefficient of the affine-line variable is the ordinary real derivative
of the rational BCH polynomial along that line. -/
theorem hasDerivAt_law_right (s : ℕ) (x y : N.Model) (t : ℝ) :
    HasDerivAt (fun r : ℝ => lawValue s x (r • y))
      (NilpotentBCH.derivative (k := ℚ) s x (t • y) 0 y) t := by
  refine polynomial_hasDerivAt N (truncatedPolynomial ℚ s)
    (fun r => inputMap (k := ℚ) x (r • y)) (inputMap (k := ℚ) 0 y) t ?_
  intro i
  have h := (hasDerivAt_const t ((i 0 : ℝ) • x)).add
    (((hasDerivAt_id' t).smul_const y).const_smul (i 1 : ℝ))
  change HasDerivAt
    (fun r => (i 0 : ℝ) • x + (i 1 : ℝ) • (r • y))
    ((i 0 : ℝ) • (0 : N.Model) + (i 1 : ℝ) • y) t
  convert h using 1
  simp only [smul_zero, zero_add, one_smul]

end PolynomialCurves


section SmallCutoffs

open scoped Manifold ContDiff

private theorem law_zero {L : Type u} [LieRing L] [LieAlgebra ℝ L] (x y : L) :
    lawValue 0 x y = 0 := by
  simpa [lawValue, NilpotentBCH.product, NilpotentBCH.truncatedPolynomial] using
    (firstTerms_conditional x y).1

private theorem law_one {L : Type u} [LieRing L] [LieAlgebra ℝ L] (x y : L) :
    lawValue 1 x y = x + y := by
  change NilpotentBCH.product (k := ℚ) (0 + 1) x y = _
  rw [NilpotentBCH.product_succ, show NilpotentBCH.product (k := ℚ) 0 x y = 0
    from law_zero x y, zero_add]
  exact (firstTerms_conditional x y).2.1

private theorem law_two {L : Type u} [LieRing L] [LieAlgebra ℝ L] (x y : L) :
    lawValue 2 x y = x + y + (2 : ℝ)⁻¹ • ⁅x, y⁆ := by
  change NilpotentBCH.product (k := ℚ) (1 + 1) x y = _
  rw [NilpotentBCH.product_succ,
    show NilpotentBCH.product (k := ℚ) 1 x y = x + y from law_one x y]
  exact congrArg (fun z : L => x + y + z) (firstTerms_conditional x y).2.2

theorem exponential_le_two
    (hexp : ExpDerivativeSpec.exponentialStatement.{u,v})
    (hsmooth : ExpDerivativeSpec.smoothExponentialStatement.{u,v})
    (hlog : ExpDerivativeSpec.logarithmicDerivativeStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) (s : ℕ) (hs₂ : s ≤ 2)
    (hs : N.lowerCentral (s + 1) = ⊥) (x y : N.Algebra) :
    N.exp (lawValue s x y) = N.exp x * N.exp y := by
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · have hz (z : N.Algebra) : z = 0 := by
      have hm : z ∈ N.lowerCentral 1 := LieSubmodule.mem_top z
      rw [hs] at hm
      exact (LieSubmodule.mem_bot _).mp hm
    rw [hz x, hz y, law_zero, (hexp N).1.1, mul_one]
  · let xM : N.Model := x
    let yM : N.Model := y
    let Z : ℝ → N.Model := fun t => xM + t • yM
    have hd (t : ℝ) : HasDerivAt Z (y : N.Model) t := by
      change HasDerivAt (fun r => xM + r • yM) yM t
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const yM).const_add xM
    have h := exponential_eq_of_leftVelocity N hexp hsmooth hlog 1 hs x y Z (fun _ => y)
      hd (by change xM + (0 : ℝ) • yM = xM; rw [zero_smul, add_zero]) (by intro t; simp)
    have hend : (Z 1 : N.Algebra) = lawValue 1 x y := by
      rw [law_one]
      change xM + (1 : ℝ) • yM = xM + yM
      rw [one_smul]
    have h' := h 1
    rw [hend, one_smul] at h'
    exact h'
  · have hcentral (a : N.Algebra) : ⁅a, ⁅x, y⁆⁆ = 0 := by
      have hm : ⁅x, y⁆ ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra 1 := by
        rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      have ha : ⁅a, ⁅x, y⁆⁆ ∈ N.lowerCentral 3 := by
        change ⁅a, ⁅x, y⁆⁆ ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra (1 + 1)
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hm
      rw [hs] at ha
      exact (LieSubmodule.mem_bot _).mp ha
    let z : N.Algebra := y + (2 : ℝ)⁻¹ • ⁅x, y⁆
    let xM : N.Model := x
    let zM : N.Model := z
    let Z : ℝ → N.Model := fun t => xM + t • zM
    have hd (t : ℝ) : HasDerivAt Z (z : N.Model) t := by
      change HasDerivAt (fun r => xM + r • zM) zM t
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const zM).const_add xM
    have hbracket (t : ℝ) : @Bracket.bracket N.Algebra N.Algebra inferInstance (Z t) z = ⁅x, y⁆ := by
      change ⁅x + t • z, z⁆ = ⁅x, y⁆
      rw [add_lie, smul_lie, lie_self, smul_zero, add_zero]
      simp [z, lie_add, lie_smul, hcentral]
    have h := exponential_eq_of_leftVelocity N hexp hsmooth hlog 2 hs x y Z (fun _ => z)
      hd (by change xM + (0 : ℝ) • zM = xM; rw [zero_smul, add_zero]) (by
        intro t
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, pow_one, Module.End.one_apply, Nat.zero_add, Nat.factorial_one,
          Nat.cast_one, div_one, one_smul]
        change z + ((-1 : ℝ) / (↑(2 : ℕ).factorial : ℝ)) •
          (@Bracket.bracket N.Algebra N.Algebra inferInstance (Z t) z) = y
        rw [hbracket]
        norm_num [Nat.factorial]
        simp [z, add_assoc])
    have hend : (Z 1 : N.Algebra) = lawValue 2 x y := by
      change x + (1 : ℝ) • z = _
      rw [one_smul, law_two]
      exact (add_assoc _ _ _).symm
    have h' := h 1
    rw [hend, one_smul] at h'
    exact h'

end SmallCutoffs


section GeneralCutoff

open scoped Manifold ContDiff

/-- To finish the comparison at every cutoff, it suffices to identify the
polynomial directional derivative with the velocity solving the left equation. -/
theorem exponential_of_bch_velocity
    (hexp : ExpDerivativeSpec.exponentialStatement.{u,v})
    (hsmooth : ExpDerivativeSpec.smoothExponentialStatement.{u,v})
    (hlog : ExpDerivativeSpec.logarithmicDerivativeStatement.{u,v})
    (hvelocity : ∀ (N : NilpotentLieGroup.{u,v}) (s : ℕ), N.lowerCentral (s + 1) = ⊥ →
      ∀ (x y : N.Algebra) (t : ℝ),
        let z := lawValue s x (t • y)
        let V := NilpotentBCH.derivative (k := ℚ) s x (t • y) 0 y
        (∑ j ∈ Finset.range s, ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
          ((LieAlgebra.ad ℝ N.Algebra z) ^ j) V) = y) :
    exponentialStatement.{u,v} := by
  intro N s hs x y
  let Z : ℝ → N.Model := fun t => lawValue (L := N.Algebra) s x (t • y)
  let V : ℝ → N.Model := fun t => NilpotentBCH.derivative (k := ℚ) (L := N.Algebra) s x (t • y) 0 y
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa only [NilpotentLieGroup.lowerCentral, Nat.add_sub_cancel] using hs
  have hZ (t : ℝ) : HasDerivAt Z (V t) t := hasDerivAt_law_right N s x y t
  have h0 : Z 0 = x := by
    change lawValue s x ((0 : ℝ) • y) = x
    rw [zero_smul]
    exact ((group_conditional s hs').2.1 x).2
  have h := exponential_eq_of_leftVelocity N hexp hsmooth hlog s hs x y Z V hZ h0
    (hvelocity N s hs x y) 1
  simpa only [one_smul, Z] using h

end GeneralCutoff


section AssociativeComparison

open CompletedPrimitives FormalExpLog
open LeviConjugacy.FiniteDegreeEvaluation

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The tensor-series exponential identity specializes to any associative
algebra with a jointly nilpotent subspace containing the two arguments. -/
theorem associative_exp_product {A : Type u} [Ring A] [Algebra ℚ A]
    (G : Submodule ℚ A) (s : ℕ) (hG : G ^ (s + 1) = ⊥)
    (x y : A) (hx : x ∈ G) (hy : y ∈ G) :
    IsNilpotent.exp (NilpotentBCH.product (k := ℚ) s x y) =
      IsNilpotent.exp x * IsNilpotent.exp y := by
  let f := NilpotentBCH.inputMap (k := ℚ) x y
  let F := TensorAlgebra.lift ℚ f
  have hF : (generators ℚ (FormalBCH.Two ℚ)).map F.toLinearMap ≤ G := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    change F (TensorAlgebra.ι ℚ v) ∈ G
    rw [show F (TensorAlgebra.ι ℚ v) = f v from TensorAlgebra.lift_ι_apply _ _]
    exact G.add_mem (G.smul_mem _ hx) (G.smul_mem _ hy)
  let C := completionMap _ G F hF
  let T := (evaluate G s hG).comp C
  have hT (p : Completion ℚ (FormalBCH.Two ℚ)) :
      T p = F (FormalBCH.tensorTruncation (s + 1) p) := by
    change evaluate G s hG (C p) = _
    rw [evaluate_eq_sum, FormalBCH.tensorTruncation, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact completionMap_coeff _ _ _ _ _ _
  have hExp (p : Completion ℚ (FormalBCH.Two ℚ))
      (hp : Positive ℚ (FormalBCH.Two ℚ) p) :
      T (exponential _ p) = IsNilpotent.exp (T p) := by
    change evaluate G s hG (C (exponential _ p)) = _
    rw [show C (exponential _ p) = exponential G (C p) from
      map_exponential _ G F hF p]
    apply evaluate_exponential G s hG
    change F (PowerSeries.coeff 0 p.val) = 0
    rw [show PowerSeries.coeff 0 p.val = 0 from hp, map_zero]
  have hX (hpos : 0 < s) : T (FormalBCH.X ℚ) = x := by
    rw [hT]
    simp [FormalBCH.tensorTruncation, FormalBCH.X, FormalBCH.letter_coeff,
      show 1 < s + 1 by omega, F, f, NilpotentBCH.inputMap]
  have hY (hpos : 0 < s) : T (FormalBCH.Y ℚ) = y := by
    rw [hT]
    simp [FormalBCH.tensorTruncation, FormalBCH.Y, FormalBCH.letter_coeff,
      show 1 < s + 1 by omega, F, f, NilpotentBCH.inputMap]
  have hZ : T (FormalBCH.universalBCH ℚ) = NilpotentBCH.product (k := ℚ) s x y := by
    rw [hT, ← NilpotentBCH.truncated_tensor]
    exact NilpotentBCH.Polynomial.eval_tensor_lift f _
  by_cases hs : 0 < s
  · have h := congrArg T (FormalBCH.exponential_bch ℚ (FormalBCH.Two ℚ)
      (FormalBCH.X ℚ) (FormalBCH.Y ℚ))
    rw [map_mul, hExp _ (FormalBCH.bch_positive _ _ _ _),
      hExp _ (by simp [Positive, FormalBCH.X, FormalBCH.letter_coeff]),
      hExp _ (by simp [Positive, FormalBCH.Y, FormalBCH.letter_coeff]),
      hX hs, hY hs] at h
    exact (congrArg IsNilpotent.exp hZ).symm.trans h
  · have hs0 : s = 0 := by omega
    subst s
    simp only [Nat.zero_add, pow_one] at hG
    have hx0 : x = 0 := by simpa [hG] using hx
    have hy0 : y = 0 := by simpa [hG] using hy
    subst x y
    have hp : NilpotentBCH.product (k := ℚ) 0 (0 : A) 0 = 0 := by
      have hz : NilpotentBCH.coefficientPolynomial ℚ 0 = [] := by
        cases h : NilpotentBCH.coefficientPolynomial ℚ 0 with
        | nil => rfl
        | cons a l =>
          have ha : a ∈ NilpotentBCH.coefficientPolynomial ℚ 0 := by
            rw [h]
            exact List.mem_cons_self
          exact False.elim ((Nat.ne_of_gt (NilpotentBCH.Word.length_pos a.2))
            ((NilpotentBCH.coefficient_spec ℚ 0).1 a ha))
      simp [NilpotentBCH.product, NilpotentBCH.truncatedPolynomial,
        NilpotentBCH.Polynomial.eval, hz]
    rw [hp, IsNilpotent.exp_zero, mul_one]

end AssociativeComparison


/-- The coefficient of `z^a * w * z^b` when multiplying the differential
of the finite associative exponential by the exponential of `-z`. -/
theorem leftVelocity_coefficient (a b : ℕ) :
    (∑ i ∈ Finset.range (a + 1),
      (-1 : ℚ) ^ i / ((i.factorial : ℚ) * ((a + b + 1 - i).factorial : ℚ))) =
    (-1 : ℚ) ^ a * ((a + b).choose a : ℚ) / ((a + b + 1).factorial : ℚ) := by
  have h := Int.alternating_sum_range_choose_eq_choose (n := a + b) (m := a)
  have hQ :
      (∑ i ∈ Finset.range (a + 1), (-1 : ℚ) ^ i * ((a + b + 1).choose i : ℚ)) =
        (-1 : ℚ) ^ a * ((a + b).choose a : ℚ) := by
    exact_mod_cast h
  calc
    _ = ∑ i ∈ Finset.range (a + 1),
        ((-1 : ℚ) ^ i * ((a + b + 1).choose i : ℚ)) /
          ((a + b + 1).factorial : ℚ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ a + b + 1 := by
        have := Finset.mem_range.mp hi
        omega
      rw [Nat.cast_choose ℚ hi']
      have hne : ((a + b + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    _ = _ := by rw [← Finset.sum_div, hQ]


section CommutatorPowers

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Expand a power of the negative inner derivation using the commuting left
and right multiplication maps. -/
theorem negative_ad_pow_associative {A : Type u} [Ring A] [Algebra ℚ A]
    (z w : A) (n : ℕ) :
    ((-LieAlgebra.ad ℚ A z) ^ n) w =
      ∑ i ∈ Finset.antidiagonal n, n.choose i.1 • ((-z) ^ i.1 * w * z ^ i.2) := by
  have he : -LieAlgebra.ad ℚ A z =
      LinearMap.mulLeft ℚ (-z) + LinearMap.mulRight ℚ z := by
    ext x
    simp [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, sub_eq_add_neg, add_comm]
  have hcomm : Commute (LinearMap.mulLeft ℚ (-z)) (LinearMap.mulRight ℚ z) :=
    LinearMap.commute_mulLeft_right _ _
  rw [he, hcomm.add_pow' n, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [LinearMap.smul_apply, LinearMap.pow_mulLeft, LinearMap.pow_mulRight,
    Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

end CommutatorPowers


section AssociativeDerivative

/-- Differentiate the actual factorial exponential along a curve whose powers
vanish at a common cutoff. The inner sum keeps the order of all factors. -/
theorem hasDerivAt_nilpotent_exp {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [Algebra ℚ A]
    {f : ℝ → A} {w : A} {t : ℝ} (s : ℕ) (hf : HasDerivAt f w t)
    (hnil : ∀ r, (f r) ^ s = 0) :
    HasDerivAt (fun r => IsNilpotent.exp (f r))
      (∑ j ∈ Finset.range s, ((j.factorial : ℝ)⁻¹) •
        ∑ i ∈ Finset.range j, f t ^ (j.pred - i) * w * f t ^ i) t := by
  have heq : (fun r => IsNilpotent.exp (f r)) =
      fun r => ∑ j ∈ Finset.range s, ((j.factorial : ℝ)⁻¹) • (f r) ^ j := by
    funext r
    rw [IsNilpotent.exp_eq_sum (hnil r)]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    simp
  rw [heq]
  exact HasDerivAt.fun_sum (fun j _ => (hf.fun_pow' j).const_smul ((j.factorial : ℝ)⁻¹))

end AssociativeDerivative


section FaithfulRepresentation

open Shared.Lie LieAlgebrasAndRepresentations.NilpotentTruncation

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The class-bound PBW quotient gives a faithful action whose entire generator
subspace is jointly nilpotent at that same bound. -/
theorem exists_faithful_jointly_nilpotent {k : Type} [Field k]
    {L : Type u} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    (s : ℕ)
    (hs : LieModule.lowerCentralSeries k L L s = ⊥) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module k Q),
      FiniteDimensional k Q ∧
      ∃ ρ : L →ₗ⁅k⁆ Module.End k Q,
        Function.Injective ρ ∧ ρ.toLinearMap.range ^ (s + 1) = ⊥ := by
  let : LieRing.IsNilpotent L := (LieModule.isNilpotent_iff k L L).mpr ⟨s, hs⟩
  obtain ⟨d, b, w, hb, E, hE, htrunc⟩ := NilpotentTruncation.truncation_spec k L
  let N := s + 1
  obtain ⟨hclosed, hstable, hdim, ρ, D, hρ, hD, hD1, hcomm, hfaithful⟩ := htrunc N
  let Q := QuotientSpace b w N
  obtain ⟨hinj, _⟩ := hfaithful s (by
    simpa [Specs.LieAlgebrasAndRepresentations.DerivedLowerSeries.lowerCentralSeries_value]
      using hs) (by omega)
  refine ⟨Q, inferInstance, inferInstance, hdim, ρ, hinj, eq_bot_iff.mpr ?_⟩
  let P := (weightedSpan b w N).mkQ
  have hmem {j : ℕ} {f : Module.End k Q} (hf : f ∈ ρ.toLinearMap.range ^ j) :
      ∀ q, f q ∈ (weightedSpan b w j).map P := by
    induction hf using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      intro q
      rw [weightedSpan_zero]
      exact ⟨_, Submodule.mem_top, Submodule.mkQ_surjective _ _ |>.choose_spec⟩
    | add f g i hf hg ihf ihg =>
      intro q
      exact Submodule.add_mem _ (ihf q) (ihg q)
    | mem_mul f hf j g hg ih =>
      obtain ⟨x, rfl⟩ := hf
      intro q
      obtain ⟨a, ha, hqa⟩ := ih q
      change ρ x (g q) ∈ (weightedSpan b w (j + 1)).map P
      rw [← hqa]
      exact ⟨inclusion k L x * a,
        by
          rw [Nat.add_comm]
          exact weightedMultiplicative_spec k L d b w hb 1 j
            (inclusion k L x) a (inclusion_mem_weightedSpan_one b w hb.1 x) ha,
        (hρ x a).symm⟩
  intro f hf
  change f = 0
  apply LinearMap.ext
  intro q
  obtain ⟨a, ha, ha'⟩ := hmem hf q
  rw [← ha']
  exact (Submodule.Quotient.mk_eq_zero (p := weightedSpan b w N)).mpr ha

end FaithfulRepresentation


section AssociativeScalarRestriction

variable {A : Type u} [Ring A] [Algebra ℝ A]

local instance : Algebra ℚ A := Algebra.compHom A (Rat.castHom ℝ)

private theorem rationalSubmodule_pow_le (G : Submodule ℝ A) (n : ℕ) :
    (G.restrictScalars ℚ) ^ n ≤ (G ^ n).restrictScalars ℚ := by
  intro z hz
  induction hz using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    change algebraMap ℝ A (r : ℝ) ∈ (G ^ 0 : Submodule ℝ A)
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨(r : ℝ), rfl⟩
  | add x y j _ _ hx hy =>
    exact Submodule.add_mem _ hx hy
  | mem_mul x hx j y _ hy =>
    change x * y ∈ (G ^ (j + 1) : Submodule ℝ A)
    rw [pow_succ']
    exact Submodule.mul_mem_mul hx hy

/-- A jointly nilpotent real subspace stays jointly nilpotent on restriction
of scalars, so the rational product comparison applies to a real algebra. -/
theorem associative_rational_cutoff (G : Submodule ℝ A) (n : ℕ)
    (hG : G ^ n = ⊥) : (G.restrictScalars ℚ) ^ n = ⊥ := by
  apply eq_bot_iff.mpr
  simpa [hG] using rationalSubmodule_pow_le G n

end AssociativeScalarRestriction


section ReindexVelocity

open Finset

private def insertionIndices (s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (s + 1)) ×ˢ ((range (s + 1)) ×ˢ (range (s + 1)))).filter
    (fun z => z.1 + z.2.1 ≤ s ∧ z.2.2 < z.2.1)

private def commutatorIndices (s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (s + 1)) ×ˢ ((range (s + 1)) ×ˢ (range (s + 1)))).filter
    (fun z => z.1 + z.2.1 < s ∧ z.2.2 ≤ z.1)

/-- Reorder words by the number of factors on either side of the direction,
then by how many left factors came from the inverse exponential. -/
private theorem sum_insertion_eq_sum_commutator {M : Type u} [AddCommMonoid M] (s : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    (∑ z ∈ insertionIndices s, f (z.1 + (z.2.1 - 1 - z.2.2)) z.2.2 z.1) =
      ∑ z ∈ commutatorIndices s, f z.1 z.2.1 z.2.2 := by
  apply sum_nbij' (fun ⟨p, j, i⟩ => (p + (j - 1 - i), i, p))
    (fun ⟨a, b, p⟩ => (p, a + b + 1 - p, b))
  · rintro ⟨p, j, i⟩ h
    simp only [insertionIndices, mem_filter, mem_product, mem_range] at h
    simp only [commutatorIndices, mem_filter, mem_product, mem_range]
    omega
  · rintro ⟨a, b, p⟩ h
    simp only [commutatorIndices, mem_filter, mem_product, mem_range] at h
    simp only [insertionIndices, mem_filter, mem_product, mem_range]
    omega
  · rintro ⟨p, j, i⟩ h
    simp only [insertionIndices, mem_filter, mem_product, mem_range] at h
    change (p, (p + (j - 1 - i)) + i + 1 - p, i) = (p, j, i)
    exact congrArg (fun l : ℕ => (p, l, i)) (by omega)
  · rintro ⟨a, b, p⟩ h
    simp only [commutatorIndices, mem_filter, mem_product, mem_range] at h
    change (p + (a + b + 1 - p - 1 - b), b, p) = (a, b, p)
    exact congrArg (fun l : ℕ => (l, b, p)) (by omega)
  · rintro ⟨p, j, i⟩ _
    rfl

end ReindexVelocity


private theorem sum_box_eq_sum_antidiagonal {M : Type u} [AddCommMonoid M]
    (s : ℕ) (f : ℕ → ℕ → M) :
    (∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s + 1),
      if a + b < s then f a b else 0) =
    ∑ n ∈ Finset.range s, ∑ i ∈ Finset.antidiagonal n, f i.1 i.2 := by
  classical
  rw [← Finset.sum_product _ _ (fun q : ℕ × ℕ =>
      if q.1 + q.2 < s then f q.1 q.2 else 0),
    ← Finset.sum_filter, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun i => ⟨i.1 + i.2, i⟩) (fun i => i.2)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hi.2, Finset.mem_antidiagonal.mpr rfl⟩
  · intro i hi
    obtain ⟨hn, hp⟩ := Finset.mem_sigma.mp hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hn' := Finset.mem_range.mp hn
    have hp' := Finset.mem_antidiagonal.mp hp
    omega
  · intro i _
    rfl
  · rintro ⟨n, i⟩ hi
    have h := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hi).2
    change i.1 + i.2 = n at h
    subst n
    rfl
  · intro i _
    rfl


section FiniteAssociativeVelocity

open Finset
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The left logarithmic derivative of the finite associative exponential,
written purely as a finite identity in the ambient associative algebra. -/
theorem associative_leftVelocity {A : Type u} [Ring A] [Algebra ℚ A]
    (G : Submodule ℚ A) (s : ℕ) (hG : G ^ (s + 1) = ⊥)
    (z w : A) (hz : z ∈ G) (hw : w ∈ G) :
    IsNilpotent.exp (-z) *
      (∑ j ∈ range (s + 1), ((j.factorial : ℚ)⁻¹) •
        ∑ i ∈ range j, z ^ (j.pred - i) * w * z ^ i) =
      ∑ n ∈ range s, (((n + 1).factorial : ℚ)⁻¹) •
        ((-LieAlgebra.ad ℚ A z) ^ n) w := by
  classical
  let f (a b p : ℕ) : A :=
    ((-1 : ℚ) ^ p / ((p.factorial : ℚ) * ((a + b + 1 - p).factorial : ℚ))) •
      (z ^ a * w * z ^ b)
  have hnil : (-z) ^ (s + 1) = 0 := by
    have h := Submodule.pow_mem_pow G (G.neg_mem hz) (s + 1)
    rwa [hG, Submodule.mem_bot] at h
  have hzero (a b : ℕ) (hab : s ≤ a + b) : z ^ a * w * z ^ b = 0 := by
    have hm : z ^ a * w * z ^ b ∈ (G ^ (a + 1 + b)) := by
      rw [pow_add, pow_succ]
      exact Submodule.mul_mem_mul
        (Submodule.mul_mem_mul (Submodule.pow_mem_pow G hz a) hw)
        (Submodule.pow_mem_pow G hz b)
    rw [pow_eq_zero_of_le (show s + 1 ≤ a + 1 + b by omega) hG] at hm
    exact (Submodule.mem_bot ℚ).mp hm
  have hterm (p j i : ℕ) (hi : i < j) :
      (((p.factorial : ℚ)⁻¹) • (-z) ^ p) *
        (((j.factorial : ℚ)⁻¹) • (z ^ (j.pred - i) * w * z ^ i)) =
        f (p + (j - 1 - i)) i p := by
    have hj : p + (j - 1 - i) + i + 1 - p = j := by omega
    simp only [f, hj, Nat.pred_eq_sub_one, ← neg_one_smul ℚ z, smul_pow,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [pow_add]
    simp only [mul_assoc]
    congr 1
    rw [div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  calc
    _ = ∑ q ∈ insertionIndices s, f (q.1 + (q.2.1 - 1 - q.2.2)) q.2.2 q.1 := by
      rw [IsNilpotent.exp_eq_sum hnil, sum_mul]
      simp only [insertionIndices, sum_filter, sum_product]
      apply sum_congr rfl
      intro p hp
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [smul_sum, mul_sum]
      have hij : range j ⊆ range (s + 1) := range_subset_range.mpr
        (Nat.le_of_lt (mem_range.mp hj))
      calc
        _ = ∑ i ∈ range j, if p + j ≤ s ∧ i < j then f (p + (j - 1 - i)) i p
            else 0 := by
          apply sum_congr rfl
          intro i hi
          have hij' := mem_range.mp hi
          rw [hterm p j i hij']
          by_cases hpj : p + j ≤ s
          · simp [hpj, hij']
          · simp only [hpj, false_and, ite_false]
            exact smul_eq_zero_of_right _ (hzero _ _ (by omega))
        _ = _ := by
          apply sum_subset hij
          intro i hi hi'
          have hnot : ¬ i < j := fun h => hi' (mem_range.mpr h)
          simp [hnot]
    _ = ∑ q ∈ commutatorIndices s, f q.1 q.2.1 q.2.2 :=
      sum_insertion_eq_sum_commutator s f
    _ = ∑ a ∈ range (s + 1), ∑ b ∈ range (s + 1), if a + b < s then
        ((-1 : ℚ) ^ a * ((a + b).choose a : ℚ) / ((a + b + 1).factorial : ℚ)) •
          (z ^ a * w * z ^ b) else 0 := by
      simp only [commutatorIndices, sum_filter, sum_product]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      by_cases hab : a + b < s
      · simp only [hab, ite_true]
        simp only [true_and]
        rw [← leftVelocity_coefficient, sum_smul]
        have ha' : range (a + 1) ⊆ range (s + 1) :=
          range_subset_range.mpr (mem_range.mp ha)
        refine (sum_subset ha' ?_).symm.trans ?_
        · intro p _ hpa
          simp only [mem_range, not_lt] at hpa
          simp [show ¬ p ≤ a by omega]
        · apply sum_congr rfl
          intro p hp
          simp [Nat.le_of_lt_succ (mem_range.mp hp), f]
      · simp [hab]
    _ = _ := by
      rw [sum_box_eq_sum_antidiagonal]
      apply sum_congr rfl
      intro n hn
      rw [negative_ad_pow_associative, smul_sum]
      apply sum_congr rfl
      intro i hi
      have he := mem_antidiagonal.mp hi
      rw [he, ← neg_one_smul ℚ z, smul_pow, smul_mul_assoc, smul_mul_assoc,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul]
      congr 1
      ring

end FiniteAssociativeVelocity


private abbrev RationalSubmodule (A : Type u) [Ring A] [Algebra ℚ A] :=
  Submodule ℚ A

private abbrev rationalExp {A : Type u} [Ring A] [Algebra ℚ A] (x : A) :=
  IsNilpotent.exp x

section NormedAssociativeVelocity

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [Algebra ℚ A]
  [CompleteSpace A]

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
private theorem exp_eq_nilpotent (a : A) (s : ℕ) (h : a ^ s = 0) :
    NormedSpace.exp a = IsNilpotent.exp a := by
  rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum h]
  exact tsum_eq_sum (L := SummationFilter.unconditional ℕ) (f := fun n => ((n.factorial : ℚ)⁻¹) • a ^ n)
    (s := Finset.range s) (fun n hn => by
      rw [pow_eq_zero_of_le (by simpa using hn) h]
      exact smul_zero (A := A) ((n.factorial : ℚ)⁻¹))

private theorem associative_velocity_raw
    (G : RationalSubmodule A) (s : ℕ) (hG : G ^ (s + 1) = ⊥)
    (x y : A) (hy : y ∈ G) (f : ℝ → A) (hfG : ∀ r, f r ∈ G)
    (hcurve : ∀ r, IsNilpotent.exp (f r) =
      IsNilpotent.exp x * IsNilpotent.exp (r • y))
    (t : ℝ) (w : A) (hf : HasDerivAt f w t) :
    IsNilpotent.exp (-f t) *
      (∑ j ∈ Finset.range (s + 1), ((j.factorial : ℝ)⁻¹) •
        ∑ i ∈ Finset.range j, f t ^ (j.pred - i) * w * f t ^ i) = y := by
  have hnil (z : A) (hz : z ∈ G) : z ^ (s + 1) = 0 := by
    have hm := Submodule.pow_mem_pow G hz (s + 1)
    rwa [hG, Submodule.mem_bot] at hm
  have hyr (r : ℝ) : (r • y) ^ (s + 1) = 0 := by
    rw [smul_pow, hnil y hy, smul_zero]
  have hr (r : ℝ) : NormedSpace.exp (r • y) = IsNilpotent.exp (r • y) :=
    exp_eq_nilpotent _ _ (hyr r)
  let d : A := ∑ j ∈ Finset.range (s + 1), ((j.factorial : ℝ)⁻¹) •
    ∑ i ∈ Finset.range j, f t ^ (j.pred - i) * w * f t ^ i
  let g₁ : ℝ → A := fun r => IsNilpotent.exp (f r)
  let g₂ : ℝ → A := fun r => IsNilpotent.exp x * NormedSpace.exp (r • y)
  have h : HasDerivAt g₁ d t := hasDerivAt_nilpotent_exp (s + 1) hf (fun r => hnil _ (hfG r))
  have heq : g₁ = g₂ := by
    funext r
    change IsNilpotent.exp (f r) = IsNilpotent.exp x * NormedSpace.exp (r • y)
    rw [hr, hcurve]
  have h' : HasDerivAt g₂ d t :=
    Eq.mp (congrArg (fun g : ℝ → A => HasDerivAt g d t) heq) h
  have hh : HasDerivAt g₂ (IsNilpotent.exp x * (NormedSpace.exp (t • y) * y)) t :=
    (hasDerivAt_exp_smul_const y t).const_mul (IsNilpotent.exp x)
  have hd := h'.unique hh
  rw [hr, ← mul_assoc, ← hcurve] at hd
  change IsNilpotent.exp (-f t) * d = y
  rw [hd, ← mul_assoc, IsNilpotent.exp_neg_mul_exp_self ⟨s + 1, hnil _ (hfG t)⟩, one_mul]

private def HasNormedAlgebraDerivAt (f : ℝ → A) (w : A) (t : ℝ) : Prop :=
  HasDerivAt f w t

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The left velocity of an associative exponential curve representing the
product of a fixed exponential and a radial exponential. -/
theorem associative_velocity_of_exp_product
    (G : RationalSubmodule A) (s : ℕ) (hG : G ^ (s + 1) = ⊥)
    (x y : A) (hy : y ∈ G) (f : ℝ → A) (hfG : ∀ r, f r ∈ G)
    (hcurve : ∀ r, rationalExp (f r) =
      rationalExp x * rationalExp (r • y))
    (t : ℝ) (w : A) (hf : HasNormedAlgebraDerivAt f w t) (hw : w ∈ G) :
    letI : LieAlgebra ℚ A := LieAlgebra.ofAssociativeAlgebra
    ∑ n ∈ Finset.range s, (((n + 1).factorial : ℚ)⁻¹) •
      ((-LieAlgebra.ad ℚ A (f t)) ^ n) w = y := by
  let velocityIdentity := @associative_leftVelocity A (NormedRing.toRing) ‹Algebra ℚ A›
  let atCutoff := velocityIdentity G s
  let forSubspace := atCutoff hG
  let forDirection := forSubspace (f t) w
  have hl := forDirection (hfG t) hw
  refine hl.symm.trans ?_
  have h := associative_velocity_raw G s hG x y hy f hfG hcurve t w hf
  refine Eq.trans ?_ h
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let v : A := ∑ i ∈ Finset.range j, f t ^ (j.pred - i) * w * f t ^ i
  have he := @ratCast_smul_eq A ℚ ℝ (NormedRing.toRing.toAddCommGroup)
    inferInstance inferInstance (‹Algebra ℚ A›.toModule) (‹NormedAlgebra ℝ A›.toAlgebra.toModule)
    ((j.factorial : ℚ)⁻¹) v
  exact he.trans (by rw [Rat.cast_inv, Rat.cast_natCast])

end NormedAssociativeVelocity


section FaithfulComparison

open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem map_ad_pow {L : Type u} {M : Type w} [LieRing L] [LieRing M]
    [LieAlgebra ℝ L] [LieAlgebra ℝ M] (F : L →ₗ⁅ℝ⁆ M)
    (z w : L) (n : ℕ) :
    F (((LieAlgebra.ad ℝ L z) ^ n) w) = ((LieAlgebra.ad ℝ M (F z)) ^ n) (F w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, LieHom.map_lie, ih]

private theorem ad_pow_restrict {A : Type u} [Ring A] [Algebra ℝ A] [Algebra ℚ A]
    (z w : A) (n : ℕ) :
    ((LieAlgebra.ad ℚ A z) ^ n) w = ((LieAlgebra.ad ℝ A z) ^ n) w := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, ih]

set_option backward.isDefEq.respectTransparency false in
theorem exponential_conditional
    (hexp : ExpDerivativeSpec.exponentialStatement.{u,v})
    (hsmooth : ExpDerivativeSpec.smoothExponentialStatement.{u,v})
    (hlog : ExpDerivativeSpec.logarithmicDerivativeStatement.{u,v}) :
    exponentialStatement.{u,v} := by
  apply exponential_of_bch_velocity hexp hsmooth hlog
  intro N s hs x y t
  dsimp only
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa only [NilpotentLieGroup.lowerCentral, Nat.add_sub_cancel] using hs
  obtain ⟨Q, hQ, hQ', hdim, ρ, hρ, hnil⟩ := exists_faithful_jointly_nilpotent s hs'
  let b := Module.finBasis ℝ Q
  let A := Matrix (Fin (Module.finrank ℝ Q)) (Fin (Module.finrank ℝ Q)) ℝ
  let E : Module.End ℝ Q ≃ₐ[ℝ] A := LinearMap.toMatrixAlgEquiv b
  let F : N.Algebra →ₗ⁅ℝ⁆ A := (E.toAlgHom : Module.End ℝ Q →ₗ⁅ℝ⁆ A).comp ρ
  have hF : Function.Injective F := E.injective.comp hρ
  let G := ρ.toLinearMap.range.map E.toAlgHom.toLinearMap
  have hG : G ^ (s + 1) = ⊥ := by
    dsimp only [G]
    rw [← Submodule.map_pow (f := E.toAlgHom), hnil, Submodule.map_bot]
  let : Algebra ℚ A := Algebra.compHom A (Rat.castHom ℝ)
  let Gq := G.restrictScalars ℚ
  have hGq : Gq ^ (s + 1) = ⊥ := associative_rational_cutoff G _ hG
  let Z : ℝ → N.Algebra := fun r => lawValue s x (r • y)
  let V : N.Algebra := NilpotentBCH.derivative (k := ℚ) s x (t • y) 0 y
  let F' : N.Model →ₗ[ℝ] A := F.toLinearMap
  have hZ : HasDerivAt (fun r => F (Z r)) (F V) t :=
    F'.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_law_right N s x y t)
  have hproduct (r : ℝ) :
      rationalExp (F (Z r)) = rationalExp (F x) * rationalExp (r • F y) := by
    have he : F (Z r) = NilpotentBCH.product (k := ℚ) s (F x) (F (r • y)) :=
      NilpotentBCH.product_naturality_same_cutoff s (rationalHom F) x (r • y)
    calc
      _ = rationalExp (NilpotentBCH.product (k := ℚ) s (F x) (F (r • y))) :=
        congrArg rationalExp he
      _ = rationalExp (F x) * rationalExp (F (r • y)) :=
        associative_exp_product Gq s hGq (F x) (F (r • y))
          ⟨ρ x, ⟨x, rfl⟩, rfl⟩ ⟨ρ (r • y), ⟨r • y, rfl⟩, rfl⟩
      _ = _ := congrArg (fun z : A => rationalExp (F x) * rationalExp z)
        (F.map_smul r y)
  have hvel := associative_velocity_of_exp_product Gq s hGq (F x) (F y)
    ⟨ρ y, ⟨y, rfl⟩, rfl⟩ (fun r => F (Z r)) (fun r => ⟨ρ (Z r), ⟨Z r, rfl⟩, rfl⟩)
    hproduct t (F V) hZ ⟨ρ V, ⟨V, rfl⟩, rfl⟩
  apply hF
  change F (∑ j ∈ Finset.range s, ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
      ((LieAlgebra.ad ℝ N.Algebra (Z t)) ^ j) V) = F y
  rw [← hvel, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hleft := F.map_smul ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ))
    (((LieAlgebra.ad ℝ N.Algebra (Z t)) ^ j) V)
  refine hleft.trans ?_
  refine (congrArg (fun a : A => ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) • a)
    (map_ad_pow F (Z t) V j)).trans ?_
  rw [← neg_one_smul ℚ (LieAlgebra.ad ℚ A (F (Z t))),
    smul_pow, LinearMap.smul_apply, smul_smul, ad_pow_restrict]
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  simp [div_eq_mul_inv, mul_comm]

end FaithfulComparison

end LocalUniformity.BchPolynomial

universe v8_closure_1ecfefb165ec2e0b_u0 v8_closure_1ecfefb165ec2e0b_u1
theorem _root_.«LocalUniformity».«BchPolynomial».«exponential» : _root_.«LocalUniformity».«BchPolynomialSpec».«exponentialStatement».{v8_closure_1ecfefb165ec2e0b_u0, v8_closure_1ecfefb165ec2e0b_u1} :=
  @_root_.«LocalUniformity».«BchPolynomial».«exponential_conditional».{v8_closure_1ecfefb165ec2e0b_u0, v8_closure_1ecfefb165ec2e0b_u1} (@_root_.«LocalUniformity».«ExpDerivative».«exponential».{v8_closure_1ecfefb165ec2e0b_u0, v8_closure_1ecfefb165ec2e0b_u1}) (@_root_.«LocalUniformity».«ExpDerivative».«smoothExponential».{v8_closure_1ecfefb165ec2e0b_u0, v8_closure_1ecfefb165ec2e0b_u1}) (@_root_.«LocalUniformity».«ExpDerivative».«logarithmicDerivative».{v8_closure_1ecfefb165ec2e0b_u0, v8_closure_1ecfefb165ec2e0b_u1})
theorem _root_.«LocalUniformity».«BchPolynomial».«firstTerms» : _root_.«LocalUniformity».«BchPolynomialSpec».«firstTermsStatement».{v8_closure_1ecfefb165ec2e0b_u0} :=
  @_root_.«LocalUniformity».«BchPolynomial».«firstTerms_conditional».{v8_closure_1ecfefb165ec2e0b_u0}
theorem _root_.«LocalUniformity».«BchPolynomial».«group» : _root_.«LocalUniformity».«BchPolynomialSpec».«groupStatement».{v8_closure_1ecfefb165ec2e0b_u0} :=
  @_root_.«LocalUniformity».«BchPolynomial».«group_conditional».{v8_closure_1ecfefb165ec2e0b_u0}
def _root_.«LocalUniformity».«BchPolynomial».«law» : _root_.«LocalUniformity».«BchPolynomialSpec».«lawType».{v8_closure_1ecfefb165ec2e0b_u0} :=
  @_root_.«LocalUniformity».«BchPolynomial».«law_conditional».{v8_closure_1ecfefb165ec2e0b_u0}
theorem _root_.«LocalUniformity».«BchPolynomial».«length» : _root_.«LocalUniformity».«BchPolynomialSpec».«lengthStatement» :=
  @_root_.«LocalUniformity».«BchPolynomial».«length_conditional»
theorem _root_.«LocalUniformity».«BchPolynomial».«naturality» : _root_.«LocalUniformity».«BchPolynomialSpec».«naturalityStatement».{v8_closure_1ecfefb165ec2e0b_u0, v8_closure_1ecfefb165ec2e0b_u1} :=
  @_root_.«LocalUniformity».«BchPolynomial».«naturality_conditional».{v8_closure_1ecfefb165ec2e0b_u0, v8_closure_1ecfefb165ec2e0b_u1}
def _root_.«LocalUniformity».«BchPolynomial».«polynomial» : _root_.«LocalUniformity».«BchPolynomialSpec».«polynomialType» :=
  @_root_.«LocalUniformity».«BchPolynomial».«polynomial_conditional»
