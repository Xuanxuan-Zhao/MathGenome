import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MomentTests
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DyadicPieces

/-! Dyadic blocks and extended norms for the scales of AN06-D04-05. -/

open MeasureTheory Set
open scoped ENNReal Topology FourierTransform LineDeriv

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier
open scoped RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- A smooth compactly supported frequency symbol. -/
structure CompactSymbol (d : ℕ) where
  toFun : Euclidean d → ℂ
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) toFun
  compactSupport : HasCompactSupport toFun

instance : CoeFun (CompactSymbol d) (fun _ => Euclidean d → ℂ) := ⟨CompactSymbol.toFun⟩

/-- An annular symbol uses a fixed pair of finite real support bounds. -/
structure AnnularSymbol (d : ℕ) extends CompactSymbol d where
  innerRadius : ℝ
  outerRadius : ℝ
  innerRadius_pos : 0 < innerRadius
  innerRadius_le_outerRadius : innerRadius ≤ outerRadius
  support_subset : tsupport toFun ⊆ {ξ | innerRadius ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ outerRadius}

instance : CoeFun (AnnularSymbol d) (fun _ => Euclidean d → ℂ) :=
  ⟨fun a => a.toCompactSymbol.toFun⟩

/-- Dilation by `2^(-j)` on the frequency side. -/
def CompactSymbol.dyadicDilate (a : CompactSymbol d) (j : ℤ) : CompactSymbol d where
  toFun ξ := a ((2 : ℝ) ^ (-j) • ξ)
  smooth := a.smooth.comp (contDiff_id.const_smul _)
  compactSupport := a.compactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero ((2 : ℝ) ^ (-j)) (zpow_ne_zero _ two_ne_zero))

/-- An admissible homogeneous resolution of the identity off the origin. -/
structure HomogeneousResolution (d : ℕ) where
  annular : AnnularSymbol d
  partition : ∀ ξ : Euclidean d, ξ ≠ 0 →
    HasSum (fun j : ℤ => annular.toCompactSymbol.dyadicDilate j ξ) 1

/-- An admissible inhomogeneous resolution with a separate low symbol. -/
structure InhomogeneousResolution (d : ℕ) where
  low : CompactSymbol d
  annular : AnnularSymbol d
  partition : ∀ ξ : Euclidean d, HasSum (fun j : ℕ =>
    match j with
    | 0 => low ξ
    | k + 1 => annular.toCompactSymbol.dyadicDilate ((k : ℤ) + 1) ξ) 1

def InhomogeneousResolution.symbol (r : InhomogeneousResolution d) : ℕ → CompactSymbol d
  | 0 => r.low
  | k + 1 => r.annular.toCompactSymbol.dyadicDilate ((k : ℤ) + 1)

private def positivePhase (x ξ : Euclidean d) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ))

private theorem positivePhase_smooth (x : Euclidean d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (positivePhase x) := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun ξ : Euclidean d => dot x ξ) :=
    contDiff_const.inner ℝ contDiff_id
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp

/-- The positive exponential times the symbol as a frequency-side Schwartz test. -/
def frequencyTest (a : CompactSymbol d) (x : Euclidean d) : Schwartz d :=
  (a.compactSupport.mul_left (f := positivePhase x)).toSchwartzMap
    ((positivePhase_smooth x).mul a.smooth)

def block (a : CompactSymbol d) :
    Tempered.Distribution d →L[ℂ] Tempered.Distribution d :=
  Tempered.multiplier (a : Euclidean d → ℂ)

def blockFun (a : CompactSymbol d) (T : Tempered.Distribution d) (x : Euclidean d) : ℂ :=
  Tempered.fourier d T (frequencyTest a x)

private theorem word_moment_eq_zero (w : List (Fin d)) (v : Schwartz d)
    (hv : (v : Euclidean d → ℂ) =ᶠ[𝓝 0] fun _ => 0) :
    (∫ x, ((w.map fun i => (x i : ℂ)).prod) * (𝓕 v : Schwartz d) x ∂volume) = 0 := by
  induction w generalizing v with
  | nil =>
      have hz := hv.eq_of_nhds
      have h := FourierTransform.fourierInv_fourier_eq (F := Schwartz d) v
      have hh := DFunLike.congr_fun h (0 : Euclidean d)
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hh
      simpa [hz] using hh
  | cons i w ih =>
      let e : Euclidean d := EuclideanSpace.single i 1
      have hD : ((∂_{e} v : Schwartz d) : Euclidean d → ℂ) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [hv.fderiv (𝕜 := ℝ)] with y hy
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hy, fderiv_const_apply, zero_apply]
      have hinner : (fun x : Euclidean d => inner ℝ x e) = fun x => x i := by
        funext x
        simp [e, EuclideanSpace.inner_single_right]
      have htemp : (fun x : Euclidean d => x i).HasTemperateGrowth :=
        (PiLp.proj 2 (fun _ : Fin d => ℝ) i).hasTemperateGrowth
      have hnonzero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hformula (x : Euclidean d) :
          (𝓕 (∂_{e} v) : Schwartz d) x =
            (2 * (Real.pi : ℂ) * Complex.I) * ((x i : ℂ) * (𝓕 v : Schwartz d) x) := by
        rw [SchwartzMap.fourier_lineDerivOp_eq, hinner, smul_apply,
          SchwartzMap.smulLeftCLM_apply_apply htemp]
        simp [smul_eq_mul, Complex.real_smul]
      have h := ih (∂_{e} v) hD
      simp_rw [hformula] at h
      have heq (x : Euclidean d) :
          (w.map (fun k => (x k : ℂ))).prod *
              ((2 * (Real.pi : ℂ) * Complex.I) * ((x i : ℂ) * (𝓕 v : Schwartz d) x)) =
            (2 * (Real.pi : ℂ) * Complex.I) *
              (((i :: w).map (fun k => (x k : ℂ))).prod * (𝓕 v : Schwartz d) x) := by
        simp only [List.map_cons, List.prod_cons]
        ring
      simp_rw [heq, integral_const_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hnonzero

/-- A frequency test vanishing near zero maps, by transposition, to a spatial test with zero moments. -/
theorem fourier_mem_momentTests_of_eventuallyEq_zero (v : Schwartz d)
    (hv : (v : Euclidean d → ℂ) =ᶠ[𝓝 0] fun _ => 0) :
    schwartzFourier d v ∈ momentTests d := by
  change _ ∈ ⨅ α : Fin d → ℕ, (monomialDistribution α).ker
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro α
  let w := (List.ofFn fun i => List.replicate (α i) i).flatten
  have hw (x : Euclidean d) : (w.map fun i => (x i : ℂ)).prod = monomial α x := by
    simp [w, List.prod_flatten, List.map_ofFn, List.prod_ofFn, List.prod_replicate, monomial]
  have h := word_moment_eq_zero w v hv
  simp_rw [hw] at h
  change (∫ x, (𝓕 v : Schwartz d) x * monomial α x ∂volume) = 0
  simpa only [mul_comm] using h

private theorem fourier_apply_zero_of_mem_polynomials (T : Tempered.Distribution d)
    (hT : T ∈ polynomials d) (v : Schwartz d)
    (hv : (v : Euclidean d → ℂ) =ᶠ[𝓝 0] fun _ => 0) :
    Tempered.fourier d T v = 0 := by
  have hmoment := fourier_mem_momentTests_of_eventuallyEq_zero v hv
  change T (schwartzFourier d v) = 0
  have hspan : polynomials d ≤ LinearMap.ker
      (PointwiseConvergenceCLM.evalCLM ℂ (σ := RingHom.id ℂ) (schwartzFourier d v)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨α, rfl⟩
    change schwartzFourier d v ∈ ⨅ α : Fin d → ℕ, (monomialDistribution α).ker at hmoment
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hmoment
    exact hmoment α
  exact hspan hT

private theorem annular_dilate_eventually_zero (a : AnnularSymbol d) (j : ℤ) :
    (a.toCompactSymbol.dyadicDilate j : Euclidean d → ℂ) =ᶠ[𝓝 0] fun _ => 0 := by
  have h := (continuous_norm.continuousAt :
    ContinuousAt (fun x : Euclidean d => ‖x‖) 0).eventually_lt continuousAt_const
    (show ‖(0 : Euclidean d)‖ < a.innerRadius by simpa using a.innerRadius_pos)
  have hd := (continuous_id.const_smul ((2 : ℝ) ^ (-j))).tendsto (0 : Euclidean d)
  change Filter.Tendsto (fun ξ : Euclidean d => (2 : ℝ) ^ (-j) • ξ) (𝓝 0)
    (𝓝 (((2 : ℝ) ^ (-j)) • (0 : Euclidean d))) at hd
  rw [smul_zero] at hd
  filter_upwards [hd.eventually h] with ξ hξ
  exact Function.notMem_support.mp fun hs =>
    (not_le_of_gt hξ) (a.support_subset (subset_closure hs)).1

/-- The annular multiplier on the quotient of tempered distributions by polynomials. -/
def annularBlock (a : AnnularSymbol d) (j : ℤ) :
    PolynomialQuotient d →ₗ[ℂ] Tempered.Distribution d :=
  let b := a.toCompactSymbol.dyadicDilate j
  (polynomials d).liftQ (block b).toLinearMap (by
    intro T hT
    apply LinearMap.mem_ker.mpr
    ext v
    change Tempered.fourier d T
      (SchwartzMap.smulLeftCLM ℂ (b : Euclidean d → ℂ) ((schwartzFourier d).symm v)) = 0
    apply fourier_apply_zero_of_mem_polynomials T hT
    filter_upwards [annular_dilate_eventually_zero a j] with ξ hξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (b.compactSupport.hasTemperateGrowth b.smooth)]
    change b ξ = 0 at hξ
    rw [hξ, zero_smul])

/-- The pointwise annular block, obtained by descending positive-phase testing. -/
def annularBlockFun (a : AnnularSymbol d) (j : ℤ) :
    PolynomialQuotient d →ₗ[ℂ] (Euclidean d → ℂ) :=
  let b := a.toCompactSymbol.dyadicDilate j
  let L : Tempered.Distribution d →ₗ[ℂ] (Euclidean d → ℂ) :=
    { toFun := blockFun b
      map_add' := fun T U => by ext x; simp [blockFun]
      map_smul' := fun c T => by ext x; simp [blockFun] }
  (polynomials d).liftQ L (by
    intro T hT
    apply LinearMap.mem_ker.mpr
    funext x
    change Tempered.fourier d T (frequencyTest b x) = 0
    apply fourier_apply_zero_of_mem_polynomials T hT
    filter_upwards [annular_dilate_eventually_zero a j] with ξ hξ
    change positivePhase x ξ * b ξ = 0
    change b ξ = 0 at hξ
    rw [hξ, mul_zero])

abbrev DyadicCutoff := Specs.AN06.FunctionSpaces.DyadicCutoff

/-- The low symbol at scale zero of the canonical resolution. -/
def canonicalLow (χ : DyadicCutoff d) : CompactSymbol d where
  toFun ξ := χ ξ
  smooth := Complex.ofRealCLM.contDiff.comp χ.smooth
  compactSupport := χ.compactSupport.comp_left Complex.ofReal_zero

/-- The canonical annular generator `χ(ξ) - χ(2ξ)`. -/
def canonicalAnnular (χ : DyadicCutoff d) : AnnularSymbol d where
  toFun ξ := ((χ ξ - χ ((2 : ℝ) • ξ) : ℝ) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp
    (χ.smooth.sub (χ.smooth.comp (contDiff_id.const_smul (2 : ℝ))))
  compactSupport := (χ.compactSupport.sub
    (χ.compactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero))).comp_left
      Complex.ofReal_zero
  innerRadius := 1 / 2
  outerRadius := 2
  innerRadius_pos := by norm_num
  innerRadius_le_outerRadius := by norm_num
  support_subset := by
    apply closure_minimal
    · intro ξ hξ
      have h2 : ‖(2 : ℝ) • ξ‖ = 2 * ‖ξ‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
      · exact hξ (by change ((χ ξ - χ ((2 : ℝ) • ξ) : ℝ) : ℂ) = 0; rw [χ.eq_one ξ (by linarith), χ.eq_one _ (by rw [h2]; linarith), sub_self,
          Complex.ofReal_zero])
      · exact hξ (by change ((χ ξ - χ ((2 : ℝ) • ξ) : ℝ) : ℂ) = 0; rw [χ.eq_zero ξ (by linarith), χ.eq_zero _ (by rw [h2]; linarith), sub_self,
          Complex.ofReal_zero])
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)

abbrev canonicalInhomogeneousBlock := @Specs.AN06.FunctionSpaces.dyadicPiece
abbrev canonicalInhomogeneousBlockFun := @Specs.AN06.FunctionSpaces.dyadicPieceFun

def canonicalHomogeneousBlock (χ : DyadicCutoff d) (j : ℤ) :=
  annularBlock (canonicalAnnular χ) j

def canonicalHomogeneousBlockFun (χ : DyadicCutoff d) (j : ℤ) :=
  annularBlockFun (canonicalAnnular χ) j

def inhomogeneousBlock (r : InhomogeneousResolution d) (j : ℕ) := block (r.symbol j)

def inhomogeneousBlockFun (r : InhomogeneousResolution d) (j : ℕ) := blockFun (r.symbol j)

def homogeneousBlock (r : HomogeneousResolution d) (j : ℤ) := annularBlock r.annular j

def homogeneousBlockFun (r : HomogeneousResolution d) (j : ℤ) := annularBlockFun r.annular j

/-- The common weight for either index set and every real regularity. -/
def dyadicWeight (s : ℝ) (j : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s))

/-- The Besov expression, with the sequence norm outside the spatial norms. -/
def besovExpression {ι : Type} [MeasurableSpace ι] (level : ι → ℤ)
    (s : ℝ) (p q : ℝ≥0∞) (u : ι → Euclidean d → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun j => dyadicWeight s (level j) * eLpNorm (u j) p volume) q Measure.count

/-- The Triebel–Lizorkin expression, with the sequence norm at each spatial point. -/
def triebelLizorkinExpression {ι : Type} [MeasurableSpace ι] (level : ι → ℤ)
    (s : ℝ) (p q : ℝ≥0∞) (u : ι → Euclidean d → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => eLpNorm (fun j => dyadicWeight s (level j) * ‖u j x‖ₑ) q Measure.count)
    p volume

def inhomogeneousBesovNorm (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    (T : Tempered.Distribution d) : ℝ≥0∞ :=
  besovExpression (fun j : ℕ => (j : ℤ)) s p q (fun j => inhomogeneousBlockFun r j T)

def homogeneousBesovNorm (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    (T : PolynomialQuotient d) : ℝ≥0∞ :=
  besovExpression id s p q (fun j => homogeneousBlockFun r j T)

def inhomogeneousTriebelLizorkinNorm (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    (T : Tempered.Distribution d) : ℝ≥0∞ :=
  triebelLizorkinExpression (fun j : ℕ => (j : ℤ)) s p q (fun j => inhomogeneousBlockFun r j T)

def homogeneousTriebelLizorkinNorm (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    (T : PolynomialQuotient d) : ℝ≥0∞ :=
  triebelLizorkinExpression id s p q (fun j => homogeneousBlockFun r j T)

def InhomogeneousBesov (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] : Set (Tempered.Distribution d) :=
  {T | inhomogeneousBesovNorm r s p q T < ∞}

def HomogeneousBesov (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] : Set (PolynomialQuotient d) :=
  {T | homogeneousBesovNorm r s p q T < ∞}

def InhomogeneousTriebelLizorkin (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p < ∞)] [Fact (1 ≤ q)] : Set (Tempered.Distribution d) :=
  {T | inhomogeneousTriebelLizorkinNorm r s p q T < ∞}

def HomogeneousTriebelLizorkin (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p < ∞)] [Fact (1 ≤ q)] : Set (PolynomialQuotient d) :=
  {T | homogeneousTriebelLizorkinNorm r s p q T < ∞}

def frequencyTestApplyType : Prop :=
  ∀ {d : ℕ} (a : CompactSymbol d) (x ξ : Euclidean d),
    frequencyTest a x ξ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)) * a ξ

def annularBlockMkType : Prop :=
  ∀ {d : ℕ} (a : AnnularSymbol d) (j : ℤ) (T : Tempered.Distribution d),
    annularBlock a j (Submodule.Quotient.mk T : PolynomialQuotient d) =
      block (a.toCompactSymbol.dyadicDilate j) T

def annularBlockFunMkType : Prop :=
  ∀ {d : ℕ} (a : AnnularSymbol d) (j : ℤ) (T : Tempered.Distribution d),
    annularBlockFun a j (Submodule.Quotient.mk T : PolynomialQuotient d) =
      blockFun (a.toCompactSymbol.dyadicDilate j) T

def blockFunTemperateType : Prop :=
  ∀ {d : ℕ} (a : CompactSymbol d) (T : Tempered.Distribution d),
    (blockFun a T).HasTemperateGrowth

def regularFunctionBlockFunType : Prop :=
  ∀ {d : ℕ} (a : CompactSymbol d) (T : Tempered.Distribution d)
    (h : (blockFun a T).HasTemperateGrowth), Tempered.regularFunction h = block a T

def annularBlockFunTemperateType : Prop :=
  ∀ {d : ℕ} (a : AnnularSymbol d) (j : ℤ) (T : PolynomialQuotient d),
    (annularBlockFun a j T).HasTemperateGrowth

def regularFunctionAnnularBlockFunType : Prop :=
  ∀ {d : ℕ} (a : AnnularSymbol d) (j : ℤ) (T : PolynomialQuotient d)
    (h : (annularBlockFun a j T).HasTemperateGrowth),
    Tempered.regularFunction h = annularBlock a j T

def canonicalInhomogeneousPartitionType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (ξ : Euclidean d),
    HasSum (fun j : ℕ => match j with
      | 0 => canonicalLow χ ξ
      | k + 1 => (canonicalAnnular χ).toCompactSymbol.dyadicDilate ((k : ℤ) + 1) ξ) 1

def canonicalHomogeneousPartitionType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (ξ : Euclidean d), ξ ≠ 0 →
    HasSum (fun j : ℤ => (canonicalAnnular χ).toCompactSymbol.dyadicDilate j ξ) 1

def canonicalInhomogeneousBlockMatchesType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (r : InhomogeneousResolution d)
    (_hl : r.low = canonicalLow χ) (_ha : r.annular = canonicalAnnular χ) (j : ℕ),
    inhomogeneousBlock r j = canonicalInhomogeneousBlock χ j ∧
      inhomogeneousBlockFun r j = canonicalInhomogeneousBlockFun χ j

def canonicalInhomogeneousNormMatchesType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (r : InhomogeneousResolution d)
    (_hl : r.low = canonicalLow χ) (_ha : r.annular = canonicalAnnular χ)
    (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (T : Tempered.Distribution d),
    inhomogeneousBesovNorm r s p q T = Specs.AN06.FunctionSpaces.besovNorm χ s p q T

def canonicalInhomogeneousSquareNormMatchesType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (r : InhomogeneousResolution d)
    (_hl : r.low = canonicalLow χ) (_ha : r.annular = canonicalAnnular χ)
    (s : ℝ) (p : ℝ≥0∞) [Fact (1 < p)] [Fact (p < ∞)] (T : Tempered.Distribution d),
    inhomogeneousTriebelLizorkinNorm r s p 2 T =
      Specs.AN06.FunctionSpaces.triebelLizorkinNorm χ s p T

def sequenceNormTopType : Prop :=
  ∀ {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (v : ι → ℝ≥0∞),
    eLpNorm v ∞ Measure.count = ⨆ j, v j

abbrev compactSymbolType := type_of% (@CompactSymbol)
abbrev compactSymbol : compactSymbolType := CompactSymbol

abbrev annularSymbolType := type_of% (@AnnularSymbol)
abbrev annularSymbol : annularSymbolType := AnnularSymbol

abbrev compactSymbol_dyadicDilateType := type_of% (@CompactSymbol.dyadicDilate)

abbrev homogeneousResolutionType := type_of% (@HomogeneousResolution)
abbrev homogeneousResolution : homogeneousResolutionType := HomogeneousResolution

abbrev inhomogeneousResolutionType := type_of% (@InhomogeneousResolution)
abbrev inhomogeneousResolution : inhomogeneousResolutionType := InhomogeneousResolution

abbrev inhomogeneousResolution_symbolType := type_of% (@InhomogeneousResolution.symbol)

abbrev frequencyTestType := type_of% (@frequencyTest)

abbrev blockType := type_of% (@block)

abbrev blockFunType := type_of% (@blockFun)

abbrev annularBlockType := type_of% (@annularBlock)

abbrev annularBlockFunType := type_of% (@annularBlockFun)

abbrev canonicalLowType := type_of% (@canonicalLow)

abbrev canonicalAnnularType := type_of% (@canonicalAnnular)

abbrev canonicalInhomogeneousBlockType := type_of% (@canonicalInhomogeneousBlock)

abbrev canonicalInhomogeneousBlockFunType := type_of% (@canonicalInhomogeneousBlockFun)

abbrev canonicalHomogeneousBlockType := type_of% (@canonicalHomogeneousBlock)

abbrev canonicalHomogeneousBlockFunType := type_of% (@canonicalHomogeneousBlockFun)

abbrev inhomogeneousBlockType := type_of% (@inhomogeneousBlock)

abbrev inhomogeneousBlockFunType := type_of% (@inhomogeneousBlockFun)

abbrev homogeneousBlockType := type_of% (@homogeneousBlock)

abbrev homogeneousBlockFunType := type_of% (@homogeneousBlockFun)

abbrev dyadicWeightType := type_of% (@dyadicWeight)

abbrev besovExpressionType := type_of% (@besovExpression)

abbrev triebelLizorkinExpressionType := type_of% (@triebelLizorkinExpression)

abbrev inhomogeneousBesovNormType := type_of% (@inhomogeneousBesovNorm)

abbrev homogeneousBesovNormType := type_of% (@homogeneousBesovNorm)

abbrev inhomogeneousTriebelLizorkinNormType := type_of% (@inhomogeneousTriebelLizorkinNorm)

abbrev homogeneousTriebelLizorkinNormType := type_of% (@homogeneousTriebelLizorkinNorm)

abbrev inhomogeneousBesovType := type_of% (@InhomogeneousBesov)

abbrev homogeneousBesovType := type_of% (@HomogeneousBesov)

abbrev inhomogeneousTriebelLizorkinType := type_of% (@InhomogeneousTriebelLizorkin)

abbrev homogeneousTriebelLizorkinType := type_of% (@HomogeneousTriebelLizorkin)

end

end Specs.FourierAN06.Scales
