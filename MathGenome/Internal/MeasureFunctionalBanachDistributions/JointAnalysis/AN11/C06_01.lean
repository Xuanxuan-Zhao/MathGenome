import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Schwartz
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_01
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.BanachScales
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.PolynomialQuotient
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
namespace JointAnalysis.AN11.C06_01

abbrev InhomogeneousResolution := @FourierAN06.Scales.InhomogeneousResolution
abbrev HomogeneousResolution := @FourierAN06.Scales.HomogeneousResolution
abbrev PolynomialQuotient := @FourierAN06.Scales.PolynomialQuotient
abbrev inhomogeneousBlock := @FourierAN06.Scales.inhomogeneousBlock
abbrev inhomogeneousBlockFun := @FourierAN06.Scales.inhomogeneousBlockFun
abbrev inhomogeneousBesovNorm := @FourierAN06.Scales.inhomogeneousBesovNorm
abbrev inhomogeneousTriebelLizorkinNorm := @FourierAN06.Scales.inhomogeneousTriebelLizorkinNorm
abbrev homogeneousBlock := @FourierAN06.Scales.homogeneousBlock
abbrev homogeneousBlockFun := @FourierAN06.Scales.homogeneousBlockFun
abbrev homogeneousBesovNorm := @FourierAN06.Scales.homogeneousBesovNorm
abbrev homogeneousTriebelLizorkinNorm := @FourierAN06.Scales.homogeneousTriebelLizorkinNorm
abbrev InhomogeneousBesov := @FourierAN06.Scales.InhomogeneousBesov
abbrev InhomogeneousTriebelLizorkin := @FourierAN06.Scales.InhomogeneousTriebelLizorkin
abbrev HomogeneousBesov := @FourierAN06.Scales.HomogeneousBesov
abbrev HomogeneousTriebelLizorkin := @FourierAN06.Scales.HomogeneousTriebelLizorkin

theorem inhomogeneousReconstruction : Specs.JointAnalysis.AN11.C06_01.inhomogeneousReconstructionType :=
  FourierAN06.Scales.inhomogeneous_reconstruction

theorem homogeneousReconstruction : Specs.JointAnalysis.AN11.C06_01.homogeneousReconstructionType :=
  FourierAN06.Scales.homogeneous_reconstruction

theorem sequenceNormTop : Specs.JointAnalysis.AN11.C06_01.sequenceNormTopType :=
  FourierAN06.Scales.sequenceNorm_top

theorem polynomialQuotientIdentification.{u} : Specs.JointAnalysis.AN11.C06_01.polynomialQuotientIdentificationType.{u} :=
  FourierAN06.Scales.polynomialQuotient_identification

theorem blockFunTemperate : Specs.JointAnalysis.AN11.C06_01.blockFunTemperateType :=
  FourierAN06.Scales.blockFun_temperate

theorem regularFunctionBlockFun : Specs.JointAnalysis.AN11.C06_01.regularFunctionBlockFunType :=
  FourierAN06.Scales.regularFunction_blockFun

theorem annularBlockFunTemperate : Specs.JointAnalysis.AN11.C06_01.annularBlockFunTemperateType :=
  FourierAN06.Scales.annularBlockFun_temperate

theorem regularFunctionAnnularBlockFun : Specs.JointAnalysis.AN11.C06_01.regularFunctionAnnularBlockFunType :=
  FourierAN06.Scales.regularFunction_annularBlockFun

theorem resolutionsExist : Specs.JointAnalysis.AN11.C06_01.resolutionsExistType := by
  intro d
  obtain ⟨χ⟩ := AN06.FunctionSpaces.cutoff_nonempty d
  exact ⟨⟨⟨canonicalLow χ, canonicalAnnular χ,
    FourierAN06.Scales.canonicalInhomogeneous_partition χ⟩⟩,
    ⟨⟨canonicalAnnular χ, FourierAN06.Scales.canonicalHomogeneous_partition χ⟩⟩⟩

private theorem annZero (a : AnnularSymbol 0) (x : Euclidean 0) : a x = 0 := by
  by_contra h
  have hle := (a.support_subset (subset_closure (show x ∈ Function.support a.toFun from h))).1
  rw [Subsingleton.elim x 0, norm_zero] at hle
  exact a.innerRadius_pos.not_ge hle

private theorem highZero (a : AnnularSymbol 0) (j : ℤ) (T : Tempered.Distribution 0) :
    blockFun (a.toCompactSymbol.dyadicDilate j) T = 0 := by
  funext x
  have ht : frequencyTest (a.toCompactSymbol.dyadicDilate j) x = 0 := by
    ext ξ
    rw [FourierAN06.Scales.frequencyTest_apply]
    change _ * a _ = 0
    rw [annZero, mul_zero]
  unfold blockFun
  rw [ht, map_zero]
  rfl

private theorem highDistZero (a : AnnularSymbol 0) (j : ℤ) (T : Tempered.Distribution 0) :
    block (a.toCompactSymbol.dyadicDilate j) T = 0 := by
  rw [← regularFunctionBlockFun _ T (blockFunTemperate _ T)]
  ext v
  change (∫ x, v x * blockFun _ T x ∂volume) = 0
  simp [highZero]

theorem dimensionZero : Specs.JointAnalysis.AN11.C06_01.dimensionZeroType := by
  constructor
  · obtain ⟨r⟩ := (resolutionsExist 0).2
    have hz (Q : PolynomialQuotient 0) (j : ℤ) : homogeneousBlock r j Q = 0 := by
      obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials 0) Q
      exact highDistZero _ _ T
    exact ⟨fun Q R => FourierAN06.Scales.homogeneousBlock_separates r
      (fun j => (hz Q j).trans (hz R j).symm)⟩
  · intro r T
    have h (k : ℕ) : inhomogeneousBlock r (k+1) T = 0 := highDistZero r.annular _ T
    refine ⟨HasSum.unique (hasSum_single (f := fun j => inhomogeneousBlock r j T) 0 ?_)
      (inhomogeneousReconstruction r T), h⟩
    rintro (_|k) hk
    · exact (hk rfl).elim
    exact h k

private theorem volZero : volume (univ : Set (Euclidean 0)) = 1 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  refine h.trans ?_
  change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
  simp

private theorem seqZero (v : ℕ → ℝ≥0∞) (hv : ∀ k, v (k+1) = 0)
    {q : ℝ≥0∞} (hq : 1 ≤ q) : eLpNorm v q Measure.count = v 0 := by
  by_cases ht : q = ∞
  · subst q
    rw [sequenceNormTop]
    exact le_antisymm (iSup_le (by rintro (_|k); exact le_rfl; simp [hv])) (le_iSup v 0)
  have he : v = ({0} : Set ℕ).indicator (fun _ => v 0) := by
    funext j
    cases j <;> simp [hv]
  conv_lhs => rw [he]
  rw [eLpNorm_indicator_const (measurableSet_singleton _).nullMeasurableSet
    (zero_lt_one.trans_le hq).ne' ht]
  simp

private def lowValue (a : InhomogeneousResolution 0) : Tempered.Distribution 0 →ₗ[ℂ] ℂ where
  toFun T := blockFun a.low T 0
  map_add' := by intros; simp [blockFun]
  map_smul' := by intros; simp [blockFun]

private theorem lowInj (a : InhomogeneousResolution 0) : Function.Injective (lowValue a) := by
  intro T U h
  rw [← (dimensionZero.2 a T).1, ← (dimensionZero.2 a U).1]
  change block a.low T = block a.low U
  rw [← regularFunctionBlockFun _ T (blockFunTemperate _ T),
      ← regularFunctionBlockFun _ U (blockFunTemperate _ U)]
  ext v
  change (∫ x, v x * blockFun a.low T x) = ∫ x, v x * blockFun a.low U x
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [Subsingleton.elim x 0, show blockFun a.low T 0 = blockFun a.low U 0 from h])

private theorem lowSame (a b : InhomogeneousResolution 0) : lowValue a = lowValue b := by
  have hl (r : InhomogeneousResolution 0) (ξ : Euclidean 0) : r.low ξ = 1 := by
    have h : HasSum (fun j => Specs.FourierAN06.Scales.InhomogeneousResolution.symbol r j ξ) 1 := by
      convert r.partition ξ using 1
      funext j
      cases j <;> rfl
    apply HasSum.unique _ h
    apply hasSum_single (f := fun j => Specs.FourierAN06.Scales.InhomogeneousResolution.symbol r j ξ) 0
    rintro (_|k) hk
    · exact (hk rfl).elim
    exact annZero r.annular _
  have he : frequencyTest a.low 0 = frequencyTest b.low 0 := by
    ext ξ
    rw [FourierAN06.Scales.frequencyTest_apply, FourierAN06.Scales.frequencyTest_apply, hl, hl]
  ext T
  change Tempered.fourier 0 T (frequencyTest a.low 0) = Tempered.fourier 0 T (frequencyTest b.low 0)
  rw [he]

private theorem scalarNorms (a : InhomogeneousResolution 0) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (T : Tempered.Distribution 0) :
    inhomogeneousBesovNorm a s p q T = ‖lowValue a T‖ₑ ∧
    inhomogeneousTriebelLizorkinNorm a s p q T = ‖lowValue a T‖ₑ := by
  have hz (k : ℕ) : inhomogeneousBlockFun a (k+1) T = 0 := highZero a.annular _ T
  have hl (x : Euclidean 0) : inhomogeneousBlockFun a 0 T x = lowValue a T := by
    rw [Subsingleton.elim x 0]; rfl
  have hw : dyadicWeight s 0 = 1 := by simp [dyadicWeight]
  have hp' := (zero_lt_one.trans_le hp).ne'
  have hm : (volume : Measure (Euclidean 0)) ≠ 0 := by
    intro h
    have := volZero
    simp [h] at this
  constructor
  · change besovExpression _ _ _ _ _ = _
    unfold besovExpression
    rw [seqZero _ (by intro k; simp [hz]) hq]
    simp only [Int.natCast_zero, hw, one_mul, show inhomogeneousBlockFun a 0 T =
      fun _ => lowValue a T from funext hl]
    rw [eLpNorm_const _ hp' hm, volZero, ENNReal.one_rpow, mul_one]
  · change triebelLizorkinExpression _ _ _ _ _ = _
    unfold triebelLizorkinExpression
    have h (x : Euclidean 0) :
        eLpNorm (fun j : ℕ => dyadicWeight s j * ‖inhomogeneousBlockFun a j T x‖ₑ)
          q Measure.count = ‖lowValue a T‖ₑ := by
      rw [seqZero _ (by intro k; simp [hz]) hq]
      simp [hw, hl]
    simp_rw [h]
    rw [eLpNorm_const _ hp' hm, volZero, ENNReal.one_rpow, mul_one]
    simp

private theorem scalarBanach {X : Type} [AddCommGroup X] [Module ℂ X]
    (L : X →ₗ[ℂ] ℂ) (hi : Function.Injective L) :
    IsDyadicBanach (fun x => ‖L x‖ₑ) := by
  let S : Submodule ℂ X := ⊤
  refine ⟨S, by ext; simp [S], ?_⟩
  let : Norm S := ⟨fun x => ‖L x.val‖ₑ.toReal⟩
  let f := L.comp S.subtype
  have hf : Function.Injective f := hi.comp Subtype.val_injective
  have hn (x : S) : ‖x‖ = ‖f x‖ := toReal_enorm _
  let c : NormedSpace.Core ℂ S :=
    { norm_nonneg := fun x => by rw [hn]; exact norm_nonneg _
      norm_smul := fun a x => by rw [hn, hn x, map_smul, norm_smul]
      norm_triangle := fun x y => by rw [hn, hn x, hn y, map_add]; exact norm_add_le _ _
      norm_eq_zero_iff := fun x => by rw [hn, norm_eq_zero, map_eq_zero_iff f hf] }
  refine ⟨c, ?_⟩
  let : NormedAddCommGroup S := NormedAddCommGroup.ofCore c
  let : NormedSpace ℂ S := NormedSpace.ofCore c
  let := FiniteDimensional.of_injective f hf
  exact FiniteDimensional.complete ℂ S

private theorem scalarFamily {X I : Type} [AddCommGroup X] [Module ℂ X]
    (N : I → X → ℝ≥0∞) (a : I) (L : X →ₗ[ℂ] ℂ) (hi : Function.Injective L)
    (h : ∀ b x, N b x = ‖L x‖ₑ) :
    IsDyadicBanach (N a) ∧ ∀ b, EquivalentDyadicNorms (N a) (N b) := by
  constructor
  · rw [funext (h a)]
    exact scalarBanach L hi
  · exact fun b => ⟨1, 1, one_pos, one_pos, fun x => by simp [h]⟩

theorem inhomogeneousBesovBanach : Specs.JointAnalysis.AN11.C06_01.inhomogeneousBesovBanachType := by
  intro d a s p q hp hq
  cases d with
  | succ d => exact FourierAN06.Scales.inhomogeneousBesovBanach (Nat.succ_pos d) a s p q hp hq
  | zero =>
    refine scalarFamily (fun b => inhomogeneousBesovNorm b s p q) a (lowValue a) (lowInj a) ?_
    intro b T
    rw [lowSame a b]
    exact (scalarNorms b s hp hq T).1

theorem inhomogeneousTriebelLizorkinBanach : Specs.JointAnalysis.AN11.C06_01.inhomogeneousTriebelLizorkinBanachType := by
  intro d a s p q hp hpt hq
  cases d with
  | succ d => exact FourierAN06.Scales.inhomogeneousTriebelLizorkinBanach (Nat.succ_pos d) a s p q hp hpt hq
  | zero =>
    refine scalarFamily (fun b => inhomogeneousTriebelLizorkinNorm b s p q) a (lowValue a) (lowInj a) ?_
    intro b T
    rw [lowSame a b]
    exact (scalarNorms b s hp hq T).2

theorem homogeneousBesovBanach : Specs.JointAnalysis.AN11.C06_01.homogeneousBesovBanachType := by
  intro d a s p q hp hq
  cases d with
  | succ d => exact FourierAN06.Scales.homogeneousBesovBanach (Nat.succ_pos d) a s p q hp hq
  | zero =>
    let : Subsingleton (PolynomialQuotient 0) := dimensionZero.1
    refine scalarFamily (fun b => homogeneousBesovNorm b s p q) a 0
      (fun _ _ _ => Subsingleton.elim _ _) ?_
    intro b T
    rw [Subsingleton.elim T 0]
    simp [Specs.FourierAN06.Scales.homogeneousBesovNorm,
      besovExpression, Specs.FourierAN06.Scales.homogeneousBlockFun]

theorem homogeneousTriebelLizorkinBanach : Specs.JointAnalysis.AN11.C06_01.homogeneousTriebelLizorkinBanachType := by
  intro d a s p q hp hpt hq
  cases d with
  | succ d => exact FourierAN06.Scales.homogeneousTriebelLizorkinBanach (Nat.succ_pos d) a s p q hp hpt hq
  | zero =>
    let : Subsingleton (PolynomialQuotient 0) := dimensionZero.1
    refine scalarFamily (fun b => homogeneousTriebelLizorkinNorm b s p q) a 0
      (fun _ _ _ => Subsingleton.elim _ _) ?_
    intro b T
    rw [Subsingleton.elim T 0]
    simp [Specs.FourierAN06.Scales.homogeneousTriebelLizorkinNorm,
      triebelLizorkinExpression, Specs.FourierAN06.Scales.homogeneousBlockFun]

end JointAnalysis.AN11.C06_01
