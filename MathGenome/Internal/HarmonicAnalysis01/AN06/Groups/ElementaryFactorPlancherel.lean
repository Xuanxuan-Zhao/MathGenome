import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Plancherel
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.ElementaryDuality
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ElementaryFactorPlancherel
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Plancherel for the four elementary factors, with their paired Haar measures. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace lp

namespace AN06.Groups

open Specs.AN06.Groups (ElementaryFactor)

abbrev elementaryPrimalMeasure : Specs.AN06.Groups.ElementaryFactor.primalMeasureType :=
  ElementaryFactor.primalMeasure

abbrev elementaryDualMeasure : Specs.AN06.Groups.ElementaryFactor.dualMeasureType :=
  ElementaryFactor.dualMeasure

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Pullback along a measure-preserving measurable equivalence on L². -/
private def pullbackL2 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he) (by
    intro f
    refine ⟨Lp.compMeasurePreserving e.symm he.symm f, ?_⟩
    change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm he.symm f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving f (he.symm.comp he)).trans
      (ae_of_all _ fun x => congrArg f (e.symm_apply_apply x)))

private theorem pullbackL2_apply_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X ≃ᵐ Y} (he : MeasurePreserving e μ ν)
    (f : Lp ℂ 2 ν) :
    (pullbackL2 e he f : X → ℂ) =ᵐ[μ] f ∘ e :=
  Lp.coeFn_compMeasurePreserving f he

private def realCoordinate : Fourier.Euclidean 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem realCoordinate_preserving :
    MeasurePreserving realCoordinate volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private def realPlancherel : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((pullbackL2 realCoordinate realCoordinate_preserving).trans (Fourier.l2Fourier 1)).trans
    (pullbackL2 realCoordinate.symm realCoordinate_preserving.symm)

private theorem real_integral_formula (f : ℝ → ℂ) (t : ℝ) :
    Fourier.integralFourier (f ∘ realCoordinate) (realCoordinate.symm t) =
      fourierIntegral (G := ElementaryFactor.real.Carrier) ElementaryFactor.real.primalMeasure f
        (ElementaryFactor.real.character t) := by
  rw [Fourier.integralFourier_apply]
  let g (x : ℝ) := f x * conj (Specs.AN06.Groups.realCharacter
    (Multiplicative.ofAdd t) (Multiplicative.ofAdd x) : ℂ)
  change _ = ∫ x : ℝ, g x
  rw [← realCoordinate_preserving.integral_comp' g]
  congr 1
  funext x
  change f (realCoordinate x) * _ = f (realCoordinate x) * _
  congr 1
  rw [Fourier.dot_eq_sum, Fin.sum_univ_one]
  change Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      ((realCoordinate x * realCoordinate (realCoordinate.symm t) : ℝ) : ℂ)) =
    conj (Circle.exp (2 * Real.pi * realCoordinate x * t) : ℂ)
  rw [realCoordinate.apply_symm_apply, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, Circle.coe_exp]
  push_cast
  congr 1
  ring

private theorem realPlancherel_ae (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : Integrable (f : ℝ → ℂ) volume) :
    (realPlancherel f : ℝ → ℂ) =ᵐ[volume]
      fun t => fourierIntegral (G := ElementaryFactor.real.Carrier) ElementaryFactor.real.primalMeasure f
        (ElementaryFactor.real.character t) := by
  let A := pullbackL2 realCoordinate realCoordinate_preserving
  let F := Fourier.l2Fourier 1 (A f)
  have hA : A f = (Lp.memLp f |>.comp_measurePreserving realCoordinate_preserving).toLp
      (f ∘ realCoordinate) := by
    apply Lp.ext
    exact (pullbackL2_apply_ae realCoordinate_preserving f).trans (MemLp.coeFn_toLp _).symm
  have hF : (F : Fourier.Euclidean 1 → ℂ) =ᵐ[volume] Fourier.integralFourier (f ∘ realCoordinate) := by
    change (Fourier.l2Fourier 1 (A f) : Fourier.Euclidean 1 → ℂ) =ᵐ[volume] _
    rw [hA]
    exact Fourier.Plancherel.integral_compatibility (by decide) _ _
      (realCoordinate_preserving.integrable_comp_of_integrable hf)
  exact (pullbackL2_apply_ae realCoordinate_preserving.symm F).trans
    ((realCoordinate_preserving.symm.quasiMeasurePreserving.ae_eq_comp hF).trans
      (ae_of_all _ (real_integral_formula f)))

section Counting

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]

private theorem memLp_count_two_iff (f : X → ℂ) :
    MemLp f 2 Measure.count ↔ Memℓp f 2 := by
  rw [memℓp_gen_iff (by simp : 0 < (2 : ℝ≥0∞).toReal)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact integrable_count_iff.mp
      (memLp_one_iff_integrable.mp (h.norm_rpow (by norm_num) (by simp))) |>.congr
        (fun x => abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
  · have hi : Integrable (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal) Measure.count := by
      refine integrable_count_iff.mpr (h.congr fun x => ?_)
      exact (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm
    have hm := (measurable_of_countable f).aestronglyMeasurable (μ := Measure.count)
    have h'' : MemLp (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal) ((2 : ℝ≥0∞) / 2)
        Measure.count := by
      rw [ENNReal.div_self (by norm_num) (by simp)]
      exact memLp_one_iff_integrable.mpr hi
    exact (memLp_norm_rpow_iff hm (by norm_num) (by simp)).mp h''

private def countL2Linear : Lp ℂ 2 (Measure.count : Measure X) →ₗ[ℂ] ℓ²(X, ℂ) where
  toFun f := ⟨(f : X → ℂ), (memLp_count_two_iff _).mp (Lp.memLp f)⟩
  map_add' f g := by
    apply lp.ext
    exact funext (Measure.ae_count_iff.mp (Lp.coeFn_add f g))
  map_smul' c f := by
    apply lp.ext
    exact funext (Measure.ae_count_iff.mp (Lp.coeFn_smul c f))

/-- Under counting measure a.e. equality is pointwise equality, so the L²
space and the square-summable sequences have the same coordinates. -/
private def countL2 : Lp ℂ 2 (Measure.count : Measure X) ≃ₗᵢ[ℂ] ℓ²(X, ℂ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := countL2Linear
      norm_map' := fun f => by
        have hi := memLp_one_iff_integrable.mp ((Lp.memLp f).norm_rpow
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp))
        have hn := lp.norm_eq_tsum_rpow (by simp : 0 < (2 : ℝ≥0∞).toReal) (countL2Linear f)
        change ‖countL2Linear f‖ =
          (∑' i, ‖f i‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) at hn
        change ‖countL2Linear f‖ = lpNorm (f : X → ℂ) 2 Measure.count
        rw [hn, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
          (Lp.aestronglyMeasurable f), integral_countable hi]
        simp [div_eq_mul_inv, measureReal_def] }
    (by
      intro f
      let hf := (memLp_count_two_iff _).mpr (lp.memℓp f)
      exact ⟨hf.toLp f, lp.ext (funext (Measure.ae_count_iff.mp hf.coeFn_toLp))⟩)

private theorem countL2_apply (f : Lp ℂ 2 (Measure.count : Measure X)) (x : X) :
    countL2 f x = f x := rfl

private theorem countL2_symm_apply (f : ℓ²(X, ℂ)) (x : X) :
    countL2.symm f x = f x := by
  rw [← countL2_apply, LinearIsometryEquiv.apply_symm_apply]

end Counting

private abbrev circleHaar : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle

private def circlePlancherel : Lp ℂ 2 circleHaar ≃ₗᵢ[ℂ]
    Lp ℂ 2 (Measure.count : Measure ℤ) :=
  fourierBasis.repr.trans countL2.symm

private theorem circlePlancherel_apply (f : Lp ℂ 2 circleHaar) (n : ℤ) :
    circlePlancherel f n = fourierIntegral (G := ElementaryFactor.circle.Carrier)
      ElementaryFactor.circle.primalMeasure f (ElementaryFactor.circle.character n) := by
  change countL2.symm (fourierBasis.repr f) n = _
  rw [countL2_symm_apply, fourierBasis_repr]
  change fourierCoeff f n = ∫ x : AddCircle (1 : ℝ),
    f x * conj (_root_.fourier n x) ∂circleHaar
  simp only [fourierCoeff, smul_eq_mul, fourier_neg, mul_comm]

private def intNeg : ℤ ≃ᵐ ℤ := MeasurableEquiv.neg ℤ

private theorem intNeg_preserving :
    MeasurePreserving intNeg (Measure.count : Measure ℤ) Measure.count := by
  refine ⟨intNeg.measurable, le_antisymm
    (intNeg.injective.map_count_le intNeg.measurable) ?_⟩
  calc
    Measure.count = (Measure.count.map intNeg.symm).map intNeg := by
      rw [Measure.map_map intNeg.measurable intNeg.symm.measurable]
      have h : intNeg ∘ intNeg.symm = id := funext intNeg.apply_symm_apply
      rw [h, Measure.map_id]
    _ ≤ Measure.count.map intNeg :=
      Measure.map_mono (intNeg.symm.injective.map_count_le intNeg.symm.measurable)
        intNeg.measurable

private def latticePlancherel : Lp ℂ 2 (Measure.count : Measure ℤ) ≃ₗᵢ[ℂ]
    Lp ℂ 2 circleHaar :=
  (pullbackL2 intNeg intNeg_preserving).trans circlePlancherel.symm

private theorem latticePlancherel_ae (f : Lp ℂ 2 (Measure.count : Measure ℤ))
    (hf : Integrable (f : ℤ → ℂ) Measure.count) :
    (latticePlancherel f : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleHaar]
      fun t => fourierIntegral (G := ElementaryFactor.lattice.Carrier)
        ElementaryFactor.lattice.primalMeasure f (ElementaryFactor.lattice.character t) := by
  let modes (n : ℤ) : C(AddCircle (1 : ℝ), ℂ) := f n • _root_.fourier (-n)
  have hs : Summable (fun n => ‖modes n‖) := by
    simpa only [modes, norm_smul, fourier_norm, mul_one] using integrable_count_iff.mp hf
  let q := ∑' n, modes n
  let A := ContinuousMap.toLp (E := ℂ) 2 circleHaar ℂ
  have hq : HasSum modes q := hs.of_norm.hasSum
  have hLp : A q = latticePlancherel f := by
    let a := countL2 (pullbackL2 intNeg intNeg_preserving f)
    have ha (n : ℤ) : a n = f (-n) := by
      rw [show a n = pullbackL2 intNeg intNeg_preserving f n from rfl]
      exact Measure.ae_count_iff.mp (pullbackL2_apply_ae intNeg_preserving f) n
    have hb := (fourierBasis (T := 1)).hasSum_repr_symm a
    have hb' : HasSum (fun n : ℤ => A (modes n)) (latticePlancherel f) := by
      apply (Equiv.neg ℤ).hasSum_iff.mp
      change HasSum ((fun n : ℤ => A (modes n)) ∘ Equiv.neg ℤ) (fourierBasis.repr.symm a)
      simpa only [Function.comp_def, Equiv.neg_apply, modes, neg_neg, map_smul, ← ha,
        coe_fourierBasis, A] using hb
    exact (A.hasSum hq).unique hb'
  rw [← hLp]
  apply (ContinuousMap.coeFn_toLp (𝕜 := ℂ) circleHaar q).trans
  refine ae_of_all _ fun t => ?_
  have hqt := (ContinuousMap.evalCLM ℂ t).hasSum hq
  change HasSum (fun n => f n * _root_.fourier (-n) t) (q t) at hqt
  have hi : Integrable (fun n : ℤ => f n * _root_.fourier (-n) t) Measure.count :=
    integrable_count_iff.mpr (by
      simpa only [norm_mul, _root_.fourier_apply, Circle.norm_coe, mul_one] using
        integrable_count_iff.mp hf)
  change q t = ∫ n : ℤ, f n * conj (_root_.fourier n t) ∂Measure.count
  simp_rw [← fourier_neg]
  rw [integral_countable hi, ← hqt.tsum_eq]
  simp [measureReal_def]

section Cyclic

variable (N : ℕ) [NeZero N]

private abbrev cyclicHaar : Measure (ZMod N) := (N : ℝ≥0∞)⁻¹ • Measure.count

private theorem cyclic_memLp (f : ZMod N → ℂ) : MemLp f 2 (cyclicHaar N) :=
  ((memLp_count_two_iff f).mpr (Memℓp.all f)).smul_measure (by simp [NeZero.ne N])

omit [NeZero N] in
private theorem cyclic_ae_iff {p : ZMod N → Prop} :
    (∀ᵐ j ∂cyclicHaar N, p j) ↔ ∀ j, p j :=
  (Measure.ae_ennreal_smul_measure_iff (by simp : (N : ℝ≥0∞)⁻¹ ≠ 0)).trans Measure.ae_count_iff

private def cyclicFunctions : Lp ℂ 2 (cyclicHaar N) ≃ₗ[ℂ] (ZMod N → ℂ) where
  toFun f := (f : ZMod N → ℂ)
  invFun f := (cyclic_memLp N f).toLp f
  left_inv _ := Lp.ext (MemLp.coeFn_toLp _)
  right_inv _ := funext ((cyclic_ae_iff N).mp (MemLp.coeFn_toLp _))
  map_add' f g := funext ((cyclic_ae_iff N).mp (Lp.coeFn_add f g))
  map_smul' c f := funext ((cyclic_ae_iff N).mp (Lp.coeFn_smul c f))

private def cyclicMode (k : ZMod N) : Lp ℂ 2 (cyclicHaar N) :=
  (cyclicFunctions N).symm (fun j => ZMod.stdAddChar (k * j))

private theorem cyclicMode_apply (k j : ZMod N) :
    cyclicMode N k j = ZMod.stdAddChar (k * j) :=
  congrFun ((cyclicFunctions N).apply_symm_apply _) j

private theorem cyclic_average (f : ZMod N → ℂ) :
    (∫ j, f j ∂cyclicHaar N) = (N : ℂ)⁻¹ * ∑ j, f j := by
  simp [cyclicHaar, integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul]

private theorem cyclic_orthonormal : Orthonormal ℂ (cyclicMode N) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [L2.inner_def]
  have hconj (j : ZMod N) : conj (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  calc
    (∫ j, ⟪cyclicMode N k j, cyclicMode N l j⟫ ∂cyclicHaar N) =
        ∫ j, ZMod.stdAddChar ((l - k) * j) ∂cyclicHaar N := by
      refine integral_congr_ae (ae_of_all _ fun j => ?_)
      simp only [RCLike.inner_apply', cyclicMode_apply, hconj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = _ := by
      have hs : (∑ j : ZMod N, ZMod.stdAddChar ((l - k) * j)) =
          if l - k = 0 then (N : ℂ) else 0 := by
        simpa only [mul_comm, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
          (AddChar.sum_mulShift (b := l - k) (ZMod.isPrimitive_stdAddChar N))
      rw [cyclic_average, hs]
      by_cases h : k = l
      · simp [h, NeZero.ne (N : ℂ)]
      · simp [sub_ne_zero.mpr (Ne.symm h), h]

private def cyclicBasis : HilbertBasis (ZMod N) ℂ (Lp ℂ 2 (cyclicHaar N)) := by
  letI := (cyclicFunctions N).symm.finiteDimensional
  have hdim : Module.finrank ℂ (Lp ℂ 2 (cyclicHaar N)) = Fintype.card (ZMod N) :=
    (cyclicFunctions N).finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℂ)
  refine HilbertBasis.mk (cyclic_orthonormal N) ?_
  rw [(cyclic_orthonormal N).linearIndependent.span_eq_top_of_card_eq_finrank' hdim.symm]
  exact subset_closure

private def cyclicPlancherel : Lp ℂ 2 (cyclicHaar N) ≃ₗᵢ[ℂ]
    Lp ℂ 2 (Measure.count : Measure (ZMod N)) :=
  (cyclicBasis N).repr.trans countL2.symm

private theorem cyclicPlancherel_apply (hN : 0 < N) (f : Lp ℂ 2 (cyclicHaar N)) (k : ZMod N) :
    cyclicPlancherel N f k = fourierIntegral (G := (ElementaryFactor.cyclic N hN).Carrier)
      (ElementaryFactor.cyclic N hN).primalMeasure f ((ElementaryFactor.cyclic N hN).character k) := by
  change countL2.symm ((cyclicBasis N).repr f) k = _
  rw [countL2_symm_apply, HilbertBasis.repr_apply_apply]
  have hk : cyclicBasis N k = cyclicMode N k := by simp only [cyclicBasis, HilbertBasis.coe_mk]
  rw [hk, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun j => ?_)
  change ⟪cyclicMode N k j, f j⟫ = f j * conj (ZMod.stdAddChar (k * j))
  rw [RCLike.inner_apply', cyclicMode_apply, mul_comm]

end Cyclic

private theorem compatibleOnRepresentatives (m : ElementaryFactor)
    (U : Lp ℂ 2 m.primalMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 m.dualMeasure)
    (h : ∀ f : Lp ℂ 2 m.primalMeasure, Integrable (f : m.Carrier → ℂ) m.primalMeasure →
      (U f : m.dual.Carrier → ℂ) =ᵐ[m.dualMeasure]
        fun t => fourierIntegral m.primalMeasure f (m.character t))
    (f : m.Carrier → ℂ) (hf : MemLp f 2 m.primalMeasure) (h1 : Integrable f m.primalMeasure) :
    (U (hf.toLp f) : m.dual.Carrier → ℂ) =ᵐ[m.dualMeasure]
      fun t => Specs.AN06.Groups.fourierIntegral m.primalMeasure f (m.character t) := by
  have hcongr := fourierIntegral_congr_ae hf.coeFn_toLp
  exact (h (hf.toLp f) (h1.congr hf.coeFn_toLp.symm)).trans
    (ae_of_all _ fun t => congrFun hcongr (m.character t))

/-- Plancherel and integral compatibility for the real, circle, lattice, and
positive-order cyclic factors of the elementary abelian products. -/
theorem elementaryFactorPlancherel : Specs.AN06.Groups.elementaryFactorPlancherelProp := by
  intro m
  cases m with
  | real =>
      exact ⟨realPlancherel, compatibleOnRepresentatives .real _ realPlancherel_ae⟩
  | circle =>
      exact ⟨circlePlancherel, compatibleOnRepresentatives .circle _
        (fun f _ => ae_of_all _ (circlePlancherel_apply f))⟩
  | lattice =>
      exact ⟨latticePlancherel, compatibleOnRepresentatives .lattice _ latticePlancherel_ae⟩
  | cyclic N hN =>
      let : NeZero N := ⟨Nat.ne_of_gt hN⟩
      exact ⟨cyclicPlancherel N, compatibleOnRepresentatives (.cyclic N hN) _
        (fun f _ => ae_of_all _ (cyclicPlancherel_apply N hN f))⟩

end AN06.Groups
