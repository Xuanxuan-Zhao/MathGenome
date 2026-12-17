import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TorusSubgroups
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FibreSampling
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterLattice
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Batteries.Tactic.OpenPrivate

open MeasureTheory TopologicalSpace

namespace ArithmeticShiftLaws.TorusSubgroups

open ComplexShiftLimits TorusSubgroupsSpec

open private character_mul from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre

noncomputable section

/-- The ambient law of a draw from a closed subgroup with normalized Haar measure
has precisely that subgroup as its translation stabilizer. -/
private theorem haarStabilizer {s : ℕ} (K : Subgroup (Torus s))
    (hK : IsClosed (K : Set (Torus s))) :
    ∃ ρ : ProbabilityMeasure (Torus s), NoiseSpec.torusStabilizer ρ = K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let μ : Measure K := FibreSamplingSpec.compactHaar
  let : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let ν : ProbabilityMeasure K := ⟨μ, inferInstance⟩
  let ρ := ν.map (Subtype.val : K → Torus s)
  refine ⟨ρ, ?_⟩
  ext x
  change NoiseSpec.rotateTorusLaw x ρ = ρ ↔ x ∈ K
  have hm : Measurable (fun z : Torus s => x * z) := measurable_const.mul measurable_id
  have htranslate : Measurable (fun k : K => x * (k : Torus s)) :=
    measurable_const.mul measurable_subtype_coe
  have hcoe : Measurable (Subtype.val : K → Torus s) := measurable_subtype_coe
  have hmap : (NoiseSpec.rotateTorusLaw x ρ : Measure (Torus s)) =
      μ.map (fun k : K => x * (k : Torus s)) :=
    Measure.map_map hm hcoe
  have hrho : (ρ : Measure (Torus s)) = μ.map (Subtype.val : K → Torus s) := rfl
  constructor
  · intro hx
    by_contra hnot
    have hpre : (fun k : K => x * (k : Torus s)) ⁻¹' (K : Set (Torus s)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hmul := K.mul_mem hk (K.inv_mem k.property)
      exact hnot (by simpa using hmul)
    have hfull : (Subtype.val : K → Torus s) ⁻¹' (K : Set (Torus s)) = Set.univ :=
      Set.eq_univ_of_forall fun k => k.property
    have heq := congrArg (fun p : ProbabilityMeasure (Torus s) =>
      (p : Measure (Torus s)) (K : Set (Torus s))) hx
    change (NoiseSpec.rotateTorusLaw x ρ : Measure (Torus s)) (K : Set (Torus s)) =
      (ρ : Measure (Torus s)) (K : Set (Torus s)) at heq
    rw [hmap, hrho, Measure.map_apply htranslate hK.measurableSet,
      Measure.map_apply hcoe hK.measurableSet, hpre, hfull, measure_empty, measure_univ] at heq
    exact zero_ne_one heq
  · intro hx
    let k : K := ⟨x, hx⟩
    apply ProbabilityMeasure.toMeasure_injective
    rw [hmap, hrho]
    change μ.map ((Subtype.val : K → Torus s) ∘ (fun z : K => k * z)) = _
    rw [← Measure.map_map hcoe (measurable_const_mul k), map_mul_left_eq_self μ k]

private theorem mem_of_characters_eq_one {s : ℕ} (K : Subgroup (Torus s))
    (hK : IsClosed (K : Set (Torus s))) (x : Torus s)
    (hx : ∀ v ∈ annihilator K, torusCharacter v x = 1) : x ∈ K := by
  obtain ⟨ρ, hρ⟩ := haarStabilizer K hK
  have hstab := torusStabilizerAnnihilator ρ
  have hspan : Submodule.span ℤ {v | torusFourierMoment ρ v ≠ 0} ≤ annihilator K := by
    intro v hv
    change ∀ z ∈ K, torusCharacter v z = 1
    intro z hz
    have hz' : z ∈ NoiseSpec.torusStabilizer ρ := by
      rw [hρ]
      exact hz
    rw [hstab] at hz'
    exact hz' v hv
  have hx' : x ∈ NoiseSpec.torusStabilizer ρ := by
    rw [hstab]
    exact fun v hv => hx v (hspan hv)
  rw [hρ] at hx'
  exact hx'

theorem charactersSeparate : charactersSeparateStatement := by
  intro s K hK x y
  have heq (v : ExponentVector s) :
      torusCharacter v (x * y⁻¹) = 1 ↔ torusCharacter v x = torusCharacter v y := by
    have h : torusCharacter v x = torusCharacter v (x * y⁻¹) * torusCharacter v y := by
      rw [← character_mul, inv_mul_cancel_right]
    constructor
    · intro hxy
      rw [h, hxy, one_mul]
    · intro hxy
      exact mul_right_cancel ((h.symm.trans hxy).trans (one_mul _).symm)
  exact ⟨fun h v hv => (heq v).mp (hv _ h),
    fun h => mem_of_characters_eq_one K hK _ fun v hv => (heq v).mpr (h v hv)⟩

private theorem circleExp_sum {ι : Type*} (F : Finset ι) (t : ι → ℝ) :
    Circle.exp (∑ i ∈ F, t i) = ∏ i ∈ F, Circle.exp (t i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih => simp [hi, Circle.exp_add, ih]

theorem principalAngleSection : principalAngleSectionStatement := by
  intro s m L b S hS
  have harg : Measurable (fun y : Torus m => fun i => Complex.arg (y i : ℂ)) :=
    Measurable.of_eval fun i => Complex.measurable_arg.comp
      (measurable_subtype_coe.comp (measurable_pi_apply i))
  refine ⟨Measurable.of_eval (fun j => Circle.exp.continuous.measurable.comp
    ((measurable_pi_apply j).comp (S.continuous_of_finiteDimensional.measurable.comp harg))), ?_⟩
  intro y
  let t (i : Fin m) : ℝ := Complex.arg (y i : ℂ)
  have ht : (CharacterLatticeSpec.realBasisMatrix b).mulVecLin (S t) = t :=
    LinearMap.congr_fun hS t
  funext i
  change (∏ j, Circle.exp (S t j) ^ (b i : ExponentVector s) j) = y i
  simp_rw [← Circle.exp_intCast_mul, ← circleExp_sum]
  have hi := congrFun ht i
  rw [Matrix.mulVecLin_apply] at hi
  change (∑ j, ((b i : ExponentVector s) j : ℝ) * S t j) = t i at hi
  rw [hi]
  exact Circle.exp_arg (y i)

theorem basisProjection : basisProjectionStatement := by
  intro s m K hK b
  obtain ⟨_, S, hS, _⟩ := CharacterLattice.realBasisRightInverse b
  have hσ := principalAngleSection b S hS
  have hc := continuous_torusProjection b
  have hsurj := hσ.2.surjective
  have hker : (torusProjection b).ker = K := by
    ext z
    constructor
    · intro hz
      apply mem_of_characters_eq_one K hK z
      intro v hv
      exact (torusKernelAnnihilator b v).mpr hv z hz
    · intro hz
      change torusProjection b z = 1
      funext i
      exact (b i).property z hz
  refine ⟨hc, hsurj, hker, ?_, S, hS, hσ⟩
  let e := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (torusProjection b) hsurj)
  have he (z : Torus s) : e (QuotientGroup.mk z) = torusProjection b z := by
    rw [show e (QuotientGroup.mk z) =
      QuotientGroup.quotientKerEquivOfSurjective (torusProjection b) hsurj
        (QuotientGroup.quotientMulEquivOfEq hker.symm (QuotientGroup.mk z)) from rfl,
      QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  have hce : Continuous e := by
    apply (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
    simpa only [Function.comp_def, he] using hc
  exact ⟨{ e with
      continuous_toFun := hce
      continuous_invFun := hce.continuous_symm_of_equiv_compact_to_t2 }, he⟩

theorem quotientTorus : quotientTorusStatement := by
  intro s K hK
  obtain ⟨m, ⟨b⟩⟩ := CharacterLattice.basisExists (annihilator K)
  obtain ⟨_, _, _, ⟨e, he⟩, S, _, hS⟩ := basisProjection K hK b
  exact ⟨m, b, e, angleSection S, he, hS⟩

end

end ArithmeticShiftLaws.TorusSubgroups
