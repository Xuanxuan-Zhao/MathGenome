import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ReductionC
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxB
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseTransfer
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AffineGroups
open Filter MeasureTheory
open scoped ENNReal Topology

namespace ArithmeticShiftLaws.ReductionC

open CoreSpec ShiftLawSpec PhaseClassSpec FixedProblemSpec ConditionalLawSpec ReductionCSpec
open ShiftLimits.EntropySpec (symbolCoding)

open private mapShiftLimit from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseTransfer
open private map_map continuous_expandMarks from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private pathToBlock from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.JoinPersistence
open private conditionalLaw_eval KernelTests testCountable testGenerate testPi massVector measurable_massVector
  measurableObservedAll observedAll_le measurablePiFrom from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct
open private observed_all from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private completed_idem from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private probMap_comp measurable_pairPaths stationary_map from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

noncomputable section

set_option synthInstance.maxSize 1024

private theorem projectProduct {E F : Type}
    [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace F] [StandardBorelSpace F]
    (f : E → F) (g : F → E) (hf : Measurable f) (hg : Measurable g)
    (hgf : Function.LeftInverse g f) (μ : ProcessLaw E)
    (h : hasConditionalProductValue.{0, 0} (μ.map (symbolCoding f))) :
    hasConditionalProductValue.{0, 0} μ := by
  have hfc : Measurable (symbolCoding f) :=
    measurable_pi_iff.mpr fun j => hf.comp (measurable_pi_apply j)
  have hgc : Measurable (symbolCoding g) :=
    measurable_pi_iff.mpr fun j => hg.comp (measurable_pi_apply j)
  have hm : (μ.map (symbolCoding f)).map (symbolCoding g) = μ := by
    rw [map_map μ hfc hgc]
    have hi : symbolCoding g ∘ symbolCoding f = id := by
      funext x j
      exact hgf (x j)
    rw [hi]
    exact ProbabilityMeasure.toMeasure_injective ((ProbabilityMeasure.toMeasure_map _).trans Measure.map_id)
  rw [← hm]
  exact KernelRecovery.siteMap.{0, 0, 0} _ g hg h

private theorem fixed_of_ordinary.{u} (h : OrdinaryProduct.{u}) : fixedPhaseProductValue := by
  intro k phases fallback cutoffs μ hμ
  obtain ⟨φ, _, hN, hlim⟩ := hμ
  let N := cutoffs ∘ φ
  let encode (x : Fin k → Circle) (i : Fin k) : ℂ := x i
  have hc : Continuous encode :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hi : Function.Injective encode := by
    intro x y hxy
    funext i
    exact Subtype.ext (congrFun hxy i)
  let V (n : ℕ) : ULift.{u} (Fin k → ℂ) := ⟨encode (fun i => phases i n)⟩
  have hV : IsMultiplicative V := by
    constructor
    · apply ULift.ext
      funext i
      change (phases i 1 : ℂ) = 1
      simp
    · intro m n hm hn _
      apply ULift.ext
      funext i
      change (phases i (m * n) : ℂ) = (phases i m : ℂ) * (phases i n : ℂ)
      rw [(phases i).map_mul hm hn, Circle.coe_mul]
  let L : ULift.{u} (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ) := ULift.moduleEquiv.toLinearMap
  have hcut : IsCutoffSequence (fun j => (N j : ℕ)) :=
    ⟨fun j => (N j).pos, hN⟩
  have ht : IsTight _ hcut (fun _ => observe V L) := by
    intro ε hε
    refine ⟨1, fun j => ?_⟩
    have hbound (n : ℕ) : ‖observe V L n‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (Circle.norm_coe (phases i n)).le
    have he : {n | 1 < ‖observe V L n‖} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun n => not_lt_of_ge (hbound n)
    rw [he, measure_empty]
    exact ENNReal.ofReal_pos.mpr hε
  have hlim : IsOrdinaryShiftLimit fallback (fun _ n i => phases i n) N μ := by
    exact ⟨id, strictMono_id, hN, hlim⟩
  let : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  have hp := h V hV k N hcut (fun _ => L) ht _ _ (mapShiftLimit encode hc _ _ N μ hlim)
  let he := hc.measurableEmbedding hi
  exact projectProduct encode he.invFun hc.measurable he.measurable_invFun
    he.leftInverse_invFun μ hp

private theorem ordinary_of_lifted.{u} (h : LiftedProduct.{u}) : OrdinaryProduct.{u} := by
  intro A _ _ _ V hV r N hN L ht fallback μ hμ
  let repeatLetter (x : Fin r → ℂ) (_ : ℕ) (_ : ℕ+) := x
  have hc : Continuous repeatLetter := continuous_pi fun _ => continuous_pi fun _ => continuous_id
  have hw := mapShiftLimit repeatLetter hc fallback (fun j => observe V (L j)) N μ hμ
  have hrows :
      (fun j n i a => divisibilityLift ((fun (_ : ℕ) (_ : ℕ+) => 1) i a)
        (observe V (L j)) n) =
      (fun j n => repeatLetter (observe V (L j) n)) := by
    funext j n i a
    change (if (1 : ℕ) ∣ n then observe V (L j) (n / 1) else 0) = observe V (L j) n
    simp
  have hp := h (fun _ => V) (fun _ => hV) (fun _ => r) N hN (fun _ => L)
    (fun _ => ht) (fun _ _ => 1) (repeatLetter fallback) (μ.map (symbolCoding repeatLetter))
    (by rw [hrows]; exact hw)
  exact projectProduct repeatLetter (fun x => x 0 1) hc.measurable (by fun_prop)
    (fun _ => rfl) μ hp

private theorem lifted_of_marked.{u} (h : MarkedLiftedProduct.{u}) : LiftedProduct.{u} := by
  intro A _ _ _ V hV r N hN L ht d fallback μ hμ
  let T (j n : ℕ) (i : ℕ) (a : ℕ+) := divisibilityLift (d i a) (observe (V i) (L i j)) n
  obtain ⟨ν, hν, hπ⟩ := Extract.markedExtraction fallback T N μ hμ
  have hw := Extract.markedExpansion fallback T N ν hν
  have hp := h V hV r N hN L ht d fallback _ hw
  let π (x : ResidueSpecs.profiniteIntValue × ℝ × ((i : ℕ) → ℕ+ → Fin (r i) → ℂ)) :=
    x.2.2
  have hproj := KernelRecovery.siteMap.{0, 0, 0} _ π measurable_snd.snd hp
  have hm : Measurable (symbolCoding π) :=
    measurable_pi_iff.mpr fun j => measurable_snd.snd.comp (measurable_pi_apply j)
  have he : Measurable (ExtractSpec.expandMarks (E := (i : ℕ) → ℕ+ → Fin (r i) → ℂ)) :=
    continuous_expandMarks.measurable
  rw [map_map ν he hm] at hproj
  change hasConditionalProductValue.{0, 0} (ν.map (fun x => x.2.2)) at hproj
  exact hπ ▸ hproj

private theorem lifted_of_fixed.{u} (hB : ApproxBSpec.phaseApproximationStatement.{u})
    (hP : fixedPhaseProductValue) : LiftedProduct.{u} := by
  intro A _ _ _ V hV r N hN L ht d fallback μ hμ
  exact ArithmeticShiftLaws.ordinaryPhaseTransfer hP N hN.2
    (fun j i => observe (V i) (L i j)) d
    (fun i => ⟨ht i, hB (V i) (hV i) (r i) _ hN (L i) (ht i)⟩) fallback μ hμ

private theorem marked_of_fixed.{u} (hB : ApproxBSpec.phaseApproximationStatement.{u})
    (hP : fixedPhaseProductValue) : MarkedLiftedProduct.{u} := by
  intro A _ _ _ V hV r N hN L ht d fallback μ hμ
  exact ArithmeticShiftLaws.phaseTransfer hP N hN.2
    (fun j i => observe (V i) (L i j)) d
    (fun i => ⟨ht i, hB (V i) (hV i) (r i) _ hN (L i) (ht i)⟩) fallback μ hμ

open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec in
private theorem product_of_recovered {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    (ν : ProcessLaw E) {k : Path E → Path (ProbabilityMeasure E)}
    (hk : KernelRecoverySpecs.RecoveredKernel ν k) :
    hasConditionalProductValue.{0, 0} ν := by
  let : Countable (KernelTests E) := (testCountable E).to_subtype
  let A := KernelTests E → ℝ≥0∞
  let B (x : Path E) : Path A := symbolCoding massVector (k x)
  have hcode := ShiftLimits.measurable_symbolCoding (measurable_massVector (A := E))
  have hB : Measurable B := hcode.comp hk.2.1
  let P : Measure (Path E) := ν
  have hfield : kernelField P k ≤ observedField P B Set.univ := by
    apply observedAll_le
    · rw [observed_all]
      exact completed_idem _ _
    · refine measurablePiFrom _ (f := k) fun j => ?_
      let M (x : Path E) : Measure E := k x j
      let : ∀ x, IsProbabilityMeasure (M x) := fun x => (k x j).prop
      apply Measurable.subtype_mk
      refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (μ := M)
        (testGenerate E).symm (testPi E) ?_
      intro s hs
      exact (measurable_pi_apply (⟨s, hs⟩ : KernelTests E)).comp
        ((measurable_pi_apply j).comp (measurableObservedAll P B))
  have hfield' : observedField P B Set.univ ≤ kernelField P k := by
    apply observedAll_le
    · rw [kernelField, observed_all]
      exact completed_idem _ _
    · exact hcode.comp (measurableObservedAll P k)
  have hprod : RecoveryBridgeSpecs.RealizationProduct P B id k := by
    change _ ∧ _
    rw [le_antisymm hfield' hfield]
    have hblock (J : Finset ℤ) := pathToBlock hk.2.2.2.2 J
    exact ⟨fun j => conditionalLaw_eval j (hblock {j}), hblock⟩
  let Kpair (x : Path E) := pairPaths (k x) x
  let F (x : Path (ProbabilityMeasure E × E)) := symbolCoding (fun y => (massVector y.1, y.2)) x
  have hF : Measurable F := ShiftLimits.measurable_symbolCoding
    ((measurable_massVector.comp measurable_fst).prodMk measurable_snd)
  have hpair := measurable_pairPaths hk.2.1 (measurable_id : Measurable (id : Path E → Path E))
  have hs : Stationary (ν.map (fun x => pairPaths (B x) x)) := by
    rw [← show (ν.map Kpair).map F = ν.map (fun x => pairPaths (B x) x) from
      probMap_comp ν hpair hF]
    exact stationary_map hk.2.2.1 hF (Eventually.of_forall fun _ => rfl)
  have hz : processEntropy (ν.map B) = 0 := by
    have hfst := ShiftLimits.measurable_symbolCoding
      (measurable_fst : Measurable (Prod.fst : ProbabilityMeasure E × E → ProbabilityMeasure E))
    have hsK : Stationary (ν.map k) := by
      rw [← show (ν.map Kpair).map (symbolCoding Prod.fst) = ν.map k from
        probMap_comp ν hpair hfst]
      exact stationary_map hk.2.2.1 hfst (Eventually.of_forall fun _ => rfl)
    rw [← show (ν.map k).map (symbolCoding massVector) = ν.map B from probMap_comp ν hk.2.1 hcode]
    exact le_antisymm ((ComplexShiftLimits.processEntropyFactorLe _ hsK _ hcode
      (Eventually.of_forall fun _ => rfl)).trans_eq hk.2.2.2.1) bot_le
  obtain ⟨l, _, _, hl⟩ :=
    (RecoveryBridge.realizationRecovery ν B id hB measurable_id k).mp ⟨hs, hz, hprod⟩
  let ρ := ν.map (fun x => pairPaths (B x) x)
  refine ⟨A, inferInstance, inferInstance, ρ,
    l ∘ symbolCoding Prod.fst, ?_, (RecoveryBridge.joiningRecovery ρ _).mpr hl⟩
  exact (probMap_comp ν (measurable_pairPaths hB measurable_id)
    (ShiftLimits.measurable_symbolCoding measurable_snd)).trans
    (ProbabilityMeasure.toMeasure_injective Measure.map_id)

/-- The one-row specialization of affine kernel recovery at slope and divisor one. -/
def UnitAffineProduct.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
  ∀ (r : ℕ) (N : ℕ → ℕ+) (hN : IsCutoffSequence (fun j => (N j : ℕ)))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
    IsTight _ hN (fun j => observe V (L j)) →
  ∀ (fallback : Fin r → ℂ) (ν : ProcessLaw (Unit → Fin r → ℂ)),
    IsPrefixLimit N (fun t => ShiftLimits.ProcessSpec.empiricalLaw
      (fun z (_ : Unit) => affineReading fallback (observe V (L t)) ⟨1, 0⟩ 1 z) (N t)) ν →
    ∃ k, KernelRecoverySpecs.RecoveredKernel ν k

theorem fixed_of_unitAffine.{u} (h : UnitAffineProduct.{u}) : fixedPhaseProductValue := by
  apply fixed_of_ordinary.{u}
  intro A _ _ _ V hV r N hN L ht fallback μ hμ
  let f (x : Fin r → ℂ) (_ : Unit) := x
  have hf : Continuous f := continuous_pi fun _ => continuous_id
  have hp := mapShiftLimit f hf fallback (fun t => observe V (L t)) N μ hμ
  change IsPrefixLimit N (fun t => ShiftLimits.ProcessSpec.empiricalLaw
    (signedExtension (f fallback) (fun n => f (observe V (L t) n))) (N t))
    (μ.map (symbolCoding f)) at hp
  have hrow (t : ℕ) :
      (fun z (_ : Unit) => affineReading fallback (observe V (L t)) ⟨1, 0⟩ 1 z) =
        signedExtension (f fallback) (fun n => f (observe V (L t) n)) := by
    funext z i
    change signedExtension fallback (divisibilityLift 1 (observe V (L t))) (1 * z + 0) =
      signedExtension (f fallback) (fun n => f (observe V (L t) n)) z i
    simp only [one_mul, add_zero, CoreSpec.signedExtension]
    split
    · change (if (1 : ℕ) ∣ z.toNat then observe V (L t) (z.toNat / 1) else 0) = _
      simp [f]
    · rfl
  have ha : IsPrefixLimit N (fun t => ShiftLimits.ProcessSpec.empiricalLaw
      (fun z (_ : Unit) => affineReading fallback (observe V (L t)) ⟨1, 0⟩ 1 z) (N t))
      (μ.map (symbolCoding f)) := by
    simpa only [hrow] using hp
  obtain ⟨k, hk⟩ := h V hV r N hN L ht fallback _ ha
  exact projectProduct f (fun x => x ()) hf.measurable (measurable_pi_apply ())
    (fun _ => rfl) μ (product_of_recovered _ hk)

open AffineGroupsSpec GroupDescentSpecs in
/-- The conclusion of the frozen affine theorem, viewed as a standalone assertion. -/
def AffineProduct.{u} : Prop :=
  ∀ {ι : Type} [Countable ι] {A : ι → Type u}
    [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)] [∀ i, FiniteDimensional ℂ (A i)]
    (V : (i : ι) → ℕ → A i), (∀ i, IsMultiplicative (V i)) →
  ∀ (r : ι → ℕ) (N : ℕ → ℕ+) (hN : IsCutoffSequence (fun t => (N t : ℕ)))
    (L : (i : ι) → ℕ → A i →ₗ[ℂ] (Fin (r i) → ℂ)),
    (∀ i, IsTight _ hN (fun t => observe (V i) (L i t))) →
  ∀ (ab : ι → AffineForm) (d : ι → ℕ+) (fallback : (i : ι) → Fin (r i) → ℂ)
    (ν : ProcessLaw ((i : ι) → Fin (r i) → ℂ)),
    IsPrefixLimit N (fun t => ShiftLimits.ProcessSpec.empiricalLaw
      (fun z i => affineReading (fallback i) (observe (V i) (L i t)) (ab i) (d i) z) (N t)) ν →
    ∃ k : Path ((i : ι) → Fin (r i) → ℂ) →
        Path (ProbabilityMeasure ((i : ι) → Fin (r i) → ℂ)),
      KernelRecoverySpecs.RecoveredKernel ν k ∧
        GroupProduct ν (groupProjection (fraction ∘ ab)) k

private theorem unitAffine_of_affine.{u} (ha : AffineProduct.{u}) : UnitAffineProduct.{u} := by
  intro A _ _ _ V hV r N hN L ht fallback ν hν
  obtain ⟨k, hk, _⟩ := ha (ι := Unit) (A := fun _ => A) (fun _ => V) (fun _ => hV)
    (fun _ => r) N hN (fun _ => L) (fun _ => ht) (fun _ => ⟨1, 0⟩) (fun _ => 1)
    (fun _ => fallback) ν hν
  exact ⟨k, hk⟩

theorem affine_iff_fixed_conditional.{u} (ha : AffineGroupsSpec.affineGroupsStatement.{u}) :
    fixedPhaseProductValue ↔ AffineProduct.{u} :=
  ⟨ha, fun h => fixed_of_unitAffine (unitAffine_of_affine h)⟩

theorem unitAffine_iff_fixed_conditional.{u} (ha : AffineGroupsSpec.affineGroupsStatement.{u}) :
    fixedPhaseProductValue ↔ UnitAffineProduct.{u} := by
  exact ⟨fun hP => unitAffine_of_affine (ha hP), fixed_of_unitAffine⟩

theorem ordinary_conditional.{u} : ordinaryStatement.{u} :=
  ⟨fun hP => ordinary_of_lifted (lifted_of_fixed ApproxB.phaseApproximation.{u} hP),
    fixed_of_ordinary⟩

theorem lifted_conditional.{u} : liftedStatement.{u} :=
  ⟨lifted_of_fixed ApproxB.phaseApproximation.{u},
    fun h => fixed_of_ordinary (ordinary_of_lifted h)⟩

theorem marked_conditional.{u} : markedStatement.{u} :=
  ⟨marked_of_fixed ApproxB.phaseApproximation.{u},
    fun h => fixed_of_ordinary (ordinary_of_lifted (lifted_of_marked h))⟩

theorem affine_conditional.{u} (ha : AffineGroupsSpec.affineGroupsStatement.{u})
    (ht : AffineGroupsSpec.translateAffineStatement) : affineStatement.{u} :=
  ⟨ha, ht⟩

end
end ArithmeticShiftLaws.ReductionC

universe v8_closure_ed86f71b9ef95cf8_u0
theorem _root_.«ArithmeticShiftLaws».«ReductionC».«affine» : _root_.«ArithmeticShiftLaws».«ReductionCSpec».«affineStatement».{v8_closure_ed86f71b9ef95cf8_u0} :=
  @_root_.«ArithmeticShiftLaws».«ReductionC».«affine_conditional».{v8_closure_ed86f71b9ef95cf8_u0} (@_root_.«ArithmeticShiftLaws».«AffineGroups».«affineGroups».{v8_closure_ed86f71b9ef95cf8_u0}) (@_root_.«ArithmeticShiftLaws».«AffineGroups».«translateAffine»)
theorem _root_.«ArithmeticShiftLaws».«ReductionC».«lifted» : _root_.«ArithmeticShiftLaws».«ReductionCSpec».«liftedStatement».{v8_closure_ed86f71b9ef95cf8_u0} :=
  @_root_.«ArithmeticShiftLaws».«ReductionC».«lifted_conditional».{v8_closure_ed86f71b9ef95cf8_u0}
theorem _root_.«ArithmeticShiftLaws».«ReductionC».«marked» : _root_.«ArithmeticShiftLaws».«ReductionCSpec».«markedStatement».{v8_closure_ed86f71b9ef95cf8_u0} :=
  @_root_.«ArithmeticShiftLaws».«ReductionC».«marked_conditional».{v8_closure_ed86f71b9ef95cf8_u0}
theorem _root_.«ArithmeticShiftLaws».«ReductionC».«ordinary» : _root_.«ArithmeticShiftLaws».«ReductionCSpec».«ordinaryStatement».{v8_closure_ed86f71b9ef95cf8_u0} :=
  @_root_.«ArithmeticShiftLaws».«ReductionC».«ordinary_conditional».{v8_closure_ed86f71b9ef95cf8_u0}
