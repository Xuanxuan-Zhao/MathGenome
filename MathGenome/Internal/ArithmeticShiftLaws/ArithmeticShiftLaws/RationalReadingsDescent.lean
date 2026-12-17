import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalReadingsDescent
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTables
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GroupDescent
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RationalLimitBridges
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.RationalReadingsDescent

open CoreSpec ResidueSpecs ResidueQuotientSpec RetainedModuleSpec ScaleReadingsSpec
open PartialDilationsSpec ExtendedOrbitSpec RotatedScaleSpec ScaleEquationSpec
open RationalProductsSpec RationalNoiseSpec RationalLimitBridgesSpec
open RationalReadingsDescentSpec ScaleTablesSpec

open private conditionalLaw_map completed_mono from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

noncomputable section

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
  {V : ℕ → A} {m r : ℕ}

private theorem measurable_decode_version_pair (hG : IsMultiplicative G)
    (Q : Finset Nat.Primes) (b : Module.Basis (Fin m) ℂ (M D G V)) (c d : ℕ+) :
    ∃ f : profiniteIntValue × Coordinates m r → (Fin r → ℂ),
      Measurable f ∧ ∀ᵐ z ∂haarValue, ∀ y : Coordinates m r,
        f (z, y) = ScaleDecodeSpec.decode D G V Q c d z (b.constr ℂ y) := by
  classical
  letI : NeZero c.val := ⟨c.ne_zero⟩
  letI : NeZero d.val := ⟨d.ne_zero⟩
  have ht (n : ℕ) := ScaleTables.finiteTables D G hG c.val d.val Q 0
    (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
    (pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
  choose q hq table bad h using ht
  letI (n : ℕ) : NeZero (q n) := hq n
  have hbad (n : ℕ) : MeasurableSet (bad n) := (h n).2.1
  let fail := ⋂ n, bad n
  have hfail : MeasurableSet fail := MeasurableSet.iInter hbad
  have hnull : haarValue fail = 0 := by
    by_contra hn
    have hpos : 0 < haarValue fail := pos_iff_ne_zero.mpr hn
    have htend : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
    exact (not_lt_of_ge (measure_mono (iInter_subset bad n)))
      ((h n).2.2.2.1.trans hn)
  let piece (n : ℕ) (a : ZMod (q n) × Coordinates m r) : Fin r → ℂ :=
    let t := table n a.1
    ScaleDecodeSpec.evaluate D G V (b.constr ℂ a.2)
      (ScaleDecodeSpec.coefficient D G V t.2.1 (t.2.2 * (t.1 : B D G)))
  have hp (n : ℕ) : Measurable (piece n) := by
    apply measurable_from_prod_countable_right
    intro a
    let t := table n a
    let k := ScaleDecodeSpec.coefficient D G V t.2.1 (t.2.2 * (t.1 : B D G))
    change Measurable (fun y : Coordinates m r => ScaleDecodeSpec.evaluate D G V
      (b.constr ℂ y) k)
    unfold ScaleDecodeSpec.evaluate
    split
    · simp only [Module.Basis.constr_apply_fintype]
      fun_prop
    · exact measurable_const
  let test (n : ℕ) (p : profiniteIntValue × Coordinates m r) :=
    p.1 ∉ bad n ∨ p.1 ∈ fail
  have htest (p : profiniteIntValue × Coordinates m r) : ∃ n, test n p := by
    by_cases hf : p.1 ∈ fail
    · exact ⟨0, Or.inr hf⟩
    · obtain ⟨n, hn⟩ := not_forall.mp (fun ha => hf (mem_iInter.mpr ha))
      exact ⟨n, Or.inl hn⟩
  let approx (n : ℕ) (p : profiniteIntValue × Coordinates m r) : Fin r → ℂ :=
    if dividesValue d.val p.1 then piece n (residueValue (q n) p.1, p.2) else 0
  have happ (n : ℕ) : Measurable (approx n) := by
    apply Measurable.ite
    · exact measurable_fst ((OrdinaryV89.ProfiniteInt.isClopen_residue_fiber d.val 0).1.measurableSet)
    · exact (hp n).comp
        (((OrdinaryV89.ProfiniteInt.continuous_residue (q n)).measurable.comp measurable_fst).prodMk
          measurable_snd)
    · exact measurable_const
  refine ⟨fun p => approx (Nat.find (htest p)) p, Measurable.find happ
    (fun n => measurable_fst ((hbad n).compl.union hfail)) htest, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz y
  let n := Nat.find (htest (z, y))
  have hgood : z ∉ bad n := (Nat.find_spec (htest (z, y))).resolve_right hz
  change approx n (z, y) = _
  unfold approx ScaleDecodeSpec.decode
  dsimp only
  by_cases hd : dividesValue d.val z
  · have he : table n (residueValue (q n) z) =
        (scaleRatio D G c.val d.val ⟨z, hd⟩,
          residuePrimePart Q (rescale c.val d.val ⟨z, hd⟩),
          residueRemoved D G (rescale c.val d.val ⟨z, hd⟩)) := by
      by_contra hne
      exact hgood ((h n).2.2.1 ⟨hd, hne⟩)
    rw [ite_eq_left hd, dite_eq_left hd]
    simp only [piece, he]
  · rw [ite_eq_right hd, dite_eq_right hd]

private theorem measurable_decode_version (hG : IsMultiplicative G)
    (Q : Finset Nat.Primes) (b : Module.Basis (Fin m) ℂ (M D G V)) :
    ∃ f : profiniteIntValue × Coordinates m r → Readings r,
      Measurable f ∧ ∀ᵐ z ∂haarValue, ∀ (y : Coordinates m r) (c d : ℕ+),
        f (z, y) c d = ScaleDecodeSpec.decode D G V Q c d z (b.constr ℂ y) := by
  choose f hf he using measurable_decode_version_pair hG Q b
  refine ⟨fun p c d => f c d p, Measurable.of_eval fun c => Measurable.of_eval (hf c), ?_⟩
  filter_upwards [ae_all_iff.mpr (fun c => ae_all_iff.mpr (he c))] with z hz y c d
  exact hz c d y

/-- Relabel the sites, form the fraction blocks and take their finite time marginals. -/
private theorem regroup_product {Ω I F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace F]
    {μ : Measure Ω} {field : MeasurableSpace Ω} {X : Ω → I → F}
    (k : I → Ω → ProbabilityMeasure F) (e : ℤ × Fraction → I)
    (he : Function.Injective e)
    (hX : @IsConditionalLaw Ω _ mΩ _ μ field X
      (fun x => ⟨Measure.infinitePi (fun i => (k i x : Measure F)), inferInstance⟩)) :
    let K : Ω → Path (ProbabilityMeasure (Fraction → F)) := fun x j =>
      ⟨Measure.infinitePi (fun s => (k (e (j, s)) x : Measure F)), inferInstance⟩
    (∀ j : ℤ, @IsConditionalLaw Ω _ mΩ _ μ field (fun x s => X x (e (j, s))) (fun x => K x j)) ∧
    (∀ J : Finset ℤ, @IsConditionalLaw Ω _ mΩ _ μ field (fun x (j : J) s => X x (e (j, s)))
      (finiteKernelProduct K J)) ∧
    ∀ x j, iIndepFun (fun (s : Fraction) (a : Fraction → F) => a s)
      (K x j : Measure (Fraction → F)) := by
  let K : Ω → Path (ProbabilityMeasure (Fraction → F)) := fun x j =>
    ⟨Measure.infinitePi (fun s => (k (e (j, s)) x : Measure F)), inferInstance⟩
  let R (a : I → F) (p : ℤ × Fraction) : F := a (e p)
  have hR : Measurable R := Measurable.of_eval fun p => measurable_pi_apply (e p)
  have hfull (x : Ω) :
      (Measure.infinitePi (fun i => (k i x : Measure F))).map
        (fun a j s => a (e (j, s))) =
        Measure.infinitePi (fun j => (K x j : Measure (Fraction → F))) := by
    change (Measure.infinitePi (fun i => (k i x : Measure F))).map
      ((MeasurableEquiv.curry ℤ Fraction F) ∘ R) = _
    rw [← Measure.map_map (MeasurableEquiv.curry ℤ Fraction F).measurable hR,
      Measure.map_infinitePi_infinitePi_of_inj he]
    exact Measure.infinitePi_map_curry (fun j s => (k (e (j, s)) x : Measure F))
  let law (x : Ω) : ProbabilityMeasure (I → F) :=
    ⟨Measure.infinitePi (fun i => (k i x : Measure F)), inferInstance⟩
  let groupedLaw (x : Ω) : ProbabilityMeasure (ℤ → Fraction → F) :=
    ⟨Measure.infinitePi (fun j => (K x j : Measure (Fraction → F))), inferInstance⟩
  have hgroup : @IsConditionalLaw Ω _ mΩ _ μ field (fun x j s => X x (e (j, s)))
      (fun x => ⟨Measure.infinitePi (fun j => (K x j : Measure (Fraction → F))),
        inferInstance⟩) := by
    have hm : Measurable (fun (a : I → F) (j : ℤ) (s : Fraction) => a (e (j, s))) :=
      (MeasurableEquiv.curry ℤ Fraction F).measurable.comp hR
    have h := conditionalLaw_map (mΩ := mΩ) hX hm
    have hmap : (fun x => (law x).map (fun a j s => a (e (j, s)))) = groupedLaw :=
      funext fun x => Subtype.ext (hfull x)
    change @IsConditionalLaw Ω _ mΩ _ μ field (fun x j s => X x (e (j, s)))
      (fun x => (law x).map (fun a j s => a (e (j, s)))) at h
    rw [hmap] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have h := conditionalLaw_map (mΩ := mΩ) hgroup (measurable_pi_apply j)
    change @IsConditionalLaw Ω _ mΩ _ μ field (fun x s => X x (e (j, s)))
      (fun x => (groupedLaw x).map (fun a => a j)) at h
    have heval : (fun x => (groupedLaw x).map (fun a => a j)) = fun x => K x j :=
      funext fun x => Subtype.ext
        (Measure.infinitePi_map_eval (fun i => (K x i : Measure (Fraction → F))) j)
    rw [heval] at h
    exact h
  · intro J
    have h := conditionalLaw_map (mΩ := mΩ) hgroup (Finset.measurable_restrict J)
    change @IsConditionalLaw Ω _ mΩ _ μ field (fun x (j : J) s => X x (e (j, s)))
      (fun x => (groupedLaw x).map J.restrict) at h
    have hrestrict : (fun x => (groupedLaw x).map J.restrict) = finiteKernelProduct K J :=
      funext fun x => Subtype.ext
        (Measure.infinitePi_map_restrict (fun i => (K x i : Measure (Fraction → F))))
    rw [hrestrict] at h
    exact h
  · intro x j
    exact iIndepFun_infinitePi (X := fun _ a => a) (fun _ => measurable_id)

private theorem ae_positive_fst {good : profiniteIntValue → Prop}
    (hgood : ∀ᵐ z ∂haarValue, good z) :
    ∀ᵐ z ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))), good z.1 := by
  rw [ae_iff] at hgood ⊢
  apply le_antisymm ?_ bot_le
  refine (Measure.restrict_le_self (μ := ambientMeasure) _).trans ?_
  change (haarValue.prod volume) (Prod.fst ⁻¹' {z | ¬ good z}) ≤ 0
  rw [← prod_univ, Measure.prod_prod, hgood, zero_mul]

private def readingTransform
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (decode : profiniteIntValue × Coordinates m r → Readings r)
    (s : ℚ) : (Space × (ℚ → Torus D G)) × Coordinates m r → Readings r :=
  let rotate := fun q : Torus D G × Coordinates m r =>
    coordinateAction b act (scalarUnits D G q.1) q.2
  decode ∘ fun p => (primitiveResidue s p.1.1.1, (rotate ∘ fun a => (a.1.2 s, a.2)) p)

private theorem measurable_readingTransform
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (haction : Continuous (fun p : Torus D G × Coordinates m r =>
      coordinateAction b act (scalarUnits D G p.1) p.2))
    {decode : profiniteIntValue × Coordinates m r → Readings r}
    (hdecode : Measurable decode) (s : ℚ) :
    Measurable (readingTransform b act decode s) := by
  let Input := (Space × (ℚ → Torus D G)) × Coordinates m r
  have hz : Continuous (primitiveResidue s) := by
    change Continuous (fun z : profiniteIntValue => s.den • z + diagonalValue s.num)
    simp only [nsmul_eq_mul]
    exact (continuous_const.mul continuous_id).add continuous_const
  have hres : Measurable (fun p : Input => primitiveResidue s p.1.1.1) :=
    hz.measurable.comp measurable_fst.fst.fst
  have hargs : Measurable (fun p : Input => (p.1.2 s, p.2)) :=
    ((measurable_pi_apply s).comp measurable_fst.snd).prodMk measurable_snd
  unfold readingTransform
  exact hdecode.comp (hres.prodMk (haction.measurable.comp hargs))

universe u

theorem observedPinskerProduct_conditional
    (continuousRotation : continuousRotationActionStatement.{u})
    (aeLocal : aeLocalBaseStatement.{u})
    (rotatedLaw : conditionalRotatedPathStatement.{u})
    (wholeField : wholeBackgroundFieldStatement.{u})
    (siteBijective : siteBijectiveStatement)
    (mappedPi : conditionalMappedPiStatement.{0, 0, 0, 0, 0})
    (congrVar : conditionalLawCongrVarStatement.{0, 0}) :
    observedPinskerProductStatement.{u} := by
  intro A _ _ W D G V m r Q b act hact P ρ _ hcentre hprod hgraph hG hdecode hstat hent
  obtain ⟨decode, hdecodeMeas, hdecodeAE⟩ := measurable_decode_version hG Q b
  let Ω := RationalSample D G m r
  let BG := Space × (ℚ → Torus D G)
  let μ : Measure Ω := P
  let bg : Ω → BG := rationalBackground
  let field := completedField μ (MeasurableSpace.comap bg inferInstance)
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  let prob (s : ℚ) (x : Ω) : ProbabilityMeasure (Coordinates m r) :=
    ⟨ρ (localPrimitiveBase s x.1), inferInstance⟩
  have haction : Continuous (fun p : Torus D G × Coordinates m r =>
      coordinateAction b act (scalarUnits D G p.1) p.2) :=
    continuousRotation (D := D) (G := G) (r := r) b act hact
  let transform := readingTransform b act decode
  have htransform (s : ℚ) : Measurable (transform s) :=
    measurable_readingTransform b act haction hdecodeMeas s
  have hbg : Measurable[Prod.instMeasurableSpace] bg :=
    measurable_fst.prodMk (Measurable.of_eval fun s =>
      measurable_snd.snd.snd.comp ((measurable_pi_apply s).comp measurable_snd))
  have hbgField : Measurable[field] bg :=
    (comap_measurable bg).mono le_eventuallyMeasurableSpace le_rfl
  have hfield : field ≤ @NullMeasurableSpace.instMeasurableSpace Ω Prod.instMeasurableSpace μ :=
    completed_mono (mΩ := Prod.instMeasurableSpace) hbg.comap_le
  have hrot : Measurable[Prod.instMeasurableSpace] (rotated : Ω → ℚ → Coordinates m r) :=
    Measurable.of_eval fun s => measurable_snd.snd.fst.comp
      ((measurable_pi_apply s).comp measurable_snd)
  have hrotLaw := rotatedLaw (D := D) (G := G) (m := m) (r := r) P ρ hprod
  have hmapped := mappedPi (mΩ := Prod.instMeasurableSpace) P field hfield bg hbgField rotated hrot prob hrotLaw transform htransform
  let k (s : ℚ) (x : Ω) : ProbabilityMeasure (Readings r) :=
    (prob s x).map (fun y => transform s (bg x, y))
  have hae : ∀ᵐ x ∂μ, ∀ s : ℚ, ∀ (y : Coordinates m r) (c d : ℕ+),
      decode (primitiveResidue s x.1.1, y) c d =
        ScaleDecodeSpec.decode D G V Q c d (primitiveResidue s x.1.1) (b.constr ℂ y) := by
    exact ae_all_iff.mpr (fun s => aeLocal (D := D) (G := G) (m := m) (r := r) μ hcentre s _ (ae_positive_fst hdecodeAE))
  have heq : (fun x : Ω => fun s => transform s (bg x, rotated x s)) =ᵐ[μ] readings := by
    filter_upwards [hae, hgraph, hdecode] with x hx hrotX hreadX
    funext s c d
    change decode (primitiveResidue s x.1.1, coordinateAction b act
      (scalarUnits D G (x.2 s).2.2.2) (rotated x s)) c d = readings x s c d
    rw [← hrotX s, hx s, hreadX s]
  have hreadLaw : @IsConditionalLaw Ω _ Prod.instMeasurableSpace _ μ field (readings : Ω → ℚ → Readings r)
      (fun x => ⟨Measure.infinitePi (fun s => (k s x : Measure (Readings r))), inferInstance⟩) :=
    congrVar (mΩ := Prod.instMeasurableSpace) hmapped heq
  let e (p : ℤ × Fraction) : ℚ := site p.1 p.2
  let K (x : Ω) (j : ℤ) : ProbabilityMeasure (Fraction → Readings r) :=
    ⟨Measure.infinitePi (fun s => (k (e (j, s)) x : Measure (Readings r))), inferInstance⟩
  obtain ⟨hsite, hblock, hind⟩ := regroup_product (mΩ := Prod.instMeasurableSpace) k e siteBijective.1 hreadLaw
  have hK : @RecoveryBridgeSpecs.RealizationProduct Ω _ _ Prod.instMeasurableSpace _ _
      μ background observed K := by
    unfold RecoveryBridgeSpecs.RealizationProduct
    rw [wholeField (D := D) (G := G) (m := m) (r := r) μ]
    exact ⟨hsite, hblock⟩
  have hB : Measurable[Prod.instMeasurableSpace] (background : Ω → _) := by
    apply Measurable.of_eval
    intro j
    have hj : Measurable (fun z : profiniteIntValue => translateValue j z) :=
      (continuous_id.add continuous_const).measurable
    exact (((hj.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      (Measurable.of_eval fun s =>
        measurable_snd.snd.snd.comp ((measurable_pi_apply (site j s)).comp measurable_snd)))
  have hX : Measurable[Prod.instMeasurableSpace] (observed : Ω → _) :=
    Measurable.of_eval fun j => Measurable.of_eval fun s =>
      measurable_fst.comp ((measurable_pi_apply (site j s)).comp measurable_snd)
  exact ⟨K, hK, GroupDescent.descent (Ω := Ω) P background observed (fun s a => a s) K hB hX
    (fun s => measurable_pi_apply s) hstat hent hK (Eventually.of_forall hind)⟩

end

end ArithmeticShiftLaws.RationalReadingsDescent

universe v8_closure_ea0aa0568836642c_u0
theorem _root_.«ArithmeticShiftLaws».«RationalReadingsDescent».«observedPinskerProduct» : _root_.«ArithmeticShiftLaws».«RationalReadingsDescentSpec».«observedPinskerProductStatement».{v8_closure_ea0aa0568836642c_u0} :=
  @_root_.«ArithmeticShiftLaws».«RationalReadingsDescent».«observedPinskerProduct_conditional».{v8_closure_ea0aa0568836642c_u0} (@_root_.«ArithmeticShiftLaws».«RationalLimitBridges».«continuousRotationAction».{v8_closure_ea0aa0568836642c_u0}) (@_root_.«ArithmeticShiftLaws».«RationalLimitBridges».«aeLocalBase».{v8_closure_ea0aa0568836642c_u0}) (@_root_.«ArithmeticShiftLaws».«RationalLimitBridges».«conditionalRotatedPath».{v8_closure_ea0aa0568836642c_u0}) (@_root_.«ArithmeticShiftLaws».«RationalLimitBridges».«wholeBackgroundField».{v8_closure_ea0aa0568836642c_u0}) (@_root_.«ArithmeticShiftLaws».«RationalLimitBridges».«siteBijective») (@_root_.«ArithmeticShiftLaws».«RationalLimitBridges».«conditionalMappedPi».{0, 0, 0, 0, 0}) (@_root_.«ArithmeticShiftLaws».«RationalLimitBridges».«conditionalLawCongrVar».{0, 0})
