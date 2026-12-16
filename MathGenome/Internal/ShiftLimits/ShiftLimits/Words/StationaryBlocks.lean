import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.StationaryBlocks
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.StructureGap
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.OrbitConvergence
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcObservations
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.GapLimit
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.OffsetJoining
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.OrbitConditional
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.OrbitEntropy
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.OrbitSection

import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcObservations
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.OrbitConvergence
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.StructureGap
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ShiftLimits

open StationaryBlocksSpec

noncomputable section

theorem stationaryBlockGapLimit_conditional : stationaryBlockGapLimitStatement := by
  intro α coefficient hα hc X hX
  have h := groupingGap_limit α coefficient hα hc X hX
  have ht : Tendsto (fun m : ℕ+ => (m : ℕ) - 1) atTop atTop := by
    refine tendsto_atTop.2 fun n => (eventually_ge_atTop (⟨n + 1, by omega⟩ : ℕ+)).mono ?_
    intro m hm
    change n + 1 ≤ (m : ℕ) at hm
    exact Nat.le_sub_of_add_le hm
  refine ⟨_, (h.comp ht).congr fun m => ?_⟩
  obtain ⟨n, hn⟩ := m
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n => rfl

private theorem map_probability_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (P : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

open private joinedPath measurable_joinedPath from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.OffsetJoining
open private entropyRate_nonneg from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy

open OffsetJoiningSpec OrbitConvergenceSpec

private theorem finite_offset_joining (X : ProcessLaw Circle) (hX : Stationary X)
    (m : ℕ → ℕ+) (c : ∀ j, WordGrouping (m j : ℕ)) :
    ∃ (s : ℕ → Set Circle) (hs : ∀ j, Fintype (s j)),
      letI := hs
      ∃ Γ : ProcessLaw (OrbitAlphabet s),
        Stationary Γ ∧ firstProcessMarginal Γ = X ∧
        (∀ j, Γ.map (symbolCoding (fun a => (a.2 j : Circle))) = offsetPhaseLaw X m c j) ∧
        ∀ j, orbitResidualLaw Γ j = offsetResidualLaw X m c j := by
  classical
  let phaseAt (j : ℕ) (p : Set.range ((c j).val) × Fin (m j : ℕ)) : Circle := p.1.val p.2
  let s (j : ℕ) := Set.range (phaseAt j)
  letI (j : ℕ) : Fintype (Set.range ((c j).val)) := (c j).property.2.fintype
  letI (j : ℕ) : Fintype (s j) := Fintype.ofFinite _
  let defaultPhase (j : ℕ) : s j := ⟨(c j).val 1 ⟨0, (m j).pos⟩,
    ⟨(⟨(c j).val 1, ⟨1, rfl⟩⟩, ⟨0, (m j).pos⟩), rfl⟩⟩
  let encode (j : ℕ) (v : Circle) : s j := if h : v ∈ s j then ⟨v, h⟩ else defaultPhase j
  have hencode (j : ℕ) : Measurable (encode j) := by
    apply (MeasurableEmbedding.subtype_coe ((Set.finite_range (phaseAt j)).measurableSet)).measurable_comp_iff.mp
    change Measurable (fun v : Circle => ((encode j v : s j) : Circle))
    have he : (fun v : Circle => ((encode j v : s j) : Circle)) =
        (s j).piecewise id (fun _ => (defaultPhase j).val) := by
      funext v
      by_cases hv : v ∈ s j <;> simp [encode, Set.piecewise, hv]
    rw [he]
    exact measurable_id.piecewise
      ((Set.finite_range (phaseAt j)).measurableSet) measurable_const
  let E (a : Circle × (ℕ → Circle)) : OrbitAlphabet s := (a.1, fun j => encode j (a.2 j))
  have hE : Measurable E := measurable_fst.prodMk <| measurable_pi_iff.mpr fun j =>
    (hencode j).comp ((measurable_pi_apply j).comp measurable_snd)
  let P := offsetJointLaw X m c
  let Γ := P.map (symbolCoding E)
  have hP := offsetJoining X hX m c
  have hraw := measurable_joinedPath m c
  have hphase (j : ℕ) : ∀ (ω : Path Circle × (∀ j, Fin (m j : ℕ))) i,
      offsetPhase (m j) (c j) ω.1 (ω.2 j) i ∈ s j := by
    intro ω i
    let p := blockPosition (m j) (ω.2 j) i
    let w : Fin (m j : ℕ) → Circle := fun t => ω.1 (i - (p.val : ℤ) + (t.val : ℤ))
    exact ⟨(⟨(c j).val w, ⟨w, rfl⟩⟩, p), rfl⟩
  refine ⟨s, inferInstance, Γ, stationary_symbolCoding hP.1 hE, ?_, ?_, ?_⟩
  · rw [show firstProcessMarginal Γ = firstProcessMarginal P from
          map_probability_comp P (measurable_symbolCoding hE) (measurable_symbolCoding measurable_fst)]
    exact hP.2.1
  · intro j
    unfold Γ P offsetPhaseLaw
    change (((offsetExtension X m).map (joinedPath m c)).map _).map _ = _
    rw [map_probability_comp _ hraw (measurable_symbolCoding hE),
      map_probability_comp _ ((measurable_symbolCoding hE).comp hraw)
        (measurable_symbolCoding (Q := fun a : OrbitAlphabet s => (a.2 j : Circle))
          (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)))]
    congr 1
    funext ω i
    change (encode j (offsetPhase (m j) (c j) ω.1 (ω.2 j) i)).val = _
    simp [encode, hphase]
  · intro j
    unfold orbitResidualLaw Γ P offsetResidualLaw
    change (((offsetExtension X m).map (joinedPath m c)).map _).map _ = _
    rw [map_probability_comp _ hraw (measurable_symbolCoding hE),
      map_probability_comp _ ((measurable_symbolCoding hE).comp hraw) (by fun_prop)]
    congr 1
    funext ω
    change ω.1 0 * ((encode j (offsetPhase (m j) (c j) ω.1 (ω.2 j) 0)).val)⁻¹ = _
    simp [encode, hphase]


open private arcProbabilityLp dist_arcProbabilityLp from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcInjection

/-- On a compact metric space embedded into the space of laws, convergence in
probability in arc distance implies convergence in probability in the given metric. -/
private theorem inMeasure_of_arcDistance {Ω M : Type*} [MeasurableSpace Ω]
    [MetricSpace M] [CompactSpace M] (P : ProbabilityMeasure Ω)
    {α : ℝ} (hα : IsArcLength α) {f : M → ProbabilityMeasure Circle}
    (hf : Continuous f) (hi : Function.Injective f) {a : ℕ → Ω → M} {b : Ω → M}
    (h : ErrorVanishesInProbability P atTop (fun j x => arcDistance α (f (a j x)) (f (b x)))) :
    TendstoInMeasure (P : Measure Ω) a atTop b := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let D (p : M × M) := arcDistance α (f p.1) (f p.2)
  have hD : Continuous D := by
    unfold D
    simp_rw [← dist_arcProbabilityLp α hα]
    have hcont : Continuous (arcProbabilityLp α hα) := continuous_arc_probability_toLp α hα
    exact (hcont.comp (hf.comp continuous_fst)).dist (hcont.comp (hf.comp continuous_snd))
  let S : Set (M × M) := {p | ε ≤ dist p.1 p.2}
  have hS : IsCompact S :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  have hδ : ∃ δ > 0, ∀ p ∈ S, δ ≤ D p := by
    by_cases hs : S.Nonempty
    · obtain ⟨p, hp, hm⟩ := hS.exists_isMinOn hs hD.continuousOn
      refine ⟨D p, ?_, hm⟩
      apply lt_of_le_of_ne ((arcDistance_metric α hα).1 _ _)
      intro he
      have hp' := hi (((arcDistance_metric α hα).2.1 _ _).1 he.symm)
      change ε ≤ dist p.1 p.2 at hp
      rw [hp', dist_self] at hp
      exact (not_le_of_gt hε) hp
    · exact ⟨1, zero_lt_one, fun p hp => (hs ⟨p, hp⟩).elim⟩
  obtain ⟨δ, hδ, hle⟩ := hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ)
    (fun _ => ENNReal.toReal_nonneg) fun j => ?_
  exact measureReal_mono (fun x hx => hle (a j x, b x) hx) (measure_ne_top _ _)

private theorem weakInMeasure_of_arcDistance {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {α : ℝ} (hα : IsArcLength α)
    {a : ℕ → Ω → ProbabilityMeasure Circle} {b : Ω → ProbabilityMeasure Circle}
    (h : ErrorVanishesInProbability P atTop (fun j x => arcDistance α (a j x) (b x))) :
    OrbitConditionalSpec.WeakTendstoInProbability (P : Measure Ω) a b := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Circle)
  letI : CompactSpace (LevyProkhorov (ProbabilityMeasure Circle)) :=
    e.compactSpace
  exact inMeasure_of_arcDistance P hα e.symm.continuous e.symm.injective h

open private labelConditionalLaw_apply from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound

/-- On a finite range the atom formula identifies the two conditional laws almost surely. -/
private theorem conditionalLaw_eq_label {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
    [MeasurableSingletonClass L] [Fintype L] (P : ProbabilityMeasure Ω)
    {Z : Ω → Circle} (hZ : Measurable Z) {B : Ω → L} (hB : Measurable B)
    {v : L → Circle} (hv : Measurable v) (hvi : Function.Injective v) :
    (fun x => CodeBoundSpec.labelConditionalLaw P Z hZ B (B x)) =ᵐ[(P : Measure Ω)]
      OrbitConditionalSpec.conditionalLaw (P : Measure Ω) Z (v ∘ B) := by
  classical
  let μ := (P : Measure Ω)
  have hn (l : L) : ∀ᵐ x ∂μ, μ (B ⁻¹' {l}) = 0 → B x ≠ l := by
    by_cases h : μ (B ⁻¹' {l}) = 0
    · rw [ae_iff]
      simpa only [true_implies, not_not, h] using (show μ {x | B x = l} = 0 from h)
    · exact Eventually.of_forall fun _ ha => (h ha).elim
  filter_upwards [ae_all_iff.2 hn] with x hx
  have hatom : μ (B ⁻¹' {B x}) ≠ 0 := fun h => hx (B x) h rfl
  have hpre : (v ∘ B) ⁻¹' {v (B x)} = B ⁻¹' {B x} := by
    ext y
    simp [hvi.eq_iff]
  have hvB := hv.comp hB
  have hmass : μ.map (v ∘ B) {v (B x)} = μ (B ⁻¹' {B x}) := by
    rw [Measure.map_apply hvB (measurableSet_singleton _), hpre]
  apply Subtype.ext
  ext t ht
  change (CodeBoundSpec.labelConditionalLaw P Z hZ B (B x) : Measure Circle) t =
    condDistrib Z (v ∘ B) μ (v (B x)) t
  rw [condDistrib_apply_of_ne_zero hvB hZ _ (by rwa [hmass]) t, hmass]
  rw [Measure.map_apply (hvB.prodMk hZ) ((measurableSet_singleton _).prod ht)]
  rw [labelConditionalLaw_apply P hZ B (B x) hatom ht, cond_apply (hB (measurableSet_singleton _))]
  have hs : B ⁻¹' {B x} ∩ Z ⁻¹' t = (fun a => ((v ∘ B) a, Z a)) ⁻¹' ({v (B x)} ×ˢ t) := by
    ext y
    simp [hvi.eq_iff]
  rw [hs]

open scoped BoundedContinuousFunction
open private continuous_rotateLaw from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.OrbitSection

private theorem borel_le_circleLaw : borel (ProbabilityMeasure Circle) ≤ (inferInstance : MeasurableSpace (ProbabilityMeasure Circle)) := by
  let L := ProbabilityMeasure Circle
  let test (f : Circle →ᵇ NNReal) (κ : L) := ∫⁻ z, f z ∂(κ : Measure Circle)
  let S : Set (Set L) := {s | ∃ (f : Circle →ᵇ NNReal) (u : Set ℝ≥0∞), IsOpen u ∧ s = test f ⁻¹' u}
  let t : TopologicalSpace L := TopologicalSpace.generateFrom S
  let t₀ : TopologicalSpace L := ProbabilityMeasure.instTopologicalSpace
  have heq : t₀ = t := by
    apply le_antisymm
    · apply continuous_id_iff_le.mp
      apply continuous_generateFrom_iff.mpr
      rintro _ ⟨f, u, hu, rfl⟩
      exact @IsOpen.preimage L ℝ≥0∞ t₀ _ (test f)
        (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f) u hu
    · apply continuous_id_iff_le.mp
      change @Continuous L (ProbabilityMeasure Circle) t ProbabilityMeasure.instTopologicalSpace id
      apply (@ProbabilityMeasure.continuous_iff_forall_continuous_lintegral Circle _ _ _ L t id).mpr
      intro f
      exact continuous_def.mpr fun u hu => TopologicalSpace.GenerateOpen.basic _
        ⟨f, u, hu, rfl⟩
  letI : TopologicalSpace.MetrizableSpace (ProbabilityMeasure Circle) :=
    (LevyProkhorov.probabilityMeasureHomeomorph (Ω := Circle)).isEmbedding.metrizableSpace
  letI : MetricSpace (ProbabilityMeasure Circle) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure Circle)
  have : SecondCountableTopology (ProbabilityMeasure Circle) := inferInstance
  change @borel L t₀ ≤ (inferInstance : MeasurableSpace L)
  rw [borel_eq_generateFrom_of_subbasis heq]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨f, u, hu, rfl⟩
  exact ((Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp
    measurable_subtype_coe) hu.measurableSet

section BorelCircleLaws

local instance : MeasurableSpace (ProbabilityMeasure Circle) := borel _
local instance : BorelSpace (ProbabilityMeasure Circle) := ⟨rfl⟩

private theorem residualLaw_of_conditional {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (ν : ProbabilityMeasure Circle)
    {Z : Ω → Circle} {K : Ω → ProbabilityMeasure Circle}
    (hZ : Measurable Z) (hK : Measurable K)
    (hmem : ∀ x, K x ∈ range (fun v : Circle => rotateLaw v ν))
    (hcond : ∀ᵐ x ∂(P : Measure Ω),
      OrbitConditionalSpec.conditionalLaw (P : Measure Ω) Z K x = K x) :
    P.map (fun x => Z x / OrbitSectionSpec.orbitSection ν ⟨K x, hmem x⟩) = ν := by
  let μ := (P : Measure Ω)
  let T := OrbitSectionSpec.RotationOrbit ν
  have hclosed : IsClosed (range (fun v : Circle => rotateLaw v ν)) :=
    (isCompact_range (continuous_rotateLaw ν)).isClosed
  have he : MeasurableEmbedding (fun k : T => k.val) := by
    have hi : Topology.IsClosedEmbedding (fun k : T => k.val) :=
      Topology.IsClosedEmbedding.subtypeVal hclosed
    exact hi.measurableEmbedding
  obtain ⟨phase, hphase, heq⟩ := he.exists_measurable_extend
    (measurable_orbitSection ν) (fun _ => ⟨1⟩)
  have hsec (x : Ω) : phase (K x) = OrbitSectionSpec.orbitSection ν ⟨K x, hmem x⟩ :=
    congrFun heq (⟨K x, hmem x⟩ : T)
  have hrot (x : Ω) : rotateLaw (phase (K x)) ν = K x := by
    rw [hsec x]
    exact rotateLaw_orbitSection ν ⟨K x, hmem x⟩
  simp_rw [← hsec]
  apply ProbabilityMeasure.toMeasure_injective
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g (p : ProbabilityMeasure Circle × Circle) := f (p.2 / phase p.1)
  have hg : Measurable g := f.continuous.measurable.comp (measurable_snd.div
    (hphase.comp measurable_fst))
  have hgi : Integrable (fun x => g (K x, Z x)) μ :=
    Integrable.of_bound (hg.comp (hK.prodMk hZ)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x => f.norm_coe_le_norm _)
  have hce := condExp_prod_ae_eq_integral_condDistrib hK hZ.aemeasurable hg.stronglyMeasurable hgi
  have hh : Measurable (fun x => Z x / phase (K x)) := hZ.div (hphase.comp hK)
  rw [ProbabilityMeasure.toMeasure_map, integral_map hh.aemeasurable f.continuous.aestronglyMeasurable]
  change (∫ x, g (K x, Z x) ∂μ) = _
  rw [← integral_condExp hK.comap_le, integral_congr_ae hce]
  calc
    _ = ∫ _ : Ω, (∫ z, f z ∂(ν : Measure Circle)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hcond] with x hx
      have hmeasure : condDistrib Z K μ (K x) = (K x : Measure Circle) :=
        congrArg (fun p : ProbabilityMeasure Circle => (p : Measure Circle)) hx
      change (∫ z, f (z / phase (K x)) ∂condDistrib Z K μ (K x)) = _
      rw [hmeasure]
      calc
        _ = ∫ z, f (z / phase (K x)) ∂(rotateLaw (phase (K x)) ν : Measure Circle) :=
          congrArg (fun ρ : Measure Circle => ∫ z, f (z / phase (K x)) ∂ρ)
            (congrArg ProbabilityMeasure.toMeasure (hrot x).symm)
        _ = _ := by
          change (∫ z, f (z / phase (K x)) ∂(ν.map (fun w => phase (K x) * w) : Measure Circle)) = _
          have hmul : Measurable (fun w : Circle => phase (K x) * w) :=
            measurable_const.mul measurable_id
          have htest : Continuous (fun z : Circle => f (z / phase (K x))) :=
            f.continuous.comp (continuous_id.div_const _)
          rw [ProbabilityMeasure.toMeasure_map, integral_map hmul.aemeasurable htest.aestronglyMeasurable]
          congr 1
          funext z
          simp [mul_comm (phase (K x)) z]
    _ = _ := by simp [μ]

end BorelCircleLaws

private theorem representation_of_background
    (hbackground : ArcObservationsSpec.backgroundTestStatement)
    {α : ℝ} (hα : IsArcLength α) (P : ProcessLaw (Circle × Circle)) (hP : Stationary P)
    (hzero : processEntropy (secondProcessMarginal P) = 0)
    (he : arcEntropyRate α (firstProcessMarginal P) =
      arcEntropy α (marginal 0 (P.map (symbolCoding (fun z => z.1 / z.2))))) :
    StructureSpec.HasNoiseRepresentation (firstProcessMarginal P) := by
  let Y := secondProcessMarginal P
  let Z := symbolCoding (fun z : Circle × Circle => z.1 / z.2)
  let ν := marginal 0 (P.map Z)
  have hZ : Measurable Z := measurable_symbolCoding (measurable_fst.div measurable_snd)
  have hY : Measurable (fun x : Path (Circle × Circle) => fun i => (x i).2) :=
    measurable_symbolCoding measurable_snd
  obtain ⟨hiid, hindep⟩ := (hbackground α hα P hP hzero).1 he
  change (P : Measure (Path (Circle × Circle))).map (fun x => (Z x, fun i => (x i).2)) =
    (P.map Z : Measure (Path Circle)).prod (Y : Measure (Path Circle)) at hindep
  rw [hiid] at hindep
  refine ⟨Y, ν, stationary_symbolCoding hP measurable_snd, hzero, ?_⟩
  apply Subtype.ext
  have measurable_multiplyPaths : Measurable StructureSpec.multiplyPaths :=
    measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)
  have hm := congrArg (Measure.map (StructureSpec.multiplyPaths ∘ Prod.swap)) hindep
  rw [Measure.map_map (measurable_multiplyPaths.comp measurable_swap) (hZ.prodMk hY),
    ← Measure.map_map measurable_multiplyPaths measurable_swap, Measure.prod_swap] at hm
  have hcancel : (StructureSpec.multiplyPaths ∘ Prod.swap) ∘
      (fun x : Path (Circle × Circle) => (Z x, fun i => (x i).2)) = fun x i => (x i).1 := by
    funext x i
    change (x i).2 * ((x i).1 / (x i).2) = _
    simp
  rw [hcancel] at hm
  exact hm


private theorem finitePhaseRate_le {s : ℕ → Set Circle} [∀ j, Fintype (s j)]
    (Γ : ProcessLaw (OrbitAlphabet s)) (hΓ : Stationary Γ) (j : ℕ) :
    ENNReal.ofReal (entropyRate (Γ.map (fun x i => (x i).2 j))) ≤
      processEntropy (Γ.map (symbolCoding (fun a => (a.2 j : Circle)))) := by
  let p (a : OrbitAlphabet s) := a.2 j
  let v : s j → Circle := Subtype.val
  have hp : Measurable p := (measurable_pi_apply j).comp measurable_snd
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe (Set.toFinite _).measurableSet
  letI : Nonempty (s j) := ⟨p (Classical.choice Γ.nonempty 0)⟩
  obtain ⟨r, hr, hinv⟩ := hv.exists_measurable_extend (g := id) measurable_id fun _ => inferInstance
  let Q := Γ.map (symbolCoding (v ∘ p))
  have hQ : Stationary Q := stationary_symbolCoding hΓ (hv.measurable.comp hp)
  have he : Q.map (symbolCoding r) = Γ.map (symbolCoding p) := by
    rw [map_probability_comp Γ (measurable_symbolCoding (hv.measurable.comp hp))
      (measurable_symbolCoding hr)]
    congr 1
    funext x i
    exact congrFun hinv (p (x i))
  rw [← show Q.map (symbolCoding r) = Γ.map (fun x i => (x i).2 j) from he,
    ← processEntropyFinite]
  exact processEntropyFactorLe Q hQ (symbolCoding r) (measurable_symbolCoding hr)
    (Eventually.of_forall fun _ => rfl)

open scoped OrbitEntropySpec
open private continuous_orbitRotation from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.OrbitEntropy

private theorem recover_from_orbit
    (hbackground : ArcObservationsSpec.backgroundTestStatement)
    {α : ℝ} (hα : IsArcLength α) {s : ℕ → Set Circle} [∀ j, Fintype (s j)]
    (Γ : ProcessLaw (OrbitAlphabet s)) (ν : ProbabilityMeasure Circle)
    (hF : arcEntropy α ν = arcEntropyRate α (firstProcessMarginal Γ))
    (hY : Tendsto (fun j => processEntropy (Γ.map (symbolCoding (fun a => (a.2 j : Circle)))))
      atTop (𝓝 0))
    (K : Path (OrbitAlphabet s) → Path (ProbabilityMeasure Circle))
    (hK : Measurable K) (hmem : ∀ x i, K x i ∈ range (fun v : Circle => rotateLaw v ν))
    (hstat : Stationary (Γ.map (fun x i => (x i, K x i))))
    (hR : ∀ i, ErrorVanishesInProbability Γ atTop
      (fun j x => arcDistance α (rotateLaw (↑((x i).2 j) : Circle) ν) (K x i)))
    (hC : ∀ i, ErrorVanishesInProbability Γ atTop
      (fun j x => arcDistance α (orbitConditionalLaw Γ j i x) (K x i))) :
    StructureSpec.HasNoiseRepresentation (firstProcessMarginal Γ) := by
  let A := OrbitAlphabet s
  let T := OrbitEntropySpec.RotationOrbit ν
  let x₀ (x : Path A) := (x 0).1
  let y₀ (j : ℕ) (x : Path A) : Circle := (x 0).2 j
  let k₀ (x : Path A) := K x 0
  have hx₀ : Measurable x₀ := measurable_fst.comp (measurable_pi_apply _)
  have hy₀ (j : ℕ) : Measurable (y₀ j) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply _)))
  have hk₀ : @Measurable (Path A) (ProbabilityMeasure Circle) _ (borel _) k₀ :=
    ((measurable_pi_apply 0).comp hK).mono le_rfl borel_le_circleLaw
  have hfin (j : ℕ) : (range (y₀ j)).Finite :=
    (Set.toFinite (s j)).subset (by rintro _ ⟨x, rfl⟩; exact ((x 0).2 j).property)
  have hwC : OrbitConditionalSpec.WeakTendstoInProbability (Γ : Measure (Path A))
      (fun j => OrbitConditionalSpec.conditionalLaw (Γ : Measure (Path A)) x₀ (y₀ j)) k₀ := by
    apply (weakInMeasure_of_arcDistance Γ hα (hC 0)).congr_left
    intro j
    have hb : Measurable (fun x : Path A => (x 0).2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply 0))
    exact (conditionalLaw_eq_label Γ hx₀ hb measurable_subtype_coe Subtype.val_injective).fun_comp _
  have hcond := orbitConditional (Γ : Measure (Path A)) x₀ y₀ ν k₀ hx₀ hy₀ hfin hk₀
    (Eventually.of_forall fun x => hmem x 0) (weakInMeasure_of_arcDistance Γ hα (hR 0)) hwC
  let Δ := Γ.map (fun x i => (x i, K x i))
  have hΔ : Measurable (fun x : Path A => fun i => (x i, K x i)) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).prodMk ((measurable_pi_apply i).comp hK)
  have hcompact : IsCompact (range (fun v : Circle => rotateLaw v ν)) :=
    isCompact_range (continuous_rotateLaw ν)
  letI : CompactSpace (OrbitEntropySpec.RotationOrbit ν) := isCompact_iff_compactSpace.mp hcompact
  obtain ⟨r, hr, hrinv⟩ : ∃ r : ProbabilityMeasure Circle → T,
      Measurable r ∧ ∀ k : T, r k.val = k := by
    letI : MeasurableSpace (ProbabilityMeasure Circle) := borel _
    letI : BorelSpace (ProbabilityMeasure Circle) := ⟨rfl⟩
    have hv : Topology.IsClosedEmbedding (fun k : T => k.val) :=
      Topology.IsClosedEmbedding.subtypeVal hcompact.isClosed
    obtain ⟨r, hr, hi⟩ := hv.measurableEmbedding.exists_measurable_extend (g := id) measurable_id
      (fun _ => ⟨OrbitEntropySpec.orbitRotation ν 1⟩)
    exact ⟨r, hr.mono borel_le_circleLaw le_rfl, congrFun hi⟩
  have hrK (x : Path A) (i : ℤ) : r (K x i) = ⟨K x i, hmem x i⟩ :=
    hrinv ⟨K x i, hmem x i⟩
  let Q := Δ.map (symbolCoding (fun a : A × ProbabilityMeasure Circle =>
    (r a.2, fun j => (a.1.2 j : Circle))))
  have hq : Measurable (fun a : A × ProbabilityMeasure Circle =>
      (r a.2, fun j => (a.1.2 j : Circle))) :=
    (hr.comp measurable_snd).prodMk (measurable_pi_iff.mpr fun j =>
      measurable_subtype_coe.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
  have hQ : Stationary Q := stationary_symbolCoding hstat hq
  have hQ' : Q = Γ.map (fun x i => (r (K x i), fun j => ((x i).2 j : Circle))) :=
    map_probability_comp Γ hΔ (measurable_symbolCoding hq)
  have hQm : Measurable (fun x : Path A => fun i => (r (K x i), fun j => ((x i).2 j : Circle))) :=
    (measurable_symbolCoding hq).comp hΔ
  have hQY : Tendsto (fun j : ℕ =>
      processEntropy (Q.map (symbolCoding (fun a => a.2 j)))) atTop (𝓝 0) := by
    convert hY using 1
    funext j
    rw [hQ', map_probability_comp Γ hQm
      (measurable_symbolCoding (Q := fun a : T × (ℕ → Circle) => a.2 j)
        ((measurable_pi_apply j).comp measurable_snd))]
    rfl
  letI : MetricSpace (OrbitEntropySpec.RotationOrbit ν) :=
    TopologicalSpace.metrizableSpaceMetric (OrbitEntropySpec.RotationOrbit ν)
  have hQR₀ : TendstoInMeasure (Γ : Measure (Path A))
      (fun j x => OrbitEntropySpec.orbitRotation ν (y₀ j x)) atTop (fun x => r (k₀ x)) := by
    apply inMeasure_of_arcDistance Γ hα continuous_subtype_val Subtype.val_injective
    have hv (x : Path A) : (r (k₀ x)).val = K x 0 :=
      congrArg Subtype.val (hrK x 0)
    simpa only [hv, OrbitEntropySpec.orbitRotation, y₀] using hR 0
  have hQR : TendstoInMeasure (Q : Measure (Path (T × (ℕ → Circle))))
      (fun j x => OrbitEntropySpec.orbitRotation ν ((x 0).2 j)) atTop (fun x => (x 0).1) := by
    rw [tendstoInMeasure_iff_measureReal_dist] at hQR₀ ⊢
    intro ε hε
    refine (hQR₀ ε hε).congr fun j => ?_
    have heval : Measurable (fun x : Path (T × (ℕ → Circle)) => x (0 : ℤ)) :=
      measurable_pi_apply 0
    have hfirst : Measurable (fun x : Path (T × (ℕ → Circle)) => (x 0).1) :=
      measurable_fst.comp heval
    have hsecond : Measurable (fun x : Path (T × (ℕ → Circle)) => (x 0).2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp heval)
    have hset : MeasurableSet {x : Path (T × (ℕ → Circle)) |
        ε ≤ dist (OrbitEntropySpec.orbitRotation ν ((x 0).2 j)) (x 0).1} :=
      measurableSet_le measurable_const
        (((continuous_orbitRotation ν).measurable.comp hsecond).dist hfirst)
    rw [hQ', ProbabilityMeasure.toMeasure_map, measureReal_def, measureReal_def,
      Measure.map_apply hQm hset]
    rfl
  have hzero := rotationOrbitEntropyZero ν Q hQ hQY hQR
  let phase : T → Circle := OrbitSectionSpec.orbitSection ν
  have hphase : Measurable phase := measurable_orbitSection ν
  let P := Δ.map (symbolCoding (fun a : A × ProbabilityMeasure Circle => (a.1.1, phase (r a.2))))
  have hp : Measurable (fun a : A × ProbabilityMeasure Circle => (a.1.1, phase (r a.2))) :=
    (measurable_fst.comp measurable_fst).prodMk (hphase.comp (hr.comp measurable_snd))
  have hP : Stationary P := stationary_symbolCoding hstat hp
  have hP' : P = Γ.map (fun x i => ((x i).1, phase (r (K x i)))) :=
    map_probability_comp Γ hΔ (measurable_symbolCoding hp)
  have hPm : Measurable (fun x : Path A => fun i => ((x i).1, phase (r (K x i)))) :=
    (measurable_symbolCoding hp).comp hΔ
  have hPX : firstProcessMarginal P = firstProcessMarginal Γ := by
    rw [show firstProcessMarginal P = P.map (symbolCoding Prod.fst) from rfl, hP',
      map_probability_comp Γ hPm (measurable_symbolCoding measurable_fst)]
    rfl
  have hPY : secondProcessMarginal P = (firstProcessMarginal Q).map (symbolCoding phase) := by
    rw [show secondProcessMarginal P = P.map (symbolCoding Prod.snd) from rfl, hP',
      map_probability_comp Γ hPm (measurable_symbolCoding measurable_snd)]
    rw [show firstProcessMarginal Q = Q.map (symbolCoding Prod.fst) from rfl, hQ',
      map_probability_comp Γ hQm (measurable_symbolCoding measurable_fst),
      map_probability_comp Γ ((measurable_symbolCoding measurable_fst).comp hQm)
        (measurable_symbolCoding hphase)]
    rfl
  have hPzero : processEntropy (secondProcessMarginal P) = 0 := by
    rw [hPY]
    apply le_antisymm _ (by exact zero_le)
    rw [← hzero]
    exact processEntropyFactorLe _ (stationary_symbolCoding hQ measurable_fst) _
      (measurable_symbolCoding hphase) (Eventually.of_forall fun _ => rfl)
  have hPν : marginal 0 (P.map (symbolCoding (fun z => z.1 / z.2))) = ν := by
    have hd : Measurable (symbolCoding (fun z : Circle × Circle => z.1 / z.2)) :=
      measurable_symbolCoding (measurable_fst.div measurable_snd)
    rw [hP', map_probability_comp Γ hPm hd]
    unfold marginal ProcessSpec.marginal
    rw [map_probability_comp Γ (hd.comp hPm) (measurable_pi_apply (0 : ℤ))]
    change Γ.map (fun x => x₀ x / phase (r (K x 0))) = ν
    simpa only [hrK] using residualLaw_of_conditional Γ ν hx₀ hk₀ (fun x => hmem x 0) hcond
  have hrep := representation_of_background hbackground hα P hP hPzero (by rw [hPX, hPν, hF])
  rwa [hPX] at hrep

theorem stationaryBlockCriterion_conditional
    (hstructure : StructureGapSpec.structureGapLimitStatement)
    (hconverge : OrbitConvergenceSpec.orbitConvergenceStatement)
    (hbackground : ArcObservationsSpec.backgroundTestStatement) :
    stationaryBlockCriterionStatement := by
  intro α coefficient hα hc X hX
  constructor
  · rintro ⟨Y, ν, hrep⟩
    exact (hstructure α coefficient hα hc hrep).liminf_eq
  · intro hgap
    obtain ⟨m, c, ν, _, _, _, _, hphase, hrate, hweak, hF⟩ :=
      offsetJoiningOfGap α coefficient hα hc X hX hgap
    obtain ⟨s, hs, Γ, hΓ, hXΓ, hphaseΓ, hresΓ⟩ := finite_offset_joining X hX m c
    letI := hs
    have hphase' : Tendsto (fun j => processEntropy (Γ.map (symbolCoding (fun a => (a.2 j : Circle)))))
        atTop (𝓝 0) := by simpa only [hphaseΓ] using hphase
    have hrate' : Tendsto (fun j => entropyRate (Γ.map (fun x i => (x i).2 j))) atTop (𝓝 0) := by
      have hb : Tendsto (fun j => ENNReal.ofReal (entropyRate (Γ.map (fun x i => (x i).2 j))))
          atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hphase'
            (fun _ => zero_le) (finitePhaseRate_le Γ hΓ)
      simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_ofReal (entropyRate_nonneg _)]
        using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb
    have hweak' : WeakConverges atTop (orbitResidualLaw Γ) ν := by
      exact (funext hresΓ).symm ▸ hweak
    have harc : Tendsto (fun j => arcEntropy α (orbitResidualLaw Γ j)) atTop
        (𝓝 (arcEntropyRate α (firstProcessMarginal Γ))) := by
      simpa only [hresΓ, hXΓ] using hrate
    obtain ⟨_, K, hK, hmem, hstat, hR, hC⟩ := hconverge α hα Γ hΓ ν hrate' hweak' harc
    rw [← hXΓ]
    exact recover_from_orbit hbackground hα Γ ν (by rwa [hXΓ]) hphase' K hK hmem hstat hR hC

end

end ShiftLimits

theorem _root_.«ShiftLimits».«stationaryBlockCriterion» : _root_.«ShiftLimits».«StationaryBlocksSpec».«stationaryBlockCriterionStatement» :=
  @_root_.«ShiftLimits».«stationaryBlockCriterion_conditional» (@_root_.«ShiftLimits».«structureGapLimit») (@_root_.«ShiftLimits».«orbitConvergence») (@_root_.«ShiftLimits».«ArcObservations».«backgroundTest»)
theorem _root_.«ShiftLimits».«stationaryBlockGapLimit» : _root_.«ShiftLimits».«StationaryBlocksSpec».«stationaryBlockGapLimitStatement» :=
  @_root_.«ShiftLimits».«stationaryBlockGapLimit_conditional»
