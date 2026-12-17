import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LawOrbit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SupportModule
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbitClosure
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Composition.MapComap

open Filter MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace ArithmeticShiftLaws.LawOrbit

open LawOrbitSpec PartialDilationsSpec

noncomputable section

/-- Rational mass thresholds on finite unions of basic opens generate the weak topology. -/
private theorem probabilityMeasure_topology {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] :
    SecondCountableTopology (ProbabilityMeasure X) ∧ OpensMeasurableSpace (ProbabilityMeasure X) := by
  classical
  let U := countableBasis X
  have hU := isBasis_countableBasis X
  haveI : Countable U := (countable_countableBasis X).to_subtype
  let O (t : Finset U) : Set X := ⋃ u ∈ t, (u : Set X)
  have hO (t : Finset U) : IsOpen (O t) :=
    isOpen_iUnion fun u => isOpen_iUnion fun _ => hU.isOpen u.property
  let r (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal
  let V (p : Finset U × ℚ) : Set (ProbabilityMeasure X) := {μ | r p.2 < μ (O p.1)}
  have hopen (p) : IsOpen (V p) := by
    rw [isOpen_iff_mem_nhds]
    intro μ hμ
    have hlt : (r p.2 : ℝ≥0∞) < (μ : Measure X) (O p.1) := by
      change r p.2 < μ (O p.1) at hμ
      rw [← μ.ennreal_coeFn_eq_coeFn_toMeasure]
      exact ENNReal.coe_lt_coe.mpr hμ
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ)) (hO p.1)
    have h := eventually_lt_of_lt_liminf (hlt.trans_le hlim)
    filter_upwards [h] with ν hν
    change r p.2 < ν (O p.1)
    change (r p.2 : ℝ≥0∞) < (ν : Measure X) (O p.1) at hν
    rw [← ν.ennreal_coeFn_eq_coeFn_toMeasure] at hν
    exact ENNReal.coe_lt_coe.mp hν
  have he : (inferInstance : TopologicalSpace (ProbabilityMeasure X)) = generateFrom (Set.range V) := by
    apply le_antisymm
    · exact le_generateFrom_iff_subset_isOpen.mpr (by rintro _ ⟨p, rfl⟩; exact hopen p)
    · apply (@continuous_id_iff_le _ (generateFrom (Set.range V)) _).mp
      apply (@continuous_iff_continuousAt _ _ (generateFrom (Set.range V))
        ProbabilityMeasure.instTopologicalSpace id).mpr
      intro μ
      change Filter.Tendsto id (@nhds _ (generateFrom (Set.range V)) μ) (𝓝 μ)
      have hcount : (@nhds _ (generateFrom (Set.range V)) μ).IsCountablyGenerated := by
        letI : TopologicalSpace (ProbabilityMeasure X) := generateFrom (Set.range V)
        letI : SecondCountableTopology (ProbabilityMeasure X) := ⟨⟨_, countable_range V, rfl⟩⟩
        exact inferInstance
      apply tendsto_of_forall_isOpen_le_liminf (μs := id)
      intro G hG
      apply (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) _ (by simp)) (by isBoundedDefault)).2
      intro a ha
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show (a : ℝ) < (μ G : ℝ) from ha)
      have hq : 0 ≤ (q : ℝ) := a.coe_nonneg.trans hq₁.le
      have h₁ : a < r q := by exact_mod_cast (show (a : ℝ) < ((r q : ℝ≥0) : ℝ) by simpa [r, Real.coe_toNNReal _ hq] using hq₁)
      have h₂ : r q < μ G := by exact_mod_cast (show ((r q : ℝ≥0) : ℝ) < (μ G : ℝ) by simpa [r, Real.coe_toNNReal _ hq] using hq₂)
      obtain ⟨T, hT, hmass, hsub⟩ := μ.exists_lt_measure_biUnion_of_isOpen
        (fun g hg x hx => by
          obtain ⟨s, hs, hxs, hsg⟩ := hU.exists_subset_of_mem_open hx hg
          exact ⟨s, hs, (hU.isOpen hs).mem_nhds hxs, hsg⟩) hG h₂
      let t : Finset U := T.attach.map ⟨fun s : ↥T => ⟨s.val, hT _ s.property⟩,
        fun _ _ h => Subtype.ext (congrArg (fun u : U => u.val) h)⟩
      have ht : O t = ⋃ s ∈ T, s := by
        ext x
        simp only [O, t, mem_iUnion, Finset.mem_map, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨u, ⟨v, rfl⟩, hx⟩
          exact ⟨v.val, v.property, hx⟩
        · rintro ⟨v, hv, hx⟩
          exact ⟨⟨v, hT _ hv⟩, ⟨⟨v, hv⟩, rfl⟩, hx⟩
      have hmem : μ ∈ V (t, q) := by simpa [V, ht] using hmass
      have hev : ∀ᶠ ν in @nhds _ (generateFrom (Set.range V)) μ, ν ∈ V (t, q) :=
        @IsOpen.mem_nhds _ (generateFrom (Set.range V)) _ _ (GenerateOpen.basic _ (mem_range_self (t, q))) hmem
      filter_upwards [hev] with ν hν
      change r q < ν (O t) at hν
      exact h₁.trans_le (hν.le.trans (ProbabilityMeasure.apply_mono _ (ht ▸ hsub)))
  letI : SecondCountableTopology (ProbabilityMeasure X) := ⟨⟨_, countable_range V, he⟩⟩
  refine ⟨inferInstance, ⟨?_⟩⟩
  rw [borel_eq_generateFrom_of_subbasis he]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨p, rfl⟩
  have hm : Measurable (fun μ : ProbabilityMeasure X => (μ : Measure X) (O p.1)) :=
    (Measure.measurable_coe (hO p.1).measurableSet).comp measurable_subtype_coe
  convert measurableSet_lt (measurable_const (a := (r p.2 : ℝ≥0∞))) hm using 1
  ext μ
  change r p.2 < μ (O p.1) ↔ (r p.2 : ℝ≥0∞) < (μ : Measure X) (O p.1)
  rw [← μ.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_lt_coe]

private theorem baseProbability : IsProbabilityMeasure baseMeasure := by
  constructor
  change (ambientMeasure.restrict (univ ×ˢ Ioo (0 : ℝ) 1)) univ = 1
  rw [Measure.restrict_apply_univ, ambientMeasure, Measure.prod_prod, measure_univ,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]

private theorem domainMeasure_le (c d : ℕ) [NeZero d] :
    ambientMeasure.restrict (domain c d 1) ≤ baseMeasure :=
  Measure.restrict_mono (s := domain c d 1) (s' := univ ×ˢ Ioo (0 : ℝ) 1)
    (fun _ hx => ⟨mem_univ _, hx.2.1, hx.2.2.1⟩) le_rfl

private theorem rangeMeasure_le (c d : ℕ) [NeZero c] :
    ambientMeasure.restrict (PartialDilationsSpec.range c d 1) ≤ baseMeasure :=
  Measure.restrict_mono (s := PartialDilationsSpec.range c d 1) (s' := univ ×ˢ Ioo (0 : ℝ) 1)
    (fun _ hx => ⟨mem_univ _, hx.2.1, hx.2.2.1⟩) le_rfl

private theorem eventually_dilation {P : Space → Prop} (h : ∀ᵐ x ∂baseMeasure, P x)
    (c d : ℕ) [NeZero c] [NeZero d] :
    ∀ᵐ x ∂(ambientMeasure.restrict (domain c d 1)), P (dilation c d x) := by
  have hm := (PartialDilations.finiteDilation c d 1 one_pos).2.2
  have he := (ae_mono (rangeMeasure_le c d)) h
  rw [← hm.map_eq] at he
  exact ae_of_ae_map hm.measurable.aemeasurable he

open private translate_units_mul from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbitClosure

section Selection

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  [Nontrivial T] [MeasurableSpace T] [BorelSpace T]
  (D : Subalgebra ℂ (T →L[ℂ] T))

private def orbit (ν : ProbabilityMeasure T) : Set (ProbabilityMeasure T) :=
  Set.range (fun g : Dˣ => LawOrbitSpec.translate D ν (g : D))

omit [FiniteDimensional ℂ T] [Nontrivial T] in
private theorem orbit_translate (ν : ProbabilityMeasure T) (g : Dˣ) :
    orbit D (LawOrbitSpec.translate D ν (g : D)) = orbit D ν := by
  ext μ
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h * g, (translate_units_mul D ν g h).symm⟩
  · rintro ⟨h, rfl⟩
    refine ⟨h * g⁻¹, ?_⟩
    change LawOrbitSpec.translate D (LawOrbitSpec.translate D ν (g : D)) (↑(h * g⁻¹) : D) = _
    rw [translate_units_mul, inv_mul_cancel_right]

private theorem translate_continuous (g : Dˣ) :
    Continuous (fun ν : ProbabilityMeasure T => LawOrbitSpec.translate D ν (g : D)) :=
  ProbabilityMeasure.continuous_map (g : D).val.continuous

private theorem exists_common_orbit (hc : Commutes D) (q : Space → ProbabilityMeasure T)
    (hq : Measurable q) (hgen : ∀ᵐ x ∂baseMeasure, Generates D (q x))
    (hmove : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      ∀ᵐ x ∂(ambientMeasure.restrict (domain c d 1)),
        q (dilation c d x) ∈ orbit D (q x)) :
    ∃ ν : ProbabilityMeasure T, Generates D ν ∧ ∀ᵐ x ∂baseMeasure, q x ∈ orbit D ν := by
  classical
  letI := baseProbability
  haveI : NeBot (ae baseMeasure) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  letI := (probabilityMeasure_topology (X := T)).1
  letI := (probabilityMeasure_topology (X := T)).2
  let U := countableBasis (ProbabilityMeasure T)
  let hit (s : Set (ProbabilityMeasure T)) : Set (ProbabilityMeasure T) :=
    ⋃ g : Dˣ, (fun ν => LawOrbitSpec.translate D ν (g : D)) ⁻¹' s
  have hhit (x : Space) (s) : q x ∈ hit s ↔ (s ∩ orbit D (q x)).Nonempty := by
    simp only [hit, mem_iUnion, mem_preimage, Set.Nonempty, mem_inter_iff, orbit, mem_range]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨_, hg, g, rfl⟩
    · rintro ⟨_, hg, g, rfl⟩
      exact ⟨g, hg⟩
  have hopen (s) (hs : IsOpen s) : IsOpen (hit s) :=
    isOpen_iUnion fun g => hs.preimage (translate_continuous D g)
  have hdecision (s : Set (ProbabilityMeasure T)) (hs : s ∈ U) :
      ∃ a : ℝ, (q ⁻¹' hit s).indicator (fun _ => (1 : ℝ)) =ᵐ[baseMeasure] fun _ => a := by
    let f := (q ⁻¹' hit s).indicator (fun _ => (1 : ℝ))
    have hf : Measurable f := measurable_const.indicator
      (hq ((hopen s ((isBasis_countableBasis _).isOpen hs)).measurableSet))
    apply DilationErgodic.scalarErgodicity 1 one_pos f hf
    · refine ⟨1, fun x _ => ?_⟩
      by_cases hx : x ∈ q ⁻¹' hit s <;> simp [f, hx]
    · intro c d _ _ hcd
      filter_upwards [hmove c d hcd] with x hx
      obtain ⟨g, hg⟩ := hx
      have horb : orbit D (q (dilation c d x)) = orbit D (q x) := by
        rw [← hg, orbit_translate]
      have hiff : x ∈ q ⁻¹' hit s ↔ dilation c d x ∈ q ⁻¹' hit s := by
        change q x ∈ hit s ↔ q (dilation c d x) ∈ hit s
        rw [hhit x, hhit (dilation c d x), horb]
      change f x = f (dilation c d x)
      by_cases h : x ∈ q ⁻¹' hit s
      · simp [f, h, hiff.mp h]
      · simp [f, h, mt hiff.mpr h]
  choose a ha using hdecision
  have htest := (ae_ball_iff (countable_countableBasis _)).mpr ha
  obtain ⟨x₀, hgen₀, htest₀⟩ := (hgen.and htest).exists
  refine ⟨q x₀, hgen₀, ?_⟩
  filter_upwards [hgen, htest] with x hg hx
  let qx : GeneratingLaw D := ⟨q x, hg⟩
  let C : Set (GeneratingLaw D) := Subtype.val ⁻¹' orbit D (q x₀)
  have hC : IsClosed C := LawOrbitClosure.closedOrbit D inferInstance inferInstance hc _ hgen₀
  change qx ∈ C
  rw [← hC.closure_eq]
  apply (IsInducing.subtypeVal.isTopologicalBasis (isBasis_countableBasis _)).mem_closure_iff.mpr
  rintro _ ⟨s, hs, rfl⟩ hxs
  have hxs' : x ∈ q ⁻¹' hit s := by
    change q x ∈ hit s
    exact (hhit x s).mpr ⟨q x, hxs, 1, LawOrbitClosure.translate_one D _⟩
  have h₁ := hx s hs
  have h₀ := htest₀ s hs
  change (q ⁻¹' hit s).indicator (fun _ => (1 : ℝ)) x = a s hs at h₁
  change (q ⁻¹' hit s).indicator (fun _ => (1 : ℝ)) x₀ = a s hs at h₀
  have hx₀ : q x₀ ∈ hit s := by
    by_contra hn
    have hn' : x₀ ∉ q ⁻¹' hit s := hn
    have he := h₁.trans h₀.symm
    simp [hxs', hn'] at he
  obtain ⟨μ, hμ, g, rfl⟩ := (hhit x₀ s).mp hx₀
  exact ⟨⟨_, LawOrbitClosure.generates_translate D hc _ hgen₀ g⟩, hμ, mem_range_self g⟩

end Selection

section Conditional

variable {B E : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]

private theorem image_commutes (S : Submodule B E) : Commutes (imageAlgebra S) := by
  intro a b
  obtain ⟨x, hx⟩ := (actionHom S).rangeRestrict_surjective a
  obtain ⟨y, hy⟩ := (actionHom S).rangeRestrict_surjective b
  rw [← hx, ← hy, ← map_mul, mul_comm x y, map_mul]

private theorem restrict_generates (S : Submodule B E) (ν : ProbabilityMeasure S)
    (hν : SupportModuleSpec.supportModule B (Measure.map Subtype.val (ν : Measure S)) = S) :
    Generates (imageAlgebra S) ν := by
  let W := Submodule.span ℂ
    {y | ∃ a : imageAlgebra S, ∃ x ∈ (ν : Measure S).support, a.val x = y}
  have hstable (a : B) : W ≤ W.comap (actionHom S a).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, x, hx, rfl⟩
    apply Submodule.subset_span
    exact ⟨(actionHom S).rangeRestrict a * b, x, hx, rfl⟩
  let U : Submodule B S :=
    { carrier := W
      zero_mem' := W.zero_mem
      add_mem' := W.add_mem
      smul_mem' := fun a x hx => hstable a hx }
  have hsupp : ∀ᵐ x : S ∂(ν : Measure S), x ∈ (ν : Measure S).support := Measure.support_mem_ae
  have he : ∀ᵐ x : S ∂(ν : Measure S), (x : E) ∈ U.map S.subtype :=
    hsupp.mono fun x hx => ⟨x, Submodule.subset_span ⟨1, x, hx, rfl⟩, rfl⟩
  have hclosed : IsClosed (U.map S.subtype : Set E) :=
    ((U.map S.subtype).restrictScalars ℂ).closed_of_finiteDimensional
  have hae : ∀ᵐ x ∂(Measure.map Subtype.val (ν : Measure S)), x ∈ U.map S.subtype :=
    (ae_map_iff measurable_subtype_coe.aemeasurable hclosed.measurableSet).mpr he
  have hle : S ≤ U.map S.subtype := by
    have hh : SupportModuleSpec.supportModule B (Measure.map Subtype.val (ν : Measure S)) ≤
        U.map S.subtype := Submodule.span_le.mpr (Measure.support_subset_of_isClosed hclosed hae)
    exact Eq.mp (congrArg (fun U₀ : Submodule B E => U₀ ≤ U.map S.subtype) hν) hh
  apply top_unique
  intro x _
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp (hle x.property)
  exact (Subtype.ext hxy : y = x) ▸ hy

private theorem map_translate (S : Submodule B E) (ν : ProbabilityMeasure S) (a : Bˣ) :
    Measure.map Subtype.val (LawOrbitSpec.translate (imageAlgebra S) ν (imageUnit S a : imageAlgebra S) :
      Measure S) =
      UnitCocycleSpec.pushLaw (Measure.map Subtype.val (ν : Measure S)) a := by
  rw [UnitCocycleSpec.pushLaw, Measure.map_map (UnitCocycle.measurableAction a)
    measurable_subtype_coe]
  change Measure.map Subtype.val (Measure.map _ (ν : Measure S)) = _
  rw [Measure.map_map measurable_subtype_coe
    (imageUnit S a : imageAlgebra S).val.continuous.measurable]
  rfl

private theorem orbit_intrinsic (S : Submodule B E)
    (ν ν' : ProbabilityMeasure S) (ρ : Kernel Space E) {K : Subgroup (imageAlgebra S)ˣ}
    (hK : ∀ h g : (imageAlgebra S)ˣ, g ∈ K ↔
      LawOrbitSpec.translate (imageAlgebra S) (LawOrbitSpec.translate (imageAlgebra S) ν (h : imageAlgebra S))
        (g : imageAlgebra S) =
      LawOrbitSpec.translate (imageAlgebra S) ν (h : imageAlgebra S))
    (hν : ∀ᵐ x ∂baseMeasure, ∃ g : (imageAlgebra S)ˣ,
      ρ x = Measure.map Subtype.val (LawOrbitSpec.translate (imageAlgebra S) ν (g : imageAlgebra S) : Measure S))
    (hν' : ∀ᵐ x ∂baseMeasure, ∃ g : (imageAlgebra S)ˣ,
      ρ x = Measure.map Subtype.val (LawOrbitSpec.translate (imageAlgebra S) ν' (g : imageAlgebra S) : Measure S)) :
    orbit (imageAlgebra S) ν' = orbit (imageAlgebra S) ν ∧
      ∀ g : (imageAlgebra S)ˣ, g ∈ K ↔ LawOrbitSpec.translate (imageAlgebra S) ν' (g : imageAlgebra S) = ν' := by
  letI := baseProbability
  haveI : NeBot (ae baseMeasure) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨x, ⟨g, hg⟩, ⟨g', hg'⟩⟩ := (hν.and hν').exists
  let D := imageAlgebra S
  have hinj := (MeasurableEmbedding.subtype_coe (S.restrictScalars ℂ).closed_of_finiteDimensional.measurableSet).map_injective
  have hh : LawOrbitSpec.translate D ν (g : D) = LawOrbitSpec.translate D ν' (g' : D) :=
    Subtype.ext (hinj (hg.symm.trans hg'))
  have hrep : ν' = LawOrbitSpec.translate D ν (↑(g'⁻¹ * g) : D) := by
    have he := congrArg (fun μ => LawOrbitSpec.translate D μ (↑g'⁻¹ : D)) hh
    rwa [translate_units_mul, translate_units_mul, inv_mul_cancel,
      Units.val_one, LawOrbitClosure.translate_one, eq_comm] at he
  rw [hrep, orbit_translate]
  exact ⟨rfl, hK _⟩

open private supportModule_le_iff from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SupportModule

/-- The rescaling equation places the conditional laws in one unit orbit almost everywhere. -/
theorem fixedLaw : fixedLawStatement := by
  classical
  intro B E _ _ _ _ _ _ _ _ _ _ A ρ _ hρ
  obtain ⟨S, hS⟩ := SupportModule.fixedSupportModule A ρ hρ
  refine ⟨S, hS, ?_, ?_⟩
  · intro hbot
    filter_upwards [hS] with x hx
    exact SupportModule.supportModuleBot (ρ x) (hx.trans hbot)
  intro hS₀
  letI : FiniteDimensional ℂ S := (inferInstance : FiniteDimensional ℂ ↥(S.restrictScalars ℂ))
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS₀
  let D := imageAlgebra S
  have hc := image_commutes S
  letI : IsMulCommutative Dˣ := ⟨⟨fun a b => Units.ext (hc (a : D) (b : D))⟩⟩
  let cut (y : E) : S := if h : y ∈ S then ⟨y, h⟩ else 0
  have hSm : MeasurableSet (S : Set E) := (S.restrictScalars ℂ).closed_of_finiteDimensional.measurableSet
  have hm : Measurable cut := measurable_id.dite measurable_const hSm
  haveI : IsMarkovKernel (ρ.map cut) := Kernel.IsMarkovKernel.map ρ hm
  let q (x : Space) : ProbabilityMeasure S := ⟨(ρ.map cut) x, inferInstance⟩
  have hq : Measurable q := (ρ.map cut).measurable.subtype_mk
  have hpush : ∀ᵐ x ∂baseMeasure, Measure.map Subtype.val (q x : Measure S) = ρ x := by
    filter_upwards [hS] with x hx
    change Measure.map Subtype.val ((ρ.map cut) x) = ρ x
    rw [Kernel.map_apply _ hm, Measure.map_map measurable_subtype_coe hm]
    conv_rhs => rw [← Measure.map_id (μ := ρ x)]
    apply Measure.map_congr
    have ha := (supportModule_le_iff (ρ x) S).mp hx.le
    filter_upwards [ha] with y hy using by simp [cut, hy]
  have hgen : ∀ᵐ x ∂baseMeasure, Generates D (q x) := by
    filter_upwards [hS, hpush] with x hx hpx
    exact restrict_generates S (q x) (hpx ▸ hx)
  have htrans (c d : ℕ) [NeZero c] [NeZero d] (hcd : c.Coprime d) :
      ∀ᵐ x ∂(ambientMeasure.restrict (domain c d 1)),
        q (dilation c d x) =
          LawOrbitSpec.translate D (q x) (imageUnit S (UnitCocycleSpec.rescalingMultiplier A c d x.1) : D) := by
    filter_upwards [hρ c d hcd, (ae_mono (domainMeasure_le c d)) hpush,
      eventually_dilation hpush c d] with x hx hpx htx
    apply Subtype.ext
    apply (MeasurableEmbedding.subtype_coe hSm).map_injective
    erw [htx, map_translate, hpx]
    exact hx
  obtain ⟨ν, hν, hcommon⟩ := exists_common_orbit D hc q hq hgen
    (fun c d _ _ hcd => (htrans c d hcd).mono fun x hx => ⟨_, hx.symm⟩)
  obtain ⟨K, hK, hcompact, hintr, e, he⟩ :=
    LawOrbitClosure.compactStabilizerAndOrbitHomeomorph D inferInstance inferInstance hc ν hν
  letI hnormal : K.Normal := Subgroup.normal_of_isMulCommutative K
  refine ⟨ν, K, hnormal, hν, hK, hcompact, e, he, ?_⟩
  obtain ⟨F, hFsub, hFm, hFnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hcommon)
  let U := Fᶜ
  have hUm : MeasurableSet U := hFm.compl
  have hU : ∀ᵐ x ∂baseMeasure, x ∈ U := by
    rw [ae_iff]
    simpa [U] using hFnull
  have hU' (x : U) : q x ∈ orbit D ν := by
    by_contra hn
    exact x.property (hFsub hn)
  letI : MeasurableSpace (Dˣ ⧸ K) := borel _
  letI : BorelSpace (Dˣ ⧸ K) := ⟨rfl⟩
  letI := (probabilityMeasure_topology (X := S)).2
  let b (x : Space) : Dˣ ⧸ K := if hx : x ∈ U then e.symm ⟨q x, hU' ⟨x, hx⟩⟩ else QuotientGroup.mk (1 : Dˣ)
  have hqb : ∀ᵐ x ∂baseMeasure, (e (b x)).val = q x := by
    filter_upwards [hU] with x hx
    simp [b, hx]
  have hb : Measurable b := by
    have hm₁ : Measurable (fun x : U => e.symm ⟨q x, hU' x⟩) :=
      e.symm.continuous.measurable.comp ((hq.comp measurable_subtype_coe).subtype_mk)
    exact hm₁.dite (g := fun _ : ↥Uᶜ => QuotientGroup.mk (1 : Dˣ)) measurable_const hUm
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · filter_upwards [hpush, hqb] with x hx heq
    rw [heq, hx]
  · intro c d _ _ hcd
    filter_upwards [htrans c d hcd, (ae_mono (domainMeasure_le c d)) hqb,
      eventually_dilation hqb c d] with x hx hbx hbt
    let a := imageUnit S (UnitCocycleSpec.rescalingMultiplier A c d x.1)
    apply e.injective
    apply Subtype.ext
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (b x)
    have hcomm : g * a = a * g := Units.ext (hc (g : D) (a : D))
    rw [hbt, ← hg, ← QuotientGroup.mk_mul, he, hx, ← hbx, ← hg, he,
      translate_units_mul, hcomm]
  · intro ν' hν'
    refine orbit_intrinsic S ν ν' ρ hintr ?_ hν'
    filter_upwards [hpush, hqb] with x hx hbx
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (b x)
    rw [← hg, he] at hbx
    exact ⟨g, by rw [hbx, hx]⟩

end Conditional

section Empirical

open CoreSpec RetainedModuleSpec ScaleEquationSpec RotatedScaleSpec
open private embed_scalars e_mul_mem from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RetainedModule

private theorem finiteDimensional_retained
    {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W) :
    FiniteDimensional ℂ (B D G) := by
  let f : W →ₗ[ℂ] B D G := LinearMap.pi (fun j : Retained D G => (D.project j.val).toLinearMap)
  apply f.finiteDimensional_of_surjective
  apply LinearMap.range_eq_top.mpr
  intro a
  exact ⟨embed D G a, RetainedModule.project_embed D G a⟩

private theorem action_scalar
    {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W) (V : ℕ → A)
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) (c : ℂ) (x : M D G V) :
    act (algebraMap ℂ (B D G) c) x = c • x := by
  apply Subtype.ext
  rw [hact]
  have h₁ : embed D G (algebraMap ℂ (B D G) c) = c • e D G := by
    have hone : embed D G (1 : B D G) = ∑ j : Retained D G, D.idempotent j.val := by
      have h : (fun j : Retained D G => algebraMap ℂ (D.factor j.val).Carrier 1) = (1 : B D G) :=
        funext fun j => map_one (algebraMap ℂ (D.factor j.val).Carrier)
      calc
        embed D G (1 : B D G) = embed D G (fun j => algebraMap ℂ (D.factor j.val).Carrier 1) :=
          congrArg (embed D G) h.symm
        _ = _ := by simpa only [one_smul] using embed_scalars D G (fun _ => (1 : ℂ))
    calc
      embed D G (algebraMap ℂ (B D G) c) = ∑ j : Retained D G, c • D.idempotent j.val :=
        embed_scalars D G (fun _ => c)
      _ = c • e D G := by rw [← Finset.smul_sum, e, hone]
  change (x : A) * (embed D G (algebraMap ℂ (B D G) c) : A) = c • (x : A)
  rw [h₁]
  change (x : A) * (c • (e D G : A)) = _
  rw [mul_smul_comm, mul_comm (x : A), e_mul_mem]

/-- Apply the fixed-law theorem to the conditional laws of the rotated one-site limit. -/
theorem oneSiteFixedLaw : oneSiteFixedLawStatement := by
  intro A _ _ _ V hV Q hQ W hW D G hG hGval m r b act hact N L t χ μ hN hχ hμ
  obtain ⟨hmarg, hcond, hH, hOne, hrescale⟩ :=
    ScaleEquation.rescalingEquation V hV Q hQ W hW D G hG hGval b act hact N L t χ μ hN hχ hμ
  refine ⟨hmarg, hcond, hH, hOne, ?_⟩
  let e : Coordinates m r ≃ₗ[ℂ] E D G V r := b.constr ℂ
  let hom : B D G →+* Module.End ℂ (Coordinates m r) :=
    e.symm.conjRingEquiv.toRingHom.comp (RetainedModule.rightAction D G act r)
  letI mod : Module (B D G) (Coordinates m r) := Module.compHom _ hom
  refine ⟨mod, ?_⟩
  have hs (c : ℂ) (y : Coordinates m r) : (algebraMap ℂ (B D G) c) • y = c • y := by
    apply e.injective
    change e (e.symm ((e y).comp (act (algebraMap ℂ (B D G) c)))) = _
    rw [LinearEquiv.apply_symm_apply, map_smul]
    ext x i
    simp [action_scalar D G V act hact]
  letI tower : IsScalarTower ℂ (B D G) (Coordinates m r) := ⟨fun c a y => by
    rw [Algebra.smul_def, mul_smul, hs]⟩
  have hcoord (a : (B D G)ˣ) (y : Coordinates m r) :
      (a : B D G) • y = coordinateAction b act a y := by
    change e.symm ((e y).comp (act (a : B D G))) = _
    funext k
    change (b.constr ℂ).symm ((e y).comp (act (a : B D G))) k = _
    rw [Module.Basis.constr_symm_apply]
    change (b.constr ℂ y) (act (a : B D G) (b k)) = _
    simp [Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply, coordinateAction]
  refine ⟨tower, hcoord, ?_⟩
  intro ρ _ hρ
  letI : FiniteDimensional ℂ (B D G) := finiteDimensional_retained D G
  apply fixedLaw (primePowerLabels D G hH hOne χ) ρ
  intro c d _ _ hcd
  filter_upwards [hrescale ρ hρ c d hcd] with x hx
  rw [hx, UnitCocycleSpec.pushLaw]
  congr 1
  funext y
  exact (hcoord _ y).symm

end Empirical

end

end ArithmeticShiftLaws.LawOrbit
