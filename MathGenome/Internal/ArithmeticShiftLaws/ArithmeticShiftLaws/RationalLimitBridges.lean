import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalLimitBridges
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RotatedScale
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueQuotient
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
import Mathlib.MeasureTheory.Measure.Portmanteau
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.RationalLimitBridges

open ResidueSpecs RetainedModuleSpec ScaleReadingsSpec
open PartialDilationsSpec ExtendedOrbitSpec RotatedScaleSpec ScaleEquationSpec
open RationalProductsSpec RationalNoiseSpec ComplexShiftLimits.EntropySpec

noncomputable section

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

open private action_scalar from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit
open private completed_mono measurable_infiniteProduct conditionalLaw_map
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

/-- The integer part and fractional part give the unique time and fraction. -/
theorem siteBijective : Function.Bijective (fun p : ℤ × Fraction => site p.1 p.2) := by
  let inv (s : ℚ) : ℤ × Fraction :=
    (⌊s⌋, ⟨Int.fract s, Int.fract_nonneg s, Int.fract_lt_one s⟩)
  have left : Function.LeftInverse inv (fun p : ℤ × Fraction => site p.1 p.2) := by
    rintro ⟨j, s⟩
    have hj : ⌊site j s⌋ = j := by
      apply Int.floor_eq_iff.mpr
      change (j : ℚ) ≤ (j : ℚ) + s.val ∧ (j : ℚ) + s.val < (j : ℚ) + 1
      exact ⟨le_add_of_nonneg_right s.property.1, add_lt_add_right s.property.2 _⟩
    refine Prod.ext hj (Subtype.ext ?_)
    change site j s - (⌊site j s⌋ : ℚ) = s.val
    rw [hj]
    simp [site]
  have right : Function.RightInverse inv (fun p : ℤ × Fraction => site p.1 p.2) := by
    intro s
    change (⌊s⌋ : ℚ) + (s - (⌊s⌋ : ℚ)) = s
    ring
  exact ⟨left.injective, right.surjective⟩

/-- The grouped path and the common centre with all rational rotations generate the same field. -/
theorem wholeBackgroundField
    {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ}
    (P : Measure (RationalSample D G m r)) :
    ComplexShiftLimits.EntropySpec.observedField P background Set.univ =
      ComplexShiftLimits.EntropySpec.completedField P
        (MeasurableSpace.comap rationalBackground inferInstance) := by
  let R := Space × (ℚ → Torus D G)
  let B := Space × (Fraction → Torus D G)
  let g (x : RationalSample D G m r) (j : {j : ℤ // j ∈ (Set.univ : Set ℤ)}) : B :=
    background x j
  let addSite : ℤ × Fraction ≃ ℚ := Equiv.ofBijective _ siteBijective
  let expand (x : R) (j : {j : ℤ // j ∈ (Set.univ : Set ℤ)}) : B :=
    ((translateValue j x.1.1, x.1.2), fun s => x.2 (site j s))
  let collapse (y : {j : ℤ // j ∈ (Set.univ : Set ℤ)} → B) : R :=
    ((y ⟨0, Set.mem_univ _⟩).1, fun s =>
      (y ⟨(addSite.symm s).1, Set.mem_univ _⟩).2 (addSite.symm s).2)
  have hexpand : Measurable expand := by
    apply Measurable.of_eval
    intro j
    have h : Measurable (fun x : profiniteIntValue => translateValue j x) :=
      (continuous_id.add continuous_const).measurable
    exact ((h.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      (Measurable.of_eval fun s => (measurable_pi_apply (site j s)).comp measurable_snd)
  have hcollapse : Measurable collapse :=
    (measurable_pi_apply _).fst.prodMk (Measurable.of_eval fun s =>
      (measurable_pi_apply (addSite.symm s).2).comp ((measurable_pi_apply _).snd))
  have hx : g = expand ∘ rationalBackground := rfl
  have hy : (rationalBackground : RationalSample D G m r → R) = collapse ∘ g := by
    funext x
    apply Prod.ext
    · change x.1 = (translateValue 0 x.1.1, x.1.2)
      simp [translateValue, diagonalValue]
    · funext s
      have hs : site (addSite.symm s).1 (addSite.symm s).2 = s :=
        addSite.apply_symm_apply s
      simp [collapse, g, background, rationalBackground, hs]
  unfold ComplexShiftLimits.EntropySpec.observedField
  congr 1
  exact le_antisymm
    (MeasurableSpace.comap_le_comap_of_eq_comp expand hexpand hx)
    (MeasurableSpace.comap_le_comap_of_eq_comp collapse hcollapse hy)

private theorem measurablePrimitiveBase (s : ℚ) : Measurable (localPrimitiveBase s) := by
  have hz : Continuous (primitiveResidue s) :=
    by
      change Continuous (fun z : profiniteIntValue => s.den • z + diagonalValue s.num)
      simp only [nsmul_eq_mul]
      exact (continuous_const.mul continuous_id).add continuous_const
  have hu : Continuous (primitivePosition s) := continuous_const.mul continuous_id
  exact hz.measurable.prodMap hu.measurable

private theorem localBase_ac (s : ℚ) :
    Measure.map (localPrimitiveBase s) (ambientMeasure.restrict (window 1)) ≪
      ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ)) := by
  let a := s.den
  letI : NeZero a := ⟨s.den_pos.ne'⟩
  have ha : 0 < (a : ℝ) := by exact_mod_cast s.den_pos
  have hres : Measurable (primitiveResidue s) := measurablePrimitiveBase s |>.fst.comp
    (measurable_prodMk_right (y := (0 : ℝ)))
  have hpos : Measurable (primitivePosition s) := measurable_const.mul measurable_id
  rw [show window 1 = univ ×ˢ Ioo (0 : ℝ) 1 from by simp [window]]
  change Measure.map (Prod.map (primitiveResidue s) (primitivePosition s))
      ((haarValue.prod volume).restrict (univ ×ˢ Ioo (0 : ℝ) 1)) ≪
    (haarValue.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.map_prod_map _ _ hres hpos]
  have hz : Measure.map (primitiveResidue s) haarValue ≪ haarValue := by
    change Measure.map (fun z : profiniteIntValue => a • z + diagonalValue s.num) _ ≪ _
    simp_rw [nsmul_eq_mul]
    rw [ResidueQuotient.affinePushforward]
    exact Measure.smul_absolutelyContinuous.trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hreal : Measure.map (primitivePosition s) (volume.restrict (Ioo 0 1)) ≪
      volume.restrict (Ioi 0) := by
    have he : (primitivePosition s) ⁻¹' Ioi 0 = Ioi 0 := by
      ext x
      exact mul_pos_iff_of_pos_left ha
    have hle : volume.restrict (Ioo (0 : ℝ) 1) ≤ volume.restrict (Ioi 0) :=
      Measure.restrict_mono_set _ Ioo_subset_Ioi_self
    refine (Measure.absolutelyContinuous_of_le (Measure.map_mono hle hpos)).trans ?_
    conv_lhs => rw [← he, ← Measure.restrict_map hpos measurableSet_Ioi]
    change ((Measure.map (fun x : ℝ => (a : ℝ) * x) volume).restrict (Ioi 0)) ≪
      volume.restrict (Ioi 0)
    rw [Real.map_volume_mul_left ha.ne', Measure.restrict_smul]
    exact Measure.smul_absolutelyContinuous
  exact hz.prod hreal

/-- Each primitive base carries the centre law to a law absolutely continuous on the positive line. -/
theorem aeLocalBase : RationalLimitBridgesSpec.aeLocalBaseStatement := by
  intro A _ _ W D G m r P hP s p h
  apply ae_of_ae_map (μ := P) (f := Prod.fst)
    (p := fun z => p (localPrimitiveBase s z)) measurable_fst.aemeasurable
  rw [hP]
  exact ae_of_ae_map (measurablePrimitiveBase s).aemeasurable ((localBase_ac s) h)



section CoordinateActions

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
  {V : ℕ → A} {m r : ℕ}

private def coordinateHom (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V)) :
    B D G →+* Module.End ℂ (Coordinates m r) :=
  (b.constr ℂ).symm.conjRingEquiv.toRingHom.comp (RetainedModule.rightAction D G act r)

private theorem coordinateHom_units (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V)) (g : (B D G)ˣ) (y : Coordinates m r) :
    coordinateHom b act (g : B D G) y = coordinateAction b act g y := by
  change (b.constr ℂ).symm ((b.constr ℂ y).comp (act (g : B D G))) = _
  funext k
  rw [Module.Basis.constr_symm_apply]
  simp [Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply, coordinateAction]

private theorem coordinateHom_scalar (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (c : ℂ) (y : Coordinates m r) :
    coordinateHom b act (algebraMap ℂ (B D G) c) y = c • y := by
  apply (b.constr ℂ).injective
  change (b.constr ℂ) ((b.constr ℂ).symm ((b.constr ℂ y).comp
    (act (algebraMap ℂ (B D G) c)))) = _
  rw [LinearEquiv.apply_symm_apply, map_smul]
  ext x i
  simp [action_scalar D G V act hact]

private def componentIdempotent (l : Retained D G) : B D G := by
  classical
  exact Pi.single (M := fun j : Retained D G => (D.factor j.val).Carrier) l 1

private theorem scalarUnits_as_sum (T : Torus D G) :
    (scalarUnits D G T : B D G) =
      ∑ l : Retained D G, (T l : ℂ) • componentIdempotent l := by
  classical
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · change algebraMap ℂ _ (T j : ℂ) = (T j : ℂ) • componentIdempotent j j
    simp [componentIdempotent, Algebra.smul_def]
  · intro l _ hlj
    simp [componentIdempotent, Pi.single_eq_of_ne hlj.symm]
  · simp

private theorem continuous_coordinateRotation (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) :
    Continuous (fun p : Torus D G × Coordinates m r =>
      coordinateHom b act (scalarUnits D G p.1 : B D G) p.2) := by
  classical
  have hsum (p : Torus D G × Coordinates m r) :
      coordinateHom b act (scalarUnits D G p.1 : B D G) p.2 =
      ∑ l : Retained D G, (p.1 l : ℂ) •
        coordinateHom b act (componentIdempotent l) p.2 := by
    rw [scalarUnits_as_sum, map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Algebra.smul_def, map_mul, Module.End.mul_apply, coordinateHom_scalar b act hact]
  simp_rw [hsum]
  apply continuous_finsetSum
  intro l _
  have hcoe : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
  exact (hcoe.comp ((continuous_apply l).comp continuous_fst)).smul
    (((coordinateHom b act (componentIdempotent l) :
       Coordinates m r →ₗ[ℂ] Coordinates m r).continuous_of_finiteDimensional).comp continuous_snd)

private theorem rowCoordinateRotationHom (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (i : ℕ) (z : ℤ) :
    CoreSpec.signedExtension 0 (fun n l => xi D G V L i n (b l)) z =
      coordinateHom b act (scalarUnits D G
        (CoreSpec.signedExtension 1 (rotationPhase D G t i) z) : B D G)
        (CoreSpec.signedExtension 0 (rotatedRow b L t i) z) := by
  by_cases hz : 0 < z
  · simp only [CoreSpec.signedExtension, hz, ite_eq_left]
    let X := fun l => xi D G V L i z.toNat (b l)
    let g := rotation D G t i z.toNat
    have hY : rotatedRow b L t i z.toNat = coordinateHom b act (↑g⁻¹ : B D G) X := by
      have hx := RotatedScale.rotatedObservationAction D G V r L t act
        (RetainedModule.rightAction D G act r) hact (fun _ _ _ => rfl) i z.toNat
      have hrecon : b.constr ℂ X = xi D G V L i z.toNat := by
        apply (b.constr ℂ).symm.injective
        rw [LinearEquiv.symm_apply_apply]
        funext k
        exact (Module.Basis.constr_symm_apply _ _ _ k).symm
      change (fun l => rotatedObservation D G V L t i z.toNat (b l)) =
        (b.constr ℂ).symm ((b.constr ℂ X).comp (act (↑g⁻¹ : B D G)))
      rw [hrecon, hx]
      funext k
      exact (Module.Basis.constr_symm_apply _ _ _ k).symm
    change X = coordinateHom b act (g : B D G) (rotatedRow b L t i z.toNat)
    rw [hY, ← Module.End.mul_apply, ← map_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, map_one]
    rfl
  · simp [CoreSpec.signedExtension, hz]

theorem continuousRotationAction (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) :
    Continuous (fun p : Torus D G × Coordinates m r =>
      coordinateAction b act (scalarUnits D G p.1) p.2) := by
  simpa only [coordinateHom_units] using continuous_coordinateRotation (r := r) b act hact

private theorem rowCoordinateRotation (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (i n : ℕ) (s : ℚ) :
    (primitiveRow b L t i n s).2.1 =
      coordinateAction b act (scalarUnits D G (primitiveRow b L t i n s).2.2.2)
        (primitiveRow b L t i n s).2.2.1 := by
  simpa only [primitiveRow, coordinateHom_units] using
    rowCoordinateRotationHom b act hact L t i (primitiveArgument s n)

/-- The original and restored vectors agree on one full-measure event for all rational sites. -/
theorem rotationGraph : RationalLimitBridgesSpec.rotationGraphStatement := by
  intro A _ _ W D G V m r b act hact N L t P hP
  let X := RationalSample D G m r
  refine (ae_all_iff (μ := (P : Measure X))).mpr ?_
  intro s
  have hsite : Continuous (fun x : X => x.2 s) := (continuous_apply s).comp continuous_snd
  have hvec : Continuous (fun x : X => vector x s) := continuous_fst.comp
    (continuous_snd.comp hsite)
  have hrot : Continuous (fun x : X => rotated x s) := continuous_fst.comp
    (continuous_snd.comp (continuous_snd.comp hsite))
  have htorus : Continuous (fun x : X => (x.2 s).2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hsite))
  let E := Coordinates m r
  let restore (p : Torus D G × E) : E :=
    coordinateAction b act (scalarUnits D G p.1) p.2
  let mark (x : X) : Torus D G × E := ((x.2 s).2.2.2, rotated x s)
  have haction : Continuous restore := continuousRotationAction (r := r) b act hact
  have hpair : Continuous mark := htorus.prodMk hrot
  have hrestored : Continuous (restore ∘ mark) := haction.comp hpair
  let compare (x : X) : E × E := (vector x s, (restore ∘ mark) x)
  have hcompare : Continuous compare := hvec.prodMk hrestored
  -- The diagonal is closed in the product of the two finite-dimensional coordinate spaces.
  let graph : Set (E × E) := {p | p.1 = p.2}
  have hgraph : IsClosed graph := isClosed_eq continuous_fst continuous_snd
  have hrow (i : ℕ) :
      ((rationalEmpirical b N L t 1 i).map compare : Measure (E × E)) graph = 1 := by
    let draw (n : ℕ) : X :=
      (((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N i : ℕ)), primitiveRow b L t i n)
    let U := CoreSpec.uniformPrefix (enlargedCutoffNat (N i) 1) (enlargedCutoffNat (N i) 1).pos
    change (((U.map draw).map compare : ProbabilityMeasure (E × E)) :
      Measure (E × E)) graph = 1
    have hpre : draw ⁻¹' (compare ⁻¹' graph) = univ := by
      ext n
      simp only [mem_preimage, mem_univ, iff_true]
      exact rowCoordinateRotation b act hact L t i n s
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hcompare.measurable hgraph.measurableSet,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_of_countable draw) (hcompare.measurable hgraph.measurableSet),
      hpre, measure_univ]
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hcompare) hgraph
  have hone : Tendsto (fun i =>
      ((rationalEmpirical b N L t 1 i).map compare : Measure (E × E)) graph) atTop
      (𝓝 (1 : ℝ≥0∞)) := by
    simp only [hrow]
    exact tendsto_const_nhds
  rw [hone.limsup_eq] at hlim
  have hPgraph : (P.map compare : Measure (E × E)) graph = 1 :=
    le_antisymm prob_le_one hlim
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hcompare.measurable hgraph.measurableSet] at hPgraph
  exact (mem_ae_iff_prob_eq_one (hcompare.measurable hgraph.measurableSet)).mpr hPgraph

end CoordinateActions

/-- The restricted path law and the integrated kernel agree on the generating cylinders. -/
private theorem conditionalPi
    {Ω I : Type*} [mΩ : MeasurableSpace Ω] {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    (P : @ProbabilityMeasure Ω mΩ) (G : MeasurableSpace Ω)
    (hG : G ≤ (inferInstance : MeasurableSpace (@NullMeasurableSpace Ω mΩ (@ProbabilityMeasure.toMeasure Ω mΩ P))))
    (Y : Ω → (i : I) → E i) (hY : Measurable[mΩ] Y)
    (k : (i : I) → Ω → ProbabilityMeasure (E i))
    (hk : ∀ i, Measurable[G] (k i))
    (test : ∀ J : Finset I, @IsConditionalLaw Ω _ mΩ _ (@ProbabilityMeasure.toMeasure Ω mΩ P) G
      (fun x (i : J) => Y x i)
      (fun x => ⟨Measure.pi (fun i : J => (k i x : Measure (E i))), inferInstance⟩)) :
    @IsConditionalLaw Ω _ mΩ _ (@ProbabilityMeasure.toMeasure Ω mΩ P) G Y
      (fun x => ⟨Measure.infinitePi (fun i => (k i x : Measure (E i))), inferInstance⟩) := by
  let K (x : Ω) : ProbabilityMeasure ((i : I) → E i) :=
    ⟨Measure.infinitePi (fun i => (k i x : Measure (E i))), inferInstance⟩
  have hK : Measurable[G] K := measurable_infiniteProduct hk
  refine ⟨hK, ?_⟩
  intro s hs t ht
  let μ := @ProbabilityMeasure.toMeasure Ω mΩ P
  let mC := @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ
  letI : MeasurableSpace Ω := mC
  let Q : Measure Ω := μ.completion.restrict t
  have hY' : Measurable Y :=
    fun _ hs => (hY hs).nullMeasurableSet (μ := (@ProbabilityMeasure.toMeasure Ω mΩ P))
  have hK' : Measurable K := hK.mono hG le_rfl
  let g (x : Ω) : Measure ((i : I) → E i) := K x
  have hg : Measurable g := measurable_subtype_coe.comp hK'
  have hrest {u : Set Ω} (hu : MeasurableSet u) :
      Q u = μ.completion (t ∩ u) :=
    (Measure.restrict_apply (μ := μ.completion) (s := t) hu).trans
      (congrArg (fun s => μ.completion s) (inter_comm u t))
  letI : IsFiniteMeasure Q := by
    constructor
    exact (Measure.restrict_le_self (μ := μ.completion) (s := t) univ).trans_lt
      ((μ.completion_apply univ).trans_lt (measure_lt_top (@ProbabilityMeasure.toMeasure Ω mΩ P) univ))
  letI : IsFiniteMeasure (Q.map Y) := inferInstance
  have hEq : Q.map Y = Q.bind g := by
    apply ext_of_generate_finite (measurableCylinders E)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · intro u hu
      obtain ⟨J, v, hv, rfl⟩ := (mem_measurableCylinders u).mp hu
      rw [Measure.map_apply hY' hv.cylinder, hrest (hY' hv.cylinder),
        Measure.bind_apply hv.cylinder hg.aemeasurable]
      exact ((test J).2 v hv t ht).symm.trans (by
        apply lintegral_congr
        intro x
        exact (Measure.infinitePi_cylinder (fun i => (k i x : Measure (E i))) hv).symm)
    · rw [Measure.map_apply hY' MeasurableSet.univ, Measure.bind_apply MeasurableSet.univ
        hg.aemeasurable]
      simp [g, K]
  have h := congrArg (fun M : Measure ((i : I) → E i) => M s) hEq
  rw [Measure.map_apply hY' hs, hrest (hY' hs), Measure.bind_apply hs hg.aemeasurable] at h
  exact h.symm

private theorem conditionalWithBackground
    {Ω B Y : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace Y]
    (P : @ProbabilityMeasure Ω mΩ) {G : MeasurableSpace Ω}
    (hG : G ≤ (inferInstance : MeasurableSpace (@NullMeasurableSpace Ω mΩ (@ProbabilityMeasure.toMeasure Ω mΩ P))))
    (b : Ω → B) (hb : Measurable[G] b)
    (y : Ω → Y) (hy : Measurable[mΩ] y) (k : Ω → ProbabilityMeasure Y)
    (h : @IsConditionalLaw Ω _ mΩ _ (@ProbabilityMeasure.toMeasure Ω mΩ P) G y k) :
    @IsConditionalLaw Ω _ mΩ _ (@ProbabilityMeasure.toMeasure Ω mΩ P) G (fun x => (b x, y x))
      (fun x => (k x).map (Prod.mk (b x))) := by
  let κ : @Kernel Ω Y G _ := ⟨fun x => k x, measurable_subtype_coe.comp h.1⟩
  letI hκ : @IsMarkovKernel Ω Y G _ κ := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (k x : Measure Y))⟩
  let L := (@Kernel.deterministic Ω B G _ b hb).prod κ
  have hL (x : Ω) : L x = ((k x).map (Prod.mk (b x)) : Measure (B × Y)) := by
    rw [Kernel.prod_apply, Kernel.deterministic_apply]
    exact Measure.dirac_prod _
  have hm : Measurable[G] (fun x => (k x).map (Prod.mk (b x))) := by
    apply Measurable.subtype_mk
    change Measurable[G] (fun x => ((k x).map (Prod.mk (b x))).toMeasure)
    convert L.measurable using 1
    exact (funext hL).symm
  refine ⟨hm, ?_⟩
  intro S hS t ht
  let μ := @ProbabilityMeasure.toMeasure Ω mΩ P
  let mC := @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ
  letI : MeasurableSpace Ω := mC
  let Q : Measure Ω := μ.completion.restrict t
  let f (x : Ω) := (b x, y x)
  have hf : Measurable f :=
    (hb.mono hG le_rfl).prodMk (fun _ hs => (hy hs).nullMeasurableSet (μ := (@ProbabilityMeasure.toMeasure Ω mΩ P)))
  have hLm : Measurable (fun x => L x) := L.measurable.mono hG le_rfl
  letI : IsFiniteMeasure Q := by
    constructor
    exact (Measure.restrict_le_self (μ := μ.completion) (s := t) univ).trans_lt
      ((μ.completion_apply univ).trans_lt (measure_lt_top (@ProbabilityMeasure.toMeasure Ω mΩ P) univ))
  letI : IsFiniteMeasure (Q.map f) := inferInstance
  have hmeasure : Q.map f = Q.bind (fun x => L x) := by
    apply Measure.ext_prod
    intro U V hU hV
    rw [Measure.map_apply hf (hU.prod hV), Measure.bind_apply (hU.prod hV) hLm.aemeasurable]
    have hrest : Q (f ⁻¹' (U ×ˢ V)) = μ.completion ((t ∩ b ⁻¹' U) ∩ y ⁻¹' V) := by
      refine (Measure.restrict_apply (μ := μ.completion) (s := t) (hf (hU.prod hV))).trans ?_
      apply congrArg (fun T => μ.completion T)
      ext x
      change ((b x ∈ U ∧ y x ∈ V) ∧ x ∈ t) ↔ ((x ∈ t ∧ b x ∈ U) ∧ y x ∈ V)
      tauto
    rw [hrest]
    have he (x : Ω) : L x (U ×ˢ V) = (b ⁻¹' U).indicator (fun x => (k x : Measure Y) V) x := by
      dsimp only [L]
      rw [Kernel.prod_apply_prod, Kernel.deterministic_apply' hb x hU]
      by_cases hx : b x ∈ U
      · simp [hx, κ]
        rfl
      · simp [hx]
    simp_rw [he]
    have hb' : MeasurableSet (b ⁻¹' U) := hG _ (hb hU)
    rw [lintegral_indicator hb']
    have hQ : Q.restrict (b ⁻¹' U) = μ.completion.restrict (t ∩ b ⁻¹' U) :=
      (Measure.restrict_restrict (μ := μ.completion) (t := t) hb').trans
        (congrArg μ.completion.restrict (inter_comm _ _))
    rw [hQ]
    exact (h.2 V hV (t ∩ b ⁻¹' U) (ht.inter (hb hU))).symm
  have heq := congrArg (fun M : Measure (B × Y) => M S) hmeasure
  rw [Measure.map_apply hf hS, Measure.bind_apply hS hLm.aemeasurable] at heq
  have hrest : Q (f ⁻¹' S) = μ.completion (t ∩ f ⁻¹' S) :=
    (Measure.restrict_apply (μ := μ.completion) (s := t) (hf hS)).trans
      (congrArg (fun T => μ.completion T) (inter_comm _ _))
  rw [hrest] at heq
  change (∫⁻ x, (((k x).map (Prod.mk (b x)) : ProbabilityMeasure (B × Y)) :
    Measure (B × Y)) S ∂Q) = μ.completion (t ∩ f ⁻¹' S)
  simpa only [hL] using heq.symm

private theorem rationalBackgroundMeasurable
    {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ} :
    Measurable (rationalBackground : RationalSample D G m r → _) :=
  measurable_fst.prodMk (Measurable.of_eval fun s =>
    measurable_snd.snd.snd.comp ((measurable_pi_apply s).comp measurable_snd))

theorem conditionalRotatedPath
    {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ}
    (P : ProbabilityMeasure (RationalSample D G m r))
    (ρ : Kernel Space (ScaleEquationSpec.Coordinates m r)) [IsMarkovKernel ρ]
    (h : HasRationalProduct P ρ) :
    let G₀ := completedField (P : Measure (RationalSample D G m r))
      (MeasurableSpace.comap rationalBackground inferInstance)
    @IsConditionalLaw (RationalSample D G m r) _ Prod.instMeasurableSpace _
      (@ProbabilityMeasure.toMeasure _ Prod.instMeasurableSpace P) G₀ rotated
      (fun x => ⟨Measure.infinitePi (fun s : ℚ => ρ (localPrimitiveBase s x.1)), inferInstance⟩) := by
  let Ω := RationalSample D G m r
  let B₀ := Space × (ℚ → Torus D G)
  let BG : Ω → B₀ := rationalBackground
  let μ := @ProbabilityMeasure.toMeasure Ω Prod.instMeasurableSpace P
  let field₀ := MeasurableSpace.comap BG inferInstance
  let field := @completedField Ω Prod.instMeasurableSpace μ field₀
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  let prob (s : ℚ) (x : Ω) : ProbabilityMeasure (ScaleEquationSpec.Coordinates m r) :=
    ⟨ρ (localPrimitiveBase s x.1), inferInstance⟩
  have hm : @Measurable Ω _ Prod.instMeasurableSpace _ rotated :=
    Measurable.of_eval fun s => measurable_snd.snd.fst.comp
      ((measurable_pi_apply s).comp measurable_snd)
  have hG : field ≤ @NullMeasurableSpace.instMeasurableSpace Ω Prod.instMeasurableSpace μ :=
    completed_mono rationalBackgroundMeasurable.comap_le
  have hk (s : ℚ) : Measurable[field] (prob s) := by
    have hb : Measurable[field] BG := (comap_measurable BG).mono le_eventuallyMeasurableSpace le_rfl
    exact ((ρ.measurable.comp ((measurablePrimitiveBase s).comp hb.fst)).subtype_mk)
  exact conditionalPi (mΩ := Prod.instMeasurableSpace) P field hG rotated hm prob hk h

/-- Adjoin the known parameter to the conditional law, then push the product through the site maps. -/
theorem conditionalMappedPi : RationalLimitBridgesSpec.conditionalMappedPiStatement := by
  intro Ω I B mΩ mB E F mE mF P field μ hfield b hb Y hY k h f hf
  let applySites (p : B × ((i : I) → E i)) (i : I) : F i :=
    f i (p.1, p.2 i)
  have hApply : Measurable applySites :=
    Measurable.of_eval fun i => (hf i).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let K (x : Ω) : ProbabilityMeasure ((i : I) → E i) :=
    ⟨Measure.infinitePi (fun i => (k i x : Measure (E i))), inferInstance⟩
  have hPair := conditionalWithBackground (mΩ := mΩ) P (G := field) hfield b hb Y hY K h
  have hMap := conditionalLaw_map (mΩ := mΩ) (G := field) hPair hApply
  have hEq :
      (fun x => ((K x).map (Prod.mk (b x))).map applySites) =
      (fun x => (⟨Measure.infinitePi (fun i =>
        Measure.map (fun y => f i (b x, y)) (k i x : Measure (E i))), inferInstance⟩ :
        ProbabilityMeasure ((i : I) → F i))) := by
    funext x
    apply Subtype.ext
    change Measure.map applySites (Measure.map (Prod.mk (b x))
      (Measure.infinitePi (fun i => (k i x : Measure (E i))))) =
      Measure.infinitePi (fun i => Measure.map (fun y => f i (b x, y)) (k i x : Measure (E i)))
    have hmk : Measurable (Prod.mk (b x) : ((i : I) → E i) → B × ((i : I) → E i)) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_map hApply hmk]
    exact Measure.infinitePi_map_pi (fun i => (k i x : Measure (E i))) (fun i =>
      (hf i).comp (measurable_const.prodMk measurable_id))
  rw [hEq] at hMap
  exact hMap

theorem conditionalLawCongrVar : RationalLimitBridgesSpec.conditionalLawCongrVarStatement := by
  intro Ω E mΩ mE P field Y Y' k h he
  refine ⟨h.1, fun s hs t ht => (h.2 s hs t ht).trans ?_⟩
  exact measure_congr (.inter .rfl (he.preimage s))

end

end ArithmeticShiftLaws.RationalLimitBridges
