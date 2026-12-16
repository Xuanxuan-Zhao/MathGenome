import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.EqualityChain
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.ActualRoots

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ShiftLimits

noncomputable section

abbrev actualRootKernel := ActualRootsSpec.actualRootKernel

theorem actualRootKernel_product : ActualRootsSpec.actualRootKernelProductStatement := by
  intro r p
  rw [ActualRootsSpec.actualRootKernel, Kernel.comap_apply, rootProcessKernel_eq_infinitePi]
  congr 1
  funext h
  exact rootKernel_uniform r _ _ (rootSection_pow r _)

private theorem map_prod_noise {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (η : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (κ : Kernel A C) [IsFiniteKernel κ] {F : A × B → C} (hF : Measurable F)
    (hκ : ∀ a, κ a = η.map (fun b => F (a, b))) :
    (μ.prod η).map (fun p => (p.1, F p)) = μ ⊗ₘ κ := by
  ext S hS
  rw [Measure.map_apply (measurable_fst.prodMk hF) hS, Measure.prod_apply
    ((measurable_fst.prodMk hF) hS), Measure.compProd_apply hS]
  apply lintegral_congr
  intro a
  have hm : Measurable (fun b => F (a, b)) := hF.comp measurable_prodMk_left
  rw [hκ, Measure.map_apply hm (measurable_prodMk_left hS)]
  rfl

private def squareCylinderSpanning {ι E : Type*} [MeasurableSpace E]
    (μ : Measure (ι → E)) [IsFiniteMeasure μ] :
    μ.FiniteSpanningSetsIn (squareCylinders fun _ => {s : Set E | MeasurableSet s}) :=
  ⟨fun _ => Set.univ, fun _ =>
    ⟨∅, fun _ => Set.univ, by simp, (Set.pi_univ _).symm⟩,
    fun _ => measure_lt_top _ _, Set.iUnion_const _⟩

/-- Regroup independent pairs into a pair of independent paths, checking finite boxes. -/
private theorem infinitePi_split {ι E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F]
    (μ : ι → Measure E) (ν : ι → Measure F)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi (fun i => (μ i).prod (ν i))).map
        (fun x => ((fun i => (x i).1), (fun i => (x i).2))) =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  classical
  symm
  refine Measure.prod_eq_generateFrom generateFrom_squareCylinders generateFrom_squareCylinders
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (fun _ => MeasurableSet.univ))
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (fun _ => MeasurableSet.univ))
    (squareCylinderSpanning _) (squareCylinderSpanning _) ?_
  rintro _ ⟨I, U, hU, rfl⟩ _ ⟨J, V, hV, rfl⟩
  let U' := I.piecewise U (fun _ => Set.univ)
  let V' := J.piecewise V (fun _ => Set.univ)
  have hU' (i) : MeasurableSet (U' i) := by
    by_cases hi : i ∈ I
    · simpa [U', hi] using (hU i trivial : MeasurableSet (U i))
    · simp [U', hi]
  have hV' (i) : MeasurableSet (V' i) := by
    by_cases hi : i ∈ J
    · simpa [V', hi] using (hV i trivial : MeasurableSet (V i))
    · simp [V', hi]
  have hI : (↑I : Set ι).pi U = (↑(I ∪ J) : Set ι).pi U' := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_union, U', Finset.piecewise]
    exact ⟨fun hx i _ => by split_ifs with hi; exacts [hx i hi, Set.mem_univ _],
      fun hx i hi => by simpa [hi] using hx i (Or.inl hi)⟩
  have hJ : (↑J : Set ι).pi V = (↑(I ∪ J) : Set ι).pi V' := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_union, V', Finset.piecewise]
    exact ⟨fun hx i _ => by split_ifs with hi; exacts [hx i hi, Set.mem_univ _],
      fun hx i hi => by simpa [hi] using hx i (Or.inr hi)⟩
  rw [hI, hJ, Measure.map_apply (by fun_prop)
    ((MeasurableSet.pi (I ∪ J).countable_toSet fun i _ => hU' i).prod
      (MeasurableSet.pi (I ∪ J).countable_toSet fun i _ => hV' i))]
  have heq :
      (fun x : ι → E × F => ((fun i => (x i).1), (fun i => (x i).2))) ⁻¹'
          (((↑(I ∪ J) : Set ι).pi U') ×ˢ ((↑(I ∪ J) : Set ι).pi V')) =
        (↑(I ∪ J) : Set ι).pi (fun i => U' i ×ˢ V' i) := by
    ext x
    simp [forall_and]
  rw [heq, Measure.infinitePi_pi _ (fun i _ => (hU' i).prod (hV' i)),
    Measure.infinitePi_pi μ (fun i _ => hU' i), Measure.infinitePi_pi ν (fun i _ => hV' i)]
  simp_rw [Measure.prod_prod, Finset.prod_mul_distrib]

private theorem liftLaw_noise (r : ℕ+) (ρ : ProbabilityMeasure Circle) :
    ((ρ : Measure Circle).prod (uniformRoots r : Measure Circle)).map
        (fun p => rootSection r p.1 * p.2) = (liftLaw r ρ : Measure Circle) := by
  have hm : Measurable (fun p : Circle × Circle => rootSection r p.1 * p.2) :=
    ((measurable_rootSection r).comp measurable_fst).mul measurable_snd
  have h := map_prod_noise (ρ : Measure Circle) (uniformRoots r : Measure Circle)
    (rootKernel r) hm (fun a => rootKernel_apply r a)
  change _ = rootKernel r ∘ₘ (ρ : Measure Circle)
  rw [← Measure.snd_compProd, ← h, Measure.snd, Measure.map_map measurable_snd
    (measurable_fst.prodMk hm)]
  rfl

set_option maxHeartbeats 600000 in
private theorem iid_liftLaw_noise (r : ℕ+) (ρ : ProbabilityMeasure Circle) :
    ((iid ρ : Measure (Path Circle)).prod (iid (uniformRoots r) : Measure (Path Circle))).map
        (fun p h => rootSection r (p.1 h) * p.2 h) =
      (iid (liftLaw r ρ) : Measure (Path Circle)) := by
  let F := fun p : Path Circle × Path Circle => fun h => rootSection r (p.1 h) * p.2 h
  have hF : Measurable F := measurable_pi_iff.mpr fun h =>
    ((measurable_rootSection r).comp ((measurable_pi_apply h).comp measurable_fst)).mul
      ((measurable_pi_apply h).comp measurable_snd)
  change ((Measure.infinitePi (fun _ : ℤ => (ρ : Measure Circle))).prod
    (Measure.infinitePi (fun _ : ℤ => (uniformRoots r : Measure Circle)))).map F = _
  rw [← infinitePi_split (fun _ : ℤ => (ρ : Measure Circle))
    (fun _ : ℤ => (uniformRoots r : Measure Circle)), Measure.map_map hF (by fun_prop)]
  change (Measure.infinitePi _).map
    (fun (x : ℤ → Circle × Circle) h => rootSection r (x h).1 * (x h).2) = _
  rw [Measure.infinitePi_map_pi _ (f := fun _ (p : Circle × Circle) =>
    rootSection r p.1 * p.2) (fun _ =>
    ((measurable_rootSection r).comp measurable_fst).mul measurable_snd)]
  simp_rw [liftLaw_noise]
  rfl

private theorem uniformRoots_ae_power (r : ℕ+) :
    ∀ᵐ z ∂(uniformRoots r : Measure Circle), z ^ (r : ℕ) = 1 := by
  let η : ProbabilityMeasure (Fin (r : ℕ)) :=
    ⟨uniformOn Set.univ, isProbabilityMeasure_uniformOn (Set.toFinite _)
      ⟨⟨0, r.pos⟩, trivial⟩⟩
  change ∀ᵐ z ∂((η.map (rootOfUnity r) : ProbabilityMeasure Circle) : Measure Circle), _
  have hs : MeasurableSet {z : Circle | z ^ (r : ℕ) = 1} :=
    measurableSet_eq_fun (measurable_id.pow_const _) measurable_const
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff (Measurable.of_discrete
    (f := rootOfUnity r)).aemeasurable hs]
  exact Eventually.of_forall fun j =>
    show rootOfUnity r j ∈ {z : Circle | z ^ (r : ℕ) = 1} from
      (range_rootOfUnity r).le ⟨j, rfl⟩

private theorem iid_uniformRoots_ae_power (r : ℕ+) :
    ∀ᵐ ε ∂(iid (uniformRoots r) : Measure (Path Circle)),
      ∀ h, ε h ^ (r : ℕ) = 1 := by
  rw [ae_all_iff]
  intro h
  have heval : Measurable (fun ε : Path Circle => ε h) := measurable_pi_apply h
  have hs : MeasurableSet {z : Circle | z ^ (r : ℕ) = 1} :=
    measurableSet_eq_fun (measurable_id.pow_const _) measurable_const
  apply (ae_map_iff heval.aemeasurable hs).mp
  change ∀ᵐ z ∂(Measure.infinitePi
    (fun _ : ℤ => (uniformRoots r : Measure Circle))).map (fun ε => ε h), _
  rw [Measure.infinitePi_map_eval]
  exact uniformRoots_ae_power r

private theorem map_root_translate (r : ℕ+) (a g : Circle) :
    (rootKernel r g).map (fun z => rootSection r a * z) = rootKernel r (a * g) := by
  have hm : Measurable (fun z => rootSection r a * z) := measurable_const.mul measurable_id
  rw [rootKernel_uniform r g (rootSection r g) (rootSection_pow r g),
    Measure.map_smul _ hm.aemeasurable, Measure.map_finset_sum hm.aemeasurable,
    rootKernel_uniform r (a * g) (rootSection r a * rootSection r g) (by
      rw [mul_pow, rootSection_pow, rootSection_pow])]
  simp only [Measure.map_dirac' hm, mul_assoc]

private def pathRoot (r : ℕ+) (a : Path Circle) : Path Circle :=
  fun h => rootSection r (a h)

@[fun_prop]
private theorem measurable_pathRoot (r : ℕ+) : Measurable (pathRoot r) :=
  measurable_pi_iff.mpr fun h => (measurable_rootSection r).comp (measurable_pi_apply h)

private theorem rootProduct_noise (r : ℕ+) (p : Path Circle × Path Circle) :
    actualRootKernel r p = (iid (uniformRoots r) : Measure (Path Circle)).map
      (fun ε h => pathRoot r p.1 h * (pathRoot r p.2 h * ε h)) := by
  let F := fun z : Path Circle => fun h => pathRoot r p.1 h * z h
  have hF : Measurable F := measurable_pi_iff.mpr fun h =>
    measurable_const.mul (measurable_pi_apply h)
  have hG : Measurable (fun ε : Path Circle => fun h => pathRoot r p.2 h * ε h) :=
    measurable_pi_iff.mpr fun h => measurable_const.mul (measurable_pi_apply h)
  change rootProcessKernel r (fun h => p.1 h * p.2 h) = _
  rw [rootProcessKernel_eq_infinitePi]
  symm
  calc
    _ = (rootProcessKernel r p.2).map F := by
      rw [rootProcessKernel_apply]
      exact (Measure.map_map hF hG).symm
    _ = _ := by
      rw [rootProcessKernel_eq_infinitePi]
      change (Measure.infinitePi fun h => rootKernel r (p.2 h)).map
        (fun z h => pathRoot r p.1 h * z h) = _
      rw [Measure.infinitePi_map_pi _ (f := fun h z => pathRoot r p.1 h * z)
        (fun h => measurable_const.mul measurable_id)]
      congr 1
      funext h
      exact map_root_translate r (p.1 h) (p.2 h)

/-- Sample the background and the powers independently, then draw independent uniform roots
of the powers. The resulting residual and background root have the prescribed product law. -/
private theorem model_root_joint (r : ℕ+) (μ : Measure (Path Circle))
    [IsProbabilityMeasure μ] (ρ : ProbabilityMeasure Circle) :
    let M := (μ.prod (iid ρ : Measure (Path Circle))).prod
      (iid (uniformRoots r) : Measure (Path Circle))
    M.map (fun p => ((fun h => pathRoot r p.1.2 h * p.2 h), pathRoot r p.1.1)) =
      (iid (liftLaw r ρ) : Measure (Path Circle)).prod (μ.map (pathRoot r)) := by
  dsimp only
  let F := fun p : Path Circle × Path Circle => fun h => pathRoot r p.1 h * p.2 h
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun h =>
      ((measurable_pi_apply h).comp ((measurable_pathRoot r).comp measurable_fst)).mul
        ((measurable_pi_apply h).comp measurable_snd)
  let M := (μ.prod (iid ρ : Measure (Path Circle))).prod
    (iid (uniformRoots r) : Measure (Path Circle))
  let e : ((Path Circle × Path Circle) × Path Circle) ≃ᵐ
      Path Circle × (Path Circle × Path Circle) := MeasurableEquiv.prodAssoc
  change M.map (Prod.swap ∘ Prod.map (pathRoot r) F ∘ e) = _
  rw [← Measure.map_map measurable_swap ((measurable_pathRoot r).prodMap hF |>.comp e.measurable),
    ← Measure.map_map ((measurable_pathRoot r).prodMap hF) e.measurable]
  change (((M.map e).map (Prod.map (pathRoot r) F)).map Prod.swap) = _
  rw [show M.map e = μ.prod ((iid ρ : Measure (Path Circle)).prod
      (iid (uniformRoots r) : Measure (Path Circle))) from Measure.prodAssoc_prod,
    ← Measure.map_prod_map _ _ (measurable_pathRoot r) hF]
  have hLift : ((iid ρ : Measure (Path Circle)).prod
      (iid (uniformRoots r) : Measure (Path Circle))).map F =
      (iid (liftLaw r ρ) : Measure (Path Circle)) := iid_liftLaw_noise r ρ
  rw [hLift, Measure.prod_swap]

private theorem root_condDistrib_of_product {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ+) (ρ : ProbabilityMeasure Circle)
    {X A G : Ω → Path Circle} (hX : Measurable X) (hA : Measurable A) (hG : Measurable G)
    (hPow : ∀ᵐ x ∂μ, ∀ h, (X x h / pathRoot r (A x) h) ^ (r : ℕ) = G x h)
    (hJoint : μ.map (fun x => ((fun h => X x h / pathRoot r (A x) h), pathRoot r (A x))) =
      (iid (liftLaw r ρ) : Measure (Path Circle)).prod (μ.map (pathRoot r ∘ A))) :
    condDistrib X (fun x => (A x, G x)) μ =ᵐ[μ.map (fun x => (A x, G x))] actualRootKernel r := by
  let Y := pathRoot r ∘ A
  let Z := fun x h => X x h / Y x h
  have hY : Measurable Y := (measurable_pathRoot r).comp hA
  have hZ : Measurable Z := measurable_pi_iff.mpr fun h =>
    ((measurable_pi_apply h).comp hX).div ((measurable_pi_apply h).comp hY)
  let reconstruct (p : Path Circle × Path Circle) :
      (Path Circle × Path Circle) × Path Circle :=
    ((fun h => p.2 h ^ (r : ℕ), fun h => p.1 h ^ (r : ℕ)), fun h => p.2 h * p.1 h)
  have hRec : Measurable reconstruct := by
    unfold reconstruct
    fun_prop
  let B := (μ.map A).prod (iid ρ : Measure (Path Circle))
  let M := B.prod (iid (uniformRoots r) : Measure (Path Circle))
  let simulate (p : (Path Circle × Path Circle) × Path Circle) :
      Path Circle × Path Circle :=
    (fun h => pathRoot r p.1.2 h * p.2 h, pathRoot r p.1.1)
  have hSim : Measurable simulate := by
    unfold simulate
    fun_prop
  let output (p : (Path Circle × Path Circle) × Path Circle) : Path Circle :=
    fun h => pathRoot r p.1.1 h * (pathRoot r p.1.2 h * p.2 h)
  have hOut : Measurable output := by
    unfold output
    fun_prop
  have hSimLaw : M.map simulate = μ.map (fun x => (Z x, Y x)) := by
    rw [model_root_joint, Measure.map_map (measurable_pathRoot r) hA]
    exact hJoint.symm
  have hNoise : ∀ᵐ p ∂M, ∀ h, p.2 h ^ (r : ℕ) = 1 := by
    have hs : MeasurableSet {ε : Path Circle | ∀ h, ε h ^ (r : ℕ) = 1} :=
      by
        rw [show {ε : Path Circle | ∀ h, ε h ^ (r : ℕ) = 1} =
          ⋂ h : ℤ, {ε : Path Circle | ε h ^ (r : ℕ) = 1} from by ext ε; simp]
        exact MeasurableSet.iInter fun h =>
          measurableSet_eq_fun ((measurable_pi_apply h).pow_const (r : ℕ)) measurable_const
    apply (ae_map_iff (p := fun ε : Path Circle => ∀ h, ε h ^ (r : ℕ) = 1)
      measurable_snd.aemeasurable hs).mp
    change ∀ᵐ ε ∂(B.prod (iid (uniformRoots r) : Measure (Path Circle))).snd, _
    rw [Measure.snd_prod]
    exact iid_uniformRoots_ae_power r
  -- Reconstruct the same observable triple from the actual and the simulated residual laws.
  have hLaw : μ.map (fun x => ((A x, G x), X x)) = B ⊗ₘ actualRootKernel r := by
    calc
      _ = μ.map (reconstruct ∘ fun x => (Z x, Y x)) := by
        apply Measure.map_congr
        filter_upwards [hPow] with x hx
        change ((A x, G x), X x) = ((_, _), _)
        have ha : (fun h => Y x h ^ (r : ℕ)) = A x :=
          funext fun h => rootSection_pow r _
        have hg : (fun h => Z x h ^ (r : ℕ)) = G x := funext hx
        have hx' : (fun h => Y x h * Z x h) = X x := by
          funext h
          change Y x h * (X x h / Y x h) = _
          rw [mul_comm, div_mul_cancel]
        change ((A x, G x), X x) =
          ((fun h => Y x h ^ (r : ℕ), fun h => Z x h ^ (r : ℕ)), fun h => Y x h * Z x h)
        rw [ha, hg, hx']
      _ = M.map (reconstruct ∘ simulate) := by
        rw [← Measure.map_map hRec (hZ.prodMk hY), ← hSimLaw, Measure.map_map hRec hSim]
      _ = M.map (fun p => (p.1, output p)) := by
        apply Measure.map_congr
        filter_upwards [hNoise] with p hp
        have ha : (fun h => pathRoot r p.1.1 h ^ (r : ℕ)) = p.1.1 :=
          funext fun h => rootSection_pow r _
        have hg : (fun h => (pathRoot r p.1.2 h * p.2 h) ^ (r : ℕ)) = p.1.2 := by
          funext h
          rw [mul_pow, pathRoot, rootSection_pow, hp, mul_one]
        change ((fun h => pathRoot r p.1.1 h ^ (r : ℕ),
            fun h => (pathRoot r p.1.2 h * p.2 h) ^ (r : ℕ)), output p) = _
        rw [ha, hg]
      _ = _ := map_prod_noise B _ (actualRootKernel r) hOut (rootProduct_noise r)
  have hObsLaw : μ.map (fun x => (A x, G x)) = B := by
    rw [← Measure.fst_map_prodMk (hA.prodMk hG) hX, hLaw, Measure.fst_compProd]
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (hA.prodMk hG) hX (by rw [hObsLaw]; exact hLaw)

theorem actualRoots : ActualRootsSpec.actualRootsStatement := by
  intro α hα f N hN d s hs L hL hB
  dsimp only
  obtain ⟨hPow, _, hChain⟩ := positiveEqualityChain α hα hN d s hs L hL
  obtain ⟨_, _, _, hProd⟩ := hChain.2.2.2.2.2 hB
  let X := componentPath (E := fun _ : Fin 3 => Circle) 0
  let A := componentPath (E := fun _ : Fin 3 => Circle) 1
  let G := componentPath (E := fun _ : Fin 3 => Circle) 2
  let μ := (L : Measure (JointPath (fun _ : Fin 3 => Circle)))
  let ρ := marginal 0 (processMarginal 2 L)
  apply root_condDistrib_of_product μ d.power ρ (measurable_componentPath 0)
    (measurable_componentPath 1) (measurable_componentPath 2) hPow
  let toPair := fun x : Fin 3 → Circle => (x 0, rootSection d.power (x 1))
  let dividePair := fun x : Circle × Circle => (x.1 / x.2, x.2)
  let separate := fun x : Path (Circle × Circle) => ((fun h => (x h).1), (fun h => (x h).2))
  have hPair : Measurable (symbolCoding toPair) := measurable_symbolCoding
    ((measurable_pi_apply 0).prodMk ((measurable_rootSection _).comp (measurable_pi_apply 1)))
  have hDivide : Measurable (symbolCoding dividePair) :=
    measurable_symbolCoding ((measurable_fst.div measurable_snd).prodMk measurable_snd)
  have hSeparate : Measurable separate := by unfold separate; fun_prop
  have hSecond : Measurable (fun x : Path (Circle × Circle) => fun h => (x h).2) := by fun_prop
  change (μ.map (fun x => ((fun h => X x h / pathRoot d.power (A x) h), pathRoot d.power (A x)))) =
    (iid (liftLaw d.power ρ) : Measure (Path Circle)).prod (μ.map (pathRoot d.power ∘ A))
  change ((((L.map (symbolCoding toPair)).map (symbolCoding dividePair) :
    ProcessLaw (Circle × Circle)) : Measure (Path (Circle × Circle))).map separate) =
    (iid (liftLaw d.power ρ) : Measure (Path Circle)).prod
      (((secondProcessMarginal ((L.map (symbolCoding toPair)).map (symbolCoding dividePair))) :
        ProcessLaw Circle) : Measure (Path Circle)) at hProd
  change _ = (iid (liftLaw d.power ρ) : Measure (Path Circle)).prod
    ((((L.map (symbolCoding toPair)).map (symbolCoding dividePair)).map
      (fun (x : Path (Circle × Circle)) h => (x h).2) : ProcessLaw Circle) :
        Measure (Path Circle)) at hProd
  simp only [ProbabilityMeasure.toMeasure_map,
    Measure.map_map hDivide hPair, Measure.map_map hSeparate (hDivide.comp hPair),
    Measure.map_map hSecond (hDivide.comp hPair)] at hProd
  exact hProd

end

end ShiftLimits
