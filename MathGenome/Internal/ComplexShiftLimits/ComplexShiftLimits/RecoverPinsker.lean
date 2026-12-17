import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RecoverPinsker
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPast
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProbabilitySampler
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Disjoint
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (pathCoding symbolCoding shiftEntropy)
open ComplexShiftLimits.EntropySpec

namespace ComplexShiftLimits.RecoverPinsker

noncomputable section

set_option linter.style.haveILetI false

open private completed_mono completed_idem observed_le_completion measurable_kernel
  measurable_observation kernel_equivariant_translate
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private translate measurePreserving_translate
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private entropyRate_nonneg from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy
open private stationary_map_of_semiconj from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Entropy

private theorem fullField {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (X : Ω → Path D) :
    observedField P X univ = completedField P (MeasurableSpace.comap X inferInstance) := by
  let Y (x : Ω) (i : (univ : Set ℤ)) := X x i
  have hX : Measurable[MeasurableSpace.comap X inferInstance] X := .of_comap_le le_rfl
  have hY : Measurable[MeasurableSpace.comap Y inferInstance] Y := .of_comap_le le_rfl
  change completedField P (MeasurableSpace.comap Y inferInstance) = _
  congr 1
  have hmY : Measurable[MeasurableSpace.comap X inferInstance] Y := by
    refine (@measurable_pi_iff Ω (univ : Set ℤ) _ (MeasurableSpace.comap X inferInstance)
      _ Y).2 fun i => (measurable_pi_apply (i : ℤ)).comp hX
  have hmX : Measurable[MeasurableSpace.comap Y inferInstance] X := by
    refine (@measurable_pi_iff Ω ℤ _ (MeasurableSpace.comap Y inferInstance) _ X).2 fun i =>
      (measurable_pi_apply (⟨i, mem_univ i⟩ : (univ : Set ℤ))).comp hY
  exact le_antisymm hmY.comap_le hmX.comap_le

private theorem finiteVersion {Ω D B : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B] [Nonempty B]
    (P : Measure Ω) (Y : Ω → D) (f : Ω → B)
    (hf : Measurable[completedField P (MeasurableSpace.comap Y inferInstance)] f) :
    ∃ g : D → B, Measurable g ∧ f =ᵐ[P] g ∘ Y := by
  classical
  have hh (i : B) : ∃ s : Set D, MeasurableSet s ∧ f ⁻¹' {i} =ᵐ[P] Y ⁻¹' s := by
    obtain ⟨t, ⟨s, hs, rfl⟩, ht⟩ := hf (measurableSet_singleton i)
    exact ⟨s, hs, ht⟩
  choose s hs he using hh
  let code (i j : B) := decide (i = j)
  have hc : Function.Injective code := by
    intro i j hij
    simpa [code, eq_comm] using (congrFun hij i).symm
  let g (d : D) := Function.invFun code (fun j => decide (d ∈ s j))
  have : Countable B := inferInstance
  refine ⟨g, (measurable_of_finite (Function.invFun code)).comp
    (measurable_pi_iff.2 fun j => measurable_to_bool (by
      convert hs j using 1
      ext x
      exact decide_eq_true_iff)), ?_⟩
  filter_upwards [ae_all_iff.2 he] with x hx
  have hcode : (fun j => decide (Y x ∈ s j)) = code (f x) := by
    funext j
    simp only [code, decide_eq_decide]
    exact (Iff.of_eq (hx j)).symm
  change f x = Function.invFun code _
  rw [hcode, Function.leftInverse_invFun hc]

private theorem completedComap_preimage {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} {K : Ω → D} {T : Ω → Ω} {S : D → D}
    (hT : QuasiMeasurePreserving T P P) (hS : Measurable S)
    (hK : K ∘ T =ᵐ[P] S ∘ K) :
    MeasurableSpace.comap T (completedField P (MeasurableSpace.comap K inferInstance)) ≤
      completedField P (MeasurableSpace.comap K inferInstance) := by
  rintro _ ⟨v, ⟨_, ⟨s, hs, rfl⟩, hv⟩, rfl⟩
  refine ⟨K ⁻¹' (S ⁻¹' s), ⟨_, hS hs, rfl⟩, ?_⟩
  filter_upwards [hT.ae (show ∀ᵐ a ∂P, (a ∈ v) = (a ∈ K ⁻¹' s) from hv), hK] with x hx hk
  change (T x ∈ v) = (S (K x) ∈ s)
  rw [hx]
  change (K (T x) ∈ s) = _
  rw [show K (T x) = S (K x) from hk]

private theorem kernelInvariant {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : RecoveryHypotheses μ K) :
    MeasurableSpace.comap shift (kernelField (μ : Measure _) K) =
      kernelField (μ : Measure _) K := by
  change MeasurableSpace.comap shift (observedField (μ : Measure _) K univ) = _
  have heq := fullField (μ : Measure _) K
  change MeasurableSpace.comap shift (observedField (μ : Measure _) K univ) =
    observedField (μ : Measure _) K univ
  rw [heq]
  have hshift := (ShiftLimits.stationary_iff_measurePreserving μ).1 h.1
  apply le_antisymm
  · exact completedComap_preimage hshift.quasiMeasurePreserving ShiftLimits.measurable_shift h.2.2.2.1
  · have hprev := measurePreserving_translate μ h.1 (-1)
    have hprev' : Measurable (translate (-1) : Path (ProbabilityMeasure E) → _) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply (i + -1)
    have he : K ∘ translate (-1) =ᵐ[(μ : Measure _)] translate (-1) ∘ K :=
      (kernel_equivariant_translate μ K h).mono fun _ hx => hx (-1)
    have hle := completedComap_preimage hprev.quasiMeasurePreserving hprev' he
    intro s hs
    refine ⟨translate (-1) ⁻¹' s, hle _ ⟨s, hs, rfl⟩, ?_⟩
    ext x
    change (translate (-1) (shift x) ∈ s) ↔ x ∈ s
    rw [show translate (-1) (shift x) = x by
      funext i
      change x (i + -1 + 1) = x i
      congr 1
      omega]

private theorem rate_eq_zero {D : Type*} [MeasurableSpace D] (μ : ProcessLaw D) (hμ : Stationary μ)
    (hz : processEntropy μ = 0) {b : ℕ+} {f : Path D → Fin (b : ℕ)}
    (hf : Measurable f) : entropyRate (μ.map (pathCoding f)) = 0 := by
  have hbound : ENNReal.ofReal (entropyRate (μ.map (pathCoding f))) ≤ shiftEntropy μ :=
    (le_iSup (fun p : {p : Path D → Fin (b : ℕ) // Measurable p} =>
      ENNReal.ofReal (entropyRate (μ.map (pathCoding p.val)))) ⟨f, hf⟩).trans
      (le_iSup (fun b : ℕ+ => ⨆ p : {p : Path D → Fin (b : ℕ) // Measurable p},
        ENNReal.ofReal (entropyRate (μ.map (pathCoding p.val)))) b)
  rw [ComplexShiftLimits.shiftEntropyEqProcessEntropy μ hμ] at hbound
  change _ ≤ processEntropy μ at hbound
  rw [hz, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hbound
  exact le_antisymm hbound (entropyRate_nonneg _)

private theorem kernelZeroFactor {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : RecoveryHypotheses μ K) :
    IsZeroEntropyFactor μ
      (MeasurableSpace.comap (fun (x : Path (A × E)) i => (x i).2)
        (inferInstance : MeasurableSpace (Path E))) (kernelField (μ : Measure _) K) := by
  let P : Measure (Path (A × E)) := μ
  let X : Path (A × E) → Path E := fun x i => (x i).2
  let Y (x : Path (A × E)) (i : (univ : Set ℤ)) := X x i
  have hY : Measurable[MeasurableSpace.comap Y inferInstance] Y := .of_comap_le le_rfl
  have hle : kernelField P K ≤ observedField P X univ := by
    refine (RecoverPast.remoteFields μ K h).1.trans ((iInf_le _ 1).trans ?_)
    let I : Set ℤ := {i | i ≤ -(((1 : ℕ+) : ℕ) : ℤ)}
    let Z (x : Path (A × E)) (i : I) := X x i
    have hZ : Measurable[MeasurableSpace.comap Y inferInstance] Z := by
      refine (@measurable_pi_iff _ I _ (MeasurableSpace.comap Y inferInstance) _ Z).2 fun i =>
        (measurable_pi_apply (⟨i, mem_univ i⟩ : (univ : Set ℤ))).comp hY
    exact completed_mono hZ.comap_le

  have hle' := hle
  rw [fullField] at hle'
  refine ⟨hle', hle.trans (observed_le_completion measurable_observation _),
    completed_idem _ _, kernelInvariant μ K h, ?_⟩
  intro b f hf
  let M := completedLaw μ
  let Kc : NullMeasurableSpace (Path (A × E)) P → Path (ProbabilityMeasure E) := K
  have hK : Measurable Kc :=
    (measurable_kernel P K).mono
      (hle.trans (observed_le_completion measurable_observation _)) le_rfl
  obtain ⟨g, hg, hfg⟩ := finiteVersion P K f ((fullField P K) ▸ hf)
  have he : (pathCoding f : NullMeasurableSpace _ P → Path (Fin (b : ℕ))) =ᵐ[P.completion]
      pathCoding g ∘ Kc := by
    change ∀ᵐ x ∂P, pathCoding f x = pathCoding g (K x)
    filter_upwards [ae_all_iff.2 fun i : ℤ =>
      (measurePreserving_translate μ h.1 i).quasiMeasurePreserving.ae_eq_comp hfg,
      kernel_equivariant_translate μ K h] with x hx hk
    funext i
    exact (hx i : f (translate i x) = g (K (translate i x))).trans (congrArg g (hk i))
  have hmap : M.map (pathCoding f) = (M.map Kc).map (pathCoding g) := by
    apply Subtype.ext
    change Measure.map _ P.completion = Measure.map _ (Measure.map Kc P.completion)
    rw [Measure.map_congr he, Measure.map_map (ShiftLimits.measurable_pathCoding hg) hK]
  have hz := ConditionOnKernel.stationaryZero μ K h
  change entropyRate (M.map (pathCoding f)) = 0
  rw [hmap]
  exact rate_eq_zero (D := ProbabilityMeasure E) _ hz.1 hz.2 hg


private abbrev sitewise {D U E : Type*} (S : D × U → E) (p : Path D × Path U) : Path E :=
  fun i => S (p.1 i, p.2 i)

private theorem measurable_sitewise {D U E : Type*} [MeasurableSpace D] [MeasurableSpace U]
    [MeasurableSpace E] {S : D × U → E} (hS : Measurable S) : Measurable (sitewise S) :=
  measurable_pi_iff.2 fun i => hS.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

private theorem sampledJointLaw {Ω U E : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (u : ProbabilityMeasure U)
    (K : Ω → Path (ProbabilityMeasure E)) (X : Ω → Path E)
    (hK : Measurable K) (hX : Measurable X)
    (S : ProbabilityMeasure E × U → E) (hS : Measurable S)
    (hfiber : ∀ k, (u : Measure U).map (fun v => S (k, v)) = (k : Measure E))
    (hcond : ∀ (s : Set (Path (ProbabilityMeasure E))) (t : Set (Path E)),
      MeasurableSet s → MeasurableSet t →
      (∫⁻ a in K ⁻¹' s,
        (ConditionOnKernel.Specs.pathProduct K a : Measure (Path E)) t ∂P) =
        P ((K ⁻¹' s) ∩ (X ⁻¹' t))) :
    ((P.map K).prod (iid u : Measure (Path U))).map (fun p => (p.1, sitewise S p)) =
      P.map (fun x => (K x, X x)) := by
  have hsite := measurable_sitewise hS
  have hψ : Measurable (fun (p : Path (ProbabilityMeasure E) × Path U) =>
      (p.1, sitewise S p)) := measurable_fst.prodMk hsite
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply hψ (hs.prod ht), Measure.map_apply (hK.prodMk hX) (hs.prod ht),
    Measure.prod_apply (hψ (hs.prod ht))]
  change _ = P (K ⁻¹' s ∩ X ⁻¹' t)
  rw [← hcond s t hs ht]
  have hf (k : Path (ProbabilityMeasure E)) :
      (iid u : Measure (Path U)).map (fun v => sitewise S (k, v)) =
        (ConditionOnKernel.Specs.pathProduct id k : Measure (Path E)) := by
    change (Measure.infinitePi (fun _ : ℤ => (u : Measure U))).map
      (fun v i => S (k i, v i)) = Measure.infinitePi (fun i => (k i : Measure E))
    have hm (i : ℤ) : Measurable (fun v : U => S (k i, v)) :=
      hS.comp (measurable_const.prodMk measurable_id)
    exact (Measure.infinitePi_map_pi (fun _ : ℤ => (u : Measure U)) hm).trans
      (congrArg Measure.infinitePi (funext fun i => hfiber (k i)))
  have hsection (k : Path (ProbabilityMeasure E)) :
      (ConditionOnKernel.Specs.pathProduct id k : Measure (Path E)) t =
        (iid u : Measure (Path U)) (Prod.mk k ⁻¹' (sitewise S ⁻¹' t)) := by
    rw [← hf k]
    exact Measure.map_apply (hsite.comp (measurable_const.prodMk measurable_id)) ht
  have hmeas : Measurable (fun k : Path (ProbabilityMeasure E) =>
      (ConditionOnKernel.Specs.pathProduct id k : Measure (Path E)) t) := by
    simp only [hsection]
    exact measurable_measure_prodMk_left (hsite ht)
  change _ = ∫⁻ a in K ⁻¹' s,
    (ConditionOnKernel.Specs.pathProduct id (K a) : Measure (Path E)) t ∂P
  rw [← setLIntegral_map hs hmeas hK, ← lintegral_indicator hs]
  apply lintegral_congr
  intro k
  by_cases hk : k ∈ s
  · rw [indicator_of_mem hk, hsection]
    congr 1
    ext v
    simp [hk]
  · rw [indicator_of_notMem hk]
    have he : Prod.mk k ⁻¹' ((fun p => (p.1, sitewise S p)) ⁻¹' (s ×ˢ t)) = ∅ := by
      ext v
      simp [hk]
    rw [he, measure_empty]

private theorem sampling_recovers_label {D U E : Type*}
    [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace E]
    (ν : ProcessLaw D) (u : ProbabilityMeasure U) (hν : Stationary ν)
    (hzero : processEntropy ν = 0) (S : D × U → E) (hS : Measurable S)
    {b : ℕ+} (f : Path E → Fin (b : ℕ)) (hf : Measurable f)
    (hzeroF : let P := (ν : Measure (Path D)).prod (iid u : Measure (Path U))
      ∀ (L : ProcessLaw (Fin (b : ℕ))),
        (L : Measure _) = P.map (pathCoding f ∘ sitewise S) → processEntropy L = 0) :
    ∃ g : Path D → Fin (b : ℕ), Measurable g ∧
      (fun p => f (sitewise S p)) =ᵐ[(ν : Measure (Path D)).prod
        (iid u : Measure (Path U))] g ∘ Prod.fst := by
  let V : ProcessLaw U := iid u
  let P := (ν : Measure (Path D)).prod (V : Measure (Path U))
  let W : ProbabilityMeasure (Path D × Path U) := ⟨P, inferInstance⟩
  let Y := sitewise S
  let B := pathCoding f ∘ Y
  let J (p : Path D × Path U) : Path (U × (D × Fin (b : ℕ))) :=
    fun i => (p.2 i, (p.1 i, B p i))
  let T (p : Path D × Path U) := (shift p.1, shift p.2)
  let L := W.map J
  let R := secondProcessMarginal L
  have hB : Measurable B := (ShiftLimits.measurable_pathCoding hf).comp (measurable_sitewise hS)
  have hJ : Measurable J := measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp hB))
  have hν' := (ShiftLimits.stationary_iff_measurePreserving ν).1 hν
  have hV' := (ShiftLimits.stationary_iff_measurePreserving V).1 (ShiftLimits.stationary_iid u)
  have ht : MeasurePreserving T P P := by
    refine ⟨hν'.measurable.prodMap hV'.measurable, ?_⟩
    change Measure.map (Prod.map shift shift) P = P
    rw [← Measure.map_prod_map (ν : Measure _) (V : Measure _) hν'.measurable hV'.measurable,
      hν'.map_eq, hV'.map_eq]
  have hL : Stationary L := by
    apply Subtype.ext
    change (P.map J).map shift = P.map J
    rw [Measure.map_map ShiftLimits.measurable_shift hJ]
    have hcomm : shift ∘ J = J ∘ T := by
      funext p i
      change (p.2 (i + 1), (p.1 (i + 1), f (fun j => Y p (j + (i + 1))))) =
        (p.2 (i + 1), (p.1 (i + 1), f (fun j => Y p (j + i + 1))))
      simp only [add_assoc]
    rw [hcomm, ← Measure.map_map hJ ht.measurable, ht.map_eq]
  have hfst : firstProcessMarginal L = V := by
    apply Subtype.ext
    change (P.map J).map (symbolCoding Prod.fst) = (V : Measure (Path U))
    rw [Measure.map_map (ShiftLimits.measurable_symbolCoding measurable_fst) hJ]
    change P.map Prod.snd = (V : Measure (Path U))
    simp [P]
  have hRm : Measurable (fun p : Path D × Path U => pairPaths p.1 (B p)) :=
    measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp hB)
  have hR : (R : Measure _) = P.map (fun p => pairPaths p.1 (B p)) :=
    Measure.map_map (ShiftLimits.measurable_symbolCoding measurable_snd) hJ
  have hRstat : Stationary R := stationary_map_of_semiconj hL
    (ShiftLimits.measurable_symbolCoding measurable_snd) fun _ => rfl
  have hRfst : firstProcessMarginal R = ν := by
    apply Subtype.ext
    change (R : Measure (Path (D × Fin (b : ℕ)))).map (symbolCoding Prod.fst) = (ν : Measure (Path D))
    rw [hR, Measure.map_map (ShiftLimits.measurable_symbolCoding measurable_fst) hRm]
    change P.map Prod.fst = (ν : Measure (Path D))
    simp [P]
  have hRsnd : (secondProcessMarginal R : Measure _) = P.map B := by
    change (R : Measure (Path (D × Fin (b : ℕ)))).map (symbolCoding Prod.snd) = P.map B
    rw [hR, Measure.map_map (ShiftLimits.measurable_symbolCoding measurable_snd) hRm]
    rfl
  have hzR := ComplexShiftLimits.processEntropyPairZero R hRstat (hRfst ▸ hzero)
    (hzeroF _ hRsnd)
  let F (p : Path D × Path U) := (p.2, pairPaths p.1 (B p))
  have hF : Measurable F := measurable_snd.prodMk hRm
  have hprod : P.map F = (V : Measure _).prod (R : Measure _) := by
    have he := ComplexShiftLimits.iidZeroEntropyJoining L u R ⟨hL, hfst, rfl⟩ hzR
    change (P.map J).map (fun x => (symbolCoding Prod.fst x, symbolCoding Prod.snd x)) = _ at he
    rw [Measure.map_map
      ((ShiftLimits.measurable_symbolCoding measurable_fst).prodMk
        (ShiftLimits.measurable_symbolCoding measurable_snd)) hJ] at he
    exact he
  let good (p : Path U × Path (D × Fin (b : ℕ))) : Prop :=
    (p.2 0).2 = f (Y ((fun i => (p.2 i).1), p.1))
  have hgood : MeasurableSet {p | good p} :=
    measurableSet_eq_fun (show Measurable (fun (p : Path U × Path (D × Fin (b : ℕ))) => (p.2 0).2) from
      measurable_snd.comp ((measurable_pi_apply (0 : ℤ)).comp measurable_snd))
      (hf.comp ((measurable_sitewise hS).comp
        (((ShiftLimits.measurable_symbolCoding measurable_fst).comp measurable_snd).prodMk measurable_fst)))
  have hall : ∀ᵐ p ∂(V : Measure _).prod (R : Measure _), good p := by
    rw [← hprod, ae_map_iff hF.aemeasurable hgood]
    exact ae_of_all _ fun p => by
      change f (fun j => Y p (j + 0)) = f (Y p)
      simp
  -- In the product representation one can fix a uniform path on a full-measure section.
  obtain ⟨v, hv⟩ := (Measure.ae_ae_of_ae_prod hall).exists
  let g (k : Path D) := f (Y (k, v))
  refine ⟨g, hf.comp ((measurable_sitewise hS).comp (measurable_id.prodMk measurable_const)), ?_⟩
  rw [hR] at hv
  have hvg : MeasurableSet {x | good (v, x)} := measurable_prodMk_left hgood
  rw [ae_map_iff hRm.aemeasurable hvg] at hv
  filter_upwards [hv] with p hp
  change f (fun j => Y p (j + 0)) = g p.1 at hp
  simpa [Y, Function.comp_def] using hp

open OrdinaryV89.ApDisintegration.Specs (UniformDomain uniform)

theorem pinsker.{u, v} : Specs.Pinsker.{u, v} := by
  classical
  intro A E _ _ _ _ μ K h
  refine ⟨kernelZeroFactor μ K h, ?_⟩
  intro H hH s hs
  letI : MeasurableSpace (Path (A × E)) := MeasurableSpace.pi
  let P : Measure (Path (A × E)) := μ
  let X : Path (A × E) → Path E := fun x i => (x i).2
  let C := NullMeasurableSpace (Path (A × E)) P
  let M : Measure C := P.completion
  have : IsProbabilityMeasure M := (completedLaw μ).property
  let Kc : C → Path (ProbabilityMeasure E) := K
  let Xc : C → Path E := X
  let ν := (completedLaw μ).map Kc
  let f : Path (A × E) → Fin 2 := fun x => if x ∈ s then 1 else 0
  have hf : Measurable[H] f := by
    letI := H
    exact measurable_const.piecewise hs measurable_const
  obtain ⟨F, hF, hfF⟩ := finiteVersion P X f (hf.mono hH.1 le_rfl)
  have hXc : Measurable Xc := fun _ ht => (measurable_observation ht).nullMeasurableSet (μ := P)
  have hKc : Measurable Kc :=
    h.2.2.1.mono (observed_le_completion (ShiftLimits.measurable_symbolCoding measurable_fst) _) le_rfl
  have hc : (pathCoding f : C → Path (Fin 2)) =ᵐ[M] pathCoding F ∘ Xc := by
    change ∀ᵐ x ∂P, pathCoding f x = pathCoding F (X x)
    filter_upwards [ae_all_iff.2 fun i : ℤ =>
      (measurePreserving_translate μ h.1 i).quasiMeasurePreserving.ae_eq_comp hfF] with x hx
    funext i
    exact hx i
  let U : ProcessLaw (Fin 2) := (completedLaw μ).map (pathCoding f)
  have hzU : processEntropy U = 0 := by
    have hr : entropyRate U = 0 := hH.2.2.2.2 2 f hf
    change ShiftLimits.EntropySpec.processEntropy U = 0
    rw [ShiftLimits.processEntropyFinite U]
    change ENNReal.ofReal (entropyRate U) = 0
    rw [hr, ENNReal.ofReal_zero]
  have : Nonempty E := ⟨(Classical.choice μ.nonempty 0).2⟩
  obtain ⟨hu, S, hS, hSfiber, _⟩ := ProbabilitySampler.probabilitySampling.{v, 0} (K := E)
  let u : ProbabilityMeasure UniformDomain := ⟨uniform, hu⟩
  let Q := (ν : Measure (Path (ProbabilityMeasure E))).prod (iid u : Measure (Path UniformDomain))
  let J (p : Path (ProbabilityMeasure E) × Path UniformDomain) := (p.1, sitewise S p)
  let Y (x : C) := (Kc x, Xc x)
  have hJ : Measurable J := measurable_fst.prodMk (measurable_sitewise hS)
  have hY : Measurable Y := hKc.prodMk hXc
  have heq : Q.map J = M.map Y := by
    refine sampledJointLaw M u Kc Xc hKc hXc S hS hSfiber ?_
    intro a b ha hb
    exact (ConditionOnKernel.conditionalPath μ K h).2 b hb _ ((measurable_kernel P K) ha)
  have hFc := ShiftLimits.measurable_pathCoding hF
  have hl (L : ProcessLaw (Fin 2)) (hL : (L : Measure _) = Q.map (pathCoding F ∘ sitewise S)) :
      processEntropy L = 0 := by
    have hm := congrArg (Measure.map (pathCoding F ∘ Prod.snd)) heq
    rw [Measure.map_map (hFc.comp measurable_snd) hJ,
      Measure.map_map (hFc.comp measurable_snd) hY] at hm
    have hUL : L = U := Subtype.ext (hL.trans (hm.trans (Measure.map_congr hc.symm)))
    exact hUL ▸ hzU
  have hν := ConditionOnKernel.stationaryZero μ K h
  obtain ⟨g, hg, hge⟩ := sampling_recovers_label ν u hν.1 hν.2 S hS (b := 2) F hF hl
  have htest : MeasurableSet {p : Path (ProbabilityMeasure E) × Path E | F p.2 = g p.1} :=
    measurableSet_eq_fun (hF.comp measurable_snd) (hg.comp measurable_fst)
  have htr : ∀ᵐ p ∂M.map Y, F p.2 = g p.1 := by
    rw [← heq, ae_map_iff hJ.aemeasurable htest]
    exact hge
  rw [ae_map_iff hY.aemeasurable htest] at htr
  have htr' : F ∘ X =ᵐ[P] g ∘ K := htr
  change MeasurableSet[kernelField P K] s
  change MeasurableSet[observedField P K univ] s
  rw [fullField]
  refine ⟨K ⁻¹' (g ⁻¹' {1}), ⟨g ⁻¹' {1}, hg (measurableSet_singleton _), rfl⟩, ?_⟩
  filter_upwards [hfF.trans htr'] with x hx
  change (x ∈ s) = (g (K x) ∈ ({1} : Set (Fin 2)))
  rw [← show f x = g (K x) from hx]
  by_cases hxs : x ∈ s <;> simp [f, hxs]

end
end ComplexShiftLimits.RecoverPinsker
