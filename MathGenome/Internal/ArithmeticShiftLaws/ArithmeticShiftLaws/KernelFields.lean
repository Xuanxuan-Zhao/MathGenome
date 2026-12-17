import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Projections
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Recovery
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.KernelFields

open KernelFieldsSpecs
set_option linter.style.haveILetI false
open private completed_mono completed_idem observed_le_completion measurable_probEval
  conditionalLaw_map map_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private conditionalCongr observed_all transportLaw measurableFiniteProduct from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private observed_mono from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPast
open private finiteVersion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPinsker
open private translate measurePreserving_translate from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

theorem jointRecovery : JointRecovery := ComplexShiftLimits.Recovery.recovery

theorem atomicEntropyValues : AtomicEntropyValues :=
  ComplexShiftLimits.AtomicEntropy.shannonAtoms

theorem kernelDetermination : KernelDetermination := by
  intro Ω E _ _ P C hc hg hp p q he
  letI : Countable C := hc.to_subtype
  have hh : ∀ᵐ x ∂P, ∀ (j : ℤ) (s : C), (p x j : Measure E) s = (q x j : Measure E) s :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun s : C => he j s s.property
  filter_upwards [hh] with x hx
  funext j
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_generate_finite C hg.symm hp (fun s hs => hx j ⟨s, hs⟩) (by simp)

theorem observedUniqueness : ObservedUniqueness := by
  intro E _ _ ν k l Q hk hl
  apply ae_all_iff.2 ?_ |>.mono (fun _ h => funext h)
  intro j
  exact RecoveryBridge.conditionalLawUnique ν _ (observed_le_completion measurable_id _)
    _ _ _ (hk j) (hl j)

section Pullback

variable {Ω Δ : Type*} [mΩ : MeasurableSpace Ω] [mΔ : MeasurableSpace Δ]
  {P : Measure Ω} {Q : Measure Δ} {X : Ω → Δ}

private theorem preservingCompletion (hX : MeasurePreserving X P Q) :
    @MeasurePreserving (NullMeasurableSpace Ω P) (NullMeasurableSpace Δ Q) _ _
      X P.completion Q.completion := by
  let Xc : NullMeasurableSpace Ω P → NullMeasurableSpace Δ Q := X
  change MeasurePreserving Xc P.completion Q.completion
  have hm : Measurable Xc :=
    fun _ hs => NullMeasurableSet.preimage hs hX.quasiMeasurePreserving
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs]
  exact hX.measure_preimage hs

private abbrev liftField (P : Measure Ω) (X : Ω → Δ) (G : MeasurableSpace Δ) :=
  completedField P (G.comap X)

private theorem preimage_lift (_hX : MeasurePreserving X P Q) {G : MeasurableSpace Δ}
    {s : Set Δ} (hs : MeasurableSet[G] s) :
    MeasurableSet[liftField P X G] (X ⁻¹' s) :=
  le_eventuallyMeasurableSpace _ ⟨s, hs, rfl⟩

private theorem lift_complete (hX : MeasurePreserving X P Q) (G : MeasurableSpace Δ) :
    liftField P X (@completedField Δ mΔ Q G) = liftField P X G := by
  letI := mΔ
  apply le_antisymm
  · rintro s ⟨t, ⟨u, ⟨v, hv, huv⟩, rfl⟩, hst⟩
    exact ⟨X ⁻¹' v, ⟨v, hv, rfl⟩, hst.trans (hX.quasiMeasurePreserving.ae huv)⟩
  · exact completed_mono (MeasurableSpace.comap_mono le_eventuallyMeasurableSpace)

private theorem reflect_lift (hX : MeasurePreserving X P Q)
    {G : MeasurableSpace Δ} (hG : G ≤ @completedField Δ mΔ Q mΔ)
    {s : Set Δ} (hs : @NullMeasurableSet Δ mΔ s Q)
    (ht : MeasurableSet[liftField P X G] (X ⁻¹' s)) :
    MeasurableSet[@completedField Δ mΔ Q G] s := by
  letI := mΔ
  obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := ht
  refine ⟨t, ht, ?_⟩
  obtain ⟨s₀, hs₀, hs₁⟩ := hs
  obtain ⟨t₀, ht₀, ht₁⟩ := hG t ht
  have he' : X ⁻¹' s₀ =ᵐ[P] X ⁻¹' t₀ :=
    by
      filter_upwards [he, hX.quasiMeasurePreserving.ae hs₁,
        hX.quasiMeasurePreserving.ae ht₁] with x hx hxs hxt
      exact hxs.symm.trans (hx.trans hxt)
  have hset : MeasurableSet ({x : Δ | (x ∈ s₀) = (x ∈ t₀)}) := by
    have heq : {x | (x ∈ s₀) = (x ∈ t₀)} = (s₀ ∩ t₀) ∪ (s₀ᶜ ∩ t₀ᶜ) := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, eq_iff_iff]
      tauto
    rw [heq]
    exact (hs₀.inter ht₀).union (hs₀.compl.inter ht₀.compl)
  have hh : s₀ =ᵐ[Q] t₀ := by
    change ∀ᵐ x ∂Q, (x ∈ s₀) = (x ∈ t₀)
    rw [← hX.map_eq, ae_map_iff hX.measurable.aemeasurable hset]
    exact he'
  exact hs₁.trans (hh.trans ht₁.symm)

private theorem lift_observed {E : Type*} [MeasurableSpace E]
    (hX : MeasurePreserving X P Q) (Y : Δ → Path E) (I : Set ℤ) :
    liftField P X (observedField Q Y I) = observedField P (Y ∘ X) I := by
  unfold observedField
  rw [lift_complete hX]
  unfold liftField
  rw [MeasurableSpace.comap_comp]
  rfl

private theorem lift_kernel {E : Type*} [MeasurableSpace E]
    (hX : MeasurePreserving X P Q) {K : Ω → Path (ProbabilityMeasure E)}
    {k : Δ → Path (ProbabilityMeasure E)} (he : K =ᵐ[P] k ∘ X) :
    liftField P X (kernelField Q k) = kernelField P K := by
  rw [kernelField, lift_observed hX]
  apply le_antisymm <;> rintro s ⟨t, ⟨u, hu, rfl⟩, hs⟩
  · refine ⟨(fun x (i : (univ : Set ℤ)) => K x i) ⁻¹' u, ⟨u, hu, rfl⟩, hs.trans ?_⟩
    filter_upwards [he] with x hx
    change (_ ∈ u) = (_ ∈ u)
    simp only [hx, Function.comp_apply]
  · refine ⟨(fun x (i : (univ : Set ℤ)) => k (X x) i) ⁻¹' u, ⟨u, hu, rfl⟩, hs.trans ?_⟩
    filter_upwards [he] with x hx
    change (_ ∈ u) = (_ ∈ u)
    simp only [hx, Function.comp_apply]

private theorem descendLaw {B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    (hX : MeasurePreserving X P Q) {Y : Δ → Path B} (hY : Measurable Y) (I : Set ℤ)
    {Z : Δ → E} (hZ : Measurable Z) {k : Δ → ProbabilityMeasure E}
    (hk : NullMeasurable k Q)
    (h : IsConditionalLaw P (observedField P (Y ∘ X) I) (Z ∘ X) (k ∘ X)) :
    IsConditionalLaw Q (observedField Q Y I) Z k := by
  have hG := observed_le_completion (P := Q) hY I
  have hXc := preservingCompletion hX
  refine ⟨fun s hs => ?_, fun s hs t ht => ?_⟩
  · have hpre := h.1 hs
    rw [← lift_observed hX] at hpre
    exact (completed_idem Q _).le _ (reflect_lift hX hG (hk hs) hpre)
  · have hpre := preimage_lift hX ht
    rw [lift_observed hX] at hpre
    let Xc : NullMeasurableSpace Ω P → NullMeasurableSpace Δ Q := X
    have hm : MeasurePreserving Xc P.completion Q.completion := hXc
    have hke : Measurable (fun x : NullMeasurableSpace Δ Q => (k x : Measure E) s) :=
      measurable_probEval (hk : Measurable[@completedField Δ mΔ Q mΔ] k) hs
    exact (hm.setLIntegral_comp_preimage (hG t ht) hke).symm.trans
      ((h.2 s hs _ hpre).trans (hm.measure_preimage
        (((hG t ht).inter (hZ hs).nullMeasurableSet).nullMeasurableSet)))

end Pullback


private theorem singletonPast {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : RecoveryHypotheses μ K) (j : ℤ) :
    IsConditionalLaw (μ : Measure _) (observedField (μ : Measure _) (fun x i => (x i).2)
      {i | i < j}) (fun x => (x j).2) (fun x => K x j) := by
  classical
  let J : Finset ℤ := {j}
  let i : J := ⟨j, by simp [J]⟩
  have hJ : J.Nonempty := ⟨j, i.property⟩
  have hmin : J.min' hJ = j := by simp [J]
  have he (x : Path (A × E)) :
      (finiteKernelProduct K J x).map (Function.eval i) = K x j := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Measure.pi fun a : J => (K x a : Measure E)).map (Function.eval i) = _
    simp [Measure.pi_map_eval, i]
  have hp := (jointRecovery μ K h).2.2.2.2.2.1 J hJ
  rw [hmin] at hp
  simpa only [Function.comp_def, Function.eval, he, i] using
    conditionalLaw_map hp (measurable_pi_apply i)

theorem quantizedPrediction : QuantizedPrediction := by
  intro A E B _ _ _ _ _ _ _ μ K h b hb j a P Y F V R
  let C := NullMeasurableSpace (Path (A × E)) P
  have hR : IsProbabilityMeasure R := (completedLaw μ).property
  let G := observedField P Y {i | i < j}
  letI : MeasurableSpace (Path (A × E)) := MeasurableSpace.pi
  have hY : Measurable[MeasurableSpace.pi] Y := measurable_pi_iff.mpr fun i =>
    hb.comp (measurable_snd.comp (measurable_pi_apply i))
  have hF : ∀ n, F n ≤ (inferInstance : MeasurableSpace C) :=
    fun n => observed_le_completion hY _
  have hG : G ≤ (inferInstance : MeasurableSpace C) := observed_le_completion hY _
  have hmono : Monotone F := by
    intro n m hnm
    refine observed_mono (P := P) (Y := Y) ?_
    intro i hi
    change j - (n : ℤ) ≤ i ∧ i < j at hi
    change j - (m : ℤ) ≤ i ∧ i < j
    omega
  have hjoin : (⨆ n, F n) = G := by
    apply le_antisymm
    · exact iSup_le fun n => observed_mono (fun i hi => hi.2)
    · let F₀ (n : ℕ) := MeasurableSpace.comap
          (fun x (i : {i : ℤ | j - (n : ℤ) ≤ i ∧ i < j}) => Y x i) inferInstance
      change completedField P (MeasurableSpace.comap
        (fun x (i : {i : ℤ | i < j}) => Y x i) inferInstance) ≤ ⨆ n, completedField P (F₀ n)
      rw [show (⨆ n, completedField P (F₀ n)) = completedField P (⨆ n, F₀ n) from
        Projections.completedJoin P F₀]
      apply completed_mono
      apply Measurable.comap_le
      refine (@measurable_pi_iff (Path (A × E)) {i : ℤ | i < j} _ (⨆ n, F₀ n) _ _).mpr ?_
      intro i
      let n := (j - (i : ℤ)).natAbs
      let ii : {i : ℤ | j - (n : ℤ) ≤ i ∧ i < j} := ⟨i, by
        have hi := i.property
        change (i : ℤ) < j at hi
        dsimp [n]
        constructor <;> omega⟩
      have hm : Measurable[F₀ n] (fun x => Y x i) :=
        (measurable_pi_apply ii).comp (comap_measurable
          (fun x (i : {i : ℤ | j - (n : ℤ) ≤ i ∧ i < j}) => Y x i))
      exact hm.mono (le_iSup F₀ n) le_rfl
  let S : Set C := (fun x : C => Y x j) ⁻¹' {a}
  have hS : MeasurableSet S :=
    (((measurable_pi_apply j).comp hY) (measurableSet_singleton a)).nullMeasurableSet
  have hV : MemLp V 2 R := memLp_indicator_const (μ := R) 2 hS.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top R S))
  have hp := singletonPast μ K h j
  have hsub : G ≤ observedField P (fun x i => (x i).2) {i | i < j} := by
    apply completed_mono
    apply Measurable.comap_le
    let T (x : Path (A × E)) (i : {i : ℤ | i < j}) := (x i).2
    exact (@measurable_pi_iff (Path (A × E)) {i : ℤ | i < j} _
      (MeasurableSpace.comap T inferInstance) _ _).mpr fun i =>
      hb.comp ((measurable_pi_apply i).comp (comap_measurable T))
  let g (x : C) := (K x j : Measure E) (b ⁻¹' {a})
  let Gc : MeasurableSpace C := G
  letI : MeasurableSpace C := NullMeasurableSpace.instMeasurableSpace
  have hGc : Gc ≤ (inferInstance : MeasurableSpace C) := hG
  have hg : Measurable[Gc] g := by
    change Measurable[observedField P Y {i | i < j}]
      (fun x : Path (A × E) => (K x j : Measure E) (b ⁻¹' {a}))
    have hpast := ComplexShiftLimits.RecoverPast.finitePast μ K h b hb j
    simpa only [g, ProbabilityMeasure.toMeasure_map, Measure.map_apply hb
      (measurableSet_singleton a)] using @measurable_probEval _ _ (observedField P Y {i | i < j}) _ _ hpast _
        (measurableSet_singleton a)
  let W : C → ℝ≥0∞ := S.indicator 1
  have hW : Measurable W := measurable_const.indicator hS
  have hWfin : ∫⁻ x, W x ∂R ≠ ⊤ := by
    rw [show W = S.indicator 1 from rfl, lintegral_indicator_one hS]
    exact measure_ne_top R S
  have htrim : SigmaFinite (R.trim hGc) := (isFiniteMeasure_trim (μ := R) hGc).toSigmaFinite
  have he : g =ᵐ[R] R⁻[W | Gc] := by
    refine ae_eq_condLExp hGc R (hσ := htrim) W hg ?_
    intro t ht
    rw [show W = S.indicator 1 from rfl, setLIntegral_indicator hS]
    change (∫⁻ x in t, g x ∂R) = ∫⁻ _ in S ∩ t, (1 : ℝ≥0∞) ∂R
    rw [lintegral_const, Measure.restrict_apply_univ, one_mul, inter_comm S t]
    exact hp.2 _ (hb (measurableSet_singleton a)) t (hsub t ht)
  have hreal : (fun x => (g x).toReal) =ᵐ[R] R[V | Gc] := by
    have hWV : (fun x => (W x).toReal) = V := by
      funext x
      change (S.indicator (1 : C → ℝ≥0∞) x).toReal = S.indicator (fun _ => (1 : ℝ)) x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [← hWV]
    exact (he.fun_comp ENNReal.toReal).trans (toReal_condLExp Gc hW.aemeasurable hWfin)
  let Fc : ℕ → MeasurableSpace C := F
  have hjoinc : (⨆ n, Fc n) = Gc := hjoin
  have hl : Tendsto (fun n => eLpNorm (R[V | Fc n] - R[V | ⨆ j, Fc j]) 2 R)
      atTop (𝓝 0) := Projections.l2Convergence Fc V hF hmono hV
  rw [hjoinc] at hl
  have heq (n : ℕ) : eLpNorm (R[V | Fc n] - fun x => (g x).toReal) 2 R =
      eLpNorm (R[V | Fc n] - R[V | Gc]) 2 R :=
    eLpNorm_congr_ae (EventuallyEq.rfl.sub hreal)
  change Tendsto (fun n => eLpNorm (R[V | Fc n] - fun x => (g x).toReal) 2 R) atTop (𝓝 0)
  simpa only [← heq] using hl


private theorem pastVersion {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : RecoveryHypotheses μ K) (j : ℤ) :
    let X : Path (A × E) → Path E := fun x i => (x i).2
    let Q : Measure (Path E) := secondProcessMarginal μ
    ∃ k : Path E → ProbabilityMeasure E,
      Measurable[MeasurableSpace.comap
        (fun (x : Path E) (i : {i : ℤ | i < j}) => x i) inferInstance] k ∧
      ((fun x => K x j) =ᵐ[(μ : Measure (Path (A × E)))] k ∘ X) ∧
      IsConditionalLaw Q (observedField Q id {i | i < j}) (fun x => x j) k := by
  intro X Q
  let P : Measure (Path (A × E)) := μ
  have hX : Measurable X := measurable_pi_iff.mpr fun i =>
    measurable_snd.comp (measurable_pi_apply i)
  have hmp : MeasurePreserving X P Q := ⟨hX, rfl⟩
  let I : Set ℤ := {i | i < j}
  let r : ℤ → I := fun i => if hi : i < j then ⟨i, hi⟩ else ⟨j - 1, by show j-1 < j; omega⟩
  let T (x : Path E) (i : I) := x i
  let B (x : Path E) (i : ℤ) := T x (r i)
  let G := MeasurableSpace.comap T inferInstance
  letI : MeasurableSpace (Path E) := MeasurableSpace.pi
  have hB₀ : Measurable[G, MeasurableSpace.pi] B := (@measurable_pi_iff (Path E) ℤ _ G _ B).mpr fun i =>
    (measurable_pi_apply (r i)).comp (comap_measurable T)
  have hB : Measurable[MeasurableSpace.pi] B := measurable_pi_iff.mpr fun i =>
    measurable_pi_apply (r i : ℤ)
  have heq : MeasurableSpace.comap B MeasurableSpace.pi = G := by
    apply le_antisymm hB₀.comap_le
    apply Measurable.comap_le
    refine (@measurable_pi_iff (Path E) I _ (MeasurableSpace.comap B MeasurableSpace.pi) _ T).mpr ?_
    intro i
    have hi : r i = i := dite_eq_left i.property
    simpa only [Function.comp_def, B, hi] using
      (measurable_pi_apply (i : ℤ)).comp (comap_measurable B)
  have heQ : observedField Q B univ = observedField Q id I := by
    rw [observed_all, heq]
    rfl
  have heP : observedField P (B ∘ X) univ = observedField P X I := by
    rw [← lift_observed hmp, heQ, lift_observed hmp]
    rfl
  obtain ⟨l, hl, hlaw⟩ := RecoveryBridge.siteVersions (secondProcessMarginal μ) B id hB measurable_id
  let k (x : Path E) := l (B x) j
  have hk : Measurable[G] k := (measurable_pi_apply j).comp (hl.comp hB₀)
  have hq := hlaw j
  have hp := (transportLaw hmp hB (measurable_pi_apply j) hq.1).mpr hq
  rw [heP] at hp
  rw [heQ] at hq
  exact ⟨k, hk, RecoveryBridge.conditionalLawUnique μ _
    (observed_le_completion hX I) _ _ _ (singletonPast μ K h j) hp, hq⟩

private theorem descendIntersection {A E ι : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (P : Measure (Path (A × E))) (Q : Measure (Path E))
    {X : Path (A × E) → Path E} (hX : MeasurePreserving X P Q)
    {K : Path (A × E) → Path (ProbabilityMeasure E)}
    {k : Path E → Path (ProbabilityMeasure E)} (hk : Measurable k)
    (he : K =ᵐ[P] k ∘ X) (I : ι → Set ℤ) [Nonempty ι]
    (h : kernelField P K = ⨅ n, observedField P X (I n)) :
    kernelField Q k = ⨅ n, observedField Q id (I n) := by
  have hK := lift_kernel hX he
  apply le_antisymm
  · intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    have hh := preimage_lift hX hs
    rw [hK, h] at hh
    have hn := iInf_le (fun n => observedField P X (I n)) n _ hh
    have hl := lift_observed hX id (I n)
    change liftField P X (observedField Q id (I n)) = observedField P X (I n) at hl
    rw [← hl] at hn
    exact (completed_idem Q _).le _ (reflect_lift hX
      (observed_le_completion measurable_id _) (observed_le_completion hk _ s hs) hn)
  · intro s hs
    have hs' (n : ι) := iInf_le (fun n => observedField Q id (I n)) n _ hs
    have hh : MeasurableSet[⨅ n, observedField P X (I n)] (X ⁻¹' s) := by
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro n
      have hn := preimage_lift hX (hs' n)
      rw [lift_observed hX] at hn
      exact hn
    rw [← h, ← hK] at hh
    exact (completed_idem Q _).le _ (reflect_lift hX (observed_le_completion hk _)
      (observed_le_completion measurable_id _ s (hs' (Classical.choice ‹Nonempty ι›))) hh)


private theorem comapCompleted {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {T S : Ω → Ω} (hT : QuasiMeasurePreserving T P P)
    (hS : QuasiMeasurePreserving S P P) (hST : Function.LeftInverse S T)
    (hTS : Function.RightInverse S T) (G : MeasurableSpace Ω) :
    (@completedField Ω m P G).comap T = @completedField Ω m P (G.comap T) := by
  letI := m
  apply le_antisymm
  · rintro s ⟨t, ⟨u, hu, htu⟩, rfl⟩
    exact ⟨T ⁻¹' u, ⟨u, hu, rfl⟩, hT.ae htu⟩
  · rintro s ⟨_, ⟨t, ht, rfl⟩, hs⟩
    have hf : S ⁻¹' s =ᵐ[P] t := by
      filter_upwards [hS.ae hs] with x hx
      change (S x ∈ s) = (x ∈ t)
      simpa only [mem_preimage, hTS x] using hx
    exact ⟨S ⁻¹' s, ⟨t, ht, hf⟩, by ext x; simp [hST x]⟩

private theorem prevShift {E : Type*} (x : Path E) : translate (-1) (shift x) = x := by
  funext i
  change x (i + -1 + 1) = x i
  congr 1
  omega

private theorem shiftPrev {E : Type*} (x : Path E) : shift (translate (-1) x) = x := by
  funext i
  change x (i + 1 + -1) = x i
  congr 1
  omega

open ShiftLimits.EntropySpec (pathCoding)

private theorem entropyOfLift {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {μ : ProcessLaw A} {ν : ProcessLaw E} {X : Path A → Path E}
    (hX : MeasurePreserving X (μ : Measure _) (ν : Measure _))
    (hμ : Stationary μ)
    (hcomm : ∀ x i, X (translate i x) = translate i (X x))
    (G : MeasurableSpace (Path E))
    (hG : G ≤ @completedField (Path E) MeasurableSpace.pi
      (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi ν) MeasurableSpace.pi) :
    FieldHasZeroEntropy μ (liftField (μ : Measure _) X G) ↔ FieldHasZeroEntropy ν G := by
  letI : MeasurableSpace (Path E) := MeasurableSpace.pi
  let P : Measure (Path A) := μ
  let Q : @Measure (Path E) MeasurableSpace.pi := @ProbabilityMeasure.toMeasure _ MeasurableSpace.pi ν
  let Xc : NullMeasurableSpace (Path A) P → NullMeasurableSpace (Path E) Q := X
  have hm : @MeasurePreserving (NullMeasurableSpace (Path A) P)
      (NullMeasurableSpace (Path E) Q) _ _ Xc P.completion Q.completion :=
    @preservingCompletion (Path A) (Path E) MeasurableSpace.pi MeasurableSpace.pi P Q X hX
  have codeMap {b : ℕ+} {g : Path E → Fin (b : ℕ)} (hg : Measurable[G] g) :
      (completedLaw μ).map (pathCoding (g ∘ X)) = (completedLaw ν).map (pathCoding g) := by
    let gc : NullMeasurableSpace (Path E) Q → Path (Fin (b : ℕ)) := pathCoding g
    have hgc : Measurable gc := by
      apply measurable_pi_iff.mpr
      intro i
      exact (hg.mono hG le_rfl).comp
        (preservingCompletion (measurePreserving_translate ν
          ((ShiftLimits.stationary_iff_measurePreserving ν).2
            (hX.of_semiconj ((ShiftLimits.stationary_iff_measurePreserving μ).1 hμ)
              (fun x => hcomm x 1) ShiftLimits.measurable_shift)) i)).measurable
    let pc : NullMeasurableSpace (Path A) P → Path (Fin (b : ℕ)) := pathCoding (g ∘ X)
    apply ProbabilityMeasure.toMeasure_injective
    change P.completion.map pc = Q.completion.map gc
    rw [← hm.map_eq, Measure.map_map hgc hm.measurable]
    congr 1
    funext x i
    exact congrArg g (hcomm x i)
  constructor
  · intro h b g hg
    rw [← codeMap hg]
    exact h b (g ∘ X) fun s hs => preimage_lift hX (hg hs)
  · intro h b f hf
    obtain ⟨g, hg, hfg⟩ := @finiteVersion (Path A) (Path E) (Fin (b : ℕ)) _ G _ _ _ _
      P X f hf
    have hc : (pathCoding f : NullMeasurableSpace (Path A) P → _) =ᵐ[P.completion]
        pathCoding (g ∘ X) := by
      change ∀ᵐ x ∂P, pathCoding f x = pathCoding (g ∘ X) x
      filter_upwards [ae_all_iff.mpr fun i : ℤ =>
        (measurePreserving_translate μ hμ i).quasiMeasurePreserving.ae_eq_comp hfg] with x hx
      exact funext hx
    rw [show (completedLaw μ).map (pathCoding f) =
        (completedLaw μ).map (pathCoding (g ∘ X)) from
      ProbabilityMeasure.toMeasure_injective (Measure.map_congr hc), codeMap hg]
    exact h b g hg

private theorem observedPinsker {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {μ : ProcessLaw A} {ν : ProcessLaw E} {X : Path A → Path E}
    (hX : MeasurePreserving X (μ : Measure _) (ν : Measure _))
    (hμ : Stationary μ) (hcomm : ∀ x i, X (translate i x) = translate i (X x))
    (G : MeasurableSpace (Path E))
    (hG : G ≤ @completedField (Path E) MeasurableSpace.pi
      (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi ν) MeasurableSpace.pi)
    (hGc : @completedField (Path E) MeasurableSpace.pi
      (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi ν) G = G)
    (h : IsPinskerField μ (MeasurableSpace.comap X MeasurableSpace.pi)
      (liftField (μ : Measure _) X G)) :
    IsPinskerField ν MeasurableSpace.pi G := by
  letI : MeasurableSpace (Path E) := MeasurableSpace.pi
  let P : Measure (Path A) := μ
  let Q : @Measure (Path E) MeasurableSpace.pi := @ProbabilityMeasure.toMeasure _ MeasurableSpace.pi ν
  have hν : Stationary ν := (ShiftLimits.stationary_iff_measurePreserving ν).2
    (hX.of_semiconj ((ShiftLimits.stationary_iff_measurePreserving μ).1 hμ)
      (fun x => hcomm x 1) ShiftLimits.measurable_shift)
  have comm (H : MeasurableSpace (Path E)) :
      (liftField P X H).comap shift = liftField P X (H.comap shift) := by
    unfold liftField
    rw [comapCompleted ((ShiftLimits.stationary_iff_measurePreserving μ).1 hμ).quasiMeasurePreserving
      (measurePreserving_translate μ hμ (-1)).quasiMeasurePreserving prevShift shiftPrev,
      MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    congr 1
    exact congrArg (H.comap) (funext fun x => hcomm x 1)
  have satShift : completedField Q (G.comap shift) = G.comap shift := by
    rw [← comapCompleted ((ShiftLimits.stationary_iff_measurePreserving ν).1 hν).quasiMeasurePreserving
      (measurePreserving_translate ν hν (-1)).quasiMeasurePreserving prevShift shiftPrev, hGc]
  have leShift : G.comap shift ≤ completedField Q MeasurableSpace.pi := by
    rintro s ⟨t, ht, rfl⟩
    exact NullMeasurableSet.preimage (hG t ht)
      ((ShiftLimits.stationary_iff_measurePreserving ν).1 hν).quasiMeasurePreserving
  have eqLift : liftField P X (G.comap shift) = liftField P X G :=
    (comm G).symm.trans h.1.2.2.2.1
  have hinv : G.comap shift = G := by
    apply le_antisymm
    · intro s hs
      have ht := preimage_lift hX hs
      rw [eqLift] at ht
      exact hGc.le _ (reflect_lift hX hG (leShift s hs) ht)
    · intro s hs
      have ht := preimage_lift hX hs
      rw [← eqLift] at ht
      exact satShift.le _ (reflect_lift hX leShift (hG s hs) ht)
  refine ⟨⟨hG, hG, hGc, hinv, (entropyOfLift hX hμ hcomm G hG).mp h.1.2.2.2.2⟩, ?_⟩
  intro H hH
  letI : MeasurableSpace (Path E) := MeasurableSpace.pi
  have hHlift : liftField P X H ≤ completedField P (MeasurableSpace.comap X MeasurableSpace.pi) := by
    have hh : liftField P X H ≤ liftField P X (completedField Q MeasurableSpace.pi) :=
      completed_mono (P := P) (MeasurableSpace.comap_mono (g := X) hH.1)
    exact hh.trans (lift_complete hX _).le
  have hzero : IsZeroEntropyFactor μ (MeasurableSpace.comap X MeasurableSpace.pi)
      (liftField P X H) :=
    ⟨hHlift, hHlift.trans (completed_mono hX.measurable.comap_le), completed_idem P _,
      (comm H).trans (congrArg (liftField P X) hH.2.2.2.1),
      (entropyOfLift hX hμ hcomm H hH.2.1).mpr hH.2.2.2.2⟩
  intro s hs
  exact hGc.le _ (reflect_lift hX hG (hH.2.1 s hs) (h.2 _ hzero _ (preimage_lift hX hs)))


theorem observedRecovery : ObservedRecovery := by
  intro A E _ _ _ _ μ K h X
  let ν := secondProcessMarginal μ
  let Q : Measure (Path E) := ν
  let P : Measure (Path (A × E)) := μ
  have hX : Measurable X := measurable_pi_iff.mpr fun i =>
    measurable_snd.comp (measurable_pi_apply i)
  have hmp : MeasurePreserving X P Q := ⟨hX, rfl⟩
  choose l hl he hsite using pastVersion μ K h
  let k (x : Path E) (j : ℤ) := l j x
  have hK : K =ᵐ[P] k ∘ X := (ae_all_iff.mpr he).mono fun _ hx => funext hx
  have hk : Measurable k :=
    measurable_pi_iff.mpr fun j => (hl j).mono
      ((measurable_pi_iff.mpr fun i : {i : ℤ | i < j} => measurable_pi_apply (i : ℤ)).comap_le)
      le_rfl
  obtain ⟨hp, hf, ht, hpin, hout, hbefore, hent⟩ := jointRecovery μ K h
  have hpin' : IsPinskerField ν MeasurableSpace.pi (kernelField Q k) := by
    apply observedPinsker hmp h.1 (fun _ _ => rfl) _
      (observed_le_completion hk _) (completed_idem Q _)
    change IsPinskerField μ (MeasurableSpace.comap X MeasurableSpace.pi)
      (liftField P X (kernelField Q k))
    exact (lift_kernel hmp hK).symm ▸ hpin
  have hblock (J : Finset ℤ) (I : Set ℤ)
      (hJ : IsConditionalLaw P (observedField P X I) (fun x (i : J) => X x i)
        (finiteKernelProduct K J)) :
      IsConditionalLaw Q (observedField Q id I) (fun x (i : J) => x i)
        (finiteKernelProduct k J) := by
    apply descendLaw (Z := fun (x : Path E) (i : J) => x i) hmp measurable_id I
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℤ))
      (measurableFiniteProduct hk J).nullMeasurable
    apply conditionalCongr hJ
    filter_upwards [hK] with x hx
    change finiteKernelProduct K J x = finiteKernelProduct k J (X x)
    exact congrArg (fun Kx : Path (ProbabilityMeasure E) =>
      finiteKernelProduct (fun _ : Unit => Kx) J ()) hx
  refine ⟨k, hK, hl, descendIntersection P Q hmp hk hK
    (fun n : ℕ+ => {i | i ≤ -((n : ℕ) : ℤ)}) hp,
    descendIntersection P Q hmp hk hK (fun n : ℕ+ => {i | ((n : ℕ) : ℤ) ≤ i}) hf,
    descendIntersection P Q hmp hk hK (fun n : ℕ+ => {i : ℤ | (n : ℕ) ≤ i.natAbs}) ht,
    hpin', hsite, fun J => hblock J _ (hout J), fun J hJ => hblock J _ (hbefore J hJ), ?_⟩
  let f (x : Path E) := atomicEntropy (k x 0)
  have hfm : Measurable f := ComplexShiftLimits.AtomicEntropy.measurableInLaw.comp
    ((measurable_pi_apply (0 : ℤ)).comp hk)
  exact hent.trans ((lintegral_congr_ae (show
    (fun x : NullMeasurableSpace (Path (A × E)) P => atomicEntropy (K x 0)) =ᵐ[P.completion]
      fun x => f (X x) from hK.fun_comp (fun z => atomicEntropy (z 0)))).trans
      (((preservingCompletion hmp).lintegral_comp (hfm.mono le_eventuallyMeasurableSpace le_rfl)).trans
        ((show @MeasurePreserving (NullMeasurableSpace (Path E) Q) (Path E)
          _ MeasurableSpace.pi id Q.completion Q from ⟨fun _ hs => hs.nullMeasurableSet,
            (map_completion Q measurable_id).trans Measure.map_id⟩).lintegral_comp hfm)))


private theorem liftIntersection {Ω E ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [Nonempty ι]
    {P : Measure Ω} {Q : Measure (Path E)} {X : Ω → Path E}
    (hX : MeasurePreserving X P Q) (I : ι → Set ℤ) :
    liftField P X (⨅ n, observedField Q id (I n)) = ⨅ n, observedField P X (I n) := by
  let G (n : ι) := observedField Q (id : Path E → Path E) (I n)
  have he (n : ι) : liftField P X (G n) = observedField P X (I n) :=
    lift_observed hX id (I n)
  apply le_antisymm
  · refine le_iInf fun n => ?_
    exact (completed_mono (MeasurableSpace.comap_mono (iInf_le G n))).trans (he n).le
  · intro s hs
    have hv (n : ι) : MeasurableSet[liftField P X (G n)] s :=
      (he n).ge _ ((MeasurableSpace.measurableSet_iInf.mp hs) n)
    obtain ⟨_, ⟨t, ht, rfl⟩, hst⟩ := hv (Classical.choice ‹Nonempty ι›)
    have ht₀ : NullMeasurableSet t Q := observed_le_completion measurable_id _ t ht
    refine ⟨X ⁻¹' t, ⟨t, MeasurableSpace.measurableSet_iInf.mpr (fun n => ?_), rfl⟩, hst⟩
    have htn : MeasurableSet[liftField P X (G n)] (X ⁻¹' t) :=
      EventuallyMeasurableSet.congr (hv n) hst.symm
    exact (completed_idem Q _).le _ (reflect_lift hX
      (observed_le_completion measurable_id (I n)) ht₀ htn)

private theorem pullbackLaw {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace E] {P : Measure Ω} {Q : Measure (Path D)} {X : Ω → Path D}
    (hX : MeasurePreserving X P Q) (I : Set ℤ)
    {Y : Path D → E} (hY : Measurable Y)
    {p : Path D → ProbabilityMeasure E}
    (h : IsConditionalLaw Q (observedField Q id I) Y p) :
    IsConditionalLaw P (observedField P X I) (Y ∘ X) (p ∘ X) := by
  have hG := observed_le_completion (P := Q) (D := D) measurable_id I
  have he := lift_observed hX (id : Path D → Path D) I
  have hm := preservingCompletion hX
  refine ⟨fun s hs => he.le _ (preimage_lift hX (h.1 hs)), fun s hs t ht => ?_⟩
  have ht' : MeasurableSet[liftField P X (observedField Q id I)] t := he.ge _ ht
  obtain ⟨_, ⟨u, hu, rfl⟩, htu⟩ := ht'
  have hd : t =ᵐ[P.completion] X ⁻¹' u := htu
  have hp : Measurable (fun x : NullMeasurableSpace (Path D) Q => (p x : Measure E) s) :=
    @measurable_probEval _ _ (completedField Q MeasurableSpace.pi) _ _ (h.1.mono hG le_rfl) _ hs
  calc
    _ = ∫⁻ x in X ⁻¹' u, ((p ∘ X) x : Measure E) s ∂P.completion := by
      rw [Measure.restrict_congr_set hd]
    _ = ∫⁻ x in u, (p x : Measure E) s ∂Q.completion :=
      hm.setLIntegral_comp_preimage (hG u hu) hp
    _ = Q.completion (u ∩ Y ⁻¹' s) := h.2 s hs u hu
    _ = P.completion (X ⁻¹' u ∩ (Y ∘ X) ⁻¹' s) :=
      (hm.measure_preimage ((hG u hu).inter (hY hs).nullMeasurableSet).nullMeasurableSet).symm
    _ = _ := measure_congr (hd.symm.inter EventuallyEq.rfl)

theorem realizedRecovery : RealizedRecovery := by
  intro Ω A E _ _ _ _ _ p B X hB hX hstat hzero K P hprod
  let F (x : Ω) := pairPaths (B x) (X x)
  let μ := p.map F
  let Z (x : Path (A × E)) (i : ℤ) := (x i).2
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp hB).prodMk ((measurable_pi_apply i).comp hX)
  have hZ : Measurable Z :=
    measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
  have hmp : MeasurePreserving F P (μ : Measure (Path (A × E))) := ⟨hF, rfl⟩
  have hν : secondProcessMarginal μ = p.map X :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map hZ hF)
  obtain ⟨kB, _, heB, hrec⟩ :=
    (RecoveryBridge.realizationRecovery p B X hB hX K).mp ⟨hstat, hzero, hprod⟩
  obtain ⟨k, he, hobs⟩ := observedRecovery μ _ hrec
  have hK : K =ᵐ[P] k ∘ X := heB.trans (hmp.quasiMeasurePreserving.ae he)
  rw [hν] at hobs
  let Q : Measure (Path E) := p.map X
  have hm : MeasurePreserving X P Q := ⟨hX, rfl⟩
  have hfield := lift_kernel hm hK
  obtain ⟨hk', hp, hf, ht, _, hsite, hout, hbefore, hent⟩ := (show ObservedKernel (p.map X) k from hobs)
  have hk : Measurable k :=
    measurable_pi_iff.mpr fun j => (hk' j).mono
      ((measurable_pi_iff.mpr fun i : {i : ℤ | i < j} => measurable_pi_apply (i : ℤ)).comap_le)
      le_rfl
  have hblock (J : Finset ℤ) (I : Set ℤ)
      (hJ : IsConditionalLaw Q (observedField Q id I) (fun x (i : J) => x i)
        (finiteKernelProduct k J)) :
      IsConditionalLaw P (observedField P X I) (fun x (i : J) => X x i)
        (finiteKernelProduct K J) :=
    conditionalCongr (pullbackLaw hm I
      (measurable_pi_iff.mpr fun i : J => measurable_pi_apply (i : ℤ)) hJ)
      ((hK.fun_comp (finiteKernelProduct (id : Path (ProbabilityMeasure E) → _) J)).symm)
  refine ⟨k, hK, hobs, ?_, ?_, ?_, ?_,
    fun J => hblock J _ (hout J), fun J hJ => hblock J _ (hbefore J hJ), ?_⟩
  · exact hfield.symm.trans ((congrArg (liftField P X) hp).trans
      (liftIntersection hm (fun n : ℕ+ => {i | i ≤ -((n : ℕ) : ℤ)})))
  · exact hfield.symm.trans ((congrArg (liftField P X) hf).trans
      (liftIntersection hm (fun n : ℕ+ => {i | ((n : ℕ) : ℤ) ≤ i})))
  · exact hfield.symm.trans ((congrArg (liftField P X) ht).trans
      (liftIntersection hm (fun n : ℕ+ => {i : ℤ | (n : ℕ) ≤ i.natAbs})))
  · intro j
    exact conditionalCongr (pullbackLaw hm _ (measurable_pi_apply j) (hsite j))
      (hK.fun_comp (fun z => z j)).symm
  · let f (x : Path E) := atomicEntropy (k x 0)
    have hfm : Measurable f := ComplexShiftLimits.AtomicEntropy.measurableInLaw.comp
      ((measurable_pi_apply (0 : ℤ)).comp hk)
    have hid : @MeasurePreserving (NullMeasurableSpace (Path E) Q) (Path E)
        _ MeasurableSpace.pi id Q.completion Q :=
      ⟨fun _ hs => hs.nullMeasurableSet, (map_completion Q measurable_id).trans Measure.map_id⟩
    have hc : (fun x : NullMeasurableSpace Ω P => atomicEntropy (K x 0)) =ᵐ[P.completion]
        fun x => f (X x) := hK.fun_comp fun z => atomicEntropy (z 0)
    exact hent.trans ((hid.lintegral_comp hfm).symm.trans
      (((preservingCompletion hm).lintegral_comp (hfm.mono le_eventuallyMeasurableSpace le_rfl)).symm.trans
        (lintegral_congr_ae hc).symm))

end ArithmeticShiftLaws.KernelFields
