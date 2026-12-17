import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RecoverPast
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal Topology
open ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec
open OrdinaryV89.ApEntropyDefsSpec (conditionalLaw)

namespace ComplexShiftLimits.RecoverPast

noncomputable section

open private completed_mono completed_idem measurable_probEval measurable_kernel
  kernel_equivariant_translate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private translate measurePreserving_translate letterEntropy_map letterEntropy_comp_le from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private Sample sampleSpace sampleMeasure labels measurable_labels
  siteField fullField outsideField siteField_le kernelField_le outsideField_le
  kernelMass sitePosterior conditionalEntropy_pullback preserving_probMap
  probMap_comp measurable_symbolCoding stationary_of_sample from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

private theorem measurable_completed {Ω D : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} {G : MeasurableSpace Ω} {f : Ω → D}
    (hf : Measurable[G] f) : Measurable[@completedField Ω mΩ P G] f :=
  hf.mono (fun _ hs => ⟨_, hs, EventuallyEq.rfl⟩) le_rfl

private theorem completed_congr {Ω D : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} {G : MeasurableSpace Ω} {f g : Ω → D}
    (hf : Measurable[@completedField Ω mΩ P G] f) (he : f =ᵐ[P] g) :
    Measurable[@completedField Ω mΩ P G] g :=
  EventuallyMeasurable.congr (m := G) hf he.symm

private theorem observed_mono {Ω D : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} {Y : Ω → Path D} {I J : Set ℤ} (h : I ⊆ J) :
    observedField P Y I ≤ observedField P Y J := by
  apply completed_mono
  let G := MeasurableSpace.comap (fun x (i : J) => Y x i) inferInstance
  have hm : Measurable[G] (fun x (i : I) => Y x i) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (⟨i, h i.property⟩ : J)).comp
      (comap_measurable (fun x (i : J) => Y x i))
  exact hm.comap_le

private theorem observed_le_of_sites {Ω D : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} {Y : Ω → Path D} {I : Set ℤ} {G : MeasurableSpace Ω}
    (hG : @completedField Ω mΩ P G = G) (h : ∀ i ∈ I, Measurable[G] (fun x => Y x i)) :
    @observedField Ω D mΩ _ P Y I ≤ G := by
  have hm : Measurable[G] (fun x (i : I) => Y x i) :=
    measurable_pi_iff.mpr fun i => h i i.property
  exact (@completed_mono Ω mΩ P _ G hm.comap_le).trans (le_of_eq hG)

private theorem measurable_site {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} {Y : Ω → Path D} {I : Set ℤ} {i : ℤ} (hi : i ∈ I) :
    Measurable[observedField P Y I] (fun x => Y x i) :=
  measurable_completed ((measurable_pi_apply (⟨i, hi⟩ : I)).comp
    (comap_measurable (fun x (i : I) => Y x i)))

private theorem observed_comp {Ω Ω' D : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace D] {P : Measure Ω} {Q : Measure Ω'} {T : Ω → Ω'}
    (hT : QuasiMeasurePreserving T P Q) {Y : Ω' → Path D} {Z : Ω → Path D}
    {I J : Set ℤ} (r : I → J) (he : ∀ x (i : I), Y (T x) i = Z x (r i)) :
    Measurable[observedField P Z J, observedField Q Y I] T := by
  intro s hs
  obtain ⟨s₀, ⟨u, hu, rfl⟩, hsu⟩ := hs
  refine ⟨_, ⟨(fun z : J → D => fun i : I => z (r i)) ⁻¹' u,
    (measurable_pi_iff.mpr fun i : I => measurable_pi_apply (r i)) hu, ?_⟩, hT.ae hsu⟩
  ext x
  change (fun i : I => Z x (r i)) ∈ u ↔ (fun i : I => Y (T x) i) ∈ u
  rw [show (fun i : I => Y (T x) i) = (fun i : I => Z x (r i)) from funext (he x)]

private theorem map_mass_measurable {Ω B : Type*} {G : MeasurableSpace Ω}
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (q : Ω → ProbabilityMeasure B)
    (h : ∀ a : B, Measurable[G] (fun x => (q x : Measure B) {a})) :
    Measurable[G] q := by
  let _ := G
  apply Measurable.subtype_mk
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  classical
  have he (x : Ω) : (q x : Measure B) s = ∑' a : s, (q x : Measure B) {a.1} :=
    (tsum_measure_preimage_singleton (to_countable s)
      (fun a _ => measurableSet_singleton a) (μ := (q x : Measure B))
      (f := id)).symm
  change Measurable[G] (fun x => (q x : Measure B) s)
  simp only [he]
  exact Measurable.tsum fun a => h a

section Finite

variable {A E B : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (b : E → B)

private abbrev quantizedField (I : Set ℤ) : MeasurableSpace (Sample μ) :=
  @observedField (Path (A × E)) B MeasurableSpace.pi _ (μ : Measure _) (labels μ b) I

omit [StandardBorelSpace A] [StandardBorelSpace E] [MeasurableSingletonClass B] [Finite B] in
private theorem quantizedField_le (hb : Measurable b) (I : Set ℤ) :
    quantizedField μ b I ≤ outsideField μ I := by
  let P : Measure (Path (A × E)) := μ
  apply observed_le_of_sites (P := P) (completed_idem P _)
  exact fun i hi => hb.comp (measurable_site (P := P)
    (Y := fun (x : Path (A × E)) i => (x i).2) hi)

private theorem finiteFromEntropy (h : RecoveryHypotheses μ K) (hb : Measurable b)
    (I : Set ℤ) (hI : 0 ∉ I)
    (heq : conditionalEntropyBits (m := sampleSpace μ) (sampleMeasure μ)
      (fullField μ K ⊔ quantizedField μ b I) (fun x => labels μ b x 0) =
      conditionalEntropyBits (m := sampleSpace μ) (sampleMeasure μ)
        (quantizedField μ b I) (fun x => labels μ b x 0)) :
    Measurable[quantizedField μ b I]
      (fun x => (K x 0).map b) := by
  let P : Measure (Path (A × E)) := μ
  let G := quantizedField μ b I
  have hGout := quantizedField_le μ b hb I
  let _ : MeasurableSpace (Sample μ) := sampleSpace μ
  have hG := hGout.trans (outsideField_le μ I)
  have hFG : fullField μ K ⊔ G ≤ sampleSpace μ := sup_le (kernelField_le μ K h) hG
  let y : Sample μ → B := fun x => labels μ b x 0
  have hy : Measurable y := (measurable_pi_apply 0).comp (measurable_labels μ b hb)
  have hp := (EntropyFacts.conditioningEquality (sampleMeasure μ)
    (show G ≤ fullField μ K ⊔ G from le_sup_right) hFG hy).mp heq
  have hmass := sitePosterior μ K b h hb 0 I hI
    ((siteField_le μ K 0).trans le_sup_left) (sup_le_sup_left hGout _)
  have he := hp.symm.trans hmass
  change Measurable[G] (fun x => (K x 0).map b)
  apply map_mass_measurable
  intro a
  have hc := (OrdinaryV89.conditionalLaw_measurable (m := sampleSpace μ) (sampleMeasure μ) G y a).ennreal_ofReal
  apply completed_congr (G := MeasurableSpace.comap (fun x (i : I) => labels μ b x i)
    inferInstance) (P := P) hc
  change ∀ᵐ x ∂sampleMeasure μ, _ = _
  filter_upwards [he] with x hx
  change ENNReal.ofReal (conditionalLaw (m := sampleSpace μ) (sampleMeasure μ) G y x a) = _
  calc
    _ = ENNReal.ofReal (kernelMass μ K b x 0 a).toReal := congrArg _ (congrFun hx a)
    _ = kernelMass μ K b x 0 a := ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ = _ := (ProbabilityMeasure.map_apply' _ hb.aemeasurable (measurableSet_singleton a)).symm

private theorem finitePast_zero (h : RecoveryHypotheses μ K) (hb : Measurable b) :
    Measurable[quantizedField μ b {i | i < 0}] (fun x => (K x 0).map b) := by
  have hh := KernelEntropy.finiteEntropyIdentity μ K h b hb
  exact finiteFromEntropy μ K b h hb _ (by simp) (hh.2.2.symm.trans hh.1)

end Finite

theorem finitePast : Specs.FinitePast := by
  intro A E B _ _ _ _ _ _ _ μ K h b hb j
  have hm := finitePast_zero μ K b h hb
  have hT := measurePreserving_translate μ h.1 j
  have hcomp := hm.comp (observed_comp hT.quasiMeasurePreserving
    (Y := fun x i => b (x i).2) (Z := fun x i => b (x i).2)
    (I := {i | i < 0}) (J := {i | i < j})
    (fun i => ⟨i + j, by have := i.property; change (i : ℤ) < 0 at this; change (i : ℤ) + j < j; omega⟩)
    (fun _ _ => rfl))
  apply completed_congr hcomp
  filter_upwards [kernel_equivariant_translate μ K h] with x hx
  exact congrArg (fun z : Path (ProbabilityMeasure E) => (z 0).map b) (hx j) |>.trans
    (by change (K x (0 + j)).map b = _; rw [zero_add])

private theorem siteFromBinary {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)) (j : ℤ)
    (I : Set ℤ) (h : ∀ b : E → Bool, Measurable b →
      Measurable[quantizedField μ b I] (fun x => (K x j).map b)) :
    Measurable[observedField (μ : Measure (Path (A × E))) (fun x i => (x i).2) I]
      (fun x => K x j) := by
  let P : Measure (Path (A × E)) := μ
  let G := observedField P (fun x i => (x i).2) I
  change Measurable[G] _
  apply Measurable.subtype_mk
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  classical
  let b : E → Bool := fun e => decide (e ∈ s)
  have he : b ⁻¹' {true} = s := by ext x; simp [b]
  have hb : Measurable b := measurable_to_bool (he.symm ▸ hs)
  have hm := h b hb
  let _ : MeasurableSpace (Path (A × E)) := MeasurableSpace.pi
  have hle : observedField P (fun x i => b (x i).2) I ≤ G := by
    exact observed_le_of_sites (P := P) (completed_idem P _) fun i hi =>
      hb.comp (measurable_site (P := P) (Y := fun (x : Path (A × E)) i => (x i).2) hi)
  have hm' : Measurable[G] (fun x => (K x j).map b) := hm.mono hle le_rfl
  have hm'' := @measurable_probEval (Path (A × E)) Bool G _ _ hm' {true}
    (measurableSet_singleton true)
  have heval (x : Path (A × E)) : ((K x j).map b : Measure Bool) {true} =
      (K x j : Measure E) s := by
    rw [ProbabilityMeasure.map_apply' _ hb.aemeasurable (measurableSet_singleton _), he]
  change Measurable[G] (fun x => (K x j : Measure E) s)
  simpa only [heval] using hm''

theorem sitePast : Specs.SitePast := by
  intro A E _ _ _ _ μ K h j
  exact siteFromBinary μ K j _ fun b hb => finitePast μ K h b hb j

open private entropyRate_nonneg finiteRate_le_processEntropy from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy
open private stationary_map from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

theorem zeroEntropyPast : Specs.ZeroEntropyPast := by
  intro D _ ν hν hz j
  classical
  let P : Measure (Path D) := ν
  let G := observedField P (id : Path D → Path D) {i | i < j}
  change Measurable[G] (fun x : Path D => x j)
  intro s hs
  let q : D → Bool := fun d => decide (d ∈ s)
  have he : q ⁻¹' {true} = s := by ext x; simp [q]
  have hq : Measurable q := measurable_to_bool (he.symm ▸ hs)
  let _ : MeasurableSpace (Path D) := MeasurableSpace.pi
  let Y : Path D → Path Bool := ShiftLimits.EntropySpec.symbolCoding q
  have hY : Measurable Y := measurable_symbolCoding hq
  let νY := ν.map Y
  have hstatY : Stationary νY := stationary_map hν hY (Eventually.of_forall fun _ => rfl)
  have hh := finiteRate_le_processEntropy ν hq
  change ENNReal.ofReal (entropyRate νY) ≤ EntropySpec.processEntropy ν at hh
  rw [hz, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hh
  have hr : entropyRate νY = 0 := le_antisymm hh (entropyRate_nonneg νY)
  let L := ShiftLimits.PastRateSpec.pastField (A := Bool)
  have hL : L ≤ (MeasurableSpace.pi : MeasurableSpace (Path Bool)) :=
    iSup_le fun i => (measurable_pi_apply (i : ℤ)).comap_le
  let _ : MeasurableSpace (Path Bool) := MeasurableSpace.pi
  have hzero := (EntropyFacts.rateEqPast νY hstatY).symm.trans hr
  obtain ⟨R, hR, hReq⟩ := (EntropyFacts.zeroIffRecoverable (νY : Measure (Path Bool))
    hL (measurable_pi_apply 0)).mp hzero
  have hYj := (preserving_probMap ν hY).comp (measurePreserving_translate ν hν j)
  have hR' : Measurable[observedField (νY : Measure (Path Bool)) (id : Path Bool → Path Bool)
      {i | i < 0}] R := by
    apply measurable_completed
    convert hR using 1
    simp only [L, ShiftLimits.PastRateSpec.pastField, MeasurableSpace.pi,
      MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  have hrj : Measurable[G] (R ∘ (Y ∘ translate j)) :=
    hR'.comp (observed_comp hYj.quasiMeasurePreserving
      (Y := (id : Path Bool → Path Bool)) (Z := fun x i => q (x i))
      (I := {i | i < 0}) (J := {i | i < j})
      (fun i => ⟨i + j, by have := i.property; change (i : ℤ) < 0 at this
                           change (i : ℤ) + j < j; omega⟩)
      (fun _ _ => rfl)) |>.mono
        (observed_le_of_sites (P := P) (completed_idem P _) fun i hi =>
          hq.comp (measurable_site (Y := (id : Path D → Path D)) hi)) le_rfl
  have hqj : Measurable[G] (fun x : Path D => q (x j)) := by
    apply completed_congr hrj
    filter_upwards [hYj.quasiMeasurePreserving.ae hReq] with x hx
    change R (Y (translate j x)) = q (x j)
    exact hx.trans (congrArg (fun i => q (x i)) (zero_add j))
  have hsets : (fun x : Path D => q (x j)) ⁻¹' {true} = (fun x : Path D => x j) ⁻¹' s := by
    change (fun x : Path D => x j) ⁻¹' (q ⁻¹' {true}) = _
    rw [he]
  exact hsets ▸ hqj (measurableSet_singleton true)

private def reversePath {D : Type*} (x : Path D) : Path D := fun i => x (-i)

private theorem measurable_reverse {D : Type*} [MeasurableSpace D] :
    Measurable (reversePath : Path D → Path D) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (-i)

private theorem stationary_reverse {D : Type*} [MeasurableSpace D]
    (ν : ProcessLaw D) (hν : Stationary ν) : Stationary (ν.map reversePath) := by
  apply stationary_of_sample (measurePreserving_translate ν hν (-1)) measurable_reverse
  exact Eventually.of_forall fun x => funext fun i =>
    congrArg x (show -i + (-1) = -(i + 1) by omega)

private theorem block_reverse {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B]
    [Finite B] (ν : ProcessLaw B) (hν : Stationary ν) (n : ℕ) :
    ShiftLimits.letterEntropyBits (ν.map reversePath : Measure (Path B)) (word n) =
      ShiftLimits.letterEntropyBits (ν : Measure (Path B)) (word n) := by
  let R : (Fin n → B) → Fin n → B := fun w i => w i.rev
  let T := translate (1 - (n : ℤ)) (A := B)
  let W := word n ∘ T
  have he : word n ∘ reversePath = R ∘ W := by
    funext x i
    change x (-((i : ℕ) : ℤ)) = x (((i.rev : Fin n) : ℕ) + (1 - (n : ℤ)))
    congr 1
    have hi := i.isLt
    simp only [Fin.val_rev]
    omega
  have hT := measurePreserving_translate ν hν (1 - (n : ℤ))
  have hW : Measurable W := (ShiftLimits.measurable_word n).comp hT.measurable
  have hRm : Measurable R := measurable_pi_iff.mpr fun i => measurable_pi_apply i.rev
  have hRR : R ∘ (R ∘ W) = W := by funext x i; simp [R, Function.comp_def]
  have hle := letterEntropy_comp_le (ν : Measure (Path B)) (hRm.comp hW) R
  rw [hRR] at hle
  calc
    _ = ShiftLimits.letterEntropyBits (ν : Measure (Path B)) (word n ∘ reversePath) :=
      (letterEntropy_map (preserving_probMap ν measurable_reverse) (ShiftLimits.measurable_word n)).symm
    _ = ShiftLimits.letterEntropyBits (ν : Measure (Path B)) (R ∘ W) :=
      congrArg (ShiftLimits.letterEntropyBits (ν : Measure (Path B))) he
    _ = ShiftLimits.letterEntropyBits (ν : Measure (Path B)) W :=
      le_antisymm (letterEntropy_comp_le (ν : Measure (Path B)) hW R) hle
    _ = _ := letterEntropy_map hT (ShiftLimits.measurable_word n)

private theorem rate_reverse {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B]
    [Finite B] (ν : ProcessLaw B) (hν : Stationary ν) :
    ShiftLimits.EntropySpec.entropyRate (ν.map reversePath) = ShiftLimits.EntropySpec.entropyRate ν := by
  unfold ShiftLimits.EntropySpec.entropyRate
  refine congrArg iInf (funext fun n => ?_)
  exact congrArg (fun r : ℝ => r / ((n : ℕ) : ℝ)) (block_reverse ν hν n)

private theorem processEntropy_reverse {D : Type*} [MeasurableSpace D]
    (ν : ProcessLaw D) (hν : Stationary ν) :
    ShiftLimits.EntropySpec.processEntropy (ν.map reversePath) = ShiftLimits.EntropySpec.processEntropy ν := by
  unfold ShiftLimits.EntropySpec.processEntropy
  congr 1
  funext n
  congr 1
  funext q
  let Y := ShiftLimits.EntropySpec.symbolCoding q.val
  have hY : Measurable Y := measurable_symbolCoding q.property
  have hcomm : Y ∘ reversePath = reversePath ∘ Y := rfl
  rw [probMap_comp ν measurable_reverse hY, hcomm, ← probMap_comp ν hY measurable_reverse,
    rate_reverse _ (stationary_map hν hY (Eventually.of_forall fun _ => rfl))]

open private entropy_eq_of_posterior from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open private preserving_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

section Recovery

variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]

private theorem finiteFuture_zero {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B]
    [Finite B] (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : RecoveryHypotheses μ K) (b : E → B) (hb : Measurable b) :
    Measurable[quantizedField μ b {i | 0 < i}] (fun x => (K x 0).map b) := by
  let I : Set ℤ := {i | 0 < i}
  let G := quantizedField μ b I
  let _ : MeasurableSpace (Sample μ) := sampleSpace μ
  let M : ProbabilityMeasure (Sample μ) := completedLaw μ
  let Y := labels μ b
  let y : Sample μ → B := fun x => Y x 0
  have hY : Measurable Y := measurable_labels μ b hb
  have hy : Measurable y := (measurable_pi_apply 0).comp hY
  have hT := preserving_completion ((ShiftLimits.stationary_iff_measurePreserving μ).mp h.1)
  have hstat : Stationary (M.map Y) :=
    stationary_of_sample hT hY (Eventually.of_forall fun _ => rfl)
  let Y' := reversePath ∘ Y
  have hY' : Measurable Y' := measurable_reverse.comp hY
  let ν := (M.map Y).map reversePath
  have hm : M.map Y' = ν := (probMap_comp M hY measurable_reverse).symm
  let L := ShiftLimits.PastRateSpec.pastField (A := B)
  have hL : L ≤ (MeasurableSpace.pi : MeasurableSpace (Path B)) :=
    iSup_le fun i => (measurable_pi_apply (i : ℤ)).comap_le
  let F := L.comap Y'
  let _ : MeasurableSpace (Sample μ) := sampleSpace μ
  have hFG : F ≤ G := by
    simp only [F, L, ShiftLimits.PastRateSpec.pastField, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp]
    apply iSup_le
    intro i
    have hi : -(i : ℤ) ∈ I := by
      have := i.property
      change 0 < -(i : ℤ)
      omega
    exact (measurable_site (P := (μ : Measure (Path (A × E)))) (Y := Y) hi).comap_le
  let _ : MeasurableSpace (Path B) := MeasurableSpace.pi
  have hrate : entropyRate (M.map Y) = conditionalEntropyBits (sampleMeasure μ) F y := by
    have hp := conditionalEntropy_pullback (preserving_probMap M hY') hL (measurable_pi_apply 0)
    have he : (fun x : Path B => x 0) ∘ Y' = y := by funext x; simp [Y', reversePath, y]
    rw [he, hm] at hp
    exact (rate_reverse (M.map Y) hstat).symm.trans
      ((EntropyFacts.rateEqPast ν (stationary_reverse _ hstat)).trans hp.symm)
  have hGout := quantizedField_le μ b hb I
  have hG := hGout.trans (outsideField_le μ I)
  have hkG := sup_le (kernelField_le μ K h) hG
  have hsite := sitePosterior μ K b h hb 0 I (by simp [I]) le_rfl
    ((siteField_le μ K 0).trans le_sup_left)
  have hbig := sitePosterior μ K b h hb 0 I (by simp [I])
    ((siteField_le μ K 0).trans le_sup_left) (sup_le_sup_left hGout _)
  have heq := entropy_eq_of_posterior hbig hsite
  have hh := KernelEntropy.finiteEntropyIdentity μ K h b hb
  apply finiteFromEntropy μ K b h hb I (by simp [I])
  exact le_antisymm
    (EntropyFacts.conditioningDecreases (sampleMeasure μ) le_sup_right hkG hy)
    ((EntropyFacts.conditioningDecreases (sampleMeasure μ) hFG hG hy).trans
      (hrate.symm.trans (hh.2.1.trans heq.symm)).le)

private theorem siteFuture (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : RecoveryHypotheses μ K) (j : ℤ) :
    Measurable[observedField (μ : Measure (Path (A × E))) (fun x i => (x i).2) {i | j < i}]
      (fun x => K x j) := by
  apply siteFromBinary μ K j
  intro b hb
  have hm := finiteFuture_zero μ K h b hb
  have hT := measurePreserving_translate μ h.1 j
  have hcomp := hm.comp (observed_comp hT.quasiMeasurePreserving
    (Y := fun x i => b (x i).2) (Z := fun x i => b (x i).2)
    (I := {i | 0 < i}) (J := {i | j < i})
    (fun i => ⟨i + j, by have := i.property; change 0 < (i : ℤ) at this
                         change j < (i : ℤ) + j; omega⟩) (fun _ _ => rfl))
  apply completed_congr hcomp
  filter_upwards [kernel_equivariant_translate μ K h] with x hx
  exact congrArg (fun z : Path (ProbabilityMeasure E) => (z 0).map b) (hx j) |>.trans
    (by change (K x (0 + j)).map b = _; rw [zero_add])

end Recovery

private theorem recoverThrough {Ω D E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace E] (P : Measure Ω) (X : Ω → Path E) (Z : Ω → Path D)
    (hX : ∀ j : ℤ, Measurable[observedField P X {i | i < j}] (fun x => Z x j))
    (hZ : ∀ j : ℤ, Measurable[observedField P Z {i | i < j}] (fun x => Z x j))
    (c : ℤ) : observedField P Z univ ≤ observedField P X {i | i ≤ c} := by
  let G := observedField P X {i | i ≤ c}
  let _ : MeasurableSpace Ω := mΩ
  apply observed_le_of_sites (P := P) (completed_idem P _)
  have hbound (n : ℕ) : ∀ j : ℤ, j ≤ c + (n : ℤ) → Measurable[G] (fun x => Z x j) := by
    induction n with
    | zero =>
      intro j hj
      exact (hX j).mono (observed_mono (P := P) (Y := X) (by
        intro i hi
        change i < j at hi
        change i ≤ c
        omega)) le_rfl
    | succ n ih =>
      intro j hj
      exact (hZ j).mono (observed_le_of_sites (P := P) (completed_idem P _) (by
        intro i hi
        change i < j at hi
        exact ih i (by omega))) le_rfl
  exact fun j _ => hbound (j - c).toNat j (by omega)

private theorem latentPast {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : ProbabilityMeasure Ω) (Z : Ω → Path D)
    (hZ : @Measurable (NullMeasurableSpace Ω (P : Measure Ω)) _ _ _ Z)
    (hs : Stationary ((completedLaw P).map Z))
    (hz : processEntropy ((completedLaw P).map Z) = 0) (j : ℤ) :
    Measurable[observedField (P : Measure Ω) Z {i | i < j}] (fun x => Z x j) := by
  let Ωc := NullMeasurableSpace Ω (P : Measure Ω)
  let M : ProbabilityMeasure Ωc := completedLaw P
  have hp := (preserving_probMap M hZ).quasiMeasurePreserving
  exact (zeroEntropyPast _ hs hz j).comp
    (observed_comp hp (Y := (id : Path D → Path D)) (Z := Z)
      (I := {i | i < j}) (J := {i | i < j}) id (fun _ _ => rfl))

theorem remoteFields : Specs.RemoteFields := by
  intro A E _ _ _ _ μ K h
  let P : Measure (Path (A × E)) := μ
  let M : ProbabilityMeasure (Sample μ) := completedLaw μ
  let X : Path (A × E) → Path E := fun x i => (x i).2
  have hK : @Measurable (Sample μ) _ (sampleSpace μ) _ K :=
    (measurable_kernel P K).mono (kernelField_le μ K h) le_rfl
  obtain ⟨hs, hz⟩ := ConditionOnKernel.stationaryZero μ K h
  change kernelField P K ≤ remotePast P X ∧ kernelField P K ≤ remoteFuture P X
  constructor
  · exact le_iInf fun n => recoverThrough P X K (sitePast μ K h)
      (latentPast μ K hK hs hz) (-((n : ℕ) : ℤ))
  · let X' := reversePath ∘ X
    let K' := reversePath ∘ K
    have hK' : @Measurable (Sample μ) _ (sampleSpace μ) _ K' := measurable_reverse.comp hK
    have hmap : M.map K' = (M.map K).map reversePath := (probMap_comp M hK measurable_reverse).symm
    have hs' : Stationary (M.map K') := hmap ▸ stationary_reverse _ hs
    have hz' : processEntropy (M.map K') = 0 :=
      hmap ▸ (processEntropy_reverse _ hs).trans hz
    have hX' (j : ℤ) : Measurable[observedField P X' {i | i < j}] (fun x => K' x j) := by
      apply (siteFuture μ K h (-j)).comp
      exact observed_comp (MeasurePreserving.id P).quasiMeasurePreserving
        (Y := X) (Z := X') (I := {i | -j < i}) (J := {i | i < j})
        (fun i => ⟨-i, by have := i.property; change -j < (i : ℤ) at this
                          change -(i : ℤ) < j; omega⟩)
        (fun x i => congrArg (X x) (neg_neg (i : ℤ)).symm)
    refine le_iInf fun n => ?_
    let c : ℤ := (n : ℕ)
    have hr := recoverThrough P X' K' hX' (latentPast μ K' hK' hs' hz') (-c)
    have h₁ : kernelField P K ≤ observedField P K' univ := by
      apply observed_le_of_sites (P := P) (completed_idem P _)
      intro i _
      simpa [K', reversePath] using
        (measurable_site (P := P) (Y := K') (I := univ) (i := -i) (mem_univ _))
    have h₂ : observedField P X' {i | i ≤ -c} ≤ observedField P X {i | c ≤ i} := by
      exact fun s hs => (observed_comp (MeasurePreserving.id P).quasiMeasurePreserving
        (Y := X') (Z := X) (I := {i | i ≤ -c}) (J := {i | c ≤ i})
        (fun i => ⟨-i, by have := i.property; change (i : ℤ) ≤ -c at this
                          change c ≤ -(i : ℤ); omega⟩) (fun _ _ => rfl)) hs
    exact h₁.trans (hr.trans h₂)

end
end ComplexShiftLimits.RecoverPast
