import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiftWithResidues
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerLift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ObservablePowers
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ActualRoots
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory
open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary shift iid circleHaar pairPaths)
open ShiftLimits.LiftingSpec (rootSection uniformRoots)
open ShiftLimits.StructureSpec (IsNoiseRepresentation productRealization representedLaw multiplyPaths)

namespace ComplexShiftLimits

open BackgroundJoiningSpec (Marks)
open LiftWithResiduesSpec (Background markedSample pairNoise)
open PhaseModelSpec (MarkedPhaseSample liftMarkedPhase)
open PowerLiftSpec (powerPath powerLaw rootTags)

noncomputable section

private theorem map_map_probability {E F G : Type*} [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace G] (μ : ProbabilityMeasure E)
    {f : E → F} {g : F → G} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem stationary_image {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : ProcessLaw E} (hμ : Stationary μ) {f : Path E → Path F}
    (hf : Measurable f) (he : ∀ x, f (shift x) = shift (f x)) :
    Stationary (μ.map f) := by
  change (μ.map f).map shift = μ.map f
  rw [map_map_probability μ hf ShiftLimits.measurable_shift,
    show shift ∘ f = f ∘ shift from funext fun x => (he x).symm,
    ← map_map_probability μ ShiftLimits.measurable_shift hf, hμ]

private theorem measurable_pairPaths {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] :
    Measurable (fun p : Path E × Path F => pairPaths p.1 p.2) :=
  Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

private theorem measurable_markedSample {F : Type*} [MeasurableSpace F] :
    Measurable (fun p : Background F × Path Circle => markedSample p.1 p.2) := by
  unfold markedSample
  fun_prop

private theorem stationary_iid_independent
    {D E F : Type*} [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F]
    {μ : ProcessLaw D} (hμ : Stationary μ)
    {x : Path D → Path E} {b : Path D → Path F}
    (hx : Measurable x) (hb : Measurable b)
    (hex : ∀ p, x (shift p) = shift (x p)) (heb : ∀ p, b (shift p) = shift (b p))
    (ν : ProbabilityMeasure E) (hiid : μ.map x = iid ν)
    (hz : EntropySpec.processEntropy (μ.map b) = 0) :
    (μ : Measure _).map (fun p => (x p, b p)) =
      (iid ν : Measure (Path E)).prod ((μ.map b).toMeasure) := by
  let f : Path D → Path (E × F) := fun p => pairPaths (x p) (b p)
  have hf : Measurable f := measurable_pairPaths.comp (hx.prodMk hb)
  let fstPath : Path (E × F) → Path E := fun p i => (p i).1
  let sndPath : Path (E × F) → Path F := fun p i => (p i).2
  have hfst : Measurable fstPath := Measurable.of_eval fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hsnd : Measurable sndPath := Measurable.of_eval fun i =>
    measurable_snd.comp (measurable_pi_apply i)
  have he := iidZeroEntropyJoining (μ.map f) ν (μ.map b)
    ⟨stationary_image hμ hf (fun p => by
        change pairPaths (x (shift p)) (b (shift p)) = _
        rw [hex, heb]
        rfl),
      (map_map_probability μ hf hfst).trans hiid,
      map_map_probability μ hf hsnd⟩ hz
  change ((μ.map f).toMeasure).map (fun p => (fstPath p, sndPath p)) = _ at he
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (hfst.prodMk hsnd) hf] at he
  exact he

open private infinitePi_split from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ActualRoots

private theorem iid_pairPaths {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (α : ProbabilityMeasure E) (β : ProbabilityMeasure F) :
    ((iid α : Measure (Path E)).prod (iid β : Measure (Path F))).map
        (fun p => pairPaths p.1 p.2) =
      (iid (⟨(α : Measure E).prod (β : Measure F), inferInstance⟩ :
        ProbabilityMeasure (E × F)) : Measure (Path (E × F))) := by
  change ((Measure.infinitePi (fun _ : ℤ => (α : Measure E))).prod
      (Measure.infinitePi (fun _ : ℤ => (β : Measure F)))).map
      (fun p => pairPaths p.1 p.2) =
    Measure.infinitePi (fun _ : ℤ => (α : Measure E).prod (β : Measure F))
  rw [← infinitePi_split (fun _ : ℤ => (α : Measure E)) (fun _ : ℤ => (β : Measure F)),
    Measure.map_map measurable_pairPaths (by fun_prop)]
  exact Measure.map_id

private theorem stabilizer_of_powerIndex_one {W A : ProcessLaw Circle}
    {ρ : ProbabilityMeasure Circle} (h : IsNoiseRepresentation W A ρ)
    (hW : powerIndex W = 1) : NoiseSpec.stabilizer ρ = {1} := by
  apply (NoiseSymmetry.stabilizer_trivial_iff ρ).mpr
  have hsub : AddSubgroup.closure (momentExponents W) ≤
      NoiseSymmetrySpec.fourierSupportGroup ρ :=
    (AddSubgroup.closure_le _).mpr fun b hb =>
      AddSubgroup.subset_closure ((observableExponents h b hb.1).mp hb)
  rw [powerIndex_generates, hW, Nat.cast_one,
    show AddSubgroup.zmultiples (1 : ℤ) = ⊤ by ext b; simp] at hsub
  exact top_unique hsub

private theorem rootTags_joint {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) {X : Ω → Path Circle} (hX : Measurable X)
    (r : ℕ+) (hr : (r : ℕ) = powerIndex (μ.map X)) :
    μ.toMeasure.map (fun p => (powerPath (r : ℕ) (X p), rootTags r (X p))) =
      (μ.map (powerPath (r : ℕ) ∘ X)).toMeasure.prod
        (iid (uniformRoots r) : Measure (Path Circle)) := by
  have hdiv := (dvd_powerIndex_iff (μ.map X) (r : ℕ)).mp (by rw [← hr])
  have h := (PowerLift.independentRootTags μ.toMeasure X hX r hdiv).2.2
  rw [ProbabilityMeasure.toMeasure_map]
  exact h

private abbrev tagMeasure (r : ℕ+) : Measure (Path Circle) := iid (uniformRoots r)

private def assembleMarked (r : ℕ+) (p : MarkedPhaseSample × Path Circle) :
    MarkedPhaseSample :=
  (p.1.1, p.1.2.1, fun i => rootSection r (p.1.2.2 i) * p.2 i)

private theorem measurable_assembleMarked (r : ℕ+) : Measurable (assembleMarked r) := by
  refine (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk ?_)
  exact Measurable.of_eval fun i =>
    ((ShiftLimits.measurable_rootSection r).comp
      ((measurable_pi_apply i).comp (measurable_snd.comp
        (measurable_snd.comp measurable_fst)))).mul
      ((measurable_pi_apply i).comp measurable_snd)

private theorem liftMarkedPhase_eq_assemble (r : ℕ+) (ν : ShiftSpec.MarkedLaw Circle) :
    (liftMarkedPhase r ν).toMeasure =
      (ν.toMeasure.prod (tagMeasure r)).map (assembleMarked r) := by
  let marks : MarkedPhaseSample → ResidueSpec.ProfiniteInt × ℝ := fun x => (x.1, x.2.1)
  let obs : MarkedPhaseSample → Path Circle := fun x => x.2.2
  let pack : (ResidueSpec.ProfiniteInt × ℝ) × Path Circle → MarkedPhaseSample :=
    fun p => (p.1.1, p.1.2, p.2)
  have hmarks : Measurable marks := by fun_prop
  have hobs : Measurable obs := by fun_prop
  have hpack : Measurable pack := by fun_prop
  let roots := (NoiseSpec.rootProcessKernel r).comap obs hobs
  let attach := Kernel.deterministic marks hmarks ×ₖ roots
  change attach.map pack ∘ₘ ν.toMeasure = _
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.map_apply (measurable_assembleMarked r) hs,
    Measure.prod_apply (measurable_assembleMarked r hs)]
  apply lintegral_congr
  intro p
  rw [Kernel.map_apply' _ hpack _ hs,
    Kernel.deterministic_prod_apply' _ _ _ (hpack hs), Kernel.comap_apply,
    show NoiseSpec.rootProcessKernel r (obs p) =
      (tagMeasure r).map (fun c i => rootSection r (obs p i) * c i)
      from ShiftLimits.rootProcessKernel_apply r (obs p),
    Measure.map_apply (f := fun (c : Path Circle) i => rootSection r (obs p i) * c i)
      (Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i))
      (measurable_prodMk_left (hpack hs))]
  rfl

private theorem marked_lift_of_tags {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (μ : ProbabilityMeasure Ω) {X : Ω → Path Circle} {B : Ω → Background F}
    (hX : Measurable X) (hB : Measurable B) (r : ℕ+)
    (h : μ.toMeasure.map (fun x => (markedSample (B x) (powerPath (r : ℕ) (X x)),
        rootTags r (X x))) =
      (μ.map (fun x => markedSample (B x) (powerPath (r : ℕ) (X x)))).toMeasure.prod
        (tagMeasure r)) :
    μ.map (fun x => markedSample (B x) (X x)) =
      liftMarkedPhase r (μ.map (fun x => markedSample (B x) (powerPath (r : ℕ) (X x)))) := by
  have hW := (PowerLift.measurable_powerPath (r : ℕ)).comp hX
  have hC := (PowerLift.measurable_rootTags r).comp hX
  apply ProbabilityMeasure.toMeasure_injective
  rw [liftMarkedPhase_eq_assemble, ← h,
    Measure.map_map (f := fun x => (markedSample (B x) (powerPath (r : ℕ) (X x)),
      rootTags r (X x))) (measurable_assembleMarked r)
      ((measurable_markedSample.comp (hB.prodMk hW)).prodMk hC),
    ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  refine Filter.Eventually.of_forall fun x => Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  change X x i = rootSection r (X x i ^ (r : ℕ)) *
    (X x i / rootSection r (X x i ^ (r : ℕ)))
  rw [← mul_div_assoc, mul_div_cancel_left]

theorem fixedLift : LiftWithResiduesSpec.fixedLift := by
  intro F _ μ signal hsignal r X B W C μB hstat hz hr hsignalEq
  have hX : Measurable X := Measurable.of_eval fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hB : Measurable B := Measurable.of_eval fun i =>
    measurable_snd.comp (measurable_pi_apply i)
  have hC : Measurable C := (PowerLift.measurable_rootTags r).comp hX
  have hW : Measurable W := (PowerLift.measurable_powerPath (r : ℕ)).comp hX
  have htag := rootTags_joint μ hX r hr
  change μ.toMeasure.map (fun x => (W x, C x)) =
    (μ.map W).toMeasure.prod (tagMeasure r) at htag
  have hcLaw : μ.map C = iid (uniformRoots r) := by
    apply ProbabilityMeasure.toMeasure_injective
    have h := congrArg (Measure.map Prod.snd) htag
    rwa [Measure.map_map measurable_snd (hW.prodMk hC), measurePreserving_snd.map_eq,
      ← ProbabilityMeasure.toMeasure_map] at h
  have hind := stationary_iid_independent hstat hC hB (fun _ => rfl) (fun _ => rfl)
    (uniformRoots r) hcLaw hz
  refine ⟨hind, marked_lift_of_tags μ hX hB r ?_⟩
  let s : Background F → MarkedPhaseSample :=
    fun b => markedSample b (fun i => signal (b i))
  have hS : Measurable s := measurable_markedSample.comp
    (measurable_id.prodMk (Measurable.of_eval fun i => hsignal.comp (measurable_pi_apply i)))
  have hmaps : (μB.toMeasure).map s =
      (μ.map (fun x => markedSample (B x) (W x))).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hS hB, ProbabilityMeasure.toMeasure_map]
    apply Measure.map_congr
    filter_upwards [hsignalEq] with x hx
    simp [s, hx]
  have h := congrArg (Measure.map (fun p : Path Circle × Background F => (s p.2, p.1))) hind
  have hm : Measurable (fun p : Path Circle × Background F => (s p.2, p.1)) :=
    (hS.comp measurable_snd).prodMk measurable_fst
  rw [Measure.map_map hm (hC.prodMk hB)] at h
  change μ.toMeasure.map (fun x => (s (B x), C x)) =
    ((tagMeasure r).prod μB.toMeasure).map (Prod.map s id ∘ Prod.swap) at h
  rw [← Measure.map_map (hS.prodMap measurable_id) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map _ _ hS measurable_id, Measure.map_id, hmaps] at h
  refine (Measure.map_congr ?_).trans h
  filter_upwards [hsignalEq] with x hx
  exact Prod.ext (congrArg (markedSample (B x)) hx) rfl

theorem movingLift : LiftWithResiduesSpec.movingLift := by
  intro F _ μ signal hsignal r ρ X G B W C μB hstat hz hr hBG hW_eq
  have hX : Measurable X := Measurable.of_eval fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hG : Measurable G := Measurable.of_eval fun i =>
    (measurable_fst.comp measurable_snd).comp (measurable_pi_apply i)
  have hB : Measurable B := Measurable.of_eval fun i =>
    (measurable_snd.comp measurable_snd).comp (measurable_pi_apply i)
  have hC : Measurable C := (PowerLift.measurable_rootTags r).comp hX
  have hW : Measurable W := (PowerLift.measurable_powerPath (r : ℕ)).comp hX
  let a : Background F → Path Circle := fun b i => signal (b i)
  have ha : Measurable a := Measurable.of_eval fun i => hsignal.comp (measurable_pi_apply i)
  let A := μB.map a
  have hAB : HasLaw (fun x => (a (B x), G x)) (productRealization A ρ).toMeasure μ.toMeasure := by
    refine ⟨((ha.comp hB).prodMk hG).aemeasurable, ?_⟩
    change μ.toMeasure.map (Prod.map a id ∘ fun x => (B x, G x)) =
      (μB.map a).toMeasure.prod (iid ρ : Measure (Path Circle))
    rw [← Measure.map_map (ha.prodMap measurable_id) (hB.prodMk hG), hBG,
      ← Measure.map_prod_map _ _ ha measurable_id, Measure.map_id,
      ProbabilityMeasure.toMeasure_map]
    rfl
  have hBstat := stationary_image hstat hB (fun _ => rfl)
  have hAstat : Stationary A := stationary_image hBstat ha (fun _ => rfl)
  have hAz : EntropySpec.processEntropy A = 0 :=
    le_antisymm ((processEntropyFactorLe μB hBstat a ha
      (Filter.Eventually.of_forall fun _ => rfl)).trans_eq hz) bot_le
  have hmul : Measurable multiplyPaths := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd)
  have hRep : IsNoiseRepresentation (μ.map W) A ρ := by
    refine ⟨hAstat, hAz, ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map W).toMeasure = ((productRealization A ρ).map multiplyPaths).toMeasure
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, ← hAB.map_eq,
      Measure.map_map (f := fun x => (a (B x), G x)) hmul ((ha.comp hB).prodMk hG)]
    exact Measure.map_congr hW_eq
  have hWindex : powerIndex (μ.map W) = 1 := by
    rw [← map_map_probability μ hX (PowerLift.measurable_powerPath _)]
    exact (PowerLift.liftAtPowerIndex (μ.map X) r hr).1
  have htriv := stabilizer_of_powerIndex_one hRep hWindex
  obtain ⟨decodeA, decodeG, hdA, hdG, hdecode⟩ :=
    observablePhaseRecovery_on_realization hRep htriv hAB hW_eq
  refine ⟨htriv, ⟨decodeA, decodeG, hdA, hdG, hdecode⟩, ?_⟩
  have hGLaw : μ.toMeasure.map G = (iid ρ : Measure (Path Circle)) := by
    have h := congrArg (Measure.map Prod.snd) hBG
    rwa [Measure.map_map measurable_snd (hB.prodMk hG), measurePreserving_snd.map_eq] at h
  have hdecodeMap : (μ.map W).toMeasure.map decodeG = (iid ρ : Measure (Path Circle)) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hdG hW, ← hGLaw]
    apply Measure.map_congr
    filter_upwards [hdecode] with x hx
    exact hx.2
  have htag := rootTags_joint μ hX r hr
  change μ.toMeasure.map (fun x => (W x, C x)) =
    (μ.map W).toMeasure.prod (tagMeasure r) at htag
  have hCG : μ.toMeasure.map (fun x => (C x, G x)) =
      (tagMeasure r).prod (iid ρ : Measure (Path Circle)) := by
    have h := congrArg (Measure.map (Prod.swap ∘ Prod.map decodeG id)) htag
    rw [Measure.map_map (measurable_swap.comp (hdG.prodMap measurable_id)) (hW.prodMk hC),
      ← Measure.map_map measurable_swap (hdG.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hdG measurable_id, hdecodeMap, Measure.map_id,
      Measure.prod_swap] at h
    refine (Measure.map_congr ?_).trans h
    filter_upwards [hdecode] with x hx
    exact Prod.ext rfl hx.2.symm
  let J : Path (Circle × (Circle × (F × Marks))) → Path (Circle × Circle) :=
    fun x => pairPaths (C x) (G x)
  have hJ : Measurable J := measurable_pairPaths.comp (hC.prodMk hG)
  have hJLaw : μ.map J = iid (pairNoise r ρ) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change μ.toMeasure.map ((fun p => pairPaths p.1 p.2) ∘ fun x => (C x, G x)) = _
    rw [← Measure.map_map measurable_pairPaths (hC.prodMk hG), hCG]
    exact iid_pairPaths _ _
  have hind := stationary_iid_independent hstat hJ hB (fun _ => rfl) (fun _ => rfl)
    (pairNoise r ρ) hJLaw hz
  refine ⟨hind, marked_lift_of_tags μ hX hB r ?_⟩
  let s : Path Circle × Background F → MarkedPhaseSample :=
    fun p => markedSample p.2 (fun i => a p.2 i * p.1 i)
  have hs : Measurable s := measurable_markedSample.comp (measurable_snd.prodMk
    (hmul.comp ((ha.comp measurable_snd).prodMk measurable_fst)))
  let split : Path (Circle × Circle) → Path Circle × Path Circle :=
    fun p => (fun i => (p i).1, fun i => (p i).2)
  have hsplit : Measurable split :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  let rearrange : (Path (Circle × Circle) × Background F) → MarkedPhaseSample × Path Circle :=
    Prod.swap ∘ Prod.map id s ∘ MeasurableEquiv.prodAssoc ∘ Prod.map split id
  have hRearrange : Measurable rearrange :=
    measurable_swap.comp ((measurable_id.prodMap hs).comp
      (MeasurableEquiv.prodAssoc.measurable.comp (hsplit.prodMap measurable_id)))
  have h := congrArg (Measure.map rearrange) hind
  rw [Measure.map_map hRearrange (hJ.prodMk hB)] at h
  change μ.toMeasure.map (fun x => (s (G x, B x), C x)) =
    ((iid (pairNoise r ρ) : Measure (Path (Circle × Circle))).prod μB.toMeasure).map
        rearrange at h
  have hSplitLaw : (iid (pairNoise r ρ) : Measure _).map split =
      (tagMeasure r).prod (iid ρ : Measure (Path Circle)) :=
    infinitePi_split (fun _ : ℤ => (uniformRoots r : Measure Circle))
      (fun _ : ℤ => (ρ : Measure Circle))
  have hmaps : ((iid ρ : Measure (Path Circle)).prod μB.toMeasure).map s =
      (μ.map (fun x => markedSample (B x) (W x))).toMeasure := by
    rw [← Measure.prod_swap, Measure.map_map hs measurable_swap, ← hBG,
      Measure.map_map (hs.comp measurable_swap) (hB.prodMk hG),
      ProbabilityMeasure.toMeasure_map]
    apply Measure.map_congr
    filter_upwards [hW_eq] with x hx
    exact Prod.ext rfl (Prod.ext rfl hx.symm)
  unfold rearrange at h
  rw [← Measure.map_map measurable_swap ((measurable_id.prodMap hs).comp
      (MeasurableEquiv.prodAssoc.measurable.comp (hsplit.prodMap measurable_id))),
    ← Measure.map_map (measurable_id.prodMap hs)
      (MeasurableEquiv.prodAssoc.measurable.comp (hsplit.prodMap measurable_id)),
    ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hsplit.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hsplit measurable_id, Measure.map_id, hSplitLaw,
    Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id hs, Measure.map_id,
    Measure.prod_swap, hmaps] at h
  refine (Measure.map_congr ?_).trans h
  filter_upwards [hW_eq] with x hx
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl hx)) rfl

theorem haarWithResidues : LiftWithResiduesSpec.haarWithResidues := by
  intro F _ μ X B μB hs hz hind
  have hX : Measurable X := Measurable.of_eval fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hB : Measurable B := Measurable.of_eval fun i =>
    measurable_snd.comp (measurable_pi_apply i)
  have hindep := stationary_iid_independent hs hX hB (fun _ => rfl) (fun _ => rfl)
    circleHaar ((PowerLift.indexZeroIidHaar (μ.map X)).mp hind) hz
  refine ⟨hindep, ?_⟩
  have hm : Measurable (fun p : Path Circle × Background F => markedSample p.2 p.1) :=
    measurable_markedSample.comp measurable_swap
  rw [ProbabilityMeasure.toMeasure_map, ← hindep, Measure.map_map hm (hX.prodMk hB)]
  rfl

end
end ComplexShiftLimits
