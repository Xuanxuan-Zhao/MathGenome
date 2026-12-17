import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConvolutionExtension
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TruncationPrescription
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GroupDescent
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RationalNoise
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open ComplexShiftLimits.ConditionOnKernel.Specs (pathProduct)

namespace ArithmeticShiftLaws.ConvolutionExtension

open CoreSpec ScaleReadingsSpec RationalNoiseSpec ConvolutionExtensionSpec
open TruncationPrescriptionSpec

noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

universe u v

theorem affineBounds_conditional : affineBoundsStatement :=
  TruncationPrescription.affineTruncationBounds

theorem affineLimits_conditional : affineLimitsStatement :=
  TruncationPrescription.extendAffineConvolutionLimits

open private liftTruncation_eq prefix_nonpositive_eventually event_le_of_eq_off
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TruncationPrescription
open private probabilityMap_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailLimits

private theorem primitiveReading_apply {r : ℕ} (f : ℕ → Fin r → ℂ)
    (s : ℚ) (c d : ℕ+) (n : ℕ) (k : Fin r) :
    primitiveReading 0 f s c d n k = TruncationPrescriptionSpec.affineReading (primitiveSlope s)
      (primitiveIntercept s) c d 0 (fun n => f n k) n := by
  let z := ScaleReadingsSpec.primitiveArgument s n
  change ScaleReadingsSpec.signedScaleReading 0 c d f z k =
    ScaleReadingsSpec.signedScaleReading 0 c d (fun n => f n k) z
  by_cases hz : 0 < z
  · simp only [ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, ite_eq_left hz,
      ArithmeticShiftLaws.scaleReading_eq]
    by_cases hd : (d : ℕ) ∣ z.toNat <;> simp [hd]
  · simp [ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, hz]

private theorem tendstoInMeasure_map_iff {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] {p : Measure X} {e : X → Z}
    (he : Measurable e) {F : ℕ → Z → ℂ} {L : Z → ℂ}
    (hF : ∀ D, Measurable (F D)) (hL : Measurable L) :
    TendstoInMeasure (p.map e) F atTop L ↔
      TendstoInMeasure p (fun D x => F D (e x)) atTop (L ∘ e) := by
  have h (ε : ℝ≥0∞) (D : ℕ) :
      p.map e {x | ε ≤ edist (F D x) (L x)} =
      p {x | ε ≤ edist (F D (e x)) (L (e x))} :=
    Measure.map_apply he (measurableSet_le measurable_const ((hF D).edist hL))
  simp only [TendstoInMeasure, h, Function.comp_apply]

private theorem rationalLiftLimits {r : ℕ} {I : Type v} [Countable I]
    (N : ℕ → ℕ+) (hN : IsCutoffSequence (fun j => (N j : ℕ)))
    (f : ℕ → ℕ → Fin r → ℂ) (c d : I → ℕ+) (J : I → ℕ → ℂ)
    (ν : ProbabilityMeasure (ℚ → Readings r))
    (hJ : ∀ i k, KernelConditions (fun j => (N j : ℕ)) (J i) (fun j n => f j n k))
    (hweak : Tendsto (fun j => (uniformPrefix (N j : ℕ) (N j).pos).map
      (fun n s c d => primitiveReading 0 (f j) s c d n)) atTop (𝓝 ν)) :
    ∃ L : ℚ → I → Fin r → Readings r → ℂ, (∀ s i k, Measurable (L s i k)) ∧
      (∀ (s : ℚ) i k, TendstoInMeasure (ν : Measure (ℚ → Readings r))
        (fun D w => liftTruncation (J i) (c i) (d i) D (fun p => w s p.1 p.2 k))
        atTop (fun w => L s i k (w s))) ∧
      Tendsto (fun j => (uniformPrefix (N j : ℕ) (N j).pos).map fun n =>
          ((fun s c d => primitiveReading 0 (f j) s c d n),
            fun s i k => primitiveReading 0
              (dirichletConvolution (J i) (fun n => f j n k)) s (c i) (d i) n))
        atTop (𝓝 (ν.map (fun w => (w, fun s => filterMap (L s) (w s))))) := by
  let ρ (j : ℕ) := uniformPrefix (N j : ℕ) (N j).pos
  let X (j n : ℕ) (s : ℚ) (c d : ℕ+) := primitiveReading 0 (f j) s c d n
  let T (i : I) (k : Fin r) (D : ℕ) (w : Readings r) :=
    liftTruncation (J i) (c i) (d i) D (fun p => w p.1 p.2 k)
  let A (s : ℚ) (i : I) (k : Fin r) (D j : ℕ) :=
    TruncationPrescriptionSpec.affineReading (primitiveSlope s) (primitiveIntercept s) (c i) (d i) 0
      (TailCriteriaSpec.truncatedConvolution (J i) (fun n => f j n k) D)
  let Y (s : ℚ) (i : I) (k : Fin r) (j : ℕ) :=
    TruncationPrescriptionSpec.affineReading (primitiveSlope s) (primitiveIntercept s) (c i) (d i) 0
      (dirichletConvolution (J i) (fun n => f j n k))
  let E (s : ℚ) : Set ℕ := {n | primitiveArgument s n ≤ 0}
  have hA (s : ℚ) (i : I) (k : Fin r) (D j n : ℕ) (hn : n ∉ E s) :
      T i k D (X j n s) = A s i k D j n := by
    simp only [X, T, primitiveReading_apply]
    let z := primitiveArgument s n
    have hz : 0 < z := lt_of_not_ge hn
    have hzn : 0 < z.toNat := by omega
    change liftTruncation (J i) (c i) (d i) D
      (fun p => ScaleReadingsSpec.signedScaleReading 0 p.1 p.2 (fun n => f j n k) z) =
      ScaleReadingsSpec.signedScaleReading 0 (c i) (d i)
        (TailCriteriaSpec.truncatedConvolution (J i) (fun n => f j n k) D) z
    simpa only [ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, ite_eq_left hz]
      using liftTruncation_eq (J i) (fun n => f j n k) (c i) (d i) D z.toNat hzn
  have hbounds (s : ℚ) (i : I) (k : Fin r) :
      TailLimitsSpec.VanishingErrors ρ (Y s i k) (A s i k) ∧
      TailLimitsSpec.VanishingSubtails ρ (A s i k) :=
    TruncationPrescription.affineTruncationBounds _ (fun j n => f j n k)
      (J i) (primitiveSlope s) (primitiveIntercept s) (c i) (d i) 0 hN (hJ i k)
  have hedge (s : ℚ) (η : ℝ≥0∞) (hη : 0 < η) :
      ∀ᶠ j in atTop, (ρ j : Measure ℕ) (E s) ≤ η :=
    prefix_nonpositive_eventually _ hN (primitiveSlope s) (primitiveIntercept s) η hη
  have hcont (i : I) (k : Fin r) (D : ℕ) : Continuous (T i k D) :=
    (TailLimits.continuous_liftSum (J i) D).comp (continuous_pi fun p =>
      (continuous_apply k).comp ((continuous_apply (liftLabel (c i) (d i) p).2).comp
        (continuous_apply (liftLabel (c i) (d i) p).1)))
  have hsub (s : ℚ) (i : I) (k : Fin r) :
      TailLimitsSpec.VanishingSubtails ρ (fun D j n => T i k D (X j n s)) := by
    intro ε hε η hη
    have hhalf := ENNReal.half_pos hη.ne'
    filter_upwards [(hbounds s i k).2 ε hε (η / 2) hhalf] with D hD K hDK
    filter_upwards [hD K hDK, hedge s (η / 2) hhalf] with j hj he
    refine (event_le_of_eq_off (E := E s) (Q := fun n => ε < dist (A s i k K j n) (A s i k D j n))
      (fun n hn h => ?_)).trans ((add_le_add hj he).trans_eq (ENNReal.add_halves η))
    rwa [hA s i k K j n hn, hA s i k D j n hn] at h
  have herr (s : ℚ) (i : I) (k : Fin r) :
      TailLimitsSpec.VanishingErrors ρ (Y s i k) (fun D j n => T i k D (X j n s)) := by
    intro ε hε η hη
    have hhalf := ENNReal.half_pos hη.ne'
    filter_upwards [(hbounds s i k).1 ε hε (η / 2) hhalf] with D hD
    filter_upwards [hD, hedge s (η / 2) hhalf] with j hj he
    refine (event_le_of_eq_off (E := E s) (Q := fun n => ε < dist (Y s i k j n) (A s i k D j n))
      (fun n hn h => ?_)).trans ((add_le_add hj he).trans_eq (ENNReal.add_halves η))
    rwa [hA s i k D j n hn] at h
  let addMark (w : ℚ → Readings r) : Unit × (ℚ → Readings r) := ((), w)
  have hadd : Continuous addMark := continuous_const.prodMk continuous_id
  let μ := ν.map addMark
  have hμ : Tendsto (fun j => (ρ j).map (fun n => ((), X j n))) atTop (𝓝 μ) := by
    have hweak' : Tendsto (fun j => (ρ j).map (X j)) atTop (𝓝 ν) := hweak
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak' hadd
    simpa only [probabilityMap_map _ (f := X _) Measurable.of_discrete hadd.measurable,
      Function.comp_def, addMark, μ] using hmap
  let B (j n : ℕ) : Unit × (ℚ → Readings r) := ((), X j n)
  obtain ⟨L, hL, hprob, hjoint⟩ :=
    TailLimits.extendLiftLimits ρ μ B (fun p : ℚ × I × Fin r => p.1)
      (fun p => T p.2.1 p.2.2) (fun p => Y p.1 p.2.1 p.2.2)
      (fun _ => Measurable.of_discrete) (fun p => hcont p.2.1 p.2.2)
      (fun _ _ => Measurable.of_discrete) hμ
      (fun p => hsub p.1 p.2.1 p.2.2) (fun p => herr p.1 p.2.1 p.2.2)
  refine ⟨fun s i k => L (s, i, k), fun s i k => hL (s, i, k), ?_, ?_⟩
  · intro s i k
    let e (x : Unit × (ℚ → Readings r)) := x.2 s
    have he : Measurable e := (measurable_pi_apply s).comp measurable_snd
    have hh := hprob (s,i,k)
    change TendstoInMeasure (ν.map addMark : Measure (Unit × (ℚ → Readings r)))
      (fun D x => T i k D (e x)) atTop (L (s,i,k) ∘ e) at hh
    rw [ProbabilityMeasure.toMeasure_map] at hh
    exact (tendstoInMeasure_map_iff hadd.measurable
      (fun D => (hcont i k D).measurable.comp he) ((hL (s,i,k)).comp he)).mp hh
  · let pack (x : (Unit × (ℚ → Readings r)) × ((ℚ × I × Fin r) → ℂ)) :=
        (x.1.2, fun (s : ℚ) (i : I) (k : Fin r) => x.2 (s, i, k))
    have hp : Continuous pack :=
      (continuous_snd.comp continuous_fst).prodMk (continuous_pi fun s =>
        continuous_pi fun i => continuous_pi fun k => (continuous_apply (s,i,k)).comp continuous_snd)
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint hp
    simp only [probabilityMap_map _ Measurable.of_discrete hp.measurable] at h
    have hmeas : Measurable (fun x : Unit × (ℚ → Readings r) =>
        (x, fun (p : ℚ × I × Fin r) => L p (x.2 p.1))) :=
      measurable_id.prodMk (measurable_pi_iff.mpr fun p =>
        (hL p).comp ((measurable_pi_apply p.1).comp measurable_snd))
    rw [probabilityMap_map _ hmeas hp.measurable] at h
    dsimp only [μ] at h
    rw [probabilityMap_map _ hadd.measurable (hp.measurable.comp hmeas)] at h
    exact h

open private measurable_pairPaths stationary_map
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open private independent_map_iff from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GroupDescent
open private mapProduct from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct

private theorem stationary_eval_law {G E : Type*} [MeasurableSpace E]
    {p : ProcessLaw (G → E)} (h : Stationary p) (j : ℤ) (s : G) :
    p.map (fun x => x j s) = p.map (fun x => x 0 s) := by
  have hstep (i : ℤ) : p.map (fun x => x (i+1) s) = p.map (fun x => x i s) := by
    have he : Measurable (fun x : Path (G → E) => x i s) :=
      (measurable_pi_apply s).comp (measurable_pi_apply i)
    have hshift : Measurable (shift : Path (G → E) → _) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (i+1)
    have hh := congrArg (fun μ : ProcessLaw (G → E) => μ.map (fun x => x i s)) h
    simpa only [probabilityMap_map _ hshift he, Function.comp_def, shift] using hh
  induction j using Int.induction_on with
  | zero => rfl
  | succ i hi => exact (hstep i).trans hi
  | pred i hi =>
    have hs := hstep (-(i : ℤ) - 1)
    rw [sub_add_cancel] at hs
    simpa only [sub_eq_add_neg, ← neg_add_rev, add_comm] using hs.symm.trans hi

private theorem groupMarginalsIndependent {G E : Type*}
    [MeasurableSpace E] {p : ProcessLaw (G → E)}
    {k : Path (G → E) → Path (ProbabilityMeasure (G → E))}
    (hg : GroupDescentSpecs.GroupProduct p (fun g a => a g) k) :
    ∀ᵐ x ∂(p : Measure _), ∀ j,
      iIndepFun (fun (g : G) (a : G → E) => a g) (k x j : Measure _) := by
  filter_upwards [hg.2] with x hx j
  let Q := pathProduct k x
  have h : iIndepFun (fun p : ℤ × G => fun a : Path (G → E) => a p.1 p.2) (Q : Measure _) := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map
      (X := fun (p : ℤ × G) (a : Path (G → E)) => a p.1 p.2)
      (fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))).mpr
    change (Q : Measure (Path (G → E))).map (GroupDescentSpecs.groups (fun g a => a g)) = _
    rw [← ProbabilityMeasure.toMeasure_map, hx]
    congr 1
    funext p
    rw [ProbabilityMeasure.toMeasure_map, ← Measure.infinitePi_map_eval
      (fun j => (k x j : Measure (G → E))) p.1, Measure.map_map
      (measurable_pi_apply p.2) (measurable_pi_apply p.1)]
    rfl
  have hj := (independent_map_iff Q (measurable_pi_apply j) (fun g : G => measurable_pi_apply g)).mpr
    (iIndepFun.precomp (g := fun g : G => (j, g)) (fun _ _ eq => congrArg Prod.snd eq) h)
  have he : (Q.map (fun a => a j) : Measure (G → E)) = (k x j : Measure _) :=
    Measure.infinitePi_map_eval (fun t => (k x t : Measure (G → E))) j
  rwa [he] at hj

private theorem alignRationalMaps {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {I : Type v} [Countable I] (P : ProbabilityMeasure Ω)
    (R : Ω → ℚ → Readings r) (hR : Measurable R)
    (hstat : Stationary (P.map (fun x j s => R x (site j s))))
    (c d : I → ℕ+) (J : I → ℕ → ℂ)
    (L : ℚ → I → Fin r → Readings r → ℂ) (hL : ∀ s i k, Measurable (L s i k))
    (hprob : ∀ (s : ℚ) i k, TendstoInMeasure (P.map R : Measure (ℚ → Readings r))
        (fun D w => liftTruncation (J i) (c i) (d i) D (fun p => w s p.1 p.2 k))
        atTop (fun w => L s i k (w s))) :
    ∀ᵐ x ∂(P : Measure _), ∀ j s,
      filterMap (L (site j s)) (R x (site j s)) = filterMap (L s.val) (R x (site j s)) := by
  have hX : Measurable (fun x : Ω => fun j s => R x (site j s)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun s =>
      (measurable_pi_apply (site j s)).comp hR
  have hm (j : ℤ) (s : Fraction) :
      (P.map R).map (fun w => w (site j s)) = (P.map R).map (fun w => w s.val) := by
    have h := stationary_eval_law hstat j s
    have he (i : ℤ) : Measurable (fun x : Path (Fraction → Readings r) => x i s) :=
      (measurable_pi_apply s).comp (measurable_pi_apply i)
    rw [probabilityMap_map _ hX (he j), probabilityMap_map _ hX (he 0)] at h
    rw [probabilityMap_map _ hR (measurable_pi_apply (site j s)),
      probabilityMap_map _ hR (measurable_pi_apply s.val)]
    simpa only [Function.comp_def, site, Int.cast_zero, zero_add] using h
  simp_rw [ae_all_iff]
  intro j s
  have hAe (i : I) (k : Fin r) :
      ∀ᵐ x ∂(P : Measure _), L (site j s) i k (R x (site j s)) =
        L s.val i k (R x (site j s)) := by
    let T (D : ℕ) (w : Readings r) :=
      liftTruncation (J i) (c i) (d i) D (fun p => w p.1 p.2 k)
    have hT (D : ℕ) : Measurable (T D) :=
      (TailLimits.continuous_liftSum (J i) D).measurable.comp (measurable_pi_iff.mpr fun p =>
        (measurable_pi_apply k).comp ((measurable_pi_apply (liftLabel (c i) (d i) p).2).comp
          (measurable_pi_apply (liftLabel (c i) (d i) p).1)))
    have hconv (q : ℚ) :
        TendstoInMeasure ((P.map R).map (fun w => w q) : Measure (Readings r)) T atTop (L q i k) := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact (tendstoInMeasure_map_iff (measurable_pi_apply q) hT (hL q i k)).mpr (hprob q i k)
    have hh := hconv s.val
    rw [← hm j s] at hh
    have he := tendstoInMeasure_ae_unique (hconv (site j s)) hh
    rw [probabilityMap_map _ hR (measurable_pi_apply _), ProbabilityMeasure.toMeasure_map] at he
    exact (ae_map_iff (((measurable_pi_apply (site j s)).comp hR).aemeasurable)
      (measurableSet_eq_fun (hL (site j s) i k) (hL s.val i k))).mp he
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hAe i)] with x hx
  exact funext fun i => funext (hx i)

theorem rationalConvolutions_conditional
    (hnoise : rationalNoiseStatement.{u}) : rationalConvolutionsStatement.{u,v} := by
  intro A _ _ _ V Q W D G hV hstable hW hG hreduce m r b N obs hN ht hI hres ν hweak
    I _ c d J hJ
  obtain ⟨L, hL, hprob, hjoint⟩ :=
    rationalLiftLimits N hN (fun j => observe V (obs j)) c d J ν hJ hweak
  refine ⟨L, hL, hprob, hjoint, ?_⟩
  obtain ⟨φ, t, C, P, ρ, hρ, hφ, hpoly, hphase, hlim, hν, hpos, hp, hn, hrecover,
    hstationary, hentropy, K, hK, k, hk, heq, hgroup⟩ :=
    hnoise V Q W D G hV hstable hW hG hreduce b N obs hN ht hI hres ν hweak
  have hR : Measurable (readings (D := D) (G := G) (m := m) (r := r)) :=
    measurable_pi_iff.mpr fun s => measurable_fst.comp ((measurable_pi_apply s).comp measurable_snd)
  have hX : Measurable (observed (D := D) (G := G) (m := m) (r := r)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun s =>
      (measurable_pi_apply (site j s)).comp hR
  have hB : Measurable (background (D := D) (G := G) (m := m) (r := r)) := by
    apply measurable_pi_iff.mpr
    intro j
    have htranslate : Measurable (ResidueSpecs.translateValue j) :=
      (continuous_id.add continuous_const).measurable
    exact ((htranslate.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk
      (measurable_pi_iff.mpr fun s => (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp ((measurable_pi_apply (site j s)).comp measurable_snd)))))
  have hstat : Stationary (P.map observed) := by
    let T (x : Path ((PartialDilationsSpec.Space × (Fraction → RotatedScaleSpec.Torus D G)) ×
        (Fraction → Readings r))) := fun j : ℤ => (x j).2
    have hT : Measurable T :=
      measurable_pi_iff.mpr fun j => measurable_snd.comp (measurable_pi_apply j)
    have h := stationary_map hstationary hT (Eventually.of_forall fun _ => rfl)
    simpa only [probabilityMap_map _ (measurable_pairPaths hB hX) hT, T, Function.comp_def, pairPaths] using h
  refine ⟨φ, t, P, hφ, hlim, hν, hentropy, ?_, ?_⟩
  · apply alignRationalMaps P readings hR hstat c d J L hL
    simpa only [hν] using hprob
  let F (s : Fraction) := filterMap (L s.val)
  have hF (s : Fraction) : Measurable (F s) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => hL s.val i k
  let f (a : Fraction → Readings r) (s : Fraction) := F s (a s)
  have hf : Measurable f :=
    measurable_pi_iff.mpr fun s => (hF s).comp (measurable_pi_apply s)
  have hi : ∀ᵐ x ∂(P : Measure _), ∀ j,
      iIndepFun (fun (s : Fraction) (a : Fraction → Readings r) => a s) (K x j : Measure _) := by
    have h := groupMarginalsIndependent hgroup
    rw [ProbabilityMeasure.toMeasure_map] at h
    filter_upwards [ae_of_ae_map hX.aemeasurable h, heq] with x hx he j
    rw [congrFun he j]
    exact hx j
  obtain ⟨k', hk', he', hg'⟩ := GroupDescent.sitewiseDescent P background observed
    (id : Fraction → Fraction) Function.injective_id F hF hB hX hstationary hentropy K hK hi
  refine ⟨fun x j => (K x j).map f, mapProduct hf hK, ?_, k', hk', ?_, hg'⟩
  · filter_upwards [hi] with x hx j
    exact (independent_map_iff (K x j) hf (fun s : Fraction => measurable_pi_apply s)).mpr
      ((hx j).comp F hF)
  · filter_upwards [he'] with x hx
    exact funext fun j => (hx j).symm

end
end ArithmeticShiftLaws.ConvolutionExtension

universe v8_closure_66474dafb150bfaa_u0 v8_closure_66474dafb150bfaa_u1 v8_closure_66474dafb150bfaa_u2
theorem _root_.«ArithmeticShiftLaws».«ConvolutionExtension».«affineBounds» : _root_.«ArithmeticShiftLaws».«ConvolutionExtensionSpec».«affineBoundsStatement» :=
  @_root_.«ArithmeticShiftLaws».«ConvolutionExtension».«affineBounds_conditional»
theorem _root_.«ArithmeticShiftLaws».«ConvolutionExtension».«affineLimits» : _root_.«ArithmeticShiftLaws».«ConvolutionExtensionSpec».«affineLimitsStatement».{v8_closure_66474dafb150bfaa_u0, v8_closure_66474dafb150bfaa_u1, v8_closure_66474dafb150bfaa_u2} :=
  @_root_.«ArithmeticShiftLaws».«ConvolutionExtension».«affineLimits_conditional».{v8_closure_66474dafb150bfaa_u0, v8_closure_66474dafb150bfaa_u1, v8_closure_66474dafb150bfaa_u2}
theorem _root_.«ArithmeticShiftLaws».«ConvolutionExtension».«rationalConvolutions» : _root_.«ArithmeticShiftLaws».«ConvolutionExtensionSpec».«rationalConvolutionsStatement».{v8_closure_66474dafb150bfaa_u0, v8_closure_66474dafb150bfaa_u1} :=
  @_root_.«ArithmeticShiftLaws».«ConvolutionExtension».«rationalConvolutions_conditional».{v8_closure_66474dafb150bfaa_u0, v8_closure_66474dafb150bfaa_u1} (@_root_.«ArithmeticShiftLaws».«RationalNoise».«rationalNoise».{v8_closure_66474dafb150bfaa_u0})
