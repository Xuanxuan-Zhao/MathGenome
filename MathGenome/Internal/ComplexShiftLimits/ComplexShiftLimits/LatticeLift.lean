import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeLift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

set_option maxHeartbeats 450000

namespace ComplexShiftLimits

noncomputable section

abbrev projectWord := @LatticeLiftSpec.projectWord
abbrev projectedLaw := @LatticeLiftSpec.projectedLaw
abbrev wordCharacter := @LatticeLiftSpec.wordCharacter
abbrev tagWord := @LatticeLiftSpec.tagWord
abbrev DeterminesWeightedMoments := @LatticeLiftSpec.DeterminesWeightedMoments

local notation "Path" => ShiftSpec.Path
local notation "Law" => ShiftSpec.ProcessLaw

variable {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
variable (b : Module.Basis (Fin m) ℤ Λ)

theorem canonicalTorusSection : LatticeLiftSpec.canonicalTorusSectionStatement := by
  intro s m Λ b
  apply torusSection_isSection
  obtain ⟨_, _, _, _, _, _, σ, _, _, _, _, _, _, hm, hr⟩ := torusProjectionDiagonal b
  exact ⟨σ, hm, hr⟩

private theorem measurable_tagWord {σ : Torus m → Torus s} (hσ : IsMeasurableTorusSection b σ) :
    Measurable (tagWord b σ hσ) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.subtype_mk
  exact ((hσ.1.comp ((continuous_torusProjection b).measurable.comp
    (measurable_pi_apply j))).inv).mul (measurable_pi_apply j)

private def sampleWord (σ : Torus m → Torus s) (w : Path (Torus m))
    (e : Path (torusKernel b)) : Path (Torus s) :=
  fun j => σ (w j) * (e j : Torus s)

private theorem measurable_sampleWord (σ : Torus m → Torus s) (w : Path (Torus m)) :
    Measurable (sampleWord b σ w) :=
  Measurable.of_eval fun j =>
    measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply j))

private abbrev haarPath : Measure (Path (torusKernel b)) :=
  (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) : Measure (Path (torusKernel b)))

private theorem liftKernel_eq_map (w : Path (Torus m)) :
    torusLiftKernel b w = (haarPath b).map (sampleWord b (torusSection b) w) := rfl

private theorem project_sampleWord {σ : Torus m → Torus s}
    (hσ : IsMeasurableTorusSection b σ) (w : Path (Torus m)) (e : Path (torusKernel b)) :
    projectWord b (sampleWord b σ w e) = w := by
  funext j
  have he : torusProjection b (e j : Torus s) = 1 := (e j).property
  change torusProjection b (σ (w j) * (e j : Torus s)) = w j
  rw [map_mul, hσ.2 _, he, mul_one]

private theorem tag_sampleWord {σ : Torus m → Torus s}
    (hσ : IsMeasurableTorusSection b σ) (w : Path (Torus m)) (e : Path (torusKernel b)) :
    tagWord b σ hσ (sampleWord b σ w e) = e := by
  funext j
  apply Subtype.ext
  change (σ (projectWord b (sampleWord b σ w e) j))⁻¹ *
    (σ (w j) * (e j : Torus s)) = (e j : Torus s)
  rw [project_sampleWord b hσ, inv_mul_cancel_left]

private theorem map_tagTranslation (a : Path (torusKernel b)) :
    (haarPath b).map (fun e j => a j * e j) = (haarPath b) := by
  change (Measure.infinitePi (fun _ : ℤ => (torusKernelHaar b : Measure (torusKernel b)))).map _ = _
  rw [Measure.infinitePi_map_pi (fun _ : ℤ => (torusKernelHaar b : Measure (torusKernel b)))
    (f := fun (j : ℤ) (e : torusKernel b) => a j * e)
    (fun j => measurable_const.mul measurable_id)]
  congr 1
  funext j
  exact (measurePreserving_mul_left (torusKernelHaar b : Measure (torusKernel b)) (a j)).map_eq

theorem torusLiftSectionIndependent : LatticeLiftSpec.torusLiftSectionIndependentStatement := by
  intro s m Λ b σ hσ
  ext w t ht
  have hτ := canonicalTorusSection b
  let a : Path (torusKernel b) := fun j =>
    ⟨(torusSection b (w j))⁻¹ * σ (w j), by
      change torusProjection b ((torusSection b (w j))⁻¹ * σ (w j)) = 1
      rw [map_mul, map_inv, hτ.2 _, hσ.2 _, inv_mul_cancel]⟩
  rw [torusLiftKernelWithSection_apply, liftKernel_eq_map]
  change (haarPath b).map (sampleWord b σ w) t = _
  have heq : sampleWord b σ w = sampleWord b (torusSection b) w ∘ (fun e j => a j * e j) := by
    funext e j
    change σ (w j) * (e j : Torus s) =
      torusSection b (w j) * (((torusSection b (w j))⁻¹ * σ (w j)) * (e j : Torus s))
    rw [← mul_assoc, mul_inv_cancel_left]
  have ha : Measurable (fun (e : Path (torusKernel b)) j => a j * e j) :=
    Measurable.of_eval fun j => measurable_const.mul (measurable_pi_apply j)
  rw [heq, ← Measure.map_map (measurable_sampleWord b _ _) ha, map_tagTranslation b]

theorem torusLiftConditionalProduct : LatticeLiftSpec.torusLiftConditionalProductStatement := by
  intro s m Λ b w
  rw [liftKernel_eq_map]
  constructor
  · change (Measure.infinitePi (fun _ : ℤ => (torusKernelHaar b : Measure (torusKernel b)))).map _ = _
    exact Measure.infinitePi_map_pi (fun _ : ℤ => (torusKernelHaar b : Measure (torusKernel b)))
      (f := fun (j : ℤ) (e : torusKernel b) => torusSection b (w j) * (e : Torus s))
      (fun j => measurable_const.mul measurable_subtype_coe)
  · rw [Measure.map_map (LatticeLiftSpec.measurable_projectWord b) (measurable_sampleWord b _ _)]
    have h : projectWord b ∘ sampleWord b (torusSection b) w = fun _ => w :=
      funext (project_sampleWord b (canonicalTorusSection b) w)
    rw [h, Measure.map_const, measure_univ, one_smul]

private theorem continuous_wordCharacter (F : Finset ℤ) (v : ℤ → ExponentVector s) :
    Continuous (wordCharacter F v) := by
  apply continuous_finsetProd
  intro j hj
  apply continuous_subtype_val.comp
  change Continuous (fun x : Path (Torus s) => ∏ i : Fin s, x j i ^ v j i)
  exact continuous_finsetProd _ fun i _ => (((continuous_apply i).comp
    (continuous_apply j)).zpow _)

private theorem norm_wordCharacter (F : Finset ℤ) (v : ℤ → ExponentVector s)
    (x : Path (Torus s)) : ‖wordCharacter F v x‖ = 1 := by
  simp [wordCharacter, LatticeLiftSpec.wordCharacter, norm_prod]

private theorem integrable_wordCharacter (μ : Measure (Path (Torus s))) [IsFiniteMeasure μ]
    (F : Finset ℤ) (v : ℤ → ExponentVector s) : Integrable (wordCharacter F v) μ :=
  Integrable.of_bound (continuous_wordCharacter F v).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => (norm_wordCharacter F v x).le)

private theorem character_mul (v : ExponentVector s) (x y : Torus s) :
    NoiseSpec.torusCharacter v (x * y) = NoiseSpec.torusCharacter v x * NoiseSpec.torusCharacter v y := by
  simp [NoiseSpec.torusCharacter, mul_zpow, Finset.prod_mul_distrib]

private theorem fibreMoment_zero (w : Path (Torus m)) (F : Finset ℤ)
    (v : ℤ → ExponentVector s) {j : ℤ} (hj : j ∈ F) (hv : v j ∉ Λ) :
    (∫ x, wordCharacter F v x ∂(torusLiftKernel b w)) = 0 := by
  classical
  obtain ⟨z, hz, hne⟩ : ∃ z ∈ torusKernel b, torusCharacter (v j) z ≠ 1 := by
    by_contra! hn
    exact hv ((torusKernelAnnihilator b (v j)).mp hn)
  let a : Path (torusKernel b) := fun i => if i = j then ⟨z, hz⟩ else 1
  let T : Path (torusKernel b) → Path (torusKernel b) := fun e i => a i * e i
  let f : Path (torusKernel b) → ℂ :=
    fun e => wordCharacter F v (sampleWord b (torusSection b) w e)
  have hm : Measurable T := Measurable.of_eval fun _ =>
    measurable_const.mul (measurable_pi_apply _)
  have hfm : Measurable f := (continuous_wordCharacter F v).measurable.comp
    (measurable_sampleWord b _ w)
  have heq : ∀ e, f (T e) = (torusCharacter (v j) z : ℂ) * f e := by
    intro e
    dsimp [f, wordCharacter, LatticeLiftSpec.wordCharacter]
    rw [← Finset.insert_erase hj, Finset.prod_insert (Finset.notMem_erase j F),
      Finset.prod_insert (Finset.notMem_erase j F)]
    have hsite : sampleWord b (torusSection b) w (T e) j =
        z * sampleWord b (torusSection b) w e j := by
      have haj : a j = ⟨z, hz⟩ := by simp [a]
      simp only [sampleWord, T, haj, Subgroup.coe_mul]
      ac_rfl
    rw [hsite, character_mul, Circle.coe_mul, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [sampleWord, T, a, hij]
  have hinv : (∫ e, f (T e) ∂(haarPath b)) = ∫ e, f e ∂(haarPath b) := by
    rw [← integral_map hm.aemeasurable hfm.aestronglyMeasurable, map_tagTranslation b]
  simp_rw [heq, integral_const_mul] at hinv
  have hz' : (torusCharacter (v j) z : ℂ) ≠ 1 :=
    fun h => hne (Subtype.ext h)
  have hzero : (∫ e, f e ∂(haarPath b)) = 0 := by
    by_contra h
    exact hz' ((mul_right_cancel₀ h) (hinv.trans (one_mul _).symm))
  rw [liftKernel_eq_map, integral_map (measurable_sampleWord b _ w).aemeasurable
    (continuous_wordCharacter F v).aestronglyMeasurable]
  exact hzero

theorem torusLiftOffLatticeMoment : LatticeLiftSpec.torusLiftOffLatticeMomentStatement := by
  intro s m Λ b W F v hv
  obtain ⟨j, hj, hnv⟩ := hv
  change ∫ x, wordCharacter F v x ∂(torusLiftKernel b ∘ₘ (W : Measure _)) = 0
  rw [Measure.comp_eq_comp_const_apply, ProbabilityTheory.Kernel.integral_comp
    (integrable_wordCharacter _ F v)]
  simp only [Kernel.const_apply]
  simp_rw [fibreMoment_zero b _ F v hj hnv]
  exact integral_zero _ _

private theorem projectedLaw_lift (W : Law (Torus m)) :
    projectedLaw b (torusLiftLaw b W) = W := by
  apply ProbabilityMeasure.toMeasure_injective
  change (torusLiftKernel b ∘ₘ (W : Measure _)).map (projectWord b) = _
  rw [Measure.map_comp _ _ (LatticeLiftSpec.measurable_projectWord b)]
  have h : (torusLiftKernel b).map (projectWord b) = Kernel.id := by
    ext w t ht
    exact congrArg (fun μ : Measure (Path (Torus m)) => μ t)
      ((Kernel.map_apply _ (LatticeLiftSpec.measurable_projectWord b) w).trans
        (torusLiftConditionalProduct b w).2)
  rw [h, Measure.id_comp]

private theorem moment_projected (X : Law (Torus s)) (F : Finset ℤ)
    (u : ℤ → ExponentVector m) :
    mixedTorusMoment (projectedLaw b X) F u =
      mixedTorusMoment X F (fun j => latticeRowMap b (u j)) := by
  change (∫ y, wordCharacter F u y ∂((X : Measure _).map (projectWord b))) = _
  rw [integral_map (LatticeLiftSpec.measurable_projectWord b).aemeasurable
    (continuous_wordCharacter F u).aestronglyMeasurable]
  simp only [wordCharacter, LatticeLiftSpec.wordCharacter,
    LatticeLiftSpec.projectWord, mixedTorusMoment, LatticeSpec.mixedTorusMoment,
    torusCharacter_latticeRowMap]

theorem torusLiftOnLatticeMoment : LatticeLiftSpec.torusLiftOnLatticeMomentStatement := by
  intro s m Λ b W F u
  exact (moment_projected b (torusLiftLaw b W) F u).symm.trans
    (congrArg (fun X => mixedTorusMoment X F u) (projectedLaw_lift b W))

theorem torusLiftMomentCoordinates : LatticeLiftSpec.torusLiftMomentCoordinatesStatement := by
  classical
  intro s m Λ b F v hv
  refine ⟨fun j => if hj : j ∈ F then b.equivFun ⟨v j, hv j hj⟩ else 0, ?_⟩
  intro j hj
  simp [hj, latticeRowMap_eq_subtype_comp]

private theorem wordCharacter_congr {F : Finset ℤ} {u v : ℤ → ExponentVector s}
    (h : ∀ j ∈ F, u j = v j) (x : Path (Torus s)) :
    wordCharacter F u x = wordCharacter F v x := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [h j hj]

private theorem wordLaw_unique (X Y : Law (Torus s))
    (h : ∀ F v, mixedTorusMoment X F v = mixedTorusMoment Y F v) : X = Y := by
  classical
  let flatten : Path (Torus s) → (ℤ × Fin s → Circle) := fun x p => x p.1 p.2
  let expand : (ℤ × Fin s → Circle) → Path (Torus s) := fun x j i => x (j, i)
  have hf : Measurable flatten := Measurable.of_eval fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have he : Measurable expand := Measurable.of_eval fun j =>
    Measurable.of_eval fun i => measurable_pi_apply (j, i)
  have hflat : X.map flatten = Y.map flatten := by
    apply (FourierTests.torusLaw_eq_iff_moments _ _).mpr
    intro H a
    let F := H.image Prod.fst
    let v : ℤ → ExponentVector s := fun j i => if (j, i) ∈ H then a (j, i) else 0
    have hmono (x : Path (Torus s)) :
        ShiftLimits.MomentsSpec.circleMonomial H a (flatten x) = wordCharacter F v x := by
      change (∏ p ∈ H, (x p.1 p.2 : ℂ) ^ a p) =
        ∏ j ∈ F, Circle.coeHom (∏ i : Fin s, x j i ^ v j i)
      simp only [map_prod, map_zpow]
      rw [← Finset.prod_product F Finset.univ (fun p : ℤ × Fin s =>
        Circle.coeHom (x p.1 p.2) ^ v p.1 p.2)]
      calc
        _ = ∏ p ∈ H, (x p.1 p.2 : ℂ) ^ v p.1 p.2 := by
          apply Finset.prod_congr rfl
          rintro ⟨j, i⟩ hi
          simp [v, hi]
        _ = _ := by
          apply Finset.prod_subset
          · rintro ⟨j, i⟩ hi
            exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hi, Finset.mem_univ _⟩
          · rintro ⟨j, i⟩ _ hi
            simp [v, hi]
    have hmap (Z : Law (Torus s)) :
        ShiftLimits.TorusTestsSpec.moment (Z.map flatten) H a = mixedTorusMoment Z F v := by
      have hm : Continuous (ShiftLimits.MomentsSpec.circleMonomial H a) :=
        (FourierTests.cylinderMonomial H a).continuous
      change (∫ q, ShiftLimits.MomentsSpec.circleMonomial H a q
        ∂((Z : Measure _).map flatten)) = _
      rw [integral_map hf.aemeasurable hm.aestronglyMeasurable]
      simp only [hmono]
      rfl
    rw [hmap, hmap, h]
  apply ProbabilityMeasure.toMeasure_injective
  have hm := congrArg (fun ν : ProbabilityMeasure (ℤ × Fin s → Circle) =>
    (ν : Measure _).map expand) hflat
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_map he hf,
    show expand ∘ flatten = id from rfl, Measure.map_id] using hm

theorem torusLawReconstruction : LatticeLiftSpec.torusLawReconstructionStatement := by
  classical
  intro s m Λ b X hX
  apply wordLaw_unique
  intro F v
  by_cases hv : ∃ j ∈ F, v j ∉ Λ
  · refine Eq.trans ?_ (torusLiftOffLatticeMoment b _ F v hv).symm
    by_contra h
    obtain ⟨j, hj, hnj⟩ := hv
    exact hnj (hX (mem_characterLattice_of_mixedTorusMoment_ne_zero hj h))
  · push Not at hv
    obtain ⟨u, hu⟩ := torusLiftMomentCoordinates b F v hv
    have hcongr (Y : Law (Torus s)) :
        mixedTorusMoment Y F v = mixedTorusMoment Y F (fun j => latticeRowMap b (u j)) :=
      integral_congr_ae (Filter.Eventually.of_forall
        (wordCharacter_congr (fun j hj => (hu j hj).symm)))
    exact (hcongr X).trans ((moment_projected b X F u).symm.trans
      ((torusLiftOnLatticeMoment b (projectedLaw b X) F u).symm.trans
        (hcongr (torusLiftLaw b (projectedLaw b X))).symm))

theorem projectedFullLattice : LatticeLiftSpec.projectedFullLatticeStatement := by
  intro s m X b
  let L := characterLattice (projectedLaw b X)
  have hle : characterLattice X ≤ L.map (latticeRowMap b) := by
    apply Submodule.span_le.mpr
    rintro w ⟨F, v, j, hj, hn, rfl⟩
    have hmem (k : ℤ) (hk : k ∈ F) : v k ∈ characterLattice X :=
      mem_characterLattice_of_mixedTorusMoment_ne_zero hk hn
    obtain ⟨u, hu⟩ := torusLiftMomentCoordinates b F v hmem
    refine ⟨u j, ?_, hu j hj⟩
    apply mem_characterLattice_of_mixedTorusMoment_ne_zero hj
    rw [moment_projected]
    exact fun he => hn ((integral_congr_ae (Filter.Eventually.of_forall
      (wordCharacter_congr (u := fun k => latticeRowMap b (u k)) hu))).symm.trans he)
  apply top_unique
  intro u _
  have hm : latticeRowMap b u ∈ characterLattice X := by
    exact Eq.mp (congrArg (fun L : Submodule ℤ (ExponentVector s) => latticeRowMap b u ∈ L)
      (latticeRowMap_range b)) ⟨u, rfl⟩
  obtain ⟨a, ha, he⟩ := hle hm
  rwa [← latticeRowMap_injective b he]

theorem torusLiftTagLaw : LatticeLiftSpec.torusLiftTagLawStatement := by
  classical
  intro s m Λ b σ hs W
  let f := fun x => (projectWord b x, tagWord b σ hs x)
  have hf : Measurable f :=
    (LatticeLiftSpec.measurable_projectWord b).prodMk (measurable_tagWord b hs)
  change (torusLiftKernel b ∘ₘ (W : Measure _)).map f = _
  rw [Measure.map_comp _ _ hf]
  apply Measure.ext_prod
  intro S U hS hU
  rw [Measure.bind_apply (hS.prod hU) (Kernel.aemeasurable _), Measure.prod_prod]
  have h (w : Path (Torus m)) :
      (Kernel.map (torusLiftKernel b) f) w (S ×ˢ U) = S.indicator (fun _ => (haarPath b) U) w := by
    have hk : torusLiftKernel b w = torusLiftKernelWithSection b σ hs.1 w :=
      congrArg (fun k : Kernel (Path (Torus m)) (Path (Torus s)) => k w)
        (torusLiftSectionIndependent b hs).symm
    rw [Kernel.map_apply _ hf, hk, torusLiftKernelWithSection_apply]
    change ((haarPath b).map (sampleWord b σ w)).map f (S ×ˢ U) = _
    rw [Measure.map_map hf (measurable_sampleWord b _ _)]
    have he : f ∘ sampleWord b σ w = fun e => (w, e) := by
      funext e
      exact Prod.ext (project_sampleWord b hs w e) (tag_sampleWord b hs w e)
    rw [he, Measure.map_apply measurable_prodMk_left (hS.prod hU)]
    by_cases hw : w ∈ S
    · simp [hw]
    · simp [hw]
  simp_rw [h]
  rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, mul_comm]

private theorem finiteTagLaw {σ : Torus m → Torus s} (hσ : IsMeasurableTorusSection b σ)
    (ν : Measure (Path (Torus s))) [IsFiniteMeasure ν]
    (hν : ∀ F v, (∃ j ∈ F, v j ∉ Λ) → (∫ x, wordCharacter F v x ∂ν) = 0) :
    ν.map (fun x => (projectWord b x, tagWord b σ hσ x)) =
      (ν.map (projectWord b)).prod (haarPath b) := by
  let p : FiniteMeasure (Path (Torus s)) := ⟨ν, inferInstance⟩
  let X := p.normalize
  let f := fun x => (projectWord b x, tagWord b σ hσ x)
  have hscale : ν = p.mass • (X : Measure (Path (Torus s))) :=
    congrArg (fun a : FiniteMeasure (Path (Torus s)) => (a : Measure (Path (Torus s))))
      p.self_eq_mass_smul_normalize
  have hf : ν.map f = (ν.map (projectWord b)).prod (haarPath b) := by
    by_cases hn : p.mass = 0
    · rw [hscale, hn]
      simp
    have hX : characterLattice X ≤ Λ := by
      apply Submodule.span_le.mpr
      rintro w ⟨F, v, j, hj, hm, rfl⟩
      by_contra hj'
      have hz := hν F v ⟨j, hj, hj'⟩
      rw [hscale, integral_smul_nnreal_measure, smul_eq_zero] at hz
      exact hm (hz.resolve_left (by exact_mod_cast hn))
    have htag := torusLiftTagLaw b hσ (projectedLaw b X)
    have hr := torusLawReconstruction b X hX
    change ((torusLiftLaw b (projectedLaw b X) : Law (Torus s)) : Measure _).map f =
      ((X : Measure _).map (projectWord b)).prod (haarPath b) at htag
    have htagX : (X : Measure (Path (Torus s))).map f =
        ((X : Measure (Path (Torus s))).map (projectWord b)).prod (haarPath b) :=
      (congrArg (fun Y : Law (Torus s) => (Y : Measure (Path (Torus s))).map f) hr).trans htag
    have hp := LatticeLiftSpec.measurable_projectWord b
    have hf : Measurable f := hp.prodMk (measurable_tagWord b hσ)
    rw [hscale, Measure.map_smul p.mass hf.aemeasurable, Measure.map_smul p.mass hp.aemeasurable,
      Measure.prod_smul_left, htagX]
  exact hf

theorem weightedTorusLiftTagLaw : LatticeLiftSpec.weightedTorusLiftTagLawStatement := by
  intro s m Λ b σ hσ A _ μ hμ
  let T := Path (Torus s)
  let g := projectWord b
  let t := tagWord b σ hσ
  let f : T × A → (Path (Torus m) × A) × Path (torusKernel b) :=
    fun p => ((g p.1, p.2), t p.1)
  let f₀ : T × A → Path (Torus m) × A := fun p => (g p.1, p.2)
  have hg : Measurable g := LatticeLiftSpec.measurable_projectWord b
  have ht : Measurable t := measurable_tagWord b hσ
  have hf₀ : Measurable f₀ := (hg.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable f := hf₀.prodMk (ht.comp measurable_fst)
  change (μ : Measure (T × A)).map f = ((μ : Measure (T × A)).map f₀).prod (haarPath b)
  apply Measure.ext_prod₃'
  intro S U C hS hU hC
  let ν : Measure T := ((μ : Measure (T × A)).restrict (Prod.snd ⁻¹' U)).map Prod.fst
  have htag := finiteTagLaw b hσ ν (by
    intro F v hv
    change (∫ x, wordCharacter F v x ∂ν) = 0
    rw [integral_map measurable_fst.aemeasurable
      (continuous_wordCharacter F v).aestronglyMeasurable]
    exact hμ F v hv U hU)
  have heq := congrArg (fun κ : Measure (Path (Torus m) × Path (torusKernel b)) =>
    κ (S ×ˢ C)) htag
  rw [Measure.prod_prod, Measure.map_apply (hg.prodMk ht) (hS.prod hC),
    Measure.map_apply hg hS] at heq
  change ((μ : Measure (T × A)).restrict (Prod.snd ⁻¹' U)).map Prod.fst _ =
    ((μ : Measure (T × A)).restrict (Prod.snd ⁻¹' U)).map Prod.fst _ * (haarPath b) C at heq
  rw [Measure.map_apply measurable_fst ((hg.prodMk ht) (hS.prod hC)),
    Measure.map_apply measurable_fst (hg hS),
    Measure.restrict_apply (measurable_fst ((hg.prodMk ht) (hS.prod hC))),
    Measure.restrict_apply (measurable_fst (hg hS))] at heq
  rw [Measure.map_apply hf ((hS.prod hU).prod hC), Measure.prod_prod,
    Measure.map_apply hf₀ (hS.prod hU)]
  have hleft : f ⁻¹' ((S ×ˢ U) ×ˢ C) =
      Prod.fst ⁻¹' ((fun x => (g x, t x)) ⁻¹' (S ×ˢ C)) ∩ Prod.snd ⁻¹' U := by
    ext p
    simp [f, and_left_comm, and_comm]
  have hright : f₀ ⁻¹' (S ×ˢ U) = Prod.fst ⁻¹' (g ⁻¹' S) ∩ Prod.snd ⁻¹' U := by
    ext p
    simp [f₀]
  rw [hleft, hright]
  exact heq

theorem determiningWeightsTorusLiftTagLaw :
    LatticeLiftSpec.determiningWeightsTorusLiftTagLawStatement := by
  intro s m Λ b σ hσ A _ μ weights hd hw
  apply weightedTorusLiftTagLaw b hσ μ
  intro F v hv
  exact hd (fun p => wordCharacter F v p.1)
    ((continuous_wordCharacter F v).measurable.comp measurable_fst)
    (fun p => (norm_wordCharacter F v p.1).le) (hw F v hv)

theorem determiningWeightsOfGeneratingEvents :
    LatticeLiftSpec.determiningWeightsOfGeneratingEventsStatement := by
  classical
  intro B A _ mA μ _ weights events hgen hpi hone happ g hg hg₁ hvan
  have htotal : ∫ p, g p ∂μ = 0 := by simpa using hvan _ hone
  have hgi : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hg₁)
  refine MeasurableSpace.induction_on_inter
    (C := fun U _ => (∫ p in Prod.snd ⁻¹' U, g p ∂μ) = 0) hgen hpi ?_ ?_ ?_ ?_
  · simp
  · intro U hU
    have hmU : MeasurableSet U := hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hU
    obtain ⟨w, hw, hw₁, hwlim⟩ := happ U hU
    have hlim : Tendsto (fun n => ∫ p, w n p.2 * g p ∂μ) atTop
        (𝓝 (∫ p, (Prod.snd ⁻¹' U).indicator g p ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      · intro n
        exact (((hw n).2.comp measurable_snd).mul hg).aestronglyMeasurable
      · exact integrable_const _
      · intro n
        exact Eventually.of_forall fun p => by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hw₁ n p.2) (norm_nonneg _)).trans
            (by simpa using hg₁ p)
      · apply Eventually.of_forall
        intro p
        have he : (Prod.snd ⁻¹' U).indicator g p = U.indicator (fun _ => 1) p.2 * g p := by
          by_cases hp : p.2 ∈ U <;> simp [hp]
        rw [he]
        exact (hwlim p.2).mul_const _
    have hs : (∫ p, (Prod.snd ⁻¹' U).indicator g p ∂μ) = 0 :=
      tendsto_nhds_unique hlim (by
        simp_rw [fun n => hvan (w n) (hw n).1]
        exact tendsto_const_nhds)
    rwa [integral_indicator (measurable_snd hmU)] at hs
  · intro U hm hU
    rw [Set.preimage_compl, setIntegral_compl (measurable_snd hm) hgi, htotal, hU, sub_zero]
  · intro U hd hm hU
    rw [Set.preimage_iUnion, integral_iUnion (fun i => measurable_snd (hm i))
      (fun i j hij => (hd hij).preimage _) hgi.integrableOn]
    simp_rw [hU, tsum_zero]

theorem weightedTorusLiftLaw : LatticeLiftSpec.weightedTorusLiftLawStatement := by
  intro s m Λ b σ hσ A _ μ weights hw hvan
  let f := fun (p : Path (Torus s) × A) =>
    ((projectWord b p.1, p.2), tagWord b σ hσ p.1)
  let rebuild := fun (p : (Path (Torus m) × A) × Path (torusKernel b)) =>
    (sampleWord b σ p.1.1 p.2, p.1.2)
  have hf : Measurable f :=
    (((LatticeLiftSpec.measurable_projectWord b).comp measurable_fst).prodMk
      measurable_snd).prodMk ((measurable_tagWord b hσ).comp measurable_fst)
  have hr : Measurable rebuild := by
    apply Measurable.prodMk _ (measurable_snd.comp measurable_fst)
    apply Measurable.of_eval
    intro j
    exact (hσ.1.comp ((measurable_pi_apply j).comp
      (measurable_fst.comp measurable_fst))).mul
      (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd))
  have he : rebuild ∘ f = id := by
    funext p
    refine Prod.ext ?_ ?_
    · funext j
      change σ (projectWord b p.1 j) *
        ((σ (projectWord b p.1 j))⁻¹ * p.1 j) = p.1 j
      exact mul_inv_cancel_left _ _
    · rfl
  have h := determiningWeightsTorusLiftTagLaw b hσ μ weights hw hvan
  have hh := congrArg (fun ν : Measure ((Path (Torus m) × A) × Path (torusKernel b)) =>
    ν.map rebuild) h
  change ((μ : Measure (Path (Torus s) × A)).map f).map rebuild = _ at hh
  rw [Measure.map_map hr hf, he, Measure.map_id] at hh
  exact hh

theorem residuePositionWeightsDetermine :
    LatticeLiftSpec.residuePositionWeightsDetermineStatement := by
  classical
  intro B R V _ mR _ mV _ μ _ cylinders hR hpi hU
  let closedSets : Set (Set V) := {S | IsClosed S}
  let boxes := Set.image2 (fun (U : Set R) (S : Set V) => U ×ˢ S) cylinders closedSets
  have hV : mV = MeasurableSpace.generateFrom closedSets :=
    (BorelSpace.measurable_eq (α := V)).trans (borel_eq_generateFrom_isClosed (α := V))
  have hspanR : IsCountablySpanning cylinders :=
    ⟨fun _ => Set.univ, fun _ => hU, Set.iUnion_const _⟩
  have hspanV : IsCountablySpanning closedSets :=
    ⟨fun _ => Set.univ, fun _ => isClosed_univ, Set.iUnion_const _⟩
  have hpiV : IsPiSystem closedSets :=
    fun _ hs _ ht _ => hs.inter ht
  apply determiningWeightsOfGeneratingEvents μ _ boxes
    (generateFrom_eq_prod hR.symm hV.symm hspanR hspanV).symm (hpi.prod hpiV)
  · exact ⟨Set.univ, hU, ContinuousMap.const V 1, by funext p; simp⟩
  · rintro _ ⟨U, hUc, S, hSc, rfl⟩
    have hmU : MeasurableSet U := hR.symm ▸ MeasurableSpace.measurableSet_generateFrom hUc
    obtain ⟨a, ha, halim, _⟩ := CompactTests.closedIndicatorApproximation V S hSc
    let g : ℕ → C(V, ℝ) := fun n => ⟨fun x => (a n x : ℝ),
      NNReal.continuous_coe.comp (a n).continuous⟩
    let w : ℕ → R × V → ℂ := fun n p => U.indicator (fun _ => (g n p.2 : ℂ)) p.1
    refine ⟨w, ?_, ?_, ?_⟩
    · intro n
      refine ⟨⟨U, hUc, g n, rfl⟩, ?_⟩
      change Measurable (fun p : R × V =>
        (Prod.fst ⁻¹' U).indicator (fun q => (g n q.2 : ℂ)) p)
      exact ((Complex.continuous_ofReal.comp (g n).continuous).measurable.comp
        measurable_snd).indicator (measurable_fst hmU)
    · intro n p
      by_cases hp : p.1 ∈ U
      · simpa [w, hp, g, Complex.norm_real] using
          (show (a n p.2 : ℝ) ≤ 1 from by exact_mod_cast ha n p.2)
      · simp [w, hp]
    · intro p
      by_cases hp : p.1 ∈ U
      · have h := (Complex.continuous_ofReal.comp NNReal.continuous_coe).continuousAt.tendsto.comp
          (halim p.2)
        by_cases hs : p.2 ∈ S <;> simpa [w, hp, hs, g, Function.comp_def] using h
      · simp [w, hp]

end

end ComplexShiftLimits
