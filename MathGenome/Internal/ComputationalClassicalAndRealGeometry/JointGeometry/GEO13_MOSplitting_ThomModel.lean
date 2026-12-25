import Mathlib.FieldTheory.Finiteness
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Telescope
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOSplitting_ThomModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomAction
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomAction
noncomputable section

open CategoryTheory
open CategoryTheory.Limits

set_option linter.style.haveILetI false
open JointGeometry.Spectra.Specs
open JointGeometry.EM.Specs
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.SpaceCofibers.Specs (pullback HasBasedInverse)
open JointGeometry.MO.Specs
open JointGeometry.MOClasses.Specs (stableThomSpectrum)
open JointGeometry.MOCoalgebra.Specs (StableModel Grade Total incl)
open JointGeometry.StableExact.Specs (Cohomology)
open JointGeometry.StableModels.Specs (SpectrumHomotopy)
open JointGeometry.Telescope.Specs

namespace JointGeometry.MOSplitting.ThomModel


/-- The structure map is determined by the line stabilization on finite disks. -/
theorem lineStabilization_maps_eq {maps maps' : StructureMaps}
    (h : UsesLineStabilization maps) (h' : UsesLineStabilization maps') : maps = maps' := by
  funext n
  apply BasedMap.ext
  intro x
  induction x using Quot.inductionOn with
  | _ tx =>
    obtain ⟨t, y⟩ := tx
    change maps n (suspMk _ t y) = maps' n (suspMk _ t y)
    induction y using Quot.inductionOn with
    | _ y =>
      rcases y with u | z
      · cases u
        change maps n (suspMk (thomStage n) t (thomStage n).point) =
          maps' n (suspMk (thomStage n) t (thomStage n).point)
        rw [suspMk_eq_point (Or.inr (Or.inr rfl))]
        exact (maps n).point_eq.trans (maps' n).point_eq.symm
      · induction z using Quot.inductionOn with
        | _ z =>
          obtain ⟨N, p⟩ := z
          exact (h n N t p).trans (h' n N t p).symm

theorem lineStabilization_spectra_eq {maps maps' : StructureMaps}
    (h : UsesLineStabilization maps) (h' : UsesLineStabilization maps')
    (hc : convenientStages (thomSpectrum maps))
    (hc' : convenientStages (thomSpectrum maps')) :
    stableThomSpectrum maps hc = stableThomSpectrum maps' hc' := by
  cases lineStabilization_maps_eq h h'
  rfl

private theorem exists_stageMap (D D' : Family.{0}) (n : ℕ) :
    ∃ f : BasedMap (D.K n).toBasedSpace (D'.K n).toBasedSpace,
      pullback F₂ n f (D'.universal n) = D.universal n := by
  obtain ⟨e, he⟩ := D'.represents n (D.K n)
  obtain ⟨a, ha⟩ := e.surjective (D.universal n)
  induction a using Quotient.inductionOn with
  | _ f => exact ⟨f, (he f).symm.trans ha⟩

private theorem stage_homotopy (D : Family.{0}) (n : ℕ) (X : BasedCW.{0})
    {f g : BasedMap X.toBasedSpace (D.K n).toBasedSpace}
    (h : pullback F₂ n f (D.universal n) = pullback F₂ n g (D.universal n)) :
    f.hom.HomotopicRel g.hom {X.point} := by
  obtain ⟨e, he⟩ := D.represents n X
  exact Quotient.exact (e.injective ((he f).trans (h.trans (he g).symm)))

private def freeMapHomotopy (n : ℕ) (E : ConvenientSpectrum.{0})
    {X : BasedSpace.{0}} (hX : IsCGWH X) {a b : BasedMap X (E.obj.stage n)}
    (h : a.hom.HomotopyRel b.hom {X.point}) :
    SpectrumHomotopy (freeExtension n E hX a).hom (freeExtension n E hX b).hom := by
  induction n generalizing E with
  | zero => exact StableModels.suspensionSpectrumExtensionHomotopy h
  | succ n ih =>
    let F : ConvenientSpectrum.{0} := ⟨forwardShift E.obj, fun k => E.property (k + 1)⟩
    let H := ih F h
    refine ⟨fun k => ?_, fun k s t x => ?_⟩
    · cases k with
      | zero => exact ContinuousMap.HomotopyRel.refl _ _
      | succ k => exact H.level k
    · cases k with
      | zero =>
        change PUnit at x
        cases x
        change H.level 0 (s, ((freeAt X hX n).obj.stage 0).point) =
          E.obj.structureMap 0 (suspMk _ t (E.obj.stage 0).point)
        have hp : H.level 0 (s, ((freeAt X hX n).obj.stage 0).point) =
            ((freeExtension n F hX a).hom.level 0) ((freeAt X hX n).obj.stage 0).point :=
          (H.level 0).prop' s _ (Set.mem_singleton _)
        rw [hp, BasedMap.point_eq, suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
        rfl
      | succ k => exact H.commute k s t x

open private freeExtension_natural freeExtension_start freeExtension_start_succ
  cast_comp_cast_id step_fac localizedPiComparison
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Telescope
private theorem transport_comp {X Y Y' Z Z' : BasedSpace.{0}}
    (h : Y = Y') (k : Z = Z') (a : BasedMap X Y) (b : BasedMap Y Z) :
    (cast (congrArg (fun T => BasedMap T Z') h) (k ▸ b)).comp (h ▸ a) =
      k ▸ b.comp a := by
  cases h
  cases k
  rfl

private theorem comp_transport_domain {X Y Y' Z : BasedSpace.{0}}
    (h : Y = Y') (a : BasedMap X Y) (b : BasedMap Y Z) :
    (cast (congrArg (fun T => BasedMap T Z) h) b).comp
      (cast (congrArg (BasedMap X) h) a) = b.comp a := by
  cases h
  rfl

private def transport_homotopy {X Y Z : BasedSpace.{0}} (h : Y = Z)
    {a b : BasedMap X Y} (H : a.hom.HomotopyRel b.hom {X.point}) :
    (show BasedMap X Z from h ▸ a).hom.HomotopyRel
      (show BasedMap X Z from h ▸ b).hom {X.point} := by
  cases h
  exact H

private def betweenStages (E F : ConvenientSpectrum.{0}) (n : ℕ)
    (f : BasedMap (E.obj.stage n) (F.obj.stage n)) : approximation E n ⟶ approximation F n :=
  freeExtension n _ (E.property n) ((freeAt_stage _ _ _).symm ▸ f)

private theorem betweenStages_eval (E F : ConvenientSpectrum.{0}) (n : ℕ)
    (f : BasedMap (E.obj.stage n) (F.obj.stage n)) :
    betweenStages E F n f ≫ approximationMap F n = freeExtension n F (E.property n) f := by
  unfold betweenStages
  erw [freeExtension_natural]
  congr 1
  unfold approximationMap
  erw [freeExtension_start]
  exact transport_comp (freeAt_stage _ _ _).symm rfl f (BasedMap.id _)

private theorem tail_comp_extension (E F : ConvenientSpectrum.{0}) (n : ℕ)
    (f : BasedMap (E.obj.stage n) (F.obj.stage n)) :
    tailInclusion E n ≫ freeExtension n F (E.property n) f =
      freeExtension (n+1) F _ ((F.obj.structureMap n).comp (suspMap f)) := by
  unfold tailInclusion
  erw [freeExtension_natural]
  congr 1
  erw [freeExtension_start_succ, cast_comp_cast_id]
  exact (freeAt_stage_succ _ _ _).symm

private theorem transition_comp_extension (E F : ConvenientSpectrum.{0}) (n : ℕ)
    (f : BasedMap (E.obj.stage (n+1)) (F.obj.stage (n+1))) :
    tailTransition E n ≫ freeExtension (n+1) F (E.property (n+1)) f =
      freeExtension (n+1) F _ (f.comp (E.obj.structureMap n)) := by
  unfold tailTransition
  erw [freeExtension_natural]
  congr 1
  erw [freeExtension_start]
  exact comp_transport_domain (freeAt_stage _ _ _).symm (E.obj.structureMap n) f

private theorem betweenStages_id (E : ConvenientSpectrum.{0}) (n : ℕ) :
    betweenStages E E n (BasedMap.id _) = 𝟙 (approximation E n) := by
  unfold betweenStages
  apply ObjectProperty.hom_ext
  apply SpectrumMap.ext
  intro k x
  induction n generalizing E k with
  | zero =>
    induction k with
    | zero => rfl
    | succ k ih =>
      induction x using Quot.ind with
      | mk x =>
        obtain ⟨t, x⟩ := x
        change suspMk _ t _ = suspMk _ t x
        exact congrArg (suspMk _ t) (ih x)
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih ⟨forwardShift E.obj, fun k => E.property (k+1)⟩ k x

private theorem betweenStages_comp (E F G : ConvenientSpectrum.{0}) (n : ℕ)
    (f : BasedMap (E.obj.stage n) (F.obj.stage n))
    (g : BasedMap (F.obj.stage n) (G.obj.stage n)) :
    betweenStages E F n f ≫ betweenStages F G n g = betweenStages E G n (g.comp f) := by
  unfold betweenStages
  erw [freeExtension_natural]
  congr 1
  erw [freeExtension_start]
  exact transport_comp (freeAt_stage _ _ _).symm (freeAt_stage _ _ _).symm f g

private theorem betweenStages_homotopy (E F : ConvenientSpectrum.{0}) (n : ℕ)
    {f g : BasedMap (E.obj.stage n) (F.obj.stage n)}
    (h : f.hom.HomotopicRel g.hom {(E.obj.stage n).point}) :
    stableLocalization.map (betweenStages E F n f) =
      stableLocalization.map (betweenStages E F n g) := by
  obtain ⟨H⟩ := h
  apply StableModels.localized_maps_eq_of_homotopy
  apply freeMapHomotopy
  exact transport_homotopy (freeAt_stage _ _ _).symm H

private theorem betweenStages_isIso (E F : ConvenientSpectrum.{0}) (n : ℕ)
    {f : BasedMap (E.obj.stage n) (F.obj.stage n)} (hf : HasBasedInverse f) :
    IsIso (stableLocalization.map (betweenStages E F n f)) := by
  obtain ⟨g, hgf, hfg⟩ := hf
  refine ⟨⟨stableLocalization.map (betweenStages F E n g), ?_, ?_⟩⟩
  · rw [← Functor.map_comp, betweenStages_comp,
      betweenStages_homotopy E E n hgf, betweenStages_id]
    exact stableLocalization.map_id _
  · rw [← Functor.map_comp, betweenStages_comp,
      betweenStages_homotopy F F n hfg, betweenStages_id]
    exact stableLocalization.map_id _

open private pullback_comp_apply pullback_id_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
private theorem hasInverse_stageMap (D D' : Family.{0}) (n : ℕ)
    (f : BasedMap (D.K n).toBasedSpace (D'.K n).toBasedSpace)
    (hf : pullback F₂ n f (D'.universal n) = D.universal n) : HasBasedInverse f := by
  obtain ⟨g, hg⟩ := exists_stageMap D' D n
  refine ⟨g, stage_homotopy D n (D.K n) ?_, stage_homotopy D' n (D'.K n) ?_⟩
  · rw [pullback_comp_apply, hg, hf, pullback_id_apply]
  · rw [pullback_comp_apply, hf, hg, pullback_id_apply]

open private normalized_suspension_unique from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM

open private suspensionBasedCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW

private theorem compatible_stageMaps (D D' : Family.{0})
    (f : ∀ n, BasedMap (D.K n).toBasedSpace (D'.K n).toBasedSpace)
    (hf : ∀ n : ℕ, pullback F₂ (n : ℤ) (f n) (D'.universal n) = D.universal n)
    (n : ℕ) :
    ((D'.sigma n).comp (suspMap (f n))).hom.HomotopicRel
      ((f (n+1)).comp (D.sigma n)).hom {(suspension (D.K n).toBasedSpace).point} := by
  let X := suspensionBasedCW (D.K n)
  let l := (D'.sigma n).comp (suspMap (f n))
  let r := (f (n+1)).comp (D.sigma n)
  have h : pullback F₂ (n+1 : ℤ) l (D'.universal (n+1)) =
      pullback F₂ (n+1 : ℤ) r (D'.universal (n+1)) := by
    dsimp only [l, r]
    have hnext := hf (n + 1)
    change pullback F₂ (n + 1 : ℤ) (f (n + 1)) (D'.universal (n + 1)) =
      D.universal (n + 1) at hnext
    rw [pullback_comp_apply, pullback_comp_apply, hnext, D.universalSuspension,
      D'.universalSuspension]
    have hs := normalized_suspension_unique (D.K n) n (D.normalized _ _) (D'.normalized _ _)
    have hn := ConcreteCategory.congr_hom (D'.natural (f n) n) (D'.universal n)
    change (D'.suspensionIso (D.K n) n).hom (pullback F₂ n (f n) (D'.universal n)) =
      pullback F₂ (n+1 : ℤ) (suspMap (f n)) ((D'.suspensionIso (D'.K n) n).hom (D'.universal n)) at hn
    rw [hf, ← hs] at hn
    exact hn.symm
  exact stage_homotopy D' (n+1) X h

set_option backward.isDefEq.respectTransparency false in
/-- The stage maps representing the universal classes assemble to a stable
coefficient equivalence via the telescope. -/
private theorem coefficientSpectrumIso (D D' : Family.{0}) :
    Nonempty (localized (spectrum D) ≅ localized (spectrum D')) := by
  let E := spectrum D
  let F := spectrum D'
  choose f hf using exists_stageMap D D'
  obtain ⟨P, hmilnor⟩ := Telescope.milnorExact.{0}
  letI := P
  obtain ⟨h, hpres⟩ := Telescope.cofiberPresentation.{0} P
  have hCW : HasCWStages E.obj := fun n => ⟨D.K n, Homeomorph.refl _, rfl⟩
  obtain ⟨hA, ⟨pres⟩⟩ := hpres E hCW
  let i (n : ℕ) := stableLocalization.map (approximationMap E n)
  let j (n : ℕ) := stableLocalization.map (approximationMap F n)
  let b (n : ℕ) := stableLocalization.map (betweenStages E F n (f n))
  let t (n : ℕ) := step E n (h E)
  let x (n : ℕ) : localized (approximation E n) ⟶ localized F := b n ≫ j n
  have hx (n : ℕ) : x n = t n ≫ x (n+1) := by
    let l := stableLocalization.map (tailInclusion E n)
    letI : IsIso l := convenientStableEquivalence.Q_inverts _ (h E n)
    apply (cancel_epi l).mp
    have hstep : l ≫ t n = stableLocalization.map (tailTransition E n) :=
      step_fac E n (h E)
    rw [← Category.assoc l (t n), hstep]
    change l ≫ (stableLocalization.map (betweenStages E F n (f n)) ≫ j n) =
      stableLocalization.map (tailTransition E n) ≫
        (stableLocalization.map (betweenStages E F (n+1) (f (n+1))) ≫ j (n+1))
    simp only [l, j, ← CategoryTheory.Functor.map_comp, Category.assoc]
    erw [betweenStages_eval E F n (f n), betweenStages_eval E F (n + 1) (f (n + 1)),
      tail_comp_extension E F n (f n), transition_comp_extension E F n (f (n+1))]
    obtain ⟨H⟩ := compatible_stageMaps D D' f hf n
    exact StableModels.localized_maps_eq_of_homotopy (freeMapHomotopy (n+1) F _ H)
  -- Milnor exactness lifts the compatible maps on the free stages.
  obtain ⟨_, _, _, hRange⟩ := hmilnor hA t i pres F 0
  have hxker : x ∈ (difference (stageRestriction t F 0)).ker := by
    change difference (stageRestriction t F 0) x = 0
    funext n
    change x n - t n ≫ x (n+1) = 0
    exact sub_eq_zero.mpr (hx n)
  obtain ⟨g₀, hg⟩ := show x ∈ (stageEvaluation i F 0).range from hRange.symm ▸ hxker
  let g : localized E ⟶ localized F := g₀
  have hgi (n : ℕ) : i n ≫ g = b n ≫ j n := congrFun hg n
  -- Every stable homotopy class comes from a free stage, where the comparison is invertible.
  have hsurj (k : ℤ) : Function.Surjective ((localizedPi k).map g) := by
    intro y
    obtain ⟨n, z, hz⟩ := Telescope.approximation_pi_surjective F k y
    letI : IsIso (b n) := betweenStages_isIso E F n (hasInverse_stageMap D D' n (f n) (hf n))
    obtain ⟨w, hw⟩ := ((ConcreteCategory.isIso_iff_bijective
      ((localizedPi k).map (b n))).mp inferInstance).2 z
    refine ⟨(localizedPi k).map (i n) w, ?_⟩
    have hh := congrArg ((localizedPi k).map) (hgi n)
    simp only [CategoryTheory.Functor.map_comp] at hh
    exact (ConcreteCategory.congr_hom hh w).trans
      (show (localizedPi k).map (j n) (((localizedPi k).map (b n)) w) = y by rw [hw]; exact hz)
  have hiso (k : ℤ) : IsIso ((localizedPi k).map g) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨?_, hsurj k⟩
    have eqPi (K : Family.{0}) :
        ((localizedPi k).obj (localized (spectrum K))) ≃ stablePi (spectrum K).obj k :=
      Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
        ((localizedPiComparison k).hom.app (spectrum K)))
    by_cases hk : k = 0
    · subst k
      obtain ⟨e⟩ := (EM.stableHomotopy D).1
      obtain ⟨e'⟩ := (EM.stableHomotopy D').1
      letI : Finite ((localizedPi 0).obj (localized E)) :=
        Finite.of_injective _ ((eqPi D).trans e.toEquiv).injective
      exact (Finite.injective_iff_surjective_of_equiv
        (((eqPi D).trans e.toEquiv).trans ((eqPi D').trans e'.toEquiv).symm)).2 (hsurj 0)
    · letI := (EM.stableHomotopy D).2 k hk
      exact fun a b _ => (eqPi D).injective (Subsingleton.elim _ _)
  letI : IsIso g := Telescope.isIso_of_localizedPi g hiso
  exact ⟨asIso g⟩

private theorem incl_injective (W : StableModel) (d : ℕ) :
    Function.Injective (incl W d) := by
  intro a b h
  apply DirectSum.of_injective (β := Grade W) d
  simpa only [incl, DirectSum.lof_eq_of] using h

private def shiftedCoefficientIso (S : ShiftModel.{0}) {D D' : Family.{0}}
    (e : localized (spectrum D) ≅ localized (spectrum D')) (q : ℤ) :
    localized (convenientShift q (spectrum D)) ≅ localized (convenientShift q (spectrum D')) :=
  letI := S.shift
  S.comparison q (spectrum D) ≪≫ (shiftFunctor stableCategory q).mapIso e ≪≫
    (S.comparison q (spectrum D')).symm

private def cohomologyEquiv {E E' : ConvenientSpectrum.{0}} (S : ShiftModel.{0})
    {D D' : Family.{0}} (h : E = E')
    (e : localized (spectrum D) ≅ localized (spectrum D')) (q : ℤ) :
    Cohomology E (spectrum D) q ≃ Cohomology E' (spectrum D') q :=
  (eqToIso (congrArg localized h)).homFromEquiv.trans (shiftedCoefficientIso S e q).homToEquiv

open _root_.Specs.JointGeometry.GEO13 (Partition hilbertProduct)

private theorem rangeDimensions (W : StableModel) (E : ConvenientSpectrum.{0})
    (D : Family.{0}) (S : ShiftModel.{0}) (hE : W.E = E)
    (e : localized (spectrum W.D) ≅ localized (spectrum D))
    (P : Preadditive stableCategory.{0}) (V : letI := P
      ∀ q, Module F₂ (Cohomology E (spectrum D) q))
    (dim : letI := P
      ∀ d : ℕ, letI := V d
      ∃ B : Module.Basis (Partition d) F₂ (Cohomology E (spectrum D) d),
        PowerSeries.coeff d (hilbertProduct Set.univ) =
          (Module.finrank F₂ (Cohomology E (spectrum D) d) : ℤ)) :
    (∀ d : ℕ, FiniteDimensional F₂ (incl W d).range) ∧
      PowerSeries.mk (fun d => (Module.finrank F₂ (incl W d).range : ℤ)) =
        hilbertProduct Set.univ ∧
      Nonempty (Grade W 0 ≃ F₂) := by
  let L d := LinearEquiv.ofInjective (incl W d) (incl_injective W d)
  let T d := cohomologyEquiv S hE e d
  letI := P
  letI (d : ℕ) := V d
  have hf (d : ℕ) : Finite (Cohomology E (spectrum D) d) := by
    obtain ⟨B, _⟩ := dim d
    exact Finite.of_injective _ (B.repr.toEquiv.trans Finsupp.equivFunOnFinite).injective
  have hfd (d : ℕ) : FiniteDimensional F₂ (incl W d).range := by
    letI := hf d
    letI : Finite (incl W d).range :=
      Finite.of_injective _ ((L d).symm.toEquiv.trans (T d)).injective
    exact Module.Finite.of_finite
  refine ⟨hfd, ?_, ?_⟩
  · ext d
    rw [PowerSeries.coeff_mk]
    obtain ⟨B, hB⟩ := dim d
    rw [hB]
    letI := hfd d
    letI : Module.Finite F₂ (Cohomology E (spectrum D) d) := Module.Finite.of_basis B
    congr 1
    have hc := Nat.card_congr ((L d).symm.toEquiv.trans (T d))
    rw [Module.natCard_eq_pow_finrank (K := F₂) (V := (incl W d).range),
      Module.natCard_eq_pow_finrank (K := F₂) (V := Cohomology E (spectrum D) d),
      Nat.card_zmod] at hc
    exact Nat.pow_right_injective (by decide : 1 < 2) hc
  · obtain ⟨B, _⟩ := dim 0
    exact ⟨(T 0).trans (B.repr.trans (Finsupp.uniqueLinearEquiv F₂ F₂ default)).toEquiv⟩

private def ordinaryZeroClass (S : ShiftModel.{0}) (D : Family.{0})
    (E : ConvenientSpectrum.{0}) :
    Cohomology E (spectrum D) 0 ≃ (localized E ⟶ localized (spectrum D)) :=
  letI := S.shift
  (S.comparison 0 (spectrum D) ≪≫ (shiftFunctorZero stableCategory ℤ).app _).homToEquiv

private theorem operationAction_zero (S : ShiftModel.{0}) (D : Family.{0})
    (E : ConvenientSpectrum.{0}) (u : Cohomology E (spectrum D) 0)
    (p : ℕ) (a : StableBasis.Specs.HClass S D p) :
    operationAction S D a (shiftedClassEquiv S D E 0 u) = ordinaryZeroClass S D E u ≫ a := by
  letI := S.shift
  have hx : shiftedClassEquiv S D E 0 u =
      ShiftedHom.mk₀ 0 rfl (ordinaryZeroClass S D E u) := by
    change u ≫ (S.comparison 0 (spectrum D)).hom =
      (u ≫ (S.comparison 0 (spectrum D)).hom ≫ (shiftFunctorZero stableCategory ℤ).hom.app _) ≫ _
    simp [shiftFunctorZero']
  rw [hx]
  exact ShiftedHom.mk₀_comp 0 rfl _ a

private theorem transferOrbit (W : StableModel) (S S' : ShiftModel.{0}) (D' : Family.{0})
    (E' : ConvenientSpectrum.{0}) (u' : Cohomology E' (spectrum D') 0) (hE : W.E = E')
    (e : localized (spectrum W.D) ≅ localized (spectrum D'))
    (hW : W.u ≠ 0) (hcard : Nonempty (Grade W 0 ≃ F₂))
    (hinj : ∀ q : ℤ, Function.Injective (fun a : StableBasis.Specs.HClass S' D' q =>
          operationAction S' D' a (shiftedClassEquiv S' D' E' 0 u'))) :
    ∀ p : ℕ, Function.Injective (fun a : OperationCoproduct.Specs.Grade S W.D p =>
      incl W (p + 0)
        ((shiftedClassEquiv S W.D W.E (p + 0 : ℕ)).symm
          (cast (congrArg (ShiftedClass S W.D W.E) (Nat.cast_add p 0).symm)
            (operationAction S W.D a (shiftedClassEquiv S W.D W.E 0 W.u))))) := by
  letI := W.preadditive
  let x := ordinaryZeroClass S W.D W.E W.u
  let y := ordinaryZeroClass S' D' E' u'
  have hx : x ≠ 0 := by
    intro h
    apply hW
    apply (ordinaryZeroClass S W.D W.E).injective
    simpa [x, ordinaryZeroClass] using h
  have hy : y ≠ 0 := by
    intro h
    have hid : (𝟙 (localized (spectrum D'))) ≠ 0 := by
      intro hz
      apply hx
      calc
        x = x ≫ e.hom ≫ 𝟙 _ ≫ e.inv := by simp
        _ = 0 := by rw [hz]; simp
    letI := S'.shift
    let i₀ : localized (spectrum D') ≅ (shiftFunctor stableCategory (0 : ℤ)).obj
        (localized (spectrum D')) := S'.comparison (0 : ℤ) (spectrum D')
    let a := i₀.hom
    have hne : a ≠ 0 := by
      intro hz
      apply hid
      rw [← i₀.hom_inv_id, show i₀.hom = 0 from hz, Limits.zero_comp]
    apply hne
    apply hinj 0
    change operationAction S' D' a (shiftedClassEquiv S' D' E' 0 u') =
      operationAction S' D' 0 (shiftedClassEquiv S' D' E' 0 u')
    rw [operationAction_zero S' D' E' u' 0 a, operationAction_zero S' D' E' u' 0 0]
    change y ≫ a = y ≫ 0
    rw [h]
    exact (Limits.zero_comp (f := a)).trans (Limits.zero_comp (f := 0)).symm
  let j := eqToIso (congrArg localized hE)
  -- Each normalized class is nonzero, and degree-zero Thom cohomology has two elements.
  have hm : j.inv ≫ x ≫ e.hom = y := by
    let T := (ordinaryZeroClass S W.D W.E).trans
      (j.homFromEquiv.trans e.homToEquiv)
    have hT0 : T 0 = 0 := by simp [T, ordinaryZeroClass]
    have hTx : T W.u = j.inv ≫ x ≫ e.hom := by simp [T, x, Category.assoc]
    have hy' : T.symm y ≠ 0 := by
      intro he
      apply hy
      rw [← T.apply_symm_apply y, he, hT0]
    have he : W.u = T.symm y := by
      obtain ⟨f⟩ := hcard
      letI := Fintype.ofEquiv F₂ f.symm
      by_contra hne
      have hbig : 2 < Fintype.card (Grade W 0) := Fintype.two_lt_card_iff.mpr
        ⟨0, W.u, T.symm y, Ne.symm hW, Ne.symm hy', hne⟩
      rw [Fintype.card_congr f, ZMod.card] at hbig
      omega
    calc
      j.inv ≫ x ≫ e.hom = T W.u := hTx.symm
      _ = y := by rw [he, T.apply_symm_apply]
  intro p a b h
  change incl W p ((shiftedClassEquiv S W.D W.E p).symm
      (operationAction S W.D a (shiftedClassEquiv S W.D W.E 0 W.u))) =
    incl W p ((shiftedClassEquiv S W.D W.E p).symm
      (operationAction S W.D b (shiftedClassEquiv S W.D W.E 0 W.u))) at h
  have h₁ : operationAction S W.D a (shiftedClassEquiv S W.D W.E 0 W.u) =
      operationAction S W.D b (shiftedClassEquiv S W.D W.E 0 W.u) := (shiftedClassEquiv S W.D W.E p).symm.injective
    ((incl_injective W p) h)
  rw [operationAction_zero, operationAction_zero] at h₁
  letI := S.shift
  let k : localized (spectrum W.D)⟦(p : ℤ)⟧ ≅ localized (spectrum D')⟦(p : ℤ)⟧ :=
    (shiftFunctor stableCategory (p : ℤ)).mapIso e
  let m := k ≪≫ (S.comparison (p : ℤ) (spectrum D')).symm ≪≫ S'.comparison (p : ℤ) (spectrum D')
  let a' : StableBasis.Specs.HClass S' D' p := e.inv ≫ a ≫ m.hom
  let b' : StableBasis.Specs.HClass S' D' p := e.inv ≫ b ≫ m.hom
  have h₂ : a' = b' := by
    apply hinj p
    change operationAction S' D' a' (shiftedClassEquiv S' D' E' 0 u') =
      operationAction S' D' b' (shiftedClassEquiv S' D' E' 0 u')
    rw [operationAction_zero, operationAction_zero]
    change y ≫ a' = y ≫ b'
    rw [← hm]
    simpa only [a', b', Category.assoc, Iso.hom_inv_id_assoc] using
      congrArg (fun z => j.inv ≫ z ≫ m.hom) h₁
  exact (cancel_epi e.inv).mp ((cancel_mono m.hom).mp (by
    simpa only [a', b', ← Category.assoc] using h₂))

/-- The normalized orbit and the Thom cohomology degree series on the selected
block-sum model, conditional on the stable Thom action theorem. -/
theorem thomModel_conditional (hThom : ThomAction.Specs.thomActionInjective) :
    Specs.Expected.thomModel := by
  intro O A R U hO hAW hL W C hu S
  have hW : W.u ≠ 0 := by
    intro hz
    rw [hz, map_zero, map_zero] at hu
    exact zero_ne_one hu
  obtain ⟨D, S', _, maps, hc, P, V, _, _, _, _, _, _, _, hmaps, _, _, _, _, _, _, _, _, _, hdim, _⟩ :=
    MOClasses.stableClasses
  obtain ⟨e⟩ := coefficientSpectrumIso W.D D
  obtain ⟨hfinite, hseries, hcard⟩ :=
    rangeDimensions W (stableThomSpectrum maps hc) D S'
      (lineStabilization_spectra_eq W.geometricStructure hmaps W.convenient hc) e P V hdim
  obtain ⟨D', S₁, _, _, _, _, maps', hc', u', _, _, _, _,
    hmaps', _, _, _, _, _, _, hinj, _⟩ := hThom O A R U hO hAW hL
  obtain ⟨e'⟩ := coefficientSpectrumIso W.D D'
  refine ⟨transferOrbit W S S₁ D' (stableThomSpectrum maps' hc') u'
    (lineStabilization_spectra_eq W.geometricStructure hmaps' W.convenient hc')
    e' hW hcard hinj, hfinite, hseries⟩

end JointGeometry.MOSplitting.ThomModel

theorem _root_.«JointGeometry».«MOSplitting».«ThomModel».«thomModel» : _root_.«JointGeometry».«MOSplitting».«ThomModel».«Specs».«Expected».«thomModel» :=
  @_root_.«JointGeometry».«MOSplitting».«ThomModel».«thomModel_conditional» (@_root_.«JointGeometry».«ThomAction».«thomActionInjective»)
