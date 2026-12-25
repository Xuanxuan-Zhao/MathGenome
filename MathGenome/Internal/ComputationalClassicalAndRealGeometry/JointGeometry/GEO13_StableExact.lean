import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact_Additivity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Biproducts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_ConeMapping
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision
import Mathlib.CategoryTheory.HomCongr

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Additivity
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum unitInterval
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.StableWedges.Specs JointGeometry.StableExact.Specs

universe u

namespace JointGeometry.StableExact

theorem wedgePi_conditional : Specs.Expected.wedgePi.{u} :=
  StableWedges.wedgePi

theorem wedgeCoproduct_conditional : Specs.Expected.wedgeCoproduct.{u} :=
  StableWedges.wedgeCoproduct

theorem wedgeCohomology_conditional : Specs.Expected.wedgeCohomology.{u} :=
  StableWedges.wedgeCohomology

theorem productIsOmega_conditional : Specs.Expected.productIsOmega.{u} :=
  StableWedges.productIsOmega

theorem omegaProduct_conditional : Specs.Expected.omegaProduct.{u} :=
  StableWedges.omegaProduct

theorem omegaProductPi_conditional : Specs.Expected.omegaProductPi.{u} :=
  StableWedges.omegaProductPi

private def sphereZeroCW : BasedCW.{u} where
  toBasedSpace := sphereSpectrum.{u}.stage 0
  hausdorff := inferInstanceAs (T2Space (ULift.{u} Bool))
  cells := Topology.CWComplex.ofDiscreteTopology (X := ULift.{u} Bool)
  pointCell := by
    refine ⟨⟨ULift.up false, Set.mem_univ _⟩, ?_⟩
    exact ⟨0, by simp, rfl⟩

theorem sphereNegative_conditional : Specs.Expected.sphereNegative.{u} := by
  intro j hj
  open JointGeometry.SpaceCofibers.Specs (iteratedSuspension) in
  have hstage (k : ℕ) : sphereSpectrum.{u}.stage k =
      iteratedSuspension sphereZeroCW.{u}.toBasedSpace k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg suspension ih
  have ht (n : ℕ) : Subsingleton ((stablePiDiagram sphereSpectrum.{u} j).obj n) := by
    change Subsingleton (Additive (HomotopyGroup.Pi (excessDegree j + n + 2)
      (sphereSpectrum.{u}.stage (tailStart j + n))
      (sphereSpectrum.{u}.stage (tailStart j + n)).point))
    rw [hstage]
    have hd := tail_degree j n
    have hn : 0 < tailStart j + n := by omega
    have hh := RelativeExcision.SuspensionPairs.iteratedSuspension_connectedThrough sphereZeroCW hn
    exact hh.2 _ (by omega) (by omega)
  have he : 𝟙 (stablePi sphereSpectrum.{u} j) = 0 := by
    change 𝟙 (colimit (stablePiDiagram sphereSpectrum.{u} j)) = 0
    apply colimit.hom_ext
    intro n
    have := ht n
    have hz : colimit.ι (stablePiDiagram sphereSpectrum.{u} j) n = 0 := by
      ext a
      have ha : a = 0 := Subsingleton.elim _ _
      rw [ha]
      simp
    rw [hz]
    simp
  refine ⟨fun x y => ?_⟩
  have hz (a : stablePi sphereSpectrum.{u} j) : a = 0 :=
    congrArg (fun f : stablePi sphereSpectrum.{u} j ⟶ _ => f a) he
  exact (hz x).trans (hz y).symm

private def wedgeDesc {J : Type u} {X : J → BasedSpace.{u}} {Y : BasedSpace.{u}}
    (f : ∀ i, BasedMap (X i) Y) : BasedMap (wedgeSpace X) Y := by
  let g : (PUnit ⊕ Σ i, X i) → Y := Sum.elim (fun _ => Y.point) (fun p => f p.1 p.2)
  have hg : Continuous g :=
    continuous_sumElim.2 ⟨continuous_const, continuous_sigma fun i => (f i).hom.continuous⟩
  have hr : ∀ a b, wedgeRel X a b → g a = g b := by
    rintro _ _ ⟨i, rfl, rfl⟩
    exact (f i).point_eq
  exact ⟨⟨Quot.lift g hr, continuous_quot_lift _ hg⟩, rfl⟩

private def diagonalLevel {J : Type u} [DecidableEq J]
    (E : J → ConvenientSpectrum.{u}) (i : J) (n : ℕ) :
    BasedMap ((E i).obj.stage n) ((productSpectrum E).obj.stage n) :=
  productSpaceLift ((E i).property n).1 fun k =>
    if e : i = k then e ▸ BasedMap.id ((E i).obj.stage n) else BasedMap.const _ _

private theorem diagonalLevel_apply {J : Type u} [DecidableEq J]
    (E : J → ConvenientSpectrum.{u}) (i k : J) (n : ℕ) (x : (E i).obj.stage n) :
    (diagonalLevel E i n x) k = if h : i = k then h ▸ x else ((E k).obj.stage n).point := by
  change (if h : i = k then h ▸ (BasedMap.id ((E i).obj.stage n))
    else BasedMap.const _ _ : BasedMap ((E i).obj.stage n) ((E k).obj.stage n)) x = _
  by_cases h : i = k
  · subst k
    rw [dite_eq_left rfl, dite_eq_left rfl]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    rfl

private def rawComparison {J : Type u} [DecidableEq J] (E : J → ConvenientSpectrum.{u}) :
    wedge (fun i => (E i).obj) ⟶ (productSpectrum E).obj where
  level n := wedgeDesc fun i => diagonalLevel E i n
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro (⟨⟩ | ⟨i, x⟩)
    · change ((productSpectrum E).obj.stage (n + 1)).point =
        (productSpectrum E).obj.structureMap n (suspMk _ t ((productSpectrum E).obj.stage n).point)
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
    · funext k
      change (diagonalLevel E i (n + 1) ((E i).obj.structureMap n (suspMk _ t x))) k =
        (E k).obj.structureMap n (suspMk _ t ((diagonalLevel E i n x) k))
      rw [diagonalLevel_apply, diagonalLevel_apply]
      by_cases h : i = k
      · subst k
        rw [dite_eq_left rfl, dite_eq_left rfl]
      · rw [dite_eq_right h, dite_eq_right h,
          suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]

open private wedgeSpace_isCG from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private def comparison {J : Type u} (E : J → ConvenientSpectrum.{u}) :
    convenientWedge E ⟶ productSpectrum E := by
  classical
  exact spectrumReflectionDesc
    (fun n => wedgeSpace_isCG (fun i => (E i).obj.stage n) fun i => ((E i).property n).1)
    (rawComparison E)

private theorem comparison_coordinates {J : Type u} (E : J → ConvenientSpectrum.{u}) :
    wedgeToProduct E (comparison E) := by
  classical
  intro i k n x
  change (diagonalLevel E i n x) k = _
  exact diagonalLevel_apply E i k n x

private theorem stablePiMap_eq_zero {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n x, f.level n x = (F.stage n).point) (j : ℤ) : stablePiMap f j = 0 := by
  change colimMap (stablePiNatTrans f j) =
    (0 : colimit (stablePiDiagram E j) ⟶ colimit (stablePiDiagram F j))
  apply colimit.hom_ext
  intro n
  rw [ι_colimMap, comp_zero]
  have hz : (stablePiNatTrans f j).app n = 0 := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨a⟩
    have he : mapLoop (f.level (tailStart j + n)) a = GenLoop.const := by
      exact GenLoop.ext _ _ (fun v => hf _ (a v))
    change Additive.ofMul (Quotient.mk' (mapLoop (f.level (tailStart j + n)) a)) =
      Additive.ofMul (Quotient.mk' GenLoop.const)
    rw [he]
  rw [hz, zero_comp]


private theorem comparison_on_pi {J : Type u} (E : J → ConvenientSpectrum.{u}) (j : ℤ) :
    (productPiComparison E j).comp
      ((stablePiMap (comparison E).hom j).hom.comp (wedgePiComparison E j)) =
      DFinsupp.coeFnAddMonoidHom := by
  classical
  apply DirectSum.addHom_ext
  intro i x
  funext k
  let F := stablePiFunctor j
  let f := (convenientWedgeSummand E i).hom
  let g := (comparison E).hom
  let h := (productProjection E k).hom
  have hmap : F.map (f ≫ g ≫ h) = F.map f ≫ F.map g ≫ F.map h := by
    simp only [Functor.map_comp]
  have happ : F.map (f ≫ g ≫ h) x = F.map h (F.map g (F.map f x)) :=
    congrArg (fun a : F.obj _ ⟶ F.obj _ => a x) hmap
  change (F.map h (F.map g (wedgePiComparison E j (DirectSum.of _ i x)))) =
    (DirectSum.of (fun i => stablePi (E i).obj j) i x) k
  have hw : wedgePiComparison E j (DirectSum.of _ i x) = F.map f x := by
    unfold wedgePiComparison
    rw [DirectSum.toAddMonoid_of]
    rfl
  rw [hw, ← happ]
  have hc := comparison_coordinates E i k
  by_cases e : i = k
  · subst k
    have hi : f ≫ g ≫ h = 𝟙 (E i).obj := by
      apply SpectrumMap.ext
      intro n y
      have hcoord := hc n y
      rw [dite_eq_left rfl] at hcoord
      exact hcoord
    rw [hi, F.map_id, DirectSum.of_eq_same]
    rfl
  · have hz : ∀ n y, (f ≫ g ≫ h).level n y = ((E k).obj.stage n).point := by
      intro n y
      have hcoord := hc n y
      rw [dite_eq_right e] at hcoord
      exact hcoord
    change stablePiMap (f ≫ g ≫ h) j x = _
    rw [stablePiMap_eq_zero _ hz, DirectSum.of_eq_of_ne _ _ _ (Ne.symm e)]
    rfl

private theorem finiteSupport_coe_bijective {J : Type u} {G : J → Type u}
    [∀ i, AddCommGroup (G i)] (hf : {i | ¬Subsingleton (G i)}.Finite) :
    Function.Bijective (DFinsupp.coeFnAddMonoidHom : (⨁ i, G i) →+ (∀ i, G i)) := by
  classical
  refine ⟨DFunLike.coe_injective, ?_⟩
  intro a
  refine ⟨DFinsupp.mk hf.toFinset (fun i => a i), ?_⟩
  funext i
  change DFinsupp.mk hf.toFinset (fun i => a i) i = a i
  rw [DFinsupp.mk_apply]
  split
  · rfl
  · rename_i hi
    have hsub : Subsingleton (G i) := by simpa using hi
    exact Subsingleton.elim _ _

theorem finiteSupportComparison_conditional :
    Specs.Expected.finiteSupportComparison.{u} := by
  intro J E hCW hΩ hfin
  refine ⟨comparison E, comparison_coordinates E, fun j => ?_⟩
  have hw := StableWedges.wedgePi E hCW j
  have hp := StableWedges.omegaProductPi E hΩ j
  have hb := finiteSupport_coe_bijective (hfin j)
  rw [← comparison_on_pi E j] at hb
  let m := stablePiMap (comparison E).hom j
  have hcomp : Function.Bijective (productPiComparison E j ∘ m ∘ wedgePiComparison E j) := hb
  have hm := (hp.of_comp_iff' m).mp
    ((Function.Bijective.of_comp_iff (productPiComparison E j ∘ m) hw).mp hcomp)
  let e := (AddEquiv.ofBijective m.hom hm).toAddCommGrpIso
  change IsIso e.hom
  infer_instance


section StrictCone

open private mappingCone_isCG from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open JointGeometry.StableModels.Specs (SpectrumHomotopy)
open private zeroSpectrumMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

private abbrev constantSpectrumMap (E T : Spectrum.{u}) : E ⟶ T :=
  zeroSpectrumMap E T

private def strictConeExtension {E F T : Spectrum.{u}} (f : E ⟶ F) (a : F ⟶ T)
    (H : SpectrumHomotopy (f ≫ a) (constantSpectrumMap E T)) : mappingCofiber f ⟶ T where
  level n := by
    let g : (F.stage n ⊕ I × E.stage n) → T.stage n := Sum.elim (a.level n) (H.level n)
    have hd : ∀ x y, coneRel (f.level n) x y → g x = g y := by
      intro x y h
      cases h with
      | bottom x => exact (H.level n).apply_zero x
      | top x => exact ((H.level n).apply_one x).trans (a.level n).point_eq.symm
      | base t => exact ((H.level n).eq_snd t (Set.mem_singleton _)).trans (a.level n).point_eq.symm
    exact ⟨⟨Quot.lift g hd, continuous_quot_lift _ (continuous_sum_dom.mpr
      ⟨(a.level n).hom.continuous, (H.level n).continuous⟩)⟩, (a.level n).point_eq⟩
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro (y | ⟨s, x⟩)
    · exact a.commute n t y
    · exact H.commute n s t x

/-- A compatible spectrum nullhomotopy gives a strict extension over the
actual reflected mapping cone, with the original restriction on the target. -/
theorem extendsOverCofiber {E F T : ConvenientSpectrum.{u}} (f : E ⟶ F) (a : F ⟶ T)
    (H : SpectrumHomotopy (f.hom ≫ a.hom) (constantSpectrumMap E.obj T.obj)) :
    ∃ b : convenientMappingCofiber f ⟶ T, convenientCofiberInclusion f ≫ b = a := by
  let b : convenientMappingCofiber f ⟶ T :=
    spectrumReflectionDesc
      (fun n => mappingCone_isCG (f.hom.level n) (E.property n).1 (F.property n).1)
      (strictConeExtension f.hom a.hom H)
  refine ⟨b, ?_⟩
  apply ObjectProperty.hom_ext convenientStages
  exact SpectrumMap.ext fun _ _ => rfl

/-- A strict map out of the reflected cone supplies the compatible
nullhomotopy by evaluation on the actual cone cylinder. -/
def cofiberNullhomotopy {E F T : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (b : convenientMappingCofiber f ⟶ T) :
    SpectrumHomotopy (f.hom ≫ (convenientCofiberInclusion f ≫ b).hom)
      (constantSpectrumMap E.obj T.obj) := by
  let r := spectrumReflectionMap (mappingCofiber f.hom)
    (fun n => mappingCone_isCG (f.hom.level n) (E.property n).1 (F.property n).1)
  let a := r ≫ b.hom
  exact {
    level n := {
      toContinuousMap := (a.level n).hom.comp (coneCylinder (f.hom.level n))
      map_zero_left := by
        intro x
        change a.level n (coneCylinder (f.hom.level n) (0, x)) =
          a.level n (coneInclusion (f.hom.level n) (f.hom.level n x))
        rw [coneCylinder_zero]
      map_one_left := by
        intro x
        change a.level n (coneCylinder (f.hom.level n) (1, x)) = (T.obj.stage n).point
        rw [coneCylinder_one]
        exact (a.level n).point_eq
      prop' := by
        intro t x hx
        have hx' := Set.mem_singleton_iff.mp hx
        subst x
        change a.level n (coneCylinder (f.hom.level n) (t, (E.obj.stage n).point)) =
          a.level n (coneInclusion (f.hom.level n) (f.hom.level n (E.obj.stage n).point))
        rw [coneCylinder_point, BasedMap.point_eq, BasedMap.point_eq]
    }
    commute n s t x :=
      a.commute n t (coneCylinder (f.hom.level n) (s, x))
  }

/-- The strict mapping property of the actual cone inclusion. -/
theorem extendsOverCofiber_iff {E F T : ConvenientSpectrum.{u}} (f : E ⟶ F) (a : F ⟶ T) :
    (∃ b : convenientMappingCofiber f ⟶ T, convenientCofiberInclusion f ≫ b = a) ↔
      Nonempty (SpectrumHomotopy (f.hom ≫ a.hom) (constantSpectrumMap E.obj T.obj)) := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨cofiberNullhomotopy f b⟩
  · rintro ⟨H⟩
    exact extendsOverCofiber f a H

end StrictCone

open Biproducts (constantConvenientMap localizationMap_constant)
open StableModels (localized_maps_eq_of_homotopy)

section FirstCohomologyExact

open JointGeometry.StableModels.Specs (SpectrumHomotopy)

theorem localizedCofiberInclusion_comp [Preadditive (stableCategory.{u})]
    {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    stableLocalization.map f ≫ stableLocalization.map (convenientCofiberInclusion f) = 0 := by
  let i := convenientCofiberInclusion f
  have h := cofiberNullhomotopy f (𝟙 (convenientMappingCofiber f))
  have hi : i ≫ 𝟙 _ = i := Category.comp_id _
  change SpectrumHomotopy (f.hom ≫ (i ≫ 𝟙 _).hom)
      (constantSpectrumMap E.obj (convenientMappingCofiber f).obj) at h
  rw [hi] at h
  have hz := localized_maps_eq_of_homotopy
    (f := f ≫ i) (g := constantConvenientMap E (convenientMappingCofiber f)) h
  simpa only [Functor.map_comp, localizationMap_constant] using hz

/-- The first exactness clause uses strict representatives out of the two
CW models and the compatible cone extension. Replacing the target by an
Ω model transports the same exactness along a localized isomorphism. -/
theorem firstCohomologyExact_of_cwOmegaMaps [Preadditive (stableCategory.{u})]
    (models : StableModels.Specs.Expected.cwOmegaMaps.{u})
    {E F T Q : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (hE : HasCWStructure E.obj) (hF : HasCWStructure F.obj) (hQ : IsOmegaSpectrum Q.obj)
    (r : T ⟶ Q) (hr : convenientStableEquivalence r) :
    Function.Exact
      (fun b : stableLocalization.obj (convenientMappingCofiber f) ⟶ stableLocalization.obj T =>
        stableLocalization.map (convenientCofiberInclusion f) ≫ b)
      (fun a : stableLocalization.obj F ⟶ stableLocalization.obj T => stableLocalization.map f ≫ a) := by
  let L := stableLocalization.{u}
  let i := convenientCofiberInclusion f
  let : L.IsLocalization convenientStableEquivalence :=
    inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)
  have : IsIso (L.map r) := Localization.inverts L convenientStableEquivalence r hr
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (models F Q hF hQ).1 (x ≫ L.map r)
    change L.map a = x ≫ L.map r at ha
    change L.map f ≫ x = 0 at hx
    have hz : L.map (f ≫ a) = L.map (constantConvenientMap E Q) := by
      rw [Functor.map_comp, ha, ← Category.assoc, hx, zero_comp, localizationMap_constant]
    obtain ⟨H⟩ := ((models E Q hE hQ).2 _ _).mp hz
    obtain ⟨b, hb⟩ := extendsOverCofiber f a H
    refine ⟨L.map b ≫ inv (L.map r), ?_⟩
    change L.map i ≫ L.map b ≫ inv (L.map r) = x
    rw [← Category.assoc, ← Functor.map_comp, hb, ha, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  · rintro ⟨y, rfl⟩
    change L.map f ≫ L.map i ≫ y = 0
    rw [← Category.assoc, localizedCofiberInclusion_comp, zero_comp]

end FirstCohomologyExact

section BoundaryExact

open JointGeometry.StableModels.Specs (SpectrumHomotopy)
open private coneHomotopyFamily coneHomotopyFamily_zero clamp
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
open private mappingCone_isCG reflectionMap reflection_compatible
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open JointGeometry.StableExcision.Specs (cofiberBoundary)
open JointGeometry.StableModels.Specs (suspendedSpectrum)

private def moveConeHomotopy {E F T : Spectrum.{u}} (f : E ⟶ F) (a : mappingCofiber f ⟶ T)
    (h : SpectrumHomotopy (cofiberInclusion f ≫ a) (constantSpectrumMap F T))
    (n : ℕ) : C(I × (mappingCofiber f).stage n, T.stage n) :=
  coneHomotopyFamily (f.level n) (a.level n) (h.level n).toContinuousMap
    (fun y => (h.level n).apply_zero y) (fun s => (h.level n).eq_snd s (Set.mem_singleton _))

private theorem moveConeHomotopy_commute {E F T : Spectrum.{u}} (f : E ⟶ F)
    (a : mappingCofiber f ⟶ T)
    (h : SpectrumHomotopy (cofiberInclusion f ≫ a) (constantSpectrumMap F T))
    (n : ℕ) (s t : I) (z : (mappingCofiber f).stage n) :
    moveConeHomotopy f a h (n + 1) (s, (mappingCofiber f).structureMap n (suspMk _ t z)) =
      T.structureMap n (suspMk _ t (moveConeHomotopy f a h n (s, z))) := by
  refine Quot.inductionOn z ?_
  rintro (y | ⟨v, x⟩)
  · exact h.commute n s t y
  · let r := clamp ((s : ℝ) - 2 * v)
    let r' := clamp ((2 * (v : ℝ) - s) / (2 - s))
    let x' := E.structureMap n (suspMk _ t x)
    change (if 2 * (v : ℝ) ≤ s then h.level (n + 1) (r, f.level (n + 1) x')
       else a.level (n + 1) (coneCylinder (f.level (n + 1)) (r', x'))) =
      T.structureMap n (suspMk _ t
        (if 2 * (v : ℝ) ≤ s then h.level n (r, f.level n x)
         else a.level n (coneCylinder (f.level n) (r', x))))
    split
    · exact (congrArg (fun y => h.level (n + 1) (r, y)) (f.commute n t x)).trans
        (h.commute n r t (f.level n x))
    · exact a.commute n t (coneCylinder (f.level n) (r', x))

private def strictBoundaryExtension {E F T : Spectrum.{u}} (f : E ⟶ F)
    (a : mappingCofiber f ⟶ T)
    (h : SpectrumHomotopy (cofiberInclusion f ≫ a) (constantSpectrumMap F T)) :
    suspendedSpectrum E ⟶ T where
  level n := suspDesc ((moveConeHomotopy f a h n).comp
      ((ContinuousMap.const _ 1).prodMk (coneCylinder (f.level n)))) (by
    rintro ⟨v, x⟩ (hv | hv | hx)
    · change v = 0 at hv
      change moveConeHomotopy f a h n (1, coneCylinder (f.level n) (v, x)) = _
      rw [hv, coneCylinder_zero]
      exact (h.level n).apply_one (f.level n x)
    · change v = 1 at hv
      change moveConeHomotopy f a h n (1, coneCylinder (f.level n) (v, x)) = _
      rw [hv, coneCylinder_one]
      exact (h.level n).apply_one _
    · change x = (E.stage n).point at hx
      change moveConeHomotopy f a h n (1, coneCylinder (f.level n) (v, x)) = _
      rw [hx, coneCylinder_point]
      exact (h.level n).apply_one _)
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro ⟨s, x⟩
    exact moveConeHomotopy_commute f a h n 1 t (coneCylinder (f.level n) (s, x))

private def strictBoundaryFactorization {E F T : Spectrum.{u}} (f : E ⟶ F)
    (a : mappingCofiber f ⟶ T)
    (h : SpectrumHomotopy (cofiberInclusion f ≫ a) (constantSpectrumMap F T)) :
    SpectrumHomotopy a (cofiberBoundary f ≫ strictBoundaryExtension f a h) where
  level n := {
    toContinuousMap := moveConeHomotopy f a h n
    map_zero_left := coneHomotopyFamily_zero _ _ _ _ _
    map_one_left := by
      intro z
      refine Quot.inductionOn z ?_
      rintro (y | ⟨s, x⟩)
      · exact ((h.level n).apply_one y).trans ((strictBoundaryExtension f a h).level n).point_eq.symm
      · rfl
    prop' := by
      intro t z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact (h.level n).eq_fst t (Set.mem_singleton _)
  }
  commute n s t z := moveConeHomotopy_commute f a h n s t z

/-- A nullhomotopy on the target of the cone gives a factorization up to strict
spectrum homotopy through the adopted cone boundary. -/
theorem factorsThroughBoundary {E F T : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (a : convenientMappingCofiber f ⟶ T)
    (h : SpectrumHomotopy ((convenientCofiberInclusion f ≫ a).hom)
      (constantSpectrumMap F.obj T.obj)) :
    ∃ b : convenientSuspension E ⟶ T,
      stableLocalization.map a = stableLocalization.map (convenientBoundary f ≫ b) := by
  let gcg n := mappingCone_isCG (f.hom.level n) (E.property n).1 (F.property n).1
  let r := spectrumReflectionMap (mappingCofiber f.hom) gcg
  let a' := r ≫ a.hom
  let b : convenientSuspension E ⟶ T := ⟨strictBoundaryExtension f.hom a' h⟩
  let G := strictBoundaryFactorization f.hom a' h
  refine ⟨b, localized_maps_eq_of_homotopy ?_⟩
  -- The homotopy is descended through the levelwise reflection.
  refine {
    level n := {
      toContinuousMap := liftInterval (G.level n).toContinuousMap (fun t x y hxy =>
        reflection_compatible (T.property n).2
          ⟨fun x => G.level n (t, x),
            (G.level n).continuous.comp (continuous_const.prodMk continuous_id)⟩ hxy)
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }
    commute := ?_ }
  · intro z
    exact Quotient.inductionOn z (fun x => (G.level n).apply_zero x)
  · intro z
    exact Quotient.inductionOn z (fun x => (G.level n).apply_one x)
  · intro t z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact (G.level n).eq_fst t (Set.mem_singleton _)
  · intro n s t z
    exact Quotient.inductionOn z (G.commute n s t)

/-- The target inclusion followed by the boundary is the actual constant map. -/
theorem localizedCofiberBoundary_comp [Preadditive (stableCategory.{u})]
    {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    stableLocalization.map (convenientCofiberInclusion f) ≫
      stableLocalization.map (convenientBoundary f) = 0 := by
  have h : convenientCofiberInclusion f ≫ convenientBoundary f =
      constantConvenientMap F (convenientSuspension E) := by
    apply ObjectProperty.hom_ext convenientStages
    exact SpectrumMap.ext (fun _ _ => rfl)
  rw [← Functor.map_comp, h, localizationMap_constant]

/-- The cofiber term of the mapping sequence is exact whenever localized maps
out of this cone have strict representatives into the chosen Ω model. -/
theorem cofiberTermExact_of_strictRepresentatives [Preadditive (stableCategory.{u})]
    (models : StableModels.Specs.Expected.cwOmegaMaps.{u})
    {E F T Q : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (hF : HasCWStructure F.obj) (hQ : IsOmegaSpectrum Q.obj)
    (coneMaps : Function.Surjective
      (fun a : convenientMappingCofiber f ⟶ Q => stableLocalization.map a))
    (r : T ⟶ Q) (hr : convenientStableEquivalence r) :
    Function.Exact
      (fun b : stableLocalization.obj (convenientSuspension E) ⟶ stableLocalization.obj T =>
        stableLocalization.map (convenientBoundary f) ≫ b)
      (fun a : stableLocalization.obj (convenientMappingCofiber f) ⟶ stableLocalization.obj T =>
        stableLocalization.map (convenientCofiberInclusion f) ≫ a) := by
  let L := stableLocalization.{u}
  let i := convenientCofiberInclusion f
  let d := convenientBoundary f
  let : L.IsLocalization convenientStableEquivalence :=
    inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)
  have : IsIso (L.map r) := Localization.inverts L convenientStableEquivalence r hr
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := coneMaps (x ≫ L.map r)
    change L.map a = x ≫ L.map r at ha
    change L.map i ≫ x = 0 at hx
    have hz : L.map (i ≫ a) = L.map (constantConvenientMap F Q) := by
      rw [Functor.map_comp, ha, ← Category.assoc, hx, zero_comp, localizationMap_constant]
    obtain ⟨H⟩ := ((models F Q hF hQ).2 _ _).mp hz
    obtain ⟨b, hb⟩ := factorsThroughBoundary f a H
    change L.map a = L.map (d ≫ b) at hb
    refine ⟨L.map b ≫ inv (L.map r), ?_⟩
    change L.map d ≫ L.map b ≫ inv (L.map r) = x
    rw [← Category.assoc, ← Functor.map_comp, ← hb, ha, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  · rintro ⟨y, rfl⟩
    change L.map i ≫ L.map d ≫ y = 0
    rw [← Category.assoc, localizedCofiberBoundary_comp, zero_comp]

open private clamp_zero clamp_coe continuous_clamp from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

/-- The nullhomotopy on the cone boundary can be restricted to the target and
then read as a map from its suspension. -/
private def strictSuspensionExtension {E F T : Spectrum.{u}} (f : E ⟶ F)
    (a : suspendedSpectrum E ⟶ T)
    (h : SpectrumHomotopy (cofiberBoundary f ≫ a) (constantSpectrumMap (mappingCofiber f) T)) :
    suspendedSpectrum F ⟶ T where
  level n := suspDesc ((h.level n).toContinuousMap.comp
      (ContinuousMap.fst.prodMk ((coneInclusion (f.level n)).hom.comp ContinuousMap.snd))) (by
    rintro ⟨t,y⟩ (ht | ht | hy)
    · change t = 0 at ht
      subst t
      exact ((h.level n).apply_zero (coneInclusion (f.level n) y)).trans (a.level n).point_eq
    · change t = 1 at ht
      subst t
      exact (h.level n).apply_one (coneInclusion (f.level n) y)
    · change y = (F.stage n).point at hy
      subst y
      change h.level n (t, coneInclusion (f.level n) (F.stage n).point) = _
      rw [(coneInclusion (f.level n)).point_eq]
      exact (h.level n).eq_snd _ (Set.mem_singleton _))
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro ⟨s, x⟩
    exact h.commute n s t (coneInclusion (f.level n) x)

private def suspensionExtensionHomotopy {E F T : Spectrum.{u}} (f : E ⟶ F)
    (a : suspendedSpectrum E ⟶ T)
    (h : SpectrumHomotopy (cofiberBoundary f ≫ a) (constantSpectrumMap (mappingCofiber f) T)) :
    SpectrumHomotopy a (StableExcision.Specs.suspendedMap f ≫ strictSuspensionExtension f a h) := by
  let left (s : I) := clamp (2 * (s : ℝ))
  let right (s : I) := clamp (2 * (1 - (s : ℝ)))
  have l0 : left 0 = 0 := by change clamp (2 * 0) = 0; simpa using clamp_zero
  have r1 : right 1 = 0 := by change clamp (2 * (1 - 1)) = 0; simpa using clamp_zero
  have top (t : ℝ) (ht : 1 ≤ t) : clamp t = 1 := Subtype.ext (by
    simp [clamp, Set.projIcc, min_eq_left ht])
  have l1 : left 1 = 1 := top _ (by change 1 ≤ 2 * 1; norm_num)
  have r0 : right 0 = 1 := top _ (by change 1 ≤ 2 * (1 - 0); norm_num)
  let p (n : ℕ) (z : I × (I × E.stage n)) : I × (mappingCofiber f).stage n :=
    (left z.1 * z.2.1, coneCylinder (f.level n) (right z.1 * z.2.1, z.2.2))
  have hp (n : ℕ) : Continuous (p n) := by
    dsimp [p, left, right]
    exact ((continuous_clamp.comp (by fun_prop)).mul (by fun_prop)).prodMk
      ((coneCylinder (f.level n)).continuous.comp
        (((continuous_clamp.comp (by fun_prop)).mul (by fun_prop)).prodMk (by fun_prop)))
  have hcollapse (n : ℕ) (s t : I) (x : E.stage n)
      (ht : t = 0 ∨ t = 1 ∨ x = (E.stage n).point) :
      h.level n (p n (s,t,x)) = (T.stage n).point := by
    rcases ht with rfl | rfl | rfl
    · change h.level n (left s * 0, coneCylinder (f.level n) (right s * 0, x)) = _
      rw [mul_zero, mul_zero, coneCylinder_zero]
      exact ((h.level n).apply_zero _).trans (a.level n).point_eq
    · change h.level n (left s * 1, coneCylinder (f.level n) (right s * 1, x)) = _
      rw [mul_one, mul_one]
      rcases le_total (s : ℝ) (1 / 2) with hs | hs
      · have hr : right s = 1 := top _ (by linarith)
        rw [hr, coneCylinder_one]
        exact (h.level n).eq_snd _ (Set.mem_singleton _)
      · have hl : left s = 1 := top _ (by linarith)
        rw [hl]
        exact (h.level n).apply_one _
    · change h.level n (_, coneCylinder (f.level n) (_, (E.stage n).point)) = _
      rw [coneCylinder_point]
      exact (h.level n).eq_snd _ (Set.mem_singleton _)
  let G (n : ℕ) := liftInterval ⟨fun z => h.level n (p n z), (h.level n).continuous.comp (hp n)⟩
    (r := collapseRel fun q : I × E.stage n => q.1 = 0 ∨ q.1 = 1 ∨ q.2 = (E.stage n).point)
    (fun s ⟨t,x⟩ ⟨t',x'⟩ ht => (hcollapse n s t x ht.1).trans (hcollapse n s t' x' ht.2).symm)
  refine {
    level n := {
      toContinuousMap := G n
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }
    commute := ?_ }
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨v,x⟩
    change h.level n (left 0 * v, coneCylinder (f.level n) (right 0 * v, x)) = _
    rw [l0, r0, zero_mul, one_mul]
    exact (h.level n).apply_zero _
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨v,x⟩
    change h.level n (left 1 * v, coneCylinder (f.level n) (right 1 * v, x)) = _
    rw [l1, r1, one_mul, zero_mul, coneCylinder_zero]
    rfl
  · intro s z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact (hcollapse n s 0 (E.stage n).point (Or.inl rfl)).trans (a.level n).point_eq.symm
  · intro n s t z
    refine Quot.inductionOn z ?_
    rintro ⟨v,x⟩
    exact h.commute n (left s * v) t (coneCylinder (f.level n) (right s * v, x))

/-- A nullhomotopy on the boundary identifies the given map with the pullback
of a map out of the suspended target. -/
theorem factorsThroughSuspendedMap {E F T : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (a : convenientSuspension E ⟶ T)
    (h : SpectrumHomotopy ((convenientBoundary f ≫ a).hom)
      (constantSpectrumMap (convenientMappingCofiber f).obj T.obj)) :
    ∃ b : convenientSuspension F ⟶ T,
      stableLocalization.map a = stableLocalization.map (convenientSuspendedMap f ≫ b) := by
  let r := spectrumReflectionMap (mappingCofiber f.hom)
    (fun n => mappingCone_isCG (f.hom.level n) (E.property n).1 (F.property n).1)
  let h' : SpectrumHomotopy (cofiberBoundary f.hom ≫ a.hom)
      (constantSpectrumMap (mappingCofiber f.hom) T.obj) := {
    level n := {
      toContinuousMap := (h.level n).toContinuousMap.comp
        (ContinuousMap.fst.prodMk ((r.level n).hom.comp ContinuousMap.snd))
      map_zero_left := fun z => (h.level n).apply_zero (r.level n z)
      map_one_left := fun z => (h.level n).apply_one (r.level n z)
      prop' := by
        intro t z hz
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact (h.level n).eq_fst t (Set.mem_singleton_iff.mpr (r.level n).point_eq) }
    commute n s t z := h.commute n s t (r.level n z) }
  let b : convenientSuspension F ⟶ T := ⟨strictSuspensionExtension f.hom a.hom h'⟩
  exact ⟨b, localized_maps_eq_of_homotopy (suspensionExtensionHomotopy f.hom a.hom h')⟩

open private pushConeTime continuous_pushConeTime pushConeTime_base pushConeTime_tip
  pushConeTime_zero pushConeTime_one from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private def boundarySuspensionHomotopy {E F : Spectrum.{u}} (f : E ⟶ F) :
    SpectrumHomotopy (cofiberBoundary f ≫ StableExcision.Specs.suspendedMap f)
      (constantSpectrumMap (mappingCofiber f) (suspendedSpectrum F)) := by
  let G (n : ℕ) : C(I × (mappingCofiber f).stage n, (suspendedSpectrum F).stage n) := by
    let Y : C(I × F.stage n, suspension (F.stage n)) :=
      ⟨fun z => suspMk (F.stage n) z.1 z.2, continuous_suspMk _⟩
    let X : C(I × I × E.stage n, suspension (F.stage n)) :=
      Y.comp ⟨fun z => (pushConeTime z.1 z.2.1, f.level n z.2.2),
        (continuous_pushConeTime.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
          ((f.level n).hom.continuous.comp continuous_snd.snd)⟩
    let pieces : C((I × F.stage n) ⊕ (I × I × E.stage n), suspension (F.stage n)) :=
      ⟨Sum.elim Y X, continuous_sum_dom.mpr ⟨Y.continuous, X.continuous⟩⟩
    refine liftInterval (pieces.comp
      ⟨Homeomorph.prodSumDistrib, Homeomorph.prodSumDistrib.continuous⟩)
      (r := coneRel (f.level n)) ?_
    intro s x y h
    cases h with
    | bottom x =>
      change suspMk _ (pushConeTime s 0) (f.level n x) = suspMk _ s (f.level n x)
      rw [pushConeTime_base]
    | top x =>
      change suspMk _ (pushConeTime s 1) (f.level n x) = suspMk _ s (F.stage n).point
      rw [pushConeTime_tip, suspMk_eq_point (Or.inr (Or.inl rfl)),
        suspMk_eq_point (Or.inr (Or.inr rfl))]
    | base t =>
      change suspMk _ (pushConeTime s t) (f.level n (E.stage n).point) = suspMk _ s (F.stage n).point
      rw [BasedMap.point_eq, suspMk_eq_point (Or.inr (Or.inr rfl)), suspMk_eq_point (Or.inr (Or.inr rfl))]
  refine {
    level n := {
      toContinuousMap := G n
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }
    commute := ?_ }
  · intro z
    refine Quot.inductionOn z ?_
    rintro (y | ⟨t,x⟩)
    · change suspMk _ 0 y = (suspMap (f.level n)) (suspension (E.stage n)).point
      rw [suspMk_eq_point (Or.inl rfl), BasedMap.point_eq]
    · change suspMk _ (pushConeTime 0 t) (f.level n x) = suspMk _ t (f.level n x)
      rw [pushConeTime_zero]
  · intro z
    refine Quot.inductionOn z ?_
    rintro (y | ⟨t,x⟩)
    · exact suspMk_eq_point (Or.inr (Or.inl rfl))
    · change suspMk _ (pushConeTime 1 t) (f.level n x) = _
      rw [pushConeTime_one]
      exact suspMk_eq_point (Or.inr (Or.inl rfl))
  · intro s z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    change suspMk _ s (F.stage n).point = suspMap (f.level n) (suspension (E.stage n)).point
    rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
  · intro n s t z
    refine Quot.inductionOn z ?_
    rintro (y | ⟨v,x⟩)
    · rfl
    · change suspMk _ (pushConeTime s v) (f.level (n + 1) (E.structureMap n (suspMk _ t x))) =
        suspMk _ (pushConeTime s v) (F.structureMap n (suspMk _ t (f.level n x)))
      rw [f.commute]

theorem localizedSuspendedMap_comp [Preadditive (stableCategory.{u})]
    {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    stableLocalization.map (convenientBoundary f) ≫
      stableLocalization.map (convenientSuspendedMap f) = 0 := by
  let H := boundarySuspensionHomotopy f.hom
  have h : SpectrumHomotopy (convenientBoundary f ≫ convenientSuspendedMap f).hom
      (constantSpectrumMap (convenientMappingCofiber f).obj (convenientSuspension F).obj) := {
    level n := {
      toContinuousMap := liftInterval (H.level n).toContinuousMap (fun t x y hxy =>
        reflection_compatible ((convenientSuspension F).property n).2
          ⟨fun x => H.level n (t, x),
            (H.level n).continuous.comp (continuous_const.prodMk continuous_id)⟩ hxy)
      map_zero_left := fun z => Quotient.inductionOn z ((H.level n).apply_zero)
      map_one_left := fun z => Quotient.inductionOn z ((H.level n).apply_one)
      prop' := fun t z hz => by
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact (H.level n).eq_fst t (Set.mem_singleton _) }
    commute n s t z := Quotient.inductionOn z (H.commute n s t) }
  have he := localized_maps_eq_of_homotopy
    (f := convenientBoundary f ≫ convenientSuspendedMap f)
    (g := constantConvenientMap (convenientMappingCofiber f) (convenientSuspension F)) h
  simpa only [Functor.map_comp, localizationMap_constant] using he

/-- Exactness at the suspension term from a strict representative out of the
suspended source and a homotopy detecting the localized zero on the cone. -/
theorem suspensionTermExact_of_strictRepresentatives [Preadditive (stableCategory.{u})]
    {E F T Q : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (suspensionMaps : Function.Surjective
      (fun a : convenientSuspension E ⟶ Q => stableLocalization.map a))
    (coneNull : ∀ a : convenientMappingCofiber f ⟶ Q, stableLocalization.map a = 0 →
      Nonempty (SpectrumHomotopy a.hom (constantSpectrumMap (convenientMappingCofiber f).obj Q.obj)))
    (r : T ⟶ Q) (hr : convenientStableEquivalence r) :
    Function.Exact
      (fun b : stableLocalization.obj (convenientSuspension F) ⟶ stableLocalization.obj T =>
        stableLocalization.map (convenientSuspendedMap f) ≫ b)
      (fun a : stableLocalization.obj (convenientSuspension E) ⟶ stableLocalization.obj T =>
        stableLocalization.map (convenientBoundary f) ≫ a) := by
  let L := stableLocalization.{u}
  let d := convenientBoundary f
  let sf := convenientSuspendedMap f
  let : L.IsLocalization convenientStableEquivalence :=
    inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)
  have : IsIso (L.map r) := Localization.inverts L convenientStableEquivalence r hr
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := suspensionMaps (x ≫ L.map r)
    change L.map a = x ≫ L.map r at ha
    change L.map d ≫ x = 0 at hx
    have hz : L.map (d ≫ a) = 0 := by
      rw [Functor.map_comp, ha, ← Category.assoc, hx, zero_comp]
    obtain ⟨H⟩ := coneNull _ hz
    obtain ⟨b, hb⟩ := factorsThroughSuspendedMap f a H
    change L.map a = L.map (sf ≫ b) at hb
    refine ⟨L.map b ≫ inv (L.map r), ?_⟩
    change L.map sf ≫ L.map b ≫ inv (L.map r) = x
    rw [← Category.assoc, ← Functor.map_comp, ← hb, ha, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  · rintro ⟨y, rfl⟩
    change L.map d ≫ L.map sf ≫ y = 0
    rw [← Category.assoc, localizedSuspendedMap_comp, zero_comp]

/-- Assemble the cohomology long exact sequence from the strict Puppe
factorizations, an Ω mapping comparison, and the natural suspension
identification. The additional cone hypotheses specify exactly the strict
representatives and nullhomotopies needed to apply the geometric argument. -/
theorem representedCofiberExact_of_models
    (p : Preadditive (stableCategory.{u}))
    (s : letI := p
      ∀ (E H : ConvenientSpectrum.{u}) (q : ℤ),
        Cohomology E H q ≃+ Cohomology (convenientSuspension E) H (q + 1))
    (hs : ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) H q a,
      s E H q (restriction f H q a) =
        restriction (convenientSuspendedMap f) H (q + 1) (s F H q a))
    (models : StableModels.Specs.Expected.cwOmegaMaps.{u})
    (replacement : CWReplacement.Specs.Expected.telescopeSpectrification.{u})
    (coneModels : letI := p
      ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F),
        HasCWStructure E.obj → HasCWStructure F.obj →
        StableExcision.Specs.BoundedBelow E.obj → StableExcision.Specs.BoundedBelow F.obj →
        ∀ Q : ConvenientSpectrum.{u}, IsOmegaSpectrum Q.obj →
          Function.Surjective
            (fun a : convenientMappingCofiber f ⟶ Q => stableLocalization.map a) ∧
          (∀ a : convenientMappingCofiber f ⟶ Q, stableLocalization.map a = 0 →
            Nonempty (SpectrumHomotopy a.hom
              (constantSpectrumMap (convenientMappingCofiber f).obj Q.obj))) ∧
          Function.Surjective
            (fun a : convenientSuspension E ⟶ Q => stableLocalization.map a)) :
    Specs.Expected.representedCofiberExact.{u} := by
  let := p
  refine ⟨p, s, hs, ?_⟩
  intro E F f hE hF bE bF H q δ
  obtain ⟨Q, η, hQ⟩ := replacement
  have hΩ (T : ConvenientSpectrum.{u}) : IsOmegaSpectrum (Q.obj T).obj ∧
      convenientStableEquivalence (η.app T) := by
    obtain ⟨_, _, _, _, hΩ, he⟩ := hQ T
    exact ⟨hΩ, he⟩
  let T := convenientShift (q + 1) H
  obtain ⟨hc, hn, hs'⟩ := coneModels f hE hF bE bF (Q.obj T) (hΩ T).1
  refine ⟨firstCohomologyExact_of_cwOmegaMaps models f hE hF
    (hΩ _).1 (η.app _) (hΩ _).2, ?_, ?_⟩
  · have he := suspensionTermExact_of_strictRepresentatives f hs' hn (η.app T) (hΩ T).2
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (he (s E H q x)).mp hx
      refine ⟨(s F H q).symm y, (s E H q).injective ?_⟩
      rw [hs, AddEquiv.apply_symm_apply]
      exact hy
    · rintro ⟨y, rfl⟩
      exact (he (s E H q (restriction f H q y))).mpr ⟨s F H q y, (hs f H q y).symm⟩
  · have he := cofiberTermExact_of_strictRepresentatives models f hF (hΩ T).1 hc
      (η.app T) (hΩ T).2
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (he x).mp hx
      exact ⟨(s E H q).symm y, by
        change restriction (convenientBoundary f) H (q + 1) (s E H q ((s E H q).symm y)) = x
        rw [AddEquiv.apply_symm_apply]
        exact hy⟩
    · rintro ⟨y, rfl⟩
      exact (he (δ y)).mpr ⟨s E H q y, rfl⟩

end BoundaryExact

section CohomologySuspension

open StableModels (stableShiftEquivalence stableShiftEquivalence_forward)
open StableModels.SuspensionGeometry.Specs (forwardShiftFunctor suspensionFunctor)

/-- Advancing the levels removes one inserted point level in negative degrees
and applies one more forward shift in nonnegative degrees. -/
private theorem forwardShift_convenientShift (H : ConvenientSpectrum.{u}) (q : ℤ) :
    forwardShiftFunctor.obj (convenientShift q H) = convenientShift (q + 1) H := by
  apply ObjectProperty.FullSubcategory.ext
  change forwardShift (shift q H.obj) = shift (q + 1) H.obj
  have cancel (X : Spectrum.{u}) : forwardShift (backwardShift X) = X := by
    cases X
    rfl
  cases q with
  | ofNat n =>
    change forwardShift ((forwardShift^[n]) H.obj) = (forwardShift^[n + 1]) H.obj
    rw [Function.iterate_succ_apply']
  | negSucc n =>
    cases n with
    | zero => exact cancel H.obj
    | succ n =>
      have h : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [h]
      change forwardShift ((backwardShift^[n + 1 + 1]) H.obj) =
        (backwardShift^[n + 1]) H.obj
      rw [Function.iterate_succ_apply', cancel]

private def suspensionToStableShift :
    suspensionFunctor.{u} ⋙ stableLocalization ≅
      stableLocalization ⋙ stableShiftEquivalence.functor :=
  Classical.choice StableModels.SuspensionStableComparison.suspensionLocalizationIso.{u} ≪≫
    Classical.choice stableShiftEquivalence_forward.{u}

private def shiftedTargetIso (H : ConvenientSpectrum.{u}) (q : ℤ) :
    stableShiftEquivalence.functor.obj (stableLocalization.obj (convenientShift q H)) ≅
      stableLocalization.obj (convenientShift (q + 1) H) :=
  ((Classical.choice stableShiftEquivalence_forward.{u}).app (convenientShift q H)).symm ≪≫
    stableLocalization.mapIso (eqToIso (forwardShift_convenientShift H q))

/-- Shift both objects and transport along the suspension and degree
comparisons. Full faithfulness gives the inverse on morphisms. -/
private def cohomologySuspensionAddEquiv [Preadditive (stableCategory.{u})]
    [stableShiftEquivalence.{u}.functor.Additive] (E H : ConvenientSpectrum.{u}) (q : ℤ) :
    Cohomology E H q ≃+ Cohomology (convenientSuspension E) H (q + 1) := by
  let e := stableShiftEquivalence.{u}
  let src := (suspensionToStableShift.{u}.app E).symm
  let tgt := shiftedTargetIso H q
  refine
    { toEquiv := e.fullyFaithfulFunctor.homEquiv.trans (src.homCongr tgt)
      map_add' := ?_ }
  intro a b
  change src.inv ≫ e.functor.map (a + b) ≫ tgt.hom =
    (src.inv ≫ e.functor.map a ≫ tgt.hom) + (src.inv ≫ e.functor.map b ≫ tgt.hom)
  rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

private theorem cohomologySuspensionAddEquiv_natural [Preadditive (stableCategory.{u})]
    [stableShiftEquivalence.{u}.functor.Additive] {E F : ConvenientSpectrum.{u}}
    (f : E ⟶ F) (H : ConvenientSpectrum.{u}) (q : ℤ) (a : Cohomology F H q) :
    cohomologySuspensionAddEquiv E H q (restriction f H q a) =
      restriction (convenientSuspendedMap f) H (q + 1) (cohomologySuspensionAddEquiv F H q a) := by
  let s := suspensionToStableShift.{u}
  let G := stableShiftEquivalence.{u}.functor
  let t := shiftedTargetIso H q
  change (s.app E).hom ≫ G.map (stableLocalization.map f ≫ a) ≫ t.hom =
    (suspensionFunctor ⋙ stableLocalization).map f ≫ (s.app F).hom ≫ G.map a ≫ t.hom
  calc
    _ = ((s.app E).hom ≫ (stableLocalization ⋙ G).map f) ≫ G.map a ≫ t.hom := by
      simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
    _ = ((suspensionFunctor ⋙ stableLocalization).map f ≫ (s.app F).hom) ≫
        G.map a ≫ t.hom :=
      congrArg (fun k => k ≫ G.map a ≫ t.hom) (s.hom.naturality f).symm
    _ = _ := Category.assoc _ _ _

theorem representedCofiberExact_conditional
    (additivity : Additivity.Specs.Expected.stablePreadditive.{u}) :
    Specs.Expected.representedCofiberExact.{u} := by
  obtain ⟨p, hadd⟩ := additivity
  let := p
  let : stableShiftEquivalence.{u}.functor.Additive := hadd stableShiftEquivalence.{u}
  refine representedCofiberExact_of_models p cohomologySuspensionAddEquiv
    (fun f H q a => cohomologySuspensionAddEquiv_natural f H q a)
    StableModels.cwOmegaMaps CWReplacement.telescopeSpectrification ?_
  intro E F f hE hF _ _ Q hQ
  have hc := cofiberOmegaMaps f Q hE hF hQ
  refine ⟨hc.1, ?_, (suspensionOmegaMaps E Q hE hQ).1⟩
  intro a ha
  apply (hc.2 a (constantConvenientMap _ _)).mp
  rw [localizationMap_constant, ha]

end CohomologySuspension

open private mappingCone_isCG from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

set_option backward.isDefEq.respectTransparency false in
/-- Transport the level-cone exactness through the reflection comparison and
through the natural identification of the preceding stable degree. -/
theorem homotopyCofiberExact_conditional : Specs.Expected.homotopyCofiberExact.{u} := by
  have hs := StableExcision.stableSuspensionComparison.{u}
  refine ⟨hs, ?_⟩
  intro s E F f hE hF bE bF j
  let P := stablePiFunctor (j + 1)
  let r := spectrumReflectionMap (mappingCofiber f.hom)
    (fun n => mappingCone_isCG (f.hom.level n) (E.property n).1 (F.property n).1)
  let D := P.map (convenientBoundary f).hom ≫ (s E.obj j).inv
  let a := P.map (cofiberInclusion f.hom)
  let a' := P.map (convenientCofiberInclusion f).hom
  let b := P.map (StableExcision.Specs.cofiberBoundary f.hom)
  let c := P.map (StableExcision.Specs.suspendedMap f.hom)
  let c' := stablePiMap f.hom j
  have : IsIso (P.map r) := StableExcision.cofiberReflection f hE hF (j + 1)
  let e := (asIso (P.map r)).addCommGroupIsoToAddEquiv
  have ha : a' = a ≫ P.map r := P.map_comp _ _
  have hbd : P.map r ≫ D = b ≫ (s E.obj j).inv := by
    rw [show D = P.map (convenientBoundary f).hom ≫ (s E.obj j).inv from rfl,
      ← Category.assoc, ← P.map_comp]
    rfl
  have hcd : c' ≫ (s F.obj j).hom = (s E.obj j).hom ≫ c :=
    (Classical.choose_spec hs).1 f.hom j
  have hcd' : (s E.obj j).inv ≫ c' = c ≫ (s F.obj j).inv := by
    let eE := s E.obj j
    let eF := s F.obj j
    change eE.inv ≫ c' = c ≫ eF.inv
    change c' ≫ eF.hom = eE.hom ≫ c at hcd
    calc
      eE.inv ≫ c' = eE.inv ≫ (c' ≫ eF.hom) ≫ eF.inv := by simp
      _ = eE.inv ≫ (eE.hom ≫ c) ≫ eF.inv := by rw [hcd]
      _ = c ≫ eF.inv := by simp
  obtain ⟨ha₀, hb₀, hc₀⟩ := StableExcision.stableCofiberExact f hE hF bE bF (j + 1)
  change Function.Exact (P.map f.hom) a' ∧ Function.Exact a' D ∧ Function.Exact D c'
  refine ⟨?_, ?_, ?_⟩
  · exact Function.Exact.of_ladder_addEquiv_of_exact
      (AddEquiv.refl _) (AddEquiv.refl _) e
      (show (P.map f.hom).hom = _ from rfl)
      (congrArg AddCommGrpCat.Hom.hom ha) ha₀
  · exact Function.Exact.of_ladder_addEquiv_of_exact
      (AddEquiv.refl _) e (s E.obj j).symm.addCommGroupIsoToAddEquiv
      (congrArg AddCommGrpCat.Hom.hom ha)
      (congrArg AddCommGrpCat.Hom.hom hbd) hb₀
  · exact Function.Exact.of_ladder_addEquiv_of_exact
      e (s E.obj j).symm.addCommGroupIsoToAddEquiv (s F.obj j).symm.addCommGroupIsoToAddEquiv
      (congrArg AddCommGrpCat.Hom.hom hbd)
      (congrArg AddCommGrpCat.Hom.hom hcd') hc₀


/-- The identity representative transported along the stabilization diagram. -/
def sphereStageUnit : (n : ℕ) → (stablePiDiagram sphereSpectrum.{u} 0).obj n
  | 0 => Quotient.mk' (sphereIdentityLoop 2)
  | n + 1 => (stablePiDiagram sphereSpectrum.{u} 0).map (homOfLE (Nat.le_succ n))
      (sphereStageUnit n)

/-- Assemble normalized finite-stage degree isomorphisms. Compatibility follows
because stabilization sends each cubical identity to the next cubical identity. -/
theorem sphereDegreeZero_of_stageDegrees
    (h : ∀ n, ∃ d : (stablePiDiagram sphereSpectrum.{u} 0).obj n ≃+ ℤ,
      d (sphereStageUnit n) = 1) : Specs.Expected.sphereDegreeZero.{u} := by
  choose d hd using h
  let F := stablePiDiagram sphereSpectrum.{u} 0
  let Z := AddCommGrpCat.of (ULift.{u} ℤ)
  let up : ℤ ≃+ ULift.{u} ℤ := AddEquiv.ulift.symm
  let D : ∀ n, F.obj n ≅ Z := fun n => ((d n).trans up).toAddCommGrpIso
  let G := (Functor.const ℕ).obj Z
  let t : F ⟶ G := NatTrans.ofSequence (fun n => (D n).hom) (by
    intro n
    change F.map (homOfLE (Nat.le_succ n)) ≫ (D (n + 1)).hom = (D n).hom ≫ 𝟙 Z
    rw [Category.comp_id]
    apply AddCommGrpCat.hom_ext
    have hcomm : (((D (n + 1)).hom.hom.comp (F.map (homOfLE (Nat.le_succ n))).hom).comp
      (d n).symm.toAddMonoidHom) = ((D n).hom.hom.comp (d n).symm.toAddMonoidHom) := by
      apply AddMonoidHom.ext_int
      have he : (d n).symm (1 : ℤ) = sphereStageUnit n :=
        (d n).symm_apply_eq.mpr (hd n).symm
      change up (d (n + 1) (F.map (homOfLE (Nat.le_succ n)) ((d n).symm 1))) =
        up (d n ((d n).symm 1))
      rw [he, ← sphereStageUnit.eq_2, hd (n + 1), hd n]
    apply AddMonoidHom.ext
    intro x
    have hx := DFunLike.congr_fun hcomm (d n x)
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply] at hx
    exact hx)
  have : ∀ n, IsIso (t.app n) := fun n => by
    change IsIso (D n).hom
    infer_instance
  have : IsIso t := NatIso.isIso_of_isIso_app t
  let c := colimit.isColimit G
  let k := isColimitConstCocone ℕ Z
  let i := asIso (colimMap t) ≪≫ c.coconePointUniqueUpToIso k
  refine ⟨i.addCommGroupIsoToAddEquiv.trans up.symm, ?_⟩
  have hi : colimit.ι F 0 ≫ i.hom = (D 0).hom := by
    change colimit.ι F 0 ≫ colimMap t ≫ (c.coconePointUniqueUpToIso k).hom = _
    rw [ι_colimMap_assoc]
    change t.app 0 ≫ colimit.ι G 0 ≫ c.desc (constCocone ℕ Z) = _
    have hf := c.fac (constCocone ℕ Z) 0
    change colimit.ι G 0 ≫ c.desc (constCocone ℕ Z) = 𝟙 Z at hf
    rw [hf]
    exact Category.comp_id _
  change up.symm (i.hom (colimit.ι F 0 (sphereStageUnit 0))) = 1
  have he := congrArg (fun m : F.obj 0 ⟶ Z => m (sphereStageUnit 0)) hi
  change i.hom (colimit.ι F 0 (sphereStageUnit 0)) = up (d 0 (sphereStageUnit 0)) at he
  rw [he, up.symm_apply_apply, hd 0]


private def sphereStageCW : ℕ → BasedCW.{u}
  | 0 => sphereZeroCW
  | n + 1 => RelativeExcision.SuspensionPairs.suspensionCW (sphereStageCW n)

private theorem sphereStageCW_space (n : ℕ) :
    (sphereStageCW.{u} n).toBasedSpace = sphereSpectrum.{u}.stage n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg suspension ih

private theorem sphereStageCW_connectivity (n : ℕ) (hn : 0 < n) :
    RelativeExcision.Specs.ConnectedThrough (sphereStageCW.{u} n).toBasedSpace (n - 1) := by
  have h (k : ℕ) : (sphereStageCW.{u} k).toBasedSpace =
      SpaceCofibers.Specs.iteratedSuspension sphereZeroCW.{u}.toBasedSpace k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg suspension ih
  rw [h]
  exact RelativeExcision.SuspensionPairs.iteratedSuspension_connectedThrough _ hn

private theorem sphereStage_suspension_bijective (n : ℕ) :
    Function.Bijective (RelativeExcision.Specs.suspendPositive
      (sphereSpectrum.{u}.stage (tailStart 0 + n)) (excessDegree 0 + n + 1)) := by
  rw [← sphereStageCW_space]
  have hk : 0 < tailStart 0 + n := by simp [tailStart]
  have h := sphereStageCW_connectivity (tailStart 0 + n) hk
  apply (RelativeExcision.suspensionRange _ _ h).1
  simp only [tailStart, excessDegree]
  norm_num
  omega

private theorem sphereStage_step_bijective (n : ℕ) :
    Function.Bijective ((stablePiDiagram sphereSpectrum.{u} 0).map
      (homOfLE (Nat.le_succ n))) := by
  unfold stablePiDiagram
  rw [Functor.ofSequence_map_homOfLE_succ]
  have h := sphereStage_suspension_bijective.{u} n
  let X := sphereSpectrum.{u}.stage (tailStart 0 + n)
  let k := excessDegree 0 + n
  have he : (fun a : HomotopyGroup.Pi (k + 2) X X.point =>
      piMap (BasedMap.id (suspension X)) (k + 1) (suspendPi X k a)) =
        RelativeExcision.Specs.suspendPositive X (k + 1) := by
    funext a
    refine Quotient.inductionOn a fun g => ?_
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => rfl)
  change Function.Bijective (fun a : HomotopyGroup.Pi (k + 2) X X.point =>
    piMap (BasedMap.id (suspension X)) (k + 1) (suspendPi X k a))
  rw [he]
  exact h

/-- Freudenthal identifies all transition maps in the degree-zero tail,
so a normalized degree computation at the two-sphere determines the result. -/
theorem sphereDegreeZero_of_twoSphere
    (d : (stablePiDiagram sphereSpectrum.{u} 0).obj 0 ≃+ ℤ)
    (hd : d (sphereStageUnit 0) = 1) : Specs.Expected.sphereDegreeZero.{u} := by
  apply sphereDegreeZero_of_stageDegrees
  intro n
  induction n with
  | zero => exact ⟨d, hd⟩
  | succ n h =>
    obtain ⟨e, he⟩ := h
    let m := (stablePiDiagram sphereSpectrum.{u} 0).map (homOfLE (Nat.le_succ n))
    let stepEquiv := AddEquiv.ofBijective m.hom (sphereStage_step_bijective n)
    refine ⟨stepEquiv.symm.trans e, ?_⟩
    change e (stepEquiv.symm (stepEquiv (sphereStageUnit n))) = 1
    rw [stepEquiv.symm_apply_apply, he]


private theorem suspension_mk_eq {X : BasedSpace.{u}} {p q : I × X}
    (h : suspMk X p.1 p.2 = suspMk X q.1 q.2) :
    p = q ∨ ((p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point) ∧
      (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = X.point)) := by
  have hq : Quot.mk (collapseRel (fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point)) p =
      Quot.mk _ q := h
  have hrel := Quot.eqvGen_exact hq
  clear h hq
  induction hrel with
  | rel _ _ hr => exact Or.inr hr
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih =>
    exact ih.elim (fun e => Or.inl e.symm) (fun h => Or.inr h.symm)
  | trans a b c hab hbc ih₁ ih₂ =>
    rcases ih₁ with e | ⟨ha, hb⟩
    · subst b
      exact ih₂
    · rcases ih₂ with e | ⟨_, hc⟩
      · subst c
        exact Or.inr ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hc⟩

private theorem sphereIdentityLoop_eq_point (n : ℕ) (v : Fin n → I)
    (h : sphereIdentityLoop.{u} n v = (sphereSpectrum.{u}.stage n).point) :
    v ∈ Cube.boundary (Fin n) := by
  induction n with
  | zero =>
    have h' : ULift.up true = (ULift.up false : ULift.{u} Bool) := h
    exact Bool.noConfusion (congrArg ULift.down h')
  | succ n ih =>
    have h' : suspMk (sphereSpectrum.{u}.stage n) (v (Fin.last n))
        (sphereIdentityLoop n (Fin.init v)) =
        suspMk (sphereSpectrum.{u}.stage n) 0 (sphereSpectrum.{u}.stage n).point := h
    rcases suspension_mk_eq (p := (v (Fin.last n), sphereIdentityLoop n (Fin.init v)))
        (q := (0, (sphereSpectrum.{u}.stage n).point)) h' with he | ⟨ht | ht | hx, _⟩
    · exact ⟨Fin.last n, Or.inl (congrArg Prod.fst he)⟩
    · exact ⟨Fin.last n, Or.inl ht⟩
    · exact ⟨Fin.last n, Or.inr ht⟩
    · obtain ⟨i, hi⟩ := ih (Fin.init v) hx
      exact ⟨i.castSucc, hi⟩

private theorem sphereIdentityLoop_fibers (n : ℕ) (v w : Fin n → I)
    (h : sphereIdentityLoop.{u} n v = sphereIdentityLoop n w) :
    v = w ∨ v ∈ Cube.boundary (Fin n) ∧ w ∈ Cube.boundary (Fin n) := by
  induction n with
  | zero => exact Or.inl (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have h' : suspMk (sphereSpectrum.{u}.stage n) (v (Fin.last n))
        (sphereIdentityLoop n (Fin.init v)) =
        suspMk (sphereSpectrum.{u}.stage n) (w (Fin.last n))
          (sphereIdentityLoop n (Fin.init w)) := h
    rcases suspension_mk_eq (p := (v (Fin.last n), sphereIdentityLoop n (Fin.init v)))
        (q := (w (Fin.last n), sphereIdentityLoop n (Fin.init w))) h' with he | ⟨hv, hw⟩
    · rcases ih _ _ (congrArg Prod.snd he) with hh | ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
      · left
        have ht : v (Fin.last n) = w (Fin.last n) := congrArg Prod.fst he
        rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, hh, ht]
      · exact Or.inr ⟨⟨i.castSucc, hi⟩, ⟨k.castSucc, hk⟩⟩
    · exact Or.inr ⟨sphereIdentityLoop_eq_point (n + 1) v (suspMk_eq_point hv),
        sphereIdentityLoop_eq_point (n + 1) w (suspMk_eq_point hw)⟩

private theorem sphereIdentityLoop_surj_or_point (n : ℕ) (x : sphereSpectrum.{u}.stage n) :
    x = (sphereSpectrum.{u}.stage n).point ∨ ∃ v, sphereIdentityLoop n v = x := by
  induction n with
  | zero =>
    change ULift.{u} Bool at x
    rcases x with ⟨b⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr ⟨fun i => Fin.elim0 i, rfl⟩
  | succ n ih =>
    refine Quot.inductionOn x ?_
    rintro ⟨t, x⟩
    rcases ih x with rfl | ⟨v, rfl⟩
    · exact Or.inl (suspMk_eq_point (Or.inr (Or.inr rfl)))
    · refine Or.inr ⟨(@Fin.snoc n (fun _ => I) v t), ?_⟩
      change suspMk (sphereSpectrum.{u}.stage n) ((@Fin.snoc n (fun _ => I) v t) (Fin.last n))
        (sphereIdentityLoop n (Fin.init ((@Fin.snoc n (fun _ => I) v t)))) = suspMk _ t (sphereIdentityLoop n v)
      rw [Fin.init_snoc, Fin.snoc_last]

open KTheoryFoundations.RelativeHurewiczSpec in
private theorem twoSphere_identity_homeomorph :
    IsHomeomorph (sphereRepresentative (sphereIdentityLoop.{u} 2)) := by
  let s := sphereSpectrum.{u}.stage 2
  have : T2Space s := by
    change T2Space (sphereSpectrum.{u}.stage 2)
    rw [← sphereStageCW_space]
    exact (sphereStageCW 2).hausdorff
  have : CompactSpace (cubePair.{u} 2).space :=
    inferInstanceAs (CompactSpace (ULift.{u} (Fin 2 → I)))
  have : CompactSpace sphereTwo.{u} := by
    change CompactSpace (Quotient (P202Specs.GoodPairQuotient.collapseSetoid (cubePair 2)))
    infer_instance
  apply isHomeomorph_iff_continuous_bijective.2
  refine ⟨(sphereRepresentative _).hom.continuous, ?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y (fun v w h => ?_)
    have he := sphereIdentityLoop_fibers 2 v.down w.down h
    apply Quotient.sound
    change v = w ∨ (v.down ∈ Cube.boundary (Fin 2) ∧ w.down ∈ Cube.boundary (Fin 2))
    exact he.imp ULift.ext id
  · intro x
    rcases sphereIdentityLoop_surj_or_point 2 x with rfl | ⟨v, rfl⟩
    · refine ⟨sphereBasepoint, ?_⟩
      exact GenLoop.boundary (sphereIdentityLoop 2) _ ⟨0, Or.inl rfl⟩
    · exact ⟨P202Specs.GoodPairQuotient.quotientProjection (cubePair 2) (ULift.up v), rfl⟩


open KTheoryFoundations.RelativeHurewiczSpec in
open KTheoryFoundations.TopologyModelSpec (integralHomology) in
theorem sphereDegreeZero_conditional : Specs.Expected.sphereDegreeZero.{u} := by
  let X := sphereSpectrum.{u}.stage 2
  have : P202.Cellular.CWStructure X := by
    change P202.Cellular.CWStructure (sphereSpectrum.{u}.stage 2)
    rw [← sphereStageCW_space]
    exact SpaceCofibers.cwStructure _
  have : SimplyConnectedSpace X := by
    change SimplyConnectedSpace (sphereSpectrum.{u}.stage 2)
    rw [← sphereStageCW_space]
    exact RelativeExcision.SuspensionPairs.suspension_simplyConnected
      (X := sphereStageCW 1) (sphereStageCW_connectivity 1 (by decide)).1
  obtain ⟨o, e, he, _⟩ := KTheoryFoundations.RelativeHurewicz.degreeTwoHurewicz.{u}
  let h := TopCat.isoOfHomeo twoSphere_identity_homeomorph.{u}.homeomorph
  let orientation := o.trans (((integralHomology 2).mapIso h).toLinearEquiv)
  let d : (stablePiDiagram sphereSpectrum.{u} 0).obj 0 ≃+ ℤ :=
    (e X.space X.point).toAdditive.trans orientation.symm.toAddEquiv
  apply sphereDegreeZero_of_twoSphere d
  change orientation.symm (Multiplicative.toAdd (e X.space X.point
    (Quotient.mk' (sphereIdentityLoop.{u} 2)))) = 1
  apply orientation.symm_apply_eq.mpr
  exact congrArg Multiplicative.toAdd (he X.space X.point (sphereIdentityLoop 2))

end JointGeometry.StableExact

universe v8_closure_8ef072d23be3c05f_u0
theorem _root_.«JointGeometry».«StableExact».«finiteSupportComparison» : _root_.«JointGeometry».«StableExact».«Specs».«Expected».«finiteSupportComparison».{v8_closure_8ef072d23be3c05f_u0} :=
  @_root_.«JointGeometry».«StableExact».«finiteSupportComparison_conditional».{v8_closure_8ef072d23be3c05f_u0}
theorem _root_.«JointGeometry».«StableExact».«homotopyCofiberExact» : _root_.«JointGeometry».«StableExact».«Specs».«Expected».«homotopyCofiberExact».{v8_closure_8ef072d23be3c05f_u0} :=
  @_root_.«JointGeometry».«StableExact».«homotopyCofiberExact_conditional».{v8_closure_8ef072d23be3c05f_u0}
theorem _root_.«JointGeometry».«StableExact».«omegaProduct» : _root_.«JointGeometry».«StableExact».«Specs».«Expected».«omegaProduct».{v8_closure_8ef072d23be3c05f_u0} :=
  @_root_.«JointGeometry».«StableExact».«omegaProduct_conditional».{v8_closure_8ef072d23be3c05f_u0}
theorem _root_.«JointGeometry».«StableExact».«omegaProductPi» : _root_.«JointGeometry».«StableExact».«Specs».«Expected».«omegaProductPi».{v8_closure_8ef072d23be3c05f_u0} :=
  @_root_.«JointGeometry».«StableExact».«omegaProductPi_conditional».{v8_closure_8ef072d23be3c05f_u0}
theorem _root_.«JointGeometry».«StableExact».«productIsOmega» : _root_.«JointGeometry».«StableExact».«Specs».«Expected».«productIsOmega».{v8_closure_8ef072d23be3c05f_u0} :=
  @_root_.«JointGeometry».«StableExact».«productIsOmega_conditional».{v8_closure_8ef072d23be3c05f_u0}
theorem _root_.«JointGeometry».«StableExact».«representedCofiberExact» : _root_.«JointGeometry».«StableExact».«Specs».«Expected».«representedCofiberExact».{v8_closure_8ef072d23be3c05f_u0} :=
  @_root_.«JointGeometry».«StableExact».«representedCofiberExact_conditional».{v8_closure_8ef072d23be3c05f_u0} (@_root_.«JointGeometry».«StableExact».«Additivity».«stablePreadditive».{v8_closure_8ef072d23be3c05f_u0})
theorem _root_.«JointGeometry».«StableExact».«sphereDegreeZero» : _root_.«JointGeometry».«StableExact».«Specs».«Expected».«sphereDegreeZero».{v8_closure_8ef072d23be3c05f_u0} :=
  @_root_.«JointGeometry».«StableExact».«sphereDegreeZero_conditional».{v8_closure_8ef072d23be3c05f_u0}
theorem _root_.«JointGeometry».«StableExact».«sphereNegative» : _root_.«JointGeometry».«StableExact».«Specs».«Expected».«sphereNegative».{v8_closure_8ef072d23be3c05f_u0} :=
  @_root_.«JointGeometry».«StableExact».«sphereNegative_conditional».{v8_closure_8ef072d23be3c05f_u0}
theorem _root_.«JointGeometry».«StableExact».«wedgeCohomology» : _root_.«JointGeometry».«StableExact».«Specs».«Expected».«wedgeCohomology».{v8_closure_8ef072d23be3c05f_u0} :=
  @_root_.«JointGeometry».«StableExact».«wedgeCohomology_conditional».{v8_closure_8ef072d23be3c05f_u0}
theorem _root_.«JointGeometry».«StableExact».«wedgeCoproduct» : _root_.«JointGeometry».«StableExact».«Specs».«Expected».«wedgeCoproduct».{v8_closure_8ef072d23be3c05f_u0} :=
  @_root_.«JointGeometry».«StableExact».«wedgeCoproduct_conditional».{v8_closure_8ef072d23be3c05f_u0}
theorem _root_.«JointGeometry».«StableExact».«wedgePi» : _root_.«JointGeometry».«StableExact».«Specs».«Expected».«wedgePi».{v8_closure_8ef072d23be3c05f_u0} :=
  @_root_.«JointGeometry».«StableExact».«wedgePi_conditional».{v8_closure_8ef072d23be3c05f_u0}
