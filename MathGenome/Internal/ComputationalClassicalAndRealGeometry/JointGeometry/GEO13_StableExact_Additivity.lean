import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact_Additivity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Biproducts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionStableComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import Mathlib.CategoryTheory.Preadditive.OfBiproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs JointGeometry.StableModels.Specs
open JointGeometry.CWReplacement.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExact.Biproducts

universe u

namespace JointGeometry.StableExact.Additivity

open private clamp continuous_clamp clamp_eq clamp_zero clamp_coe clamp_one
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private abbrev S := suspensionFunctor.{u}
private abbrev L := stableLocalization.{u}
private abbrev D := stableCategory.{u}

private def firstHalf (t : I) : I := clamp (2 * (t : ℝ))
private def secondHalf (t : I) : I := clamp (2 * (t : ℝ) - 1)

private theorem firstHalf_continuous : Continuous firstHalf :=
  continuous_clamp.comp (by fun_prop)
private theorem secondHalf_continuous : Continuous secondHalf :=
  continuous_clamp.comp (by fun_prop)

private theorem firstHalf_zero : firstHalf 0 = 0 := by
  simpa [firstHalf] using clamp_zero
private theorem secondHalf_one : secondHalf 1 = 1 := by
  norm_num [secondHalf, clamp_one]

private theorem firstHalf_eq_one (t : I) (h : 1 ≤ 2 * (t : ℝ)) : firstHalf t = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (2 * (t : ℝ))) = 1
  rw [min_eq_left h, max_eq_right zero_le_one]

private theorem secondHalf_eq_zero (t : I) (h : 2 * (t : ℝ) ≤ 1) : secondHalf t = 0 := by
  apply Subtype.ext
  have hn : 2 * (t : ℝ) - 1 ≤ 0 := sub_nonpos.mpr h
  change max 0 (min 1 (2 * (t : ℝ) - 1)) = 0
  rw [min_eq_right (hn.trans zero_le_one), max_eq_left hn]

private theorem firstHalf_one : firstHalf 1 = 1 :=
  firstHalf_eq_one _ (by norm_num)
private theorem secondHalf_zero : secondHalf 0 = 0 :=
  secondHalf_eq_zero _ (by norm_num)

/-- Concatenate two maps from a reduced suspension. -/
private def concatenateLevel {X Y : BasedSpace.{u}} (f g : BasedMap (suspension X) Y) :
    BasedMap (suspension X) Y :=
  suspDesc ⟨fun p => if 2 * (p.1 : ℝ) ≤ 1 then f (suspMk X (firstHalf p.1) p.2)
      else g (suspMk X (secondHalf p.1) p.2), by
    apply continuous_if_le (by fun_prop) continuous_const
    · exact (f.hom.continuous.comp ((continuous_suspMk X).comp
        ((firstHalf_continuous.comp continuous_fst).prodMk continuous_snd))).continuousOn
    · exact (g.hom.continuous.comp ((continuous_suspMk X).comp
        ((secondHalf_continuous.comp continuous_fst).prodMk continuous_snd))).continuousOn
    · intro p hp
      rw [firstHalf_eq_one _ hp.ge, secondHalf_eq_zero _ hp.le,
        suspMk_eq_point (Or.inr (Or.inl rfl)), suspMk_eq_point (Or.inl rfl)]
      exact f.point_eq.trans g.point_eq.symm⟩
    (by
      rintro ⟨t, x⟩ (ht | ht | hx)
      · change t = 0 at ht
        subst t
        change (if 2 * ((0 : I) : ℝ) ≤ 1 then f (suspMk X (firstHalf 0) x)
          else g (suspMk X (secondHalf 0) x)) = Y.point
        rw [ite_eq_left (by norm_num), firstHalf_zero, suspMk_eq_point (Or.inl rfl)]
        exact f.point_eq
      · change t = 1 at ht
        subst t
        have hn : ¬ 2 * ((1 : I) : ℝ) ≤ 1 := by norm_num
        change (if 2 * ((1 : I) : ℝ) ≤ 1 then f (suspMk X (firstHalf 1) x)
          else g (suspMk X (secondHalf 1) x)) = Y.point
        rw [ite_eq_right hn, secondHalf_one, suspMk_eq_point (Or.inr (Or.inl rfl))]
        exact g.point_eq
      · change x = X.point at hx
        subst x
        change (if 2 * (t : ℝ) ≤ 1 then f (suspMk X (firstHalf t) X.point)
          else g (suspMk X (secondHalf t) X.point)) = Y.point
        split_ifs
        · rw [suspMk_eq_point (Or.inr (Or.inr rfl)), f.point_eq]
        · rw [suspMk_eq_point (Or.inr (Or.inr rfl)), g.point_eq])

private theorem concatenateLevel_mk {X Y : BasedSpace.{u}} (f g : BasedMap (suspension X) Y)
    (t : I) (x : X) :
    concatenateLevel f g (suspMk X t x) =
      if 2 * (t : ℝ) ≤ 1 then f (suspMk X (firstHalf t) x)
      else g (suspMk X (secondHalf t) x) := rfl

private def concatenate {E F : ConvenientSpectrum.{u}} (f g : S.obj E ⟶ F) : S.obj E ⟶ F :=
  ⟨{ level n := concatenateLevel (f.hom.level n) (g.hom.level n)
     commute n t z := by
       refine Quot.inductionOn z (fun p => ?_)
       rcases p with ⟨s, x⟩
       change concatenateLevel _ _ (suspMk _ s (E.obj.structureMap n (suspMk _ t x))) =
         F.obj.structureMap n (suspMk _ t (concatenateLevel _ _ (suspMk _ s x)))
       erw [concatenateLevel_mk, concatenateLevel_mk]
       split_ifs with h
       · exact f.hom.commute n t (suspMk _ (firstHalf s) x)
       · exact g.hom.commute n t (suspMk _ (secondHalf s) x) }⟩

private theorem concatenate_comp {E F G : ConvenientSpectrum.{u}}
    (f g : S.obj E ⟶ F) (k : F ⟶ G) :
    concatenate f g ≫ k = concatenate (f ≫ k) (g ≫ k) := by
  apply ObjectProperty.hom_ext convenientStages
  apply SpectrumMap.ext
  intro n z
  refine Quot.inductionOn z (fun p => ?_)
  rcases p with ⟨t, x⟩
  change k.hom.level n (concatenateLevel _ _ (suspMk _ t x)) =
    concatenateLevel _ _ (suspMk _ t x)
  erw [concatenateLevel_mk, concatenateLevel_mk]
  split_ifs <;> rfl

private def reparameterizeLevel (X : BasedSpace.{u}) (a : C(I, I))
    (h₀ : a 0 = 0 ∨ a 0 = 1) (h₁ : a 1 = 0 ∨ a 1 = 1) :
    BasedMap (suspension X) (suspension X) :=
  suspDesc ⟨fun p => suspMk X (a p.1) p.2,
    (continuous_suspMk X).comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by
      rintro ⟨t, x⟩ (h | h | h)
      · change t = 0 at h
        subst t
        exact suspMk_eq_point (h₀.imp_right Or.inl)
      · change t = 1 at h
        subst t
        exact suspMk_eq_point (h₁.imp_right Or.inl)
      · exact suspMk_eq_point (Or.inr (Or.inr h)))

private def reparameterize (E : ConvenientSpectrum.{u}) (a : C(I, I))
    (h₀ : a 0 = 0 ∨ a 0 = 1) (h₁ : a 1 = 0 ∨ a 1 = 1) : S.obj E ⟶ S.obj E :=
  ⟨{ level n := reparameterizeLevel (E.obj.stage n) a h₀ h₁
     commute _ _ z := Quot.inductionOn z fun _ => rfl }⟩

private def reflectCoordinate (E : ConvenientSpectrum.{u}) : S.obj E ⟶ S.obj E :=
  reparameterize E ⟨unitInterval.symm, unitInterval.continuous_symm⟩
    (Or.inr unitInterval.symm_zero) (Or.inl unitInterval.symm_one)

/-- Interpolate between reparameterizations agreeing at both endpoints. -/
private def reparameterizationHomotopy (E : ConvenientSpectrum.{u}) (a b : C(I, I))
    (h₀ : a 0 = b 0) (h₁ : a 1 = b 1)
    (ha₀ : a 0 = 0 ∨ a 0 = 1) (ha₁ : a 1 = 0 ∨ a 1 = 1) :
    SpectrumHomotopy (reparameterize E a ha₀ ha₁).hom
      (reparameterize E b (h₀ ▸ ha₀) (h₁ ▸ ha₁)).hom := by
  let c (s t : I) := clamp ((1 - (s : ℝ)) * (a t : ℝ) + (s : ℝ) * (b t : ℝ))
  have hc : Continuous (fun p : I × I => c p.1 p.2) :=
    continuous_clamp.comp (by fun_prop)
  have hc₀ (t : I) : c 0 t = a t := by simp [c, clamp_coe]
  have hc₁ (t : I) : c 1 t = b t := by simp [c, clamp_coe]
  have hc_end (s t : I) (he : a t = b t) : c s t = a t := by
    simp only [c, ← he]
    rw [show (1 - (s : ℝ)) * (a t : ℝ) + (s : ℝ) * (a t : ℝ) = (a t : ℝ) by ring,
      clamp_coe]
  let G (X : BasedSpace.{u}) : C(I × suspension X, suspension X) :=
    liftInterval ⟨fun p : I × (I × X) => suspMk X (c p.1 p.2.1) p.2.2,
      (continuous_suspMk X).comp ((hc.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        continuous_snd.snd)⟩ (by
          intro s p q hpq
          have hp (z : I × X) (hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = X.point) :
              suspMk X (c s z.1) z.2 = (suspension X).point := by
            apply suspMk_eq_point
            rcases hz with h | h | h
            · rw [h, hc_end s 0 h₀]
              exact ha₀.imp_right Or.inl
            · rw [h, hc_end s 1 h₁]
              exact ha₁.imp_right Or.inl
            · exact Or.inr (Or.inr h)
          exact (hp p hpq.1).trans (hp q hpq.2).symm)
  refine ⟨fun n => ?_, ?_⟩
  · let X := E.obj.stage n
    refine { toFun := G X
             continuous_toFun := (G X).continuous
             map_zero_left := ?_
             map_one_left := ?_
             prop' := ?_ }
    · intro z
      refine Quot.inductionOn z (fun p => ?_)
      exact congrArg (fun t => suspMk X t p.2) (hc₀ p.1)
    · intro z
      refine Quot.inductionOn z (fun p => ?_)
      exact congrArg (fun t => suspMk X t p.2) (hc₁ p.1)
    · intro s z hz
      rw [Set.mem_singleton_iff.mp hz]
      change suspMk X (c s 0) X.point = _
      rw [suspMk_eq_point (Or.inr (Or.inr rfl))]
      exact (reparameterizeLevel X a ha₀ ha₁).point_eq.symm
  · intro n s t z
    exact Quot.inductionOn z (fun _ => rfl)

private theorem concatenate_identity_constant (E : ConvenientSpectrum.{u}) :
    L.map (concatenate (𝟙 (S.obj E)) (constantConvenientMap _ _)) = 𝟙 (L.obj (S.obj E)) := by
  let a : C(I, I) := ⟨firstHalf, firstHalf_continuous⟩
  let b : C(I, I) := ContinuousMap.id I
  let A := reparameterize E a (Or.inl firstHalf_zero) (Or.inr firstHalf_one)
  have hA : concatenate (𝟙 (S.obj E)) (constantConvenientMap _ _) = A := by
    apply ObjectProperty.hom_ext convenientStages
    apply SpectrumMap.ext
    intro n z
    refine Quot.inductionOn z (fun p => ?_)
    rcases p with ⟨t, x⟩
    change concatenateLevel _ _ (suspMk _ t x) = suspMk _ (firstHalf t) x
    erw [concatenateLevel_mk]
    split_ifs with h
    · rfl
    · exact (suspMk_eq_point (Or.inr (Or.inl (firstHalf_eq_one t (le_of_not_ge h))))).symm
  rw [hA, ← L.map_id]
  have hb : reparameterize E b (Or.inl rfl) (Or.inr rfl) = 𝟙 (S.obj E) := by
    apply ObjectProperty.hom_ext convenientStages
    exact SpectrumMap.ext (fun _ z => Quot.inductionOn z (fun _ => rfl))
  rw [← hb]
  exact StableModels.localized_maps_eq_of_homotopy
    (reparameterizationHomotopy E a b firstHalf_zero firstHalf_one _ _)

private theorem concatenate_constant_identity (E : ConvenientSpectrum.{u}) :
    L.map (concatenate (constantConvenientMap _ _) (𝟙 (S.obj E))) = 𝟙 (L.obj (S.obj E)) := by
  let a : C(I, I) := ⟨secondHalf, secondHalf_continuous⟩
  let b : C(I, I) := ContinuousMap.id I
  let A := reparameterize E a (Or.inl secondHalf_zero) (Or.inr secondHalf_one)
  have hA : concatenate (constantConvenientMap _ _) (𝟙 (S.obj E)) = A := by
    apply ObjectProperty.hom_ext convenientStages
    apply SpectrumMap.ext
    intro n z
    refine Quot.inductionOn z (fun p => ?_)
    rcases p with ⟨t, x⟩
    change concatenateLevel _ _ (suspMk _ t x) = suspMk _ (secondHalf t) x
    erw [concatenateLevel_mk]
    split_ifs with h
    · exact (suspMk_eq_point (Or.inl (secondHalf_eq_zero t h))).symm
    · rfl
  rw [hA, ← L.map_id]
  have hb : reparameterize E b (Or.inl rfl) (Or.inr rfl) = 𝟙 (S.obj E) := by
    apply ObjectProperty.hom_ext convenientStages
    exact SpectrumMap.ext (fun _ z => Quot.inductionOn z (fun _ => rfl))
  rw [← hb]
  exact StableModels.localized_maps_eq_of_homotopy
    (reparameterizationHomotopy E a b secondHalf_zero secondHalf_one _ _)

private def triangleCoordinate (t : I) : I :=
  clamp (min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)))

private theorem triangleCoordinate_continuous : Continuous triangleCoordinate :=
  continuous_clamp.comp (by fun_prop)

private theorem triangleCoordinate_left (t : I) (h : 2 * (t : ℝ) ≤ 1) :
    triangleCoordinate t = firstHalf t := by
  unfold triangleCoordinate firstHalf
  rw [min_eq_left (by linarith)]

private theorem triangleCoordinate_right (t : I) (h : 1 ≤ 2 * (t : ℝ)) :
    triangleCoordinate t = unitInterval.symm (secondHalf t) := by
  have hupper := t.property.2
  change (t : ℝ) ≤ 1 at hupper
  unfold triangleCoordinate
  rw [min_eq_right (by linarith)]
  apply Subtype.ext
  change (clamp (2 - 2 * (t : ℝ)) : ℝ) = 1 - (clamp (2 * (t : ℝ) - 1) : ℝ)
  rw [clamp_eq ⟨by linarith, by linarith⟩, clamp_eq ⟨by linarith, by linarith⟩]
  ring

private theorem concatenate_identity_reflection [HasZeroMorphisms D.{u}]
    (E : ConvenientSpectrum.{u}) :
    L.map (concatenate (𝟙 (S.obj E)) (reflectCoordinate E)) = 0 := by
  let a : C(I, I) := ⟨triangleCoordinate, triangleCoordinate_continuous⟩
  let b : C(I, I) := ⟨fun _ => 0, continuous_const⟩
  have h₀ : a 0 = b 0 := (triangleCoordinate_left 0 (by norm_num)).trans firstHalf_zero
  have h₁ : a 1 = b 1 := by
    change triangleCoordinate 1 = 0
    rw [triangleCoordinate_right _ (by norm_num), secondHalf_one, unitInterval.symm_one]
  let A := reparameterize E a (Or.inl h₀) (Or.inl h₁)
  have hA : concatenate (𝟙 (S.obj E)) (reflectCoordinate E) = A := by
    apply ObjectProperty.hom_ext convenientStages
    apply SpectrumMap.ext
    intro n z
    refine Quot.inductionOn z (fun p => ?_)
    rcases p with ⟨t, x⟩
    change concatenateLevel _ _ (suspMk _ t x) = suspMk _ (triangleCoordinate t) x
    erw [concatenateLevel_mk]
    split_ifs with h
    · rw [triangleCoordinate_left t h]
      rfl
    · rw [triangleCoordinate_right t (le_of_not_ge h)]
      rfl
  rw [hA, ← localizationMap_constant]
  have H := reparameterizationHomotopy E a b h₀ h₁ (Or.inl h₀) (Or.inl h₁)
  have hb : reparameterize E b (h₀ ▸ Or.inl h₀) (h₁ ▸ Or.inl h₁) =
      constantConvenientMap (S.obj E) (S.obj E) := by
    apply ObjectProperty.hom_ext convenientStages
    apply SpectrumMap.ext
    intro n z
    refine Quot.inductionOn z (fun p => ?_)
    exact suspMk_eq_point (Or.inl rfl)
  exact (StableModels.localized_maps_eq_of_homotopy H).trans (congrArg (fun f => L.map f) hb)

open private rawConvenientWedge wedgeReflectionIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

private def rawSummand {J : Type u} (E : J → ConvenientSpectrum.{u}) (i : J) :
    E i ⟶ rawConvenientWedge E := ⟨wedgeSummand (fun i => (E i).obj) i⟩

/-- Strict folding on the suspension of the unreflected wedge. -/
private def suspendedWedgeDesc {J : Type u} {E : J → ConvenientSpectrum.{u}}
    {F : ConvenientSpectrum.{u}} (f : ∀ i, S.obj (E i) ⟶ F) :
    S.obj (rawConvenientWedge E) ⟶ F :=
  ⟨{ level n := wedgeStructure (fun i => (f i).hom.level n)
     commute n t z := by
       refine Quot.inductionOn z (fun p => ?_)
       rcases p with ⟨s, x⟩
       refine Quot.inductionOn x ?_
       rintro (_ | ⟨i, x⟩)
       · change (F.obj.stage (n + 1)).point =
           F.obj.structureMap n (suspMk _ t (F.obj.stage n).point)
         rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
       · exact (f i).hom.commute n t (suspMk _ s x) }⟩

private theorem suspendedWedgeDesc_fac {J : Type u} {E : J → ConvenientSpectrum.{u}}
    {F : ConvenientSpectrum.{u}} (f : ∀ i, S.obj (E i) ⟶ F) (i : J) :
    S.map (rawSummand E i) ≫ suspendedWedgeDesc f = f i := by
  apply ObjectProperty.hom_ext convenientStages
  apply SpectrumMap.ext
  intro n z
  exact Quot.inductionOn z (fun _ => rfl)

private def shiftComparison :
    S ⋙ L ≅ L ⋙ StableModels.stableShiftEquivalence.{u}.functor :=
  Classical.choice StableModels.SuspensionStableComparison.suspensionLocalizationIso ≪≫
    Classical.choice StableModels.stableShiftEquivalence_forward

/-- The strict suspended wedge inclusions remain jointly epic after localization. -/
private theorem suspendedSummands_hom_ext {J : Type u} (E : J → ConvenientSpectrum.{u})
    (hE : ∀ i, HasCWStructure (E i).obj) {Y : D.{u}}
    {f g : L.obj (S.obj (rawConvenientWedge E)) ⟶ Y}
    (h : ∀ i, L.map (S.map (rawSummand E i)) ≫ f =
      L.map (S.map (rawSummand E i)) ≫ g) : f = g := by
  let T := StableModels.stableShiftEquivalence.{u}.functor
  let e := shiftComparison.{u}.app (rawConvenientWedge E)
  let w := T.mapIso (L.mapIso (wedgeReflectionIso E))
  obtain ⟨hc⟩ := StableWedges.wedgeCoproduct E hE
  have hc' := isColimitOfPreserves T hc
  apply (cancel_epi e.inv).1
  apply (cancel_epi w.inv).1
  apply hc'.hom_ext
  rintro ⟨i⟩
  change T.map (L.map (convenientWedgeSummand E i)) ≫ (w.inv ≫ e.inv ≫ f) =
    T.map (L.map (convenientWedgeSummand E i)) ≫ (w.inv ≫ e.inv ≫ g)
  have hw : rawSummand E i ≫ (wedgeReflectionIso E).hom =
      convenientWedgeSummand E i := rfl
  have hi : T.map (L.map (rawSummand E i)) ≫ e.inv =
      (shiftComparison.{u}.app (E i)).inv ≫ L.map (S.map (rawSummand E i)) :=
    shiftComparison.{u}.inv.naturality (rawSummand E i)
  rw [← hw, L.map_comp, T.map_comp]
  change (_ ≫ w.hom) ≫ w.inv ≫ e.inv ≫ f = (_ ≫ w.hom) ≫ w.inv ≫ e.inv ≫ g
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hi]
  exact congrArg (fun z => (shiftComparison.{u}.app (E i)).inv ≫ z) (h i)

open SemiadditiveOfBinaryBiproducts

@[instance_reducible] private def stableZeroMorphisms : HasZeroMorphisms D.{u} :=
  localizedPointIsZero.{u}.hasZeroMorphisms

local instance : HasZeroMorphisms D.{u} := stableZeroMorphisms
local instance : HasFiniteBiproducts D.{u} := stableHasFiniteBiproducts stableZeroMorphisms
local instance : HasBinaryBiproducts D.{u} := hasBinaryBiproducts_of_finite_biproducts D
attribute [local instance] addCommMonoidHomOfHasBinaryBiproducts

/-- Under the biproduct addition, coordinate reflection is minus identity. -/
private theorem suspended_id_has_inverse (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) :
    𝟙 (L.obj (S.obj E)) + L.map (reflectCoordinate E) = 0 := by
  let A := S.obj E
  let X := L.obj A
  let C : ULift.{u} Bool → ConvenientSpectrum.{u} := fun _ => E
  let left : ULift.{u} Bool := ⟨false⟩
  let right : ULift.{u} Bool := ⟨true⟩
  let j (i : ULift.{u} Bool) := S.map (rawSummand C i)
  let p (i : ULift.{u} Bool) : S.obj (rawConvenientWedge C) ⟶ A :=
    suspendedWedgeDesc (E := C) (fun k => if k = i then 𝟙 A else constantConvenientMap A A)
  let v := reflectCoordinate E
  let fold : S.obj (rawConvenientWedge C) ⟶ A :=
    suspendedWedgeDesc (E := C) (fun i => if i = left then 𝟙 A else v)
  let pinch := concatenate (j left) (j right)
  let k := biprod.lift (L.map (p left)) (L.map (p right))
  have p_left_left : j left ≫ p left = 𝟙 A := by
    change _ ≫ suspendedWedgeDesc _ = _
    rw [suspendedWedgeDesc_fac, ite_eq_left rfl]
  have p_left_right : j left ≫ p right = constantConvenientMap A A := by
    have hn : left ≠ right := by decide
    change _ ≫ suspendedWedgeDesc _ = _
    rw [suspendedWedgeDesc_fac, ite_eq_right hn]
  have p_right_left : j right ≫ p left = constantConvenientMap A A := by
    have hn : right ≠ left := by decide
    change _ ≫ suspendedWedgeDesc _ = _
    rw [suspendedWedgeDesc_fac, ite_eq_right hn]
  have p_right_right : j right ≫ p right = 𝟙 A := by
    change _ ≫ suspendedWedgeDesc _ = _
    rw [suspendedWedgeDesc_fac, ite_eq_left rfl]
  have k_left : L.map (j left) ≫ k = biprod.inl := by
    apply biprod.hom_ext
    · simp only [Category.assoc, k, biprod.lift_fst, ← L.map_comp, p_left_left]
      exact (L.map_id A).trans (biprod.inl_fst (X := X) (Y := X)).symm
    · simp only [Category.assoc, k, biprod.lift_snd, ← L.map_comp, p_left_right]
      exact (localizationMap_constant A A).trans (biprod.inl_snd (X := X) (Y := X)).symm
  have k_right : L.map (j right) ≫ k = biprod.inr := by
    apply biprod.hom_ext
    · simp only [Category.assoc, k, biprod.lift_fst, ← L.map_comp, p_right_left]
      exact (localizationMap_constant A A).trans (biprod.inr_fst (X := X) (Y := X)).symm
    · simp only [Category.assoc, k, biprod.lift_snd, ← L.map_comp, p_right_right]
      exact (L.map_id A).trans (biprod.inr_snd (X := X) (Y := X)).symm
  have diag : L.map pinch ≫ k = biprod.lift (𝟙 X) (𝟙 X) := by
    apply biprod.hom_ext
    · simp only [Category.assoc, k, biprod.lift_fst, ← L.map_comp, pinch,
        concatenate_comp, p_left_left, p_right_left]
      exact (concatenate_identity_constant E).trans (biprod.lift_fst (𝟙 X) (𝟙 X)).symm
    · simp only [Category.assoc, k, biprod.lift_snd, ← L.map_comp, pinch,
        concatenate_comp, p_left_right, p_right_right]
      exact (concatenate_constant_identity E).trans (biprod.lift_snd (𝟙 X) (𝟙 X)).symm
  have fold_left : j left ≫ fold = 𝟙 A := by
    change _ ≫ suspendedWedgeDesc _ = _
    rw [suspendedWedgeDesc_fac, ite_eq_left rfl]
  have fold_right : j right ≫ fold = v := by
    have hn : right ≠ left := by decide
    change _ ≫ suspendedWedgeDesc _ = _
    rw [suspendedWedgeDesc_fac, ite_eq_right hn]
  have fold_eq : k ≫ biprod.desc (𝟙 X) (L.map v) = L.map fold := by
    apply suspendedSummands_hom_ext C (fun _ => hE)
    intro i
    rcases i with ⟨_ | _⟩
    · change L.map (j left) ≫ k ≫ biprod.desc (𝟙 X) (L.map v) =
        L.map (j left) ≫ L.map fold
      rw [← Category.assoc, k_left, biprod.inl_desc, ← L.map_comp, fold_left, L.map_id]
    · change L.map (j right) ≫ k ≫ biprod.desc (𝟙 X) (L.map v) =
        L.map (j right) ≫ L.map fold
      rw [← Category.assoc, k_right, biprod.inr_desc, ← L.map_comp, fold_right]
  change 𝟙 X + L.map v = 0
  rw [add_eq_right_addition, ← diag, Category.assoc, fold_eq, ← L.map_comp]
  change L.map (concatenate (j left) (j right) ≫ fold) = 0
  rw [concatenate_comp, fold_left, fold_right]
  exact concatenate_identity_reflection E

private theorem every_object_is_suspended (X : D.{u}) :
    ∃ E : ConvenientSpectrum.{u}, HasCWStructure E.obj ∧ Nonempty (L.obj (S.obj E) ≅ X) := by
  let T := StableModels.stableShiftEquivalence.{u}
  let W := convenientStableEquivalence.{u}
  let Y := T.inverse.obj X
  let E := (Localization.Construction.objEquiv W).symm Y
  let e : L.obj E ≅ Y :=
    eqToIso ((Localization.Construction.objEquiv W).apply_symm_apply Y)
  obtain ⟨C, f, hC, _, hf⟩ := JointGeometry.CWReplacement.cwReplacement E
  have : L.IsLocalization W :=
    inferInstanceAs (W.Q.IsLocalization W)
  exact ⟨C, hC, ⟨shiftComparison.app C ≪≫
    T.functor.mapIso (Localization.isoOfHom L W f hf ≪≫ e) ≪≫ T.counitIso.app X⟩⟩

private theorem identity_has_inverse (X : D.{u}) : ∃ a : X ⟶ X, 𝟙 X + a = 0 := by
  obtain ⟨E, hE, ⟨e⟩⟩ := every_object_is_suspended X
  refine ⟨e.inv ≫ L.map (reflectCoordinate E) ≫ e.hom, ?_⟩
  have h := congrArg (fun k => e.inv ≫ k ≫ e.hom) (suspended_id_has_inverse E hE)
  simpa only [add_comp, comp_add, Category.id_comp, Iso.inv_hom_id, zero_comp, comp_zero] using h

private theorem morphism_has_inverse {X Y : D.{u}} (f : X ⟶ Y) :
    ∃ g : X ⟶ Y, g + f = 0 := by
  obtain ⟨a, ha⟩ := identity_has_inverse X
  refine ⟨a ≫ f, ?_⟩
  calc
    a ≫ f + f = (𝟙 X) ≫ f + a ≫ f := by rw [Category.id_comp, add_comm]
    _ = 0 := by rw [← add_comp, ha, zero_comp]

@[instance_reducible] private def stableHomGroup (X Y : D.{u}) : AddCommGroup (X ⟶ Y) where
  __ := addCommMonoidHomOfHasBinaryBiproducts X Y
  neg f := (morphism_has_inverse f).choose
  neg_add_cancel f := (morphism_has_inverse f).choose_spec
  zsmul := letI : Neg (X ⟶ Y) := ⟨fun f => (morphism_has_inverse f).choose⟩; zsmulRec

@[instance_reducible] private def stablePreadditiveStructure : Preadditive D.{u} where
  homGroup := stableHomGroup
  add_comp _ _ _ := SemiadditiveOfBinaryBiproducts.add_comp
  comp_add _ _ _ := SemiadditiveOfBinaryBiproducts.comp_add

/-- Stable morphisms form abelian groups with bilinear composition, and
the same enrichment makes the forward shift additive. -/
theorem stablePreadditive : Specs.Expected.stablePreadditive.{u} := by
  let := stablePreadditiveStructure.{u}
  refine ⟨stablePreadditiveStructure, fun e => ?_⟩
  let : HasZeroObject D.{u} := localizedPointIsZero.hasZeroObject
  exact e.functor.additive_of_preserves_binary_products

/-- The witness specialized to the forward shift used for represented cohomology. -/
theorem stableShiftAdditive :
    ∃ p : Preadditive D.{u}, letI := p
      StableModels.stableShiftEquivalence.{u}.functor.Additive := by
  obtain ⟨p, hp⟩ := stablePreadditive.{u}
  exact ⟨p, hp StableModels.stableShiftEquivalence⟩

end JointGeometry.StableExact.Additivity
