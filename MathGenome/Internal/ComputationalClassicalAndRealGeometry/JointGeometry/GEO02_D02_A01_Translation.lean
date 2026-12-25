import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Translation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Cubic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveModel
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry WeierstrassCurve.Affine

universe u

namespace JointGeometry.ShortWeierstrass.Translation

open Specs.JointGeometry.ShortWeierstrass.Translation
open Specs.JointGeometry.ShortWeierstrass.Cubic (chartRatio originValue)
open Specs.SchemeFoundations.IntegralSchemeNormalization (genericPointMorphism)
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)
open SchemeFoundations.Specs.IntegralCurves (isCurve)
open private genericRestriction from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveExtension
open private chart pointChart imagePoint chartPull chartPoint_eq specPoint_chart specPoint_ratio
  chartPull_mem chartPull_eq chartPull_congr ratio_relation equation_short
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Cubic

attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] {E : Data k}

local instance (E : Data k) : IsProper (structureMap E) :=
  PlaneCurveCharts.proper (planeCurve E)

private theorem isCurve_structureMap (E : Data k) : isCurve (structureMap E) :=
  ⟨inferInstance, inferInstance, inferInstance,
    PlaneCurveCharts.dimension (planeCurve E) (Cubic.geometricallyIntegral E)⟩

private abbrev FunctionField (E : Data k) := (scheme E).functionField

local instance (E : Data k) : Algebra k (FunctionField E) :=
  functionFieldAlgebra (structureMap E)

private noncomputable def pointMap {L M : Type u} [Field L] [Field M]
    [Algebra k L] [Algebra k M] (h : L →ₐ[k] M) : Point E L →+ Point E M :=
  WeierstrassCurve.Affine.Point.map (W' := (weierstrass E.A E.B).toAffine) h

private noncomputable def genericPointOnCubic (E : Data k) : Point E (FunctionField E) :=
  Classical.choose
    ((Cubic.fieldPoints E (FunctionField E)).2 (genericPointMorphism (scheme E)) |>.mp
      (genericRestriction (scheme E) (structureMap E)))

private theorem specPoint_genericPointOnCubic (E : Data k) :
    specPoint (genericPointOnCubic E) = genericPointMorphism (scheme E) :=
  Classical.choose_spec
    ((Cubic.fieldPoints E (FunctionField E)).2 (genericPointMorphism (scheme E)) |>.mp
      (genericRestriction (scheme E) (structureMap E)))

private noncomputable def constantGenericPoint (T : Point E k) : Point E (FunctionField E) :=
  pointMap (Algebra.ofId k (FunctionField E)) T

private theorem exists_generic_translation (T : Point E k) :
    ∃! t : scheme E ⟶ scheme E,
      t ≫ structureMap E = structureMap E ∧
      genericPointMorphism (scheme E) ≫ t =
        specPoint (genericPointOnCubic E + constantGenericPoint T) := by
  let p := structureMap E
  have hn := PlaneCurveCharts.normal (planeCurve E) (Cubic.smooth E) (Cubic.geometricallyIntegral E)
  apply GeoVolumeTwo.CurveModel.extend p p (isCurve_structureMap E) hn
  rw [genericRestriction]
  exact specPoint_over_base _

private noncomputable def translation (T : Point E k) : scheme E ⟶ scheme E :=
  (exists_generic_translation T).exists.choose

private theorem translation_over_base (T : Point E k) :
    translation T ≫ structureMap E = structureMap E :=
  (exists_generic_translation T).exists.choose_spec.1

private theorem translation_generic (T : Point E k) :
    genericPointMorphism (scheme E) ≫ translation T =
      specPoint (genericPointOnCubic E + constantGenericPoint T) :=
  (exists_generic_translation T).exists.choose_spec.2

private theorem translation_zero (E : Data k) : translation (0 : Point E k) = 𝟙 (scheme E) := by
  obtain ⟨f, hf, hu⟩ := exists_generic_translation (0 : Point E k)
  apply (hu _ ⟨translation_over_base _, translation_generic _⟩).trans
  symm
  apply hu
  refine ⟨Category.id_comp _, ?_⟩
  simp only [Category.comp_id, constantGenericPoint, map_zero, add_zero,
    specPoint_genericPointOnCubic]

private theorem chartPull_specMap {L M : Type u} [Field L] [Field M]
    [Algebra k L] [Algebra k M] (a : CommRingCat.of L ⟶ CommRingCat.of M)
    (g : Spec (.of L) ⟶ scheme E) {i : Fin 3}
    (hg : g (IsLocalRing.closedPoint L) ∈ chart E i) :
    chartPull (Spec.map a ≫ g) (i := i)
      (by
      change (Spec.map a ≫ g) (IsLocalRing.closedPoint M) ∈ _
      rw [Scheme.Hom.comp_apply]
      have he : Spec.map a (IsLocalRing.closedPoint M) = IsLocalRing.closedPoint L :=
        Subsingleton.elim _ _
      rw [he]
      exact hg) =
      chartPull g hg ≫ a := by
  unfold chartPull
  rw [Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc]
  change _ = (g.appLE (chart E i) ⊤ _ ≫ (Spec.map a).appLE ⊤ ⊤ (by simp)) ≫ _
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem specPoint_pointMap {L M : Type u} [Field L] [Field M]
    [Algebra k L] [Algebra k M] (a : L →ₐ[k] M) (P : Point E L) :
    specPoint (pointMap a P) = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ specPoint P := by
  have hcomp : (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ specPoint P) ≫ structureMap E =
      Spec.map (CommRingCat.ofHom (algebraMap k M)) := by
    rw [Category.assoc, specPoint_over_base P, ← Spec.map_comp]
    congr 1
    ext x
    exact a.commutes x
  apply chartPoint_eq (specPoint_over_base _) hcomp (specPoint_chart _) (by
    have hindex : pointChart (pointMap a P) = pointChart P := by cases P <;> rfl
    change (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ specPoint P)
      (IsLocalRing.closedPoint M) ∈ chart E (pointChart (pointMap a P))
    rw [Scheme.Hom.comp_apply, hindex]
    have he : Spec.map (CommRingCat.ofHom a.toRingHom) (IsLocalRing.closedPoint M) =
        IsLocalRing.closedPoint L := Subsingleton.elim _ _
    rw [he]
    exact specPoint_chart P)
  intro j
  rw [specPoint_ratio]
  have eval (P' : Point E L) :
      chartPull (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ specPoint P')
        (i := pointChart P') (by
          change (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ specPoint P')
            (IsLocalRing.closedPoint M) ∈ _
          rw [Scheme.Hom.comp_apply]
          have he : Spec.map (CommRingCat.ofHom a.toRingHom) (IsLocalRing.closedPoint M) =
              IsLocalRing.closedPoint L := Subsingleton.elim _ _
          rw [he]
          exact specPoint_chart P') (chartRatio E (pointChart P') j) =
        a (coordinates P' j) := by
    rw [chartPull_specMap _ _ (specPoint_chart P'), ConcreteCategory.comp_apply, specPoint_ratio]
    rfl
  cases P with
  | zero =>
    refine Eq.trans ?_ (eval (0 : Point E L)).symm
    change (![0, 1, 0] : Fin 3 → M) j = a ((![0, 1, 0] : Fin 3 → L) j)
    fin_cases j <;> simp
  | some x y h =>
    refine Eq.trans ?_ (eval (.some x y h : Point E L)).symm
    change (![a x, a y, 1] : Fin 3 → M) j = a ((![x, y, 1] : Fin 3 → L) j)
    fin_cases j <;> simp

private theorem genericPointOnCubic_ne_constant (T : Point E k) :
    genericPointOnCubic E ≠ constantGenericPoint T := by
  intro h
  have he := congrArg (fun P => specPoint (E := E) (L := FunctionField E) P) h
  rw [specPoint_genericPointOnCubic, constantGenericPoint, specPoint_pointMap] at he
  have hx : (specPoint T) (IsLocalRing.closedPoint k) = genericPoint (scheme E) := by
    have hh := congrArg (fun f : Spec (FunctionField E) ⟶ scheme E =>
      f (IsLocalRing.closedPoint (FunctionField E))) he
    rw [Scheme.fromSpecStalk_closedPoint, Scheme.Hom.comp_apply] at hh
    let z : Spec (.of k) := (Spec.map
      (CommRingCat.ofHom (Algebra.ofId k (FunctionField E)).toRingHom))
        (IsLocalRing.closedPoint (FunctionField E))
    exact (congrArg (specPoint T) (Subsingleton.elim _ z)).trans hh.symm
  have hT : specPoint T ≫ structureMap E = 𝟙 _ := by simpa using specPoint_over_base T
  haveI := isClosedImmersion_of_comp_eq_id _ _ hT
  have hclosed : IsClosed ({genericPoint (scheme E)} : Set (scheme E)) := by
    have hr : Set.range (specPoint T : Spec (.of k) → scheme E) =
        {(specPoint T) (IsLocalRing.closedPoint k)} :=
      Set.range_eq_singleton (fun z => congrArg (specPoint T) (Subsingleton.elim z _))
    rw [← hx, ← hr]
    exact (specPoint T).isClosedEmbedding.isClosed_range
  have hall : ({genericPoint (scheme E)} : Set (scheme E)) = Set.univ := by
    rw [← hclosed.closure_eq, (genericPoint_spec (scheme E)).def]
  haveI : Subsingleton (scheme E) := ⟨fun x y => by
    have mem (z : scheme E) : z ∈ ({genericPoint (scheme E)} : Set (scheme E)) :=
      hall.symm ▸ Set.mem_univ z
    exact (mem x).trans (mem y).symm⟩
  haveI : DiscreteTopology (scheme E) := Subsingleton.discreteTopology
  have hd := topologicalKrullDim_zero_of_discreteTopology (X := scheme E)
  rw [(isCurve_structureMap E).2.2.2] at hd
  exact (not_le_of_gt zero_lt_one) hd

private theorem closed_of_ne_generic (x : scheme E) (hx : x ≠ genericPoint (scheme E)) :
    IsClosed ({x} : Set (scheme E)) := by
  let X := scheme E
  let e := (irreducibleSetEquivPoints (α := X)).symm
  have he : ∀ a b : X, e a ≤ e b ↔ b ⤳ a := by
    intro a b
    change closure ({a} : Set X) ⊆ closure ({b} : Set X) ↔ _
    rw [isClosed_closure.closure_subset_iff, Set.singleton_subset_iff,
      specializes_iff_mem_closure]
  by_contra hn
  have hss : ¬ closure ({x} : Set X) ⊆ {x} := fun h =>
    hn (closure_subset_iff_isClosed.mp h)
  obtain ⟨y, hy, hyx⟩ := Set.not_subset.mp hss
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  have hyx' : y ≠ x := hyx
  have h₁ : e y < e x := lt_of_le_of_ne ((he y x).mpr hxy) (fun h => hyx' (e.injective h))
  have h₂ : e x < e (genericPoint X) := lt_of_le_of_ne
    ((he x _).mpr (genericPoint_specializes x)) (fun h => hx (e.injective h))
  let s : LTSeries (TopologicalSpace.IrreducibleCloseds X) :=
    ((RelSeries.singleton {(a, b) : TopologicalSpace.IrreducibleCloseds X × TopologicalSpace.IrreducibleCloseds X | a < b} (e y)).snoc (e x) (by simpa using h₁)).snoc
      (e (genericPoint X)) (by simpa using h₂)
  have hh := Order.LTSeries.length_le_krullDim s
  have hslen : s.length = 2 := by simp [s]
  rw [hslen] at hh
  change (2 : WithBot ℕ∞) ≤ topologicalKrullDim X at hh
  rw [(isCurve_structureMap E).2.2.2] at hh
  exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) hh

private theorem specPoint_generic_of_not_constant [IsAlgClosed k]
    (P : Point E (FunctionField E)) (hP : ∀ T : Point E k, P ≠ constantGenericPoint T) :
    (specPoint P) (IsLocalRing.closedPoint (FunctionField E)) = genericPoint (scheme E) := by
  by_contra hn
  let g := specPoint P
  let x := g (IsLocalRing.closedPoint (FunctionField E))
  have hx := closed_of_ne_generic x hn
  let p := structureMap E
  let a := pointOfClosedPoint p x hx
  have ha : a ≫ p = 𝟙 _ := pointOfClosedPoint_comp ..
  obtain ⟨T, ht⟩ := (Cubic.fieldPoints E k).2 a |>.mp (by simpa using ha)
  have hg : g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (FunctionField E))) :=
    specPoint_over_base P
  have fact : Spec.map (CommRingCat.ofHom (algebraMap k (FunctionField E))) ≫ a = g := by
    rw [← hg]
    let m := (scheme E).descResidueField (Scheme.stalkClosedPointTo g)
    have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField
      (FunctionField E) (scheme E) g
    change Spec.map m ≫ (scheme E).fromSpecResidueField x = g at h
    rw [← h]
    simp only [a, pointOfClosedPoint, Category.assoc, ← SpecMap_residueFieldIsoBase_inv,
      ← Spec.map_comp_assoc, Iso.hom_inv_id_assoc]
  apply hP T
  apply (Cubic.fieldPoints E (FunctionField E)).1
  change specPoint P = specPoint (constantGenericPoint T)
  rw [constantGenericPoint, specPoint_pointMap]
  change g = Spec.map (CommRingCat.ofHom (algebraMap k (FunctionField E))) ≫ specPoint T
  change specPoint T = a at ht
  rw [ht, fact]

private theorem generic_factor {L : Type u} [Field L] [Algebra k L]
    (P : Point E L)
    (hP : specPoint P (IsLocalRing.closedPoint L) = genericPoint (scheme E)) :
    ∃ a : FunctionField E →ₐ[k] L, pointMap a (genericPointOnCubic E) = P := by
  let g := specPoint P
  let X := scheme E
  let z := g (IsLocalRing.closedPoint L)
  let e : z = genericPoint X := hP
  let f : FunctionField E ⟶ CommRingCat.of L :=
    X.presheaf.stalkSpecializes (specializes_of_eq e) ≫ Scheme.stalkClosedPointTo g
  have hf : Spec.map f ≫ genericPointMorphism X = g := by
    dsimp only [f, genericPointMorphism]
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk g
  have ha : CommRingCat.ofHom (algebraMap k (FunctionField E)) ≫ f =
      CommRingCat.ofHom (algebraMap k L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← genericRestriction, ← Category.assoc, hf]
    exact specPoint_over_base P
  have hc (x : k) : f.hom (algebraMap k (FunctionField E) x) = algebraMap k L x :=
    congrArg (fun h : CommRingCat.of k ⟶ CommRingCat.of L => h.hom x) ha
  let a : FunctionField E →ₐ[k] L := ⟨f.hom, hc⟩
  refine ⟨a, (Cubic.fieldPoints E L).1 ?_⟩
  change specPoint (pointMap a (genericPointOnCubic E)) = specPoint P
  exact (specPoint_pointMap a (genericPointOnCubic E)).trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom a.toRingHom) ≫ f)
      (specPoint_genericPointOnCubic E) |>.trans hf)

private theorem translation_on_generic_image {L : Type u} [Field L] [Algebra k L]
    (P : Point E L)
    (hP : specPoint P (IsLocalRing.closedPoint L) = genericPoint (scheme E)) (T : Point E k) :
    specPoint P ≫ translation T = specPoint (P + pointMap (Algebra.ofId k L) T) := by
  obtain ⟨a, ha⟩ := generic_factor P hP
  have hconst : pointMap a (constantGenericPoint T) = pointMap (Algebra.ofId k L) T :=
    WeierstrassCurve.Affine.Point.map_baseChange a T
  rw [← ha, specPoint_pointMap, specPoint_genericPointOnCubic, Category.assoc, translation_generic]
  rw [← specPoint_pointMap, map_add, hconst]

private theorem translation_comp [IsAlgClosed k] (T U : Point E k) :
    translation T ≫ translation U = translation (T + U) := by
  obtain ⟨f, hf, hu⟩ := exists_generic_translation (T + U)
  apply (hu _ ⟨?_, ?_⟩).trans (hu _ ⟨translation_over_base _, translation_generic _⟩).symm
  · rw [Category.assoc, translation_over_base, translation_over_base]
  · have hP := specPoint_generic_of_not_constant (genericPointOnCubic E + constantGenericPoint T)
        (fun V hV => genericPointOnCubic_ne_constant (V - T) (by
          have h := congrArg (fun W : Point E (FunctionField E) => W - constantGenericPoint T) hV
          simpa [constantGenericPoint, map_sub] using h))
    rw [← Category.assoc, translation_generic, translation_on_generic_image _ hP]
    simp only [constantGenericPoint, map_add, add_assoc]

private noncomputable def translationIso [IsAlgClosed k] (T : Point E k) :
    scheme E ≅ scheme E where
  hom := translation T
  inv := translation (-T)
  hom_inv_id := by rw [translation_comp, add_neg_cancel, translation_zero]
  inv_hom_id := by rw [translation_comp, neg_add_cancel, translation_zero]

/-- The secant formula with slope numerator `m` and denominator `d`,
written in homogeneous coordinates without dividing by `d`. -/
private def secantCoordinates {R : Type*} [CommRing R] (x y a m d : R) : Fin 3 → R :=
  ![d * (m ^ 2 - d ^ 2 * (x + a)),
    m * (d ^ 2 * (2 * x + a) - m ^ 2) - d ^ 3 * y, d ^ 3]

private theorem map_secantCoordinates {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x y a m d : R) (i : Fin 3) :
    f (secantCoordinates x y a m d i) =
      secantCoordinates (f x) (f y) (f a) (f m) (f d) i := by
  fin_cases i <;> simp [secantCoordinates, map_ofNat]

private theorem secantCoordinates_of_denominator_ne_zero
    {L : Type*} [Field L] (x y a m d : L) (hd : d ≠ 0) (i : Fin 3) :
    secantCoordinates x y a m d i =
      d ^ 3 * (![ (m / d) ^ 2 - x - a,
        (m / d) * (x - ((m / d) ^ 2 - x - a)) - y, 1 ] : Fin 3 → L) i := by
  fin_cases i <;> simp [secantCoordinates] <;> field_simp <;> ring

private theorem secantCoordinates_of_denominator_zero
    {L : Type*} [Field L] (x y a m : L) (i : Fin 3) :
    secantCoordinates x y a m 0 i = -(m ^ 3) * (![0, 1, 0] : Fin 3 → L) i := by
  fin_cases i <;> simp [secantCoordinates, pow_succ, mul_comm]

/-- The second representation of the slope, valid when its denominator is
nonzero, follows by taking the difference of the two Weierstrass equations. -/
private theorem short_slope_relation {R : Type*} [CommRing R] {x y a b A B : R}
    (h : y ^ 2 = x ^ 3 + A * x + B) (ht : b ^ 2 = a ^ 3 + A * a + B) :
    (y - b) * (y + b) = (x - a) * (x ^ 2 + x * a + a ^ 2 + A) := by
  linear_combination h - ht

private theorem genericPointMorphism_apply (E : Data k) :
    genericPointMorphism (scheme E) (IsLocalRing.closedPoint (FunctionField E)) =
      genericPoint (scheme E) :=
  Scheme.fromSpecStalk_closedPoint

/-- Evaluation of sections on any open neighbourhood of a field-valued point. -/
private def evaluateAt {L : Type u} [Field L] {X : Scheme.{u}} {U : X.Opens}
    (g : Spec (.of L) ⟶ X) (h : g (IsLocalRing.closedPoint L) ∈ U) :
    Γ(X, U) ⟶ CommRingCat.of L :=
  g.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem g h).ge ≫
    (Scheme.ΓSpecIso (.of L)).hom

private theorem evaluateAt_congr {L : Type u} [Field L] {X : Scheme.{u}} {U : X.Opens}
    {g g' : Spec (.of L) ⟶ X} (e : g = g')
    (h : g (IsLocalRing.closedPoint L) ∈ U) (h' : g' (IsLocalRing.closedPoint L) ∈ U) :
    evaluateAt g h = evaluateAt g' h' := by
  subst g'
  rfl

private theorem evaluateAt_comp {L : Type u} [Field L] {X Y : Scheme.{u}}
    (g : Spec (.of L) ⟶ X) (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (h : g (IsLocalRing.closedPoint L) ∈ V) (hle : V ≤ f ⁻¹ᵁ U) :
    evaluateAt (g ≫ f) (show (g ≫ f) (IsLocalRing.closedPoint L) ∈ U from hle h) =
      f.appLE U V hle ≫ evaluateAt g h := by
  unfold evaluateAt
  rw [Scheme.Hom.appLE_comp_appLE_assoc]

private theorem evaluateAt_res {L : Type u} [Field L] {X : Scheme.{u}}
    (g : Spec (.of L) ⟶ X) {U V : X.Opens} (hle : V ≤ U)
    (h : g (IsLocalRing.closedPoint L) ∈ V) :
    X.presheaf.map (homOfLE hle).op ≫ evaluateAt g h = evaluateAt g (hle h) := by
  unfold evaluateAt
  rw [Scheme.Hom.map_appLE_assoc]

private theorem evaluateAt_generic (E : Data k) {U : (scheme E).Opens}
    (hη : genericPoint (scheme E) ∈ U) :
    evaluateAt (genericPointMorphism (scheme E))
      (by exact (genericPointMorphism_apply E).symm ▸ hη) =
      (scheme E).presheaf.germ U (genericPoint (scheme E)) hη := by
  let F := FunctionField E
  let g := (scheme E).fromSpecStalk (genericPoint (scheme E))
  have hp : (⊤ : (Spec F).Opens) ≤ g ⁻¹ᵁ U := by
    apply (Scheme.preimage_eq_top_of_closedPoint_mem g ?_).ge
    exact (genericPointMorphism_apply E).symm ▸ hη
  change g.app U ≫ (Spec F).presheaf.map (homOfLE hp).op ≫ (Scheme.ΓSpecIso F).hom = _
  rw [(scheme E).fromSpecStalk_app hη]
  simp only [Category.assoc]
  change _ ≫ (Scheme.ΓSpecIso F).inv ≫
    (Spec F).presheaf.map (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)).op ≫
      (Spec F).presheaf.map (homOfLE hp).op ≫ (Scheme.ΓSpecIso F).hom = _
  have hc : (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)).op ≫ (homOfLE hp).op = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [← Functor.map_comp_assoc, hc, CategoryTheory.Functor.map_id (Spec F).presheaf,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id]

private theorem chartPull_scaled_ratio {L : Type u} [Field L] [Algebra k L]
    (P : Point E L) (i j : Fin 3) (hi : imagePoint (specPoint P) ∈ chart E i) :
    chartPull (specPoint P) hi (chartRatio E i j) * coordinates P i = coordinates P j := by
  have h := ratio_relation E (pointChart P) i j (imagePoint (specPoint P))
    (specPoint_chart P) hi
  have he := congrArg (Scheme.stalkClosedPointTo (specPoint P)) h
  rw [map_mul] at he
  have hval (l : Fin 3) (hl : imagePoint (specPoint P) ∈ chart E l) (v : Fin 3) :
      Scheme.stalkClosedPointTo (specPoint P)
        ((scheme E).presheaf.germ _ _ hl (chartRatio E l v)) =
        chartPull (specPoint P) hl (chartRatio E l v) := by
    rw [chartPull_eq, ConcreteCategory.comp_apply]
  rw [hval, hval, hval, specPoint_ratio, specPoint_ratio] at he
  exact he

private theorem eq_of_scaled_coordinates {L : Type u} [Field L] [Algebra k L]
    (P Q : Point E L)
    (h : ∀ j, coordinates P j = coordinates P (pointChart Q) * coordinates Q j) :
    P = Q := by
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hQ =>
      have hh := h 1
      simp [Specs.JointGeometry.ShortWeierstrass.coordinates, pointChart, Specs.JointGeometry.ShortWeierstrass.chartIndex] at hh
  | some x y hP =>
    cases Q with
    | zero =>
      have hh := h 2
      simp [Specs.JointGeometry.ShortWeierstrass.coordinates, pointChart, Specs.JointGeometry.ShortWeierstrass.chartIndex] at hh
    | some x' y' hQ =>
      have hx := h 0
      have hy := h 1
      simp [Specs.JointGeometry.ShortWeierstrass.coordinates, pointChart, Specs.JointGeometry.ShortWeierstrass.chartIndex] at hx hy
      subst x'
      subst y'
      rfl

private theorem specialize_coordinates [IsAlgClosed k] (T P Q : Point E k)
    (hf : specPoint P ≫ translation T = specPoint Q)
    (V : (scheme E).Opens) (hv : (specPoint P) (IsLocalRing.closedPoint k) ∈ V)
    (hle : V ≤ (translation T) ⁻¹ᵁ chart E (pointChart Q))
    (r : Fin 3 → Γ(scheme E, V))
    (hη : genericPoint (scheme E) ∈ V)
    (factor : FunctionField E)
    (hlift : ∀ j, (scheme E).presheaf.germ V _ hη (r j) =
      factor * coordinates (genericPointOnCubic E + constantGenericPoint T) j)
    (μ : k) (hμ : μ ≠ 0)
    (hspec : ∀ j, evaluateAt (specPoint P) hv (r j) = μ * coordinates (P + T) j) :
    P + T = Q := by
  let i := pointChart Q
  let f := translation T
  let η := genericPointMorphism (scheme E)
  let Qη := genericPointOnCubic E + constantGenericPoint T
  have hV : η (IsLocalRing.closedPoint (FunctionField E)) ∈ V := by
    change genericPointMorphism (scheme E) (IsLocalRing.closedPoint (FunctionField E)) ∈ _
    rwa [genericPointMorphism_apply E]
  let pull := f.appLE (chart E i) V hle
  have hηQ : imagePoint (specPoint Qη) ∈ chart E i := by
    rw [← translation_generic T]
    exact hle hV
  have hg (j : Fin 3) : evaluateAt η hV (pull (chartRatio E i j)) =
      chartPull (specPoint Qη) hηQ (chartRatio E i j) := by
    change (pull ≫ evaluateAt η hV) (chartRatio E i j) = evaluateAt (specPoint Qη) hηQ _
    rw [← evaluateAt_comp η f hV hle]
    have e : η ≫ f = specPoint Qη := translation_generic T
    exact ConcreteCategory.congr_hom (evaluateAt_congr e _ hηQ) _
  have hs (j : Fin 3) : evaluateAt (specPoint P) hv (pull (chartRatio E i j)) =
      coordinates Q j := by
    rw [← ConcreteCategory.comp_apply, ← evaluateAt_comp (specPoint P) f hv hle]
    generalize_proofs h
    revert h
    rw [hf]
    intro _ _
    exact specPoint_ratio Q j
  apply eq_of_scaled_coordinates (P + T) Q
  intro j
  have hR : r j = r i * pull (chartRatio E i j) := by
    apply germ_injective_of_isIntegral _ _ hη
    rw [map_mul, hlift, hlift]
    have hgg := hg j
    rw [evaluateAt_generic E hη] at hgg
    rw [hgg, mul_assoc, mul_comm (coordinates Qη i), chartPull_scaled_ratio]
  have h := congrArg (evaluateAt (specPoint P) hv) hR
  rw [map_mul, hs, hspec, hspec, mul_assoc] at h
  exact mul_left_cancel₀ hμ h

private theorem genericPointOnCubic_affine (E : Data k) :
    ∃ (x y : FunctionField E)
      (h : (Specs.JointGeometry.ShortWeierstrass.Cubic.AffineOver E (FunctionField E)).Nonsingular x y),
      genericPointOnCubic E = .some x y h ∧
      (∀ a : k, x ≠ algebraMap k (FunctionField E) a) := by
  obtain ⟨hO, hη, _, hpole, _⟩ := Cubic.xPole E
  let η := genericPointMorphism (scheme E)
  have hη' : imagePoint η ∈ chart E 2 := by
    change genericPointMorphism (scheme E) (IsLocalRing.closedPoint (FunctionField E)) ∈ _
    rwa [genericPointMorphism_apply E]
  let P := genericPointOnCubic E
  have e : specPoint P = η := specPoint_genericPointOnCubic E
  have hp : imagePoint (specPoint P) ∈ chart E 2 := e.symm ▸ hη'
  cases hP : P with
  | zero =>
    rw [hP] at hp
    have hn := (chartPull_mem (specPoint (0 : Point E (FunctionField E)))
      (specPoint_chart (0 : Point E (FunctionField E))) 2).mp hp
    rw [specPoint_ratio] at hn
    exact (hn rfl).elim
  | some x y h =>
    refine ⟨x, y, h, hP, ?_⟩
    have hPull (j : Fin 3) : chartPull η hη' (chartRatio E 2 j) =
        coordinates (.some x y h : Point E (FunctionField E)) j := by
      have he : specPoint (.some x y h : Point E (FunctionField E)) = η := hP ▸ e
      rw [← chartPull_congr he (specPoint_chart (.some x y h)) hη']
      exact specPoint_ratio (.some x y h : Point E (FunctionField E)) j
    have hx : (scheme E).presheaf.germ _ _ hη (chartRatio E 2 0) = x := by
      rw [← evaluateAt_generic E hη]
      exact hPull 0
    intro a ha
    apply hpole
    let c := ((Scheme.ΓSpecIso (.of k)).inv ≫ (structureMap E).appTop) a
    refine ⟨(scheme E).presheaf.germ ⊤ _ trivial c, ?_⟩
    letI : Nonempty (⊤ : (scheme E).Opens) := ⟨⟨originValue E, trivial⟩⟩
    exact (Scheme.algebraMap_germ_eq_germToFunctionField (scheme E)
      (U := ⊤) (x := originValue E) trivial c).trans
        (show algebraMap k (FunctionField E) a = _ from ha.symm.trans hx.symm)

private def scalarSection (E : Data k) (V : (scheme E).Opens) (a : k) : Γ(scheme E, V) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (structureMap E).appLE ⊤ V (by simp)) a

private theorem evaluateAt_scalarSection {L : Type u} [Field L] [Algebra k L]
    (g : Spec (.of L) ⟶ scheme E)
    (hg : g ≫ structureMap E = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    {V : (scheme E).Opens} (hv : g (IsLocalRing.closedPoint L) ∈ V) (a : k) :
    evaluateAt g hv (scalarSection E V a) = algebraMap k L a := by
  change (((Scheme.ΓSpecIso (.of k)).inv ≫ (structureMap E).appLE ⊤ V (by simp)) ≫
    evaluateAt g hv) a = _
  rw [Category.assoc, ← evaluateAt_comp g (structureMap E) hv (by simp)]
  have hb : evaluateAt (g ≫ structureMap E) (U := ⊤) trivial =
      evaluateAt (Spec.map (CommRingCat.ofHom (algebraMap k L))) (U := ⊤) trivial :=
    evaluateAt_congr hg _ _
  rw [hb]
  change ((Scheme.ΓSpecIso (.of k)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap k L))).appTop ≫
    (Scheme.ΓSpecIso (.of L)).hom) a = _
  rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

set_option maxHeartbeats 1800000 in
private theorem translation_affine [IsAlgClosed k] (x₀ y₀ a b : k)
    (hP : (Specs.JointGeometry.ShortWeierstrass.Cubic.AffineOver E k).Nonsingular x₀ y₀)
    (hT : (Specs.JointGeometry.ShortWeierstrass.Cubic.AffineOver E k).Nonsingular a b) :
    specPoint (.some x₀ y₀ hP : Point E k) ≫ translation (.some a b hT) =
      specPoint ((.some x₀ y₀ hP : Point E k) + .some a b hT) := by
  let P : Point E k := .some x₀ y₀ hP
  let T : Point E k := .some a b hT
  let f := translation T
  let g := specPoint P
  have hgf : (g ≫ f) ≫ structureMap E = Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
    rw [Category.assoc, translation_over_base]
    exact specPoint_over_base P
  obtain ⟨Q, hQ⟩ := (Cubic.fieldPoints E k).2 (g ≫ f) |>.mp hgf
  change specPoint Q = g ≫ f at hQ
  change g ≫ f = specPoint (P + T)
  rw [← hQ]
  congr 1
  symm
  let i := pointChart Q
  let V := chart E 2 ⊓ f ⁻¹ᵁ chart E i
  have hv : g (IsLocalRing.closedPoint k) ∈ V := by
    refine ⟨specPoint_chart P, ?_⟩
    change (g ≫ f) (IsLocalRing.closedPoint k) ∈ chart E i
    rw [← hQ]
    exact specPoint_chart Q
  have hη := (genericPoint_spec (scheme E)).mem_open_set_iff V.isOpen |>.mpr
    ⟨_, Set.mem_univ _, hv⟩
  let η := genericPointMorphism (scheme E)
  have hηv : η (IsLocalRing.closedPoint (FunctionField E)) ∈ V := by
    change genericPointMorphism (scheme E) (IsLocalRing.closedPoint (FunctionField E)) ∈ _
    rwa [genericPointMorphism_apply E]
  let R := Γ(scheme E, V)
  let ι : R →+* FunctionField E := (evaluateAt η hηv).hom
  let π : R →+* k := (evaluateAt g hv).hom
  let res := (scheme E).presheaf.map (homOfLE (inf_le_left : V ≤ chart E 2)).op
  let X : R := res (chartRatio E 2 0)
  let Y : R := res (chartRatio E 2 1)
  let A : R := scalarSection E V a
  let B : R := scalarSection E V b
  let C : R := scalarSection E V E.A
  obtain ⟨x, y, hxy, hgen, hne⟩ := genericPointOnCubic_affine E
  have hgen' : specPoint (.some x y hxy : Point E (FunctionField E)) = η :=
    hgen ▸ specPoint_genericPointOnCubic E
  have hι (j : Fin 3) : ι (res (chartRatio E 2 j)) =
      coordinates (.some x y hxy : Point E (FunctionField E)) j := by
    change (res ≫ evaluateAt η hηv) (chartRatio E 2 j) = _
    rw [evaluateAt_res η (inf_le_left : V ≤ chart E 2) hηv]
    change chartPull η ((inf_le_left : V ≤ chart E 2) hηv) _ = _
    rw [← chartPull_congr hgen' (specPoint_chart (.some x y hxy)) ((inf_le_left : V ≤ chart E 2) hηv)]
    exact specPoint_ratio (.some x y hxy : Point E (FunctionField E)) j
  have hπ (j : Fin 3) : π (res (chartRatio E 2 j)) = coordinates P j := by
    change (res ≫ evaluateAt g hv) (chartRatio E 2 j) = _
    rw [evaluateAt_res g inf_le_left hv]
    exact specPoint_ratio P j
  have ix : ι X = x := hι 0
  have iy : ι Y = y := hι 1
  have px : π X = x₀ := hπ 0
  have py : π Y = y₀ := hπ 1
  have ic (c : k) : ι (scalarSection E V c) = algebraMap k (FunctionField E) c :=
    evaluateAt_scalarSection η (genericRestriction (scheme E) (structureMap E)) hηv c
  have pc (c : k) : π (scalarSection E V c) = c :=
    evaluateAt_scalarSection g (specPoint_over_base P) hv c
  let D := X - A
  let N := Y - B
  let S := Y + B
  let M := X ^ 2 + X * A + A ^ 2 + C
  let af := algebraMap k (FunctionField E) a
  let bf := algebraMap k (FunctionField E) b
  let cf := algebraMap k (FunctionField E) E.A
  have hTf : (Specs.JointGeometry.ShortWeierstrass.Cubic.AffineOver E (FunctionField E)).Nonsingular
      af bf :=
    ((weierstrass E.A E.B).toAffine.baseChange_nonsingular
      (Algebra.ofId k (FunctionField E)).injective ..).mpr hT
  have hTf' : constantGenericPoint T = .some af bf hTf := rfl
  have hD : ι D = x - af := by rw [show D = X - A from rfl, map_sub, ix, ic]
  have hN : ι N = y - bf := by rw [show N = Y - B from rfl, map_sub, iy, ic]
  have hS : ι S = y + bf := by rw [show S = Y + B from rfl, map_add, iy, ic]
  have hM : ι M = x ^ 2 + x * af + af ^ 2 + cf := by
    simp only [M, map_add, map_mul, map_pow, ix, A, C, ic, af, cf]
  have hDt : ι D ≠ 0 := hD ▸ sub_ne_zero.mpr (hne a)
  have hd₀ : π D = x₀ - a := by rw [show D = X - A from rfl, map_sub, px, pc]
  have hn₀ : π N = y₀ - b := by rw [show N = Y - B from rfl, map_sub, py, pc]
  have hs₀ : π S = y₀ + b := by rw [show S = Y + B from rfl, map_add, py, pc]
  have hm₀ : π M = x₀ ^ 2 + x₀ * a + a ^ 2 + E.A := by
    simp only [M, map_add, map_mul, map_pow, px, A, C, pc]
  have hrel : ι N * ι S = ι D * ι M := by
    rw [hN, hS, hD, hM]
    exact short_slope_relation ((equation_short E (FunctionField E) x y).mp hxy.1)
      ((equation_short E (FunctionField E) af bf).mp hTf.1)
  let slope := ι N / ι D
  have hξ : coordinates (genericPointOnCubic E + constantGenericPoint T) =
      ![slope ^ 2 - x - af, slope * (x - (slope ^ 2 - x - af)) - y, 1] := by
    rw [hgen, hTf']
    have he := (Cubic.chordTangent E (FunctionField E)).2.2.2
      x y af bf hxy hTf |>.2.1 (hne a)
    simpa only [slope, hN, hD, ← neg_sub bf y, ← neg_sub af x, neg_div_neg_eq] using he
  have apply_formula (m d : R) (hd : ι d ≠ 0) (hmd : ι m / ι d = slope)
      (μ : k) (hμ : μ ≠ 0)
      (hr : ∀ j, secantCoordinates x₀ y₀ a (π m) (π d) j = μ * coordinates (P + T) j) :
      P + T = Q := by
    apply specialize_coordinates T P Q hQ.symm V hv inf_le_right
      (secantCoordinates X Y A m d) hη ((ι d) ^ 3) ?_ μ hμ ?_
    · intro j
      rw [← evaluateAt_generic E hη]
      change ι _ = _
      rw [map_secantCoordinates, ix, iy, show ι A = af from ic a,
        secantCoordinates_of_denominator_ne_zero _ _ _ _ _ hd, hmd, hξ]
    · intro j
      change π _ = _
      rw [map_secantCoordinates, px, py, show π A = a from pc a]
      exact hr j
  obtain ⟨hvrt, hsect, htan⟩ := (Cubic.chordTangent E k).2.2.2 x₀ y₀ a b hP hT
  by_cases hxa : x₀ = a
  · by_cases hys : y₀ = -b
    · have hzero : P + T = 0 := hvrt hxa hys
      by_cases hyn : y₀ = b
      · have hM₀ : π M ≠ 0 := by
          have hn := ((Specs.JointGeometry.ShortWeierstrass.Cubic.AffineOver E k).nonsingular_iff'
            x₀ y₀ |>.mp hP).2
          change (0 * y₀ - (3 * x₀ ^ 2 + 2 * 0 * x₀ + E.A) ≠ 0 ∨
            2 * y₀ + 0 * x₀ + 0 ≠ 0) at hn
          simp only [zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero] at hn
          rw [hm₀, ← hxa]
          have hyzero : 2 * y₀ = 0 := by linear_combination hys + hyn
          have hcoef : x₀ ^ 2 + x₀ * x₀ + x₀ ^ 2 + E.A = 3 * x₀ ^ 2 + E.A := by ring
          rw [hcoef]
          exact hn.resolve_right (not_not_intro hyzero)
        have hM' : ι M ≠ 0 := fun hz => hM₀ (by
          have e : M = 0 := germ_injective_of_isIntegral _ _ hη (by
            rw [← evaluateAt_generic E hη]
            change ι M = ι 0
            rw [hz, map_zero])
          rw [e, map_zero])
        have hS' : ι S ≠ 0 := fun hz => by
          rw [hz, mul_zero] at hrel
          exact mul_ne_zero hDt hM' hrel.symm
        apply apply_formula M S hS' ((div_eq_div_iff hS' hDt).mpr
          ((mul_comm (ι M) (ι D)).trans hrel.symm))
          (-((π M) ^ 3)) (neg_ne_zero.mpr (pow_ne_zero _ hM₀))
        intro j
        rw [show π S = 0 by rw [hs₀, hys, neg_add_cancel], hzero]
        exact secantCoordinates_of_denominator_zero _ _ _ _ _
      · have hN₀ : π N ≠ 0 := hn₀ ▸ sub_ne_zero.mpr hyn
        apply apply_formula N D hDt rfl (-((π N) ^ 3))
          (neg_ne_zero.mpr (pow_ne_zero _ hN₀))
        intro j
        rw [show π D = 0 by rw [hd₀, hxa, sub_self], hzero]
        exact secantCoordinates_of_denominator_zero _ _ _ _ _
    · obtain ⟨hyb, hyne, hcoord⟩ := htan hxa hys
      have hS₀ : π S ≠ 0 := by
        simpa only [hs₀, ← hyb, ← two_mul] using hyne
      have hS' : ι S ≠ 0 := fun hz => hS₀ (by
        have e : S = 0 := germ_injective_of_isIntegral _ _ hη (by
          rw [← evaluateAt_generic E hη]
          change ι S = ι 0
          rw [hz, map_zero])
        rw [e, map_zero])
      have hq : π M / π S = (3 * x₀ ^ 2 + algebraMap k k E.A) / (2 * y₀) := by
        rw [hm₀, hs₀, ← hxa, ← hyb, ← two_mul]
        congr 2
        ring
      apply apply_formula M S hS' ((div_eq_div_iff hS' hDt).mpr
          ((mul_comm (ι M) (ι D)).trans hrel.symm))
        ((π S) ^ 3) (pow_ne_zero _ hS₀)
      intro j
      rw [secantCoordinates_of_denominator_ne_zero _ _ _ _ _ hS₀, hq]
      exact congrArg (fun z : Fin 3 → k => (π S) ^ 3 * z j) hcoord.symm
  · have hD₀ : π D ≠ 0 := hd₀ ▸ sub_ne_zero.mpr hxa
    have hdv : π N / π D = (b - y₀) / (a - x₀) := by
      rw [hn₀, hd₀, ← neg_sub b y₀, ← neg_sub a x₀, neg_div_neg_eq]
    apply apply_formula N D hDt rfl ((π D) ^ 3) (pow_ne_zero _ hD₀)
    intro j
    rw [secantCoordinates_of_denominator_ne_zero _ _ _ _ _ hD₀, hdv]
    exact congrArg (fun z : Fin 3 → k => (π D) ^ 3 * z j) (hsect hxa).symm

private theorem translation_realizes [IsAlgClosed k] (T P : Point E k) :
    specPoint P ≫ translation T = specPoint (P + T) := by
  by_cases hT : T = 0
  · subst T
    rw [translation_zero, Category.comp_id, add_zero]
  cases P with
  | some x y hP =>
    cases T with
    | zero => exact (hT rfl).elim
    | some a b ht => exact translation_affine x y a b hP ht
  | zero =>
    have h := (show specPoint T ≫ translation (-T) = specPoint (T + -T) from by
      cases T with
      | zero => exact (hT rfl).elim
      | some a b ht =>
        rw [WeierstrassCurve.Affine.Point.neg_some]
        apply translation_affine)
    rw [add_neg_cancel] at h
    change specPoint (0 : Point E k) ≫ translation T = specPoint (0 + T)
    rw [← h, Category.assoc, translation_comp, neg_add_cancel, translation_zero,
      Category.comp_id, zero_add]

theorem regularTranslation : RegularTranslation.{u} := by
  intro k _ _ _ E T
  exact ⟨translationIso T, translation_over_base T,
    fun P => translation_realizes T P, fun P => translation_realizes (-T) P⟩

end JointGeometry.ShortWeierstrass.Translation
