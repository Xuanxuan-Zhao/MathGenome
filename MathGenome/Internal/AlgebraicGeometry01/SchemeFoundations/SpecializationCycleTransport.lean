import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SpecializationCycleTransport
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.SpecializationCycleTransport

open ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport)
open Specs.SchemeFoundations.SpecializationCycleTransport

open private intersectionCycle_apply_eq_torCoefficient dimension_of_nonempty_openImmersion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open private pointDim_closedImmersion eq_of_generic_specializes mem_genericPoints_of_specializes
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

noncomputable section

abbrev pushClosedCycle : pushClosedCycleType.{u} :=
  Specs.SchemeFoundations.SpecializationCycleTransport.pushClosedCycle

abbrev pushOpenCycle : pushOpenCycleType.{u} :=
  Specs.SchemeFoundations.SpecializationCycleTransport.pushOpenCycle

theorem pushClosedCycle_injective : pushClosedCycleInjectiveType.{u} := by
  intro X Y j _ d
  exact Finsupp.mapDomain_injective (closedCyclePoint j d).injective

theorem closedProduct_eq_intersection : closedProductEqIntersectionType.{u} := by
  intro k _ _ P U V _ _ p _ _ _ n hn r s i _ j _ hi hj hij
  let F := closedModule i
  let G := closedModule j
  have hF : IsCoherent F := ChowCycleGroups.closedModuleCoherent i
  have hG : IsCoherent G := ChowCycleGroups.closedModuleCoherent j
  have hsF : moduleSupport F = Set.range i := ChowCycleGroups.closedModuleSupport i
  have hsG : moduleSupport G = Set.range j := ChowCycleGroups.closedModuleSupport j
  have hdF : topologicalKrullDim (moduleSupport F) ≤ dimBound r := hsF ▸ hi
  have hdG : topologicalKrullDim (moduleSupport G) ≤ dimBound s := hsG ▸ hj
  have hdFG : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤
      dimBound (r + s - n) := by rwa [hsF, hsG]
  choose T hT using fun q ↦ ProperIntersectionTorCycle.coherentTor F G q hF hG
  change cycleProduct n (moduleCycle r F) (moduleCycle s G) = _
  rw [(ProperIntersectionTorCycle.coherentProduct p n hn F G r s hF hG hdF hdG hdFG
    T (fun q ↦ (hT q).1)).2]
  ext x
  exact (ProperIntersectionTorCycle.torSheafCycleSum_apply p n hn _ F G hF hdFG
    T (fun q ↦ (hT q).1) x).trans
    (intersectionCycle_apply_eq_torCoefficient p _ i j hij x).symm

theorem cycleSupport_closedCycle_subset : cycleSupportClosedCycleSubsetType.{u} := by
  classical
  intro Z X _ d i _ x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
  have hη : y.1 ∈ genericPointsIn (Set.range i) := by
    have hne := Finsupp.mem_support_iff.mp hy
    change (if y.1 ∈ genericPointsIn (closure (moduleSupport (closedModule i))) then
      _ else 0) ≠ 0 at hne
    rw [ChowCycleGroups.closedModuleSupport i, i.isClosedEmbedding.isClosed_range.closure_eq]
      at hne
    by_contra! h
    exact hne (ite_eq_right h)
  obtain ⟨z, _, hz⟩ := hη
  exact (i.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
    (Set.singleton_subset_iff.mpr (hz ▸ z.property))) hxy

private theorem genericPoints_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T0Space A] [T0Space B] [QuasiSober A] [QuasiSober B] (e : A ≃ₜ B) (x : A) :
    e x ∈ genericPoints B ↔ x ∈ genericPoints A := by
  constructor
  · intro hx
    exact mem_genericPoints_of_specializes fun y hy ↦
      e.injective (eq_of_generic_specializes hx (hy.map e.continuous))
  · intro hx
    refine mem_genericPoints_of_specializes fun y hy ↦ e.symm.injective ?_
    have hy' : e.symm y ⤳ x := by
      simpa only [e.symm_apply_apply] using hy.map e.symm.continuous
    have he : e.symm y = x := eq_of_generic_specializes hx hy'
    exact he.trans (e.symm_apply_apply x).symm

private theorem genericPointsIn_range_iff {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (z : Z) : i z ∈ genericPointsIn (Set.range i) ↔ z ∈ genericPoints Z := by
  let e : Z ≃ₜ Set.range i := i.isClosedEmbedding.isEmbedding.toHomeomorph
  have : QuasiSober (Set.range i) :=
    (IsClosedEmbedding.subtypeVal i.isClosedEmbedding.isClosed_range).quasiSober
  rw [← genericPoints_homeomorph e z]
  change (i z ∈ Subtype.val '' genericPoints (Set.range i)) ↔ _
  constructor
  · rintro ⟨w, hw, he⟩
    exact (show w = e z from Subtype.ext he) ▸ hw
  · intro h
    exact ⟨e z, h, rfl⟩

private theorem closedModule_length {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (z : Z) : Module.length (X.presheaf.stalk (i z)) (ModuleStalk (closedModule i) (i z)) =
      Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z) := by
  let R := X.presheaf.stalk (i z)
  let S := Z.presheaf.stalk z
  let : Algebra R S := (i.stalkMap z).hom.toAlgebra
  let : Module R S := Module.compHom S (i.stalkMap z).hom
  have : IsScalarTower R S S := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨e⟩ := ProperIntersectionTorCycle.closedModuleStalkEquiv i z
  exact e.length_eq.trans (Module.length_eq_of_surjective (i.stalkMap_surjective z))

open scoped Classical in
private theorem closedCycle_apply_at {Z X : Scheme.{u}} [IsNoetherian X] (d : ℤ)
    (i : Z ⟶ X) [IsClosedImmersion i] (x : CyclePoint X d) (z : Z) (hx : i z = x.1) :
    closedCycle d i x = if z ∈ genericPoints Z then
      ((Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z)).toNat : ℤ) else 0 := by
  classical
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport (closedModule i))) then
    ((Module.length (X.presheaf.stalk x.1) (ModuleStalk (closedModule i) x.1)).toNat : ℤ)
    else 0) = _
  rw [← hx, ChowCycleGroups.closedModuleSupport i, i.isClosedEmbedding.isClosed_range.closure_eq,
    genericPointsIn_range_iff, closedModule_length]

private theorem closedCycle_apply_of_not_mem {Z X : Scheme.{u}} [IsNoetherian X] (d : ℤ)
    (i : Z ⟶ X) [IsClosedImmersion i] (x : CyclePoint X d) (hx : x.1 ∉ Set.range i) :
    closedCycle d i x = 0 := by
  apply Finsupp.notMem_support_iff.mp
  intro hs
  apply hx
  exact cycleSupport_closedCycle_subset d i (Set.mem_iUnion₂.mpr
    ⟨x, hs, subset_closure (Set.mem_singleton _)⟩)

theorem closedCycle_comp : closedCycleCompType.{u} := by
  classical
  intro Z X Y _ _ d i _ j _ _
  ext y
  change Finsupp.mapDomain (closedCyclePoint j d) (closedCycle d i) y = _
  by_cases hy : y.1 ∈ Set.range (i ≫ j)
  · obtain ⟨z, hz⟩ := hy
    have hd : HasDimension (pointDim (i z)) d := by
      have hdim : pointDim (j (i z)) = pointDim (i z) := pointDim_closedImmersion j (i z)
      rw [← hdim]
      exact hz.symm ▸ y.2
    let x : CyclePoint X d := ⟨i z, hd⟩
    have hxy : closedCyclePoint j d x = y := Subtype.ext hz
    rw [← hxy, Finsupp.mapDomain_apply_of_injective (closedCyclePoint j d).injective]
    exact (closedCycle_apply_at d i x z rfl).trans
      (closedCycle_apply_at d (i ≫ j) (closedCyclePoint j d x) z rfl).symm
  · rw [closedCycle_apply_of_not_mem d (i ≫ j) y hy]
    apply Finsupp.mapDomain_of_notMem_image_support
    rintro ⟨x, hx, hxy⟩
    have hxi : x.1 ∈ Set.range i := cycleSupport_closedCycle_subset d i
      (Set.mem_iUnion₂.mpr ⟨x, hx, subset_closure (Set.mem_singleton _)⟩)
    obtain ⟨z, hz⟩ := hxi
    exact hy ⟨z, (congrArg j hz).trans (congrArg Subtype.val hxy)⟩

private theorem stalk_length_iso {Z Z' : Scheme.{u}} (e : Z ≅ Z') (z : Z) :
    Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z) =
      Module.length (Z'.presheaf.stalk (e.hom z)) (Z'.presheaf.stalk (e.hom z)) := by
  let R := Z.presheaf.stalk z
  let S := Z'.presheaf.stalk (e.hom z)
  let : Algebra S R := (e.hom.stalkMap z).hom.toAlgebra
  have h : Function.Bijective (algebraMap S R) :=
    ConcreteCategory.bijective_of_isIso (e.hom.stalkMap z)
  let f : S ≃ₗ[S] R := LinearEquiv.ofBijective (Algebra.linearMap S R) h
  exact (Module.length_eq_of_surjective h.2).symm.trans f.length_eq.symm

theorem closedCycle_iso : closedCycleIsoType.{u} := by
  classical
  intro Z Z' X _ d i _ i' _ e he
  have hpoint (z : Z) : i' (e.hom z) = i z :=
    congrArg (fun f : Z ⟶ X ↦ f z) he
  have hrange : Set.range i = Set.range i' := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨e.hom z, hpoint z⟩
    · rintro ⟨z', rfl⟩
      obtain ⟨z, rfl⟩ := e.hom.homeomorph.surjective z'
      exact ⟨z, (hpoint z).symm⟩
  ext x
  by_cases hx : x.1 ∈ Set.range i
  · obtain ⟨z, hz⟩ := hx
    have hgeneric : e.hom z ∈ genericPoints Z' ↔ z ∈ genericPoints Z :=
      genericPoints_homeomorph e.hom.homeomorph z
    rw [closedCycle_apply_at d i x z hz,
      closedCycle_apply_at d i' x (e.hom z) ((hpoint z).trans hz),
      hgeneric, stalk_length_iso e z]
  · rw [closedCycle_apply_of_not_mem d i x hx, closedCycle_apply_of_not_mem d i' x (hrange ▸ hx)]

private theorem reducedClosure_genericPoint {X : Scheme.{u}} (x : X)
    [IsIntegral (reducedClosure x)] :
    reducedClosureι x (genericPoint (reducedClosure x)) = x := by
  apply IsGenericPoint.eq (S := closure ({x} : Set X)) _ (by rfl)
  change closure ({reducedClosureι x (genericPoint (reducedClosure x))} : Set X) = _
  rw [← Set.image_singleton, (reducedClosureι x).isClosedEmbedding.closure_image_eq,
    genericPoint_closure, Set.image_univ, Scheme.IdealSheafData.range_subschemeι]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal _

theorem reducedClosureBaseChange : reducedClosureBaseChangeType.{u} := by
  intro X Y j _ x
  let i := reducedClosureι (j x)
  let a := pullback.fst j i
  let b := pullback.snd j i
  have : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (pullback.fst j i))
  have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (pullback.snd j i))
  have : IsIntegral (reducedClosure (j x)) := ChowCycleGroups.reducedClosureIntegral (j x)
  have hx : x ∈ Set.range a := by
    change x ∈ Set.range (pullback.fst j i)
    rw [Scheme.Pullback.range_fst]
    exact ⟨genericPoint _, reducedClosure_genericPoint (j x)⟩
  obtain ⟨z, _⟩ := hx
  have : Nonempty ↥(pullback j i) := ⟨z⟩
  have : IsIntegral (pullback j i) := isIntegral_of_isOpenImmersion b
  have hgen : a (genericPoint ↥(pullback j i)) = x := by
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, show a ≫ j = b ≫ i from pullback.condition,
      Scheme.Hom.comp_apply, genericPoint_eq_of_isOpenImmersion b]
    exact reducedClosure_genericPoint (j x)
  have hk : a.ker = (reducedClosureι x).ker := by
    rw [ChowCycleGroups.closedIntegralKernel a, hgen]
    exact (Scheme.IdealSheafData.ker_subschemeι _).symm
  let f := IsClosedImmersion.lift a (reducedClosureι x) hk.le
  have : IsIso f := IsClosedImmersion.isIso_lift _ _ hk
  have hf : f ≫ a = reducedClosureι x := IsClosedImmersion.lift_fac _ _ _
  refine ⟨asIso f, hf, ?_⟩
  change f ≫ b ≫ i = _
  rw [← pullback.condition, ← Category.assoc, hf]

theorem pointDim_openImmersion : pointDimOpenImmersionType.{u} := by
  intro k _ X Y p _ _ j _ x
  obtain ⟨e, _, _⟩ := reducedClosureBaseChange j x
  let i := reducedClosureι (j x)
  let b := pullback.snd j i
  let f := e.hom ≫ b
  have : IsIntegral (reducedClosure (j x)) := ChowCycleGroups.reducedClosureIntegral (j x)
  have : IsIntegral (reducedClosure x) := ChowCycleGroups.reducedClosureIntegral x
  have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (pullback.snd j i))
  have : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (e.hom ≫ b))
  rw [← ChowCycleGroups.reducedClosureDimension, ← ChowCycleGroups.reducedClosureDimension]
  exact (dimension_of_nonempty_openImmersion (i ≫ p) f).symm

theorem pushOpenCycle_single : pushOpenCycleSingleType.{u} := by
  classical
  intro k _ X Y p _ _ j _ d x m
  let y : CyclePoint Y d := ⟨j x.1, (pointDim_openImmersion p j x.1).symm ▸ x.2⟩
  refine ⟨y, rfl, ?_⟩
  ext z
  change (Finsupp.comapDomain Subtype.val
    (Finsupp.mapDomain (fun w : CyclePoint X d ↦ j w.1) (Finsupp.single x m))
    Subtype.val_injective.injOn) z = Finsupp.single y m z
  rw [Finsupp.comapDomain_apply, Finsupp.mapDomain_single]
  rw [Finsupp.single_apply, Finsupp.single_apply]
  exact if_congr (Subtype.val_inj (a := y) (b := z)) rfl rfl

end
end SchemeFoundations.SpecializationCycleTransport
