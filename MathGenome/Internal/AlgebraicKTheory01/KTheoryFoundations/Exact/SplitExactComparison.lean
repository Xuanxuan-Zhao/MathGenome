import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SplitExactComparison
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedIntervalContractibility
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedFiberEquivalence
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenB
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.LoopSpaceCW

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationGroupCompletion
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped Topology ZeroObject Simplicial unitInterval

universe u

namespace KTheoryFoundations.SplitExactComparison

open KTheoryFoundations.Specs
open Specs.SplitExactComparison
open TopologyModelSpec P202Specs.Topology

attribute [local instance] C03.categoryValue hasBinaryBiproducts_of_finite_biproducts
  preservesBinaryBiproducts_of_preservesBiproducts PreservesBinaryBiproducts.preserves

set_option backward.isDefEq.respectTransparency false

open private Bmap Bmap_comp Bmap_id weakComp weakCancel weakOfInverse
  addInitialWait continuous_addInitialWait addInitialWait_zero addInitialWait_one
  deformFiber deformationSegment cylinderPoint productInverse_pair
  cylinderPoint_natural cylinder_id cylinder_natural
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenB

open private realizationMap_const natTransSimplicialCylinder
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem weakOfHomotopic {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (hf : IsWeakEquivalence f) : IsWeakEquivalence g :=
  (Topology.whiteheadCompatibility _).mpr
    (P202.Topology.weakHomotopyEquivalence_of_homotopic h
      ((Topology.whiteheadCompatibility _).mp hf))

private theorem inverse_cancel_right {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} (hg : HasHomotopyInverse g)
    (hgf : HasHomotopyInverse (g.comp f)) : HasHomotopyInverse f := by
  obtain ⟨r, hrg, hgr⟩ := hg
  apply P202.Topology.homotopyInverse_of_homotopic
    (hrg.comp (ContinuousMap.Homotopic.refl f)).symm
  exact P202.Topology.homotopyInverse_comp (g.comp f) r hgf ⟨g, hgr, hrg⟩

private def fromKification (A : TopCat.{u}) [CompactlyGeneratedSpace A] :
    kification A ≃ₜ A where
  toEquiv := Equiv.refl A
  continuous_toFun := ReducedBarSpec.continuous_from_kification (A := A) (B := A) continuous_id
  continuous_invFun := ReducedBarSpec.continuous_into_kification (A := A) (B := A) continuous_id

open StabilizationGroupCompletionSpec ReducedBarSpec in
open ReducedBarRealizationComparisonSpec (classifyingModel classifyingModelMap) in
private theorem groupCompletion_of_condition
    (h : stabilizationGroupCompletion.{u})
    (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :
    GroupCompletion E := by
  obtain ⟨M, N, hM, hN, F, hε, hμ, hd, q, hq, hbar, hi⟩ := h E
  let := M
  let := N
  let := F.toMonoidal
  let : CompactlyGeneratedSpace (classifyingSpace.obj (Cat.of (Core E))) :=
    Topology.compactlyGeneratedRealization (nerve (Core E))
  let : CompactlyGeneratedSpace (BFractions E) :=
    Topology.compactlyGeneratedRealization (nerve (C07.Fractions E))
  let j := fromKification (classifyingSpace.obj (Cat.of (Core E)))
  let e := fromKification (BFractions E)
  let ce : C(classifyingModel (C07.Fractions E), BFractions E) := e
  let ci : C(BFractions E, classifyingModel (C07.Fractions E)) := e.symm
  refine ⟨M, N, hM, hN, F, hε, hμ, j, e, ce.comp q, fun _ => rfl, fun _ => rfl,
    hd, P202.Topology.homotopyInverse_comp _ _ hq (P202.Topology.homeomorph_hasHomotopyInverse e),
    ?_, ?_⟩
  · have hcomp : (monoidalClassifyingUnit (C07.Fractions E)).comp (ci.comp (ce.comp q)) =
        (monoidalClassifyingUnit (C07.Fractions E)).comp q := by
      apply ContinuousMap.ext
      intro x
      exact congrArg (monoidalClassifyingUnit (C07.Fractions E)) (e.symm_apply_apply (q x))
    rw [hcomp]
    exact hbar
  · have hc : ce.comp (classifyingModelMap (C07.inclusion (E := E))).hom =
        (classifyingSpace.map (C07.inclusion (E := E)).toCatHom).hom.comp j := by
      apply ContinuousMap.ext
      intro x
      rfl
    simpa only [ContinuousMap.comp_assoc, hc] using
      (ContinuousMap.Homotopic.refl ce).comp hi

section PointedContraction

open P202.Cellular

private theorem realization_contract_pointed (X : SSet.{u}) (a : X _⦋0⦌)
    (h : (ContinuousMap.id (realization.obj X)).Homotopic
      (ContinuousMap.const _ (vertex a))) :
    ∃ H : (ContinuousMap.id (realization.obj X)).Homotopy
      (ContinuousMap.const _ (vertex a)), ∀ t : I, H (t, vertex a) = vertex a := by
  let : CWStructure (realization.obj X) := Topology.realizationCWStructure X
  obtain ⟨S, hS⟩ := Topology.realizationVertexSubcomplex a
  let z : S := ⟨vertex a, by rw [hS]; rfl⟩
  let i : C(S, realization.obj X) := subspaceInclusion S.carrier
  have hi : HasHomotopyInverse i := by
    refine ⟨ContinuousMap.const _ z, ?_, ?_⟩
    · have hr : (ContinuousMap.const (realization.obj X) z).comp i = ContinuousMap.id S := by
        apply ContinuousMap.ext
        intro s
        apply Subtype.ext
        exact ((Set.ext_iff.mp hS s.val).mp s.property).symm
      rw [hr]
    · exact h.symm
  have hw : IsWeakHomotopyEquivalenceInclusion S.carrier :=
    (Topology.whiteheadCompatibility _).mp (weakOfInverse hi)
  obtain ⟨r, H, _, h₀, h₁, hfix⟩ := P202.Topology.whiteheadSubcomplexRetraction S hw
  refine ⟨⟨H.comp ⟨Prod.swap, continuous_swap⟩, h₀, ?_⟩, fun t => hfix z t⟩
  intro x
  exact (h₁ x).trans ((Set.ext_iff.mp hS (r x).val).mp (r x).property)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

set_option allowUnsafeReducibility true in
attribute [local reducible] HomotopyFiber fiberPath

private def fiberLoopInverse (p : BasedMap x y)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x)) :
    C(HomotopyFiber p.map y, Loops y) := by
  let j : C(X, X) := ContinuousMap.const X x
  let r := ContinuousMap.id X
  let D := deformFiber (p := p.map) (j := j) (r := r) (w := y) H
  let k : C(HomotopyFiber p.map y, HomotopyFiber p.map y) :=
    D.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  have first (z : HomotopyFiber p.map y) : (k z).val.1 = x := H.apply_one _
  refine ⟨fun z => ⟨(k z).val.2, (k z).property.1.trans
    ((congrArg p.map (first z)).trans p.point), (k z).property.2⟩, ?_⟩
  exact continuous_induced_rng.mpr (continuous_snd.comp (continuous_subtype_val.comp k.continuous))

private theorem fiberLoopInverse_value (p : BasedMap x y)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x))
    (z : HomotopyFiber p.map y) :
    ((fiberLoopInverse p H) z).toContinuousMap =
      ((deformationSegment (p := p.map) (j := ContinuousMap.const X x) (r := ContinuousMap.id X)
        H 1 z.val.1).trans (fiberPath z)).toContinuousMap := rfl

private theorem fiberLoopInverse_point (p : BasedMap x y)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x))
    (hH : ∀ t : I, H (t, x) = x) :
    fiberLoopInverse p H (fiberBasepoint p) = loopBasepoint y := by
  apply Path.ext
  ext t
  change ((fiberLoopInverse p H) (fiberBasepoint p)).toContinuousMap t = y
  rw [fiberLoopInverse_value]
  change ((deformationSegment (p := p.map) (j := ContinuousMap.const X x) (r := ContinuousMap.id X)
    H 1 x).trans (fiberPath (fiberBasepoint p))) t = y
  rw [Path.trans_apply]
  split_ifs
  · change p.map (H (_, x)) = y
    rw [hH, p.point]
  · rfl

private theorem fiberLoopInverse_right (p : BasedMap x y)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x)) :
    ((loopsToFiber p).map.comp (fiberLoopInverse p H)).Homotopic
      (ContinuousMap.id (HomotopyFiber p.map y)) := by
  let D := deformFiber (p := p.map) (j := ContinuousMap.const X x)
    (r := ContinuousMap.id X) (w := y) H
  let wait : C(HomotopyFiber p.map y, HomotopyFiber p.map y) :=
    ⟨fun z => addInitialWait 1 z,
      continuous_addInitialWait.comp (continuous_const.prodMk continuous_id)⟩
  let L : (ContinuousMap.id (HomotopyFiber p.map y)).Homotopy wait :=
    ⟨⟨_, continuous_addInitialWait⟩, addInitialWait_zero, fun _ => rfl⟩
  refine ⟨(L.trans ⟨D, ?_, ?_⟩).symm⟩
  · intro z
    apply Subtype.ext
    refine Prod.ext (H.apply_zero _) ?_
    change (D (0, z)).val.2 = (addInitialWait 1 z).val.2
    rw [addInitialWait_one]
    have hseg : deformationSegment (p := p.map) (j := ContinuousMap.const X x)
        (r := ContinuousMap.id X) H 0 z.val.1 =
        (Path.refl (p.map z.val.1)).cast (congrArg p.map (H.apply_zero _)) rfl := by
      apply Path.ext
      ext t
      change p.map (H (0 * _, z.val.1)) = p.map z.val.1
      rw [zero_mul, H.apply_zero]
      rfl
    change ((deformationSegment (p := p.map) (j := ContinuousMap.const X x)
        (r := ContinuousMap.id X) H 0 z.val.1).trans (fiberPath z)).toContinuousMap = _
    rw [hseg]
    rfl
  · intro z
    apply Subtype.ext
    exact Prod.ext (H.apply_one _) rfl

private theorem fiberLoopInverse_left (p : BasedMap x y)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x))
    (hH : ∀ t : I, H (t, x) = x) :
    ((fiberLoopInverse p H).comp (loopsToFiber p).map).Homotopic (ContinuousMap.id (Loops y)) := by
  let wait (z : I × Loops y) := addInitialWait z.1 ((loopsToFiber p).map z.2)
  have hcont : Continuous wait :=
    continuous_addInitialWait.comp (continuous_fst.prodMk ((loopsToFiber p).map.continuous.comp
      continuous_snd))
  let L : C(I × Loops y, Loops y) :=
    ⟨fun z => ⟨(wait z).val.2, (wait z).property.1.trans p.point, (wait z).property.2⟩,
      continuous_induced_rng.mpr (continuous_snd.comp (continuous_subtype_val.comp hcont))⟩
  refine ⟨(show (ContinuousMap.id (Loops y)).Homotopy _ from ⟨L, ?_, ?_⟩).symm⟩
  · intro z
    apply Path.ext
    change ⇑(addInitialWait 0 ((loopsToFiber p).map z)).val.2 = ⇑z
    rw [addInitialWait_zero]
    rfl
  · intro z
    apply Path.ext
    change ⇑(addInitialWait 1 ((loopsToFiber p).map z)).val.2 =
      ⇑(fiberLoopInverse p H ((loopsToFiber p).map z)).toContinuousMap
    rw [addInitialWait_one, fiberLoopInverse_value]
    ext t
    change ((Path.refl (p.map x)).trans (fiberPath ((loopsToFiber p).map z))) t =
      ((deformationSegment (p := p.map) (j := ContinuousMap.const X x) (r := ContinuousMap.id X)
        H 1 x).trans (fiberPath ((loopsToFiber p).map z))) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · change p.map x = p.map (H (_, x))
      rw [hH]
    · rfl

private theorem loopsToFiber_inverse (p : BasedMap x y)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x))
    (hH : ∀ t : I, H (t, x) = x) : HasHomotopyInverse (loopsToFiber p).map :=
  ⟨fiberLoopInverse p H, fiberLoopInverse_left p H hH, fiberLoopInverse_right p H⟩

end PointedContraction

section CommaComparison

open Functor Specs.IntervalProjection QuillenBSpec
open Opposite

variable {V W : Type u} [SmallCategory V] [SmallCategory W]

private theorem adjunctionClassifyingInverse {L : V ⥤ W} {R : W ⥤ V} (h : L ⊣ R) :
    HasHomotopyInverse (Bmap L) := by
  refine ⟨Bmap R, ?_, ?_⟩
  · rw [← Bmap_comp, ← Bmap_id]
    exact (Topology.classifyingNatTrans h.unit).symm
  · rw [← Bmap_comp, ← Bmap_id]
    exact Topology.classifyingNatTrans h.counit

private theorem commaPrecomposition_inverse (p : V ⥤ W)
    (R : ∀ C, StructuredArrow C p ⥤ p.Fiber C)
    (adj : ∀ C, strictFiberToComma p C ⊣ R C)
    (hc : ∀ {C D : W} (f : C ⟶ D),
      Nonempty ((StructuredArrow.map f ⋙ R C) ≅ (R D ⋙ fiberBaseChange p R f)))
    (hb : ∀ {C D : W} (f : C ⟶ D), HasHomotopyInverse (Bmap (fiberBaseChange p R f)))
    {C D : W} (f : C ⟶ D) : HasHomotopyInverse (Bmap (StructuredArrow.map (T := p) f)) := by
  have hR (C : W) : HasHomotopyInverse (Bmap (R C)) := by
    refine ⟨Bmap (strictFiberToComma p C), ?_, ?_⟩
    · rw [← Bmap_comp, ← Bmap_id]
      exact Topology.classifyingNatTrans (adj C).counit
    · rw [← Bmap_comp, ← Bmap_id]
      exact (Topology.classifyingNatTrans (adj C).unit).symm
  obtain ⟨e⟩ := hc f
  have hw : (Bmap (StructuredArrow.map f ⋙ R C)).Homotopic
      (Bmap (R D ⋙ fiberBaseChange p R f)) := Topology.classifyingNatTrans e.hom
  rw [Bmap_comp, Bmap_comp] at hw
  exact inverse_cancel_right (hR C) (P202.Topology.homotopyInverse_of_homotopic hw
    (P202.Topology.homotopyInverse_comp _ _ (hR D) (hb f)))

/-- At an object of the strict fiber the comma arrow is the transport by the
object equality. Consequently the entire restricted comma cylinder lies over
the constant simplex, even when those equalities are propositional. -/
private theorem strictCommaCylinder (p : V ⥤ W) (y : W) :
    (nerveMap (strictFiberToComma p y) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      commaCylinder p y =
      fst (nerve (p.Fiber y)) Δ[1] ≫ nerveMap ((Functor.const (p.Fiber y)).obj y) := by
  let J := strictFiberToComma p y
  let c := (Functor.const (p.Fiber y)).obj y
  let d := ((J ⋙ StructuredArrow.proj y p) ⋙ p)
  let α := commaTransformation p y
  have hd : c = d :=
    (Fiber.fiberInclusion_comp_eq_const (p := p) (S := y)).symm
  have he : Functor.whiskerLeft J α = (eqToHom hd : c ⟶ d) := by
    ext z
    rw [eqToHom_app]
    rfl
  have hw : Functor.whiskerRight α (𝟭 W) = α := by
    ext z
    rfl
  have hn := cylinder_natural α J (𝟭 W)
  have hN : nerveMap (𝟭 W) = 𝟙 (nerve W) := by
    change nerveFunctor.map (𝟙 (Cat.of W)) = _
    exact nerveFunctor.map_id _
  rw [hw, hN, Category.comp_id, he] at hn
  change _ = fst (nerve (p.Fiber y)) Δ[1] ≫ nerveMap c
  rw [show commaCylinder p y = natTransSimplicialCylinder α from rfl, hn]
  have hconst (D : p.Fiber y ⥤ W) (hD : c = D) :
      natTransSimplicialCylinder (eqToHom hD) =
        fst (nerve (p.Fiber y)) Δ[1] ≫ nerveMap c := by
    cases hD
    exact cylinder_id c
  exact hconst d hd

private theorem classifyingConstant_apply (x : classifyingSpace.obj (Cat.of V)) (y : W) :
    Bmap ((Functor.const V).obj y) x = classifyingVertex y := by
  have hconst : nerveMap ((Functor.const V).obj y) = SSet.const (nerveEquiv.symm y) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j f
    change 𝟙 y = 𝟙 y ≫ 𝟙 y ≫ 𝟙 y
    simp
  change realization.map (nerveMap ((Functor.const V).obj y)) x = vertex (nerveEquiv.symm y)
  rw [hconst]
  exact realizationMap_const _ _

private theorem strictFiber_constantComparison (p : V ⥤ W) (y : W)
    (h : ∀ {C D : W} (f : C ⟶ D), IsWeakEquivalence
      (Bmap (StructuredArrow.map (T := p) f)))
    (hJ : IsWeakEquivalence (Bmap (strictFiberToComma p y))) :
    ∃ c : C(classifyingSpace.obj (Cat.of (p.Fiber y)),
        HomotopyFiber (Bmap p) (classifyingVertex y)),
      IsWeakEquivalence c ∧
      ∀ z, (c z).val = (Bmap (Fiber.fiberInclusion (p := p) (S := y)) z,
        ContinuousMap.const _ (classifyingVertex y)) := by
  obtain ⟨c, hc, hfirst, htime⟩ := QuillenB.quillenB p h y
  let J := strictFiberToComma p y
  refine ⟨c.comp (Bmap J), ?_, ?_⟩
  · exact weakComp hJ hc
  · intro x
    refine Prod.ext ?_ ?_
    · change (c (Bmap J x)).val.1 = _
      rw [hfirst]
      change (Bmap (StructuredArrow.proj y p)).comp (Bmap J) x = _
      rw [← Bmap_comp]
      rfl
    · ext t
      let s := cylinderPoint (nerve (p.Fiber y)) (unitInterval.symm t, x)
      let z := cylinderPoint (nerve (StructuredArrow y p)) (unitInterval.symm t, Bmap J x)
      have hz : z = realization.map (nerveMap J ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) s :=
        cylinderPoint_natural (nerveMap J) _ _
      have hproj := productInverse_pair (S := nerve (StructuredArrow y p))
        (T := Δ[1]) (Bmap J x) (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up (unitInterval.symm t)))
      have h₁ : realization.map (fst (nerve (StructuredArrow y p)) Δ[1]) z = Bmap J x :=
        congrArg Prod.fst hproj
      have h₂ : (SSet.stdSimplex.toTopObjIsoI.hom
          (realization.map (snd (nerve (StructuredArrow y p)) Δ[1]) z)).down =
          unitInterval.symm t := by
        have hs : realization.map (snd (nerve (StructuredArrow y p)) Δ[1]) z =
            SSet.stdSimplex.toTopObjIsoI.inv (ULift.up (unitInterval.symm t)) :=
          congrArg Prod.snd hproj
        rw [hs]
        change (SSet.stdSimplex.toTopObjIsoI.hom
          (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up (unitInterval.symm t)))).down = _
        simp
      have hh := htime z
      rw [h₁, h₂, unitInterval.symm_symm] at hh
      change (c (Bmap J x)).val.2 t = _
      rw [hh, hz, ← TopCat.comp_app, ← Functor.map_comp, strictCommaCylinder,
        Functor.map_comp, TopCat.comp_app]
      exact classifyingConstant_apply (V := p.Fiber y) _ y

end CommaComparison

section FractionMap

open Specs.C07 Specs.C07.Slots

variable {E D : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
  (F : E ⥤ D) [F.Additive]

omit [HasFiniteBiproducts D] in
@[reassoc] private theorem mapBiprod_inv_natural {X Y X' Y' : E} (f : X ⟶ X') (g : Y ⟶ Y') :
    biprod.map (F.map f) (F.map g) ≫ (F.mapBiprod X' Y').inv =
      (F.mapBiprod X Y).inv ≫ F.map (biprod.map f g) := by
  apply biprod.hom_ext'
  · simp only [biprod.inl_map_assoc, Functor.mapBiprod_inv, biprod.inl_desc,
      biprod.inl_desc_assoc, ← F.map_comp, biprod.inl_map]
  · simp only [biprod.inr_map_assoc, Functor.mapBiprod_inv, biprod.inr_desc,
      biprod.inr_desc_assoc, ← F.map_comp, biprod.inr_map]

private theorem mapBiprod_assoc (U T P : E) :
    biprod.map (F.mapBiprod U T).hom (𝟙 (F.obj P)) ≫
      (biprod.associator (F.obj U) (F.obj T) (F.obj P)).hom ≫
      biprod.map (𝟙 (F.obj U)) (F.mapBiprod T P).inv ≫
      (F.mapBiprod U (T ⊞ P)).inv =
    (F.mapBiprod (U ⊞ T) P).inv ≫ F.map (biprod.associator U T P).hom := by
  apply biprod.hom_ext'
  · simp only [biprod.inl_map_assoc, Functor.mapBiprod_inv F (U ⊞ T) P, biprod.inl_desc_assoc]
    apply (cancel_epi (F.mapBiprod U T).inv).mp
    simp only [Iso.inv_hom_id_assoc]
    apply biprod.hom_ext'
    · simp only [Functor.mapBiprod_inv, assoc_as_desc, biprod.inl_desc, biprod.inl_desc_assoc,
        biprod.inl_map_assoc, Category.id_comp, ← F.map_comp]
    · simp only [Functor.mapBiprod_inv, Category.assoc, assoc_as_desc, biprod.inl_desc,
        biprod.inr_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inr_map_assoc,
        ← F.map_comp]
  · simp only [Functor.mapBiprod_inv, Category.assoc, assoc_as_desc, biprod.inr_desc,
      biprod.inr_desc_assoc, biprod.inr_map_assoc, Category.id_comp, ← F.map_comp]

private theorem mapBiprod_leftUnit (P : E) :
    biprod.map ((F.map_isZero (isZero_zero E)).iso (isZero_zero D)).hom (𝟙 (F.obj P)) ≫
      (leftUnit (F.obj P)).hom = (F.mapBiprod (0 : E) P).inv ≫ F.map (leftUnit P).hom := by
  simp only [leftUnit_hom, biprod.map_snd, Functor.mapBiprod_inv]
  apply biprod.hom_ext' <;> simp [← F.map_comp]

private theorem mapBiprod_composition {X Y Z T U : E}
    (a : T ⊞ X ⟶ Y) (b : U ⊞ Y ⟶ Z) :
    biprod.map (F.mapBiprod U T).hom (𝟙 (F.obj X)) ≫
        ((biprod.associator _ _ _).hom ≫
          biprod.map (𝟙 (F.obj U)) ((F.mapBiprod T X).inv ≫ F.map a) ≫
          (F.mapBiprod U Y).inv ≫ F.map b) =
      (F.mapBiprod (U ⊞ T) X).inv ≫ F.map ((biprod.associator U T X).hom ≫
        biprod.map (𝟙 U) a ≫ b) := by
  rw [show ∀ {U T P Q : D} (a : T ⟶ P) (b : P ⟶ Q),
      biprod.map (𝟙 U) (a ≫ b) = biprod.map (𝟙 U) a ≫ biprod.map (𝟙 U) b by
    intros; rw [map_comp_map, Category.id_comp]]
  simp only [Category.assoc, Functor.map_comp]
  rw [← F.map_id U, mapBiprod_inv_natural_assoc]
  erw [F.map_id U]
  simpa only [Category.assoc] using congrArg
    (fun f' => f' ≫ F.map (biprod.map (𝟙 U) a) ≫ F.map b) (mapBiprod_assoc F U T X)

private abbrev mappedSlots (X : Fractions E) : Fractions D := ⟨fun i => F.obj (X.obj i)⟩

private abbrev mappedRep {X Y : Fractions E} (f : Slots.Rep X Y) :
    Slots.Rep (mappedSlots F X) (mappedSlots F Y) :=
  ⟨F.obj f.summand, fun i => (F.mapBiprod f.summand (X.obj i)).symm ≪≫ F.mapIso (f.leg i)⟩

/-- An additive functor acts on the chosen common summand and on both legs. -/
def fractionMap : Fractions E ⥤ Fractions D where
  obj := mappedSlots F
  map := Quotient.map (mappedRep F) (by
    rintro f g ⟨e, he⟩
    refine ⟨F.mapIso e, fun i => ?_⟩
    dsimp only [mappedRep, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [← F.map_id, mapBiprod_inv_natural_assoc, ← F.map_comp, he i])
  map_id X := by
    apply Slots.arrow_eq_iff.mpr
    let z : F.obj (0 : E) ≅ (0 : D) :=
      (F.map_isZero (isZero_zero E)).iso (isZero_zero D)
    refine ⟨z, fun i => ?_⟩
    change biprod.map z.hom (𝟙 _) ≫ ((leftUnit _) ≪≫ Iso.refl _).hom =
      (F.mapBiprod 0 (X.obj i)).inv ≫ F.map ((leftUnit _).hom ≫ 𝟙 _)
    simpa only [Iso.trans_hom, Iso.refl_hom, Category.comp_id] using
      mapBiprod_leftUnit F (X.obj i)
  map_comp {X Y Z} f g := by
    induction f, g using Quotient.inductionOn₂ with
    | _ f g =>
      apply Slots.arrow_eq_iff.mpr
      refine ⟨F.mapBiprod g.summand f.summand, fun i => ?_⟩
      exact mapBiprod_composition F (f.leg i).hom (g.leg i).hom

private theorem fractionMap_formula : IsFractionMap F (fractionMap F) := by
  refine ⟨fun _ => rfl, fun f => ?_⟩
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

omit [HasFiniteBiproducts D] in
private theorem mapBiprod_iso_natural (G : E ⥤ D) [G.Additive] (e : F ≅ G) (T P : E) :
    biprod.map (e.hom.app T) (e.hom.app P) ≫ (G.mapBiprod T P).inv =
      (F.mapBiprod T P).inv ≫ e.hom.app (T ⊞ P) := by
  apply biprod.hom_ext'
  · simp only [biprod.inl_map_assoc, Functor.mapBiprod_inv, biprod.inl_desc,
      biprod.inl_desc_assoc]
    exact (e.hom.naturality biprod.inl).symm
  · simp only [biprod.inr_map_assoc, Functor.mapBiprod_inv, biprod.inr_desc,
      biprod.inr_desc_assoc]
    exact (e.hom.naturality biprod.inr).symm

private def fractionMapNatIso (G : E ⥤ D) [G.Additive] (e : F ≅ G) :
    fractionMap F ≅ fractionMap G :=
  NatIso.ofComponents (fun X => Slots.slotIso (fun i => e.app (X.obj i))) (by
    intro X Y f
    induction f using Quotient.inductionOn with
    | _ f =>
      change arrow (mappedRep F f) ≫ isoArrow (fun i => e.app (Y.obj i)) =
        isoArrow (fun i => e.app (X.obj i)) ≫ arrow (mappedRep G f)
      rw [post_iso, pre_iso]
      apply arrow_eq_iff.mpr
      refine ⟨e.app f.summand, fun i => ?_⟩
      change biprod.map (e.hom.app f.summand) (𝟙 _) ≫
          (biprod.map (𝟙 _) (e.hom.app (X.obj i)) ≫
            (G.mapBiprod _ _).inv ≫ G.map (f.leg i).hom) =
        ((F.mapBiprod _ _).inv ≫ F.map (f.leg i).hom) ≫ e.hom.app (Y.obj i)
      rw [← Category.assoc, map_comp_map, Category.comp_id, Category.id_comp]
      rw [← Category.assoc, mapBiprod_iso_natural, Category.assoc, ← e.hom.naturality]
      simp only [Category.assoc])

end FractionMap

open private nest nest_ext left right nesting chosenSpan chosen_presents quotient_map
  fixed_map_vertical stabilized_map_zero quotient_iso_id eqToHom_eq_span
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedIntervalProjection
open private splitExtensions_unique from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedFiberEquivalence

section UnitRepresentative

open Specs.C07 Specs.MarkedIntervals Action.Stabilized

variable {E D : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  [SmallCategory D] {a : Action E D}

private abbrev unitRep (L : E) {X Y : D} (f : X ⟶ Y) :
    Rep a ⟨L, X⟩ ⟨L, Y⟩ :=
  ⟨0, leftUnit L, (a.unit X).hom ≫ f⟩

private theorem post_unitRep {X Y : a.Objects} {Z : D} (f : Rep a X Y)
    (g : Y.interval ⟶ Z) :
    represented f ≫ represented (unitRep Y.denominator g) =
      represented (X := X) (Y := ⟨Y.denominator, Z⟩) ⟨f.summand, f.base, f.leg ≫ g⟩ := by
  apply (represented_eq_iff _ _).mpr
  refine ⟨leftUnit f.summand, ?_, ?_⟩
  · change biprod.map (leftUnit f.summand).hom (𝟙 _) ≫ f.base.hom =
      (biprod.associator _ _ _).hom ≫ biprod.map (𝟙 _) f.base.hom ≫ (leftUnit _).hom
    simp only [leftUnit_hom]
    apply biprod.hom_ext'
    · apply biprod.hom_ext' <;> simp [-biprod.associator_hom, assoc_as_desc, Category.assoc]
    · simp [-biprod.associator_hom, assoc_as_desc, Category.assoc]
  · change a.map (leftUnit f.summand) (𝟙 X.interval) ≫ f.leg ≫ g =
      (a.assoc 0 f.summand X.interval).hom ≫ a.map (Iso.refl 0) f.leg ≫
        (a.unit Y.interval).hom ≫ g
    rw [← a.left_unit, Category.assoc, ← reassoc_of% (a.unit_natural f.leg)]

private theorem pre_unitRep {X Y : a.Objects} {W : D} (f : W ⟶ X.interval)
    (g : Rep a X Y) :
    represented (unitRep X.denominator f) ≫ represented g =
      represented (X := ⟨X.denominator, W⟩) (Y := Y)
        ⟨g.summand, g.base, a.map (Iso.refl g.summand) f ≫ g.leg⟩ := by
  apply (represented_eq_iff _ _).mpr
  refine ⟨rightUnit g.summand, ?_, ?_⟩
  · change biprod.map (rightUnit g.summand).hom (𝟙 _) ≫ g.base.hom =
      (biprod.associator _ _ _).hom ≫ biprod.map (𝟙 _) (leftUnit _).hom ≫ g.base.hom
    simp only [leftUnit_hom, rightUnit_hom]
    apply biprod.hom_ext'
    · apply biprod.hom_ext' <;> simp [-biprod.associator_hom, assoc_as_desc, Category.assoc]
    · simp [-biprod.associator_hom, assoc_as_desc, Category.assoc]
  · change a.map (rightUnit g.summand) (𝟙 W) ≫ a.map (Iso.refl g.summand) f ≫ g.leg =
      (a.assoc g.summand 0 W).hom ≫ a.map (Iso.refl g.summand) ((a.unit W).hom ≫ f) ≫ g.leg
    rw [← a.right_unit, Category.assoc]
    have hm := a.map_comp (Iso.refl g.summand) (Iso.refl g.summand) (a.unit W).hom f
    rw [Iso.refl_trans] at hm
    rw [hm, Category.assoc]

end UnitRepresentative

section ExactMap

open Specs.C07 Specs.C07.Slots Specs.MarkedIntervals Specs.IntervalProjection Action.Stabilized

variable {E D : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
  {A : ExactStructureData E} {B : ExactStructureData D}
  {F : E ⥤ D} [F.Additive] (hF : ExactStructure.IsExactFunctor A B F)

private def markedImage (U : Marked A) : Marked B :=
  ⟨U.complex.map F, hF.map_conflation U.conflation⟩

private def mapMarked : Marked A ⥤ Marked B where
  obj := markedImage hF
  map {U V} f :=
    nest (F.map (left f)) (F.map (right f))
      (hF.map_admissibleMono f.hom.leftLeg.property)
      (hF.map_admissibleMono f.hom.rightLeg.property)
      (by change _ ≫ F.map U.complex.f ≫ _ = F.map V.complex.f
          rw [← F.map_comp, ← F.map_comp, nesting f])
  map_id U := by
    apply nest_ext <;> exact F.map_id _
  map_comp f g := by
    apply nest_ext <;> exact F.map_comp _ _

private abbrev markedAddComparison (T : E) (U : Marked A) :
    markedAdd B (F.obj T) (markedImage hF U) ≅ markedImage hF (markedAdd A T U) :=
  InducedCategory.isoMk (bareIso B
    (F.mapBiprod T U.complex.X₁).symm (F.mapBiprod T U.complex.X₂).symm (by
      change (F.mapBiprod T U.complex.X₁).inv ≫ F.map (biprod.map (𝟙 T) U.complex.f) =
        biprod.map (𝟙 (F.obj T)) (F.map U.complex.f) ≫ (F.mapBiprod T U.complex.X₂).inv
      rw [← F.map_id]
      exact (mapBiprod_inv_natural F (𝟙 T) U.complex.f).symm))

private abbrev stabilizedImage (X : StabilizedMarked A) : StabilizedMarked B :=
  ⟨F.obj X.denominator, markedImage hF X.interval⟩

private abbrev stabilizedImageRep {X Y : StabilizedMarked A} (f : Rep (markedAction A) X Y) :
    Rep (markedAction B) (stabilizedImage hF X) (stabilizedImage hF Y) :=
  ⟨F.obj f.summand, (F.mapBiprod f.summand X.denominator).symm ≪≫ F.mapIso f.base,
    (markedAddComparison hF f.summand X.interval).hom ≫ (mapMarked hF).map f.leg⟩

private theorem right_stabilizedImageRep {X Y : StabilizedMarked A} (f : Rep (markedAction A) X Y) :
    right (stabilizedImageRep hF f).leg =
      (F.mapBiprod f.summand X.interval.complex.X₂).inv ≫ F.map (right f.leg) := rfl

private theorem marked_eq_of_right {U V : Marked B} {f g : U ⟶ V}
    (h : right f = right g) : f = g := by
  refine nest_ext ?_ h
  let : Mono U.complex.f := ExactStructure.mono_of_admissibleMono B U.bare.arrow.property
  let : Mono (right g) := ExactStructure.mono_of_admissibleMono B g.hom.rightLeg.property
  apply (cancel_mono (U.complex.f ≫ right g)).1
  rw [← h, nesting f, h, nesting g]

private theorem map_stabilized_related {X Y : StabilizedMarked A} {f g : Rep (markedAction A) X Y}
    (h : Action.Stabilized.Related f g) : Action.Stabilized.Related (stabilizedImageRep hF f)
      (stabilizedImageRep hF g) := by
  obtain ⟨e, he, hl⟩ := h
  refine ⟨F.mapIso e, ?_, ?_⟩
  · change biprod.map (F.map e.hom) (𝟙 _) ≫ (F.mapBiprod _ _).inv ≫ F.map g.base.hom =
      (F.mapBiprod _ _).inv ≫ F.map f.base.hom
    rw [← F.map_id, mapBiprod_inv_natural_assoc, ← F.map_comp, he]
  · apply marked_eq_of_right
    change biprod.map (F.map e.hom) (𝟙 _) ≫
        ((F.mapBiprod _ _).inv ≫ F.map (right g.leg)) = (F.mapBiprod _ _).inv ≫ F.map (right f.leg)
    have hright := congrArg right hl
    change biprod.map e.hom (𝟙 _) ≫ right g.leg = right f.leg at hright
    rw [← F.map_id, mapBiprod_inv_natural_assoc, ← F.map_comp, hright]

private def mapStabilizedMarked : StabilizedMarked A ⥤ StabilizedMarked B where
  obj := stabilizedImage hF
  map := Quotient.map (stabilizedImageRep hF) (fun _ _ => map_stabilized_related hF)
  map_id X := by
    apply (represented_eq_iff _ _).mpr
    let z := (F.map_isZero (isZero_zero E)).iso (isZero_zero D)
    refine ⟨z, ?_, ?_⟩
    · simpa only [stabilizedImageRep, idRep, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] using
        mapBiprod_leftUnit F X.denominator
    · apply marked_eq_of_right
      rw [right_stabilizedImageRep]
      exact mapBiprod_leftUnit F X.interval.complex.X₂
  map_comp {X Y Z} f g := by
    induction f, g using Quotient.inductionOn₂ with
    | _ f g =>
      apply (represented_eq_iff _ _).mpr
      refine ⟨F.mapBiprod g.summand f.summand, ?_, ?_⟩
      · exact mapBiprod_composition F f.base.hom g.base.hom
      · apply marked_eq_of_right
        rw [right_stabilizedImageRep]
        exact mapBiprod_composition F (right f.leg) (right g.leg)

private theorem mapMarked_quotient :
    mapMarked hF ⋙ IntervalProjection.quotientFunctor B =
      IntervalProjection.quotientFunctor A ⋙ QuillenCategory.map hF := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro U V f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (IntervalProjection.quotientFunctor B).map ((mapMarked hF).map f) =
    QuillenCategory.ofSpan (QuillenCategory.mapSpan hF (chosenSpan f))
  apply quotient_map
  obtain ⟨d, w, hd, hl, hr⟩ := chosen_presents f
  have hz : (F.map (left f) ≫ F.map U.complex.f) ≫ F.map d = 0 := by
    simp only [← F.map_comp, w, Functor.map_zero]
  refine ⟨F.map d, hz, ?_, ?_, ?_⟩
  · have hh := hF.map_conflation hd
    change B.IsConflation (ShortComplex.mk (F.map (left f ≫ U.complex.f)) (F.map d) _) at hh
    change B.IsConflation (ShortComplex.mk (F.map (left f) ≫ F.map U.complex.f) (F.map d) hz)
    simpa only [F.map_comp] using hh
  · change F.map d ≫ F.map (chosenSpan f).l = F.map U.complex.g
    rw [← F.map_comp, hl]
  · change F.map d ≫ F.map (chosenSpan f).r = F.map (right f) ≫ F.map V.complex.g
    rw [← F.map_comp, ← F.map_comp, hr]

private abbrev asFixed (U : Marked B) : Fixed B U.complex.X₃ :=
  ⟨U.complex.X₁, U.complex.X₂, U.complex.f, U.complex.g, U.complex.zero, U.conflation⟩

private theorem quotient_markedAddComparison (T : E) (U : Marked A) :
    (IntervalProjection.quotientFunctor B).map (markedAddComparison hF T U).hom =
      𝟙 (⟨F.obj U.complex.X₃⟩ : QuillenObject B) := by
  let X := asFixed (markedAdd B (F.obj T) (markedImage hF U))
  let Y := asFixed (markedImage hF (markedAdd A T U))
  let e : X ⟶ Y :=
    ⟨(F.mapBiprod _ _).symm, (F.mapBiprod _ _).symm, by
      change (F.mapBiprod T U.complex.X₁).inv ≫ F.map (biprod.map (𝟙 T) U.complex.f) =
        biprod.map (𝟙 (F.obj T)) (F.map U.complex.f) ≫ (F.mapBiprod T U.complex.X₂).inv
      rw [← F.map_id]
      exact (mapBiprod_inv_natural F (𝟙 T) U.complex.f).symm, by
      change (F.mapBiprod T U.complex.X₂).inv ≫ F.map (biprod.snd ≫ U.complex.g) =
        biprod.snd ≫ F.map U.complex.g
      rw [F.map_comp, Functor.mapBiprod_inv]
      apply biprod.hom_ext'
      · simp only [biprod.inl_desc_assoc, biprod.inl_snd_assoc, zero_comp, ← F.map_comp,
          Functor.map_zero]
      · simp only [biprod.inr_desc_assoc, biprod.inr_snd_assoc, ← F.map_comp]⟩
  exact fixed_map_vertical e

private theorem mapStabilized_projection :
    mapStabilizedMarked hF ⋙ IntervalProjection.stabilizedFunctor B =
      IntervalProjection.stabilizedFunctor A ⋙ QuillenCategory.map hF := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  induction f using Quotient.inductionOn with
  | _ f =>
    change (IntervalProjection.quotientFunctor B).map
        ((markedAddComparison hF f.summand X.interval).hom ≫ (mapMarked hF).map f.leg) =
      (QuillenCategory.map hF).map ((IntervalProjection.quotientFunctor A).map f.leg)
    rw [Functor.map_comp, quotient_markedAddComparison]
    erw [Category.id_comp]
    have hh := CategoryTheory.Functor.congr_hom (mapMarked_quotient hF) f.leg
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hh
    exact hh

end ExactMap

section Normalize

open private qZero mapZeroIso correctedObject correction from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

variable {E D : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
  {A : ExactStructureData E} {B : ExactStructureData D}
  {F : E ⥤ D} (hF : ExactStructure.IsExactFunctor A B F)

open scoped Classical in
private def normalizedObject (X : E) : D := if X = 0 then 0 else F.obj X

open scoped Classical in
private def normalizationIso (X : E) : F.obj X ≅ normalizedObject (F := F) X :=
  if h : X = 0 then eqToIso (congrArg F.obj h) ≪≫ mapZeroIso hF ≪≫
    eqToIso (by simp [normalizedObject, h, ExactStructure.zeroObject])
  else eqToIso (by simp [normalizedObject, h])

private abbrev normalizeZero := F.copyObj (normalizedObject (F := F)) (normalizationIso hF)

private theorem normalizeZero_obj_zero : (normalizeZero hF).obj 0 = 0 := by
  simp [normalizedObject]

private instance normalizeZero_additive : (normalizeZero hF).Additive := by
  let := hF.additive
  constructor
  intro X Y f g
  change (normalizationIso hF X).inv ≫ F.map (f + g) ≫ (normalizationIso hF Y).hom =
    _ + _
  simp only [F.map_add, Preadditive.add_comp, Preadditive.comp_add]
  rfl

private theorem normalizeZero_exact : ExactStructure.IsExactFunctor A B (normalizeZero hF) := by
  let := hF.additive
  refine ⟨inferInstance, ?_⟩
  intro S hS
  exact B.conflation_of_iso (S.mapNatIso (F.isoCopyObj _ _)) (hF.map_conflation hS)

private theorem qIso_transport {U V W : D} (e : U ≅ V) (h : V = W) :
    HEq (QuillenCategory.ofIso (A := B) (e ≪≫ eqToIso h)).hom
      (QuillenCategory.ofIso (A := B) e).hom := by
  cases h
  simp

private theorem normalizeZero_Q :
    QuillenCategory.map (normalizeZero_exact hF) = QuillenKSpace.pointedQFunctor hF := by
  classical
  let e := QuillenCategory.mapNatIso hF (normalizeZero_exact hF) (F.isoCopyObj _ _)
  let d := QuillenKSpace.pointedQIso hF
  have ho (X : QuillenObject A) :
      (QuillenCategory.map (normalizeZero_exact hF)).obj X =
        (QuillenKSpace.pointedQFunctor hF).obj X := by
    obtain ⟨X⟩ := X
    by_cases h : X = 0
    · subst X
      simp [QuillenCategory.map, QuillenKSpace.pointedQFunctor, correctedObject, qZero,
        normalizedObject, ExactStructure.zeroObject, QuillenCategory.of]
    · have h' : (⟨X⟩ : QuillenObject A) ≠ qZero A := fun e => h (congrArg QuillenObject.obj e)
      simp [QuillenCategory.map, QuillenKSpace.pointedQFunctor, correctedObject, h',
        normalizedObject, h]
  refine CategoryTheory.Functor.ext_of_iso (e.symm ≪≫ d) ho ?_
  intro X
  change (e.app X).inv ≫ (d.app X).hom = _
  apply (Iso.inv_comp_eq (e.app X)).2
  change (correction hF X).hom = (e.app X).hom ≫ eqToHom (ho X)
  apply eq_of_heq
  apply (heq_comp_eqToHom_iff _ _ _).2
  obtain ⟨X⟩ := X
  by_cases h : X = 0
  · subst X
    have hq : (⟨(0 : E)⟩ : QuillenObject A) = qZero A := rfl
    simp only [correction, dite_eq_left hq, eqToIso_refl, Iso.refl_trans, Iso.trans_hom, eqToIso.hom]
    refine (comp_eqToHom_heq _ _).trans ?_
    change HEq (QuillenCategory.ofIso (mapZeroIso hF)).hom
      (QuillenCategory.ofIso (normalizationIso hF (0 : E))).hom
    simp only [normalizationIso, eqToIso_refl, Iso.refl_trans]
    exact (qIso_transport (mapZeroIso hF) _).symm
  · have h' : (⟨X⟩ : QuillenObject A) ≠ qZero A := fun e => h (congrArg QuillenObject.obj e)
    simp only [correction, h', dite_false, eqToIso.hom]
    change HEq (eqToHom _) (QuillenCategory.ofIso (normalizationIso hF X)).hom
    simp only [normalizationIso, h, dite_false]
    have hs {Y Z : D} (k : Y = Z) :
        (QuillenCategory.ofIso (A := B) (eqToIso k)).hom =
          eqToHom (congrArg (fun T : D => (⟨T⟩ : QuillenObject B)) k) :=
      (eqToHom_eq_span (A := B) k).symm
    rw [hs]
    exact (eqToHom_heq_id_dom _ _ _).trans (eqToHom_heq_id_dom _ _ _).symm

end Normalize

section DirectZero

open Specs.C07 Specs.C07.Slots Specs.MarkedIntervals Specs.IntervalProjection Action.Stabilized
open Specs.StabilizedIntervals Specs.StabilizedFiberCombining Specs.ExtensionBase
open KTheoryFoundations.StabilizedFiberCombining (splitExtensions)
open private fixedLeft_inv fixedRight_inv orbitLeg orbitLeg_rightUnit
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedFiberCombining

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructureData E}

/-- The zero-quotient split extension with its kernel identified with its
middle term. This choice makes its zero pair the distinguished marked vertex. -/
private def directExtension (h : IsSplit A) (P : E) : Fixed A 0 := by
  let S : ShortComplex E := ShortComplex.mk (𝟙 P) (0 : P ⟶ (0 : E)) (by simp)
  exact ⟨P, P, S.f, S.g, S.zero, (h S).mpr
    ⟨ShortComplex.Splitting.ofIsIsoOfIsZero S (by dsimp [S]; infer_instance) (isZero_zero E)⟩⟩

private abbrev directFixed (h : IsSplit A) (X : Fractions E) : StabilizedFixed A 0 :=
  ⟨X.obj false, directExtension h (X.obj true)⟩

private abbrev directRep (h : IsSplit A) {X Y : Fractions E} (f : Slots.Rep X Y) :
    Rep (Fixed.action A 0) (directFixed h X) (directFixed h Y) :=
  ⟨f.summand, f.leg false,
    ⟨f.leg true, f.leg true, by
      change _ ≫ 𝟙 _ = biprod.map (𝟙 _) (𝟙 _) ≫ _
      simp,
      (isZero_zero E).eq_of_tgt _ _⟩⟩

private def directSplit (h : IsSplit A) : Fractions E ⥤ StabilizedFixed A 0 where
  obj := directFixed h
  map := Quotient.map (directRep h) (by
    rintro f g ⟨e, he⟩
    refine ⟨e, he false, ?_⟩
    apply Fixed.Hom.ext <;> apply Iso.ext <;>
      change biprod.map e.hom (𝟙 _) ≫ (g.leg true).hom = (f.leg true).hom <;>
      exact he true)
  map_id X := by
    change represented (directRep h (isoRep fun _ => Iso.refl _)) =
      represented (idRep (directFixed h X))
    apply congrArg represented
    change Rep.mk _ _ _ = Rep.mk _ _ _
    congr 1
    · exact Iso.trans_refl _
    · apply Fixed.Hom.ext <;> apply Iso.ext <;>
        change (leftUnit (X.obj true)).hom ≫ 𝟙 _ = (leftUnit (X.obj true)).hom <;>
        exact Category.comp_id _
  map_comp f g := Quotient.inductionOn₂ f g (fun _ _ => rfl)

private abbrev splitFixed (h : IsSplit A) (X : Fractions E) : StabilizedFixed A 0 :=
  orbitObject (Fixed.action A 0) (unit h 0).fixed X

private def splitIntervalIso (h : IsSplit A) (X : Fractions E) :
    (splitFixed h X).interval ⟶ (directFixed h X).interval :=
  ⟨rightUnit _, rightUnit _, by
    change (rightUnit (X.obj true)).hom ≫ 𝟙 _ =
      biprod.map (𝟙 (X.obj true)) (0 : (0 : E) ⟶ (0 : E)) ≫ (rightUnit (X.obj true)).hom
    rw [rightUnit_hom, Category.comp_id, biprod.map_fst, Category.comp_id],
    (isZero_zero E).eq_of_tgt _ _⟩

private abbrev splitIsoComponent (h : IsSplit A) (X : Fractions E) :
    (splitExtensions h 0).obj X ⟶ (directSplit h).obj X :=
  represented (unitRep (a := Fixed.action A 0) (X.obj false) (splitIntervalIso h X))

private theorem splitIsoIsIso (h : IsSplit A) (X : Fractions E) :
    IsIso (splitIsoComponent h X) := by
  let J := StabilizedIntervals.strictFiberFunctor (Fixed.action A (0 : E)) (X.obj false) ⋙
    CategoryTheory.Functor.Fiber.fiberInclusion
  change IsIso (J.map (splitIntervalIso h X))
  infer_instance

private def splitIsoDirect (h : IsSplit A) : splitExtensions h 0 ≅ directSplit h :=
  NatIso.ofComponents (fun X => by letI := splitIsoIsIso h X; exact asIso (splitIsoComponent h X))
    (by
      intro X Y f
      induction f using Quotient.inductionOn with
      | _ f =>
        let a := Fixed.action A (0 : E)
        let r : Rep a (splitFixed h X) (splitFixed h Y) := orbitRepresentative a (unit h 0).fixed f
        let s : Rep a (directFixed h X) (directFixed h Y) := directRep h f
        change represented r ≫ represented (unitRep _ (splitIntervalIso h Y)) =
          represented (unitRep _ (splitIntervalIso h X)) ≫ represented s
        refine (post_unitRep r (splitIntervalIso h Y)).trans
          (?_ : _ = _)
        refine Eq.trans ?_ (pre_unitRep (splitIntervalIso h X) s).symm
        apply congrArg represented
        change Rep.mk _ _ _ = Rep.mk _ _ _
        congr 1
        have hl : Fixed.Hom.left r.leg = orbitLeg (B := (0 : E)) (f.leg true) := by
          change Fixed.Hom.left (a.assoc f.summand (X.obj true) (unit h 0).fixed).inv ≪≫
            Fixed.Hom.left (a.map (f.leg true) (𝟙 (unit h 0).fixed)) = _
          rw [fixedLeft_inv]
          rfl
        have hr : Fixed.Hom.right r.leg = orbitLeg (B := (0 : E)) (f.leg true) := by
          change Fixed.Hom.right (a.assoc f.summand (X.obj true) (unit h 0).fixed).inv ≪≫
            Fixed.Hom.right (a.map (f.leg true) (𝟙 (unit h 0).fixed)) = _
          rw [fixedRight_inv]
          rfl
        apply Fixed.Hom.ext <;> apply Iso.ext
        · change (Fixed.Hom.left r.leg).hom ≫ (rightUnit (Y.obj true)).hom =
            biprod.map (𝟙 _) (rightUnit (X.obj true)).hom ≫ (f.leg true).hom
          rw [hl]
          exact orbitLeg_rightUnit (f.leg true)
        · change (Fixed.Hom.right r.leg).hom ≫ (rightUnit (Y.obj true)).hom =
            biprod.map (𝟙 _) (rightUnit (X.obj true)).hom ≫ (f.leg true).hom
          rw [hr]
          exact orbitLeg_rightUnit (f.leg true))

private abbrev directMarked (h : IsSplit A) : Fractions E ⥤ StabilizedMarked A :=
  directSplit h ⋙ stabilizedFixedForget A 0

private def directIntervalMapIso {D : Type u} [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
    {B : ExactStructureData D} {F : E ⥤ D} [F.Additive] (hF : ExactStructure.IsExactFunctor A B F)
    (hA : IsSplit A) (hB : IsSplit B) (P : E) :
    (directExtension hB (F.obj P)).marked ≅ markedImage hF (directExtension hA P).marked :=
  InducedCategory.isoMk (bareIso B (Iso.refl _) (Iso.refl _) (by
    change 𝟙 _ ≫ F.map (𝟙 P) = 𝟙 _ ≫ 𝟙 _
    rw [F.map_id]))

set_option maxHeartbeats 500000 in
private def directMapIso {D : Type u} [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
    {B : ExactStructureData D} {F : E ⥤ D} [F.Additive] (hF : ExactStructure.IsExactFunctor A B F)
    (hA : IsSplit A) (hB : IsSplit B) :
    fractionMap F ⋙ directMarked hB ≅ directMarked hA ⋙ mapStabilizedMarked hF :=
  NatIso.ofComponents (fun X =>
    (StabilizedIntervals.strictFiberFunctor (markedAction B) (F.obj (X.obj false)) ⋙
      CategoryTheory.Functor.Fiber.fiberInclusion).mapIso (directIntervalMapIso hF hA hB _)) (by
    intro X Y f
    induction f using Quotient.inductionOn with
    | _ f =>
      let r := fixedRepToMarked B (directRep hB (mappedRep F f))
      let s := stabilizedImageRep hF (fixedRepToMarked A (directRep hA f))
      let e := fun P => (directIntervalMapIso hF hA hB P).hom
      change represented r ≫ represented (unitRep _ (e (Y.obj true))) =
        represented (unitRep _ (e (X.obj true))) ≫ represented s
      have hl := post_unitRep r (e (Y.obj true))
      have hr := pre_unitRep (e (X.obj true)) s
      refine hl.trans (Eq.trans ?_ hr.symm)
      apply (represented_eq_iff _ _).2
      refine ⟨Iso.refl _, ?_, ?_⟩
      · change biprod.map (𝟙 _) (𝟙 _) ≫ _ = _
        rw [map_id_id, Category.id_comp]
        rfl
      · erw [(markedAction B).map_id, Category.id_comp]
        apply marked_eq_of_right
        change biprod.map (𝟙 _) (𝟙 _) ≫ (F.mapBiprod f.summand (X.obj true)).inv ≫
            F.map (f.leg true).hom =
          ((F.mapBiprod f.summand (X.obj true)).inv ≫ F.map (f.leg true).hom) ≫ 𝟙 _
        rw [map_id_id, Category.id_comp, Category.comp_id])

private theorem directMapIso_overZero {D : Type u} [SmallCategory D] [Preadditive D]
    [HasFiniteBiproducts D] {B : ExactStructureData D} {F : E ⥤ D} [F.Additive]
    (hF : ExactStructure.IsExactFunctor A B F) (hA : IsSplit A) (hB : IsSplit B)
    (h0 : F.obj 0 = 0) (X : Fractions E) :
    (IntervalProjection.stabilizedFunctor B).map ((directMapIso hF hA hB).hom.app X) =
      eqToHom (congrArg (fun C : D => (⟨C⟩ : QuillenObject B)) h0.symm) := by
  let f := (directIntervalMapIso hF hA hB (X.obj true)).hom
  change (IntervalProjection.stabilizedFunctor B).map (zeroLift B (F.obj (X.obj false)) f) = _
  rw [stabilized_map_zero]
  apply quotient_iso_id f h0.symm
  · change IsIso (𝟙 (F.obj (X.obj true)))
    infer_instance
  · exact (F.map_isZero (isZero_zero E)).eq_of_tgt _ _

private theorem marked_eq_zero (U : MarkedData A)
    (h₁ : U.complex.X₁ = 0) (h₂ : U.complex.X₂ = 0) (h₃ : U.complex.X₃ = 0) :
    U = zeroMark A := by
  obtain ⟨@⟨X, Y, Z, f, g, w⟩, h⟩ := U
  have hf : HEq f (𝟙 (0 : E)) := by
    dsimp at h₁ h₂
    subst X Y
    exact heq_of_eq ((isZero_zero E).eq_of_src _ _)
  have hg : HEq g (0 : (0 : E) ⟶ (0 : E)) := by
    dsimp at h₂ h₃
    subst Y Z
    exact heq_of_eq ((isZero_zero E).eq_of_src _ _)
  change MarkedData.mk _ _ = MarkedData.mk _ _
  rw [MarkedData.mk.injEq]
  change ShortComplex.mk f g w =
    ShortComplex.mk (𝟙 (0 : E)) (0 : (0 : E) ⟶ (0 : E)) (by simp)
  exact (ShortComplex.mk.injEq f g w (0 : E) (0 : E) (0 : E) (𝟙 _)
    (0 : (0 : E) ⟶ (0 : E)) (by simp)).mpr ⟨h₁, h₂, h₃, hf, hg⟩

private theorem mapStabilizedMarked_zero {D : Type u} [SmallCategory D] [Preadditive D]
    [HasFiniteBiproducts D] {B : ExactStructureData D} {F : E ⥤ D} [F.Additive]
    (hF : ExactStructure.IsExactFunctor A B F) (h0 : F.obj 0 = 0) :
    (mapStabilizedMarked hF).obj (markedZero A) = markedZero B :=
  Action.Objects.ext h0 (marked_eq_zero _ h0 h0 h0)

end DirectZero

section Comparison

open Functor Specs.C07 Specs.C04 Specs.MarkedIntervals Specs.IntervalProjection
open Specs.StabilizedIntervals Specs.StabilizedFiber Action.Stabilized

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
variable (A : ExactStructureData E)

private abbrev quotient := IntervalProjection.quotientFunctor A
private abbrev projection := IntervalProjection.stabilizedFunctor A
private abbrev qzero : QuillenObject A := ⟨0⟩

private abbrev projectionPointed :
    BasedMap (classifyingVertex (markedZero A)) (zeroVertex A) :=
  Topology.basedClassifyingMap (projection A) (markedZero A)

private abbrev DirectComparison (h : ExtensionBase.IsSplit A) :=
  {c : Comparison h // c.pointedProjection = projectionPointed A ∧ c.toTotal = Bmap (directMarked h)}

open KTheoryFoundations.StabilizedFiberCombining (splitExtensions)

private theorem existsComparison (h : ExtensionBase.IsSplit A) : Nonempty (DirectComparison A h) := by
  let q := quotient A
  let p := projection A
  let z := qzero A
  have hq : Projects A q := IntervalProjection.quotientFunctor_projects A
  have hp : Stabilizes A q p := IntervalProjection.stabilizedFunctor_stabilizes A
  have hfib (C : E) : FiberIdentification A p C (stabilizedFixedForget A C) :=
    IntervalProjection.stabilizedFunctor_fiber A C
  let j (C : E) := (hfib C).choose
  have hj (C : E) : (Fiber.inducedFunctor (j C)).IsEquivalence := (hfib C).choose_spec
  obtain ⟨R, adj, hR, _, hc, hcoh⟩ := IntervalProjection.intervalBaseChange p
    (IntervalProjection.stabilizedFunctor_isFibered A)
  have hb {C D : QuillenObject A} (f : C ⟶ D) :
      HasHomotopyInverse (Bmap (fiberBaseChange p R f)) :=
    (StabilizedFiberEquivalence.baseChangeEquivalences A h q p hq hp j hj R adj hR hcoh).2 f
  have hpre {C D : QuillenObject A} (f : C ⟶ D) :
      IsWeakEquivalence (Bmap (StructuredArrow.map (T := p) f)) :=
    weakOfInverse (commaPrecomposition_inverse p R adj hc hb f)
  obtain ⟨c, hwc, hc⟩ := strictFiber_constantComparison p z hpre
    (weakOfInverse (adjunctionClassifyingInverse (adj z)))
  obtain ⟨F, hF, hF_inv⟩ := StabilizedFiberEquivalence.splitComparison A h (0 : E)
  let J := Fiber.inducedFunctor (j 0)
  let S := F ⋙ J
  let T := directSplit h ⋙ J
  let w := C07.pair (0 : E) 0
  let e : S ≅ T := isoWhiskerRight
    (eqToIso (splitExtensions_unique h 0 F hF) ≪≫ splitIsoDirect h) J
  let p₀ := projectionPointed A
  let M := T ⋙ Fiber.fiberInclusion
  let m := Bmap M
  have hm₀ : m fractionZero = classifyingVertex (markedZero A) := by
    exact (Topology.basedClassifyingMap M w).point
  have hmp (x : BFractions E) : p₀.map (m x) = zeroVertex A := by
    change ((Bmap p).comp (Bmap M)) x = _
    rw [← Bmap_comp]
    have hh : M ⋙ p = (Functor.const (Fractions E)).obj z := by
      change T ⋙ (Fiber.fiberInclusion ⋙ p) = _
      rw [Fiber.fiberInclusion_comp_eq_const]
      rfl
    rw [hh]
    exact classifyingConstant_apply (V := Fractions E) x z
  let c₀ := constantPathComparison p₀.map m (zeroVertex A) hmp
  have hc₀ : c₀ = c.comp (Bmap T) := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change (c₀ x).val = (c (Bmap T x)).val
    rw [hc]
    exact Prod.ext (DFunLike.congr_fun (Bmap_comp T (Fiber.fiberInclusion (p := p) (S := z))) x)
      rfl
  have hS : IsWeakEquivalence (Bmap S) := by
    let := hj 0
    rw [Bmap_comp]
    exact weakComp (weakOfInverse hF_inv) (weakOfInverse (Topology.classifyingEquivalence J.asEquivalence))
  have hTweak : IsWeakEquivalence (Bmap T) :=
    weakOfHomotopic (Topology.classifyingNatTrans e.hom) hS
  have hcweak : IsWeakEquivalence c₀ := hc₀ ▸ weakComp hTweak hwc
  obtain ⟨H, hH⟩ := realization_contract_pointed (nerve (StabilizedMarked A))
    (nerveEquiv.symm (markedZero A)) (StabilizedIntervals.markedContraction A)
  let s := loopsToFiber p₀
  let r := fiberLoopInverse p₀ H
  let l : BasedMap (fractionZero (E := E)) (KBasepoint A) :=
    ⟨r.comp c₀, by
      have hpoint : c₀ (fractionZero (E := E)) = fiberBasepoint p₀ := by
        apply Subtype.ext
        exact Prod.ext hm₀ rfl
      exact (congrArg r.toFun hpoint).trans (fiberLoopInverse_point p₀ H hH)⟩
  have hl : (s.map.comp l.map).Homotopic c₀ := by
    simpa only [l, r, s, ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      (fiberLoopInverse_right p₀ H).comp (ContinuousMap.Homotopic.refl c₀)
  have hlweak : IsWeakEquivalence l.map :=
    weakCancel (weakOfInverse (loopsToFiber_inverse p₀ H hH)) (weakOfHomotopic hl.symm hcweak)
  let : P202.Cellular.CWStructure (BFractions E) :=
    Topology.realizationCWStructure (nerve (Fractions E))
  have hlinv : HasHomotopyInverse l.map :=
    Topology.loopSpaceWhitehead (nerve (QuillenObject A)) (nerveEquiv.symm z) l.map hlweak
  exact ⟨⟨⟨q, p, hq, hp, p₀, rfl, F, hF, j 0, T, ⟨e⟩, m, rfl, hmp, hm₀, l,
    hlinv, hcweak, loopsToFiber_inverse p₀ H hH, hl⟩, rfl, rfl⟩⟩

end Comparison

section FiberNaturality

variable {X X' Y Y' U U' : Type u}
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace U] [TopologicalSpace U'] {x : X} {x' : X'} {y : Y} {y' : Y'}

set_option allowUnsafeReducibility true in
attribute [local reducible] HomotopyFiber

private def pointedFiberMap (p : BasedMap x y) (q : BasedMap x' y') (a : C(X, X'))
    (b : BasedMap y y') (h : b.map.comp p.map = q.map.comp a) :
    C(HomotopyFiber p.map y, HomotopyFiber q.map y') :=
  ⟨fun z => ⟨(a z.val.1, b.map.comp z.val.2),
    (congrArg b.map z.property.1).trans (DFunLike.congr_fun h z.val.1),
    (congrArg b.map z.property.2).trans b.point⟩,
    ((a.continuous.comp continuous_fst).prodMk
      ((ContinuousMap.continuous_postcomp b.map).comp continuous_snd)).comp
        continuous_subtype_val |>.subtype_mk _⟩

private theorem pointedFiberMap_loop (p : BasedMap x y) (q : BasedMap x' y')
    (a : C(X, X')) (b : BasedMap y y') (h : b.map.comp p.map = q.map.comp a)
    (ha : a x = x') :
    (pointedFiberMap p q a b h).comp (loopsToFiber p).map =
      (loopsToFiber q).map.comp (loopMap b).map := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact Prod.ext ha rfl

private theorem homotopy_cancel_postcomp {f g : C(U, X)} {j : C(X, Y)}
    (hj : HasHomotopyInverse j) (h : (j.comp f).Homotopic (j.comp g)) : f.Homotopic g := by
  obtain ⟨r, hr, _⟩ := hj
  have hf := hr.comp (ContinuousMap.Homotopic.refl f)
  have hg := hr.comp (ContinuousMap.Homotopic.refl g)
  rw [ContinuousMap.id_comp, ContinuousMap.comp_assoc] at hf hg
  exact hf.symm.trans (((ContinuousMap.Homotopic.refl r).comp h).trans hg)

/-- Naturality follows by cancellation in the homotopy category once the two
canonical fiber maps have been compared. -/
private theorem naturality_of_fiber_square (p : BasedMap x y) (q : BasedMap x' y')
    (a : C(X, X')) (b : BasedMap y y') (h : b.map.comp p.map = q.map.comp a)
    (ha : a x = x') (g : C(U, U'))
    (l : C(U, Loops y)) (l' : C(U', Loops y'))
    (c : C(U, HomotopyFiber p.map y)) (c' : C(U', HomotopyFiber q.map y'))
    (hl : ((loopsToFiber p).map.comp l).Homotopic c)
    (hl' : ((loopsToFiber q).map.comp l').Homotopic c')
    (hq : HasHomotopyInverse (loopsToFiber q).map)
    (hc : ((pointedFiberMap p q a b h).comp c).Homotopic (c'.comp g)) :
    ((loopMap b).map.comp l).Homotopic (l'.comp g) := by
  apply homotopy_cancel_postcomp hq
  have h₁ := (ContinuousMap.Homotopic.refl (pointedFiberMap p q a b h)).comp hl
  rw [← ContinuousMap.comp_assoc, pointedFiberMap_loop p q a b h ha,
    ContinuousMap.comp_assoc] at h₁
  have h₂ := hl'.comp (ContinuousMap.Homotopic.refl g)
  rw [ContinuousMap.comp_assoc] at h₂
  exact h₁.trans (hc.trans h₂.symm)

end FiberNaturality

section FiberLift

open CategoryTheory.Functor

variable {V W Z : Type u} [SmallCategory V] [SmallCategory W] [SmallCategory Z]
  {p : W ⥤ Z} {z : Z} {F G : V ⥤ W}
  (hF : F ⋙ p = (Functor.const V).obj z) (hG : G ⋙ p = (Functor.const V).obj z)

private def strictFiberNatIso (e : F ≅ G)
    (he : ∀ v, p.map (e.hom.app v) =
      eqToHom ((Functor.congr_obj hF v).trans (Functor.congr_obj hG v).symm)) :
    Fiber.inducedFunctor hF ≅ Fiber.inducedFunctor hG := by
  have hh (v : V) : p.IsHomLift (𝟙 z) (e.hom.app v) := by
    apply IsHomLift.of_fac' p (𝟙 z) (e.hom.app v) (Functor.congr_obj hF v) (Functor.congr_obj hG v)
    simp only [he, Category.id_comp, eqToHom_trans]
  have hi (v : V) : p.IsHomLift (𝟙 z) (e.inv.app v) := by
    apply IsHomLift.of_fac' p (𝟙 z) (e.inv.app v) (Functor.congr_obj hG v) (Functor.congr_obj hF v)
    apply (cancel_mono (p.map (e.hom.app v))).1
    rw [← p.map_comp, Iso.inv_hom_id_app, p.map_id, he]
    simp
  refine NatIso.ofComponents (fun v => ⟨⟨_, hh v⟩, ⟨_, hi v⟩, ?_, ?_⟩) ?_
  · apply Fiber.hom_ext
    exact (e.app v).hom_inv_id
  · apply Fiber.hom_ext
    exact (e.app v).inv_hom_id
  · intro v w f
    exact Fiber.hom_ext (e.hom.naturality f)

private theorem constantPathHomotopy_of_iso (e : F ≅ G)
    (he : ∀ v, p.map (e.hom.app v) =
      eqToHom ((Functor.congr_obj hF v).trans (Functor.congr_obj hG v).symm))
    {m n : C(classifyingSpace.obj (Cat.of V), HomotopyFiber (Bmap p) (classifyingVertex z))}
    (hm : ∀ x, (m x).val = (Bmap F x, ContinuousMap.const _ (classifyingVertex z)))
    (hn : ∀ x, (n x).val = (Bmap G x, ContinuousMap.const _ (classifyingVertex z))) :
    m.Homotopic n := by
  let i := Fiber.fiberInclusion (p := p) (S := z)
  have hzi (x : classifyingSpace.obj (Cat.of (p.Fiber z))) : Bmap p (Bmap i x) = classifyingVertex z := by
    change ((Bmap p).comp (Bmap i)) x = _
    rw [← Bmap_comp, show i ⋙ p = (Functor.const (p.Fiber z)).obj z from Fiber.fiberInclusion_comp_eq_const]
    exact classifyingConstant_apply (V := p.Fiber z) x z
  let c := constantPathComparison (Bmap p) (Bmap i) (classifyingVertex z) hzi
  have hm' : m = c.comp (Bmap (Fiber.inducedFunctor hF)) := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    rw [hm]
    refine Prod.ext ?_ rfl
    change Bmap F x = ((Bmap i).comp (Bmap (Fiber.inducedFunctor hF))) x
    rw [← Bmap_comp, Fiber.inducedFunctor_comp]
  have hn' : n = c.comp (Bmap (Fiber.inducedFunctor hG)) := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    rw [hn]
    refine Prod.ext ?_ rfl
    change Bmap G x = ((Bmap i).comp (Bmap (Fiber.inducedFunctor hG))) x
    rw [← Bmap_comp, Fiber.inducedFunctor_comp]
  rw [hm', hn']
  exact (ContinuousMap.Homotopic.refl c).comp
    (Topology.classifyingNatTrans (strictFiberNatIso hF hG e he).hom)

end FiberLift

section Naturality

open Specs.C04 Specs.C07 Specs.MarkedIntervals Specs.StabilizedIntervals
open Specs.IntervalProjection

variable {E D : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
  {A : ExactStructureData E} {B : ExactStructureData D}
  {F : E ⥤ D}

private theorem directMarked_const (h : ExtensionBase.IsSplit A) :
    directMarked h ⋙ projection A = (CategoryTheory.Functor.const (Fractions E)).obj (qzero A) := by
  change directSplit h ⋙ (stabilizedFixedForget A 0 ⋙ projection A) = _
  rw [(IntervalProjection.stabilizedFunctor_fiber A (0 : E)).choose]
  rfl

private theorem directMarked_over_zero (h : ExtensionBase.IsSplit A) (x : BFractions E) :
    (projectionPointed A).map (Bmap (directMarked h) x) = C04.zeroVertex A := by
  change ((Bmap (projection A)).comp (Bmap (directMarked h))) x = _
  rw [← Bmap_comp, directMarked_const]
  exact classifyingConstant_apply (V := Fractions E) x (qzero A)

private abbrev directFiberMap (h : ExtensionBase.IsSplit A) :
    C(BFractions E, HomotopyFiber (projectionPointed A).map (C04.zeroVertex A)) :=
  constantPathComparison (projectionPointed A).map (Bmap (directMarked h)) (C04.zeroVertex A)
    (directMarked_over_zero h)

private theorem comparison_direct (h : ExtensionBase.IsSplit A) (c : DirectComparison A h) :
    ((loopsToFiber (projectionPointed A)).map.comp c.val.toLoops.map).Homotopic (directFiberMap h) := by
  rcases c with ⟨c, hp, ht⟩
  have htransport
      (p p' : BasedMap (classifyingVertex (markedZero A)) (C04.zeroVertex A))
      (m m' : C(BFractions E, BMarked A))
      (h : p = p') (hm : m = m')
      (h₀ : ∀ x, p.map (m x) = C04.zeroVertex A)
      (h₁ : ∀ x, p'.map (m' x) = C04.zeroVertex A)
      (b : C(BFractions E, C04.KSpace A))
      (hb : ((loopsToFiber p).map.comp b).Homotopic
        (constantPathComparison p.map m _ h₀)) :
      ((loopsToFiber p').map.comp b).Homotopic (constantPathComparison p'.map m' _ h₁) := by
    subst p' m'
    exact hb
  exact htransport _ _ _ _ hp ht _ _ _ c.comparison

set_option allowUnsafeReducibility true in
attribute [local reducible] HomotopyFiber

private theorem exactFunctor_naturality (hA : ExtensionBase.IsSplit A) (hB : ExtensionBase.IsSplit B)
    (cA : DirectComparison A hA) (cB : DirectComparison B hB)
    (hF : ExactStructure.IsExactFunctor A B F) [F.Additive] :
    ((QuillenKSpace.spaceMap hF).map.comp cA.val.toLoops.map).Homotopic
      (cB.val.toLoops.map.comp (Bmap (fractionMap F))) := by
  let G := normalizeZero hF
  let hG := normalizeZero_exact hF
  let K := mapStabilizedMarked hG
  let b := QuillenKSpace.bqMap hF
  let f := directMarked hA
  let g := directMarked hB
  let L := fractionMap G
  have h0 : G.obj 0 = 0 := normalizeZero_obj_zero hF
  have hK : K ⋙ projection B = projection A ⋙ QuillenCategory.map hG :=
    mapStabilized_projection hG
  have hK₀ : Bmap K (classifyingVertex (markedZero A)) = classifyingVertex (markedZero B) :=
    (Topology.basedClassifyingMap K (markedZero A)).point.trans
      (congrArg classifyingVertex (mapStabilizedMarked_zero hG h0))
  have hsquare : b.map.comp (projectionPointed A).map = (projectionPointed B).map.comp (Bmap K) := by
    change (Bmap (QuillenKSpace.pointedQFunctor hF)).comp (Bmap (projection A)) =
      (Bmap (projection B)).comp (Bmap K)
    rw [← normalizeZero_Q hF, ← Bmap_comp, ← Bmap_comp]
    exact congrArg Bmap hK.symm
  have hR : (L ⋙ g) ⋙ projection B = (CategoryTheory.Functor.const (Fractions E)).obj (qzero B) := by
    change L ⋙ (g ⋙ projection B) = _
    rw [directMarked_const hB]
    rfl
  have hL : (f ⋙ K) ⋙ projection B = (CategoryTheory.Functor.const (Fractions E)).obj (qzero B) := by
    change f ⋙ (K ⋙ projection B) = _
    rw [hK]
    change (f ⋙ projection A) ⋙ QuillenCategory.map hG = _
    rw [directMarked_const hA]
    have h : (CategoryTheory.Functor.const (Fractions E)).obj (qzero A) ⋙ QuillenCategory.map hG =
        (CategoryTheory.Functor.const (Fractions E)).obj ((QuillenCategory.map hG).obj (qzero A)) :=
      CategoryTheory.Functor.ext_of_iso (CategoryTheory.Functor.constComp (Fractions E) (qzero A) _) (fun _ => rfl)
    rw [h]
    exact congrArg (CategoryTheory.Functor.const (Fractions E)).obj
      (congrArg (fun X : D => (⟨X⟩ : QuillenObject B)) h0)
  let φ := pointedFiberMap (projectionPointed A) (projectionPointed B) (Bmap K) b hsquare
  let e := directMapIso hG hA hB
  have hc : (φ.comp (directFiberMap hA)).Homotopic ((directFiberMap hB).comp (Bmap L)) := by
    symm
    apply constantPathHomotopy_of_iso hR hL e
    · intro X
      exact directMapIso_overZero hG hA hB h0 X
    · intro x
      refine Prod.ext ?_ rfl
      change ((Bmap g).comp (Bmap L)) x = Bmap (L ⋙ g) x
      rw [Bmap_comp L g]
    · intro x
      refine Prod.ext ?_ ?_
      · change ((Bmap K).comp (Bmap f)) x = Bmap (f ⋙ K) x
        rw [Bmap_comp f K]
      · apply ContinuousMap.ext
        intro t
        exact b.point
  have hI : HasHomotopyInverse (loopsToFiber (projectionPointed B)).map :=
    cB.property.1 ▸ cB.val.loops_inverse
  have hnat :=
    naturality_of_fiber_square (projectionPointed A) (projectionPointed B)
      (Bmap K) b hsquare hK₀ (Bmap L) cA.val.toLoops.map cB.val.toLoops.map
      (directFiberMap hA) (directFiberMap hB) (comparison_direct hA cA)
      (comparison_direct hB cB) hI hc
  have hLG : (Bmap L).Homotopic (Bmap (fractionMap F)) :=
    Topology.classifyingNatTrans
      (fractionMapNatIso F G (F.isoCopyObj _ _)).inv
  exact hnat.trans ((ContinuousMap.Homotopic.refl cB.val.toLoops.map).comp hLG)

end Naturality

/-- The split-exact comparison of actual spaces, conditional on the two
stabilization completion statements. -/
theorem splitExactComparison_conditional
    (completion : StabilizationGroupCompletionSpec.stabilizationGroupCompletion.{u})
    (_strictBar : StabilizationGroupCompletionSpec.stabilizationStrictBarComparison.{u}) :
    Specs.SplitExactComparison.splitExactComparison.{u} := by
  let C {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
      (A : ExactStructureData E) (h : ExtensionBase.IsSplit A) : DirectComparison A h :=
    Classical.choice (existsComparison A h)
  refine ⟨fun A h => (C A h).val, fun hF => QuillenKSpace.exactMaps hF,
    fun _ _ => groupCompletion_of_condition completion _, ?_⟩
  intro E D _ _ _ _ _ _ A B F hA hB hF
  let := hF.choose
  exact ⟨fractionMap F, fractionMap_formula F, exactFunctor_naturality hA hB (C A hA) (C B hB) hF⟩

end KTheoryFoundations.SplitExactComparison

universe v8_closure_f57469878782dca1_u0
theorem _root_.«KTheoryFoundations».«SplitExactComparison».«splitExactComparison» : _root_.«KTheoryFoundations».«Specs».«SplitExactComparison».«splitExactComparison».{v8_closure_f57469878782dca1_u0} :=
  @_root_.«KTheoryFoundations».«SplitExactComparison».«splitExactComparison_conditional».{v8_closure_f57469878782dca1_u0} (@_root_.«KTheoryFoundations».«StabilizationGroupCompletion».«stabilizationGroupCompletion».{v8_closure_f57469878782dca1_u0}) (@_root_.«KTheoryFoundations».«StabilizationGroupCompletion».«stabilizationStrictBarComparison».{v8_closure_f57469878782dca1_u0})
