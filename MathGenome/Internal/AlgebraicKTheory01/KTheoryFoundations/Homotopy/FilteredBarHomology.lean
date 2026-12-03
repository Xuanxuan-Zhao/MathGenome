import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.FilteredBarHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentBarModuleTelescope
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FilteredNerves

/-! The compact tests for a filtered union of bars and their passage to homology. -/

open CategoryTheory Limits Opposite
open scoped Simplicial Topology unitInterval

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.FilteredBarHomology

open FilteredBarHomologySpec
open ReducedBarSpec (realizedRows realizedRowsMap realizeMap basedRealizeMap basepoint)
open TopologyModelSpec (realization integralChains integralHomology)
open FilteredNervesSpec (continuousMaps)
open DerivedBarSegalComparisonSpec (kRealization)

open private iteratedIso diagonalRows moduleDiagonalIso isColimitMapOfNatIso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentBarModuleTelescope
open private realizationIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison
open private realizationMonoHomeomorph realizationMonoHomeomorph_apply
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private abbrev BarRows := SimplexCategoryᵒᵖ ⥤ SSet.{u}

private abbrev rowwiseRealization (R : SSet.{u} ⥤ TopCat.{u}) :
    BarRows.{u} ⥤ (SimplexCategoryᵒᵖ ⥤ TopCat.{u}) :=
  (Functor.whiskeringRight _ _ _).obj R

private abbrev iteratedBar : BarRows.{u} ⥤ TopCat.{u} :=
  rowwiseRealization kRealization ⋙ ReducedBarSpec.barRealizationFunctor

private def iteratedBarIso :
    iteratedBar.{u} ≅ rowwiseRealization realization ⋙
      TopologyBisimplicialSpec.simplicialSpaceRealization :=
  NatIso.ofComponents iteratedIso (by
    intro D E f
    -- On each coend chart the comparison is the identity on both coordinates.
    change coend.map _ ≫ coend.map _ = coend.map _ ≫ coend.map _
    rw [coend.map_comp, coend.map_comp]
    congr 1)

private def diagonalBarIso : iteratedBar.{u} ≅ diagonalRows ⋙ realization := by
  let comparison : iteratedBar.{u} ≅ diagonalRows ⋙ realization :=
    iteratedBarIso ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerRight Functor.currying.unitIso (rowwiseRealization realization))
        TopologyBisimplicialSpec.simplicialSpaceRealization ≪≫
      Functor.isoWhiskerLeft Functor.uncurry
        (Classical.choose Topology.diagonalIteratedComparison.{u}).symm
  exact NatIso.ofComponents moduleDiagonalIso (fun {_ _} f ↦ comparison.hom.naturality f)

private def kRealizationIso : kRealization.{u} ≅ realization :=
  NatIso.ofComponents realizationIso (by intro A B f; ext x : 1; rfl)

private lemma realization_injective {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Function.Injective (realization.map f) := by
  intro x y h
  apply (realizationMonoHomeomorph f).injective
  apply Subtype.ext
  simpa only [realizationMonoHomeomorph_apply] using h

private lemma compact_lifts {J : Type u} [SmallCategory J] [IsFiltered J]
    {A : Type*} [Category* A] {F : J ⥤ A} {c : Cocone F}
    {G : A ⥤ TopCat.{u}} {H : A ⥤ SSet.{u}}
    (e : G ≅ H ⋙ realization) (hc : IsColimit (H.mapCocone c))
    {T : Type v} [TopologicalSpace T] [CompactSpace T] (p : C(T, G.obj c.pt)) :
    ∃ (j : J) (q : C(T, G.obj (F.obj j))), (G.map (c.ι.app j)).hom.comp q = p := by
  let P := continuousMaps T
  have hp : IsColimit ((G ⋙ P).mapCocone c) :=
    isColimitMapOfNatIso (Functor.isoWhiskerRight e P)
      (FilteredNerves.compactMapsColimit hc T).some
  obtain ⟨j, q, hq⟩ := Types.jointly_surjective_of_isColimit hp p
  exact ⟨j, q, hq⟩

private lemma leg_injective {A : Type*} [Category* A]
    {G : A ⥤ TopCat.{u}} {H : A ⥤ SSet.{u}} (e : G ≅ H ⋙ realization)
    {X Y : A} (f : X ⟶ Y) [Mono (H.map f)] : Function.Injective (G.map f) := by
  intro x y h
  apply (TopCat.homeoOfIso (e.app X)).injective
  apply realization_injective (H.map f)
  have hx := CategoryTheory.congr_fun (e.hom.naturality f) x
  have hy := CategoryTheory.congr_fun (e.hom.naturality f) y
  exact hx.symm.trans ((congrArg (e.hom.app Y) h).trans hy)

private def diagonalColimit {J : Type u} [SmallCategory J] {F : J ⥤ BarRows.{u}}
    {c : Cocone F} (hc : IsColimit c) : IsColimit (diagonalRows.mapCocone c) := by
  apply evaluationJointlyReflectsColimits
  intro n
  let d := ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj n).mapCocone c
  have hd : IsColimit d := isColimitOfPreserves ((evaluation _ _).obj n) hc
  change IsColimit (((evaluation _ _).obj n).mapCocone d)
  exact isColimitOfPreserves ((evaluation _ _).obj n) hd

private theorem diagonal_mono {D E : BarRows.{u}} (f : D ⟶ E)
    (hf : ∀ n, Mono (f.app n)) : Mono (diagonalRows.map f) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro n
  exact (NatTrans.mono_iff_mono_app _).1 (hf n) n

section Diagram

variable {J : Type u} [SmallCategory J] [IsFiltered J]
variable {F : J ⥤ ReducedBars.{u}} (c : Cocone F)
variable (hc : IsColimit (rows.mapCocone c))
variable (hm : ∀ j n, Mono ((rows.map (c.ι.app j)).app n))

include hc in
private lemma firstRow_lift {T : Type v} [TopologicalSpace T] [CompactSpace T]
    (p : C(T, firstRow.obj c.pt)) :
    ∃ (j : J) (q : C(T, firstRow.obj (F.obj j))), (firstRow.map (c.ι.app j)).hom.comp q = p :=
  compact_lifts (Functor.isoWhiskerLeft (rows ⋙ (evaluation _ _).obj (op ⦋1⦌)) kRealizationIso)
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋1⦌)) hc) p

include hm in
omit [IsFiltered J] in
private lemma firstRow_leg_injective (j : J) : Function.Injective (firstRow.map (c.ι.app j)) := by
  have : Mono ((rows.map (c.ι.app j)).app (op ⦋1⦌)) := hm j _
  exact realization_injective ((rows.map (c.ι.app j)).app (op ⦋1⦌))

private abbrev barSpace : ReducedBars.{u} ⥤ TopCat.{u} := rows ⋙ iteratedBar

include hm in
omit [IsFiltered J] in
private lemma bar_leg_injective (j : J) : Function.Injective (barSpace.map (c.ι.app j)) := by
  have := diagonal_mono (rows.map (c.ι.app j)) (hm j)
  exact leg_injective diagonalBarIso (rows.map (c.ι.app j))

include hc hm in
private lemma completion_lift {T : Type v} [TopologicalSpace T] [CompactSpace T]
    (p : C(T, completion.obj c.pt)) :
    ∃ (j : J) (q : C(T, completion.obj (F.obj j))), (completion.map (c.ι.app j)).hom.comp q = p := by
  let Y := realizedRows c.pt
  change C(T, Path (basepoint Y) (basepoint Y)) at p
  let p' : C(T × I, barSpace.obj c.pt) :=
    ⟨fun s ↦ p s.1 s.2, Path.continuous_uncurry_iff.mpr p.continuous⟩
  have hd : IsColimit ((rows ⋙ diagonalRows).mapCocone c) := diagonalColimit hc
  obtain ⟨j, q, hq⟩ := compact_lifts (Functor.isoWhiskerLeft rows diagonalBarIso) hd p'
  let X := realizedRows (F.obj j)
  let f := realizedRowsMap (X := F.obj j) (Y := c.pt) (rows.map (c.ι.app j))
  -- Injectivity of the bar leg forces the lifted endpoints to be the stage basepoint.
  have endpoint (t : T) (a : I) (ha : p t a = basepoint Y) : q (t, a) = basepoint X := by
    apply bar_leg_injective c hm j
    change realizeMap f (q (t, a)) = realizeMap f (basepoint X)
    exact (DFunLike.congr_fun hq (t, a)).trans (ha.trans (basedRealizeMap f).point.symm)
  let q' : C(T, Path (basepoint X) (basepoint X)) :=
    ⟨fun t ↦ ⟨q.curry t, endpoint t 0 (p t).source, endpoint t 1 (p t).target⟩,
      Path.continuous_uncurry_iff.mp q.continuous⟩
  refine ⟨j, q', ?_⟩
  ext t : 1
  apply Path.ext
  funext a
  exact DFunLike.congr_fun hq (t, a)

include hm in
omit [IsFiltered J] in
private lemma completion_leg_injective (j : J) :
    Function.Injective (completion.map (c.ι.app j)) := by
  intro p q h
  apply Path.ext
  funext t
  apply bar_leg_injective c hm j
  let b := basepoint (realizedRows c.pt)
  exact congrArg (fun l : Path b b ↦ l t) h

end Diagram

private def singularColimit {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ TopCat.{u}} (c : Cocone F)
    (hinj : ∀ j, Function.Injective (c.ι.app j))
    (hlift : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (p : C(T, c.pt)),
      ∃ (j : J) (q : C(T, F.obj j)), (c.ι.app j).hom.comp q = p) :
    IsColimit (TopCat.toSSet.mapCocone c) := by
  apply evaluationJointlyReflectsColimits
  intro n
  let d := ((evaluation _ _).obj n).mapCocone (TopCat.toSSet.mapCocone c)
  have leg_eq (j : J) (x : (TopCat.toSSet.obj (F.obj j)).obj n) :
      c.pt.toSSetObjEquiv n (d.ι.app j x) =
        (c.ι.app j).hom.comp ((F.obj j).toSSetObjEquiv n x) := rfl
  refine Types.FilteredColimit.isColimitOf' _ d ?_ ?_
  · intro x
    obtain ⟨j, q, hq⟩ := hlift _ (c.pt.toSSetObjEquiv n x)
    refine ⟨j, ((F.obj j).toSSetObjEquiv n).symm q, (c.pt.toSSetObjEquiv n).injective ?_⟩
    rw [leg_eq, Equiv.apply_symm_apply, hq]
  · intro j x y h
    have hp := congrArg (c.pt.toSSetObjEquiv n) h
    rw [leg_eq, leg_eq] at hp
    have he : x = y := by
      apply ((F.obj j).toSSetObjEquiv n).injective
      ext t
      exact hinj j (DFunLike.congr_fun hp t)
    exact ⟨j, 𝟙 j, congrArg _ he⟩

open P202Specs.SingularChains (chainFunctor degreeEmbedding finsuppFunctor)
open private finsupp_isLeftAdjoint integralCoeffLiftIso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology

private def integralChainsColimit {J : Type u} [SmallCategory J]
    {F : J ⥤ TopCat.{u}} (c : Cocone F) (hc : IsColimit (TopCat.toSSet.mapCocone c)) :
    IsColimit (integralChains.mapCocone c) := by
  let C := chainFunctor.{0,0,u} ℤ ℤ
  let E := degreeEmbedding 0
  let M := ModuleCat.{u} ℤ
  have hC : IsColimit (C.mapCocone c) := by
    refine HomologicalComplex.isColimitOfEval _ _ (fun n ↦ ?_)
    let L := finsuppFunctor.{0,u,u} ℤ (ULift.{u} ℤ)
    letI : L.IsLeftAdjoint := finsupp_isLeftAdjoint (ModuleCat.of ℤ (ULift.{u} ℤ))
    let d := ((evaluation _ _).obj (op ⦋n⦌)).mapCocone (TopCat.toSSet.mapCocone c)
    change IsColimit ((finsuppFunctor.{0,0,u} ℤ ℤ).mapCocone d)
    exact isColimitMapOfNatIso integralCoeffLiftIso.{u}
      (isColimitOfPreserves L (c := d) (isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) hc))
  refine HomologicalComplex.isColimitOfEval _ _ (fun k ↦ ?_)
  change IsColimit ((E.extendFunctor M ⋙ HomologicalComplex.eval M _ k).mapCocone (C.mapCocone c))
  by_cases hk : 0 ≤ k
  · have he : E.f k.toNat = k := by
      change (0 : ℤ) + (k.toNat : ℤ) = k
      simpa only [zero_add] using Int.toNat_of_nonneg hk
    exact isColimitMapOfNatIso (E.extendFunctorCompEvalIso M he)
      (isColimitOfPreserves (HomologicalComplex.eval M _ k.toNat) hC)
  · have he (n : ℕ) : E.f n ≠ k := by
      change (0 : ℤ) + (n : ℤ) ≠ k
      omega
    exact
      { desc := fun _ ↦ 0
        fac := fun _ j ↦ ((C.obj (F.obj j)).isZero_extend_X E k he).eq_of_src _ _
        uniq := fun _ _ _ ↦ ((C.obj c.pt).isZero_extend_X E k he).eq_of_src _ _ }

private def shortComplexHomologyColimit {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ ShortComplex (ModuleCat.{u} ℤ)} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((ShortComplex.homologyFunctor _).mapCocone c) := by
  let M := ModuleCat.{u} ℤ
  let H := ShortComplex.homologyFunctor M
  let E := ShortComplex.functorEquivalence J M
  let Q := E.inverse.obj F
  let ev (j : J) := (evaluation J M).obj j
  let L : (J ⥤ M) ⥤ M := colim
  letI : HasExactColimitsOfShape J M :=
    HasExactColimitsOfShape.domain_of_functor J (forget₂ M AddCommGrpCat.{u})
  letI : PreservesFiniteLimits L := HasExactColimitsOfShape.preservesFiniteLimits
  letI : PreservesColimitsOfSize.{u,u} L := (colimConstAdj (J := J) (C := M)).leftAdjoint_preservesColimits
  letI : PreservesFiniteColimits L := PreservesColimitsOfSize.preservesFiniteColimits.{u,u} L
  let a (j : J) : F.obj j ≅ Q.map (ev j) := E.counitIso.symm.app F |>.app j
  let comparison : F ⋙ H ≅ Q.homology :=
    NatIso.ofComponents (fun j ↦ H.mapIso (a j) ≪≫ Q.mapHomologyIso (ev j)) (by
      intro i j f
      have ha := (E.counitIso.symm.app F).hom.naturality f
      change F.map f ≫ (a j).hom = (a i).hom ≫ Q.mapNatTrans ((evaluation J M).map f) at ha
      change H.map (F.map f) ≫ H.map (a j).hom ≫ (Q.mapHomologyIso (ev j)).hom =
        (H.map (a i).hom ≫ (Q.mapHomologyIso (ev i)).hom) ≫ Q.homology.map f
      rw [← Functor.map_comp_assoc, ha, Functor.map_comp, Category.assoc]
      change H.map (a i).hom ≫ ShortComplex.homologyMap _ ≫ _ = _
      rw [Q.homologyMap_mapNatTrans ((evaluation J M).map f)]
      simp [ev, Category.assoc])
  let d := ShortComplex.colimitCocone F
  let e : d.pt ≅ c.pt := (ShortComplex.isColimitColimitCocone F).coconePointUniqueUpToIso hc
  let h : (H.mapCocone d).pt ≅ colimit Q.homology := Q.mapHomologyIso L
  let dH := (Cocone.precompose comparison.hom).obj (colimit.cocone Q.homology)
  have hdH : IsColimit dH := (IsColimit.precomposeHomEquiv comparison _).2 (colimit.isColimit _)
  have hd : IsColimit (H.mapCocone d) := by
    refine IsColimit.ofIsoColimit hdH (Cocone.ext h.symm (fun j ↦ ?_))
    have hl : d.ι.app j = (a j).hom ≫ Q.mapNatTrans (colim.ι j) := by
      ext <;> simp [d, ShortComplex.colimitCocone, a, E, Q, ev] <;> rfl
    change (comparison.hom.app j ≫ colimit.ι Q.homology j) ≫ h.inv = H.map (d.ι.app j)
    rw [hl, H.map_comp]
    change _ = H.map (a j).hom ≫ ShortComplex.homologyMap _
    rw [Q.homologyMap_mapNatTrans (colim.ι j)]
    simp [comparison, h, ev, L, Category.assoc]
  refine IsColimit.ofIsoColimit hd (Cocone.ext (H.mapIso e) (fun j ↦ ?_))
  change H.map (d.ι.app j) ≫ H.map e.hom = H.map (c.ι.app j)
  rw [← H.map_comp, IsColimit.comp_coconePointUniqueUpToIso_hom]

private def integralHomologyColimit {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ TopCat.{u}} (c : Cocone F) (hc : IsColimit (TopCat.toSSet.mapCocone c)) (k : ℤ) :
    IsColimit ((integralHomology k).mapCocone c) := by
  let M := ModuleCat.{u} ℤ
  let s := ComplexShape.down ℤ
  let d := integralChains.mapCocone c
  let hd := integralChainsColimit c hc
  exact shortComplexHomologyColimit
    (ShortComplex.isColimitOfIsColimitπ
      ((HomologicalComplex.shortComplexFunctor M s k).mapCocone d)
      (isColimitOfPreserves (HomologicalComplex.eval M s (s.prev k)) hd)
      (isColimitOfPreserves (HomologicalComplex.eval M s k) hd)
      (isColimitOfPreserves (HomologicalComplex.eval M s (s.next k)) hd))

/-- The first row and completion induce the degreewise integral homology colimits. -/
theorem filteredBarHomology : FilteredBarHomologySpec.filteredBarHomology.{u} := by
  intro J _ _ F c hc hm k
  constructor
  · exact ⟨integralHomologyColimit (firstRow.mapCocone c)
      (singularColimit _ (firstRow_leg_injective c hm)
        (fun _ _ _ p ↦ firstRow_lift c hc p)) k⟩
  · exact ⟨integralHomologyColimit (completion.mapCocone c)
      (singularColimit _ (completion_leg_injective c hm)
        (fun _ _ _ p ↦ completion_lift c hc hm p)) k⟩

end KTheoryFoundations.FilteredBarHomology
