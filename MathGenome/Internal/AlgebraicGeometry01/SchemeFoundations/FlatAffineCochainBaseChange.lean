import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatAffineCochainBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OpenDirectImageMate
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Square
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.ScalarExtensionTransport
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.MayerVietoris
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

set_option linter.style.haveILetI false
set_option maxHeartbeats 1100000

universe u
noncomputable section

namespace SchemeFoundations.FlatAffineCochainBaseChange

open Specs.SchemeFoundations.FlatAffineCochainBaseChange (flatBaseChangeType)
open AdvancedHomologicalAlgebra.CechToCohomology
  (natResolutionPlus natResolutionPlusι mapExtendIso mapExtendIso_hom_f mapExtendXIso)
open HomologicalComplex

abbrev modelOfInjectiveResolution :=
  @Specs.SchemeFoundations.FlatAffineCochainBaseChange.modelOfInjectiveResolution

abbrev extendResolutionMap :=
  @Specs.SchemeFoundations.FlatAffineCochainBaseChange.extendResolutionMap

abbrev flatUnitModelOfResolutionMap :=
  @Specs.SchemeFoundations.FlatAffineCochainBaseChange.flatUnitModelOfResolutionMap

section FiniteAffineCover

/-- A compact open in a quasi-separated scheme is obtained from the empty
open by adjoining affine opens, with compact intersections at every step. -/
private theorem compactOpenInduction {X : Scheme.{u}} [QuasiSeparatedSpace X] (P : X.Opens → Prop)
    (empty : P ⊥)
    (step : ∀ {U V : X.Opens}, IsAffineOpen U → IsCompact (V : Set X) →
      IsCompact ((U ⊓ V : X.Opens) : Set X) → P V → P (U ⊔ V))
    (W : X.Opens) (hW : IsCompact (W : Set X)) : P W := by
  classical
  have hB : Opens.IsBasis (Set.range fun U : X.affineOpens => U.1) := by
    convert X.isBasis_affineOpens using 1
    ext U
    exact ⟨fun ⟨V, hV⟩ => hV ▸ V.2, fun hU => ⟨⟨U, hU⟩, rfl⟩⟩
  obtain ⟨ι, hι, U, hU⟩ := hB.exists_iSup_eq_of_isCompact W hW
  letI := Fintype.ofFinite ι
  let A (i : ι) : X.Opens := (U i).1
  have aux (s : Finset ι) :
      IsCompact ((s.sup A : X.Opens) : Set X) ∧ P (s.sup A) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨isCompact_empty, empty⟩
    | @insert i s hi ih =>
      rw [Finset.sup_insert]
      exact ⟨(U i).2.isCompact.union ih.1,
        step (U i).2 ih.1
          (QuasiSeparatedSpace.inter_isCompact _ _ (U i).1.isOpen (U i).2.isCompact
            (s.sup A).isOpen ih.1) ih.2⟩
  change W = ⨆ i, A i at hU
  rw [hU, ← Finset.sup_univ_eq_iSup]
  exact (aux Finset.univ).2

/-- The intersection term of the induction is separated over the base,
because it is an open subscheme of the new affine chart. -/
private theorem separatedInfOfAffine {X S : Scheme.{u}} (f : X ⟶ S)
    {U V : X.Opens} (hU : IsAffineOpen U) :
    IsSeparated ((U ⊓ V : X.Opens).ι ≫ f) := by
  letI : IsAffine U.toScheme := hU
  let j : (U ⊓ V : X.Opens).toScheme ⟶ U.toScheme := X.homOfLE inf_le_left
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (X.homOfLE inf_le_left))
  have : IsSeparated (j ≫ terminal.from U.toScheme) := inferInstance
  rw [terminal.comp_from] at this
  letI : (U ⊓ V : X.Opens).toScheme.IsSeparated := ⟨this⟩
  infer_instance

end FiniteAffineCover

section MayerVietoris

open HomologicalComplex

/-- The five lemma applied at the first term of a map of short exact sequences of cochain
complexes. The two preceding terms are taken in degree `n - 1`, including when `n = 0`. -/
private theorem quasiIsoOfMiddleAndRight {C : Type*} [Category* C] [Abelian C]
    {S T : ShortComplex (CochainComplex C ℤ)} (f : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (h₂ : QuasiIso f.τ₂) (h₃ : QuasiIso f.τ₃) :
    QuasiIso f.τ₁ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let m := n - 1
  have hm : (ComplexShape.up ℤ).Rel m n := by change m + 1 = n; dsimp [m]; omega
  let α := ComposableArrows.δ₀Functor.map (HomologySequence.mapComposableArrows₅ f hS hT m n hm)
  have hexS := (HomologySequence.composableArrows₅_exact hS m n hm).δ₀
  have hexT := (HomologySequence.composableArrows₅_exact hT m n hm).δ₀
  have hm₂ : IsIso (homologyMap f.τ₂ m) := inferInstance
  have hm₃ : IsIso (homologyMap f.τ₃ m) := inferInstance
  have hn₂ : IsIso (homologyMap f.τ₂ n) := inferInstance
  have hn₃ : IsIso (homologyMap f.τ₃ n) := inferInstance
  have h := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hexS hexT α
    (show Epi (homologyMap f.τ₂ m) from inferInstance) hm₃ hn₂
    (show Mono (homologyMap f.τ₃ n) from inferInstance)
  exact h

section Squares

open CategoryTheory.Category

variable {C D : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  [Category* D] [Preadditive D] [HasBinaryBiproducts D]

/-- The short complex of a section square, ordered with the top-right restriction first. -/
private def mayerVietorisRow (s : Square C) : ShortComplex C :=
  ShortComplex.mk (biprod.lift s.f₁₂ s.f₁₃) (biprod.desc s.f₂₄ (-s.f₃₄))
    (by rw [biprod.lift_desc, Preadditive.comp_neg, s.fac, add_neg_cancel])

/-- Maps of section squares give maps of the associated two-open rows. -/
@[simps]
private def mayerVietorisRowMap {s t : Square C} (k : s ⟶ t) :
    mayerVietorisRow s ⟶ mayerVietorisRow t where
  τ₁ := k.τ₁
  τ₂ := biprod.map k.τ₂ k.τ₃
  τ₃ := k.τ₄
  comm₁₂ := by
    apply biprod.hom_ext <;> simp [mayerVietorisRow, assoc]
  comm₂₃ := by
    apply biprod.hom_ext' <;> simp [mayerVietorisRow, Preadditive.comp_neg,
      Preadditive.neg_comp]

private def mayerVietorisRowFunctor : Square C ⥤ ShortComplex C where
  obj := mayerVietorisRow
  map := fun k => mayerVietorisRowMap k
  map_id s := by
    apply ShortComplex.Hom.ext
    · rfl
    · change biprod.map (𝟙 s.X₂) (𝟙 s.X₃) = 𝟙 (s.X₂ ⊞ s.X₃)
      apply biprod.hom_ext <;> simp
    · rfl
  map_comp k l := by
    apply ShortComplex.Hom.ext
    · rfl
    · change biprod.map (k.τ₂ ≫ l.τ₂) (k.τ₃ ≫ l.τ₃) =
        biprod.map k.τ₂ k.τ₃ ≫ biprod.map l.τ₂ l.τ₃
      apply biprod.hom_ext <;> simp
    · rfl

/-- Identification of a row mapped by an additive functor with the row of the mapped square. -/
private def mayerVietorisRowMapIso (E : C ⥤ D) [E.Additive] (s : Square C) :
    (mayerVietorisRow s).map E ≅ mayerVietorisRow ((Functor.mapSquare E).obj s) := by
  letI := preservesBinaryBiproducts_of_preservesBiproducts E
  refine ShortComplex.isoMk (Iso.refl _) (E.mapBiprod _ _) (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ biprod.lift (E.map s.f₁₂) (E.map s.f₁₃) =
      E.map (biprod.lift s.f₁₂ s.f₁₃) ≫ (E.mapBiprod s.X₂ s.X₃).hom
    rw [id_comp, biprod.map_lift_mapBiprod]
  · change (E.mapBiprod s.X₂ s.X₃).hom ≫ biprod.desc (E.map s.f₂₄) (-E.map s.f₃₄) =
      E.map (biprod.desc s.f₂₄ (-s.f₃₄)) ≫ 𝟙 _
    rw [comp_id, ← E.map_neg, biprod.mapBiprod_hom_desc]

/-- Take the adjoints of the four component maps of a square simultaneously. -/
@[simps]
private def adjointMapOfSquares {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {s : Square C} {t : Square D} (k : s ⟶ (R.mapSquare.obj t)) :
    L.mapSquare.obj s ⟶ t where
  τ₁ := (adj.homEquiv _ _).symm k.τ₁
  τ₂ := (adj.homEquiv _ _).symm k.τ₂
  τ₃ := (adj.homEquiv _ _).symm k.τ₃
  τ₄ := (adj.homEquiv _ _).symm k.τ₄
  comm₁₂ := (adj.homEquiv_naturality_left_symm s.f₁₂ k.τ₂).symm.trans <|
    (congrArg (adj.homEquiv _ _).symm k.comm₁₂).trans
      (adj.homEquiv_naturality_right_symm k.τ₁ t.f₁₂)
  comm₁₃ := (adj.homEquiv_naturality_left_symm s.f₁₃ k.τ₃).symm.trans <|
    (congrArg (adj.homEquiv _ _).symm k.comm₁₃).trans
      (adj.homEquiv_naturality_right_symm k.τ₁ t.f₁₃)
  comm₂₄ := (adj.homEquiv_naturality_left_symm s.f₂₄ k.τ₄).symm.trans <|
    (congrArg (adj.homEquiv _ _).symm k.comm₂₄).trans
      (adj.homEquiv_naturality_right_symm k.τ₂ t.f₂₄)
  comm₃₄ := (adj.homEquiv_naturality_left_symm s.f₃₄ k.τ₄).symm.trans <|
    (congrArg (adj.homEquiv _ _).symm k.comm₃₄).trans
      (adj.homEquiv_naturality_right_symm k.τ₃ t.f₃₄)

end Squares
private theorem shortExactMapCochains {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] (E : C ⥤ D) [E.Additive]
    [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact) :
    (S.map (E.mapHomologicalComplex (.up ℤ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n).map_of_exact E

private theorem quasiIsoBiprodMap {C : Type*} [Category* C] [Abelian C]
    {I J K L : CochainComplex C ℤ} (a : I ⟶ K) (b : J ⟶ L)
    [QuasiIso a] [QuasiIso b] : QuasiIso (biprod.map a b) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := homologyFunctor C (.up ℤ) n
  change IsIso (H.map (biprod.map a b))
  letI := preservesBinaryBiproducts_of_preservesBiproducts H
  have h : H.map (biprod.map a b) ≫ (H.mapBiprod K L).hom =
      (H.mapBiprod I J).hom ≫ biprod.map (H.map a) (H.map b) := by
    apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.map_fst, biprod.map_snd, Functor.mapBiprod_hom,
        biprod.lift_fst_assoc, biprod.lift_snd_assoc, biprod.lift_fst, biprod.lift_snd,
        ← Functor.map_comp]
  haveI : IsIso (H.map a) := inferInstanceAs (IsIso (homologyMap a n))
  haveI : IsIso (H.map b) := inferInstanceAs (IsIso (homologyMap b n))
  haveI : IsIso (biprod.map (H.map a) (H.map b)) :=
    (biprod.mapIso (asIso (H.map a)) (asIso (H.map b))).isIso_hom
  exact IsIso.of_isIso_fac_right h

/-- An exact additive functor applied termwise gives the Mayer–Vietoris
induction step for cochain comparisons with a second coefficient category. -/
private theorem quasiIsoOfMayerVietoris {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] (E : C ⥤ D) [E.Additive]
    [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    {s : Square (CochainComplex C ℤ)} {t : Square (CochainComplex D ℤ)}
    (a : (E.mapHomologicalComplex (.up ℤ)).mapSquare.obj s ⟶ t)
    (hs : (mayerVietorisRow s).ShortExact) (ht : (mayerVietorisRow t).ShortExact)
    (h₂ : QuasiIso a.τ₂) (h₃ : QuasiIso a.τ₃) (h₄ : QuasiIso a.τ₄) :
    QuasiIso a.τ₁ := by
  let e := mayerVietorisRowMapIso (E.mapHomologicalComplex (.up ℤ)) s
  have h := ShortComplex.shortExact_of_iso e (shortExactMapCochains E _ hs)
  exact quasiIsoOfMiddleAndRight (mayerVietorisRowMap a) h ht
    (quasiIsoBiprodMap a.τ₂ a.τ₃) h₄

section HomologyAdjunction

open CategoryTheory.Category ShortComplex

variable {C D E : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [Category* E] [Abelian E]

set_option backward.isDefEq.respectTransparency false in
private theorem homologyπ_mapIso (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    (S : ShortComplex C) :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let d := S.homologyData.left
  have hc : (d.map F).cyclesIso.hom = (S.mapCyclesIso F).hom ≫ F.map d.cyclesIso.hom := by
    rw [d.mapCyclesIso_eq F]
    simp [← F.map_comp]
    exact (comp_id ((d.map F).cyclesIso.hom)).symm
  have hd : d.cyclesIso.hom ≫ d.π ≫ d.homologyIso.inv = S.homologyπ := by
    rw [← assoc, ← d.homologyπ_comp_homologyIso_hom, assoc, Iso.hom_inv_id, comp_id]
  rw [d.mapHomologyIso_eq F]
  change (S.map F).homologyπ ≫ ((d.map F).homologyIso.hom ≫ F.map d.homologyIso.inv) = _
  rw [← assoc, (d.map F).homologyπ_comp_homologyIso_hom, hc]
  change (((S.mapCyclesIso F).hom ≫ F.map d.cyclesIso.hom) ≫
      F.map d.π) ≫ F.map d.homologyIso.inv = _
  simp only [assoc, ← F.map_comp, hd]

private theorem mapCyclesIso_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (S : ShortComplex C) :
    ((S.map F).mapCyclesIso G).hom ≫ G.map (S.mapCyclesIso F).hom =
      (S.mapCyclesIso (F ⋙ G)).hom := by
  apply (cancel_mono ((F ⋙ G).map S.iCycles)).mp
  change (_ ≫ _) ≫ G.map (F.map S.iCycles) = _ ≫ _
  rw [assoc, ← G.map_comp, mapCyclesIso_hom_iCycles, mapCyclesIso_hom_iCycles]
  exact (mapCyclesIso_hom_iCycles S (F ⋙ G)).symm

private theorem mapHomologyIso_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (S : ShortComplex C) :
    ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom =
      (S.mapHomologyIso (F ⋙ G)).hom := by
  apply (cancel_epi ((S.map F).map G).homologyπ).mp
  rw [← assoc, homologyπ_mapIso G, assoc, ← G.map_comp, homologyπ_mapIso F,
    G.map_comp, ← assoc, mapCyclesIso_comp]
  exact (homologyπ_mapIso (F ⋙ G) S).symm

private theorem mapHomologyIso_id (S : ShortComplex C) :
    (S.mapHomologyIso (𝟭 C)).hom = 𝟙 S.homology := by
  have h : (S.mapCyclesIso (𝟭 C)).hom = 𝟙 S.cycles := by
    apply (cancel_mono S.iCycles).mp
    exact (mapCyclesIso_hom_iCycles S (𝟭 C)).trans (id_comp _).symm
  apply (cancel_epi S.homologyπ).mp
  refine (homologyπ_mapIso (𝟭 C) S).trans ?_
  rw [h]
  change 𝟙 S.cycles ≫ S.homologyπ = S.homologyπ ≫ 𝟙 S.homology
  rw [id_comp, comp_id]

private theorem mapHomologyIso_id_inv (S : ShortComplex C) :
    (S.mapHomologyIso (𝟭 C)).inv = 𝟙 S.homology := by
  rw [← cancel_mono (S.mapHomologyIso (𝟭 C)).hom, Iso.inv_hom_id, mapHomologyIso_id]
  exact (comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Taking cohomology of a cochain adjoint agrees with adjoining the induced
map on cohomology under the original adjunction. -/
theorem adjointHomologyMap {ι : Type*} {c : ComplexShape ι} {L : C ⥤ D} {R : D ⥤ C}
    [L.PreservesZeroMorphisms] [R.PreservesZeroMorphisms]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (adj : L ⊣ R) {K : HomologicalComplex C c} {J : HomologicalComplex D c}
    (k : K ⟶ (R.mapHomologicalComplex c).obj J) (n : ι) :
    ((K.sc n).mapHomologyIso L).inv ≫ homologyMap
        ((L.mapHomologicalComplex c).map k ≫ (adj.counit.mapHomologicalComplex c).app J) n =
      (adj.homEquiv _ _).symm (homologyMap k n ≫ ((J.sc n).mapHomologyIso R).hom) := by
  let S := K.sc n
  let T := J.sc n
  let g : S ⟶ T.map R := (shortComplexFunctor C c n).map k
  change (S.mapHomologyIso L).inv ≫ _ =
    L.map (ShortComplex.homologyMap g ≫ (T.mapHomologyIso R).hom) ≫ adj.counit.app T.homology
  have hc : homologyMap
      ((L.mapHomologicalComplex c).map k ≫ (adj.counit.mapHomologicalComplex c).app J) n =
      ShortComplex.homologyMap (L.mapShortComplex.map g ≫ T.mapNatTrans adj.counit) := rfl
  rw [hc, ShortComplex.homologyMap_comp, ShortComplex.homologyMap_mapNatTrans T adj.counit,
    mapHomologyIso_id_inv, ← mapHomologyIso_comp R L]
  simp only [assoc, mapHomologyIso_hom_naturality_assoc, Iso.inv_hom_id_assoc]
  let c : L.obj (R.obj T.homology) ⟶ T.homology := adj.counit.app T.homology
  change L.map (ShortComplex.homologyMap g) ≫ L.map (T.mapHomologyIso R).hom ≫
    c ≫ 𝟙 T.homology = L.map (ShortComplex.homologyMap g ≫ (T.mapHomologyIso R).hom) ≫ c
  simp only [comp_id, L.map_comp, assoc]

end HomologyAdjunction

section AffineSections

open Opposite CategoryTheory.Category
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open AdvancedHomologicalAlgebra.MayerVietorisData (res sectionsFunctor)

private abbrev baseSectionRingMap {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) (U : X.Opens) : A ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top

private abbrev affineSections {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) (U : X.Opens) : X.Modules ⥤ ModuleCat.{u} A :=
  sections U ⋙ baseScalars p U

private theorem baseSectionRingMap_restrict {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) {U V : X.Opens} (h : V ≤ U) :
    baseSectionRingMap p U ≫ X.presheaf.map (homOfLE h).op = baseSectionRingMap p V := by
  rw [assoc]
  exact congrArg (fun z => (Scheme.ΓSpecIso A).inv ≫ z)
    (p.appLE_map (U := ⊤) (V := U) (V' := V) le_top (homOfLE h).op)

/-- Restrict sections on the source with their affine base-ring action. -/
private def affineSectionsRestriction {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) {U V : X.Opens} (h : V ≤ U) : affineSections p U ⟶ affineSections p V where
  app M := ModuleCat.ofHom (X := (affineSections p U).obj M) (Y := (affineSections p V).obj M)
    { toFun := M.val.map (homOfLE h).op
      map_add' := map_add _
      map_smul' r x := by
        change M.val.map (homOfLE h).op ((show X.ringCatSheaf.obj.obj (op U) from (baseSectionRingMap p U) r) •
          (show M.val.obj (op U) from x)) =
          (show X.ringCatSheaf.obj.obj (op V) from (baseSectionRingMap p V) r) • (M.val.map (homOfLE h).op (show M.val.obj (op U) from x) :
            M.val.obj (op V))
        rw [M.val.map_smul]
        congr 1
        exact congrArg (fun z : A ⟶ Γ(X, V) => z r) (baseSectionRingMap_restrict p h) }
  naturality _ _ k := by
    apply ModuleCat.hom_ext
    ext x
    exact (PresheafOfModules.naturality_apply k.val (homOfLE h).op x).symm

@[reassoc, simp]
private theorem affineSectionsRestriction_comp {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) :
    affineSectionsRestriction p h ≫ affineSectionsRestriction p k =
      affineSectionsRestriction p (k.trans h) := by
  apply NatTrans.ext
  funext M
  apply ModuleCat.hom_ext
  ext x
  exact (M.val.map_comp_apply (homOfLE h).op (homOfLE k).op x).symm

private abbrev affineCochains {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (W : X.Opens) := (affineSections p W).mapHomologicalComplex (ComplexShape.up ℤ)

private abbrev affineCochainsRestriction {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) {U V : X.Opens} (h : V ≤ U) :=
  (affineSectionsRestriction p h).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The Mayer–Vietoris square of affine-linear section complexes of an ambient model. -/
private def affineCochainsSquare {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (U V : X.Opens) (I : CochainComplex X.Modules ℤ) :
    Square (CochainComplex (ModuleCat.{u} A) ℤ) where
  X₁ := (affineCochains p (U ⊔ V)).obj I
  X₂ := (affineCochains p U).obj I
  X₃ := (affineCochains p V).obj I
  X₄ := (affineCochains p (U ⊓ V)).obj I
  f₁₂ := (affineCochainsRestriction p le_sup_left).app I
  f₁₃ := (affineCochainsRestriction p le_sup_right).app I
  f₂₄ := (affineCochainsRestriction p inf_le_left).app I
  f₃₄ := (affineCochainsRestriction p inf_le_right).app I
  fac := by
    apply Hom.ext
    funext n
    change (affineSectionsRestriction p (show U ≤ U ⊔ V from le_sup_left)).app (I.X n) ≫
      (affineSectionsRestriction p (show U ⊓ V ≤ U from inf_le_left)).app (I.X n) =
        (affineSectionsRestriction p (show V ≤ U ⊔ V from le_sup_right)).app (I.X n) ≫
        (affineSectionsRestriction p (show U ⊓ V ≤ V from inf_le_right)).app (I.X n)
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, affineSectionsRestriction_comp,
      affineSectionsRestriction_comp]

private def sectionRingCochainsSquare {X : Scheme.{u}}
    (U V : X.Opens) (I : CochainComplex X.Modules ℤ) :
    Square (CochainComplex (ModuleCat.{u} Γ(X, U ⊔ V)) ℤ) where
  X₁ := ((sectionsFunctor X.ringCatSheaf (U ⊔ V) (U ⊔ V) le_rfl).mapHomologicalComplex
    (.up ℤ)).obj I
  X₂ := ((sectionsFunctor X.ringCatSheaf (U ⊔ V) U le_sup_left).mapHomologicalComplex
    (.up ℤ)).obj I
  X₃ := ((sectionsFunctor X.ringCatSheaf (U ⊔ V) V le_sup_right).mapHomologicalComplex
    (.up ℤ)).obj I
  X₄ := ((sectionsFunctor X.ringCatSheaf (U ⊔ V) (U ⊓ V)
    (inf_le_left.trans le_sup_left)).mapHomologicalComplex (.up ℤ)).obj I
  f₁₂ := ((res X.ringCatSheaf (U ⊔ V) _ U le_rfl le_sup_left le_sup_left).mapHomologicalComplex (.up ℤ)).app I
  f₁₃ := ((res X.ringCatSheaf (U ⊔ V) _ V le_rfl le_sup_right le_sup_right).mapHomologicalComplex (.up ℤ)).app I
  f₂₄ := ((res X.ringCatSheaf (U ⊔ V) U _ le_sup_left
    (inf_le_left.trans le_sup_left) inf_le_left).mapHomologicalComplex (.up ℤ)).app I
  f₃₄ := ((res X.ringCatSheaf (U ⊔ V) V _ le_sup_right
    (inf_le_left.trans le_sup_left) inf_le_right).mapHomologicalComplex (.up ℤ)).app I
  fac := by
    apply Hom.ext
    funext n
    exact (AdvancedHomologicalAlgebra.MayerVietorisData.res_comp X.ringCatSheaf
      (U ⊔ V) (U ⊔ V) U (U ⊓ V) le_rfl le_sup_left _ le_sup_left inf_le_left (I.X n)).trans
      (AdvancedHomologicalAlgebra.MayerVietorisData.res_comp X.ringCatSheaf
        (U ⊔ V) (U ⊔ V) V (U ⊓ V) le_rfl le_sup_right _ le_sup_right inf_le_right (I.X n)).symm

private def affineSectionsViaUnionIso {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) {U V : X.Opens} (h : V ≤ U) :
    sectionsFunctor X.ringCatSheaf U V h ⋙ baseScalars p U ≅ affineSections p V :=
  (Functor.associator _ _ _ ) ≪≫ Functor.isoWhiskerLeft (sections V)
    (ModuleCat.restrictScalarsComp' _ _ _
      (congrArg CommRingCat.Hom.hom (baseSectionRingMap_restrict p h).symm)).symm

private def affineCochainsViaUnionIso {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) {U V : X.Opens} (h : V ≤ U) (I : CochainComplex X.Modules ℤ) :
    ((baseScalars p U).mapHomologicalComplex (.up ℤ)).obj
      (((sectionsFunctor X.ringCatSheaf U V h).mapHomologicalComplex (.up ℤ)).obj I) ≅
        (affineCochains p V).obj I := by
  let α := affineSectionsViaUnionIso p h
  refine HomologicalComplex.Hom.isoOfComponents (fun n => α.app (I.X n)) ?_
  intro i j _
  exact (α.hom.naturality (I.d i j)).symm

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private def sectionRingCochainsSquareIso {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) (U V : X.Opens) (I : CochainComplex X.Modules ℤ) :
    ((baseScalars p (U ⊔ V)).mapHomologicalComplex (.up ℤ)).mapSquare.obj
      (sectionRingCochainsSquare U V I) ≅ affineCochainsSquare p U V I := by
  refine Square.isoMk
    (affineCochainsViaUnionIso p le_rfl I)
    (affineCochainsViaUnionIso p le_sup_left I)
    (affineCochainsViaUnionIso p le_sup_right I)
    (affineCochainsViaUnionIso p (inf_le_left.trans le_sup_left) I) ?_ ?_ ?_ ?_
  all_goals
    apply Hom.ext
    funext n
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- The two-open row of section complexes is short exact on a termwise injective
model. The scalars have been restricted from the union to the affine base. -/
private theorem affineCochainsRowShortExact {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) (U V : X.Opens) (I : CochainComplex X.Modules ℤ)
    (hI : ∀ n, Injective (I.X n)) :
    (mayerVietorisRow (affineCochainsSquare p U V I)).ShortExact := by
  let F := baseScalars p (U ⊔ V)
  let s := sectionRingCochainsSquare U V I
  have hs : (mayerVietorisRow s).ShortExact :=
    AdvancedHomologicalAlgebra.MayerVietoris.complexesExact X.ringCatSheaf U V I hI
  have hF := shortExactMapCochains F _ hs
  let e := mayerVietorisRowMapIso (F.mapHomologicalComplex (.up ℤ)) s
  let d := sectionRingCochainsSquareIso p U V I
  let e' := mayerVietorisRowFunctor.mapIso d
  exact ShortComplex.shortExact_of_iso (e ≪≫ e') hF

private theorem baseSectionRingMap_over {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (a : Y ⟶ X) (p : X ⟶ Spec A) (r : Y ⟶ Spec B)
    (h : a ≫ p = r ≫ Spec.map φ) (U : X.Opens) :
    baseSectionRingMap p U ≫ a.app U = φ ≫ baseSectionRingMap r (a ⁻¹ᵁ U) := by
  have e : U ≤ p ⁻¹ᵁ (⊤ : (Spec A).Opens) := le_top
  have e' : a ⁻¹ᵁ U ≤ (a ≫ p) ⁻¹ᵁ (⊤ : (Spec A).Opens) := le_top
  have ha : p.appLE ⊤ U e ≫ a.app U = (a ≫ p).appLE ⊤ (a ⁻¹ᵁ U) e' := by
    rw [a.app_eq_appLE]
    exact Scheme.Hom.appLE_comp_appLE a p ⊤ U _ e le_rfl
  change ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U e) ≫ a.app U =
    φ ≫ ((Scheme.ΓSpecIso B).inv ≫ r.appLE ⊤ (a ⁻¹ᵁ U) le_top)
  rw [Category.assoc, ha]
  have hb := congrArg (fun k : Y ⟶ Spec A => k.appLE ⊤ (a ⁻¹ᵁ U) le_top) h
  rw [hb]
  have hc := Scheme.Hom.comp_appLE r (Spec.map φ) ⊤ (a ⁻¹ᵁ U)
    (show a ⁻¹ᵁ U ≤ (r ≫ Spec.map φ) ⁻¹ᵁ (⊤ : (Spec A).Opens) from le_top)
  rw [hc]
  exact (Scheme.ΓSpecIso_inv_naturality_assoc φ
    (r.appLE ⊤ (a ⁻¹ᵁ U) le_top)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Sections on an inverse-image open after pushforward, with the scalar
action transported by the given map of affine bases. -/
private def pushforwardAffineSectionsIso {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (a : Y ⟶ X) (p : X ⟶ Spec A) (r : Y ⟶ Spec B)
    (h : a ≫ p = r ≫ Spec.map φ) (U : X.Opens) :
    Scheme.Modules.pushforward a ⋙ affineSections p U ≅
      affineSections r (a ⁻¹ᵁ U) ⋙ ModuleCat.restrictScalars.{u} φ.hom :=
  NatIso.ofComponents (fun M =>
    (ModuleCat.restrictScalarsComp'App (baseSectionRingMap p U).hom (a.app U).hom
      (baseSectionRingMap p U ≫ a.app U).hom rfl (M.val.obj (op (a ⁻¹ᵁ U)))).symm ≪≫
    ModuleCat.restrictScalarsComp'App φ.hom (baseSectionRingMap r (a ⁻¹ᵁ U)).hom
      (baseSectionRingMap p U ≫ a.app U).hom
      (congrArg CommRingCat.Hom.hom (baseSectionRingMap_over φ a p r h U))
      (M.val.obj (op (a ⁻¹ᵁ U)))) (by
    intro M N k
    apply ModuleCat.hom_ext
    ext x
    rfl)

private abbrev restrictCochains {A B : CommRingCat.{u}} (φ : A ⟶ B) :=
  (ModuleCat.restrictScalars.{u} φ.hom).mapHomologicalComplex (ComplexShape.up ℤ)

private abbrev extendCochains {A B : CommRingCat.{u}} (φ : A ⟶ B) :=
  (ModuleCat.extendScalars.{u,u,u} φ.hom).mapHomologicalComplex (ComplexShape.up ℤ)

private def affineCochainsPushforwardIso {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (a : Y ⟶ X) (p : X ⟶ Spec A) (r : Y ⟶ Spec B)
    (h : a ≫ p = r ≫ Spec.map φ) (U : X.Opens) (J : CochainComplex Y.Modules ℤ) :
    (affineCochains p U).obj
      (((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℤ)).obj J) ≅
      (restrictCochains φ).obj ((affineCochains r (a ⁻¹ᵁ U)).obj J) :=
  (Functor.mapHomologicalComplexCompIso (pushforwardAffineSectionsIso φ a p r h U) (.up ℤ)).app J

private def affineCochainsMap {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (a : Y ⟶ X) (p : X ⟶ Spec A) (r : Y ⟶ Spec B)
    (h : a ≫ p = r ≫ Spec.map φ) {I : CochainComplex X.Modules ℤ}
    {J : CochainComplex Y.Modules ℤ}
    (k : I ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℤ)).obj J)
    (U : X.Opens) :
    (affineCochains p U).obj I ⟶ (restrictCochains φ).obj ((affineCochains r (a ⁻¹ᵁ U)).obj J) :=
  (affineCochains p U).map k ≫ (affineCochainsPushforwardIso φ a p r h U J).hom

set_option backward.isDefEq.respectTransparency false in
private theorem affineCochainsMap_restrict {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (a : Y ⟶ X) (p : X ⟶ Spec A) (r : Y ⟶ Spec B)
    (h : a ≫ p = r ≫ Spec.map φ) {I : CochainComplex X.Modules ℤ}
    {J : CochainComplex Y.Modules ℤ}
    (k : I ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℤ)).obj J)
    {U V : X.Opens} (hVU : V ≤ U) :
    (affineCochainsRestriction p hVU).app I ≫ affineCochainsMap φ a p r h k V =
      affineCochainsMap φ a p r h k U ≫ (restrictCochains φ).map
        ((affineCochainsRestriction r (show a ⁻¹ᵁ V ≤ a ⁻¹ᵁ U from fun _ hx => hVU hx)).app J) := by
  apply Hom.ext
  funext n
  apply ModuleCat.hom_ext
  ext x
  exact PresheafOfModules.naturality_apply (k.f n).val (homOfLE hVU).op x

/-- A single cochain lift into the pushed-forward target complex gives the
four restriction-compatible maps for the Mayer–Vietoris comparison. -/
private def affineCochainsSquareMap {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (a : Y ⟶ X) (p : X ⟶ Spec A) (r : Y ⟶ Spec B)
    (h : a ≫ p = r ≫ Spec.map φ) (U V : X.Opens)
    {I : CochainComplex X.Modules ℤ} {J : CochainComplex Y.Modules ℤ}
    (k : I ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℤ)).obj J) :
    affineCochainsSquare p U V I ⟶
      (restrictCochains φ).mapSquare.obj (affineCochainsSquare r (a ⁻¹ᵁ U) (a ⁻¹ᵁ V) J) where
  τ₁ := affineCochainsMap φ a p r h k (U ⊔ V)
  τ₂ := affineCochainsMap φ a p r h k U
  τ₃ := affineCochainsMap φ a p r h k V
  τ₄ := affineCochainsMap φ a p r h k (U ⊓ V)
  comm₁₂ := affineCochainsMap_restrict φ a p r h k le_sup_left
  comm₁₃ := affineCochainsMap_restrict φ a p r h k le_sup_right
  comm₂₄ := affineCochainsMap_restrict φ a p r h k inf_le_left
  comm₃₄ := affineCochainsMap_restrict φ a p r h k inf_le_right

private def affineCochainsAdjunction {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    extendCochains φ ⊣ restrictCochains φ :=
  Specs.DerivedFormalization.ScalarExtensionTransport.cochainAdjunction
    (ModuleCat.extendRestrictScalarsAdj φ.hom)

/-- On sections over an open, the adjoint of the map induced by the
cochain lift uses actual degreewise extension of the base ring. -/
private def affineCochainsComparison {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (a : Y ⟶ X) (p : X ⟶ Spec A) (r : Y ⟶ Spec B)
    (h : a ≫ p = r ≫ Spec.map φ) {I : CochainComplex X.Modules ℤ}
    {J : CochainComplex Y.Modules ℤ}
    (k : I ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℤ)).obj J)
    (U : X.Opens) :
    (extendCochains φ).obj ((affineCochains p U).obj I) ⟶
      (affineCochains r (a ⁻¹ᵁ U)).obj J :=
  ((affineCochainsAdjunction φ).homEquiv _ _).symm (affineCochainsMap φ a p r h k U)

private theorem isZeroAffineCochainsBot {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) (I : CochainComplex X.Modules ℤ) :
    IsZero ((affineCochains p ⊥).obj I) := by
  rw [IsZero.iff_id_eq_zero]
  apply Hom.ext
  funext n
  change 𝟙 ((affineSections p ⊥).obj (I.X n)) = 0
  let F := (SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj (I.X n)
  have hS : IsZero (F.obj.obj (op (⊥ : X.Opens))) :=
    (TopCat.Sheaf.isTerminalOfEmpty F).isZero
  have hM : IsZero ((affineSections p ⊥).obj (I.X n)) :=
    ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp hS)
  exact (IsZero.iff_id_eq_zero _).mp hM

/-- The finite-cover induction on the actual section complexes. The last hypothesis
supplies the separated calculation on each compact separated open of the source. -/
private theorem affineCochainsComparisonOfSeparatedOpens {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    [QuasiSeparatedSpace X] (φ : A ⟶ B) (hφ : φ.hom.Flat) (a : Y ⟶ X)
    (p : X ⟶ Spec A) (r : Y ⟶ Spec B) (h : a ≫ p = r ≫ Spec.map φ)
    {I : CochainComplex X.Modules ℤ} {J : CochainComplex Y.Modules ℤ}
    (k : I ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℤ)).obj J)
    (hI : ∀ n, Injective (I.X n)) (hJ : ∀ n, Injective (J.X n))
    (separated : ∀ W : X.Opens, IsCompact (W : Set X) → IsSeparated (W.ι ≫ p) →
      QuasiIso (affineCochainsComparison φ a p r h k W))
    (W : X.Opens) (hW : IsCompact (W : Set X)) :
    QuasiIso (affineCochainsComparison φ a p r h k W) := by
  let E := ModuleCat.extendScalars.{u,u,u} φ.hom
  let adj : E ⊣ ModuleCat.restrictScalars.{u} φ.hom := ModuleCat.extendRestrictScalarsAdj φ.hom
  letI : E.IsLeftAdjoint := adj.isLeftAdjoint
  letI : E.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint E
  letI : PreservesColimitsOfSize.{0,0} E := adj.leftAdjoint_preservesColimits
  letI : PreservesBinaryBiproducts E := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
  letI : E.Additive := Functor.additive_of_preservesBinaryBiproducts E
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} φ.hom) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  refine compactOpenInduction (fun D => QuasiIso (affineCochainsComparison φ a p r h k D))
    ?_ ?_ W hW
  · have hs := (extendCochains φ).map_isZero (isZeroAffineCochainsBot p I)
    have ht : IsZero ((affineCochains r (a ⁻¹ᵁ (⊥ : X.Opens))).obj J) := isZeroAffineCochainsBot r J
    have e := hs.iso ht
    have he : affineCochainsComparison φ a p r h k ⊥ = e.hom := hs.eq_of_src _ _
    rw [he]
    infer_instance
  · intro U V hU hV hUV ih
    letI : IsAffine U.toScheme := hU
    let m := adjointMapOfSquares (affineCochainsAdjunction φ)
      (affineCochainsSquareMap φ a p r h U V k)
    exact quasiIsoOfMayerVietoris E m
      (affineCochainsRowShortExact p U V I hI)
      (affineCochainsRowShortExact r (a ⁻¹ᵁ U) (a ⁻¹ᵁ V) J hJ)
      (separated U hU.isCompact inferInstance) ih
      (separated (U ⊓ V) hUV (separatedInfOfAffine p hU))

end AffineSections
end MayerVietoris

section ExtendResolution

attribute [local instance] HasDerivedCategory.standard

open CategoryTheory.Category

/-- An exact additive functor preserving injectives takes ordinary injective
resolutions to ordinary injective resolutions. -/
private def mapInjectiveResolution {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] {M : C} (I : InjectiveResolution M)
    (hI : ∀ n, Injective (F.obj (I.cocomplex.X n))) : InjectiveResolution (F.obj M) where
  cocomplex := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  injective := hI
  ι := (singleMapHomologicalComplex F (.up ℕ) 0).inv.app M ≫
    (F.mapHomologicalComplex (.up ℕ)).map I.ι
  quasiIso := by infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem mapExtendIsoNatTrans {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] (t : F ⟶ G) (K : CochainComplex C ℕ) :
    (t.mapHomologicalComplex (.up ℤ)).app (K.extend ComplexShape.embeddingUpNat) ≫
        (mapExtendIso G K ComplexShape.embeddingUpNat).hom =
      (mapExtendIso F K ComplexShape.embeddingUpNat).hom ≫
        extendMap ((t.mapHomologicalComplex (.up ℕ)).app K) ComplexShape.embeddingUpNat := by
  apply Hom.ext
  funext i
  let o := ComplexShape.embeddingUpNat.r i
  change t.app (extend.X K o) ≫ (mapExtendXIso G K o).hom =
    (mapExtendXIso F K o).hom ≫ extend.mapX ((t.mapHomologicalComplex (.up ℕ)).app K) o
  cases o
  · exact (isZero_zero D).eq_of_tgt _ _
  · simp [mapExtendXIso, extend.mapX, extend.X]

set_option backward.isDefEq.respectTransparency false in
private theorem mapExtendIsoCompose {C D E : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] [Category* E] [Abelian E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] (K : CochainComplex C ℕ) :
    (G.mapHomologicalComplex (.up ℤ)).map (mapExtendIso F K ComplexShape.embeddingUpNat).hom ≫
      (mapExtendIso G ((F.mapHomologicalComplex (.up ℕ)).obj K) ComplexShape.embeddingUpNat).hom =
        (mapExtendIso (F ⋙ G) K ComplexShape.embeddingUpNat).hom := by
  apply Hom.ext
  funext i
  let o := ComplexShape.embeddingUpNat.r i
  change G.map (mapExtendXIso F K o).hom ≫
      (mapExtendXIso G ((F.mapHomologicalComplex (.up ℕ)).obj K) o).hom =
        (mapExtendXIso (F ⋙ G) K o).hom
  cases o
  · exact (isZero_zero E).eq_of_tgt _ _
  · simp [mapExtendXIso]

set_option backward.isDefEq.respectTransparency false in
/-- Extending a lift by zero commutes with applying the section functor and
then the termwise comparison. -/
theorem extendResolutionMap_naturality
    {C D E : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] [Abelian D] [Category* E] [Abelian E]
    (P : D ⥤ C) (F : C ⥤ E) (G : D ⥤ E) [P.Additive] [F.Additive] [G.Additive]
    (t : P ⋙ F ⟶ G) {I : CochainComplex C ℕ} {J : CochainComplex D ℕ}
    (l : I ⟶ (P.mapHomologicalComplex (.up ℕ)).obj J) :
    ((F.mapHomologicalComplex (.up ℤ)).map (extendResolutionMap P l) ≫
        (t.mapHomologicalComplex (.up ℤ)).app (J.extend ComplexShape.embeddingUpNat)) ≫
        (mapExtendIso G J ComplexShape.embeddingUpNat).hom =
      (mapExtendIso F I ComplexShape.embeddingUpNat).hom ≫
        extendMap ((F.mapHomologicalComplex (.up ℕ)).map l ≫
          (t.mapHomologicalComplex (.up ℕ)).app J) ComplexShape.embeddingUpNat := by
  let e := ComplexShape.embeddingUpNat
  let Fz := F.mapHomologicalComplex (.up ℤ)
  let Fn := F.mapHomologicalComplex (.up ℕ)
  let tZ := (t.mapHomologicalComplex (.up ℤ)).app (J.extend e)
  let tN := (t.mapHomologicalComplex (.up ℕ)).app J
  let α := mapExtendIso P J e
  let β := mapExtendIso F ((P.mapHomologicalComplex (.up ℕ)).obj J) e
  let γ := mapExtendIso (P ⋙ F) J e
  have ht : tZ ≫ (mapExtendIso G J e).hom = γ.hom ≫ extendMap tN e :=
    mapExtendIsoNatTrans t J
  have hγ : Fz.map α.hom ≫ β.hom = γ.hom := mapExtendIsoCompose P F J
  have hα : Fz.map α.inv ≫ γ.hom = β.hom := by
    rw [← hγ, ← Fz.map_comp_assoc, α.inv_hom_id, Fz.map_id, id_comp]
  change (Fz.map (extendMap l e ≫ α.inv) ≫ tZ) ≫ (mapExtendIso G J e).hom =
    (mapExtendIso F I e).hom ≫ extendMap (Fn.map l ≫ tN) e
  rw [Fz.map_comp, assoc, assoc, ht, ← assoc (Fz.map α.inv), hα, ← assoc,
    AdvancedHomologicalAlgebra.CechToCohomology.mapExtendIso_hom_naturality F l e,
    assoc, extendMap_comp]

set_option backward.isDefEq.respectTransparency false in
theorem extendResolutionMap_f {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (F : D ⥤ C) [F.Additive] {I : CochainComplex C ℕ} {J : CochainComplex D ℕ}
    (l : I ⟶ (F.mapHomologicalComplex (.up ℕ)).obj J) (n : ℕ) :
    (extendResolutionMap F l).f (n : ℤ) =
      (I.extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom ≫ l.f n ≫
        F.map (J.extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv := by
  let e := ComplexShape.embeddingUpNat
  have hn : e.f n = (n : ℤ) := rfl
  let α := mapExtendIso F J e
  let β := ((F.mapHomologicalComplex (.up ℕ)).obj J).extendXIso e hn
  have hα : β.inv ≫ α.inv.f (n : ℤ) =
      F.map (J.extendXIso e hn).inv := by
    have h := mapExtendIso_hom_f F J e hn
    change α.hom.f (n : ℤ) ≫ β.hom = _ at h
    have hi : α.inv.f (n : ℤ) ≫ α.hom.f (n : ℤ) = 𝟙 _ :=
      congrArg (fun f => f.f (n : ℤ)) α.inv_hom_id
    have hi' : α.inv.f (n : ℤ) ≫ α.hom.f (n : ℤ) ≫ β.hom = β.hom := by
      rw [← assoc, hi, id_comp]
    apply (cancel_mono (F.map (J.extendXIso e hn).hom)).mp
    calc
      _ = β.inv ≫ β.hom := by rw [assoc, ← h, hi']
      _ = _ := by
        rw [β.inv_hom_id, ← F.map_comp, Iso.inv_hom_id, F.map_id]
        rfl
  change (extendMap l e).f (n : ℤ) ≫ α.inv.f (n : ℤ) = _
  rw [extendMap_f l e hn, assoc, assoc, hα]

end ExtendResolution

section SeparatedCochains

open CategoryTheory.Category Opposite HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange

private abbrev groundCochains {A : Type u} [CommRing A] (X : SchemeOverRing A) :=
  (sectionsFunctor X).mapHomologicalComplex (ComplexShape.up ℕ)

private abbrev scalarCochains {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :=
  (ModuleCat.extendScalars.{u,u,u} φ).mapHomologicalComplex (ComplexShape.up ℕ)

/-- The adjoint of the section cochain map in the ordinary resolutions used
in the normalized separated base-change statement. -/
private def orderedCochainsComparison {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) {X : SchemeOverRing A} {Y : SchemeOverRing B} (a : Y.left ⟶ X.left)
    (w : a ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom φ))
    {I : CochainComplex X.left.Modules ℕ} {J : CochainComplex Y.left.Modules ℕ}
    (l : I ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℕ)).obj J) :
    (scalarCochains φ).obj ((groundCochains X).obj I) ⟶ (groundCochains Y).obj J :=
  (scalarCochains φ).map (sectionsComplexPullback φ a w l) ≫
    ((ModuleCat.extendRestrictScalarsAdj φ).counit.mapHomologicalComplex (.up ℕ)).app _

set_option backward.isDefEq.respectTransparency false in
/-- The separated conditional premise makes this comparison a
quasi-isomorphism for every strictly commuting lift. -/
private theorem quasiIsoOrderedCochainsOfSeparated
    (sep : Specs.SchemeFoundations.SeparatedCohomologyLocalization.flatBaseChangeType.{u})
    {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : φ.Flat)
    (X : SchemeOverRing A) [CompactSpace X.left] [IsSeparated X.hom]
    (M : X.left.Modules) (hM : M.IsQuasicoherent)
    (I : InjectiveResolution M) (J : InjectiveResolution (fibreSheaf φ X M))
    (l : I.cocomplex ⟶ ((Scheme.Modules.pushforward
      (fibreProjection φ X)).mapHomologicalComplex (.up ℕ)).obj J.cocomplex)
    (hl : I.ι.f 0 ≫ l.f 0 = fibreCoefficientMap φ X M ≫
      (Scheme.Modules.pushforward (fibreProjection φ X)).map (J.ι.f 0)) :
    QuasiIso (orderedCochainsComparison φ (fibreProjection φ X) (fibreProjection_over φ X) l) := by
  let Y := (changeBase φ).obj X
  let a := fibreProjection φ X
  let w := fibreProjection_over φ X
  let L := ModuleCat.extendScalars.{u,u,u} φ
  let R := ModuleCat.restrictScalars.{u} φ
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  let k := sectionsComplexPullback φ a w l
  letI : PreservesFiniteLimits L := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  constructor
  intro n
  obtain ⟨e, he⟩ := sep φ hφ X M hM n
  have h := (he I J).2 l hl
  let K := (groundCochains X).obj I.cocomplex
  let T := (groundCochains Y).obj J.cocomplex
  let i : (cohomology X n).obj M ≅ K.homology n :=
    I.isoRightDerivedObj (sectionsFunctor X) n
  let j : (cohomology Y n).obj (fibreSheaf φ X M) ≅ T.homology n :=
    J.isoRightDerivedObj (sectionsFunctor Y) n
  let v : K.homology n ⟶ R.obj (T.homology n) :=
    homologyMap k n ≫ ((T.sc n).mapHomologyIso R).hom
  have h' : (adj.homEquiv _ _ e.hom) = i.hom ≫ v ≫ R.map j.inv := h
  have hv : e.hom = L.map i.hom ≫ (adj.homEquiv _ _).symm v ≫ j.inv := by
    calc
      e.hom = (adj.homEquiv _ _).symm (i.hom ≫ v ≫ R.map j.inv) := by
        rw [← h', Equiv.symm_apply_apply]
      _ = _ := by
        rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm]
  let d := orderedCochainsComparison φ a w l
  have hd : ((K.sc n).mapHomologyIso L).inv ≫ homologyMap d n = (adj.homEquiv _ _).symm v :=
    adjointHomologyMap adj k n
  rw [← hd] at hv
  have hm : homologyMap d n =
      ((K.sc n).mapHomologyIso L).hom ≫ L.map i.inv ≫ e.hom ≫ j.hom := by
    rw [hv, assoc, ← L.map_comp_assoc, Iso.inv_hom_id, L.map_id, id_comp]
    simp only [assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, comp_id]
  rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  change IsIso (homologyMap d n)
  rw [hm]
  infer_instance

end SeparatedCochains


section CompareOnOpens

open Opposite CategoryTheory.Category
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange

variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {X : SchemeOverRing A} {Y : SchemeOverRing B} (a : Y.left ⟶ X.left)
    (w : a ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom φ))

private instance affineSections_additive {R : CommRingCat.{u}} {Z : Scheme.{u}}
    (p : Z ⟶ Spec R) (U : Z.Opens) : (affineSections p U).Additive :=
  inferInstanceAs ((SchemeFoundations.DerivedSchemeSections.sections U ⋙
    SchemeFoundations.DerivedSchemeSections.baseScalars p U).Additive)

private instance overSections_additive {R : Type u} [CommRing R] (Z : SchemeOverRing R)
    (U : Z.left.Opens) : (affineSections Z.hom U).Additive :=
  affineSections_additive Z.hom U

private instance extendScalars_additive {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : (ModuleCat.extendScalars.{u,u,u} f).Additive := by
  let E := ModuleCat.extendScalars.{u,u,u} f
  letI : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
  exact Functor.additive_of_preservesBinaryBiproducts E

private def sectionComparisonNatTrans (U : X.left.Opens) :
    Scheme.Modules.pushforward a ⋙ (affineSections X.hom U ⋙
      ModuleCat.extendScalars.{u,u,u} φ) ⟶ affineSections Y.hom (a ⁻¹ᵁ U) where
  app M :=
    (ModuleCat.extendScalars.{u,u,u} φ).map
      ((pushforwardAffineSectionsIso (CommRingCat.ofHom φ) a X.hom Y.hom w U).hom.app M) ≫
    (ModuleCat.extendRestrictScalarsAdj φ).counit.app
      ((affineSections Y.hom (a ⁻¹ᵁ U)).obj M)
  naturality M N f := by
    let E := ModuleCat.extendScalars.{u,u,u} φ
    let s := pushforwardAffineSectionsIso (CommRingCat.ofHom φ) a X.hom Y.hom w U
    let ε := (ModuleCat.extendRestrictScalarsAdj φ).counit
    let F := affineSections X.hom U
    let G := affineSections Y.hom (a ⁻¹ᵁ U)
    change E.map (F.map ((Scheme.Modules.pushforward a).map f)) ≫
        E.map (s.hom.app N) ≫ ε.app (G.obj N) =
      (E.map (s.hom.app M) ≫ ε.app (G.obj M)) ≫ G.map f
    have hs := s.hom.naturality f
    change F.map ((Scheme.Modules.pushforward a).map f) ≫ s.hom.app N =
      s.hom.app M ≫ (ModuleCat.restrictScalars.{u} φ).map (G.map f) at hs
    have he := ε.naturality (G.map f)
    change E.map ((ModuleCat.restrictScalars.{u} φ).map (G.map f)) ≫ ε.app (G.obj N) =
      ε.app (G.obj M) ≫ G.map f at he
    rw [← E.map_comp_assoc, hs, E.map_comp, assoc, he, assoc]

private def sectionComparison {ι : Type*} (c : ComplexShape ι)
    {I : HomologicalComplex X.left.Modules c} {J : HomologicalComplex Y.left.Modules c}
    (l : I ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex c).obj J)
    (U : X.left.Opens) :
    ((affineSections X.hom U ⋙ ModuleCat.extendScalars.{u,u,u} φ).mapHomologicalComplex c).obj I ⟶
      ((affineSections Y.hom (a ⁻¹ᵁ U)).mapHomologicalComplex c).obj J :=
  ((affineSections X.hom U ⋙ ModuleCat.extendScalars.{u,u,u} φ).mapHomologicalComplex c).map l ≫
    ((sectionComparisonNatTrans φ a w U).mapHomologicalComplex c).app J

set_option backward.isDefEq.respectTransparency false in
private theorem sectionComparison_int
    {I : CochainComplex X.left.Modules ℤ} {J : CochainComplex Y.left.Modules ℤ}
    (k : I ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℤ)).obj J)
    (U : X.left.Opens) :
    sectionComparison φ a w (.up ℤ) k U =
      affineCochainsComparison (CommRingCat.ofHom φ) a X.hom Y.hom w k U := by
  apply Hom.ext
  funext n
  let E := ModuleCat.extendScalars.{u,u,u} φ
  let s := pushforwardAffineSectionsIso (CommRingCat.ofHom φ) a X.hom Y.hom w U
  let ε := (ModuleCat.extendRestrictScalarsAdj φ).counit
  change E.map ((affineSections X.hom U).map (k.f n)) ≫
      E.map (s.hom.app (J.X n)) ≫ ε.app _ =
    E.map ((affineSections X.hom U).map (k.f n) ≫ s.hom.app (J.X n)) ≫ ε.app _
  rw [E.map_comp, assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem sectionComparison_extend_iff
    {I : CochainComplex X.left.Modules ℕ} {J : CochainComplex Y.left.Modules ℕ}
    (l : I ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℕ)).obj J)
    (U : X.left.Opens) :
    QuasiIso (affineCochainsComparison (CommRingCat.ofHom φ) a X.hom Y.hom w
      (extendResolutionMap (Scheme.Modules.pushforward a) l) U) ↔
      QuasiIso (sectionComparison φ a w (.up ℕ) l U) := by
  rw [← sectionComparison_int]
  let e := ComplexShape.embeddingUpNat
  let F := affineSections X.hom U ⋙ ModuleCat.extendScalars.{u,u,u} φ
  let G := affineSections Y.hom (a ⁻¹ᵁ U)
  let k := extendResolutionMap (Scheme.Modules.pushforward a) l
  have h := extendResolutionMap_naturality (Scheme.Modules.pushforward a) F G
    (sectionComparisonNatTrans φ a w U) l
  change sectionComparison φ a w (.up ℤ) k U ≫ (mapExtendIso G J e).hom =
    (mapExtendIso F I e).hom ≫ extendMap (sectionComparison φ a w (.up ℕ) l U) e at h
  rw [← quasiIso_iff_comp_right _ (mapExtendIso G J e).hom, h,
    quasiIso_iff_comp_left, quasiIso_extendMap_iff]

end CompareOnOpens


section RestrictedLift

open CategoryTheory.Category CategoryTheory.Functor Opposite
open Scheme.Modules
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open Specs.SchemeFoundations.OpenDirectImageMate (pushforwardSquare restrictionComparison)
open private restrictionComparison_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OpenDirectImageMate

private instance restrict_additive {Y Z : Scheme.{u}} (i : Y ⟶ Z) [IsOpenImmersion i] :
    (restrictFunctor i).Additive where
  map_add := by intros; ext1; rfl

private def restrictionOfResolution {Y Z : Scheme.{u}} (i : Y ⟶ Z) [IsOpenImmersion i]
    {M : Z.Modules} (I : InjectiveResolution M) :
    InjectiveResolution ((restrictFunctor i).obj M) := by
  let e := restrictFunctorIsoPullback i
  letI : PreservesFiniteLimits (Scheme.Modules.pullback i) :=
    (SchemeFoundations.OpenDirectImageMate.openPullbackExact i).1
  letI : PreservesFiniteLimits (restrictFunctor i) := preservesFiniteLimits_of_natIso e.symm
  letI : (restrictFunctor i).PreservesHomology :=
    Functor.preservesHomologyOfExact (restrictFunctor i)
  exact mapInjectiveResolution (restrictFunctor i) I fun n =>
    Injective.of_iso (e.app (I.cocomplex.X n)).symm
      (SchemeFoundations.OpenDirectImageMate.openPullbackInjective i _ (I.injective n))

private def rebaseResolution {C : Type*} [Category* C] [Abelian C] {M N : C}
    (e : M ≅ N) (J : InjectiveResolution N) : InjectiveResolution M where
  cocomplex := J.cocomplex
  injective := J.injective
  ι := (CochainComplex.single₀ C).map e.hom ≫ J.ι
  quasiIso := inferInstance

variable {S S' T T' : Scheme.{u}} {a : T ⟶ S} {b : T' ⟶ S'}
  {i : S' ⟶ S} {j : T' ⟶ T} [IsOpenImmersion i] [IsOpenImmersion j]
  (w : j ≫ a = b ≫ i)

private def restrictedCoefficientIso :
    restrictFunctor i ⋙ Scheme.Modules.pullback b ≅ Scheme.Modules.pullback a ⋙ restrictFunctor j :=
  asIso (((conjugateEquiv
    ((pullbackPushforwardAdjunction a).comp (restrictAdjunction j))
    ((restrictAdjunction i).comp (pullbackPushforwardAdjunction b))).symm
      (pushforwardSquare w).hom))

private abbrev restrictedDirectImage :
    pushforward a ⋙ restrictFunctor i ⟶ restrictFunctor j ⋙ pushforward b :=
  restrictionComparison (a := j) (b := b) (f := a) (g := i) w

private abbrev moduleUnit {Z W : Scheme.{u}} (f : Z ⟶ W) (M : W.Modules) :
    M ⟶ (pushforward f).obj ((Scheme.Modules.pullback f).obj M) :=
  (pullbackPushforwardAdjunction f).unit.app M

private abbrev restrictedDirectImageApp (N : T.Modules) :
    (restrictFunctor i).obj ((pushforward a).obj N) ⟶
      (pushforward b).obj ((restrictFunctor j).obj N) :=
  (restrictedDirectImage (a := a) (b := b) (i := i) (j := j) w).app N

private abbrev restrictedCoefficientApp (M : S.Modules) :
    (Scheme.Modules.pullback b).obj ((restrictFunctor i).obj M) ≅ (restrictFunctor j).obj ((Scheme.Modules.pullback a).obj M) :=
  (restrictedCoefficientIso (a := a) (b := b) (i := i) (j := j) w).app M

private theorem restrictedCoefficient_unit (M : S.Modules) :
    (restrictFunctor i).map (moduleUnit a M) ≫
      restrictedDirectImageApp (a := a) (b := b) (i := i) (j := j) w ((Scheme.Modules.pullback a).obj M) =
    moduleUnit b ((restrictFunctor i).obj M) ≫
      (pushforward b).map (restrictedCoefficientApp (a := a) (b := b) (i := i) (j := j) w M).hom := by
  let A := pullbackPushforwardAdjunction a
  let B := pullbackPushforwardAdjunction b
  let I := restrictAdjunction i
  let J := restrictAdjunction j
  let N := (Scheme.Modules.pullback a).obj M
  let s := pushforwardSquare w
  have hγ : (I.homEquiv _ _) (restrictedDirectImageApp (a := a) (b := b) (i := i) (j := j) w N) =
      (pushforward a).map (J.unit.app N) ≫ s.hom.app ((restrictFunctor j).obj N) := by
    rw [restrictedDirectImageApp, restrictedDirectImage, restrictionComparison_app]
    exact (I.homEquiv _ _).apply_symm_apply _
  apply (I.homEquiv _ _).injective
  rw [I.homEquiv_naturality_left, hγ, I.homEquiv_unit]
  exact unit_conjugateEquiv_symm (A.comp J) (I.comp B) s.hom M

private def restrictedLift {M : S.Modules} {N : T.Modules}
    {I : InjectiveResolution M} {J : InjectiveResolution N}
    (l : I.cocomplex ⟶ ((pushforward a).mapHomologicalComplex (.up ℕ)).obj J.cocomplex) :
    (restrictionOfResolution i I).cocomplex ⟶
      ((pushforward b).mapHomologicalComplex (.up ℕ)).obj
        (restrictionOfResolution j J).cocomplex :=
  ((restrictFunctor i).mapHomologicalComplex (.up ℕ)).map l ≫
    ((restrictedDirectImage (a := a) (b := b) (i := i) (j := j) w).mapHomologicalComplex (.up ℕ)).app J.cocomplex

private theorem restrictedLift_strict {M : S.Modules}
    (I : InjectiveResolution M) (J : InjectiveResolution ((Scheme.Modules.pullback a).obj M))
    (l : I.cocomplex ⟶ ((pushforward a).mapHomologicalComplex (.up ℕ)).obj J.cocomplex)
    (hl : I.ι.f 0 ≫ l.f 0 =
      moduleUnit a M ≫ (pushforward a).map (J.ι.f 0)) :
    let I' := restrictionOfResolution i I
    let J' := rebaseResolution (restrictedCoefficientApp (a := a) (b := b) (i := i) (j := j) w M) (restrictionOfResolution j J)
    I'.ι.f 0 ≫ (restrictedLift (a := a) (b := b) (i := i) (j := j) w (I := I) (J := J) l).f 0 =
      moduleUnit b ((restrictFunctor i).obj M) ≫
        (pushforward b).map (J'.ι.f 0) := by
  let C := restrictFunctor i
  let D := restrictFunctor j
  let P := pushforward a
  let Q := pushforward b
  let η' := (pullbackPushforwardAdjunction b).unit.app (C.obj M)
  let γ := restrictedDirectImage (a := a) (b := b) (i := i) (j := j) w
  let β : (Scheme.Modules.pullback b).obj (C.obj M) ⟶ D.obj ((Scheme.Modules.pullback a).obj M) :=
    (restrictedCoefficientApp (a := a) (b := b) (i := i) (j := j) w M).hom
  change (((singleMapHomologicalComplex C (.up ℕ) 0).inv.app M).f 0 ≫ C.map (I.ι.f 0)) ≫
    (C.map (l.f 0) ≫ γ.app (J.cocomplex.X 0)) =
      η' ≫ Q.map (((CochainComplex.single₀ T'.Modules).map β).f 0 ≫
        (((singleMapHomologicalComplex D (.up ℕ) 0).inv.app ((Scheme.Modules.pullback a).obj M)).f 0 ≫
          D.map (J.ι.f 0)))
  have hn := γ.naturality (J.ι.f 0)
  change C.map (P.map (J.ι.f 0)) ≫ γ.app (J.cocomplex.X 0) =
    γ.app _ ≫ Q.map (D.map (J.ι.f 0)) at hn
  have hC : ((singleMapHomologicalComplex C (.up ℕ) 0).inv.app M).f 0 =
      𝟙 (C.obj M) := by
    rw [singleMapHomologicalComplex_inv_app_self]
    change 𝟙 (C.obj M) ≫ C.map (𝟙 M) = _
    rw [C.map_id, id_comp]
  have hD : ((singleMapHomologicalComplex D (.up ℕ) 0).inv.app
        ((Scheme.Modules.pullback a).obj M)).f 0 =
      𝟙 (D.obj ((Scheme.Modules.pullback a).obj M)) := by
    rw [singleMapHomologicalComplex_inv_app_self]
    change 𝟙 _ ≫ D.map (𝟙 ((Scheme.Modules.pullback a).obj M)) = _
    rw [D.map_id, id_comp]
  simp only [hC, hD, CochainComplex.single₀_map_f_zero]
  let u : M ⟶ I.cocomplex.X 0 := I.ι.f 0
  let v : (Scheme.Modules.pullback a).obj M ⟶ J.cocomplex.X 0 := J.ι.f 0
  change (𝟙 (C.obj M) ≫ C.map u) ≫ (C.map (l.f 0) ≫ γ.app (J.cocomplex.X 0)) =
    moduleUnit b (C.obj M) ≫ Q.map (β ≫ 𝟙 (D.obj ((Scheme.Modules.pullback a).obj M)) ≫ D.map v)
  change u ≫ l.f 0 = moduleUnit a M ≫ P.map v at hl
  change C.map (P.map v) ≫ γ.app (J.cocomplex.X 0) =
    γ.app ((Scheme.Modules.pullback a).obj M) ≫ Q.map (D.map v) at hn
  rw [id_comp]
  have hid : β ≫ 𝟙 _ ≫ D.map v = β ≫ D.map v :=
    congrArg (fun k => β ≫ k) (Category.id_comp (D.map v))
  calc
    C.map u ≫ C.map (l.f 0) ≫ γ.app (J.cocomplex.X 0) =
        C.map (u ≫ l.f 0) ≫ γ.app (J.cocomplex.X 0) := (C.map_comp_assoc _ _ _).symm
    _ = C.map (moduleUnit a M ≫ P.map v) ≫ γ.app (J.cocomplex.X 0) :=
      congrArg (fun k => C.map k ≫ γ.app (J.cocomplex.X 0)) hl
    _ = C.map (moduleUnit a M) ≫ C.map (P.map v) ≫ γ.app (J.cocomplex.X 0) :=
      C.map_comp_assoc _ _ _
    _ = C.map (moduleUnit a M) ≫ γ.app ((Scheme.Modules.pullback a).obj M) ≫ Q.map (D.map v) :=
      congrArg (fun k => C.map (moduleUnit a M) ≫ k) hn
    _ = moduleUnit b (C.obj M) ≫ Q.map β ≫ Q.map (D.map v) :=
      (reassoc_of% restrictedCoefficient_unit w M) _
    _ = moduleUnit b (C.obj M) ≫ Q.map (β ≫ D.map v) :=
      congrArg (fun k => moduleUnit b (C.obj M) ≫ k) (Q.map_comp β (D.map v)).symm
    _ = moduleUnit b (C.obj M) ≫ Q.map (β ≫ 𝟙 _ ≫ D.map v) :=
      congrArg (fun k => moduleUnit b (C.obj M) ≫ Q.map k) hid.symm

end RestrictedLift


section RestrictionOnSections

open CategoryTheory.Category CategoryTheory.Functor Opposite
open Scheme.Modules
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open SchemeFoundations.DerivedSchemeSections (sections)
open Specs.SchemeFoundations.OpenDirectImageMate (restrictionComparison)

private theorem baseSectionRingMap_top {R : CommRingCat.{u}} {S : Scheme.{u}}
    (p : S ⟶ Spec R) :
    baseSectionRingMap p ⊤ = (Scheme.ΓSpecIso R).inv ≫ p.appTop := by
  have h : (homOfLE (show (⊤ : S.Opens) ≤ p ⁻¹ᵁ ⊤ from le_top)) =
      𝟙 (⊤ : S.Opens) := Subsingleton.elim _ _
  change (Scheme.ΓSpecIso R).inv ≫
    (p.appTop ≫ S.presheaf.map (homOfLE (show (⊤ : S.Opens) ≤ p ⁻¹ᵁ ⊤ from le_top)).op) = _
  rw [h]
  change (Scheme.ΓSpecIso R).inv ≫ (p.appTop ≫ S.presheaf.map (𝟙 (op (⊤ : S.Opens)))) = _
  rw [S.presheaf.map_id, comp_id]

private def topSectionsIso {A : Type u} [CommRing A] (X : SchemeOverRing A) :
    affineSections X.hom ⊤ ≅ sectionsFunctor X :=
  isoWhiskerLeft (sections (⊤ : X.left.Opens))
    (ModuleCat.restrictScalarsCongr (congrArg CommRingCat.Hom.hom (baseSectionRingMap_top X.hom)))

variable {A : Type u} [CommRing A] {X X' : SchemeOverRing A}
    (i : X'.left ⟶ X.left) [IsOpenImmersion i] (wi : i ≫ X.hom = X'.hom)

include wi in
private theorem openSectionRingMap :
    baseSectionRingMap X'.hom ⊤ ≫ (i.appIso ⊤).inv =
      baseSectionRingMap X.hom (i ''ᵁ ⊤) := by
  let V : X.left.Opens := i ''ᵁ (⊤ : X'.left.Opens)
  let k := (Scheme.ΓSpecIso (CommRingCat.of A)).inv
  apply (cancel_mono (i.appIso (⊤ : X'.left.Opens)).hom).mp
  rw [assoc, Iso.inv_hom_id, comp_id, i.appIso_hom']
  let e : V ≤ X.hom ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) := le_top
  let e' : (⊤ : X'.left.Opens) ≤ i ⁻¹ᵁ V := (i.preimage_image_eq ⊤).ge
  have h := Scheme.Hom.appLE_comp_appLE i X.hom ⊤ V ⊤ e e'
  have hw := congrArg (fun f : X'.left ⟶ Spec (CommRingCat.of A) =>
    f.appLE ⊤ (⊤ : X'.left.Opens) (by rw [f.preimage_top])) wi
  exact (congrArg (fun t => k ≫ t) (hw.symm.trans h.symm)).trans (assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
include wi in
private def openSectionsOverIso (U : X.left.Opens)
    (e : i ''ᵁ (⊤ : X'.left.Opens) = U) :
    affineSections X.hom U ≅ restrictFunctor i ⋙ sectionsFunctor X' := by
  subst U
  let V := i ''ᵁ (⊤ : X'.left.Opens)
  let ρ := (i.appIso (⊤ : X'.left.Opens)).inv
  let t := baseSectionRingMap X'.hom ⊤
  let s := baseSectionRingMap X.hom V
  have hs : t ≫ ρ = s := openSectionRingMap i wi
  refine (isoWhiskerLeft (sections V)
    (ModuleCat.restrictScalarsComp' t.hom ρ.hom s.hom
      (congrArg CommRingCat.Hom.hom hs).symm)) ≪≫ ?_
  refine (Functor.associator _ _ _).symm ≪≫ ?_
  exact isoWhiskerLeft (restrictFunctor i) (topSectionsIso X')

set_option backward.isDefEq.respectTransparency false in
private theorem openSectionsOverIso_apply (U : X.left.Opens)
    (e : i ''ᵁ (⊤ : X'.left.Opens) = U) (M : X.left.Modules)
    (x : (affineSections X.hom U).obj M) :
    (openSectionsOverIso i wi U e).hom.app M x =
      M.val.map (eqToHom e).op x := by
  subst U
  change (openSectionsOverIso i wi (i ''ᵁ ⊤) rfl).hom.app M x = M.val.map (𝟙 _) x
  rw [M.val.map_id]
  rfl

end RestrictionOnSections

private theorem adjointSquare {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {X X' : C} {Y Y' : D} (f : X ⟶ R.obj Y) (g : X' ⟶ R.obj Y')
    (u : X ⟶ X') (v : Y ⟶ Y') (h : f ≫ R.map v = u ≫ g) :
    (L.map f ≫ adj.counit.app Y) ≫ v = L.map u ≫ L.map g ≫ adj.counit.app Y' := by
  have hv := adj.counit.naturality v
  change L.map (R.map v) ≫ adj.counit.app Y' = adj.counit.app Y ≫ v at hv
  rw [Category.assoc, ← hv, ← L.map_comp_assoc, h, L.map_comp, Category.assoc]

section CoverRestriction

open CategoryTheory.Category CategoryTheory.Functor Opposite
open Scheme.Modules
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange

variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
  {X : SchemeOverRing A} {Y : SchemeOverRing B}
  {X' : SchemeOverRing A} {Y' : SchemeOverRing B}
  {a : Y.left ⟶ X.left} {b : Y'.left ⟶ X'.left}
  {i : X'.left ⟶ X.left} {j : Y'.left ⟶ Y.left}
  [IsOpenImmersion i] [IsOpenImmersion j]
  (h : IsPullback j b a i)
  (ha : a ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom φ))
  (hb : b ≫ X'.hom = Y'.hom ≫ Spec.map (CommRingCat.ofHom φ))
  (hi : i ≫ X.hom = X'.hom) (hj : j ≫ Y.hom = Y'.hom)

private abbrev sectionMap {M : X.left.Modules} {N : Y.left.Modules}
    (m : M ⟶ (pushforward a).obj N) (U : X.left.Opens) :
    (affineSections X.hom U).obj M ⟶
      (ModuleCat.restrictScalars.{u} φ).obj ((affineSections Y.hom (a ⁻¹ᵁ U)).obj N) :=
  (affineSections X.hom U).map m ≫
    (pushforwardAffineSectionsIso (CommRingCat.ofHom φ) a X.hom Y.hom ha U).hom.app N

private abbrev globalSectionMap {M : X'.left.Modules} {N : Y'.left.Modules}
    (m : M ⟶ (pushforward b).obj N) :
    (sectionsFunctor X').obj M ⟶
      (ModuleCat.restrictScalars.{u} φ).obj ((sectionsFunctor Y').obj N) :=
  (sectionsFunctor X').map m ≫ (pushforwardSectionsIso φ b hb).hom.app N

set_option backward.isDefEq.respectTransparency false in
private theorem sectionMap_restricted {M : X.left.Modules} {N : Y.left.Modules}
    (m : M ⟶ (pushforward a).obj N) (U : X.left.Opens)
    (eU : i ''ᵁ (⊤ : X'.left.Opens) = U)
    (eV : j ''ᵁ (⊤ : Y'.left.Opens) = a ⁻¹ᵁ U) :
    sectionMap φ ha m U ≫ (ModuleCat.restrictScalars.{u} φ).map
        ((openSectionsOverIso j hj (a ⁻¹ᵁ U) eV).hom.app N) =
      (openSectionsOverIso i hi U eU).hom.app M ≫ globalSectionMap φ hb
        ((restrictFunctor i).map m ≫
          (Specs.SchemeFoundations.OpenDirectImageMate.restrictionComparison h.w).app N) := by
  obtain ⟨e, he, _⟩ := SchemeFoundations.OpenDirectImageMate.comparisonSections h
    (⊤ : X'.left.Opens)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (openSectionsOverIso j hj (a ⁻¹ᵁ U) eV).hom.app N (m.val.app (op U) x) =
    ((Specs.SchemeFoundations.OpenDirectImageMate.restrictionComparison h.w).app N).app ⊤
      (m.val.app (op (i ''ᵁ (⊤ : X'.left.Opens)))
        ((openSectionsOverIso i hi U eU).hom.app M x))
  rw [openSectionsOverIso_apply, openSectionsOverIso_apply]
  have hxe := he N
  rw [hxe]
  change _ = (N.val.map (eqToHom e).op)
    (m.val.app (op (i ''ᵁ (⊤ : X'.left.Opens))) (M.val.map (eqToHom eU).op x))
  rw [PresheafOfModules.naturality_apply]
  let r := ((Opens.map a.base).map (eqToHom eU)).op
  let y := m.val.app (op U) x
  change N.val.map (eqToHom eV).op y = N.val.map (eqToHom e).op (N.val.map r y)
  exact (N.val.congr_map_apply (Subsingleton.elim (eqToHom eV).op (r ≫ (eqToHom e).op)) y).trans
    (N.val.map_comp_apply r (eqToHom e).op y)

set_option backward.isDefEq.respectTransparency false in
include hi hj in
private theorem sectionComparison_restricted {M : X.left.Modules} {N : Y.left.Modules}
    {I : InjectiveResolution M} {J : InjectiveResolution N}
    (l : I.cocomplex ⟶ ((pushforward a).mapHomologicalComplex (.up ℕ)).obj J.cocomplex)
    (U : X.left.Opens) (eU : i ''ᵁ (⊤ : X'.left.Opens) = U)
    (eV : j ''ᵁ (⊤ : Y'.left.Opens) = a ⁻¹ᵁ U) :
    QuasiIso (sectionComparison φ a ha (.up ℕ) l U) ↔
      QuasiIso (orderedCochainsComparison φ b hb (restrictedLift h.w (I := I) (J := J) l)) := by
  let L := ModuleCat.extendScalars.{u,u,u} φ
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  let c := ComplexShape.up ℕ
  let e₀ := openSectionsOverIso i hi U eU
  let e₁ := openSectionsOverIso j hj (a ⁻¹ᵁ U) eV
  let d₀ := (Functor.mapHomologicalComplexCompIso (isoWhiskerRight e₀ L) c).app I.cocomplex
  let d₁ := (NatIso.mapHomologicalComplex e₁ c).app J.cocomplex
  let l' := restrictedLift h.w (I := I) (J := J) l
  have hh : sectionComparison φ a ha c l U ≫ d₁.hom =
      d₀.hom ≫ orderedCochainsComparison φ b hb l' := by
    apply Hom.ext
    funext n
    have hm := sectionMap_restricted φ h ha hb hi hj (l.f n) U eU eV
    change (L.map ((affineSections X.hom U).map (l.f n)) ≫
        L.map ((pushforwardAffineSectionsIso (CommRingCat.ofHom φ) a X.hom Y.hom ha U).hom.app
          (J.cocomplex.X n)) ≫ adj.counit.app _) ≫ e₁.hom.app (J.cocomplex.X n) =
      L.map (e₀.hom.app (I.cocomplex.X n)) ≫
        (L.map (globalSectionMap φ hb (l'.f n)) ≫ adj.counit.app _)
    rw [← L.map_comp_assoc]
    change (L.map (sectionMap φ ha (l.f n) U) ≫ adj.counit.app _) ≫
        e₁.hom.app (J.cocomplex.X n) =
      L.map (e₀.hom.app (I.cocomplex.X n)) ≫
        (L.map (globalSectionMap φ hb (l'.f n)) ≫ adj.counit.app _)
    exact adjointSquare adj _ _ _ _ hm
  rw [← quasiIso_iff_comp_right _ d₁.hom, hh, quasiIso_iff_comp_left]

end CoverRestriction


private theorem pullbackOfComposite {C : Type*} [Category* C]
    {X' X Y S : C} (i : X' ⟶ X) (p : X ⟶ S) (g : Y ⟶ S)
    [HasPullback (i ≫ p) g] [HasPullback p g] :
    IsPullback (pullback.lift (pullback.fst (i ≫ p) g ≫ i) (pullback.snd (i ≫ p) g)
      (by rw [Category.assoc, pullback.condition])) (pullback.fst (i ≫ p) g)
        (pullback.fst p g) i := by
  let j := pullback.lift (pullback.fst (i ≫ p) g ≫ i) (pullback.snd (i ≫ p) g)
    (by rw [Category.assoc, pullback.condition] : _ ≫ p = _)
  have hj : j ≫ pullback.snd p g = pullback.snd (i ≫ p) g := pullback.lift_snd _ _ _
  have hi : j ≫ pullback.fst p g = pullback.fst (i ≫ p) g ≫ i := pullback.lift_fst _ _ _
  have h := (IsPullback.of_hasPullback (i ≫ p) g).flip
  rw [← hj] at h
  exact h.of_right hi (IsPullback.of_hasPullback p g).flip

section FlatBaseChange

open CategoryTheory.Category CategoryTheory.Functor Opposite
open Scheme.Modules
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange

variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (X : SchemeOverRing A)

private abbrev overOpen (U : X.left.Opens) : SchemeOverRing A := Over.mk (U.ι ≫ X.hom)

private abbrev overOpenInclusion (U : X.left.Opens) : (overOpen X U).left ⟶ X.left := U.ι

private def baseChangedOpenMap (U : X.left.Opens) :
    ((changeBase φ).obj (overOpen X U)).left ⟶ ((changeBase φ).obj X).left :=
  ((changeBase φ).map (Over.homMk (V := X) (U := overOpen X U) U.ι rfl)).left

private theorem baseChangedOpenPullback (U : X.left.Opens) :
    IsPullback (baseChangedOpenMap φ X U) (fibreProjection φ (overOpen X U))
      (fibreProjection φ X) (overOpenInclusion X U) :=
  pullbackOfComposite U.ι X.hom (Spec.map (CommRingCat.ofHom φ))

set_option backward.isDefEq.respectTransparency false in
private theorem quasiIsoSeparatedOpen (hφ : φ.Flat) (M : X.left.Modules) (hM : M.IsQuasicoherent)
    (I : InjectiveResolution M) (J : InjectiveResolution (fibreSheaf φ X M))
    (l : I.cocomplex ⟶ ((pushforward (fibreProjection φ X)).mapHomologicalComplex (.up ℕ)).obj
      J.cocomplex)
    (hl : I.ι.f 0 ≫ l.f 0 = fibreCoefficientMap φ X M ≫
      (pushforward (fibreProjection φ X)).map (J.ι.f 0))
    (U : X.left.Opens) (hU : IsCompact (U : Set X.left)) (hs : IsSeparated (U.ι ≫ X.hom)) :
    QuasiIso (sectionComparison φ (fibreProjection φ X) (fibreProjection_over φ X) (.up ℕ) l U) := by
  let X' := overOpen X U
  let Y := (changeBase φ).obj X
  let Y' := (changeBase φ).obj X'
  let a := fibreProjection φ X
  let b := fibreProjection φ X'
  let j := baseChangedOpenMap φ X U
  have H : IsPullback j b a U.ι := baseChangedOpenPullback φ X U
  letI : IsOpenImmersion j := MorphismProperty.of_isPullback H.flip inferInstance
  have hV : j ''ᵁ (⊤ : Y'.left.Opens) = a ⁻¹ᵁ U := by
    have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H.flip
      (⊤ : X'.left.Opens)
    change j ''ᵁ b ⁻¹ᵁ ⊤ = a ⁻¹ᵁ U.ι ''ᵁ (⊤ : U.toScheme.Opens) at h
    rwa [Scheme.Hom.preimage_top, U.ι_image_top] at h
  letI : CompactSpace X'.left := isCompact_iff_compactSpace.mp hU
  letI : IsSeparated X'.hom := hs
  letI : M.IsQuasicoherent := hM
  let M' := (restrictFunctor U.ι).obj M
  have hM' : M'.IsQuasicoherent :=
    inferInstanceAs (((restrictFunctor U.ι).obj M).IsQuasicoherent)
  let I' := restrictionOfResolution U.ι I
  let J' := rebaseResolution ((restrictedCoefficientIso H.w).app M) (restrictionOfResolution j J)
  let l' := restrictedLift H.w (I := I) (J := J) l
  have hl' : I'.ι.f 0 ≫ l'.f 0 = fibreCoefficientMap φ X' M' ≫
      (pushforward b).map (J'.ι.f 0) := restrictedLift_strict H.w I J l hl
  have hp : j ≫ Y.hom = Y'.hom :=
    Over.w ((changeBase φ).map (Over.homMk (U := X') (V := X) U.ι rfl))
  exact (sectionComparison_restricted φ H (fibreProjection_over φ X)
    (fibreProjection_over φ X') rfl hp l U U.ι_image_top hV).mpr
    (quasiIsoOrderedCochainsOfSeparated SchemeFoundations.SeparatedCohomologyLocalization.flatBaseChange
      φ hφ X' M' hM' I' J' l' hl')

set_option backward.isDefEq.respectTransparency false in
private theorem sectionComparison_top {Y : SchemeOverRing B} (a : Y.left ⟶ X.left)
    (w : a ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom φ))
    {I : CochainComplex X.left.Modules ℕ} {J : CochainComplex Y.left.Modules ℕ}
    (l : I ⟶ ((pushforward a).mapHomologicalComplex (.up ℕ)).obj J) :
    QuasiIso (sectionComparison φ a w (.up ℕ) l ⊤) ↔
      QuasiIso (orderedCochainsComparison φ a w l) := by
  let L := ModuleCat.extendScalars.{u,u,u} φ
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  let c := ComplexShape.up ℕ
  let e₀ := topSectionsIso X
  let e₁ := topSectionsIso Y
  let d₀ := (Functor.mapHomologicalComplexCompIso (isoWhiskerRight e₀ L) c).app I
  let d₁ := (NatIso.mapHomologicalComplex e₁ c).app J
  have hh : sectionComparison φ a w c l ⊤ ≫ d₁.hom =
      d₀.hom ≫ orderedCochainsComparison φ a w l := by
    apply Hom.ext
    funext n
    let s := pushforwardAffineSectionsIso (CommRingCat.ofHom φ) a X.hom Y.hom w ⊤
    let t := pushforwardSectionsIso φ a w
    let f := (affineSections X.hom ⊤).map (l.f n) ≫ s.hom.app (J.X n)
    let g := (sectionsFunctor X).map (l.f n) ≫ t.hom.app (J.X n)
    change (L.map ((affineSections X.hom ⊤).map (l.f n)) ≫ L.map (s.hom.app (J.X n)) ≫
          adj.counit.app _) ≫ e₁.hom.app (J.X n) =
      L.map (e₀.hom.app (I.X n)) ≫ (L.map g ≫ adj.counit.app _)
    rw [← L.map_comp_assoc]
    change (L.map f ≫ adj.counit.app _) ≫ e₁.hom.app (J.X n) = _
    apply adjointSquare adj f g (e₀.hom.app (I.X n)) (e₁.hom.app (J.X n))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  rw [← quasiIso_iff_comp_right _ d₁.hom, hh, quasiIso_iff_comp_left]

set_option backward.isDefEq.respectTransparency false in
private theorem quasiIsoGlobalComparison (hφ : φ.Flat) [CompactSpace X.left]
    [QuasiSeparatedSpace X.left] (M : X.left.Modules) (hM : M.IsQuasicoherent)
    (I : InjectiveResolution M) (J : InjectiveResolution (fibreSheaf φ X M))
    (l : I.cocomplex ⟶ ((pushforward (fibreProjection φ X)).mapHomologicalComplex (.up ℕ)).obj
      J.cocomplex)
    (hl : I.ι.f 0 ≫ l.f 0 = fibreCoefficientMap φ X M ≫
      (pushforward (fibreProjection φ X)).map (J.ι.f 0)) :
    QuasiIso (orderedCochainsComparison φ (fibreProjection φ X) (fibreProjection_over φ X) l) := by
  let Y := (changeBase φ).obj X
  let a := fibreProjection φ X
  let w := fibreProjection_over φ X
  let k := extendResolutionMap (pushforward a) l
  apply (sectionComparison_top φ X a w l).mp
  apply (sectionComparison_extend_iff φ a w l ⊤).mp
  exact affineCochainsComparisonOfSeparatedOpens (CommRingCat.ofHom φ) hφ a X.hom Y.hom w k
    (modelOfInjectiveResolution I).injective (modelOfInjectiveResolution J).injective
    (fun U hU hs => (sectionComparison_extend_iff φ a w l U).mpr
      (quasiIsoSeparatedOpen φ X hφ M hM I J l hl U hU hs)) ⊤ isCompact_univ

end FlatBaseChange

open LinearAlgebraicGroups.Specs.OrderedCechComparison
  LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange CategoryTheory.Category in
set_option backward.isDefEq.respectTransparency false in
/-- Flat extension of the affine base commutes with the canonical global
cohomology of a quasi-coherent module on a quasi-compact, quasi-separated scheme. -/
theorem flatBaseChange : flatBaseChangeType.{u} := by
  intro A B _ _ φ hφ X _ _ M hM n
  let Y := (changeBase φ).obj X
  let a := fibreProjection φ X
  let w := fibreProjection_over φ X
  let L := ModuleCat.extendScalars.{u,u,u} φ
  let R := ModuleCat.restrictScalars.{u} φ
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  letI : PreservesFiniteLimits L := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  letI : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have hg : Flat (Spec.map (CommRingCat.ofHom φ)) := Flat.SpecMap_iff.mpr hφ
  letI : Flat a := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback X.hom (Spec.map (CommRingCat.ofHom φ))).flip hg
  obtain ⟨m, hm₀, _⟩ := LinearAlgebraicGroups.FlatCohomology.flatCohomologyMap
    φ a w (fibreCoefficientMap φ X M) n
  have hm : IsCohomologyMap φ a w (fibreCoefficientMap φ X M) n m := fun I J =>
    ⟨(hm₀ I J).1, fun l hl => (hm₀ I J).2 l hl⟩
  let I := injectiveResolution M
  let J := injectiveResolution (fibreSheaf φ X M)
  obtain ⟨l, hl⟩ := (hm I J).1
  letI := quasiIsoGlobalComparison φ X hφ M hM I J l hl
  let K := (groundCochains X).obj I.cocomplex
  let T := (groundCochains Y).obj J.cocomplex
  let k := sectionsComplexPullback φ a w l
  let d := orderedCochainsComparison φ a w l
  let i := I.isoRightDerivedObj (sectionsFunctor X) n
  let j := J.isoRightDerivedObj (sectionsFunctor Y) n
  let e := L.mapIso i ≪≫ ((K.sc n).mapHomologyIso L).symm ≪≫
    asIso (homologyMap d n) ≪≫ j.symm
  refine ⟨e, ?_⟩
  have he : e.hom = (adj.homEquiv _ _).symm m := by
    rw [(hm I J).2 l hl, derivedMapOfLift]
    change L.map i.hom ≫ ((K.sc n).mapHomologyIso L).inv ≫ homologyMap d n ≫ j.inv =
      (adj.homEquiv _ _).symm
        (i.hom ≫ homologyMap k n ≫ ((T.sc n).mapHomologyIso R).hom ≫ R.map j.inv)
    rw [adj.homEquiv_naturality_left_symm, ← assoc (homologyMap k n),
      adj.homEquiv_naturality_right_symm]
    have hd : ((K.sc n).mapHomologyIso L).inv ≫ homologyMap d n =
        (adj.homEquiv _ _).symm (homologyMap k n ≫ ((T.sc n).mapHomologyIso R).hom) :=
      adjointHomologyMap adj k n
    change L.map i.hom ≫ ((K.sc n).mapHomologyIso L).inv ≫ homologyMap d n ≫ j.inv =
      L.map i.hom ≫ (adj.homEquiv (K.homology n) (T.homology n)).symm
        (homologyMap k n ≫ ((T.sc n).mapHomologyIso R).hom) ≫ j.inv
    exact (congrArg (fun t => L.map i.hom ≫ t) (assoc _ _ _).symm).trans
      (congrArg (fun v => L.map i.hom ≫ v ≫ j.inv) hd)
  have he' : adj.homEquiv _ _ e.hom = m :=
    (congrArg (adj.homEquiv _ _) he).trans ((adj.homEquiv _ _).apply_symm_apply m)
  exact he'.symm ▸ hm

end SchemeFoundations.FlatAffineCochainBaseChange
