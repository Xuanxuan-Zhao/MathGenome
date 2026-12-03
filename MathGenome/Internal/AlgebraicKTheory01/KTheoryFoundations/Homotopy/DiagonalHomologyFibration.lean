import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.DiagonalHomologyFibration
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.ShortComplex.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Abelian.CommSq


/-!
# Homology of simplex preimages under the diagonal

A comparison that induces integral homology isomorphisms after every base change
in each row retains that property on the diagonal. Apply this to the external
product of a fixed-row preimage with a horizontal simplex, then pull back along
the graph of the identity to obtain the strict preimage of the diagonal simplex.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped CategoryTheory CategoryTheory.Prod Simplicial

universe u v w

namespace KTheoryFoundations.DiagonalHomologyFibration

open TopologyModelSpec (BisimplicialSet bisimplicialDiagonal normalizedIntegralChains
  normalizedIntegralHomology)
open TopologyBisimplicialSpec (rows)
open DiagonalHomologyFibrationSpec

private abbrev Ch := ChainComplex (ModuleCat.{u} ℤ) ℕ
private abbrev chains : SSet.{u} ⥤ Ch.{u} := normalizedIntegralChains

/-- A map inducing an isomorphism on integral homology in every degree. -/
private abbrev HomologyEquivalence {A B : SSet.{u}} (f : A ⟶ B) :=
  QuasiIso (chains.map f)

private lemma homologyEquivalence_iff {A B : SSet.{u}} (f : A ⟶ B) :
    HomologyEquivalence f ↔ ∀ q, IsIso ((normalizedIntegralHomology q).map f) := by
  change QuasiIso (chains.map f) ↔ _
  rw [quasiIso_iff]
  exact forall_congr' fun q ↦ quasiIsoAt_iff_isIso_homologyMap _ _

private abbrev freeAbelian : Type u ⥤ ModuleCat.{u} ℤ :=
  P202Specs.SingularChains.finsuppFunctor ℤ ℤ

private lemma freeModule_isLeftAdjoint.{r,s} (R : Type r) [CommRing R] :
    (P202Specs.SingularChains.finsuppFunctor.{r,r,max r s} R R).IsLeftAdjoint := by
  let F : Type (max r s) ⥤ ModuleCat.{max r s} R :=
    P202Specs.SingularChains.finsuppFunctor R R
  let homEquiv (X : Type (max r s)) (M : ModuleCat.{max r s} R) :
      (F.obj X ⟶ M) ≃ (X ⟶ (forget (ModuleCat.{max r s} R)).obj M) :=
    { toFun := fun f ↦ ↾fun x ↦ f (Finsupp.single x 1)
      invFun := fun g ↦ ModuleCat.ofHom (Finsupp.lift M R X g)
      left_inv := fun f ↦ by
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext'
        intro x
        apply LinearMap.ext_ring
        change Finsupp.lift M R X (fun x ↦ f (Finsupp.single x 1))
          (Finsupp.single x 1) = f (Finsupp.single x 1)
        erw [Finsupp.lift_apply, Finsupp.sum_single_index]
        · exact one_smul R _
        · exact zero_smul R _
      right_inv := fun g ↦ by
        ext x
        change Finsupp.lift M R X g (Finsupp.single x 1) = g x
        erw [Finsupp.lift_apply, Finsupp.sum_single_index]
        · exact one_smul R _
        · exact zero_smul R _ }
  exact (Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := by
        intro X Y M a b
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext'
        intro x
        apply LinearMap.ext_ring
        change Finsupp.lift M R X (fun x ↦ b (a x)) (Finsupp.single x 1) =
          Finsupp.lift M R Y b (Finsupp.mapDomain a (Finsupp.single x 1))
        rw [Finsupp.mapDomain_single]
        erw [Finsupp.lift_apply, Finsupp.lift_apply, Finsupp.sum_single_index, Finsupp.sum_single_index]
        all_goals exact zero_smul R _
      homEquiv_naturality_right := by
        intro X M N a b
        rfl } : F ⊣ forget (ModuleCat.{max r s} R)).isLeftAdjoint

private lemma freeAbelian_isLeftAdjoint : freeAbelian.{u}.IsLeftAdjoint :=
  freeModule_isLeftAdjoint.{0,u} ℤ

private lemma chains_preservesColimits.{a,b,c} [HasColimitsOfSize.{b,c} (Type a)] : PreservesColimitsOfSize.{b,c} chains.{a} := by
  let F := freeAbelian.{a}
  have : F.IsLeftAdjoint := freeAbelian_isLeftAdjoint
  let E := CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{a} ℤ)
  have : PreservesColimitsOfSize.{b,c} F := inferInstance
  have : PreservesColimitsOfSize.{b,c} ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj F) :=
    inferInstance
  have : PreservesColimitsOfSize.{b,c} E.functor := inferInstance
  change PreservesColimitsOfSize.{b,c}
    (((Functor.whiskeringRight _ _ _).obj F) ⋙ E.functor)
  infer_instance

private lemma chains_map_mono {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (chains.map f) := by
  let F := freeAbelian.{u}
  let E := CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} ℤ)
  let g := ((Functor.whiskeringRight _ _ _).obj F).map f
  have : Mono g := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    rw [show g.app k = F.map (f.app k) from rfl, ModuleCat.mono_iff_injective]
    exact Finsupp.mapDomain_injective (injective_of_mono (f.app k))
  change Mono (E.functor.map g)
  infer_instance

private lemma quasiIso_biprod_map {A B A' B' : Ch.{u}} (a : A ⟶ A') (b : B ⟶ B')
    [QuasiIso a] [QuasiIso b] : QuasiIso (biprod.map a b) := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (.down ℕ) q
  change IsIso (H.map (biprod.map a b))
  have : H.Additive := inferInstanceAs
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (.down ℕ) q).Additive)
  have : PreservesBiproductsOfShape WalkingPair H :=
    (Functor.preservesFiniteBiproductsOfAdditive H).preserves
  have : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBiproducts H
  have h : H.map (biprod.map a b) ≫ (H.mapBiprod A' B').hom =
      (H.mapBiprod A B).hom ≫ biprod.map (H.map a) (H.map b) := by
    apply biprod.hom_ext
    · simp only [Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst, biprod.map_fst,
        biprod.lift_fst_assoc, ← Functor.map_comp]
    · simp only [Functor.mapBiprod_hom, Category.assoc, biprod.lift_snd, biprod.map_snd,
        biprod.lift_snd_assoc, ← Functor.map_comp]
  have : IsIso (H.map a) := inferInstanceAs (IsIso (HomologicalComplex.homologyMap a q))
  have : IsIso (H.map b) := inferInstanceAs (IsIso (HomologicalComplex.homologyMap b q))
  have : IsIso (H.map (biprod.map a b) ≫ (H.mapBiprod A' B').hom) := by
    rw [h]
    let e := biprod.mapIso (asIso (H.map a)) (asIso (H.map b))
    exact inferInstanceAs (IsIso ((H.mapBiprod A B).hom ≫ e.hom))
  exact IsIso.of_isIso_comp_right _ (H.mapBiprod A' B').hom

private lemma pushoutShortComplex_shortExact {A B C D : Ch.{u}}
    {a : A ⟶ B} [Mono a] {b : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout a b i j) : h.shortComplex.ShortExact := by
  have hm : Mono h.shortComplex.f := by
    change Mono (biprod.lift a (-b))
    exact mono_of_mono_fac (biprod.lift_fst a (-b))
  exact ShortComplex.ShortExact.mk' h.exact_shortComplex hm h.epi_shortComplex_g

private lemma quasiIso_of_pushout {A B C D A' B' C' D' : Ch.{u}}
    {a : A ⟶ B} [Mono a] {b : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    {a' : A' ⟶ B'} [Mono a'] {b' : A' ⟶ C'} {i' : B' ⟶ D'} {j' : C' ⟶ D'}
    (h : IsPushout a b i j) (h' : IsPushout a' b' i' j')
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C') (fD : D ⟶ D')
    (ha : a ≫ fB = fA ≫ a') (hb : b ≫ fC = fA ≫ b')
    (hi : i ≫ fD = fB ≫ i') (hj : j ≫ fD = fC ≫ j')
    [QuasiIso fA] [QuasiIso fB] [QuasiIso fC] : QuasiIso fD := by
  let φ : h.shortComplex ⟶ h'.shortComplex :=
    { τ₁ := fA
      τ₂ := biprod.map fB fC
      τ₃ := fD
      comm₁₂ := by
        apply biprod.hom_ext <;> simp [CommSq.shortComplex, ha, hb]
      comm₂₃ := by
        apply biprod.hom_ext' <;> simp [CommSq.shortComplex, hi, hj] }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ (pushoutShortComplex_shortExact h)
    (pushoutShortComplex_shortExact h') ‹QuasiIso fA› (quasiIso_biprod_map fB fC)

/-- Integral homology equivalences are closed under maps of pushouts along monomorphisms. -/
private lemma homologyEquivalence_of_pushout
    {A B C D A' B' C' D' : SSet.{u}}
    {a : A ⟶ B} [Mono a] {b : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    {a' : A' ⟶ B'} [Mono a'] {b' : A' ⟶ C'} {i' : B' ⟶ D'} {j' : C' ⟶ D'}
    (h : IsPushout a b i j) (h' : IsPushout a' b' i' j')
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C') (fD : D ⟶ D')
    (ha : a ≫ fB = fA ≫ a') (hb : b ≫ fC = fA ≫ b')
    (hi : i ≫ fD = fB ≫ i') (hj : j ≫ fD = fC ≫ j')
    (hA : HomologyEquivalence fA) (hB : HomologyEquivalence fB)
    (hC : HomologyEquivalence fC) : HomologyEquivalence fD := by
  have : PreservesColimitsOfSize.{0,0} (chains : SSet.{u} ⥤ Ch.{u}) := chains_preservesColimits.{u,0,0}
  have := chains_map_mono a
  have := chains_map_mono a'
  exact quasiIso_of_pushout (h.map chains) (h'.map chains)
    (chains.map fA) (chains.map fB) (chains.map fC) (chains.map fD)
    (by simpa only [Functor.map_comp] using congrArg chains.map ha)
    (by simpa only [Functor.map_comp] using congrArg chains.map hb)
    (by simpa only [Functor.map_comp] using congrArg chains.map hi)
    (by simpa only [Functor.map_comp] using congrArg chains.map hj)


section ExactColimits

variable {J : Type v} [Category.{w} J]
variable {C : Type*} [Category* C] [Abelian C]
variable [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

private def homologyIsColimit (F : J ⥤ ShortComplex C) (c : Cocone F)
    (h₁ : IsColimit (ShortComplex.π₁.mapCocone c))
    (h₂ : IsColimit (ShortComplex.π₂.mapCocone c))
    (h₃ : IsColimit (ShortComplex.π₃.mapCocone c)) :
    IsColimit ((ShortComplex.homologyFunctor C).mapCocone c) := by
  let S := (ShortComplex.functorEquivalence J C).inverse.obj F
  let e₁ : colimit S.X₁ ≅ c.pt.X₁ :=
    (colimit.isColimit _).coconePointUniqueUpToIso h₁
  let e₂ : colimit S.X₂ ≅ c.pt.X₂ :=
    (colimit.isColimit _).coconePointUniqueUpToIso h₂
  let e₃ : colimit S.X₃ ≅ c.pt.X₃ :=
    (colimit.isColimit _).coconePointUniqueUpToIso h₃
  have h₁' (j) : colimit.ι S.X₁ j ≫ e₁.hom = (c.ι.app j).τ₁ :=
    (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom h₁ j
  have h₂' (j) : colimit.ι S.X₂ j ≫ e₂.hom = (c.ι.app j).τ₂ :=
    (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom h₂ j
  have h₃' (j) : colimit.ι S.X₃ j ≫ e₃.hom = (c.ι.app j).τ₃ :=
    (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom h₃ j
  let e : S.map colim ≅ c.pt := ShortComplex.isoMk e₁ e₂ e₃ (by
    change e₁.hom ≫ c.pt.f = colimMap S.f ≫ e₂.hom
    apply colimit.hom_ext
    intro j
    rw [← Category.assoc, h₁', ι_colimMap_assoc, h₂']
    exact (c.ι.app j).comm₁₂) (by
    change e₂.hom ≫ c.pt.g = colimMap S.g ≫ e₃.hom
    apply colimit.hom_ext
    intro j
    rw [← Category.assoc, h₂', ι_colimMap_assoc, h₃']
    exact (c.ι.app j).comm₂₃)
  let eval := evaluation J C
  let E : F ⋙ ShortComplex.homologyFunctor C ≅ S.homology :=
    NatIso.ofComponents (fun j ↦ S.mapHomologyIso (eval.obj j)) (by
      intro j k a
      let τ := eval.map a
      change ShortComplex.homologyMap (S.mapNatTrans τ) ≫
        (S.mapHomologyIso (eval.obj k)).hom =
        (S.mapHomologyIso (eval.obj j)).hom ≫ τ.app S.homology
      rw [NatTrans.app_homology τ S, Iso.hom_inv_id_assoc])
  let H := ShortComplex.homologyFunctor C
  let step : colimit (F ⋙ H) ≅ c.pt.homology :=
    colim.mapIso E ≪≫ (S.mapHomologyIso colim).symm ≪≫ H.mapIso e
  refine IsColimit.ofIsoColimit (colimit.isColimit _)
    (Cocone.ext (c' := H.mapCocone c) step (fun j ↦ ?_))
  let τ : eval.obj j ⟶ colim :=
    { app := fun D ↦ colimit.ι D j
      naturality := fun _ _ f ↦ (ι_colimMap f j).symm }
  change colimit.ι _ j ≫ colimMap E.hom ≫
    (S.mapHomologyIso colim).inv ≫ ShortComplex.homologyMap e.hom =
      ShortComplex.homologyMap (c.ι.app j)
  rw [ι_colimMap_assoc]
  change (S.mapHomologyIso (eval.obj j)).hom ≫ τ.app S.homology ≫
    (S.mapHomologyIso colim).inv ≫ ShortComplex.homologyMap e.hom = _
  rw [NatTrans.app_homology τ S]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← ShortComplex.homologyMap_comp]
  congr 1
  apply ShortComplex.Hom.ext
  · exact h₁' j
  · exact h₂' j
  · exact h₃' j

private lemma complexHomologyPreservesColimits {ι : Type*} (shape : ComplexShape ι) (q : ι) :
    PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor C shape q) where
  preservesColimit {F} :=
    ⟨fun {c} hc ↦ ⟨by
      change IsColimit ((ShortComplex.homologyFunctor C).mapCocone
        ((HomologicalComplex.shortComplexFunctor C shape q).mapCocone c))
      apply homologyIsColimit
      · exact isColimitOfPreserves (HomologicalComplex.eval C shape (shape.prev q)) hc
      · exact isColimitOfPreserves (HomologicalComplex.eval C shape q) hc
      · exact isColimitOfPreserves (HomologicalComplex.eval C shape (shape.next q)) hc⟩⟩

end ExactColimits

private lemma homologyEquivalence_of_colimit
    {J : Type v} [Category.{w} J] [HasColimitsOfShape J (Type u)]
    [HasColimitsOfShape J (ModuleCat.{u} ℤ)]
    [HasExactColimitsOfShape J (ModuleCat.{u} ℤ)]
    {F G : J ⥤ SSet.{u}} (φ : F ⟶ G)
    {c : Cocone F} {d : Cocone G} (hc : IsColimit c) (hd : IsColimit d)
    (g : c.pt ⟶ d.pt) (hg : ∀ j, c.ι.app j ≫ g = φ.app j ≫ d.ι.app j)
    (h : ∀ j, HomologyEquivalence (φ.app j)) : HomologyEquivalence g := by
  have : PreservesColimitsOfShape J freeAbelian.{u} := by
    have : freeAbelian.{u}.IsLeftAdjoint := freeAbelian_isLeftAdjoint
    infer_instance
  have : PreservesColimitsOfShape J chains.{u} := by
    change PreservesColimitsOfShape J
      (((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj freeAbelian.{u}) ⋙
        (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} ℤ)).functor)
    infer_instance
  rw [homologyEquivalence_iff]
  intro q
  let H := normalizedIntegralHomology.{u} q
  have : PreservesColimitsOfShape J
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (.down ℕ) q) :=
    complexHomologyPreservesColimits _ _
  have : PreservesColimitsOfShape J H := inferInstanceAs (PreservesColimitsOfShape J
    (chains ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (.down ℕ) q))
  let α := Functor.whiskerRight φ H
  have : ∀ j, IsIso (α.app j) := fun j ↦ (homologyEquivalence_iff _).mp (h j) q
  have : IsIso α := (NatTrans.isIso_iff_isIso_app α).2 ‹_›
  let e := (isColimitOfPreserves H hc).coconePointUniqueUpToIso (colimit.isColimit _)
  let e' := (isColimitOfPreserves H hd).coconePointUniqueUpToIso (colimit.isColimit _)
  have comm : H.map g ≫ e'.hom = e.hom ≫ colim.map α := by
    apply (isColimitOfPreserves H hc).hom_ext
    intro j
    change H.map (c.ι.app j) ≫ H.map g ≫ e'.hom =
      H.map (c.ι.app j) ≫ e.hom ≫ colim.map α
    have he : H.map (c.ι.app j) ≫ e.hom = colimit.ι (F ⋙ H) j :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (isColimitOfPreserves H hc)
        (colimit.isColimit _) j
    have he' : H.map (d.ι.app j) ≫ e'.hom = colimit.ι (G ⋙ H) j :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (isColimitOfPreserves H hd)
        (colimit.isColimit _) j
    rw [← H.map_comp_assoc, hg, H.map_comp, Category.assoc, he', ← Category.assoc
      (H.map (c.ι.app j)), he]
    exact (ι_colimMap α j).symm
  have : IsIso (H.map g ≫ e'.hom) := by rw [comm]; infer_instance
  exact IsIso.of_isIso_comp_right _ e'.hom


open private baseChangeMap baseChangeMap_natural changeBase changeBase_isPullback
  changeBase_isPushout pullbackCofan pullbackCofan_isColimit
  dimension_skeleton_eq_top bottomSkeleton_eq preimageRestriction preimageRestriction_isPullback
  mapSubcomplex mapSubcomplex_ι mapSubcomplex_comp_homOfLE
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private lemma homologyEquivalence_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : HomologyEquivalence f) (hg : HomologyEquivalence g) :
    HomologyEquivalence (f ≫ g) := by
  change QuasiIso (chains.map (f ≫ g))
  rw [Functor.map_comp]
  infer_instance

private lemma homologyEquivalence_cancel_left {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : HomologyEquivalence f) (h : HomologyEquivalence (f ≫ g)) :
    HomologyEquivalence g := by
  change QuasiIso (chains.map (f ≫ g)) at h
  rw [Functor.map_comp] at h
  exact quasiIso_of_comp_left (chains.map f) (chains.map g)

private lemma homologyEquivalence_cancel_right {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hg : HomologyEquivalence g) (h : HomologyEquivalence (f ≫ g)) :
    HomologyEquivalence f := by
  change QuasiIso (chains.map (f ≫ g)) at h
  rw [Functor.map_comp] at h
  exact quasiIso_of_comp_right (chains.map f) (chains.map g)

private lemma homologyEquivalence_baseChange_pushout
    {X Y S A B C D : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ q = p) (s : D ⟶ S)
    {a : A ⟶ B} [Mono a] {b : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (Q : IsPushout a b i j)
    (ha : HomologyEquivalence (baseChangeMap f hf ((a ≫ i) ≫ s)))
    (hi : HomologyEquivalence (baseChangeMap f hf (i ≫ s)))
    (hj : HomologyEquivalence (baseChangeMap f hf (j ≫ s))) :
    HomologyEquivalence (baseChangeMap f hf s) := by
  have := (changeBase_isPullback p a (a := (a ≫ i) ≫ s) (b := i ≫ s) (by simp)).mono_fst_of_mono
  have := (changeBase_isPullback q a (a := (a ≫ i) ≫ s) (b := i ≫ s) (by simp)).mono_fst_of_mono
  exact homologyEquivalence_of_pushout
    (changeBase_isPushout p s Q) (changeBase_isPushout q s Q) _ _ _ _
    (baseChangeMap_natural f hf a _) (baseChangeMap_natural f hf b _)
    (baseChangeMap_natural f hf i _) (baseChangeMap_natural f hf j _) ha hi hj

private lemma homologyEquivalence_baseChange_coproduct
    {J : Type u} {U : J → SSet.{u}} {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (f : X ⟶ Y) (hf : f ≫ q = p) (s : (∐ U) ⟶ S)
    (h : ∀ j, HomologyEquivalence (baseChangeMap f hf (Sigma.ι U j ≫ s))) :
    HomologyEquivalence (baseChangeMap f hf s) := by
  let α : Discrete.functor (fun j ↦ pullback p (Sigma.ι U j ≫ s)) ⟶
      Discrete.functor (fun j ↦ pullback q (Sigma.ι U j ≫ s)) :=
    Discrete.natTrans (fun j ↦ baseChangeMap f hf (Sigma.ι U j.as ≫ s))
  have : HasExactColimitsOfShape (Discrete J) (ModuleCat.{u} ℤ) :=
    HasExactColimitsOfShape.domain_of_functor (Discrete J)
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})
  apply homologyEquivalence_of_colimit α (pullbackCofan_isColimit p s)
    (pullbackCofan_isColimit q s) (baseChangeMap f hf s) _ (fun j ↦ h j.as)
  intro j
  exact baseChangeMap_natural f hf (Sigma.ι U j.as) rfl

private lemma homologyEquivalence_baseChange_of_iso {X Y S U V : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (f : X ⟶ Y) (hf : f ≫ q = p)
    {a : U ⟶ S} {b : V ⟶ S} (i : U ⟶ V) [IsIso i]
    (hi : i ≫ b = a) (h : HomologyEquivalence (baseChangeMap f hf a)) :
    HomologyEquivalence (baseChangeMap f hf b) := by
  have : IsIso (changeBase p i hi) := inferInstanceAs
    (IsIso (pullback.map p a p b (𝟙 _) i (𝟙 _) _ _))
  have : IsIso (changeBase q i hi) := inferInstanceAs
    (IsIso (pullback.map q a q b (𝟙 _) i (𝟙 _) _ _))
  apply homologyEquivalence_cancel_left (f := changeBase p i hi) (by infer_instance)
  rw [baseChangeMap_natural f hf i hi]
  exact homologyEquivalence_comp h (by infer_instance)

private lemma homologyEquivalence_baseChange_bottom
    {X Y S Z : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ q = p) (a : Z ⟶ S) :
    HomologyEquivalence (baseChangeMap f hf ((⊥ : Z.Subcomplex).ι ≫ a)) := by
  let b := (⊥ : Z.Subcomplex).ι ≫ a
  let g := baseChangeMap f hf b
  have : IsIso g := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    have empty (x : (⊥ : Z.Subcomplex).toSSet.obj n) : False := x.property
    exact ⟨fun x ↦ (empty ((pullback.snd p b).app n x)).elim,
      fun y ↦ (empty ((pullback.snd q b).app n y)).elim⟩
  exact inferInstanceAs (QuasiIso (chains.map g))

open SSet.relativeCellComplexOfMono in
private theorem homologyEquivalence_baseChange_skeleton
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ q = p)
    (h : ∀ (d : ℕ) (a : (Δ[d] : SSet.{u}) ⟶ S), HomologyEquivalence (baseChangeMap f hf a))
    (n : ℕ) (Z : SSet.{u}) (a : Z ⟶ S) :
    HomologyEquivalence (baseChangeMap f hf ((Z.skeleton n).ι ≫ a)) := by
  induction n generalizing Z a with
  | zero =>
    rw [SSet.skeleton_zero]
    exact homologyEquivalence_baseChange_bottom f hf a
  | succ n ih =>
    let k := (⊥ : Z.Subcomplex).ι
    let an := (SSet.skeletonOfMono k (n + 1)).ι ≫ a
    let R := isPushout k n
    have hstage : HomologyEquivalence (baseChangeMap f hf an) := by
      apply homologyEquivalence_baseChange_pushout f hf an R.flip
      · apply homologyEquivalence_baseChange_coproduct f hf
        intro c
        let d : (∂Δ[n] : SSet.{u}) ⟶ S :=
          c.ιSigmaBoundary ≫ (l k n ≫ b k n) ≫ an
        have hd : HomologyEquivalence (baseChangeMap f hf (((∂Δ[n] : SSet.{u}).skeleton n).ι ≫ d)) :=
          ih _ d
        have : IsIso (((∂Δ[n] : SSet.{u}).skeleton n).ι) :=
          (Subfunctor.eq_top_iff_isIso _).mp (dimension_skeleton_eq_top _ n)
        exact homologyEquivalence_baseChange_of_iso f hf _ rfl hd
      · exact homologyEquivalence_baseChange_coproduct f hf (b k n ≫ an) (fun c ↦ h n _)
      · have hh : r k n ≫ an = (SSet.skeletonOfMono k n).ι ≫ a := by
          rw [← Category.assoc, SSet.Subcomplex.homOfLE_ι]
        rw [hh, bottomSkeleton_eq]
        exact ih _ _
    change HomologyEquivalence
      (baseChangeMap f hf ((SSet.skeletonOfMono (⊥ : Z.Subcomplex).ι (n + 1)).ι ≫ a)) at hstage
    rwa [bottomSkeleton_eq Z] at hstage

private def subcomplexStages {X : SSet.{u}} (A : ℕ → X.Subcomplex) (hA : Monotone A) :
    ℕ ⥤ SSet.{u} :=
  hA.functor ⋙ SSet.Subcomplex.toSSetFunctor

private def subcomplexStagesCocone {X : SSet.{u}} (A : ℕ → X.Subcomplex) (hA : Monotone A) :
    Cocone (subcomplexStages A hA) where
  pt := X
  ι := { app := fun n ↦ (A n).ι }

private def subcomplexStagesIsColimit {X : SSet.{u}} (A : ℕ → X.Subcomplex) (hA : Monotone A)
    (h : ⨆ n, A n = ⊤) : IsColimit (subcomplexStagesCocone A hA) := by
  let c := Preorder.colimitCoconeOfIsLUB hA.functor
    (pt := ⊤) (by
      change IsLUB (Set.range A) (⊤ : X.Subcomplex)
      rw [← h]
      exact isLUB_iSup)
  let e : SSet.Subcomplex.toSSetFunctor.mapCocone c.cocone ≅ subcomplexStagesCocone A hA :=
    Cocone.ext (SSet.Subcomplex.topIso X) (by intro n; rfl)
  exact IsColimit.ofIsoColimit (isColimitOfPreserves SSet.Subcomplex.toSSetFunctor c.isColimit) e

private lemma homologyEquivalence_of_subcomplexStages {X Y : SSet.{u}} (f : X ⟶ Y)
    (A : ℕ → X.Subcomplex) (B : ℕ → Y.Subcomplex) (hA : Monotone A) (hB : Monotone B)
    (hAtop : ⨆ n, A n = ⊤) (hBtop : ⨆ n, B n = ⊤)
    (h : ∀ n, A n ≤ (B n).preimage f)
    (he : ∀ n, HomologyEquivalence (mapSubcomplex f (h n))) :
    HomologyEquivalence f := by
  let α : subcomplexStages A hA ⟶ subcomplexStages B hB :=
    { app := fun n ↦ mapSubcomplex f (h n)
      naturality := fun n m g ↦ mapSubcomplex_comp_homOfLE f (h n) (h m)
        (hA (leOfHom g)) (hB (leOfHom g)) }
  have : AB5OfSize.{0,0} AddCommGrpCat.{u} := AB5OfSize_shrink.{0,0,u,u} _
  have : HasExactColimitsOfShape ℕ (ModuleCat.{u} ℤ) :=
    HasExactColimitsOfShape.domain_of_functor ℕ (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})
  exact homologyEquivalence_of_colimit α (subcomplexStagesIsColimit A hA hAtop)
    (subcomplexStagesIsColimit B hB hBtop) f (fun n ↦ (mapSubcomplex_ι f (h n)).symm) he

private lemma homologyEquivalence_preimageRestriction {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ q = p) (B : S.Subcomplex)
    (g : (B.preimage p : SSet.{u}) ⟶ B.preimage q)
    (hg : g ≫ (B.preimage q).ι = (B.preimage p).ι ≫ f)
    (h : HomologyEquivalence (baseChangeMap f hf B.ι)) : HomologyEquivalence g := by
  let Qx := preimageRestriction_isPullback p B
  let Qy := preimageRestriction_isPullback q B
  let ex := Qx.isoIsPullback _ _ (IsPullback.of_hasPullback p B.ι)
  let ey := Qy.isoIsPullback _ _ (IsPullback.of_hasPullback q B.ι)
  have w : g ≫ ey.hom = ex.hom ≫ baseChangeMap f hf B.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, hg]
      simp only [Category.assoc, baseChangeMap, pullback.lift_fst]
      rw [← Category.assoc, IsPullback.isoIsPullback_hom_fst]
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd]
      simp only [Category.assoc, baseChangeMap, pullback.lift_snd, Category.comp_id]
      rw [IsPullback.isoIsPullback_hom_snd]
      apply (cancel_mono B.ι).mp
      rw [Category.assoc, show preimageRestriction q B ≫ B.ι = (B.preimage q).ι ≫ q from rfl,
        ← Category.assoc, hg, Category.assoc, hf]
      rfl
  exact homologyEquivalence_cancel_right (g := ey.hom) (by infer_instance)
    (w.symm ▸ homologyEquivalence_comp (f := ex.hom) (by infer_instance) h)

/-- A map over a simplicial base that is an integral homology equivalence
after pullback to each simplex is such an equivalence after any base change. -/
private theorem homologyEquivalence_baseChange
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (f : X ⟶ Y) (hf : f ≫ q = p)
    (h : ∀ (d : ℕ) (a : (Δ[d] : SSet.{u}) ⟶ S), HomologyEquivalence (baseChangeMap f hf a))
    {T : SSet.{u}} (t : T ⟶ S) :
    HomologyEquivalence (baseChangeMap f hf t) := by
  let F := baseChangeMap f hf t
  let p' := pullback.snd p t
  let q' := pullback.snd q t
  have w : F ≫ q' = p' := by simp [F, p', q', baseChangeMap]
  let A (n : ℕ) := (T.skeleton n).preimage p'
  let B (n : ℕ) := (T.skeleton n).preimage q'
  have hA : Monotone A := fun _ _ h ↦ SSet.Subcomplex.preimage_monotone _ (T.skeleton.monotone h)
  have hB : Monotone B := fun _ _ h ↦ SSet.Subcomplex.preimage_monotone _ (T.skeleton.monotone h)
  have top : ⨆ n, T.skeleton n = ⊤ := by
    ext k x
    obtain ⟨⟨d⟩, rfl⟩ := Opposite.op_surjective k
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.mem_univ, iff_true]
    exact ⟨d + 1, T.mem_skeleton x (Nat.lt_succ_self d)⟩
  have hAtop : ⨆ n, A n = ⊤ := by
    rw [show (⨆ n, A n) = (⨆ n, T.skeleton n).preimage p' from (SSet.Subcomplex.preimage_iSup _ _).symm, top]
    rfl
  have hBtop : ⨆ n, B n = ⊤ := by
    rw [show (⨆ n, B n) = (⨆ n, T.skeleton n).preimage q' from (SSet.Subcomplex.preimage_iSup _ _).symm, top]
    rfl
  have hmap (n) : A n ≤ (B n).preimage F := by
    intro k x hx
    change q'.app k (F.app k x) ∈ (T.skeleton n).obj k
    rw [← NatTrans.comp_app_apply, w]
    exact hx
  apply homologyEquivalence_of_subcomplexStages F A B hA hB hAtop hBtop hmap
  intro n
  let a := (T.skeleton n).ι
  let ex := (changeBase_isPullback p a (a := a ≫ t) (b := t) rfl).isoIsPullback
    _ _ (IsPullback.of_hasPullback p' a)
  let ey := (changeBase_isPullback q a (a := a ≫ t) (b := t) rfl).isoIsPullback
    _ _ (IsPullback.of_hasPullback q' a)
  have ecomm : ex.hom ≫ baseChangeMap F w a = baseChangeMap f hf (a ≫ t) ≫ ey.hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, baseChangeMap, pullback.lift_fst, IsPullback.isoIsPullback_hom_fst,
        ex, ey]
      rw [← Category.assoc ex.hom,
        show ex.hom ≫ pullback.fst p' a = changeBase p a (a := a ≫ t) (b := t) rfl from
          IsPullback.isoIsPullback_hom_fst _ _ _ _]
      exact baseChangeMap_natural f hf a rfl
    · simp [baseChangeMap, ex, ey]
  apply homologyEquivalence_preimageRestriction F w (T.skeleton n) _ (mapSubcomplex_ι F _)
  apply homologyEquivalence_cancel_left (f := ex.hom) (by infer_instance)
  rw [ecomm]
  exact homologyEquivalence_comp (homologyEquivalence_baseChange_skeleton f hf h n T t)
    (by infer_instance)


/-- A comparison over a common base that induces a homology equivalence
after every strict base change. -/
private def RelativeHomologyEquivalence {X Y S : SSet.{u}} (f : X ⟶ Y) (q : Y ⟶ S) : Prop :=
  ∀ (T : SSet.{u}) (t : T ⟶ S),
    HomologyEquivalence (changeBase t f (a := f ≫ q) (b := q) rfl)

private lemma relativeHomologyEquivalence_iff
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (f : X ⟶ Y) (hf : f ≫ q = p) :
    RelativeHomologyEquivalence f q ↔ ∀ {T : SSet.{u}} (t : T ⟶ S),
      HomologyEquivalence (baseChangeMap f hf t) := by
  subst p
  have eq {T : SSet.{u}} (t : T ⟶ S) :
      (pullbackSymmetry (f ≫ q) t).hom ≫ changeBase t f (a := f ≫ q) (b := q) rfl =
        baseChangeMap f rfl t ≫ (pullbackSymmetry q t).hom := by
    apply pullback.hom_ext <;> simp [changeBase, baseChangeMap, pullbackSymmetry]
  constructor
  · intro h T t
    apply homologyEquivalence_cancel_right (g := (pullbackSymmetry q t).hom) (by infer_instance)
    rw [← eq t]
    exact homologyEquivalence_comp (by infer_instance) (h T t)
  · intro h T t
    apply homologyEquivalence_cancel_left (f := (pullbackSymmetry (f ≫ q) t).hom)
      (by infer_instance)
    rw [eq t]
    exact homologyEquivalence_comp (h t) (by infer_instance)

private lemma relativeHomologyEquivalence_iso
    {X Y S : SSet.{u}} (f : X ⟶ Y) [IsIso f] (q : Y ⟶ S) :
    RelativeHomologyEquivalence f q := by
  intro T t
  change QuasiIso (chains.map (pullback.map t (f ≫ q) t q (𝟙 _) f (𝟙 _) _ _))
  infer_instance

private lemma RelativeHomologyEquivalence.changeBase
    {X Y S T : SSet.{u}} {f : X ⟶ Y} {p : X ⟶ S} {q : Y ⟶ S}
    (h : RelativeHomologyEquivalence f q) (t : T ⟶ S) (w : f ≫ q = p) :
    HomologyEquivalence (changeBase t f (a := p) (b := q) w) := by
  subst p
  exact h T t

private lemma relativeHomologyEquivalence_of_iso_square
    {X Y X' Y' S : SSet.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'} {q : Y' ⟶ S}
    (a : X ≅ X') (b : Y ≅ Y') (w : a.hom ≫ g = f ≫ b.hom)
    (h : RelativeHomologyEquivalence f (b.hom ≫ q)) : RelativeHomologyEquivalence g q := by
  intro T t
  let k := changeBase t a.hom (a := f ≫ b.hom ≫ q) (b := g ≫ q) (by rw [← Category.assoc, w, Category.assoc])
  let l := changeBase t b.hom (a := b.hom ≫ q) (b := q) rfl
  have : IsIso k := inferInstanceAs (IsIso (pullback.map _ _ _ _ (𝟙 _) a.hom (𝟙 _) _ _))
  have : IsIso l := inferInstanceAs (IsIso (pullback.map _ _ _ _ (𝟙 _) b.hom (𝟙 _) _ _))
  have e : k ≫ changeBase t g (a := g ≫ q) rfl =
      changeBase t f (a := f ≫ b.hom ≫ q) rfl ≫ l := by
    apply pullback.hom_ext
    · simp [k, l, changeBase]
    · simpa [k, l, changeBase, Category.assoc] using congrArg (pullback.snd t (f ≫ b.hom ≫ q) ≫ ·) w
  apply homologyEquivalence_cancel_left (f := k) (by infer_instance)
  rw [e]
  exact homologyEquivalence_comp (h T t) (by infer_instance)

private lemma homologyEquivalence_of_pullbacks
    {X Y T S P Q : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {t : T ⟶ S}
    {p₁ : P ⟶ T} {p₂ : P ⟶ X} {q₁ : Q ⟶ T} {q₂ : Q ⟶ Y}
    (hp : IsPullback p₁ p₂ t p) (hq : IsPullback q₁ q₂ t q)
    (f : X ⟶ Y) (hf : f ≫ q = p) (g : P ⟶ Q)
    (h₁ : g ≫ q₁ = p₁) (h₂ : g ≫ q₂ = p₂ ≫ f)
    (h : HomologyEquivalence (changeBase t f (a := p) (b := q) hf)) :
    HomologyEquivalence g := by
  let a := hp.isoIsPullback _ _ (IsPullback.of_hasPullback t p)
  let b := hq.isoIsPullback _ _ (IsPullback.of_hasPullback t q)
  have w : g ≫ b.hom = a.hom ≫ changeBase t f (a := p) (b := q) hf := by
    apply pullback.hom_ext
    · simp [a, b, changeBase, h₁]
    · simp [a, b, changeBase, h₂]
  apply homologyEquivalence_cancel_right (g := b.hom) (by infer_instance)
  rw [w]
  exact homologyEquivalence_comp (by infer_instance) h

private lemma relativeHomologyEquivalence_postcomp
    {X Y S D : SSet.{u}} {f : X ⟶ Y} {q : Y ⟶ S}
    (h : RelativeHomologyEquivalence f q) (s : S ⟶ D) :
    RelativeHomologyEquivalence f (q ≫ s) := by
  intro T t
  let a := changeBase t (f ≫ q) (a := f ≫ q ≫ s) (b := s) (by simp)
  let b := changeBase t q (a := q ≫ s) (b := s) rfl
  let g := changeBase t f (a := f ≫ q ≫ s) (b := q ≫ s) rfl
  apply homologyEquivalence_of_pullbacks
    (changeBase_isPullback t (f ≫ q) (a := f ≫ q ≫ s) (b := s) (by simp))
    (changeBase_isPullback t q (a := q ≫ s) (b := s) rfl) f (p := f ≫ q) rfl g
  · change g ≫ b = a
    apply pullback.hom_ext <;> simp [g, a, b, changeBase]
  · simp [g, changeBase]
  · exact h _ (pullback.snd t s)

private lemma relativeHomologyEquivalence_of_pushout
    {A B C D A' B' C' D' S : SSet.{u}}
    {a : A ⟶ B} [Mono a] {b : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    {a' : A' ⟶ B'} [Mono a'] {b' : A' ⟶ C'} {i' : B' ⟶ D'} {j' : C' ⟶ D'}
    (h : IsPushout a b i j) (h' : IsPushout a' b' i' j')
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C') (fD : D ⟶ D')
    (ha : a ≫ fB = fA ≫ a') (hb : b ≫ fC = fA ≫ b')
    (hi : i ≫ fD = fB ≫ i') (hj : j ≫ fD = fC ≫ j')
    (q : D' ⟶ S)
    (hA : RelativeHomologyEquivalence fA ((a' ≫ i') ≫ q))
    (hB : RelativeHomologyEquivalence fB (i' ≫ q))
    (hC : RelativeHomologyEquivalence fC (j' ≫ q)) :
    RelativeHomologyEquivalence fD q := by
  intro T t
  let qA := (a' ≫ i') ≫ q
  let qB := i' ≫ q
  let qC := j' ≫ q
  have eqA : (a ≫ i) ≫ fD ≫ q = fA ≫ qA := by
    simp [qA, Category.assoc, reassoc_of% hi, reassoc_of% ha]
  have eqB : i ≫ fD ≫ q = fB ≫ qB := by simp [qB, reassoc_of% hi]
  have eqC : j ≫ fD ≫ q = fC ≫ qC := by simp [qC, reassoc_of% hj]
  let gA := changeBase t fA (a := (a ≫ i) ≫ fD ≫ q) (b := qA) eqA.symm
  let gB := changeBase t fB (a := i ≫ fD ≫ q) (b := qB) eqB.symm
  let gC := changeBase t fC (a := j ≫ fD ≫ q) (b := qC) eqC.symm
  have := (changeBase_isPullback t a (a := (a ≫ i) ≫ fD ≫ q)
    (b := i ≫ fD ≫ q) (by simp)).mono_fst_of_mono
  have := (changeBase_isPullback t a' (a := qA) (b := qB) (by simp [qA, qB])).mono_fst_of_mono
  refine homologyEquivalence_of_pushout (changeBase_isPushout t (fD ≫ q) h)
    (changeBase_isPushout t q h') gA gB gC _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply pullback.hom_ext
    · simp [gA, gB, qA, qB, changeBase, Category.assoc]
    · simpa [gA, gB, qA, qB, qC, changeBase, Category.assoc] using
        congrArg (pullback.snd t _ ≫ ·) ha
  · apply pullback.hom_ext
    · simp [gA, gC, qA, qC, changeBase, Category.assoc]
    · simpa [gA, gC, qA, qB, qC, changeBase, Category.assoc] using
        congrArg (pullback.snd t _ ≫ ·) hb
  · apply pullback.hom_ext
    · simp [gB, qB, changeBase, Category.assoc]
    · simpa [gB, qA, qB, qC, changeBase, Category.assoc] using
        congrArg (pullback.snd t _ ≫ ·) hi
  · apply pullback.hom_ext
    · simp [gC, qC, changeBase, Category.assoc]
    · simpa [gC, qA, qB, qC, changeBase, Category.assoc] using
        congrArg (pullback.snd t _ ≫ ·) hj
  · exact hA.changeBase t eqA.symm
  · exact hB.changeBase t eqB.symm
  · exact hC.changeBase t eqC.symm


open private SimplicialRows partialDegeneracies partialDegeneracies_zero partialDegeneracies_succ
  partialDegeneracies_map mono_rowDegeneracy rangeDegeneracy_inf
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private lemma isIso_of_empty {X Y : SSet.{u}} (f : X ⟶ Y)
    (hx : ∀ n, IsEmpty (X.obj n)) (hy : ∀ n, IsEmpty (Y.obj n)) : IsIso f := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  exact ⟨fun x ↦ (hx n).false x |>.elim, fun y ↦ (hy n).false y |>.elim⟩

private lemma relativeHomologyEquivalence_sup
    {X Y S : SSet.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    {A B : X.Subcomplex} {C D : Y.Subcomplex}
    (hA : A ≤ C.preimage f) (hB : B ≤ D.preimage f)
    (hI : A ⊓ B ≤ (C ⊓ D).preimage f) (hS : A ⊔ B ≤ (C ⊔ D).preimage f)
    (wA : RelativeHomologyEquivalence (mapSubcomplex f hA) (C.ι ≫ q))
    (wB : RelativeHomologyEquivalence (mapSubcomplex f hB) (D.ι ≫ q))
    (wI : RelativeHomologyEquivalence (mapSubcomplex f hI) ((C ⊓ D).ι ≫ q)) :
    RelativeHomologyEquivalence (mapSubcomplex f hS) ((C ⊔ D).ι ≫ q) := by
  have Q : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  have Q' : SSet.Subcomplex.BicartSq (C ⊓ D) C D (C ⊔ D) := ⟨rfl, rfl⟩
  exact relativeHomologyEquivalence_of_pushout Q.isPushout Q'.isPushout _ _ _ _
    (mapSubcomplex_comp_homOfLE f _ _ _ _) (mapSubcomplex_comp_homOfLE f _ _ _ _)
    (mapSubcomplex_comp_homOfLE f _ _ _ _) (mapSubcomplex_comp_homOfLE f _ _ _ _)
    ((C ⊔ D).ι ≫ q) (by simpa using wI) (by simpa using wA) (by simpa using wB)

private lemma relativeHomologyEquivalence_image
    {A B A' B' S : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'} [Mono i] [Mono i']
    (f : A ⟶ A') (g : B ⟶ B') (h : i ≫ g = f ≫ i') (q : B' ⟶ S)
    {U : A.Subcomplex} {U' : A'.Subcomplex} (hu : U ≤ U'.preimage f)
    (hv : U.image i ≤ (U'.image i').preimage g)
    (he : RelativeHomologyEquivalence (mapSubcomplex f hu) (U'.ι ≫ i' ≫ q)) :
    RelativeHomologyEquivalence (mapSubcomplex g hv) ((U'.image i').ι ≫ q) := by
  have hi : IsIso (U.toImage i) := by
    have : Mono (U.toImage i) := mono_of_mono_fac (SSet.Subcomplex.toImage_ι U i)
    exact isIso_of_mono_of_epi _
  have hi' : IsIso (U'.toImage i') := by
    have : Mono (U'.toImage i') := mono_of_mono_fac (SSet.Subcomplex.toImage_ι U' i')
    exact isIso_of_mono_of_epi _
  have w : U.toImage i ≫ mapSubcomplex g hv = mapSubcomplex f hu ≫ U'.toImage i' := by
    apply (cancel_mono (U'.image i').ι).mp
    simp only [Category.assoc, mapSubcomplex_ι, SSet.Subcomplex.toImage_ι]
    rw [← Category.assoc (U.toImage i), SSet.Subcomplex.toImage_ι, Category.assoc, h,
      ← Category.assoc (mapSubcomplex f hu), mapSubcomplex_ι, Category.assoc]
  apply relativeHomologyEquivalence_of_iso_square (asIso (U.toImage i)) (asIso (U'.toImage i')) w
  simpa only [asIso, Category.assoc, SSet.Subcomplex.toImage_ι_assoc] using he

private lemma relativeHomologyEquivalence_range
    {A B A' B' S : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'} [Mono i] [Mono i']
    (f : A ⟶ A') (g : B ⟶ B') (h : i ≫ g = f ≫ i') (q : B' ⟶ S)
    (hv : SSet.Subcomplex.range i ≤ (SSet.Subcomplex.range i').preimage g)
    (he : RelativeHomologyEquivalence f (i' ≫ q)) :
    RelativeHomologyEquivalence (mapSubcomplex g hv) ((SSet.Subcomplex.range i').ι ≫ q) := by
  have w : SSet.Subcomplex.toRange i ≫ mapSubcomplex g hv = f ≫ SSet.Subcomplex.toRange i' := by
    apply (cancel_mono (SSet.Subcomplex.range i').ι).mp
    simp only [Category.assoc, mapSubcomplex_ι, SSet.Subcomplex.toRange_ι]
    rwa [← Category.assoc (SSet.Subcomplex.toRange i), SSet.Subcomplex.toRange_ι]
  apply relativeHomologyEquivalence_of_iso_square
    (asIso (SSet.Subcomplex.toRange i)) (asIso (SSet.Subcomplex.toRange i')) w
  simpa only [asIso, Category.assoc, SSet.Subcomplex.toRange_ι_assoc] using he

private lemma relativeHomologyEquivalence_partialDegeneracies
    {Z Z' V : SimplicialRows.{u}} (f : Z ⟶ Z') (q : Z' ⟶ V)
    (he : ∀ n, RelativeHomologyEquivalence (f.app n) (q.app n)) (n k : ℕ) (hk : k ≤ n) :
    RelativeHomologyEquivalence (mapSubcomplex (f.app _) (partialDegeneracies_map f n k))
      ((partialDegeneracies Z' n k).ι ≫ q.app _) := by
  induction n generalizing k with
  | zero =>
    have := isIso_of_empty (mapSubcomplex (f.app _) (partialDegeneracies_map f 0 k))
      (fun _ ↦ ⟨fun x ↦ x.property⟩) (fun _ ↦ ⟨fun x ↦ x.property⟩)
    exact relativeHomologyEquivalence_iso (mapSubcomplex _ (partialDegeneracies_map f 0 k)) _
  | succ n ih =>
    induction k with
    | zero =>
      suffices h : ∀ e : partialDegeneracies Z (n + 1) 0 ≤
          (partialDegeneracies Z' (n + 1) 0).preimage (f.app _),
          RelativeHomologyEquivalence (mapSubcomplex _ e)
            ((partialDegeneracies Z' (n + 1) 0).ι ≫ q.app _) from h _
      rw [partialDegeneracies_zero Z, partialDegeneracies_zero Z']
      intro e
      have := isIso_of_empty (mapSubcomplex (f.app _) e)
        (fun _ ↦ ⟨fun x ↦ x.property⟩) (fun _ ↦ ⟨fun x ↦ x.property⟩)
      exact relativeHomologyEquivalence_iso (mapSubcomplex _ e) _
    | succ k ik =>
      have hk' : k < n + 1 := hk
      let j : Fin (n + 1) := ⟨k, hk'⟩
      have := mono_rowDegeneracy Z j
      have := mono_rowDegeneracy Z' j
      have wA := ik (Nat.le_of_lt hk')
      have hB : SSet.Subcomplex.range (Z.σ j) ≤
          (SSet.Subcomplex.range (Z'.σ j)).preimage (f.app _) := by
        intro m x
        rintro ⟨y, rfl⟩
        exact ⟨(f.app _).app m y, (CategoryTheory.congr_fun
          (congrArg (fun g ↦ NatTrans.app g m) (SimplicialObject.σ_naturality f j)) y).symm⟩
      have wB := relativeHomologyEquivalence_range _ _ (SimplicialObject.σ_naturality f j)
        (q.app _) hB (by
          rw [SimplicialObject.σ_naturality q j]
          exact relativeHomologyEquivalence_postcomp (he _) (V.σ j))
      have hI : partialDegeneracies Z (n + 1) k ⊓ SSet.Subcomplex.range (Z.σ j) ≤
          (partialDegeneracies Z' (n + 1) k ⊓ SSet.Subcomplex.range (Z'.σ j)).preimage (f.app _) := by
        rw [SSet.Subcomplex.preimage_min]
        exact inf_le_inf (partialDegeneracies_map f _ _) hB
      have wI : RelativeHomologyEquivalence (mapSubcomplex _ hI)
          ((partialDegeneracies Z' (n + 1) k ⊓ SSet.Subcomplex.range (Z'.σ j)).ι ≫ q.app _) := by
        revert hI
        rw [rangeDegeneracy_inf Z hk', rangeDegeneracy_inf Z' hk']
        intro e
        apply relativeHomologyEquivalence_image _ _ (SimplicialObject.σ_naturality f j)
          (q.app _) (partialDegeneracies_map f _ _) e
        rw [SimplicialObject.σ_naturality q j, ← Category.assoc]
        exact relativeHomologyEquivalence_postcomp (ih k (Nat.le_of_lt_succ hk')) (V.σ j)
      suffices h : ∀ e : partialDegeneracies Z (n + 1) (k + 1) ≤
          (partialDegeneracies Z' (n + 1) (k + 1)).preimage (f.app _),
          RelativeHomologyEquivalence (mapSubcomplex _ e)
            ((partialDegeneracies Z' (n + 1) (k + 1)).ι ≫ q.app _) from h _
      rw [partialDegeneracies_succ Z hk', partialDegeneracies_succ Z' hk']
      intro e
      exact relativeHomologyEquivalence_sup _ _ (partialDegeneracies_map f _ _) hB hI e wA wB wI


open CategoryTheory.MonoidalCategory

private lemma whiskerRight_isPullback
    {A B : SSet.{u}} (f : A ⟶ B) (K : SSet.{u}) :
    IsPullback (CartesianMonoidalCategory.fst A K) (f ▷ K)
      f (CartesianMonoidalCategory.fst B K) := by
  open CartesianMonoidalCategory in
  refine IsPullback.mk' (by simp) (fun T g g' h₁ h₂ ↦ ?_) (fun T a b e ↦ ?_)
  · apply CartesianMonoidalCategory.hom_ext
    · exact h₁
    · simpa only [Category.assoc, whiskerRight_snd] using
        congrArg (fun z ↦ z ≫ CartesianMonoidalCategory.snd B K) h₂
  · refine ⟨CartesianMonoidalCategory.lift a (b ≫ CartesianMonoidalCategory.snd B K), by simp, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simpa using e
    · simp

private lemma relativeHomologyEquivalence_whiskerRight
    {X Y S : SSet.{u}} {f : X ⟶ Y} {q : Y ⟶ S}
    (h : RelativeHomologyEquivalence f q) (K : SSet.{u}) :
    RelativeHomologyEquivalence (f ▷ K) (q ▷ K) := by
  intro T t
  let g := changeBase t (f ▷ K) (a := (f ▷ K) ≫ (q ▷ K)) (b := q ▷ K) rfl
  have hx₀ : IsPullback (CartesianMonoidalCategory.fst X K)
      ((f ▷ K) ≫ (q ▷ K)) (f ≫ q) (CartesianMonoidalCategory.fst S K) := by
    rw [← comp_whiskerRight]
    exact whiskerRight_isPullback (f ≫ q) K
  have hx := (IsPullback.of_hasPullback t ((f ▷ K) ≫ (q ▷ K))).paste_vert hx₀.flip
  have hy := (IsPullback.of_hasPullback t (q ▷ K)).paste_vert (whiskerRight_isPullback q K).flip
  exact homologyEquivalence_of_pullbacks hx hy f rfl g
    (by simp [g, changeBase]) (by
      simp [g, changeBase, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst])
    (h _ (t ≫ CartesianMonoidalCategory.fst S K))

open private mono_whiskerRight from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization in
private lemma relativeHomologyEquivalence_unionProd
    {X Y S K : SSet.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    {A : X.Subcomplex} {B : Y.Subcomplex} (U : K.Subcomplex) (h : A ≤ B.preimage f)
    (h' : A.unionProd U ≤ (B.unionProd U).preimage (f ▷ K))
    (hf : RelativeHomologyEquivalence f q)
    (hAB : RelativeHomologyEquivalence (mapSubcomplex f h) (B.ι ≫ q)) :
    RelativeHomologyEquivalence (mapSubcomplex (f ▷ K) h') ((B.unionProd U).ι ≫ q ▷ K) := by
  have := mono_whiskerRight A.ι (U : SSet.{u})
  have := mono_whiskerRight B.ι (U : SSet.{u})
  open SSet.Subcomplex.unionProd in
  refine relativeHomologyEquivalence_of_pushout (isPushout A U) (isPushout B U)
    (mapSubcomplex f h ▷ (U : SSet.{u})) (f ▷ (U : SSet.{u})) (mapSubcomplex f h ▷ K)
    (mapSubcomplex (f ▷ K) h') ?_ ?_ ?_ ?_ _ ?_ ?_ ?_
  · rw [← comp_whiskerRight, ← comp_whiskerRight, mapSubcomplex_ι]
  · exact whisker_exchange (mapSubcomplex f h) U.ι
  · exact rfl
  · exact rfl
  · have h := relativeHomologyEquivalence_postcomp
      (relativeHomologyEquivalence_whiskerRight hAB (U : SSet.{u})) (S ◁ U.ι)
    have eq : (B.ι ▷ (U : SSet.{u}) ≫ q ▷ (U : SSet.{u})) ≫ S ◁ U.ι =
        ((B.ι ▷ (U : SSet.{u})) ≫ SSet.Subcomplex.unionProd.ι₁ B U) ≫
          (B.unionProd U).ι ≫ q ▷ K := by
      simp only [Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι_assoc]
      rw [whisker_exchange q U.ι]
    rw [← eq]
    simpa only [comp_whiskerRight] using h
  · have h := relativeHomologyEquivalence_postcomp
      (relativeHomologyEquivalence_whiskerRight hf (U : SSet.{u})) (S ◁ U.ι)
    rw [SSet.Subcomplex.unionProd.ι₁_ι_assoc, whisker_exchange q U.ι]
    exact h
  · simpa [comp_whiskerRight, Category.assoc] using
      relativeHomologyEquivalence_whiskerRight hAB K

open private diagonalChart diagonalChart_natural diagonalChart_preimage diagonalSkeleton
  diagonalSkeleton_mono diagonalSkeleton_map diagonalBoundary_map diagonalLayerBoundary
  diagonalAttachment diagonalAttachment_isPushout latching mem_diagonalSkeleton_iff
  column from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private lemma relativeHomologyEquivalence_diagonalBoundary {X Y V : BisimplicialSet.{u}}
    (f : X ⟶ Y) (q : Y ⟶ V)
    (h : ∀ k, RelativeHomologyEquivalence ((rows.map f).app k) ((rows.map q).app k)) (n : ℕ) :
    RelativeHomologyEquivalence (mapSubcomplex _ (diagonalBoundary_map f n))
      ((diagonalLayerBoundary Y n).ι ≫ (rows.map q).app (op ⦋n⦌) ▷ Δ[n]) := by
  suffices H : ∀ (e : diagonalLayerBoundary X n ≤
      (diagonalLayerBoundary Y n).preimage (((rows.map f).app (op ⦋n⦌)) ▷ Δ[n])),
      RelativeHomologyEquivalence (mapSubcomplex _ e)
        ((diagonalLayerBoundary Y n).ι ≫ (rows.map q).app (op ⦋n⦌) ▷ Δ[n]) from H _
  change ∀ (e : (diagonalSkeleton X n).preimage (diagonalChart X n) ≤
      ((diagonalSkeleton Y n).preimage (diagonalChart Y n)).preimage
        (((rows.map f).app (op ⦋n⦌)) ▷ Δ[n])), RelativeHomologyEquivalence (mapSubcomplex _ e)
        (((diagonalSkeleton Y n).preimage (diagonalChart Y n)).ι ≫ (rows.map q).app (op ⦋n⦌) ▷ Δ[n])
  rw [diagonalChart_preimage, diagonalChart_preimage]
  intro e
  exact relativeHomologyEquivalence_unionProd _ _ ∂Δ[n]
    (partialDegeneracies_map (rows.map f) n n) e (h _)
    (relativeHomologyEquivalence_partialDegeneracies (rows.map f) (rows.map q) h n n le_rfl)

private lemma relativeHomologyEquivalence_diagonalSkeleton {X Y V : BisimplicialSet.{u}}
    (f : X ⟶ Y) (q : Y ⟶ V)
    (h : ∀ k, RelativeHomologyEquivalence ((rows.map f).app k) ((rows.map q).app k)) (n : ℕ) :
    RelativeHomologyEquivalence (mapSubcomplex _ (diagonalSkeleton_map f n))
      ((diagonalSkeleton Y n).ι ≫ bisimplicialDiagonal.map q) := by
  induction n with
  | zero =>
    have := isIso_of_empty (mapSubcomplex _ (diagonalSkeleton_map f 0))
      (fun m ↦ ⟨fun t ↦ by simpa [diagonalSkeleton] using t.property⟩)
      (fun m ↦ ⟨fun t ↦ by simpa [diagonalSkeleton] using t.property⟩)
    exact relativeHomologyEquivalence_iso (mapSubcomplex _ (diagonalSkeleton_map f 0)) _
  | succ n ih =>
    let F := bisimplicialDiagonal.map f
    let Q := bisimplicialDiagonal.map q
    let lX := preimageRestriction (diagonalChart X n) (diagonalSkeleton X n)
    let lY := preimageRestriction (diagonalChart Y n) (diagonalSkeleton Y n)
    let b := ((rows.map f).app (op ⦋n⦌)) ▷ Δ[n]
    let g := mapSubcomplex b (diagonalBoundary_map f n)
    let g₁ := mapSubcomplex F (diagonalSkeleton_map f n)
    let g₂ := mapSubcomplex F (diagonalSkeleton_map f (n + 1))
    refine relativeHomologyEquivalence_of_pushout (diagonalAttachment_isPushout X n).flip
      (diagonalAttachment_isPushout Y n).flip g b g₁ g₂ ?_ ?_ ?_ ?_
      ((diagonalSkeleton Y (n + 1)).ι ≫ Q) ?_ ?_ ?_
    · exact rfl
    · change lX ≫ g₁ = g ≫ lY
      apply (cancel_mono (diagonalSkeleton Y n).ι).mp
      rw [Category.assoc, mapSubcomplex_ι, ← Category.assoc lX,
        show lX ≫ (diagonalSkeleton X n).ι = (diagonalLayerBoundary X n).ι ≫ diagonalChart X n from rfl,
        Category.assoc, diagonalChart_natural]
      rw [Category.assoc g, show lY ≫ (diagonalSkeleton Y n).ι =
        (diagonalLayerBoundary Y n).ι ≫ diagonalChart Y n from rfl,
        ← Category.assoc g, mapSubcomplex_ι, Category.assoc]
    · apply (cancel_mono (diagonalSkeleton Y (n + 1)).ι).mp
      change (diagonalAttachment X n ≫ g₂) ≫ (diagonalSkeleton Y (n+1)).ι =
        (b ≫ diagonalAttachment Y n) ≫ (diagonalSkeleton Y (n+1)).ι
      rw [Category.assoc, mapSubcomplex_ι, ← Category.assoc (diagonalAttachment X n),
        show diagonalAttachment X n ≫ (diagonalSkeleton X (n+1)).ι = diagonalChart X n from rfl,
        Category.assoc b, show diagonalAttachment Y n ≫ (diagonalSkeleton Y (n+1)).ι =
          diagonalChart Y n from rfl]
      exact diagonalChart_natural f n
    · exact mapSubcomplex_comp_homOfLE F _ _ _ _
    · have e : (diagonalAttachment Y n : _ ⟶ _) ≫ ((diagonalSkeleton Y (n + 1)).ι ≫ Q) =
          ((rows.map q).app (op ⦋n⦌) ▷ Δ[n]) ≫ diagonalChart V n := by
        rw [← Category.assoc]
        change diagonalChart Y n ≫ bisimplicialDiagonal.map q = _
        exact diagonalChart_natural q n
      change RelativeHomologyEquivalence g (((diagonalLayerBoundary Y n).ι ≫
        diagonalAttachment Y n) ≫ ((diagonalSkeleton Y (n + 1)).ι ≫ Q))
      rw [Category.assoc, e, ← Category.assoc]
      exact relativeHomologyEquivalence_postcomp
        (relativeHomologyEquivalence_diagonalBoundary f q h n) (diagonalChart V n)
    · change RelativeHomologyEquivalence b (diagonalAttachment Y n ≫ ((diagonalSkeleton Y (n + 1)).ι ≫ Q))
      rw [← Category.assoc]
      change RelativeHomologyEquivalence b (diagonalChart Y n ≫ bisimplicialDiagonal.map q)
      rw [diagonalChart_natural]
      exact relativeHomologyEquivalence_postcomp
        (relativeHomologyEquivalence_whiskerRight (h _) Δ[n]) (diagonalChart V n)
    · change RelativeHomologyEquivalence g₁
        (SSet.Subcomplex.homOfLE (diagonalSkeleton_mono Y (Nat.le_succ n)) ≫
          ((diagonalSkeleton Y (n + 1)).ι ≫ Q))
      rw [← Category.assoc, SSet.Subcomplex.homOfLE_ι]
      exact ih

private lemma relativeHomologyEquivalence_of_subcomplexStages
    {X Y S : SSet.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    (A : ℕ → X.Subcomplex) (B : ℕ → Y.Subcomplex) (hA : Monotone A) (hB : Monotone B)
    (hAtop : ⨆ n, A n = ⊤) (hBtop : ⨆ n, B n = ⊤) (h : ∀ n, A n ≤ (B n).preimage f)
    (he : ∀ n, RelativeHomologyEquivalence (mapSubcomplex f (h n)) ((B n).ι ≫ q)) :
    RelativeHomologyEquivalence f q := by
  intro T t
  let p := f ≫ q
  let P := pullback.snd t p
  let Q := pullback.snd t q
  let F := changeBase t f (a := p) (b := q) rfl
  let A' (n : ℕ) := (A n).preimage P
  let B' (n : ℕ) := (B n).preimage Q
  have w : F ≫ Q = P ≫ f := by simp [F, P, Q, changeBase]
  have hA' : Monotone A' := fun _ _ h ↦ SSet.Subcomplex.preimage_monotone _ (hA h)
  have hB' : Monotone B' := fun _ _ h ↦ SSet.Subcomplex.preimage_monotone _ (hB h)
  have hAtop' : ⨆ n, A' n = ⊤ := by
    rw [show (⨆ n, A' n) = (⨆ n, A n).preimage P from (SSet.Subcomplex.preimage_iSup _ _).symm, hAtop]
    rfl
  have hBtop' : ⨆ n, B' n = ⊤ := by
    rw [show (⨆ n, B' n) = (⨆ n, B n).preimage Q from (SSet.Subcomplex.preimage_iSup _ _).symm, hBtop]
    rfl
  have hmap (n) : A' n ≤ (B' n).preimage F := by
    intro k x hx
    change Q.app k (F.app k x) ∈ (B n).obj k
    rw [← NatTrans.comp_app_apply, w, NatTrans.comp_app_apply]
    exact h n k hx
  apply homologyEquivalence_of_subcomplexStages F A' B' hA' hB' hAtop' hBtop' hmap
  intro n
  let fx := preimageRestriction P (A n)
  let fy := preimageRestriction Q (B n)
  let g := mapSubcomplex F (hmap n)
  let j := mapSubcomplex f (h n)
  have e : j ≫ (B n).ι ≫ q = (A n).ι ≫ p := by
    simp [j, ← Category.assoc, mapSubcomplex_ι, p]
  have H₁ := (preimageRestriction_isPullback P (A n)).paste_horiz
    (IsPullback.of_hasPullback t p)
  have H₂ := (preimageRestriction_isPullback Q (B n)).paste_horiz
    (IsPullback.of_hasPullback t q)
  apply homologyEquivalence_of_pullbacks H₁ H₂ j e g
  · change g ≫ (B' n).ι ≫ pullback.fst t q = (A' n).ι ≫ pullback.fst t p
    rw [← Category.assoc g, mapSubcomplex_ι, Category.assoc]
    simp [F, changeBase]
  · change g ≫ fy = fx ≫ j
    apply (cancel_mono (B n).ι).mp
    simp only [Category.assoc, j, mapSubcomplex_ι]
    change g ≫ (B' n).ι ≫ Q = fx ≫ (A n).ι ≫ f
    rw [← Category.assoc g, mapSubcomplex_ι, Category.assoc, w]
    rfl
  · exact (he n).changeBase t e

/-- A row comparison that is a homology equivalence after all changes of base
is still such a comparison on diagonals. -/
private theorem relativeHomologyEquivalence_diagonal
    {X Y V : BisimplicialSet.{u}} (f : X ⟶ Y) (q : Y ⟶ V)
    (h : ∀ k, RelativeHomologyEquivalence ((rows.map f).app k) ((rows.map q).app k)) :
    RelativeHomologyEquivalence (bisimplicialDiagonal.map f) (bisimplicialDiagonal.map q) := by
  have cover (Z : BisimplicialSet.{u}) : ⨆ k, diagonalSkeleton Z k = ⊤ := by
    ext m x
    obtain ⟨⟨n⟩, rfl⟩ := Opposite.op_surjective m
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.mem_univ, iff_true]
    exact ⟨n + 1, (mem_diagonalSkeleton_iff Z (n + 1) x).mpr
      ((column Z (op ⦋n⦌)).mem_skeleton x (Nat.lt_succ_self n))⟩
  exact relativeHomologyEquivalence_of_subcomplexStages _ _ (diagonalSkeleton X) (diagonalSkeleton Y)
    (diagonalSkeleton_mono X) (diagonalSkeleton_mono Y) (cover X) (cover Y)
    (diagonalSkeleton_map f) (relativeHomologyEquivalence_diagonalSkeleton f q h)


section Rectangles

private abbrev rowAt (X : BisimplicialSet.{u}) (k : SimplexCategoryᵒᵖ) := (rows.obj X).obj k
private abbrev rowMap {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) :=
  (rows.map f).app k

/-- External product with a horizontal standard simplex. -/
private def rectangle (n : ℕ) (A : SSet.{u}) : BisimplicialSet.{u} where
  obj km := A.obj km.2 × (Δ[n] : SSet.{u}).obj km.1
  map g := ↾fun z ↦ (A.map g.2 z.1, (Δ[n] : SSet.{u}).map g.1 z.2)
  map_id km := by
    apply ConcreteCategory.hom_ext
    intro z
    change (A.map (𝟙 km.2) z.1, (Δ[n] : SSet.{u}).map (𝟙 km.1) z.2) = z
    simp
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro z
    change (A.map (g.2 ≫ h.2) z.1, (Δ[n] : SSet.{u}).map (g.1 ≫ h.1) z.2) =
      (A.map h.2 (A.map g.2 z.1), (Δ[n] : SSet.{u}).map h.1 ((Δ[n] : SSet.{u}).map g.1 z.2))
    simp

private def rectangleMap (n : ℕ) {A B : SSet.{u}} (g : A ⟶ B) :
    rectangle n A ⟶ rectangle n B where
  app km := ↾fun z ↦ (g.app km.2 z.1, z.2)
  naturality j k e := by
    apply ConcreteCategory.hom_ext
    intro z
    change (g.app k.2 (A.map e.2 z.1), (Δ[n] : SSet.{u}).map e.1 z.2) =
      (B.map e.2 (g.app j.2 z.1), (Δ[n] : SSet.{u}).map e.1 z.2)
    exact Prod.ext (CategoryTheory.congr_fun (g.naturality e.2) z.1) rfl

/-- Apply the horizontal operator recorded by the rectangle to the fixed row. -/
private def rectangleChart (X : BisimplicialSet.{u}) (n : ℕ) :
    rectangle n (rowAt X (op ⦋n⦌)) ⟶ X where
  app km := ↾fun z ↦ X.map ((SSet.stdSimplex.objEquiv z.2).op ×ₘ 𝟙 km.2) z.1
  naturality km kl v := by
    ext z
    obtain ⟨x, t⟩ := z
    obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    change X.map ((SSet.stdSimplex.objEquiv
      ((Δ[n] : SSet.{u}).map v.1 (SSet.stdSimplex.objEquiv.symm g))).op ×ₘ 𝟙 kl.2)
      (X.map (𝟙 (op ⦋n⦌) ×ₘ v.2) x) = X.map v (X.map (g.op ×ₘ 𝟙 km.2) x)
    rw [SSet.stdSimplex.map_objEquiv_symm, Equiv.apply_symm_apply]
    have h : (𝟙 (op ⦋n⦌) ×ₘ v.2) ≫ ((v.1.unop ≫ g).op ×ₘ 𝟙 kl.2) =
        (g.op ×ₘ 𝟙 km.2) ≫ v := by
      obtain ⟨a, b⟩ := v
      simp [op_comp]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, h]

private lemma rectangleChart_naturality {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    rectangleChart X n ≫ f = rectangleMap n (rowMap f (op ⦋n⦌)) ≫ rectangleChart Y n := by
  ext km z
  exact CategoryTheory.congr_fun (f.naturality
    ((SSet.stdSimplex.objEquiv z.2).op ×ₘ 𝟙 km.2)) z.1

private def rectangleGraph (n : ℕ) :
    (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj (rectangle n Δ[n]) where
  app _ := ↾fun a ↦ (a, a)
  naturality _ _ _ := rfl

private def rowProjection (n : ℕ) (A : SSet.{u}) (k : SimplexCategoryᵒᵖ) :
    rowAt (rectangle n A) k ⟶ A where
  app _ := ↾Prod.fst
  naturality _ _ _ := rfl

private def rowInclusion (n : ℕ) (A : SSet.{u}) {k : SimplexCategoryᵒᵖ}
    (a : (Δ[n] : SSet.{u}).obj k) : A ⟶ rowAt (rectangle n A) k where
  app _ := ↾fun v ↦ (v, a)
  naturality j l g := by
    apply ConcreteCategory.hom_ext
    intro z
    change (A.map g z, a) = (A.map g z, (Δ[n] : SSet.{u}).map (𝟙 k) a)
    simp

private def rowRectangleIso (n : ℕ) (A : SSet.{u}) (k : SimplexCategoryᵒᵖ) :
    rowAt (rectangle n A) k ≅
      A ⊗ (Functor.const SimplexCategoryᵒᵖ).obj ((Δ[n] : SSet.{u}).obj k) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro j l g
    apply ConcreteCategory.hom_ext
    intro z
    change (A.map g z.1, (Δ[n] : SSet.{u}).map (𝟙 k) z.2) = (A.map g z.1, z.2)
    simp)

private lemma rowRectangleMap_isPullback (n : ℕ) {A B : SSet.{u}} (g : A ⟶ B)
    (k : SimplexCategoryᵒᵖ) :
    IsPullback (rowProjection n A k) (rowMap (rectangleMap n g) k)
      g (rowProjection n B k) := by
  let K : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj ((Δ[n] : SSet.{u}).obj k)
  exact (whiskerRight_isPullback g K).of_iso (rowRectangleIso n A k).symm
    (Iso.refl A) (rowRectangleIso n B k).symm (Iso.refl B) rfl rfl rfl rfl

private lemma rectangleMap_diagonal_isPullback (n : ℕ) {A B : SSet.{u}} (g : A ⟶ B) :
    IsPullback (CartesianMonoidalCategory.fst A (Δ[n] : SSet.{u}))
      (bisimplicialDiagonal.map (rectangleMap n g)) g
      (CartesianMonoidalCategory.fst B (Δ[n] : SSet.{u})) := by
  exact whiskerRight_isPullback g Δ[n]

private lemma rowSimplex_factor (n : ℕ) {A : SSet.{u}} {k : SimplexCategoryᵒᵖ}
    {d : ℕ} (t : (Δ[d] : SSet.{u}) ⟶ rowAt (rectangle n A) k) :
    t = (t ≫ rowProjection n A k) ≫ rowInclusion n A (SSet.yonedaEquiv t).2 := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp]
  rfl

private lemma rowInclusion_chart {Y : BisimplicialSet.{u}} {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (a : (Δ[n] : SSet.{u}).obj k) :
    rowInclusion n (rowAt Y (op ⦋n⦌)) a ≫ rowMap (rectangleChart Y n) k =
      (rows.obj Y).map (SSet.stdSimplex.objEquiv a).op := rfl

private lemma rowMap_preservesPullback (k : SimplexCategoryᵒᵖ)
    {P X Y S : BisimplicialSet.{u}} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback p q f g) : IsPullback (rowMap p k) (rowMap q k) (rowMap f k) (rowMap g k) := by
  let E := (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj k
  have : (rows : BisimplicialSet.{u} ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u}).IsEquivalence :=
    Equivalence.isEquivalence_inverse Functor.currying
  exact (h.map rows).map E

private lemma diagonal_preservesPullback
    {P X Y S : BisimplicialSet.{u}} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback p q f g) :
    IsPullback (bisimplicialDiagonal.map p) (bisimplicialDiagonal.map q)
      (bisimplicialDiagonal.map f) (bisimplicialDiagonal.map g) := by
  have : PreservesLimits (bisimplicialDiagonal.{u}) := by
    unfold bisimplicialDiagonal
    infer_instance
  exact h.map bisimplicialDiagonal

/-- Regard the element classifying a diagonal simplex as a vertical simplex
in its own horizontal degree. -/
private def verticalSimplex {Y : BisimplicialSet.{u}} {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :
    (Δ[n] : SSet.{u}) ⟶ rowAt Y (op ⦋n⦌) :=
  (SSet.yonedaEquiv (X := rowAt Y (op ⦋n⦌))).symm
    (SSet.yonedaEquiv (X := bisimplicialDiagonal.obj Y) σ)

private def rectSimplex {Y : BisimplicialSet.{u}} {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) : rectangle n Δ[n] ⟶ Y :=
  rectangleMap n (verticalSimplex σ) ≫ rectangleChart Y n

private lemma rectangleGraph_rectSimplex {Y : BisimplicialSet.{u}} {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :
    rectangleGraph n ≫ bisimplicialDiagonal.map (rectSimplex σ) = σ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change Y.map ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))).op ×ₘ
    𝟙 (op ⦋n⦌)) ((verticalSimplex σ).app (op ⦋n⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) = SSet.yonedaEquiv σ
  rw [SSet.stdSimplex.objEquiv_yonedaEquiv_id]
  rw [op_id, ← prod_id, Y.map_id]
  exact SSet.yonedaEquiv_symm_app_id (X := rowAt Y (op ⦋n⦌))
    (SSet.yonedaEquiv (X := bisimplicialDiagonal.obj Y) σ)

private abbrev fixedRowPreimage {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :=
  pullback (rowMap f (op ⦋n⦌)) (verticalSimplex σ)

private def fixedRowToRectangle {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :
    rectangle n (fixedRowPreimage f σ) ⟶ pullback f (rectSimplex σ) := by
  refine pullback.lift (rectangleMap n (pullback.fst _ _) ≫ rectangleChart X n)
    (rectangleMap n (pullback.snd _ _)) ?_
  rw [Category.assoc, rectangleChart_naturality, ← Category.assoc]
  ext km z
  change Y.map ((SSet.stdSimplex.objEquiv z.2).op ×ₘ 𝟙 km.2)
      ((rowMap f (op ⦋n⦌)).app km.2 ((pullback.fst (rowMap f (op ⦋n⦌)) (verticalSimplex σ)).app km.2 z.1)) =
    Y.map ((SSet.stdSimplex.objEquiv z.2).op ×ₘ 𝟙 km.2)
      ((verticalSimplex σ).app km.2 ((pullback.snd (rowMap f (op ⦋n⦌)) (verticalSimplex σ)).app km.2 z.1))
  exact congrArg _ (CategoryTheory.congr_fun
    (congrArg (fun g ↦ NatTrans.app g km.2)
      (pullback.condition (f := rowMap f (op ⦋n⦌)) (g := verticalSimplex σ))) z.1)


@[reassoc]
private lemma fixedRowToRectangle_fst {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :
    fixedRowToRectangle f σ ≫ pullback.fst f (rectSimplex σ) =
      rectangleMap n (pullback.fst (rowMap f (op ⦋n⦌)) (verticalSimplex σ)) ≫ rectangleChart X n :=
  pullback.lift_fst _ _ _

@[reassoc]
private lemma fixedRowToRectangle_snd {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :
    fixedRowToRectangle f σ ≫ pullback.snd f (rectSimplex σ) =
      rectangleMap n (pullback.snd (rowMap f (op ⦋n⦌)) (verticalSimplex σ)) :=
  pullback.lift_snd _ _ _

private lemma homologyEquivalence_of_pullbackMap
    {P P' A A' B B' C C' : SSet.{u}} {p₁ : P ⟶ A} {p₂ : P ⟶ B}
    {q₁ : P' ⟶ A'} {q₂ : P' ⟶ B'} {a : A ⟶ C} {b : B ⟶ C}
    {a' : A' ⟶ C'} {b' : B' ⟶ C'}
    (hp : IsPullback p₁ p₂ a b) (hq : IsPullback q₁ q₂ a' b')
    (i : A ⟶ A') (j : B ⟶ B') (k : C ⟶ C')
    (ha : a ≫ k = i ≫ a') (hb : b ≫ k = j ≫ b')
    (g : P ⟶ P') (hg₁ : g ≫ q₁ = p₁ ≫ i) (hg₂ : g ≫ q₂ = p₂ ≫ j)
    (h : HomologyEquivalence (pullback.map a b a' b' i j k ha hb)) :
    HomologyEquivalence g := by
  let e := hp.isoIsPullback A B (IsPullback.of_hasPullback a b)
  let e' := hq.isoIsPullback A' B' (IsPullback.of_hasPullback a' b')
  have w : g ≫ e'.hom = e.hom ≫ pullback.map a b a' b' i j k ha hb := by
    apply pullback.hom_ext
    · simpa [e, e', Category.assoc] using hg₁
    · simpa [e, e', Category.assoc] using hg₂
  apply homologyEquivalence_cancel_right (g := e'.hom) (by infer_instance)
  rw [w]
  exact homologyEquivalence_comp (by infer_instance) h

private abbrev RowTransportHomology {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) :=
  ∀ {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (n : ℕ)
    (σ : (Δ[n] : SSet.{u}) ⟶ rowAt Y k), HomologyEquivalence (rowTransport f θ σ)

private lemma fixedRowToRectangle_relative
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (hf : RowTransportHomology f) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) (k : SimplexCategoryᵒᵖ) :
    RelativeHomologyEquivalence (rowMap (fixedRowToRectangle f σ) k)
      (rowMap (pullback.snd f (rectSimplex σ)) k) := by
  let p := rowMap f (op ⦋n⦌)
  let v := verticalSimplex σ
  let q₀ := rowMap (rectangleMap n (pullback.snd p v)) k
  let q₁ := rowMap (pullback.snd f (rectSimplex σ)) k
  let i := rowMap (fixedRowToRectangle f σ) k
  have hi : i ≫ q₁ = q₀ := by
    exact congrArg (fun h ↦ rowMap h k) (fixedRowToRectangle_snd f σ)
  apply (relativeHomologyEquivalence_iff i hi).mpr
  intro T s
  apply homologyEquivalence_baseChange i hi
  intro d t
  let α := t ≫ rowProjection n Δ[n] k
  let a : (Δ[n] : SSet.{u}).obj k := (SSet.yonedaEquiv t).2
  let θ : op ⦋n⦌ ⟶ k := (SSet.stdSimplex.objEquiv a).op
  have ht : t = α ≫ rowInclusion n Δ[n] a := rowSimplex_factor n t
  have w : t ≫ rowMap (rectSimplex σ) k = (α ≫ v) ≫ (rows.obj Y).map θ := by
    calc
      _ = (α ≫ rowInclusion n Δ[n] a) ≫ rowMap (rectSimplex σ) k := congrArg (· ≫ _) ht
      _ = (α ≫ v) ≫ (rowInclusion n (rowAt Y (op ⦋n⦌)) a ≫
          rowMap (rectangleChart Y n) k) := by
        have e : rowInclusion n Δ[n] a ≫ rowMap (rectangleMap n v) k =
            v ≫ rowInclusion n (rowAt Y (op ⦋n⦌)) a := rfl
        change (α ≫ rowInclusion n Δ[n] a) ≫
          (rowMap (rectangleMap n v) k ≫ rowMap (rectangleChart Y n) k) = _
        simp only [Category.assoc, reassoc_of% e]
      _ = _ := by rw [rowInclusion_chart]
  have Hp := ((IsPullback.of_hasPullback q₀ t).paste_horiz
    (rowRectangleMap_isPullback n (pullback.snd p v) k)).paste_horiz
    (IsPullback.of_hasPullback p v)
  have Hq := (IsPullback.of_hasPullback q₁ t).paste_horiz
    (rowMap_preservesPullback k (IsPullback.of_hasPullback f (rectSimplex σ)))
  rw [w] at Hq
  let g := baseChangeMap i hi t
  refine homologyEquivalence_of_pullbackMap Hp Hq ((rows.obj X).map θ) (𝟙 _) ((rows.obj Y).map θ)
    ((rows.map f).naturality θ).symm (by simp [α]) g ?_ ?_ (hf θ d (α ≫ v))
  · let P := pullback.fst q₀ t
    let pF := pullback.fst p v
    let qF := rowMap (pullback.fst f (rectSimplex σ)) k
    have e : i ≫ qF = rowMap (rectangleMap n pF) k ≫ rowMap (rectangleChart X n) k := by
      exact congrArg (fun h ↦ rowMap h k) (fixedRowToRectangle_fst f σ)
    change g ≫ (pullback.fst q₁ t ≫ qF) = ((P ≫ rowProjection n _ k) ≫ pF) ≫ (rows.obj X).map θ
    rw [← Category.assoc g, show g ≫ pullback.fst q₁ t = P ≫ i by simp [g, baseChangeMap, P],
      Category.assoc, e]
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro z
    have hlabel : ((P.app l z : (rectangle n (fixedRowPreimage f σ)).obj (k, l))).2 = a := by
      have h := CategoryTheory.congr_fun
        (congrArg (fun g ↦ NatTrans.app g l) (pullback.condition (f := q₀) (g := t))) z
      have h' := congrArg (fun x : (rectangle n Δ[n]).obj (k, l) ↦ x.2) h
      change (P.app l z).2 = (t.app l ((pullback.snd q₀ t).app l z)).2 at h'
      let y := (pullback.snd q₀ t).app l z
      exact h'.trans (congrArg
        (fun g : (Δ[d] : SSet.{u}) ⟶ rowAt (rectangle n Δ[n]) k ↦ ((g.app l y)).2) ht)
    change X.map ((SSet.stdSimplex.objEquiv (P.app l z).2).op ×ₘ 𝟙 l)
        (pF.app l (P.app l z).1) =
      X.map (θ ×ₘ 𝟙 l) (pF.app l (P.app l z).1)
    rw [hlabel]
  · simp [g, baseChangeMap]

private abbrev fixedRowGraph {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :
    fixedRowPreimage f σ ⟶ bisimplicialDiagonal.obj (rectangle n (fixedRowPreimage f σ)) :=
  CartesianMonoidalCategory.lift (𝟙 _) (pullback.snd (rowMap f (op ⦋n⦌)) (verticalSimplex σ))

private lemma fixedRowGraph_isPullback {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :
    IsPullback (fixedRowGraph f σ) (pullback.snd (rowMap f (op ⦋n⦌)) (verticalSimplex σ))
      (bisimplicialDiagonal.map (rectangleMap n (pullback.snd (rowMap f (op ⦋n⦌)) (verticalSimplex σ))))
      (rectangleGraph n) := by
  let b := pullback.snd (rowMap f (op ⦋n⦌)) (verticalSimplex σ)
  have h : rectangleGraph n ≫ CartesianMonoidalCategory.fst (Δ[n] : SSet.{u}) Δ[n] = 𝟙 _ := rfl
  refine IsPullback.of_right (h₁₂ := CartesianMonoidalCategory.fst (fixedRowPreimage f σ) Δ[n])
    (h₂₂ := CartesianMonoidalCategory.fst (Δ[n] : SSet.{u}) Δ[n]) ?_ rfl
    (rectangleMap_diagonal_isPullback n b)
  change IsPullback
    (CartesianMonoidalCategory.lift (𝟙 (fixedRowPreimage f σ)) b ≫
      CartesianMonoidalCategory.fst (fixedRowPreimage f σ) Δ[n]) b b
    (rectangleGraph n ≫ CartesianMonoidalCategory.fst (Δ[n] : SSet.{u}) Δ[n])
  erw [h, CartesianMonoidalCategory.lift_fst]
  exact IsPullback.id_horiz b

/-- The map furnished by pulling the fixed row comparison back along the
graph of the identity on the standard simplex. -/
private def fixedRowToDiagonal {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :
    fixedRowPreimage f σ ⟶ pullback (bisimplicialDiagonal.map f) σ := by
  let F := bisimplicialDiagonal.{u}
  let e := fixedRowToRectangle f σ
  let p := rectSimplex σ
  let j := fixedRowGraph f σ
  let b := pullback.snd (rowMap f (op ⦋n⦌)) (verticalSimplex σ)
  have hj := (fixedRowGraph_isPullback f σ).w
  refine pullback.lift (j ≫ F.map e ≫ F.map (pullback.fst f p)) b ?_
  change (j ≫ F.map e ≫ F.map (pullback.fst f p)) ≫ F.map f = b ≫ σ
  simp only [Category.assoc]
  rw [← F.map_comp (pullback.fst f p) f, pullback.condition, F.map_comp]
  rw [← Category.assoc (F.map e), ← F.map_comp, fixedRowToRectangle_snd,
    ← Category.assoc j, hj, Category.assoc, rectangleGraph_rectSimplex]

@[reassoc]
private lemma fixedRowToDiagonal_snd {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :
    fixedRowToDiagonal f σ ≫ pullback.snd (bisimplicialDiagonal.map f) σ =
      pullback.snd (rowMap f (op ⦋n⦌)) (verticalSimplex σ) :=
  pullback.lift_snd _ _ _

@[reassoc]
private lemma fixedRowToDiagonal_fst {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :
    fixedRowToDiagonal f σ ≫ pullback.fst (bisimplicialDiagonal.map f) σ =
      CartesianMonoidalCategory.lift
        (pullback.fst (rowMap f (op ⦋n⦌)) (verticalSimplex σ))
        (pullback.snd (rowMap f (op ⦋n⦌)) (verticalSimplex σ)) ≫ diagonalChart X n := by
  unfold fixedRowToDiagonal
  simp only [pullback.lift_fst]
  rw [← bisimplicialDiagonal.map_comp, fixedRowToRectangle_fst, bisimplicialDiagonal.map_comp]
  rfl

private lemma fixedRowToDiagonal_homologyEquivalence
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (hf : RowTransportHomology f) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) :
    HomologyEquivalence (fixedRowToDiagonal f σ) := by
  let D := bisimplicialDiagonal.{u}
  let p := rectSimplex σ
  let e := D.map (fixedRowToRectangle f σ)
  let s := D.map (pullback.snd f p)
  let t := D.map (rectangleMap n
      (pullback.snd (rowMap f (op ⦋n⦌)) (verticalSimplex σ)))
  let a := rectangleGraph n
  have he : e ≫ s = t := by rw [← D.map_comp, fixedRowToRectangle_snd]
  have he' : RelativeHomologyEquivalence e s :=
    relativeHomologyEquivalence_diagonal (fixedRowToRectangle f σ) (pullback.snd f p)
      (fixedRowToRectangle_relative f hf σ)
  let g := baseChangeMap e he a
  have hg : HomologyEquivalence g := (relativeHomologyEquivalence_iff e he).mp he' a
  let hx := fixedRowGraph_isPullback f σ
  have hy := (IsPullback.of_hasPullback s a).paste_horiz
    (diagonal_preservesPullback (IsPullback.of_hasPullback f p))
  have w : a ≫ D.map p = σ := rectangleGraph_rectSimplex σ
  rw [w] at hy
  let ex := hx.isoIsPullback _ _ (IsPullback.of_hasPullback t a)
  let ey := hy.isoIsPullback _ _ (IsPullback.of_hasPullback (D.map f) σ)
  have eq : ex.hom ≫ g ≫ ey.hom = fixedRowToDiagonal f σ := by
    apply pullback.hom_ext
    · change (ex.hom ≫ g ≫ ey.hom) ≫ pullback.fst (D.map f) σ =
        pullback.lift _ _ _ ≫ pullback.fst (D.map f) σ
      rw [pullback.lift_fst]
      have e₁ : ey.hom ≫ pullback.fst (D.map f) σ =
          pullback.fst s a ≫ D.map (pullback.fst f p) :=
        IsPullback.isoIsPullback_hom_fst _ _ _ _
      have e₂ : g ≫ pullback.fst s a = pullback.fst t a ≫ e := by
        simp [g, baseChangeMap]
      have e₃ : ex.hom ≫ pullback.fst t a = fixedRowGraph f σ :=
        IsPullback.isoIsPullback_hom_fst _ _ _ _
      calc
        _ = ex.hom ≫ (g ≫ pullback.fst s a) ≫ D.map (pullback.fst f p) := by
          simp only [Category.assoc, e₁]
        _ = (ex.hom ≫ pullback.fst t a) ≫ e ≫ D.map (pullback.fst f p) := by
          simp only [e₂, Category.assoc]
        _ = _ := by rw [e₃]
    · simpa [Category.assoc, g, baseChangeMap, ex, ey] using (fixedRowToDiagonal_snd f σ).symm
  rw [← eq]
  exact homologyEquivalence_comp (by infer_instance)
    (homologyEquivalence_comp hg (by infer_instance))

private lemma verticalSimplex_naturality {Y : BisimplicialSet.{u}} {m n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) (a : ⦋m⦌ ⟶ ⦋n⦌) :
    verticalSimplex (SSet.stdSimplex.map a ≫ σ) =
      (SSet.stdSimplex.map a ≫ verticalSimplex σ) ≫ (rows.obj Y).map a.op := by
  let P := bisimplicialDiagonal.obj Y
  let V := rowAt Y (op ⦋n⦌)
  let y := SSet.yonedaEquiv (X := P) σ
  have h₁ : SSet.yonedaEquiv (X := P) (SSet.stdSimplex.map a ≫ σ) = P.map a.op y :=
    (SSet.yonedaEquiv_naturality a σ).symm
  have e : SSet.yonedaEquiv (X := V) (verticalSimplex σ) = y :=
    (SSet.yonedaEquiv (X := V)).apply_symm_apply (show V.obj (op ⦋n⦌) from y)
  have h₂ : SSet.yonedaEquiv (X := V) (SSet.stdSimplex.map a ≫ verticalSimplex σ) =
      V.map a.op y := by
    rw [← SSet.yonedaEquiv_naturality]
    exact congrArg (fun z : V.obj (op ⦋n⦌) ↦ V.map a.op z) e
  let W := rowAt Y (op ⦋m⦌)
  have e' : SSet.yonedaEquiv (X := W) (verticalSimplex (SSet.stdSimplex.map a ≫ σ)) = P.map a.op y :=
    ((SSet.yonedaEquiv (X := W)).apply_symm_apply
      (show W.obj (op ⦋m⦌) from SSet.yonedaEquiv (X := P) (SSet.stdSimplex.map a ≫ σ))).trans h₁
  apply (SSet.yonedaEquiv (X := W)).injective
  rw [SSet.yonedaEquiv_comp, h₂, e']
  change Y.map (a.op ×ₘ a.op) y =
    Y.map (a.op ×ₘ 𝟙 (op ⦋m⦌)) (Y.map (𝟙 (op ⦋n⦌) ×ₘ a.op) y)
  have comm : (𝟙 (op ⦋n⦌) ×ₘ a.op) ≫ (a.op ×ₘ 𝟙 (op ⦋m⦌)) = a.op ×ₘ a.op := by
    simp
  have w := (Y.map_comp (𝟙 (op ⦋n⦌) ×ₘ a.op) (a.op ×ₘ 𝟙 (op ⦋m⦌))).symm.trans
    (congrArg Y.map comm)
  exact (CategoryTheory.congr_fun w (show Y.obj (op ⦋n⦌, op ⦋n⦌) from y)).symm

private abbrev fixedRowChange {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {m n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) (a : ⦋m⦌ ⟶ ⦋n⦌) :
    pullback (rowMap f (op ⦋n⦌)) (SSet.stdSimplex.map a ≫ verticalSimplex σ) ⟶
      fixedRowPreimage f (SSet.stdSimplex.map a ≫ σ) :=
  pullback.map _ _ _ _ ((rows.obj X).map a.op) (𝟙 _) ((rows.obj Y).map a.op)
    ((rows.map f).naturality a.op).symm
    (by rw [Category.id_comp, verticalSimplex_naturality])

private lemma fixedRowChange_homologyEquivalence
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (hf : RowTransportHomology f) {m n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) (a : ⦋m⦌ ⟶ ⦋n⦌) :
    HomologyEquivalence (fixedRowChange f σ a) := by
  let b : (Δ[m] : SSet.{u}) ⟶ rowAt Y (op ⦋n⦌) := SSet.stdSimplex.map a ≫ verticalSimplex σ
  have h (c : (Δ[m] : SSet.{u}) ⟶ rowAt Y (op ⦋m⦌))
      (w : b ≫ (rows.obj Y).map a.op = c) :
      HomologyEquivalence
        (pullback.map (rowMap f (op ⦋n⦌)) b (rowMap f (op ⦋m⦌)) c
          ((rows.obj X).map a.op) (𝟙 _) ((rows.obj Y).map a.op)
          ((rows.map f).naturality a.op).symm (by simpa only [Category.id_comp] using w)) := by
    subst c
    exact hf a.op m b
  exact h _ (verticalSimplex_naturality σ a).symm

private lemma fixedRowToDiagonal_naturality {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {m n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ bisimplicialDiagonal.obj Y) (a : ⦋m⦌ ⟶ ⦋n⦌) :
    fixedRowChange f σ a ≫ fixedRowToDiagonal f (SSet.stdSimplex.map a ≫ σ) ≫
        simplexTransport (bisimplicialDiagonal.map f) σ (SSet.stdSimplex.map a) =
      simplexTransport (rowMap f (op ⦋n⦌)) (verticalSimplex σ) (SSet.stdSimplex.map a) ≫
        fixedRowToDiagonal f σ := by
  let p := rowMap f (op ⦋n⦌)
  let A := SSet.stdSimplex.{u}.map a
  let t := A ≫ verticalSimplex σ
  apply pullback.hom_ext
  · simp only [Category.assoc, simplexTransport, pullback.map, pullback.lift_fst, Category.comp_id,
      fixedRowToDiagonal_fst, ← Category.assoc _ (CartesianMonoidalCategory.lift _ _),
      CartesianMonoidalCategory.comp_lift, fixedRowChange, pullback.lift_snd]
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro z
    let b := (pullback.snd p t).app l z
    let x := (pullback.fst p t).app l z
    let c := SSet.stdSimplex.objEquiv b
    have h : (SSet.stdSimplex.objEquiv (A.app l b)) = c ≫ a := rfl
    change X.map (c.op ×ₘ 𝟙 l) (X.map (a.op ×ₘ 𝟙 l) x) =
      X.map ((SSet.stdSimplex.objEquiv (A.app l b)).op ×ₘ 𝟙 l) x
    rw [h, ← ConcreteCategory.comp_apply, ← Functor.map_comp, op_comp]
    simp
  · simp [Category.assoc, simplexTransport, fixedRowChange, fixedRowToDiagonal_snd_assoc,
      fixedRowToDiagonal_snd]

end Rectangles

/-- The rowwise integral simplex-preimage condition descends to the diagonal
when horizontal transport preserves the integral homology of those preimages. -/
theorem diagonalHomologyFibration : DiagonalHomologyFibrationSpec.diagonalHomologyFibration.{u} := by
  intro X Y f hrow hhor m n σ b q
  have H : RowTransportHomology f := fun θ d s ↦
    (homologyEquivalence_iff _).mpr (hhor θ d s)
  obtain ⟨a, rfl⟩ := SSet.stdSimplex.{u}.map_surjective b
  let p := bisimplicialDiagonal.map f
  let g := fixedRowChange f σ a ≫ fixedRowToDiagonal f (SSet.stdSimplex.map a ≫ σ)
  have hg : HomologyEquivalence g := homologyEquivalence_comp
    (fixedRowChange_homologyEquivalence f H σ a) (fixedRowToDiagonal_homologyEquivalence f H _)
  have hw : HomologyEquivalence (g ≫ simplexTransport p σ (SSet.stdSimplex.map a)) := by
    rw [show g ≫ simplexTransport p σ (SSet.stdSimplex.map a) =
      simplexTransport (rowMap f (op ⦋n⦌)) (verticalSimplex σ) (SSet.stdSimplex.map a) ≫
        fixedRowToDiagonal f σ from by
          rw [Category.assoc]; exact fixedRowToDiagonal_naturality f σ a]
    exact homologyEquivalence_comp
      ((homologyEquivalence_iff _).mpr (hrow (op ⦋n⦌) m n (verticalSimplex σ) (SSet.stdSimplex.map a)))
      (fixedRowToDiagonal_homologyEquivalence f H σ)
  exact (homologyEquivalence_iff _).mp (homologyEquivalence_cancel_left hg hw) q

end KTheoryFoundations.DiagonalHomologyFibration
