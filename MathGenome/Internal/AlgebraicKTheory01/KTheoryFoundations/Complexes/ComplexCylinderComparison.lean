import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.ComplexCylinderComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial ZeroObject
open KTheoryFoundations.Waldhausen.SConstructionSpec

universe u v u' v'

namespace KTheoryFoundations.ComplexCylinder

open Specs.ComplexCylinder TopologyModelSpec BoundedComplexes
open Specs.RelativeFlags (IsExactDiagram IsRelativeDiagram PointwiseConflation)

open private extension_conflation from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

set_option backward.isDefEq.respectTransparency false

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Sums

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  (D : ExactStructure V)

/-- The direct sum of two conflations is a conflation. -/
private theorem biprod_conflation {L R : ShortComplex V}
    (hL : D.IsConflation L) (hR : D.IsConflation R) :
    D.IsConflation (ShortComplex.mk (biprod.map L.f R.f) (biprod.map L.g R.g)
      (by apply biprod.hom_ext <;> first
        | rw [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, L.zero, comp_zero, zero_comp]
        | rw [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, R.zero, comp_zero, zero_comp])) := by
  let S := ShortComplex.mk (biprod.map L.f R.f) (biprod.map L.g R.g)
    (by apply biprod.hom_ext <;> first
        | rw [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, L.zero, comp_zero, zero_comp]
        | rw [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, R.zero, comp_zero, zero_comp])
  let a : L ⟶ S :=
    ShortComplex.homMk biprod.inl biprod.inl biprod.inl (by simp [S]) (by simp [S])
  let b : S ⟶ R :=
    ShortComplex.homMk biprod.snd biprod.snd biprod.snd (by simp [S]) (by simp [S])
  exact extension_conflation D (a := a) (b := b) hL hR
    (D.biprod_isConflation _ _) (D.biprod_isConflation _ _) (D.biprod_isConflation _ _)

private theorem biprod_admissibleMono {X Y X' Y' : V} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hf : D.AdmissibleMono f) (hg : D.AdmissibleMono g) :
    D.AdmissibleMono (biprod.map f g) := by
  obtain ⟨Q, q, wq, hq⟩ := hf
  obtain ⟨R, r, wr, hr⟩ := hg
  exact D.admissibleMono_f (biprod_conflation D hq hr)

private theorem admissibleMono_biprod_inr (X Y : V) :
    D.AdmissibleMono (biprod.inr : Y ⟶ X ⊞ Y) := by
  exact D.admissibleMono_of_iso (D.admissibleMono_f (D.biprod_isConflation Y X))
    (Iso.refl Y) (biprod.braiding Y X) (by
      apply biprod.hom_ext <;> simp [biprod.braiding])

end Sums

section Cone

open HomologicalComplex CochainComplex
open HomologicalComplex.homotopyCofiber

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {D : ExactStructure E} {i : E ⥤ A}
  [i.Additive] {acyclic : Bool}

private def coneTermIso (K : CochainComplex E ℤ) (n : ℤ) :
    ((coneFunctor (E := E)).obj K).X n ≅ K.X (n + 1) ⊞ K.X n :=
  XIsoBiprod (𝟙 K) n (n + 1) rfl

@[reassoc]
private theorem coneTermIso_naturality {K L : CochainComplex E ℤ} (a : K ⟶ L) (n : ℤ) :
    (coneFunctor.map a).f n ≫ (coneTermIso L n).hom =
      (coneTermIso K n).hom ≫ biprod.map (a.f (n + 1)) (a.f n) := by
  apply ext_from_X (𝟙 K) (n + 1) n rfl
  · rw [coneTermIso, coneTermIso, inlX_XIsoBiprod_hom_assoc, biprod.inl_map]
    change _ ≫ (mapArrowHom _ _ _ (identitySquare a)).f n ≫ _ = _
    unfold mapArrowHom
    rw [inlX_desc_f_assoc (𝟙 K) _ _ (n + 1) n (by rfl)]
    simp [identitySquare, inrCompHomotopy_hom _ cochain_predecessor (n + 1) n (by rfl)]
  · rw [coneTermIso, coneTermIso, inrX_XIsoBiprod_hom_assoc _ (n + 1) n (by rfl), biprod.inr_map]
    change _ ≫ (mapArrowHom _ _ _ (identitySquare a)).f n ≫ _ = _
    unfold mapArrowHom
    rw [inrX_desc_f_assoc]
    simp [identitySquare, inrX_XIsoBiprod_hom (𝟙 L) (n + 1) n (by rfl)]

@[reassoc (attr := simp)]
private theorem coneIn_naturality {K L : CochainComplex E ℤ} (a : K ⟶ L) :
    mappingCone.inr (𝟙 K) ≫ coneFunctor.map a = a ≫ mappingCone.inr (𝟙 L) := by
  exact inr_desc _ _ _

private def coneNullHomotopy (K : CochainComplex E ℤ) :
    Homotopy (𝟙 (coneFunctor.obj K)) 0 :=
  show Homotopy (𝟙 (mappingCone (𝟙 K))) 0 from
    mappingCone.liftHomotopy _ _ _ (mappingCone.snd _) 0 (by simp) (by simp)

private theorem coneAcyclic (K : CochainComplex E ℤ) :
    ((ambient i).obj (coneFunctor.obj K)).Acyclic := by
  let C := (ambient i).obj (coneFunctor.obj K)
  have H : Homotopy (𝟙 C) 0 := by
    change Homotopy (𝟙 ((ambient i).obj (coneFunctor.obj K))) 0
    rw [← (ambient i).map_id, ← (ambient i).map_zero]
    exact i.mapHomotopy (coneNullHomotopy K)
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  apply (IsZero.iff_id_eq_zero _).2
  simpa using H.homologyMap_eq n

private theorem coneBounded (K : CochainComplex E ℤ) (hK : IsBounded K) :
    IsBounded (coneFunctor.obj K) := by
  obtain ⟨a, b, h⟩ := hK
  refine ⟨a - 1, b, fun n hn => ?_⟩
  apply (coneTermIso K n).isZero_iff.mpr
  rw [biprod_isZero_iff]
  exact ⟨h _ (by omega), h _ (by omega)⟩

private def boundedCone : Complexes i none acyclic ⥤ Complexes i none acyclic :=
  (objects i none acyclic).lift ((objects i none acyclic).ι ⋙ coneFunctor)
    (fun X => ⟨coneBounded X.obj X.property.1, fun _ => coneAcyclic X.obj⟩)

private def coneIn : 𝟭 (Complexes i none acyclic) ⟶ boundedCone where
  app X := ⟨mappingCone.inr (𝟙 X.obj)⟩
  naturality X Y a := by
    apply (objects i none acyclic).ι.map_injective
    exact (coneIn_naturality a.hom).symm

private theorem coneIn_cofibration (X : Complexes i none acyclic) :
    cofibrations D (coneIn.app X) := by
  intro n
  apply D.admissibleMono_of_iso (admissibleMono_biprod_inr D (X.obj.X (n + 1)) (X.obj.X n))
    (Iso.refl _) (coneTermIso X.obj n).symm
  change 𝟙 _ ≫ inrX (𝟙 X.obj) n = biprod.inr ≫ (coneTermIso X.obj n).inv
  rw [Category.id_comp]
  exact (inr_XIsoBiprod_inv (𝟙 X.obj) (n + 1) n (by rfl)).symm

private theorem cone_map_cofibration {X Y : Complexes i none acyclic} {f : X ⟶ Y}
    (hf : cofibrations D f) : cofibrations D (boundedCone.map f) := by
  intro n
  apply D.admissibleMono_of_iso (biprod_admissibleMono D (hf (n + 1)) (hf n))
    (coneTermIso X.obj n).symm (coneTermIso Y.obj n).symm
  change (coneTermIso X.obj n).inv ≫ (coneFunctor.map f.hom).f n =
    biprod.map (f.hom.f (n + 1)) (f.hom.f n) ≫ (coneTermIso Y.obj n).inv
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun g => (coneTermIso X.obj n).inv ≫ g ≫ (coneTermIso Y.obj n).inv)
      (coneTermIso_naturality f.hom n)

private instance : (coneFunctor (E := E)).Additive where
  map_add {X Y} f g := by
    ext n
    rw [← cancel_mono (coneTermIso Y n).hom, HomologicalComplex.add_f_apply, Preadditive.add_comp,
      coneTermIso_naturality, coneTermIso_naturality, coneTermIso_naturality]
    apply biprod.hom_ext <;> simp [Preadditive.comp_add]

private instance : (boundedCone (i := i) (acyclic := acyclic)).Additive where
  map_add {_ _ f g} := by
    apply (objects i none acyclic).ι.map_injective
    exact (coneFunctor (E := E)).map_add (f := f.hom) (g := g.hom)

private theorem cone_preserves_conflations (S : ShortComplex (Complexes i none acyclic))
    (hS : conflations D S) : conflations D (S.map boundedCone) := by
  intro n
  let L := S.map (evaluation i none acyclic (n + 1))
  let R := S.map (evaluation i none acyclic n)
  have hLR := biprod_conflation D (hL := hS (n + 1)) (hR := hS n)
  let Q := (S.map (boundedCone (i := i))).map (evaluation i none acyclic n)
  let T := ShortComplex.mk (biprod.map L.f R.f) (biprod.map L.g R.g) (by
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, L.zero, comp_zero, zero_comp]
    · rw [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, R.zero, comp_zero, zero_comp])
  let e : Q ≅ T := ShortComplex.isoMk (coneTermIso S.X₁.obj n) (coneTermIso S.X₂.obj n)
    (coneTermIso S.X₃.obj n) (coneTermIso_naturality S.f.hom n).symm
    (coneTermIso_naturality S.g.hom n).symm
  exact D.conflation_of_iso e.symm hLR

end Cone


section Topology

open private classifyingMap classifyingMap_const classifyingMap_id from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private weakEquivalence_of_homotopyInverse from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private theorem classifying_contractible_of_zigzag {C : Type u} [Category.{v} C]
    (c : C) (T : C ⥤ C) (a : 𝟭 C ⟶ T) (b : (Functor.const C).obj c ⟶ T) :
    ContractibleSpace (classifyingSpace.obj (Cat.of C)) := by
  have H : (classifyingMap (𝟭 C)).Homotopic (classifyingMap ((Functor.const C).obj c)) :=
    (Topology.classifyingNatTrans a).trans (Topology.classifyingNatTrans b).symm
  rw [classifyingMap_id, classifyingMap_const] at H
  exact (contractible_iff_id_nullhomotopic _).2 ⟨classifyingVertex c, H⟩

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
variable (D : ExactStructure V) (w : MorphismProperty V) [w.IsMultiplicative]
  (hw : MorphismProperty.isomorphisms V ≤ w)
  {r : ℕ} (ns : Fin r → ℕ) (m : ℕ)

private def repeatIsoString : Horizontal D w false ns 0 ⥤ Horizontal D w false ns m :=
  restrictHorizontal D w false (SimplexCategory.Hom.mk (OrderHom.const _ (0 : Fin 1)))
    (fun k => 𝟙 (SimplexCategory.mk (ns k)))

private def firstIsoVertex : Horizontal D w false ns m ⥤ Horizontal D w false ns 0 :=
  restrictHorizontal D w false (SimplexCategory.Hom.mk (OrderHom.const _ (0 : Fin (m + 1))))
    (fun k => 𝟙 (SimplexCategory.mk (ns k)))

private def repeatIsoStringCounit :
    firstIsoVertex D w ns m ⋙ repeatIsoString D w ns m ≅ 𝟭 (Horizontal D w false ns m) :=
  NatIso.ofComponents (fun X => by
    let η : ((firstIsoVertex D w ns m ⋙ repeatIsoString D w ns m).obj X).obj.obj ⟶ X.obj.obj :=
      { app := fun p => X.obj.obj.map (homOfLE (show
          (⟨0, p.snd⟩ : GridIndex ns m) ≤ p from ⟨Fin.zero_le _, le_rfl⟩))
        naturality := by
          intro a b f
          change X.obj.obj.map (_ : (⟨0, a.snd⟩ : GridIndex ns m) ⟶ ⟨0, b.snd⟩) ≫ _ =
            _ ≫ X.obj.obj.map f
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact X.obj.obj.congr_map (Subsingleton.elim _ _) }
    haveI (p : GridIndex ns m) : IsIso (η.app p) := X.obj.property.2 p.snd 0 p.fst (Fin.zero_le _)
    haveI : IsIso η := NatIso.isIso_of_isIso_app η
    let e := ObjectProperty.isoMk (IsVerticalGrid D ns m) (asIso η)
    exact WideSubcategory.isoMk e
      (fun p => ⟨hw _ (inferInstanceAs (IsIso (η.app p))), by simp⟩)
      (fun p => ⟨hw _ (inferInstanceAs (IsIso ((inv η).app p))), by simp⟩))
    (by
      intro X Y f
      apply WideSubcategory.hom_ext
      apply ObjectProperty.hom_ext
      ext p
      exact (f.hom.hom.naturality (homOfLE
        (show (⟨0, p.snd⟩ : GridIndex ns m) ≤ p from ⟨Fin.zero_le _, le_rfl⟩))).symm)

private theorem repeatIsoString_comp_first :
    repeatIsoString D w ns m ⋙ firstIsoVertex D w ns m = 𝟭 _ := by
  let a : SimplexCategory.mk m ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.Hom.mk (OrderHom.const _ 0)
  let b : SimplexCategory.mk 0 ⟶ SimplexCategory.mk m :=
    SimplexCategory.Hom.mk (OrderHom.const _ 0)
  have hab : b ≫ a = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
  change restrictHorizontal D w false (b ≫ a) (fun k => 𝟙 (SimplexCategory.mk (ns k))) = _
  rw [hab]
  rfl

private def repeatIsoStringEquivalence :
    Horizontal D w false ns 0 ≌ Horizontal D w false ns m :=
  CategoryTheory.Equivalence.mk (repeatIsoString D w ns m) (firstIsoVertex D w ns m)
    (eqToIso (repeatIsoString_comp_first D w ns m).symm) (repeatIsoStringCounit D w hw ns m)

private theorem constantStrings_weak (r : ℕ) (hw : MorphismProperty.isomorphisms V ≤ w) :
    IsWeakEquivalence (bisimplicialRealization.map (constantStringsNerve D w r)).hom := by
  apply Topology.bisimplicialWeakEquivalence
  left
  intro n
  exact weakEquivalence_of_homotopyInverse _
    (Topology.classifyingEquivalence
      (repeatIsoStringEquivalence D w hw (fun _ : Fin r => n.unop.len) n.unop.len))

end Topology


section Basics

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
variable (D : ExactStructure V)

private theorem graph_admissibleMono {X Y K : V} (f : X ⟶ Y) (j : X ⟶ K) (r : K ⟶ X)
    (h : j ≫ r = 𝟙 X) (hj : D.AdmissibleMono j) : D.AdmissibleMono (biprod.lift f j) := by
  let shear : Y ⊞ K ≅ Y ⊞ K :=
    { hom := biprod.lift (biprod.fst + biprod.snd ≫ r ≫ f) biprod.snd
      inv := biprod.lift (biprod.fst - biprod.snd ≫ r ≫ f) biprod.snd
      hom_inv_id := by
        apply biprod.hom_ext
        · simp [Preadditive.comp_sub]
        · simp
      inv_hom_id := by
        apply biprod.hom_ext
        · simp [Preadditive.comp_add]
        · simp }
  refine D.admissibleMono_of_iso (D.admissibleMono_comp hj (admissibleMono_biprod_inr D Y K))
    (Iso.refl X) shear ?_
  apply biprod.hom_ext
  · simp only [shear, Category.id_comp, Category.assoc, biprod.lift_fst,
      Preadditive.comp_add, biprod.inr_fst, biprod.inr_snd_assoc, comp_zero, zero_add]
    rw [← Category.assoc, h, Category.id_comp, Iso.refl_hom, Category.id_comp]
  · simp [shear]

end Basics

section BoundedCylinder

open HomologicalComplex

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {D : ExactStructure E} {i : E ⥤ A}
  [i.Additive] {acyclic : Bool} [HasFiniteBiproducts (Complexes i none acyclic)]

local notation "V" => Complexes i none acyclic
local notation "G" => inclusion i none acyclic

private theorem graph_cofibration {X Y : V} (f : X ⟶ Y) :
    cofibrations D (biprod.lift f (coneIn.app X)) := by
  intro n
  let F := evaluation i none acyclic n
  letI : F.Additive := evaluation_additive n
  letI := F.preservesFiniteBiproductsOfAdditive
  letI := preservesBinaryBiproducts_of_preservesBiproducts F
  let e := F.mapBiprod Y (boundedCone.obj X)
  refine D.admissibleMono_of_iso
    (graph_admissibleMono D (F.map f) (F.map (coneIn.app X))
      ((coneTermIso X.obj n).hom ≫ biprod.snd) ?_ (coneIn_cofibration X n))
    (Iso.refl _) e.symm ?_
  · change (CochainComplex.mappingCone.inr (𝟙 X.obj)).f n ≫
        (coneTermIso X.obj n).hom ≫ biprod.snd = _
    rw [← Category.assoc]
    change (homotopyCofiber.inrX (𝟙 X.obj) n ≫ (coneTermIso X.obj n).hom) ≫ biprod.snd = _
    rw [coneTermIso, homotopyCofiber.inrX_XIsoBiprod_hom _ (n + 1) n (by rfl), biprod.inr_snd]
    rfl
  · change 𝟙 _ ≫ F.map (biprod.lift f (coneIn.app X)) = _
    rw [Category.id_comp]
    exact (biprod.lift_mapBiprod F _ _ f (coneIn.app X)).symm

private theorem biprod_inr_fst_conflation (B : ExactStructure V) (X K : V) :
    B.IsConflation (ShortComplex.mk (biprod.inr : K ⟶ X ⊞ K) biprod.fst (by simp)) := by
  apply B.conflation_of_iso (S := ShortComplex.mk biprod.inl biprod.snd (by simp)) _
    (B.biprod_isConflation K X)
  exact ShortComplex.isoMk (Iso.refl K) (biprod.braiding K X) (Iso.refl X)
    (by apply biprod.hom_ext <;> simp [biprod.braiding]) (by simp [biprod.braiding])

private theorem cylinderProjection_weak (h : Embedding D i) (B : ExactStructure V)
    (hB : B.IsConflation = conflations D) (X Y : V) :
    w (biprod.fst : Y ⊞ boundedCone.obj X ⟶ Y) := by
  let S : ShortComplex V :=
    ShortComplex.mk (biprod.inr : boundedCone.obj X ⟶ Y ⊞ boundedCone.obj X)
      biprod.fst (by simp)
  have hS : B.IsConflation S := biprod_inr_fst_conflation B Y (boundedCone.obj X)
  rw [hB] at hS
  let R := S.map G
  have hs : R.ShortExact := (conflation_iff h S).mp hS
  have hC : R.X₁.Acyclic := coneAcyclic (i := i) X.obj
  change QuasiIso R.g
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩
  letI : Mono (homologyMap R.g n) := (hs.homology_exact₂ n).mono_g
    ((hC n).isZero_homology.eq_of_src _ _)
  letI : Epi (homologyMap R.g n) := (hs.homology_exact₃ n (n + 1) (by rfl)).epi_f
    ((hC (n + 1)).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end BoundedCylinder


section GridCylinder

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  {J : Type*} [Category* J]

private def sumDiagram (X Y : J ⥤ V) : J ⥤ V where
  obj p := X.obj p ⊞ Y.obj p
  map f := biprod.map (X.map f) (Y.map f)
  map_id p := by apply biprod.hom_ext <;> simp
  map_comp f g := by apply biprod.hom_ext <;> simp

private def sumDiagramMap {X Y X' Y' : J ⥤ V} (f : X ⟶ X') (g : Y ⟶ Y') :
    sumDiagram X Y ⟶ sumDiagram X' Y' where
  app p := biprod.map (f.app p) (g.app p)
  naturality p q a := by
    apply biprod.hom_ext
    · simp only [sumDiagram, Category.assoc, biprod.map_fst, biprod.map_fst_assoc,
        NatTrans.naturality]
    · simp only [sumDiagram, Category.assoc, biprod.map_snd, biprod.map_snd_assoc,
        NatTrans.naturality]

variable {D : ExactStructure V} {r : ℕ} {ns : Fin r → ℕ} {m : ℕ}
  (K : V ⥤ V) [K.Additive] (hK : D.IsExactFunctor D K)

local notation "Grid" => VerticalGrid D ns m

private def gridCylinder (X Y : Grid) : Grid :=
  ⟨sumDiagram Y.obj (X.obj ⋙ K), by
    refine ⟨?_, ?_⟩
    · intro p k
      constructor
      · intro t
        change IsZero (_ ⊞ _)
        rw [biprod_isZero_iff]
        exact ⟨(Y.property.1 p k).1 t, K.map_isZero ((X.property.1 p k).1 t)⟩
      · intro a b c hab hbc
        obtain ⟨hx, hX⟩ := (X.property.1 p k).2 a b c hab hbc
        obtain ⟨hy, hY⟩ := (Y.property.1 p k).2 a b c hab hbc
        let L := ShortComplex.mk _ _ hy
        let R := (ShortComplex.mk _ _ hx).map K
        have hL : D.IsConflation L := hY
        have hR : D.IsConflation R := hK.map_conflation hX
        have z : biprod.map L.f R.f ≫ biprod.map L.g R.g = 0 := by
          apply biprod.hom_ext
          · rw [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, L.zero, comp_zero, zero_comp]
          · rw [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, R.zero, comp_zero, zero_comp]
        exact ⟨z, biprod_conflation D hL hR⟩
    · intro p a b hab
      haveI := X.property.2 p a b hab
      haveI := Y.property.2 p a b hab
      exact (biprod.mapIso (asIso (Y.obj.map _)) (K.mapIso (asIso (X.obj.map _)))).isIso_hom⟩

private def gridCylinderMap {X X' : Grid} (Y : Grid) (f : X ⟶ X') :
    gridCylinder K hK X Y ⟶ gridCylinder K hK X' Y :=
  ⟨sumDiagramMap (𝟙 Y.obj) (Functor.whiskerRight f.hom K)⟩

variable {K hK}

private def gridCylinderTarget (X Y : Grid) : Y ⟶ gridCylinder K hK X Y :=
  ⟨{ app := fun _ => biprod.inl, naturality := by intros; simp [gridCylinder, sumDiagram] }⟩

private def gridCylinderProjection (X Y : Grid) : gridCylinder K hK X Y ⟶ Y :=
  ⟨{ app := fun _ => biprod.fst, naturality := by intros; simp [gridCylinder, sumDiagram] }⟩

variable (j : 𝟭 V ⟶ K)

private def gridCylinderSource {X Y : Grid} (f : X ⟶ Y) : X ⟶ gridCylinder K hK X Y :=
  ⟨{ app := fun p => biprod.lift (f.hom.app p) (j.app (X.obj.obj p))
     naturality := by
       intro a b g
       apply biprod.hom_ext
       · simpa [gridCylinder, sumDiagram] using f.hom.naturality g
       · simpa [gridCylinder, sumDiagram] using j.naturality (X.obj.map g) }⟩

variable (w : MorphismProperty V) [w.IsMultiplicative]

private theorem mapCylinder_compat {X X' Y : Grid} (f : X ⟶ X') :
    gridCylinderMap K hK Y f ≫ gridCylinderProjection X' Y =
      gridCylinderProjection X Y := by
  apply ObjectProperty.hom_ext
  ext p
  change biprod.map (𝟙 (Y.obj.obj p)) (K.map (f.hom.app p)) ≫ biprod.fst = _
  simp [gridCylinderProjection]

private theorem gridCylinderSource_naturality {X X' Y : Grid} (f : X ⟶ Y) (f' : X' ⟶ Y)
    (a : X ⟶ X') (h : a ≫ f' = f) :
    a ≫ gridCylinderSource (hK := hK) j f' =
      gridCylinderSource j f ≫ gridCylinderMap K hK Y a := by
  apply ObjectProperty.hom_ext
  ext p
  apply biprod.hom_ext
  · have he := congrArg (fun t : X ⟶ Y => t.hom.app p) h
    change a.hom.app p ≫ f'.hom.app p = f.hom.app p at he
    simp [gridCylinderSource, gridCylinderMap, sumDiagramMap, he]
  · have he := j.naturality (a.hom.app p)
    simpa [gridCylinderSource, gridCylinderMap, sumDiagramMap] using he

private theorem gridCylinderTarget_naturality {X X' Y : Grid} (a : X ⟶ X') :
    gridCylinderTarget (hK := hK) X Y ≫ gridCylinderMap K hK Y a =
      gridCylinderTarget X' Y := by
  apply ObjectProperty.hom_ext
  ext p
  simp [gridCylinderTarget, gridCylinderMap, sumDiagramMap]

end GridCylinder


section CommaCylinder

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  {D : ExactStructure V} {r : ℕ} {ns : Fin r → ℕ} {m : ℕ}
  (K : V ⥤ V) [K.Additive] (hK : D.IsExactFunctor D K)
  (w : MorphismProperty V) [w.IsMultiplicative]
  (πWeak : ∀ X Y : V, w (biprod.fst : Y ⊞ K.obj X ⟶ Y))
  (cancel : ∀ {X Y Z : V} {f : X ⟶ Y} {g : Y ⟶ Z}, w g → w (f ≫ g) → w f)
  (Y : Horizontal D w false ns m)

local notation "Grid" => VerticalGrid D ns m
local notation "F" => horizontalInclusion D w ns m
local notation "Comma" => CostructuredArrow F Y

private def commaCylinderObj (X : Comma) : Comma := by
  let L : Horizontal D w true ns m := ⟨gridCylinder K hK X.left.obj Y.obj⟩
  refine CostructuredArrow.mk (S := F) (Y := L) ?_
  exact ⟨gridCylinderProjection (hK := hK) X.left.obj Y.obj, fun p => ⟨πWeak _ _, by simp⟩⟩

private def commaCylinderMap {X X' : Comma} (a : X ⟶ X') :
    commaCylinderObj K hK w πWeak Y X ⟶ commaCylinderObj K hK w πWeak Y X' :=
  CostructuredArrow.homMk
    ⟨gridCylinderMap K hK Y.obj a.left.hom, fun p => by
      have hc := (a.left.property p).2 rfl
      refine ⟨cancel (πWeak _ _) ?_, fun _ => ?_⟩
      · change w (biprod.map (𝟙 (Y.obj.obj.obj p)) (K.map (a.left.hom.hom.app p)) ≫ biprod.fst)
        rw [biprod.map_fst, Category.comp_id]
        exact πWeak _ _
      · exact biprod_admissibleMono D (D.admissibleMono_id _) (hK.map_admissibleMono hc)⟩
    (by apply WideSubcategory.hom_ext; exact mapCylinder_compat a.left.hom)

private def commaCylinder : Comma ⥤ Comma where
  obj := commaCylinderObj K hK w πWeak Y
  map := commaCylinderMap K hK w πWeak cancel Y
  map_id X := by
    apply CostructuredArrow.ext
    apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    ext p
    change biprod.map (𝟙 _) (K.map (𝟙 _)) = 𝟙 _
    rw [K.map_id]
    apply biprod.hom_ext <;> simp
  map_comp a b := by
    apply CostructuredArrow.ext
    apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    ext p
    change biprod.map (𝟙 _) (K.map (a.left.hom.hom.app p ≫ b.left.hom.hom.app p)) =
      biprod.map (𝟙 _) (K.map (a.left.hom.hom.app p)) ≫
        biprod.map (𝟙 _) (K.map (b.left.hom.hom.app p))
    rw [K.map_comp]
    apply biprod.hom_ext <;> simp

variable {K hK w πWeak cancel Y}

private def sourceToCommaCylinder (j : 𝟭 V ⟶ K)
    (hj : ∀ {X Y : V} (f : X ⟶ Y), D.AdmissibleMono (biprod.lift f (j.app X))) :
    𝟭 Comma ⟶ commaCylinder K hK w πWeak cancel Y where
  app X := CostructuredArrow.homMk
    ⟨gridCylinderSource j X.hom.hom, fun p => by
      refine ⟨cancel (πWeak _ _) ?_, fun _ => hj _⟩
      change w (biprod.lift (X.hom.hom.hom.app p) (j.app _) ≫ biprod.fst)
      rw [biprod.lift_fst]
      exact (X.hom.property p).1⟩
    (by
      apply WideSubcategory.hom_ext
      apply ObjectProperty.hom_ext
      ext p
      exact biprod.lift_fst _ _)
  naturality X X' a := by
    apply CostructuredArrow.ext
    apply WideSubcategory.hom_ext
    exact gridCylinderSource_naturality j X.hom.hom X'.hom.hom a.left.hom
      (congrArg (fun t => t.hom) a.w)

private def targetToCommaCylinder :
    (Functor.const Comma).obj (identityOverTarget D w ns m Y) ⟶ commaCylinder K hK w πWeak cancel Y where
  app X := CostructuredArrow.homMk
    ⟨gridCylinderTarget X.left.obj Y.obj, fun p => by
      refine ⟨cancel (πWeak _ _) ?_, fun _ => D.admissibleMono_f (D.biprod_isConflation _ _)⟩
      change w (biprod.inl ≫ (biprod.fst : Y.obj.obj.obj p ⊞ K.obj (X.left.obj.obj.obj p) ⟶ _))
      rw [biprod.inl_fst]
      exact w.id_mem _⟩
    (by
      apply WideSubcategory.hom_ext
      apply ObjectProperty.hom_ext
      ext p
      exact biprod.inl_fst)
  naturality X X' a := by
    apply CostructuredArrow.ext
    apply WideSubcategory.hom_ext
    change 𝟙 _ ≫ gridCylinderTarget X'.left.obj Y.obj =
      gridCylinderTarget X.left.obj Y.obj ≫ gridCylinderMap K hK Y.obj a.left.hom
    rw [Category.id_comp]
    exact (gridCylinderTarget_naturality a.left.hom).symm

end CommaCylinder

open HomologicalComplex in
theorem cylinderCommaMaps : CylinderCommaMaps.{u,v,u',v'} := by
  intro E _ _ _ A _ _ D i h acyclic
  letI := h.additive
  intro _ B hB W hW
  letI := h.full
  letI := h.faithful
  let B : ExactStructure (Complexes i none acyclic) := B
  have hK : B.IsExactFunctor B boundedCone := by
    refine ⟨inferInstance, ?_⟩
    intro S hS
    change B.IsConflation (S.map boundedCone)
    rw [hB] at hS ⊢
    exact cone_preserves_conflations S hS
  have hp (U V : Complexes i none acyclic) :
      W.weakEquivalences (biprod.fst : V ⊞ boundedCone.obj U ⟶ V) := by
    rw [hW]
    exact cylinderProjection_weak h B hB U V
  have hc {U V T : Complexes i none acyclic} {f : U ⟶ V} {g : V ⟶ T} :
      W.weakEquivalences g → W.weakEquivalences (f ≫ g) → W.weakEquivalences f := by
    rw [hW]
    intro hg hfg
    change QuasiIso ((inclusion i none acyclic).map g) at hg
    change QuasiIso ((inclusion i none acyclic).map (f ≫ g)) at hfg
    change QuasiIso ((inclusion i none acyclic).map f)
    rw [Functor.map_comp] at hfg
    exact quasiIso_of_comp_right ((inclusion i none acyclic).map f) ((inclusion i none acyclic).map g)
  have hj {U V : Complexes i none acyclic} (f : U ⟶ V) :
      B.AdmissibleMono (biprod.lift f (coneIn.app U)) := by
    change ExactStructureData.IsFirstLeg B.IsConflation _
    rw [hB]
    exact (cofibrations_iff h _).mp (graph_cofibration f)
  refine ⟨boundedCone, coneIn, rfl, (fun _ => HEq.rfl), ?_⟩
  intro r ns m Y
  exact ⟨{
    cylinder := commaCylinder boundedCone hK W.weakEquivalences hp hc Y
    fromSource := sourceToCommaCylinder coneIn (fun f => hj f)
    fromTarget := targetToCommaCylinder
    obj_eq := fun _ _ => rfl
    projection_eq := fun _ _ => HEq.rfl
    map_eq := fun _ _ => HEq.rfl
    fromSource_eq := fun _ _ => HEq.rfl
    fromTarget_eq := fun _ _ => HEq.rfl }⟩

theorem cylinderCommasContractible : CylinderCommasContractible.{u,v,u',v'} := by
  intro E _ _ _ A _ _ D i h acyclic
  letI := h.additive
  intro _ B hB W hW r ns m Y
  obtain ⟨K, j, _, _, hT⟩ := cylinderCommaMaps h acyclic B hB W hW
  obtain ⟨T⟩ := hT r ns m Y
  exact classifying_contractible_of_zigzag _ T.cylinder T.fromSource T.fromTarget

set_option maxHeartbeats 1000000 in
theorem cylinderComparison : CylinderComparison.{u,v,u',v'} := by
  intro E _ _ _ A _ _ D i h acyclic
  letI := h.additive
  intro _ B hB W hW
  have hr (r : ℕ) (ns : Fin r → ℕ) (m : ℕ) :
      IsWeakEquivalence
        (classifyingSpace.map (horizontalInclusion B W.weakEquivalences ns m).toCatHom).hom :=
    QuillenA.costructuredArrowCriterion _ (cylinderCommasContractible h acyclic B hB W hW r ns m)
  refine ⟨hr, fun r => ⟨?_, constantStrings_weak B W.weakEquivalences r W.isomorphisms_le_weakEquivalences⟩⟩
  apply Topology.bisimplicialWeakEquivalence
  exact Or.inl (fun n => hr r (fun _ => n.unop.len) n.unop.len)


section ThreeByThree

open private pushout_conflation pullback_of_common_kernel quotient_of_comp isZero_middle
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  (D : ExactStructure V)

private theorem latching_square {L M : ShortComplex V} (a : L ⟶ M)
    (hL : D.IsConflation L) (hM : D.IsConflation M) :
    ∃ (P : V) (j : L.X₂ ⟶ P) (i : M.X₁ ⟶ P) (p : P ⟶ L.X₃) (k : P ⟶ M.X₂),
      IsPushout L.f a.τ₁ j i ∧ IsPullback k p M.g a.τ₃ ∧
      j ≫ k = a.τ₂ ∧ i ≫ k = M.f := by
  obtain ⟨P, j, i, sq, _⟩ := D.admissibleMono_pushout (D.admissibleMono_f hL) a.τ₁
  let p := sq.desc L.g 0 (by simp)
  let k := sq.desc a.τ₂ M.f a.comm₁₂.symm
  have jp : j ≫ p = L.g := sq.inl_desc ..
  have ip : i ≫ p = 0 := sq.inr_desc ..
  have jk : j ≫ k = a.τ₂ := sq.inl_desc ..
  have ik : i ≫ k = M.f := sq.inr_desc ..
  have hP := pushout_conflation D hL sq jp ip
  have hk : k ≫ M.g = p ≫ a.τ₃ := by
    apply sq.hom_ext
    · simpa only [← Category.assoc, jk, jp] using a.comm₂₃
    · simp only [← Category.assoc, ik, ip, M.zero, zero_comp]
  exact ⟨P, j, i, p, k, sq, pullback_of_common_kernel D hP hM ik hk, jk, ik⟩

private theorem middle_iso {L M : ShortComplex V} (a : L ⟶ M)
    (hL : D.IsConflation L) (hM : D.IsConflation M)
    [IsIso a.τ₁] [IsIso a.τ₃] : IsIso a.τ₂ := by
  obtain ⟨_, j, _, _, k, sq, pb, hjk, _⟩ := latching_square D a hL hM
  letI := sq.isIso_inl_of_isIso
  letI := pb.isIso_fst_of_isIso
  rw [← hjk]
  infer_instance

private theorem cokernel_iso {L M : ShortComplex V} (a : L ⟶ M)
    (hL : D.IsConflation L) (hM : D.IsConflation M)
    [IsIso a.τ₁] [IsIso a.τ₂] : IsIso a.τ₃ := by
  have e : M.f ≫ inv a.τ₂ = inv a.τ₁ ≫ L.f := by
    apply (cancel_epi a.τ₁).1
    rw [← Category.assoc, a.comm₁₂, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      IsIso.hom_inv_id_assoc]
  have hz : M.f ≫ (inv a.τ₂ ≫ L.g) = 0 := by
    rw [← Category.assoc, e, Category.assoc, L.zero, comp_zero]
  let t := CokernelCofork.IsColimit.desc' (D.gIsCokernel hM) _ hz
  have ht : M.g ≫ t.1 = inv a.τ₂ ≫ L.g := t.2
  letI := D.epi_of_admissibleEpi (D.admissibleEpi_g hL)
  letI := D.epi_of_admissibleEpi (D.admissibleEpi_g hM)
  refine ⟨⟨t.1, (cancel_epi L.g).1 ?_, (cancel_epi M.g).1 ?_⟩⟩
  · rw [← Category.assoc, ← a.comm₂₃, Category.assoc, ht, IsIso.hom_inv_id_assoc,
      Category.comp_id]
  · rw [← Category.assoc, ht, Category.assoc, ← a.comm₂₃, IsIso.inv_hom_id_assoc,
      Category.comp_id]

private theorem cokernel_row {L M N : ShortComplex V} (a : L ⟶ M) (b : M ⟶ N)
    (hL : D.IsConflation L) (hM : D.IsConflation M)
    {z₁ : a.τ₁ ≫ b.τ₁ = 0} {z₂ : a.τ₂ ≫ b.τ₂ = 0} {z₃ : a.τ₃ ≫ b.τ₃ = 0}
    (h₁ : D.IsConflation (ShortComplex.mk _ _ z₁))
    (h₂ : D.IsConflation (ShortComplex.mk _ _ z₂))
    (h₃ : D.IsConflation (ShortComplex.mk _ _ z₃)) : D.IsConflation N := by
  obtain ⟨P, j, i, p, k, sq, pb, hjk, hik⟩ := latching_square D a hL hM
  let q := sq.desc 0 b.τ₁ (by simp [z₁])
  have jq : j ≫ q = 0 := sq.inl_desc ..
  have iq : i ≫ q = b.τ₁ := sq.inr_desc ..
  have hq := pushout_conflation D h₁ sq.flip iq jq
  have zk : k ≫ (M.g ≫ b.τ₃) = 0 := by
    rw [← Category.assoc, pb.w, Category.assoc, z₃, comp_zero]
  have hk : D.IsConflation (ShortComplex.mk k (M.g ≫ b.τ₃) zk) := by
    apply D.conflation_of_isKernel (S := ShortComplex.mk _ _ zk)
      (D.admissibleEpi_comp (D.admissibleEpi_g hM) (D.admissibleEpi_g h₃))
    letI : Mono a.τ₃ := D.mono_of_admissibleMono (D.admissibleMono_f h₃)
    letI : Mono k := pb.mono_fst_of_mono
    refine KernelFork.IsLimit.ofι' k zk (fun {T} t ht => ?_)
    let y := KernelFork.IsLimit.lift' (D.fIsKernel h₃) (t ≫ M.g)
      (by simpa only [Category.assoc] using ht)
    have hy : y.1 ≫ a.τ₃ = t ≫ M.g := y.2
    exact ⟨pb.lift t y.1 hy.symm, pb.lift_fst ..⟩
  have zjk : (j ≫ k) ≫ b.τ₂ = 0 := by rw [hjk, z₂]
  have h_jk : D.IsConflation (ShortComplex.mk (j ≫ k) b.τ₂ zjk) := by
    convert h₂ using 2
  have hkb : k ≫ b.τ₂ = q ≫ N.f := by
    apply sq.hom_ext
    · simp only [← Category.assoc, hjk, jq, z₂, zero_comp]
    · simpa only [← Category.assoc, hik, iq] using b.comm₁₂.symm
  obtain ⟨_, hN⟩ := quotient_of_comp D jq zjk zk hq h_jk hk hkb b.comm₂₃
  exact hN

end ThreeByThree


section GridExact

open private pointwiseExact diagramConflation inheritedExact inherited_biproducts pointwise_iff
  diagram_firstLeg inherited_firstLeg zero_exactDiagram
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  (D : ExactStructure V) {r : ℕ} (ns : Fin r → ℕ) (m : ℕ)

local notation "J" => GridIndex ns m
local instance : HasFiniteBiproducts (GridIndex ns m ⥤ V) :=
  HasFiniteBiproducts.of_hasFiniteProducts
local notation "P" => IsVerticalGrid D ns m
local notation "Grid" => VerticalGrid D ns m

private abbrev atPoint (x : J) : (J ⥤ V) ⥤ V := (evaluation J V).obj x

private def shortComplexOfDiagramMap (S : ShortComplex (J ⥤ V)) {x y : J} (f : x ⟶ y) :
    S.map (atPoint ns m x) ⟶ S.map (atPoint ns m y) :=
  ShortComplex.homMk (S.X₁.map f) (S.X₂.map f) (S.X₃.map f)
    (S.f.naturality f) (S.g.naturality f)

private theorem grid_extensionClosed :
    Specs.RelativeFlags.ExtensionClosed (pointwiseExact D) P := by
  intro S hS hL hR
  refine ⟨?_, ?_⟩
  · intro p k
    let F := (Functor.whiskeringLeft _ _ V).obj (line p k).toFunctor
    exact RelativeFlags.diagram_extension_closed D (S.map F)
      (fun x => hS (line p k x)) (hL.1 p k) (hR.1 p k)
  · intro p a b hab
    let F := shortComplexOfDiagramMap ns m S ((stringLine p).toFunctor.map (homOfLE hab))
    letI : IsIso F.τ₁ := hL.2 p a b hab
    letI : IsIso F.τ₃ := hR.2 p a b hab
    exact middle_iso D F (hS ⟨a, p⟩) (hS ⟨b, p⟩)

private theorem zero_isGrid : ∃ X, P X ∧ IsZero X := by
  refine ⟨(Functor.const J).obj (0 : V), ⟨?_, ?_⟩, ?_⟩
  · intro p k
    exact zero_exactDiagram D _
  · intros
    exact inferInstanceAs (IsIso (𝟙 (0 : V)))
  · exact Functor.isZero_iff _ |>.mpr (fun _ => isZero_zero _)

private theorem gridBiproducts : HasFiniteBiproducts Grid :=
  inherited_biproducts _ _ (grid_extensionClosed D ns m) (zero_isGrid D ns m)

local instance : HasFiniteBiproducts (VerticalGrid D ns m) := gridBiproducts D ns m

private def gridExactStructure : ExactStructure Grid :=
  inheritedExact _ _ (grid_extensionClosed D ns m) (zero_isGrid D ns m)

private theorem gridConflation_iff (S : ShortComplex Grid) :
    (gridExactStructure D ns m).IsConflation S ↔ PointwiseConflation D S :=
  pointwise_iff D P S

private theorem gridCokernel_closed {S : ShortComplex (J ⥤ V)}
    (hS : diagramConflation D S) (hL : P S.X₁) (hM : P S.X₂) :
    P S.X₃ := by
  refine ⟨?_, ?_⟩
  · intro p k
    let F := (line p k).toFunctor
    let L := F ⋙ S.X₁
    let M := F ⋙ S.X₂
    let N := F ⋙ S.X₃
    have hz (a : Fin (ns k + 1)) : IsZero (N.obj (diagonal a)) := by
      let u := F.obj (diagonal a)
      let T := S.map (atPoint ns m u)
      have hzM : IsZero T.X₂ := (hM.1 p k).1 a
      letI := D.epi_of_admissibleEpi (D.admissibleEpi_g (hS u))
      apply (IsZero.iff_id_eq_zero _).2
      apply (cancel_epi T.g).1
      change T.g ≫ 𝟙 T.X₃ = T.g ≫ 0
      rw [Category.comp_id, comp_zero]
      exact hzM.eq_of_src _ _
    constructor
    · exact hz
    · intro a b c hab hbc
      let f := across hab hbc
      let g := down hab hbc
      obtain ⟨zL, hCL⟩ := (hL.1 p k).2 a b c hab hbc
      obtain ⟨zM, hCM⟩ := (hM.1 p k).2 a b c hab hbc
      have zN : N.map f ≫ N.map g = 0 := by
        let i : interval a b hab ⟶ diagonal b := down hab le_rfl
        let j : diagonal b ⟶ interval b c hbc := across le_rfl hbc
        rw [← N.map_comp, Subsingleton.elim (f ≫ g) (i ≫ j), N.map_comp,
          (hz b).eq_of_tgt (N.map i) 0, zero_comp]
      let C₁ : ShortComplex V := ShortComplex.mk (L.map f) (L.map g) zL
      let C₂ : ShortComplex V := ShortComplex.mk (M.map f) (M.map g) zM
      let C₃ : ShortComplex V := ShortComplex.mk (N.map f) (N.map g) zN
      let η : C₁ ⟶ C₂ := ShortComplex.homMk (S.f.app _) (S.f.app _) (S.f.app _)
        (S.f.naturality (F.map f)).symm (S.f.naturality (F.map g)).symm
      let ε : C₂ ⟶ C₃ := ShortComplex.homMk (S.g.app _) (S.g.app _) (S.g.app _)
        (S.g.naturality (F.map f)).symm (S.g.naturality (F.map g)).symm
      exact ⟨zN, cokernel_row D η ε hCL hCM
        (hS (F.obj (interval a b hab)))
        (hS (F.obj (interval a c (hab.trans hbc))))
        (hS (F.obj (interval b c hbc)))⟩
  · intro p a b hab
    let F := shortComplexOfDiagramMap ns m S ((stringLine p).toFunctor.map (homOfLE hab))
    letI : IsIso F.τ₁ := hL.2 p a b hab
    letI : IsIso F.τ₂ := hM.2 p a b hab
    exact cokernel_iso D F (hS ⟨a, p⟩) (hS ⟨b, p⟩)

private theorem grid_admissibleMono_iff {X Y : Grid} (f : X ⟶ Y) :
    (gridExactStructure D ns m).AdmissibleMono f ↔ ∀ x : J, D.AdmissibleMono (f.hom.app x) := by
  constructor
  · rintro ⟨Q, q, z, h⟩ p
    obtain ⟨_, hS⟩ := (gridConflation_iff D ns m _).mp h p
    exact D.admissibleMono_f hS
  · intro hf
    obtain ⟨Q, q, z, h⟩ := diagram_firstLeg D f.hom hf
    exact inherited_firstLeg (pointwiseExact D) P f h
      (gridCokernel_closed D ns m h X.property Y.property)

private theorem gridExactDiagram_iff {n : ℕ} (X : Ar n ⥤ Grid) :
    IsExactDiagram (gridExactStructure D ns m) X ↔ ∀ p : J, IsExactDiagram D (X ⋙ (P).ι ⋙ (evaluation J V).obj p) := by
  constructor
  · intro h p
    refine ⟨fun a => ((P).ι ⋙ (evaluation J V).obj p).map_isZero (h.1 a), ?_⟩
    intro a b c hab hbc
    obtain ⟨w, hw⟩ := h.2 a b c hab hbc
    exact (gridConflation_iff D ns m _).1 hw p
  · intro h
    refine ⟨fun a => ?_, ?_⟩
    · let Z := X.obj (diagonal a)
      apply IsZero.of_full_of_faithful_of_isZero (P).ι Z
      apply (Functor.isZero_iff _).2
      exact fun p => (h p).1 a
    · intro a b c hab hbc
      have z : X.map (across hab hbc) ≫ X.map (down hab hbc) = 0 := by
        apply ObjectProperty.hom_ext
        ext p
        obtain ⟨w, _⟩ := (h p).2 a b c hab hbc
        exact w
      exact ⟨z, (gridConflation_iff D ns m _).2
        (fun p => (h p).2 a b c hab hbc)⟩

private theorem gridRelativeDiagram_iff (j : ℕ) (U : ObjectProperty V)
    (X : Ar (j + 1) ⥤ Grid) :
    IsRelativeArray D U ns m j X ↔ IsRelativeDiagram (gridExactStructure D ns m)
      (fun Q => ∀ p : J, U (Q.obj.obj p)) X := by
  constructor
  · intro hX
    exact ⟨(gridExactDiagram_iff D ns m X).2 (fun p => (hX p).1),
      fun q hq p => (hX p).2 q hq⟩
  · intro hX p
    exact ⟨(gridExactDiagram_iff D ns m X).1 hX.1 p, fun q hq => hX.2 q hq p⟩

theorem verticalGridExact : VerticalGridExact.{u,v} := by
  intro V _ _ _ D r ns m
  refine ⟨gridBiproducts D ns m, gridExactStructure D ns m,
    gridConflation_iff D ns m, grid_admissibleMono_iff D ns m,
    gridRelativeDiagram_iff D ns m, ?_⟩
  intro W hW n X Y f
  rw [RelativeFlags.standard_cofibrations (gridExactStructure D ns m) W n hW f]
  simp only [hW]
  exact forall_congr' (fun q => grid_admissibleMono_iff D ns m (f.hom.app q))

end GridExact


section ChosenQuotients

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (D : ExactStructure C) {n : ℕ} {X Y : Ar (n + 1) ⥤ C}

private def extendPositiveRow (z : IsZero (X.obj (row 0)))
    (f : (relativeRow n).toFunctor ⋙ X ⟶ (relativeRow n).toFunctor ⋙ Y) :
    row.toFunctor ⋙ X ⟶ row.toFunctor ⋙ Y where
  app := Fin.cases 0 f.app
  naturality := by
    intro a b g
    cases a using Fin.cases with
    | zero => exact z.eq_of_src _ _
    | succ a =>
      cases b using Fin.cases with
      | zero => exact (Fin.succ_ne_zero _ (Fin.le_zero_iff.mp (leOfHom g))).elim
      | succ b => exact f.naturality (homOfLE (Fin.succ_le_succ_iff.mp (leOfHom g)))

private theorem projection_epi (hX : IsExactDiagram D X) (p : Ar (n + 1)) :
    Epi (projection X p) := by
  obtain ⟨_, hc⟩ := hX.2 0 p.val.1 p.val.2 (Fin.zero_le _) p.property
  exact D.epi_of_admissibleEpi (D.admissibleEpi_g hc)

private theorem rowProjection_naturality (X : Ar (n + 1) ⥤ C) {a b : Ar (n + 1)} (f : a ⟶ b) :
    projection X a ≫ X.map f =
      X.map (row.toFunctor.map (homOfLE (leOfHom f).2)) ≫ projection X b := by
  rw [← X.map_comp, ← X.map_comp]
  exact X.congr_map (Subsingleton.elim _ _)

private noncomputable def extendRowComponent (hX : IsExactDiagram D X) (hY : IsExactDiagram D Y)
    (f : row.toFunctor ⋙ X ⟶ row.toFunctor ⋙ Y) (p : Ar (n + 1)) :
    {a : X.obj p ⟶ Y.obj p //
      projection X p ≫ a = f.app p.val.2 ≫ projection Y p} := by
  let j := across (Fin.zero_le p.val.1) p.property
  let hx := Classical.choose_spec (hX.2 0 p.val.1 p.val.2 (Fin.zero_le _) p.property)
  let zy := Classical.choose (hY.2 0 p.val.1 p.val.2 (Fin.zero_le _) p.property)
  have hf := f.naturality (homOfLE p.property)
  change X.map j ≫ f.app p.val.2 = f.app p.val.1 ≫ Y.map j at hf
  have hz : X.map j ≫ (f.app p.val.2 ≫ projection Y p) = 0 := by
    rw [← Category.assoc, hf, Category.assoc, zy, comp_zero]
  exact CokernelCofork.IsColimit.desc' (D.gIsCokernel hx) _ hz

private noncomputable def extendRow (hX : IsExactDiagram D X) (hY : IsExactDiagram D Y)
    (f : row.toFunctor ⋙ X ⟶ row.toFunctor ⋙ Y) : X ⟶ Y where
  app p := (extendRowComponent D hX hY f p).1
  naturality := by
    intro a b g
    letI := projection_epi D hX a
    apply (cancel_epi (projection X a)).1
    let h := fun p => (extendRowComponent D hX hY f p).2
    change projection X a ≫ (X.map g ≫ _) = projection X a ≫ (_ ≫ Y.map g)
    have e := f.naturality (homOfLE (leOfHom g).2)
    change X.map (row.toFunctor.map (homOfLE (leOfHom g).2)) ≫ f.app b.val.2 =
      f.app a.val.2 ≫ Y.map (row.toFunctor.map (homOfLE (leOfHom g).2)) at e
    calc
      _ = (X.map (row.toFunctor.map (homOfLE (leOfHom g).2)) ≫ f.app b.val.2) ≫
          projection Y b := by rw [← Category.assoc, rowProjection_naturality X g,
            Category.assoc, h b, Category.assoc]
      _ = f.app a.val.2 ≫ (projection Y a ≫ Y.map g) := by
        rw [e, Category.assoc, rowProjection_naturality Y g]
      _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (fun q => q ≫ Y.map g) (h a).symm).trans (Category.assoc _ _ _))

private theorem extendRow_restrict (hX : IsExactDiagram D X) (hY : IsExactDiagram D Y)
    (f : row.toFunctor ⋙ X ⟶ row.toFunctor ⋙ Y) (p : Fin (n + 2)) :
    (extendRow D hX hY f).app (row p) = f.app p := by
  have hp := (extendRowComponent D hX hY f (row p)).2
  have hp' (T : Ar (n + 1) ⥤ C) : projection T (row p) = 𝟙 _ := T.map_id _
  have e1 : (𝟙 _) ≫ (extendRow D hX hY f).app (row p) =
      projection X (row p) ≫ (extendRow D hX hY f).app (row p) :=
    congrArg (fun q => q ≫ (extendRow D hX hY f).app (row p)) (hp' X).symm
  have e2 : f.app p ≫ projection Y (row p) = f.app p ≫ 𝟙 _ :=
    congrArg (fun q => f.app p ≫ q) (hp' Y)
  exact (Category.id_comp _).symm.trans (e1.trans (hp.trans (e2.trans (Category.comp_id _))))

private theorem posRow_faithful (hX : IsExactDiagram D X)
    {a b : X ⟶ Y} (h : Functor.whiskerLeft (relativeRow n).toFunctor a =
      Functor.whiskerLeft (relativeRow n).toFunctor b) : a = b := by
  ext p
  letI := projection_epi D hX p
  apply (cancel_epi (projection X p)).1
  rw [a.naturality, b.naturality]
  have e (i : Fin (n + 2)) : a.app (row i) = b.app (row i) := by
    cases i using Fin.cases with
    | zero => exact (hX.1 0).eq_of_src _ _
    | succ i => exact congrArg (fun f => f.app i) h
  rw [e]

end ChosenQuotients


section RelativeRows

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  (B : ExactStructure V) {r : ℕ} (ns : Fin r → ℕ) (m j : ℕ) (U : ObjectProperty V)

local notation "Grid" => VerticalGrid B ns m
local notation "P" => IsVerticalGrid B ns m
local notation "G" => gridExactStructure B ns m
local notation "J" => GridIndex ns m
local instance : HasFiniteBiproducts (VerticalGrid B ns m) := gridBiproducts B ns m
local notation "R" => RelativeArray B U ns m j

private theorem relativeArray_exact (X : R) :
    IsExactDiagram G X.obj :=
  ((gridRelativeDiagram_iff B ns m j U X.obj).1 X.property).1

private def arrayRow : R ⥤ (Fin (j + 1) ⥤ Grid) where
  obj X := (relativeRow j).toFunctor ⋙ X.obj
  map f := Functor.whiskerLeft (relativeRow j).toFunctor f.hom

private def arrayRowFullyFaithful : (arrayRow B ns m j U).FullyFaithful where
  preimage {X Y} f :=
    ⟨extendRow G (relativeArray_exact B ns m j U X) (relativeArray_exact B ns m j U Y)
      (extendPositiveRow ((relativeArray_exact B ns m j U X).1 0) f)⟩
  map_preimage {X Y} f := by
    apply NatTrans.ext
    funext p
    exact extendRow_restrict G (relativeArray_exact B ns m j U X)
      (relativeArray_exact B ns m j U Y) _ p.succ
  preimage_map {X Y} f := by
    apply ObjectProperty.hom_ext
    apply posRow_faithful G (relativeArray_exact B ns m j U X)
    apply NatTrans.ext
    funext p
    exact extendRow_restrict G (relativeArray_exact B ns m j U X)
      (relativeArray_exact B ns m j U Y) _ p.succ

variable (w : MorphismProperty V) [w.IsMultiplicative]
  (hw : MorphismProperty.isomorphisms V ≤ w)

private def horizontalIso {X Y : Horizontal B w true ns m} (e : X.obj ≅ Y.obj) : X ≅ Y := by
  have isoAdm {S T : Grid} (a : S ⟶ T) [IsIso a] : horizontalArrows B w true a := by
    intro p
    let F := (P).ι ⋙ (evaluation J V).obj p
    haveI : IsIso (a.hom.app p) := F.map_isIso (f := a)
    exact ⟨hw _ inferInstance, fun _ => B.admissibleMono_of_iso
      (B.admissibleMono_id _) (Iso.refl _) (asIso (a.hom.app p)) (by simp)⟩
  exact WideSubcategory.isoMk e (isoAdm e.hom) (isoAdm e.inv)

private def liftFlagIso {X Y : Fin (j + 1) ⥤ Horizontal B w true ns m}
    (e : X ⋙ horizontalForget B w true ns m ≅ Y ⋙ horizontalForget B w true ns m) : X ≅ Y :=
  NatIso.ofComponents (fun p => horizontalIso B ns m w hw (e.app p))
    (by intro a b f; apply WideSubcategory.hom_ext; exact e.hom.naturality f)

private def arrayHorizontalRow
    (rowsWeak : ∀ (X : R) {a b : Fin (j + 1)} (f : a ⟶ b),
      horizontalArrows (ns := ns) (m := m) B w true (((arrayRow B ns m j U).obj X).map f)) :
    WideSubcategory (arrayIsos B U ns m j) ⥤ (Fin (j + 1) ⥤ Horizontal B w true ns m) where
  obj X :=
    { obj := fun p => ⟨X.obj.obj.obj (relativeRow j p)⟩
      map := fun f => ⟨((arrayRow B ns m j U).obj X.obj).map f, rowsWeak X.obj f⟩
      map_id := fun p => by apply WideSubcategory.hom_ext; exact ((arrayRow B ns m j U).obj X.obj).map_id p
      map_comp := fun f g => by apply WideSubcategory.hom_ext; exact ((arrayRow B ns m j U).obj X.obj).map_comp f g }
  map {X Y} f :=
    { app := fun p =>
        letI : IsIso f.hom := f.property
        haveI : IsIso (f.hom.hom.app (relativeRow j p)) :=
          ((IsRelativeArray B U ns m j).ι ⋙
          (CategoryTheory.evaluation (Ar (j + 1)) Grid).obj (relativeRow j p)).map_isIso
            (f := f.hom)
        (horizontalIso B ns m w hw (asIso (f.hom.hom.app (relativeRow j p)))).hom
      naturality := by
        intro a b g
        apply WideSubcategory.hom_ext
        exact f.hom.hom.naturality ((relativeRow j).toFunctor.map g) }
  map_id X := by
    apply NatTrans.ext
    funext p
    apply WideSubcategory.hom_ext
    rfl
  map_comp f g := by
    apply NatTrans.ext
    funext p
    apply WideSubcategory.hom_ext
    rfl

private def arrayToHorizontalFlags
    (rowsWeak : ∀ (X : R) {a b : Fin (j + 1)} (f : a ⟶ b),
      horizontalArrows (ns := ns) (m := m) B w true (((arrayRow B ns m j U).obj X).map f)) :
    WideSubcategory (arrayIsos B U ns m j) ⥤ HorizontalFlags B w ns m j where
  obj X := ⟨(arrayHorizontalRow B ns m j U w hw rowsWeak).obj X⟩
  map {X Y} f := by
    refine ⟨(arrayHorizontalRow B ns m j U w hw rowsWeak).map f, ?_⟩
    change IsIso ((arrayHorizontalRow B ns m j U w hw rowsWeak).map f)
    letI (p : Fin (j + 1)) : IsIso (((arrayHorizontalRow B ns m j U w hw rowsWeak).map f).app p) := by
      letI : IsIso f.hom := f.property
      haveI : IsIso (f.hom.hom.app (relativeRow j p)) :=
        ((IsRelativeArray B U ns m j).ι ⋙
          (CategoryTheory.evaluation (Ar (j + 1)) Grid).obj (relativeRow j p)).map_isIso (f := f.hom)
      exact (horizontalIso B ns m w hw (asIso (f.hom.hom.app (relativeRow j p)))).isIso_hom
    exact NatIso.isIso_of_isIso_app _
  map_id X := by
    apply WideSubcategory.hom_ext
    exact (arrayHorizontalRow B ns m j U w hw rowsWeak).map_id X
  map_comp f g := by
    apply WideSubcategory.hom_ext
    exact (arrayHorizontalRow B ns m j U w hw rowsWeak).map_comp f g

end RelativeRows


section RelativeEquivalence

open private zero_pushout_iff from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags
open KTheoryFoundations.Waldhausen (FlagQuotients.choose FlagQuotients.extend FlagQuotients.firstRowIso)

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  (B : ExactStructure V) {r : ℕ} (ns : Fin r → ℕ) (m j : ℕ) (U : ObjectProperty V)
  (w : MorphismProperty V) [w.IsMultiplicative] (hw : MorphismProperty.isomorphisms V ≤ w)
  (hU : ∀ S : ShortComplex V, B.IsConflation S → (w S.f ↔ U S.X₃))

local notation "Grid" => VerticalGrid B ns m
local notation "G" => gridExactStructure B ns m
local notation "P" => IsVerticalGrid B ns m
local instance : HasFiniteBiproducts (VerticalGrid B ns m) := gridBiproducts B ns m
local notation "R" => RelativeArray B U ns m j
local notation "H" => HorizontalFlags B w ns m j
local notation "W" => RelativeFlags.exactWaldhausen G

include hU in
private theorem relativeRow_isWeakCofibration (X : R) {a b : Fin (j + 1)} (f : a ⟶ b) :
    horizontalArrows (ns := ns) (m := m) B w true
      (((arrayRow B ns m j U).obj X).map f) := by
  intro p
  let h := Fin.succ_le_succ_iff.mpr (leOfHom f)
  obtain ⟨z, hz⟩ := (X.property p).1.2 0 a.succ b.succ (Fin.zero_le _) h
  exact ⟨(hU _ hz).mpr ((X.property p).2 (interval a.succ b.succ h) (Fin.succ_ne_zero _)),
    fun _ => B.admissibleMono_f hz⟩

private def completedHorizontalRow (X : H) : Flag W (j + 1) := by
  let F : ComposableArrows Grid j := X.obj ⋙ horizontalForget B w true ns m
  let Y := F.precomp ((W).zeroIsZero.to_ F.left)
  refine ⟨Y, rfl, ?_⟩
  intro a b hab
  cases a using Fin.cases with
  | zero => exact (W).cofibration_from_zero _ _
  | succ a =>
    cases b using Fin.cases with
    | zero => exact (Fin.succ_ne_zero _ (Fin.le_zero_iff.mp hab)).elim
    | succ b =>
      change (G).AdmissibleMono (F.map (homOfLE (Fin.succ_le_succ_iff.mp hab)))
      exact (grid_admissibleMono_iff B ns m _).2
        (fun p => ((X.obj.map (homOfLE (Fin.succ_le_succ_iff.mp hab))).property p).2 rfl)

private theorem completedHorizontalRow_positiveWeak (X : H) {a b : Fin (j + 2)}
    (hab : a ≤ b) (ha : a ≠ 0) (p : GridIndex ns m) :
    w ((((completedHorizontalRow B ns m j w X).obj.map (homOfLE hab)).hom.app p)) := by
  cases a using Fin.cases with
  | zero => exact (ha rfl).elim
  | succ a =>
    cases b using Fin.cases with
    | zero => exact (Fin.succ_ne_zero _ (Fin.le_zero_iff.mp hab)).elim
    | succ b => exact ((X.obj.map (homOfLE (Fin.succ_le_succ_iff.mp hab))).property p).1

private def arrayCompletingFlag (X : H) : R := by
  let F := completedHorizontalRow B ns m j w X
  let Q := FlagQuotients.choose F
  let Y := Q.extend
  have hY : IsExactDiagram G Y.obj :=
    (RelativeFlags.chosen_zero_flags G W (j + 1) rfl Y.obj Y.property.1).2 Y.property
  refine ⟨Y.obj, fun p => ⟨(gridExactDiagram_iff B ns m Y.obj).1 hY p, ?_⟩⟩
  intro a ha
  let f := F.obj.map (homOfLE a.property)
  let z : f ≫ Q.π a = 0 := (Q.pushout a).w.trans
    (by rw [(W).zeroIsZero.eq_of_src ((W).zeroIsZero.to_ _) 0, comp_zero])
  have hc := (zero_pushout_iff (W).zeroIsZero z).1 (Q.pushout a)
  have S := (G).conflation_of_isCokernel (S := ShortComplex.mk f (Q.π a) z)
    (F.property.2 _ _ a.property) hc.some
  obtain ⟨_, hS⟩ := (gridConflation_iff B ns m _).1 S p
  exact (hU _ hS).mp (completedHorizontalRow_positiveWeak B ns m j w X a.property ha p)

private def compareRelativeRows :
    WideSubcategory (arrayIsos B U ns m j) ⥤ H :=
  arrayToHorizontalFlags B ns m j U w hw (relativeRow_isWeakCofibration B ns m j U w hU)

private theorem compareRelativeRows_forget :
    compareRelativeRows B ns m j U w hw hU ⋙ forgetFlag B w ns m j =
      rowOfArray B U ns m j := rfl

private theorem compareRelativeRows_essSurj :
    (compareRelativeRows B ns m j U w hw hU).EssSurj := by
  constructor
  intro X
  let F := completedHorizontalRow B ns m j w X
  let Q := FlagQuotients.choose F
  let succ : Fin (j + 1) →o Fin (j + 2) := ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.mpr h⟩
  have e : ((compareRelativeRows B ns m j U w hw hU).obj
      ⟨arrayCompletingFlag B ns m j U w hU X⟩).obj ⋙ horizontalForget B w true ns m ≅
        X.obj ⋙ horizontalForget B w true ns m :=
    Functor.isoWhiskerLeft succ.toFunctor
      ((ObjectProperty.ι _).mapIso Q.firstRowIso.symm)
  let h := liftFlagIso B ns m j w hw e
  exact ⟨⟨arrayCompletingFlag B ns m j U w hU X⟩,
    ⟨WideSubcategory.isoMk h h.isIso_hom h.isIso_inv⟩⟩

private theorem forgetFlag_map_injective {X Y : H} {f g : X ⟶ Y}
    (he : (forgetFlag B w ns m j).map f = (forgetFlag B w ns m j).map g) : f = g := by
  apply WideSubcategory.hom_ext
  apply NatTrans.ext
  funext p
  apply WideSubcategory.hom_ext
  exact congrArg (fun a => a.app p) he

private theorem compareRelativeRows_isEquivalence :
    (compareRelativeRows B ns m j U w hw hU).IsEquivalence := by
  let F := compareRelativeRows B ns m j U w hw hU
  let L := forgetFlag B w ns m j
  let Rf := arrayRowFullyFaithful B ns m j U
  refine ⟨?_, ?_, compareRelativeRows_essSurj B ns m j U w hw hU⟩
  · constructor
    intro X Y f g h
    apply WideSubcategory.hom_ext
    apply Rf.map_injective
    exact congrArg L.map h
  · constructor
    intro X Y f
    letI : IsIso f.hom := f.property
    let e := Functor.isoWhiskerRight (asIso f.hom) (horizontalForget B w true ns m)
    let a := Rf.preimageIso e
    refine ⟨⟨a.hom, a.isIso_hom⟩, ?_⟩
    apply forgetFlag_map_injective B ns m j w
    exact Rf.map_preimage e.hom

end RelativeEquivalence

open private quasiIso_f_of_acyclic from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes

set_option maxHeartbeats 1000000 in
theorem relativeFlagIdentification : RelativeFlagIdentification.{u,v,u',v'} := by
  intro E _ _ _ A _ _ D i h acyclic
  letI := h.additive
  intro _ B hB W hW r
  have hU (S : ShortComplex (Complexes i none acyclic)) (hS : B.IsConflation S) :
      W.weakEquivalences S.f ↔ acyclicObjects i acyclic S.X₃ := by
    rw [hB] at hS
    rw [hW]
    have h := (conflation_iff h S).mp hS
    exact ⟨h.acyclic_X₃, quasiIso_f_of_acyclic h⟩
  refine ⟨fun ns m j => compareRelativeRows B ns m j _ W.weakEquivalences
    W.isomorphisms_le_weakEquivalences hU, ?_, ?_⟩
  · intro ns m j
    exact ⟨compareRelativeRows_isEquivalence B ns m j _ W.weakEquivalences
      W.isomorphisms_le_weakEquivalences hU,
      compareRelativeRows_forget B ns m j _ W.weakEquivalences
        W.isomorphisms_le_weakEquivalences hU⟩
  · intro ns ls m s j k α β γ
    rfl

end KTheoryFoundations.ComplexCylinder
