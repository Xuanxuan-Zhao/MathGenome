import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SignedHomOpenRestrictionComposition
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex
open CochainComplex.HomComplex (Triplet)
open SchemeFoundations.LineBundleSpecs
  (internalHom homToSheaf homPresheaf HomOn AdditiveHomOn)
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.SignedHomOpenRestrictionComposition

universe u

namespace SchemeFoundations.SignedHomOpenRestrictionComposition

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
set_option linter.style.haveILetI false

attribute [local instance] moduleRestrictionAdditive

open private restrictPresheaf restrictHomPresheafIso restrictHomOn homOn_ext
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

open private restrictEquivalence from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel

private instance restrictionRightAdjoint {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (moduleRestriction f).IsRightAdjoint := by
  let U := f.opensRange
  let F := AdvancedHomologicalAlgebra.SheafTheory.restriction Y.ringCatSheaf U
  let R := moduleRestriction f.isoOpensRange.hom
  letI : R.IsEquivalence := restrictEquivalence f.isoOpensRange
  letI : F.IsRightAdjoint := inferInstanceAs
    (AdvancedHomologicalAlgebra.SheafTheory.restriction Y.ringCatSheaf U).IsRightAdjoint
  let e : moduleRestriction f ≅ F ⋙ R :=
    Scheme.Modules.restrictFunctorCongr f.isoOpensRange_hom_ι.symm ≪≫
      Scheme.Modules.restrictFunctorComp f.isoOpensRange.hom U.ι ≪≫
      CategoryTheory.Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv U).symm R
  exact ⟨_, ⟨(Adjunction.ofIsRightAdjoint (F ⋙ R)).ofNatIsoRight e.symm⟩⟩

theorem exactRestriction : exactRestrictionType.{u} := by
  intro X Y f _
  exact ((moduleRestriction f).exact_tfae.out 4 3).mp
    (show PreservesFiniteLimits (moduleRestriction f) ∧
        PreservesFiniteColimits (moduleRestriction f) from ⟨inferInstance, inferInstance⟩)

private def homRestriction {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M N : Y.Modules) :
    (internalHom M N).restrict f ≅ internalHom (M.restrict f) (N.restrict f) :=
  letI := LineBundles.homSections Y M N
  letI := LineBundles.homSections X (M.restrict f) (N.restrict f)
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso
    ((restrictPresheaf f).mapIso (asIso (homToSheaf M N)).symm ≪≫
      restrictHomPresheafIso f M N ≪≫ asIso (homToSheaf _ _))

private theorem homRestriction_section {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (U : X.Opens) (v : HomOn M N (f ''ᵁ U)) :
    (homRestriction f M N).hom.app U ((homToSheaf M N).app (op (f ''ᵁ U)) v) =
      (homToSheaf _ _).app (op U) (restrictHomOn f U v) := by
  let R := restrictPresheaf f
  letI := LineBundles.homSections Y M N
  letI := LineBundles.homSections X (M.restrict f) (N.restrict f)
  have e := (R.mapIso (asIso (homToSheaf M N))).hom_inv_id
  have h := congrArg
    (fun k : R.obj (homPresheaf M N) ⟶ R.obj (homPresheaf M N) ↦ k.app (op U) v) e
  change (R.map (inv (homToSheaf M N))).app (op U) ((homToSheaf M N).app (op (f ''ᵁ U)) v) =
    v at h
  change (homToSheaf _ _).app (op U)
    (restrictHomOn f U ((R.map (inv (homToSheaf M N))).app (op U)
      ((homToSheaf M N).app (op (f ''ᵁ U)) v))) = _
  rw [h]

private theorem localHom_surjective {Y : Scheme.{u}} (M N : Y.Modules) (U : Y.Opens) :
    Function.Surjective ((homToSheaf M N).app (op U)) := by
  letI := LineBundles.homSections Y M N
  let e := asIso (homToSheaf M N)
  intro x
  exact ⟨e.inv.app (op U) x, congrArg (fun k => k.app (op U) x) e.inv_hom_id⟩

private theorem homRestriction_naturality (H : InternalMaps.{u})
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M M' N N' : Y.Modules} (a : M' ⟶ M) (b : N ⟶ N') :
    (moduleRestriction f).map (H.map a b) ≫ (homRestriction f M' N').hom =
      (homRestriction f M N).hom ≫ H.map ((moduleRestriction f).map a) ((moduleRestriction f).map b) := by
  ext U x
  change (homRestriction f M' N').hom.app U
      ((H.map a b).app (f ''ᵁ U) x) =
    (H.map ((moduleRestriction f).map a) ((moduleRestriction f).map b)).app U
      ((homRestriction f M N).hom.app U x)
  obtain ⟨v, rfl⟩ := localHom_surjective M N (f ''ᵁ U) x
  obtain ⟨v', hv', hlocal⟩ := H.app a b (f ''ᵁ U) v
  rw [hv', homRestriction_section, homRestriction_section]
  obtain ⟨w, hw, hwlocal⟩ := H.app ((moduleRestriction f).map a) ((moduleRestriction f).map b)
    U (restrictHomOn f U v)
  rw [hw]
  congr 1
  apply homOn_ext
  intro V y
  rw [hwlocal V y]
  exact hlocal ((Over.post (X := U) f.opensFunctor).obj V) y

private theorem projection_ext {H : InternalMaps.{u}} (S : SignedModel H)
    {X : Scheme.{u}} (A B : Complex X) (r : ℤ) {T : X.Modules}
    {a b : T ⟶ (totalObj S A B).X r}
    (h : ∀ t, a ≫ projection S A B r t = b ≫ projection S A B r t) : a = b := by
  apply (cancel_mono (S.degreeIso A B r).hom).mp
  apply Pi.hom_ext
  simpa only [Category.assoc] using h

private def degreeRestriction {H : InternalMaps.{u}} (S : SignedModel H)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (A B : Complex Y) (r : ℤ) :
    (moduleRestriction f).obj ((totalObj S A B).X r) ≅
      (totalObj S ((complexRestriction f).obj A) ((complexRestriction f).obj B)).X r :=
  (moduleRestriction f).mapIso (S.degreeIso A B r) ≪≫
    PreservesProduct.iso (moduleRestriction f) (fun t : Triplet r => internalHom (A.X t.p) (B.X t.q)) ≪≫
    Pi.mapIso (fun t : Triplet r => homRestriction f (A.X t.p) (B.X t.q)) ≪≫
    (S.degreeIso ((complexRestriction f).obj A) ((complexRestriction f).obj B) r).symm

@[reassoc] private theorem degreeRestriction_projection {H : InternalMaps.{u}} (S : SignedModel H)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (A B : Complex Y)
    (r : ℤ) (t : Triplet r) :
    (degreeRestriction S f A B r).hom ≫
        projection S ((complexRestriction f).obj A) ((complexRestriction f).obj B) r t =
      (moduleRestriction f).map (projection S A B r t) ≫ (homRestriction f (A.X t.p) (B.X t.q)).hom := by
  simp [degreeRestriction, PreservesProduct.iso_hom, Functor.map_comp]

@[reassoc] private theorem degreeRestriction_map {H : InternalMaps.{u}} (S : SignedModel H)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (A B : Complex Y)
    (r : ℤ) (t : Triplet r) {M N : Y.Modules} (a : M ⟶ A.X t.p) (b : B.X t.q ⟶ N) :
    (degreeRestriction S f A B r).hom ≫
        projection S ((complexRestriction f).obj A) ((complexRestriction f).obj B) r t ≫
          H.map ((moduleRestriction f).map a) ((moduleRestriction f).map b) =
      (moduleRestriction f).map (projection S A B r t ≫ H.map a b) ≫ (homRestriction f M N).hom := by
  rw [← Category.assoc, degreeRestriction_projection, Category.assoc]
  erw [← homRestriction_naturality H f a b, ← (moduleRestriction f).map_comp_assoc]

/-- The signed Hom comparison along an arbitrary open immersion. -/
def restrictSignedHom {H : InternalMaps.{u}} (S : SignedModel H)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (A B : Complex Y) :
    (complexRestriction f).obj (totalObj S A B) ≅
      totalObj S ((complexRestriction f).obj A) ((complexRestriction f).obj B) := by
  refine Hom.isoOfComponents (degreeRestriction S f A B) ?_
  intro r s hrs
  apply projection_ext S
  rintro ⟨p, q, hpq⟩
  let J := moduleRestriction f
  let A' := (complexRestriction f).obj A
  let B' := (complexRestriction f).obj B
  let t : Triplet s := ⟨p, q, hpq⟩
  change ((degreeRestriction S f A B r).hom ≫ (totalObj S A' B').d r s) ≫ projection S A' B' s t =
    (J.map ((totalObj S A B).d r s) ≫ (degreeRestriction S f A B s).hom) ≫ projection S A' B' s t
  rw [Category.assoc, Category.assoc]
  erw [degreeRestriction_projection S f A B s t, ← J.map_comp_assoc]
  have h : r + 1 = s := hrs
  erw [S.differential A B r s h p q hpq, S.differential A' B' r s h p q hpq]
  simp only [Preadditive.comp_add, Linear.comp_units_smul, J.map_add, J.map_units_smul,
    Preadditive.add_comp, Linear.units_smul_comp]
  have h₁ := degreeRestriction_map S f A B r ⟨p, p+r, rfl⟩ (𝟙 (A.X p)) (B.d (p+r) q)
  have h₂ := degreeRestriction_map S f A B r ⟨p+1, q, by omega⟩ (A.d p (p+1)) (𝟙 (B.X q))
  rw [J.map_id] at h₁ h₂
  exact congrArg₂ (· + ·) h₁ (congrArg (s.negOnePow • ·) h₂)

@[reassoc] theorem restrictSignedHom_projection {H : InternalMaps.{u}} (S : SignedModel H)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (A B : Complex Y)
    (r : ℤ) (t : Triplet r) :
    (restrictSignedHom S f A B).hom.f r ≫
        projection S ((complexRestriction f).obj A) ((complexRestriction f).obj B) r t =
      (moduleRestriction f).map (projection S A B r t) ≫ (homRestriction f (A.X t.p) (B.X t.q)).hom :=
  degreeRestriction_projection S f A B r t

theorem restrictSignedHom_section {H : InternalMaps.{u}} (S : SignedModel H)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (A B : Complex Y) :
    SectionFormula S f A B (restrictSignedHom S f A B).hom := by
  intro r t U x v hv
  refine ⟨restrictHomOn f U v, ?_, fun _ _ => rfl⟩
  rw [restrictSignedHom_projection]
  change (homRestriction f (A.X t.p) (B.X t.q)).hom.app U
    ((projection S A B r t).app (f ''ᵁ U) x) = _
  rw [show (projection S A B r t).app (f ''ᵁ U) x = _ from hv]
  exact homRestriction_section f U v

theorem restrictSignedHom_naturality {H : InternalMaps.{u}} (S : SignedModel H)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {A A' B B' : Complex Y} (a : A' ⟶ A) (b : B ⟶ B') :
    (complexRestriction f).map (totalMap S a b) ≫ (restrictSignedHom S f A' B').hom =
      (restrictSignedHom S f A B).hom ≫
        totalMap S ((complexRestriction f).map a) ((complexRestriction f).map b) := by
  apply HomologicalComplex.hom_ext
  intro r
  apply projection_ext S
  intro t
  simp only [comp_f, Category.assoc, restrictSignedHom_projection]
  change (moduleRestriction f).map ((totalMap S a b).f r) ≫
      (moduleRestriction f).map (projection S A' B' r t) ≫
      (homRestriction f (A'.X t.p) (B'.X t.q)).hom = _
  erw [← (moduleRestriction f).map_comp_assoc, S.map_degree a b r t]
  erw [S.map_degree ((complexRestriction f).map a) ((complexRestriction f).map b) r t]
  exact (degreeRestriction_map S f A B r t (a.f t.p) (b.f t.q)).symm

private theorem localHom_transport {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g]
    {M N : Z.Modules} (U : X.Opens) (v : HomOn M N ((f ≫ g) ''ᵁ U))
    (V : Over U) (y : Γ((M.restrict g).restrict f, V.left)) :
    let c := Scheme.Modules.restrictFunctorComp f g
    let j : g ''ᵁ f ''ᵁ U ⟶ (f ≫ g) ''ᵁ U := eqToHom (Scheme.Hom.comp_image f g U).symm
    (c.hom.app N).app V.left
        ((restrictHomOn (f ≫ g) U v).val.apply V ((c.inv.app M).app V.left y)) =
      (restrictHomOn f U (restrictHomOn g (f ''ᵁ U) (v.restrict j))).val.apply V y := by
  dsimp only
  let W := (Over.post (X := U) (f ≫ g).opensFunctor).obj V
  let W' := (Over.map (eqToHom (Scheme.Hom.comp_image f g U).symm)).obj
    ((Over.post (X := f ''ᵁ U) g.opensFunctor).obj ((Over.post (X := U) f.opensFunctor).obj V))
  let e := Scheme.Hom.comp_image f g V.left
  let k : W' ⟶ W := Over.homMk (eqToHom e.symm)
  rw [Scheme.Modules.restrictFunctorComp_hom_app_app, Scheme.Modules.restrictFunctorComp_inv_app_app]
  change N.presheaf.map (eqToHom e.symm).op
      (v.val.apply W (M.presheaf.map (eqToHom e).op y)) = v.val.apply W' y
  have h := congrArg
    (fun a : Γ(M, W.left) ⟶ Γ(N, W'.left) ↦ a (M.presheaf.map (eqToHom e).op y))
    (v.val.naturality k.op)
  change v.val.apply W' (M.presheaf.map (eqToHom e.symm).op (M.presheaf.map (eqToHom e).op y)) =
      N.presheaf.map (eqToHom e.symm).op (v.val.apply W (M.presheaf.map (eqToHom e).op y)) at h
  have hy : M.presheaf.map (eqToHom e.symm).op (M.presheaf.map (eqToHom e).op y) = y := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans]
    simp
  rw [hy] at h
  exact h.symm

@[reassoc] private theorem homRestriction_composition (H : InternalMaps.{u})
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    (M N : Z.Modules) :
    let c := Scheme.Modules.restrictFunctorComp f g
    (homRestriction (f ≫ g) M N).hom ≫ H.map (c.inv.app M) (c.hom.app N) =
      c.hom.app (internalHom M N) ≫
        (moduleRestriction f).map (homRestriction g M N).hom ≫
        (homRestriction f (M.restrict g) (N.restrict g)).hom := by
  dsimp only
  let c := Scheme.Modules.restrictFunctorComp f g
  ext U x
  change (H.map (c.inv.app M) (c.hom.app N)).app U
      ((homRestriction (f ≫ g) M N).hom.app U x) =
    (homRestriction f (M.restrict g) (N.restrict g)).hom.app U
      ((homRestriction g M N).hom.app (f ''ᵁ U) ((c.hom.app (internalHom M N)).app U x))
  obtain ⟨v, rfl⟩ := localHom_surjective M N ((f ≫ g) ''ᵁ U) x
  rw [homRestriction_section]
  obtain ⟨w, hw, hlocal⟩ := H.app (c.inv.app M) (c.hom.app N) U (restrictHomOn (f ≫ g) U v)
  rw [hw]
  let j : g ''ᵁ f ''ᵁ U ⟶ (f ≫ g) ''ᵁ U := eqToHom (Scheme.Hom.comp_image f g U).symm
  have hj : (c.hom.app (internalHom M N)).app U
      ((homToSheaf M N).app (op ((f ≫ g) ''ᵁ U)) v) =
        (homToSheaf M N).app (op (g ''ᵁ f ''ᵁ U)) (v.restrict j) := by
    change (internalHom M N).presheaf.map j.op
      ((homToSheaf M N).app (op ((f ≫ g) ''ᵁ U)) v) = _
    exact congrArg (fun a ↦ a v) ((homToSheaf M N).naturality j.op).symm
  rw [hj, homRestriction_section, homRestriction_section]
  congr 1
  apply homOn_ext
  intro V y
  rw [hlocal V y]
  exact localHom_transport f g U v V y

theorem restrictSignedHom_composition {H : InternalMaps.{u}} (S : SignedModel H)
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    (A B : Complex Z) :
    (restrictSignedHom S (f ≫ g) A B).hom ≫
      totalMap S ((compositionIso f g).inv.app A) ((compositionIso f g).hom.app B) =
      (compositionIso f g).hom.app (totalObj S A B) ≫
        (complexRestriction f).map (restrictSignedHom S g A B).hom ≫
        (restrictSignedHom S f ((complexRestriction g).obj A) ((complexRestriction g).obj B)).hom := by
  apply HomologicalComplex.hom_ext
  intro r
  apply projection_ext S
  intro t
  let c := Scheme.Modules.restrictFunctorComp f g
  let Ag := (complexRestriction g).obj A
  let Bg := (complexRestriction g).obj B
  simp only [comp_f, Category.assoc]
  erw [S.map_degree ((compositionIso f g).inv.app A) ((compositionIso f g).hom.app B) r t]
  erw [restrictSignedHom_projection_assoc S (f ≫ g) A B r t,
    restrictSignedHom_projection S f Ag Bg r t]
  change _ = c.hom.app ((totalObj S A B).X r) ≫
    (moduleRestriction f).map ((restrictSignedHom S g A B).hom.f r) ≫
    (moduleRestriction f).map (projection S Ag Bg r t) ≫
    (homRestriction f (Ag.X t.p) (Bg.X t.q)).hom
  erw [← (moduleRestriction f).map_comp_assoc, restrictSignedHom_projection S g A B r t,
    (moduleRestriction f).map_comp, Category.assoc]
  change (moduleRestriction (f ≫ g)).map (projection S A B r t) ≫
      (homRestriction (f ≫ g) (A.X t.p) (B.X t.q)).hom ≫
        H.map (c.inv.app (A.X t.p)) (c.hom.app (B.X t.q)) =
    c.hom.app ((totalObj S A B).X r) ≫
      (moduleRestriction f).map ((moduleRestriction g).map (projection S A B r t)) ≫
      (moduleRestriction f).map (homRestriction g (A.X t.p) (B.X t.q)).hom ≫
      (homRestriction f (Ag.X t.p) (Bg.X t.q)).hom
  let π := projection S A B r t
  let k := (moduleRestriction f).map (homRestriction g (A.X t.p) (B.X t.q)).hom ≫
    (homRestriction f (Ag.X t.p) (Bg.X t.q)).hom
  calc
    _ = (moduleRestriction (f ≫ g)).map π ≫ c.hom.app _ ≫ k :=
      congrArg (fun m => (moduleRestriction (f ≫ g)).map π ≫ m)
        (homRestriction_composition H f g (A.X t.p) (B.X t.q))
    _ = _ := c.hom.naturality_assoc π k


theorem comparison : comparisonType.{u} := by
  intro H S
  exact ⟨{
    iso := restrictSignedHom S
    sectionFormula := restrictSignedHom_section S
    naturality := restrictSignedHom_naturality S
    composition := restrictSignedHom_composition S }⟩

theorem sectionFormula_unique {H : InternalMaps.{u}} (S : SignedModel H)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (A B : Complex Y)
    {a b : (complexRestriction f).obj (totalObj S A B) ⟶
      totalObj S ((complexRestriction f).obj A) ((complexRestriction f).obj B)}
    (ha : SectionFormula S f A B a) (hb : SectionFormula S f A B b) : a = b := by
  apply HomologicalComplex.hom_ext
  intro r
  apply projection_ext S
  intro t
  ext U x
  obtain ⟨v, hv⟩ := localHom_surjective (A.X t.p) (B.X t.q) (f ''ᵁ U)
      ((projection S A B r t).app (f ''ᵁ U) (((totalObj S A B).X r).restrictAppIso f U |>.hom x))
  obtain ⟨v₁, hv₁, ha'⟩ := ha r t U x v hv.symm
  obtain ⟨v₂, hv₂, hb'⟩ := hb r t U x v hv.symm
  rw [hv₁, hv₂]
  congr 1
  apply homOn_ext
  intro V y
  rw [ha', hb']

theorem affineUniqueness : affineUniquenessType.{u} := by
  intro H S C X U A B e he
  apply Iso.ext
  exact sectionFormula_unique S U.2.fromSpec A B he (C.sectionFormula U.2.fromSpec A B)

open private restrictTotal restrictTotalDegree_projection
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel

/-- On the affine chart the comparison is the one used in the normalized
augmented Koszul model. -/
theorem restrictSignedHom_affine {H : InternalMaps.{u}} (S : SignedModel H)
    {X : Scheme.{u}} (U : X.affineOpens) (A B : Complex X) :
    restrictSignedHom S U.2.fromSpec A B = restrictTotal S U A B := by
  apply Iso.ext
  apply HomologicalComplex.hom_ext
  intro r
  apply projection_ext S
  intro t
  rw [restrictSignedHom_projection]
  exact (restrictTotalDegree_projection S U A B r t).symm

theorem cohomologyRoof : cohomologyRoofType.{u} := by
  intro X Y f _ _ A B T a b _ _ r
  let J := moduleRestriction f
  let R := complexRestriction f
  letI := HomologicalComplex.quasiIso_map_of_preservesHomology a J
  letI := HomologicalComplex.quasiIso_map_of_preservesHomology b J
  have natural {P Q : Complex Y} (k : P ⟶ Q) :
      homologyMap (R.map k) r ≫ (cohomologyIso f Q r).hom =
        (cohomologyIso f P r).hom ≫ J.map (homologyMap k r) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor Y.Modules (.up ℤ) r).map k) J
  change homologyMap (R.map a) r ≫ inv (homologyMap (R.map b) r) ≫ (cohomologyIso f B r).hom =
    (cohomologyIso f A r).hom ≫ J.map (homologyMap a r ≫ inv (homologyMap b r))
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, ← natural a]
  simp only [Category.assoc]
  congr 1
  apply (cancel_epi (homologyMap (R.map b) r)).mp
  rw [IsIso.hom_inv_id_assoc, ← Category.assoc, natural b, Category.assoc, ← Functor.map_comp,
    IsIso.hom_inv_id, J.map_id, Category.comp_id]

section AffineKoszul

open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
  (Presentation Augmentation ResolutionComparison chart closedUnit singleZero koszul signedDual)

variable {X Z V : Scheme.{u}} {i : Z ⟶ X} {U : X.affineOpens}
  {H : InternalMaps.{u}} {S : SignedModel H}
  {B : Presentation i U} {a : Augmentation B}
  {N : X.Modules} {I : InjectiveComplex X} {ρ : singleZero N ⟶ I.obj}

/-- The first arrow of the normalized affine roof, with the ambient signed
Hom as its source. -/
def affineKoszulFirst (_b : ResolutionComparison B a S ρ) :=
  (restrictSignedHom S U.2.fromSpec (singleZero (closedUnit i)) I.obj).hom ≫
    totalMap S a.map (𝟙 ((complexRestriction U.2.fromSpec).obj I.obj))

/-- Cohomology of the normalized affine roof commutes with restriction to
a refinement. The second arrow uses the chart's actual coefficient map. -/
theorem affineKoszulCohomology_restrict (b : ResolutionComparison B a S ρ)
    (f : V ⟶ chart U) [IsOpenImmersion f] (r : ℤ) :
    letI := exactRestriction f
    let first := affineKoszulFirst b
    let second := totalMap S (𝟙 (koszul B)) b.coefficients
    letI := b.precompose
    letI := b.postcompose
    letI : QuasiIso first := by dsimp [first, affineKoszulFirst]; infer_instance
    letI := HomologicalComplex.quasiIso_map_of_preservesHomology first (moduleRestriction f)
    letI := HomologicalComplex.quasiIso_map_of_preservesHomology second (moduleRestriction f)
    (roofIso ((complexRestriction f).map first) ((complexRestriction f).map second) r).hom ≫
        (cohomologyIso f (signedDual S B N) r).hom =
      (cohomologyIso f ((complexRestriction U.2.fromSpec).obj
        (totalObj S (singleZero (closedUnit i)) I.obj)) r).hom ≫
        (moduleRestriction f).map (roofIso first second r).hom := by
  dsimp only
  letI := exactRestriction f
  letI := b.precompose
  letI := b.postcompose
  letI : QuasiIso (affineKoszulFirst b) := by unfold affineKoszulFirst; infer_instance
  exact cohomologyRoof f (affineKoszulFirst b) (totalMap S (𝟙 (koszul B)) b.coefficients) r

end AffineKoszul

end SchemeFoundations.SignedHomOpenRestrictionComposition
