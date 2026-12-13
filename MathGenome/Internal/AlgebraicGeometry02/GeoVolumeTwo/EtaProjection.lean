import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaProjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPullTensorExchange
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPullDerivedExchange
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTensorInducedSquare
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA05
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaForget

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory DerivedCategory.Plus
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Cup
open GeoVolumeTwo.Etale.Coefficients GeoVolumeTwo.Etale.Projection
universe u
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.EtaProjection

variable (R : Type u) [Field R] [Finite R] {X : Scheme.{u}}

lemma torsion (F : ModSheaf X R) : torsionAb ((drop R X).obj F) := by
  intro Ω _ _ y x
  let e := ((Scheme.pointSmallEtale y).sheafFiberCompIso (underlying R)).app F
  refine ⟨ringChar R, Nat.pos_of_ne_zero (CharP.char_ne_zero_of_finite R _),
    (ConcreteCategory.bijective_of_isIso e.hom).injective ?_⟩
  erw [map_nsmul, map_zero]
  let M := (stalkMod y R).obj F
  change ringChar R • (e.hom x : M) = 0
  suffices ∀ z : M, ringChar R • z = 0 from this (e.hom x)
  intro z
  rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]

lemma reflectDrop {F G : ModSheaf X R} (f : F ⟶ G)
    (h : IsIso ((drop R X).map f)) : IsIso f := by
  apply (EtaStalk.isoMod X R f).mpr
  intro Ω _ _ y
  have hi : IsIso ((underlying R).map ((stalkMod y R).map f)) := by
    exact (NatIso.isIso_map_iff ((Scheme.pointSmallEtale y).sheafFiberCompIso (underlying R)) f).mp
      (show IsIso ((stalkAb y).map ((drop R X).map f)) by infer_instance)
  exact isIso_of_reflects_iso _ (underlying R)

def ExactH : Prop :=
  ∀ (Y : Scheme.{u}) (n : ℤ), Nonempty
    (forgetD R Y ⋙ homologyFunctor (AbSheaf Y) n ≅ homologyFunctor (ModSheaf Y R) n ⋙ drop R Y)

lemma reflectD (h : ExactH R) {F G : DerivedCategory.Plus (ModSheaf X R)} (f : F ⟶ G)
    (hf : IsIso ((forgetD R X).map f)) : IsIso f := by
  apply (DerivedCategory.Plus.isIso_iff f).mpr
  intro n
  obtain ⟨e⟩ := h X n
  exact reflectDrop R _ ((NatIso.isIso_map_iff e f).mp
    (show IsIso ((homologyFunctor (AbSheaf X) n).map ((forgetD R X).map f)) by infer_instance))

lemma transfer (bc : Specs.GeoVolumeTwo.ETA05.properBaseChange.{u})
    (sq : Specs.GeoVolumeTwo.EtaForget.squares.{u})
    (ex : Specs.GeoVolumeTwo.EtaForget.exactForget.{u})
    (hh : ∀ (R : Type u) [Field R] [Finite R], ExactH R) :
    Specs.GeoVolumeTwo.EtaProjection.moduleComparison.{u} := by
  intro R _ _ _ c m X S Z Y a _ p q b h F
  obtain ⟨t⟩ := (EtaDerived.systems.2.2.2 c).1
  obtain ⟨e,_,l,_,w⟩ := sq R c m t
  let i := Low.onSingle (drop R X) ((ex R).2 X) F
  have ha : IsIso ((t.bc h.w).app ((forgetD R X).obj (Low.one F))) :=
    (NatTrans.isIso_app_iff_of_iso _ i).mpr (bc c t a h _ (torsion R F))
  apply reflectD R (hh R)
  have hc := IsIso.of_isIso_fac_left (w h.w (Low.one F))
  exact IsIso.of_isIso_comp_right _ ((e q).hom.app ((m.pull p).obj (Low.one F)))

section
open Category
variable {C : Type*} [Category* C] {I : Type} {A B V W : C}
lemma copiesIso {i : I → (A ⟶ V)} {j : I → (B ⟶ W)}
    (hi : Copies i) (hj : Copies j) (e : A ⟶ B) [IsIso e] (f : V ⟶ W)
    (h : ∀ x, i x ≫ f = e ≫ j x) : IsIso f := by
  obtain ⟨a⟩ := hi
  obtain ⟨b⟩ := hj
  let g := b.desc (Cofan.mk V (fun x => inv e ≫ i x))
  have gfac (x : I) : j x ≫ g = inv e ≫ i x := b.fac _ ⟨x⟩
  refine ⟨g, a.hom_ext ?_, b.hom_ext ?_⟩
  · rintro ⟨x⟩
    change i x ≫ f ≫ g = i x ≫ 𝟙 _
    rw [← assoc, h, assoc, gfac, IsIso.hom_inv_id_assoc, comp_id]
  · rintro ⟨x⟩
    change j x ≫ g ≫ f = j x ≫ 𝟙 _
    rw [← assoc, gfac, assoc, h, IsIso.inv_hom_id_assoc, comp_id]
end

lemma fibreIso {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    {Z Y : Scheme.{u}} (q : Z ⟶ Y)
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
    (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf Z R))
    (e : (s.pull q).prod (s.pull q) ⋙ U.derived ≅ T.derived ⋙ s.pull q)
    (K : DerivedCategory.Plus (ModSheaf Z R)) (G : ModSheaf Y R)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {B : Scheme.{u}}
    {y : Spec (.of Ω) ⟶ Y} {r : B ⟶ Z} {f : B ⟶ Spec (.of Ω)}
    (h : IsPullback r f q y) (d : Fibre R s q T U e K G h) :
    IsIso ((s.pull y).map (Projection.map (s.derivedAdj q) e K (Low.one G))) := by
  obtain ⟨fd,_,_,hb,ht,_,_,_,_,D,E,i,j,_,_,copies,fac⟩ := d
  let W := (stalkMod y R).obj G
  let b := Module.finBasis R W
  obtain ⟨hi,_,hj⟩ := copies _ b
  have := copiesIso hi hj ((s.bc h.w).app K)
    ((s.pull y).map (Projection.map (s.derivedAdj q) e K (Low.one G)) ≫
      (s.bc h.w).app (U.derived.obj (K,(s.pull q).obj (Low.one G)))) (fun x => fac (b x))
  exact IsIso.of_isIso_comp_right _ ((s.bc h.w).app (U.derived.obj (K,(s.pull q).obj (Low.one G))))

lemma detectOrdinary {Y : Scheme.{u}} {M N : ModSheaf Y R} (a : M ⟶ N)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y),
      IsIso ((inverseImage (ModuleCat.{u} R) y).map a)) : IsIso a := by
  let Ω := fun y : Y => AlgebraicClosure (Y.residueField y)
  let pt : ∀ y : Y, Point Y (Ω y) := fun y =>
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) (Ω y))) ≫ Y.fromSpecResidueField y
  have cover : (⋃ y, Set.range (pt y)) = Set.univ := by
    ext y
    exact iff_of_true (Set.mem_iUnion.mpr ⟨y, default, by
      unfold pt; rw [Scheme.Hom.comp_apply]; exact Y.fromSpecResidueField_apply y _⟩) (Set.mem_univ y)
  apply (EtaStalk.isoModFamily Y R Ω pt cover a).mpr
  intro y
  let z : Point (Spec (.of (Ω y))) (Ω y) := 𝟙 _
  have hi := h (Ω y) (pt y)
  have he := (NatIso.isIso_map_iff (EtaImages.inverseFiber (ModuleCat.{u} R) (pt y) z) a).mp
    (show IsIso ((stalkMod z R).map ((inverseImage (ModuleCat.{u} R) (pt y)).map a)) by infer_instance)
  change IsIso ((stalkMod (𝟙 _ ≫ pt y) R).map a) at he
  rw [Category.id_comp] at he
  exact he

lemma detect {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    {Y : Scheme.{u}} {M N : DerivedCategory.Plus (ModSheaf Y R)} (a : M ⟶ N)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y),
      IsIso ((s.pull y).map a)) : IsIso a := by
  refine (DerivedCategory.Plus.isIso_iff a).mpr fun n => detectOrdinary R _ ?_
  intro Ω _ _ y
  have := h Ω y
  let := s.add y
  have := s.exactLeft y
  have := ((EtaImages.modules R).1.2.1 y).2.1
  exact (NatIso.isIso_map_iff (EtaSlice.exactHomology (inverseImage (ModuleCat.{u} R) y) n) a).mp
    (show IsIso ((homologyFunctor _ n).map ((s.pull y).map a)) by infer_instance)

lemma projectionOfFibre {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    {Z Y : Scheme.{u}} (q : Z ⟶ Y)
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
    (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf Z R))
    (e : (s.pull q).prod (s.pull q) ⋙ U.derived ≅ T.derived ⋙ s.pull q)
    (K : DerivedCategory.Plus (ModSheaf Z R)) (G : ModSheaf Y R)
    (d : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] {B : Scheme.{u}}
      {y : Spec (.of Ω) ⟶ Y} {r : B ⟶ Z} {f : B ⟶ Spec (.of Ω)}
      (h : IsPullback r f q y), Fibre R s q T U e K G h) :
    IsIso (Projection.map (s.derivedAdj q) e K (Low.one G)) := by
  apply detect R s
  intro Ω _ _ y
  exact fibreIso R s q T U e K G (IsPullback.of_hasPullback q y)
    (d Ω (IsPullback.of_hasPullback q y))


section
open Category
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {L : A ⥤ B} {U : B ⥤ A} (a : L ⊣ U)
    {M : C ⥤ D} {P : D ⥤ C} (b : M ⊣ P)
    {Y : A ⥤ C} {R' : B ⥤ D} (bc : U ⋙ Y ⟶ R' ⋙ P)
    {S : A × A ⥤ A} {T : B × B ⥤ B} (e : L.prod L ⋙ T ≅ S ⋙ L)

def exchange : Y ⋙ M ⟶ L ⋙ R' := (mateEquiv a b).symm bc

/-- Transpose the base-changed projection. The remaining compatibility
only involves the pullback square, tensor comparison and inclusions. -/
lemma inclusionComparison (K : B) (G : A)
    (i : Y.obj (U.obj K) ⟶ Y.obj (S.obj (U.obj K,G)))
    (j : ∀ N : B, R'.obj N ⟶ R'.obj (T.obj (N,L.obj G)))
    (nat : ∀ {N N' : B} (f : N ⟶ N'), j N ≫ R'.map
        (T.map (X := (N,L.obj G)) (Y := (N',L.obj G)) (f,𝟙 _)) = R'.map f ≫ j N')
    (compat : M.map i ≫ (exchange a b bc).app (S.obj (U.obj K,G)) ≫
        R'.map (e.inv.app (U.obj K,G)) =
      (exchange a b bc).app (U.obj K) ≫ j (L.obj (U.obj K))) :
    i ≫ Y.map (Projection.map a e K G) ≫ bc.app (T.obj (K,L.obj G)) =
      bc.app K ≫ P.map (j K) := by
  have adj (N : B) : (b.homEquiv (Y.obj (U.obj N)) (R'.obj N)).symm (bc.app N) =
      (exchange a b bc).app (U.obj N) ≫ R'.map (a.counit.app N) :=
    mateEquiv_counit_symm a b bc N
  apply (b.homEquiv _ _).symm.injective
  rw [b.homEquiv_naturality_left_symm, b.homEquiv_naturality_left_symm,
    b.homEquiv_naturality_right_symm, adj, adj]
  have h := (exchange a b bc).naturality (Projection.map a e K G)
  simp only [Functor.comp_map] at h
  rw [← assoc (M.map (Y.map _)), h, assoc, ← R'.map_comp]
  erw [← a.homEquiv_counit]
  unfold Projection.map
  erw [Equiv.symm_apply_apply, R'.map_comp, reassoc_of% compat, nat]
  exact (Category.assoc ((exchange a b bc).app (U.obj K)) (R'.map (a.counit.app K)) (j K)).symm
end

section
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω)

def constantFibre (A : ModuleCat.{u} R) :
    (stalkMod s R).obj ((constantMod X R).obj A) ≅ A :=
  (EtaStalk.fiberMod.{u,u} X R Ω s).1.some.app ((Functor.const X.Etaleᵒᵖ).obj A) ≪≫
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      (isColimitConstCocone (Scheme.pointSmallEtale s).fiber.Elementsᵒᵖ A)

lemma finiteLocal {F : ModSheaf X R} (hf : finiteLocallyConstantMod F) :
    Finite ((stalkMod s R).obj F) := by
  obtain ⟨V,v,hv,A,ha,⟨e⟩⟩ := hf (s default)
  obtain ⟨l,hl,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V.hom s v hv
  let d := EtaImages.inverseFiber (ModuleCat.{u} R) V.hom l
  let c := EtaImages.sliceIso (ModuleCat.{u} R) EtaImages.continuity.2 V.hom
  let t := (c.app F) ≪≫ EtaPresLocalSystems.forward (U := V)
    (F := F) (G := (constantMod X R).obj A) e ≪≫ (c.app ((constantMod X R).obj A)).symm
  let i := (d.app F).symm ≪≫ (stalkMod l R).mapIso t ≪≫ d.app _ ≪≫ constantFibre R (l ≫ V.hom) A
  rw [← hl]
  exact Finite.of_injective i.hom (ConcreteCategory.bijective_of_isIso i.hom).injective

lemma finiteStalk {F : ModSheaf X R} (hf : constructibleMod F) :
    FiniteDimensional R ((stalkMod s R).obj F) := by
  obtain ⟨n,T,i,hi,_,cov,h⟩ := hf
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (cov.ge (Set.mem_univ (s default)))
  have := hi j
  obtain ⟨l,hl⟩ := EtaCurveStrata.immersionLift s (i j) hj
  rw [← hl]
  let e := (EtaImages.inverseFiber (ModuleCat.{u} R) (i j) l).app F
  have : Finite ((EtaImages.inverseImage (ModuleCat.{u} R) (i j) ⋙ (Scheme.pointSmallEtale l).sheafFiber).obj F) :=
    finiteLocal R l (h j)
  have : Finite ((stalkMod (l ≫ i j) R).obj F) :=
    Finite.of_injective e.inv (ConcreteCategory.bijective_of_isIso e.inv).injective
  exact Module.Finite.of_finite
end

section
variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
local notation "S" => Spec (CommRingCat.of Ω)
local notation "z" => (𝟙 S : Point S Ω)
open Opposite
def pointAdj : constantMod S R ⊣ sections (ModuleCat.{u} R) S :=
  constantSheafAdj (S).smallEtaleTopology (ModuleCat.{u} R)
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{u}) S)

def pointEval (markPoint : (Scheme.pointSmallEtale z).fiber.obj (Slice.identityObject S))
    (initialPoint : IsInitial ((Scheme.pointSmallEtale z).fiber.elementsMk (Slice.identityObject S) markPoint)) : sections (ModuleCat.{u} R) S ≅ stalkMod z R := by
  let P := Scheme.pointSmallEtale z
  let u₀ : P.fiber.obj (Slice.identityObject S) := markPoint
  let t := IsInitial.op _ (initialPoint)
  let g : sections (ModuleCat.{u} R) S ⟶ stalkMod z R :=
    { app := fun F => P.toPresheafFiber (Slice.identityObject S) u₀ F.obj
      naturality := fun _ _ f => (P.toPresheafFiber_naturality f.hom (Slice.identityObject S) u₀).symm }
  have : IsIso g := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro F
    exact isIso_ι_of_isTerminal t _
  exact asIso g

lemma pointEquivalence (markPoint : (Scheme.pointSmallEtale z).fiber.obj (Slice.identityObject S))
    (initialPoint : IsInitial ((Scheme.pointSmallEtale z).fiber.elementsMk (Slice.identityObject S) markPoint)) : (sections (ModuleCat.{u} R) S).IsEquivalence := by
  let a := pointAdj (Ω := Ω) R
  have hu (M : (ModuleCat.{u} R)) : IsIso (a.unit.app M) := by
    let F := (Functor.const (S).Etaleᵒᵖ).obj M
    let η := toSheafify (S).smallEtaleTopology F
    let P := Scheme.pointSmallEtale z
    let u₀ : P.fiber.obj (Slice.identityObject S) := markPoint
    let t := IsInitial.op _ (initialPoint)
    have ht (N : (S).Etaleᵒᵖ ⥤ (ModuleCat.{u} R)) : IsIso (P.toPresheafFiber (Slice.identityObject S) u₀ N) :=
      isIso_ι_of_isTerminal t _
    have : IsIso (P.presheafFiber.map η) :=
      P.W_isInvertedBy_presheafFiber _ ((S).smallEtaleTopology.W_toSheafify F)
    change IsIso (𝟙 M ≫ η.app (op (Slice.identityObject S)))
    rw [Category.id_comp]
    exact IsIso.of_isIso_fac_right (P.toPresheafFiber_naturality η _ u₀).symm
  have hc (F : ModSheaf S R) : IsIso (a.counit.app F) := by
    have hi : IsIso ((sections (ModuleCat.{u} R) S).map (a.counit.app F)) :=
      IsIso.of_isIso_fac_left (a.right_triangle_components F)
    have cover : (⋃ _ : Unit, Set.range z) = Set.univ := by
      rw [Set.iUnion_const, Set.range_eq_univ.mpr (show Function.Surjective z from
        (𝟙 S : S ⟶ S).surjective)]
    apply (EtaStalk.isoModFamily S R (fun _ : Unit => Ω) (fun _ => z) cover _).mpr
    intro _
    exact (NatIso.isIso_map_iff (pointEval (Ω := Ω) R markPoint initialPoint) _).mp hi
  exact a.toEquivalence.isEquivalence_inverse

def atPoint (markPoint : (Scheme.pointSmallEtale z).fiber.obj (Slice.identityObject S))
    (initialPoint : IsInitial ((Scheme.pointSmallEtale z).fiber.elementsMk (Slice.identityObject S) markPoint))
    {Y : Scheme.{u}} (y : S ⟶ Y) (G : ModSheaf Y R) :
    (inverseImage (ModuleCat.{u} R) y).obj G ≅ (constantMod S R).obj ((stalkMod y R).obj G) := by
  have := pointEquivalence R markPoint initialPoint
  let a := pointAdj (Ω := Ω) R
  let H := (inverseImage (ModuleCat.{u} R) y).obj G
  let d := (pointEval R markPoint initialPoint).app H ≪≫
    (EtaImages.inverseFiber (ModuleCat.{u} R) y z).app G
  have e : (sections (ModuleCat.{u} R) S).obj H ≅ (stalkMod y R).obj G := by
    change (sections (ModuleCat.{u} R) S).obj H ≅ (stalkMod (𝟙 _ ≫ y) R).obj G at d
    rw [Category.id_comp] at d
    exact d
  exact (asIso (a.counit.app H)).symm ≪≫ (constantMod S R).mapIso e

lemma pointPulls {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    {Y Z B : Scheme.{u}} {q : Z ⟶ Y} {r : B ⟶ Z} {f : B ⟶ S} {y : S ⟶ Y}
    (w : r ≫ q = f ≫ y) (G : ModSheaf Y R) :
    let W := (stalkMod y R).obj G
    Nonempty ((s.pull y).obj (Low.one G) ≅ Low.one ((constantMod S R).obj W)) ∧
    Nonempty ((s.pull r).obj ((s.pull q).obj (Low.one G)) ≅ Low.one ((constantMod B R).obj W)) := by
  intro W
  let t := atPoint R (EtaCurveLocalSystem.markPoint z) (EtaCurveLocalSystem.initialPoint z) y G
  let e := Low.pullOne s y G ≪≫ (singleFunctor _ 0).mapIso t
  refine ⟨⟨e⟩,⟨?_⟩⟩
  exact ((s.pullComp r q _ rfl).app (Low.one G)).symm ≪≫
    (s.pullComp f y _ w).app (Low.one G) ≪≫ (s.pull f).mapIso e ≪≫
    Low.pullOne s f _ ≪≫ (singleFunctor _ 0).mapIso ((EtaEmbed.pullConstant f R).app W)
end


section
open HomologicalComplex Category
variable {C : Type (u+1)} [Category.{u+1} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] (M N : C)
local notation "J" => (HomologicalComplex.single C (ComplexShape.up ℤ) 0)
set_option quotPrecheck false
local notation "K" => ((J).obj M)
local notation "L" => ((J).obj N)

lemma zeroOff (n : ℤ) (hn : n ≠ 0) : IsZero ((HomologicalComplex.tensorObj K L).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply mapBifunctor.hom_ext
  intro i j hij
  change i + j = n at hij
  by_cases hi : i = 0
  · exact ((tensorLeft ((K).X i)).map_isZero
      (isZero_single_obj_X (.up ℤ) 0 N j (by omega))).eq_of_src _ _
  exact ((tensorRight ((L).X j)).map_isZero
    (isZero_single_obj_X (.up ℤ) 0 M i hi)).eq_of_src _ _

def zeroTerm : (K).X 0 ⊗ (L).X 0 ≅ (HomologicalComplex.tensorObj K L).X 0 := by
  let p : (HomologicalComplex.tensorObj K L).X 0 ⟶ (K).X 0 ⊗ (L).X 0 :=
    mapBifunctorDesc fun i j _ => if hi : i = 0 then
      if hj : j = 0 then ((K).XIsoOfEq hi).hom ⊗ₘ ((L).XIsoOfEq hj).hom else 0 else 0
  refine ⟨ιTensorObj K L 0 0 0 rfl,p,?_,?_⟩
  · unfold p
    rw [ι_mapBifunctorDesc]
    simp
  · apply mapBifunctor.hom_ext
    intro i j hij
    change i+j = 0 at hij
    by_cases hi : i = 0
    · subst i
      have : j = 0 := by omega
      subst j
      unfold p
      rw [ι_mapBifunctorDesc_assoc]
      simp
    exact ((tensorRight ((L).X j)).map_isZero
      (isZero_single_obj_X (.up ℤ) 0 M i hi)).eq_of_src _ _

def singleTensor : HomologicalComplex.tensorObj K L ≅ (J).obj (M ⊗ N) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => by
    by_cases h : n = 0
    · subst n
      exact (zeroTerm M N).symm ≪≫
        ((singleObjXSelf (.up ℤ) 0 M) ⊗ᵢ (singleObjXSelf (.up ℤ) 0 N)) ≪≫
        (singleObjXSelf (.up ℤ) 0 (M ⊗ N)).symm
    exact (zeroOff M N n h).iso (isZero_single_obj_X (.up ℤ) 0 _ n h)) (by
      intro n m h
      change n + 1 = m at h
      by_cases hn : n = 0
      · exact (isZero_single_obj_X (.up ℤ) 0 (M ⊗ N) m (by omega)).eq_of_tgt _ _
      exact (zeroOff M N n hn).eq_of_src _ _)

def tensorOne (T : Descent C) :
    T.derived.obj (Low.one M,Low.one N) ≅ Low.one (M ⊗ N) :=
  T.comparison.app (Low.stalkComplex M,Low.stalkComplex N) ≪≫
    Q.mapIso (show T.bounded.obj (Low.stalkComplex M,Low.stalkComplex N) ≅
      Low.stalkComplex (M ⊗ N) from ObjectProperty.isoMk _
      (T.total.app (Low.stalkComplex M,Low.stalkComplex N) ≪≫ singleTensor M N))
end

lemma fibreBaseChange (bc : Specs.GeoVolumeTwo.EtaProjection.moduleComparison.{u})
    {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    {Z Y X B D : Scheme.{u}} (q : Z ⟶ Y) [IsProper q] (p : Z ⟶ X)
    [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
    (U : Descent (ModSheaf Z R)) (F : ModSheaf X R) (G : ModSheaf Y R)
    {y : D ⟶ Y} {r : B ⟶ Z} {f : B ⟶ D} (h : IsPullback r f q y) :
    let K := (s.pull p).obj (Low.one F)
    IsIso ((s.bc h.w).app K) ∧
    IsIso ((s.bc h.w).app (U.derived.obj (K,(s.pull q).obj (Low.one G)))) := by
  intro K
  let i := Low.pullOne s p F
  let j := Low.pullOne s q G
  let e := U.derived.mapIso
    (X := (K,(s.pull q).obj (Low.one G)))
    (Y := (Low.one ((inverseImage (ModuleCat.{u} R) p).obj F),
      Low.one ((inverseImage (ModuleCat.{u} R) q).obj G))) (Iso.prod i j) ≪≫ tensorOne _ _ U
  exact ⟨(NatTrans.isIso_app_iff_of_iso _ i).mpr (bc R c s h _),
    (NatTrans.isIso_app_iff_of_iso _ e).mpr (bc R c s h _)⟩

section
open Category
variable {V X Y Z : Type*} [Category* V] [Category* X] [Category* Y] [Category* Z]
    {A : V ⥤ X} {Γ : X ⥤ V} {B : V ⥤ Y} {Δ : Y ⥤ V} {D : V ⥤ Z} {Θ : Z ⥤ V}
    {P : X ⥤ Z} {U : Z ⥤ X} {Q' : Y ⥤ Z} {W : Z ⥤ Y}
    (a : A ⊣ Γ) (b : B ⊣ Δ) (d : D ⊣ Θ) (p : P ⊣ U) (q : Q' ⊣ W)
    (i : Θ ≅ U ⋙ Γ) (j : Θ ≅ W ⋙ Δ)

lemma conjugateAdj {C E : Type*} [Category* C] [Category* E]
    {L L' : C ⥤ E} {G G' : E ⥤ C} (l : L ⊣ G) (r : L' ⊣ G')
    (α : G ⟶ G') {M : C} {N : E} (f : L.obj M ⟶ N) :
    r.homEquiv M N (((conjugateEquiv l r).symm α).app M ≫ f) =
      l.homEquiv M N f ≫ α.app N := by
  rw [r.homEquiv_unit, l.homEquiv_unit, G'.map_comp, ← assoc,
    ← unit_conjugateEquiv_symm, assoc, ← α.naturality, assoc]

lemma pulledSection (F : X) :
    let l := (conjugateIsoEquiv (a.comp p) d).symm i.symm
    let r := (conjugateIsoEquiv (b.comp q) d).symm j.symm
    b.homEquiv _ _ (q.homEquiv _ _
      (r.inv.app (Γ.obj F) ≫ (pulledCounit a l).app F)) =
    Γ.map (p.unit.app F) ≫ i.inv.app (P.obj F) ≫ j.hom.app (P.obj F) := by
  intro l r
  have eq := conjugateAdj d (b.comp q) j.hom ((pulledCounit a l).app F)
  simp only [Adjunction.comp_homEquiv] at eq
  refine eq.trans ?_
  have h : (pulledCounit a l).app F =
      ((conjugateEquiv (a.comp p) d).symm i.inv).app (Γ.obj F) ≫ P.map (a.counit.app F) := by
    simp only [pulledCounit, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Functor.leftUnitor_hom_app, id_comp]
    erw [Category.comp_id]
    rfl
  rw [h, conjugateAdj, assoc]
  simp only [Adjunction.comp_homEquiv]
  change a.homEquiv _ _ (p.homEquiv _ _ (P.map (a.counit.app F))) ≫ _ = _
  rw [p.homEquiv_unit, p.unit_naturality, a.homEquiv_naturality_right]
  simp [← a.homEquiv_symm_id]
end

section
open Category
variable {V S Y : Type*} [Category* V] [Category* S] [Category* Y]
  {T : V ⥤ S} {H : S ⥤ V} {B : V ⥤ Y} {Δ : Y ⥤ V} {L : S ⥤ Y} {U : Y ⥤ S}
  (t : T ⊣ H) (b : B ⊣ Δ) (l : L ⊣ U) (i : Δ ≅ U ⋙ H)
  {M : V} {K : S} {N : Y}

include t in
lemma transportIso [IsIso t.counit] (e : M ≅ H.obj K) (f : L.obj K ⟶ N) [IsIso f]
    (g : B.obj M ⟶ N)
    (h : b.homEquiv _ _ g ≫ i.hom.app N = e.hom ≫ H.map (l.homEquiv _ _ f)) :
    IsIso g := by
  let u := ((conjugateIsoEquiv b (t.comp l)).symm i).hom.app M
  let v : T.obj M ⟶ K := T.map e.hom ≫ t.counit.app K
  have hv : t.homEquiv M K v = e.hom := by
    unfold v
    rw [t.homEquiv_naturality_left]
    rw [← t.homEquiv_symm_id, Equiv.apply_symm_apply, comp_id]
  have he : u ≫ g = L.map v ≫ f := by
    apply ((t.comp l).homEquiv _ _).injective
    erw [conjugateAdj b (t.comp l) i.hom g, h]
    rw [Adjunction.comp_homEquiv]
    change _ = t.homEquiv _ _ (l.homEquiv _ _ (L.map v ≫ f))
    rw [l.homEquiv_naturality_left, t.homEquiv_naturality_right, hv]
  have : IsIso v := by unfold v; infer_instance
  have : IsIso u := by unfold u; infer_instance
  exact IsIso.of_isIso_fac_left he
end

lemma derivedRightFullyFaithful {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
    {L : C ⥤ D} {G : D ⥤ C} [G.Additive] (a : L ⊣ G) [G.IsEquivalence] :
    ∃ (T : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D) (b : T ⊣ derive G), IsIso b.counit := by
  have : L.IsEquivalence := a.toEquivalence.isEquivalence_functor
  let := EtaDerived.additiveLex L
  obtain ⟨b,hb⟩ := EtaDerived.liftAdj a
  refine ⟨_,b,?_⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have := Localization.essSurj (Q (C := D)) (CochainComplex.Plus.quasiIso D)
  rw [← NatTrans.isIso_app_iff_of_iso _ (Q.objObjPreimageIso X)]
  let K := Q.objPreimage X
  have := hb.1
  have := EtaDerived.exactUnit G
  have hi : IsIso (a.counit.mapCochainComplexPlus.app K) := by
    refine ⟨⟨(inv a.counit).mapCochainComplexPlus.app K, ?_, ?_⟩⟩ <;>
      rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp] <;>
      simp only [IsIso.hom_inv_id, IsIso.inv_hom_id, NatTrans.mapCochainComplexPlus_id,
        NatTrans.id_app]
  have he := IsIso.of_isIso_fac_left (hb.2.2.2 K)
  exact IsIso.of_isIso_comp_left ((derive L).map (G.rightDerivedFunctorPlusUnit.app K)) _

section
open Category Opposite
variable (R : Type u) [Field R] {c : continuousChange.{u}} {X Z S : Scheme.{u}}
    (p : Z ⟶ X) (a : X ⟶ S) (k : Z ⟶ S) (w : k = p ≫ a)
    (i : direct (ModuleCat.{u} R) c p ⋙ sections (ModuleCat.{u} R) X ≅ sections (ModuleCat.{u} R) Z)

lemma globalSquare (hi : OnSections p R c i) (F : ModSheaf Z R) :
    (EtaDerived.globalIso (ModuleCat.{u} R) c k).inv.app F ≫
       (sections (ModuleCat.{u} R) S).map ((directComp (ModuleCat.{u} R) c p a k w).inv.app F) =
    i.inv.app F ≫ (EtaDerived.globalIso (ModuleCat.{u} R) c a).inv.app
      ((direct (ModuleCat.{u} R) c p).obj F) := by
  obtain ⟨ht,h⟩ := hi
  rw [h]
  let e := MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) p a k w
  let u (B : Scheme.{u}) := EtaDerived.topObj B
  let t {C D : Scheme.{u}} (f : C ⟶ D) :=
    MorphismProperty.Over.homMk (A := (change f).obj (u D)) (B := u C)
      (pullback.snd (𝟙 D) f) (Category.comp_id _)
  change F.obj.map (t k).op ≫ F.obj.map (e.inv.app (u S)).op =
    F.obj.map (ht.from _).op ≫ F.obj.map ((change p).map (t a)).op
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  exact congrArg (fun m => F.obj.map m.op) (ht.hom_ext _ _)
end

section
open Category
variable (R : Type u) [Field R] [∀ X : Scheme.{u}, EnoughInjectives (ModSheaf X R)]
    {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    {X Y Z S : Scheme.{u}}

lemma globalRelation (p : Z ⟶ X) (a : X ⟶ S) (k : Z ⟶ S) (w : k = p ≫ a)
    (i : direct (ModuleCat.{u} R) c p ⋙ sections (ModuleCat.{u} R) X ≅ sections (ModuleCat.{u} R) Z)
    (hi : OnSections p R c i) (F : DerivedCategory.Plus (ModSheaf Z R)) :
    (comparison i).app F ≫ (EtaDerived.globalComposition s a).hom.app ((push (ModuleCat.{u} R) c p).obj F) =
    (EtaDerived.globalComposition s k).hom.app F ≫
       (RGamma (ModuleCat.{u} R) S).map ((s.comp p a k w).inv.app F) :=
  (EtaDerived.comparison_assoc (directComp (ModuleCat.{u} R) c p a k w) (EtaDerived.globalIso (ModuleCat.{u} R) c a)
    (EtaDerived.globalIso (ModuleCat.{u} R) c k) i (globalSquare R p a k w i hi) F).symm

lemma sectionSquare {p : Z ⟶ X} {q : Z ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S} (w : p ≫ a = q ≫ b)
    (i : direct (ModuleCat.{u} R) c p ⋙ sections (ModuleCat.{u} R) X ≅ sections (ModuleCat.{u} R) Z)
    (j : direct (ModuleCat.{u} R) c q ⋙ sections (ModuleCat.{u} R) Y ≅ sections (ModuleCat.{u} R) Z)
    [IsIso (comparison i)] (hi : OnSections p R c i) (hj : OnSections q R c j)
    (F : DerivedCategory.Plus (ModSheaf X R)) :
    (RGamma (ModuleCat.{u} R) X).map ((s.derivedAdj p).unit.app F) ≫
      (asIso (comparison i)).inv.app ((s.pull p).obj F) ≫
      (comparison j).app ((s.pull p).obj F) ≫
      (EtaDerived.globalComposition s b).hom.app ((push (ModuleCat.{u} R) c q).obj ((s.pull p).obj F)) =
    (EtaDerived.globalComposition s a).hom.app F ≫
      (RGamma (ModuleCat.{u} R) S).map ((s.derivedAdj b).homEquiv _ _ ((s.bc w).app F)) := by
  let K := (s.pull p).obj F
  let H := RGamma (ModuleCat.{u} R) S
  let α := (s.comp p a _ rfl).hom ≫ (s.comp q b _ w).inv
  have m : (push (ModuleCat.{u} R) c a).map ((s.derivedAdj p).unit.app F) ≫ α.app K =
      (s.derivedAdj b).homEquiv _ _ ((s.bc w).app F) :=
    unit_mateEquiv_symm (s.derivedAdj p) (s.derivedAdj b) α F
  have n := (EtaDerived.globalComposition s a).hom.naturality ((s.derivedAdj p).unit.app F)
  rw [Functor.comp_map] at n
  have d := globalRelation R s p a _ rfl i hi K
  have u : (asIso (comparison i)).inv.app K ≫ (EtaDerived.globalComposition s (p ≫ a)).hom.app K =
      (EtaDerived.globalComposition s a).hom.app ((push (ModuleCat.{u} R) c p).obj K) ≫
        H.map ((s.comp p a _ rfl).hom.app K) := by
    apply (cancel_epi ((asIso (comparison i)).hom.app K)).mp
    rw [Iso.hom_inv_id_app_assoc]
    change _ = (comparison i).app K ≫ _ ≫ _
    rw [← assoc, d, assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
  rw [globalRelation R s q b _ w j hj, reassoc_of% u, ← m, Functor.map_comp,
    NatTrans.comp_app, Functor.map_comp]
  erw [reassoc_of% n]
end

lemma constantOfPoint (bc : Specs.GeoVolumeTwo.EtaProjection.moduleComparison.{u})
    (faithful : ∀ (R : Type u) [Field R] [Finite R] (k : Type u) [Field k] [IsAlgClosed k],
      (sections (ModuleCat.{u} R) (Spec (.of k))).IsEquivalence) :
    Specs.GeoVolumeTwo.EtaProjection.constantComparison.{u} := by
  intro R _ _ _ _ c s k _ _ X Y Z a _ b p q h _ _ _ A B D i j _ _ hi hj F l r V
  let S := Spec (.of k)
  let adj : constantMod S R ⊣ sections (ModuleCat.{u} R) S :=
    constantSheafAdj S.smallEtaleTopology (ModuleCat.{u} R)
      (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{u}) S)
  have := faithful R k
  obtain ⟨T,t,ht⟩ := derivedRightFullyFaithful adj
  have := bc R c s h F
  refine transportIso t B (s.derivedAdj b) (EtaDerived.globalComposition s b)
    ((EtaDerived.globalComposition s a).app (Low.one F)) ((s.bc h.w).app (Low.one F)) _ ?_
  have eq := pulledSection A B D (s.derivedAdj p) (s.derivedAdj q)
    (asIso (comparison i)) (asIso (comparison j)) (Low.one F)
  exact (reassoc_of% eq) _ |>.trans (by
    exact sectionSquare R s h.w i j hi hj (Low.one F))

theorem moduleComparison : Specs.GeoVolumeTwo.EtaProjection.moduleComparison.{u} := by
  apply transfer ETA05.properBaseChange EtaForget.squares EtaForget.exactForget
  intro R _ _ Y n
  exact ⟨EtaSlice.exactHomology (drop R Y) n⟩


theorem constantComparison : Specs.GeoVolumeTwo.EtaProjection.constantComparison.{u} := by
  apply constantOfPoint moduleComparison
  intro R _ _ k _ _
  let z : Point (Spec (.of k)) k := 𝟙 _
  exact pointEquivalence R (EtaCurveLocalSystem.markPoint z) (EtaCurveLocalSystem.initialPoint z)


section
open HomologicalComplex Category Preadditive Units
variable {C : Type (u+1)} [Category.{u+1} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] (T : Descent C)
lemma totalAdditive (M : CochainComplex.Plus C) : (left M ⋙ totalTensor C).Additive := by
  constructor
  intro X Y f g
  change tensorHom (𝟙 M.obj) (𝟙 X.obj) ≫ tensorHom (𝟙 M.obj) (f.hom + g.hom) =
    (tensorHom (𝟙 M.obj) (𝟙 X.obj) ≫ tensorHom (𝟙 M.obj) f.hom) +
      (tensorHom (𝟙 M.obj) (𝟙 X.obj) ≫ tensorHom (𝟙 M.obj) g.hom)
  rw [← comp_add]
  congr 1
  ext n : 1
  apply mapBifunctor.hom_ext
  intro i j hij
  unfold HomologicalComplex.tensorHom
  rw [add_f_apply, comp_add, ι_mapBifunctorMap, ι_mapBifunctorMap, ι_mapBifunctorMap,
    add_f_apply, Functor.map_add, add_comp, comp_add]

lemma boundAdditive (M : CochainComplex.Plus C) : (left M ⋙ T.bounded).Additive := by
  have := totalAdditive M
  let e : left M ⋙ totalTensor C ≅ (left M ⋙ T.bounded) ⋙ CochainComplex.Plus.ι C :=
    Functor.isoWhiskerLeft (left M) T.total.symm
  have := Functor.additive_of_iso e
  exact Functor.additive_of_comp_faithful _ (CochainComplex.Plus.ι C)

def singleTensorFunctor (M : DerivedCategory.Plus C) :=
  singleFunctor C 0 ⋙ left M ⋙ T.derived

lemma singleTensorAdditive (M : DerivedCategory.Plus C) :
    (singleTensorFunctor T M).Additive := by
  have := Localization.essSurj (Q (C := C)) (CochainComplex.Plus.quasiIso C)
  let K := Q.objPreimage M
  let e := Q.objObjPreimageIso M
  let J := EtaSlice.singleC C
  let a : J ⋙ (left K ⋙ T.bounded) ⋙ Q ≅ singleTensorFunctor T M :=
    NatIso.ofComponents (fun X => (T.comparison.app (K,J.obj X)).symm ≪≫
      T.derived.mapIso (X := (Q.obj K,Q.obj (J.obj X))) (Y := (M,Low.one X))
        (Iso.prod e ((EtaSlice.singleIso C).app X).symm)) (by
      intro X Y f
      have h := T.comparison.inv.naturality ((left K).map (J.map f))
      simp only [Functor.comp_map, Functor.prod_map, left, Functor.prod'_map,
        show ((Functor.const _).obj K).map (J.map f) = 𝟙 K from rfl, Functor.id_map] at h
      erw [Q.map_id K] at h
      simp only [Iso.trans_hom, singleTensorFunctor, Functor.comp_map, Functor.mapIso_hom]
      erw [reassoc_of% h, assoc, ← T.derived.map_comp, ← T.derived.map_comp]
      congr 2
      ext : 1
      · exact (id_comp _).trans (comp_id _).symm
      · exact (EtaSlice.singleIso C).inv.naturality f)
  have := boundAdditive T K
  have : J.Additive := by
    constructor
    intro X Y f g
    apply ObjectProperty.hom_ext
    exact (CochainComplex.singleFunctor C 0).map_add (f := f) (g := g)
  exact Functor.additive_of_iso a
end

section
open Category
variable {C D : Type*} [Category* C] [Category* D] {I : Type} {A B V W : C}
lemma copiesMap [Finite I] [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {i : I → (A ⟶ V)} (h : Copies i) : Copies (fun x => F.map (i x)) := by
  obtain ⟨t⟩ := h
  exact ⟨isColimitCofanMkObjOfIsColimit F (fun _ => A) i t⟩

lemma copiesTransport {i : I → (A ⟶ V)} (h : Copies i) (u : B ≅ A) (v : V ≅ W) :
    Copies (fun x => u.hom ≫ i x ≫ v.hom) := by
  obtain ⟨t⟩ := h
  refine ⟨Cofan.IsColimit.mk _ (fun s => v.inv ≫ t.desc
    (Cofan.mk s.pt fun x => u.inv ≫ s.inj x)) ?_ ?_⟩
  · intro s x
    dsimp
    simp only [assoc, Iso.hom_inv_id_assoc]
    erw [t.fac]
    exact u.hom_inv_id_assoc _
  · intro s m h
    apply (cancel_epi v.hom).mp
    rw [Iso.hom_inv_id_assoc]
    refine t.hom_ext fun ⟨x⟩ => ?_
    rw [t.fac]
    exact (u.inv_comp_eq.mpr (by simpa [assoc] using (h x).symm)).symm
end

def basisVector {R : Type u} [Field R] (W : ModuleCat.{u} R) (v : W) :
    ModuleCat.of R R ⟶ W := ModuleCat.ofHom (LinearMap.toSpanSingleton R W v)

lemma basisCopies {R : Type u} [Field R] (W : ModuleCat.{u} R)
    (n : ℕ) (b : Module.Basis (Fin n) R W) :
    Copies (fun i => basisVector W (b i)) := by
  refine ⟨Cofan.IsColimit.mk _
    (fun s => ModuleCat.ofHom (b.constr R (fun i => (s.inj i) (1 : R)))) ?_ ?_⟩
  · intro s i
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change b.constr R (fun j => (s.inj j) (1 : R)) ((1 : R) • b i) = _
    rw [one_smul, Module.Basis.constr_basis]
  · intro s m h
    apply ModuleCat.hom_ext
    apply b.ext
    intro i
    change m (b i) = b.constr R (fun j => (s.inj j) (1 : R)) (b i)
    rw [Module.Basis.constr_basis]
    have p := ConcreteCategory.congr_hom (h i) (1 : R)
    change m ((1 : R) • b i) = (s.inj i) (1 : R) at p
    rwa [one_smul] at p

lemma legCopies {Y : Scheme.{u}} {R : Type u} [Field R]
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    {D : Descent (ModSheaf Y R)} {M N : DerivedCategory.Plus (ModSheaf Y R)}
    {W : ModuleCat.{u} R} {i : W → (M ⟶ N)} (h : Leg R D M W N i)
    (n : ℕ) (b : Module.Basis (Fin n) R W) : Copies (fun j => i (b j)) := by
  have : PreservesFiniteLimits (constantMod Y R) := by
    unfold constantMod constantSheaf
    infer_instance
  have := EtaDerived.additiveLex (constantMod Y R)
  have := singleTensorAdditive D M
  obtain ⟨a,t,w⟩ := h
  simp_rw [w]
  exact copiesTransport (copiesMap (singleTensorFunctor D M)
    (copiesMap (constantMod Y R) (basisCopies W n b))) a t

section
variable {Z Y : Scheme.{u}}
    {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    (q : Z ⟶ Y)
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
    (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf Z R))
    (e : (s.pull q).prod (s.pull q) ⋙ U.derived ≅ T.derived ⋙ s.pull q)

/-- Compatibility still needed at the level of inverse images alone.
The two families insert vectors and must agree under the pullback square. -/
def Inclusions (G : ModSheaf Y R)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {B : Scheme.{u}}
    {y : Spec (.of Ω) ⟶ Y} {r : B ⟶ Z} {f : B ⟶ Spec (.of Ω)}
    (h : IsPullback r f q y) : Prop :=
  let W := (stalkMod y R).obj G
  let A := Low.one G
  let H := (s.pull q).obj A
  let t := exchange (s.derivedAdj q) (s.derivedAdj f) (s.bc h.w)
  ∃ (_ : MonoidalPreadditive (ModSheaf (Spec (.of Ω)) R))
    (_ : HasCoproducts.{0} (ModSheaf (Spec (.of Ω)) R))
    (_ : MonoidalPreadditive (ModSheaf B R)) (_ : HasCoproducts.{0} (ModSheaf B R))
    (D : Descent (ModSheaf (Spec (.of Ω)) R)) (E : Descent (ModSheaf B R))
    (i : ∀ V, W → ((s.pull y).obj V ⟶ (s.pull y).obj (T.derived.obj (V,A))))
    (j : ∀ N, W → ((s.pull r).obj N ⟶ (s.pull r).obj (U.derived.obj (N,H)))),
    (∀ V, Leg R D _ W _ (i V)) ∧ (∀ N, Leg R E _ W _ (j N)) ∧
    (∀ v {N N'} (k : N ⟶ N'), j N v ≫ (s.pull r).map
      (U.derived.map (X := (N,H)) (Y := (N',H)) (k,𝟙 _)) = (s.pull r).map k ≫ j N' v) ∧
    ∀ V v, (s.pull f).map (i V v) ≫ t.app (T.derived.obj (V,A)) ≫
        (s.pull r).map (e.inv.app (V,A)) =
      t.app V ≫ j ((s.pull q).obj V) v

lemma fibreOfInclusions [IsProper q] (p : Z ⟶ X) (F : ModSheaf X R)
    (G : ModSheaf Y R) (hg : constructibleMod G)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {B : Scheme.{u}}
    {y : Spec (.of Ω) ⟶ Y} {r : B ⟶ Z} {f : B ⟶ Spec (.of Ω)}
    (h : IsPullback r f q y) (d : Inclusions R s q T U e G h) :
    Fibre R s q T U e ((s.pull p).obj (Low.one F)) G h := by
  obtain ⟨_,_,_,_,D,E,i,j,hi,hj,nat,compat⟩ := d
  obtain ⟨hy,hr⟩ := pointPulls R s h.w G
  obtain ⟨ha,hb⟩ := fibreBaseChange R moduleComparison s q p U F G h
  let K := (s.pull p).obj (Low.one F)
  let V := (push (ModuleCat.{u} R) c q).obj K
  refine ⟨finiteStalk R y hg,hy,hr,ha,hb,inferInstance,inferInstance,inferInstance,inferInstance,D,E,i V,j K,hi V,hj K,?_,?_⟩
  · intro n b
    have hK := legCopies (hj K) n b
    exact ⟨legCopies (hi V) n b,hK,copiesMap (push (ModuleCat.{u} R) c f) hK⟩
  · intro v
    exact inclusionComparison (s.derivedAdj q) (s.derivedAdj f) (s.bc h.w) e K (Low.one G)
      (i V v) (fun N => j N v) (nat v) (compat V v)
end


section
open Category Units
variable {C D : Type*} [Category* C] [Category* D] {S : C × C ⥤ C} {T : D × D ⥤ D}
    {L : C ⥤ D} (d : L.prod L ⋙ T ≅ S ⋙ L) {I : D} (ρ : right I ⋙ T ≅ 𝟭 _)
    {G : C} (v : I ⟶ L.obj G)

def insert (N : C) : L.obj N ⟶ L.obj (S.obj (N,G)) :=
  ρ.inv.app (L.obj N) ≫ T.map (X := (L.obj N,I)) (Y := (L.obj N,L.obj G))
    (𝟙 _,v) ≫ d.hom.app (N,G)

lemma insertNat {M N : C} (g : M ⟶ N) :
    insert d ρ v M ≫ L.map (S.map (X := (M,G)) (Y := (N,G)) (g,𝟙 _)) =
    L.map g ≫ insert d ρ v N := by
  have a := d.hom.naturality (X := (M,G)) (Y := (N,G)) (g,𝟙 _)
  have b := ρ.inv.naturality (L.map g)
  dsimp only [Functor.comp_map, Functor.prod_map, CategoryTheory.Functor.map_id, right,
    Functor.prod'_map, Functor.id_map, Functor.const_obj_map] at a b
  unfold insert
  rw [assoc, assoc, ← a, reassoc_of% b, ← T.map_comp_assoc, ← T.map_comp_assoc]
  congr 3
  ext : 1 <;> simp
end

section
open Category Units
variable {C : Type*} [Category* C] {S : C × C ⥤ C}
    {Y : Scheme.{u}} {R : Type u} [Field R]
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    {L : C ⥤ DerivedCategory.Plus (ModSheaf Y R)}
    (D : Descent (ModSheaf Y R)) (d : L.prod L ⋙ D.derived ≅ S ⋙ L)
    (ρ : right (Low.one (𝟙_ (ModSheaf Y R))) ⋙ D.derived ≅ 𝟭 _)
    {G : C} (W : ModuleCat.{u} R) (k : Low.one ((constantMod Y R).obj W) ≅ L.obj G)

lemma insertionLeg (N : C) :
    Leg R D (L.obj N) W (L.obj (S.obj (N,G)))
      (fun v => insert d ρ (vector R Y W v ≫ k.hom) N) := by
  let t := D.derived.mapIso
    (X := (L.obj N,Low.one ((constantMod Y R).obj W))) (Y := (L.obj N,L.obj G))
    (Iso.prod (Iso.refl _) k) ≪≫ d.app (N,G)
  refine ⟨(ρ.app _).symm,t,fun v => ?_⟩
  unfold insert t
  rw [Iso.trans_hom, Functor.mapIso_hom, ← D.derived.map_comp_assoc]
  congr 3
end

section
open Category Units
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {L : A ⥤ B} {Y : A ⥤ C} {R' : B ⥤ D} {M : C ⥤ D}
    {S : A × A ⥤ A} {T : B × B ⥤ B} {U : C × C ⥤ C} {V : D × D ⥤ D}
    (e : L.prod L ⋙ T ≅ S ⋙ L) (d : Y.prod Y ⋙ U ≅ S ⋙ Y)
    (b : R'.prod R' ⋙ V ≅ T ⋙ R') (m : M.prod M ⋙ V ≅ U ⋙ M)
    {I : C} {J : D} (ρ : right I ⋙ U ≅ 𝟭 _) (σ : right J ⋙ V ≅ 𝟭 _)
    (w : J ⟶ M.obj I) (t : Y ⋙ M ⟶ L ⋙ R')

lemma insertSquare (N G : A) (v : I ⟶ Y.obj G)
    (unit : M.map (ρ.inv.app (Y.obj N)) =
      σ.inv.app (M.obj (Y.obj N)) ≫ V.map (X := (M.obj (Y.obj N),J))
        (Y := (M.obj (Y.obj N),M.obj I)) (𝟙 _,w) ≫ m.hom.app (Y.obj N,I))
    (mul : m.hom.app (Y.obj N,Y.obj G) ≫ M.map (d.hom.app (N,G)) ≫ t.app (S.obj (N,G)) =
        V.map (X := (M.obj (Y.obj N),M.obj (Y.obj G)))
          (Y := (R'.obj (L.obj N),R'.obj (L.obj G))) (t.app N,t.app G) ≫
            b.hom.app (L.obj N,L.obj G) ≫ R'.map (e.hom.app (N,G))) :
    M.map (insert d ρ v N) ≫ t.app (S.obj (N,G)) ≫ R'.map (e.inv.app (N,G)) =
      t.app N ≫ insert b σ (w ≫ M.map v ≫ t.app G) (L.obj N) := by
  have a := m.hom.naturality (X := (Y.obj N,I)) (Y := (Y.obj N,Y.obj G)) (𝟙 _,v)
  have u := σ.inv.naturality (t.app N)
  dsimp only [Functor.comp_map, Functor.prod_map, CategoryTheory.Functor.map_id, right,
    Functor.prod'_map, Functor.id_map, Functor.const_obj_map] at a u
  unfold insert
  rw [M.map_comp, M.map_comp, unit]
  simp only [assoc]
  erw [← reassoc_of% a, reassoc_of% mul, ← R'.map_comp, Iso.hom_inv_id_app,
    R'.map_id, comp_id, reassoc_of% u]
  simp only [← V.map_comp_assoc]
  congr 3
  ext : 1 <;> simp
end

/-- It remains to choose the tensor pullback comparisons compatibly
with inserting a vector over each geometric point. -/
lemma projectionOfInclusions (compatiblePulls :
    ∀ (R : Type u) [Field R] [Finite R] [∀ X : Scheme.{u}, EnoughInjectives (ModSheaf X R)]
    (c : continuousChange.{u}) (s : System (ModuleCat.{u} R) c)
    {Z Y : Scheme.{u}} (q : Z ⟶ Y) [IsProper q]
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
    (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf Z R)),
    ∃ e : (s.pull q).prod (s.pull q) ⋙ U.derived ≅ T.derived ⋙ s.pull q,
    TensorPull R s q T U e ∧
    ∀ G : ModSheaf Y R, constructibleMod G →
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] {B : Scheme.{u}}
      {y : Spec (.of Ω) ⟶ Y} {r : B ⟶ Z} {f : B ⟶ Spec (.of Ω)}
      (h : IsPullback r f q y), Inclusions R s q T U e G h) :
    Specs.GeoVolumeTwo.EtaProjection.projection.{u} := by
  intro R _ _ _ c s Z Y q _ _ _ _ _ T U
  obtain ⟨e,he,hd⟩ := compatiblePulls R c s q T U
  refine ⟨e,he,?_⟩
  intro X p F G hg K
  suffices d : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] {B : Scheme.{u}}
      {y : Spec (.of Ω) ⟶ Y} {r : B ⟶ Z} {f : B ⟶ Spec (.of Ω)}
      (h : IsPullback r f q y), Fibre R s q T U e K G h from
    ⟨projectionOfFibre R s q T U e K G d,d⟩
  intro Ω _ _ B y r f h
  exact fibreOfInclusions R s q T U e p F G hg h (hd G hg Ω h)


section
open Category
variable {Z Y B S : Scheme.{u}} (R : Type u) [Field R]
    {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)

lemma exchangeIso {q : Z ⟶ Y} {r : B ⟶ Z} {f : B ⟶ S} {y : S ⟶ Y}
    (w : r ≫ q = f ≫ y) :
    IsIso (exchange (s.derivedAdj q) (s.derivedAdj f) (s.bc w)) := by
  unfold exchange System.bc
  rw [iterated_mateEquiv_conjugateEquiv_symm]
  exact Iso.isIso_hom ((conjugateIsoEquiv ((s.derivedAdj q).comp (s.derivedAdj r))
    ((s.derivedAdj y).comp (s.derivedAdj f))).symm (s.comp r q _ rfl ≪≫ (s.comp f y _ w).symm))

def scalarPull (f : B ⟶ S) (i : constantMod S R ⋙ inverseImage (ModuleCat.{u} R) f ≅ constantMod B R) :
    constantMod B R ⋙ singleFunctor _ 0 ≅ (constantMod S R ⋙ singleFunctor _ 0) ⋙ s.pull f := by
  letI := s.add f
  have := s.exactLeft f
  have := ((EtaImages.modules R).1.2.1 f).2.1
  exact Functor.isoWhiskerRight i.symm (singleFunctor _ 0) ≪≫
    Functor.isoWhiskerLeft (constantMod S R) (EtaSlice.singleExact (inverseImage (ModuleCat.{u} R) f)).symm

lemma transportedVectors (f : B ⟶ S)
    (i : constantMod S R ⋙ inverseImage (ModuleCat.{u} R) f ≅ constantMod B R)
    (w : Low.one (𝟙_ (ModSheaf B R)) ≅ (s.pull f).obj (Low.one (𝟙_ (ModSheaf S R))))
    (W : ModuleCat.{u} R) :
    ∃ (a : Low.one (𝟙_ (ModSheaf B R)) ≅ Low.one (𝟙_ (ModSheaf B R)))
      (b : Low.one ((constantMod B R).obj W) ≅ (s.pull f).obj (Low.one ((constantMod S R).obj W))),
      ∀ v : W, w.hom ≫ (s.pull f).map (vector R S W v) = a.hom ≫ vector R B W v ≫ b.hom := by
  let t := scalarPull R s f i
  refine ⟨w ≪≫ (t.app (ModuleCat.of R R)).symm, t.app W, fun v => ?_⟩
  let g := ModuleCat.ofHom (LinearMap.toSpanSingleton R W v)
  change w.hom ≫ (s.pull f).map (vector R S W v) =
    (w.hom ≫ t.inv.app (ModuleCat.of R R)) ≫
      (constantMod B R ⋙ singleFunctor _ 0).map g ≫ t.hom.app W
  rw [assoc, t.hom.naturality, Iso.inv_hom_id_app_assoc]
  rfl
end
section
open Category Units
variable {C : Type*} [Category* C] {S : C × C ⥤ C}
    {Y : Scheme.{u}} {R : Type u} [Field R]
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    {L : C ⥤ DerivedCategory.Plus (ModSheaf Y R)}
    (D : Descent (ModSheaf Y R)) (d : L.prod L ⋙ D.derived ≅ S ⋙ L)
    (ρ : right (Low.one (𝟙_ (ModSheaf Y R))) ⋙ D.derived ≅ 𝟭 _)
    {G : C} (W : ModuleCat.{u} R) (k : Low.one ((constantMod Y R).obj W) ≅ L.obj G)
lemma twistedLeg (N : C)
    (a : Low.one (𝟙_ (ModSheaf Y R)) ≅ Low.one (𝟙_ (ModSheaf Y R))) :
    Leg R D (L.obj N) W (L.obj (S.obj (N,G)))
      (fun v => insert d ρ (a.hom ≫ vector R Y W v ≫ k.hom) N) := by
  let t := D.derived.mapIso
    (X := (L.obj N,Low.one ((constantMod Y R).obj W))) (Y := (L.obj N,L.obj G))
    (Iso.prod (Iso.refl _) k) ≪≫ d.app (N,G)
  let u := (ρ.app (L.obj N)).symm ≪≫ D.derived.mapIso
    (X := (L.obj N,Low.one (𝟙_ (ModSheaf Y R))))
    (Y := (L.obj N,Low.one (𝟙_ (ModSheaf Y R))))
    (Iso.prod (Iso.refl _) a)
  refine ⟨u,t,fun v => ?_⟩
  unfold insert t u
  simp only [Iso.trans_hom, Functor.mapIso_hom, assoc, ← D.derived.map_comp_assoc]
  congr 3
end

section
open Units Category
variable {R : Type u} [Field R] {Z Y B : Scheme.{u}}
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    {q : Z ⟶ Y} {r : B ⟶ Z} {y : Spec (.of Ω) ⟶ Y} {f : B ⟶ Spec (.of Ω)}
    (h : IsPullback r f q y)
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
    [MonoidalPreadditive (ModSheaf (Spec (.of Ω)) R)] [HasCoproducts.{0} (ModSheaf (Spec (.of Ω)) R)]
    [MonoidalPreadditive (ModSheaf B R)] [HasCoproducts.{0} (ModSheaf B R)]
    (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf Z R))
    (D : Descent (ModSheaf (Spec (.of Ω)) R)) (E : Descent (ModSheaf B R))
    (e : (s.pull q).prod (s.pull q) ⋙ U.derived ≅ T.derived ⋙ s.pull q)
    (d : (s.pull y).prod (s.pull y) ⋙ D.derived ≅ T.derived ⋙ s.pull y)
    (b : (s.pull r).prod (s.pull r) ⋙ E.derived ≅ U.derived ⋙ s.pull r)
    (m : (s.pull f).prod (s.pull f) ⋙ E.derived ≅ D.derived ⋙ s.pull f)
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of Ω)
local notation "I" => Low.one (𝟙_ (ModSheaf S R))
local notation "J" => Low.one (𝟙_ (ModSheaf B R))
local notation "τ" => exchange (s.derivedAdj q) (s.derivedAdj f) (s.bc h.w)

lemma inclusionsOfCoherence
    (ρ : right I ⋙ D.derived ≅ 𝟭 _) (σ : right J ⋙ E.derived ≅ 𝟭 _)
    (w : J ≅ (s.pull f).obj I)
    (unit : ∀ M, (s.pull f).map (ρ.inv.app M) =
      σ.inv.app ((s.pull f).obj M) ≫ E.derived.map (X := ((s.pull f).obj M,J))
        (Y := ((s.pull f).obj M,(s.pull f).obj I)) (𝟙 _,w.hom) ≫ m.hom.app (M,I))
    (mul : ∀ N G, m.hom.app ((s.pull y).obj N,(s.pull y).obj G) ≫
        (s.pull f).map (d.hom.app (N,G)) ≫ (τ).app (T.derived.obj (N,G)) =
        E.derived.map (X := ((s.pull f).obj ((s.pull y).obj N),(s.pull f).obj ((s.pull y).obj G)))
          (Y := ((s.pull r).obj ((s.pull q).obj N),(s.pull r).obj ((s.pull q).obj G)))
            ((τ).app N,(τ).app G) ≫ b.hom.app ((s.pull q).obj N,(s.pull q).obj G) ≫
              (s.pull r).map (e.hom.app (N,G)))
    (G : ModSheaf Y R)
    (k : Low.one ((constantMod S R).obj ((stalkMod y R).obj G)) ≅ (s.pull y).obj (Low.one G))
    (ht : IsIso τ)
    (hv : ∃ (a : J ≅ J)
      (b : Low.one ((constantMod B R).obj ((stalkMod y R).obj G)) ≅ (s.pull f).obj (Low.one ((constantMod S R).obj ((stalkMod y R).obj G)))),
      ∀ v : (stalkMod y R).obj G, w.hom ≫ (s.pull f).map (vector R S ((stalkMod y R).obj G) v) = a.hom ≫ vector R B ((stalkMod y R).obj G) v ≫ b.hom) :
    Inclusions R s q T U e G h := by
  let W := (stalkMod y R).obj G

  obtain ⟨a,l,hl⟩ := hv
  let v (x : W) := vector R S W x ≫ k.hom
  let v' (x : W) := w.hom ≫ (s.pull f).map (v x) ≫ (τ).app (Low.one G)
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,D,E,
    fun N x => insert d ρ (v x) N, fun N x => insert b σ (v' x) N,
    insertionLeg D d ρ W k, ?_,fun x _ _ g => insertNat b σ (v' x) g,?_⟩
  · intro N
    let k' := l ≪≫ (s.pull f).mapIso k ≪≫ (asIso τ).app (Low.one G)
    have eq : v' = fun x => a.hom ≫ vector R B W x ≫ k'.hom := by
      funext x
      unfold v' v k'
      rw [Functor.map_comp, assoc, reassoc_of% hl]
      rfl
    rw [eq]
    exact twistedLeg E b σ W k' N a
  · intro N x
    exact insertSquare e d b m ρ σ w.hom τ N (Low.one G) (v x) (unit _) (mul _ _)
end


namespace Coherence
open Category Units
section
variable {C D : Type*} [Category* C] [Category* D] {S : C × C ⥤ C} {T : D × D ⥤ D}
    (F : C ⥤ D) (m : F.prod F ⋙ T ≅ S ⋙ F)
    {I : C} {J : D} (r : right I ⋙ S ≅ 𝟭 _) (t : right J ⋙ T ≅ 𝟭 _)
    (w : J ⟶ F.obj I)

def UnitAt (X : C) : Prop :=
  F.map (r.inv.app X) =
    t.inv.app (F.obj X) ≫ T.map (X := (F.obj X,J)) (Y := (F.obj X,F.obj I))
      (𝟙 _,w) ≫ m.hom.app (X,I)

lemma unitOfIso {X Y : C} (h : UnitAt F m r t w X) (e : X ≅ Y) :
    UnitAt F m r t w Y := by
  unfold UnitAt at *
  have a := r.inv.naturality e.hom
  have b := t.inv.naturality (F.map e.hom)
  have c := m.hom.naturality (X := (X,I)) (Y := (Y,I)) (e.hom,𝟙 _)
  simp only [right, Functor.comp_map, Functor.prod'_map, Functor.prod_map,
    Functor.id_map, Functor.const_obj_map, CategoryTheory.Functor.map_id] at a b c
  apply (cancel_epi (F.map e.hom)).mp
  rw [← F.map_comp, a, F.map_comp, h, assoc, assoc, ← c, reassoc_of% b,
    ← T.map_comp_assoc, ← T.map_comp_assoc]
  congr 3
  ext : 1 <;> simp
end

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [HasCoproducts.{0} C] [HasCoproducts.{0} D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal]
    (S : Descent C) (T : Descent D) {L : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
    (e : Q ⋙ L ≅ F.mapCochainComplexPlus ⋙ Q)
    (m : L.prod L ⋙ T.derived ≅ S.derived ⋙ L)
    [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
    [∀ X, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
open Classes HomologicalComplex Functor.LaxMonoidal
local notation "A" => F.mapCochainComplexPlus
local notation "B" => F.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "U" c:arg => singlePlus (𝟙_ c) 0

def ru (X : CochainComplex.Plus C) : X ⟶ S.bounded.obj (X,U C) :=
  ObjectProperty.homMk ((HomologicalComplex.rightUnitor X.obj).inv ≫ S.total.inv.app (X,U C))

def IsRight (r : right (gen C 0) ⋙ S.derived ≅ 𝟭 _) : Prop :=
  ∀ X : CochainComplex.Plus C,
    r.inv.app (Q.obj X) = Q.map (ru S X) ≫ S.comparison.inv.app (X,U C)

lemma unitAtQ (r : right (gen C 0) ⋙ S.derived ≅ 𝟭 _)
    (t : right (gen D 0) ⋙ T.derived ≅ 𝟭 _) (hr : IsRight S r) (ht : IsRight T t)
    (X : CochainComplex.Plus C)
    (w : gen D 0 ⟶ L.obj (gen C 0))
    (a : U D ⟶ (A).obj (U C))
    (hw : w ≫ e.hom.app (U C) = Q.map a)
    (b : T.bounded.obj ((A).obj X,(A).obj (U C)) ⟶ (A).obj (S.bounded.obj (X,U C)))
    (hb : ru T ((A).obj X) ≫ T.bounded.map (X := ((A).obj X,U D))
      (Y := ((A).obj X,(A).obj (U C))) (𝟙 _,a) ≫ b = (A).map (ru S X))
    (hm : m.hom.app (Q.obj X,Q.obj (U C)) =
      T.derived.map (X := (L.obj (Q.obj X),L.obj (Q.obj (U C))))
        (Y := (Q.obj ((A).obj X),Q.obj ((A).obj (U C)))) (e.hom.app X,e.hom.app (U C)) ≫
      T.comparison.hom.app ((A).obj X,(A).obj (U C)) ≫ Q.map b ≫
        e.inv.app (S.bounded.obj (X,U C)) ≫ L.map (S.comparison.inv.app (X,U C))) :
    UnitAt L m r t w (Q.obj X) := by
  have n := t.inv.naturality (e.hom.app X)
  have p := T.comparison.hom.naturality (X := ((A).obj X,U D))
      (Y := ((A).obj X,(A).obj (U C))) (𝟙 _,a)
  have q := e.hom.naturality (ru S X)
  simp only [right, Functor.comp_map, Functor.prod'_map, Functor.prod_map,
    Functor.id_map, Functor.const_obj_map, CategoryTheory.Functor.map_id] at n p q
  unfold UnitAt
  rw [hr, L.map_comp]
  erw [hm]
  have z : (show (L.obj (Q.obj X),gen D 0) ⟶ (L.obj (Q.obj X),L.obj (gen C 0)) from
      (𝟙 _,w)) ≫ (show _ ⟶ (Q.obj ((A).obj X),Q.obj ((A).obj (U C))) from
      (e.hom.app X,e.hom.app (U C))) =
      (show (L.obj (Q.obj X),gen D 0) ⟶ (Q.obj ((A).obj X),gen D 0) from (e.hom.app X,𝟙 _)) ≫
      (show _ ⟶ (Q.obj ((A).obj X),Q.obj ((A).obj (U C))) from (𝟙 _,Q.map a)) :=
    Prod.ext ((id_comp _).trans (comp_id _).symm) (hw.trans (id_comp _).symm)
  erw [← T.derived.map_comp_assoc,z,T.derived.map_comp_assoc,← reassoc_of% n,
    ht,assoc,reassoc_of% p, Iso.inv_hom_id_app_assoc, ← Q.map_comp_assoc,
    ← Q.map_comp_assoc, assoc (ru T _), hb, ← reassoc_of% q, Iso.hom_inv_id_app_assoc]

open private GeoVolumeTwo.EtaCup.ι_tensorAll GeoVolumeTwo.EtaCup.tensorAll from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
open GeoVolumeTwo.EtaCup
open private GeoVolumeTwo.EtaCupUnit.rightF GeoVolumeTwo.EtaCupUnit.rightLift from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupUnit

lemma unitComplex (X : CochainComplex.Plus C)
    (a : U D ⟶ (A).obj (U C))
    (ha : (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).inv ≫ a.hom.f 0 =
      ε F ≫ F.map (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv)
    (v : HomologicalComplex.tensorObj ((B).obj X.obj) ((B).obj (U C).obj) ⟶
      (B).obj (HomologicalComplex.tensorObj X.obj (U C).obj))
    (hv : ∀ (i j n : ℤ) (h : i+j=n),
      ιTensorObj ((B).obj X.obj) ((B).obj (U C).obj) i j n h ≫ v.f n =
        μ F (X.obj.X i) ((U C).obj.X j) ≫ F.map (ιTensorObj X.obj (U C).obj i j n h)) :
    (HomologicalComplex.rightUnitor ((B).obj X.obj)).inv ≫
      (totalTensor D).map (X := ((A).obj X,U D)) (Y := ((A).obj X,(A).obj (U C))) (𝟙 _,a) ≫ v =
      (B).map (HomologicalComplex.rightUnitor X.obj).inv := by
  ext n : 1
  change (HomologicalComplex.rightUnitor ((B).obj X.obj)).inv.f n ≫
    ((GeoVolumeTwo.EtaCup.tensorAll D).map (X := ((B).obj X.obj,(U D).obj))
      (Y := ((B).obj X.obj,(B).obj (U C).obj)) (𝟙 _,a.hom)).f n ≫ v.f n =
    F.map ((HomologicalComplex.rightUnitor X.obj).inv.f n)
  erw [GeoVolumeTwo.EtaCupUnit.rightF ((A).obj X), GeoVolumeTwo.EtaCupUnit.rightF X,
    assoc, assoc, reassoc_of% (GeoVolumeTwo.EtaCup.ι_tensorAll (𝟙 ((B).obj X.obj)) a.hom n 0 n (add_zero n)), id_f, id_tensorHom, hv,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ha, MonoidalCategory.whiskerLeft_comp_assoc,
    μ_natural_right_assoc, right_unitality_inv_assoc, F.map_comp, F.map_comp]
  rfl

lemma unitBound (X : CochainComplex.Plus C) (a : U D ⟶ (A).obj (U C))
    (ha : (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).inv ≫ a.hom.f 0 =
      ε F ≫ F.map (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv)
    (v : HomologicalComplex.tensorObj ((B).obj X.obj) ((B).obj (U C).obj) ⟶
      (B).obj (HomologicalComplex.tensorObj X.obj (U C).obj))
    (hv : ∀ (i j n : ℤ) (h : i+j=n),
      ιTensorObj ((B).obj X.obj) ((B).obj (U C).obj) i j n h ≫ v.f n =
        μ F (X.obj.X i) ((U C).obj.X j) ≫ F.map (ιTensorObj X.obj (U C).obj i j n h))
    (b : T.bounded.obj ((A).obj X,(A).obj (U C)) ⟶ (A).obj (S.bounded.obj (X,U C)))
    (hb : b.hom = T.total.hom.app ((A).obj X,(A).obj (U C)) ≫ v ≫
      (B).map (S.total.inv.app (X,U C))) :
    ru T ((A).obj X) ≫ T.bounded.map (X := ((A).obj X,U D))
      (Y := ((A).obj X,(A).obj (U C))) (𝟙 _,a) ≫ b = (A).map (ru S X) := by
  have h := T.total.inv.naturality (X := ((A).obj X,U D))
      (Y := ((A).obj X,(A).obj (U C))) (𝟙 _,a)
  simp only [Functor.comp_map] at h
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, hb]
  unfold ru
  erw [ObjectProperty.homMk_hom, assoc, ← reassoc_of% h, Iso.inv_hom_id_app_assoc,
    reassoc_of% (unitComplex F X a ha v hv), ← Functor.map_comp]
  rfl

lemma unitDerived (r : right (gen C 0) ⋙ S.derived ≅ 𝟭 _)
    (t : right (gen D 0) ⋙ T.derived ≅ 𝟭 _) (hr : IsRight S r) (ht : IsRight T t)
    (u : ∀ i, gen D i ≅ L.obj (gen C i)) (hu : OnSingles F (ε F) e u)
    (hm : Induced F S T (μ F) e m) (M : DerivedCategory.Plus C) :
    UnitAt L m r t (u 0).hom M := by
  have := Localization.essSurj (Q (C := C)) (CochainComplex.Plus.quasiIso C)
  let X := Q.objPreimage M
  apply unitOfIso L m r t (u 0).hom _ (Q.objObjPreimageIso M)
  obtain ⟨a,ha,hu'⟩ := hu 0
  obtain ⟨v,b,hv,hb,h⟩ := hm X (U C)
  exact unitAtQ F S T e m r t hr ht X (u 0).hom a.hom
    (by erw [hu',assoc,Iso.inv_hom_id_app,comp_id]) b.hom
    (unitBound F S T X a.hom ha v.hom hv b.hom hb) h
end
end Coherence
namespace Coherence
open private GeoVolumeTwo.EtaCupUnit.rightLift from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupUnit
open private GeoVolumeTwo.EtaCup.Transfer.liftIso GeoVolumeTwo.EtaCup.Transfer.uIso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupSigned
open GeoVolumeTwo.EtaCup Units
variable (R : Type u) [Field R] [Finite R] [∀ X : Scheme.{u}, EnoughInjectives (ModSheaf X R)]
    {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (S : Descent (ModSheaf Y R)) (T : Descent (ModSheaf X R))

def tensorIso : (s.pull f).prod (s.pull f) ⋙ T.derived ≅ S.derived ⋙ s.pull f := by
  let F := inverseImage (ModuleCat.{u} R) f
  have := s.add f
  have : F.IsLeftAdjoint := (s.adj f).isLeftAdjoint
  let : F.Monoidal := Pull.inverseMonoidal R c f (s.adj f)
  have := (s.law f).1
  exact GeoVolumeTwo.EtaCup.Transfer.liftIso F S T (s.pull f) (asIso F.rightDerivedFunctorPlusUnit).symm

lemma tensorIso_spec : Projection.TensorPull R s f S T (tensorIso R s f S T) := by
  let F := inverseImage (ModuleCat.{u} R) f
  have := s.add f
  have : F.IsLeftAdjoint := (s.adj f).isLeftAdjoint
  let : F.Monoidal := Pull.inverseMonoidal R c f (s.adj f)
  have := (s.law f).1
  let e := (asIso F.rightDerivedFunctorPlusUnit).symm
  exact ⟨inferInstance,e,rfl,Transfer.induced F S T (s.pull f) e⟩

lemma tensorIso_unit :
    ∃ (r : right (gen (ModSheaf Y R) 0) ⋙ S.derived ≅ 𝟭 _)
      (t : right (gen (ModSheaf X R) 0) ⋙ T.derived ≅ 𝟭 _)
      (w : gen (ModSheaf X R) 0 ≅ (s.pull f).obj (gen (ModSheaf Y R) 0)),
      ∀ M, UnitAt (s.pull f) (tensorIso R s f S T) r t w.hom M := by
  let F := inverseImage (ModuleCat.{u} R) f
  have := s.add f
  have : F.IsLeftAdjoint := (s.adj f).isLeftAdjoint
  let : F.Monoidal := Pull.inverseMonoidal R c f (s.adj f)
  have := (s.law f).1
  let e := (asIso F.rightDerivedFunctorPlusUnit).symm
  have := (EtaCupUnit.sheafPreservation Y R).2
  have := (EtaCupUnit.sheafPreservation X R).2
  obtain ⟨r,hr⟩ := GeoVolumeTwo.EtaCupUnit.rightLift S
  obtain ⟨t,ht⟩ := GeoVolumeTwo.EtaCupUnit.rightLift T
  exact ⟨r,t,GeoVolumeTwo.EtaCup.Transfer.uIso F (s.pull f) e 0,unitDerived F S T e _ r t hr ht _
    (Transfer.onSingles F (s.pull f) e) (Transfer.induced F S T (s.pull f) e)⟩
end Coherence

namespace Coherence
open GeoVolumeTwo.EtaCup

section
variable (R : Type u) [Field R] [Finite R] [∀ X : Scheme.{u}, EnoughInjectives (ModSheaf X R)]
    {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    {X Y : Scheme.{u}} (g : X ⟶ Y)
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (S : Descent (ModSheaf Y R)) (T : Descent (ModSheaf X R))

/-- Keep the specific monoidal structure and derivation unit visible when
applying the compatibility theorem for a composite of inverse images. -/
lemma tensorIso_induced :
    let F := inverseImage (ModuleCat.{u} R) g
    let := s.add g
    let : F.Monoidal := Pull.inverseMonoidal R c g (s.adj g)
    ∃ e : Q ⋙ s.pull g ≅ F.mapCochainComplexPlus ⋙ Q,
      e.inv = F.rightDerivedFunctorPlusUnit ∧
      Induced F S T (Functor.LaxMonoidal.μ F) e (tensorIso R s g S T) := by
  let F := inverseImage (ModuleCat.{u} R) g
  have := s.add g
  have : F.IsLeftAdjoint := (s.adj g).isLeftAdjoint
  let : F.Monoidal := Pull.inverseMonoidal R c g (s.adj g)
  have := (s.law g).1
  let e := (asIso F.rightDerivedFunctorPlusUnit).symm
  exact ⟨e,rfl,Transfer.induced F S T (s.pull g) e⟩
end

/-- The mate of the proper base change map respects the chosen tensor
comparisons. The compatibility itself works for every commutative square. -/
lemma tensorIso_exchange
    (R : Type u) [Field R] [Finite R] [∀ X : Scheme.{u}, EnoughInjectives (ModSheaf X R)]
    {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    {Z Y B S : Scheme.{u}} {q : Z ⟶ Y} {r : B ⟶ Z} {y : S ⟶ Y} {f : B ⟶ S}
    (w : r ≫ q = f ≫ y)
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
    [MonoidalPreadditive (ModSheaf S R)] [HasCoproducts.{0} (ModSheaf S R)]
    [MonoidalPreadditive (ModSheaf B R)] [HasCoproducts.{0} (ModSheaf B R)]
    (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf Z R))
    (D : Descent (ModSheaf S R)) (E : Descent (ModSheaf B R))
    (N G : DerivedCategory.Plus (ModSheaf Y R)) :
    EtaTensorInducedSquare.Coherence.MulAt
      (tensorIso R s y T D) (tensorIso R s f D E) (tensorIso R s q T U) (tensorIso R s r U E)
      (exchange (s.derivedAdj q) (s.derivedAdj f) (s.bc w)) N G := by
  let A := ModuleCat.{u} R
  let := s.add y
  let := s.add f
  let := s.add q
  let := s.add r
  let := Pull.inverseMonoidal R c y (s.adj y)
  let := Pull.inverseMonoidal R c f (s.adj f)
  let := Pull.inverseMonoidal R c q (s.adj q)
  let := Pull.inverseMonoidal R c r (s.adj r)
  obtain ⟨ey,hy,iy⟩ := tensorIso_induced R s y T D
  obtain ⟨ef,hf,if₁⟩ := tensorIso_induced R s f D E
  obtain ⟨eq,hq,iq⟩ := tensorIso_induced R s q T U
  obtain ⟨er,hr,ir⟩ := tensorIso_induced R s r U E
  let t := ((conjugateIsoEquiv ((s.adj q).comp (s.adj r)) ((s.adj y).comp (s.adj f))).symm
    (directComp A c r q _ rfl ≪≫ (directComp A c f y _ w).symm)).hom
  refine EtaTensorInducedSquare.square T U D E
    (inverseImage A y) (s.pull y) ey
      (tensorIso R s y T D) iy
    (inverseImage A f) (s.pull f) ef
      (tensorIso R s f D E) if₁
    (inverseImage A q) (s.pull q) eq
      (tensorIso R s q T U) iq
    (inverseImage A r) (s.pull r) er
      (tensorIso R s r U E) ir
    t (Exchange.pullTensorExchange R c s r q f y w)
    (exchange (s.derivedAdj q) (s.derivedAdj f) (s.bc w))
    ?_ N G
  intro X
  obtain ⟨z,hz,h⟩ := EtaPullDerivedExchange.exchange R s w X
  refine ⟨z,hz,?_⟩
  rw [hf,hy,hr,hq]
  exact h
end Coherence

open Coherence in
theorem projection : Specs.GeoVolumeTwo.EtaProjection.projection.{u} := by
  apply projectionOfInclusions
  intro R _ _ _ c s Z Y q _ _ _ _ _ T U
  refine ⟨tensorIso R s q T U,tensorIso_spec R s q T U,?_⟩
  intro G _ Ω _ _ B y r f h
  obtain ⟨_,_,⟨D⟩⟩ := EtaCup.sheafDescent (Spec (.of Ω)) R
  obtain ⟨_,_,⟨E⟩⟩ := EtaCup.sheafDescent B R
  obtain ⟨ρ,σ,w,unit⟩ := tensorIso_unit R s f D E
  obtain ⟨k⟩ := (pointPulls R s h.w G).1
  exact inclusionsOfCoherence s h T U D E (tensorIso R s q T U)
    (tensorIso R s y T D) (tensorIso R s r U E) (tensorIso R s f D E)
    ρ σ w unit (tensorIso_exchange R s h.w T U D E) G k.symm (exchangeIso R s h.w)
    (transportedVectors R s f (EtaEmbed.pullConstant f R) w _)

end GeoVolumeTwo.EtaProjection
