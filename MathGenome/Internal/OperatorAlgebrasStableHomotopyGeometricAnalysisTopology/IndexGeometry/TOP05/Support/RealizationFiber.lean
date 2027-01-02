import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealizationFiber
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Batteries.Tactic.OpenPrivate
noncomputable section
open CategoryTheory MonoidalCategory Limits HomotopicalAlgebra
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.RealizationFiber
open TheoriesSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec IndexGeometry.TOP05.Sequential
universe u
set_option maxHeartbeats 250000


section
variable {C H : Type*} [Category* C] [Category* H] [ModelCategory C]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]

/-- Realize a prescribed lift in the localization without changing the base map. -/
lemma strictLift {A B T : C} [IsCofibrant A] [IsFibrant B] [IsFibrant T]
    (p : T ⟶ B) [Fibration p] (f : A ⟶ B) (g : L.obj A ⟶ L.obj T)
    (h : g ≫ L.map p = L.map f) :
    ∃ k : A ⟶ T, k ≫ p = f ∧ L.map k = g := by
  obtain ⟨l,hl⟩ := map_surjective_of_isLocalization L A T g
  have rel : LeftHomotopyRel (l ≫ p) f :=
    (LeftHomotopyRel.iff_map_eq L A B).mpr (by rw [L.map_comp, hl, h])
  obtain ⟨Q,hQ,⟨r⟩⟩ := rel.exists_good_cylinder
  obtain ⟨k,s,hs⟩ := r.covering_homotopy p l rfl
  exact ⟨k, by rw [← s.h₁, Category.assoc, hs, r.h₁],
    ((LeftHomotopyRel.iff_map_eq L A T).mp s.leftHomotopyRel).symm.trans hl⟩
end
section Co
variable {C : Type*} [Category* C] [ModelCategory C] [HasZeroMorphisms C]
  {A B D : C} {i : A ⟶ B} {q : B ⟶ D}

lemma coZero (h : SmashSpec.cofiber i q) : i ≫ q = 0 := by
  obtain ⟨_,_,O,z,f,g,s⟩ := h
  rw [s.w,z.hom_ext g 0,comp_zero]

lemma coDesc (h : SmashSpec.cofiber i q) {T : C} (x : B ⟶ T) (hx : i ≫ x = 0) :
    ∃ v, q ≫ v = x := by
  obtain ⟨_,_,O,z,f,g,s⟩ := h
  have e : i ≫ x = f ≫ (0 : O ⟶ T) := by rw [hx,comp_zero]
  exact ⟨s.desc _ _ e,s.inl_desc ..⟩
omit [HasZeroMorphisms C] in
lemma coCof (h : SmashSpec.cofiber i q) : IsCofibrant D := by
  obtain ⟨_,hi,O,z,f,g,s⟩ := h
  exact (isCofibrant_iff_of_isInitial g z).mpr ((cofibration_iff _).mpr
    ((cofibrations C).of_isPushout s.flip ((cofibration_iff _).mp hi)))

lemma coExists (i : A ⟶ B) (ha : IsCofibrant A) (hi : Cofibration i) :
    ∃ (D : C) (p : B ⟶ D), SmashSpec.cofiber i p :=
  ⟨_,pushout.inl i (0 : A ⟶ ⊥_ C),ha,hi,_,initialIsInitial,_,_,IsPushout.of_hasPushout _ _⟩

end Co
@[instance_reducible] def strictZeros : HasZeroMorphisms Sp.{u} where
  zero X Y := ⟨(show Map X Y from ⟨fun n => ⟨⟨fun _ => (Y.val.level n).point,
    continuous_const⟩,rfl⟩, fun j _ => (Y.property.based j).symm⟩)⟩
  comp_zero := by intros; rfl
  zero_comp := by
    intro X Y Z f
    apply Map.ext
    funext n
    ext x
    exact (show Map Y Z from f).level n |>.point_eq

open private reflectionMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
structure Collapse {A B C : Sp.{u}} (i : A ⟶ B) (p : B ⟶ C) where
  c : convenientMappingCofiber (restriction.map i) ⟶ restriction.obj C
  inc : convenientCofiberInclusion (restriction.map i) ≫ c = restriction.map p
  cyl : ∀ n t x, c.hom.level n
    (reflectionMap _ <|
      coneCylinder ((restriction.map i).hom.level n) (t,x)) =
      ((restriction.obj C).obj.stage n).point
  iso : ∀ j, IsIso (stablePiMap c.hom j)
section Collapse
open LevelSpec LevelModel StableModel
open JointGeometry.SpaceCofibers.Specs

variable {A B D : Sp.{u}} {i : A ⟶ B} {p : B ⟶ D}

def rawRestriction (i : A ⟶ B) :
    restriction.obj (orthCofiber i) ≅ Triangles.raw (restriction.map i) := by
  let idMap : restriction.obj (orthCofiber i) ⟶ Triangles.raw (restriction.map i) :=
    ⟨{ level := fun _ => BasedMap.id _
       commute := by
        intro n t z
        refine Quot.inductionOn z ?_
        rintro (y|⟨u,x⟩) <;> rfl }⟩
  exact ⟨idMap,⟨{ level := fun _ => BasedMap.id _
                  commute := by
                    intro n t z
                    refine Quot.inductionOn z ?_
                    rintro (y|⟨u,x⟩) <;> rfl }⟩,
    seqConcrete.ext (fun _ _ => rfl),seqConcrete.ext (fun _ _ => rfl)⟩

def conePoint {O : Sp.{u}} (z : IsInitial O) (f : O ⟶ D) : orthCofiber f ≅ D := by
  have pt (n : ℕ) (x : O.val.level n) : x = (O.val.level n).point := by
    let := strictZeros.{u}
    exact congrArg (fun g : O ⟶ O => g.level n x) (z.hom_ext (𝟙 O) 0)
  let r : orthCofiber f ⟶ D := {
    level := fun n => ⟨killCone (f.level n) (BasedMap.id _) (fun x => by
      rw [pt n x]; exact (f.level n).point_eq),rfl⟩
    natural := by
      intro m n a x
      refine Quot.inductionOn x ?_
      rintro (y|⟨t,y⟩)
      · rfl
      · exact (D.property.based a).symm }
  refine ⟨r,(orthData f).inc,?_,orthConcrete.ext (fun _ _ => rfl)⟩
  apply orthConcrete.ext
  intro n x
  refine Quot.inductionOn x ?_
  rintro (y|⟨t,y⟩)
  · rfl
  · change (mappingCone (f.level n)).point = coneCylinder (f.level n) (t,y)
    rw [pt n y,coneCylinder_point]

lemma collapseExists (P : Presentation.{u}) (hp : letI := P.model; SmashSpec.cofiber i p) :
    Nonempty (Collapse i p) := by
  let := P.model
  obtain ⟨_,hi,O,z,f,g,sq⟩ := hp
  rw [cofibration_iff, P.cof_eq] at hi
  have weak : orthWeak (orthSquare sq.w).map := by
    have := orthLimits.{u}
    obtain ⟨a,ha,h₀,hh⟩ := liftTrack (U := restriction) orthConcrete orthPowers orthFree
      orthGenerators.some hi (orthData i)
    exact JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
      (restriction.map (orthSquare sq.w).map).hom
      (coneWeak orthConcrete orthPowers sq (orthSquare sq.w) a ha h₀ hh)
  let k := rawRestriction i ≪≫ Triangles.reflCone (restriction.map i)
  let m : restriction.obj (orthCofiber i) ⟶ restriction.obj (orthCofiber g) := restriction.map (orthSquare sq.w).map
  let e := restriction.mapIso (conePoint z g)
  let c := k.inv ≫ m ≫ e.hom
  have eq : k.hom ≫ c = m ≫ e.hom := k.hom_inv_id_assoc _
  refine ⟨⟨c,?_,?_,?_⟩⟩
  · have l : restriction.map (orthData i).inc ≫ k.hom =
        convenientCofiberInclusion (restriction.map i) := seqConcrete.ext (fun _ _ => rfl)
    erw [← l,Category.assoc,eq]
    exact seqConcrete.ext (fun _ _ => rfl)
  · intro n t x
    exact congrArg (fun a : restriction.obj (orthCofiber i) ⟶ restriction.obj D =>
      a.hom.level n (coneCylinder (i.level n) (t,x))) eq
  · intro j
    have : IsIso ((stableGroupFunctor j).map m) := weak j
    change IsIso ((stableGroupFunctor j).map c)
    unfold c
    rw [Functor.map_comp,Functor.map_comp]
    infer_instance

end Collapse
abbrev cf {A B : Sp.{u}} (i : A ⟶ B) := convenientMappingCofiber (restriction.map i)
section Functorial
open JointGeometry.StableExcision.Specs LevelModel
open private cofiberBoundary_natural from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

variable {A B X Y : Sp.{u}} {i : A ⟶ B} {j : X ⟶ Y} {x : A ⟶ X} {y : B ⟶ Y}
  (h : i ≫ y = x ≫ j)

lemma strictSq (w : i ≫ y = x ≫ j) : (restriction.map i).hom ≫ (restriction.map y).hom =
    (restriction.map x).hom ≫ (restriction.map j).hom :=
  congrArg (fun k => k.hom) (show restriction.map i ≫ restriction.map y =
    restriction.map x ≫ restriction.map j by rw [← Functor.map_comp,w,Functor.map_comp])

def rawMap (h : i ≫ y = x ≫ j) : Triangles.raw (restriction.map i) ⟶
    Triangles.raw (restriction.map j) :=
  ⟨cofiberMap (f := (restriction.map i).hom) (f' := (restriction.map j).hom)
    (restriction.map x).hom (restriction.map y).hom
    (congrArg (fun k => k.hom) (show restriction.map i ≫ restriction.map y =
      restriction.map x ≫ restriction.map j by rw [← Functor.map_comp,h,Functor.map_comp]))⟩

def cm (h : i ≫ y = x ≫ j) : cf i ⟶ cf j :=
  (Triangles.reflCone (restriction.map i)).inv ≫ rawMap h ≫
    (Triangles.reflCone (restriction.map j)).hom

lemma cm_boundary : cm h ≫ convenientBoundary (restriction.map j) =
    convenientBoundary (restriction.map i) ≫ convenientSuspendedMap (restriction.map x) := by
  have eq {U V : SequentialSpectrum.{u}} (k : U ⟶ V) :
      (Triangles.reflCone k).hom ≫ convenientBoundary k = Triangles.bd k :=
    ObjectProperty.hom_ext _ (spectrumReflectionDesc_fac _ (F := convenientSuspension U) _)
  apply (cancel_epi (Triangles.reflCone (restriction.map i)).hom).mp
  unfold cm
  erw [← Category.assoc, Iso.hom_inv_id_assoc,Category.assoc,eq,
    ← Category.assoc,eq]
  apply ObjectProperty.hom_ext _
  exact (cofiberBoundary_natural _ _ (strictSq h)).symm

lemma cm_collapse {D E : Sp.{u}} {p : B ⟶ D} {q : Y ⟶ E}
    (a : Collapse i p) (b : Collapse j q) (v : D ⟶ E) (w : p ≫ v = y ≫ q) :
    cm h ≫ b.c = a.c ≫ restriction.map v := by
  apply (cancel_epi (Triangles.reflCone (restriction.map i)).hom).mp
  unfold cm
  erw [← Category.assoc, Iso.hom_inv_id_assoc]
  apply seqConcrete.ext
  intro n z
  refine Quot.inductionOn z ?_
  rintro (d|⟨t,d⟩)
  · have ha := congrArg (fun f : restriction.obj B ⟶ restriction.obj D => f.hom.level n d) a.inc
    have hb := congrArg (fun f : restriction.obj Y ⟶ restriction.obj E =>
      f.hom.level n (y.level n d)) b.inc
    exact hb.trans ((congrArg (fun f : B ⟶ E => f.level n d) w.symm).trans
      (congrArg (v.level n) ha.symm))
  · exact (b.cyl n t (x.level n d)).trans ((v.level n).point_eq.symm.trans
      (congrArg (v.level n) (a.cyl n t d).symm))
end Functorial

section Compare
variable {C H : Type*} [Category* C] [Category* H] [ModelCategory C] (L : C ⥤ H)
    [L.IsLocalization (weakEquivalences C)]

/-- Model an isomorphism of localized arrows by three strict squares.
Only the outer squares require new resolutions. -/
lemma modelSquare {A B X Y : C} (i : A ⟶ B) (j : X ⟶ Y)
    (a : L.obj A ≅ L.obj X) (b : L.obj B ≅ L.obj Y)
    (w : L.map i ≫ b.hom = a.hom ≫ L.map j) :
    ∃ (A' B' X' Y' : C) (s : A' ⟶ B') (t : X' ⟶ Y')
      (p : A' ⟶ A) (q : B' ⟶ B) (r : X ⟶ X') (u : Y ⟶ Y')
      (x : A' ⟶ X') (y : B' ⟶ Y'),
      WeakEquivalence p ∧ WeakEquivalence q ∧ WeakEquivalence r ∧ WeakEquivalence u ∧
      s ≫ q = p ≫ i ∧ j ≫ u = r ≫ t ∧ s ≫ y = x ≫ t ∧
      L.map x = L.map p ≫ a.hom ≫ L.map r ∧ L.map y = L.map q ≫ b.hom ≫ L.map u := by
  obtain ⟨A',hA,p,_,wp⟩ := CofibrantObject.HoCat.exists_resolution A
  obtain ⟨Y',hY,u,_,wu⟩ := FibrantObject.HoCat.exists_resolution Y
  let d := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) (p ≫ i)
  let e := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) (j ≫ u)
  have := (cofibration_iff _).mpr d.hi
  have := (fibration_iff _).mpr e.hp
  have := isFibrant_of_fibration e.p
  have := isCofibrant_of_cofibration d.i
  obtain ⟨x,hx⟩ := map_surjective_of_isLocalization L A' e.Z (L.map p ≫ a.hom ≫ L.map e.i)
  obtain ⟨v,hv⟩ := map_surjective_of_isLocalization L d.Z Y' (L.map d.p ≫ b.hom ≫ L.map u)
  have rel : RightHomotopyRel (d.i ≫ v) (x ≫ e.p) := by
    apply (RightHomotopyRel.iff_map_eq L _ _).mpr
    rw [L.map_comp,L.map_comp,hv,hx,← Category.assoc,← L.map_comp,d.fac,L.map_comp,
      Category.assoc,← Category.assoc (L.map i),w,Category.assoc,Category.assoc,
      Category.assoc,← L.map_comp e.i e.p,e.fac,L.map_comp]
  obtain ⟨T,hT,⟨z⟩⟩ := rel.exists_good_pathObject
  obtain ⟨y,k,hk⟩ := z.homotopy_extension d.i v rfl
  refine ⟨_,_,_,_,d.i,e.p,p,d.p,e.i,u,x,y,wp,(weakEquivalence_iff _).mpr d.hp.2,
    (weakEquivalence_iff _).mpr e.hi.2,wu,d.fac,e.fac.symm,?_,hx,?_⟩
  · rw [← k.h₁,← Category.assoc,hk,z.h₁]
  · exact ((RightHomotopyRel.iff_map_eq L d.Z Y').mp k.rightHomotopyRel).symm.trans hv

end Compare

lemma localZero {C H : Type*} [Category* C] [Category* H] [ModelCategory C]
    [HasZeroMorphisms C] [HasZeroMorphisms H] (J : C ⥤ H)
    [J.IsLocalization (weakEquivalences C)] (X Y : C) :
    J.map (0 : X ⟶ Y) = 0 := by
  obtain ⟨U,hu,_⟩ := CofibrantObject.HoCat.exists_resolution X
  obtain ⟨V,hv,_⟩ := FibrantObject.HoCat.exists_resolution Y
  obtain ⟨m,hm⟩ := map_surjective_of_isLocalization J U V 0
  have h := J.map_comp (0 : X ⟶ U) (m ≫ (0 : V ⟶ Y))
  rwa [zero_comp,J.map_comp,hm,zero_comp,comp_zero] at h

open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open TriangleSpec (L)
abbrev J := restriction.{u} ⋙ L

lemma loc (P : Presentation.{u}) : letI := P.model
    J.IsLocalization (weakEquivalences Sp.{u}) := by
  let := P.model
  rw [P.weak_eq]
  exact Functor.IsLocalization.of_equivalence_target orthQ _ _ P.comparison.symm P.restricts.some

lemma detectsSeq {A B : SequentialSpectrum.{u}} (f : A ⟶ B)
    (hf : IsIso (L.map f)) : stableEquivalences f := by
  intro j
  let e := Triangles.πfac.{u} j
  have h : IsIso ((L ⋙ Triangles.P j).map f) :=
    inferInstanceAs (IsIso ((Triangles.P j).map (L.map f)))
  change IsIso ((stableGroupFunctor j).map f)
  have eq : (stableGroupFunctor j).map f =
      e.inv.app A ≫ (L ⋙ Triangles.P j).map f ≫ e.hom.app B := by
    erw [e.hom.naturality, Iso.inv_hom_id_assoc (e.app A)]
  rw [eq]
  infer_instance


structure Shift where
  S : stableCategory.{u} ≌ stableCategory.{u}
  α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor

namespace Shift
variable (s : Shift.{u})
abbrev R := s.S.functor
def app (A : SequentialSpectrum.{u}) : L.obj (convenientSuspension A) ≅ s.R.obj (L.obj A) := s.α.app A
def δ {A B : SequentialSpectrum.{u}} (i : A ⟶ B) :=
  L.map (convenientBoundary i) ≫ (s.app A).hom

lemma nat {A B : SequentialSpectrum.{u}} (f : A ⟶ B) :
    L.map (convenientSuspendedMap f) ≫ (s.app B).hom =
    (s.app A).hom ≫ s.R.map (L.map f) := s.α.hom.naturality f

lemma compareStrict {A B X Y : SequentialSpectrum.{u}}
    {i : A ⟶ B} {j : X ⟶ Y} {x : A ⟶ X} {y : B ⟶ Y} (w : i ≫ y = x ≫ j)
    (hx : stableEquivalences x) (hy : stableEquivalences y) :
    ∃ c : L.obj (convenientMappingCofiber i) ≅ L.obj (convenientMappingCofiber j),
      s.δ i ≫ s.R.map (L.map x) = c.hom ≫ s.δ j := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  obtain ⟨c,hc,_,l⟩ := Triangles.coneMapExists x y w
  have : IsIso (L.map c) := stableEquivalences.Q_inverts _ (hc hx hy)
  refine ⟨asIso (L.map c),?_⟩
  unfold δ
  rw [Category.assoc,← s.nat,← L.map_comp_assoc,l,L.map_comp,Category.assoc]
  rfl

lemma compareCone {A B X Y : SequentialSpectrum.{u}}
    {i : A ⟶ B} {j : X ⟶ Y} (a : L.obj A ≅ L.obj X)
    (b : L.obj B ≅ L.obj Y)
    (w : L.map i ≫ b.hom = a.hom ≫ L.map j) :
    ∃ c : L.obj (convenientMappingCofiber i) ≅ L.obj (convenientMappingCofiber j),
      s.δ i ≫ s.R.map a.hom = c.hom ≫ s.δ j := by
  obtain ⟨_,_,_,_,_,_,_,_,M,hw,_,_,hl⟩ := StableModel.both.{u}.1
  let := M
  have : L.IsLocalization (weakEquivalences SequentialSpectrum.{u}) :=
    hl
  obtain ⟨_,_,_,_,s₁,t,p,q,r,u,x,y,wp,wq,wr,wu,h₁,h₂,h₃,hx,hy⟩ :=
    modelSquare L i j a b w
  have inv {U V : SequentialSpectrum.{u}} {f : U ⟶ V} (h : WeakEquivalence f) :
      IsIso (L.map f) := Localization.inverts L _ _ ((weakEquivalence_iff _).mp h)
  have := inv wp
  have := inv wq
  have := inv wr
  have := inv wu
  obtain ⟨l,hl⟩ := s.compareStrict h₁ (detectsSeq p inferInstance) (detectsSeq q inferInstance)
  obtain ⟨m,hm⟩ := s.compareStrict h₂ (detectsSeq r inferInstance) (detectsSeq u inferInstance)
  obtain ⟨v,hv⟩ := s.compareStrict h₃ (detectsSeq x (by rw [hx]; infer_instance))
    (detectsSeq y (by rw [hy]; infer_instance))
  refine ⟨l.symm ≪≫ v ≪≫ m.symm,?_⟩
  apply (cancel_epi l.hom).mp
  apply (cancel_mono (s.R.map (L.map r))).mp
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc,
    hm,Iso.inv_hom_id_assoc]
  rw [← Category.assoc,← hl,Category.assoc,← s.R.map_comp,← s.R.map_comp,
    ← hx,hv]

open JointGeometry.StableExcision JointGeometry.StableExcision.Specs
open Triangles (raw inc bd collapse reflCone reverse)
open private reverseSuspendedSpectrum_isIso from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

lemma rotate {A B : SequentialSpectrum.{u}} (f : A ⟶ B) :
    ∃ k : L.obj (convenientMappingCofiber (Triangles.inc f)) ≅ s.R.obj (L.obj A),
      s.δ (Triangles.inc f) = k.hom ≫ s.R.map (L.map f) := by
  have hc : IsIso (L.map (collapse f)) :=
    convenientStableEquivalence.Q_inverts _ (cofiberOfInclusion_stableEquivalence f.hom)
  let r := Triangles.liftIso (A := convenientSuspension A) (B := convenientSuspension A)
    (reverse A).hom (reverseSuspendedSpectrum_isIso A.obj)
  let k := (L.mapIso (reflCone (Triangles.inc f))).symm ≪≫ asIso (L.map (collapse f)) ≪≫
    L.mapIso r ≪≫ s.app A
  have h : (reflCone (Triangles.inc f)).hom ≫ convenientBoundary (Triangles.inc f) = bd (Triangles.inc f) :=
    ObjectProperty.hom_ext _ (spectrumReflectionDesc_fac _ (F := convenientSuspension B) _)
  have rot : L.map (bd (Triangles.inc f)) =
      L.map (collapse f) ≫ L.map (reverse A) ≫ L.map (convenientSuspendedMap f) := by
    rw [← L.map_comp, ← L.map_comp]
    exact JointGeometry.StableModels.localized_maps_eq_of_homotopy (Triangles.rotation f)
  refine ⟨k,?_⟩
  apply (cancel_epi (L.mapIso (reflCone (Triangles.inc f))).hom).mp
  simp only [δ,k,Iso.trans_hom,Category.assoc,Iso.symm_hom,Iso.hom_inv_id_assoc]
  change L.map (reflCone (Triangles.inc f)).hom ≫ L.map _ ≫ _ =
    L.map (collapse f) ≫ L.map (reverse A) ≫ (s.app A).hom ≫ _
  rw [← L.map_comp_assoc,h,rot,Category.assoc,Category.assoc,s.nat]

include s in
/-- Compare the cones of the two inclusions. Rotation identifies their
boundary maps with the suspended first arrows up to isomorphism.
Full faithfulness of suspension recovers the desired first square. -/
lemma recover {A B X Y : SequentialSpectrum.{u}} (i : A ⟶ B) (j : X ⟶ Y)
    (b : L.obj B ≅ L.obj Y)
    (c : L.obj (convenientMappingCofiber i) ≅ L.obj (convenientMappingCofiber j))
    (w : L.map (convenientCofiberInclusion i) ≫ c.hom =
      b.hom ≫ L.map (convenientCofiberInclusion j)) :
    ∃ a : L.obj A ≅ L.obj X, L.map i ≫ b.hom = a.hom ≫ L.map j := by
  let d := L.mapIso (reflCone i) ≪≫ c ≪≫ (L.mapIso (reflCone j)).symm
  have h : L.map (Triangles.inc i) ≫ d.hom = b.hom ≫ L.map (Triangles.inc j) := by
    apply (cancel_mono (L.mapIso (reflCone j)).hom).mp
    simp only [d,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [Functor.mapIso_hom,Functor.mapIso_hom,← L.map_comp_assoc,← L.map_comp]
    exact w
  obtain ⟨e,he⟩ := s.compareCone b d h
  obtain ⟨l,hl⟩ := s.rotate i
  obtain ⟨m,hm⟩ := s.rotate j
  let a := s.R.preimageIso (l.symm ≪≫ e ≪≫ m)
  refine ⟨a,s.R.map_injective ?_⟩
  apply (cancel_epi l.hom).mp
  rw [hl,hm,Category.assoc] at he
  simp only [a,Functor.map_comp,Functor.preimageIso_hom,Functor.map_preimage,
    Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  simpa only [Category.assoc] using he

variable [Preadditive (stableCategory.{u})]
variable {A B C : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C}

def iso (a : Collapse i q) : L.obj (cf i) ≅ J.obj C := by
  have : IsIso (L.map a.c) := stableEquivalences.Q_inverts _ a.iso
  exact @asIso _ _ _ _ (L.map a.c) this

def boundary (a : Collapse i q) : J.obj C ⟶ s.R.obj (J.obj A) :=
  (iso a).inv ≫ s.δ (restriction.map i)

omit [Preadditive (stableCategory.{u})] in
lemma natural {X Y Z : Sp.{u}} {j : X ⟶ Y} {p : Y ⟶ Z}
    (a : Collapse i q) (b : Collapse j p) {x : A ⟶ X} {y : B ⟶ Y} {z : C ⟶ Z}
    (h : i ≫ y = x ≫ j) (w : q ≫ z = y ≫ p) :
    J.map z ≫ s.boundary b = s.boundary a ≫ s.R.map (J.map x) := by
  have e : (iso a).hom ≫ J.map z = L.map (cm h) ≫ (iso b).hom :=
    (L.map_comp _ _).symm.trans ((congrArg L.map (cm_collapse h a b z w).symm).trans
      (L.map_comp _ _))
  apply (cancel_epi (iso a).hom).mp
  unfold boundary δ
  erw [← Category.assoc,e,Category.assoc,Iso.hom_inv_id_assoc,Category.assoc (iso a).inv,
    Iso.hom_inv_id_assoc,← L.map_comp_assoc,cm_boundary h,L.map_comp,Category.assoc,
    Category.assoc,s.nat]
  rfl

lemma endZero {X Y Z : stableCategory.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] :
    f ≫ g = 0 ↔ f = 0 := by
  exact ⟨fun h => (cancel_mono g).mp (by erw [h,zero_comp]),fun h => by erw [h,zero_comp]⟩

lemma exactPair (a : Collapse i q) (T : stableCategory.{u}) :
    Function.Exact (fun x : T ⟶ J.obj B => x ≫ J.map q)
      (fun y : T ⟶ J.obj C => y ≫ s.boundary a) ∧
    Function.Exact (fun y : T ⟶ J.obj C => y ≫ s.boundary a)
      (fun z : T ⟶ s.R.obj (J.obj A) => z ≫ s.R.map (J.map i)) := by
  let f := restriction.map i
  have l : L.map (convenientCofiberInclusion f) ≫ (iso a).hom = J.map q :=
    (L.map_comp _ _).symm.trans (congrArg L.map a.inc)
  have e := (Triangles.exactness (inferInstance : Preadditive (stableCategory.{u})) f).2
  let α := s.app (restriction.obj A)
  let β := s.app (restriction.obj B)
  constructor
  · intro y
    change y ≫ (iso a).inv ≫ L.map (convenientBoundary f) ≫ α.hom = 0 ↔
      ∃ x, x ≫ J.map q = y
    erw [← Category.assoc _ _ α.hom,← Category.assoc _ _ α.hom,endZero]
    simp only [← Category.assoc]
    constructor
    · intro h
      obtain ⟨x,hx⟩ := ((e.1 T).2 (y ≫ (iso a).inv)).mp h
      change x ≫ L.map (convenientCofiberInclusion f) = _ at hx
      exact ⟨x,by erw [← l,← Category.assoc,hx,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩
    · rintro ⟨x,rfl⟩
      erw [← l,Category.assoc x _ (iso a).inv,Category.assoc _ (iso a).hom,Iso.hom_inv_id,Category.comp_id]
      exact ((e.1 T).2 _).mpr ⟨x,rfl⟩
  · intro z
    change z ≫ s.R.map (L.map f) = 0 ↔
      ∃ y, y ≫ (iso a).inv ≫ L.map (convenientBoundary f) ≫ α.hom = z
    have eq : α.inv ≫ L.map (convenientSuspendedMap f) ≫ β.hom = s.R.map (L.map f) := by
      erw [show L.map _ ≫ β.hom = α.hom ≫ _ from s.nat f,Iso.inv_hom_id_assoc]
    erw [← eq,← Category.assoc,← Category.assoc,endZero]
    constructor
    · intro h
      obtain ⟨x,hx⟩ := ((e.2 T).2 (z ≫ α.inv)).mp h
      change x ≫ L.map (convenientBoundary f) = _ at hx
      exact ⟨x ≫ (iso a).hom,by erw [Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,
        hx,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩
    · rintro ⟨y,rfl⟩
      apply ((e.2 T).2 _).mpr
      exact ⟨y ≫ (iso a).inv,by erw [Category.assoc,Category.assoc,Category.assoc, Iso.hom_inv_id,Category.comp_id]; exact Category.assoc _ _ _⟩
end Shift

section Fiber
variable {D H : Type*} [Category* D] [Category* H] [ModelCategory D]
    [HasZeroMorphisms D] [HasZeroMorphisms H] (K : D ⥤ H)
    [K.IsLocalization (weakEquivalences D)]
    {F Y Z T V : D} {j : F ⟶ Y} {p : Y ⟶ Z}

lemma fibZero (h : SmashSpec.fiber j p) : j ≫ p = 0 := by
  obtain ⟨_,_,_,z,f,g,s⟩ := h
  rw [s.w,z.hom_ext f 0,zero_comp]

lemma fibLift (h : SmashSpec.fiber j p) (x : T ⟶ Y) (e : x ≫ p = 0) :
    ∃ t, t ≫ j = x := by
  obtain ⟨_,_,O,z,f,g,s⟩ := h
  have w : x ≫ p = (0 : T ⟶ O) ≫ g := by rw [zero_comp,e]
  exact ⟨s.lift _ _ w,s.lift_fst ..⟩

omit [HasZeroMorphisms D] in
lemma fibFibrant (h : SmashSpec.fiber j p) : IsFibrant F := by
  obtain ⟨_,hp,O,z,f,g,s⟩ := h
  exact (isFibrant_iff_of_isTerminal f z).mpr ((fibration_iff _).mpr
    ((fibrations D).of_isPullback s ((fibration_iff _).mp hp)))

lemma fibExact (h : SmashSpec.fiber j p) [IsCofibrant T] (x : K.obj T ⟶ K.obj Y)
    (e : x ≫ K.map p = 0) : ∃ t, t ≫ K.map j = x := by
  have := h.1
  have := h.2.1
  have := isFibrant_of_fibration p
  obtain ⟨v,hv,l⟩ := strictLift K p 0 x (e.trans (localZero K _ _).symm)
  obtain ⟨t,ht⟩ := fibLift h v hv
  exact ⟨K.map t,by rw [← K.map_comp,ht,l]⟩

/-- Two lifts over a contractible source are homotopic over the base.
Restrict this homotopy along l. When the second restriction is zero,
the first one vanishes even as a map into the strict fiber. -/
lemma fibNull (h : SmashSpec.fiber j p) [IsCofibrant V]
    (hv : WeakEquivalence (initial.to V)) {l : T ⟶ V} {x : T ⟶ F} {y y' : V ⟶ Y}
    (w : l ≫ y = x ≫ j) (w' : l ≫ y' = 0) (e : y ≫ p = y' ≫ p) :
    K.map x = 0 := by
  have hp := h.2.1
  have hv' := (isCofibrant_iff V).mp inferInstance
  have hin : WeakEquivalence (coprod.inl : V ⟶ V ⨿ V) := by
    apply (weakEquivalence_iff _).mpr
    exact ((trivialCofibrations D).of_isPushout
      (IsPushout.of_isColimit_binaryCofan_of_isInitial
        (colimit.isColimit (pair V V)) initialIsInitial).flip
      ⟨(cofibration_iff _).mp hv',(weakEquivalence_iff _).mp hv⟩).2
  obtain ⟨Q,hQ⟩ := Cylinder.exists_very_good V
  have hi : WeakEquivalence Q.i := weakEquivalence_of_precomp_of_fac Q.inl_i
  have sq : CommSq (coprod.desc y y') Q.i p (Q.π ≫ y ≫ p) := by
    constructor
    ext <;> simp [e]
  obtain ⟨W,hW⟩ := Cylinder.exists_very_good T
  have sq' : CommSq (coprod.desc (l ≫ Q.i₀) (l ≫ Q.i₁)) W.i Q.π (W.π ≫ l) := by
    constructor
    ext <;> simp
  have k : (sq'.lift ≫ sq.lift) ≫ p = 0 := by
    rw [Category.assoc,sq.fac_right,← Category.assoc,sq'.fac_right,Category.assoc,
      ← Category.assoc l,w,Category.assoc,fibZero h,comp_zero,comp_zero]
  obtain ⟨v,hv⟩ := fibLift h _ k
  have mono : Mono j := by
    obtain ⟨_,_,O,z,f,g,s⟩ := h
    exact ⟨fun _ _ e => s.hom_ext e (z.hom_ext _ _)⟩
  have a : W.i₀ ≫ v = x := by
    apply (cancel_mono j).mp
    rw [Category.assoc,hv,← W.inl_i,Category.assoc,← Category.assoc W.i,
      sq'.fac_left,coprod.inl_desc_assoc,Category.assoc,← Q.inl_i,Category.assoc,
      sq.fac_left,coprod.inl_desc,w]
  have b : W.i₁ ≫ v = 0 := by
    apply (cancel_mono j).mp
    rw [Category.assoc,hv,← W.inr_i,Category.assoc,← Category.assoc W.i,
      sq'.fac_left,coprod.inr_desc_assoc,Category.assoc,← Q.inr_i,Category.assoc,
      sq.fac_left,coprod.inr_desc,w',zero_comp]
  have : IsIso (K.map W.π) := Localization.inverts K _ _ ((weakEquivalence_iff _).mp inferInstance)
  have eq : K.map W.i₀ = K.map W.i₁ := by
    apply (cancel_mono (K.map W.π)).mp
    rw [← K.map_comp,← K.map_comp,W.i₀_π,W.i₁_π]
  rw [← a,K.map_comp,eq,← K.map_comp,b,localZero]
end Fiber

section
variable {D H : Type*} [Category* D] [Category* H] [ModelCategory D]
    [HasZeroMorphisms D] [HasZeroMorphisms H] (K : D ⥤ H)
    [K.IsLocalization (weakEquivalences D)]
    {T V U A B C F Y Z : D} {l : T ⟶ V} {r : V ⟶ U}
    {i : A ⟶ B} {q : B ⟶ C} {j : F ⟶ Y} {p : Y ⟶ Z}

omit [HasZeroMorphisms D] [HasZeroMorphisms H] in
lemma invert {X Y : D} {f : X ⟶ Y} (w : weakEquivalences D f) : IsIso (K.map f) :=
  Localization.inverts K _ _ w

lemma viaCone (hl : SmashSpec.cofiber l r) (hv : IsZero (K.obj V))
    (h : SmashSpec.fiber j p) (hi : SmashSpec.cofiber i q)
    (a : A ⟶ F) (b : B ⟶ Y) (ha : trivialFibrations D a) (hb : trivialFibrations D b)
    (w : i ≫ b = a ≫ j) (c : C ⟶ Z) (hc : q ≫ c = b ≫ p) (z : K.obj U ⟶ K.obj Z) :
    ∃ x, x ≫ K.map c = z := by
  have := h.1
  have := h.2.1
  have := isFibrant_of_fibration p
  have := hl.1
  have := hl.2.1
  have := isCofibrant_of_cofibration l
  have := coCof hl
  obtain ⟨v,hv'⟩ := map_surjective_of_isLocalization K U Z z
  obtain ⟨y,hy,_⟩ := strictLift K p (r ≫ v) 0 (hv.eq_of_src _ _)
  obtain ⟨t,ht⟩ := fibLift h (l ≫ y) (by
    rw [Category.assoc,hy,← Category.assoc,coZero hl,zero_comp])
  have := (fibration_iff _).mpr ha.1
  have := (weakEquivalence_iff _).mpr ha.2
  have := (fibration_iff _).mpr hb.1
  have := (weakEquivalence_iff _).mpr hb.2
  have u : CommSq (initial.to A) (initial.to T) a t := ⟨initialIsInitial.hom_ext _ _⟩
  have d : CommSq (u.lift ≫ i) l b y := ⟨by
    rw [Category.assoc,w,← Category.assoc,u.fac_right,ht]⟩
  obtain ⟨x,hx⟩ := coDesc hl (d.lift ≫ q) (by
    rw [← Category.assoc,d.fac_left,Category.assoc,coZero hi,comp_zero])
  have ep : Epi r := by
    obtain ⟨_,_,_,e,_,_,s⟩ := hl
    exact ⟨fun _ _ e' => s.hom_ext e' (e.hom_ext _ _)⟩
  have eq : x ≫ c = v := by
    apply (cancel_epi r).mp
    rw [← Category.assoc,hx,Category.assoc,hc,← Category.assoc,d.fac_right,hy]
  exact ⟨K.map x,by rw [← K.map_comp,eq,hv']⟩

lemma extendZero (hl : SmashSpec.cofiber l r)
    [IsFibrant B] (t : T ⟶ B) (ht : K.map t = 0) :
    ∃ y : V ⟶ B, l ≫ y = t := by
  have := hl.2.1
  have := hl.1
  have rel : RightHomotopyRel (l ≫ (0 : V ⟶ B)) t :=
    (RightHomotopyRel.iff_map_eq K T B).mpr (by rw [ht,comp_zero,localZero])
  obtain ⟨W,hW,⟨u⟩⟩ := rel.exists_good_pathObject
  obtain ⟨y,k,hk⟩ := u.homotopy_extension l 0 rfl
  exact ⟨y,by rw [← k.h₁,← Category.assoc,hk,u.h₁]⟩

lemma zeroCone [IsCofibrant T] :
    ∃ (V U : D) (l : T ⟶ V) (r : V ⟶ U), SmashSpec.cofiber l r ∧
      WeakEquivalence (initial.to V) ∧ IsZero (K.obj V) := by
  let d := MorphismProperty.factorizationData (cofibrations D) (trivialFibrations D)
    (0 : T ⟶ ⊥_ D)
  obtain ⟨U,r,hr⟩ := coExists d.i inferInstance ((cofibration_iff _).mpr d.hi)
  have := (weakEquivalence_iff _).mpr d.hp.2
  have w : WeakEquivalence (initial.to d.Z) :=
    weakEquivalence_of_postcomp_of_fac (initialIsInitial.hom_ext (initial.to d.Z ≫ d.p) (𝟙 _))
  have := invert K d.hp.2
  refine ⟨_,_,_,_,hr,w,IsZero.of_iso ?_ (asIso (K.map d.p))⟩
  rw [IsZero.iff_id_eq_zero,← K.map_id,initialIsInitial.hom_ext (𝟙 _) 0,localZero]
end

namespace Shift
variable (s : Shift.{u}) [Preadditive (stableCategory.{u})]
  [ModelCategory Sp.{u}] [J.{u}.IsLocalization (weakEquivalences Sp.{u})]
  {T V U A B C F Y Z : Sp.{u}} {l : T ⟶ V} {r : V ⟶ U}
  {i : A ⟶ B} {q : B ⟶ C} {j : F ⟶ Y} {p : Y ⟶ Z}
attribute [local instance] strictZeros

include s in
omit [J.IsLocalization (weakEquivalences Sp.{u})] in
lemma test (hv : IsZero (J.obj V))
    (d : Collapse l r) : IsIso (s.boundary d) := by
  apply isIso_of_yoneda_map_bijective
  intro X
  obtain ⟨h,k⟩ := s.exactPair d X
  constructor
  · intro x y eq
    obtain ⟨a,ha⟩ := (h (x-y)).mp (by
      change (x-y) ≫ s.boundary d = 0
      rw [Preadditive.sub_comp,sub_eq_zero]; exact eq)
    apply sub_eq_zero.mp
    rw [← ha,hv.eq_of_tgt a 0]
    exact zero_comp
  · intro x
    exact (k x).mp ((s.R.map_isZero hv).eq_of_tgt _ _)

include s in
lemma tests (models : ∀ {A B C : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C},
    SmashSpec.cofiber i q → Nonempty (Collapse i q)) (X : stableCategory.{u}) :
    ∃ (T V U : Sp.{u}) (l : T ⟶ V) (r : V ⟶ U) (_ : Collapse l r),
      SmashSpec.cofiber l r ∧ WeakEquivalence (initial.to V) ∧ IsZero (J.obj V) ∧
      Nonempty (J.obj U ≅ X) := by
  have := Localization.essSurj J (weakEquivalences Sp.{u})
  let D := s.R.objPreimage X
  obtain ⟨T,hT,a,_,ha⟩ := CofibrantObject.HoCat.exists_resolution (J.objPreimage D)
  have := invert J ((weakEquivalence_iff _).mp ha)
  obtain ⟨V,U,l,r,hl,w,hv⟩ := zeroCone J (T := T)
  obtain ⟨d⟩ := models hl
  have := s.test hv d
  exact ⟨T,V,U,l,r,d,hl,w,hv,⟨asIso (s.boundary d) ≪≫
    s.R.mapIso (asIso (J.map a) ≪≫ J.objObjPreimageIso D) ≪≫ s.R.objObjPreimageIso X⟩⟩

include s in
/-- Lift the boundary of x to a strict square out of a cone. Its quotient
differs from x by a map through B, so its composite into Z lifts through Y.
The two lifts on the cone then give a null map to F by fibNull.
This kills the boundary, reducing the claim to exactness at Y. -/
lemma kernel (hl : SmashSpec.cofiber l r) (wv : WeakEquivalence (initial.to V))
    (hv : IsZero (J.obj V)) (d : Collapse l r)
    (h : SmashSpec.fiber j p) (hi : SmashSpec.cofiber i q) (e : Collapse i q)
    (a : A ⟶ F) (b : B ⟶ Y) (ha : trivialFibrations Sp a) (hb : trivialFibrations Sp b)
    (w : i ≫ b = a ≫ j) (c : C ⟶ Z) (hc : q ≫ c = b ≫ p)
    (x : J.obj U ⟶ J.obj C) (hx : x ≫ J.map c = 0) : x = 0 := by
  have := h.1
  have := h.2.1
  have := isFibrant_of_fibration p
  have := fibFibrant h
  have := (fibration_iff _).mpr ha.1
  have := (fibration_iff _).mpr hb.1
  have := isFibrant_of_fibration a
  have := isFibrant_of_fibration b
  have := invert J ha.2
  have := invert J hb.2
  have := hl.1
  have := hl.2.1
  have := isCofibrant_of_cofibration l
  have := coCof hl
  have := s.test hv d
  obtain ⟨ex,ex'⟩ := s.exactPair e (J.obj U)
  obtain ⟨t,ht⟩ := s.R.map_surjective (inv (s.boundary d) ≫ x ≫ s.boundary e)
  obtain ⟨u,hu⟩ := map_surjective_of_isLocalization J T A t
  have he : (x ≫ s.boundary e) ≫ s.R.map (J.map i) = 0 := (ex' _).mpr ⟨x,rfl⟩
  have hz : J.map (u ≫ i) = 0 := by
    apply s.R.map_injective
    rw [J.map_comp,hu,s.R.map_comp,ht,Functor.map_zero,Category.assoc,he,comp_zero]
  obtain ⟨v,hv'⟩ := extendZero J hl _ hz
  obtain ⟨z,hz'⟩ := coDesc hl (v ≫ q) (by
    rw [← Category.assoc,hv',Category.assoc,coZero hi,comp_zero])
  have eq := s.natural d e hv' hz'
  rw [hu,ht,IsIso.hom_inv_id_assoc] at eq
  obtain ⟨m,hm⟩ := (ex (J.map z - x)).mp (by
    change (J.map z - x) ≫ s.boundary e = 0
    rw [Preadditive.sub_comp,eq,sub_self])
  change m ≫ J.map q = J.map z - x at hm
  have comm : J.map q ≫ J.map c = J.map b ≫ J.map p := by
    rw [← J.map_comp,hc,J.map_comp]
  obtain ⟨y,hy,_⟩ := strictLift J p (z ≫ c) (m ≫ J.map b) (by
    rw [Category.assoc,← comm,← Category.assoc,hm,Preadditive.sub_comp,hx,sub_zero,J.map_comp])
  have zero : J.map (u ≫ a) = 0 :=
    fibNull J h wv (l := l) (y := v ≫ b) (y' := r ≫ y)
      (by rw [← Category.assoc,hv',Category.assoc,w,Category.assoc])
      (by rw [← Category.assoc,coZero hl,zero_comp])
      (by rw [Category.assoc,← hc,← Category.assoc,← hz',Category.assoc,Category.assoc,hy])
  rw [J.map_comp,hu] at zero
  have zt : t = 0 := (cancel_mono (J.map a)).mp (by rw [zero,zero_comp])
  rw [zt,Functor.map_zero] at ht
  obtain ⟨n,hn⟩ := (ex x).mp (by
    change x ≫ s.boundary e = 0
    apply (cancel_epi (inv (s.boundary d))).mp
    rw [← ht,comp_zero])
  change n ≫ J.map q = x at hn
  obtain ⟨g,hg⟩ := fibExact J h (n ≫ J.map b) (by
    rw [Category.assoc,← comm,← Category.assoc,hn,hx])
  have fac : (g ≫ inv (J.map a)) ≫ J.map i = n := by
    apply (cancel_mono (J.map b)).mp
    rw [Category.assoc,← J.map_comp,w,J.map_comp,Category.assoc,IsIso.inv_hom_id_assoc,hg]
  rw [← hn,← fac,Category.assoc,← J.map_comp,coZero hi,localZero,comp_zero]
end Shift

/-- The strict descent of the composite into the base of the fibration
is a stable equivalence. Test it on suspensions of cofibrant objects. -/
theorem quotient : RealizationFiberSpec.quotient.{u} := by
  intro P
  let := P.model
  let := strictZeros.{u}
  have := loc P
  obtain ⟨M,_⟩ := Triangles.additive.{u}
  let := M
  obtain ⟨S,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{u}
  let s : Shift.{u} := ⟨S,α⟩
  intro F Y Z A B C j p i q h hi a b ha hb w
  obtain ⟨c,hc⟩ := coDesc hi (b ≫ p) (by
    rw [← Category.assoc,w,Category.assoc,fibZero h,comp_zero])
  refine ⟨c,hc,detectsSeq (restriction.map c) ?_⟩
  change IsIso (J.map c)
  obtain ⟨e⟩ := collapseExists P hi
  apply isIso_of_yoneda_map_bijective
  intro X
  obtain ⟨T,V,U,l,r,d,hl,wv,hv,⟨k⟩⟩ := s.tests (fun h => collapseExists P h) X
  constructor
  · intro x y eq
    apply (cancel_epi k.hom).mp
    apply sub_eq_zero.mp
    apply s.kernel hl wv hv d h hi e a b ha hb w c hc
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc,sub_eq_zero]
    exact congrArg (k.hom ≫ ·) eq
  · intro z
    obtain ⟨x,hx⟩ := viaCone J hl hv h hi a b ha hb w c hc (k.hom ≫ z)
    exact ⟨k.inv ≫ x,by dsimp only; rw [Category.assoc,hx,k.inv_hom_id_assoc]⟩

def restrictIso (P : Presentation.{u}) : orthQ ≅ J ⋙ P.comparison.functor :=
  (Functor.rightUnitor orthQ).symm ≪≫
    Functor.isoWhiskerLeft orthQ P.comparison.counitIso.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight P.restricts.some P.comparison.functor

lemma recoverImage {D H : Type*} [Category* D] [Category* H]
    (K : D ⥤ H) [K.Full] [K.Faithful]
    {A B C X Y Z : D} (i : A ⟶ B) (q : B ⟶ C) (j : X ⟶ Y) (p : Y ⟶ Z)
    (h : ∀ (b : B ≅ Y) (c : C ≅ Z), q ≫ c.hom = b.hom ≫ p →
      ∃ a : A ≅ X, i ≫ b.hom = a.hom ≫ j)
    (b : K.obj B ≅ K.obj Y) (c : K.obj C ≅ K.obj Z)
    (w : K.map q ≫ c.hom = b.hom ≫ K.map p) :
    ∃ a : K.obj A ≅ K.obj X, K.map i ≫ b.hom = a.hom ≫ K.map j := by
  obtain ⟨a,ha⟩ := h (K.preimageIso b) (K.preimageIso c) (K.map_injective (by
    simp only [Functor.map_comp,Functor.preimageIso_hom,Functor.map_preimage,w]))
  refine ⟨K.mapIso a,?_⟩
  simpa only [Functor.map_comp,Functor.preimageIso_hom,Functor.map_preimage,
    Functor.mapIso_hom] using congrArg K.map ha

abbrev seq (P : Presentation.{u}) := localizeSpectrum ⋙ P.comparison.functor

lemma coTriangle (P : Presentation.{u}) {A B C : Sp.{u}} {i : A ⟶ B} {p : B ⟶ C}
    (hp : letI := P.model; SmashSpec.cofiber i p) :
    AdamsSpec.Triangle P (orthQ.map i) (orthQ.map p) := by
  obtain ⟨c⟩ := collapseExists P hp
  let e := restrictIso P
  have : IsIso (localizeSpectrum.map c.c) :=
    stableEquivalences.Q_inverts _ c.iso
  have : IsIso ((seq P).map c.c) := by
    change IsIso (P.comparison.functor.map (localizeSpectrum.map c.c))
    infer_instance
  refine ⟨_,_,restriction.map i,e.app _,e.app _,
    e.app _ ≪≫ (asIso ((seq P).map c.c)).symm,e.hom.naturality i,?_⟩
  change orthQ.map p ≫ e.hom.app _ ≫ inv ((seq P).map c.c) = _
  erw [← Category.assoc,e.hom.naturality]
  change (e.hom.app _ ≫ (seq P).map (restriction.map p)) ≫ _ = _
  rw [← c.inc,Functor.map_comp,Category.assoc,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  rfl

lemma matchFiber {P : Presentation.{u}} {A B C X Y Z : Ho.{u}}
    {i : A ⟶ B} {q : B ⟶ C} {j : X ⟶ Y} {p : Y ⟶ Z}
    (h : AdamsSpec.Triangle P i q) (h' : AdamsSpec.Triangle P j p)
    (b : B ≅ Y) (c : C ≅ Z) (w : q ≫ c.hom = b.hom ≫ p) :
    ∃ a : A ≅ X, i ≫ b.hom = a.hom ≫ j := by
  obtain ⟨U,V,f,x,y,z,l,r⟩ := h
  obtain ⟨U',V',g,x',y',z',l',r'⟩ := h'
  have e : (seq P).map (convenientCofiberInclusion f) ≫ (z.symm ≪≫ c ≪≫ z').hom =
      (y.symm ≪≫ b ≪≫ y').hom ≫ (seq P).map (convenientCofiberInclusion g) := by
    apply (cancel_epi y.hom).mp
    simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
    rw [← Category.assoc,← r,Category.assoc,z.hom_inv_id_assoc,← Category.assoc,w,
      Category.assoc,r']
  obtain ⟨S,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{u}
  let s : Shift.{u} := ⟨S,α⟩
  obtain ⟨k,hk⟩ := recoverImage P.comparison.functor (L.map f)
    (L.map (convenientCofiberInclusion f)) (L.map g)
    (L.map (convenientCofiberInclusion g)) (s.recover f g) _ _ e
  change (seq P).map f ≫ (y.symm ≪≫ b ≪≫ y').hom = k.hom ≫ (seq P).map g at hk
  refine ⟨x ≪≫ k ≪≫ x'.symm,?_⟩
  apply (cancel_mono y'.hom).mp
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,l',Iso.inv_hom_id_assoc]
  rw [← hk,← Category.assoc x.hom,l.symm,Category.assoc]
  simp

/-- Identify the first map of a strict fiber sequence with the prescribed
first arrow, keeping the given comparison on the middle object. -/
theorem identify : RealizationFiberSpec.identify.{u} := by
  intro P
  let := P.model
  let := strictZeros.{u}
  intro F Y Z j p h U V W f g tri y z w
  obtain ⟨A,hA,a,fa,wa⟩ := CofibrantObject.HoCat.exists_resolution F
  let d := MorphismProperty.factorizationData (cofibrations Sp) (trivialFibrations Sp) (a ≫ j)
  obtain ⟨C,q,hq⟩ := coExists d.i hA ((cofibration_iff _).mpr d.hi)
  have ha : trivialFibrations Sp a := ⟨(fibration_iff _).mp fa,(weakEquivalence_iff _).mp wa⟩
  obtain ⟨c,hc,wc⟩ := quotient P h hq a d.p ha d.hp d.fac
  have ia : IsIso (orthQ.map a) := orthWeak.Q_inverts _ (by rw [← P.weak_eq]; exact ha.2)
  have ib : IsIso (orthQ.map d.p) := orthWeak.Q_inverts _ (by rw [← P.weak_eq]; exact d.hp.2)
  have ic : IsIso (orthQ.map c) := orthWeak.Q_inverts _ wc
  obtain ⟨k,hk⟩ := matchFiber (coTriangle P hq) tri
    (asIso (orthQ.map d.p) ≪≫ y) (asIso (orthQ.map c) ≪≫ z) (by
      simp only [Iso.trans_hom,asIso_hom]
      rw [← orthQ.map_comp_assoc,hc,orthQ.map_comp,Category.assoc,w,Category.assoc])
  refine ⟨(asIso (orthQ.map a)).symm ≪≫ k,?_⟩
  apply (cancel_epi (asIso (orthQ.map a)).hom).mp
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← hk]
  simp only [Iso.trans_hom,asIso_hom,← orthQ.map_comp_assoc,d.fac]

end IndexGeometry.TOP05.RealizationFiber
