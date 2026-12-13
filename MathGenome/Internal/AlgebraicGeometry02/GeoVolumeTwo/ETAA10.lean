import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSurvival
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaIntegral
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA10
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.GroupTheory.FiniteAbelian.Basic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaImages
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSurvivalPieces
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaIntegral
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaObstruction
open Opposite GeoVolumeTwo.Etale.Derived.Low

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
open GeoVolumeTwo.Etale.Obstruction GeoVolumeTwo.Etale.Pieces
open Specs.SchemeFoundations.NormalSchemes
open scoped AlgebraicGeometry nonZeroDivisors
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.ETAA10

/-- Clear denominators of a root in the ambient field. Relative integral closedness puts the numerator in the base ring. -/
lemma closedFraction (R L K : Type u) [CommRing R] [IsDomain R] [Field L] [Field K]
    [Algebra R L] [IsFractionRing R L] [Algebra R K] [Algebra L K]
    [IsScalarTower R L K] [IsIntegrallyClosedIn R K] [IsAlgClosed K] :
    IsAlgClosed L := by
  apply IsAlgClosed.of_exists_root
  intro f hf hi
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero K f
    (ne_of_gt (Polynomial.degree_pos_of_irreducible hi))
  have hx' : _root_.IsIntegral L x := ⟨f,hf,hx⟩
  obtain ⟨m, hm⟩ := hx'.exists_multiple_integral_of_isLocalization R⁰ x
  obtain ⟨y,hy⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hm
  have hn : algebraMap R K m.val ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R L K]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap L K).injective
      (map_mem_nonZeroDivisors _ (IsFractionRing.injective R L) m.property)
  let z := algebraMap R L y / algebraMap R L m.val
  have hz : algebraMap L K z = x := by
    change algebraMap R K y = m.val • x at hy
    rw [Algebra.smul_def] at hy
    unfold z
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      hy, mul_div_cancel_left₀ _ hn]
  refine ⟨z, (algebraMap L K).injective ?_⟩
  rw [← Polynomial.coe_aeval_eq_eval, ← Polynomial.aeval_algebraMap_apply K, hz, hx, map_zero]

lemma normalSpec (R : CommRingCat.{u}) [IsDomain R] [IsIntegrallyClosed R] :
    isNormal (Spec R) := by
  intro x
  refine ⟨inferInstance, ?_⟩
  let : Algebra R ((Spec R).presheaf.stalk x) := (StructureSheaf.toStalk R x).hom.toAlgebra
  have : IsLocalization x.asIdeal.primeCompl ((Spec R).presheaf.stalk x) := StructureSheaf.IsLocalization.to_stalk R x
  exact isIntegrallyClosed_of_isLocalization _ x.asIdeal.primeCompl
    (fun _ ha => mem_nonZeroDivisors_iff_ne_zero.mpr fun h => ha (h.symm ▸ x.asIdeal.zero_mem))

/-- Taking the integral closure inside K already quotients out the kernel of the original ring map. -/
lemma factorPoint {U : Scheme.{u}} [IsAffine U] {K : Type u} [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ U) :
    ∃ (X : Scheme.{u}) (_ : IsAffine X) (_ : IsIntegral X) (_ : isNormal X)
      (_ : IsAlgClosed X.functionField) (_ : Algebra X.functionField K)
      (j : X ⟶ U), IsIntegralHom j ∧ extensionPoint X K ≫ j = g := by
  let f := Spec.preimage (g ≫ U.isoSpec.hom)
  let := f.hom.toAlgebra
  let R := CommRingCat.of (integralClosure Γ(U,⊤) K)
  let : IsIntegrallyClosed R := IsIntegrallyClosed.of_isIntegrallyClosedIn R K
  let : Algebra R (Spec R).functionField := (StructureSheaf.toStalk R (genericPoint (Spec R))).hom.toAlgebra
  let := functionField_isFractionRing_of_affine R
  have inj := FaithfulSMul.algebraMap_injective R K
  let := (IsFractionRing.lift (K := (Spec R).functionField) inj).toAlgebra
  have : IsScalarTower R (Spec R).functionField K :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap inj r).symm
  let a := CommRingCat.ofHom (algebraMap Γ(U,⊤) R)
  have : IsIntegralHom (Spec.map a) := IsIntegralHom.SpecMap_iff.mpr
    (fun x => Algebra.IsIntegral.isIntegral (R := Γ(U,⊤)) x)
  refine ⟨Spec R, inferInstance, inferInstance, normalSpec R, closedFraction R (Spec R).functionField K,
    inferInstance, Spec.map a ≫ U.isoSpec.inv, inferInstance, ?_⟩
  have H : extensionPoint (Spec R) K = Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    unfold extensionPoint Specs.SchemeFoundations.IntegralSchemeNormalization.genericPointMorphism
    rw [Spec.fromSpecStalk_eq', ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R (Spec R).functionField K).symm)
  rw [H, ← Category.assoc, ← Spec.map_comp]
  change Spec.map f ≫ U.isoSpec.inv = _
  rw [show Spec.map f = g ≫ U.isoSpec.hom from Spec.map_preimage _, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

abbrev cyclic (d : ℕ) := AddCommGrpCat.of (ULift.{u} (ZMod d))

lemma decompose (M : AddCommGrpCat.{u}) [AddGroup.FG M] :
    ∃ (I : Type) (_ : Fintype I) (d : I → ℕ),
      Nonempty (M ≃+ ∀ i, cyclic.{u} (d i)) := by
  obtain ⟨n,I,hI,p,_,e,⟨a⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod M
  let d : Fin n ⊕ I → ℕ := Sum.elim (fun _ => 0) (fun i => p i ^ e i)
  let b := LinearEquiv.sumPiEquivProdPi ℤ (Fin n) I (fun i => ZMod (d i))
  refine ⟨_,inferInstance,d,⟨a.trans ?_⟩⟩
  exact (Finsupp.addEquivFunOnFinite.prodCongr (DirectSum.addEquivProd _)).trans
    (b.symm.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => AddEquiv.ulift.symm))

lemma divides (d : ℕ) (n : ℤ) (h : ∀ x : cyclic.{u} d, n • x = 0) : (d : ℤ) ∣ n := by
  have he := congrArg (ULift.down (α := ZMod d)) (h (ULift.up 1))
  change n • (1 : ZMod d) = 0 at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n d).mp (by simpa using he)

lemma summands (M : AddCommGrpCat.{u}) [AddGroup.FG M] :
    ∃ (I : Type) (_ : Fintype I) (d : I → ℕ) (r : ∀ i, M ⟶ cyclic (d i))
      (j : ∀ i, cyclic (d i) ⟶ M), (∀ i, j i ≫ r i = 𝟙 _) ∧
      ∑ i, r i ≫ j i = 𝟙 M := by
  classical
  obtain ⟨I, _, d, ⟨e⟩⟩ := decompose M
  let r (i : I) : M ⟶ cyclic (d i) := AddCommGrpCat.ofHom
    ((Pi.evalAddMonoidHom (fun i => cyclic.{u} (d i)) i).comp e.toAddMonoidHom)
  let j (i : I) : cyclic (d i) ⟶ M := AddCommGrpCat.ofHom
    (e.symm.toAddMonoidHom.comp (AddMonoidHom.single (fun i => cyclic.{u} (d i)) i))
  refine ⟨I,inferInstance,d,r,j,fun i => ?_,?_⟩
  · ext1; ext1 x
    change e (e.symm (Pi.single i x)) i = x
    simp
  · ext x
    let ev : (M ⟶ M) →+ M := ⟨⟨fun f => f x, rfl⟩,fun _ _ => rfl⟩
    change ev _ = x
    rw [map_sum]
    change ∑ i, e.symm (Pi.single i (e x i)) = x
    rw [← map_sum, Finset.univ_sum_single, e.symm_apply_apply]

/-- A finite decomposition of the identity reduces epimorphy to cyclic summands. -/
lemma cyclicEpi {D : Type*} [Category* D] [Abelian D]
    {A B : AddCommGrpCat.{u} ⥤ D} [B.Additive] (t : A ⟶ B)
    (M : AddCommGrpCat.{u}) [AddGroup.FG M] (n : ℤ) (P : Prop)
    (hn : ∀ x : M, n • x = 0) (ht : P → ∀ x : M, ∃ m : ℕ, 0 < m ∧ m • x = 0)
    (h : ∀ d : ℕ, (d : ℤ) ∣ n → (P → 0 < d) → Epi (t.app (cyclic d))) :
    Epi (t.app M) := by
  obtain ⟨I,_,d,r,j,hjr,hs⟩ := summands M
  have hv (i : I) (x : cyclic.{u} (d i)) : r i (j i x) = x := by
    rw [← AddCommGrpCat.comp_apply, hjr]; rfl
  have he (i : I) : Epi (t.app (cyclic (d i))) := by
    apply h
    · apply divides.{u}
      intro x
      rw [← hv i x, ← map_zsmul, hn, map_zero]
    · intro hp
      let x : cyclic.{u} (d i) := ULift.up 1
      obtain ⟨m,hm,hx⟩ := ht hp (j i x)
      have H : m • x = 0 := by rw [← hv i x, ← map_nsmul, hx, map_zero]
      have h' := congrArg (ULift.down (α := ZMod (d i))) H
      change m • (1 : ZMod (d i)) = 0 at h'
      have hd := (ZMod.natCast_eq_zero_iff m (d i)).mp (by simpa using h')
      exact Nat.pos_of_dvd_of_pos hd hm
  apply Abelian.epi_of_cokernel_π_eq_zero
  have hz (i : I) : B.map (j i) ≫ cokernel.π (t.app M) = 0 := by
    rw [← cancel_epi (t.app (cyclic (d i))), ← Category.assoc,
      ← t.naturality, Category.assoc, cokernel.condition, comp_zero, comp_zero]
  rw [← Category.id_comp (cokernel.π _), ← B.map_id, ← hs, B.map_sum, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun i _ => by rw [B.map_comp, Category.assoc, hz, comp_zero]

abbrev stage (M : AddCommGrpCat.{u}) (s : Finset M) := AddSubgroup.closure (s : Set M)
def stages (M : AddCommGrpCat.{u}) : Finset M ⥤ AddCommGrpCat.{u} where
  obj s := AddCommGrpCat.of (stage M s)
  map {s t} a := AddCommGrpCat.ofHom (AddSubgroup.inclusion (AddSubgroup.closure_mono
    (show (s : Set M) ⊆ t from a.le)))
  map_id _ := rfl
  map_comp _ _ := rfl

def unionCocone (M : AddCommGrpCat.{u}) : Cocone (stages M) where
  pt := M
  ι := { app := fun s => AddCommGrpCat.ofHom (stage M s).subtype
         naturality := fun _ _ _ => rfl }

def unionColimit (M : AddCommGrpCat.{u}) : IsColimit (unionCocone M) := by
  classical
  have := reflectsColimit_of_reflectsIsomorphisms (stages M) (forget AddCommGrpCat.{u})
  apply isColimitOfReflects (forget AddCommGrpCat.{u})
  apply Types.FilteredColimit.isColimitOf
  · intro x
    exact ⟨{x}, ⟨x, AddSubgroup.subset_closure (by simp)⟩, rfl⟩
  · intro i j x y h
    exact ⟨i ⊔ j, homOfLE le_sup_left, homOfLE le_sup_right, Subtype.ext h⟩

/-- Apply the finite argument to the subgroups generated by finite subsets and use joint epimorphy of the colimit legs. -/
lemma unionEpi {D : Type*} [Category* D] [Abelian D]
    {A B : AddCommGrpCat.{u} ⥤ D} [B.Additive] (t : A ⟶ B)
    (M : AddCommGrpCat.{u}) [PreservesColimit (stages M) B] (n : ℤ) (P : Prop)
    (hn : ∀ x : M, n • x = 0) (ht : P → ∀ x : M, ∃ m : ℕ, 0 < m ∧ m • x = 0)
    (h : ∀ d : ℕ, (d : ℤ) ∣ n → (P → 0 < d) → Epi (t.app (cyclic d))) :
    Epi (t.app M) := by
  classical
  apply Abelian.epi_of_cokernel_π_eq_zero
  apply (isColimitOfPreserves B (unionColimit M)).hom_ext
  intro i
  let j : (stages M).obj i ⟶ M := (unionCocone M).ι.app i
  have : AddGroup.FG ((stages M).obj i) :=
    (AddGroup.fg_iff_addSubgroup_fg (stage M i)).mpr
      ((AddSubgroup.fg_iff _).mpr ⟨_,rfl,i.finite_toSet⟩)
  have : Epi (t.app ((stages M).obj i)) := by
    apply cyclicEpi t _ n P _ _ h
    · intro x
      exact Subtype.ext (hn x.val)
    · intro hp x
      obtain ⟨m,hm,e⟩ := ht hp x.val
      exact ⟨m,hm,Subtype.ext e⟩
  change B.map j ≫ cokernel.π _ = B.map j ≫ 0
  rw [comp_zero, ← cancel_epi (t.app ((stages M).obj i)), ← Category.assoc, ← t.naturality,
    Category.assoc, cokernel.condition, comp_zero, comp_zero]

section
variable (K : Type u) [Field K] [IsAlgClosed K]
abbrev ptScheme := Spec (CommRingCat.of K)
abbrev vertex := Scheme.Etale.mk (𝟙 (ptScheme K))
abbrev pt := Scheme.pointSmallEtale (show Point (ptScheme K) K from 𝟙 _)
abbrev origin : (pt K).fiber.obj (vertex K) := Over.homMk (𝟙 _) (Category.id_comp _)
def arrow (U : (ptScheme K).Etale) (x : (pt K).fiber.obj U) : vertex K ⟶ U :=
  MorphismProperty.Over.homMk x.left (Over.w x)

/-- At the identity geometric point, every pointed neighborhood has a distinguished section. -/
lemma germIso (P : (ptScheme K).Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    IsIso ((pt K).toPresheafFiber (vertex K) (origin K) P) := by
  refine ⟨(pt K).presheafFiberDesc (P := P) (fun U x => P.map (arrow K U x).op) ?_, ?_, ?_⟩
  · intro U V f x
    rw [← P.map_comp]
    rfl
  · rw [@GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
    exact P.map_id _
  · apply (pt K).presheafFiber_hom_ext
    intro U x
    rw [← Category.assoc, @GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc,
      GrothendieckTopology.Point.toPresheafFiber_w, Category.comp_id]
    congr 1

lemma constantIso (F : AbSheaf (ptScheme K)) :
    Nonempty ((constantAb _).obj ((stalkAb (show Point (ptScheme K) K from 𝟙 _)).obj F) ≅ F) := by
  let M := F.obj.obj (op (vertex K))
  let P := (Functor.const (ptScheme K).Etaleᵒᵖ).obj M
  let t (U : (ptScheme K).Etale) : U ⟶ vertex K := MorphismProperty.Over.homMk U.hom (Category.comp_id _)
  let f : P ⟶ F.obj :=
    { app := fun U => F.obj.map (t U.unop).op
      naturality := by
        intro U V g
        change 𝟙 _ ≫ _ = _ ≫ _
        rw [Category.id_comp, ← F.obj.map_comp]
        congr 1
        apply Quiver.Hom.unop_inj
        change t V.unop = g.unop ≫ t U.unop
        apply MorphismProperty.Over.Hom.ext
        exact (Over.w ((Scheme.Etale.forget _).map g.unop)).symm }
  let a : (constantAb _).obj M ⟶ F :=
    ⟨sheafifyLift _ f F.property⟩
  have hf : IsIso ((pt K).presheafFiber.map f) := by
    have := germIso K P
    have := germIso K F.obj
    have he : f.app (op (vertex K)) = 𝟙 M := F.obj.map_id _
    have H := (pt K).toPresheafFiber_naturality f (vertex K) (origin K)
    have : IsIso (f.app (op (vertex K))) := by rw [he]; exact inferInstanceAs (IsIso (𝟙 M))
    exact (isIso_comp_left_iff ((pt K).toPresheafFiber (vertex K) (origin K) P) _).mp (by rw [H]; infer_instance)
  have ha : IsIso a := by
    apply (EtaStalk.isoAbFamily _ (fun _ : Unit => K)
      (fun _ => 𝟙 (ptScheme K)) (by exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨(),x,rfl⟩) a).mpr
    intro i
    have eq : toSheafify (ptScheme K).smallEtaleTopology P ≫ a.hom = f := toSheafify_sheafifyLift _ f F.property
    change IsIso ((pt K).presheafFiber.map a.hom)
    apply (isIso_comp_left_iff ((pt K).presheafFiber.map (toSheafify (ptScheme K).smallEtaleTopology P)) _).mp
    rw [← Functor.map_comp, eq]
    exact hf
  have := germIso K F.obj
  exact ⟨(constantAb _).mapIso (asIso ((pt K).toPresheafFiber (vertex K) (origin K) F.obj)).symm ≪≫ asIso a⟩
end

lemma torsionPull {X Y : Scheme.{u}} (f : X ⟶ Y) {F : AbSheaf Y} (h : torsionAb F) :
    torsionAb ((inverseImage AddCommGrpCat.{u} f).obj F) := by
  intro Ω _ _ v x
  let e := (EtaImages.inverseFiber AddCommGrpCat.{u} f v).app F
  obtain ⟨m,hm,hx⟩ := h Ω (v ≫ f) (e.hom x)
  refine ⟨m,hm,?_⟩
  apply (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance
  rw [map_nsmul, hx, map_zero]

section
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    {U V W X Y Z : Scheme.{u}}
open CategoryTheory.Functor
/-- Exactness of both direct images transports ordinary base change to the derived mate. -/
lemma derivedIntegral {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p q f g)
    [PreservesFiniteLimits (direct AddCommGrpCat.{u} c f)]
    [PreservesFiniteColimits (direct AddCommGrpCat.{u} c f)]
    [PreservesFiniteLimits (direct AddCommGrpCat.{u} c q)]
    [PreservesFiniteColimits (direct AddCommGrpCat.{u} c q)]
    (hβ : IsIso (GeoVolumeTwo.Etale.baseChange (c := c) s.adj h.w)) : IsIso (s.bc h.w) := by
  have := s.add p
  have := s.add g
  have := s.compIso p f _ rfl
  have := EtaDerived.exactUnit (direct AddCommGrpCat.{u} c f)
  have := EtaDerived.exactUnit (direct AddCommGrpCat.{u} c q)
  have := (s.law p).1
  have := (s.law g).1
  have H := EtaSlice.derivedMate_unit (s.adj p) (s.adj g) (s.derivedAdj p) (s.derivedAdj g)
    (s.law p) (s.law g)
    ((directComp _ c p f _ rfl).hom ≫ (directComp _ c q g _ h.w).inv)
    ((s.comp p f _ rfl).hom ≫ (s.comp q g _ h.w).inv)
    (EtaSlice.squareLaw (directComp _ c p f _ rfl) (directComp _ c q g _ h.w))
  rw [NatTrans.isIso_iff_isIso_app]
  intro T
  have := Localization.essSurj (Q (C := AbSheaf X)) (CochainComplex.Plus.quasiIso _)
  let K := Q.objPreimage T
  rw [← NatTrans.isIso_app_iff_of_iso _ (Q.objObjPreimageIso T)]
  let β := GeoVolumeTwo.Etale.baseChange (c := c) s.adj h.w
  have : IsIso β := hβ
  have ht : IsIso (β.mapCochainComplexPlus.app K) := by
    refine ⟨(CategoryTheory.inv β).mapCochainComplexPlus.app K, ?_, ?_⟩ <;>
      rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp] <;>
      simp only [IsIso.hom_inv_id, IsIso.inv_hom_id, NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
  have eq := H K
  unfold β GeoVolumeTwo.Etale.baseChange at ht
  unfold System.bc
  rw [← (IsIso.inv_comp_eq _).mpr eq.symm]
  infer_instance

variable (laws : Specs.GeoVolumeTwo.EtaIntegral.groups.{u})
include laws in
lemma integralSquare {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p q f g) [IsIntegralHom f] : IsIso (s.bc h.w) := by
  have : IsIntegralHom q := by rw [← h.isoPullback_hom_snd]; infer_instance
  have := (laws c f).1
  have := (laws c f).2.1
  have := (laws c q).1
  have := (laws c q).2.1
  exact derivedIntegral s h ((laws c f).2.2.2.1 s.adj h)

lemma paste {p : U ⟶ V} {f : V ⟶ X} {q : U ⟶ W} {g : W ⟶ X}
    {h : X ⟶ Z} {k : W ⟶ Y} {m : Y ⟶ Z}
    (w : p ≫ f = q ≫ g) (v : g ≫ h = k ≫ m) (r : p ≫ f ≫ h = (q ≫ k) ≫ m)
    (L : DerivedCategory.Plus (AbSheaf V)) (i : ℕ) :
    IsIso ((homologyFunctor _ (i : ℤ)).map ((s.bc r).app L)) ↔
    IsIso ((homologyFunctor _ (i : ℤ)).map ((s.bc v).app ((push AddCommGrpCat.{u} c f).obj L)) ≫
      (homologyFunctor _ (i : ℤ)).map ((push AddCommGrpCat.{u} c k).map ((s.bc w).app L))) := by
  have E := NatTrans.congr_app (EtaDerived.rectangles s w v r).1 L
  simp only [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.comp_obj] at E
  have D := congrArg (homologyFunctor _ (i : ℤ)).map E
  simp only [Functor.map_comp] at D
  rw [D, isIso_comp_left_iff, isIso_comp_right_iff]

lemma changeVertex {p : U ⟶ V} {f : V ⟶ X} {q : U ⟶ W} {g : W ⟶ X}
    {a : Y ⟶ V} {b : Y ⟶ W} (w : IsPullback p q f g) (v : IsPullback a b f g)
    (M : AbSheaf V) (i : ℕ)
    (hw : IsIso ((homologyFunctor _ (i : ℤ)).map ((s.bc w.w).app (one M)))) :
    IsIso ((homologyFunctor _ (i : ℤ)).map ((s.bc v.w).app (one M))) := by
  let t := w.lift a b v.w
  have H : IsPullback t b q (𝟙 W) := by
    apply IsPullback.of_right _ _ w
    · rw [show t ≫ p = a from w.lift_fst .., Category.id_comp]; exact v
    · rw [Category.comp_id]; exact w.lift_snd ..
  have := EtaSlice.derivedSquare H _ c s EtaImages.groups.2
  have hw' : IsIso ((s.pull (𝟙 W) ⋙ homologyFunctor _ (i : ℤ)).map ((s.bc w.w).app (one M))) :=
    (NatIso.isIso_map_iff (EtaSlice.pullIso _ c s (𝟙 W) i) ((s.bc w.w).app (one M))).mpr
      (inferInstanceAs (IsIso ((inverseImage AddCommGrpCat.{u} (𝟙 W)).map
        ((homologyFunctor _ (i : ℤ)).map ((s.bc w.w).app (one M))))))
  have r : (t ≫ p) ≫ f = b ≫ 𝟙 W ≫ g := by
    rw [show t ≫ p = a from w.lift_fst .., Category.id_comp,v.w]
  have out := EtaSurvivalPieces.pasteIso s f w.w H.w r M i hw'
  have h1 : t ≫ p = a := w.lift_fst ..
  have h2 : 𝟙 W ≫ g = g := Category.id_comp _
  generalize t ≫ p = a' at h1 r out
  generalize 𝟙 W ≫ g = g' at h2 r out
  subst a' g'
  exact out
end

section
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    {V S U T : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U)
    (n : ℤ) (q : ℕ)

/-- Only the right side needs continuity, since the comparison is monic. -/
lemma reduceCoefficients {K : Type u} [Field K] [IsAlgClosed K]
    (a : ptScheme K ⟶ U) [QuasiCompact a] [QuasiSeparated a]
    (hq : 0 < q) (low : lower s p n q) (F : AbSheaf (ptScheme K))
    (hn : n • 𝟙 F = 0) (bad : ¬ IsIso (mate s p b a q F))
    (hc : PreservesFilteredColimitsOfSize.{u,u}
      (constantAb _ ⋙ GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b a q))) :
    ∃ d : ℕ, (d : ℤ) ∣ n ∧ (torsionAb F → 0 < d) ∧
      ¬ IsIso (mate s p b a q ((constantAb _).obj (cyclic d))) := by
  let v : Point (ptScheme K) K := 𝟙 _
  let M := (stalkAb v).obj F
  obtain ⟨e⟩ := constantIso K F
  have hm : ∀ x : M, n • x = 0 := by
    have := EtaDerived.additiveLex (stalkAb v)
    have h := EtaSurvivalPieces.killedMap (stalkAb v) F n hn
    intro x
    exact ConcreteCategory.congr_hom h x
  have ht : torsionAb F → ∀ x : M, ∃ m : ℕ, 0 < m ∧ m • x = 0 :=
    fun h => h K v
  by_contra! H
  apply bad
  change IsIso ((comparisonAt s p b a q).app F)
  rw [← NatTrans.isIso_app_iff_of_iso _ e]
  have : (constantAb (ptScheme K)).Additive := by
    unfold constantAb constantSheaf
    have := EtaDerived.additiveLex (presheafToSheaf (ptScheme K).smallEtaleTopology AddCommGrpCat.{u})
    have : (Functor.const (ptScheme K).Etaleᵒᵖ : AddCommGrpCat.{u} ⥤ _).Additive := ⟨by intros; rfl⟩
    infer_instance
  have epi : Epi ((comparisonAt s p b a q).app ((constantAb _).obj M)) := by
    apply unionEpi (Functor.whiskerLeft (constantAb _) (comparisonAt s p b a q)) M n
      (torsionAb F) hm ht
    intro d hd hp
    exact (H d hd hp).epi_of_iso
  have mono := (EtaObstruction.result s p n q hq low b a).1 F hn
  have he := (comparisonAt s p b a q).naturality e.hom
  have : Mono ((comparisonAt s p b a q).app ((constantAb _).obj M)) :=
    mono_of_mono_fac he.symm
  exact isIso_of_mono_of_epi _
end

set_option backward.defeqAttrib.useBackward true

section
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    {V S U T W : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U) (j : W ⟶ T)
    (q : ℕ) (M : AbSheaf W)
    (laws : Specs.GeoVolumeTwo.EtaIntegral.groups.{u})
include laws

/-- Push the lifted comparison down along the integral base map. -/
lemma liftBase [IsIntegralHom g] (bad : ¬ IsIso (mate s p b (j ≫ g) q M)) :
    ¬ IsIso (mate s p (g ≫ b) j q M) := by
  intro good
  apply bad
  let i := (align p b g).inv ≫ k p b g
  have he : (align p b g).inv ≫ e p b g = vertical p (g ≫ b) :=
    IsPullback.isoPullback_inv_snd _
  have v : IsPullback (vertical p (g ≫ b)) i g (vertical p b) :=
    IsPullback.of_iso_pullback ⟨by rw [← he]; unfold i e k; rw [Category.assoc,
      Category.assoc, pullback.condition]⟩ (align p b g).symm he rfl
  have vi := integralSquare s laws v
  have : IsIntegralHom i := by unfold i k; infer_instance
  have := (laws c i).1
  have := (laws c i).2.1
  have w := IsPullback.of_hasPullback j (vertical p (g ≫ b))
  have r := w.paste_vert v
  apply changeVertex s r (IsPullback.of_hasPullback _ _) M q
  rw [paste s w.w v.w r.w, isIso_comp_left_iff]
  have good' : IsIso ((homologyFunctor _ (q : ℤ) ⋙ direct AddCommGrpCat.{u} c i).map
      ((s.bc w.w).app (one M))) := by
    rw [Functor.comp_map]
    exact (direct AddCommGrpCat.{u} c i).map_isIso (mate s p (g ≫ b) j q M)
  exact (NatIso.isIso_map_iff (EtaSlice.exactHomology (direct AddCommGrpCat.{u} c i) q)
    ((s.bc w.w).app (one M))).mpr good'

/-- A comparison for integral direct image coefficients is the comparison for the composite. -/
lemma liftSource [IsIntegralHom j]
    (bad : ¬ IsIso (mate s p b g q ((direct AddCommGrpCat.{u} c j).obj M))) :
    ¬ IsIso (mate s p b (j ≫ g) q M) := by
  intro good
  apply bad
  have w := IsPullback.of_hasPullback j (e p b g)
  have v : IsPullback (e p b g) (k p b g) g (vertical p b) :=
    IsPullback.of_hasPullback _ _
  have r := w.paste_vert v
  have wi := integralSquare s laws w
  have outerIso := changeVertex s (IsPullback.of_hasPullback (j ≫ g) (vertical p b)) r M q good
  rw [paste s w.w v.w r.w, isIso_comp_right_iff] at outerIso
  have := (laws c j).1
  have := (laws c j).2.1
  let a := (EtaSlice.singleExact (direct AddCommGrpCat.{u} c j)).app M
  exact (NatTrans.isIso_app_iff_of_iso
    (Functor.whiskerRight (s.bc v.w) (homologyFunctor _ (q : ℤ))) a).mp outerIso
end

section
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    {V S U T W : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U) (j : W ⟶ T)
    (n : ℤ) (q : ℕ) (M : AbSheaf T)

lemma larger [QuasiCompact g] [QuasiSeparated g] (hq : 0 < q) (low : lower s p n q)
    (bad : ¬ IsIso (mate s p b g q M)) (hm : n • 𝟙 M = 0)
    (N : AbSheaf T) (hn : n • 𝟙 N = 0) (a : M ⟶ N) [Mono a] :
    ¬ IsIso (mate s p b g q N) := by
  intro good
  obtain ⟨mon,inc⟩ := EtaObstruction.result s p n q hq low b g
  have := mon M hm
  have h := inc M N a hm hn
  apply bad
  have : Epi (mate s p b g q M) := by
    apply Abelian.epi_of_cokernel_π_eq_zero
    rw [← cancel_mono (cokernel.map _ _ _ _ ((comparisonAt s p b g q).naturality a).symm)]
    unfold cokernel.map
    rw [cokernel.π_desc, zero_comp, cokernel.π_of_epi (mate s p b g q N), comp_zero]
  exact isIso_of_mono_of_epi _

/-- The surjective integral unit embeds the original coefficient sheaf. The cokernel remains nonzero after enlargement. -/
lemma algebraicField (laws : Specs.GeoVolumeTwo.EtaIntegral.groups.{u})
    {E : Type u} [Field E] [IsAffine U] (a : Spec (.of E) ⟶ U)
    (F : AbSheaf (Spec (.of E))) (hq : 0 < q) (low : lower s p n q)
    (bad : ¬ IsIso (mate s p b a q F)) (hf : n • 𝟙 F = 0) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (t : Spec (.of K) ⟶ U)
      (G : AbSheaf (Spec (.of K))), n • 𝟙 G = 0 ∧ (torsionAb F → torsionAb G) ∧
        ¬ IsIso (mate s p b t q G) := by
  let K := AlgebraicClosure E
  let r := Spec.map (CommRingCat.ofHom (algebraMap E K))
  have : IsIntegralHom r := IsIntegralHom.SpecMap_iff.mpr
    (fun x => Algebra.IsIntegral.isIntegral (R := E) x)
  have sur : Surjective r := ⟨fun y => ⟨default,Subsingleton.elim _ _⟩⟩
  have := s.add r
  let G := (inverseImage AddCommGrpCat.{u} r).obj F
  have hg := EtaSurvivalPieces.killedMap (inverseImage AddCommGrpCat.{u} r) F n hf
  refine ⟨K,inferInstance,inferInstance,r ≫ a,G,hg,torsionPull r,?_⟩
  have := (laws c r).2.2.2.2.2.2.2 sur s.adj F
  apply liftSource s p b a r q G laws
  exact larger s p b a n q F hq low bad hf _
    (EtaSurvivalPieces.killedMap (direct AddCommGrpCat.{u} c r) G n hg) ((s.adj r).unit.app F)
end
open CategoryTheory.Functor

section
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    {V S U T : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U)
    (q : ℕ)

lemma continuity
    (hf : PreservesFilteredColimitsOfSize.{u,u}
      (Rq (A := AddCommGrpCat.{u}) c (k p b g) q)) :
    PreservesFilteredColimitsOfSize.{u,u}
      (constantAb _ ⋙ GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)) := by
  let unit := Scheme.Etale.mk (𝟙 T)
  have ht : IsTerminal unit :=
    IsTerminal.ofUniqueHom (fun V => MorphismProperty.Over.homMk V.hom (Category.comp_id _))
      (fun V f => MorphismProperty.Over.Hom.ext
        ((Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f)))
  have : (constantAb T).IsLeftAdjoint := (constantSheafAdj _ _ ht).isLeftAdjoint
  have := (s.adj (e p b g)).isLeftAdjoint
  have := s.add (e p b g)
  have := s.exactLeft (e p b g)
  let iso : constantAb T ⋙ GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q) ≅
      constantAb T ⋙ inverseImage AddCommGrpCat.{u} (e p b g) ⋙
        Rq (A := AddCommGrpCat.{u}) c (k p b g) q :=
    isoWhiskerLeft (constantAb T) (isoWhiskerRight
      (EtaSlice.singleExact (inverseImage AddCommGrpCat.{u} (e p b g)))
      (push AddCommGrpCat.{u} c (k p b g) ⋙ homologyFunctor _ q))
  refine ⟨fun J _ _ => ?_⟩
  have := hf.preserves_filtered_colimits J
  exact preservesColimitsOfShape_of_natIso iso.symm
end

/-- Transport the surviving class from the chosen iterated pullback to the standard comparison square. -/
lemma fieldFailure {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    {V S U T W : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U) (j : W ⟶ T)
    (q : ℕ) (F : AbSheaf T) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (v : Point (pullback p b) Ω)
    (x : (stalkAb v).obj ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).obj F))
    (surv : survives s p b g j q F v x)
    (hp : IsPullback (l p b g j) (d p b g j) j (e p b g)) :
    ¬ IsIso (mate s p b (j ≫ g) q ((inverseImage AddCommGrpCat.{u} j).obj F)) := by
  intro good
  have v' : IsPullback (e p b g) (k p b g) g (vertical p b) := IsPullback.of_hasPullback _ _
  have hi : IsIso (onPiece s p b g j q ((inverseImage AddCommGrpCat.{u} j).obj F)) :=
    changeVertex s (IsPullback.of_hasPullback (j ≫ g) (vertical p b)) (hp.paste_vert v') _ q good
  have := EtaDerived.additiveLex (stalkAb v)
  apply surv
  rw [cokernel.π_of_epi, comp_zero, Functor.map_zero]
  rfl

theorem assemble (survival : Specs.GeoVolumeTwo.EtaSurvival.result.{u})
    (laws : Specs.GeoVolumeTwo.EtaIntegral.groups.{u})
    (piece : ∀ {V S U T W : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U) (j : W ⟶ T),
      IsPullback (l p b g j) (d p b g j) j (e p b g))
    (filtered : ∀ (c : continuousChange.{u}) {X Y : Scheme.{u}} (f : X ⟶ Y)
      [QuasiCompact f] [QuasiSeparated f] (q : ℕ),
      PreservesFilteredColimitsOfSize.{u,u} (Rq (A := AddCommGrpCat.{u}) c f q)) :
    Specs.GeoVolumeTwo.ETAA10.result.{u} := by
  intro c s V S p n q hq low U T b g _ _ F hf bad
  obtain ⟨loc,test⟩ := survival s p n q
  obtain ⟨W,j,hw,hj,Ω,_,_,v,x,hx⟩ := loc hq low b g F hf bad
  let t := pullback.snd g j
  let J := pullback.fst g j
  let M := (inverseImage AddCommGrpCat.{u} J).obj F
  have := s.add J
  have hm := EtaSurvivalPieces.killedMap (inverseImage AddCommGrpCat.{u} J) F n hf
  obtain ⟨E,_,u,hu⟩ := test hq low (j ≫ b) t M hm v x hx
  have fail := fieldFailure s p (j ≫ b) t u q M v x hu (piece _ _ _ _)
  have := s.add u
  have hk := EtaSurvivalPieces.killedMap (inverseImage AddCommGrpCat.{u} u) M n hm
  obtain ⟨K,_,_,a,G,hg,hT,hbad⟩ :=
    algebraicField s p (j ≫ b) n q laws (u ≫ t) _ hq low fail hk
  obtain ⟨m,hmn,hmt,hfail⟩ := reduceCoefficients s p (j ≫ b) n q a hq low G hg hbad
    (continuity s p (j ≫ b) a q (filtered c _ q))
  obtain ⟨X,ha,hi,hn,hc,alg,i,hii,fac⟩ := factorPoint a
  refine ⟨X,ha,hi,hn,hc,i ≫ j ≫ b,K,inferInstance,inferInstance,alg,m,hmn,
    fun h => hmt (hT (torsionPull u (torsionPull J h))),?_⟩
  apply liftBase s p (j ≫ b) i (extensionPoint X K) q _ laws
  rw [fac]
  exact hfail

/-- Field test for failure of étale base change, including the case of
unrestricted abelian coefficients when the annihilating integer is zero. -/
theorem result : Specs.GeoVolumeTwo.ETAA10.result.{u} :=
  assemble EtaSurvival.result EtaIntegral.groups
    (fun p b g j => EtaSurvival.piecePullback p b g j) ETA01.filtered

end GeoVolumeTwo.ETAA10
