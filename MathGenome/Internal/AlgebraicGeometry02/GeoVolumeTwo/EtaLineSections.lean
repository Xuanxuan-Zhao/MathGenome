import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLineSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CohBase
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothProjectiveDuality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped AlgebraicGeometry TensorProduct
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.CoherentBaseChange
open SchemeFoundations.PerfectComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open Specs.GeoVolumeTwo.EtaLineSections
universe u
noncomputable section
namespace GeoVolumeTwo.EtaLineSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
variable {A B : CommRingCat.{u}} {X : Scheme.{u}}

open private coherent_of_finiteLocallyFree from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothProjectiveDuality
open private shrink from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh

private lemma lineFlat (A : CommRingCat.{u}) : Flat (line A).hom := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec A) 1
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Flat) _ C.cover]
  intro i
  obtain ⟨e, he, _⟩ := C.affineCoordinates i
  rw [← C.over, ← he]
  infer_instance

private lemma relFlat (p : X ⟶ Spec A) [Flat p] (F : X.Modules)
    (hf : IsFiniteLocallyFree F) : RelativelyFlat p F := by
  have hq := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent F hf
  change IsRelativelyFlat p F
  apply (QCoh.relativeFlatness p F hq).mpr
  intro U V hU hV hle
  let R := Γ(X, V)
  let f := hV.fromSpec
  let M := (moduleSpecΓFunctor (R := R)).obj (F.restrict f)
  let e : tilde M ≅ F.restrict f := asIso (F.restrict f).fromTildeΓ
  have ht : IsFiniteLocallyFree (tilde M) := by
    intro x
    obtain ⟨W,hx,n,hw⟩ := hf (f x)
    let Z := f ⁻¹ᵁ W
    have hr : Set.range (Z.ι ≫ f) ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y,rfl⟩
      exact y.property
    obtain ⟨d⟩ := shrink (E := F) (d := n) hr hw
    exact ⟨Z,hx,n,⟨(Scheme.Modules.restrictFunctor Z.ι).mapIso e ≪≫
      ((Scheme.Modules.restrictFunctorComp Z.ι f).app F).symm ≪≫ d⟩⟩
  have hp := ((QCoh.finiteFree R M).mp ht).2
  letI := (p.appLE U V hle).hom.toAlgebra
  letI := Module.restrictScalars Γ(Spec A, U) R M
  have : Module.Flat Γ(Spec A, U) R := p.flat_appLE hU hV hle
  have : IsScalarTower Γ(Spec A, U) R M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact Module.Flat.trans Γ(Spec A, U) R M

open private cechZeroCycleAugmentation from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

/-- The terms adjacent to degree zero vanish in L. Thus L⁰ maps isomorphically
to Čech zero-cycles, which the sheaf axiom identifies with global sections. -/
private lemma coordinateIso {J : Type u} [LinearOrder J] (p : X ⟶ Spec A)
    (U : J → X.Opens) (hu : iSup U = ⊤) (F : X.Modules)
    {L : Cochain (↑A)} (hm : IsZero (L.X (-1))) (hp : IsZero (L.X 1))
    (f : L ⟶ (cechNat p U F).extend intEmbedding) [QuasiIso f] :
    ∃ e : L.X 0 ≅ (sectionsFunctor (Over.mk p)).obj F,
      e.hom ≫ sectionAugmentation (X := Over.mk p) U F =
        f.f 0 ≫ ((cechNat p U F).extendXIso intEmbedding
          (show intEmbedding.f 0 = (0 : ℤ) by simp [intEmbedding])).hom := by
  let C := cechNat p U F
  let D := C.extend intEmbedding
  have hd : IsZero (D.X (-1)) := C.isZero_extend_X intEmbedding (-1)
    ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 (-1)).mpr (by decide))
  have hi := L.isIso_iCycles 0 1 (by simp) (hp.eq_of_tgt _ _)
  have hl := L.isIso_homologyπ (-1) 0 (by simp) (hm.eq_of_src _ _)
  have hd' := D.isIso_homologyπ (-1) 0 (by simp) (hd.eq_of_src _ _)
  have hc : IsIso (cyclesMap f 0) := by
    have he : IsIso (cyclesMap f 0 ≫ D.homologyπ 0) := by
      rw [← homologyπ_naturality]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (D.homologyπ 0)
  let a := cechZeroCycleAugmentation (Over.mk p) U F
  have ha : IsIso a := cechZeroCycleAugmentation_isIso (Over.mk p) U hu F
  have ea : a ≫ C.iCycles 0 = sectionAugmentation (X := Over.mk p) U F :=
    C.liftCycles_i _ 1 ((ComplexShape.up ℕ).next_eq' (by decide)) (cechZeroAugmentation_closed (Over.mk p) U F)
  let h : intEmbedding.f 0 = (0 : ℤ) := by simp [intEmbedding]
  refine ⟨(asIso (L.iCycles 0)).symm ≪≫ asIso (cyclesMap f 0) ≪≫
    C.extendCyclesIso intEmbedding h ≪≫ (asIso a).symm, ?_⟩
  rw [← ea]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id_assoc, extendCyclesIso_hom_iCycles]
  erw [cyclesMap_i_assoc f, IsIso.inv_hom_id_assoc]

/-- The denominator at the closed point is a unit. Apply degree restriction
over A itself and transport the homotopy equivalence through each scalar extension. -/
private lemma reduceModel [IsLocalRing A] (K : Cochain (↑A)) (hK : BoundedFiniteProjective K)
    (s : PrimeSpectrum A) (hs : s.asIdeal = IsLocalRing.maximalIdeal A)
    (hm : (SchemeFoundations.PerfectComplex.baseChange (algebraMap A s.asIdeal.ResidueField) K).ExactAt (-1))
    (hp : (SchemeFoundations.PerfectComplex.baseChange (algebraMap A s.asIdeal.ResidueField) K).ExactAt 1) :
    ∃ L : Cochain (↑A), BoundedFiniteProjective L ∧ IsZero (L.X (-1)) ∧ IsZero (L.X 1) ∧
      ∃ i : L ⟶ K, QuasiIso i ∧ ∀ {B : CommRingCat.{u}} (φ : A ⟶ B),
        QuasiIso ((extendComplex φ).map i) := by
  obtain ⟨c,hc,h⟩ := CohBase.restrictDegrees K hK s
  rw [hs] at hc
  obtain ⟨L,hL,hz,i,r,hir,⟨hr⟩⟩ := h (RingHom.id A) (IsLocalRing.notMem_maximalIdeal.mp hc)
  let E : HomotopyEquiv L _ := ⟨i,r,Homotopy.ofEq hir,hr⟩
  let e := ((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsId A) (.up ℤ)) ≪≫
    Functor.mapHomologicalComplexIdIso _ _).app K
  have hi : QuasiIso i := E.quasiIso_hom
  refine ⟨L,hL,hz _ hm,hz _ hp,i ≫ e.hom, inferInstance, ?_⟩
  intro B φ
  let G := extendComplex φ
  have ht : Homotopy (G.map r ≫ G.map i) (𝟙 _) := by
    rw [← G.map_comp, ← G.map_id]
    exact (extension φ).mapHomotopy hr
  let D : HomotopyEquiv (G.obj L) _ :=
    ⟨G.map i,G.map r,Homotopy.ofEq (by rw [← G.map_comp, hir, G.map_id]),ht⟩
  have : QuasiIso (G.map i) := D.quasiIso_hom
  rw [Functor.map_comp]
  infer_instance

open scoped ChangeOfRings

/-- Test the coordinate comparison after the injective Čech augmentation.
The tensor comparison on zero-cochains is adjoint to restriction of sections. -/
private lemma compareSections {J : Type u} [LinearOrder J] {p : X ⟶ Spec A}
    {U : J → X.Opens} (hu : iSup U = ⊤) {F : X.Modules}
    {L : Cochain (↑A)} (hm : IsZero (L.X (-1))) (hp : IsZero (L.X 1))
    (f : L ⟶ (cechNat p U F).extend intEmbedding)
    (e : L.X 0 ≅ (sectionsFunctor (Over.mk p)).obj F)
    (he : e.hom ≫ sectionAugmentation (X := Over.mk p) U F =
        f.f 0 ≫ ((cechNat p U F).extendXIso intEmbedding
          (show intEmbedding.f 0 = (0 : ℤ) by simp [intEmbedding])).hom)
    {φ : A ⟶ B} (T : BaseExtension p φ) [QuasiIso ((extendComplex φ).map f)]
    (c : (extendComplex φ).obj ((cechNat p U F).extend intEmbedding) ≅
      (cechNat T.structureMap (T.cover U) (T.coefficient F)).extend intEmbedding)
    (hc : IsCechTensorComparison φ p T.structureMap T.projection T.cartesian.w U
        (F := F) (G := T.coefficient F)
        ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F) c.hom) :
    ∃ d : (extension φ).obj (L.X 0) ≅
        (sectionsFunctor (Over.mk T.structureMap)).obj (T.coefficient F),
      ∀ x : L.X 0, d.hom ((1 : B) ⊗ₜ[A,φ.hom] x) =
        pullSection (M := F) T.projection (e.hom x) := by
  let G := T.coefficient F
  let q := T.structureMap
  let V := T.cover U
  have hv : iSup V = ⊤ := by
    change (⨆ j, T.projection ⁻¹ᵁ U j) = ⊤
    rw [← Scheme.Hom.preimage_iSup, hu]
    rfl
  obtain ⟨d,hd⟩ := coordinateIso q V hv G (L := (extendComplex φ).obj L)
    ((extension φ).map_isZero hm) ((extension φ).map_isZero hp)
    ((extendComplex φ).map f ≫ c.hom)
  refine ⟨d, fun x => ?_⟩
  let a := sectionAugmentation (X := Over.mk q) V G
  have ha : Mono a := by
    have := cechZeroCycleAugmentation_isIso (Over.mk q) V hv G
    have eq : cechZeroCycleAugmentation (Over.mk q) V G ≫ (cechNat q V G).iCycles 0 = a :=
      (cechNat q V G).liftCycles_i _ 1 ((ComplexShape.up ℕ).next_eq' (by decide))
        (cechZeroAugmentation_closed (Over.mk q) V G)
    rw [← eq]
    infer_instance
  apply (ModuleCat.mono_iff_injective a).mp ha
  let α := (Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F
  have h := sectionAugmentation_pullback (X := Over.mk p) (Y := Over.mk q)
    φ.hom T.projection T.cartesian.w U (F := F) (G := G) α
  have H := hc 0
  change _ = (cechRestriction φ p q T.projection T.cartesian.w U (F := F) (G := G) α).f 0 at H
  change _ ≫ (cechRestriction φ p q T.projection T.cartesian.w U (F := F) (G := G) α).f 0 = _ at h
  rw [← H] at h
  have h' := congrArg (fun t => e.hom ≫ t) h
  rw [← Category.assoc, he] at h'
  have hx := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h') x
  have hy := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hd) ((1 : B) ⊗ₜ[A,φ.hom] x)
  refine hy.trans (Eq.trans ?_ hx)
  let E := (cechNat p U F).extendXIso intEmbedding
    (show intEmbedding.f 0 = (0 : ℤ) by simp [intEmbedding])
  let D := (cechNat q V G).extendXIso intEmbedding
    (show intEmbedding.f 0 = (0 : ℤ) by simp [intEmbedding])
  change D.hom (c.hom.f 0 ((1 : B) ⊗ₜ[A,φ.hom] f.f 0 x)) =
    D.hom (c.hom.f 0 ((1 : B) ⊗ₜ[A,φ.hom] E.inv (E.hom (f.f 0 x))))
  rw [Iso.hom_inv_id_apply]

private abbrev Sec (p : X ⟶ Spec A) (F : X.Modules) :=
  (sectionsFunctor (Over.mk p)).obj F

/-- Only exactness in degrees −1 and 1 on the closed fibre is needed. The
first follows from the nonnegative Čech complex and the second is the hypothesis. -/
private lemma model (A : CommRingCat.{u}) [IsArtinianRing A] [IsLocalRing A]
    (F : (line A).left.Modules) (hf : IsFiniteLocallyFree F) (hz : special F) :
    ∃ M : ModuleCat.{u} A, Module.Finite A M ∧ Module.Free A M ∧
      ∃ e : M ≅ Sec (line A).hom F,
      ∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension (line A).hom φ),
        IsZero ((cohomology ⊤ 1).obj (T.coefficient F)) ∧
        ∃ d : (extension φ).obj M ≅ Sec T.structureMap (T.coefficient F),
          ∀ x : M, d.hom ((1 : B) ⊗ₜ[A,φ.hom] x) =
            pullSection (M := F) T.projection (e.hom x) := by
  let p := (line A).hom
  have : IsProper p := SchemeFoundations.ProperProjectiveSpace.isProper (Spec A) 1
  have : Flat p := lineFlat A
  have : IsLocallyNoetherian (line A).left := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨K,hK,hm,hb,_⟩ := CohBase.proper p F (coherent_of_finiteLocallyFree hf) (relFlat p F hf)
  obtain ⟨k,U,hu,ha,f,hf₀,hf',r,t,c,hc,_⟩ := hm
  let s : PrimeSpectrum A := ⟨IsLocalRing.maximalIdeal A, inferInstance⟩
  let T₀ := residueExtension p s
  let φ₀ := CommRingCat.ofHom (algebraMap A s.asIdeal.ResidueField)
  have hneg : ((extendComplex φ₀).obj K).ExactAt (-1) := by
    have hzero := SchemeFoundations.AffineCoverCohomology.cechBounded
      T₀.structureMap (T₀.cover U) (T₀.coefficient F) (-1) (.inl (by decide))
    have := hf' φ₀
    exact (quasiIsoAt_iff_exactAt' ((extendComplex φ₀).map f ≫ (c T₀).hom) (-1)
      (ShortComplex.exact_of_isZero_X₂ _ hzero)).mp inferInstance
  obtain ⟨es⟩ := hb T₀ 1
  obtain ⟨L,hL,hl,hr,i,hi,hi'⟩ := reduceModel K hK s rfl hneg
    ((exactAt_iff_isZero_homology _ _).mpr (hz.of_iso es))
  have := (hL.2 0).1
  have := (hL.2 0).2
  obtain ⟨e,he⟩ := coordinateIso p U hu F hl hr (i ≫ f)
  refine ⟨L.X 0, inferInstance, Module.free_of_flat_of_isLocalRing,e,?_⟩
  intro B φ T
  have := hi' φ
  have := hf' φ
  constructor
  · obtain ⟨et⟩ := hb T 1
    have hex : ((extendComplex φ).obj L).ExactAt 1 :=
      ShortComplex.exact_of_isZero_X₂ _ ((extension φ).map_isZero hr)
    have hk := (quasiIsoAt_iff_exactAt ((extendComplex φ).map i) 1 hex).mp inferInstance
    have hz' := ((exactAt_iff_isZero_homology _ _).mp hk).of_iso et.symm
    have hs := ModuleCat.isZero_iff_subsingleton.mp hz'
    exact ModuleCat.isZero_iff_subsingleton.mpr hs
  · have : QuasiIso ((extendComplex φ).map (i ≫ f)) := by
      rw [Functor.map_comp]
      infer_instance
    exact compareSections hu hl hr (i ≫ f) e he T (c T) (hc T).1


private lemma basis_iff {p : X ⟶ Spec A} {F : X.Modules} {n : ℕ}
    {M : Type u} [AddCommGroup M] [Module A M] (e : M ≃ₗ[A] Sec p F)
    (v : Fin n → Γ(F, ⊤)) :
    basis p v ↔ ∃ b : Module.Basis (Fin n) A M, ∀ i, e (b i) = v i := by
  let w : Fin n → Sec p F := v
  have h : groundRingHom (Over.mk p) = ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ le_top).hom :=
    (groundRingHomOpen_top (Over.mk p)).symm.trans
      (Specs.SchemeFoundations.AffineCoverCohomology.groundRingHomOpen_eq p ⊤)
  unfold basis
  rw [← h]
  change Function.Bijective (fun a : Fin n → A => ∑ i, a i • w i) ↔ _
  constructor
  · intro hb
    let l : (Fin n → A) →ₗ[A] Sec p F :=
      { toFun := fun a => ∑ i, a i • w i
        map_add' := by intro a b; simp [add_smul,Finset.sum_add_distrib]
        map_smul' := by intro a b; simp [Finset.smul_sum,smul_smul] }
    let E := LinearEquiv.ofBijective l hb
    refine ⟨(Module.Basis.ofEquivFun E.symm).map e.symm, fun i => ?_⟩
    rw [Module.Basis.map_apply,e.apply_symm_apply,Module.Basis.coe_ofEquivFun]
    change (∑ j, (Pi.single i (1 : A) : Fin n → A) j • w j) = w i
    simp [Pi.single_apply,ite_smul]
  · rintro ⟨b,hb⟩
    have H : (fun a : Fin n → A => ∑ i, a i • w i) =
        ⇑(b.equivFun.symm.trans e) := by
      funext a
      have hw : ∀ i, w i = e (b i) := fun i => (hb i).symm
      simp only [hw,LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply,map_sum,map_smul]
    rw [H]
    exact LinearEquiv.bijective _

/-- Lift each vector in its given position. In a free frame the determinant
reduces to a unit, hence is a unit by locality. -/
private lemma liftBasis {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [Nontrivial S] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] {n : ℕ}
    (h : Function.Surjective (algebraMap R S)) (v : Module.Basis (Fin n) S (S ⊗[R] M)) :
    ∃ w : Module.Basis (Fin n) R M, ∀ i, (1 : S) ⊗ₜ[R] w i = v i := by
  have := IsLocalHom.of_surjective (algebraMap R S) h
  choose t ht using fun i => TensorProduct.mk_surjective R M S h (v i)
  change ∀ i, (1 : S) ⊗ₜ[R] t i = v i at ht
  let a := Module.finBasis R M
  have hn : Module.finrank R M = n := by
    simpa using (Module.finrank_eq_card_basis (a.baseChange S)).symm.trans
      (Module.finrank_eq_card_basis v)
  let b := a.reindex (finCongr hn)
  have hmat : (algebraMap R S).mapMatrix (b.toMatrix t) = (b.baseChange S).toMatrix v := by
    ext i j
    change algebraMap R S (b.repr (t j) i) = (b.baseChange S).repr (v j) i
    rw [← ht,Module.Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
  have hu : IsUnit (b.det t) := by
    rw [← isUnit_map_iff (algebraMap R S), Module.Basis.det_apply, RingHom.map_det,hmat]
    exact (b.baseChange S).isUnit_det v
  obtain ⟨hl,hs⟩ := b.is_basis_iff_det.mpr hu
  exact ⟨Module.Basis.mk hl hs.ge, by simpa only [Module.Basis.mk_apply] using ht⟩

open private tensorExt from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh

theorem sections : Specs.GeoVolumeTwo.EtaLineSections.sections.{u} := by
  intro A _ _ F hf hz
  obtain ⟨M,hfin,hfree,e,h⟩ := model A F hf hz
  constructor
  · let b := Module.finBasis A M
    refine ⟨_, fun i => e.hom (b i), ?_⟩
    exact (basis_iff (F := F) e.toLinearEquiv _).mpr ⟨b, fun _ => rfl⟩
  intro B φ T
  obtain ⟨hzero,d,hd⟩ := h T
  refine ⟨hzero, ?_⟩
  intro n v hv
  obtain ⟨b,hb⟩ := (basis_iff (F := F) e.toLinearEquiv v).mp hv
  letI := φ.hom.toAlgebra
  let D := (tensorExt M B).trans d.toLinearEquiv
  apply (basis_iff (F := T.coefficient F) D _).mpr
  refine ⟨b.baseChange B, fun i => ?_⟩
  rw [Module.Basis.baseChange_apply, ← hb i]
  exact hd (b i)

theorem lift : Specs.GeoVolumeTwo.EtaLineSections.lift.{u} := by
  intro A B _ _ _ _ φ hs _ T F hf hz n v hv
  obtain ⟨M,hfin,hfree,e,h⟩ := model A F hf hz
  obtain ⟨_,d,hd⟩ := h T
  letI := φ.hom.toAlgebra
  let D := (tensorExt M B).trans d.toLinearEquiv
  obtain ⟨b,hb⟩ := (basis_iff (F := T.coefficient F) D v).mp hv
  obtain ⟨w,hw⟩ := liftBasis (R := ↑A) (S := ↑B) (M := ↑M) hs b
  refine ⟨fun i => e.hom (w i), (basis_iff (F := F) e.toLinearEquiv _).mpr
    ⟨w, fun _ => rfl⟩, fun i => ?_⟩
  rw [← hd]
  exact (congrArg D (hw i)).trans (hb i)

end GeoVolumeTwo.EtaLineSections
