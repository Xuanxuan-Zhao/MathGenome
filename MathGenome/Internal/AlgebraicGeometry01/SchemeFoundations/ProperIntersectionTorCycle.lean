import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.EqualCharacteristicIntersection
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.PrimeQuotientReduction
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Regular.Flat
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperIntersectionTorCycle
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularKoszulResolution
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GeometricIntegrality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntersectionDiagonalTor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentTorSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.StalkPrimeFiltrationMultiplicity
import Mathlib.RingTheory.TensorProduct.Finite
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.PolynomialExample
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.SerreIntersectionDimension
import MathGenome.Internal.AlgebraCore.P103.Ch06.NoetherNormalization
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.SerreKoszulEulerFormula
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry BigOperators TensorProduct

universe u

namespace SchemeFoundations.ProperIntersectionTorCycle

open Specs.SchemeFoundations.ProperIntersectionTorCycle
open ChowCycleSpecs
open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler
  (cutoffEuler_symm ringKrullDim_eq_regularLocalDimension tor_vanishes_above)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport
  (tor_finite_length tor_zero tor_support)

noncomputable section

set_option linter.style.haveILetI false

abbrev intersectionCycle : intersectionCycleType.{u} :=
  Specs.SchemeFoundations.ProperIntersectionTorCycle.intersectionCycle

abbrev cycleProduct : cycleProductType.{u} :=
  Specs.SchemeFoundations.ProperIntersectionTorCycle.cycleProduct

theorem smoothStalks : smoothStalksType.{u} := by
  intro k _ P p _ x
  let g : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k k))
  have hg : g = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (algebraMap k k)) = _
    rw [Algebra.algebraMap_self]
    exact Spec.map_id _
  letI : IsIso g := hg ▸ inferInstance
  let h : pullback p g ⟶ P := pullback.fst p g
  letI : IsIso h := (IsPullback.of_hasPullback p g).isIso_fst_of_isIso
  let y := (inv h : P ⟶ pullback p g) x
  haveI : IsRegularLocalRing ((pullback p g).presheaf.stalk y) :=
    SchemeFoundations.regularStalks_afterFieldExtension_of_smooth p k y
  exact IsRegularLocalRing.of_ringEquiv
    (asIso ((inv h : P ⟶ pullback p g).stalkMap x)).commRingCatIsoToRingEquiv

theorem finiteStalkResolution : finiteStalkResolutionType.{u} := by
  intro k _ P _ p _ _ x M _
  obtain ⟨_, h, _, _, hh, _, _⟩ := IntegralSchemeDimension.stalk_dimension k P p x
  let R := P.presheaf.stalk x
  letI : IsRegularLocalRing R := smoothStalks p x
  rcases subsingleton_or_nontrivial M with hzero | hnonzero
  · letI : Subsingleton M := hzero
    letI : Projective M := (ModuleCat.isZero_iff_subsingleton.mpr hzero).projective
    let Q := ProjectiveResolution.self M
    have hterm (j : ℕ) : Subsingleton (Q.complex.X j) := by
      apply ModuleCat.isZero_iff_subsingleton.mp
      by_cases hj : j = 0
      · subst j
        exact ModuleCat.isZero_iff_subsingleton.mpr hzero
      · exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hj
    exact ⟨h, Q, hh, fun j => by haveI := hterm j; infer_instance,
      fun j => by haveI := hterm j; infer_instance, fun j _ => hterm j⟩
  · letI : Nontrivial M := hnonzero
    obtain ⟨e, he⟩ := AdvCommAlg.Depth.exists_depth_eq_nat M
    obtain ⟨Q, hfin, hfree, hQ⟩ :=
      AdvCommAlg.CohenMacaulay.regularLocal_exists_finiteFreeResolution R M h e hh he
    exact ⟨h, Q, hh, hfin, hfree, fun j hj => hQ j ((Nat.sub_le h e).trans_lt hj)⟩

open private restrictStalkLinearMap support_comap_of_semilinearEquiv
  affine_support_preimage eq_of_generic_specializes from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private SchemeFoundations.LineBundles.stalkMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false in
/-- The spectrum of the actual stalk detects the support on generizations of
the given point. -/
lemma coherentStalkSupportSubset {P : Scheme.{u}} [IsLocallyNoetherian P]
    (F : P.Modules) (x : P) (hF : IsCoherent F) :
    Module.Finite (P.presheaf.stalk x) (ModuleStalk F x) ∧
    Module.support (P.presheaf.stalk x) (ModuleStalk F x) ⊆
      P.fromSpecStalk x ⁻¹' moduleSupport F := by
  obtain ⟨ι, W, hcover, hW, hmodels⟩ :=
    (CoherentModules.coherent_iff_finite_affine_cover P F).mp hF
  obtain ⟨i, hi⟩ := hcover.exists_mem x
  obtain ⟨N, hN, ⟨e⟩⟩ := hmodels i
  let f := (hW i).fromSpec
  obtain ⟨p, rfl⟩ : x ∈ Set.range f := (hW i).range_fromSpec.symm ▸ hi
  let R := Γ(P, W i)
  let S := (Spec R).presheaf.stalk p
  let L := ModuleStalk (tilde N) p
  let B := P.presheaf.stalk (f p)
  let M := ModuleStalk F (f p)
  letI : Algebra R S := (StructureSheaf.toStalk R p).hom.toAlgebra
  letI : Module R L := Module.compHom L (algebraMap R S)
  haveI : IsScalarTower R S L := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk R p
  let l : N →ₗ[R] L := StructureSheaf.toStalkₗ R (N : Type u) p
  haveI : IsLocalizedModule p.asIdeal.primeCompl l := by
    change IsLocalizedModule p.asIdeal.primeCompl (tilde.toStalk N p).hom
    infer_instance
  haveI : Module.Finite S L := Module.Finite.of_isLocalizedModule p.asIdeal.primeCompl l
  let σ : B ≃+* S := (asIso (f.stalkMap p)).commRingCatIsoToRingEquiv
  haveI : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  haveI : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv σ.symm
  let a : M →ₛₗ[σ.toRingHom] ModuleStalk (F.restrict f) p := restrictStalkLinearMap f F p
  let b := SchemeFoundations.LineBundles.stalkMap e.inv p
  let m : M →ₛₗ[σ.toRingHom] L := {
    toFun := fun t => b (a t)
    map_add' := fun t v => by rw [map_add, map_add]
    map_smul' := fun c t => by rw [a.map_smulₛₗ, b.map_smul] }
  have ha : Function.Bijective a := ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.restrictStalkNatIso f p).inv.app F)
  have hb : Function.Bijective b := ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} p).map e.inv)
  let E : M ≃ₛₗ[σ.toRingHom] L := LinearEquiv.ofBijective m (hb.comp ha)
  haveI : Module.Finite B M := Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  refine ⟨inferInstance, ?_⟩
  intro q hqMem
  let q' := PrimeSpectrum.comap σ.symm.toRingHom q
  have hq : PrimeSpectrum.comap σ.toRingHom q' = q := by
    apply PrimeSpectrum.ext
    change (q.asIdeal.comap σ.symm.toRingHom).comap σ.toRingHom = q.asIdeal
    rw [Ideal.comap_comap]
    simp
  have hq' : q' ∈ Module.support S L :=
    (support_comap_of_semilinearEquiv σ E q').mp (hq.symm ▸ hqMem)
  have hann : Module.annihilator R N ≤ (Module.annihilator S L).comap (algebraMap R S) := by
    intro c hc
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro t
    obtain ⟨⟨n, d⟩, hd⟩ := IsLocalizedModule.surj p.asIdeal.primeCompl l t
    change (d : R) • t = l n at hd
    apply IsLocalizedModule.smul_injective l d
    change (d : R) • (algebraMap R S c • t) = (d : R) • (0 : L)
    rw [IsScalarTower.algebraMap_smul, smul_comm (d : R) c, hd, ← map_smul,
      Module.mem_annihilator.mp hc n, map_zero, smul_zero]
  have hqR : PrimeSpectrum.comap (algebraMap R S) q' ∈ Module.support R N :=
    Module.mem_support_iff_of_finite.mpr
      (hann.trans (Ideal.comap_mono (Module.mem_support_iff_of_finite.mp hq')))
  rw [← affine_support_preimage F (hW i) N e] at hqR
  change P.fromSpecStalk (f p) q ∈ moduleSupport F
  have eqSpec : (Spec.map (StructureSheaf.toStalk R p)) ≫ f =
      Spec.map (f.stalkMap p) ≫ P.fromSpecStalk (f p) := by
    rw [← Spec.fromSpecStalk_eq']
    exact (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm
  have he : f (PrimeSpectrum.comap (algebraMap R S) q') = P.fromSpecStalk (f p) q := by
    change (Spec.map (StructureSheaf.toStalk R p) ≫ f) q' = _
    rw [eqSpec, Scheme.Hom.comp_apply]
    exact congrArg (P.fromSpecStalk (f p)) hq
  exact he ▸ hqR

private lemma coherentStalkSupport_inter_subset {P : Scheme.{u}} [IsLocallyNoetherian P]
    (F G : P.Modules) (x : P) (hF : IsCoherent F) (hG : IsCoherent G)
    (hx : x ∈ genericPointsIn (moduleSupport F ∩ moduleSupport G)) :
    Module.support (P.presheaf.stalk x) (stalkModule F x) ∩
      Module.support (P.presheaf.stalk x) (stalkModule G x) ⊆
        {IsLocalRing.closedPoint (P.presheaf.stalk x)} := by
  obtain ⟨_, hsF⟩ := coherentStalkSupportSubset F x hF
  obtain ⟨_, hsG⟩ := coherentStalkSupportSubset G x hG
  intro a ha
  obtain ⟨η, hη, hηx⟩ := hx
  let b : ↥(moduleSupport F ∩ moduleSupport G) := ⟨P.fromSpecStalk x a, hsF ha.1, hsG ha.2⟩
  have hsp : b ⤳ η := by
    apply IsInducing.subtypeVal.specializes_iff.mp
    change P.fromSpecStalk x a ⤳ η.1
    exact ((IsLocalRing.specializes_closedPoint a).map (P.fromSpecStalk x).continuous).trans
      (specializes_of_eq (Scheme.fromSpecStalk_closedPoint.trans hηx.symm))
  exact Set.mem_singleton_iff.mpr ((P.fromSpecStalk x).isEmbedding.injective
    ((congrArg Subtype.val (eq_of_generic_specializes hη hsp)).trans
      (hηx.trans Scheme.fromSpecStalk_closedPoint.symm)))

theorem stalkTorFiniteLength : stalkTorFiniteLengthType.{u} := by
  intro P _ F G x hF hG hx q
  obtain ⟨hfinF, _⟩ := coherentStalkSupportSubset F x hF
  obtain ⟨hfinG, _⟩ := coherentStalkSupportSubset G x hG
  exact tor_finite_length (stalkModule F x) (stalkModule G x)
    (coherentStalkSupport_inter_subset F G x hF hG hx) q

theorem stalkTorVanishes : stalkTorVanishesType.{u} := by
  intro k _ P p _ _ F G x hF q hq
  letI : IsRegularLocalRing (P.presheaf.stalk x) := smoothStalks p x
  haveI : Module.Finite (P.presheaf.stalk x) (stalkModule F x) :=
    (coherentStalkSupportSubset F x hF).1
  exact tor_vanishes_above (stalkModule F x) (stalkModule G x) _
    (ringKrullDim_eq_regularLocalDimension _) q hq

theorem intersectionSymm : intersectionSymmType.{u} := by
  classical
  intro P U V _ d i j
  apply Finsupp.ext
  intro x
  change (if _ then torCoefficient (closedModule i) (closedModule j) x.1 else 0) =
    (if _ then torCoefficient (closedModule j) (closedModule i) x.1 else 0)
  rw [show IntersectionSupport j i = IntersectionSupport i j from Set.inter_comm _ _]
  have h : torCoefficient (closedModule i) (closedModule j) x.1 =
      torCoefficient (closedModule j) (closedModule i) x.1 := cutoffEuler_symm _ _ _
  rw [h]

theorem cycleProductAddRight : cycleProductAddRightType.{u} := by
  classical
  intro P _ n r s a b b'
  change a.sum _ = a.sum _ + a.sum _
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro x hx
  refine Finsupp.sum_add_index' (fun y => ?_) (fun y l l' => ?_)
  · simp
  · rw [mul_add, add_zsmul]

theorem cycleProductAddLeft : cycleProductAddLeftType.{u} := by
  classical
  intro P _ n r s a a' b
  change (a + a').sum _ = a.sum _ + a'.sum _
  refine Finsupp.sum_add_index' (fun x => ?_) (fun x m m' => ?_)
  · simp
  · rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intro y hy
    rw [add_mul, add_zsmul]

theorem cycleProductSymm : cycleProductSymmType.{u} := by
  classical
  intro P _ n r s a b x
  by_cases h : HasDimension (pointDim x) (r + s - n)
  · have h' : HasDimension (pointDim x) (s + r - n) := by simpa only [add_comm s r] using h
    rw [toCycle_apply_of_dim _ (⟨x, h⟩ : CyclePoint P _),
      toCycle_apply_of_dim _ (⟨x, h'⟩ : CyclePoint P _)]
    simp only [Specs.SchemeFoundations.ProperIntersectionTorCycle.cycleProduct, Finsupp.sum,
      Finsupp.finsetSum_apply, Finsupp.smul_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro z hz
    rw [mul_comm, intersectionSymm]
    rfl
  · have h' : ¬ HasDimension (pointDim x) (s + r - n) := by simpa only [add_comm s r] using h
    rw [toCycle_apply_of_not_dim _ _ h, toCycle_apply_of_not_dim _ _ h']

/-- Tensoring the two finite injective normalizations gives the dimension
of the tensor product of the affine coordinate rings. -/
private lemma tensorProductDimension (k A B : Type u) [Field k]
    [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (a b : ℕ) (ha : ringKrullDim A = (a : WithBot ℕ∞))
    (hb : ringKrullDim B = (b : WithBot ℕ∞)) :
    ringKrullDim (A ⊗[k] B) = ((a + b : ℕ) : WithBot ℕ∞) := by
  obtain ⟨a', f, hf, hfFin, ha'⟩ := P103.Ch06.NoetherNormalization.normalization_map k A
  obtain ⟨b', g, hg, hgFin, hb'⟩ := P103.Ch06.NoetherNormalization.normalization_map k B
  have ea : a' = a := by exact_mod_cast ha'.symm.trans ha
  have eb : b' = b := by exact_mod_cast hb'.symm.trans hb
  subst a'
  subst b'
  let S := MvPolynomial (Fin a) k ⊗[k] MvPolynomial (Fin b) k
  let h := Algebra.TensorProduct.map f g
  have hi : Function.Injective h := by
    have heq : h.toLinearMap =
        (g.toLinearMap.lTensor A).comp (f.toLinearMap.rTensor (MvPolynomial (Fin b) k)) := by
      ext x y
      simp [h]
    change Function.Injective h.toLinearMap
    rw [heq, LinearMap.coe_comp]
    exact (Module.Flat.lTensor_preserves_injective_linearMap g.toLinearMap hg).comp
      (Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf)
  have hfin : h.toRingHom.Finite := RingHom.Finite.tensorProductMap (f := f) hfFin (g := g) hgFin
  have hdim := P103.Ch04.IntegralDimension.dimension_eq S (A ⊗[k] B)
    h.toRingHom hfin.to_isIntegral
  rw [(RingHom.injective_iff_ker_eq_bot h.toRingHom).mp hi] at hdim
  let e : S ≃ₐ[k] MvPolynomial (Fin (a + b)) k :=
    (MvPolynomial.tensorEquivSum k (Fin a) (Fin b) k).trans
      (MvPolynomial.renameEquiv k finSumFinEquiv)
  exact hdim.trans ((ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)).trans
    ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans
      (P103.Ch06.PolynomialDimension.polynomial_dimension k (a + b))))

private lemma geometricallyIntegralOfAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] : GeometricallyIntegral f := by
  apply (SchemeFoundations.GeometricIntegrality.geometricallyIntegral_iff_isIntegral_algebraicClosure k X f).mpr
  let e := IsAlgClosure.equiv k k (AlgebraicClosure k)
  have he : e.toRingEquiv.toRingHom = algebraMap k (AlgebraicClosure k) := by
    ext a
    simpa using e.commutes a
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) := by
    rw [← he]
    haveI : IsIso (CommRingCat.ofHom e.toRingEquiv.toRingHom) :=
      e.toRingEquiv.toCommRingCatIso.isIso_hom
    infer_instance
  let h := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  letI : IsIso h := (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  exact IsIntegral.of_isIso (inv h)

private lemma dimension_of_nonempty_openImmersion {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (j : X ⟶ Y) [IsOpenImmersion j] [Nonempty X] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  let W := j.opensRange
  let e : X ≃ₜ W := j.isOpenEmbedding.isEmbedding.toHomeomorph
  letI : Nonempty W := Nonempty.map e inferInstance
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).trans
    (IntegralSchemeDimension.open_dimension k Y f W)

theorem integralProductDimension : integralProductDimensionType.{u} := by
  intro k _ _ U V _ _ f g _ _ _ _ a b ha hb
  letI : GeometricallyIntegral f := geometricallyIntegralOfAlgClosed f
  letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian g
  letI : IsIntegral (pullback f g) := inferInstance
  refine ⟨inferInstance, ?_⟩
  let P := pullback f g
  let p : P ⟶ Spec (.of k) := pullback.fst f g ≫ f
  obtain ⟨R, aU, hU, hneU, _⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := genericPoint U) (U := ⊤) trivial
  obtain ⟨T, aV, hV, hneV, _⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := genericPoint V) (U := ⊤) trivial
  haveI : Nonempty (Spec R) := ⟨hneU.choose⟩
  haveI : Nonempty (Spec T) := ⟨hneV.choose⟩
  letI : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion aU
  letI : IsIntegral (Spec T) := isIntegral_of_isOpenImmersion aV
  letI : IsDomain R := (affine_isIntegral_iff R).mp inferInstance
  letI : IsDomain T := (affine_isIntegral_iff T).mp inferInstance
  letI : Algebra k R := (Spec.preimage (aU ≫ f)).hom.toAlgebra
  letI : Algebra k T := (Spec.preimage (aV ≫ g)).hom.toAlgebra
  let f' := Spec.map (CommRingCat.ofHom (algebraMap k R))
  let g' := Spec.map (CommRingCat.ofHom (algebraMap k T))
  have hf' : f' = aU ≫ f := by
    dsimp only [f', RingHom.algebraMap_toAlgebra]
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hg' : g' = aV ≫ g := by
    dsimp only [g', RingHom.algebraMap_toAlgebra]
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hfType : LocallyOfFiniteType f' := hf' ▸ inferInstanceAs (LocallyOfFiniteType (aU ≫ f))
  have hgType : LocallyOfFiniteType g' := hg' ▸ inferInstanceAs (LocallyOfFiniteType (aV ≫ g))
  haveI : Algebra.FiniteType k R :=
    RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hfType)
  haveI : Algebra.FiniteType k T :=
    RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hgType)
  let e : pullback f' g' ≅ Spec (.of (R ⊗[k] T)) := pullbackSpecIso k R T
  let m : pullback f' g' ⟶ P := pullback.map f' g' f g aU aV (𝟙 _)
    (by simpa only [Category.comp_id] using hf') (by simpa only [Category.comp_id] using hg')
  let l : Spec (.of (R ⊗[k] T)) ⟶ P := e.inv ≫ m
  have hR : ringKrullDim R = (a : WithBot ℕ∞) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (dimension_of_nonempty_openImmersion f aU).trans ha
  have hT : ringKrullDim T = (b : WithBot ℕ∞) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (dimension_of_nonempty_openImmersion g aV).trans hb
  have hRT := tensorProductDimension k R T a b hR hT
  haveI : Nonempty (Spec (.of (R ⊗[k] T))) := by
    change Nonempty (PrimeSpectrum (R ⊗[k] T))
    apply not_isEmpty_iff.mp
    intro h
    haveI := h
    have hh : ringKrullDim (R ⊗[k] T) = ⊥ := Order.krullDim_eq_bot
    rw [hRT] at hh
    exact WithBot.coe_ne_bot hh
  have hd := dimension_of_nonempty_openImmersion p l
  change topologicalKrullDim (PrimeSpectrum (R ⊗[k] T)) = _ at hd
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hRT] at hd
  exact hd.symm

open private pointDim_residue_trdeg residueFieldAlgebraIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open SchemeFoundations.Specs.IntegralSchemeDimension (residueFieldAlgebra)
open P103.Specs.Ch06.DimensionConventions (moduleDimensionValue)

private lemma fromSpecStalk_congr {P : Scheme.{u}} {x y : P} (h : x = y) :
    Spec.map (P.presheaf.stalkCongr (Inseparable.of_eq h)).hom ≫ P.fromSpecStalk x =
      P.fromSpecStalk y := by
  subst y
  simp [TopCat.Presheaf.stalkCongr]

/-- At a generic point of the closed intersection, the two closed-immersion
kernels cut out a subset of the closed point in the ambient local spectrum. -/
private lemma intersectionStalkSupport {P U V : Scheme.{u}}
    (i : U ⟶ P) [IsClosedImmersion i] (j : V ⟶ P) [IsClosedImmersion j]
    (y : U) (z : V) (h : j z = i y)
    (hx : i y ∈ genericPointsIn (IntersectionSupport i j)) :
    let R := P.presheaf.stalk (i y)
    let σ := (i.stalkMap y).hom
    let τ := (P.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom ≫ j.stalkMap z
    Module.support R (R ⧸ RingHom.ker σ) ∩ Module.support R (R ⧸ RingHom.ker τ.hom) ⊆
      {IsLocalRing.closedPoint R} := by
  intro R σ τ
  have ht : Function.Surjective τ :=
    (j.stalkMap_surjective z).comp (ConcreteCategory.bijective_of_isIso _).surjective
  simp only [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  rw [← range_comap_of_surjective _ _ (i.stalkMap_surjective y),
    ← range_comap_of_surjective _ _ ht]
  intro a ha
  obtain ⟨b, hb⟩ := ha.1
  obtain ⟨c, hc⟩ := ha.2
  obtain ⟨η, hη, hηx⟩ := hx
  have eqI : i (U.fromSpecStalk y b) = P.fromSpecStalk (i y) a := by
    rw [← hb]
    exact congrArg (fun f : Spec (U.presheaf.stalk y) ⟶ P => f b)
      (Scheme.SpecMap_stalkMap_fromSpecStalk i).symm
  have eqJ : j (V.fromSpecStalk z c) = P.fromSpecStalk (i y) a := by
    rw [← hc]
    have hcSpec : Spec.map τ ≫ P.fromSpecStalk (i y) = V.fromSpecStalk z ≫ j := by
      dsimp only [τ]
      rw [Spec.map_comp, Category.assoc, fromSpecStalk_congr,
        Scheme.SpecMap_stalkMap_fromSpecStalk]
      exact h.symm
    exact congrArg (fun f : Spec (V.presheaf.stalk z) ⟶ P => f c) hcSpec.symm
  let w : IntersectionSupport i j := ⟨P.fromSpecStalk (i y) a, ⟨⟨_, eqI⟩, ⟨_, eqJ⟩⟩⟩
  have hsp : w ⤳ η := by
    apply IsInducing.subtypeVal.specializes_iff.mp
    exact ((IsLocalRing.specializes_closedPoint a).map (P.fromSpecStalk (i y)).continuous).trans
      (specializes_of_eq (Scheme.fromSpecStalk_closedPoint.trans hηx.symm))
  exact Set.mem_singleton_iff.mpr ((P.fromSpecStalk (i y)).isEmbedding.injective
    ((congrArg Subtype.val (eq_of_generic_specializes hη hsp)).trans
      (hηx.trans Scheme.fromSpecStalk_closedPoint.symm)))

theorem intersectionDimension : intersectionDimensionType.{u} := by
  intro k _ _ P U V _ _ _ p _ _ _ i _ j _ n a b hn ha hb x hx
  obtain ⟨η, hη, rfl⟩ := hx
  obtain ⟨y, hy⟩ := η.2.1
  obtain ⟨z, hz⟩ := η.2.2
  have hx : i y ∈ genericPointsIn (IntersectionSupport i j) := ⟨η, hη, hy.symm⟩
  have hzy : j z = i y := hz.trans hy.symm
  let R := P.presheaf.stalk (i y)
  let σ := (i.stalkMap y).hom
  let τ := (P.presheaf.stalkCongr (Inseparable.of_eq hzy.symm)).hom ≫ j.stalkMap z
  have ht : Function.Surjective τ :=
    (j.stalkMap_surjective z).comp (ConcreteCategory.bijective_of_isIso _).surjective
  let I := RingHom.ker σ
  let J := RingHom.ker τ.hom
  let M := ModuleCat.of R (R ⧸ I)
  let N := ModuleCat.of R (R ⧸ J)
  let eI := RingHom.quotientKerEquivOfSurjective (i.stalkMap_surjective y)
  let eJ := RingHom.quotientKerEquivOfSurjective ht
  haveI : Nontrivial M := eI.symm.injective.nontrivial
  haveI : Nontrivial N := eJ.symm.injective.nontrivial
  haveI : IsRegularLocalRing R := smoothStalks p (i y)
  have hlen : IsFiniteLength R (M ⊗[R] N) :=
    (CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.isolated_tensor_iff M N).mpr
      (intersectionStalkSupport i j y z hzy hx)
  have hdim := CommutativeAlgebraNotes.Intersection.SerreIntersectionDimension.dimensionBound
    R M N hlen
  have hM : moduleDimensionValue R M = ringKrullDim (U.presheaf.stalk y) := by
    change ringKrullDim (R ⧸ Module.annihilator R (R ⧸ I)) = _
    rw [Ideal.annihilator_quotient]
    exact ringKrullDim_eq_of_ringEquiv eI
  have hN : moduleDimensionValue R N = ringKrullDim (V.presheaf.stalk z) := by
    change ringKrullDim (R ⧸ Module.annihilator R (R ⧸ J)) = _
    rw [Ideal.annihilator_quotient]
    exact ringKrullDim_eq_of_ringEquiv eJ
  rw [hM, hN] at hdim
  obtain ⟨t, hpt, htP⟩ := pointDim_residue_trdeg p (i y)
  obtain ⟨dp, hp, rp, hdp, hhp, htrp, hsumP⟩ :=
    IntegralSchemeDimension.stalk_dimension k P p (i y)
  obtain ⟨du, hu, ru, hdu, hhu, htru, hsumU⟩ :=
    IntegralSchemeDimension.stalk_dimension k U (i ≫ p) y
  obtain ⟨dv, hv, rv, hdv, hhv, htrv, hsumV⟩ :=
    IntegralSchemeDimension.stalk_dimension k V (j ≫ p) z
  letI := residueFieldAlgebra p (i y)
  letI := residueFieldAlgebra (i ≫ p) y
  letI := residueFieldAlgebra p (j z)
  letI := residueFieldAlgebra (j ≫ p) z
  have htr : Algebra.trdeg k (P.residueField (j z)) = (t : Cardinal) := by
    exact (congrArg (fun x : P => letI := residueFieldAlgebra p x
      Algebra.trdeg k (P.residueField x)) hzy).trans htP
  have eP : rp = t := by exact_mod_cast htrp.symm.trans htP
  have eU : ru = t := by
    exact_mod_cast htru.symm.trans ((residueFieldAlgebraIso p i y).trdeg_eq.symm.trans htP)
  have eV : rv = t := by
    exact_mod_cast htrv.symm.trans ((residueFieldAlgebraIso p j z).trdeg_eq.symm.trans htr)
  have ep : dp = n := by exact_mod_cast hdp.symm.trans hn
  have eu : du = a := by exact_mod_cast hdu.symm.trans ha
  have ev : dv = b := by exact_mod_cast hdv.symm.trans hb
  change _ + _ ≤ ringKrullDim (P.presheaf.stalk (i y)) at hdim
  rw [hhu, hhv, hhp, ← Nat.cast_add] at hdim
  have hh : hu + hv ≤ hp := by exact_mod_cast hdim
  change pointDim (i y) = (t : WithBot ℕ∞) at hpt
  rw [← hy, hpt]
  unfold dimBound
  split
  · rename_i hd
    have hnat : ((a : ℤ) + b - n).toNat ≤ t := by omega
    exact_mod_cast hnat
  · exact bot_le

theorem properDimension : properDimensionType.{u} := by
  classical
  intro k _ _ P U V _ _ _ p _ _ _ i _ j _ n a b hn ha hb d hproper
  have hdim (x : P) (hx : x ∈ genericPointsIn (IntersectionSupport i j)) :
      HasDimension (pointDim x) d := by
    have heq := (hproper x hx).antisymm (intersectionDimension p i j n a b hn ha hb x hx)
    obtain ⟨t, ht, _⟩ := pointDim_residue_trdeg p x
    change pointDim x = (t : WithBot ℕ∞) at ht
    by_cases hd : 0 ≤ d
    · exact ⟨hd, heq.trans (ite_eq_left hd)⟩
    · rw [dimBound, ite_eq_right hd, ht] at heq
      exact (WithBot.coe_ne_bot heq).elim
  refine ⟨hdim, fun hd => ?_⟩
  let S : Set P := IntersectionSupport i j
  have hS : IsClosed S := i.isClosedEmbedding.isClosed_range.inter j.isClosedEmbedding.isClosed_range
  have hEmb : IsClosedEmbedding (fun x : ↥S => (x : P)) :=
    IsClosedEmbedding.subtypeVal (X := (P : Type u)) hS
  haveI : QuasiSober ↥S := hEmb.quasiSober
  have he : genericPoints S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (not_le_of_gt hd (hdim v.1 ⟨v, hv, rfl⟩).1)
  have h := genericPoints.closure (α := S)
  rw [he, closure_empty] at h
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have : (⟨x, hx⟩ : S) ∈ (Set.univ : Set S) := trivial
  rw [← h] at this
  exact this

open private pointDim_add_fiber from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

private lemma pointDim_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    pointDim (genericPoint X) = topologicalKrullDim X := by
  unfold pointDim
  rw [genericPoint_closure]
  exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _

private lemma etaleDimension {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (p : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p]
    (e : X ⟶ Y) [Etale e] [QuasiCompact e] [LocallyQuasiFinite e]
    (m : ℕ) (hm : topologicalKrullDim Y = (m : WithBot ℕ∞)) :
    topologicalKrullDim X = (m : WithBot ℕ∞) := by
  let x := genericPoint X
  have ho : IsOpen (Set.range e) := by
    rw [← Set.image_univ]
    exact e.isOpenMap _ isOpen_univ
  have hne : (Set.range e).Nonempty := ⟨e x, ⟨x, rfl⟩⟩
  have hgen : genericPoint Y ∈ Set.range e := ((genericPoint_spec Y).mem_open_set_iff ho).mpr
    (by simpa only [Set.univ_inter] using hne)
  obtain ⟨y, hy⟩ := hgen
  have hs : e x ⤳ genericPoint Y := hy ▸ (genericPoint_specializes y).map e.continuous
  have he : e x = genericPoint Y := (hs.antisymm (genericPoint_specializes (e x))).eq
  have hf : pointDim (X := e.fiber (e x)) (e.asFiber x) = (0 : WithBot ℕ∞) := by
    let T := e.fiber (e x)
    let t := e.asFiber x
    have ht : (closure ({t} : Set T)) = {t} := isClosed_singleton.closure_eq
    change topologicalKrullDim (closure ({t} : Set T)) = _
    rw [ht]
    apply le_antisymm (topologicalKrullDim_zero_of_discreteTopology _)
    haveI : Nonempty (IrreducibleCloseds ({t} : Set T)) :=
      ⟨{(⟨t, rfl⟩ : ↥({t} : Set T))}⟩
    exact Order.krullDim_nonneg
  have hY : ChowCycleGroups.pointDim (e x) = (m : WithBot ℕ∞) := by
    rw [he]
    exact (pointDim_genericPoint Y).trans hm
  have hX := pointDim_add_fiber p e x hY (show ChowCycleGroups.pointDim (e.asFiber x) =
    ((0 : ℕ) : WithBot ℕ∞) from hf)
  exact (pointDim_genericPoint X).symm.trans (by simpa using hX)

theorem etaleCharts : etaleChartsType.{u} := by
  intro k _ _ P _ p _ _ _ n hn x
  obtain ⟨R, f, hOpen, ⟨q, rfl⟩, _⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) trivial
  letI : Algebra k R := (Spec.preimage (f ≫ p)).hom.toAlgebra
  let fk := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have hfk : fk = f ≫ p := by
    dsimp only [fk, RingHom.algebraMap_toAlgebra]
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hs : Smooth fk := hfk ▸ inferInstanceAs (Smooth (f ≫ p))
  haveI : Algebra.Smooth k R :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  letI : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨s, hsq, m, hAlgebra, hTower, hEtale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := q.asIdeal)
  let A := Localization.Away s
  let j : Spec (.of A) ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let l : Spec (.of A) ⟶ P := j ≫ f
  let g : Spec (.of A) ⟶ affineSpace k m :=
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin m) k) A))
  haveI : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  haveI : LocallyQuasiFinite g := (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mpr
    (RingHom.quasiFinite_algebraMap.mpr inferInstance)
  have he : g ≫ affineSpaceToField k m = l ≫ p := by
    simp only [g, affineSpaceToField, l, j, Category.assoc, ← hfk, fk, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq k (MvPolynomial (Fin m) k) A,
      ← IsScalarTower.algebraMap_eq k R A]
  have hq : q ∈ Set.range j := by
    change q ∈ Set.range (PrimeSpectrum.comap (algebraMap R A))
    rw [PrimeSpectrum.localization_away_comap_range A s]
    exact hsq
  obtain ⟨z, hz⟩ := hq
  haveI : Nonempty (Spec (.of A)) := ⟨z⟩
  letI : IsIntegral (Spec (.of A)) := isIntegral_of_isOpenImmersion l
  have hA : topologicalKrullDim (Spec (CommRingCat.of A)) = (n : WithBot ℕ∞) :=
    (dimension_of_nonempty_openImmersion p l).trans hn
  have hAff : topologicalKrullDim (affineSpace k m) = (m : WithBot ℕ∞) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
      (P103.Ch06.PolynomialDimension.polynomial_dimension k m)
  haveI : LocallyOfFiniteType (affineSpaceToField k m) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hdim := etaleDimension (affineSpaceToField k m) g m hAff
  have : m = n := by exact_mod_cast hdim.symm.trans hA
  subst m
  let W := l.opensRange
  have hx : f q ∈ W := ⟨z, congrArg f hz⟩
  let iso := IsOpenImmersion.isoOfRangeEq l W.ι (Scheme.Opens.range_ι W).symm
  refine ⟨W, hx, isAffineOpen_opensRange l, iso.inv ≫ g, inferInstance, ?_⟩
  rw [Category.assoc, he, ← Category.assoc]
  exact congrArg (fun a : W.toScheme ⟶ P => a ≫ p)
    (IsOpenImmersion.isoOfRangeEq_inv_fac l W.ι _)

open _root_.AdvCommAlg.Koszul (coefficientComplex listIdeal)

/-- The Koszul contribution at a point vanishes for a coefficient module
of dimension strictly less than the number of diagonal equations. -/
theorem koszulEuler_eq_zero_of_dimension_lt (R M : Type u)
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (xs : List R)
    (hxs : listIdeal xs ≤ IsLocalRing.maximalIdeal R)
    (hlen : IsFiniteLength R (M ⧸ (listIdeal xs • (⊤ : Submodule R M))))
    (hdim : moduleDimensionValue R M < (xs.length : WithBot ℕ∞)) :
    ∑ j ∈ Finset.range (xs.length + 1), (-1 : ℤ) ^ j *
      ((Module.length R ((coefficientComplex M xs).homology j)).toNat : ℤ) = 0 := by
  open CommutativeAlgebraNotes.Intersection.SerreKoszulEulerFormula in
  exact_mod_cast (serreKoszulEulerFormula R M xs hxs hlen).trans
    (zeroOfDimensionLT R M xs hxs hlen hdim)

/-- When positive Tor vanishes, the coefficient is the length of the ordinary
tensor product of the two stalks. -/
theorem torCoefficient_eq_tensor_length {P : Scheme.{u}} (F G : P.Modules) (x : P)
    (h : ∀ q : ℕ, 0 < q → Subsingleton (stalkTor F G x q)) :
    torCoefficient F G x = ((Module.length (P.presheaf.stalk x)
      (stalkModule F x ⊗[P.presheaf.stalk x] stalkModule G x)).toNat : ℤ) := by
  unfold torCoefficient CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs.cutoffEuler
  rw [Finset.sum_eq_single 0]
  · obtain ⟨e⟩ := tor_zero (stalkModule F x) (stalkModule G x)
    rw [e.length_eq]
    simp
  · intro q _ hq
    haveI := h q (Nat.pos_of_ne_zero hq)
    rw [Module.length_eq_zero]
    simp
  · simp

open Algebra.TensorProduct _root_.AdvCommAlg.Koszul.PolynomialExample in
/-- The regular sequence of coordinate differences generates the ideal of the
affine-space diagonal before localization. -/
lemma polynomialDiagonalRegular (k : Type u) [Field k] (n : ℕ) :
    let A := MvPolynomial (Fin n) k
    let d : List (A ⊗[k] A) := List.ofFn fun i : Fin n =>
      MvPolynomial.X i ⊗ₜ[k] 1 - 1 ⊗ₜ[k] MvPolynomial.X i
    RingTheory.Sequence.IsRegular (A ⊗[k] A) d ∧
      RingHom.ker (lmul' k (S := A)).toRingHom = listIdeal d := by
  classical
  intro A d
  let B := MvPolynomial (Fin n) A
  let f : B →ₐ[A] B := MvPolynomial.aeval fun i =>
    MvPolynomial.C (MvPolynomial.X i) - MvPolynomial.X i
  have hf : f.comp f = AlgHom.id A B := by
    apply MvPolynomial.algHom_ext
    intro i
    change f (f (MvPolynomial.X i)) = MvPolynomial.X i
    have hfi : f (MvPolynomial.X i) = MvPolynomial.C (MvPolynomial.X i) - MvPolynomial.X i :=
      MvPolynomial.aeval_X _ _
    have hfc : f (MvPolynomial.C (MvPolynomial.X i)) = MvPolynomial.C (MvPolynomial.X i) :=
      f.commutes _
    rw [hfi, map_sub, hfc, hfi, sub_sub_cancel]
  let φ : B ≃ₐ[A] B := AlgEquiv.ofAlgHom f f hf hf
  let e : B ≃ₐ[A] A ⊗[k] A := φ.trans (MvPolynomial.algebraTensorAlgEquiv k A).symm
  have hX (i : Fin n) : e (MvPolynomial.X i) =
      MvPolynomial.X i ⊗ₜ[k] 1 - 1 ⊗ₜ[k] MvPolynomial.X i := by
    have he : (MvPolynomial.algebraTensorAlgEquiv k A).symm (MvPolynomial.C (MvPolynomial.X i)) =
        (MvPolynomial.X i : A) ⊗ₜ[k] (1 : A) := by
      change (MvPolynomial.algebraTensorAlgEquiv k A).symm (algebraMap A B (MvPolynomial.X i)) = _
      exact (MvPolynomial.algebraTensorAlgEquiv k A).symm.commutes _
    change (MvPolynomial.algebraTensorAlgEquiv k A).symm (f (MvPolynomial.X i)) = _
    rw [show f (MvPolynomial.X i) = MvPolynomial.C (MvPolynomial.X i) - MvPolynomial.X i
      from MvPolynomial.aeval_X _ _, map_sub, he, MvPolynomial.algebraTensorAlgEquiv_symm_X]
  have hlist : (variableList A n).map e = d := by
    simp only [variableList, d, List.map_ofFn]
    exact congrArg List.ofFn (funext hX)
  have hreg : RingTheory.Sequence.IsRegular (A ⊗[k] A) ((variableList A n).map e) := by
    apply (AddEquiv.isRegular_congr (R := B) (S := A ⊗[k] A) (e := e.toAddEquiv) ?_).mp
    · exact variableList_regular A n
    · apply List.forall₂_map_right_iff.mpr
      exact List.forall₂_same.mpr (fun r _ a => e.map_mul r a)
  refine ⟨hlist ▸ hreg, ?_⟩
  let I := listIdeal (variableList A n)
  let ev : B →ₐ[A] A := MvPolynomial.aeval (fun _ : Fin n => (0 : A))
  have heval : (lmul'' k (S := A)).comp e.toAlgHom = ev := by
    apply MvPolynomial.algHom_ext
    intro i
    change lmul' k (S := A) (e (MvPolynomial.X i)) = ev (MvPolynomial.X i)
    rw [hX]
    erw [MvPolynomial.aeval_X]
    simp
  have hker : RingHom.ker ev.toRingHom = I := by
    ext a
    change ev a = 0 ↔ a ∈ I
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => (quotientCoefficientsEquiv (A := A) (r := n)).injective
      (h.trans (map_zero _).symm), fun h => congrArg quotientCoefficientsEquiv h |>.trans (map_zero _)⟩
  have hmap : I.map e.toRingEquiv.toRingHom = listIdeal d := by
    dsimp only [I]
    simp only [← hlist, listIdeal, Ideal.map_span]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    rfl
  rw [← hmap, ← Ideal.map_comap_of_surjective e.toRingEquiv.toRingHom e.surjective
    (RingHom.ker (lmul' k (S := A)).toRingHom)]
  congr 1
  rw [RingHom.comap_ker]
  exact (congrArg (fun f : B →ₐ[A] A => RingHom.ker f.toRingHom) heval).trans hker

/-- Restriction along the closed diagonal's quotient stalk leaves lengths unchanged. -/
theorem diagonalStalkLength {P S : Scheme.{u}} (p : P ⟶ S) [IsSeparated p] (x : P)
    (M : ModuleCat.{u} (P.presheaf.stalk x)) :
    let δ := pullback.diagonal p
    let A := (pullback p p).presheaf.stalk (δ x)
    let B := P.presheaf.stalk x
    letI : Algebra A B := (δ.stalkMap x).hom.toAlgebra
    letI : Module A M := Module.compHom M (δ.stalkMap x).hom
    Module.length A M = Module.length B M := by
  intro δ A B
  letI : Algebra A B := (δ.stalkMap x).hom.toAlgebra
  letI : Module A M := Module.compHom M (δ.stalkMap x).hom
  letI : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.length_eq_of_surjective (δ.stalkMap_surjective x)

theorem diagonalTorComparison : diagonalTorComparisonType.{u} := by
  intro k _ P p _ _ F G hF hG x
  dsimp only
  intro z hz hker q
  exact ⟨IntersectionDiagonalTor.diagonalHomologyEquiv p F G hF hG x z hz hker q,
    diagonalStalkLength p x (ModuleCat.of (P.presheaf.stalk x) (stalkTor F G x q))⟩

/-- The affine and stalk comparisons for a Tor sheaf force its support
to lie in the intersection of the two module supports. -/
theorem torSheaf_support_subset {P : Scheme.{u}} (F G T : P.Modules) (q : ℕ)
    (h : IsTorSheaf F G T q) : moduleSupport T ⊆ moduleSupport F ∩ moduleSupport G := by
  intro x hx
  obtain ⟨e⟩ := h.2.2 x
  haveI : Nontrivial (ModuleStalk T x) := hx
  haveI : Nontrivial (stalkTor F G x q) := e.injective.nontrivial
  have hc := tor_support (stalkModule F x) (stalkModule G x) q
    (IsLocalRing.closedPoint_mem_support (R := (P.presheaf.stalk x : Type u))
      (M := stalkTor F G x q))
  have hn {H : P.Modules}
      (hH : IsLocalRing.closedPoint (P.presheaf.stalk x) ∈
        Module.support (P.presheaf.stalk x) (stalkModule H x)) : x ∈ moduleSupport H := by
    change Nontrivial (stalkModule H x)
    by_contra! Hzero
    haveI : Subsingleton (stalkModule H x) := Hzero
    rw [Module.support_eq_empty] at hH
    exact hH
  exact ⟨hn hc.1, hn hc.2⟩

theorem coherentTor : coherentTorType.{u} := by
  intro P _ F G q hF hG
  obtain ⟨T, hT⟩ := CoherentTorSheaves.existsTorSheaf F G q hF hG
  exact ⟨T, hT, torSheaf_support_subset F G T q hT⟩

/-- The source's support bound for coherent modules makes their top cycles
a properly intersecting pair. -/
theorem moduleCyclesMeetProperly {P : Scheme.{u}} [IsNoetherian P] (n : ℕ)
    (F G : P.Modules) (r s : ℤ) (hF : IsCoherent F) (hG : IsCoherent G)
    (h : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤ dimBound (r + s - n)) :
    CyclesMeetProperly n (moduleCycle r F) (moduleCycle s G) := by
  classical
  have hmem (H : P.Modules) (hH : IsCoherent H) (t : ℤ) (z : CyclePoint P t)
      (hz : z ∈ (moduleCycle t H).support) :
      closure ({z.1} : Set P) ⊆ moduleSupport H := by
    apply closure_minimal _ (ChowCycleGroups.moduleSupportClosed H hH)
    rw [Set.singleton_subset_iff]
    have hne := Finsupp.mem_support_iff.mp hz
    change (if z.1 ∈ genericPointsIn (closure (moduleSupport H)) then
      ((Module.length (P.presheaf.stalk z.1) (ModuleStalk H z.1)).toNat : ℤ) else 0) ≠ 0 at hne
    rw [(ChowCycleGroups.moduleSupportClosed H hH).closure_eq] at hne
    split at hne
    · rename_i hg
      obtain ⟨w, _, hw⟩ := hg
      exact hw ▸ w.property
    · exact (hne rfl).elim
  intro x hx y hy z hz
  let A := closure ({x.1} : Set P) ∩ closure ({y.1} : Set P)
  have hA : IsClosed A := isClosed_closure.inter isClosed_closure
  have hzA : z ∈ A := by
    obtain ⟨w, _, hw⟩ := hz
    exact hw ▸ w.property
  have hzC : closure ({z} : Set P) ⊆ A := closure_minimal
    (Set.singleton_subset_iff.mpr hzA) hA
  have hsub : closure ({z} : Set P) ⊆ moduleSupport F ∩ moduleSupport G :=
    hzC.trans (Set.inter_subset_inter (hmem F hF r x hx) (hmem G hG s y hy))
  exact (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans h

private def pointMap {X : Scheme.{u}} {R : CommRingCat.{u}}
    (x : X) (φ : X.presheaf.stalk x ⟶ R) : Spec R ⟶ X :=
  Spec.map φ ≫ X.fromSpecStalk x

@[simp]
private lemma pointMap_closedPoint {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
    (x : X) (φ : X.presheaf.stalk x ⟶ R) [IsLocalHom φ.hom] :
    pointMap x φ (IsLocalRing.closedPoint R) = x := by
  exact congrArg Sigma.fst ((SpecToEquivOfLocalRing X R).apply_symm_apply
    (⟨x, φ, inferInstance⟩))

private lemma pointMap_comp {X Y : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
    (x : X) (φ : X.presheaf.stalk x ⟶ R) (f : X ⟶ Y) :
    pointMap x φ ≫ f = pointMap (f x) (f.stalkMap x ≫ φ) := by
  change (Spec.map φ ≫ X.fromSpecStalk x) ≫ f =
    Spec.map (f.stalkMap x ≫ φ) ≫ Y.fromSpecStalk (f x)
  rw [Spec.map_comp, Category.assoc, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]

private lemma pointMap_congr {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
    (x y : X) (h : x = y)
    (φ : X.presheaf.stalk y ⟶ R) :
    pointMap x ((X.presheaf.stalkCongr (Inseparable.of_eq h)).hom ≫ φ) =
      pointMap y φ := by
  subst y
  simp [TopCat.Presheaf.stalkCongr]

private lemma pointMap_inj {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
    (x : X) (φ ψ : X.presheaf.stalk x ⟶ R) [IsLocalHom φ.hom] [IsLocalHom ψ.hom]
    (h : pointMap x φ = pointMap x ψ) : φ = ψ := by
  let F := SpecToEquivOfLocalRing X R
  have H : (⟨x, ⟨φ, inferInstance⟩⟩ : Σ y, {p : X.presheaf.stalk y ⟶ R // IsLocalHom p.hom}) =
      ⟨x, ⟨ψ, inferInstance⟩⟩ := F.symm.injective h
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp H).2)

/-- Stalk ideal of a closed immersion after an arbitrary base change. -/
lemma ker_stalkMap_of_isPullback {P X Y S : Scheme.{u}}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} [IsClosedImmersion g]
    (h : IsPullback a b f g) (t : P)
    (e : f (a t) = g (b t) := congrArg (fun l : P ⟶ S => l t) h.w) :
    RingHom.ker (a.stalkMap t).hom =
      (RingHom.ker (((S.presheaf.stalkCongr (Inseparable.of_eq e)).hom) ≫
        g.stalkMap (b t)).hom).map (f.stalkMap (a t)).hom := by
  classical
  haveI : IsClosedImmersion a := MorphismProperty.of_isPullback h.flip inferInstance
  let R := S.presheaf.stalk (f (a t))
  let A := X.presheaf.stalk (a t)
  let B := Y.presheaf.stalk (b t)
  let D := P.presheaf.stalk t
  let i : R ⟶ A := f.stalkMap (a t)
  let c := (S.presheaf.stalkCongr (Inseparable.of_eq e)).hom
  let j : R ⟶ B := c ≫ g.stalkMap (b t)
  let a' : A ⟶ D := a.stalkMap t
  let b' : B ⟶ D := b.stalkMap t
  have comp : i ≫ a' = j ≫ b' := by
    change f.stalkMap (a t) ≫ a.stalkMap t = (c ≫ g.stalkMap (b t)) ≫ b.stalkMap t
    rw [← Scheme.Hom.stalkMap_comp, Category.assoc, ← Scheme.Hom.stalkMap_comp]
    exact Scheme.Hom.stalkMap_congr_hom (a ≫ f) (b ≫ g) h.w t
  let I := (RingHom.ker j.hom).map i.hom
  have incl : I ≤ RingHom.ker a'.hom := by
    apply Ideal.map_le_iff_le_comap.mpr
    rw [RingHom.comap_ker, ← CommRingCat.hom_comp, comp]
    intro r hr
    change b' (j r) = 0
    rw [show j r = 0 from hr, map_zero]
  let Q : CommRingCat := .of (A ⧸ I)
  haveI : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (RingHom.ker_ne_top _) incl)
  let m : A ⟶ Q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  haveI : IsLocalRing Q := IsLocalRing.of_surjective' m.hom Ideal.Quotient.mk_surjective
  haveI : IsLocalHom m.hom := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hj : Function.Surjective j.hom :=
    (g.stalkMap_surjective (b t)).comp (ConcreteCategory.bijective_of_isIso c).2
  let jQ := RingHom.quotientKerEquivOfSurjective hj
  let vl : (R ⧸ RingHom.ker j.hom) →+* Q :=
    Ideal.Quotient.lift (RingHom.ker j.hom) (i ≫ m).hom (by
      intro r hr
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_map_of_mem _ hr)
  let v : B ⟶ Q := CommRingCat.ofHom (vl.comp jQ.symm.toRingHom)
  have hv : j ≫ v = i ≫ m := by
    apply CommRingCat.hom_ext
    ext r
    change vl (jQ.symm (j.hom r)) = (i ≫ m).hom r
    rw [show j.hom r = jQ (Ideal.Quotient.mk _ r) from rfl, RingEquiv.symm_apply_apply]
    rfl
  haveI : IsLocalHom i.hom := inferInstanceAs (IsLocalHom (f.stalkMap (a t)).hom)
  haveI : IsLocalHom (i ≫ m).hom := CommRingCat.isLocalHom_comp i m
  haveI : IsLocalHom v.hom := by
    constructor
    intro s hs
    obtain ⟨r, rfl⟩ := hj s
    apply j.hom.isUnit_map
    exact IsLocalHom.map_nonunit (f := (i ≫ m).hom) r
      ((congrArg (fun p : R ⟶ Q => p r) hv) ▸ hs)
  let U := pointMap (a t) m
  let V := pointMap (b t) v
  have hUV : U ≫ f = V ≫ g := by
    rw [pointMap_comp, pointMap_comp, ← hv, show j = c ≫ g.stalkMap (b t) from rfl, Category.assoc]
    exact pointMap_congr _ _ e _
  let l := h.lift U V hUV
  have hl : l ≫ a = U := h.lift_fst U V hUV
  have ht : l (IsLocalRing.closedPoint Q) = t := by
    apply a.isClosedEmbedding.injective
    exact (congrArg (fun q : Spec Q ⟶ X => q (IsLocalRing.closedPoint Q)) hl).trans
      (pointMap_closedPoint _ _)
  let w : D ⟶ Q :=
    (P.presheaf.stalkCongr (Inseparable.of_eq ht.symm)).hom ≫ Scheme.stalkClosedPointTo l
  have hL : pointMap t w = l := by
    dsimp only [w]
    rw [pointMap_congr _ _ ht.symm]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk l
  let d := (P.presheaf.stalkCongr (Inseparable.of_eq ht.symm)).hom
  haveI : IsLocalHom d.hom := isLocalHom_of_isIso d
  haveI : IsLocalHom w.hom := CommRingCat.isLocalHom_comp d (Scheme.stalkClosedPointTo l)
  haveI : IsLocalHom a'.hom := inferInstanceAs (IsLocalHom (a.stalkMap t).hom)
  haveI : IsLocalHom (a' ≫ w).hom := CommRingCat.isLocalHom_comp a' w
  have hm : a' ≫ w = m := pointMap_inj _ _ _ (by
    change pointMap (a t) (a.stalkMap t ≫ w) = pointMap (a t) m
    rw [← pointMap_comp, hL, hl])
  apply le_antisymm _ incl
  intro r hr
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change m r = 0
  rw [← hm, CommRingCat.comp_apply, show a' r = 0 from hr, map_zero]


private abbrev globalToStalk (R : CommRingCat.{u}) (x : Spec R) :
    R ⟶ (Spec R).presheaf.stalk x :=
  (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial

private lemma globalToStalk_flat (R : CommRingCat.{u}) (x : Spec R) :
    (globalToStalk R x).hom.Flat := by
  haveI : x.asIdeal.IsPrime := x.isPrime
  have h := Spec.algebraMap_stalkIso_inv x
  change _ = globalToStalk R x at h
  rw [← h, CommRingCat.hom_comp]
  apply RingHom.Flat.comp
  · have hf : Module.Flat R (Localization.AtPrime x.asIdeal) :=
      IsLocalization.flat _ x.asIdeal.primeCompl
    exact RingHom.flat_algebraMap_iff.mpr hf
  · exact RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)

private lemma ker_spec_stalkMap {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : Function.Surjective f) (x : Spec S) :
    RingHom.ker ((Spec.map f).stalkMap x).hom =
      (RingHom.ker f.hom).map (globalToStalk R ((Spec.map f) x)).hom := by
  let p : PrimeSpectrum R := x.comap f.hom
  have hp : p.asIdeal.IsPrime := p.isPrime
  have hx : x.asIdeal.IsPrime := x.isPrime
  let Rₚ := Localization.AtPrime p.asIdeal
  let Sₓ := Localization.AtPrime x.asIdeal
  let e : (Spec R).presheaf.stalk p ≅ CommRingCat.of Rₚ := Spec.stalkIso R p
  let j : Rₚ →+* Sₓ := Localization.localRingHom p.asIdeal x.asIdeal f.hom rfl
  have hj : RingHom.ker j = (RingHom.ker f.hom).map (algebraMap R Rₚ) := by
    have hsub : Submonoid.map f.hom p.asIdeal.primeCompl = x.asIdeal.primeCompl :=
      Ideal.map_primeCompl_comap_of_surjective _ hf _
    exact IsLocalization.ker_map Sₓ f.hom hsub
  have h : e.hom ≫ CommRingCat.ofHom j ≫ (Spec.stalkIso S x).inv = (Spec.map f).stalkMap x :=
    Scheme.localRingHom_comp_stalkIso f x
  rw [← h]
  change RingHom.ker (((Spec.stalkIso S x).inv.hom).comp (j.comp e.hom.hom)) = _
  rw [RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso (Spec.stalkIso S x).inv).1]
  rw [← RingHom.comap_ker, hj]
  let E := e.commRingCatIsoToRingEquiv
  change ((RingHom.ker f.hom).map (algebraMap R Rₚ)).comap E.symm.symm =
    (RingHom.ker f.hom).map (globalToStalk R p).hom
  rw [Ideal.comap_symm E.symm]
  change ((RingHom.ker f.hom).map (algebraMap R Rₚ)).map E.symm.toRingHom = _
  rw [Ideal.map_map]
  congr 1
  exact congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv p)


private lemma globalToStalk_congr (R : CommRingCat.{u}) {x y : Spec R} (h : x = y) :
    globalToStalk R x ≫ ((Spec R).presheaf.stalkCongr (Inseparable.of_eq h)).hom =
      globalToStalk R y := by
  subst y
  simp [TopCat.Presheaf.stalkCongr]

private lemma map_listIdeal {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : List R) :
    (listIdeal l).map f = listIdeal (l.map f) := by
  simp only [listIdeal, Ideal.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem etaleDiagonalEquations : etaleDiagonalEquationsType.{u} := by
  intro k _ W n e _ x f δ A zs
  let B := MvPolynomial (Fin n) k
  let T := B ⊗[k] B
  let S := affineSpace k n
  let p := affineSpaceToField k n
  let Z := pullback f f
  let m := pullback.map f f p p e e (𝟙 _) (by simp [f, p]) (by simp [f, p])
  let a : pullback e e ⟶ Z :=
    pullback.map e e f f (𝟙 W) (𝟙 W) p (by simp [f, p]) (by simp [f, p])
  let b : pullback e e ⟶ S := pullback.fst e e ≫ e
  let d := pullbackSpecIso k B B
  let g : Z ⟶ Spec (.of T) := m ≫ d.hom
  let μ : CommRingCat.of T ⟶ CommRingCat.of B :=
    CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := B)).toRingHom
  have hμ : Function.Surjective μ := by
    intro r
    refine ⟨r ⊗ₜ[k] 1, ?_⟩
    change (Algebra.TensorProduct.lmul' k (S := B)) (r ⊗ₜ[k] 1) = r
    rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
  haveI : IsClosedImmersion (Spec.map μ) := IsClosedImmersion.spec_of_surjective μ hμ
  have hdiag : pullback.diagonal p ≫ d.hom = Spec.map μ := by
    rw [AlgebraicGeometry.diagonal_SpecMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hPB : IsPullback a b g (Spec.map μ) := by
    have h₀ : IsPullback b a (pullback.diagonal p) m :=
      pullback_map_diagonal_isPullback e e p
    exact h₀.flip.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) d
      (by simp) (by simp) (by simp [g]) (by simpa using hdiag)
  haveI : IsClosedImmersion a := MorphismProperty.of_isPullback hPB.flip inferInstance
  let τ := pullback.diagonal e
  have hδ : δ = τ ≫ a := by
    apply pullback.hom_ext <;> simp [δ, τ, a]
  let y : Z := a (τ x)
  let v : Spec (.of T) := g y
  let w : Spec (.of B) := b (τ x)
  have hvw : v = (Spec.map μ) w :=
    congrArg (fun l : pullback e e ⟶ Spec (.of T) => l (τ x)) hPB.w
  let c := ((Spec (.of T)).presheaf.stalkCongr (Inseparable.of_eq hvw)).hom
  let ρ : CommRingCat.of T ⟶ Z.presheaf.stalk y := globalToStalk _ v ≫ g.stalkMap y
  let ds : List T := List.ofFn fun i : Fin n =>
    MvPolynomial.X i ⊗ₜ[k] 1 - 1 ⊗ₜ[k] MvPolynomial.X i
  obtain ⟨hreg, hker⟩ := polynomialDiagonalRegular k n
  change RingHom.ker μ.hom = listIdeal ds at hker
  have ha : RingHom.ker (a.stalkMap (τ x)).hom = listIdeal (ds.map ρ.hom) := by
    rw [ker_stalkMap_of_isPullback hPB (τ x) hvw]
    change (RingHom.ker (c ≫ (Spec.map μ).stalkMap w).hom).map (g.stalkMap y).hom = _
    rw [CommRingCat.hom_comp, ← RingHom.comap_ker, ker_spec_stalkMap μ hμ w, hker]
    have he : globalToStalk (.of T) v ≫ c = globalToStalk (.of T) ((Spec.map μ) w) :=
      globalToStalk_congr _ hvw
    have hc : RingHom.ker c.hom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp (ConcreteCategory.bijective_of_isIso c).1
    rw [← he, CommRingCat.hom_comp, ← Ideal.map_map,
      Ideal.comap_map_of_surjective _ (ConcreteCategory.bijective_of_isIso c).2]
    change Ideal.map _ (_ ⊔ RingHom.ker c.hom) = _
    rw [hc, sup_bot_eq, Ideal.map_map, ← map_listIdeal]
    rfl
  have hflat : (g.stalkMap y).hom.Flat := by
    haveI : Flat m := by
      dsimp only [m]
      rw [pullback_map_eq_pullbackFstFstIso_inv]
      infer_instance
    haveI : Flat g := inferInstanceAs (Flat (m ≫ d.hom))
    exact Flat.stalkMap g y
  have hρ : ρ.hom.Flat := (globalToStalk_flat _ v).comp hflat
  have hreg' : RingTheory.Sequence.IsRegular (Z.presheaf.stalk y) (ds.map ρ.hom) := by
    letI : Algebra T (Z.presheaf.stalk y) := ρ.hom.toAlgebra
    haveI : Module.Flat T (Z.presheaf.stalk y) := hρ
    refine ⟨hreg.1.of_flat, ?_⟩
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← SchemeFoundations.RegularKoszulResolution.generatedIdeal, ← ha]
    exact (RingHom.ker_ne_top _).symm
  have hprojEval (ℓ : CommRingCat.of B ⟶ CommRingCat.of T) (pr : Z ⟶ S)
      (hpr : g ≫ Spec.map ℓ = pr) (r : B) :
      ρ (ℓ r) = Z.presheaf.germ ⊤ y trivial (pr.appTop ((Scheme.ΓSpecIso (.of B)).inv r)) := by
    have hger :
        (Spec (.of T)).presheaf.germ ⊤ v trivial ≫ g.stalkMap y =
          g.appTop ≫ Z.presheaf.germ ⊤ y trivial :=
      g.germ_stalkMap ⊤ y trivial
    have he : ℓ ≫ ρ = (Scheme.ΓSpecIso (.of B)).inv ≫ pr.appTop ≫
        Z.presheaf.germ ⊤ y trivial := by
      unfold ρ globalToStalk
      simp only [Category.assoc]
      rw [Scheme.ΓSpecIso_inv_naturality_assoc ℓ, hger,
        ← Scheme.Hom.comp_appTop_assoc, hpr]
    exact congrArg (fun h : CommRingCat.of B ⟶ Z.presheaf.stalk y => h r) he
  have hcoord₁ (i : Fin n) :
      ρ (MvPolynomial.X i ⊗ₜ[k] (1 : B)) =
        Z.presheaf.germ ⊤ y trivial
          ((pullback.fst f f ≫ e).appTop ((Scheme.ΓSpecIso (.of B)).inv (MvPolynomial.X i))) := by
    let ℓ := CommRingCat.ofHom (algebraMap B T)
    apply hprojEval ℓ
    have hd₁ : d.hom ≫ Spec.map ℓ = pullback.fst p p :=
      AlgebraicGeometry.pullbackSpecIso_hom_fst' k B B
    rw [show g = m ≫ d.hom from rfl, Category.assoc, hd₁]
    exact pullback.lift_fst _ _ _
  have hcoord₂ (i : Fin n) :
      ρ ((1 : B) ⊗ₜ[k] MvPolynomial.X i) =
        Z.presheaf.germ ⊤ y trivial
          ((pullback.snd f f ≫ e).appTop ((Scheme.ΓSpecIso (.of B)).inv (MvPolynomial.X i))) := by
    let ℓ := CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[k] T).toRingHom
    apply hprojEval ℓ
    have hd₂ : d.hom ≫ Spec.map ℓ = pullback.snd p p :=
      AlgebraicGeometry.pullbackSpecIso_hom_snd k B B
    rw [show g = m ≫ d.hom from rfl, Category.assoc, hd₂]
    exact pullback.lift_snd _ _ _
  let L (z : Z) : List (Z.presheaf.stalk z) := List.ofFn fun i : Fin n =>
    Z.presheaf.germ ⊤ z trivial
      ((pullback.fst f f ≫ e).appTop ((Scheme.ΓSpecIso (.of B)).inv (MvPolynomial.X i)) -
       (pullback.snd f f ≫ e).appTop ((Scheme.ΓSpecIso (.of B)).inv (MvPolynomial.X i)))
  let Goal (j : W ⟶ Z) : Prop :=
    RingTheory.Sequence.IsRegular (Z.presheaf.stalk (j x)) (L (j x)) ∧
    RingHom.ker (j.stalkMap x).hom = listIdeal (L (j x)) ∧
    Function.Surjective (j.stalkMap x)
  change Goal δ
  rw [hδ]
  dsimp only [Goal]
  rw [Scheme.Hom.stalkMap_comp]
  change RingTheory.Sequence.IsRegular (Z.presheaf.stalk y) (L y) ∧
    RingHom.ker ((a.stalkMap (τ x)) ≫ τ.stalkMap x).hom = listIdeal (L y) ∧
    Function.Surjective ((a.stalkMap (τ x)) ≫ τ.stalkMap x)
  have hd : ds.map ρ.hom = L y := by
    unfold L
    simp only [ds, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply, map_sub, hcoord₁, hcoord₂]
  haveI : IsOpenImmersion τ := inferInstanceAs (IsOpenImmersion (pullback.diagonal e))
  have hτ := ConcreteCategory.bijective_of_isIso (τ.stalkMap x)
  refine ⟨hd ▸ hreg', ?_, hτ.2.comp (a.stalkMap_surjective (τ x))⟩
  rw [CommRingCat.hom_comp, RingHom.ker_comp_of_injective _ hτ.1, ha, hd]

set_option backward.isDefEq.respectTransparency false in
lemma closedModuleStalkEquiv {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (z : Z) :
    letI : Module (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
      Module.compHom (Z.presheaf.stalk z) (i.stalkMap z).hom
    Nonempty (ModuleStalk (closedModule i) (i z) ≃ₗ[X.presheaf.stalk (i z)]
      Z.presheaf.stalk z) := by
  let R := X.presheaf.stalk (i z)
  let S := Z.presheaf.stalk z
  letI : Module R S := Module.compHom S (i.stalkMap z).hom
  let g := forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab
  let F : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  let e₁ := preservesColimitIso g ((OpenNhds.inclusion z).op ⋙ Z.presheaf)
  let h := TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf z
  haveI : IsIso h :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing _
      i.isClosedEmbedding.isInducing F.presheaf z
  let e : ModuleStalk (closedModule i) (i z) ≅ g.obj S := asIso h ≪≫ e₁.symm
  have hg (U : X.Opens) (hzU : i z ∈ U) (s : Γ(closedModule i, U)) :
      e.hom ((closedModule i).presheaf.germ U (i z) hzU s) =
        Z.presheaf.germ (i ⁻¹ᵁ U) z hzU s := by
    have hι := ι_preservesColimitIso_inv g ((OpenNhds.inclusion z).op ⋙ Z.presheaf)
      (Opposite.op (⟨i ⁻¹ᵁ U, hzU⟩ : OpenNhds z))
    have hs := TopCat.Presheaf.stalkPushforward_germ Ab.{u} i.base F.presheaf U z hzU
    have eq :
        ((closedModule i).presheaf.germ U (i z) hzU) ≫ e.hom =
          g.map (Z.presheaf.germ (i ⁻¹ᵁ U) z hzU) := by
      change ((closedModule i).presheaf.germ U (i z) hzU) ≫ h ≫ e₁.inv = _
      rw [← Category.assoc]
      exact (congrArg (fun a => a ≫ e₁.inv) hs).trans hι
    exact congrArg (fun α => α s) eq
  let E : ModuleStalk (closedModule i) (i z) ≃+ S :=
    AddEquiv.ofBijective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom)
  refine ⟨{ E with map_smul' := ?_ }⟩
  intro r s
  obtain ⟨U, hU, a, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hVU, hV, b, rfl⟩ := (closedModule i).presheaf.exists_le_germ_eq s hU
  let c := X.presheaf.map (homOfLE hVU).op a
  rw [← X.presheaf.germ_res_apply (homOfLE hVU) (i z) hV a]
  change (e.hom ((X.presheaf.germ V (i z) hV c : R) •
      (closedModule i).presheaf.germ V (i z) hV b) : S) =
    Mul.mul (α := S) (i.stalkMap z (X.presheaf.germ V (i z) hV c))
      (e.hom ((closedModule i).presheaf.germ V (i z) hV b))
  have hs := PresheafOfModules.germ_smul (R := X.presheaf) (closedModule i).val (i z) V hV c b
  change (closedModule i).presheaf.germ V (i z) hV (c • b) =
    (X.presheaf.germ V (i z) hV c : R) • ((closedModule i).presheaf.germ V (i z) hV b) at hs
  rw [← hs, hg, hg, Scheme.Hom.germ_stalkMap_apply]
  exact map_mul (Z.presheaf.germ (i ⁻¹ᵁ V) z hV).hom ((i.app V).hom c) b

def tensorQuotientsEquivSup (R : Type u) [CommRing R] (I J : Ideal R) :
    (R ⧸ I) ⊗[R] (R ⧸ J) ≃ₗ[R] R ⧸ (I ⊔ J) := by
  let A := R ⧸ I
  let e : A ⊗[R] R ≃ₐ[R] A := Algebra.TensorProduct.rid R R A
  let L := J.map (Algebra.TensorProduct.includeRight (A := A) (R := R))
  have hL : J.map (Ideal.Quotient.mk I) = L.map e.toRingEquiv.toRingHom := by
    change _ = (J.map (Algebra.TensorProduct.includeRight (A := A) (R := R)).toRingHom).map
      e.toRingEquiv.toRingHom
    rw [Ideal.map_map]
    congr 1
    ext x
    change algebraMap R A x = e (1 ⊗ₜ[R] x)
    simp [e, Algebra.smul_def]
  exact (Algebra.TensorProduct.tensorQuotientEquiv (R := R) R R A J).toLinearEquiv ≪≫ₗ
    (Ideal.quotientEquivAlg L _ e hL).toLinearEquiv ≪≫ₗ
    (DoubleQuot.quotQuotEquivQuotSupₐ R I J).toLinearEquiv

private lemma stalkCongr_refl_hom (X : Scheme.{u}) (x : X) :
    (X.presheaf.stalkCongr (Inseparable.of_eq (rfl : x = x))).hom =
      𝟙 (X.presheaf.stalk x) := by
  simp [TopCat.Presheaf.stalkCongr]

private lemma closedModuleStalkQuotientAt {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (z : Z) :
    let R := X.presheaf.stalk (i z)
    Nonempty (ModuleStalk (closedModule i) (i z) ≃ₗ[R] R ⧸ RingHom.ker (i.stalkMap z).hom) := by
  dsimp only
  let R := X.presheaf.stalk (i z)
  let S := Z.presheaf.stalk z
  let φ := (i.stalkMap z).hom
  letI : Algebra R S := φ.toAlgebra
  let E := RingHom.quotientKerEquivOfSurjective (i.stalkMap_surjective z)
  let f : (R ⧸ RingHom.ker φ) ≃ₐ[R] S := AlgEquiv.ofRingEquiv (f := E) (fun _ => rfl)
  obtain ⟨e⟩ := closedModuleStalkEquiv i z
  exact ⟨e.trans f.symm.toLinearEquiv⟩

private lemma closedModuleStalkQuotient {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (z : Z) (x : X) (hx : x = i z) :
    let R := X.presheaf.stalk x
    let φ := (X.presheaf.stalkCongr (Inseparable.of_eq hx)).hom ≫ i.stalkMap z
    Nonempty (ModuleStalk (closedModule i) x ≃ₗ[R] R ⧸ RingHom.ker φ.hom) := by
  subst x
  dsimp only
  rw [stalkCongr_refl_hom, Category.id_comp]
  exact closedModuleStalkQuotientAt i z

private lemma closedIntersectionStalkTensor {P U V : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] (j : V ⟶ P) [IsClosedImmersion j] (t : ↥(pullback i j)) :
    let c := intersectionι i j
    let x := c t
    Nonempty (ModuleStalk (closedModule i) x ⊗[P.presheaf.stalk x]
      ModuleStalk (closedModule j) x ≃ₗ[P.presheaf.stalk x] ModuleStalk (closedModule c) x) := by
  intro c x
  let a := pullback.fst i j
  let b := pullback.snd i j
  have hp : IsPullback a b i j := IsPullback.of_hasPullback i j
  have hxz : x = j (b t) := congrArg (fun f : pullback i j ⟶ P => f t) hp.w
  let R := P.presheaf.stalk x
  let φ : R →+* U.presheaf.stalk (a t) := (i.stalkMap (a t)).hom
  let ψ := ((P.presheaf.stalkCongr (Inseparable.of_eq hxz)).hom ≫ j.stalkMap (b t)).hom
  let I : Ideal R := RingHom.ker φ
  let J : Ideal R := RingHom.ker ψ
  have hker : RingHom.ker (c.stalkMap t).hom = I ⊔ J := by
    change RingHom.ker ((a ≫ i).stalkMap t).hom = _
    rw [Scheme.Hom.stalkMap_comp]
    change RingHom.ker ((a.stalkMap t).hom.comp φ) = _
    rw [← RingHom.comap_ker]
    rw [ker_stalkMap_of_isPullback hp t hxz]
    change (J.map φ).comap φ = _
    exact (Ideal.comap_map_of_surjective φ (i.stalkMap_surjective (a t)) J).trans (sup_comm J I)
  obtain ⟨e₁⟩ := closedModuleStalkQuotientAt i (a t)
  obtain ⟨e₂⟩ := closedModuleStalkQuotient j (b t) x hxz
  obtain ⟨e₃⟩ := closedModuleStalkQuotientAt c t
  change ModuleStalk (closedModule i) x ≃ₗ[R] R ⧸ I at e₁
  change ModuleStalk (closedModule j) x ≃ₗ[R] R ⧸ J at e₂
  change ModuleStalk (closedModule c) x ≃ₗ[R] R ⧸ RingHom.ker (c.stalkMap t).hom at e₃
  have E : (R ⧸ (I ⊔ J)) ≃ₗ[R] R ⧸ RingHom.ker (c.stalkMap t).hom :=
    Submodule.quotEquivOfEq _ _ hker.symm
  exact ⟨(TensorProduct.congr e₁ e₂).trans
    ((tensorQuotientsEquivSup R I J).trans (E.trans e₃.symm))⟩

theorem torIndependent : torIndependentType.{u} := by
  classical
  intro P U V _ d i _ j _ hv
  let c := intersectionι i j
  have hc : moduleSupport (closedModule c) = IntersectionSupport i j :=
    (ChowCycleGroups.closedModuleSupport c).trans (Scheme.Pullback.range_fst_comp i j)
  apply Finsupp.ext
  intro x
  have hcCl := ChowCycleGroups.moduleSupportClosed (closedModule c)
    (ChowCycleGroups.closedModuleCoherent c)
  change (if x.1 ∈ genericPointsIn (IntersectionSupport i j) then _ else 0) =
    (if x.1 ∈ genericPointsIn (closure (moduleSupport (closedModule c))) then _ else 0)
  rw [hcCl.closure_eq, hc]
  split
  · rename_i hx
    have hxGeneric := hx
    obtain ⟨η, hη, hηx⟩ := hx
    have hxRange : x.1 ∈ Set.range c := (Scheme.Pullback.range_fst_comp i j).symm ▸
      (hηx ▸ η.property)
    obtain ⟨t, ht⟩ := hxRange
    rw [torCoefficient_eq_tensor_length _ _ _ (hv x.1 hxGeneric)]
    obtain ⟨E⟩ := closedIntersectionStalkTensor i j t
    have he := E.length_eq
    change Module.length (P.presheaf.stalk (c t))
      (ModuleStalk (closedModule i) (c t) ⊗[P.presheaf.stalk (c t)]
        ModuleStalk (closedModule j) (c t)) =
      Module.length (P.presheaf.stalk (c t)) (ModuleStalk (closedModule c) (c t)) at he
    have hxLen := congrArg (fun z : P =>
      Module.length (P.presheaf.stalk z) (ModuleStalk (closedModule i) z ⊗[P.presheaf.stalk z]
        ModuleStalk (closedModule j) z)) ht
    have hxLen' := congrArg (fun z : P =>
      Module.length (P.presheaf.stalk z) (ModuleStalk (closedModule c) z)) ht
    exact congrArg (fun q : ℕ∞ => (q.toNat : ℤ)) (hxLen.symm.trans (he.trans hxLen'))
  · rfl

open private pointDim_closedImmersion mem_genericPoints_of_specializes from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

attribute [local instance] specializationOrder in
private lemma pointDim_lt_of_strictSpecialization {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    {x y : P} (h : y ⤳ x) (hne : x ≠ y) :
    pointDim x < pointDim y := by
  let Z := reducedClosure y
  let i : Z ⟶ P := reducedClosureι y
  have hi : Set.range i = closure ({y} : Set P) := by
    rw [Scheme.IdealSheafData.range_subschemeι, reducedClosureIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hx : x ∈ Set.range i := hi.symm ▸ h.mem_closure
  have hy : y ∈ Set.range i := hi.symm ▸ subset_closure (Set.mem_singleton y)
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hbgen : IsGenericPoint b (Set.univ : Set Z) := by
    change closure ({b} : Set Z) = Set.univ
    apply i.isClosedEmbedding.injective.image_injective
    rw [← i.isClosedEmbedding.closure_image_eq, Set.image_singleton, hb, Set.image_univ, hi]
  have hah : Order.coheight a ≠ 0 := by
    intro hzero
    have hle : a ≤ b := hbgen.specializes trivial
    have he : a = b := le_antisymm hle (Order.coheight_eq_zero.mp hzero hle)
    exact hne (ha.symm.trans ((congrArg i he).trans hb))
  haveI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral y
  obtain ⟨d, s, r, hd, hs, hr, hsum⟩ :=
    IntegralSchemeDimension.stalk_dimension k Z (i ≫ p) a
  have hspos : 0 < s := by
    apply Nat.pos_of_ne_zero
    intro h₀
    rw [ringKrullDim_stalk_eq_coheight, h₀] at hs
    exact hah (WithBot.coe_injective hs)
  obtain ⟨r', hpt, ht⟩ := pointDim_residue_trdeg (i ≫ p) a
  change pointDim a = (r' : WithBot ℕ∞) at hpt
  have er : r' = r := by exact_mod_cast ht.symm.trans hr
  have hxEq : pointDim x = (r : WithBot ℕ∞) := by
    rw [← ha]
    exact (pointDim_closedImmersion i a).trans (by simpa only [er] using hpt)
  have hyEq : pointDim y = (d : WithBot ℕ∞) :=
    (ChowCycleGroups.reducedClosureDimension y).symm.trans hd
  rw [hxEq, hyEq]
  have : r < d := by omega
  exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr this)

private lemma generic_of_dimension_bound {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (D : ℤ) (S : Set P) (hS : IsClosed S) (hd : topologicalKrullDim ↥S ≤ dimBound D)
    (x : CyclePoint P D) (hx : x.1 ∈ S) :
    x.1 ∈ genericPointsIn S := by
  have hEmb : IsClosedEmbedding (fun z : S => (z : P)) := IsClosedEmbedding.subtypeVal hS
  haveI : QuasiSober ↥S := hEmb.quasiSober
  refine ⟨⟨x.1, hx⟩, mem_genericPoints_of_specializes ?_, rfl⟩
  intro y hy
  apply Subtype.ext
  by_contra hne
  have hlt := pointDim_lt_of_strictSpecialization p (hy.map continuous_subtype_val) (Ne.symm hne)
  have hyS : closure ({y.1} : Set P) ⊆ S :=
    closure_minimal (Set.singleton_subset_iff.mpr y.2) hS
  have hyBound : pointDim y.1 ≤ dimBound D :=
    (IsEmbedding.inclusion hyS).isInducing.topologicalKrullDim_le.trans hd
  have he : pointDim x.1 = dimBound D := x.2.2.trans (ite_eq_left x.2.1).symm
  exact (not_lt_of_ge (he.symm ▸ hyBound)) hlt

/-- For a coherent sheaf supported in dimension at most the cycle degree,
the cycle coefficient at any point of that degree is the stalk length. -/
theorem moduleCycle_eq_length {k : Type u} [Field k] {P : Scheme.{u}} [IsNoetherian P]
    (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (D : ℤ) (F : P.Modules) (hF : IsCoherent F)
    (hd : topologicalKrullDim (moduleSupport F) ≤ dimBound D) (x : CyclePoint P D) :
    moduleCycle D F x = ((Module.length (P.presheaf.stalk x.1) (ModuleStalk F x.1)).toNat : ℤ) := by
  classical
  rw [ChowCycleGroups.moduleCycleCoefficient D F x hF hd]
  by_cases hx : x.1 ∈ moduleSupport F
  · rw [ite_eq_left (generic_of_dimension_bound p D _ (ChowCycleGroups.moduleSupportClosed F hF) hd x hx)]
  · haveI : Subsingleton (ModuleStalk F x.1) := not_nontrivial_iff_subsingleton.mp hx
    simp [Module.length_eq_zero]

/-- The alternating sum of the compatible coherent Tor sheaves has the local
Tor Euler coefficient at each point in its dimension. -/
theorem torSheafCycleSum_apply {k : Type u} [Field k] {P : Scheme.{u}}
    [IsIntegral P] [IsNoetherian P] (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    (n : ℕ) (hn : topologicalKrullDim P = (n : WithBot ℕ∞)) (D : ℤ)
    (F G : P.Modules) (hF : IsCoherent F)
    (hd : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤ dimBound D)
    (T : ℕ → P.Modules) (hT : ∀ q, IsTorSheaf F G (T q) q) (x : CyclePoint P D) :
    (∑ q ∈ Finset.range (n + 1), ((-1 : ℤ) ^ q) • moduleCycle D (T q)) x =
      torCoefficient F G x.1 := by
  classical
  obtain ⟨N, h, r, hN, hh, _, hsum⟩ := IntegralSchemeDimension.stalk_dimension k P p x.1
  have hNn : N = n := by exact_mod_cast hN.symm.trans hn
  let R := P.presheaf.stalk x.1
  haveI : IsRegularLocalRing R := smoothStalks p x.1
  let H := (IsLocalRing.maximalIdeal R).spanFinrank
  have hdim : ringKrullDim R = (H : WithBot ℕ∞) := ringKrullDim_eq_regularLocalDimension R
  have eH : H = h := by exact_mod_cast hdim.symm.trans hh
  have hH : H ≤ n := by omega
  have hcut :=
    CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.cutoffEuler_eq_of_vanishes_above
      (stalkModule F x.1) (stalkModule G x.1) H n hH
      (fun q hq => stalkTorVanishes p F G x.1 hF q hq)
  change _ = CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.cutoffEuler _ _ H
  rw [← hcut]
  change _ = ∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ q *
    ((Module.length R (stalkTor F G x.1 q)).toNat : ℤ)
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, zsmul_eq_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hsub := torSheaf_support_subset F G (T q) q (hT q)
  have hdimT : topologicalKrullDim (moduleSupport (T q)) ≤ dimBound D :=
    (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans hd
  rw [moduleCycle_eq_length p D (T q) (hT q).1 hdimT x]
  obtain ⟨E⟩ := (hT q).2.2 x.1
  rw [E.length_eq]
  simp [R]

/-- At a generic point of the support intersection, finite prime filtrations of
the two stalk modules reduce the Euler coefficient to cyclic prime factors. -/
theorem stalkEuler_eq_primeFiltrationSum {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) [Smooth p] [IsLocallyNoetherian P]
    (F G : P.Modules) (x : P) (hF : IsCoherent F) (hG : IsCoherent G)
    (hx : x ∈ genericPointsIn (moduleSupport F ∩ moduleSupport G)) :
    let R := P.presheaf.stalk x
    ∃ (U : CommutativeAlgebraNotes.PrimeFiltration R (stalkModule F x))
      (V : CommutativeAlgebraNotes.PrimeFiltration R (stalkModule G x)),
      (∀ (i : Fin U.length) (j : Fin V.length),
        Module.support R (R ⧸ (U.prime i).asIdeal) ∩
          Module.support R (R ⧸ (V.prime j).asIdeal) ⊆ {IsLocalRing.closedPoint R}) ∧
      torCoefficient F G x =
        ∑ i : Fin U.length, ∑ j : Fin V.length,
          CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs.cutoffEuler
            (ModuleCat.of R (R ⧸ (U.prime i).asIdeal))
            (ModuleCat.of R (R ⧸ (V.prime j).asIdeal))
            (IsLocalRing.maximalIdeal R).spanFinrank := by
  intro R
  haveI hR : IsRegularLocalRing R := smoothStalks p x
  obtain ⟨hfF, _⟩ := coherentStalkSupportSubset F x hF
  obtain ⟨hfG, _⟩ := coherentStalkSupportSubset G x hG
  obtain ⟨U⟩ := CommutativeAlgebraNotes.PrimeFiltration.exists_filtration R (stalkModule F x)
  obtain ⟨V⟩ := CommutativeAlgebraNotes.PrimeFiltration.exists_filtration R (stalkModule G x)
  exact ⟨U, V, CommutativeAlgebraNotes.Intersection.PrimeQuotientReduction.prime_filtration_reduction
    (stalkModule F x) (stalkModule G x) U V (coherentStalkSupport_inter_subset F G x hF hG hx)⟩

open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor) in
private lemma cutoffEuler_eq_zero_of_disjoint_support {R : Type u} [CommRing R]
    (M N : ModuleCat.{u} R) (d : ℕ) (h : Disjoint (Module.support R M) (Module.support R N)) :
    CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.cutoffEuler M N d = 0 := by
  unfold CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.cutoffEuler
    CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs.cutoffEuler
  apply Finset.sum_eq_zero
  intro i _
  haveI : Subsingleton (Tor M N i) := by
    by_contra! hnt
    obtain ⟨q, hq⟩ := Module.nonempty_support_of_nontrivial (R := R) (M := Tor M N i)
    have hp := tor_support M N i hq
    exact Set.disjoint_left.mp h hp.1 hp.2
  simp [Module.length_eq_zero]

open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler
  (intersectionEuler regularLocalDimension) in
private lemma stalkEuler_eq_zero_of_supportDim_lt {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) [Smooth p] (x : P)
    (M N : ModuleCat.{u} (P.presheaf.stalk x))
    [Module.Finite (P.presheaf.stalk x) M] [Module.Finite (P.presheaf.stalk x) N]
    (hlen : IsFiniteLength (P.presheaf.stalk x) (M ⊗[P.presheaf.stalk x] N))
    (hdim : moduleDimensionValue (P.presheaf.stalk x) M +
      moduleDimensionValue (P.presheaf.stalk x) N < ringKrullDim (P.presheaf.stalk x)) :
    CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.cutoffEuler M N
      (IsLocalRing.maximalIdeal (P.presheaf.stalk x)).spanFinrank = 0 := by
  let R := P.presheaf.stalk x
  haveI : IsRegularLocalRing R := smoothStalks p x
  letI : Algebra k R :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ P.presheaf.germ ⊤ x trivial).hom.toAlgebra
  letI : Algebra k (IsLocalRing.ResidueField R) :=
    ((IsLocalRing.residue R).comp (algebraMap k R)).toAlgebra
  have hc : ringChar (IsLocalRing.ResidueField R) = ringChar R :=
    (Algebra.ringChar_eq k (IsLocalRing.ResidueField R)).symm.trans (Algebra.ringChar_eq k R)
  have hd := ringKrullDim_eq_regularLocalDimension R
  classical
  by_cases hM : Nontrivial M
  · by_cases hN : Nontrivial N
    · obtain ⟨σ, hσ, e, he, ha, ht, hχ, hle, hvan, hpos⟩ :=
        CommutativeAlgebraNotes.Intersection.EqualCharacteristicIntersection.equalCharacteristic
          R (regularLocalDimension R) hd hc M N hlen
      have hd' := hdim
      rw [hd] at hd'
      exact_mod_cast hvan hd'
    · haveI : Subsingleton N := not_nontrivial_iff_subsingleton.mp hN
      apply cutoffEuler_eq_zero_of_disjoint_support
      rw [Module.support_eq_empty (R := R) (M := N)]
      exact Set.disjoint_empty _
  · haveI : Subsingleton M := not_nontrivial_iff_subsingleton.mp hM
    apply cutoffEuler_eq_zero_of_disjoint_support
    rw [Module.support_eq_empty (R := R) (M := M)]
    exact Set.empty_disjoint _

private lemma reducedClosure_range {P : Scheme.{u}} (y : P) :
    Set.range (reducedClosureι y) = closure ({y} : Set P) := by
  rw [Scheme.IdealSheafData.range_subschemeι, reducedClosureIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

private lemma fromSpecStalk_zeroPrime {Z : Scheme.{u}} [IsIntegral Z] (z : Z) :
    Z.fromSpecStalk z (⊥ : PrimeSpectrum (Z.presheaf.stalk z)) =
      genericPoint Z := by
  have h : genericPoint Z ∈ Set.range (Z.fromSpecStalk z) := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes z
  obtain ⟨b, hb⟩ := h
  have hs : (⊥ : PrimeSpectrum (Z.presheaf.stalk z)) ⤳ b :=
    (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  exact eq_of_generic_specializes
    (by rw [genericPoints_eq_singleton]; simp)
    (hb ▸ hs.map (Z.fromSpecStalk z).continuous)

private lemma reducedClosure_stalkKernel {P : Scheme.{u}} (x : P)
    (q : PrimeSpectrum (P.presheaf.stalk x)) (z : reducedClosure (P.fromSpecStalk x q))
    (hz : x = reducedClosureι (P.fromSpecStalk x q) z) :
    let i := reducedClosureι (P.fromSpecStalk x q)
    RingHom.ker (((P.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫
      i.stalkMap z).hom) = q.asIdeal := by
  intro i
  let y := P.fromSpecStalk x q
  haveI : IsIntegral (reducedClosure y) := ChowCycleGroups.reducedClosureIntegral y
  let b : PrimeSpectrum ((reducedClosure y).presheaf.stalk z) := ⊥
  let τ := (P.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ i.stalkMap z
  have hSpec : Spec.map τ ≫ P.fromSpecStalk x = (reducedClosure y).fromSpecStalk z ≫ i := by
    dsimp only [τ]
    rw [Spec.map_comp, Category.assoc, fromSpecStalk_congr,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact hz
  have hy : i (genericPoint (reducedClosure y)) = y := by
    apply IsGenericPoint.eq (S := closure ({y} : Set P)) _ (by rfl)
    unfold IsGenericPoint
    rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq,
      genericPoint_closure, Set.image_univ]
    exact reducedClosure_range y
  have hq : Spec.map τ b = q := by
    apply (P.fromSpecStalk x).isEmbedding.injective
    change (Spec.map τ ≫ P.fromSpecStalk x) b = _
    rw [hSpec]
    change i ((reducedClosure y).fromSpecStalk z
      (⊥ : PrimeSpectrum ((reducedClosure y).presheaf.stalk z))) = y
    rw [fromSpecStalk_zeroPrime]
    exact hy
  change b.asIdeal.comap τ.hom = q.asIdeal
  exact congrArg PrimeSpectrum.asIdeal hq

private lemma reducedClosure_stalkPrime {P : Scheme.{u}} (x : P)
    (q : PrimeSpectrum (P.presheaf.stalk x)) :
    Nonempty (ModuleStalk (closedModule (reducedClosureι (P.fromSpecStalk x q))) x
      ≃ₗ[P.presheaf.stalk x] (P.presheaf.stalk x) ⧸ q.asIdeal) := by
  let y := P.fromSpecStalk x q
  have hs : y ⤳ x := by
    change y ∈ {z | z ⤳ x}
    rw [← Scheme.range_fromSpecStalk]
    exact ⟨q, rfl⟩
  obtain ⟨z, hz⟩ := (reducedClosure_range y).symm ▸ hs.mem_closure
  have h := reducedClosure_stalkKernel x q z hz.symm
  obtain ⟨E⟩ := closedModuleStalkQuotient (reducedClosureι y) z x hz.symm
  exact ⟨E.trans (Submodule.quotEquivOfEq _ _ h)⟩

private lemma primeQuotient_dimension {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (x : P) (q : PrimeSpectrum (P.presheaf.stalk x)) :
    let y := P.fromSpecStalk x q
    ∃ a b c : ℕ, pointDim y = (a : WithBot ℕ∞) ∧ pointDim x = (b : WithBot ℕ∞) ∧
      ringKrullDim ((P.presheaf.stalk x) ⧸ q.asIdeal) = (c : WithBot ℕ∞) ∧ c + b = a := by
  intro y
  let Z := reducedClosure y
  let i : Z ⟶ P := reducedClosureι y
  haveI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral y
  have hs : y ⤳ x := by
    change y ∈ {z | z ⤳ x}
    rw [← Scheme.range_fromSpecStalk]
    exact ⟨q, rfl⟩
  obtain ⟨z, hz⟩ := (reducedClosure_range y).symm ▸ hs.mem_closure
  let τ := (P.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom ≫ i.stalkMap z
  have hk := reducedClosure_stalkKernel x q z hz.symm
  have hτ : Function.Surjective τ :=
    (i.stalkMap_surjective z).comp (ConcreteCategory.bijective_of_isIso _).surjective
  let e := RingHom.quotientKerEquivOfSurjective hτ
  have hd := ringKrullDim_eq_of_ringEquiv e
  change ringKrullDim ((P.presheaf.stalk x) ⧸ RingHom.ker τ.hom) =
    ringKrullDim (Z.presheaf.stalk z) at hd
  rw [hk] at hd
  obtain ⟨a, c, b, ha, hc, htr, hsum⟩ := IntegralSchemeDimension.stalk_dimension k Z (i ≫ p) z
  obtain ⟨b', hpt, ht⟩ := pointDim_residue_trdeg (i ≫ p) z
  have hbb : b' = b := by exact_mod_cast ht.symm.trans htr
  refine ⟨a, b, c, (ChowCycleGroups.reducedClosureDimension y).symm.trans ha, ?_,
    hd.trans hc, hsum⟩
  rw [← hz]
  exact (pointDim_closedImmersion i z).trans (by simpa only [hbb] using hpt)

private lemma torCoefficient_eq_zero_of_not_mem_support_inter {P : Scheme.{u}}
    (F G : P.Modules) (x : P) (hx : x ∉ moduleSupport F ∩ moduleSupport G) :
    torCoefficient F G x = 0 := by
  apply cutoffEuler_eq_zero_of_disjoint_support
  by_cases hF : x ∈ moduleSupport F
  · haveI : Subsingleton (stalkModule G x) :=
      not_nontrivial_iff_subsingleton.mp (fun h => hx ⟨hF, h⟩)
    rw [Module.support_eq_empty (M := stalkModule G x)]
    exact Set.disjoint_empty _
  · haveI : Subsingleton (stalkModule F x) := not_nontrivial_iff_subsingleton.mp hF
    rw [Module.support_eq_empty (M := stalkModule F x)]
    exact Set.empty_disjoint _

private lemma intersectionCycle_apply_eq_torCoefficient {k : Type u} [Field k] {P U V : Scheme.{u}}
    [IsNoetherian P] (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (D : ℤ) (i : U ⟶ P) [IsClosedImmersion i] (j : V ⟶ P) [IsClosedImmersion j]
    (hd : topologicalKrullDim (IntersectionSupport i j) ≤ dimBound D) (x : CyclePoint P D) :
    intersectionCycle D i j x = torCoefficient (closedModule i) (closedModule j) x.1 := by
  classical
  change (if x.1 ∈ genericPointsIn (IntersectionSupport i j) then _ else 0) = _
  by_cases hx : x.1 ∈ IntersectionSupport i j
  · have hc : IsClosed (IntersectionSupport i j) :=
      i.isClosedEmbedding.isClosed_range.inter j.isClosedEmbedding.isClosed_range
    exact ite_eq_left (generic_of_dimension_bound p D _ hc hd x hx)
  · have hη : x.1 ∉ genericPointsIn (IntersectionSupport i j) := by
      rintro ⟨z, _, hz⟩
      exact hx (hz ▸ z.property)
    rw [ite_eq_right hη]
    symm
    apply torCoefficient_eq_zero_of_not_mem_support_inter
    rw [ChowCycleGroups.closedModuleSupport i, ChowCycleGroups.closedModuleSupport j]
    exact hx

private lemma prime_minimal_of_pointDim_eq {k : Type u} [Field k] {P : Scheme.{u}}
    [IsLocallyNoetherian P] (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (F : P.Modules) (hF : IsCoherent F) (r : ℤ)
    (hd : topologicalKrullDim (moduleSupport F) ≤ dimBound r) (x : P)
    (q q' : PrimeSpectrum (P.presheaf.stalk x))
    (hq : pointDim (P.fromSpecStalk x q) = dimBound r)
    (hq' : q' ∈ Module.support (P.presheaf.stalk x) (stalkModule F x)) (hle : q' ≤ q) :
    q' = q := by
  obtain ⟨_, hsub⟩ := coherentStalkSupportSubset F x hF
  let y := P.fromSpecStalk x q'
  have hS : closure ({y} : Set P) ⊆ moduleSupport F :=
    closure_minimal (Set.singleton_subset_iff.mpr (hsub hq')) (ChowCycleGroups.moduleSupportClosed F hF)
  have hb : pointDim y ≤ dimBound r :=
    (IsEmbedding.inclusion hS).isInducing.topologicalKrullDim_le.trans hd
  by_contra hne
  have hn : P.fromSpecStalk x q ≠ y :=
    fun eq => hne ((P.fromSpecStalk x).isEmbedding.injective eq.symm)
  have hs : y ⤳ P.fromSpecStalk x q :=
    ((PrimeSpectrum.le_iff_specializes _ _).mp hle).map (P.fromSpecStalk x).continuous
  exact (not_lt_of_ge (hq.symm ▸ hb)) (pointDim_lt_of_strictSpecialization p hs hn)

open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs (cutoffEuler) in
private lemma primePairEuler_eq_zero_of_lower_grade {k : Type u} [Field k] {P : Scheme.{u}}
    [IsIntegral P] (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    (n : ℕ) (hn : topologicalKrullDim P = (n : WithBot ℕ∞)) (r s : ℤ)
    (x : CyclePoint P (r + s - n))
    (a b : PrimeSpectrum (P.presheaf.stalk x.1))
    (ha : pointDim (P.fromSpecStalk x.1 a) ≤ dimBound r)
    (hb : pointDim (P.fromSpecStalk x.1 b) ≤ dimBound s)
    (hlt : pointDim (P.fromSpecStalk x.1 a) < dimBound r ∨
      pointDim (P.fromSpecStalk x.1 b) < dimBound s)
    (hs : Module.support (P.presheaf.stalk x.1) (P.presheaf.stalk x.1 ⧸ a.asIdeal) ∩
      Module.support (P.presheaf.stalk x.1) (P.presheaf.stalk x.1 ⧸ b.asIdeal) ⊆
        {IsLocalRing.closedPoint (P.presheaf.stalk x.1)}) :
    let R := P.presheaf.stalk x.1
    cutoffEuler (ModuleCat.of R (R ⧸ a.asIdeal)) (ModuleCat.of R (R ⧸ b.asIdeal))
      (IsLocalRing.maximalIdeal R).spanFinrank = 0 := by
  intro R
  let M := ModuleCat.of R (R ⧸ a.asIdeal)
  let N := ModuleCat.of R (R ⧸ b.asIdeal)
  haveI : IsRegularLocalRing R := smoothStalks p x.1
  have hlen : IsFiniteLength R (M ⊗[R] N) :=
    (CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.isolated_tensor_iff M N).mpr hs
  obtain ⟨A, dA, hA, hpA, hxA, hqa, hsA⟩ := primeQuotient_dimension p x.1 a
  obtain ⟨B, dB, hB, hpB, hxB, hqb, hsB⟩ := primeQuotient_dimension p x.1 b
  have hx := x.2.2
  let d := (r+s-n).toNat
  have hdA : dA = d := by exact_mod_cast hxA.symm.trans hx
  have hdB : dB = d := by exact_mod_cast hxB.symm.trans hx
  obtain ⟨v, h, e, hv, hh, he, hsum⟩ := IntegralSchemeDimension.stalk_dimension k P p x.1
  obtain ⟨e', hpe, hte⟩ := pointDim_residue_trdeg p x.1
  have hve : v = n := by exact_mod_cast hv.symm.trans hn
  have hee : e' = e := by exact_mod_cast hte.symm.trans he
  have hed : e = d := by
    rw [← hee]
    exact_mod_cast hpe.symm.trans hx
  have hr : 0 ≤ r := by
    by_contra! h
    rw [hpA, dimBound, ite_eq_right (not_le.mpr h)] at ha
    exact WithBot.not_coe_le_bot _ ha
  have ht : 0 ≤ s := by
    by_contra! h
    rw [hpB, dimBound, ite_eq_right (not_le.mpr h)] at hb
    exact WithBot.not_coe_le_bot _ hb
  rw [hpA, dimBound, ite_eq_left hr] at ha
  rw [hpB, dimBound, ite_eq_left ht] at hb
  have haNat : A ≤ r.toNat := by exact_mod_cast ha
  have hbNat : B ≤ s.toNat := by exact_mod_cast hb
  have hltNat : A < r.toNat ∨ B < s.toNat := by
    rcases hlt with hlt | hlt
    · rw [hpA, dimBound, ite_eq_left hr] at hlt
      exact Or.inl (WithBot.coe_lt_coe.mp hlt |> ENat.natCast_lt_natCast.mp)
    · rw [hpB, dimBound, ite_eq_left ht] at hlt
      exact Or.inr (WithBot.coe_lt_coe.mp hlt |> ENat.natCast_lt_natCast.mp)
  have hdpos := x.2.1
  have hddef : (d : ℤ) = r + s - n := Int.toNat_of_nonneg hdpos
  have hVan : hA + hB < h := by omega
  apply stalkEuler_eq_zero_of_supportDim_lt p x.1 M N hlen
  change ringKrullDim (R ⧸ Module.annihilator R (R ⧸ a.asIdeal)) +
    ringKrullDim (R ⧸ Module.annihilator R (R ⧸ b.asIdeal)) < ringKrullDim R
  rw [Ideal.annihilator_quotient, Ideal.annihilator_quotient, hqa, hqb, hh, ← Nat.cast_add]
  exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr hVan)

private noncomputable def primeFactorCycle {P : Scheme.{u}} (x : P) (r : ℤ)
    (q : PrimeSpectrum (P.presheaf.stalk x)) : Cycles P r := by
  classical
  exact if h : HasDimension (pointDim (P.fromSpecStalk x q)) r then
    Finsupp.single ⟨P.fromSpecStalk x q, h⟩ 1 else 0

open Classical in
private lemma primeFactorCycle_apply {P : Scheme.{u}} (x : P) (r : ℤ)
    (q : PrimeSpectrum (P.presheaf.stalk x)) (y : CyclePoint P r) :
    primeFactorCycle x r q y = (if P.fromSpecStalk x q = y.1 then 1 else 0) := by
  classical
  unfold primeFactorCycle
  split
  · simp only [Finsupp.single_apply, Subtype.ext_iff]
  · rename_i h
    have hn : P.fromSpecStalk x q ≠ y.1 := fun e => h (e.symm ▸ y.2)
    simp [hn]

open Classical in
private lemma sum_primeFactorCycle_eq_filter {k : Type u} [Field k] {P : Scheme.{u}}
    [IsNoetherian P] (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (F : P.Modules) (hF : IsCoherent F) (r : ℤ)
    (hd : topologicalKrullDim (moduleSupport F) ≤ dimBound r) (x : P)
    (U : CommutativeAlgebraNotes.PrimeFiltration (P.presheaf.stalk x) (stalkModule F x))
    (hcount : ∀ q : PrimeSpectrum (P.presheaf.stalk x),
      (∀ q' ∈ Module.support (P.presheaf.stalk x) (stalkModule F x), q' ≤ q → q' = q) →
      let y := P.fromSpecStalk x q
      Module.length (P.presheaf.stalk y) (ModuleStalk F y) =
        ∑ i : Fin U.length, if U.prime i = q then (1 : ℕ∞) else 0) :
    ∑ i : Fin U.length, primeFactorCycle x r (U.prime i) =
      (moduleCycle r F).filter (fun y => y.1 ⤳ x) := by
  classical
  ext y
  simp only [Finsupp.finsetSum_apply, primeFactorCycle_apply, Finsupp.filter_apply]
  by_cases hy : y.1 ⤳ x
  · rw [ite_eq_left hy, moduleCycle_eq_length p r F hF hd y]
    have hy' : y.1 ∈ Set.range (P.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]; exact hy
    obtain ⟨q, hq⟩ := hy'
    have hqd : pointDim (P.fromSpecStalk x q) = dimBound r := by
      rw [hq, dimBound, ite_eq_left y.2.1]
      exact y.2.2
    have hc := hcount q (fun q' hs hle => prime_minimal_of_pointDim_eq p F hF r hd x q q' hqd hs hle)
    change Module.length (P.presheaf.stalk (P.fromSpecStalk x q))
      (ModuleStalk F (P.fromSpecStalk x q)) = _ at hc
    rw [hq] at hc
    rw [hc, ENat.toNat_sum (fun i _ => by split <;> simp), Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hI : P.fromSpecStalk x (U.prime i) = y.1 ↔ U.prime i = q := by
      rw [← hq]
      exact (P.fromSpecStalk x).isEmbedding.injective.eq_iff
    rw [hI]
    by_cases hi : U.prime i = q
    · simp only [ite_eq_left hi, ENat.toNat_one, Nat.cast_one]
    · simp only [ite_eq_right hi, ENat.toNat_zero, Nat.cast_zero]
  · rw [ite_eq_right hy]
    apply Finset.sum_eq_zero
    intro i _
    have hn : P.fromSpecStalk x (U.prime i) ≠ y.1 := by
      intro h
      apply hy
      rw [← h]
      have hm : P.fromSpecStalk x (U.prime i) ∈ Set.range (P.fromSpecStalk x) := ⟨_, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at hm
    exact ite_eq_right hn

private lemma intersectionCycle_apply_eq_zero_of_not_specializes {P : Scheme.{u}} [IsNoetherian P]
    (D : ℤ) (y z : P) (x : CyclePoint P D) (hx : ¬y ⤳ x.1 ∨ ¬z ⤳ x.1) :
    intersectionCycle D (reducedClosureι y) (reducedClosureι z) x = 0 := by
  classical
  change (if x.1 ∈ genericPointsIn _ then _ else 0) = 0
  apply ite_eq_right
  rintro ⟨w, _, hw⟩
  have h : x.1 ∈ IntersectionSupport (reducedClosureι y) (reducedClosureι z) := hw ▸ w.property
  have h₁ : y ⤳ x.1 := specializes_iff_mem_closure.mpr (reducedClosure_range y ▸ h.1)
  have h₂ : z ⤳ x.1 := specializes_iff_mem_closure.mpr (reducedClosure_range z ▸ h.2)
  exact hx.elim (fun H => H h₁) (fun H => H h₂)

open Classical in
private lemma cycleProduct_filter_apply {P : Scheme.{u}} [IsNoetherian P]
    (n : ℕ) {r s : ℤ} (a : Cycles P r) (b : Cycles P s) (x : CyclePoint P (r + s - n)) :
    cycleProduct n a b x =
      cycleProduct n (a.filter (fun y => y.1 ⤳ x.1)) (b.filter (fun z => z.1 ⤳ x.1)) x := by
  classical
  let a' := a.filter (fun y => y.1 ⤳ x.1)
  let b' := b.filter (fun z => z.1 ⤳ x.1)
  let K (y : CyclePoint P r) (z : CyclePoint P s) :=
    intersectionCycle (r + s - n) (reducedClosureι y.1) (reducedClosureι z.1)
  change (∑ y ∈ a.support, ∑ z ∈ b.support, (a y * b z) • K y z) x =
    (∑ y ∈ a'.support, ∑ z ∈ b'.support, (a' y * b' z) • K y z) x
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, a', b', Finsupp.support_filter,
    Finsupp.filter_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hy : y.1 ⤳ x.1
  · simp only [ite_eq_left hy]
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : z.1 ⤳ x.1
    · simp only [ite_eq_left hz, Finsupp.smul_apply]
    · simp [hz, K, intersectionCycle_apply_eq_zero_of_not_specializes _ _ _ _ (Or.inr hz)]
  · rw [ite_eq_right hy]
    apply Finset.sum_eq_zero
    intro z _
    simp [K, intersectionCycle_apply_eq_zero_of_not_specializes _ _ _ _ (Or.inl hy)]

private lemma cycleProduct_apply_finsetSums {P : Scheme.{u}} [IsNoetherian P]
    (n : ℕ) {r s : ℤ} {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (a : ι → Cycles P r) (b : κ → Cycles P s) (x : CyclePoint P (r + s - n)) :
    cycleProduct n (∑ i ∈ I, a i) (∑ j ∈ J, b j) x =
      ∑ i ∈ I, ∑ j ∈ J, cycleProduct n (a i) (b j) x := by
  classical
  let left (v : Cycles P s) : Cycles P r →+ Cycles P (r + s - n) :=
    { toFun := fun u => cycleProduct n u v
      map_zero' := by simp [cycleProduct, Specs.SchemeFoundations.ProperIntersectionTorCycle.cycleProduct]
      map_add' := fun u u' => cycleProductAddLeft n u u' v }
  let right (u : Cycles P r) : Cycles P s →+ Cycles P (r + s - n) :=
    { toFun := cycleProduct n u
      map_zero' := by
        simp [cycleProduct, Specs.SchemeFoundations.ProperIntersectionTorCycle.cycleProduct]
      map_add' := fun v v' => cycleProductAddRight n u v v' }
  change left (∑ j ∈ J, b j) (∑ i ∈ I, a i) x = _
  rw [map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change right (a i) (∑ j ∈ J, b j) x = _
  rw [map_sum, Finsupp.finsetSum_apply]
  rfl

private lemma primeFactorClosure_subset {P : Scheme.{u}} [IsLocallyNoetherian P]
    (F : P.Modules) (hF : IsCoherent F) (x : P)
    (U : CommutativeAlgebraNotes.PrimeFiltration (P.presheaf.stalk x) (stalkModule F x))
    (i : Fin U.length) :
    closure ({P.fromSpecStalk x (U.prime i)} : Set P) ⊆ moduleSupport F := by
  obtain ⟨_, hsub⟩ := coherentStalkSupportSubset F x hF
  apply closure_minimal _ (ChowCycleGroups.moduleSupportClosed F hF)
  rw [Set.singleton_subset_iff]
  apply hsub (U.factor_support_subset i ?_)
  rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  exact (PrimeSpectrum.mem_zeroLocus _ _).mpr (by rfl)

open private torCongr from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.EqualCharacteristicIntersection

open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs (cutoffEuler) in
private lemma torCoefficient_reducedClosures_eq {P : Scheme.{u}} (x : P)
    (a b : PrimeSpectrum (P.presheaf.stalk x)) :
    let R := P.presheaf.stalk x
    torCoefficient (closedModule (reducedClosureι (P.fromSpecStalk x a)))
      (closedModule (reducedClosureι (P.fromSpecStalk x b))) x =
      cutoffEuler (ModuleCat.of R (R ⧸ a.asIdeal)) (ModuleCat.of R (R ⧸ b.asIdeal))
        (IsLocalRing.maximalIdeal R).spanFinrank := by
  intro R
  obtain ⟨ea⟩ := reducedClosure_stalkPrime x a
  obtain ⟨eb⟩ := reducedClosure_stalkPrime x b
  unfold torCoefficient cutoffEuler
  apply Finset.sum_congr rfl
  intro q _
  have h := (torCongr
    (M := stalkModule (closedModule (reducedClosureι (P.fromSpecStalk x a))) x)
    (M' := ModuleCat.of R (R ⧸ a.asIdeal))
    (N := stalkModule (closedModule (reducedClosureι (P.fromSpecStalk x b))) x)
    (N' := ModuleCat.of R (R ⧸ b.asIdeal)) ea eb q).length_eq
  rw [h]

private lemma pointDim_lt_dimBound_of_not_hasDimension {P : Scheme.{u}} (y : P) (r : ℤ)
    (h : pointDim y ≤ dimBound r) (hne : ¬HasDimension (pointDim y) r) : pointDim y < dimBound r := by
  have hb : pointDim y ≠ ⊥ := by
    let z : closure ({y} : Set P) := ⟨y, subset_closure (Set.mem_singleton y)⟩
    haveI : Nonempty (IrreducibleCloseds ↥(closure ({y} : Set P))) :=
      ⟨⟨closure ({z} : Set _), isIrreducible_singleton.closure, isClosed_closure⟩⟩
    have hd : 0 ≤ pointDim y := Order.krullDim_nonneg
    intro h
    rw [h] at hd
    exact WithBot.not_coe_le_bot (0 : ℕ∞) hd
  by_contra! hn
  have ht := le_antisymm h hn
  have hr : 0 ≤ r := by
    by_contra! hh
    rw [dimBound, ite_eq_right (not_le.mpr hh)] at ht
    exact hb ht
  exact hne ⟨hr, ht.trans (ite_eq_left hr)⟩

open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs (cutoffEuler) in
private lemma primePairEuler_eq_cycleProduct_apply {k : Type u} [Field k] {P : Scheme.{u}}
    [IsIntegral P] [IsNoetherian P]
    (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    (n : ℕ) (hn : topologicalKrullDim P = (n : WithBot ℕ∞)) (r s : ℤ)
    (x : CyclePoint P (r + s - n))
    (a b : PrimeSpectrum (P.presheaf.stalk x.1))
    (ha : pointDim (P.fromSpecStalk x.1 a) ≤ dimBound r)
    (hb : pointDim (P.fromSpecStalk x.1 b) ≤ dimBound s)
    (hd : topologicalKrullDim ↥(closure ({P.fromSpecStalk x.1 a} : Set P) ∩
      closure ({P.fromSpecStalk x.1 b} : Set P)) ≤ dimBound (r + s - n))
    (hs : Module.support (P.presheaf.stalk x.1) (P.presheaf.stalk x.1 ⧸ a.asIdeal) ∩
      Module.support (P.presheaf.stalk x.1) (P.presheaf.stalk x.1 ⧸ b.asIdeal) ⊆
        {IsLocalRing.closedPoint (P.presheaf.stalk x.1)}) :
    let R := P.presheaf.stalk x.1
    cutoffEuler (ModuleCat.of R (R ⧸ a.asIdeal)) (ModuleCat.of R (R ⧸ b.asIdeal))
      (IsLocalRing.maximalIdeal R).spanFinrank =
      cycleProduct n (primeFactorCycle x.1 r a) (primeFactorCycle x.1 s b) x := by
  classical
  intro R
  unfold primeFactorCycle
  split
  · split
    · simp only [cycleProduct, Specs.SchemeFoundations.ProperIntersectionTorCycle.cycleProduct,
        Finsupp.sum_single_index, mul_zero, zero_smul, mul_one, one_smul]
      rw [intersectionCycle_apply_eq_torCoefficient p]
      · exact (torCoefficient_reducedClosures_eq x.1 a b).symm
      · change topologicalKrullDim ↥(Set.range (reducedClosureι (P.fromSpecStalk x.1 a)) ∩
          Set.range (reducedClosureι (P.fromSpecStalk x.1 b))) ≤ dimBound (r + s - n)
        rw [reducedClosure_range (P.fromSpecStalk x.1 a), reducedClosure_range (P.fromSpecStalk x.1 b)]
        exact hd
    · rename_i hn'
      rw [primePairEuler_eq_zero_of_lower_grade p n hn r s x a b ha hb
        (Or.inr (pointDim_lt_dimBound_of_not_hasDimension _ _ hb hn')) hs]
      simp [cycleProduct, Specs.SchemeFoundations.ProperIntersectionTorCycle.cycleProduct]
  · rename_i hn'
    rw [primePairEuler_eq_zero_of_lower_grade p n hn r s x a b ha hb
      (Or.inl (pointDim_lt_dimBound_of_not_hasDimension _ _ ha hn')) hs]
    simp [cycleProduct, Specs.SchemeFoundations.ProperIntersectionTorCycle.cycleProduct]

open Classical in
private lemma moduleCycle_filter_eq_zero {k : Type u} [Field k] {P : Scheme.{u}} [IsNoetherian P]
    (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (r : ℤ) (F : P.Modules) (hF : IsCoherent F)
    (hd : topologicalKrullDim (moduleSupport F) ≤ dimBound r) (x : P)
    (hx : x ∉ moduleSupport F) : (moduleCycle r F).filter (fun y => y.1 ⤳ x) = 0 := by
  classical
  ext y
  rw [Finsupp.filter_apply, Finsupp.zero_apply]
  split
  · rename_i hy
    have hn : y.1 ∉ moduleSupport F := fun h =>
      hx ((closure_minimal (Set.singleton_subset_iff.mpr h)
        (ChowCycleGroups.moduleSupportClosed F hF)) hy.mem_closure)
    haveI : Subsingleton (ModuleStalk F y.1) := not_nontrivial_iff_subsingleton.mp hn
    rw [moduleCycle_eq_length p r F hF hd y, Module.length_eq_zero]
    rfl
  · rfl

open Classical in
/-- Counting the multiplicity of a localized prime filtration gives the
coefficient comparison for the coherent intersection product. -/
theorem coherentProduct_of_primeFiltrationCount
    (hcount : ∀ {P : Scheme.{u}} [IsLocallyNoetherian P] (F : P.Modules) (_hF : IsCoherent F)
      (x : P) (U : CommutativeAlgebraNotes.PrimeFiltration (P.presheaf.stalk x) (stalkModule F x))
      (q : PrimeSpectrum (P.presheaf.stalk x)),
      (∀ q' ∈ Module.support (P.presheaf.stalk x) (stalkModule F x), q' ≤ q → q' = q) →
      let y := P.fromSpecStalk x q
      Module.length (P.presheaf.stalk y) (ModuleStalk F y) =
        ∑ i : Fin U.length, if U.prime i = q then (1 : ℕ∞) else 0) :
    coherentProductType.{u} := by
  classical
  intro k _ _ P _ _ p _ _ _ n hn F G r s hF hG hr hs hD T hT
  refine ⟨moduleCyclesMeetProperly n F G r s hF hG hD, ?_⟩
  apply Finsupp.ext
  intro x
  rw [torSheafCycleSum_apply p n hn _ F G hF hD T hT x, cycleProduct_filter_apply]
  by_cases hx : x.1 ∈ moduleSupport F ∩ moduleSupport G
  · have hc := (ChowCycleGroups.moduleSupportClosed F hF).inter
      (ChowCycleGroups.moduleSupportClosed G hG)
    have hg := generic_of_dimension_bound p _ _ hc hD x hx
    obtain ⟨U, V, hIso, hsum⟩ := stalkEuler_eq_primeFiltrationSum p F G x.1 hF hG hg
    have hu := sum_primeFactorCycle_eq_filter p F hF r hr x.1 U (hcount F hF x.1 U)
    have hv := sum_primeFactorCycle_eq_filter p G hG s hs x.1 V (hcount G hG x.1 V)
    rw [← hu, ← hv, cycleProduct_apply_finsetSums, hsum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hi := primeFactorClosure_subset F hF x.1 U i
    have hj := primeFactorClosure_subset G hG x.1 V j
    have ha : pointDim (P.fromSpecStalk x.1 (U.prime i)) ≤ dimBound r :=
      (IsEmbedding.inclusion hi).isInducing.topologicalKrullDim_le.trans hr
    have hb : pointDim (P.fromSpecStalk x.1 (V.prime j)) ≤ dimBound s :=
      (IsEmbedding.inclusion hj).isInducing.topologicalKrullDim_le.trans hs
    have hd := (IsEmbedding.inclusion (Set.inter_subset_inter hi hj)).isInducing.topologicalKrullDim_le.trans hD
    exact (primePairEuler_eq_cycleProduct_apply p n hn r s x _ _ ha hb hd (hIso i j)).symm
  · rw [torCoefficient_eq_zero_of_not_mem_support_inter F G x.1 hx]
    by_cases hf : x.1 ∈ moduleSupport F
    · have hg : x.1 ∉ moduleSupport G := fun h => hx ⟨hf, h⟩
      rw [moduleCycle_filter_eq_zero p s G hG hs x.1 hg]
      simp [cycleProduct, Specs.SchemeFoundations.ProperIntersectionTorCycle.cycleProduct]
    · rw [moduleCycle_filter_eq_zero p r F hF hr x.1 hf]
      simp [cycleProduct, Specs.SchemeFoundations.ProperIntersectionTorCycle.cycleProduct]

theorem coherentProduct : coherentProductType.{u} := by
  apply coherentProduct_of_primeFiltrationCount
  intro P _ F hF x U q hq
  exact StalkPrimeFiltrationMultiplicity.length_eq_count P F hF x U q hq

end
end SchemeFoundations.ProperIntersectionTorCycle
