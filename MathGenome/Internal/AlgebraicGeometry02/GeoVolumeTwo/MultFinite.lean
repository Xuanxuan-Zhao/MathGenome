import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Flat.Localization
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MultFinite
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Ample
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Dimension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZMT
import Mathlib.AlgebraicGeometry.QuasiAffine
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open SchemeFoundations SchemeFoundations.LineBundleSpecs AmpleLemmas
open SchemeFoundations.LineBundles
open scoped GrpObj MonObj
open private nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

universe u
noncomputable section
namespace GeoVolumeTwo.MultFinite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k : Type u} [Field k] {A : SchemeOverRing k} [GrpObj A]

lemma symmetricAmple (h : IsAbelianVariety A) [CompactSpace A.left] :
    ∃ M : LineBundle A.left, IsAmple M ∧
      MOD02.pb M (intMultiplication A (-1)) = picClass M := by
  have : IsProper A.hom := h.1
  have : A.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from A.hom]
    infer_instance
  obtain ⟨n,i,hi,he⟩ := (MOD01.structureTheorem A h).2.2
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts _ n
  obtain ⟨q,hq,_⟩ := RepresentableProjectivePoints.universalTuple _ n C
  let L := pullbackLineBundle i q.line
  have ha := Ample.converse A.hom L ⟨n,C,q,Over.homMk i he,hq,hi,⟨Iso.refl _⟩⟩
  let j := intMultiplication A (-1)
  have hj : j ≫ j = 𝟙 A := by
    simp [j,intMultiplication,GrpObj.comp_inv]
  have hj' : j.left ≫ j.left = 𝟙 A.left := congrArg (fun f : A ⟶ A => f.left) hj
  let : IsIso j.left := ⟨j.left,hj',hj'⟩
  refine ⟨tensorLineBundle L (pullbackLineBundle j.left L),
    FieldDescent.tensorAmple _ _ ha (FieldDescent.affinePull j.left L ha),?_⟩
  change pullbackPic j.left (picClass L * pullbackPic j.left (picClass L)) =
    picClass L * pullbackPic j.left (picClass L)
  rw [map_mul,
    ← show pullbackPic (j.left ≫ j.left) (picClass L) = pullbackPic j.left (pullbackPic j.left (picClass L)) from
      pullbackPicClass_comp j.left j.left (picClass L),
    hj', show pullbackPic (𝟙 _) (picClass L) = picClass L from pullbackPicClass_id A.left (picClass L), mul_comm]

lemma quasiAffineOfTrivialAmple {X : Scheme.{u}} [CompactSpace X]
    (h : IsAmple (trivialLineBundle X)) : X.IsQuasiAffine := by
  apply Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen
  intro x
  obtain ⟨_,⟨ha,n,_,s,rfl⟩,hx,_⟩ :=
    Opens.isBasis_iff_nbhd.mp h (U := ⊤) (x := x) trivial
  let L := trivialLineBundle X
  obtain ⟨e⟩ := (MOD02.classIso (linePower L n) L).mp
    ((classPower L n).trans (one_pow n))
  have he := (nonvanishing_iso (linePower L n).property L.property e s).symm.trans
    (unitOpen (e.hom.app ⊤ s))
  exact ⟨e.hom.app ⊤ s, he ▸ ha, he ▸ hx⟩

/-- On each geometric fibre the ample pullback is trivial. The fibre is therefore
quasi-affine, and properness makes its open immersion into its affinization finite. -/
lemma finiteOfPullback {X : Scheme.{u}} [CompactSpace X]
    (p : X ⟶ Spec (.of k)) [IsSeparated p] (f : X ⟶ X) [IsProper f]
    (M : LineBundle X) (ha : IsAmple (pullbackLineBundle f M)) : IsFinite f := by
  refine @ZMT.properQuasiFiniteIsFinite _ _ f inferInstance ?_
  apply (ZMT.iffFiniteGeometricFibers f).mpr
  intro K _ _ g
  have : IsAffineHom g := IsAffineHom.of_comp g p
  let Y := pullback f g
  let a := pullback.fst f g
  let b := pullback.snd f g
  let := QuasiCompact.compactSpace_of_compactSpace b
  have : IsAffineHom a := MorphismProperty.pullback_fst (P := @IsAffineHom) f g inferInstance
  have he : pullbackPic a (pullbackPic f (picClass M)) = 1 := by
    have hg : pullbackPic g (picClass M) = 1 := MOD02.pointClass (pullbackLineBundle g M)
    have e : pullbackPic (a ≫ f) (picClass M) = pullbackPic a (pullbackPic f (picClass M)) := pullbackPicClass_comp a f (picClass M)
    rw [← e, show a ≫ f = b ≫ g from pullback.condition]
    refine (pullbackPicClass_comp b g (picClass M)).trans ?_
    change pullbackPic b (pullbackPic g (picClass M)) = 1
    rw [hg,map_one]
  let D := pullbackLineBundle a (pullbackLineBundle f M)
  obtain ⟨e⟩ := (MOD02.classIso D (trivialLineBundle Y)).mp he
  have : Y.IsQuasiAffine := quasiAffineOfTrivialAmple
    ((ampleIso (M := D) (L := trivialLineBundle Y) e).mp (FieldDescent.affinePull a _ ha))
  have : IsProper (Y.toSpecΓ ≫ Spec.map b.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    infer_instance
  have : IsProper Y.toSpecΓ := IsProper.of_comp _ (Spec.map b.appTop)
  have : IsFinite Y.toSpecΓ := ZMT.properQuasiFiniteIsFinite _
  have : IsAffine Y := isAffine_of_isAffineHom Y.toSpecΓ
  have : IsFinite b := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,inferInstance⟩
  apply Finite.of_finite_univ
  simpa using b.finite_preimage Set.finite_univ

lemma finite (h : IsAbelianVariety A) (n : ℕ) (hn : 1 ≤ n) :
    IsFinite (intMultiplication A n).left := by
  have : IsProper A.hom := h.1
  let := QuasiCompact.compactSpace_of_compactSpace A.hom
  let f := intMultiplication A n
  have : IsProper (f.left ≫ A.hom) := by rw [Over.w]; infer_instance
  have : IsProper f.left := IsProper.of_comp _ A.hom
  obtain ⟨M,ha,hs⟩ := symmetricAmple h
  apply finiteOfPullback A.hom f.left M
  apply (Ample.powers M _ (n^2) (by positivity) _).mpr ha
  apply (MOD02.classIso (pullbackLineBundle f.left M) (linePower M (n^2))).mp
  refine (MOD02.quadratic h M hs n).trans ?_
  rw [← Nat.cast_pow, zpow_natCast]
  exact (classPower M (n^2)).symm

/-- Discrete fibres preserve strict specialization chains. Finite dimension then forces
the generic point to map to itself, and the image is closed. -/
lemma finiteSurj {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [IsProper p] (f : X ⟶ X) [IsFinite f] : Surjective f := by
  have hs : StrictMono f := by
    intro x y h
    refine ⟨((show y ⤳ x from h.le).map f.continuous), ?_⟩
    intro hr
    have he := ((show f x ⤳ f y from hr).antisymm ((show y ⤳ x from h.le).map f.continuous)).eq
    let a : f ⁻¹' {f y} := ⟨x,he⟩
    let b : f ⁻¹' {f y} := ⟨y,rfl⟩
    have e := ((subtype_specializes_iff b a).mpr h.le).map (f.fiberHomeo (f y)).symm.continuous
    exact h.ne (congrArg Subtype.val ((f.fiberHomeo (f y)).symm.injective
      (specializes_iff_eq.mp e)).symm)
  let z := genericPoint X
  have he : f z = z := by
    by_contra hn
    have hl : f z < z := ⟨genericPoint_specializes _, fun hr => hn ((show f z ⤳ z from hr).antisymm (genericPoint_specializes _)).eq⟩
    obtain ⟨n,hd,_⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k X p
    have hf := Order.height_le_krullDim (f z)
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at hf
    change (Order.height (f z) : WithBot ℕ∞) ≤ topologicalKrullDim X at hf
    rw [hd] at hf
    exact (Order.height_strictMono hl ((WithBot.coe_le_coe.mp hf).trans_lt
      (ENat.natCast_lt_top n))).not_ge (Order.height_le_height_apply_of_strictMono f hs z)
  constructor
  intro x
  have hx := (genericPoint_specializes x).mem_closed (f.isClosedMap _ isClosed_univ)
    (show z ∈ f '' Set.univ from ⟨z,trivial,he⟩)
  obtain ⟨y,_,hy⟩ := hx
  exact ⟨y,hy⟩

end GeoVolumeTwo.MultFinite

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped GrpObj MonObj
namespace GeoVolumeTwo.MultFinite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A] [IsCommMonObj A]
/-- The difference map sends a pair with equal multiples to the kernel. The resulting
square exhibits the second projection as a base change of the kernel over the field. -/
lemma selfFlat (n : ℤ) :
    Flat (pullback.snd (intMultiplication A n).left (intMultiplication A n).left) := by
  let f := intMultiplication A n
  let x := pullback.fst f f
  let y := pullback.snd f f
  have mulF {T : SchemeOverRing k} (a b : T ⟶ A) :
      (a * b) ≫ f = (a ≫ f) * (b ≫ f) := by
    simp [f,intMultiplication,GrpObj.comp_zpow,mul_zpow]
  have hz : (x / y) ≫ f = y ≫ (1 : A ⟶ A) := by
    rw [MonObj.comp_one]
    have h : x ≫ f = y ≫ f := pullback.condition
    simp only [f,intMultiplication,GrpObj.comp_zpow,Category.comp_id] at h ⊢
    rw [div_zpow,h,div_self']
  have H : IsPullback (x / y) y f (1 : A ⟶ A) := by
    have eq (s : PullbackCone f (1 : A ⟶ A)) : (s.fst * s.snd) ≫ f = s.snd ≫ f := by
      rw [mulF,s.condition,MonObj.comp_one,one_mul]
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hz
      (fun s => pullback.lift _ _ (eq s)) ?_ ?_ ?_)
    · intro s
      rw [GrpObj.comp_div]
      simp [x,y]
    · intro s
      exact pullback.lift_snd _ _ _
    · intro s m h h'
      rw [GrpObj.comp_div,h',div_eq_iff_eq_mul] at h
      exact pullback.hom_ext (h.trans (pullback.lift_fst _ _ _).symm)
        (h'.trans (pullback.lift_snd _ _ _).symm)
  let u := groupUnit A
  let a := pullback.fst f u
  let b := pullback.snd f u
  have H' : IsPullback (x / y) y f (toUnit A ≫ u) := H
  let d := pullback.lift (x / y) (y ≫ toUnit A) (H'.w.trans (Category.assoc _ _ _).symm)
  have D : IsPullback d y b (toUnit A) := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f u)
    rw [pullback.lift_fst]
    exact H'
  have hb : Flat b.left := by
    have h : b.left = (pullback f u).hom := by simpa using Over.w b
    rw [h]; exact inferInstanceAs (Flat (show _ ⟶ Spec (.of k) from (pullback f u).hom))
  have hy : Flat y.left := MorphismProperty.of_isPullback (D.map (Over.forget _)) hb
  have E : IsPullback x.left y.left f.left f.left :=
    (IsPullback.of_hasPullback f f).map (Over.forget _)
  change Flat (pullback.snd f.left f.left)
  rw [← E.isoPullback_inv_snd]
  infer_instance

end GeoVolumeTwo.MultFinite
namespace GeoVolumeTwo.MultFinite

open TensorProduct Module IsLocalRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
/-- Lift a residue basis and use Nakayama for spanning. After the injective local
extension, flatness gives independence, which descends along the injection. -/
lemma freeDescend (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hi : Function.Injective (algebraMap R S)) [Module.Flat S (S ⊗[R] M)] :
    Module.Free R M := by
  let k := ResidueField R
  let l := ResidueField S
  let b := Module.finBasis k (k ⊗[R] M)
  choose v hv using fun i => TensorProduct.mk_surjective R M k residue_surjective (b i)
  have hs := IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv
  apply Module.Free.of_basis (Basis.mk _ hs.ge)
  apply LinearIndependent.of_comp (TensorProduct.mk R S M 1)
  apply LinearIndependent.restrict_scalars (K := S) (by simpa [Algebra.smul_def] using hi)
  apply Module.IsLocalRing.linearIndependent_of_flat
  let e := AlgebraTensorModule.cancelBaseChange R S l l M
  let d := AlgebraTensorModule.cancelBaseChange R k l l M
  convert ((b.baseChange l).map (d.trans e.symm)).linearIndependent using 1
  ext i
  simp [d,e,← show ∀ i, (1 : k) ⊗ₜ[R] v i = b i from hv]

/-- Localize at a maximal ideal and at a maximal ideal above it to descend freeness
from the self base change of a finite extension of domains. -/
lemma projectiveDescend (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain S] [Module.Finite R S] [Module.FinitePresentation R S]
    (hi : Function.Injective (algebraMap R S)) [Module.Flat S (S ⊗[R] S)] :
    Module.Projective R S := by
  have := (faithfulSMul_iff_algebraMap_injective R S).mpr hi
  apply Module.projective_of_localization_maximal'
    (fun p _ => Localization.AtPrime p) (fun p _ => Localization.AtPrime p ⊗[R] S)
    (fun p _ => TensorProduct.mk R (Localization.AtPrime p) S 1)
  intro p hp
  obtain ⟨q,hq,hov⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) p
  let A := Localization.AtPrime p
  let B := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap A B) :=
    Localization.isLocalHom_localRingHom p q _ hov.over
  have h : Function.Injective (algebraMap A B) := by
    exact IsLocalization.map_injective_of_injective' S (M := p.primeCompl)
      (N := q.primeCompl) B (by intro x hx; change x ∉ p at hx; rw [hov.over] at hx; exact hx) (by simp) hi
  have : Module.Flat B (B ⊗[A] (A ⊗[R] S)) := Module.Flat.of_linearEquiv
    ((AlgebraTensorModule.cancelBaseChange R A B B S).trans
      (AlgebraTensorModule.cancelBaseChange R S B B S).symm)
  have := freeDescend A B (A ⊗[R] S) h
  infer_instance

lemma affineProjective {R S T : CommRingCat.{u}} [IsDomain S] [IsNoetherianRing R]
    (φ : R ⟶ S) (g h : S ⟶ T) (sq : IsPushout φ φ g h)
    (hg : g.hom.Flat) (hf : φ.hom.Finite) (hi : Function.Injective φ) :
    SchemeFoundations.LineBundleSpecs.IsFiniteLocallyFree
      ((Scheme.Modules.pushforward (Spec.map φ)).obj (LineBundleSpecs.unit (Spec S))) := by
  let := φ.hom.toAlgebra
  let := g.hom.toAlgebra
  have : Module.Finite R S := hf
  have : Module.FinitePresentation R S := Module.finitePresentation_of_finite _ _
  have : Module.Flat S T := hg
  let H := CommRingCat.isPushout_tensorProduct R S S
  let d : S ⊗[R] S ≃+* T := (H.isoIsPushout S S sq).commRingCatIsoToRingEquiv
  let e : S ⊗[R] S ≃ₐ[S] T :=
    { __ := d
      commutes' := fun s => congr($(H.inl_isoIsPushout_hom S S sq).hom s) }
  have : Module.Flat S (S ⊗[R] S) := Module.Flat.of_linearEquiv e.toLinearEquiv
  have : Module.Projective R S := projectiveDescend R S hi
  obtain ⟨_,p,_⟩ := SchemeFoundations.AffineModuleOperations.affine_adjoint_formulas.{u}
  let I := (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S)
  let t : S ≃ₗ[R] I := { AddEquiv.refl S with
    map_smul' := fun r x => Algebra.smul_def r x }
  exact FiniteNorm.finiteFree_transport ((p φ).app (ModuleCat.of S S)).symm
    ((QCoh.finiteFree R I).mpr ⟨Module.Finite.equiv t, Module.Projective.of_equiv' t⟩)

open private shrink from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
open Specs.GeoVolumeTwo.FiniteNorm (push FiniteFree)

/-- Compute the self base change on affine charts and transfer the resulting finite
projective presentations to the pushforward of the structure sheaf. -/
lemma locallyFree {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ X) [IsFinite f] [Surjective f] [Flat (pullback.snd f f)] :
    FiniteFree f := by
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  refine ⟨inferInstance,?_⟩
  intro x
  obtain ⟨_,⟨U : X.Opens,hU,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  let V := f ⁻¹ᵁ U
  have hV := hU.preimage f
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  obtain ⟨z,hz⟩ := f.surjective x
  have : Nonempty V := ⟨⟨z,show f z ∈ U from hz.symm ▸ hx⟩⟩
  have : IsDomain Γ(X,V) := IsIntegral.component_integral V
  let a := pullback.fst f f
  let b := pullback.snd f f
  let W := b ⁻¹ᵁ V
  have hw : W = a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ V := by
    have eq : a ⁻¹ᵁ V = b ⁻¹ᵁ V := by
      unfold V
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
        show a ≫ f = b ≫ f from pullback.condition]
    rw [eq,inf_idem]
  have sq := (isIso_pushoutSection_iff (IsPullback.of_hasPullback f f)
    (show V ≤ f ⁻¹ᵁ U from le_rfl) (show V ≤ f ⁻¹ᵁ U from le_rfl) hw).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ hU hV hV)
  rw [Scheme.Hom.appLE_eq_app] at sq
  have ht := affineProjective (f.app U) _ _ sq.flip
    (b.flat_appLE hV (hV.preimage b) _) (f.finite_app U hU) (f.app_injective U)
  obtain ⟨_,_,p,_⟩ := SchemeFoundations.AffineModuleOperations.affine_chart_comparison f hU
  let i := (hU.preimage f).fromSpec
  let e := p.app (LineBundleSpecs.unit X) ≪≫
    (push (Spec.map (f.app U))).mapIso (Scheme.Modules.restrictUnitIso i)
  have he := FiniteNorm.finiteFree_transport e.symm ht
  obtain ⟨y,rfl⟩ : x ∈ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hx
  obtain ⟨D,hy,n,⟨t⟩⟩ := he y
  let j := D.ι ≫ hU.fromSpec
  have hj : hU.fromSpec y ∈ Set.range j := ⟨⟨y,hy⟩,rfl⟩
  let O := j.opensRange
  have hd : Set.range O.ι ⊆ Set.range j := by rw [O.range_ι]; exact Set.Subset.rfl
  let w := (Scheme.Modules.restrictFunctorComp D.ι hU.fromSpec).app
    ((push f).obj (LineBundleSpecs.unit X)) ≪≫ t
  exact ⟨O,hj,n,shrink (E := (push f).obj (LineBundleSpecs.unit X)) (d := n) hd ⟨w⟩⟩

theorem multiplication : Specs.GeoVolumeTwo.MultFinite.multiplication.{u} := by
  intro k _ A _ h n hn
  have : IsProper A.hom := h.1
  have : GeometricallyIntegral A.hom := h.2
  have : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : IsCommMonObj A := (MOD01.structureTheorem A h).2.1
  let f := (intMultiplication A n).left
  have : IsFinite f := finite h n hn
  have : Surjective f := finiteSurj A.hom f
  have : Flat (pullback.snd f f) := selfFlat A n
  exact ⟨locallyFree f,inferInstance⟩

end GeoVolumeTwo.MultFinite
