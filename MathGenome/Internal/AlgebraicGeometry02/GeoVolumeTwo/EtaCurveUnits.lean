import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaDivisor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCurveUnits
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
/-!
# Étale cohomology of units on smooth integral curves

For the generic direct image, compute the presheaf of cohomology on
integral affine étale charts before sheafification. Each generic fibre
is the spectrum of the chart’s function field. For the point term, use
finite pushforward and express the coproduct as a filtered colimit.
See also Stacks Project, Étale Cohomology, §59.68 (tag 03RH).
-/

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedCategory.Plus
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
namespace GeoVolumeTwo.EtaCurveUnits
open CoproductsFromFiniteFiltered
section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive]

omit [Abelian C] [F.Additive] in
lemma zeroColim {J : Type*} [Category* J] (K : J ⥤ C) [HasColimit K] [PreservesColimit K F]
    (h : ∀ j, IsZero (F.obj (K.obj j))) : IsZero (F.obj (colimit K)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (isColimitOfPreserves F (colimit.isColimit K)).hom_ext
  intro j
  exact (h j).eq_of_src _ _

/-- An additive functor preserving filtered colimits kills a coproduct if it kills every summand. -/
lemma zeroSum [HasFilteredColimitsOfSize.{u,u} C] [HasCoproducts.{u} C]
    [PreservesFilteredColimitsOfSize.{u,u} F] {ι : Type u} (V : ι → C)
    (h : ∀ i, IsZero (F.obj (V i))) : IsZero (F.obj (∐ V)) := by
  let K := Discrete.functor V
  refine IsZero.of_iso ?_ (F.mapIso (colimit.isoColimitCocone (liftToFinsetColimitCocone K)))
  apply zeroColim F (liftToFinsetObj K)
  intro s
  exact zeroColim F (Discrete.functor fun i : s => K.obj i) (fun j => h j.as.val.as)

lemma transferToInt (M : C) (I : InjectiveResolution M) (n : ℕ)
    (h : IsZero (((F.mapHomologicalComplex _).obj I.cocomplex).homology (n+1))) :
    IsZero (((F.mapHomologicalComplex _).obj I.cochainComplex).homology ((n+1 : ℕ) : ℤ)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)] at h
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n : ℤ) ((n+1 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ)
      (by simp) (by simp; omega)]
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk
    (F.mapIso (I.cochainComplexXIso _ n rfl)).symm
    (F.mapIso (I.cochainComplexXIso _ (n+1) rfl)).symm
    (F.mapIso (I.cochainComplexXIso _ (n+2) rfl)).symm ?_ ?_) h
  · change F.map _ ≫ F.map (I.cochainComplex.d _ _) = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, I.cochainComplex_d _ _ n (n+1) rfl rfl, Iso.inv_hom_id_assoc]
  · change F.map _ ≫ F.map (I.cochainComplex.d _ _) = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, I.cochainComplex_d _ _ (n+1) (n+2) rfl rfl, Iso.inv_hom_id_assoc]
end

/-- Compute both notions of higher functor with the same injective resolution. -/
lemma fromRightDerived {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (M : C) (n : ℕ) (hn : 0 < n)
    (h : IsZero ((F.rightDerived n).obj M)) : IsZero ((higher F n).obj M) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let I := injectiveResolution M
  let K : CochainComplex.Plus C := ⟨I.cochainComplex, 0, inferInstance⟩
  let a : (EtaSlice.singleC C).obj M ⟶ K := ObjectProperty.homMk I.ι'
  have ha : IsIso (Q.map a) := by
    apply Localization.inverts Q (CochainComplex.Plus.quasiIso C)
    rw [CochainComplex.Plus.quasiIso_iff]
    exact inferInstanceAs (QuasiIso I.ι')
  have hi : ∀ i, Injective (K.obj.X i) := fun i =>
    inferInstanceAs (Injective (I.cochainComplex.X i))
  have := EtaDerived.unitIso F K
  let e := (derive F).mapIso ((EtaSlice.singleIso C).app M ≪≫ asIso (Q.map a)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm
  exact (transferToInt F M I n (h.of_iso (I.isoRightDerivedObj F (n+1)).symm)).of_iso
    ((homologyFunctor D (n.succ : ℤ)).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors D _).app
        ((F.mapHomologicalComplex _).obj I.cochainComplex))

open Etale.Slice
variable {X Y : Scheme.{u}} {c : continuousChange.{u}}

lemma shiftZero {S : ShortComplex (AbSheaf X)} (s : S.ShortExact) (n : ℕ)
    (h₃ : IsZero ((H AddCommGrpCat.{u} X n).obj S.X₃)) (h₂ : IsZero ((H AddCommGrpCat.{u} X (n+1)).obj S.X₂)) :
    IsZero ((H AddCommGrpCat.{u} X (n+1)).obj S.X₁) := by
  have t := (RGamma AddCommGrpCat.{u} X).map_distinguished _ ((EtaDerived.exactness.{u,u+1} _).1 s)
  have e := (homologyFunctor AddCommGrpCat.{u} 0).homologySequence_exact₁ _ t n ((n+1 : ℕ) : ℤ) rfl
  exact e.isZero_of_both_isZero h₃ h₂

def evalUnits (s : Derived.System AddCommGrpCat.{u} c) (d : rootsDescent.{u}) (U : X.Etale) (n : ℕ) :
    ((classes AddCommGrpCat.{u} X n).obj (Gm d X)).obj (op U) ≅ (H AddCommGrpCat.{u} U.left n).obj (Gm d U.left) := by
  have : AlgebraicGeometry.Etale U.hom := U.prop
  let b := (s.adj U.hom).leftAdjointUniq (EtaSlice.resAdj AddCommGrpCat.{u} c U.hom)
  exact (EtaSlice.evalIso AddCommGrpCat.{u} c s EtaImages.groups.2 U n).app (Gm d X) ≪≫
    (H AddCommGrpCat.{u} U.left n).mapIso (b.app (Gm d X))

lemma sheafifyZero (L : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (h : ∀ (F : AbSheaf X) (a b : L ⟶ F.obj), a = b) :
    IsZero ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj L) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv L _).injective
  apply h

/-- Acyclicity for direct image identifies the derived pushforward with
the single complex on the ordinary pushforward. -/
lemma leray (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y) (M : AbSheaf X)
    (h : ∀ n : ℕ, 0 < n → IsZero ((Rq (A := AddCommGrpCat.{u}) c f n).obj M))
    (n : ℕ) (hn : IsZero ((H AddCommGrpCat.{u} X n).obj M)) :
    IsZero ((H AddCommGrpCat.{u} Y n).obj ((direct AddCommGrpCat.{u} c f).obj M)) := by
  let F := direct AddCommGrpCat.{u} c f
  have := (s.adj f).isRightAdjoint
  have : PreservesFiniteLimits F := by unfold F; infer_instance
  let a := (ETAA08.singleMap F).app M
  have ha : IsIso a := by
    apply (DerivedCategory.Plus.isIso_iff a).mpr
    intro i
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have := EtaLowEdge.pushGE s f (Low.one M) 0 inferInstance
      exact (isZero_homology_of_isGE (Low.one (F.obj M)) 0 i hi).isIso
        (isZero_homology_of_isGE ((push AddCommGrpCat.{u} c f).obj (Low.one M)) 0 i hi) _
    · have he := ETAA08.initial_all F M
      let e : singleFunctor (AbSheaf Y) 0 ⋙ homologyFunctor (AbSheaf Y) 0 ≅ 𝟭 _ :=
        DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0
      change IsIso (e.inv.app (F.obj M) ≫ (homologyFunctor _ 0).map a) at he
      exact IsIso.of_isIso_comp_left (e.inv.app (F.obj M)) _
    · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
      exact (isZero_homology_of_isLE (Low.one (F.obj M)) 0 m hi).isIso (h m (by omega)) _
  have := s.inj f
  have := (EtaDerived.compIso (sectionsIso AddCommGrpCat.{u} c f)).1
  exact hn.of_iso ((homologyFunctor AddCommGrpCat.{u} n).mapIso
    ((RGamma AddCommGrpCat.{u} Y).mapIso (asIso a) ≪≫ (asIso ((comparison (sectionsIso AddCommGrpCat.{u} c f)).app
      (Low.one M))).symm))
open Specs.SchemeFoundations.IntegralSchemeNormalization Etale.Divisor
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)
variable {k : Type u} [Field k] [IsAlgClosed k] (d : rootsDescent.{u})

lemma functionFieldZero (p : X ⟶ Spec (.of k)) (hc : IsIntegralCurve p)
    (n : ℕ) (hn : 0 < n) :
    letI := hc.1
    IsZero ((H AddCommGrpCat.{u} (Spec X.functionField) n).obj (Gm d _)) := by
  have := hc.1
  have := hc.2.1
  have := hc.2.2.1
  let := functionFieldAlgebra p
  have ht := (SchemeFoundations.IntegralCurves.functionField_trdeg_iff p).mp hc.2.2.2
  apply fromRightDerived _ _ n hn
  have := etaA01 k X.functionField ht d n hn
  exact AddCommGrpCat.isZero_of_subsingleton _

section
variable [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] (hc : IsIntegralCurve p)
include hc

/-- On integral affine charts the generic fibre already has cohomological
vanishing, before taking germs or sheafifying. -/
lemma chartZero (s : Derived.System AddCommGrpCat.{u} c) (n : ℕ) (hn : 0 < n) (U : X.Etale)
    (hu : EtaDivisor.Good U) :
    IsZero (((relative AddCommGrpCat.{u} (genericPointMorphism X) n).obj (Gm d _)).obj (op U)) := by
  have := hu.1
  have := hu.2
  have : AlgebraicGeometry.Etale U.hom := U.prop
  obtain ⟨g, _, hg⟩ := EtaDivisor.lifts p hc U
  let V := (change (genericPointMorphism X)).obj U
  have : AlgebraicGeometry.Etale V.hom := V.prop
  let W := Scheme.Etale.mk (g ≫ V.hom)
  let e : W ≅ V := MorphismProperty.Over.isoMk (asIso g) rfl
  exact (functionFieldZero d _ (EtaDivisor.chart_curve (X := U.left) p hc U.hom) n hn).of_iso
    (((classes AddCommGrpCat.{u} _ n).obj (Gm d _)).mapIso e.op ≪≫ evalUnits s d W n)

lemma genericZero (s : Derived.System AddCommGrpCat.{u} c) (n : ℕ) (hn : 0 < n) :
    IsZero ((Rq (A := AddCommGrpCat.{u}) c (genericPointMorphism X) n).obj (Gm d _)) := by
  let j := genericPointMorphism X
  let L := (relative AddCommGrpCat.{u} j n).obj (Gm d _)
  refine IsZero.of_iso (sheafifyZero L ?_) ((EtaSlice.sheafIso AddCommGrpCat.{u} c j n).app _).symm
  intro F a b
  apply NatTrans.ext
  funext U
  obtain ⟨V,r,hV,_,hr⟩ := EtaDivisor.chart_cover p U.unop
  apply ConcreteCategory.hom_ext
  intro x
  apply EtaDivisor.sec_ext F r hr
  intro i
  have eq : a.app (op (V i)) = b.app (op (V i)) :=
    (chartZero d p hc s n hn _ (hV i)).eq_of_src _ _
  exact ConcreteCategory.congr_hom
    ((a.naturality (r i).op).symm.trans (by rw [eq,b.naturality])) x
end

open IsLocalRing

/-- On the spectrum of an algebraically closed field global sections are
a stalk at the identity geometric point. -/
lemma pointZero (K : Type u) [Field K] [IsAlgClosed K] (M : AbSheaf (Spec (.of K)))
    (n : ℕ) (hn : 0 < n) : IsZero ((H AddCommGrpCat.{u} _ n).obj M) := by
  let T := Spec (.of K)
  have : IsAlgClosed (ResidueField K) := IsAlgClosed.of_ringEquiv K _
    (RingEquiv.ofBijective (residue K) ⟨(residue K).injective, residue_surjective⟩)
  let b : Point T K := 𝟙 T
  let j := 𝟙 T
  let x := b ≫ j
  let e : sections AddCommGrpCat.{u} T ≅ stalkAb x := NatIso.ofComponents
    (fun F => by
      have := ETA03.localFiber K j b rfl F
      exact asIso ((Scheme.pointSmallEtale x).toPresheafFiber _ (ETA03.mark K j b) F.obj))
    (fun {F G} f => ((Scheme.pointSmallEtale x).toPresheafFiber_naturality f.hom _ _).symm)
  have := (EtaStalk.fiberAb.{u,u} T K x).2.2
  have := preservesFiniteColimits_of_natIso e.symm
  exact ETA03.higherZero (sections AddCommGrpCat.{u} T) n hn M

lemma summandZero (s : Derived.System AddCommGrpCat.{u} c) (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (n : ℕ) (hn : 0 < n) (x : Divisor.Closed X) :
    IsZero ((H AddCommGrpCat.{u} X n).obj (summand c x)) := by
  have : IsClosedImmersion (X.fromSpecResidueField x.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp x.property
  have : IsAlgClosed (X.residueField x.val) :=
    IsAlgClosed.of_ringEquiv k _ (residueFieldIsoBase p x.val x.property).symm.commRingCatIsoToRingEquiv
  exact leray s (X.fromSpecResidueField x.val) (Z _) (fun m hm =>
    (ETA03.groups c (X.fromSpecResidueField x.val)).2.2.1 m hm _) n
      (pointZero (X.residueField x.val) _ n hn)

attribute [local instance] Divisor.coproducts

lemma divisorZero (s : Derived.System AddCommGrpCat.{u} c) (p : X ⟶ Spec (.of k)) (hc : IsIntegralCurve p)
    (n : ℕ) (hn : 0 < n) : IsZero ((H AddCommGrpCat.{u} X n).obj (divisors c X)) := by
  have := hc.2.1
  have := hc.2.2.1
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := ETA01.global_filtered X n
  let e := ETA01.globalIso X n
  refine IsZero.of_iso ?_ (e.symm.app _)
  exact zeroSum (ETA01.globalClasses X n) (summand c (X := X))
    (fun x => (summandZero s p n hn x).of_iso (e.app _))

theorem vanishing : Specs.GeoVolumeTwo.EtaCurveUnits.vanishing.{u} := by
  intro d c k _ _ X p hc hs
  have := hc.1
  obtain ⟨s⟩ := (EtaDerived.systems.2.2.2 c).1
  have hj := genericZero d p hc s
  have hr (n : ℕ) (hn : 0 < n) := leray s (genericPointMorphism X) (Gm d _) hj n
    (functionFieldZero d p hc n hn)
  have hd := divisorZero s p hc
  refine ⟨fun n hn => ⟨hj n hn, hr n hn, hd n hn⟩, ?_⟩
  intro q hq
  obtain ⟨a,w,_,seq⟩ := EtaDivisor.sequence d c p hc
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  exact shiftZero seq n (hd n (by omega)) (hr _ (by omega))

end GeoVolumeTwo.EtaCurveUnits
