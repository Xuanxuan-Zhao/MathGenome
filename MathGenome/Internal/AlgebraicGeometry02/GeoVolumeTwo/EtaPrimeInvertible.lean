import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTrace
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLowEdge
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaKummer
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicJac
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaDerived
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPrimeInvertible
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchemeComponentDimensions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Homology.ModelCategory.Injective

open AlgebraicGeometry CategoryTheory Limits DerivedCategory.Plus
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.Etale.Torsors
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
namespace GeoVolumeTwo.EtaPrimeInvertible

section
open HomologicalComplex
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

def cycleIso (A : CochainComplex C ℤ) :
    ((G.mapHomologicalComplex _).obj A).cycles 0 ≅ G.obj (A.cycles 0) :=
  IsLimit.conePointUniqueUpToIso
    (((G.mapHomologicalComplex _).obj A).cyclesIsKernel 0 1 (by simp))
    (KernelFork.mapIsLimit _ (A.cyclesIsKernel 0 1 (by simp)) G)

lemma cycleIso_fac (A : CochainComplex C ℤ) :
    (cycleIso G A).hom ≫ G.map (A.iCycles 0) =
      ((G.mapHomologicalComplex _).obj A).iCycles 0 :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (((G.mapHomologicalComplex _).obj A).cyclesIsKernel 0 1 (by simp))
    (KernelFork.mapIsLimit _ (A.cyclesIsKernel 0 1 (by simp)) G) WalkingParallelPair.zero

lemma cycles_iso {A B : CochainComplex C ℤ} (g : A ⟶ B)
    [IsIso (cyclesMap g 0)] :
    IsIso (cyclesMap ((G.mapHomologicalComplex _).map g) 0) := by
  have eq : cyclesMap ((G.mapHomologicalComplex _).map g) 0 ≫ (cycleIso G B).hom =
      (cycleIso G A).hom ≫ G.map (cyclesMap g 0) := by
    apply (cancel_mono (G.map (B.iCycles 0))).mp
    rw [Category.assoc, cycleIso_fac, cyclesMap_i, Category.assoc, ← G.map_comp,
      cyclesMap_i, G.map_comp, ← Category.assoc, cycleIso_fac]
    rfl
  exact IsIso.of_isIso_fac_right eq

lemma aug_iso {M : C} (I : InjectiveResolution M) :
    IsIso (homologyMap ((G.mapHomologicalComplex _).map I.ι') 0) := by
  have h (A : CochainComplex C ℤ) [A.IsStrictlyGE 0] :
      IsIso (A.homologyπ 0) ∧ IsIso (((G.mapHomologicalComplex _).obj A).homologyπ 0) := by
    have z := CochainComplex.isZero_of_isStrictlyGE A 0 (-1) (by decide)
    exact ⟨A.isIso_homologyπ (-1) 0 (by simp) (z.eq_of_src _ _),
      HomologicalComplex.isIso_homologyπ _ (-1) 0 (by simp) ((G.map_isZero z).eq_of_src _ _)⟩
  obtain ⟨a,a'⟩ := h ((CochainComplex.singleFunctor C 0).obj M)
  obtain ⟨b,b'⟩ := h I.cochainComplex
  have : IsIso (cyclesMap I.ι' 0) :=
    IsIso.of_isIso_fac_right (homologyπ_naturality I.ι' 0).symm
  have := cycles_iso G I.ι'
  exact IsIso.of_isIso_fac_left (homologyπ_naturality ((G.mapHomologicalComplex _).map I.ι') 0)
end

section
open HomologicalComplex
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

lemma unit_zero (M : C) :
    let A : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj M, 0, inferInstance⟩
    IsIso ((homologyFunctor D 0).map (G.rightDerivedFunctorPlusUnit.app A)) := by
  intro A
  let I := InjectiveResolution.of M
  let B : CochainComplex.Plus C := ⟨I.cochainComplex, 0, inferInstance⟩
  let i : A ⟶ B := ObjectProperty.homMk I.ι'
  have : IsIso (Q.map i) := by
    apply Localization.inverts Q (CochainComplex.Plus.quasiIso C)
    rw [CochainComplex.Plus.quasiIso_iff]
    exact inferInstanceAs (QuasiIso I.ι')
  have : ∀ n, Injective (B.obj.X n) := fun n =>
    inferInstanceAs (Injective (I.cochainComplex.X n))
  have := EtaDerived.unitIso G B
  let j := G.mapCochainComplexPlus.map i
  have : IsIso (homologyMap j.hom 0) := aug_iso G I
  have : IsIso ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).map j.hom) := aug_iso G I
  have eq := (DerivedCategory.homologyFunctorFactors D 0).hom.naturality j.hom
  have : IsIso ((homologyFunctor D 0).map (Q.map j)) := IsIso.of_isIso_fac_right eq
  have e := congrArg (fun f => (homologyFunctor D 0).map f)
    (G.rightDerivedFunctorPlusUnit.naturality i)
  simp only [Functor.comp_map, Functor.map_comp] at e
  exact IsIso.of_isIso_fac_right e.symm
end

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K]
    [Algebra k K] {X Y : Scheme.{u}} {l : ℕ} {d : rootsDescent.{u}}
    {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
    (f : X ⟶ Y) (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))

lemma natural {M P : AbSheaf Y} {N Q' : AbSheaf X}
    (a : M ⟶ P) (b : N ⟶ Q')
    (r : (inverseImage AddCommGrpCat f).obj M ⟶ N)
    (t : (inverseImage AddCommGrpCat f).obj P ⟶ Q')
    (w : (inverseImage AddCommGrpCat f).map a ≫ t = r ≫ b) (n : ℕ) :
    (H AddCommGrpCat.{u} Y n).map a ≫ Slice.pullCohomology s f hf t n =
      Slice.pullCohomology s f hf r n ≫ (H AddCommGrpCat.{u} X n).map b := by
  have := s.add f
  let i := comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)
  have h := (inv i).naturality ((singleFunctor _ 0).map b)
  simp only [NatIso.isIso_inv_app, Functor.comp_map] at h
  unfold Slice.pullCohomology H higher Low.pullOne
  simp only [Functor.comp_map, ← Functor.map_comp, Category.assoc]
  rw [← h, ← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp,
    ← Adjunction.homEquiv_naturality_left, ← Category.assoc, EtaLowEdge.oneNat,
    Category.assoc, ← Functor.map_comp, w, (singleFunctor _ 0).map_comp r b, ← Category.assoc,
    Adjunction.homEquiv_naturality_right]

lemma rootCard (p : Y ⟶ Spec (.of k)) (a : k ≃+* Γ(Y, ⊤))
    (hl : l.Prime) (hu : IsUnit (l : k)) : Nat.card (Roots l Y) = l := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have : NeZero (l : k) := ⟨hu.ne_zero⟩
  letI := a.symm.toRingHom.domain_nontrivial
  have : IsDomain Γ(Y, ⊤) := Function.Injective.isDomain a.symm.toRingHom a.symm.injective
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k l
  exact (hz.map_of_injective a.injective).card_rootsOfUnity

lemma sectionsIso (d : rootsDescent.{u}) (hl : l.Prime)
    (p : Y ⟶ Spec (.of k)) (q : X ⟶ Spec (.of K))
    (a : k ≃+* Γ(Y, ⊤)) (b : K ≃+* Γ(X, ⊤)) (hu : IsUnit (l : k)) :
    IsIso ((sections AddCommGrpCat.{u} Y).map (rootsDirect d c f l)) := by
  let g := pullback.fst (𝟙 Y) f
  have : IsIso (pullback.snd (𝟙 Y) f) := by infer_instance
  let b' := b.trans (asIso (pullback.snd (𝟙 Y) f).appTop).commRingCatIsoToRingEquiv
  have hb := rootCard (pullback.snd (𝟙 Y) f ≫ q) b' hl
    (by simpa using hu.map (algebraMap k K))
  have : Finite (Roots l (pullback (𝟙 Y) f)) :=
    (Nat.card_pos_iff.mp (hb.symm ▸ hl.pos : 0 < Nat.card (Roots l (pullback (𝟙 Y) f)))).2
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (resRoot l g)
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, (rootCard p a hl hu).trans hb.symm⟩
  have : Nontrivial Γ(pullback (𝟙 Y) f, ⊤) := b'.injective.nontrivial
  have hi : Function.Injective g.appTop.hom := by
    intro x y h
    obtain ⟨x,rfl⟩ := a.surjective x
    obtain ⟨y,rfl⟩ := a.surjective y
    exact congrArg a ((g.appTop.hom.comp a.toRingHom).injective h)
  intro x y e
  exact Additive.toMul.injective (Subtype.ext (Units.ext (hi
    (congrArg (fun z : Roots l _ => z.toMul.val.val) e))))

lemma dim (p : X ⟶ Spec (.of k)) [ConnectedSpace X] (h : IsSmoothProjectiveCurve p) :
    topologicalKrullDim X = 1 := by
  have := h.1.1.1
  have := h.1.1.2.1
  obtain ⟨C,hC,_⟩ := SchemeFoundations.SchemeComponentDimensions.dimensionMaxComponent p
    (inferInstance : Nonempty X)
  exact hC.trans ((SchemeFoundations.SchemeComponentDimensions.reducedComponentStructure X C).2.2.2.trans
    (h.1.1.2.2 _ C.property))

lemma fieldEpi : Epi (QC.specMap (k := k) K) := by
  apply Flat.epi_of_flat_of_surjective

open HomologicalComplex
lemma singleIso {C : Type*} [Category* C] [Abelian C]
    {A B : CochainComplex C ℤ} (g : A ⟶ B)
    (ha : IsZero (A.X 1)) (hb : IsZero (B.X 1))
    (ha' : IsZero (A.X (-1))) (hb' : IsZero (B.X (-1)))
    (hg : IsIso (g.f 0)) :
    IsIso (homologyMap g 0) := by
  have : IsIso (A.iCycles 0) := A.isIso_iCycles 0 1 (by simp) (ha.eq_of_tgt _ _)
  have : IsIso (B.iCycles 0) := B.isIso_iCycles 0 1 (by simp) (hb.eq_of_tgt _ _)
  have := A.isIso_homologyπ (-1) 0 (by simp) (ha'.eq_of_src _ _)
  have := B.isIso_homologyπ (-1) 0 (by simp) (hb'.eq_of_src _ _)
  have : IsIso (cyclesMap g 0) := IsIso.of_isIso_fac_right (cyclesMap_i g 0)
  exact IsIso.of_isIso_fac_left (homologyπ_naturality g 0)

lemma transfer (d : rootsDescent.{u}) (p : Y ⟶ Spec (.of k)) (hl : l.Prime)
    (hu : IsUnit (l : k)) (n : ℕ)
    (h : IsIso (Slice.pullCohomology s f hf (rootsPull d (c := c) s.adj f l) n)) :
    let M := (constantAb Y).obj (AddCommGrpCat.of (cyclicCoefficients Y l))
    IsIso (Slice.pullCohomology s f hf (M := M) (𝟙 _) n) := by
  have : NeZero (l : k) := ⟨hu.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k l
  let i := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  obtain ⟨e,-⟩ := EtaKummer.trivialization d k l hl.pos hu ζ hζ Y i
  let a := rootsPull d (c := c) s.adj f l
  have : IsIso a := EtaGm.pullIso d (c := c) s.adj f l hl.pos (by simpa using hu.map i)
  let b := (inverseImage AddCommGrpCat f).map e.hom ≫ a
  have eq := natural s f hf e.hom b (𝟙 _) a (Category.id_comp b).symm n
  exact IsIso.of_isIso_fac_right eq.symm

lemma injectOne (d : rootsDescent.{u}) (l : ℕ)
    (hi : Function.Injective ((H AddCommGrpCat.{u} Y 1).map (kummerIn d Y l)))
    (hp : Function.Injective (Slice.pullCohomology s f hf (rootsPull d (c := c) s.adj f 0) 1)) :
    Function.Injective (Slice.pullCohomology s f hf (rootsPull d (c := c) s.adj f l) 1) := by
  have eq := natural s f hf (kummerIn d Y l) (kummerIn d X l) _ _
    (EtaKummer.compatibility d (c := c) s.adj f l).1 1
  intro x y h
  apply hi
  apply hp
  rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, eq,
    AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, h]

open GeoVolumeTwo.Rigid
open SchemeFoundations.LineBundles (pullbackPicClass pullbackPicClass_comp pullbackLineBundle)
open GeoVolumeTwo.PicFunctor (forgetFrame forget_pull forget_injective)
open Specs.GeoVolumeTwo.PicOpen (Hyp)

lemma picInj {Z P : SchemeOverRing k} {e : Over.mk (𝟙 _) ⟶ Z}
    (R : Representation e P)
    (sur : Function.Surjective (forgetFrame (e := e) (T := Over.mk (𝟙 _)))) :
    Function.Injective (pullbackPicClass (pullback.fst Z.hom (QC.specMap (k := k) K))) := by
  let T : SchemeOverRing k := Over.mk (𝟙 _)
  let U : SchemeOverRing k := Over.mk (QC.specMap (k := k) K)
  let j : U ⟶ T := Over.homMk U.hom (Category.comp_id _)
  let g := pullback.fst Z.hom (𝟙 _)
  have hj : Epi j.left := fieldEpi (k := k) (K := K)
  have hg : IsIso g := by unfold g; infer_instance
  intro x y h
  obtain ⟨a,ha⟩ := sur (pullbackPicClass g x)
  obtain ⟨b,hb⟩ := sur (pullbackPicClass g y)
  have eq : pull j a = pull j b := by
    apply forget_injective
    rw [forget_pull,forget_pull,ha,hb,← pullbackPicClass_comp,← pullbackPicClass_comp]
    unfold testMap g
    erw [pullback.lift_fst]
    exact h
  obtain ⟨m,rfl⟩ := (R.classify T).surjective a
  obtain ⟨n,rfl⟩ := (R.classify T).surjective b
  rw [← R.natural,← R.natural] at eq
  have em := (R.classify U).injective eq
  have mn : m = n := by
    apply Over.OverMorphism.ext
    apply (cancel_epi j.left).mp
    exact congrArg (fun z : U ⟶ P => z.left) em
  subst n
  have hx := congrArg (pullbackPicClass (inv g)) (ha.symm.trans hb)
  rw [← pullbackPicClass_comp,← pullbackPicClass_comp,IsIso.inv_hom_id,
    SchemeFoundations.LineBundles.pullbackPicClass_id,
    SchemeFoundations.LineBundles.pullbackPicClass_id] at hx
  exact hx

lemma gmInject (d : rootsDescent.{u}) (pic : Specs.GeoVolumeTwo.EtaPic.comparison.{u})
    (inj : Function.Injective (pullbackPicClass f)) :
    Function.Injective (Slice.pullCohomology s f hf (rootsPull d (c := c) s.adj f 0) 1) := by
  obtain ⟨E,_,_,_,_,_,nat,_⟩ := pic d
  intro x y h
  obtain ⟨x,rfl⟩ := (E Y).surjective x
  obtain ⟨y,rfl⟩ := (E Y).surjective y
  induction x using Quotient.inductionOn with
  | _ L =>
    induction y using Quotient.inductionOn with
    | _ M =>
      change Slice.pullCohomology s f hf (rootsPull d (c := c) s.adj f 0) 1 (E Y (picClass L)) =
        Slice.pullCohomology s f hf (rootsPull d (c := c) s.adj f 0) 1 (E Y (picClass M)) at h
      rw [nat s f hf L (pullbackLineBundle f L).property,
        nat s f hf M (pullbackLineBundle f M).property] at h
      exact congrArg (E Y) (inj ((E X).injective h))

open Low
/-- Compute the map in degree zero on complexes concentrated at zero. -/
lemma zeroIso {M : AbSheaf Y} {N : AbSheaf X}
    (p : (inverseImage AddCommGrpCat f).obj M ⟶ N)
    (h : IsIso ((sections AddCommGrpCat.{u} Y).map ((s.adj f).homEquiv _ _ p))) :
    IsIso (Slice.pullCohomology s f hf p 0) := by
  have := s.add f
  let e := Slice.sectionsIso AddCommGrpCat.{u} c f
  let j := EtaPic.adjArrow (s.adj f) p
  let g := EtaPic.liftOnSections e j
  have hg : IsIso (g.hom.f 0) := by
    change IsIso ((sections AddCommGrpCat.{u} Y).map (j.hom.f 0) ≫ e.hom.app N)
    unfold j
    rw [EtaPic.adjArrow_zero]
    infer_instance
  have hm : IsIso (homologyMap g.hom 0) := by
    apply singleIso g.hom _ _ _ _ hg
    · exact (sections AddCommGrpCat.{u} Y).map_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M 1 (by decide))
    · exact (sections AddCommGrpCat.{u} X).map_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 N 1 (by decide))
    · exact (sections AddCommGrpCat.{u} Y).map_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M (-1) (by decide))
    · exact (sections AddCommGrpCat.{u} X).map_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 N (-1) (by decide))
  have hM : IsIso (EtaPic.homUnit (sections AddCommGrpCat.{u} Y) (stalkComplex M) 0) := by
    have := unit_zero (sections AddCommGrpCat.{u} Y) M
    unfold EtaPic.homUnit
    infer_instance
  have hN : IsIso (EtaPic.homUnit (sections AddCommGrpCat.{u} X) (stalkComplex N) 0) := by
    have := unit_zero (sections AddCommGrpCat.{u} X) N
    unfold EtaPic.homUnit
    infer_instance
  unfold Slice.pullCohomology pullOne
  rw [EtaPic.adjArrow_derived (s.adj f) (s.derivedAdj f) (s.law f)]
  exact IsIso.of_isIso_fac_left (EtaPic.liftOnSections_homology e j 0)

open SchemeFoundations.ProjectiveMorphismCalculus

lemma degreeOne (d : rootsDescent.{u}) (p : Y ⟶ Spec (.of k)) [IsProper p]
    (hp : Hyp (Over.mk p)) (hl : l.Prime) (hu : IsUnit (l : k))
    (hq : Hyp (Over.mk (pullback.snd p (QC.specMap (k := k) K))))
    (gen : genus p = genus (pullback.snd p (QC.specMap (k := k) K)))
    (s : Derived.System AddCommGrpCat.{u} c)
    (hc : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c
      (pullback.fst p (QC.specMap (k := k) K))))) :
    IsIso (Slice.pullCohomology s (pullback.fst p (QC.specMap (k := k) K)) hc
      (rootsPull d (c := c) s.adj (pullback.fst p (QC.specMap (k := k) K)) l) 1) := by
  let f := pullback.fst p (QC.specMap (k := k) K)
  obtain ⟨e⟩ := ETA04.hasPoint hp
  obtain ⟨P,_,R,_⟩ := PicJac.jacobian hp e
  have hi := picInj (K := K) R (ETA04.forgetSurj e (fun b => PicOpen.fieldTrivial b))
  have hinj := gmInject s f hc d EtaPic.comparison hi
  obtain ⟨⟨a,b,w⟩,card⟩ := ETA04.curve d _ hp l hl.pos hu
  have hker : Function.Injective ((H AddCommGrpCat.{u} Y 1).map (kummerIn d Y l)) := by
    intro x y h
    apply b.injective
    apply Subtype.ext
    apply a.injective
    rw [w,w]
    exact h
  have hu' : IsUnit (l : K) := by simpa using hu.map (algebraMap k K)
  have card' := (ETA04.curve d _ hq l hl.pos hu').2
  have fin : Finite ((H AddCommGrpCat.{u} (pullback p (QC.specMap (k := k) K)) 1).obj
      (rootsSheaf d (pullback p (QC.specMap (k := k) K)) l)) := (Nat.card_pos_iff.mp (card'.symm ▸ pow_pos hl.pos _ :
    0 < Nat.card (H1 (rootsSheaf d (pullback p (QC.specMap (k := k) K)) l)))).2
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨injectOne s f hc d l hker hinj,card.trans (Eq.trans ?_ card'.symm)⟩
  exact congrArg (fun n => l ^ (2 * n)) gen

theorem result : Specs.GeoVolumeTwo.EtaPrimeInvertible.result.{u} := by
  intro k _ _ Y p _ hp K _ _ _ l hl hu n f M c s hf
  have : IsProper p := isProper_of_classicallyProjective p hp.2
  have := hp.1.2
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  let g := QC.specMap (k := k) K
  let q := pullback.snd p g
  have hd := dim p hp
  have hy := (EtaTrace.geometry p hd).2
  have hc : IsIntegralCurve (k := K) q := PicJac.integralCurve (K := K) hy
  have hi := hc.1
  have hx := (EtaTrace.geometry (k := K) q hc.2.2.2).2
  let d := EtaGm.descent.{u}
  apply transfer s f hf d p hl hu n
  obtain ⟨_,_,_,_,_,_,tr⟩ := EtaTrace.result d
  obtain ⟨van,t,_,ext⟩ := (tr p hd).2.2 l hl hu
  match n with
  | 0 =>
    have : GeometricallyIntegral p := hy.2.2.2
    have : GeometricallyIntegral q := hx.2.2.2
    have : IsIso p.appTop := ProperConstants.constants p
    have : IsIso q.appTop := ProperConstants.constants q
    let a := ((Scheme.ΓSpecIso (.of k)).symm ≪≫ asIso p.appTop).commRingCatIsoToRingEquiv
    let b := ((Scheme.ΓSpecIso (.of K)).symm ≪≫ asIso q.appTop).commRingCatIsoToRingEquiv
    apply zeroIso s f hf
    unfold rootsPull
    rw [Equiv.apply_symm_apply]
    exact sectionsIso (c := c) f d hl p q a b hu
  | 1 =>
    obtain ⟨_,_,_,_,_,he,_⟩ := CurveRR.fibre (K := K) p
      (SchemeFoundations.LineBundles.trivialLineBundle Y) hi
      (inferInstanceAs (Smooth q)) hx.2.2.1 hc.2.2.2
    exact degreeOne (K := K) d p hy hl hu hx he s hf
  | 2 =>
    obtain ⟨u,_,w⟩ := ext K
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro x y e
      apply t.injective
      rw [← w s hf x,← w s hf y,e]
    · intro y
      obtain ⟨x,h⟩ := t.surjective (u y)
      exact ⟨x,u.injective ((w s hf x).trans h)⟩
  | n + 3 =>
    have hu' : IsUnit (l : K) := by simpa using hu.map (algebraMap k K)
    have z := (van (n+3) (by omega)).1
    have z' := (((tr (k := K) q hc.2.2.2).2.2 l hl hu').1 (n+3) (by omega)).1
    exact isIso_of_source_target_iso_zero _ z.isoZero z'.isoZero
end GeoVolumeTwo.EtaPrimeInvertible
