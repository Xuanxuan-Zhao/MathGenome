import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaNoetherianCyclic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaNormalCover
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSectionComponents
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Limits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA13
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaArithmeticNormal
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace GeoVolumeTwo.ETAA13
open IsLocalRing
universe u
variable {R B : Type u} [CommRing R] [CommRing B]

/-- Enough to include a finite set in any subring that reflects units. -/
def BoundedImage (f : R →+* B) : Prop :=
  ∃ s : Set B, s.Finite ∧ ∀ T : Subring B, IsLocalHom T.subtype → s ⊆ T → f.range ≤ T

lemma finiteExtension {C : Type u} [CommRing C] [Algebra R C] [Module.Finite R C]
    (g : C →+* B) (h : BoundedImage (g.comp (algebraMap R C))) : BoundedImage g := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨v, hv⟩ := Module.Finite.fg_top (R := R) (M := C)
  refine ⟨s ∪ g '' (v : Set C), hs.union (v.finite_toSet.image g), ?_⟩
  intro T ht hT y hy
  obtain ⟨x, rfl⟩ := hy
  have hx : x ∈ Submodule.span R (v : Set C) := by rw [hv]; trivial
  change g x ∈ T
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT (.inr ⟨x, hx, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact T.mul_mem (h T ht (Set.union_subset_iff.mp hT).1 ⟨a, rfl⟩) hx

variable [IsDomain R] [IsDomain B] [IsLocalRing B]

omit [IsDomain B] in
lemma localize (f : R →+* B) (hf : Function.Injective f) (hb : BoundedImage f) :
    let P := (maximalIdeal B).comap f
    ∃ g : Localization.AtPrime P →+* B, Function.Injective g ∧ IsLocalHom g ∧
      BoundedImage g ∧ g.comp (algebraMap R _) = f := by
  intro P
  let D := Localization.AtPrime P
  have hu : ∀ a : P.primeCompl, IsUnit (f a) :=
    fun a => notMem_maximalIdeal.mp a.property
  let g : D →+* B := IsLocalization.lift hu
  have eq (a : R) : g (algebraMap R D a) = f a := IsLocalization.lift_eq hu a
  refine ⟨g, (IsLocalization.lift_injective_iff hu).2 (fun x y => ?_), ⟨?_⟩, ?_, RingHom.ext eq⟩
  · rw [(IsLocalization.injective D P.primeCompl_le_nonZeroDivisors).eq_iff, hf.eq_iff]
  · intro x hx
    obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj P.primeCompl x
    have ha : IsUnit (f a) := by
      rw [← eq, ← hab, map_mul, eq]
      exact hx.mul (hu b)
    exact (IsUnit.mul_iff.mp (hab.symm ▸
      (show IsUnit (algebraMap R D a) from
        (IsLocalization.AtPrime.isUnit_to_map_iff D P a).2 (notMem_maximalIdeal.mpr ha)) :
          IsUnit (x * algebraMap R D b))).1
  · obtain ⟨s,hs,h⟩ := hb
    refine ⟨s,hs,?_⟩
    intro T ht hT y hy
    obtain ⟨x,rfl⟩ := hy
    obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj P.primeCompl x
    have hin (z : R) : f z ∈ T := h T ht hT ⟨z,rfl⟩
    let t : T := ⟨f b, hin b⟩
    obtain ⟨w,hw⟩ := (ht.map_nonunit t (hu b)).exists_right_inv
    have he : f b * (w : B) = 1 := congrArg Subtype.val hw
    change g x ∈ T
    have hg : g x * f b = f a := by rw [← eq, ← map_mul, hab, eq]
    rw [← mul_one (g x), ← he, ← mul_assoc, hg]
    exact T.mul_mem (hin a) w.property

lemma normalize [IsIntegrallyClosed B] (f : R →+* B) (hf : Function.Injective f) :
    ∃ g : integralClosure R (FractionRing R) →+* B, Function.Injective g ∧
      g.comp (algebraMap R _) = f := by
  let e := algebraMap B (FractionRing B)
  have he := IsFractionRing.injective B (FractionRing B)
  let j : FractionRing R →+* FractionRing B :=
    IsFractionRing.lift (g := e.comp f) (he.comp hf)
  have hj : e.comp f = j.comp (algebraMap R (FractionRing R)) :=
    RingHom.ext fun x => (IsFractionRing.lift_algebraMap (K := FractionRing R) (g := e.comp f) (he.comp hf) x).symm
  let C := integralClosure R (FractionRing R)
  have h (x : C) : ∃ y, e y = j x :=
    (isIntegrallyClosed_iff (FractionRing B)).mp inferInstance
      (IsIntegral.map_of_comp_eq f j hj x.property)
  choose v hv using h
  let g : C →+* B :=
    { toFun := v
      map_one' := he (by rw [hv]; simp)
      map_zero' := he (by rw [hv]; simp)
      map_mul' := fun x y => he (by rw [hv, map_mul, hv, hv]; simp)
      map_add' := fun x y => he (by rw [hv, map_add, hv, hv]; simp) }
  refine ⟨g, fun x y hxy => Subtype.ext (j.injective ?_), RingHom.ext fun x => he ?_⟩
  · rw [← hv, ← hv, show v x = v y from hxy]
  · change e (v _) = e (f x)
    rw [hv]
    exact (DFunLike.congr_fun hj x).symm

structure Stage (S : Subring B) : Prop where
  noeth : IsNoetherianRing S
  normal : IsIntegrallyClosed S
  localRing : IsLocalRing S
  reflects : IsLocalHom S.subtype
  bound : BoundedImage S.subtype

omit [IsDomain R] [IsDomain B] in
lemma stageRange [IsNoetherianRing R] [IsIntegrallyClosed R] [IsLocalRing R]
    (f : R →+* B) (hf : Function.Injective f) (hl : IsLocalHom f) (hb : BoundedImage f) :
    Stage f.range := by
  let e : R ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have : IsLocalHom e.toRingHom := ⟨fun x hx => by simpa using (show IsUnit (e x) from hx).map e.symm⟩
  refine ⟨isNoetherianRing_of_surjective R _ _ f.rangeRestrict_surjective,
    IsIntegrallyClosed.of_equiv e, IsLocalRing.of_surjective e.toRingHom e.surjective, ⟨?_⟩, ?_⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := e.surjective x
    exact (hl.map_nonunit a hx).map e
  · obtain ⟨s,hs,h⟩ := hb
    refine ⟨s,hs,fun T ht hT x hx => h T ht hT ?_⟩
    obtain ⟨y,rfl⟩ := hx
    exact y.property

variable [IsIntegrallyClosed B]

lemma existsStage (s : Set B) (hs : s.Finite) : ∃ S : Subring B, Stage S ∧ s ⊆ S := by
  let A := Subring.closure s
  have : Algebra.FiniteType ℤ A := by
    have hfg : (Algebra.adjoin ℤ s).FG := Subalgebra.fg_def.mpr ⟨s,hs,rfl⟩
    rw [Algebra.adjoin_int] at hfg
    exact (Subalgebra.fg_iff_finiteType _).mp hfg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  have ha : BoundedImage A.subtype := by
    refine ⟨s,hs,fun T _ hT x hx => Subring.closure_le.mpr hT ?_⟩
    obtain ⟨y,rfl⟩ := hx
    exact y.property
  let P := (maximalIdeal B).comap A.subtype
  let D := Localization.AtPrime P
  obtain ⟨f,hf,_,hb,ef⟩ := localize A.subtype Subtype.val_injective ha
  let C := integralClosure D (FractionRing D)
  have : Module.Finite D C := EtaArithmeticNormal.finiteNormalization A P
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing D C
  have : IsIntegrallyClosed C :=
    IsIntegrallyClosed.of_isIntegrallyClosedIn C (FractionRing D)
  obtain ⟨g,hg,eg⟩ := normalize f hf
  have bg : BoundedImage g := finiteExtension (R := D) g (by rw [eg]; exact hb)
  let Q := (maximalIdeal B).comap g
  let E := Localization.AtPrime Q
  have : IsIntegrallyClosed E :=
    isIntegrallyClosed_of_isLocalization E _ Q.primeCompl_le_nonZeroDivisors
  obtain ⟨j,hj,hl,bj,ej⟩ := localize g hg bg
  refine ⟨j.range, stageRange j hj hl bj, ?_⟩
  intro x hx
  let a : A := ⟨x,Subring.subset_closure hx⟩
  let d := algebraMap A D a
  let c := algebraMap D C d
  exact ⟨algebraMap C E c, (DFunLike.congr_fun ej c).trans
    ((DFunLike.congr_fun eg d).trans (DFunLike.congr_fun ef a))⟩

open CategoryTheory CategoryTheory.Limits

/-- The fixed finite set can include a primitive root and the inverse modulus. -/
def Index (s : Finset B) := { S : Subring B // Stage S ∧ (s : Set B) ⊆ S }

namespace Index
variable {s : Finset B}

instance : PartialOrder (Index s) := inferInstanceAs (PartialOrder (Subtype _))

instance : Nonempty (Index s) := by
  obtain ⟨S,hS⟩ := existsStage _ s.finite_toSet
  exact ⟨⟨S,hS⟩⟩

lemma contains (v : Set B) (hv : v.Finite) : ∃ i : Index s, v ⊆ i.val := by
  obtain ⟨S,hS,h⟩ := existsStage _ (s.finite_toSet.union hv)
  exact ⟨⟨S,hS,(Set.union_subset_iff.mp h).1⟩,(Set.union_subset_iff.mp h).2⟩

instance : IsDirectedOrder (Index s) where
  directed i j := by
    obtain ⟨a,ha,h⟩ := i.property.1.bound
    obtain ⟨b,hb,k⟩ := j.property.1.bound
    obtain ⟨l,hl⟩ := contains (s := s) _ (ha.union hb)
    obtain ⟨h₁,h₂⟩ := Set.union_subset_iff.mp hl
    exact ⟨l,fun x hx => h l.val l.property.1.reflects h₁ ⟨⟨x,hx⟩,rfl⟩,
      fun x hx => k l.val l.property.1.reflects h₂ ⟨⟨x,hx⟩,rfl⟩⟩

end Index

section Union
variable {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable (F : I →o Subring B)

def system : I ⥤ CommRingCat.{u} where
  obj i := .of (F i)
  map a := CommRingCat.ofHom (Subring.inclusion (F.monotone (leOfHom a)))
  map_id _ := rfl
  map_comp _ _ := rfl

def unionCocone : Cocone (system F) where
  pt := .of B
  ι := { app := fun i => CommRingCat.ofHom (F i).subtype
         naturality := fun _ _ _ => rfl }

def unionColimit (h : ∀ x : B, ∃ i, x ∈ F i) : IsColimit (unionCocone F) := by
  have := reflectsColimit_of_reflectsIsomorphisms (system F) (forget CommRingCat)
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨i,hi⟩ := h x
    exact ⟨i,⟨x,hi⟩,rfl⟩
  · intro i x y e
    exact ⟨i,𝟙 i, congrArg _ (show x = y from Subtype.ext e)⟩
end Union

def rings (s : Finset B) : Index s →o Subring B where
  toFun i := i.val
  monotone' _ _ h := h

def ringColimit (s : Finset B) : IsColimit (unionCocone (rings s)) :=
  unionColimit _ fun x => by
    obtain ⟨i,hi⟩ := Index.contains (s := s) _ (Set.finite_singleton x)
    exact ⟨i,hi rfl⟩

variable {K : Type u} [Field K] [Algebra B K] [IsFractionRing B K]

def fieldAt (K : Type u) [Field K] [Algebra B K] (S : Subring B) : Subfield K :=
  Subfield.closure (algebraMap B K '' (S : Set B))

def fields (K : Type u) [Field K] [Algebra B K] (s : Finset B) :
    Index s →o Subring K where
  toFun i := (fieldAt K i.val).toSubring
  monotone' := fun _ _ h => Subfield.closure_mono (Set.image_mono h)

omit [IsIntegrallyClosed B] in
lemma fieldAt_eq (S : Subring B) :
    fieldAt K S = (IsFractionRing.lift (K := FractionRing S)
      (g := (algebraMap B K).comp S.subtype)
      ((IsFractionRing.injective B K).comp Subtype.val_injective)).fieldRange := by
  rw [IsFractionRing.lift_fieldRange]
  unfold fieldAt
  congr 1
  ext x
  exact ⟨fun ⟨y,hy,e⟩ => ⟨⟨y,hy⟩,e⟩, fun ⟨y,e⟩ => ⟨y,y.property,e⟩⟩

def fieldColimit (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K]
    (s : Finset B) : IsColimit (unionCocone (fields K s)) :=
  unionColimit _ fun x => by
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective B x
    obtain ⟨i,hi⟩ := Index.contains (s := s) _ (Set.toFinite ({a,b} : Set B))
    refine ⟨i,(fieldAt K i.val).div_mem ?_ ?_⟩
    · exact Subfield.subset_closure ⟨a,hi (by simp),rfl⟩
    · exact Subfield.subset_closure ⟨b,hi (by simp),rfl⟩

omit [IsLocalRing B] [IsDomain B] in
lemma primitive (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K]
    [IsAlgClosed K] (n : ℕ) (h : IsUnit (n : B)) : ∃ ζ : B, IsPrimitiveRoot ζ n := by
  have : NeZero (n : K) := ⟨by simpa using (h.map (algebraMap B K)).ne_zero⟩
  have hn : NeZero n := .of_neZero_natCast K
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := B) (x := x) (Nat.pos_of_ne_zero hn.out) (by rw [hx.pow_eq_one]; exact isIntegral_one)
  exact ⟨y, IsPrimitiveRoot.of_map_of_injective (f := algebraMap B K)
    (hy.symm ▸ hx) (IsFractionRing.injective B K)⟩

omit [IsLocalRing B] [IsDomain B] [IsIntegrallyClosed B] in
lemma signedUnit (m : ℤ) (hm : IsUnit (m : B)) : IsUnit (m.natAbs : B) := by
  rcases Int.natAbs_eq m with h|h
  · rw [h] at hm
    simpa using hm
  · rw [h] at hm
    simpa using hm

def genericMap (K : Type u) [Field K] [Algebra B K] (S : Subring B) :
    S →+* fieldAt K S :=
  ((algebraMap B K).comp S.subtype).codRestrict (fieldAt K S)
    fun x => Subfield.subset_closure ⟨x,x.property,rfl⟩

def genericMaps (K : Type u) [Field K] [Algebra B K] (s : Finset B) :
    system (rings s) ⟶ system (fields K s) where
  app i := CommRingCat.ofHom (genericMap K i.val)
  naturality _ _ _ := rfl

omit [IsDomain B] [IsLocalRing B] [IsIntegrallyClosed B] in
lemma genericMaps_comm (K : Type u) [Field K] [Algebra B K] (s : Finset B) (i : Index s) :
    (genericMaps K s).app i ≫ (unionCocone (fields K s)).ι.app i =
      (unionCocone (rings s)).ι.app i ≫ CommRingCat.ofHom (algebraMap B K) := rfl

omit [IsIntegrallyClosed B] in
lemma fractionEquiv (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K]
    (S : Subring B) : ∃ e : FractionRing S ≃+* fieldAt K S,
      ∀ x, e (algebraMap S _ x) = genericMap K S x := by
  let j : FractionRing S →+* K := IsFractionRing.lift
    (g := (algebraMap B K).comp S.subtype)
    ((IsFractionRing.injective B K).comp Subtype.val_injective)
  have eq : fieldAt K S = j.fieldRange := fieldAt_eq S
  let g := j.codRestrict (fieldAt K S) fun x => by rw [eq]; exact ⟨x,rfl⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => j.injective (congrArg Subtype.val h), fun x => ?_⟩
    have hx : x.val ∈ j.fieldRange := eq ▸ x.property
    obtain ⟨z,hz⟩ := hx
    exact ⟨z,Subtype.ext hz⟩
  refine ⟨RingEquiv.ofBijective g hg, fun x => Subtype.ext ?_⟩
  change j (algebraMap S _ x) = _
  rw [show j (algebraMap S _ x) = algebraMap B K x.val from
    IsFractionRing.lift_algebraMap (K := FractionRing S) (g := (algebraMap B K).comp S.subtype)
      ((IsFractionRing.injective B K).comp Subtype.val_injective) x]
  rfl

open AlgebraicGeometry

def baseLimit (s : Finset B) :
    IsLimit (Scheme.Spec.mapCone (unionCocone (rings s)).op) :=
  isLimitOfPreserves Scheme.Spec (ringColimit s).op

def genericLimit (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K] (s : Finset B) :
    IsLimit (Scheme.Spec.mapCone (unionCocone (fields K s)).op) :=
  isLimitOfPreserves Scheme.Spec (fieldColimit K s).op

omit [IsDomain B] [IsLocalRing B] in
lemma coefficients (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K]
    [IsAlgClosed K] (n : ℕ) (h : IsUnit (n : B)) :
    ∃ s : Finset B, ∀ i : Index s, IsUnit (n : i.val) ∧ ∃ ζ : i.val, IsPrimitiveRoot ζ n := by
  obtain ⟨ζ,hζ⟩ := primitive K n h
  refine ⟨{ζ},fun i => ⟨?_,?_⟩⟩
  · exact i.property.1.reflects.map_nonunit _ (by simpa using h)
  · let z : i.val := ⟨ζ,i.property.2 (by simp)⟩
    exact ⟨z,IsPrimitiveRoot.of_map_of_injective (f := i.val.subtype)
      (show IsPrimitiveRoot (i.val.subtype z) n from hζ) Subtype.val_injective⟩

theorem approximationAtPrime [IsIntegrallyClosed R] [IsAlgClosed (FractionRing R)]
    (P : Ideal R) [P.IsPrime] (m : ℤ) (hm : IsUnit (m : R)) :
    let D := Localization.AtPrime P
    ∃ s : Finset D,
      Nonempty (IsLimit (Scheme.Spec.mapCone (unionCocone (rings s)).op)) ∧
      Nonempty (IsLimit (Scheme.Spec.mapCone (unionCocone (fields (FractionRing R) s)).op)) ∧
      ∀ i : Index s, Stage i.val ∧ IsUnit (m.natAbs : i.val) ∧
        ∃ ζ : i.val, IsPrimitiveRoot ζ m.natAbs := by
  intro D
  have : IsIntegrallyClosed D :=
    isIntegrallyClosed_of_isLocalization D _ P.primeCompl_le_nonZeroDivisors
  have h : IsUnit (m.natAbs : D) := by
    simpa using (signedUnit m hm).map (algebraMap R D)
  obtain ⟨s,hs⟩ := coefficients (FractionRing R) m.natAbs h
  exact ⟨s,⟨baseLimit s⟩,⟨genericLimit _ s⟩,fun i => ⟨i.property.1,hs i⟩⟩

end GeoVolumeTwo.ETAA13
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GeoVolumeTwo.Approximation GeoVolumeTwo.Limits
namespace GeoVolumeTwo.ETAA13
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ i, IsAffine (D.obj i)] (c : Cone D) (hc : IsLimit c)
include hc in
lemma smoothModel {X : Scheme.{u}} [IsAffine X] (f : X ⟶ c.pt) [Smooth f] :
    ∃ (i : I) (Y : Scheme.{u}) (_ : IsAffine Y) (g : Y ⟶ D.obj i) (_ : Smooth g)
      (a : X ⟶ Y), IsPullback a f g (c.π.app i) := by
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  have : IsAffine (Over.mk f).left := inferInstanceAs (IsAffine X)
  have : LocallyOfFinitePresentation (Over.mk f).hom := inferInstanceAs (LocallyOfFinitePresentation f)
  obtain ⟨i,Y,hY,hfp,⟨e⟩⟩ := affineObjects D c hc (Over.mk f)
  have (j : Over i) : IsAffine ((Over.forget i ⋙ D).obj j) := inferInstanceAs (IsAffine (D.obj j.left))
  have {j k : Over i} (a : j ⟶ k) : IsAffineHom ((Over.forget i ⋙ D).map a) := inferInstanceAs (IsAffineHom (D.map a.left))
  let t : Over.forget i ⋙ D ⟶ (Functor.const _).obj (D.obj i) :=
    { app := fun j => D.map j.hom
      naturality := fun j k a => by simp [← D.map_comp] }
  have hs := propertyIso @Smooth e (show Smooth f from inferInstance)
  obtain ⟨j,hj⟩ := propertyOverDiagram @Smooth (Over.forget i ⋙ D)
    (c.whisker (Over.forget i)) ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc)
      Y hfp t (c.π.app i) (fun k => c.w k.hom) (spreadOfSource _ smoothAffineSpread) hs
  let Z := (baseChange (D.map j.hom)).obj Y
  have hz : IsAffine Z.left := by
    change IsAffine (pullback Y.hom (D.map j.hom))
    infer_instance
  let b := refineModel D c j.hom Y ≪≫ e
  let d : X ≅ pullback Z.hom (c.π.app j.left) := (Over.forget _).mapIso b.symm
  have hd : d.hom ≫ pullback.snd Z.hom (c.π.app j.left) = f := Over.w b.inv
  refine ⟨j.left,Z.left,hz,Z.hom,hj,d.hom ≫ pullback.fst _ _,.of_iso_pullback ⟨?_⟩ d rfl hd⟩
  rw [Category.assoc,pullback.condition,← Category.assoc,hd]

include hc in
lemma pointedModel {X : Scheme.{u}} [IsAffine X] (f : X ⟶ c.pt) [Smooth f]
    (σ : c.pt ⟶ X) (hσ : σ ≫ f = 𝟙 _) :
    ∃ (i : I) (Y : Scheme.{u}) (_ : IsAffine Y) (g : Y ⟶ D.obj i) (_ : Smooth g)
      (a : X ⟶ Y) (τ : D.obj i ⟶ Y), IsPullback a f g (c.π.app i) ∧
        τ ≫ g = 𝟙 _ ∧ σ ≫ a = c.π.app i ≫ τ := by
  obtain ⟨i,Y,hY,g,hg,a,ha⟩ := smoothModel D c hc f
  have (j : Over i) : IsAffine ((Over.forget i ⋙ D).obj j) := inferInstanceAs (IsAffine (D.obj j.left))
  have {j k : Over i} (a : j ⟶ k) : IsAffineHom ((Over.forget i ⋙ D).map a) := inferInstanceAs (IsAffineHom (D.map a.left))
  let t : Over.forget i ⋙ D ⟶ (Functor.const _).obj (D.obj i) :=
    { app := fun j => D.map j.hom
      naturality := fun j k b => by simp [← D.map_comp] }
  obtain ⟨j,b,hb,w⟩ := maps (Over.forget i ⋙ D) (c.whisker (Over.forget i))
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc) t g (σ ≫ a) (by
      ext j
      change c.π.app j.left ≫ D.map j.hom = (σ ≫ a) ≫ g
      rw [c.w,Category.assoc,ha.w,← Category.assoc,hσ,Category.id_comp])
  change c.π.app j.left ≫ b = σ ≫ a at hb
  change b ≫ g = D.map j.hom at w
  let l := pullback.lift a (f ≫ c.π.app j.left) (by rw [Category.assoc,c.w,ha.w] :
    a ≫ g = (f ≫ c.π.app j.left) ≫ D.map j.hom)
  let r := pullback.lift b (𝟙 _) (by rw [w, Category.id_comp] :
    b ≫ g = 𝟙 _ ≫ D.map j.hom)
  refine ⟨j.left,pullback g (D.map j.hom),inferInstance,pullback.snd _ _,inferInstance,
    l,r,?_,pullback.lift_snd _ _ _,?_⟩
  · apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (.of_hasPullback _ _)
    simp only [pullback.lift_fst,c.w]
    exact ha
  · apply pullback.hom_ext
    · simp [l,r,hb]
    · simp [l,r]
      rw [← Category.assoc,hσ,Category.id_comp]
end GeoVolumeTwo.ETAA13
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace GeoVolumeTwo.ETAA13
set_option backward.isDefEq.respectTransparency false

lemma standardDimension {R S : Type u} [CommRing R] [CommRing S] [Nontrivial S]
    (f : R →+* S) {m n : ℕ}
    (hm : f.IsStandardSmoothOfRelativeDimension m)
    (hn : f.IsStandardSmoothOfRelativeDimension n) : m = n := by
  let := f.toAlgebra
  have := hm.toAlgebra
  have := hn.toAlgebra
  exact Nat.cast_injective (R := Cardinal)
    ((Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      (R := R) (S := S) m).symm.trans
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n))

lemma standardExists {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (h : f.IsStandardSmooth) : ∃ n, f.IsStandardSmoothOfRelativeDimension n := by
  let := f.toAlgebra
  obtain ⟨ι,σ,hs,hi,⟨P⟩⟩ := h.toAlgebra.out
  exact ⟨P.dimension,P.isStandardSmoothOfRelativeDimension rfl⟩

variable {X Y S T : Scheme.{u}}

lemma relativeUnique (f : X ⟶ S) {m n : ℕ} [hm : SmoothOfRelativeDimension m f]
    [hn : SmoothOfRelativeDimension n f] (x : X) : m = n := by
  obtain ⟨U,hU,V,hV,hx,e,h⟩ := hm.exists_isStandardSmoothOfRelativeDimension x
  have h' := HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) f hn ⟨U,hU⟩ ⟨V,hV⟩ e
  obtain ⟨s,hs,hfs⟩ := (RingHom.locally_iff_isLocalization
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso _).mp h'
  have he := iSup_basicOpen_of_span_eq_top V _ hs
  have hx' : x ∈ (⨆ i ∈ s, X.basicOpen i) := by simpa using (he.symm ▸ hx :
    x ∈ (⨆ i ∈ (s : Set Γ(X,V)), X.basicOpen i))
  obtain ⟨r,hr,hxr⟩ : ∃ r ∈ s, x ∈ X.basicOpen r := by simpa using hx'
  have : Nonempty (X.basicOpen r) := ⟨⟨x,hxr⟩⟩
  have : IsLocalization.Away r Γ(X,X.basicOpen r) := hV.isLocalization_basicOpen r
  refine standardDimension _ ?_ (hfs r hr Γ(X,X.basicOpen r))
  simpa using (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
    (Rᵣ := Γ(X,X.basicOpen r)) r).comp h

lemma chartDimension (g : Y ⟶ T) (n : ℕ) {U : T.Opens} (hu : IsAffineOpen U)
    {V : Y.Opens} (hv : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ U)
    (h : (g.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (V.ι ≫ g) := by
  have : IsAffine V.toScheme := hv
  have : IsAffine U.toScheme := hu
  have hg : SmoothOfRelativeDimension n (g.resLE U V e) := by
    apply (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)).mpr
    have hi := RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)
    exact RingHom.locally_of hi _ ((hi.arrow_mk_iso_iff (arrowResLEAppIso g U V e)).mpr h)
  rw [← g.resLE_comp_ι e]
  exact inferInstanceAs (SmoothOfRelativeDimension (n + 0) _)

lemma descendDimension {f : X ⟶ S} {g : Y ⟶ T} {a : X ⟶ Y} {b : S ⟶ T}
    [Smooth g] (h : IsPullback a f g b) (hd : DenseRange a) (m : ℕ)
    [SmoothOfRelativeDimension m f] : SmoothOfRelativeDimension m g := by
  constructor
  intro y
  obtain ⟨U,hu,V,hv,hy,e,hg⟩ := Smooth.exists_isStandardSmooth g y
  obtain ⟨n,hn⟩ := standardExists _ hg
  have hc := chartDimension g n hu hv e hn
  have hp := (isPullback_morphismRestrict a V).paste_vert h
  have : SmoothOfRelativeDimension n ((a ⁻¹ᵁ V).ι ≫ f) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) hp hc
  have : SmoothOfRelativeDimension m ((a ⁻¹ᵁ V).ι ≫ f) := by
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + m) ((a ⁻¹ᵁ V).ι ≫ f))
  obtain ⟨x,hx⟩ := hd.exists_mem_open V.isOpen ⟨y,hy⟩
  have he := relativeUnique ((a ⁻¹ᵁ V).ι ≫ f) (m := m) (n := n) ⟨x,hx⟩
  exact ⟨U,hu,V,hv,hy,e,he.symm ▸ hn⟩

lemma denseBaseChange {A B : Type u} [CommRing A] [CommRing B] [IsDomain A]
    (i : A →+* B) (hi : Function.Injective i)
    {f : X ⟶ Spec (.of B)} {g : Y ⟶ Spec (.of A)} {a : X ⟶ Y} [Flat g]
    (h : IsPullback a f g (Spec.map (CommRingCat.ofHom i))) : DenseRange a := by
  have : IsDominant (Spec.map (CommRingCat.ofHom i)) := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap i)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot i).mp hi]
    exact bot_le
  have := IsSchemeTheoreticallyDominant.of_isDominant (Spec.map (CommRingCat.ofHom i))
  have := IsSchemeTheoreticallyDominant.of_isPullback h.flip
  have : QuasiCompact a := MorphismProperty.of_isPullback (P := @QuasiCompact) h.flip inferInstance
  exact a.denseRange

lemma restrictPullback {f : X ⟶ S} {g : Y ⟶ T} {a : X ⟶ Y} {b : S ⟶ T}
    (h : IsPullback a f g b) (U : Y.Opens) (ha : Set.range a ⊆ U) :
    ∃ a' : X ⟶ U.toScheme, a' ≫ U.ι = a ∧ IsPullback a' f (U.ι ≫ g) b := by
  rw [← U.range_ι] at ha
  let a' := IsOpenImmersion.lift U.ι a ha
  have w : a' ≫ U.ι = a := IsOpenImmersion.lift_fac _ _ _
  have hp : IsPullback a' (𝟙 X) U.ι a := by
    apply IsOpenImmersion.isPullback
    · rw [w,Category.id_comp]
    · rw [Scheme.Opens.opensRange_ι, Scheme.Hom.opensRange_of_isIso]
      rw [U.range_ι] at ha
      exact top_unique fun x _ => ha ⟨x,rfl⟩
  exact ⟨a',w, by simpa using hp.paste_vert h⟩

lemma restrictPointed {f : X ⟶ S} {g : Y ⟶ T} {a : X ⟶ Y} {b : S ⟶ T}
    (h : IsPullback a f g b) (σ : S ⟶ X) (τ : T ⟶ Y) (ht : τ ≫ g = 𝟙 _)
    (he : σ ≫ a = b ≫ τ) (U : Y.Opens) (ha : Set.range a ⊆ U) (hr : Set.range τ ⊆ U) :
    ∃ (a' : X ⟶ U.toScheme) (τ' : T ⟶ U.toScheme),
      a' ≫ U.ι = a ∧ τ' ≫ U.ι = τ ∧ IsPullback a' f (U.ι ≫ g) b ∧
      τ' ≫ U.ι ≫ g = 𝟙 _ ∧ σ ≫ a' = b ≫ τ' := by
  obtain ⟨a',wa,ha'⟩ := restrictPullback h U ha
  rw [← U.range_ι] at hr
  let τ' := IsOpenImmersion.lift U.ι τ hr
  have wt : τ' ≫ U.ι = τ := IsOpenImmersion.lift_fac _ _ _
  exact ⟨a',τ',wa,wt,ha',by rw [← Category.assoc,wt,ht],
    by rw [← cancel_mono U.ι,Category.assoc,Category.assoc,wa,wt,he]⟩


lemma componentModel
    {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsNoetherianRing A]
    [IsAffine X] [IsAffine Y]
    (i : A →+* B) (hi : Function.Injective i)
    (f : X ⟶ Spec (.of B)) [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (g : Y ⟶ Spec (.of A)) [Smooth g] (a : X ⟶ Y)
    (h : IsPullback a f g (Spec.map (CommRingCat.ofHom i)))
    (σ : Spec (.of B) ⟶ X) (τ : Spec (.of A) ⟶ Y)
    (hσ : σ ≫ f = 𝟙 _) (hτ : τ ≫ g = 𝟙 _)
    (he : σ ≫ a = Spec.map (CommRingCat.ofHom i) ≫ τ) :
    ∃ (U : Y.Opens) (a' : X ⟶ U.toScheme) (τ' : Spec (.of A) ⟶ U.toScheme),
      SmoothOfRelativeDimension 1 (U.ι ≫ g) ∧ GeometricallyConnected (U.ι ≫ g) ∧
      QuasiCompact (U.ι ≫ g) ∧ IsSeparated (U.ι ≫ g) ∧
      a' ≫ U.ι = a ∧ τ' ≫ U.ι = τ ∧
      IsPullback a' f (U.ι ≫ g) (Spec.map (CommRingCat.ofHom i)) ∧
      τ' ≫ U.ι ≫ g = 𝟙 _ ∧ σ ≫ a' = Spec.map (CommRingCat.ofHom i) ≫ τ' := by
  have := descendDimension h (denseBaseChange i hi h) 1
  obtain ⟨U,hU,hc,hb⟩ := EtaSectionComponents.components g τ hτ
  have ha : Set.range a ⊆ U := by
    rintro _ ⟨x,rfl⟩
    change x ∈ a ⁻¹' (U : Set Y)
    rw [hb a f _ h σ hσ he]
    have hx : σ (f x) ∈ f ⁻¹' {f x} := by
      change f (σ (f x)) = f x
      rw [← Scheme.Hom.comp_apply,hσ]; rfl
    exact (f.isConnected_preimage_singleton (f x)).2.subset_connectedComponentIn hx
      Set.Subset.rfl (show x ∈ f ⁻¹' {f x} from rfl)
  have ht : Set.range τ ⊆ U := by
    rintro _ ⟨t,rfl⟩
    have eq : g (τ t) = t := by rw [← Scheme.Hom.comp_apply,hτ]; rfl
    simp only [hU,sectionComponents, Set.mem_ofPred_eq,eq]
    exact mem_connectedComponentIn eq
  obtain ⟨a',τ',hw⟩ := restrictPointed h σ τ hτ he U ha ht
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have : AlgebraicGeometry.IsNoetherian Y := ⟨⟩
  have : NoetherianSpace U.toScheme := NoetherianSpace.set (U : Set Y)
  exact ⟨U,a',τ',inferInstanceAs (SmoothOfRelativeDimension (0+1) (U.ι ≫ g)),hc,
    inferInstance,inferInstance,hw⟩
end GeoVolumeTwo.ETAA13
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Approximation GeoVolumeTwo.Limits
namespace GeoVolumeTwo.ETAA13
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
section Spread
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
  (c : Cone D) (hc : IsLimit c) {i : I}

include hc in
lemma spreadOver (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [IsZariskiLocalAtTarget P] (hs : AffineSpread P)
    (X : Over (D.obj i)) (hx : FP X.hom) (h : P ((baseChange (c.π.app i)).obj X).hom) :
    ∃ (k : I) (p : k ⟶ i), P ((baseChange (D.map p)).obj X).hom := by
  have (j : Over i) : CompactSpace ((Over.forget i ⋙ D).obj j) :=
    inferInstanceAs (CompactSpace (D.obj j.left))
  have (j : Over i) : QuasiSeparatedSpace ((Over.forget i ⋙ D).obj j) :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj j.left))
  have {j k : Over i} (a : j ⟶ k) : IsAffineHom ((Over.forget i ⋙ D).map a) :=
    inferInstanceAs (IsAffineHom (D.map a.left))
  let t : Over.forget i ⋙ D ⟶ (Functor.const _).obj (D.obj i) :=
    { app := fun j => D.map j.hom
      naturality := fun j k a => by simp [← D.map_comp] }
  obtain ⟨j,hj⟩ := propertyOverDiagram P (Over.forget i ⋙ D)
    (c.whisker (Over.forget i)) ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc)
      X hx t (c.π.app i) (fun k => c.w k.hom) hs h
  exact ⟨j.left,j.hom,hj⟩

include hc in
lemma finiteEtaleModel (X : Over c.pt) [IsFinite X.hom] [Etale X.hom] [Surjective X.hom] :
    ∃ (k : I) (Z : Over (D.obj k)), IsFinite Z.hom ∧ Etale Z.hom ∧ Surjective Z.hom ∧
      Nonempty ((baseChange (c.π.app k)).obj Z ≅ X) := by
  have : IsZariskiLocalAtTarget finiteFreeProperty.{u} := by unfold finiteFreeProperty; infer_instance
  have : MorphismProperty.IsStableUnderBaseChange finiteFreeProperty.{u} := by
    unfold finiteFreeProperty; infer_instance
  obtain ⟨i,A,hA,⟨e⟩⟩ := objects D c hc X ⟨inferInstance,inferInstance,inferInstance⟩
  have hfee : finiteFreeProperty X.hom := ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩
  obtain ⟨j,p,hp⟩ := spreadOver D c hc @Etale (spreadOfSource _ etaleAffineSpread)
    A hA (propertyIso @Etale e inferInstance)
  let B := (baseChange (D.map p)).obj A
  let e' := refineModel D c p A ≪≫ e
  obtain ⟨k,q,hq⟩ := spreadOver D c hc finiteFreeProperty finiteFreeSpread
    B (fp_baseChange hA _) (propertyIso finiteFreeProperty e' hfee)
  let C := (baseChange (D.map q)).obj B
  have hC : Etale C.hom := propertyBase @Etale (X := B) _ hp
  let e'' := refineModel D c q B ≪≫ e'
  have hs : Surjective ((baseChange (c.π.app k)).obj C).hom :=
    propertyIso @Surjective e'' inferInstance
  let U : (D.obj k).Opens := ⟨Set.range C.hom,C.hom.isOpenMap.isOpen_range⟩
  have hu : c.π.app k ⁻¹ᵁ U = ⊤ := by
    apply TopologicalSpace.Opens.ext
    change c.π.app k ⁻¹' Set.range C.hom = Set.univ
    rw [← Scheme.Pullback.range_snd]
    exact (surjective_iff _ |>.mp hs).range_eq
  obtain ⟨l,r,hr⟩ := (covers.{u,u} D c hc).2 k U hu
  refine ⟨l,(baseChange (D.map r)).obj C,propertyBase @IsFinite (X := C) _ hq.1.1,
    propertyBase @Etale _ hC,?_,⟨refineModel D c r C ≪≫ e''⟩⟩
  rw [surjective_iff,← Set.range_eq_univ]
  change Set.range (pullback.snd C.hom (D.map r)) = Set.univ
  rw [Scheme.Pullback.range_snd]
  exact congrArg (fun W : (D.obj l).Opens => (W : Set (D.obj l))) hr


variable {M : Type u} [Group M] [Finite M]

include hc in
omit [∀ i, QuasiSeparatedSpace (D.obj i)] in
lemma actionRelations (Y : Over (D.obj i)) [IsFinite Y.hom] [Etale Y.hom]
    (a : M → (Y ⟶ Y)) (h₁ : (baseChange (c.π.app i)).map (a 1) = 𝟙 _)
    (h₂ : ∀ m n, (baseChange (c.π.app i)).map (a (m*n)) =
      (baseChange (c.π.app i)).map (a m) ≫ (baseChange (c.π.app i)).map (a n)) :
    ∃ (j : I) (p : j ⟶ i), (baseChange (D.map p)).map (a 1) = 𝟙 _ ∧
      ∀ m n, (baseChange (D.map p)).map (a (m*n)) =
        (baseChange (D.map p)).map (a m) ≫ (baseChange (D.map p)).map (a n) := by
  let L : Option (M × M) → (Y ⟶ Y)
    | none => a 1
    | some (m,n) => a (m*n)
  let R : Option (M × M) → (Y ⟶ Y)
    | none => 𝟙 _
    | some (m,n) => a m ≫ a n
  have h (x) : (baseChange (c.π.app i)).map (L x) = (baseChange (c.π.app i)).map (R x) := by
    rcases x with _ | ⟨m,n⟩
    · simpa [L,R] using h₁
    · simpa [L,R] using h₂ m n
  obtain ⟨j,p,hp⟩ := finiteRelativeEquality D c hc (fun _ => Y) (fun _ => Y) L R h
  exact ⟨j,p,by simpa [L,R] using hp none,fun m n => by simpa [L,R] using hp (some (m,n))⟩

include hc in
lemma finiteActionModel (X : Over c.pt) [IsFinite X.hom] [Etale X.hom] [Surjective X.hom]
    (r : M → (X ⟶ X)) (h₁ : r 1 = 𝟙 _) (h₂ : ∀ m n, r (m*n) = r m ≫ r n) :
    ∃ (k : I) (Z : Over (D.obj k)), IsFinite Z.hom ∧ Etale Z.hom ∧ Surjective Z.hom ∧
      ∃ (s : M → (Z ⟶ Z)) (e : X ≅ (baseChange (c.π.app k)).obj Z),
        s 1 = 𝟙 _ ∧ (∀ m n, s (m*n) = s m ≫ s n) ∧
          ∀ m, r m ≫ e.hom = e.hom ≫ (baseChange (c.π.app k)).map (s m) := by
  obtain ⟨j,Y,hf,he,hs,⟨e⟩⟩ := finiteEtaleModel D c hc X
  have hy : FP Y.hom := ⟨inferInstance,inferInstance,inferInstance⟩
  obtain ⟨k,hk⟩ := finiteRelativeMaps D c hc (fun _ : M => Y) (fun _ => Y)
    (fun _ => hy) (fun _ => hy) (fun m => e.hom ≫ r m ≫ e.inv)
  choose a ha using hk
  let B := (baseChange (D.map k.hom)).obj Y
  have : IsFinite B.hom := propertyBase @IsFinite _ hf
  have : Etale B.hom := propertyBase @Etale _ he
  have : Surjective B.hom := propertyBase @Surjective _ hs
  let b := e.symm ≪≫ stageIso D c Y k
  let F := baseChange (c.π.app k.left)
  have hb (m : M) : b.hom ≫ F.map (a m) = r m ≫ b.hom := by
    rw [Iso.trans_hom,Category.assoc,ha]
    simp
  have h₁' : F.map (a 1) = 𝟙 _ := by
    rw [← cancel_epi b.hom,hb,h₁,Category.id_comp,Category.comp_id]
  have h₂' (m n) : F.map (a (m*n)) = F.map (a m) ≫ F.map (a n) := by
    rw [← cancel_epi b.hom,hb,h₂,← Category.assoc b.hom,hb,Category.assoc,Category.assoc,hb]
  obtain ⟨l,p,hl,hl'⟩ := actionRelations D c hc B a h₁' h₂'
  let Z := (baseChange (D.map p)).obj B
  refine ⟨l,Z,propertyBase @IsFinite (X := B) _ inferInstance,
    propertyBase @Etale (X := B) _ inferInstance,propertyBase @Surjective (X := B) _ inferInstance,
    fun m => (baseChange (D.map p)).map (a m), b ≪≫ stageIso D c B (Over.mk p),hl,hl',?_⟩
  intro m
  change r m ≫ b.hom ≫ _ = (b.hom ≫ _) ≫ _
  rw [← Category.assoc, ← hb, Category.assoc, Category.assoc]
  exact congrArg (b.hom ≫ ·) (stageIso_natural D c (Over.mk p) (a m)).symm

/-- The equations of the shear, written in a form preserved literally by functors. -/
def ShearData {C : Type*} [Category* C] {A P Q : C}
    (u : P ⟶ A) (v w : Q ⟶ A) (l : M → (A ⟶ P)) (s : M → (A ⟶ A)) : Prop :=
  ∃ d : P ≅ Q, d.hom ≫ v = u ∧ ∀ m, l m ≫ d.hom ≫ w = s m

omit [Group M] [Finite M] in
lemma transferShear {C C' : Type*} [Category* C] [Category* C'] {A P Q : C}
    {F H : C ⥤ C'} (e : F ≅ H)
    (u : P ⟶ A) (v w : Q ⟶ A) (l : M → (A ⟶ P)) (s : M → (A ⟶ A))
    (h : ShearData (H.map u) (H.map v) (H.map w) (fun m => H.map (l m)) (fun m => H.map (s m))) :
    ShearData (F.map u) (F.map v) (F.map w) (fun m => F.map (l m)) (fun m => F.map (s m)) := by
  obtain ⟨d,h1,h2⟩ := h
  refine ⟨e.app P ≪≫ d ≪≫ (e.app Q).symm,?_,?_⟩
  · change (e.hom.app P ≫ d.hom ≫ e.inv.app Q) ≫ F.map v = _
    rw [Category.assoc,Category.assoc,← e.inv.naturality v,← Category.assoc d.hom,h1,
      e.inv.naturality]
    simp
  · intro m
    change F.map (l m) ≫ (e.hom.app P ≫ d.hom ≫ e.inv.app Q) ≫ F.map w = _
    rw [Category.assoc, Category.assoc d.hom,← e.inv.naturality w,
      e.hom.naturality_assoc, reassoc_of% (h2 m), e.inv.naturality]
    simp

variable {A P Q : Over (D.obj i)}

include hc in
omit [Group M] in
lemma shearEquations (ha : FP A.hom) (hp : FP P.hom) (hq : FP Q.hom)
    (u : P ⟶ A) (v w : Q ⟶ A) (l : M → (A ⟶ P)) (s : M → (A ⟶ A)) (d : P ⟶ Q)
    (hd : IsIso ((baseChange (c.π.app i)).map d))
    (he : (baseChange (c.π.app i)).map (d ≫ v) = (baseChange (c.π.app i)).map u)
    (hl : ∀ m, (baseChange (c.π.app i)).map (l m ≫ d ≫ w) =
      (baseChange (c.π.app i)).map (s m)) :
    ∃ (j : I) (p : j ⟶ i), let F := baseChange (D.map p)
      ShearData (F.map u) (F.map v) (F.map w) (fun m => F.map (l m)) (fun m => F.map (s m)) := by
  have := ha.1
  have := ha.2.2
  have := hp.1
  obtain ⟨k,p,hk⟩ := eventualIso D c hc hp hq d
  let E := baseChange (D.map p)
  have hk' : IsIso (E.map d) := hk
  have lift {U : Over (D.obj i)} (a b : U ⟶ A)
      (h : (baseChange (c.π.app i)).map a = (baseChange (c.π.app i)).map b) :
      (baseChange (c.π.app k)).map (E.map a) = (baseChange (c.π.app k)).map (E.map b) := by
    rw [← cancel_epi (stageIso D c U (Over.mk p)).hom]
    exact (stageIso_natural D c (Over.mk p) a).trans
      (by rw [h]; exact (stageIso_natural D c (Over.mk p) b).symm)
  have : QuasiCompact (E.obj P).hom := propertyBase @QuasiCompact _ hp.1
  have : LocallyOfFiniteType (E.obj A).hom := propertyBase @LocallyOfFiniteType (X := A) _ inferInstance
  obtain ⟨j,q,hj⟩ := relativeEquality D c (E.obj P) hc _ _ (lift _ _ he)
  let F := baseChange (D.map q)
  have lift' (m : M) :
      (baseChange (c.π.app j)).map (F.map (E.map (l m ≫ d ≫ w))) =
      (baseChange (c.π.app j)).map (F.map (E.map (s m))) := by
    rw [← cancel_epi (stageIso D c (E.obj A) (Over.mk q)).hom]
    exact (stageIso_natural D c (Over.mk q) (E.map (l m ≫ d ≫ w))).trans
      (by rw [lift _ _ (hl m)]; exact (stageIso_natural D c (Over.mk q) (E.map (s m))).symm)
  have : QuasiCompact (F.obj (E.obj A)).hom :=
    (fp_baseChange (fp_baseChange ha (D.map p)) (D.map q)).1
  have : LocallyOfFiniteType (F.obj (E.obj A)).hom := propertyBase @LocallyOfFiniteType _ inferInstance
  obtain ⟨j',r,hr⟩ := finiteRelativeEquality D c hc
    (fun _ => F.obj (E.obj A)) (fun _ => F.obj (E.obj A)) _ _ lift'
  let G := baseChange (D.map r)
  let H := E ⋙ F ⋙ G
  have h1 : H.map d ≫ H.map v = H.map u := by
    rw [← H.map_comp]; exact congrArg G.map hj
  have h2 (m : M) : H.map (l m) ≫ H.map d ≫ H.map w = H.map (s m) := by
    rw [← H.map_comp, ← H.map_comp]; exact hr m
  have hd' : IsIso (H.map d) := by unfold H; simp only [Functor.comp_map]; infer_instance
  refine ⟨j',r ≫ q ≫ p,?_⟩
  dsimp only
  rw [D.map_comp,D.map_comp]
  let e : baseChange (D.map r ≫ D.map q ≫ D.map p) ≅ H :=
    baseChangeComp _ _ ≪≫ Functor.isoWhiskerRight (baseChangeComp _ _) G ≪≫ Functor.associator E F G
  exact transferShear e u v w l s ⟨asIso (H.map d),h1,h2⟩

include hc in
omit [Group M] in
lemma shearModel (ha : FP A.hom) (hp : FP P.hom) (hq : FP Q.hom)
    (u : P ⟶ A) (v w : Q ⟶ A) (l : M → (A ⟶ P)) (s : M → (A ⟶ A))
    (h : let F := baseChange (c.π.app i)
      ShearData (F.map u) (F.map v) (F.map w) (fun m => F.map (l m)) (fun m => F.map (s m))) :
    ∃ (j : I) (p : j ⟶ i), let F := baseChange (D.map p)
      ShearData (F.map u) (F.map v) (F.map w) (fun m => F.map (l m)) (fun m => F.map (s m)) := by
  obtain ⟨e,he,hl⟩ := h
  have := hp.1
  have := hp.2.1
  have := hq.2.2
  obtain ⟨j,b,hb⟩ := relativeMap D c P hc e.hom
  have eq := (stageMap_iff D c P Q j _ b).mpr hb
  let G := baseChange (D.map j.hom)
  let F := baseChange (c.π.app j.left)
  have hd : IsIso (F.map b) := by
    rw [← (stageIso D c P j).inv_hom_id_assoc (F.map b), eq]
    infer_instance
  have h₁ : F.map (b ≫ G.map v) = F.map (G.map u) := by
    rw [← cancel_epi (stageIso D c P j).hom,F.map_comp,← Category.assoc,eq,
      Category.assoc,stageIso_natural,← Category.assoc,he,stageIso_natural]
  have h₂ (m : M) : F.map (G.map (l m) ≫ b ≫ G.map w) = F.map (G.map (s m)) := by
    rw [← cancel_epi (stageIso D c A j).hom,F.map_comp,F.map_comp,
      ← Category.assoc,stageIso_natural,Category.assoc,← Category.assoc (stageIso D c P j).hom,
      eq,Category.assoc,stageIso_natural,stageIso_natural]
    simp only [reassoc_of% (hl m)]
  obtain ⟨k,p,d⟩ := shearEquations D c hc (fp_baseChange ha _) (fp_baseChange hp _)
    (fp_baseChange hq _) (G.map u) (G.map v) (G.map w) (fun m => G.map (l m))
    (fun m => G.map (s m)) b hd h₁ h₂
  refine ⟨k,p ≫ j.hom,?_⟩
  dsimp only
  rw [D.map_comp]
  obtain ⟨d,hd,hl⟩ := d
  let t := baseChangeComp (D.map p) (D.map j.hom)
  exact transferShear t u v w l s ⟨d,hd,hl⟩
end Spread
end GeoVolumeTwo.ETAA13
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Approximation GeoVolumeTwo.Limits GeoVolumeTwo.EtaTorsor GeoVolumeTwo.Etale
namespace GeoVolumeTwo.ETAA13
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
section Bridge
variable {X S : Scheme.{u}} {M : Type u} [Group M] [Finite M]

omit [Group M] [Finite M] in
lemma shearForget {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.Full] [F.Faithful] {A P Q : C}
    (u : P ⟶ A) (v w : Q ⟶ A) (l : M → (A ⟶ P)) (s : M → (A ⟶ A)) :
    ShearData (F.map u) (F.map v) (F.map w) (fun m => F.map (l m)) (fun m => F.map (s m)) ↔
    ShearData u v w l s := by
  constructor
  · rintro ⟨e,he,hl⟩
    refine ⟨F.preimageIso e,F.map_injective ?_,fun m => F.map_injective ?_⟩
    · simp [he]
    · simp [hl]
  · rintro ⟨e,he,hl⟩
    refine ⟨F.mapIso e, ?_, ?_⟩
    · exact (F.map_comp _ _).symm.trans (congrArg F.map he)
    · intro m
      simpa only [F.map_comp,Functor.mapIso_hom] using congrArg F.map (hl m)

def mappedShear (j : X ⟶ S) (Y G : S.Etale) (l : M → (Y ⟶ G)) (s : M → (Y ⟶ Y)) : Prop :=
  let F := change j
  ShearData (F.map (prod.fst : Y ⨯ G ⟶ Y)) (F.map (prod.fst : Y ⨯ Y ⟶ Y))
    (F.map (prod.snd : Y ⨯ Y ⟶ Y)) (fun m => F.map (prod.lift (𝟙 Y) (l m)))
    (fun m => F.map (s m))

omit [Group M] [Finite M] in
lemma mappedShear_iff (j : X ⟶ S) (Y G : S.Etale) (l : M → (Y ⟶ G)) (s : M → (Y ⟶ Y)) :
    mappedShear j Y G l s ↔
      let F := change j
      ShearData (prod.fst : F.obj Y ⨯ F.obj G ⟶ F.obj Y)
        (prod.fst : F.obj Y ⨯ F.obj Y ⟶ F.obj Y) (prod.snd : F.obj Y ⨯ F.obj Y ⟶ F.obj Y)
        (fun m => prod.lift (𝟙 _) (F.map (l m))) (fun m => F.map (s m)) := by
  let F := change j
  have : PreservesFiniteLimits F := inferInstanceAs
    (PreservesFiniteLimits (MorphismProperty.Over.pullback (@Etale.{u}) ⊤ j))
  let a := PreservesLimitPair.iso F Y G
  let b := PreservesLimitPair.iso F Y Y
  have h (m : M) : F.map (prod.lift (𝟙 Y) (l m)) ≫ a.hom =
      prod.lift (𝟙 _) (F.map (l m)) := by
    apply prod.hom_ext <;> simp [a,← F.map_comp]
  constructor
  · rintro ⟨e,he,hl⟩
    refine ⟨a.symm ≪≫ e ≪≫ b,?_,?_⟩
    · change (a.inv ≫ e.hom ≫ b.hom) ≫ prod.fst = prod.fst
      rw [Category.assoc,Category.assoc,show b.hom ≫ prod.fst = F.map prod.fst by simp [b],
        he]
      simp [a,F]
    · intro m
      change prod.lift (𝟙 _) (F.map (l m)) ≫ (a.inv ≫ e.hom ≫ b.hom) ≫ prod.snd = _
      rw [← h,Category.assoc, Category.assoc a.inv, Category.assoc e.hom,
        show b.hom ≫ prod.snd = F.map prod.snd by simp [b],a.hom_inv_id_assoc]
      exact hl m
  · rintro ⟨e,he,hl⟩
    refine ⟨a ≪≫ e ≪≫ b.symm,?_,?_⟩
    · change (a.hom ≫ e.hom ≫ b.inv) ≫ F.map prod.fst = F.map prod.fst
      simp [a,b,F,he]
    · intro m
      change F.map (prod.lift (𝟙 Y) (l m)) ≫ (a.hom ≫ e.hom ≫ b.inv) ≫ F.map prod.snd = _
      rw [Category.assoc,← Category.assoc,h,Category.assoc]
      simp [b,F,hl]

end Bridge
section Torsor
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
  (c : Cone D) (hc : IsLimit c) {i : I}
  {M : Type u} [Group M] [Finite M]

include hc in
lemma etaleActionModel (Y : c.pt.Etale) (r : M → (Y ⟶ Y)) (hr : SchemeTorsor Y r) :
    ∃ (j : I) (Z : (D.obj j).Etale) (s : M → (Z ⟶ Z)),
      IsFinite Z.hom ∧ Surjective Z.hom ∧ RightLaws s ∧
      ∃ b : (change (c.π.app j)).obj Z ≅ Y,
        ∀ m, (change (c.π.app j)).map (s m) ≫ b.hom = b.hom ≫ r m := by
  let F := Scheme.Etale.forget c.pt
  have : IsFinite (F.obj Y).hom := hr.1
  have : Surjective (F.obj Y).hom := hr.2.1
  have : Etale (F.obj Y).hom := Y.prop
  obtain ⟨j,A,hf,he,hs,a,e,ha,hm,hw⟩ := finiteActionModel D c hc (F.obj Y)
    (fun m => F.map (r m)) (by rw [hr.2.2.1.1,F.map_id])
    (fun m n => by rw [hr.2.2.1.2,F.map_comp])
  let Z : (D.obj j).Etale := MorphismProperty.Over.mk ⊤ A.hom he
  let G := Scheme.Etale.forget (D.obj j)
  let s (m : M) : Z ⟶ Z := G.preimage (a m)
  have h (m : M) : G.map (s m) = a m := G.map_preimage _
  let b : (change (c.π.app j)).obj Z ≅ Y := F.preimageIso e.symm
  refine ⟨j,Z,s,hf,hs,⟨G.map_injective ?_,fun m n => G.map_injective ?_⟩,b,fun m =>
    F.map_injective ?_⟩
  · rw [h,ha,G.map_id]; rfl
  · rw [h,hm,G.map_comp,h,h]
  · rw [F.map_comp,F.map_comp]
    have eb : F.map b.hom = e.inv := F.map_preimage _
    rw [eb]
    change (baseChange (c.π.app j)).map (G.map (s m)) ≫ e.inv = _
    rw [h,Iso.eq_inv_comp,← Category.assoc,← hw,Category.assoc,e.hom_inv_id,Category.comp_id]

include hc in
lemma eventualMappedShear (Y G : (D.obj i).Etale)
    [IsFinite Y.hom] [IsFinite (Y ⨯ G).hom] [IsFinite (Y ⨯ Y).hom]
    (l : M → (Y ⟶ G)) (s : M → (Y ⟶ Y))
    (h : mappedShear (c.π.app i) Y G l s) :
    ∃ (j : I) (p : j ⟶ i), mappedShear (D.map p) Y G l s := by
  let F := Scheme.Etale.forget (D.obj i)
  let u := (prod.fst : Y ⨯ G ⟶ Y)
  let v := (prod.fst : Y ⨯ Y ⟶ Y)
  let w := (prod.snd : Y ⨯ Y ⟶ Y)
  let L (m : M) := prod.lift (𝟙 Y) (l m)
  have fp (E : (D.obj i).Etale) [IsFinite E.hom] : FP (F.obj E).hom := by
    change FP E.hom
    exact ⟨inferInstance,inferInstance,inferInstance⟩
  obtain ⟨j,p,hp⟩ := shearModel D c hc (fp Y) (fp (Y ⨯ G)) (fp (Y ⨯ Y))
    (F.map u) (F.map v) (F.map w) (fun m => F.map (L m)) (fun m => F.map (s m))
    ((shearForget (Scheme.Etale.forget c.pt) ((change (c.π.app i)).map u)
      ((change (c.π.app i)).map v) ((change (c.π.app i)).map w)
      (fun m => (change (c.π.app i)).map (L m)) (fun m => (change (c.π.app i)).map (s m))).mpr h)
  let R := change (D.map p)
  exact ⟨j,p,(shearForget (Scheme.Etale.forget (D.obj j)) (R.map u) (R.map v) (R.map w)
    (fun m => R.map (L m)) (fun m => R.map (s m))).mp hp⟩

omit [Group M] [Finite M] in
lemma actionCartesian {X S : Scheme.{u}} (f : X ⟶ S) (Y : X.Etale) (Z : S.Etale)
    (r : M → (Y ⟶ Y)) (s : M → (Z ⟶ Z)) (e : (change f).obj Z ≅ Y)
    (h : ∀ m, (change f).map (s m) ≫ e.hom = e.hom ≫ r m) :
    ∃ a : Y.left ⟶ Z.left, IsPullback Y.hom a f Z.hom ∧
      ∀ m, (r m).left ≫ a = a ≫ (s m).left := by
  let d : Y.left ≅ pullback Z.hom f :=
    (Scheme.Etale.forget _ ⋙ Over.forget _).mapIso e.symm
  have hd : d.hom ≫ pullback.snd Z.hom f = Y.hom := MorphismProperty.Over.w e.inv
  refine ⟨d.hom ≫ pullback.fst _ _,(IsPullback.of_iso_pullback ⟨?_⟩ d rfl hd).flip,?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,hd]
  intro m
  have eq : r m ≫ e.inv = e.inv ≫ (change f).map (s m) := by
    rw [Iso.eq_inv_comp,← Category.assoc,← h,Category.assoc,e.hom_inv_id,Category.comp_id]
  have he : (r m).left ≫ d.hom = d.hom ≫ ((change f).map (s m)).left :=
    congrArg (fun a => a.left) eq
  rw [← Category.assoc,he,Category.assoc,Category.assoc]
  exact congrArg (d.hom ≫ ·) (pullback.lift_fst _ _ _)

omit [Group M] [Finite M] in
lemma refineCartesian {X S T : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ T)
    (Y : X.Etale) (Z : T.Etale) (r : M → (Y ⟶ Y)) (s : M → (Z ⟶ Z))
    (a : Y.left ⟶ Z.left) (h : IsPullback Y.hom a (f ≫ g) Z.hom)
    (hw : ∀ m, (r m).left ≫ a = a ≫ (s m).left) :
    ∃ a' : Y.left ⟶ ((change g).obj Z).left,
      IsPullback Y.hom a' f ((change g).obj Z).hom ∧
      ∀ m, (r m).left ≫ a' = a' ≫ ((change g).map (s m)).left := by
  let b := pullback.lift a (Y.hom ≫ f) (by rw [← h.w, Category.assoc] :
    a ≫ Z.hom = (Y.hom ≫ f) ≫ g)
  refine ⟨b,?_,?_⟩
  · apply IsPullback.flip
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (.of_hasPullback Z.hom g)
    rw [show b ≫ pullback.fst _ _ = a from pullback.lift_fst _ _ _]
    exact h.flip
  intro m
  apply pullback.hom_ext
  · simp [b,hw,change]
  · simp [b,change]

include hc in
lemma torsorModelWith
    (products : ∀ {S : Scheme.{u}} (A B : S.Etale) [IsFinite A.hom] [IsFinite B.hom],
      IsFinite (A ⨯ B).hom)
    (sheets : ∀ {X S : Scheme.{u}} (f : X ⟶ S) (H : Sheets X M),
      ∃ G : Sheets S M, IsFinite G.G.hom ∧ ∃ a : (change f).obj G.G ≅ H.G,
        ∀ (Z : S.Etale) m, (change f).map (G.label Z m) ≫ a.hom = H.label ((change f).obj Z) m)
    (pull : ∀ {X S : Scheme.{u}} (f : X ⟶ S) (G : Sheets S M),
      ∃ H : Sheets X M, ∃ a : H.G ≅ (change f).obj G.G,
        ∀ (Z : S.Etale) m, H.label ((change f).obj Z) m ≫ a.hom = (change f).map (G.label Z m))
    (Y : c.pt.Etale) (r : M → (Y ⟶ Y)) (hr : SchemeTorsor Y r) :
    ∃ (j : I) (Z : (D.obj j).Etale) (s : M → (Z ⟶ Z)),
      SchemeTorsor Z s ∧ ∃ a : Y.left ⟶ Z.left,
        IsPullback Y.hom a (c.π.app j) Z.hom ∧ ∀ m, (r m).left ≫ a = a ≫ (s m).left := by
  obtain ⟨j,Z,s,hf,hs,hl,b,hb⟩ := etaleActionModel D c hc Y r hr
  obtain ⟨a,ha,hw⟩ := actionCartesian _ Y Z r s b hb
  obtain ⟨_,_,_,H,e,he,hm⟩ := hr
  obtain ⟨G,hG,d,hd⟩ := sheets (c.π.app j) H
  have h1 : mappedShear (c.π.app j) Z G.G (G.label Z) s := by
    apply (mappedShear_iff _ _ _ _ _).mpr
    let P := prod.mapIso b d
    let Q := prod.mapIso b b
    refine ⟨P ≪≫ e ≪≫ Q.symm,?_,?_⟩
    · simp [P,Q,prod.mapIso,reassoc_of% he]
    intro m
    have eq : prod.lift (𝟙 _) ((change (c.π.app j)).map (G.label Z m)) ≫ P.hom =
        b.hom ≫ prod.lift (𝟙 Y) (H.label Y m) := by
      apply prod.hom_ext
      · simp [P,prod.mapIso]
      · simp only [P,prod.mapIso_hom,Category.assoc,prod.map_snd,prod.lift_snd_assoc,
          prod.lift_snd,hd]
        unfold Sheets.label
        rw [← Category.assoc,H.t.hom_ext (b.hom ≫ _) (H.t.from _)]
    rw [Iso.trans_hom,Iso.trans_hom,← Category.assoc,← Category.assoc,eq]
    simp only [Q,Category.assoc,Iso.symm_hom,prod.mapIso_inv,prod.map_snd,
      reassoc_of% (hm m)]
    rw [← Category.assoc,← hb,Category.assoc,b.hom_inv_id,Category.comp_id]
  have := products Z G.G
  have := products Z Z
  obtain ⟨k,p,hp⟩ := eventualMappedShear D c hc Z G.G (G.label Z) s h1
  let L := change (D.map p)
  refine ⟨k,L.obj Z,fun m => L.map (s m),?_,
    refineCartesian (c.π.app k) (D.map p) Y Z r s a (by rw [c.w]; exact ha) hw⟩
  obtain ⟨H',t,ht⟩ := pull (D.map p) G
  obtain ⟨u,hu,hu'⟩ := (mappedShear_iff _ _ _ _ _).mp hp
  let v := prod.mapIso (Iso.refl (L.obj Z)) t
  refine ⟨inferInstanceAs (IsFinite (pullback.snd Z.hom (D.map p))),
    inferInstanceAs (Surjective (pullback.snd Z.hom (D.map p))),
    ⟨(congrArg L.map hl.1).trans (L.map_id _),fun m n =>
      (congrArg L.map (hl.2 m n)).trans (L.map_comp _ _)⟩,
    H',v ≪≫ u,?_,?_⟩
  · simp only [L,Iso.trans_hom,Category.assoc,hu,v,prod.mapIso_hom,prod.map_fst,
      Iso.refl_hom,Category.comp_id]
  intro m
  have eq : prod.lift (𝟙 (L.obj Z)) (H'.label (L.obj Z) m) ≫ v.hom =
      prod.lift (𝟙 (L.obj Z)) (L.map (G.label Z m)) := by
    apply prod.hom_ext <;> simp [v,prod.mapIso,L,ht]
  rw [Iso.trans_hom,Category.assoc,← Category.assoc,eq]
  exact hu' m
end Torsor
end GeoVolumeTwo.ETAA13
namespace GeoVolumeTwo.ETAA13
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
section Family
variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} {S X Y : Scheme.{u}}
    (f : X ⟶ S) (t : D ⟶ (Functor.const _).obj S)

@[simps] def family : I ⥤ Scheme.{u} where
  obj i := pullback f (t.app i)
  map {i j} a := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ D.map a)
    (by rw [Category.assoc,t.naturality]; simp [pullback.condition])
  map_id _ := by apply pullback.hom_ext <;> simp
  map_comp _ _ := by apply pullback.hom_ext <;> simp

@[simps] def familyBase : family f t ⟶ D where
  app i := pullback.snd _ _
  naturality i j a := by simp

lemma familySquare {i j : I} (a : i ⟶ j) :
    IsPullback ((family f t).map a) (pullback.snd f (t.app i))
      (pullback.snd f (t.app j)) (D.map a) := by
  apply IsPullback.of_right _ (by simp) (.of_hasPullback f (t.app j))
  simp only [family_map,pullback.lift_fst,t.naturality,Functor.const_obj_map]
  exact .of_hasPullback _ _

variable (c : Cone D) {g : c.pt ⟶ S} (h : ∀ i, c.π.app i ≫ t.app i = g)
    {a : Y ⟶ X} {q : Y ⟶ c.pt} (sq : IsPullback a q f g)

@[simps] def familyCone (h : ∀ i, c.π.app i ≫ t.app i = g) (sq : IsPullback a q f g) :
    Cone (family f t) where
  pt := Y
  π.app i := pullback.lift a (q ≫ c.π.app i) (by rw [Category.assoc,h,sq.w])
  π.naturality i j p := by apply pullback.hom_ext <;> simp

lemma familyProjection (h : ∀ i, c.π.app i ≫ t.app i = g) (sq : IsPullback a q f g) (i : I) :
    IsPullback ((familyCone f t c h sq).π.app i) q (pullback.snd f (t.app i)) (c.π.app i) := by
  apply IsPullback.of_right _ (by simp) (.of_hasPullback f (t.app i))
  simp only [familyCone_π_app,pullback.lift_fst,h]
  exact sq

attribute [local instance] IsCofiltered.isConnected in
def familyLimit [IsCofiltered I] (hc : IsLimit c)
    (h : ∀ i, c.π.app i ≫ t.app i = g) (sq : IsPullback a q f g) :
    IsLimit (familyCone f t c h sq) :=
  isLimitOfIsPullbackOfIsConnected (familyBase f t) _ c
    (by exact { hom := q, w := by intro i; simp })
    (familyProjection f t c h sq) hc

lemma splitRefinement [IsCofiltered I] [∀ i, IsAffine (D.obj i)] (hc : IsLimit c)
    {i : I} {V : Scheme.{u}} (v : V ⟶ pullback f (t.app i)) [LocallyOfFinitePresentation v]
    (σ : S ⟶ X) (hs : σ ≫ f = 𝟙 _)
    (z : c.pt ⟶ V) (hz : z ≫ v ≫ pullback.fst _ _ = c.π.app i ≫ t.app i ≫ σ)
    (hw : z ≫ v ≫ pullback.snd _ _ = c.π.app i) :
    ∃ (j : I) (p : j ⟶ i) (z' : D.obj j ⟶ pullback v ((family f t).map p)),
      z' ≫ pullback.snd _ _ ≫ pullback.fst _ _ = t.app j ≫ σ ∧
      z' ≫ pullback.snd _ _ ≫ pullback.snd _ _ = 𝟙 _ := by
  let l := pullback.lift (t.app i ≫ σ) (𝟙 _) (by simp [hs] :
    (t.app i ≫ σ) ≫ f = 𝟙 _ ≫ t.app i)
  have (j : Over i) : IsAffine ((Over.forget i ⋙ D).obj j) := inferInstanceAs (IsAffine (D.obj j.left))
  have {j k : Over i} (a : j ⟶ k) : IsAffineHom ((Over.forget i ⋙ D).map a) :=
    inferInstanceAs (IsAffineHom (D.map a.left))
  let r : Over.forget i ⋙ D ⟶ (Functor.const _).obj (pullback f (t.app i)) :=
    { app := fun j => D.map j.hom ≫ l
      naturality := fun j k b => by simp [← Category.assoc,← D.map_comp] }
  obtain ⟨j,b,_,hb⟩ := maps (Over.forget i ⋙ D) (c.whisker (Over.forget i))
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc) r v z (by
      ext j
      change c.π.app j.left ≫ D.map j.hom ≫ l = z ≫ v
      rw [← Category.assoc,c.w]
      apply pullback.hom_ext <;> simp [l,hz,hw])
  change b ≫ v = D.map j.hom ≫ l at hb
  let d := pullback.lift (t.app j.left ≫ σ) (𝟙 _) (by simp [hs] :
    (t.app j.left ≫ σ) ≫ f = 𝟙 _ ≫ t.app j.left)
  have eq : b ≫ v = d ≫ (family f t).map j.hom := by
    rw [hb]
    apply pullback.hom_ext
    · simp [d,l]
    · simp [d,l]
  exact ⟨j.left,j.hom,pullback.lift b d eq,by simp [d],by simp [d]⟩
end Family
end GeoVolumeTwo.ETAA13
namespace GeoVolumeTwo.ETAA13
open scoped nonZeroDivisors
section Neighbourhoods
variable {A : Type u} [CommRing A] [IsDomain A] (P : Ideal A) [P.IsPrime]
local notation "B" => Localization.AtPrime P

/-- Elements of the local ring representable with a power of one fixed denominator. -/
def principalRing (r : P.primeCompl) : Subalgebra A B where
  carrier := {x | ∃ (n : ℕ) (a : A), x * algebraMap A B r ^ n = algebraMap A B a}
  add_mem' := by
    rintro x y ⟨n,a,h⟩ ⟨m,b,k⟩
    refine ⟨n+m,a*r.val^m+b*r.val^n,?_⟩
    rw [add_mul,map_add,map_mul,map_mul,map_pow,map_pow,← h,← k,mul_assoc,mul_assoc,pow_add,
      mul_comm (_ ^ m)]
  mul_mem' := by
    rintro x y ⟨n,a,h⟩ ⟨m,b,k⟩
    exact ⟨n+m,a*b,by rw [map_mul,← h,← k,pow_add,mul_mul_mul_comm]⟩
  one_mem' := ⟨0,1,by simp⟩
  zero_mem' := ⟨0,0,by simp⟩
  algebraMap_mem' a := ⟨0,a,by simp⟩

instance principalAway (r : P.primeCompl) : IsLocalization.Away r.val (principalRing P r) := by
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · obtain ⟨v,hv⟩ := (IsLocalization.map_units B r).exists_right_inv
    exact IsUnit.of_mul_eq_one ⟨v,1,1,by simpa [mul_comm] using hv⟩ (Subtype.ext hv)
  · rintro ⟨x,n,a,h⟩
    exact ⟨n,a,Subtype.ext h⟩
  · intro a b h
    have e : a = b := IsLocalization.injective B P.primeCompl_le_nonZeroDivisors
      (congrArg Subtype.val h)
    exact ⟨0,by rw [e]⟩

omit [IsDomain A] in
lemma principal_le (r s : P.primeCompl) :
    principalRing P r ≤ principalRing P (r*s) := by
  rintro x ⟨n,a,h⟩
  exact ⟨n,a*s.val^n,by simp only [Submonoid.coe_mul,map_mul,mul_pow,map_pow,← mul_assoc,h]⟩

abbrev Neighbourhood := Set.range (principalRing P)

instance : Nonempty (Neighbourhood P) := ⟨⟨_,1,rfl⟩⟩

instance : IsDirectedOrder (Neighbourhood P) where
  directed := by
    rintro ⟨_,r,rfl⟩ ⟨_,s,rfl⟩
    exact ⟨⟨_,r*s,rfl⟩,principal_le P r s, by
      change principalRing P s ≤ principalRing P (r*s)
      rw [mul_comm]; exact principal_le P s r⟩

def neighbourhoodRings : Neighbourhood P →o Subring B where
  toFun i := i.val.toSubring
  monotone' _ _ h := h

def neighbourhoodColimit : IsColimit (unionCocone (neighbourhoodRings P)) :=
  unionColimit _ fun x => by
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj P.primeCompl x
    refine ⟨⟨_,b,rfl⟩,1,a,?_⟩
    simpa using h

def neighbourhoodMap : (Functor.const (Neighbourhood P)).obj (CommRingCat.of A) ⟶
    system (neighbourhoodRings P) where
  app i := CommRingCat.ofHom (algebraMap A i.val)
  naturality _ _ _ := rfl

lemma neighbourhoodOpen (i : Neighbourhood P) :
    IsOpenImmersion (Spec.map ((neighbourhoodMap P).app i)) ∧
    (⟨P,inferInstance⟩ : PrimeSpectrum A) ∈ Set.range (Spec.map ((neighbourhoodMap P).app i)) := by
  obtain ⟨_,r,rfl⟩ := i
  refine ⟨IsOpenImmersion.of_isLocalization (S := principalRing P r) r.val,?_⟩
  change (⟨P,inferInstance⟩ : PrimeSpectrum A) ∈
    Set.range (PrimeSpectrum.comap (algebraMap A (principalRing P r)))
  rw [PrimeSpectrum.localization_away_comap_range (principalRing P r) r.val]
  exact r.property

end Neighbourhoods
end GeoVolumeTwo.ETAA13
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Approximation GeoVolumeTwo.Limits GeoVolumeTwo.EtaTorsor GeoVolumeTwo.Etale
namespace GeoVolumeTwo.ETAA13
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

open private compatible from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaNormalCover

variable {M : Type u} [Group M] [Finite M]
section
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
  (c : Cone D) (hc : IsLimit c)

include hc in
lemma torsorModel (Y : c.pt.Etale) (r : M → (Y ⟶ Y)) (hr : SchemeTorsor Y r) :
    ∃ (j : I) (Z : (D.obj j).Etale) (s : M → (Z ⟶ Z)),
      SchemeTorsor Z s ∧ ∃ a : Y.left ⟶ Z.left,
        IsPullback Y.hom a (c.π.app j) Z.hom ∧ ∀ m, (r m).left ≫ a = a ≫ (s m).left := by
  apply torsorModelWith D c hc (fun A B => EtaNormalCover.finiteProduct A B) _ _ Y r hr
  · intro X S f H
    obtain ⟨G,hG,e⟩ := compatible f M
    exact ⟨G,hG,e H⟩
  · intro X S f G
    let H := G.pull f (EtaImages.pushCover f)
    refine ⟨H,Iso.refl _,fun Z m => ?_⟩
    rw [Iso.refl_hom,Category.comp_id]
    unfold Sheets.label
    rw [Functor.map_comp]
    exact congrArg (fun a => a ≫ (change f).map (G.i m))
      (H.t.hom_ext _ ((change f).map (G.t.from Z)))
end

variable {X S T Q : Scheme.{u}}

def Extends (p : X ⟶ S) (Y : X.Etale) (r : M → (Y ⟶ Y)) : Prop :=
  ∃ (Z : S.Etale) (s : M → (Z ⟶ Z)), SchemeTorsor Z s ∧
    ∃ a : Y.left ⟶ Z.left, IsPullback Y.hom a p Z.hom ∧ ∀ m, (r m).left ≫ a = a ≫ (s m).left

omit [Finite M] in
lemma Extends.factor {p : X ⟶ S} {Y : X.Etale} {r : M → (Y ⟶ Y)}
    (h : Extends p Y r) (a : X ⟶ T) (b : T ⟶ S) (e : a ≫ b = p) :
    Extends a Y r := by
  obtain ⟨Z,s,hs,l,hl,hw⟩ := h
  rw [← e] at hl
  exact ⟨_,_,pullScheme b (EtaImages.pushCover b) Z s hs,
    refineCartesian a b Y Z r s l hl hw⟩

omit [Group M] [Finite M] in
lemma composeCartesian {p : X ⟶ S} {q : S ⟶ T}
    {Y : X.Etale} {Z : S.Etale} {W : T.Etale}
    {r : M → (Y ⟶ Y)} {s : M → (Z ⟶ Z)} {v : M → (W ⟶ W)}
    {a : Y.left ⟶ Z.left} {b : Z.left ⟶ W.left}
    (ha : IsPullback Y.hom a p Z.hom) (hb : IsPullback Z.hom b q W.hom)
    (ea : ∀ m, (r m).left ≫ a = a ≫ (s m).left)
    (eb : ∀ m, (s m).left ≫ b = b ≫ (v m).left) :
    IsPullback Y.hom (a ≫ b) (p ≫ q) W.hom ∧ ∀ m, (r m).left ≫ a ≫ b = (a ≫ b) ≫ (v m).left :=
  ⟨ha.paste_vert hb,fun m => by rw [← Category.assoc,ea,Category.assoc,eb,Category.assoc]⟩

section
variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ i, IsAffine (D.obj i)] [IsAffine S] [IsAffine X]
    (f : X ⟶ S) (t : D ⟶ (Functor.const _).obj S) (c : Cone D) (hc : IsLimit c)
    {g : c.pt ⟶ S} (h : ∀ i, c.π.app i ≫ t.app i = g)
    {a : Q ⟶ X} {q : Q ⟶ c.pt} (sq : IsPullback a q f g)

include hc in
lemma familyModel (Y : Q.Etale) (r : M → (Y ⟶ Y)) (hr : SchemeTorsor Y r) :
    ∃ i, Extends ((familyCone f t c h sq).π.app i) Y r := by
  have (i : I) : IsAffine ((family f t).obj i) := by rw [family_obj]; infer_instance
  have {i j : I} (p : i ⟶ j) : IsAffineHom ((family f t).map p) := by infer_instance
  exact torsorModel _ _ (familyLimit f t c hc h sq) Y r hr

include hc in
lemma splitFamilyModel (Y : Q.Etale) (r : M → (Y ⟶ Y)) (hr : SchemeTorsor Y r)
    (σ : S ⟶ X) (hs : σ ≫ f = 𝟙 _) (z : c.pt ⟶ Y.left)
    (hz : z ≫ Y.hom ≫ a = g ≫ σ) (hw : z ≫ Y.hom ≫ q = 𝟙 _) :
    ∃ (i : I) (Z : (pullback f (t.app i)).Etale) (s : M → (Z ⟶ Z)),
      SchemeTorsor Z s ∧ (∃ d : Y.left ⟶ Z.left,
        IsPullback Y.hom d ((familyCone f t c h sq).π.app i) Z.hom ∧
          ∀ m, (r m).left ≫ d = d ≫ (s m).left) ∧
      ∃ z' : D.obj i ⟶ Z.left, z' ≫ Z.hom ≫ pullback.fst _ _ = t.app i ≫ σ ∧
        z' ≫ Z.hom ≫ pullback.snd _ _ = 𝟙 _ := by
  obtain ⟨i,Z,s,hs',d,hd,he⟩ := familyModel f t c hc h sq Y r hr
  have h₁ : (z ≫ d) ≫ Z.hom ≫ pullback.fst f (t.app i) = c.π.app i ≫ t.app i ≫ σ := by
    rw [Category.assoc,← Category.assoc d,← hd.w,Category.assoc,familyCone_π_app,
      pullback.lift_fst,hz,← Category.assoc,h]
  have h₂ : (z ≫ d) ≫ Z.hom ≫ pullback.snd f (t.app i) = c.π.app i := by
    rw [Category.assoc,← Category.assoc d,← hd.w,Category.assoc,familyCone_π_app,
      pullback.lift_snd,← Category.assoc Y.hom,← Category.assoc,hw,Category.id_comp]
  obtain ⟨j,p,z',hz'⟩ := splitRefinement f t c hc Z.hom σ hs _ h₁ h₂
  let l := (family f t).map p
  refine ⟨j,_,_,pullScheme l (EtaImages.pushCover l) Z s hs',?_,z',hz'⟩
  exact refineCartesian _ l Y Z r s d (by unfold l; rw [(familyCone f t c h sq).w p]; exact hd) he
end
end GeoVolumeTwo.ETAA13
namespace GeoVolumeTwo.ETAA13
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
variable {X S T Q L R : Scheme.{u}} {M : Type u} [Group M]

lemma Extends.descendAlong {p : X ⟶ S} {q : S ⟶ T}
    {Y : X.Etale} {Z : S.Etale} {r : M → (Y ⟶ Y)} {s : M → (Z ⟶ Z)}
    (h : Extends q Z s) {a : Y.left ⟶ Z.left} (ha : IsPullback Y.hom a p Z.hom)
    (ea : ∀ m, (r m).left ≫ a = a ≫ (s m).left) : Extends (p ≫ q) Y r := by
  obtain ⟨W,v,hv,b,hb,eb⟩ := h
  exact ⟨W,v,hv,_,composeCartesian ha hb ea eb⟩

lemma extendVia {B : Scheme.{u}} (g : X ⟶ S) (i : T ⟶ S) (j : L ⟶ B) (e : L ⟶ T)
    (δ : B ⟶ S) (he : e ≫ i = j ≫ δ)
    (u : Q ⟶ X) (f : Q ⟶ B) (hu : u ≫ g = f ≫ δ) (τ : B ⟶ Q) (ht : τ ≫ f = 𝟙 _)
    (Z : (pullback g i).Etale) (s : M → (Z ⟶ Z)) (hs : SchemeTorsor Z s)
    (z : T ⟶ Z.left) (hz : e ≫ z ≫ Z.hom ≫ pullback.fst _ _ = j ≫ τ ≫ u)
    (hz' : z ≫ Z.hom ≫ pullback.snd _ _ = 𝟙 _)
    (ext : ∀ (W : (pullback f j).Etale) (v : M → (W ⟶ W)), SchemeTorsor W v →
      ∀ t : L ⟶ W.left, t ≫ W.hom ≫ pullback.fst _ _ = j ≫ τ →
        t ≫ W.hom ≫ pullback.snd _ _ = 𝟙 _ → Extends (pullback.fst _ _) W v)
    (b : R ⟶ pullback g i) (a : R ⟶ Q) (k : R ⟶ L)
    (hb : b ≫ pullback.fst _ _ = a ≫ u) (hk : b ≫ pullback.snd _ _ = k ≫ e) (wa : a ≫ f = k ≫ j)
    (Y : R.Etale) (r : M → (Y ⟶ Y)) (d : Y.left ⟶ Z.left)
    (hd : IsPullback Y.hom d b Z.hom) (hw : ∀ m, (r m).left ≫ d = d ≫ (s m).left) :
    Extends a Y r := by
  let V := pullback f j
  let l : V ⟶ pullback g i := pullback.lift (pullback.fst _ _ ≫ u)
    (pullback.snd _ _ ≫ e) (by rw [Category.assoc,Category.assoc,he,hu,← Category.assoc,pullback.condition,Category.assoc])
  let t : L ⟶ V := pullback.lift (j ≫ τ) (𝟙 _) (by simp [ht])
  have w : (e ≫ z) ≫ Z.hom = t ≫ l := by
    apply pullback.hom_ext
    · simp only [Category.assoc,hz,l,t,pullback.lift_fst,pullback.lift_fst_assoc]
    · simp [l,t,hz']
  let t' := pullback.lift (e ≫ z) t w
  have hx := ext _ _ (pullScheme l (EtaImages.pushCover l) Z s hs) t'
    (by change t' ≫ pullback.snd _ _ ≫ _ = _; simp [t',t])
    (by change t' ≫ pullback.snd _ _ ≫ _ = _; simp [t',t])

  let v := pullback.lift a k wa
  have hv : v ≫ l = b := by
    apply pullback.hom_ext <;> simp [l,v,hb,hk]
  obtain ⟨c,hc,ec⟩ := refineCartesian v l Y Z r s d (by rw [hv]; exact hd) hw
  have h := hx.descendAlong hc ec
  rw [show v ≫ pullback.fst _ _ = a from pullback.lift_fst _ _ _] at h
  exact h

abbrev Cyc (n : ℕ) := ULift.{u} (Multiplicative (ZMod n))

abbrev sp {A B : Type u} [CommRing A] [CommRing B] (i : A →+* B) :=
  Spec.map (CommRingCat.ofHom i)

lemma stageStep (noeth : Specs.GeoVolumeTwo.EtaNoetherianCyclic.extension.{u})
    {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B]
    (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K]
    (A : Subring B) [IsNoetherianRing A] [IsIntegrallyClosed A]
    [IsAffine X] [IsAffine S]
    (f : X ⟶ Spec (.of B)) [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (g : S ⟶ Spec (.of A)) [Smooth g] (a : X ⟶ S)
    (h : IsPullback a f g (sp A.subtype))
    (σ : Spec (.of B) ⟶ X) (τ : Spec (.of A) ⟶ S)
    (hσ : σ ≫ f = 𝟙 _) (hτ : τ ≫ g = 𝟙 _) (he : σ ≫ a = sp A.subtype ≫ τ)
    (n : ℕ) (hn : IsUnit (n : A)) (ζ : A) (hζ : IsPrimitiveRoot ζ n)
    (p : R ⟶ X) (q : R ⟶ Spec (.of K))
    {V W : Scheme.{u}} (g₀ : V ⟶ W) (δ : Spec (.of A) ⟶ W)
    (o : S ⟶ V) (ho : o ≫ g₀ = g ≫ δ)
    (i : Spec (.of (fieldAt K A)) ⟶ W) (hi : i = sp (genericMap K A) ≫ δ)
    (hq : p ≫ f = q ≫ sp (algebraMap B K))
    (b : R ⟶ pullback g₀ i)
    (hb : b ≫ pullback.fst _ _ = p ≫ a ≫ o)
    (hb' : b ≫ pullback.snd _ _ = q ≫ sp (fieldAt K A).subtype)
    (Y : R.Etale) (r : Cyc.{u} n → (Y ⟶ Y))
    (Z : (pullback g₀ i).Etale) (s : Cyc.{u} n → (Z ⟶ Z))
    (hs : SchemeTorsor Z s) (d : Y.left ⟶ Z.left) (hd : IsPullback Y.hom d b Z.hom)
    (hw : ∀ m, (r m).left ≫ d = d ≫ (s m).left)
    (z : Spec (.of (fieldAt K A)) ⟶ Z.left)
    (hz : z ≫ Z.hom ≫ pullback.fst _ _ = sp (genericMap K A) ≫ τ ≫ o)
    (hz' : z ≫ Z.hom ≫ pullback.snd _ _ = 𝟙 _) : Extends p Y r := by
  obtain ⟨U,a',τ',h1,h2,h3,h4,wa,wt,_,ht,_⟩ :=
    componentModel A.subtype Subtype.val_injective f g a h σ τ hσ hτ he
  obtain ⟨e,eq⟩ := fractionEquiv K A
  let l := sp e.symm.toRingHom
  let j := sp (algebraMap A (FractionRing A))
  have el : l ≫ sp (genericMap K A) = j := by
    unfold l j sp
    rw [← Spec.map_comp]
    congr 1
    ext x
    change e.symm (genericMap K A x) = algebraMap A (FractionRing A) x
    rw [← eq,e.symm_apply_apply]
  have einv : sp e.toRingHom ≫ l = 𝟙 _ := by
    unfold l sp
    rw [← Spec.map_comp,← Spec.map_id]
    congr 1
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply x)
  have hh : Extends (p ≫ a') Y r := by
    refine extendVia g₀ i j l δ (by rw [hi,← Category.assoc,el]) (U.ι ≫ o)
      (U.ι ≫ g) (by simp only [Category.assoc,ho]) τ' ht Z s hs z ?_ hz'
      (noeth A _ (U.ι ≫ g) τ' ht n hn ζ hζ)
      b _ (q ≫ sp (fieldAt K A).subtype ≫ sp e.toRingHom) ?_ ?_ ?_ Y r d hd hw
    · rw [hz,← Category.assoc,el,← Category.assoc τ',wt]
    · rw [hb,Category.assoc,← Category.assoc a',wa]
    · rw [hb',Category.assoc,Category.assoc,einv,Category.comp_id]
    · rw [Category.assoc,← Category.assoc a',wa,h.w,← Category.assoc,hq,Category.assoc,
        Category.assoc,Category.assoc]
      have ej : sp e.toRingHom ≫ j = sp (genericMap K A) := by
        rw [← el,← Category.assoc,einv,Category.id_comp]
      rw [ej]
      congr 1
      unfold sp
      rw [← Spec.map_comp,← Spec.map_comp]
      rfl
  exact hh.factor p a' rfl

lemma localExtension
    {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] [IsIntegrallyClosed B]
    (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K] [IsAlgClosed K]
    [IsAffine X] (f : X ⟶ Spec (.of B)) [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (σ : Spec (.of B) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
    (p : R ⟶ X) (q : R ⟶ Spec (.of K)) (sq : IsPullback p q f (sp (algebraMap B K)))
    (n : ℕ) (hn : IsUnit (n : B)) (Y : R.Etale) (r : Cyc.{u} n → (Y ⟶ Y))
    (hr : SchemeTorsor Y r) (z : Spec (.of K) ⟶ Y.left)
    (hz : z ≫ Y.hom ≫ p = sp (algebraMap B K) ≫ σ)
    (hw : z ≫ Y.hom ≫ q = 𝟙 _) : Extends p Y r := by
  have : NeZero n := ⟨fun h => hn.ne_zero (by simp [h])⟩
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨s,hs⟩ := coefficients K n hn
  let D := (system (rings s)).op ⋙ Scheme.Spec
  let E := (system (fields K s)).op ⋙ Scheme.Spec
  let c : Cone D := Scheme.Spec.mapCone (unionCocone (rings s)).op
  let d : Cone E := Scheme.Spec.mapCone (unionCocone (fields K s)).op
  have (j : (Index s)ᵒᵖ) : IsAffine (D.obj j) := inferInstanceAs (IsAffine (Spec (.of j.unop.val)))
  obtain ⟨i,V,hV,g,hg,a,τ,h,ht,he⟩ := pointedModel D c (baseLimit s) f σ hσ
  let γ : E ⟶ D := Functor.whiskerRight (NatTrans.op (genericMaps K s)) Scheme.Spec
  let t : Over.forget i ⋙ E ⟶ (Functor.const _).obj (D.obj i) :=
    {app := fun j => γ.app j.left ≫ D.map j.hom
     naturality := fun j k b => by
       change E.map b.left ≫ γ.app k.left ≫ D.map k.hom = _ ≫ 𝟙 _
       rw [Category.comp_id,← Category.assoc,γ.naturality,Category.assoc,← D.map_comp,Over.w]}
  let c' := d.whisker (Over.forget i)
  have hd := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) d).symm (genericLimit K s)
  let w := sp (algebraMap B K)
  have comm (j : (Index s)ᵒᵖ) : d.π.app j ≫ γ.app j = w ≫ c.π.app j := by
    change sp (fieldAt K j.unop.val).subtype ≫ sp (genericMap K j.unop.val) = sp (algebraMap B K) ≫ sp j.unop.val.subtype
    unfold sp
    rw [← Spec.map_comp,← Spec.map_comp]
    rfl
  have hh (j : Over i) : c'.π.app j ≫ t.app j = w ≫ c.π.app i := by
    change d.π.app j.left ≫ γ.app _ ≫ D.map j.hom = _
    rw [← Category.assoc,comm,Category.assoc,c.w]
  have ss := sq.paste_horiz h
  have (j : Over i) : IsAffine ((Over.forget i ⋙ E).obj j) :=
    inferInstanceAs (IsAffine (Spec (.of (fieldAt K j.left.unop.val))))
  obtain ⟨j,Z,s',hz',⟨l,hl,hl'⟩,z',hz1,hz2⟩ :=
    splitFamilyModel g t c' hd hh ss Y r hr τ ht z
      (by rw [← Category.assoc Y.hom,← Category.assoc,hz,Category.assoc,he,Category.assoc]) hw
  let δ := D.map j.hom
  let a' := pullback.lift a (f ≫ c.π.app j.left) (by unfold δ; rw [Category.assoc,c.w,h.w] :
    a ≫ g = (f ≫ c.π.app j.left) ≫ δ)
  let τ' := pullback.lift (δ ≫ τ) (𝟙 _) (by simp [ht] :
    (δ ≫ τ) ≫ g = 𝟙 _ ≫ δ)
  have h' : IsPullback a' f (pullback.snd g δ) (c.π.app j.left) := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (.of_hasPullback _ _)
    simp only [pullback.lift_fst,δ,c.w]
    exact h
  let A := j.left.unop.val
  have : IsNoetherianRing A := j.left.unop.property.1.noeth
  have : IsIntegrallyClosed A := j.left.unop.property.1.normal
  obtain ⟨hn',ζ,hζ⟩ := hs j.left.unop
  refine stageStep EtaNoetherianCyclic.extension K A f (pullback.snd g δ) a' h' σ τ' hσ
    (pullback.lift_snd _ _ _) ?_ n hn' ζ hζ p q g δ (pullback.fst g δ) pullback.condition
    (t.app j) rfl sq.w ((familyCone g t c' hh ss).π.app j) ?_ ?_ Y r Z s' hz' l hl hl' z' ?_ hz2
  · change σ ≫ a' = c.π.app j.left ≫ τ'
    apply pullback.hom_ext
    · simp only [a',τ',δ,Category.assoc,pullback.lift_fst,he,← c.w_assoc j.hom]
    · simp only [a',τ',Category.assoc,pullback.lift_snd,Category.comp_id,← Category.assoc σ,hσ,Category.id_comp]
  · simp [a']
  · rw [familyCone_π_app,pullback.lift_snd]; rfl
  · rw [hz1,show τ' ≫ pullback.fst g δ = δ ≫ τ from pullback.lift_fst _ _ _]
    exact Category.assoc _ _ _

lemma spreadLocal [Finite M] {A : Type u} [CommRing A] [IsDomain A]
    (P : Ideal A) [P.IsPrime] [IsAffine X] (f : X ⟶ Spec (.of A))
    {a : Q ⟶ X} {q : Q ⟶ Spec (.of (Localization.AtPrime P))}
    (sq : IsPullback a q f (sp (algebraMap A (Localization.AtPrime P))))
    (p : R ⟶ Q) (Y : R.Etale) (r : M → (Y ⟶ Y)) (h : Extends p Y r) :
    ∃ U : (Spec (.of A)).Opens, (⟨P,inferInstance⟩ : PrimeSpectrum A) ∈ U ∧
      ∃ k : R ⟶ (f ⁻¹ᵁ U).toScheme, k ≫ (f ⁻¹ᵁ U).ι = p ≫ a ∧ Extends k Y r := by
  let D := (system (neighbourhoodRings P)).op ⋙ Scheme.Spec
  let c : Cone D := Scheme.Spec.mapCone (unionCocone (neighbourhoodRings P)).op
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec (neighbourhoodColimit P).op
  let t : D ⟶ (Functor.const _).obj (Spec (.of A)) :=
    { app := fun i => Spec.map ((neighbourhoodMap P).app i.unop)
      naturality := fun i j b => by
        change Spec.map ((system (neighbourhoodRings P)).map b.unop) ≫ Spec.map _ = _ ≫ 𝟙 _
        rw [Category.comp_id,← Spec.map_comp]
        rfl }
  have (i : (Neighbourhood P)ᵒᵖ) : IsAffine (D.obj i) :=
    inferInstanceAs (IsAffine (Spec (.of i.unop.val)))
  have hh (i) : c.π.app i ≫ t.app i = sp (algebraMap A (Localization.AtPrime P)) := by
    change Spec.map ((unionCocone (neighbourhoodRings P)).ι.app i.unop) ≫
      Spec.map ((neighbourhoodMap P).app i.unop) = _
    rw [← Spec.map_comp]
    rfl
  obtain ⟨Z,s,hs,b,hb,eb⟩ := h
  obtain ⟨i,hi⟩ := familyModel f t c hc hh sq Z s hs
  have e := hi.descendAlong hb eb
  obtain ⟨hi',hp⟩ := neighbourhoodOpen P i.unop
  have : IsOpenImmersion (t.app i) := hi'
  let U := (t.app i).opensRange
  let l := pullback.fst f (t.app i)
  let v := p ≫ (familyCone f t c hh sq).π.app i
  have w : v ≫ l = p ≫ a := by simp [v,l]
  have eq : Set.range (f ⁻¹ᵁ U).ι = Set.range l := by
    rw [Scheme.Opens.range_ι,Scheme.Pullback.range_fst]
    rfl
  let d := IsOpenImmersion.lift l (f ⁻¹ᵁ U).ι eq.le
  have sub : Set.range (p ≫ a) ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rw [eq,← w]
    exact fun x ⟨y,hy⟩ => ⟨v y,hy⟩
  let k := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι (p ≫ a) sub
  refine ⟨U,hp,k,IsOpenImmersion.lift_fac _ _ _,e.factor k d ?_⟩
  rw [← cancel_mono l,Category.assoc,IsOpenImmersion.lift_fac,IsOpenImmersion.lift_fac,w]

theorem extension : Specs.GeoVolumeTwo.ETAA13.extension.{u} := by
  intro A _ _ _ _ X _ f _ _ σ hσ m hm i j Y r hr t ht ht' P
  have : P.asIdeal.IsPrime := P.isPrime
  let B := Localization.AtPrime P.asIdeal
  let K := FractionRing A
  have : IsIntegrallyClosed B :=
    isIntegrallyClosed_of_isLocalization B _ P.asIdeal.primeCompl_le_nonZeroDivisors
  let w := sp (algebraMap A B)
  let v := sp (algebraMap B K)
  have vw : v ≫ w = i := by
    unfold v w sp i
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (IsScalarTower.algebraMap_apply A B K x).symm
  let q := pullback.snd f i
  let τ := pullback.lift (w ≫ σ) (𝟙 _) (by simp [hσ] : (w ≫ σ) ≫ f = 𝟙 _ ≫ w)
  let p := pullback.lift j (q ≫ v) (by rw [Category.assoc,vw]; exact pullback.condition :
    j ≫ f = (q ≫ v) ≫ w)
  have sq : IsPullback p q (pullback.snd f w) v := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (.of_hasPullback _ _)
    rw [pullback.lift_fst,vw]
    exact .of_hasPullback _ _
  have hn : IsUnit (m.natAbs : B) := by simpa using (signedUnit m hm).map (algebraMap A B)
  have : NeZero m.natAbs := ⟨fun h => hn.ne_zero (by simp [h])⟩
  have e : Extends p Y r := by
    refine localExtension K (pullback.snd f w) τ (pullback.lift_snd _ _ _) p q sq
      m.natAbs hn Y r hr t ?_ ht'
    change t ≫ Y.hom ≫ p = v ≫ τ
    apply pullback.hom_ext
    · simp only [Category.assoc,p,τ,pullback.lift_fst,ht,← Category.assoc v,vw]
    · simp only [Category.assoc,p,τ,pullback.lift_snd,q,Category.comp_id]
      rw [← Category.assoc Y.hom,← Category.assoc t,ht',Category.id_comp]
  obtain ⟨U,hu,k,hk,h⟩ := spreadLocal P.asIdeal f (.of_hasPullback f w) p Y r e
  exact ⟨U,hu,k,hk.trans (pullback.lift_fst _ _ _),h⟩

end GeoVolumeTwo.ETAA13
