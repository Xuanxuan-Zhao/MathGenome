import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA10
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA12
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSmoothField
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA01
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Algebra.MvPolynomial.Equiv
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationDominantFactorization
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA06
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaStalk
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice
import Mathlib.Algebra.Category.Grp.FilteredColimits
open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus GeoVolumeTwo.Etale.Derived.Low
open GeoVolumeTwo.Etale.Obstruction GeoVolumeTwo.Etale.Pieces
open scoped AlgebraicGeometry
universe u
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.ETA06

/-- Positive exponents invertible on the new base, ordered by divisibility. -/
structure Bound (Y : Scheme.{u}) : Type u where
  n : ℕ
  pos : 0 < n
  unit : IsUnit (n : Γ(Y, ⊤))

variable {X Y : Scheme.{u}}

instance : Preorder (Bound Y) where
  le a b := a.n ∣ b.n
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans

instance : Nonempty (Bound Y) := ⟨⟨1, by decide, by simp⟩⟩
instance : IsDirectedOrder (Bound Y) where
  directed a b := ⟨⟨a.n * b.n, Nat.mul_pos a.pos b.pos, by
    rw [Nat.cast_mul]; exact a.unit.mul b.unit⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩

variable (F : AbSheaf X)
abbrev mult (i : Bound Y) := i.n • 𝟙 F

lemma vanish {i j : Bound Y} (h : i ⟶ j) :
    kernel.ι (mult F i) ≫ mult F j = 0 := by
  obtain ⟨m, hm⟩ := (show i.n ∣ j.n from leOfHom h)
  unfold mult
  rw [hm, mul_comm, mul_smul, Preadditive.comp_nsmul, kernel.condition, smul_zero]

def parts (Y : Scheme.{u}) : Bound Y ⥤ AbSheaf X where
  obj i := kernel (mult F i)
  map {i j} h := kernel.lift _ _ (vanish F h)
  map_id i := by apply (cancel_mono (kernel.ι (mult F i))).mp; simp
  map_comp _ _ := by apply (cancel_mono (kernel.ι _)).mp; simp

def unionCone (Y : Scheme.{u}) : Cocone (parts F Y) where
  pt := F
  ι := { app := fun i => kernel.ι (mult F i)
         naturality := by intros; simp [parts] }

lemma bounded (i : Bound Y) : (i.n : ℤ) • 𝟙 ((parts F Y).obj i) = 0 := by
  change (i.n : ℤ) • 𝟙 (kernel (mult F i)) = 0
  rw [natCast_zsmul, ← cancel_mono (kernel.ι (mult F i)), Preadditive.nsmul_comp,
    Category.id_comp, zero_comp]
  simpa only [mult, Preadditive.comp_nsmul, Category.comp_id] using kernel.condition (mult F i)

lemma scalar (M : AddCommGrpCat.{u}) (n : ℕ) (x : M) :
    (n • 𝟙 M : M ⟶ M) x = n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl

/-- The annihilator subsheaves exhaust the sheaf, as checked on all geometric stalks. -/
def unionLimit (Y : Scheme.{u}) (ht : torsionAb F)
    (hu : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Point X Ω)
      (a : (stalkAb x).obj F), IsUnit (addOrderOf a : Γ(Y, ⊤))) :
    IsColimit (unionCone F Y) := by
  let D := parts F Y
  let m := colimit.desc D (unionCone F Y)
  have hm (i : Bound Y) : colimit.ι D i ≫ m = kernel.ι (mult F i) :=
    colimit.ι_desc (unionCone F Y) i
  suffices IsIso m from @IsColimit.ofPointIso _ _ _ _ D _ _ (colimit.isColimit D) this
  apply (EtaStalk.isoAb X m).mpr
  intro Ω _ _ x
  let L := stalkAb x
  have := (EtaStalk.fiberAb.{u,u} X Ω x).2.2
  have := Functor.additive_of_preserves_binary_products L
  apply (ConcreteCategory.isIso_iff_bijective (L.map m)).mpr
  have fac (i : Bound Y) (z : L.obj (D.obj i)) :
      L.map m (L.map (colimit.ι D i) z) = L.map (kernel.ι (mult F i)) z := by
    rw [← ConcreteCategory.comp_apply, ← L.map_comp, hm]; rfl
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨i,w,hw⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget AddCommGrpCat.{u}) (isColimitOfPreserves L (colimit.isColimit D))) z
    change L.map (colimit.ι D i) w = z at hw
    rw [← hw, fac] at hz
    have hw' := (AddCommGrpCat.mono_iff_injective (L.map (kernel.ι (mult F i)))).mp
      (by infer_instance) (a₁ := w) (a₂ := 0) (hz.trans (map_zero _).symm)
    rw [← hw, hw', map_zero]
  · intro a
    obtain ⟨n,hn,he⟩ := ht Ω x a
    let i : Bound Y := ⟨addOrderOf a, Nat.pos_of_dvd_of_pos
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he) hn, hu Ω x a⟩
    have ha : L.map (mult F i) a = 0 := by
      rw [mult, L.map_nsmul, L.map_id, scalar]
      exact addOrderOf_nsmul_eq_zero a
    obtain ⟨z,hz⟩ := (ShortComplex.ab_exact_iff _).mp
      ((ShortComplex.exact_kernel (mult F i)).map L) a ha
    exact ⟨L.map (colimit.ι D i) z, (fac i z).trans hz⟩

lemma onUnion {C : Type*} [Category* C] (Y : Scheme.{u})
    {A B : AbSheaf X ⥤ C} (t : A ⟶ B)
    [PreservesColimit (parts F Y) A] [PreservesColimit (parts F Y) B]
    (h : IsColimit (unionCone F Y))
    (hb : ∀ i : Bound Y, IsIso (t.app ((parts F Y).obj i))) : IsIso (t.app F) := by
  let a := isColimitOfPreserves A h
  let b := isColimitOfPreserves B h
  let w := Functor.whiskerLeft (parts F Y) t
  have : ∀ i, IsIso (w.app i) := hb
  have := NatIso.isIso_of_isIso_app w
  let e := a.coconePointsIsoOfNatIso b (asIso w)
  suffices t.app F = e.hom by rw [this]; infer_instance
  apply a.hom_ext
  intro i
  exact (t.naturality ((unionCone F Y).ι.app i)).trans
    (a.comp_coconePointsIsoOfNatIso_hom b (asIso w) i).symm

variable {W S : Scheme.{u}} {p : W ⟶ X} {r : W ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

/-- Restrict the old base to the invertibility locus for a single exponent. -/
lemma factorUnit (g : Y ⟶ S) [Smooth g] (i : Bound Y) :
    ∃ (U : Scheme.{u}) (j : U ⟶ S) (l : Y ⟶ U),
      IsOpenImmersion j ∧ Smooth l ∧ l ≫ j = g ∧ IsUnit (i.n : Γ(U, ⊤)) := by
  let U := S.basicOpen (i.n : Γ(S, ⊤))
  have h : Set.range g ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    have e : g ⁻¹ᵁ U = ⊤ := by
      unfold U; rw [Scheme.preimage_basicOpen_top, map_natCast]
      exact Y.basicOpen_of_isUnit i.unit
    rintro _ ⟨x,rfl⟩
    change x ∈ g ⁻¹ᵁ U
    rw [e]; trivial
  let l := IsOpenImmersion.lift U.ι g h
  have w : l ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  have H : IsPullback (𝟙 Y) l g U.ι :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, w]⟩
  refine ⟨U, U.ι, l, inferInstance, MorphismProperty.of_isPullback (P := @Smooth) H
    (show Smooth g by infer_instance), w, ?_⟩
  change IsUnit (i.n : Γ(S, U.ι ''ᵁ ⊤))
  rw [show U.ι ''ᵁ ⊤ = U by simp]
  have hu : IsUnit (S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (i.n : Γ(S, ⊤))) :=
    S.toRingedSpace.isUnit_res_basicOpen (i.n : Γ(S, ⊤))
  simpa only [map_natCast] using hu

variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
abbrev Good (w : p ≫ f = r ≫ g) (q : ℕ) (M : AbSheaf X) :=
  IsIso ((homologyFunctor _ (q : ℤ)).map ((s.bc w).app (one M)))

def Fixed (n q : ℕ) : Prop :=
  ∀ {W X Y S : Scheme.{u}} {p : W ⟶ X} {r : W ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    [QuasiCompact f] [QuasiSeparated f] [Smooth g], IsUnit (n : Γ(S, ⊤)) →
    ∀ (h : IsPullback p r f g) (M : AbSheaf X), (n : ℤ) • 𝟙 M = 0 → Good s h.w q M

lemma congrSquare {g' : Y ⟶ S} {p' : W ⟶ X}
    (hg : g' = g) (hp : p' = p) (w : p' ≫ f = r ≫ g') (v : p ≫ f = r ≫ g)
    (q : ℕ) (M : AbSheaf X) (H : Good s w q M) : Good s v q M := by
  subst g' p'; exact H


lemma compose {A B : Scheme.{u}} {a : A ⟶ X} {b : A ⟶ B} {j : B ⟶ S}
    {l : Y ⟶ B} {t : W ⟶ A}
    (h : IsPullback a b f j) (k : IsPullback t r b l) (q : ℕ)
    (h₁ : Good s h.w q F)
    (h₂ : Good s k.w q ((inverseImage AddCommGrpCat.{u} a).obj F)) :
    Good s (k.paste_horiz h).w q F := by
  let H := homologyFunctor (AbSheaf Y) (q : ℤ)
  have first : IsIso ((s.pull l ⋙ H).map ((s.bc h.w).app (one F))) := by
    let e := EtaSlice.pullIso _ c s l q
    rw [(Iso.eq_comp_inv (e.app _)).mpr (e.hom.naturality _)]
    have : IsIso ((homologyFunctor _ (q : ℤ) ⋙ inverseImage AddCommGrpCat.{u} l).map
        ((s.bc h.w).app (one F))) := by
      exact (inverseImage AddCommGrpCat.{u} l).map_isIso _
    infer_instance
  have second : IsIso (H.map ((s.bc k.w).app ((s.pull a).obj (one F)))) :=
    (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight (s.bc k.w) H)
      (pullOne s a F)).mpr h₂
  have E := NatTrans.congr_app
    (EtaDerived.rectangles s k.w.symm h.w.symm (k.paste_horiz h).w.symm).2 (one F)
  simp only [TwoSquare.vComp, TwoSquare.whiskerLeft, TwoSquare.whiskerRight,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.comp_obj] at E
  have D := congrArg H.map E
  simp only [Functor.map_comp] at D
  have ok : IsIso (H.map ((s.pull l).map ((s.bc h.w).app (one F))) ≫
      H.map ((s.bc k.w).app ((s.pull a).obj (one F)))) :=
    by change IsIso (H.map ((s.pull l).map ((s.bc h.w).app (one F)))) at first; infer_instance
  rw [D, isIso_comp_right_iff, isIso_comp_left_iff] at ok
  exact ok

lemma localize [QuasiCompact f] [QuasiSeparated f] [Smooth g]
    (h : IsPullback p r f g) (q : ℕ) (i : Bound Y) (hi : Fixed s i.n q)
    (hf : (i.n : ℤ) • 𝟙 F = 0) : Good s h.w q F := by
  obtain ⟨U,j,l,hj,hl,e,hu⟩ := factorUnit g i
  let a := pullback.fst f j
  let b := pullback.snd f j
  have H : IsPullback a b f j := IsPullback.of_hasPullback _ _
  let t := H.lift p (r ≫ l) (by rw [Category.assoc, e, h.w])
  have ht : t ≫ a = p := H.lift_fst ..
  have K : IsPullback t r b l := by
    have outer : IsPullback (t ≫ a) r f (l ≫ j) := by rw [ht, e]; exact h
    exact outer.of_right (H.lift_snd ..) H
  have := s.add a
  have hf' : (i.n : ℤ) • 𝟙 ((inverseImage AddCommGrpCat.{u} a).obj F) = 0 := by
    rw [← (inverseImage AddCommGrpCat.{u} a).map_id, ← (inverseImage AddCommGrpCat.{u} a).map_zsmul, hf, (inverseImage AddCommGrpCat.{u} a).map_zero]
  have := (EtaSlice.groups c s).2.2.2 H
  exact congrSquare s e ht _ h.w q F
    (compose F s H K q (by unfold Good; infer_instance) (hi hu K _ hf'))

abbrev ContinuousRq (c : continuousChange.{u}) :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] (q : ℕ),
    PreservesFilteredColimitsOfSize.{u,u} (Rq (A := AddCommGrpCat.{u}) c f q)

lemma reduction (cont : ∀ d : continuousChange.{u}, ContinuousRq d)
    (fixed : ∀ {d : continuousChange.{u}} (s : System AddCommGrpCat.{u} d)
      (n q : ℕ), 0 < n → Fixed s n q) : Specs.GeoVolumeTwo.ETA06.result.{u} := by
  intro c s W X Y S p r f g _ _ _ h M ht hu q
  have : QuasiCompact r := MorphismProperty.of_isPullback (P := @QuasiCompact) h inferInstance
  have : QuasiSeparated r := MorphismProperty.of_isPullback (P := @QuasiSeparated) h inferInstance
  have := (cont c f q).preserves_filtered_colimits (Bound Y)
  have := (cont c r q).preserves_filtered_colimits (Bound Y)
  have := (s.adj g).isLeftAdjoint
  have := (s.adj p).isLeftAdjoint
  have := s.add p
  have := s.exactLeft p
  let t := Functor.whiskerLeft (singleFunctor (AbSheaf X) 0)
    (Functor.whiskerRight (s.bc h.w) (homologyFunctor (AbSheaf Y) (q : ℤ)))
  let A := singleFunctor (AbSheaf X) 0 ⋙ (push AddCommGrpCat.{u} c f ⋙ s.pull g) ⋙
    homologyFunctor (AbSheaf Y) (q : ℤ)
  let B := singleFunctor (AbSheaf X) 0 ⋙ (s.pull p ⋙ push AddCommGrpCat.{u} c r) ⋙
    homologyFunctor (AbSheaf Y) (q : ℤ)
  let α : A ≅ Rq (A := AddCommGrpCat.{u}) c f q ⋙ inverseImage AddCommGrpCat.{u} g :=
    Functor.isoWhiskerLeft (singleFunctor _ 0 ⋙ push AddCommGrpCat.{u} c f)
      (EtaSlice.pullIso _ c s g q)
  let β : B ≅ inverseImage AddCommGrpCat.{u} p ⋙ Rq (A := AddCommGrpCat.{u}) c r q :=
    Functor.isoWhiskerRight (EtaSlice.singleExact (inverseImage AddCommGrpCat.{u} p))
      (push AddCommGrpCat.{u} c r ⋙ homologyFunctor _ q)
  have : PreservesColimitsOfShape (Bound Y) A := preservesColimitsOfShape_of_natIso α.symm
  have : PreservesColimitsOfShape (Bound Y) B := preservesColimitsOfShape_of_natIso β.symm
  exact onUnion M Y (A := A) (B := B) t (unionLimit M Y ht hu) fun i =>
    localize _ s h q i (fixed s i.n q i.pos) (bounded M i)

open Specs.SchemeFoundations.NormalSchemes

def Curve (n q : ℕ) : Prop :=
  ∀ {V S : Scheme.{u}} [IsAffine V] [IsAffine S] (p : V ⟶ S)
    [SmoothOfRelativeDimension 1 p], IsUnit (n : Γ(S, ⊤)) →
    ∀ {U T : Scheme.{u}} (b : U ⟶ S) (g : T ⟶ U) [QuasiCompact g] [QuasiSeparated g]
      (F : AbSheaf T), (n : ℤ) • 𝟙 F = 0 → IsIso (mate s p b g q F)

abbrev cyclic (X : Scheme.{u}) (d : ℕ) :=
  (constantAb X).obj (AddCommGrpCat.of (cyclicCoefficients X d))

def FieldTest (q : ℕ) : Prop :=
  ∀ {V S : Scheme.{u}} [IsAffine V] [IsAffine S] (p : V ⟶ S)
    [SmoothOfRelativeDimension 1 p] (X : Scheme.{u}) [IsAffine X] [IsIntegral X]
    (_ : isNormal X) [IsAlgClosed X.functionField] (a : X ⟶ S)
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra X.functionField K]
    (d : ℕ), 0 < d → IsUnit (d : Γ(X, ⊤)) →
    IsIso (mate s p a (extensionPoint X K) q (cyclic _ d))

lemma curveStep (ob : Specs.GeoVolumeTwo.ETAA10.result.{u}) (n q : ℕ)
    (hn : 0 < n) (hq : 0 < q) (ih : ∀ i, i < q → Fixed s n i)
    (field : FieldTest s q) : Curve s n q := by
  intro V S _ _ p _ hu U T b g _ _ M hm
  have := SmoothOfRelativeDimension.smooth 1 p
  have low : lower s p (n : ℤ) q := by
    intro U T b g _ _ F hf i hi
    have hiu : IsUnit (n : Γ(U, ⊤)) := by simpa using hu.map b.appTop.hom
    exact ih i hi hiu (IsPullback.of_hasPullback g (vertical p b)) F hf
  by_contra bad
  obtain ⟨X,_,_,hX,_,a,K,_,_,_,d,hd,_,fail⟩ := ob s p n q hq low b g M hm bad
  have hdn : d ∣ n := by exact_mod_cast hd
  have hun : IsUnit (n : Γ(X, ⊤)) := by simpa using hu.map a.appTop.hom
  apply fail
  exact field p X hX a K d (Nat.pos_of_dvd_of_pos hdn hn)
    (isUnit_of_dvd_unit (Nat.cast_dvd_cast hdn) hun)

lemma induction (ob : Specs.GeoVolumeTwo.ETAA10.result.{u})
    (base : ∀ n : ℕ, 0 < n → Fixed s n 0)
    (field : ∀ q, 0 < q → FieldTest s q)
    (charts : ∀ n q, 0 < n → 0 < q → Curve s n q → Fixed s n q)
    (n q : ℕ) (hn : 0 < n) : Fixed s n q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : 0 < q
    · exact charts n q hn hq (curveStep s ob n q hn hq ih (field q hq))
    · obtain rfl : q = 0 := by omega
      exact base n hn

abbrev generic (A K : Type u) [CommRing A] [IsDomain A] [Field K]
    [Algebra (FractionRing A) K] :=
  Spec.map (CommRingCat.ofHom (algebraMap (FractionRing A) K)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))

lemma coordinates (X : Scheme.{u}) [IsAffine X] [IsIntegral X]
    [IsAlgClosed X.functionField] (K : Type u) [Field K] [Algebra X.functionField K] :
    IsAlgClosed (FractionRing Γ(X, ⊤)) ∧
    ∃ _ : Algebra (FractionRing Γ(X, ⊤)) K,
      generic Γ(X, ⊤) K ≫ X.isoSpec.inv = extensionPoint X K := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  let A := Γ(X, ⊤)
  have := functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
  let e := FractionRing.algEquiv A X.functionField
  refine ⟨IsAlgClosed.of_ringEquiv _ _ e.symm.toRingEquiv, ?_⟩
  let u := (algebraMap X.functionField K).comp e.toRingHom
  let : Algebra (FractionRing A) K := u.toAlgebra
  refine ⟨this, ?_⟩
  rw [← cancel_mono X.isoSpec.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  unfold generic extensionPoint Specs.SchemeFoundations.IntegralSchemeNormalization.genericPointMorphism
  rw [Category.assoc, show X.isoSpec.hom = X.toSpecΓ from rfl,
    Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext a
  exact congrArg (algebraMap X.functionField K) (e.commutes a)

lemma closed (X : Scheme.{u}) [IsAffine X] [IsIntegral X] (h : isNormal X) :
    IsIntegrallyClosed Γ(X, ⊤) := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  exact SchemeFoundations.NormalizationDominantFactorization.isIntegrallyClosed_sections h ⊤
    (isAffineOpen_top X)

lemma goodZero (h : IsPullback p r f g) (d q : ℕ)
    (hc : (inverseImage AddCommGrpCat.{u} p).obj (cyclic X d) ≅ cyclic W d)
    (hz : IsZero ((Rq (A := AddCommGrpCat.{u}) c f q).obj (cyclic X d)))
    (hz' : IsZero ((Rq (A := AddCommGrpCat.{u}) c r q).obj (cyclic W d))) :
    Good s h.w q (cyclic X d) := by
  have := s.add g
  let E := (EtaSlice.pullIso _ c s g q).app
    ((push AddCommGrpCat.{u} c f).obj (one (cyclic X d)))
  let D := (push AddCommGrpCat.{u} c r ⋙ homologyFunctor _ (q : ℤ)).mapIso
    (pullOne s p (cyclic X d) ≪≫ (singleFunctor _ 0).mapIso hc)
  exact ((Functor.map_isZero (inverseImage AddCommGrpCat.{u} g) hz).of_iso E).isIso
    (hz'.of_iso D) _

lemma fieldOfVanishing (q : ℕ) (hq : 0 < q)
    (vanish : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
      [IsAlgClosed (FractionRing A)] (K : Type u) [Field K] [IsAlgClosed K]
      [Algebra (FractionRing A) K] (d : ℕ), 0 < d → IsUnit (d : A) →
      ∀ (c : continuousChange.{u}) (q : ℕ), 0 < q →
      let i := generic A K
      IsZero ((Rq (A := AddCommGrpCat.{u}) c i q).obj (cyclic _ d)) ∧
      ∀ (V : Scheme.{u}) [IsAffine V] (f : V ⟶ Spec (.of A))
        [SmoothOfRelativeDimension 1 f],
        IsZero ((Rq (A := AddCommGrpCat.{u}) c (pullback.fst f i) q).obj (cyclic _ d)))
    (coeff : ∀ {W X : Scheme.{u}} (p : W ⟶ X) (d : ℕ),
      (inverseImage AddCommGrpCat.{u} p).obj (cyclic X d) ≅ cyclic W d)
    (vertex : ∀ {W W' X Y S : Scheme.{u}} {p : W ⟶ X} {r : W ⟶ Y}
      {p' : W' ⟶ X} {r' : W' ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
      (h : IsPullback p r f g) (h' : IsPullback p' r' f g) (M : AbSheaf X),
      Good s h.w q M → Good s h'.w q M)
    (lift : ∀ {V S U T W : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U)
      (j : W ⟶ T) (M : AbSheaf W) [IsIso g], ¬ IsIso (mate s p b (j ≫ g) q M) →
      ¬ IsIso (mate s p (g ≫ b) j q M)) : FieldTest s q := by
  intro V S _ _ p _ X _ _ hX _ a K _ _ _ d hd hu
  obtain ⟨halg,alg,he⟩ := coordinates X K
  have := closed X hX
  obtain ⟨hz,hv⟩ := vanish Γ(X, ⊤) K d hd hu c q hq
  let b := X.isoSpec.inv ≫ a
  let i := generic Γ(X, ⊤) K
  have H := (IsPullback.of_hasPullback (vertical p b) i).flip
  have ok := goodZero s H d q (coeff _ d) hz (hv _ (vertical p b))
  by_contra bad
  apply lift p a X.isoSpec.inv i (cyclic _ d) _ (vertex H
    (IsPullback.of_hasPullback i (vertical p b)) _ ok)
  unfold i
  rw [he]
  exact bad
/-- Maps obtained by composing étale maps and smooth affine relative curves. -/
inductive Tower : ∀ {X S : Scheme.{u}}, (X ⟶ S) → Prop
  | et {X S : Scheme.{u}} (g : X ⟶ S) [Etale g] : Tower g
  | curve {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (g : X ⟶ S)
      [SmoothOfRelativeDimension 1 g] : Tower g
  | comp {X S T : Scheme.{u}} {g : X ⟶ S} {h : S ⟶ T} : Tower g → Tower h → Tower (g ≫ h)

abbrev proj (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :=
  Spec.map (CommRingCat.ofHom (algebraMap R B))

lemma projLine (R : Type u) [CommRing R] : Tower (proj R (Polynomial R)) := by
  have : SmoothOfRelativeDimension 1 (proj R (Polynomial R)) := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    apply RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso)
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
      (MvPolynomial.uniqueAlgEquiv R (Fin 1))
  exact Tower.curve _

lemma projSpace (R : Type u) [CommRing R] (n : ℕ) :
    Tower (proj R (MvPolynomial (Fin n) R)) := by
  induction n with
  | zero =>
    have : IsIso (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 0) R))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.bijective
    exact Tower.et _
  | succ n ih =>
    let B := MvPolynomial (Fin n) R
    let e := (MvPolynomial.finSuccEquiv R n).symm
    let j := CommRingCat.ofHom e.toRingHom
    have : IsIso j := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
    have eq : proj R (MvPolynomial (Fin (n+1)) R) =
        Spec.map j ≫ proj B (Polynomial B) ≫ proj R B := by
      unfold proj
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      ext x : 1
      exact (e.commutes x).symm
    rw [eq]
    exact Tower.comp (Tower.et _) (Tower.comp (projLine B) ih)

lemma affineChart {R B : CommRingCat.{u}} (g : Spec B ⟶ Spec R) [Smooth g]
    (x : Spec B) : ∃ (U : Scheme.{u}) (j : U ⟶ Spec B),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ Tower (j ≫ g) := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective g
  let : Algebra R B := a.hom.toAlgebra
  have : Algebra.Smooth R B := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp (by infer_instance : Smooth (Spec.map a)))
  obtain ⟨f,hf,n,alg,ht,he⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := x.asIdeal)
  let L := Localization.Away f
  let A := MvPolynomial (Fin n) R
  have : Etale (proj A L) := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    exact RingHom.etale_algebraMap.mpr (inferInstance : Algebra.Etale A L)
  refine ⟨_,proj B L, ?_, ?_, ?_⟩
  · infer_instance
  · change x ∈ Set.range (PrimeSpectrum.comap (algebraMap B L))
    rw [PrimeSpectrum.localization_away_comap_range L f]
    exact hf
  · have eq : proj B L ≫ Spec.map a = proj A L ≫ proj R A := by
      unfold proj
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact (IsScalarTower.algebraMap_eq R B L).symm.trans (IsScalarTower.algebraMap_eq R A L)
    rw [eq]
    exact Tower.comp (Tower.et _) (projSpace R n)

lemma chart {Y S : Scheme.{u}} (g : Y ⟶ S) [Smooth g] (y : Y) :
    ∃ (U : Scheme.{u}) (i : U ⟶ Y),
      IsOpenImmersion i ∧ y ∈ Set.range i ∧ Tower (i ≫ g) := by
  obtain ⟨R,j,hj,hg,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show g y ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨B,b,hb,⟨x,rfl⟩,hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show y ∈ g ⁻¹ᵁ j.opensRange from hg)
  have hs : Set.range (b ≫ g) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    exact hsub (Set.mem_range_self z)
  let l := IsOpenImmersion.lift j (b ≫ g) hs
  have w : l ≫ j = b ≫ g := IsOpenImmersion.lift_fac _ _ _
  have H : IsPullback (𝟙 _) l (b ≫ g) j :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, w]⟩
  have : Smooth l := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
  obtain ⟨U,k,_,⟨z,rfl⟩,ht⟩ := affineChart l x
  refine ⟨U,k ≫ b,inferInstance,⟨z,rfl⟩,?_⟩
  rw [Category.assoc, ← w, ← Category.assoc]
  exact Tower.comp ht (Tower.et j)

open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
set_option maxHeartbeats 400000
attribute [local instance] HasDerivedCategory.standard

variable {Z : Scheme.{u}} (n q : ℕ)
def Works (g : Y ⟶ S) : Prop :=
  IsUnit (n : Γ(S, ⊤)) →
  ∀ {W X : Scheme.{u}} {p : W ⟶ X} {r : W ⟶ Y} {f : X ⟶ S}
    [QuasiCompact f] [QuasiSeparated f] (h : IsPullback p r f g)
    (M : AbSheaf X), (n : ℤ) • 𝟙 M = 0 → Good s h.w q M

lemma worksEtale (g : Y ⟶ S) [Etale g] : Works s n q g := by
  intro _ W X p r f _ _ h M _
  have := (EtaSlice.groups c s).2.2.2 h
  unfold Good
  infer_instance

lemma worksComp {g : Y ⟶ S} {l : Z ⟶ Y} (hl : Works s n q l) (hg : Works s n q g) :
    Works s n q (l ≫ g) := by
  intro hu W X p r f _ _ h M hm
  let a := pullback.fst f g
  let b := pullback.snd f g
  have H : IsPullback a b f g := IsPullback.of_hasPullback _ _
  let t := H.lift p (r ≫ l) (by rw [Category.assoc, h.w])
  have ht : t ≫ a = p := H.lift_fst ..
  have K : IsPullback t r b l := by
    have outer : IsPullback (t ≫ a) r f (l ≫ g) := by rw [ht]; exact h
    exact outer.of_right (H.lift_snd ..) H
  let L := inverseImage AddCommGrpCat.{u} a
  have : L.Additive := s.add a
  have hf : (n : ℤ) • 𝟙 (L.obj M) = 0 := by
    rw [← L.map_id, ← L.map_zsmul, hm, L.map_zero]
  have hu' : IsUnit (n : Γ(Y, ⊤)) := by simpa using hu.map g.appTop.hom
  exact congrSquare s rfl ht _ h.w q M
    (compose M s H K q (hg hu H M hm) (hl hu' K _ hf))

lemma worksCurve (hc : Curve s n q) [IsAffine Y] [IsAffine S] (g : Y ⟶ S)
    [SmoothOfRelativeDimension 1 g] : Works s n q g := by
  let a := pullback.fst g (𝟙 S)
  let b := pullback.snd g (𝟙 S)
  have H : IsPullback a b g (𝟙 S) := IsPullback.of_hasPullback _ _
  have : IsIso a := H.isIso_fst_of_isIso
  have hb : Works s n q b := by
    intro hu W X p r f _ _ h M hm
    let I := h.isoPullback
    have K : IsPullback I.hom r (pullback.snd f b) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact h.isoPullback_hom_snd⟩
    have J := IsPullback.of_hasPullback f b
    exact congrSquare s (Category.id_comp b) h.isoPullback_hom_fst _ h.w q M
      (compose M s J K q (hc g hu (𝟙 S) f M hm) (by
        have := (EtaSlice.groups c s).2.2.2 K
        unfold Good; infer_instance))
  have eq : inv a ≫ b = g := by
    rw [IsIso.inv_comp_eq, H.w, Category.comp_id]
  rw [← eq]
  exact worksComp s n q (worksEtale _ _ _ _) hb

lemma worksTower (hc : Curve s n q) {g : Y ⟶ S} (h : Tower g) : Works s n q g := by
  induction h with
  | et g => exact worksEtale s n q g
  | curve g => exact worksCurve s n q hc g
  | comp _ _ h₁ h₂ => exact worksComp s n q h₁ h₂

open DerivedCategory.Plus GeoVolumeTwo.Etale.Derived.Low

lemma charts (reverse : ∀ {W X Y S U T : Scheme.{u}} {p : W ⟶ X} {r : W ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} {i : U ⟶ Y} [Etale i] {a : T ⟶ X} {b : T ⟶ U}
    (h : IsPullback p r f g) (w : IsPullback a b f (i ≫ g)) (M : AbSheaf X),
    Good s w.w q M → IsIso ((inverseImage AddCommGrpCat.{u} i).map
      ((homologyFunctor _ (q : ℤ)).map ((s.bc h.w).app (one M)))))
    (hc : Curve s n q) : Fixed s n q := by
  intro W X Y S p r f g _ _ _ hu h M hm
  let m := (homologyFunctor _ (q : ℤ)).map ((s.bc h.w).app (one M))
  apply (EtaStalk.isoAb Y m).mpr
  intro K _ _ t
  obtain ⟨U,i,hi,hy,ht⟩ := chart g (t default)
  have sub : Set.range t ⊆ Set.range i := by
    rintro _ ⟨z,rfl⟩
    rwa [Subsingleton.elim z default]
  let z := IsOpenImmersion.lift i t sub
  have hz : z ≫ i = t := IsOpenImmersion.lift_fac _ _ _
  have H := IsPullback.of_hasPullback f (i ≫ g)
  have : IsIso ((inverseImage AddCommGrpCat.{u} i).map m) :=
    reverse h H M (worksTower s n q hc ht hu H M hm)
  rw [← hz]
  exact (NatIso.isIso_map_iff (EtaImages.inverseFiber AddCommGrpCat.{u} i z) m).mp
    (inferInstanceAs (IsIso ((stalkAb z).map ((inverseImage AddCommGrpCat.{u} i).map m))))
end GeoVolumeTwo.ETA06
end

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale Opposite
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace GeoVolumeTwo.ETA06
variable {c : continuousChange.{u}} {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
section
variable (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
    [HasLimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
lemma sky (x : Point X Ω) (F : Sh X A) (U : X.Etale)
    (z : (Scheme.pointSmallEtale x).fiber.obj U) :
    (((Scheme.pointSmallEtale x).skyscraperSheafAdjunction (A := A)).unit.app F).hom.app (op U) ≫
      Pi.π _ z = (Scheme.pointSmallEtale x).toPresheafFiber U z F.obj := by
  let P := Scheme.pointSmallEtale x
  change (P.skyscraperPresheafHomEquiv (𝟙 (P.presheafFiber.obj F.obj))).app (op U) ≫
    Pi.π _ z = _
  erw [P.skyscraperPresheafHomEquiv_app_π, Category.comp_id]

/-- On stalks the adjunction unit acts by pulling back the pointed étale object. -/
lemma germUnit (a : Adjoints A c) (f : X ⟶ Y) (x : Point X Ω) (F : Sh Y A) :
    let P := Scheme.pointSmallEtale x
    let Q := Scheme.pointSmallEtale (x ≫ f)
    let G := (inverseImage A f).obj F
    ∃ i : Q.presheafFiber.obj F.obj ≅ P.presheafFiber.obj G.obj,
    ∀ (U : Y.Etale) (z : Q.fiber.obj U),
    Q.toPresheafFiber U z F.obj ≫ i.hom =
    ((a f).unit.app F).hom.app (op U) ≫ P.toPresheafFiber _ ((EtaImages.fiberIso f x).inv.app U z) G.obj := by
  intro P Q G
  let a₁ := (a f).comp (P.skyscraperSheafAdjunction (A := A))
  let a₂ := Q.skyscraperSheafAdjunction (A := A)
  let e := EtaImages.skyIso A f x
  let i := ((conjugateIsoEquiv a₁ a₂).symm e).app F
  refine ⟨i, fun U z => ?_⟩
  let M := P.presheafFiber.obj G.obj
  let l := (EtaImages.fiberIso f x).inv.app U
  have eq := congrArg (fun m : F ⟶ Q.skyscraperSheaf M =>
    m.hom.app (op U) ≫ Pi.π _ z)
    (unit_conjugateEquiv_symm a₁ a₂ e.hom F)
  have ee : (e.hom.app M).hom.app (op U) = Pi.map' (f := fun _ => M) (g := fun _ => M) l (fun _ => 𝟙 M) := by rfl
  have ee2 : (Q.skyscraperSheafFunctor.map i.hom).hom.app (op U) = Limits.Pi.map (fun _ : Q.fiber.obj U => i.hom) := by rfl
  have comp {D E H : Sh Y A} (b : D ⟶ E) (d : E ⟶ H) : (b ≫ d).hom.app (op U) = b.hom.app (op U) ≫ d.hom.app (op U) := rfl
  conv at eq => lhs; rw [comp]
  conv at eq => rhs; rw [comp]
  erw [ee, ee2] at eq
  have aux : (a₁.unit.app F).hom.app (op U) = ((a f).unit.app F).hom.app (op U) ≫ (P.skyscraperSheafAdjunction.unit.app G).hom.app (op ((change f).obj U)) := by
    simp only [a₁, Adjunction.comp_unit_app]; rfl
  rw [aux] at eq
  erw [Category.assoc, Pi.map'_comp_π, Category.comp_id, Category.assoc, sky,
    Category.assoc, Pi.map_π, ← Category.assoc, sky] at eq
  exact eq.symm
end

abbrev U (X : Scheme.{u}) := sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})
variable (a : Adjoints AddCommGrpCat.{u} c) (b : Adjoints (Type u) c)
def forgetPull (f : X ⟶ Y) : U Y ⋙ inverseImage (Type u) f ⟶
    inverseImage AddCommGrpCat.{u} f ⋙ U X :=
  (mateEquiv (a f) (b f)).symm (𝟙 (direct AddCommGrpCat.{u} c f ⋙ U Y))

lemma forgetIso (f : X ⟶ Y) (F : AbSheaf Y) : IsIso ((forgetPull (c := c) a b f).app F) := by
  apply (EtaStalk.isoSet X ((forgetPull (c := c) a b f).app F)).mpr
  intro Ω _ _ x
  let P := Scheme.pointSmallEtale x
  let Q := Scheme.pointSmallEtale (x ≫ f)
  let L := forget AddCommGrpCat.{u}
  let G := (inverseImage AddCommGrpCat.{u} f).obj F
  let H := (inverseImage (Type u) f).obj ((U Y).obj F)
  let m : H ⟶ (U X).obj G := (forgetPull (c := c) a b f).app F
  obtain ⟨i,hi⟩ := germUnit (c := c) _ a f x F
  obtain ⟨j,hj⟩ := germUnit (c := c) _ b f x ((U Y).obj F)
  let t := (P.presheafFiberCompIso L).app G.obj
  let u := (Q.presheafFiberCompIso L).app F.obj
  have hm : j.hom ≫ (stalkSet x).map m ≫ t.hom = u.hom ≫ L.map i.hom := by
    apply Q.presheafFiber_hom_ext
    intro V z
    let y := (EtaImages.fiberIso f x).inv.app V z
    have h := unit_mateEquiv_symm (G := U Y) (H := U X) (a f) (b f) (𝟙 (direct AddCommGrpCat.{u} c f ⋙ U Y)) F
    erw [NatTrans.id_app, Category.comp_id] at h
    have h' := congrArg (fun k => k.hom.app (op V)) h
    change L.map (((a f).unit.app F).hom.app (op V)) =
      ((b f).unit.app ((U Y).obj F)).hom.app (op V) ≫ m.hom.app (op ((change f).obj V)) at h'
    erw [← Category.assoc, hj, Category.assoc, ← Category.assoc
      (P.toPresheafFiber _ y H.obj), P.toPresheafFiber_naturality, Category.assoc,
      P.toPresheafFiber_presheafFiberCompIso_hom_app, ← Category.assoc, ← h',
      ← L.map_comp, ← hi, L.map_comp, ← Category.assoc,
      Q.toPresheafFiber_presheafFiberCompIso_hom_app]
    rfl
  have hi' : IsIso (j.hom ≫ (stalkSet x).map m ≫ t.hom) := by rw [hm]; infer_instance
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at hi'
  exact hi'
open TwoSquare
lemma ordinary {W S : Scheme.{u}} {p : W ⟶ X} {r : W ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (w : p ≫ f = r ≫ g)
    (h : ∀ F : SetSheaf X, IsIso ((Etale.baseChange (c := c) b w).app F)) :
    IsIso (Etale.baseChange (c := c) a w) := by
  let α := Etale.baseChange (c := c) a w
  let β := Etale.baseChange (c := c) b w
  let i := forgetPull (c := c) a b p
  let j := forgetPull (c := c) a b g
  have E : (α ≫ₕ j) = (i ≫ₕ β) := by
    apply (mateEquiv (a p) (b g)).injective
    unfold α β i j Etale.baseChange forgetPull
    erw [mateEquiv_vcomp (a p) (a g) (b g) α j, mateEquiv_vcomp (a p) (b p) (b g) i β, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    ext F V
    rfl
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  have e := NatTrans.congr_app E F
  simp only [TwoSquare.hComp, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Functor.whiskerLeft_app, Functor.whiskerRight_app] at e
  have hi : IsIso (i.app F) := forgetIso (c := c) a b _ _
  have hj : IsIso (j.app ((direct AddCommGrpCat.{u} c f).obj F)) := forgetIso (c := c) a b _ _
  have hb : IsIso (β.app ((U X).obj F)) := h _
  have hh : IsIso ((U Y).map (α.app F)) := by
    rw [← isIso_comp_left_iff (j.app ((direct AddCommGrpCat.{u} c f).obj F)), e]
    erw [Category.id_comp]
    exact (isIso_comp_left_iff _ _).mpr ((direct (Type u) c r).map_isIso (i.app F))
  exact isIso_of_reflects_iso (α.app F) (U Y)

end GeoVolumeTwo.ETA06
end

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus GeoVolumeTwo.Etale.Derived.Low
open GeoVolumeTwo.EtaSlice
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.ETA06
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {W X Y S : Scheme.{u}}

/-- The degree-zero truncation of derived pushforward is ordinary pushforward. -/
lemma rowZero (f : X ⟶ S) (M : AbSheaf X) :
    IsIso ((homologyFunctor _ 0).map (row s f M)) := by
  let B := (push AddCommGrpCat.{u} c f).obj (one M)
  have : B.IsGE 0 := EtaLowEdge.pushGE s f _ 0 (by infer_instance)
  have := EtaLowEdge.truncIso (row s f M) (EtaLowEdge.rowBij s f M)
  let T := (TStructure.t.triangleLEGT 0).obj B
  have ht := TStructure.t.triangleLEGT_distinguished 0 B
  let H := homologyFunctor (AbSheaf S) 0
  have h₃ : T.obj₃.IsGE 1 := by change ((TStructure.t.truncGT 0).obj B).IsGE (0+1); infer_instance
  have hm : Mono ((H.shift (0 : ℤ)).map T.mor₁) :=
    (H.homologySequence_mono_shift_map_mor₁_iff T ht (-1) 0 rfl).mpr
      ((isZero_homology_of_isGE T.obj₃ 1 (-1) (by decide)).eq_of_src _ _)
  have he : Epi ((H.shift (0 : ℤ)).map T.mor₁) :=
    (H.homologySequence_epi_shift_map_mor₁_iff T ht 0).mpr
      ((isZero_homology_of_isGE T.obj₃ 1 0 (by decide)).eq_of_tgt _ _)
  have hi : IsIso ((homologyFunctor _ 0).map T.mor₁) :=
    isIso_of_mono_of_epi ((H.shift (0 : ℤ)).map T.mor₁)
  rw [← TStructure.t.liftTruncLE_ι (row s f M) 0, Functor.map_comp]
  exact (isIso_comp_left_iff _ _).mpr hi


lemma adjUnitZero {B C : Type (u+1)} [Category.{u+1} B] [Category.{u+1} C]
    [Abelian B] [Abelian C] [EnoughInjectives B] [EnoughInjectives C]
    {L : B ⥤ C} {G : C ⥤ B} [L.Additive] [G.Additive]
    (a : L ⊣ G) (b : derive L ⊣ derive G) (ha : compatible a b) (M : C)
    (hr : IsIso ((homologyFunctor _ 0).map (b.homEquiv _ _
      ((onSingle L ha.1 (G.obj M)).hom ≫ (singleFunctor _ 0).map (a.counit.app M))))) :
    IsIso ((homologyFunctor _ 0).map (G.rightDerivedFunctorPlusUnit.app (stalkComplex M))) := by
  let m : L.mapCochainComplexPlus.obj (stalkComplex (G.obj M)) ⟶ stalkComplex M :=
    (singleMove L _).hom ≫ ObjectProperty.homMk
      ((CochainComplex.singleFunctor _ 0).map (a.counit.app M))
  have eq : (EtaDerived.complexAdj a).homEquiv _ _ m =
      (singleMove G M).inv := by
    rw [Adjunction.homEquiv_unit]
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i = 0
    · subst i
      change a.unit.app _ ≫ G.map
        (((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app _).f 0 ≫
        ((HomologicalComplex.single _ (.up ℤ) 0).map (a.counit.app M)).f 0) =
          ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app M).f 0
      simp [HomologicalComplex.single_map_f_self, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
        HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
      change a.unit.app (G.obj M) ≫ G.map (𝟙 (L.obj (G.obj M))) ≫ G.map (a.counit.app M) ≫ G.map (𝟙 M) = G.map (𝟙 M)
      simp
    · apply IsZero.eq_of_src
      exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
  have E := adjOnComplex a b ha m
  rw [eq] at E
  unfold onSingle at hr
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc] at hr
  unfold m at E
  rw [Q.map_comp] at E
  erw [E, Functor.map_comp, isIso_comp_left_iff] at hr
  exact hr

include s in
lemma unitZero (f : X ⟶ S) (M : AbSheaf X) :
    IsIso ((homologyFunctor _ 0).map
      ((direct AddCommGrpCat.{u} c f).rightDerivedFunctorPlusUnit.app (stalkComplex M))) := by
  have := s.add f
  exact adjUnitZero (s.adj f) (s.derivedAdj f) (s.law f) M (rowZero s f M)
section
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E]
    [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
    {L : B ⥤ C} {M : D ⥤ E} {R : C ⥤ B} {S : E ⥤ D}
    {G : B ⥤ D} {J : C ⥤ E}
    [L.Additive] [M.Additive] [R.Additive] [S.Additive] [G.Additive] [J.Additive]
    (a : L ⊣ R) (b : M ⊣ S) (a' : derive L ⊣ derive R) (b' : derive M ⊣ derive S)
    (ha : compatible a a') (hb : compatible b b')
    (α : R ⋙ G ⟶ J ⋙ S) (α' : derive R ⋙ derive G ⟶ derive J ⋙ derive S)

include ha hb in
lemma mateZero
    (hs : ∀ K : CochainComplex.Plus C,
      G.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj K) ≫
      (derive G).map (R.rightDerivedFunctorPlusUnit.app K) ≫ α'.app (Q.obj K) =
      Q.map (α.mapCochainComplexPlus.app K) ≫
        S.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
        (derive S).map (J.rightDerivedFunctorPlusUnit.app K))
    (K : CochainComplex.Plus B)
    (ord : IsIso ((mateEquiv a b).symm α))
    (hz : IsIso ((homologyFunctor E 0).map ((derive M).map (G.rightDerivedFunctorPlusUnit.app K))))
    (hr : IsIso ((homologyFunctor E 0).map (J.rightDerivedFunctorPlusUnit.app
      (L.mapCochainComplexPlus.obj K)))) :
    IsIso ((homologyFunctor E 0).map (((mateEquiv a' b').symm α').app (Q.obj K))) := by
  have := ha.1
  have := hb.1
  let β := (mateEquiv a b).symm α
  have hbK : IsIso (β.mapCochainComplexPlus.app K) := by
    have : IsIso β := ord
    refine ⟨(inv β).mapCochainComplexPlus.app K, ?_, ?_⟩ <;>
      rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp] <;>
      simp only [IsIso.hom_inv_id, IsIso.inv_hom_id, NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
  unfold β at hbK
  have e := derivedMate_unit a b a' b' ha hb α α' hs K
  let H := homologyFunctor E 0
  change IsIso (H.map _)
  rw [← isIso_comp_left_iff (H.map ((derive M).map (G.rightDerivedFunctorPlusUnit.app K))),
    ← H.map_comp, e]
  simp only [Functor.map_comp]
  infer_instance
end

lemma derivedZero {p : W ⟶ X} {r : W ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (w : p ≫ f = r ≫ g) (M : AbSheaf X)
    (ord : IsIso (Etale.baseChange (c := c) s.adj w)) :
    IsIso ((homologyFunctor _ 0).map ((s.bc w).app (one M))) := by
  have := s.add p
  have := s.add g
  have := s.compIso p f _ rfl
  let K := stalkComplex M
  let H := homologyFunctor (AbSheaf Y) 0
  let L := inverseImage AddCommGrpCat.{u} p
  let J := direct AddCommGrpCat.{u} c r
  let G := direct AddCommGrpCat.{u} c f
  have hz : IsIso (H.map ((s.pull g).map (G.rightDerivedFunctorPlusUnit.app K))) := by
    apply (NatIso.isIso_map_iff (pullIso _ c s g 0) _).mpr
    have := unitZero s f M
    exact (inverseImage AddCommGrpCat.{u} g).map_isIso _
  have hr : IsIso (H.map (J.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj K))) :=
    (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight J.rightDerivedFunctorPlusUnit H)
      (singleMove L M)).mpr (unitZero s r (L.obj M))
  exact mateZero (s.adj p) (s.adj g) (s.derivedAdj p) (s.derivedAdj g)
    (s.law p) (s.law g)
    ((directComp AddCommGrpCat.{u} c p f _ rfl).hom ≫
      (directComp AddCommGrpCat.{u} c r g _ w).inv)
    ((s.comp p f _ rfl).hom ≫ (s.comp r g _ w).inv)
    (squareLaw (directComp AddCommGrpCat.{u} c p f _ rfl)
      (directComp AddCommGrpCat.{u} c r g _ w)) K ord hz hr


theorem result : Specs.GeoVolumeTwo.ETA06.result.{u} := by
  apply reduction ETA01.filtered
  intro c s n q hn
  refine induction s ETAA10.result ?_ ?_ ?_ n q hn
  · intro n _ W X Y S p r f g _ _ _ _ h M _
    let b : Adjoints (Type u) c := EtaImages.adjoints (Type u) c
    exact derivedZero s h.w M (ordinary (c := c) s.adj b h.w
      (fun F => ETAA12.comparison (c := c) b h F))
  · intro q hq
    refine fieldOfVanishing s q hq EtaSmoothField.vanishing
      (fun p d => EtaSmoothField.constantIso c s p d) ?_ ?_
    · intro W W' X Y S p r p' r' f g h h' M hm
      exact ETAA10.changeVertex s h h' M q hm
    · intro V S U T W p b g j M _ bad
      exact ETAA10.liftBase s p b g j q M EtaIntegral.groups bad
  · intro n q _ _ hc
    refine charts s n q ?_ hc
    intro W X Y S U T p r f g i _ a b h w M hw
    exact EtaSurvival.reverseOuter s q f h w M hw
end GeoVolumeTwo.ETA06
end
