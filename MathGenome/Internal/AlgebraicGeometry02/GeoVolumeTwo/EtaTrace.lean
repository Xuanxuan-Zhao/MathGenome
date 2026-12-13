import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTrace
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCurveUnits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveDegree
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaKummer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicJac
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD03
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GeometricIntegrality
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch
import Batteries.Tactic.OpenPrivate

/-!
# The degree trace for an étale curve

The trace descends the integral degree along the actual Kummer boundary.
The only use of a generator of roots of unity is in the vanishing theorem.
For comparison see Stacks Project, Étale Cohomology, §59.69, tag 03RN.
-/

open AlgebraicGeometry CategoryTheory Limits DerivedCategory.Plus Pretriangulated
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Trace
open SchemeFoundations.LineBundleSpecs (IsLineBundle)
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
namespace GeoVolumeTwo.EtaTrace
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
  {d : rootsDescent.{u}} {l : ℕ}
/-- Two presentations with the same kernel. -/
lemma descend {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f)
    (ker : ∀ x, f x = 0 ↔ ∃ y, l • y = x) (g : A →+ ℤ) (hg : Function.Surjective g)
    (div : ∀ x, g x = 0 → ∃ y, l • y = x) :
    ∃ t : B ≃+ ZMod l, ∀ x, t (f x) = (g x : ZMod l) := by
  have eq (x : A) : (g x : ZMod l) = 0 ↔ f x = 0 := by
    rw [ker, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨n,hn⟩
      obtain ⟨z,rfl⟩ := hg n
      obtain ⟨y,hy⟩ := div (x - l • z) (by simp [hn])
      exact ⟨y+z, by rw [smul_add,hy,sub_add_cancel]⟩
    · rintro ⟨y,rfl⟩
      exact ⟨g y, by simp⟩
  have sur := hf
  choose r hr using sur
  have law (b : B) (x : A) (hx : f x = b) : (g (r b) : ZMod l) = g x := by
    rw [← sub_eq_zero, ← Int.cast_sub, ← map_sub, eq, map_sub, hr, hx, sub_self]
  let t : B →+ ZMod l := AddMonoidHom.mk'
    (fun b => (g (r b) : ZMod l)) (fun a b => by
      simpa only [map_add, Int.cast_add] using law (a+b) (r a + r b) (by simp [hr]))
  have ht (x : A) : t (f x) = g x := law _ _ rfl
  refine ⟨AddEquiv.ofBijective t ⟨?_,?_⟩,ht⟩
  · intro a b h
    obtain ⟨x,rfl⟩ := hf a
    obtain ⟨y,rfl⟩ := hf b
    rw [ht,ht] at h
    rw [← sub_eq_zero, ← map_sub, ← eq, map_sub, Int.cast_sub,h,sub_self]
  · intro a
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨x,rfl⟩ := hg n
    exact ⟨_,ht x⟩

omit [IsAlgClosed k] in
lemma seqExact (d : rootsDescent.{u}) (p : X ⟶ Spec (.of k))
    (hl : l.Prime) (hu : IsUnit (l : k)) :
    ∃ w, (Sequence d X l w).ShortExact := by
  let i := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  obtain ⟨he,w,⟨h⟩⟩ := EtaKummer.exactSequence d X l hl.pos
    (by simpa using hu.map i)
  exact ⟨w, ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ h)
    (mono_of_isLimit_fork h) he⟩

lemma power_eq : kummerPower d X l = l • 𝟙 (Gm d X) := by
  ext U x
  rfl

lemma boundaryExact {w : kummerIn d X l ≫ kummerPower d X l = 0}
    (h : (Sequence d X l w).ShortExact)
    (hz : IsZero ((H AddCommGrpCat.{u} X 2).obj (Gm d X))) :
    Function.Surjective (boundary d X l h) ∧
    ∀ x, boundary d X l h x = 0 ↔ ∃ y : H1 (Gm d X), l • y = x := by
  have t := (RGamma AddCommGrpCat.{u} X).map_distinguished _ ((EtaDerived.exactness.{u,u+1} _).1 h)
  let F := homologyFunctor AddCommGrpCat.{u} 0
  constructor
  · apply (AddCommGrpCat.epi_iff_surjective _).mp
    exact (F.homologySequence_exact₁ _ t 1 2 rfl).epi_f_iff.mpr (hz.eq_of_tgt _ _)
  · have e := F.homologySequence_exact₃ _ t 1 2 rfl
    have m : (H AddCommGrpCat.{u} X 1).map (kummerPower d X l) = l • 𝟙 _ := by
      rw [power_eq, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    have hem (y : H1 (Gm d X)) :
        (H AddCommGrpCat.{u} X 1).map (kummerPower d X l) y = l • y := by rw [m]; rfl
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (ShortComplex.ab_exact_iff _).mp e x hx
      exact ⟨y,(hem y).symm.trans hy⟩
    · rintro ⟨y,rfl⟩
      rw [← hem]
      exact (fun {S : ShortComplex AddCommGrpCat.{u}} (_ : S.Exact) (z : S.X₁) =>
        show S.g (S.f z) = 0 from ConcreteCategory.congr_hom S.zero z) e y

lemma higherZero (d : rootsDescent.{u}) (p : X ⟶ Spec (.of k))
    (hl : l.Prime) (hu : IsUnit (l : k))
    (hz : ∀ q : ℕ, 2 ≤ q → IsZero ((H AddCommGrpCat.{u} X q).obj (Gm d X)))
    (q : ℕ) (hq : 2 < q) :
    IsZero ((H AddCommGrpCat.{u} X q).obj (rootsSheaf d X l)) ∧
    IsZero ((H AddCommGrpCat.{u} X q).obj
      ((constantAb X).obj (AddCommGrpCat.of (cyclicCoefficients X l)))) := by
  obtain ⟨w,h⟩ := seqExact d p hl hu
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  have t := (RGamma AddCommGrpCat.{u} X).map_distinguished _ ((EtaDerived.exactness.{u,u+1} _).1 h)
  have e := (homologyFunctor AddCommGrpCat.{u} 0).homologySequence_exact₁ _ t n ((n+1 : ℕ) : ℤ) rfl
  have z : IsZero ((H AddCommGrpCat.{u} X (n+1)).obj (rootsSheaf d X l)) :=
    e.isZero_of_both_isZero (hz n (by omega)) (hz _ (by omega))
  have : NeZero (l : k) := ⟨hu.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k l
  obtain ⟨i,-⟩ := EtaKummer.trivialization d k l hl.pos hu ζ hζ X
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  exact ⟨z,z.of_iso ((H AddCommGrpCat.{u} X (n+1)).mapIso i)⟩
section
open Low
attribute [local instance] EtaLowEdge.fullOne EtaLowEdge.faithfulOne
lemma cancel_one {C : Type (u+1)} [Category.{u+1} C] [Abelian C]
    {M N P : C} (a : M ⟶ N) [Epi a] (v v' : one N ⟶ one P)
    (h : (singleFunctor _ 0).map a ≫ v = (singleFunctor _ 0).map a ≫ v') : v = v' := by
  let e := (Functor.FullyFaithful.ofFullyFaithful (singleFunctor C 0)).homEquiv (X := N) (Y := P)
  obtain ⟨i,rfl⟩ := e.surjective v
  obtain ⟨j,rfl⟩ := e.surjective v'
  change (singleFunctor C 0).map a ≫ (singleFunctor C 0).map i =
    (singleFunctor C 0).map a ≫ (singleFunctor C 0).map j at h
  rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp] at h
  exact congrArg e ((cancel_epi a).mp ((singleFunctor C 0).map_injective h))

lemma delta_push {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D]
    [Abelian C] [Abelian D]
    (G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus AddCommGrpCat.{u})
    (R : DerivedCategory.Plus D ⥤ DerivedCategory.Plus C)
    (J : DerivedCategory.Plus D ⥤ DerivedCategory.Plus AddCommGrpCat.{u})
    [G.CommShift ℤ] [R.CommShift ℤ] [J.CommShift ℤ]
    (i : J ≅ R ⋙ G) (hi : NatTrans.CommShift i.hom ℤ)
    {T : Triangle (DerivedCategory.Plus C)} {U : Triangle (DerivedCategory.Plus D)}
    (φ : T ⟶ R.mapTriangle.obj U) :
    (homologyFunctor AddCommGrpCat.{u} 1).map (G.map φ.hom₃ ≫ i.inv.app U.obj₃) ≫
      (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ (J.mapTriangle.obj U) 1 2 rfl =
    (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ (G.mapTriangle.obj T) 1 2 rfl ≫
      (homologyFunctor AddCommGrpCat.{u} 2).map (G.map φ.hom₁ ≫ i.inv.app U.obj₁) := by
  let ψ := G.mapTriangle.map φ ≫
    (CategoryTheory.Functor.mapTriangleCompIso R G).inv.app U ≫
    (CategoryTheory.Functor.mapTriangleIso i).inv.app U
  have e := (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ_naturality ψ 1 2 rfl
  have a : ψ.hom₁ = G.map φ.hom₁ ≫ i.inv.app U.obj₁ := by
    change G.map φ.hom₁ ≫ 𝟙 _ ≫ i.inv.app U.obj₁ = _
    rw [Category.id_comp]
  have b : ψ.hom₃ = G.map φ.hom₃ ≫ i.inv.app U.obj₃ := by
    change G.map φ.hom₃ ≫ 𝟙 _ ≫ i.inv.app U.obj₃ = _
    rw [Category.id_comp]
  rw [a,b] at e
  exact e
variable {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y)

def up (d : rootsDescent.{u}) (l : ℕ) :
    one (rootsSheaf d Y l) ⟶ (push AddCommGrpCat c f).obj (one (rootsSheaf d X l)) :=
  (singleFunctor _ 0).map (rootsDirect d c f l) ≫ row s f _

lemma up_eq (d : rootsDescent.{u}) (l : ℕ) :
    up s f d l = (s.derivedAdj f).homEquiv _ _
      ((pullOne s f _).hom ≫ (singleFunctor _ 0).map (rootsPull d (c := c) s.adj f l)) := by
  have := s.add f
  unfold up row pullOne rootsPull
  rw [← Adjunction.homEquiv_naturality_left, ← Category.assoc, EtaLowEdge.oneNat,
    Category.assoc, ← CategoryTheory.Functor.map_comp]
  rfl

lemma up_comm {m n : ℕ} (a : rootsSheaf d Y m ⟶ rootsSheaf d Y n)
    (b : rootsSheaf d X m ⟶ rootsSheaf d X n)
    (w : a ≫ rootsDirect d c f n = rootsDirect d c f m ≫ (direct AddCommGrpCat c f).map b) :
    (singleFunctor _ 0).map a ≫ up s f d n =
      up s f d m ≫ (push AddCommGrpCat c f).map ((singleFunctor _ 0).map b) := by
  unfold up
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,w,CategoryTheory.Functor.map_comp,
    Category.assoc,EtaLowEdge.rowNat,Category.assoc]

/- Maps to a derived pushforward of a sheaf are detected on the ordinary
    direct image when the source is also concentrated in degree zero. -/
include s in
lemma cancel_single {M N : AbSheaf Y} {P : AbSheaf X} (a : M ⟶ N) [Epi a]
    (b b' : one N ⟶ (push AddCommGrpCat c f).obj (one P))
    (eq : (singleFunctor _ 0).map a ≫ b = (singleFunctor _ 0).map a ≫ b') : b = b' := by
  obtain ⟨v,rfl⟩ := (EtaLowEdge.rowBij s f P N).2 b
  obtain ⟨v',rfl⟩ := (EtaLowEdge.rowBij s f P N).2 b'
  dsimp only at eq ⊢
  rw [← Category.assoc, ← Category.assoc] at eq
  have z := (EtaLowEdge.rowBij s f P M).1 eq
  congr 1
  exact cancel_one a v v' z

/-- Complete the first Kummer square, then use the epimorphism in the heart
    to identify the third component uniquely. -/
lemma triangles {w : kummerIn d Y l ≫ kummerPower d Y l = 0}
    {w' : kummerIn d X l ≫ kummerPower d X l = 0}
    (h : (Sequence d Y l w).ShortExact) (h' : (Sequence d X l w').ShortExact) :
    ∃ φ : triangle h ⟶ (push AddCommGrpCat c f).mapTriangle.obj (triangle h'),
      φ.hom₁ = up s f d l ∧ φ.hom₃ = up s f d 0 := by
  have a := up_comm s f (kummerIn d Y l) (kummerIn d X l) (by ext U x; rfl)
  have b := up_comm s f (kummerPower d Y l) (kummerPower d X l) (by
    rw [power_eq,power_eq,Functor.map_nsmul,CategoryTheory.Functor.map_id]
    simp)
  have ht := (EtaDerived.exactness.{u,u+1} _).1 h
  have ht' := (push AddCommGrpCat c f).map_distinguished _ ((EtaDerived.exactness.{u,u+1} _).1 h')
  obtain ⟨v,hv,hw⟩ := complete_distinguished_triangle_morphism _ _ ht ht' _ _ a
  have : Epi (kummerPower d Y l) := h.epi_g
  exact ⟨⟨_,_,v,a,hv,hw⟩,rfl,cancel_single s f (kummerPower d Y l) _ _ (hv.trans b.symm)⟩

lemma boundary_pull (hf : IsIso (Derived.comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))
    {w : kummerIn d Y l ≫ kummerPower d Y l = 0}
    {w' : kummerIn d X l ≫ kummerPower d X l = 0}
    (h : (Sequence d Y l w).ShortExact) (h' : (Sequence d X l w').ShortExact) :
    Slice.pullCohomology s f hf (rootsPull d (c := c) s.adj f 0) 1 ≫ boundary d X l h' =
    boundary d Y l h ≫ Slice.pullCohomology s f hf (rootsPull d (c := c) s.adj f l) 2 := by
  obtain ⟨φ,a,b⟩ := triangles s f h h'
  let G := RGamma AddCommGrpCat.{u} Y
  let R := push AddCommGrpCat.{u} c f
  let i := Slice.sectionsIso AddCommGrpCat.{u} c f
  have := s.inj f
  have eq := delta_push G R (RGamma AddCommGrpCat.{u} X) (asIso (Derived.comparison i))
    (EtaDerived.compIso i).2 φ
  rw [a,b,up_eq,up_eq,asIso_inv,NatIso.isIso_inv_app,NatIso.isIso_inv_app] at eq
  exact eq
end
open SchemeFoundations.LineBundles (pullbackPicClass pullbackPicClass_comp pullbackPicClass_id
  pullbackPic tensorLineBundle pullbackLineBundle)
open Specs.GeoVolumeTwo.PicOpen (Hyp)
open Specs.GeoVolumeTwo.PicCurve (OfDegree)
open Rigid
open MonoidalCategory MonObj GrpObj
open scoped CategoryTheory.Obj

lemma geometry (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] [ConnectedSpace X]
    (hd : topologicalKrullDim X = 1) : IsIntegralCurve p ∧ Hyp (Over.mk p) := by
  obtain ⟨hi,_,_,n,j,hj⟩ := CurveModel.smoothConnected p hd
  have hc : IsIntegralCurve p := ⟨hi,inferInstance,inferInstance,hd⟩
  have curve : IsCurve p := by
    refine ⟨inferInstance,inferInstance,?_⟩
    have dim := (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
    simp only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff, forall_eq, dim, hd]
  refine ⟨hc,curve, ‹Smooth p›,
    ⟨n,j.left,hj,Over.w j⟩,?_⟩
  change GeometricallyIntegral p
  apply (SchemeFoundations.GeometricIntegrality.geometricallyIntegral_iff_isIntegral_algebraicClosure k X p).mpr
  let e := IsAlgClosure.equiv k k (AlgebraicClosure k)
  have he : e.toRingEquiv.toRingHom = algebraMap k (AlgebraicClosure k) := by
    ext a
    simpa using e.commutes a
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) := by
    rw [← he]
    have : IsIso (CommRingCat.ofHom e.toRingEquiv.toRingHom) :=
      e.toRingEquiv.toCommRingCatIso.isIso_hom
    infer_instance
  let f := pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  have : IsIso f := (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  exact IsIntegral.of_isIso (inv f)

section
variable {C : SchemeOverRing k}
abbrev base (k : Type u) [Field k] : SchemeOverRing k := Over.mk (𝟙 _)
lemma marked (C : SchemeOverRing k) [Nonempty C.left] [LocallyOfFiniteType C.hom] :
    Nonempty (base k ⟶ C) := by
  have := LocallyOfFiniteType.jacobsonSpace C.hom
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := C.left))
    isOpen_univ.isLocallyClosed
  exact ⟨Over.homMk (pointOfClosedPoint C.hom x hx) (pointOfClosedPoint_comp C.hom x hx)⟩

lemma liftPoint {J : SchemeOverRing k} [GrpObj J] (f : J ⟶ J)
    [Surjective f.left] [Etale f.left] (a : base k ⟶ J) :
    ∃ b : base k ⟶ J, b ≫ f = a := by
  obtain ⟨x,hx⟩ := f.left.surjective (a.left (default : Spec (.of k)))
  obtain ⟨b,hb,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f.left (Ω := k) a.left x hx
  have h : b ≫ J.hom = 𝟙 _ := by
    rw [← Over.w f, ← Category.assoc, hb,Over.w a]
    rfl
  exact ⟨Over.homMk b h,by ext1; exact hb⟩

/-- Use the rigidified Picard scheme on the identity test scheme. The first
    projection is an isomorphism, so forgetting the frame recovers the original class. -/
lemma divisible [IsProper C.hom] (hc : Hyp C) (e : base k ⟶ C)
    (hl : l.Prime) (hu : IsUnit (l : k)) (L : LineBundle C.left)
    (hd : lineBundleDegree C.hom L = 0) :
    ∃ y : Pic C.left, y ^ l = picClass L := by
  obtain ⟨P,pg,R,mul,_,_,J,jg,j,hm,hj,_,_,av,_⟩ := PicJac.jacobian hc e
  have : IsIso (base k).hom := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  let r := pullback.fst C.hom (base k).hom
  have : IsIso r := (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  let a := lineClass e (base k) (pullbackLineBundle r L)
  have ha : PicFunctor.forgetFrame a = pullbackPicClass r (picClass L) := by
    unfold a
    rw [PicFunctor.forget_lineClass,PicOpen.fieldTrivial (F := k) (pullbackPicClass (mark e (base k)) _),inv_one,
      show pullbackPicClass (proj C (base k)) 1 = 1 from map_one (pullbackPic _),_root_.mul_one]
    rfl
  let z := (R.classify (base k)).symm a
  have hz : R.classify (base k) z = a := Equiv.apply_symm_apply _ _
  have hdeg : OfDegree (R.classify (base k) z) 0 := by
    rw [hz,PicJac.degree_test]
    intro K _ _ _ x
    rw [PicFunctor.forget_pull,ha,← pullbackPicClass_comp]
    have hw : testMap C x ≫ r = pullback.fst C.hom (PicJac.pt k K).hom :=
      pullback.lift_fst _ _ _
    rw [hw]
    exact (CurveDegree.fieldExtension (K := K) C.hom L
      (pullbackLineBundle (pullback.fst C.hom (PicJac.pt k K).hom) L).property).trans hd
  obtain ⟨v,hv⟩ := (hj.2.2.2.2 _ z).mp hdeg
  obtain ⟨_,hs,_,het⟩ := MOD03.multiplication J av _ hj.2.2.2.1 l hl.pos
  have : Etale (intMultiplication J l).left := het.mpr (Or.inr hu)
  obtain ⟨b,hb⟩ := liftPoint (intMultiplication J l) v
  rw [intMultiplication, GrpObj.comp_zpow, Category.comp_id, zpow_natCast] at hb
  let F : (base k ⟶ P) →* Pic (space C (base k)) :=
    MonoidHom.mk' (fun t => PicFunctor.forgetFrame (R.classify _ t))
      (fun x y => by rw [mul,PicFunctor.forget_product])
  refine ⟨pullbackPic (inv r) (F (b ≫ j)),?_⟩
  rw [← map_pow,← map_pow,← MonObj.pow_comp,hb,hv]
  change pullbackPicClass (inv r) (PicFunctor.forgetFrame (R.classify _ z)) = _
  rw [hz,ha,← pullbackPicClass_comp,IsIso.inv_hom_id,pullbackPicClass_id]
end

open private euler_congr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch

def degree (p : X ⟶ Spec (.of k)) : Pic X → ℤ :=
  Quotient.lift (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (lineBundleDegree p) (by
      rintro M N ⟨i⟩
      exact congrArg (fun z : ℤ => z - _) (euler_congr p i))

lemma rep (x : Pic X) : ∃ L : LineBundle X, picClass L = x :=
  Quotient.exists_rep (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) x

variable (e : ∀ X : Scheme.{u}, Pic X ≃ H1 (Gm d X))
    (add : ∀ X (L K : LineBundle X) (h : IsLineBundle (tensor L.val K.val)),
      e X (picClass ⟨tensor L.val K.val, h⟩) = e X (picClass L) + e X (picClass K))
include add in
lemma makeTrace (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hc : IsIntegralCurve p) (hyp : Hyp (Over.mk p))
    (hl : l.Prime) (hu : IsUnit (l : k)) :
    ∃ t : Eqv d X l, Normalized d X l e p t := by
  have hi := hc.1
  have : Nonempty (Over.mk p).left := inferInstanceAs (Nonempty X)
  have : LocallyOfFiniteType (Over.mk p).hom := hc.2.1
  have : IsProper (Over.mk p).hom := ‹IsProper p›
  obtain ⟨a⟩ := marked (Over.mk p)
  have he (x y : Pic X) : e X (x*y) = e X x + e X y := by
    obtain ⟨L,rfl⟩ := rep x
    obtain ⟨M,rfl⟩ := rep y
    exact add X L M (tensorLineBundle L M).property
  have hp (x : Pic X) (n : ℕ) : e X (x^n) = n • e X x := by
    induction n with
    | zero =>
      rw [pow_zero,zero_smul]
      exact add_left_cancel ((he 1 1).symm.trans (by rw [_root_.one_mul,add_zero]))
    | succ n ih => rw [pow_succ,he,ih,add_smul,one_smul]
  let g : H1 (Gm d X) →+ ℤ := AddMonoidHom.mk' (fun x => degree p ((e X).symm x)) (by
    intro x y
    obtain ⟨u,rfl⟩ := (e X).surjective x
    obtain ⟨v,rfl⟩ := (e X).surjective y
    rw [← he,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    obtain ⟨L,rfl⟩ := rep u
    obtain ⟨M,rfl⟩ := rep v
    exact CurveDegree.additive p hc L M (tensorLineBundle L M).property)
  have norm (L : LineBundle X) : g (e X (picClass L)) = lineBundleDegree p L := by
    change degree p ((e X).symm _) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have sur : Function.Surjective g := by
    intro n
    obtain ⟨L,hL⟩ := PicJac.markedTwist hyp a n
    exact ⟨_,(norm L).trans hL⟩
  have div (x : H1 (Gm d X)) (hx : g x = 0) : ∃ y, l • y = x := by
    obtain ⟨z,rfl⟩ := (e X).surjective x
    obtain ⟨L,rfl⟩ := rep z
    rw [norm] at hx
    obtain ⟨y,hy⟩ := divisible hyp a hl hu L hx
    exact ⟨e X y, by rw [← hp,hy]⟩
  obtain ⟨w,h⟩ := seqExact d p hl hu
  have hz := (EtaCurveUnits.vanishing d EtaDerived.systems.1 p hc).2
  obtain ⟨hs,hk⟩ := boundaryExact h (hz 2 le_rfl)
  obtain ⟨t,ht⟩ := descend (boundary d X l h).hom hs hk g sur div
  refine ⟨t,w,h,hs,hk,fun L => (ht (e X (picClass L))).trans ?_⟩
  rw [norm]

theorem result : Specs.GeoVolumeTwo.EtaTrace.result.{u} := by
  intro d
  obtain ⟨E,cl,sur,bases,cech,mul,nat,_⟩ := EtaPic.comparison d
  refine ⟨E,cl,sur,bases,cech,mul,?_⟩
  intro k _ _ X p _ _ _ hd
  obtain ⟨hc,hyp⟩ := geometry p hd
  refine ⟨hc.1,hyp.2.2.1,?_⟩
  intro l hl hu
  have hz := (EtaCurveUnits.vanishing d EtaDerived.systems.1 p hc).2
  obtain ⟨t,ht⟩ := makeTrace E mul p hc hyp hl hu
  refine ⟨higherZero d p hl hu hz,t,ht,?_⟩
  intro K _ _ _
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let f := pullback.fst p g
  let q := pullback.snd p g
  have hc' : IsIntegralCurve (k := K) q := PicJac.integralCurve (K := K) hyp
  have hI := hc'.1
  have hyp' := (geometry (k := K) q hc'.2.2.2).2
  have hu' : IsUnit (l : K) := by simpa using hu.map (algebraMap k K)
  obtain ⟨t',ht'⟩ := makeTrace E mul q hc' hyp' hl hu'
  refine ⟨t',ht',?_⟩
  intro c s hf x
  obtain ⟨w,h,onto,_,norm⟩ := ht
  obtain ⟨w',h',_,_,norm'⟩ := ht'
  obtain ⟨z,rfl⟩ := onto x
  obtain ⟨y,rfl⟩ := (E X).surjective z
  obtain ⟨L,rfl⟩ := rep y
  let M := pullbackLineBundle f L
  have eq := ConcreteCategory.congr_hom (boundary_pull s f hf h h') (E X (picClass L))
  simp only [AddCommGrpCat.comp_apply] at eq
  rw [← eq,nat s f hf L M.property,norm',norm]
  exact congrArg (fun n : ℤ => (n : ZMod l)) (CurveDegree.fieldExtension (K := K) p L M.property)

end GeoVolumeTwo.EtaTrace
