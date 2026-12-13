import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DoubleEquation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SurfaceModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA12
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ArcDrop
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GlobalSteps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DoubleRoots
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IntersectionEulerCompletion

universe u

/-! ### Globalization, finite branching and the formal arc obstruction -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)
open GeoVolumeTwo.FormalArc GeoVolumeTwo.DoubleEquation
open private fromSpecStalk_flat isIso_stalkMap_of_flat_preimmersion
  isIso_stalkMap_of_restrict pointIdeal_support pointIdeal_affine_prime
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private avoid from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GlobalSteps

namespace GeoVolumeTwo.SURA12
set_option maxHeartbeats 800000

theorem fixedCoordinate {k : Type u} [Field k] (B : Branch k)
    (hn : ∀ n, IsNoetherianRing (B.R n)) (hi : IsIntegrallyClosed (B.R 0))
    (hd : ∀ n, ringKrullDim (B.R n) = 2)
    (F : MvPowerSeries (Fin 3) k →+* B.R 0)
    (hc : ∀ a, F (MvPowerSeries.C a) = B.c 0 a)
    (ht : F (MvPowerSeries.X 0) = B.t 0) :
    ∃ n, IsRegularLocalRing (B.R n) := by
  obtain ⟨φ,hφ,_⟩ := (FormalArc.tower k B).2.2
  obtain ⟨n,_,hr⟩ := ArcDrop.regularStage k B hn hi hd φ hφ (FormalArc.surj B F hc ht φ hφ)
  exact ⟨n,hr⟩

variable {X Y Z W : Scheme.{u}} {z : X}

theorem SingularChain.sequence [IsIntegral X] {f : Y ⟶ X} {n}
    (h : SingularChain X z Y f n) : PointSequence X {z} false Y f n := by
  induction h with
  | nil => exact ⟨_, .nil false⟩
  | step prev p hc he _ ih =>
    obtain ⟨_,c⟩ := ih
    exact ⟨_,c.ordinary p hc he⟩

def Bad (Y : Scheme.{u}) (p : Y) := ¬ IsRegularLocalRing (Y.presheaf.stalk p)

def Model (A : CommRingCat.{u}) [IsLocalRing A] (Y : Scheme.{u}) (p : Y) : Prop :=
  ∃ j : Spec A ⟶ Y, Flat j ∧ IsPreimmersion j ∧ j (closedPoint A) = p

/-- Keep track of the remaining singularities under a partial resolution. -/
structure Residual (g : Z ⟶ Y) (S : Set Y) : Prop where
  desc : ∀ q, Bad Z q → Bad Y (g q) ∧ g q ∉ S
  unique : ∀ q, Bad Z q → ∀ r, g r = g q → r = q
  lift : ∀ q, Bad Z q → ∀ (A : CommRingCat.{u}) [IsLocalRing A],
    Model A Y (g q) → Model A Z q

def Clear (A : CommRingCat.{u}) [IsLocalRing A] : Prop :=
  ∀ {X Y : Scheme.{u}} {z : X} {f : Y ⟶ X} {n}, SingularChain X z Y f n →
    ∀ p : Y, IsClosed ({p} : Set Y) → f p = z → Bad Y p → Model A Y p →
      ∃ (Z : Scheme.{u}) (g : Z ⟶ Y) (m : ℕ), SingularChain X z Z (g ≫ f) m ∧
        Residual g {p}

lemma Residual.closed {g : Z ⟶ Y} {S : Set Y} (h : Residual g S) (q : Z)
    (hq : Bad Z q) (hc : IsClosed ({g q} : Set Y)) : IsClosed ({q} : Set Z) := by
  have he : g ⁻¹' {g q} = {q} := Set.ext fun r => ⟨h.unique q hq r, fun e => congrArg g e⟩
  rw [← he]
  exact hc.preimage g.continuous

/-- Clear finitely many singularities, retaining the local models at every remaining singular point. -/
lemma finiteClear {Y : Scheme.{u}} {f : Y ⟶ X} {n} (c : SingularChain X z Y f n)
    (S : Set Y) (hs : S.Finite) (hb : ∀ p ∈ S, Bad Y p)
    (hc : ∀ p ∈ S, IsClosed ({p} : Set Y)) (he : ∀ p ∈ S, f p = z)
    (hm : ∀ p ∈ S, ∃ (A : CommRingCat.{u}) (_ : IsLocalRing A), Clear A ∧ Model A Y p) :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ Y) (m : ℕ), SingularChain X z Z (g ≫ f) m ∧
      Residual g S := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨A,hA,ha,hj⟩ := hm p hp
    obtain ⟨T,g,m,d,r⟩ := ha c p (hc p hp) (he p hp) (hb p hp) hj
    let D := {q : T | Bad T q ∧ g q ∈ S}
    have maps : Set.MapsTo g D (S \ {p}) := fun q hq => ⟨hq.2, (r.desc q hq.1).2⟩
    have inj : Set.InjOn g D := fun a _ b h e => r.unique b h.1 a e
    have hf := Set.Finite.of_injOn maps inj (hs.sdiff)
    have lt : D.ncard < S.ncard :=
      lt_of_le_of_lt (Set.ncard_le_ncard_of_injOn g maps inj (hs.sdiff))
        (Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun sub => (sub hp).2 rfl⟩ hs)
    have models : ∀ q ∈ D, ∃ (R : CommRingCat.{u}) (_ : IsLocalRing R),
        Clear R ∧ Model R T q := by
      intro q hq
      obtain ⟨R,hR,a,b⟩ := hm _ hq.2
      exact ⟨R,hR,a,r.lift q hq.1 R b⟩
    obtain ⟨W,i,k,e,t⟩ := finiteClear d D hf (fun _ h => h.1)
      (fun q h => r.closed q h.1 (hc _ h.2)) (fun _ h => he _ h.2) models
    refine ⟨W,i ≫ g,k,by rwa [Category.assoc],?_,?_,?_⟩
    · intro w hw
      obtain ⟨b,a⟩ := t.desc w hw
      exact ⟨(r.desc _ b).1, fun hh => a ⟨b,hh⟩⟩
    · intro w hw v hv
      exact t.unique w hw v (r.unique _ (t.desc w hw).1 _ hv)
    · intro w hw R _ l
      exact t.lift w hw R (r.lift _ (t.desc w hw).1 R l)
  · refine ⟨Y,𝟙 Y,n,by rwa [Category.id_comp],fun q hq => ⟨hq, fun h' => h ⟨_,h'⟩⟩,
      fun _ _ _ e => e, fun _ _ _ _ e => e⟩
termination_by S.ncard

lemma center_eq (A : CommRingCat.{u}) [IsLocalRing A] :
    pointIdeal (Spec A) (closedPoint A) = RationalSections.center A := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  let U : (Spec A).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let x : U.1 := ⟨closedPoint A,trivial⟩
  have e := U.2.fromSpec_primeIdealOf x
  change (isAffineOpen_top (Spec A)).fromSpec (U.2.primeIdealOf x) = closedPoint A at e
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e
  have eq := congrArg PrimeSpectrum.asIdeal e
  rw [pointIdeal_affine_prime (isClosed_singleton_closedPoint A) U trivial]
  simp only [RationalSections.center, Scheme.IdealSheafData.ofIdealTop_ideal]
  change (U.2.primeIdealOf x).asIdeal =
    ((maximalIdeal A).map (Scheme.ΓSpecIso A).inv.hom).map _
  change (U.2.primeIdealOf x).asIdeal.comap (Scheme.ΓSpecIso A).inv.hom = maximalIdeal A at eq
  rw [← eq, Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso A).inv).surjective]
  simp

lemma away (p : Y) (hp : IsClosed ({p} : Set Y)) (q : (pointBlowup Y p).left)
    (hne : (pointBlowup Y p).hom q ≠ p) :
    let g := (pointBlowup Y p).hom
    (Bad _ q → Bad Y (g q)) ∧ (∀ r, g r = g q → r = q) ∧
    ∀ (A : CommRingCat.{u}) [IsLocalRing A], Model A Y (g q) → Model A _ q := by
  intro g
  let U : Y.Opens := (pointIdeal Y p).support.compl
  have hu (x : Y) : x ∈ U ↔ x ≠ p := by
    change x ∉ ((pointIdeal Y p).support : Set Y) ↔ _
    rw [pointIdeal_support hp]
    rfl
  have : IsIso (g ∣_ U) := Blowup.universal.2.1 _ _
  have hq := (hu _).mpr hne
  have uniq (r) (hr : g r = g q) : r = q := by
    let a : g ⁻¹ᵁ U := ⟨r,show g r ∈ U by rwa [hr]⟩
    let b : g ⁻¹ᵁ U := ⟨q,hq⟩
    have e : (g ∣_ U) a = (g ∣_ U) b := by
      apply U.ι.isOpenEmbedding.injective
      change ((g ∣_ U) ≫ U.ι) a = ((g ∣_ U) ≫ U.ι) b
      rw [morphismRestrict_ι]
      exact hr
    exact congrArg Subtype.val ((g ∣_ U).isOpenEmbedding.injective e)
  refine ⟨?_,uniq,?_⟩
  · intro h h'
    have := isIso_stalkMap_of_restrict g U q hq
    exact h (IsRegularLocalRing.of_ringEquiv (asIso (g.stalkMap q)).commRingCatIsoToRingEquiv)
  · rintro A _ ⟨j,hj,hj',e⟩
    obtain ⟨i,hi⟩ := avoid g U j (fun x =>
      ((specializes_closedPoint x).map j.continuous).mem_open U.isOpen (e.symm ▸ hq))
    refine ⟨i,MorphismProperty.of_isPullback hi.flip hj,
      MorphismProperty.of_isPullback hi.flip hj',uniq _ ?_⟩
    change (i ≫ g) (closedPoint A) = _
    rw [hi.w, Category.id_comp, e]

open ExceptionalDual
def Children (A : CommRingCat.{u}) [IsLocalRing A] : Set (B A).left :=
  {q | (B A).hom q = closedPoint A ∧ Bad _ q}

/-- A local resolution at every singular child suffices in any ambient model. -/
lemma clearOfChildren (A : CommRingCat.{u}) [IsLocalRing A]
    (hf : (Children A).Finite)
    (hc : ∀ q ∈ Children A, IsClosed ({q} : Set (B A).left))
    (h : ∀ q ∈ Children A, Clear ((B A).left.presheaf.stalk q)) : Clear A := by
  rintro X Y z f n c p hp he hb ⟨j,hj,hj',rfl⟩
  let g := (pointBlowup Y (j (closedPoint A))).hom
  have sq : ∃ i, IsPullback i (B A).hom g j := by
    have H := GlobalSteps.blow j (closedPoint A) hp
    unfold pointBlowup at H
    rw [center_eq] at H
    exact H
  obtain ⟨i,hi⟩ := sq
  have : Flat i := MorphismProperty.of_isPullback hi.flip hj
  have : IsPreimmersion i := MorphismProperty.of_isPullback hi.flip hj'
  let S := i '' Children A
  have image (q) (hq : q ∈ Children A) : g (i q) = j (closedPoint A) := by
    rw [← Scheme.Hom.comp_apply, hi.w, Scheme.Hom.comp_apply, hq.1]
  have pre (w) (hw : g w = j (closedPoint A)) :
      ∃ q, i q = w ∧ (B A).hom q = closedPoint A :=
    Scheme.exists_preimage_of_isPullback hi w (closedPoint A) hw
  have bad (q) : Bad _ (i q) ↔ Bad _ q := by
    have := isIso_stalkMap_of_flat_preimmersion i q
    let e := (asIso (i.stalkMap q)).commRingCatIsoToRingEquiv
    exact ⟨fun hh r => hh (IsRegularLocalRing.of_ringEquiv e.symm),
      fun hh r => hh (IsRegularLocalRing.of_ringEquiv e)⟩
  have cl (w) (hw : w ∈ S) : IsClosed ({w} : Set _) := by
    obtain ⟨q,hq,rfl⟩ := hw
    obtain ⟨s, hs, eq⟩ := i.isEmbedding.isInducing.isClosed_iff.mp (hc q hq)
    have e : ({i q} : Set _) = s ∩ g ⁻¹' {j (closedPoint A)} := by
      ext y
      constructor
      · rintro rfl
        exact ⟨show q ∈ i ⁻¹' s by rw [eq]; exact Set.mem_singleton q, image q hq⟩
      · rintro ⟨hy, hy'⟩
        obtain ⟨r, rfl, _⟩ := pre y hy'
        have hr : r ∈ i ⁻¹' s := hy
        rw [eq] at hr
        exact congrArg i (show r = q from hr)
    rw [e]
    exact hs.inter (hp.preimage g.continuous)
  have models : ∀ w ∈ S, ∃ (R : CommRingCat.{u}) (_ : IsLocalRing R),
      Clear R ∧ Model R _ w := by
    rintro _ ⟨q,hq,rfl⟩
    have := fromSpecStalk_flat (B A).left q
    refine ⟨_,_,h q hq,(B A).left.fromSpecStalk q ≫ i,inferInstance,inferInstance,?_⟩
    change i ((B A).left.fromSpecStalk q (closedPoint _)) = i q
    rw [Scheme.fromSpecStalk_closedPoint]
  obtain ⟨W,k,m,d,r⟩ := finiteClear (c.step _ hp he hb) S (hf.image i)
    (by rintro _ ⟨q,hq,rfl⟩; exact (bad q).2 hq.2) cl
    (by rintro _ ⟨q,hq,rfl⟩; change f (g (i q)) = z; rw [image q hq, he]) models
  have ne (w) (hw : Bad W w) : g (k w) ≠ j (closedPoint A) := by
    intro e
    obtain ⟨q,eq,ha⟩ := pre _ e
    exact (r.desc w hw).2 ⟨q,⟨ha,(bad q).1 (eq.symm ▸ (r.desc w hw).1)⟩,eq⟩
  refine ⟨W,k ≫ g,m,by rw [Category.assoc]; exact d,?_,?_,?_⟩
  · intro w hw
    exact ⟨(away _ hp _ (ne w hw)).1 (r.desc w hw).1, ne w hw⟩
  · intro w hw v e
    exact r.unique w hw v ((away _ hp _ (ne w hw)).2.1 _ e)
  · intro w hw R _ l
    exact r.lift w hw R ((away _ hp _ (ne w hw)).2.2 R l)

open private finiteClosed from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private isClosed_singleton_of_coheight_two
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

open CommutativeAlgebraNotes.Excellence TopologicalSpace
set_option backward.isDefEq.respectTransparency false
lemma badClosed (hy : SurfacePresentation Y)
    (exc : ∀ U : Y.affineOpens, Excellent Γ(Y,U.1)) :
    IsClosed {p : Y | Bad Y p} := by
  have := SurfaceModels.noetherian hy
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  obtain ⟨_, ⟨U, hu, rfl⟩, hpu, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
  have := IsLocallyNoetherian.component_noetherian (⟨U,hu⟩ : Y.affineOpens)
  let j := hu.fromSpec
  have eq (x : PrimeSpectrum Γ(Y,U)) : IsRegularLocalRing (Y.presheaf.stalk (j x)) ↔
      x ∈ regularLocus Γ(Y,U) := by
    let e := (asIso (j.stalkMap x) ≪≫ Spec.stalkIso Γ(Y,U) x).commRingCatIsoToRingEquiv
    exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e, fun h => by
      have : IsRegularLocalRing (Localization.AtPrime x.asIdeal) := h
      exact IsRegularLocalRing.of_ringEquiv e.symm⟩
  refine ⟨j '' regularLocus Γ(Y,U),?_,j.isOpenEmbedding.isOpenMap _
    (Regrings.excellentConsequences _ (exc ⟨U,hu⟩)).2.1,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ h
    exact h ((eq x).mpr hx)
  · have e : j (hu.primeIdealOf ⟨p,hpu⟩) = p := hu.fromSpec_primeIdealOf _
    refine ⟨_,(eq _).mp ?_,e⟩
    rw [e]
    exact not_not.mp hp

lemma badPointClosed (hy : SurfacePresentation Y)
    (dim : ∀ x : Y, Bad Y x → ringKrullDim (Y.presheaf.stalk x) = 2)
    (x : Y) (hx : Bad Y x) : IsClosed ({x} : Set Y) := by
  have h := dim x hx
  rw [ringKrullDim_stalk_eq_coheight] at h
  refine isClosed_singleton_of_coheight_two x (le_antisymm hy.1 ?_) (WithBot.coe_eq_coe.mp h)
  rw [← h]
  exact (Order.coheight_le_krullDim x).trans_eq
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))).symm

lemma resolveOfClear (A : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A]
    (h : Hyp A) (a : Clear A) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec A) (n : ℕ),
      SingularChain (Spec A) (closedPoint A) Y f n ∧
      ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) := by
  obtain ⟨hd,hi,_,dim,hs,_⟩ := h
  have hb : Bad (Spec A) (closedPoint A) := fun r =>
    hs (IsRegularLocalRing.of_ringEquiv (stalkClosedPointIso A).commRingCatIsoToRingEquiv)
  obtain ⟨Y,g,m,c,r⟩ := a (.nil (X := Spec A) (z := closedPoint A)) _
    (isClosed_singleton_closedPoint A) rfl hb ⟨𝟙 _,inferInstance,inferInstance,rfl⟩
  refine ⟨_,_,_,c,fun y => ?_⟩
  by_contra hy
  obtain ⟨bad,ne⟩ := r.desc y hy
  let q : PrimeSpectrum A := g y
  have lt : q.asIdeal < maximalIdeal A :=
    lt_of_le_of_ne (le_maximalIdeal q.isPrime.ne_top) (fun e => ne (PrimeSpectrum.ext e))
  have := NormalOpen.regular_of_normal_below dim.le q.asIdeal (maximalIdeal A) lt
    (isIntegrallyClosed_of_isLocalization (Localization.AtPrime q.asIdeal)
      q.asIdeal.primeCompl q.asIdeal.primeCompl_le_nonZeroDivisors)
  exact bad (IsRegularLocalRing.of_ringEquiv (Spec.stalkIso A q).commRingCatIsoToRingEquiv.symm)

structure Node where
  ring : CommRingCat.{u}
  localRing : IsLocalRing ring
  noeth : IsNoetherianRing ring
  hyp : Hyp ring

attribute [instance] Node.localRing Node.noeth

def Child (a b : Node.{u}) : Prop :=
  ∃ q ∈ Children a.ring, IsClosed ({q} : Set (B a.ring).left) ∧
    b.ring = (B a.ring).left.presheaf.stalk q

lemma advanceOfGeometry
    (exc : ∀ {R : CommRingCat.{u}}, IsSurfaceBase R →
      ∀ (T : Type u) [CommRing T] [Algebra R T] [Algebra.EssFiniteType R T], Excellent T)
    (sing : ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
      [IsNoetherianRing R] [IsIntegrallyClosed R],
      ringKrullDim R ≤ 2 → ¬ IsRegularLocalRing R → ringKrullDim R = 2)
    (geom : ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A],
      Hyp A → IsNormalModification (B A).hom ∧ Successors A)
    (a : Node.{u}) (ha : ¬ Clear a.ring) : ∃ b, Child a b ∧ ¬ Clear b.ring := by
  let A := a.ring
  have H : Hyp A := a.hyp
  obtain ⟨hm,hs⟩ := geom A H
  have : IsIntegral (B A).left := hm.1.2.1
  have : IsProper (B A).hom := hm.1.2.2.1
  have hy := SurfaceModels.transfer _ hm.1 H.2.2.2.2.2.1
  have := SurfaceModels.noetherian hy
  have := QuasiCompact.compactSpace_of_compactSpace (B A).hom
  have : AlgebraicGeometry.IsNoetherian (B A).left := ⟨⟩
  have hc : ∀ q, Bad (B A).left q → IsClosed ({q} : Set (B A).left) := by
    apply badPointClosed hy
    intro q hq
    obtain ⟨hd,hi⟩ := hm.2 q
    exact sing _ ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.le.trans
      (SurfaceModels.localRing _ hy q).1.1) hq
  have hf : (Children A).Finite := by
    refine (finiteClosed (badClosed hy ?_) hc).subset fun _ h => h.2
    intro U
    obtain ⟨_,R,hR,al,ht⟩ := SurfaceModels.chart hy U.2
    exact exc hR _
  by_contra no
  apply ha
  apply clearOfChildren A hf (fun q h => hc q h.2)
  intro q hq
  have cl := hc q hq.2
  obtain ⟨hn,hh⟩ := hs q hq.1 cl hq.2
  by_contra nh
  exact no ⟨⟨_,_,hn,hh⟩,⟨q,hq,cl,rfl⟩,nh⟩

open private generic cyclic drop from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ArcDrop
open _root_.PowerSeries

/-- The local rings of the strict charts can map to larger rings (e.g. their
completions). Only generation of the maximal ideal is needed there. -/
theorem fixedCoordinateAmbient {k : Type u} [Field k] (D : Branch k)
    [IsNoetherianRing (D.R 0)] [IsIntegrallyClosed (D.R 0)]
    (hd : ringKrullDim (D.R 0) = 2)
    (F : MvPowerSeries (Fin 3) k →+* D.R 0)
    (hc : ∀ a, F (MvPowerSeries.C a) = D.c 0 a)
    (ht : F (MvPowerSeries.X 0) = D.t 0) :
    ∃ n, ∀ (R : CommRingCat.{u}) [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
      (i : D.R n →+* R), i (D.t n) ≠ 0 →
      (maximalIdeal (D.R n)).map i = maximalIdeal R →
      ringKrullDim R = 2 → IsRegularLocalRing R := by
  obtain ⟨φ,H,_⟩ := (FormalArc.tower k D).2.2
  have hs := FormalArc.surj D F hc ht φ H
  have : (RingHom.ker (φ 0)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨v,hv,he⟩ := generic _ (FormalArc.height D hd φ H hs)
  obtain ⟨n,hn⟩ := ArcDrop.torsion k (D.R 0) (φ 0) hs (D.t 0) (H.2.2.1 0) v hv he
  obtain ⟨w,hw,hw'⟩ := cyclic (φ 0) hs _ rfl _ v hv hn
  refine ⟨n,?_⟩
  intro R _ _ _ i hi hm hr
  have et (j) : D.toStage j (D.t 0) = D.t j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Branch.toStage, RingHom.comp_apply, ih, D.step_t]
  let Q := (RingHom.ker (φ n)).map i
  have hQ : Q ≤ maximalIdeal R := hm ▸ Ideal.map_mono
    (le_maximalIdeal (RingHom.ker_isPrime (φ n)).ne_top)
  have hp := drop (i.comp (D.toStage n)) _ Q
    (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top (inferInstance : (maximalIdeal R).IsMaximal)) hQ) (D.t 0 ^ n)
    (by rw [RingHom.comp_apply, map_pow, et, map_pow]; exact pow_ne_zero n hi)
    (by rw [← Ideal.map_map, FormalArc.transforms D φ H hs, Ideal.map_mul,
          Ideal.map_span, Set.image_singleton, RingHom.comp_apply, map_pow (D.toStage n), et])
    w hw hw'
  obtain ⟨y,hy⟩ := hp.principal
  change Q = Ideal.span {y} at hy
  have sp : maximalIdeal (D.R n) = Ideal.span {D.t n} ⊔ RingHom.ker (φ n) := by
    rw [← D.center]
    refine le_antisymm ?_ (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (D.van n)) ?_)
    · intro x hx
      obtain ⟨p,hp⟩ := X_dvd_iff.mpr ((H.1 n x).trans (show D.res n x = 0 from hx))
      obtain ⟨z,rfl⟩ := FormalArc.onto D φ H hs n p
      refine Submodule.mem_sup.mpr ⟨D.t n*z,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
        x-D.t n*z,?_,add_sub_cancel _ _⟩
      rw [RingHom.mem_ker,map_sub,map_mul,H.2.2.1,hp,sub_self]
    · intro x hx
      rw [RingHom.mem_ker,← H.1,show φ n x = 0 from hx,map_zero]
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hr,← hm,sp,Ideal.map_sup,Ideal.map_span,Set.image_singleton,
    show Ideal.map i (RingHom.ker (φ n)) = _ from hy,← Ideal.span_insert]
  have le : (Ideal.span {i (D.t n),y}).spanFinrank ≤ 2 :=
    (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_singleton y).insert _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  exact_mod_cast le

/-- Completed singular charts with a persistent exceptional parameter. -/
structure Tower (k : Type u) [Field k] where
  R : ℕ → CommRingCat.{u}
  localRing : ∀ n, IsLocalRing (R n)
  domain : ∀ n, IsDomain (R n)
  noeth : ∀ n, IsNoetherianRing (R n)
  dim : ∀ n, ringKrullDim (R n) = 2
  normal : IsIntegrallyClosed (R 0)
  t : ∀ n, R n
  ne : ∀ n, t n ≠ 0
  c : ∀ n, k →+* R n
  res : ∀ n, R n →+* k
  sectionC : ∀ n a, res n (c n a) = a
  center : ∀ n, RingHom.ker (res n) = @maximalIdeal (R n) _ (localRing n)
  van : ∀ n, res n (t n) = 0
  step : ∀ n, R n →+* R (n+1)
  step_t : ∀ n, step n (t n) = t (n+1)
  step_c : ∀ n a, step n (c n a) = c (n+1) a
  divides : ∀ n x, res n x = 0 → t (n+1) ∣ step n x
  x : ∀ n, Fin 2 → R n
  gen : ∀ n, @maximalIdeal (R n) _ (localRing n) =
    Ideal.span (insert (t n) (Set.range (x n)))
  coord : ∀ n i, ∃ a b, step n (x n i) = t (n+1) * (c (n+1) a + c (n+1) b * t (n+1) + x (n+1) i)
  F : MvPowerSeries (Fin 3) k →+* R 0
  const : ∀ a, F (MvPowerSeries.C a) = c 0 a
  param : F (MvPowerSeries.X 0) = t 0

attribute [instance] Tower.localRing Tower.domain Tower.noeth Tower.normal

namespace Tower
variable {k : Type u} [Field k] (T : Tower k)

def ClosedStep (n : ℕ) (D : Subring (T.R n)) (E : Subring (T.R (n+1))) : Prop :=
  (∀ x ∈ D, T.step n x ∈ E) ∧
  (∀ x ∈ D, ∀ y, T.step n x = T.t (n+1)*y → y ∈ E) ∧
  (∀ x ∈ E, ∀ y, x*y = 1 → y ∈ E)

/-- Inside the completed charts, retain only the fractions and local inverses needed for the arc. -/
def D : ∀ n, Subring (T.R n)
  | 0 => ⊤
  | n+1 => sInf {E | T.ClosedStep n (D n) E}

lemma closed (n) : T.ClosedStep n (T.D n) (T.D (n+1)) := by
  rw [D]
  refine ⟨fun x hx => Subring.mem_sInf.mpr fun E h => h.1 x hx,
    fun x hx y he => Subring.mem_sInf.mpr fun E h => h.2.1 x hx y he,?_⟩
  intro x hx y he
  exact Subring.mem_sInf.mpr fun E h => h.2.2 x (Subring.mem_sInf.mp hx E h) y he

lemma reflectUnit (n) (x : T.D n) (hx : IsUnit (x : T.R n)) : IsUnit x := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
  have mem : y ∈ T.D n := by
    cases n with
    | zero => exact Subring.mem_top _
    | succ n => exact (T.closed n).2.2 _ x.property y hy
  exact isUnit_iff_exists_inv.mpr ⟨⟨y,mem⟩,Subtype.ext hy⟩

instance localD (n) : IsLocalRing (T.D n) :=
  of_isUnit_or_isUnit_one_sub_self fun x => (isUnit_or_isUnit_one_sub_self (x : T.R n)).imp
    (T.reflectUnit n x) (T.reflectUnit n (1-x))

lemma t_mem (n) : T.t n ∈ T.D n := by
  induction n with
  | zero => exact Subring.mem_top _
  | succ n ih => rw [← T.step_t]; exact (T.closed n).1 _ ih

lemma c_mem (n) (a : k) : T.c n a ∈ T.D n := by
  induction n with
  | zero => exact Subring.mem_top _
  | succ n ih => rw [← T.step_c]; exact (T.closed n).1 _ ih

lemma x_mem (n) (i) : T.x n i ∈ T.D n := by
  induction n with
  | zero => exact Subring.mem_top _
  | succ n ih =>
    obtain ⟨a,b,ha⟩ := T.coord n i
    simpa using (T.D (n+1)).sub_mem ((T.closed n).2.1 _ ih _ ha) ((T.D _).add_mem (T.c_mem _ a) ((T.D _).mul_mem (T.c_mem _ b) (T.t_mem _)))

def branch : Branch k where
  R n := CommRingCat.of (T.D n)
  localRing n := T.localD n
  domain n := inferInstanceAs (IsDomain (T.D n))
  t n := ⟨_,T.t_mem n⟩
  ne n h := T.ne n (congrArg Subtype.val h)
  c n := (T.c n).codRestrict (T.D n) (T.c_mem n)
  res n := (T.res n).comp (T.D n).subtype
  sectionC := T.sectionC
  center n := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _
    (fun a => ⟨⟨_,T.c_mem n a⟩,T.sectionC n a⟩))
  van := T.van
  step n := ((T.step n).comp (T.D n).subtype).codRestrict (T.D (n+1))
    (fun x => (T.closed n).1 _ x.property)
  step_t n := Subtype.ext (T.step_t n)
  step_c n a := Subtype.ext (T.step_c n a)
  divides n x h := by
    obtain ⟨y,hy⟩ := T.divides n x.val h
    exact ⟨⟨y,(T.closed n).2.1 _ x.property _ hy⟩,Subtype.ext hy⟩
  generated n E h1 h2 h3 := by
    let L := E.map (T.D (n+1)).subtype
    have closed : T.ClosedStep n (T.D n) L := by
      refine ⟨fun x hx => ⟨_,h1 ⟨x,hx⟩,rfl⟩,?_,?_⟩
      · intro x hx y he
        let z : T.D (n+1) := ⟨y,(T.closed n).2.1 x hx y he⟩
        exact ⟨z,h2 ⟨x,hx⟩ z (Subtype.ext he),rfl⟩
      · rintro _ ⟨x,hx,rfl⟩ y he
        let z : T.D (n+1) := ⟨y,(T.closed n).2.2 _ x.property y he⟩
        exact ⟨z,h3 x z hx (Subtype.ext he),rfl⟩
    have sub : T.D (n+1) ≤ L := by
      rw [D]
      exact sInf_le closed
    apply top_unique
    intro x _
    obtain ⟨y,hy,e⟩ := sub x.property
    exact (show y = x from Subtype.ext e) ▸ hy

lemma mapped (n) : (maximalIdeal (T.D n)).map (T.D n).subtype = maximalIdeal (T.R n) := by
  have : IsLocalHom (T.D n).subtype := ⟨fun x => T.reflectUnit n x⟩
  rw [← maximalIdeal_comap (T.D n).subtype]
  refine le_antisymm Ideal.map_comap_le ?_
  have aux (x : T.R n) (hx : x ∈ T.D n) (h : x ∈ maximalIdeal (T.R n)) :
      x ∈ Ideal.map (T.D n).subtype ((maximalIdeal (T.R n)).comap (T.D n).subtype) :=
    Ideal.mem_map_of_mem (T.D n).subtype (x := ⟨x,hx⟩) h
  apply (T.gen n).le.trans
  rw [Ideal.span_le]
  intro x hx
  apply aux
  · rcases hx with rfl | ⟨i,rfl⟩
    · exact T.t_mem _
    · exact T.x_mem _ _
  · rw [T.gen]
    exact Ideal.subset_span hx

theorem regularStage : ∃ n, IsRegularLocalRing (T.R n) := by
  let e : T.branch.R 0 ≃+* T.R 0 := Subring.topEquiv
  have : IsNoetherianRing (T.branch.R 0) := isNoetherianRing_of_ringEquiv _ e.symm
  have : IsIntegrallyClosed (T.branch.R 0) := IsIntegrallyClosed.of_equiv e.symm
  obtain ⟨n,h⟩ := fixedCoordinateAmbient T.branch
    ((ringKrullDim_eq_of_ringEquiv e).trans (T.dim 0)) (e.symm.toRingHom.comp T.F)
    (fun a => Subtype.ext (T.const a)) (Subtype.ext T.param)
  exact ⟨n,h (T.R n) (T.D n).subtype (T.ne n) (T.mapped n) (T.dim n)⟩

end Tower

open DoubleCharts DoubleRoots MvPowerSeries
open CommutativeAlgebraNotes
variable {k : Type u} [Field k]

structure Place (k : Type u) [Field k] where
  R : CommRingCat.{u}
  localRing : IsLocalRing R
  domain : IsDomain R
  normal : IsIntegrallyClosed R
  noeth : IsNoetherianRing R
  complete : IsAdicComplete (@maximalIdeal R _ localRing) R
  dim : ringKrullDim R = 2
  singular : ¬ IsRegularLocalRing R
  c : k →+* R
  res : R →+* k
  right : ∀ a, res (c a) = a

attribute [instance] Place.localRing Place.domain Place.noeth Place.normal Place.complete

structure Frame (k : Type u) [Field k] extends Place k where
  F : S k →+* R
  onto : Function.Surjective F
  const : ∀ a, F (MvPowerSeries.C a) = c a

namespace Frame
variable (P : Frame k)
def v (i : Fin 3) := P.F (MvPowerSeries.X i)

instance : IsLocalHom P.F := IsLocalHom.of_surjective P.F P.onto

lemma gen : Ideal.span (Set.range P.v) = maximalIdeal P.R := by
  change Ideal.span (Set.range (P.F ∘ MvPowerSeries.X)) = _
  rw [Set.range_comp,← Ideal.map_span,← vars,← maximalIdeal_comap P.F,
    Ideal.map_comap_of_surjective P.F P.onto]

lemma mem (i : Fin 3) : P.v i ∈ maximalIdeal P.R :=
  P.gen ▸ Ideal.subset_span (Set.mem_range_self i)

lemma three : maximalIdeal P.R = Ideal.span {P.v 0,P.v 1,P.v 2} := by
  rw [← P.gen]
  congr 1
  ext
  simp [Fin.exists_fin_succ,eq_comm]

lemma independent (i j l : Fin 3)
    (h : maximalIdeal P.R = Ideal.span {P.v i,P.v j,P.v l}) :
    P.v i ∉ Ideal.span {P.v j,P.v l} := by
  intro e
  rw [Ideal.span_insert, sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr e)] at h
  apply P.singular
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [P.dim,h]
  have le : (Ideal.span {P.v j,P.v l}).spanFinrank ≤ 2 :=
    (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_singleton _).insert _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  exact_mod_cast le

lemma ne : P.v 0 ≠ 0 := fun h => P.independent 0 1 2 P.three (h ▸ zero_mem _)

lemma normalWitness (g : S k) (hg : P.F g = 0) : DoubleRoots.Normal g := by
  refine ⟨P.R,inferInstance,inferInstance,inferInstance,P.F,hg,P.ne,fun h => ?_⟩
  have e : maximalIdeal P.R = Ideal.span {P.v 2,P.v 0,P.v 1} := by
    rw [P.three]
    congr 1
    ext; simp; tauto
  exact P.independent 2 0 1 e (Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp [v]))
    (Ideal.mem_span_singleton.mpr h))
end Frame

namespace Frame
variable (P : Frame k)
local notation "m" => maximalIdeal (S k)
lemma dependent (i j l : Fin 3) (sp : maximalIdeal P.R = Ideal.span {P.v i,P.v j,P.v l})
    (a b c : S k) (eq : P.F a * P.v i + P.F b * P.v j + P.F c * P.v l = 0) :
    a ∈ m := by
  by_contra h
  have ha : IsUnit a := not_not.mp h
  apply P.independent i j l sp
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (ha.map P.F)
  suffices H : P.F a * P.v i ∈ Ideal.span {P.v j,P.v l} by
    simpa only [← mul_assoc,mul_comm d (P.F a),hd,one_mul] using Ideal.mul_mem_left _ d H
  rw [show P.F a * P.v i = -(P.F b * P.v j + P.F c * P.v l) from by
    rw [add_assoc] at eq; exact eq_neg_of_add_eq_zero_left eq]
  exact neg_mem (Ideal.mem_span_pair.mpr ⟨_,_,rfl⟩)

lemma orderTwo (g : S k) (hg : P.F g = 0) : g ∈ m^2 := by
  have h : g ∈ m := by rw [← maximalIdeal_comap P.F,Ideal.mem_comap,hg]; exact zero_mem _
  rw [vars,show Set.range (MvPowerSeries.X (R := k) (σ := Fin 3)) =
    {MvPowerSeries.X 0,MvPowerSeries.X 1,MvPowerSeries.X 2} from by
      ext; simp [Fin.exists_fin_succ,eq_comm]] at h
  obtain ⟨a,w,hw,rfl⟩ := Ideal.mem_span_insert.mp h
  obtain ⟨b,c,rfl⟩ := Ideal.mem_span_pair.mp hw
  simp only [map_add,map_mul,← add_assoc] at hg
  have ha := P.dependent 0 1 2 P.three a b c hg
  have hb := P.dependent 1 0 2 (by rw [P.three]; congr 1; ext; simp; tauto) b a c
    (by rw [add_comm (P.F b * _ )]; exact hg)
  have hc := P.dependent 2 0 1 (by rw [P.three]; congr 1; ext; simp; tauto) c a b
    (by rw [add_assoc,add_comm]; exact hg)
  rw [sq]
  exact add_mem (Ideal.mul_mem_mul ha (mem_var _)) (add_mem
    (Ideal.mul_mem_mul hb (mem_var _)) (Ideal.mul_mem_mul hc (mem_var _)))
end Frame

lemma Place.center (P : Place k) : RingHom.ker P.res = maximalIdeal P.R :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun a => ⟨_,P.right a⟩)

lemma Place.bijective (P : Place k) : Function.Bijective (ResidueField.map P.c) := by
  refine ⟨(ResidueField.map P.c).injective,fun y => ?_⟩
  obtain ⟨r,rfl⟩ := residue_surjective y
  refine ⟨residue k (P.res r),?_⟩
  rw [ResidueField.map_residue,← sub_eq_zero,← map_sub,residue_eq_zero_iff,← P.center,
    RingHom.mem_ker,map_sub,P.right,sub_self]

lemma Place.present (P : Place k) (x : Fin 3 → P.R)
    (hx : Ideal.span (Set.range x) = maximalIdeal P.R) :
    ∃ F : S k →+* P.R, Function.Surjective F ∧ (∀ a, F (MvPowerSeries.C a) = P.c a) ∧
      ∀ i, F (MvPowerSeries.X i) = x i := by
  obtain ⟨F,hl,_,hc,hv,hr,_,hm⟩ := PowerSeriesEvaluation.evaluation k P.R P.c P.bijective
    3 x (fun i => hx ▸ Ideal.subset_span (Set.mem_range_self i))
  have ho : Function.Surjective F := by
    let : Algebra (S k) P.R := F.toAlgebra
    have := (CompleteRegularPowerSeries.overField k 3).2.1
    have := (CompleteRegularPowerSeries.overField k 3).2.2.1
    apply CoefficientRings.surjectiveOfMaximalIdealAndResidue (A := S k) (B := P.R) _ hr.2
    simp only [maximalIdeal_eq_bot,Ideal.map_bot,bot_sup_eq,hx] at hm
    exact hm
  exact ⟨F,ho,hc,hv⟩

structure Fixed (P Q : Frame k) (i : P.R →+* Q.R) : Prop where
  const : ∀ a, i (P.c a) = Q.c a
  t : i (P.v 0) = Q.v 0
  ratios : ∀ j : Fin 2, ∃ a b, i (P.v j.succ) =
    Q.v 0 * (Q.c a + Q.c b * Q.v 0 + Q.v j.succ)

lemma Fixed.divides {P Q : Frame k} {i : P.R →+* Q.R} (h : Fixed P Q i)
    (x : P.R) (hx : P.res x = 0) : Q.v 0 ∣ i x := by
  have hm : x ∈ maximalIdeal P.R := by rw [← P.toPlace.center]; exact hx
  rw [P.three] at hm
  obtain ⟨a,y,hy,rfl⟩ := Ideal.mem_span_insert.mp hm
  obtain ⟨b,c,rfl⟩ := Ideal.mem_span_pair.mp hy
  obtain ⟨u,v,e⟩ := h.ratios 0
  obtain ⟨w,r,e'⟩ := h.ratios 1
  simp only [map_add,map_mul,h.t]
  exact dvd_add (dvd_mul_left _ _) (dvd_add (dvd_mul_of_dvd_right (Dvd.intro _ e.symm) _)
    (dvd_mul_of_dvd_right (Dvd.intro _ e'.symm) _))

theorem noFixed (P : ℕ → Frame k) (h : ∀ n, ∃ i, Fixed (P n) (P (n+1)) i) : False := by
  choose i hi using h
  let T : Tower k := {
    R := fun n => (P n).R
    localRing := fun n => (P n).localRing
    domain := fun n => (P n).domain
    noeth := fun n => (P n).noeth
    dim := fun n => (P n).dim
    normal := (P 0).normal
    t := fun n => (P n).v 0
    ne := fun n => (P n).ne
    c := fun n => (P n).c
    res := fun n => (P n).res
    sectionC := fun n => (P n).right
    center := fun n => (P n).toPlace.center
    van := fun n => show (P n).v 0 ∈ RingHom.ker (P n).res by
      rw [(P n).toPlace.center]; exact (P n).mem 0
    step := i
    step_t := fun n => (hi n).t
    step_c := fun n => (hi n).const
    divides := fun n => (hi n).divides
    x := fun n j => (P n).v j.succ
    gen := fun n => by
      rw [(P n).three]
      congr 1
      ext; simp [Fin.exists_fin_succ,eq_comm]
    coord := fun n => (hi n).ratios
    F := (P 0).F
    const := (P 0).const
    param := rfl
  }
  obtain ⟨n,hn⟩ := T.regularStage
  exact (P n).singular hn

lemma advance : ∀ a : Node.{u}, ¬ Clear a.ring → ∃ b, Child a b ∧ ¬ Clear b.ring := by
  apply advanceOfGeometry excellent_surface singular_dimension
  intro A _ _ h
  refine ⟨?_, (DoubleEquation.result A h).1⟩
  obtain ⟨hd,hi,hk,dim,bad,s,v,_⟩ := h
  exact (SURA11.result A dim bad s v).1

end GeoVolumeTwo.SURA12
end

/-! ### Local chart rings and their completions -/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry nonZeroDivisors
open Specs.SchemeFoundations.BlowupOfIdeal
open GeoVolumeTwo.DoubleEquation GeoVolumeTwo.DoubleCharts GeoVolumeTwo.ExceptionalDual
open CommutativeAlgebraNotes
namespace GeoVolumeTwo.SURA12
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

structure LocalStep {A R : Type u} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R]
    (i : A →+* R) (t : A) : Prop where
  localMap : IsLocalHom i
  residue : Function.Surjective ((IsLocalRing.residue R).comp i)
  mem : t ∈ maximalIdeal A
  ne : i t ≠ 0
  principal : (maximalIdeal A).map i = Ideal.span {i t}
  generated : ∀ D : Subring R, (∀ x, i x ∈ D) →
    (∀ x ∈ maximalIdeal A, ∀ y, i x = i t * y → y ∈ D) →
    (∀ x ∈ D, ∀ y, x*y = 1 → y ∈ D) → D = ⊤

lemma chartStep {A R : Type u} [CommRing A] [IsLocalRing A] [IsAlgClosed (ResidueField A)]
    [CommRing R] (σ : A ≃+* R) (I : Ideal R) (hI : (maximalIdeal A).map σ = I) (a : I)
    (P : Ideal (chartAlgebra I a.val)) [P.IsMaximal]
    (hf : ((algebraMap R (chartAlgebra I a.val)).comp σ.toRingHom).FiniteType)
    (hp : P.comap ((algebraMap R (chartAlgebra I a.val)).comp σ.toRingHom) = maximalIdeal A) :
    ∃ i : A →+* Localization.AtPrime P, ∃ t, LocalStep (A := A) (R := Localization.AtPrime P) i t := by
  let C := chartAlgebra I a.val
  let B := Localization.AtPrime P
  let j := algebraMap R C
  let l := algebraMap C B
  let i := l.comp (j.comp σ.toRingHom)
  let t := σ.symm a.val
  have ht : σ t = a.val := σ.apply_symm_apply _
  have eq (x : A) : i x = l (j (σ x)) := rfl
  have hi : IsLocalHom i := by
    constructor
    intro x h
    by_contra e
    have hx : x ∈ maximalIdeal A := e
    rw [← hp] at hx
    exact (show i x ∈ maximalIdeal B from
      (IsLocalization.AtPrime.to_map_mem_maximal_iff B P _).mpr hx) h
  obtain ⟨hs,hn⟩ := SchemeFoundations.BlowupOfIdeal.chart_imageIdeal I a
  have hm : t ∈ maximalIdeal A := by
    rw [← Ideal.comap_map_of_bijective σ σ.bijective (I := maximalIdeal A), hI,Ideal.mem_comap,ht]
    exact a.property
  refine ⟨i,t,hi,?_,hm,?_,?_,?_⟩
  · have ft : (ResidueField.map (R := A) (S := B) i).FiniteType := by
      apply RingHom.FiniteType.of_comp_finiteType (f := residue A)
      have e : (ResidueField.map (R := A) (S := B) i).comp (residue A) =
          ((residue B).comp l).comp (j.comp σ.toRingHom) :=
        RingHom.ext fun x => ResidueField.map_residue (R := A) (S := B) i x
      rw [e]
      exact (RingHom.FiniteType.of_surjective _ P.algebraMap_residueField_surjective).comp hf
    have sur := (IsAlgClosed.ringHom_bijective_of_isIntegral _
      (RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr ft).to_isIntegral).2
    intro y
    obtain ⟨x,rfl⟩ := sur y
    obtain ⟨r,rfl⟩ := residue_surjective x
    exact ⟨r,(ResidueField.map_residue (R := A) (S := B) i r).symm⟩
  · rw [eq,ht]
    intro e
    obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl B _).mp e
    exact s.property ((hn.2 _ hs).symm ▸ P.zero_mem)
  · unfold i
    rw [← Ideal.map_map,← Ideal.map_map,show Ideal.map σ.toRingHom (maximalIdeal A) = I from hI,
      show I.map j = _ from hs,Ideal.map_span,Set.image_singleton]
    change _ = Ideal.span {l (j (σ t))}
    rw [ht]; rfl
  · intro D base frac inv
    have all (x : C) : l x ∈ D := by
      obtain ⟨x,hx⟩ := x
      unfold C chartAlgebra at hx
      induction hx using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨b,rfl⟩ := hy
        have hb : σ.symm b.val ∈ maximalIdeal A := by
          rw [← Ideal.comap_map_of_bijective σ σ.bijective (I := maximalIdeal A),hI,
            Ideal.mem_comap,σ.apply_symm_apply]
          exact b.property
        apply frac _ hb
        rw [eq,eq,ht,σ.apply_symm_apply,mul_comm,← map_mul]
        apply congrArg l
        apply Subtype.ext
        exact (IsLocalization.mk'_spec (Localization.Away a.val) b.val
          (⟨a.val,Submonoid.mem_powers _⟩ : Submonoid.powers a.val)).symm
      | algebraMap x =>
        have e := base (σ.symm x)
        rw [eq,σ.apply_symm_apply] at e
        exact e
      | add x y px py hx hy => change l (⟨x,px⟩ + ⟨y,py⟩) ∈ D; rw [map_add]; exact D.add_mem hx hy
      | mul x y px py hx hy => change l (⟨x,px⟩ * ⟨y,py⟩) ∈ D; rw [map_mul]; exact D.mul_mem hx hy
    apply top_unique
    intro x _
    obtain ⟨r,s,rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units B s)
    have h := D.mul_mem (all r) (inv _ (all s.val) v hv)
    rwa [show l r * v = IsLocalization.mk' B r s by
      rw [show l r = _ from (IsLocalization.mk'_spec B r s).symm,mul_assoc,hv,mul_one]] at h

lemma LocalStep.transport {A B R : Type u} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] [CommRing R] [IsLocalRing R] {i : A →+* B} {t} (h : LocalStep i t)
    (e : B ≃+* R) : LocalStep (e.toRingHom.comp i) t := by
  have := h.localMap
  have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  refine ⟨inferInstance,?_,h.mem,?_,?_,?_⟩
  · intro r
    obtain ⟨x,hx⟩ := (ResidueField.mapEquiv e).surjective r
    obtain ⟨a,rfl⟩ := h.residue x
    exact ⟨a,(ResidueField.map_residue e.toRingHom (i a)).symm.trans hx⟩
  · exact (map_ne_zero_iff e e.injective).mpr h.ne
  · rw [← Ideal.map_map,h.principal,Ideal.map_span,Set.image_singleton]
    rfl
  · intro D base frac inv
    have eq := h.generated (D.comap e.toRingHom) base
      (fun x hx y hy => frac x hx (e y) (by simp [hy]))
      (fun x hx y hy => inv (e x) hx (e y) (by rw [← map_mul,hy,map_one]))
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := e.surjective y
    exact show x ∈ D.comap e.toRingHom from eq.symm ▸ Subring.mem_top _

lemma actualStep (A : CommRingCat.{u}) [IsLocalRing A] [IsAlgClosed (ResidueField A)]
    [IsProper (B A).hom] (q : (B A).left) (hq : (B A).hom q = closedPoint A)
    (hc : IsClosed ({q} : Set (B A).left)) :
    ∃ i : A →+* (B A).left.presheaf.stalk q, ∃ t, LocalStep i t := by
  obtain ⟨M,G,e,_,hj,cov⟩ := SchemeFoundations.BlowupOfIdeal.charts (Spec A)
    (RationalSections.center A)
  obtain ⟨⟨U,hU⟩,a,p,rfl⟩ := cov q
  have ht : U = ⊤ := by
    have hv : closedPoint A ∈ U := by
      rw [← hq]
      let V : (Spec A).affineOpens := ⟨U,hU⟩
      let j := chartImmersion M V a (e V a) ≫ G.ι.app V
      change (j ≫ (B A).hom) p ∈ U
      rw [(hj V a).2]
      exact Subtype.property _
    exact top_unique fun x _ => (specializes_closedPoint x).mem_open U.isOpen hv
  subst U
  let V : (Spec A).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let j := chartImmersion M V a (e V a) ≫ G.ι.app V
  have : IsOpenImmersion j := (hj V a).1
  let I := (RationalSections.center A).ideal V
  let C := chartAlgebra I a.val
  let σ := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  have hI : (maximalIdeal A).map σ = I := by
    simp [I,V]
    rfl
  let f := (algebraMap Γ(Spec A,⊤) C).comp σ.toRingHom
  have he : j ≫ (B A).hom = Spec.map (CommRingCat.ofHom f) := by
    rw [(hj V a).2]
    change Spec.map _ ≫ (isAffineOpen_top (Spec A)).fromSpec = _
    rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv,← Spec.map_comp]
    rfl
  have ft : f.FiniteType := by
    have hft : LocallyOfFiniteType (j ≫ (B A).hom) := inferInstance
    rw [he,HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hft
    exact hft
  have hp : p.asIdeal.comap f = maximalIdeal A := by
    change (j ≫ (B A).hom) p = closedPoint A at hq
    rw [he] at hq
    exact congrArg PrimeSpectrum.asIdeal hq
  have : p.asIdeal.IsMaximal := by
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp
    have eq : j ⁻¹' {j p} = {p} := Set.ext fun _ => ⟨fun h => j.isOpenEmbedding.injective h, fun h => congrArg j h⟩
    rw [← eq]
    exact hc.preimage j.continuous
  obtain ⟨i,t,h⟩ := chartStep σ I hI a p.asIdeal ft hp
  let d := (asIso (j.stalkMap p) ≪≫ Spec.stalkIso (.of C) p).symm.commRingCatIsoToRingEquiv
  exact ⟨_,t,h.transport d⟩

open AdicCompletion
variable {k : Type u} [Field k]

def Active (P : Place k) : Prop :=
  ∃ a : Node.{u}, (¬ Clear a.ring) ∧ P.R = CommRingCat.of (Hat a.ring)

structure Move (P Q : Place k) (i : P.R →+* Q.R) (t : P.R) : Prop where
  localMap : IsLocalHom i
  coeff : ∀ a, i (P.c a) = Q.c a
  mem : t ∈ maximalIdeal P.R
  ne : i t ≠ 0
  principal : (maximalIdeal P.R).map i = Ideal.span {i t}
  dense : ∀ D : Subring Q.R, (∀ x, i x ∈ D) →
    (∀ x ∈ maximalIdeal P.R, ∀ y, i x = i t * y → y ∈ D) →
    (∀ x ∈ D, ∀ y, x*y = 1 → y ∈ D) →
    maximalIdeal Q.R ≤ Ideal.span {x | x ∈ D ∧ x ∈ maximalIdeal Q.R}

lemma hatData (a : Node.{u}) :
    IsDomain (Hat a.ring) ∧ IsIntegrallyClosed (Hat a.ring) ∧
    IsNoetherianRing (Hat a.ring) ∧ IsAdicComplete (maximalIdeal (Hat a.ring)) (Hat a.ring) ∧
    ringKrullDim (Hat a.ring) = 2 ∧ ¬ IsRegularLocalRing (Hat a.ring) := by
  let A := a.ring
  have hd := a.hyp.1
  have hn : IsNoetherianRing (Hat A) := P103.Ch07.CompletedNoetherian.completed_noetherian A _
  have hnorm : AdvCommAlg.Normality.IsNormal (Hat A) := a.hyp.2.2.2.2.2.2.2.2
  obtain ⟨dom,ic⟩ := hnorm (closedPoint (Hat A))
  let e := (IsLocalization.atUnits (Hat A) (closedPoint (Hat A)).asIdeal.primeCompl
    (S := Localization.AtPrime (closedPoint (Hat A)).asIdeal) (fun _ => not_not.mp)).toRingEquiv
  have d : IsDomain (Hat A) := e.injective.isDomain e
  refine ⟨d,IsIntegrallyClosed.of_equiv e.symm,hn,?_,?_,?_⟩
  · rw [maximalIdeal_eq_map]
    exact isAdicComplete_self _ (Ideal.fg_of_isNoetherianRing _)
  · exact (Intersection.IntersectionEulerCompletion.completion_ring_dimension A).trans a.hyp.2.2.2.1
  · intro reg
    exact a.hyp.2.2.2.2.1 (Regrings.regularDescent A (Hat A) reg)

lemma moveOfStep (a b : Node.{u}) (hb : ¬ Clear b.ring)
    {P : Place k} (hp : P.R = CommRingCat.of (Hat a.ring))
    {i : a.ring →+* b.ring} {t} (s : LocalStep i t) :
    ∃ (Q : Place k) (j : P.R →+* Q.R) (u : P.R), Active Q ∧ Move P Q j u := by
  cases P with
  | mk R loc dom norm noeth comp dim sing c res right =>
    change R = CommRingCat.of (Hat a.ring) at hp
    subst R
    let A := a.ring
    let B := b.ring
    let α := algebraMap A (Hat A)
    let β := algebraMap B (Hat B)
    obtain ⟨d,ic,hn,co,di,si⟩ := hatData b
    have := s.localMap
    obtain ⟨j,hj⟩ := DoubleCharts.extend (maximalIdeal A) (maximalIdeal (Hat B))
      (β.comp i) (Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le _))
    have he : j.comp α = β.comp i := RingHom.ext hj
    have prin : (maximalIdeal (Hat A)).map j = Ideal.span {j (α t)} := by
      rw [maximalIdeal_eq_map,Ideal.map_map,he,← Ideal.map_map,s.principal,Ideal.map_span,
        Set.image_singleton,hj]
      rfl
    have localj : IsLocalHom j := by
      constructor
      intro x hx
      by_contra h
      have h' : j x ∈ (maximalIdeal (Hat A)).map j := Ideal.mem_map_of_mem j h
      rw [prin,hj] at h'
      exact (show j x ∈ maximalIdeal (Hat B) from
        (Ideal.span_singleton_le_iff_mem _).mpr (map_nonunit (β.comp i) _ s.mem) h') hx
    let c' : k →+* Hat B := j.comp c
    have onto : Function.Surjective ((residue (Hat B)).comp c') := by
      intro y
      obtain ⟨w,rfl⟩ := (residueField_map_bijective B).2 y
      obtain ⟨x,rfl⟩ := s.residue w
      let f := residue (Hat A)
      have right' : RingHom.ker res = maximalIdeal (Hat A) :=
        eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun a => ⟨_,right a⟩)
      have hx : c (res (α x)) - α x ∈ maximalIdeal (Hat A) := by
        rw [← right',RingHom.mem_ker,map_sub,right,sub_self]
      refine ⟨res (α x),?_⟩
      change residue (Hat B) (j (c (res (α x)))) = ResidueField.map β (residue B (i x))
      rw [ResidueField.map_residue,← show j (α x) = β (i x) from hj x,
        ← sub_eq_zero,← map_sub,← map_sub,residue_eq_zero_iff]
      exact map_nonunit j _ hx
    let e := RingEquiv.ofBijective _ ⟨((residue (Hat B)).comp c').injective,onto⟩
    let Q : Place k := ⟨.of (Hat B),inferInstance,d,ic,hn,co,di,si,c',
      e.symm.toRingHom.comp (residue (Hat B)),fun a => e.symm_apply_apply a⟩
    refine ⟨Q,j,α t,⟨b,hb,rfl⟩,localj,fun _ => rfl,map_nonunit α _ s.mem,?_,prin,?_⟩
    · rw [show j (α t) = β (i t) from hj t]
      have hinj : Function.Injective β := AdicCompletion.of_injective _ _
      exact (map_ne_zero_iff β hinj).mpr s.ne
    · intro D base frac inv
      have heq := s.generated (D.comap β)
        (fun x => show β (i x) ∈ D from (hj x) ▸ base (α x))
        (fun x hx y hy => frac (α x) (map_nonunit α _ hx) (β y) (by
          change j (α x) = j (α t) * β y
          rw [hj,hj]; exact (congrArg β hy).trans (map_mul β _ _)))
        (fun x hx y hy => inv (β x) hx (β y) (by rw [← map_mul,hy,map_one]))
      change maximalIdeal (Hat B) ≤ _
      rw [maximalIdeal_eq_map, Ideal.map_le_iff_le_comap]
      intro x hx
      exact Ideal.subset_span ⟨show x ∈ D.comap β by rw [heq]; trivial, Ideal.mem_map_of_mem β hx⟩

lemma Active.move {P : Place k} (hp : Active P) :
    ∃ (Q : Place k) (j : P.R →+* Q.R) (u : P.R), Active Q ∧ Move P Q j u := by
  obtain ⟨a,ha,hp⟩ := hp
  obtain ⟨b,⟨q,hq,hc,eq⟩,hb⟩ := advance a ha
  have : IsAlgClosed (ResidueField a.ring) := a.hyp.2.2.1
  have : IsProper (B a.ring).hom := by
    obtain ⟨hd,hi,hk,dim,bad,s,v,_⟩ := a.hyp
    exact (SURA11.result a.ring dim bad s v).1.1.2.2.1
  obtain ⟨i,t,h⟩ := actualStep a.ring q hq.1 hc
  let e := (eqToIso eq.symm).commRingCatIsoToRingEquiv
  exact moveOfStep a b hb hp (h.transport e)

end GeoVolumeTwo.SURA12
end

/-! ### Successive coordinates and the nonsquare case -/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
open GeoVolumeTwo.DoubleEquation GeoVolumeTwo.DoubleCharts GeoVolumeTwo.DoubleRoots
open CommutativeAlgebraNotes MvPowerSeries
namespace GeoVolumeTwo.SURA12
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k]

def Good (P : Frame k) (Q : Place k) (i : P.R →+* Q.R) (t : P.R) (j : Fin 3) :=
  i (P.v j) ∣ i t

namespace Move
variable {P : Frame k} {Q : Place k} {i : P.R →+* Q.R} {t : P.R}
    (h : Move P.toPlace Q i t)
include h
lemma div (x) (hx : x ∈ maximalIdeal P.R) : i t ∣ i x := by
  have e := Ideal.mem_map_of_mem i hx
  rw [h.principal] at e
  exact Ideal.mem_span_singleton.mp e

lemma chooseGen : ∃ j, Good P Q i t j := by
  have eq : i t ∈ (maximalIdeal P.R).map i := Ideal.mem_map_of_mem i h.mem
  rw [P.three,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton] at eq
  obtain ⟨a,w,hw,he⟩ := Ideal.mem_span_insert.mp eq
  obtain ⟨b,c,rfl⟩ := Ideal.mem_span_pair.mp hw
  obtain ⟨u,hu⟩ := h.div _ (P.mem 0)
  obtain ⟨v,hv⟩ := h.div _ (P.mem 1)
  obtain ⟨w,hw⟩ := h.div _ (P.mem 2)
  rw [hu,hv,hw] at he
  have one : a*u+(b*v+c*w) = 1 := mul_left_cancel₀ h.ne (by
    rw [mul_one]; conv_rhs => rw [he]
    ring)
  by_contra! bad
  have aux (j) (x) (e : i (P.v j) = i t*x) : x ∈ maximalIdeal Q.R := by
    intro hx
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
    exact bad j ⟨y,by rw [e,mul_assoc,hy,mul_one]⟩
  have hh := add_mem ((maximalIdeal Q.R).mul_mem_left a (aux 0 u hu))
    (add_mem ((maximalIdeal Q.R).mul_mem_left b (aux 1 v hv))
      ((maximalIdeal Q.R).mul_mem_left c (aux 2 w hw)))
  rw [one] at hh
  exact hh isUnit_one
/-- The new parameter and centered fractions give a power series presentation. -/
lemma onChart (g : Good P Q i t 0) :
    ∃ (a b : k) (G : S k →+* Q.R), Function.Surjective G ∧
      (∀ r, G (C r) = Q.c r) ∧ G (X 0) = i (P.v 0) ∧
      (∀ w, G (subst (change a b) w) = i (P.F w)) ∧
      (¬ Good P Q i t 1 → a = 0) ∧ (¬ Good P Q i t 2 → b = 0) := by
  have := h.localMap
  let d := i (P.v 0)
  have nd : d ≠ 0 := ne_zero_of_dvd_ne_zero h.ne g
  obtain ⟨u,hu⟩ := dvd_trans g (h.div _ (P.mem 1))
  obtain ⟨v,hv⟩ := dvd_trans g (h.div _ (P.mem 2))
  let a := Q.res u
  let b := Q.res v
  let y : Fin 3 → Q.R := ![d,u-Q.c a,v-Q.c b]
  have hy (l : Fin 3) : y l ∈ maximalIdeal Q.R := by
    fin_cases l
    · exact map_nonunit i _ (P.mem 0)
    · change u-Q.c a ∈ _
      rw [← Q.center,RingHom.mem_ker,map_sub,Q.right,sub_self]
    · change v-Q.c b ∈ _
      rw [← Q.center,RingHom.mem_ker,map_sub,Q.right,sub_self]
  obtain ⟨G,hl,_,hc,hx,hres,_⟩ := PowerSeriesEvaluation.evaluation k Q.R Q.c Q.bijective 3 y hy
  have ht : G (X 0) = d := hx 0
  have gu : G (C a + X 1) = u := by rw [map_add,hc,hx]; exact add_sub_cancel _ _
  have gv : G (C b + X 2) = v := by rw [map_add,hc,hx]; exact add_sub_cancel _ _
  let L : S k →ₐ[k] S k := substAlgHom (change_ok a b)
  have eq : G.comp L.toRingHom = i.comp P.F := by
    apply series_ext (maximalIdeal Q.R)
    · intro r
      change G (L (C r)) = i (P.F (C r))
      rw [show L (C r) = C r from L.commutes r,hc,P.const,h.coeff]
    · intro j
      change G (L (X j)) = i (P.v j)
      rw [show L (X j) = change a b j from substAlgHom_X _ _]
      fin_cases j
      · exact ht
      · change G (X 0 * (C a + X 1)) = i (P.v 1)
        rw [map_mul,ht,gu,hu]
      · change G (X 0 * (C b + X 2)) = i (P.v 2)
        rw [map_mul,ht,gv,hv]
    · intro j
      change G (L (X j)) ∈ _
      rw [show L (X j) = change a b j from substAlgHom_X _ _]
      apply map_nonunit G
      rw [const_zero]
      fin_cases j <;> simp [change]
  have base (x) : i x ∈ G.range := by
    obtain ⟨w,rfl⟩ := P.onto x
    exact ⟨L w,RingHom.congr_fun eq w⟩
  have frac (x) (hx : x ∈ maximalIdeal P.R) (z) (hz : i x = d*z) : z ∈ G.range := by
    rw [P.three] at hx
    obtain ⟨p,w,hw,rfl⟩ := Ideal.mem_span_insert.mp hx
    obtain ⟨q,r,rfl⟩ := Ideal.mem_span_pair.mp hw
    rw [map_add,map_add,map_mul,map_mul,map_mul,hu,hv] at hz
    have ez : z = i p + (i q*u+i r*v) := mul_left_cancel₀ nd (by rw [← hz]; unfold d; ring)
    rw [ez]
    exact add_mem (base p) (add_mem (mul_mem (base q) ⟨_,gu⟩) (mul_mem (base r) ⟨_,gv⟩))
  have inv (x) (hx : x ∈ G.range) (z) (e : x*z = 1) : z ∈ G.range := by
    obtain ⟨w,rfl⟩ := hx
    obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp
      (IsLocalHom.map_nonunit (f := G) w (isUnit_iff_exists_inv.mpr ⟨z,e⟩))
    exact ⟨r,mul_left_cancel₀ (isUnit_iff_exists_inv.mpr ⟨z,e⟩).ne_zero
      (by rw [← map_mul,hr,map_one,e])⟩
  have sur : Function.Surjective G := by
    have le := h.dense G.range base (fun x hx z he => by
      obtain ⟨s,hs⟩ := g
      have hz := frac x hx (s*z) (by rw [he,hs,mul_assoc])
      have hh : IsUnit s := by
        obtain ⟨l,hl⟩ := h.div _ (P.mem 0)
        exact isUnit_iff_exists_inv.mpr ⟨l,mul_left_cancel₀ nd
          (by rw [mul_one,← mul_assoc,← show i t = d*s from hs]; exact hl.symm)⟩
      obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hh
      have hsr := inv s (frac t h.mem s hs) r hr
      simpa only [← mul_assoc,mul_comm r s,hr,one_mul] using mul_mem hsr hz) inv
    have := (CompleteRegularPowerSeries.overField k 3).2.1
    have := (CompleteRegularPowerSeries.overField k 3).2.2.1
    let : Algebra (S k) Q.R := G.toAlgebra
    apply CoefficientRings.surjectiveOfMaximalIdealAndResidue (A := S k) (B := Q.R) _ hres.2
    refine le_antisymm (map_maximalIdeal_le G) (le.trans (Ideal.span_le.mpr ?_))
    rintro _ ⟨⟨w,rfl⟩,hw⟩
    exact Ideal.mem_map_of_mem G (show w ∈ maximalIdeal (S k) by
      rw [← maximalIdeal_comap G]; exact hw)
  have aux (j) (w) (hw : i (P.v j) = d*w) (hn : ¬ Good P Q i t j) : Q.res w = 0 := by
    change w ∈ RingHom.ker _
    rw [Q.center]
    intro unit
    apply hn
    rw [Good,hw]
    obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp unit
    exact dvd_trans (show d*w ∣ d from ⟨r,by rw [mul_assoc,hr,mul_one]⟩) g
  exact ⟨a,b,G,sur,hc,ht,fun w => by rw [← substAlgHom_apply (R := k) (change_ok a b)]; exact RingHom.congr_fun eq w,aux 1 u hu,aux 2 v hv⟩
end Move

def Tangent (P : Frame k) (q : Quad k) := ∃ f, Leading q f ∧ P.F f = 0

lemma Tangent.iff_eval (P : Frame k) (q : Quad k) : Tangent P q ↔
    q.val P.c (P.v 0) (P.v 1) (P.v 2) ∈ maximalIdeal P.R ^ 3 := by
  have eq : P.F q.series = q.val P.c (P.v 0) (P.v 1) (P.v 2) := by
    simp [Quad.series, Quad.val,Frame.v,P.const]
  have hm : (maximalIdeal (S k)).map P.F = maximalIdeal P.R := by
    rw [← maximalIdeal_comap P.F,Ideal.map_comap_of_surjective P.F P.onto]
  rw [← eq,← hm,← Ideal.map_pow]
  constructor
  · rintro ⟨f,hf,he⟩
    have h := Ideal.mem_map_of_mem P.F hf
    rw [map_sub,he,zero_sub] at h
    exact neg_mem_iff.mp h
  · intro h
    obtain ⟨w,hw,e⟩ := (Ideal.mem_map_iff_of_surjective P.F P.onto).mp h
    exact ⟨q.series - w,by unfold Leading; simpa using neg_mem hw,
      by rw [map_sub,e,sub_self]⟩

lemma nonsquare_ne (q : Quad k) (h : ¬ q.square) : q.series ≠ 0 := by
  intro e
  apply h
  let E (i : Fin 3) := Finsupp.single i 1
  have H : (coeff (E 0 + E 0)) q.series = 0 ∧ (coeff (E 0 + E 1)) q.series = 0 ∧
      (coeff (E 0 + E 2)) q.series = 0 ∧ (coeff (E 1 + E 1)) q.series = 0 ∧
      (coeff (E 1 + E 2)) q.series = 0 ∧ (coeff (E 2 + E 2)) q.series = 0 := by simp [e]
  simp only [Quad.series, Quad.val,mul_assoc,map_add,coeff_C_mul,pow_two,X_def,
    monomial_mul_monomial,coeff_monomial,E] at H
  simp [Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply] at H
  obtain ⟨ha,hb,hc,hd,he,hl⟩ := H
  exact ⟨0,0,0,0,by simp [Quad.atPt,Quad.val,ha,hb,hc,hd,he,hl]⟩

lemma roll (P : Frame k) (q : Quad k) (hq : Tangent P q) :
    ∃ (F : S k →+* P.R) (ho : Function.Surjective F) (hc : ∀ r, F (C r) = P.c r),
    let Q : Frame k := ⟨P.toPlace,F,ho,hc⟩
    Tangent Q (rotate q) ∧ Q.v 0 = P.v 1 ∧ Q.v 1 = P.v 2 ∧ Q.v 2 = P.v 0 := by
  let y := ![P.v 1,P.v 2,P.v 0]
  have hy : Ideal.span (Set.range y) = maximalIdeal P.R := by
    rw [P.three]; congr 1
    ext; simp [y]; tauto
  obtain ⟨F,ho,hc,hx⟩ := P.toPlace.present y hy
  let Q : Frame k := ⟨P.toPlace,F,ho,hc⟩
  have e0 : Q.v 0 = P.v 1 := hx 0
  have e1 : Q.v 1 = P.v 2 := hx 1
  have e2 : Q.v 2 = P.v 0 := hx 2
  refine ⟨F,ho,hc,?_,e0,e1,e2⟩
  rw [Tangent.iff_eval] at hq ⊢
  change (rotate q).val P.c (Q.v 0) (Q.v 1) (Q.v 2) ∈ maximalIdeal P.R ^ 3
  rw [e0,e1,e2]
  convert hq using 1
  simp only [rotate,Quad.val]
  ring

lemma Move.chart [IsAlgClosed k] {P : Frame k} {Q : Place k} {i : P.R →+* Q.R}
    {t : P.R} (h : Move P.toPlace Q i t) (g : Good P Q i t 0)
    {f : S k} {q : Quad k} (hf : P.F f = 0) (hl : Leading q f) (hne : q.series ≠ 0) :
    ∃ (a b : k) (G : S k →+* Q.R) (_ho : Function.Surjective G) (_hc : ∀ r, G (C r) = Q.c r)
      (w : S k), Strict f w a b ∧ G w = 0 ∧ Transition q a b w ∧
      (∀ z, G (subst (change a b) z) = i (P.F z)) ∧
      (¬ Good P Q i t 1 → a = 0) ∧ (¬ Good P Q i t 2 → b = 0) := by
  obtain ⟨a,b,G,ho,hc,_,e,ha,hb⟩ := h.onChart g
  obtain ⟨w,hw,_⟩ := division k q f hne hl a b
  have ew := e f
  rw [hw.1,map_mul,map_pow,hf,map_zero] at ew
  let R : Frame k := ⟨Q,G,ho,hc⟩
  have hz : G w = 0 := (mul_eq_zero.mp ew).resolve_left (pow_ne_zero 2 R.ne)
  exact ⟨a,b,G,ho,hc,w,hw,hz,successor k q f w a b hl hw (R.orderTwo _ hz),e,ha,hb⟩

lemma Move.direction [IsAlgClosed k] {P : Frame k} {Q : Place k} {i : P.R →+* Q.R}
    {t : P.R} (h : Move P.toPlace Q i t) (g : Good P Q i t 0)
    {q : Quad k} (hq : Tangent P q) (hne : q.series ≠ 0) :
    ∃ a b, q.singular 1 a b ∧ (¬ Good P Q i t 1 → a = 0) ∧
      (¬ Good P Q i t 2 → b = 0) := by
  obtain ⟨f,hl,hf⟩ := hq
  obtain ⟨a,b,_,_,_,_,_,_,tr,_,ha,hb⟩ := h.chart g hf hl hne
  exact ⟨a,b,tr.1,ha,hb⟩

lemma Move.first [IsAlgClosed k] {P : Frame k} {Q : Place k} {i : P.R →+* Q.R}
    {t : P.R} (h : Move P.toPlace Q i t)
    {q : Quad k} (hq : Tangent P q) (hn : ¬ q.square)
    (tr : ∀ u v, q.singular 0 u v → u = 0 ∧ v = 0) : Good P Q i t 0 := by
  by_contra h0
  obtain ⟨F,ho,hc,hq',e0,e1,e2⟩ := roll P q hq
  let R : Frame k := ⟨P.toPlace,F,ho,hc⟩
  have hr : Move R.toPlace Q i t := h
  have n' := rotate_nonsquare hn
  by_cases h1 : Good P Q i t 1
  · have gr : Good R Q i t 0 := by unfold Good; rw [show R.v 0 = _ from e0]; exact h1
    obtain ⟨a,b,hs,_,hb⟩ := hr.direction gr hq' (nonsquare_ne _ n')
    have eb := hb (by unfold Good; rw [show R.v 2 = _ from e2]; exact h0)
    subst b
    have s : q.singular 0 1 a := rotate_singular (rotate_singular hs)
    exact one_ne_zero (tr _ _ s).1
  obtain ⟨F',ho',hc',hq'',d0,d1,d2⟩ := roll R _ hq'
  let W : Frame k := ⟨P.toPlace,F',ho',hc'⟩
  have hw : Move W.toPlace Q i t := h
  have h2 : Good P Q i t 2 := by
    obtain ⟨j,hj⟩ := h.chooseGen
    fin_cases j
    · exact (h0 hj).elim
    · exact (h1 hj).elim
    · exact hj
  have gw : Good W Q i t 0 := by
    unfold Good
    rw [show W.v 0 = R.v 1 from d0,show R.v 1 = _ from e1]
    exact h2
  obtain ⟨a,b,hs,ha,_⟩ := hw.direction gw hq'' (nonsquare_ne _ (rotate_nonsquare n'))
  have ea := ha (by
    unfold Good
    rw [show W.v 1 = R.v 2 from d1,show R.v 2 = _ from e2]
    exact h0)
  subst a
  have s : q.singular 0 b 1 := rotate_singular hs
  exact one_ne_zero (tr _ _ s).2

lemma fixedOfChange {P Q : Frame k} (i : P.R →+* Q.R)
    (hc : ∀ r, i (P.c r) = Q.c r) (a b : k)
    (e : ∀ z, Q.F (subst (change a b) z) = i (P.F z)) : Fixed P Q i := by
  have eq (j) : i (P.v j) = Q.F (change a b j) := by
    rw [Frame.v,← e,subst_X (change_ok a b)]
  refine ⟨hc,eq 0,?_⟩
  intro j
  rw [eq]
  fin_cases j
  · refine ⟨a,0,?_⟩
    change Q.F (X 0*(C a + X 1)) = _
    rw [map_mul,map_add,Q.const,map_zero,zero_mul,add_zero]
    rfl
  · refine ⟨b,0,?_⟩
    change Q.F (X 0*(C b + X 2)) = _
    rw [map_mul,map_add,Q.const,map_zero,zero_mul,add_zero]
    rfl

def Transverse (P : Frame k) : Prop := Active P.toPlace ∧
  ∃ q, Tangent P q ∧ ¬ q.square ∧ ∀ u v, q.singular 0 u v → u = 0 ∧ v = 0

lemma transverseStep [IsAlgClosed k] (P : Frame k) (hp : Transverse P) :
    ∃ Q : Frame k, Transverse Q ∧ ∃ i, Fixed P Q i := by
  obtain ⟨h,q,hq,hn,ht⟩ := hp
  obtain ⟨Q,i,t,hQ,s⟩ := h.move
  have g := s.first hq hn ht
  obtain ⟨f,hl,hf⟩ := hq
  obtain ⟨a,b,G,ho,hc,w,_,hw,tr,e,_⟩ := s.chart g hf hl (nonsquare_ne _ hn)
  obtain ⟨q',hl',_,_,_,p⟩ := tr.2
  obtain ⟨_,hn',_,ht'⟩ := p hn
  let R : Frame k := ⟨Q,G,ho,hc⟩
  exact ⟨R,⟨hQ,q',⟨w,hl',hw⟩,hn',ht'⟩,i,fixedOfChange (P := P) (Q := R) i s.coeff a b e⟩

lemma noTransverse [IsAlgClosed k] (P : Frame k) (hp : Transverse P) : False := by
  let D := {Q : Frame k // Transverse Q}
  have step (Q : D) : ∃ W : D, ∃ i, Fixed Q.val W.val i := by
    obtain ⟨W,hW,hi⟩ := transverseStep Q.val Q.property
    exact ⟨⟨W,hW⟩,hi⟩
  let seq : ℕ → D := Nat.rec ⟨P,hp⟩ (fun _ q => (step q).choose)
  exact noFixed (fun n => (seq n).val) (fun n => (step (seq n)).choose_spec)

lemma mustSquare [IsAlgClosed k] (P : Frame k) (q : Quad k)
    (hp : Active P.toPlace) (hq : Tangent P q) : q.square := by
  by_contra hn
  have cross (R : Frame k) (hR : Active R.toPlace) (r : Quad k) (hr : Tangent R r)
      (n : ¬ r.square) (s : Crossing r) : False := by
    obtain ⟨a,b,_,_,h⟩ := s
    exact noTransverse R ⟨hR,r,hr,n,fun u v hu => by simpa using h 0 u v hu⟩
  rcases classification k q hn with hs|hs|hs|hs
  · exact noTransverse P ⟨hp,q,hq,hn,fun u v hu => (hs _ _ _ hu).2⟩
  · exact cross P hp q hq hn hs
  · obtain ⟨F,ho,hc,h',_⟩ := roll P q hq
    exact cross ⟨P.toPlace,F,ho,hc⟩ hp _ h' (rotate_nonsquare hn) hs
  · obtain ⟨F,ho,hc,h',_⟩ := roll P q hq
    obtain ⟨G,go,gc,h'',_⟩ := roll ⟨P.toPlace,F,ho,hc⟩ _ h'
    exact cross ⟨P.toPlace,G,go,gc⟩ hp _ h'' (rotate_nonsquare (rotate_nonsquare hn)) hs

end GeoVolumeTwo.SURA12
end

/-! ### Double lines and termination -/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
open GeoVolumeTwo.DoubleEquation GeoVolumeTwo.DoubleCharts GeoVolumeTwo.DoubleRoots
open CommutativeAlgebraNotes MvPowerSeries
namespace GeoVolumeTwo.SURA12
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k]
local notation "t₀" => (X (0 : Fin 3) : S k)
local notation "x₀" => (X (1 : Fin 3) : S k)
local notation "z₀" => (X (2 : Fin 3) : S k)
local notation "m" => maximalIdeal (S k)

def zz (k : Type u) [Field k] : Quad k := ⟨0,0,0,0,0,1⟩

lemma zz_eq : (zz k).series = z₀^2 := by simp [zz,Quad.series,Quad.val]
lemma zz_ne : (zz k).series ≠ 0 := by
  rw [zz_eq]
  apply pow_ne_zero
  intro h
  have e := congrArg (coeff (Finsupp.single 2 1)) h
  simp [X_def] at e

lemma squareCoeffs (q : Quad k) (s a b c : k)
    (h : ∀ t x z, q.atPt t x z = s * (a*t+b*x+c*z)^2) :
    q.a = s*a^2 ∧ q.b = 2*s*a*b ∧ q.c = 2*s*a*c ∧
    q.d = s*b^2 ∧ q.e = 2*s*b*c ∧ q.l = s*c^2 := by
  have A := h 1 0 0
  have B := h 0 1 0
  have D := h 0 0 1
  have E := h 1 1 0
  have F := h 1 0 1
  have G := h 0 1 1
  simp [Quad.atPt,Quad.val] at A B D E F G
  refine ⟨A,?_,?_,B,?_,D⟩
  · linear_combination E - A - B
  · linear_combination F - A - D
  · linear_combination G - B - D

lemma changeLast (P : Frame k) (a b c : k) (h : c ≠ 0) :
    ∃ (F : S k →+* P.R) (ho : Function.Surjective F) (hc : ∀ r, F (C r) = P.c r),
    let Q : Frame k := ⟨P.toPlace,F,ho,hc⟩
    Q.v 0 = P.v 0 ∧ Q.v 1 = P.v 1 ∧ Q.v 2 = P.c a*P.v 0 + P.c b*P.v 1 + P.c c*P.v 2 := by
  let y := P.c a*P.v 0 + P.c b*P.v 1 + P.c c*P.v 2
  let v := ![P.v 0,P.v 1,y]
  have ht : Ideal.span (Set.range v) = maximalIdeal P.R := by
    rw [show Set.range v = {P.v 0,P.v 1,y} by ext; simp [v]; tauto]
    let J := Ideal.span {P.v 0,P.v 1,y}
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (rfl|rfl|rfl)
      · exact P.mem 0
      · exact P.mem 1
      · exact add_mem (add_mem (Ideal.mul_mem_left _ _ (P.mem _))
          (Ideal.mul_mem_left _ _ (P.mem _))) (Ideal.mul_mem_left _ _ (P.mem _))
    · have u : P.v 0 ∈ J := Ideal.subset_span (by simp)
      have v' : P.v 1 ∈ J := Ideal.subset_span (by simp)
      have w : y ∈ J := Ideal.subset_span (by simp)
      have hw := J.sub_mem w (add_mem (J.mul_mem_left (P.c a) u) (J.mul_mem_left (P.c b) v'))
      have hw' := J.mul_mem_left (P.c c⁻¹) hw
      simp only [y,add_sub_cancel_left,← mul_assoc,← map_mul,inv_mul_cancel₀ h,map_one,one_mul] at hw'
      rw [P.three,Ideal.span_le]
      rintro _ (rfl|rfl|rfl)
      · exact u
      · exact v'
      · exact hw'
  obtain ⟨F,ho,hc,hx⟩ := P.toPlace.present v ht
  exact ⟨F,ho,hc,hx 0,hx 1,hx 2⟩

def Double (P : Frame k) (f : S k) : Prop := Active P.toPlace ∧ P.F f = 0 ∧ f-z₀^2 ∈ m^3

lemma endSquare (P : Frame k) (q : Quad k) (hp : Active P.toPlace)
    (hq : Tangent P q) (s a b c : k) (hs : s ≠ 0) (hc : c ≠ 0)
    (h : ∀ t x z, q.atPt t x z = s * (a*t+b*x+c*z)^2) :
    ∃ Q : Frame k, ∃ f, Double Q f := by
  obtain ⟨F,ho,hc',e0,e1,e2⟩ := changeLast P a b c hc
  let Q : Frame k := ⟨P.toPlace,F,ho,hc'⟩
  have H : Tangent Q (zz k) := by
    rw [Tangent.iff_eval] at hq ⊢
    obtain ⟨A,B,D,E,G,H⟩ := squareCoeffs q s a b c h
    have hm := Ideal.mul_mem_left _ (P.c s⁻¹) hq
    have eq : q.val P.c (P.v 0) (P.v 1) (P.v 2) =
        P.c s*(P.c a*P.v 0+P.c b*P.v 1+P.c c*P.v 2)^2 := by
      simp only [Quad.val,A,B,D,E,G,H,map_mul,map_pow,map_ofNat]; ring
    rw [eq,← mul_assoc,← map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hm
    simp [zz,Quad.val,show Q.v 2 = _ from e2]
    exact hm
  obtain ⟨f,hl,hf⟩ := H
  rw [Leading,zz_eq] at hl
  exact ⟨Q,f,hp,hf,hl⟩

lemma startSquare [IsAlgClosed k] (P : Frame k) (q : Quad k) (hp : Active P.toPlace)
    (hq : Tangent P q) (hne : q.series ≠ 0) : ∃ Q : Frame k, ∃ f, Double Q f := by
  obtain ⟨s,a,b,c,h⟩ := mustSquare P q hp hq
  obtain ⟨A,B,D,E,G,H⟩ := squareCoeffs q s a b c h
  have hs : s ≠ 0 := by
    intro e
    exact hne (by simp [Quad.series,Quad.val,A,B,D,E,G,H,e])
  by_cases hc : c ≠ 0
  · exact endSquare P q hp hq s a b c hs hc h
  obtain ⟨F,ho,hf,hq',_⟩ := roll P q hq
  let Q : Frame k := ⟨P.toPlace,F,ho,hf⟩
  by_cases ha : a ≠ 0
  · apply endSquare Q (rotate q) hp hq' s b c a hs ha
    intro t x z
    rw [rotate_at,h]; ring
  have hb : b ≠ 0 := by
    intro e
    exact hne (by simp [Quad.series,Quad.val,A,B,D,E,G,H,e,not_not.mp hc,not_not.mp ha])
  obtain ⟨L,lo,lf,hq'',_⟩ := roll Q (rotate q) hq'
  apply endSquare ⟨P.toPlace,L,lo,lf⟩ _ hp hq'' s c a b hs hb
  intro t x z
  rw [rotate_at,rotate_at,h]; ring

lemma evalComp (P : Frame k) (F : S k →ₐ[k] S k)
    (G : S k →+* P.R) (hc : ∀ r, G (C r) = P.c r)
    (hv : ∀ j, G (F (X j)) = P.v j) (w : S k) : G (F w) = P.F w := by
  have eq : G.comp F.toRingHom = P.F := by
    apply series_ext (maximalIdeal P.R)
    · intro a
      change G (F (C a)) = _
      rw [show F (C a) = C a from F.commutes a,hc,P.const]
    · exact hv
    · intro j
      rw [show (G.comp F.toRingHom) (X j) = _ from hv j]
      exact P.mem _
  exact RingHom.congr_fun eq w

lemma shiftFrame (P : Frame k) {g h : S k} (hg : P.F g = 0) (hs : Shift g h) :
    ∃ (G : S k →+* P.R) (ho : Function.Surjective G) (hc : ∀ r, G (C r) = P.c r),
    let Q : Frame k := ⟨P.toPlace,G,ho,hc⟩
    G h = 0 ∧ Q.v 0 = P.v 0 ∧ P.v 1 = Q.v 1 ∧
      ∃ r, P.v 2 = P.c r * Q.v 0 + Q.v 2 := by
  obtain ⟨r,F,ht,hx,hz,rfl⟩ := hs
  obtain ⟨G,ho,hc,e0,e1,e2⟩ := changeLast P (-r) 0 1 one_ne_zero
  let Q : Frame k := ⟨P.toPlace,G,ho,hc⟩
  have he : P.v 2 = P.c r * Q.v 0 + Q.v 2 := by
    rw [show Q.v 2 = _ from e2,show Q.v 0 = _ from e0,map_neg,map_zero,map_one]; ring
  refine ⟨G,ho,hc,?_,e0,e1.symm,r,he⟩
  rw [evalComp P F G hc _ g,hg]
  intro j
  fin_cases j
  · change G (F t₀) = P.v 0; rw [ht]; exact e0
  · change G (F x₀) = P.v 1; rw [hx]; exact e1
  · change G (F z₀) = P.v 2; rw [hz,map_add,map_mul,hc,add_comm]; exact he.symm

lemma swapFrame (P : Frame k) {f : S k} (hf : Double P f) :
    ∃ (G : S k →+* P.R) (ho : Function.Surjective G) (hc : ∀ r, G (C r) = P.c r)
      (F : S k →ₐ[k] S k),
    let Q : Frame k := ⟨P.toPlace,G,ho,hc⟩
    Double Q (F f) ∧ Q.v 0 = P.v 1 ∧ Q.v 1 = P.v 0 ∧
      F t₀ = x₀ ∧ F x₀ = t₀ ∧ F z₀ = z₀ := by
  let y := ![P.v 1,P.v 0,P.v 2]
  have hy : Ideal.span (Set.range y) = maximalIdeal P.R := by
    rw [P.three]; congr 1; ext; simp [y]; tauto
  obtain ⟨G,ho,hc,ev⟩ := P.toPlace.present y hy
  let s : Fin 3 → S k := ![x₀,t₀,z₀]
  have hs : HasSubst s := by
    apply hasSubst_of_constantCoeff_zero
    intro j
    fin_cases j <;> simp [s]
  let F : S k →ₐ[k] S k := substAlgHom hs
  have e (j) : F (X j) = s j := substAlgHom_X _ _
  have hz : F z₀ = z₀ := e 2
  refine ⟨G,ho,hc,F,⟨hf.1,?_,?_⟩,ev 0,ev 1,e 0,e 1,hz⟩
  · rw [evalComp P F G hc _ f,hf.2.1]
    intro j
    rw [e]
    fin_cases j
    · exact ev 1
    · exact ev 0
    · exact ev 2
  · have le : (m).map F ≤ m := by
      rw [Ideal.map_le_iff_le_comap,vars,Ideal.span_le]
      rintro _ ⟨j,rfl⟩
      change F (X j) ∈ Ideal.span (Set.range X)
      rw [e,← vars]
      fin_cases j
      · exact mem_var 1
      · exact mem_var 0
      · exact mem_var 2
    have hm := Ideal.mem_map_of_mem F hf.2.2
    rw [Ideal.map_pow,map_sub,map_pow,hz] at hm
    exact (Ideal.pow_right_mono le 3) hm

lemma finiteChart {f g : S k} {a : k} (hs : Strict f g a 0) : ChartAt f g (.finite a) := by
  let L : S k →ₐ[k] S k := substAlgHom (change_ok a 0)
  have e (j) : L (X j) = change a 0 j := substAlgHom_X _ _
  refine ⟨L,?_,⟨e 0,e 1⟩,?_⟩
  · rw [e]; simp [change]
  · rw [← hs.1,← substAlgHom_apply (R := k) (change_ok a 0)]

lemma doubleFinite [IsAlgClosed k] {P : Frame k} {Q : Place k} {i : P.R →+* Q.R}
    {t : P.R} (s : Move P.toPlace Q i t) (hq : Active Q) (g : Good P Q i t 0)
    {f : S k} (hf : Double P f) :
    ∃ (a : k) (R : Frame k) (h : S k), Double R h ∧ Step f h (.finite a) ∧
      (¬ Good P Q i t 1 → a = 0) ∧ ∃ j, Fixed P R j := by
  have hl : Leading (zz k) f := by rw [Leading,zz_eq]; exact hf.2.2
  obtain ⟨a,b,G,ho,hc,w,hs,hw,tr,e,ha,_⟩ := s.chart g hf.2.1 hl zz_ne
  have hb : b = 0 := by simpa [zz,Quad.atPt,Quad.val] using tr.1.1
  subst b
  let W : Frame k := ⟨Q,G,ho,hc⟩
  have chart := finiteChart hs
  obtain ⟨H,hH⟩ := DoubleRoots.existence k f hf.2.2
  obtain ⟨⟨U,V,hv⟩,_⟩ := DoubleRoots.restriction k f w H (.finite a) hH chart
  obtain ⟨q,hq',_,_,_,hn⟩ := DoubleRoots.normalize k w U V _ hv (W.orderTwo _ hw)
  have sq := mustSquare W q hq ⟨w,hq',hw⟩
  obtain ⟨_,h,hsh,hh⟩ := hn sq
  obtain ⟨M,mo,mc,hm,mt,mx,r,mz⟩ := shiftFrame W hw hsh
  let R : Frame k := ⟨Q,M,mo,mc⟩
  have fix := fixedOfChange (P := P) (Q := W) i s.coeff a 0 e
  refine ⟨a,R,h,⟨hq,hm,hh⟩,⟨w,chart,W.normalWitness _ hw,hsh,hh⟩,ha,i,
    s.coeff,fix.t.trans mt.symm,?_⟩
  intro j
  obtain ⟨u,v,eq⟩ := fix.ratios j
  have et : W.v 0 = R.v 0 := mt.symm
  rw [et] at eq
  fin_cases j
  · refine ⟨u,v,?_⟩
    change i (P.v 1) = _
    refine eq.trans ?_
    change R.v 0 * (Q.c u + Q.c v * R.v 0 + W.v 1) = R.v 0 * (Q.c u + Q.c v * R.v 0 + R.v 1)
    rw [show W.v 1 = R.v 1 from mx]
  · refine ⟨u,v+r,?_⟩
    change i (P.v 2) = _
    refine eq.trans ?_
    change R.v 0 * (Q.c u + Q.c v * R.v 0 + W.v 2) =
      R.v 0 * (Q.c u + Q.c (v+r)*R.v 0 + R.v 2)
    rw [show W.v 2 = Q.c r * R.v 0 + R.v 2 from mz,map_add]
    ring

lemma doubleGood [IsAlgClosed k] {P : Frame k} {Q : Place k} {i : P.R →+* Q.R}
    {t : P.R} (s : Move P.toPlace Q i t) {f : S k} (hf : Double P f) :
    Good P Q i t 0 ∨ Good P Q i t 1 := by
  have hq : Tangent P (zz k) := ⟨f,by rw [Leading,zz_eq]; exact hf.2.2,hf.2.1⟩
  obtain ⟨j,hj⟩ := s.chooseGen
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr hj
  obtain ⟨F,ho,hc,hq',e0,e1,e2⟩ := roll P _ hq
  let R : Frame k := ⟨P.toPlace,F,ho,hc⟩
  obtain ⟨G,go,gc,hq'',d0,_⟩ := roll R _ hq'
  let W : Frame k := ⟨P.toPlace,G,go,gc⟩
  have hw : Move W.toPlace Q i t := s
  have gw : Good W Q i t 0 := by
    unfold Good
    rw [show W.v 0 = R.v 1 from d0,show R.v 1 = _ from e1]
    exact hj
  have nz : (rotate (rotate (zz k))).series ≠ 0 := by
    simpa [rotate,zz,Quad.series,Quad.val] using (pow_ne_zero 2 (t_ne (k := k)))
  obtain ⟨a,b,hs,_⟩ := hw.direction gw hq'' nz
  exfalso
  simpa [rotate,zz,Quad.atPt,Quad.val] using hs.1

lemma doubleNext [IsAlgClosed k] {P : Frame k} {f : S k} (hf : Double P f) :
    ∃ (R : Frame k) (h : S k) (d : Dir k), Double R h ∧ Step f h d ∧
      (d ≠ .infinity → ∃ i, Fixed P R i) := by
  obtain ⟨Q,i,t,hq,s⟩ := hf.1.move
  by_cases g : Good P Q i t 0
  · obtain ⟨a,R,h,hr,step,_,fix⟩ := doubleFinite s hq g hf
    exact ⟨R,h,.finite a,hr,step,fun _ => fix⟩
  have g1 := (doubleGood s hf).resolve_left g
  obtain ⟨G,ho,hc,F,hf',e0,e1,et,ex,ez⟩ := swapFrame P hf
  let W : Frame k := ⟨P.toPlace,G,ho,hc⟩
  have hw : Move W.toPlace Q i t := s
  have gw : Good W Q i t 0 := by
    unfold Good; rw [show W.v 0 = _ from e0]; exact g1
  obtain ⟨a,R,h,hr,step,ha,_⟩ := doubleFinite hw hq gw hf'
  have ea := ha (by unfold Good; rw [show W.v 1 = _ from e1]; exact g)
  subst a
  obtain ⟨w,⟨L,lz,hl,lw⟩,nm,sh,hh⟩ := step
  change L t₀ = t₀ ∧ L x₀ = t₀*(C (0 : k)+x₀) at hl
  refine ⟨R,h,.infinity,hr,⟨w,⟨L.comp F,?_,?_,lw⟩,nm,sh,hh⟩,fun e => (e rfl).elim⟩
  · rw [AlgHom.comp_apply,ez,lz]
  · change L (F t₀) = t₀*x₀ ∧ L (F x₀) = t₀
    rw [et,ex,hl.1,hl.2,map_zero,zero_add]; exact ⟨rfl,rfl⟩

/-- After the last change of exceptional coordinate the arc obstruction applies. -/
theorem noDouble [IsAlgClosed k] {P : Frame k} {f : S k} (hf : Double P f) : False := by
  let D := {p : Frame k × S k // Double p.1 p.2}
  have step (p : D) : ∃ (q : D) (d : Dir k), Step p.val.2 q.val.2 d ∧
      (d ≠ .infinity → ∃ i, Fixed p.val.1 q.val.1 i) := by
    obtain ⟨R,h,d,hr,hs,he⟩ := doubleNext p.property
    exact ⟨⟨(R,h),hr⟩,d,hs,he⟩
  let seq : ℕ → D := Nat.rec ⟨(P,f),hf⟩ (fun _ q => (step q).choose)
  let d (n : ℕ) := (step (seq n)).choose_spec.choose
  have hs (n : ℕ) : Step (seq n).val.2 (seq (n+1)).val.2 (d n) :=
    (step (seq n)).choose_spec.choose_spec.1
  obtain ⟨N,hN⟩ := DoubleRoots.tail k (fun n => (seq n).val.2) d hf.2.2 hs
  exact noFixed (fun n => (seq (N+n)).val.1) (fun n =>
    (step (seq (N+n))).choose_spec.choose_spec.2 (hN _ (Nat.le_add_right _ _)))

theorem result : Specs.GeoVolumeTwo.SURA12.result.{u} := by
  intro A ha hn h
  apply resolveOfClear A h
  by_contra bad
  let a : Node.{u} := ⟨A,ha,hn,h⟩
  have : IsAlgClosed (ResidueField A) := h.2.2.1
  obtain ⟨d,ic,no,co,di,si⟩ := hatData a
  obtain ⟨x,q,F,f,_,hq,nq,ho,hc,_,_,ker,lead⟩ := (DoubleEquation.result A h).2.2.2
  let j := algebraMap A (Hat A)
  let e := RingEquiv.ofBijective (ResidueField.map j) (AdicCompletion.residueField_map_bijective A)
  let c := F.comp C
  let r := e.symm.toRingHom.comp (residue (Hat A))
  have sectionC (u) : r (c u) = u := by
    obtain ⟨w,rfl⟩ := residue_surjective u
    have he : residue (Hat A) (c (residue A w)) = e (residue A w) := by
      change _ = ResidueField.map j (residue A w)
      rw [ResidueField.map_residue,← sub_eq_zero,← map_sub,residue_eq_zero_iff,
        AdicCompletion.maximalIdeal_eq_map]
      exact hc w
    exact (congrArg e.symm he).trans (e.symm_apply_apply _)
  let L : Place (ResidueField A) := ⟨.of (Hat A),inferInstance,d,ic,no,co,di,si,c,r,sectionC⟩
  let P : Frame (ResidueField A) := ⟨L,F,ho,fun _ => rfl⟩
  have act : Active P.toPlace := ⟨a,bad,rfl⟩
  obtain ⟨Q,eq⟩ := coordinates (ResidueField A) q hq
  have ne : Q.series ≠ 0 := by rw [← eq]; exact mt MvPolynomial.coe_eq_zero_iff.mp nq
  have ht : Tangent P Q := by
    refine ⟨f,?_,?_⟩
    · rw [Leading,← eq]; exact lead
    · change f ∈ RingHom.ker F
      rw [ker]; exact Ideal.subset_span rfl
  obtain ⟨W,g,hw⟩ := startSquare P Q act ht ne
  exact noDouble hw

end GeoVolumeTwo.SURA12
end
