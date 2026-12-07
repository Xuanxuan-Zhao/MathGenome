import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RepresentableProjectivePoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.RepresentableProjectivePoints

open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.ProjTwistingLine
open SchemeFoundations.LineBundleSpecs

open private isIso_sectionMap_iff isIso_of_locally_app nonvanishing_criterion
  pullbackSection_map pullbackSection_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private restrictModule_comp restrictModule_smul restrictModule_refl restrictRing_comp
  moduleHom_naturality restrictModule_add pullbackSection_restrict pullback_frame_bijective restrict_appLE
  appLE_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X Y Z : Scheme.{u}} {n : ℕ}

private theorem cover_of_generates (q : Tuple X n) :
    (⨆ i, nonvanishing (q.sectionAt i)) = ⊤ := by
  have h := (LineBundles.generationCover X q.line (ULift.{u} (Fin (n + 1)))
    (fun i => q.sectionAt i.down)).mp q.generates
  exact top_unique (h.ge.trans (iSup_le fun i =>
    le_iSup (fun k => nonvanishing (q.sectionAt k)) i.down))

private theorem generates_of_cover (L : LineBundle X) (s : Fin (n + 1) → Γ(L.val, ⊤))
    (h : (⨆ i, nonvanishing (s i)) = ⊤) :
    Generates L.val (fun i : ULift.{u} (Fin (n + 1)) => s i.down) := by
  apply (LineBundles.generationCover X L _ _).mpr
  exact top_unique (h.ge.trans (iSup_le fun i =>
    le_iSup (fun j : ULift.{u} (Fin (n + 1)) => nonvanishing (s j.down)) (ULift.up i)))

private theorem frame_le_nonvanishing {M : X.Modules} {U V : X.Opens} (h : V ≤ U)
    (s : Γ(M, U)) (hs : IsIso (sectionMap (restrictModule h s))) : V ≤ nonvanishing s :=
  le_sSup ⟨h, hs⟩

private theorem nonvanishing_frame {M : X.Modules} {U : X.Opens} (s : Γ(M, U)) :
    IsIso (sectionMap (restrictModule (LineBundles.nonvanishingLe X M U s) s)) :=
  LineBundles.nonvanishingTrivializes X M U s _

private theorem pullSection_restrict (f : X ⟶ Y) {M : Y.Modules} {U V : Y.Opens}
    (h : V ≤ U) (s : Γ(M, U)) :
    pullSection f (restrictModule h s) =
      restrictModule (f.preimage_mono h) (pullSection f s) :=
  pullbackSection_restrict f h s

private theorem pullSection_smul (f : X ⟶ Y) {M : Y.Modules} {U : Y.Opens}
    (a : Γ(Y, U)) (s : Γ(M, U)) :
    pullSection f (a • s) = f.app U a • pullSection f s := by
  exact ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app_smul a s

private theorem pullSection_restrict_smul (f : X ⟶ Y) {M : Y.Modules} {U : Y.Opens}
    {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) (a : Γ(Y, U)) (s : Γ(M, U)) :
    restrictModule h (pullSection f (a • s)) =
      f.appLE U V h a • restrictModule h (pullSection f s) := by
  rw [pullSection_smul, restrictModule_smul]
  rfl

private theorem pullSection_frame (f : X ⟶ Y) {M : Y.Modules} {U : Y.Opens}
    (s : Γ(M, U)) (hs : IsIso (sectionMap s)) : IsIso (sectionMap (pullSection f s)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro W hW
  exact pullback_frame_bijective f s hs hW

private theorem pullSection_nonvanishing_le (f : X ⟶ Y) {M : Y.Modules}
    (s : Γ(M, ⊤)) : f ⁻¹ᵁ nonvanishing s ≤ nonvanishing (pullSection f s) := by
  apply frame_le_nonvanishing (f.preimage_mono (LineBundles.nonvanishingLe Y M ⊤ s)) (pullSection f s)
  have e := pullSection_restrict f (LineBundles.nonvanishingLe Y M ⊤ s) s
  exact e ▸ pullSection_frame f _ (nonvanishing_frame s)

private theorem pullTuple_cover (f : X ⟶ Y) (q : Tuple Y n) :
    (⨆ i, nonvanishing (pullSection f (q.sectionAt i))) = ⊤ := by
  let V (i : Fin (n + 1)) : Y.Opens := nonvanishing (q.sectionAt i)
  have h : (⨆ i, f ⁻¹ᵁ V i) = ⊤ := f.iSup_preimage_eq_top (cover_of_generates q)
  exact top_unique (h.ge.trans (iSup_mono fun i => pullSection_nonvanishing_le f (q.sectionAt i)))

private def pullTuple (f : X ⟶ Y) (q : Tuple Y n) : Tuple X n := by
  let L := LineBundles.pullbackLineBundle f q.line
  let s (i : Fin (n + 1)) : Γ(L.val, ⊤) := pullSection f (q.sectionAt i)
  exact ⟨L, s, generates_of_cover L s (pullTuple_cover f q)⟩

theorem pullbackTuple : PullbackStatement.{u} :=
  fun f q => ⟨pullTuple f q, Iso.refl _, fun _ => rfl⟩

private theorem pullSection_map (f : X ⟶ Y) {A B : Y.Modules} (a : A ⟶ B)
    {U : Y.Opens} (s : Γ(A, U)) :
    ((Scheme.Modules.pullback f).map a).app (f ⁻¹ᵁ U) (pullSection f s) =
      pullSection f (a.app U s) :=
  pullbackSection_map f a U s

private theorem pullSection_comp (f : X ⟶ Y) (g : Y ⟶ Z) {M : Z.Modules}
    {U : Z.Opens} (s : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U)
      (pullSection (f ≫ g) s) = pullSection f (pullSection g s) :=
  pullbackSection_comp f g U s

private theorem pulledBack_class {f : X ⟶ Y} {a : Tuple Y n} {b : Tuple X n}
    (h : IsPulledBack f a b) : (pullTuple f a).toClass = b.toClass :=
  Quotient.sound (show (pullTuple f a).Isomorphic b from h)

private theorem isomorphic_pullTuple (f : X ⟶ Y) {a b : Tuple Y n}
    (h : a.Isomorphic b) : (pullTuple f a).Isomorphic (pullTuple f b) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(Scheme.Modules.pullback f).mapIso e, fun i => ?_⟩
  change ((Scheme.Modules.pullback f).map e.hom).app ⊤
    (pullSection f (a.sectionAt i)) = pullSection f (b.sectionAt i)
  exact (pullSection_map f e.hom (a.sectionAt i)).trans (congrArg (pullSection f) (he i))

private theorem pullTuple_comp (f : X ⟶ Y) (g : Y ⟶ Z) (q : Tuple Z n) :
    (pullTuple (f ≫ g) q).Isomorphic (pullTuple f (pullTuple g q)) :=
  ⟨(Scheme.Modules.pullbackComp f g).symm.app q.line.val, fun i =>
    pullSection_comp f g (q.sectionAt i)⟩

private theorem basicOpen_eq_inf_nonvanishing {M : X.Modules} (hM : IsLineBundle M)
    (s t : Γ(M, ⊤)) {U : X.Opens}
    (ht : IsIso (sectionMap (restrictModule (V := U) le_top t))) (a : Γ(X, U))
    (ha : restrictModule (V := U) le_top s = a • restrictModule (V := U) le_top t) :
    X.basicOpen a = U ⊓ nonvanishing s := by
  ext x
  change x ∈ X.basicOpen a ↔ x ∈ U ∧ x ∈ nonvanishing s
  have hEq : restrictSection (homOfLE (le_top : U ≤ ⊤)) s =
      a • restrictSection (homOfLE (le_refl U)) (restrictModule le_top t) := by
    change restrictModule le_top s = a • restrictModule le_rfl (restrictModule le_top t)
    rw [restrictModule_refl]
    exact ha
  constructor
  · intro hx
    have hxU := X.basicOpen_le a hx
    exact ⟨hxU, (nonvanishing_criterion hM s (restrictModule le_top t) ht
      le_top le_rfl a hEq x hxU).mpr hx⟩
  · rintro ⟨hxU, hx⟩
    exact (nonvanishing_criterion hM s (restrictModule le_top t) ht
      le_top le_rfl a hEq x hxU).mp hx

private theorem coefficient_bijective (q : Tuple X n) (i : Fin (n + 1))
    {W : X.Opens} (h : W ≤ nonvanishing (q.sectionAt i)) :
    Function.Bijective (fun a : Γ(X, W) => a • restrictModule (V := W) le_top (q.sectionAt i)) := by
  have h' := (isIso_sectionMap_iff _).mp (nonvanishing_frame (q.sectionAt i)) W h
  change Function.Bijective (fun a : Γ(X, W) =>
    a • restrictModule h (restrictModule (V := nonvanishing (q.sectionAt i)) le_top (q.sectionAt i))) at h'
  simpa only [restrictModule_comp] using h'

private def coefficient (q : Tuple X n) (i k : Fin (n + 1)) :
    Γ(X, nonvanishing (q.sectionAt i)) :=
  ((coefficient_bijective q i le_rfl).surjective (restrictModule le_top (q.sectionAt k))).choose

private theorem coefficient_spec (q : Tuple X n) (i k : Fin (n + 1)) :
    coefficient q i k • restrictModule (V := nonvanishing (q.sectionAt i)) le_top (q.sectionAt i) =
      restrictModule le_top (q.sectionAt k) :=
  ((coefficient_bijective q i le_rfl).surjective (restrictModule le_top (q.sectionAt k))).choose_spec

private theorem coefficient_injective (q : Tuple X n) (i : Fin (n + 1))
    {W : X.Opens} (h : W ≤ nonvanishing (q.sectionAt i)) :
    Function.Injective (fun a : Γ(X, W) => a • restrictModule (V := W) le_top (q.sectionAt i)) :=
  (coefficient_bijective q i h).injective

private theorem coefficient_self (q : Tuple X n) (i : Fin (n + 1)) : coefficient q i i = 1 :=
  coefficient_injective q i le_rfl ((coefficient_spec q i i).trans (one_smul _ _).symm)

private theorem coefficient_basicOpen (q : Tuple X n) (i j : Fin (n + 1)) :
    X.basicOpen (coefficient q i j) =
      nonvanishing (q.sectionAt i) ⊓ nonvanishing (q.sectionAt j) :=
  basicOpen_eq_inf_nonvanishing q.line.property _ _ (nonvanishing_frame _)
    _ (coefficient_spec q i j).symm

private theorem coefficient_spec_restrict (q : Tuple X n) (i k : Fin (n + 1))
    {W : X.Opens} (h : W ≤ nonvanishing (q.sectionAt i)) :
    restrictRing h (coefficient q i k) • restrictModule (V := W) le_top (q.sectionAt i) =
      restrictModule le_top (q.sectionAt k) := by
  have e := congrArg (restrictModule (M := q.line.val) h) (coefficient_spec q i k)
  simpa only [restrictModule_smul, restrictModule_comp] using e

private theorem coefficient_mul (q : Tuple X n) (i j k : Fin (n + 1))
    {W : X.Opens} (hi : W ≤ nonvanishing (q.sectionAt i))
    (hj : W ≤ nonvanishing (q.sectionAt j)) :
    restrictRing hj (coefficient q j k) * restrictRing hi (coefficient q i j) =
      restrictRing hi (coefficient q i k) := by
  apply coefficient_injective q i hi
  change (_ * _) • restrictModule (V := W) le_top (q.sectionAt i) =
    restrictRing hi (coefficient q i k) • restrictModule (V := W) le_top (q.sectionAt i)
  rw [mul_smul, coefficient_spec_restrict, coefficient_spec_restrict, coefficient_spec_restrict]

private theorem pullSection_nonvanishing (f : X ⟶ Y) (q : Tuple Y n) (i : Fin (n + 1)) :
    nonvanishing (pullSection f (q.sectionAt i)) = f ⁻¹ᵁ nonvanishing (q.sectionAt i) := by
  apply le_antisymm _ (pullSection_nonvanishing_le _ _)
  intro x hx
  have htop := f.iSup_preimage_eq_top (cover_of_generates q)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (htop.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial))
  let V := nonvanishing (q.sectionAt j)
  let U := f ⁻¹ᵁ V
  let a := coefficient q j i
  have hframe : IsIso (sectionMap
      (restrictModule (V := U) le_top (pullSection f (q.sectionAt j)))) := by
    rw [← show pullSection f (restrictModule (V := V) le_top (q.sectionAt j)) = _ from
      pullSection_restrict f (le_top : V ≤ ⊤) (q.sectionAt j)]
    exact pullSection_frame f _ (nonvanishing_frame _)
  have heq :
      restrictModule (V := U) le_top (pullSection f (q.sectionAt i)) =
        f.app V a • restrictModule le_top (pullSection f (q.sectionAt j)) := by
    have e := congrArg (pullSection f) (coefficient_spec q j i).symm
    simpa only [pullSection_restrict, pullSection_smul] using e
  have h₁ := basicOpen_eq_inf_nonvanishing (pullTuple f q).line.property
    (pullSection f (q.sectionAt i)) (pullSection f (q.sectionAt j)) hframe (f.app V a) heq
  have h₂ : x ∈ X.basicOpen (f.app V a) := h₁.symm ▸ (show
    x ∈ U ⊓ nonvanishing (pullSection f (q.sectionAt i)) from ⟨hj, hx⟩)
  rw [← Scheme.preimage_basicOpen, coefficient_basicOpen] at h₂
  exact h₂.2

section Charts

variable {S : Scheme.{u}} (C : StandardCharts S n)

private def chartIso (i : Fin (n + 1)) :
    (C.opens i).toScheme ≅ AffineSpace (ULift.{u} (CoordinateIndices i)) S :=
  (C.affineIso i) ≪≫ Classical.choose (C.affineCoordinates i)

private theorem chartIso_over (i : Fin (n + 1)) :
    (chartIso C i).hom ≫ AffineSpace (ULift.{u} (CoordinateIndices i)) S ↘ S =
      (C.opens i).ι ≫ (P (S := S) n).hom := by
  change ((C.affineIso i).hom ≫ (Classical.choose (C.affineCoordinates i)).hom) ≫ _ = _
  rw [Category.assoc, (Classical.choose_spec (C.affineCoordinates i)).1, C.over]

private theorem chartIso_coord (i : Fin (n + 1)) (k : CoordinateIndices i) :
    (chartIso C i).hom.appTop (AffineSpace.coord S (ULift.up k)) =
      (C.opens i).topIso.inv (C.coord i k) := by
  apply (ConcreteCategory.bijective_of_isIso (C.opens i).topIso.hom).injective
  exact ((Classical.choose_spec (C.affineCoordinates i)).2 k).trans
    (CommRingCat.hom_inv_apply _ _).symm

open private inclusion_appLE_top appLE_of_hom_eq from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

private theorem appLE_top_top (a : X ⟶ Y) (h : (⊤ : X.Opens) ≤ a ⁻¹ᵁ (⊤ : Y.Opens)) :
    a.appLE ⊤ ⊤ h = a.appTop := by
  exact Scheme.Hom.appLE_eq_app (U := ⊤) a

private theorem inclusion_pull_coord {W : Y.Opens} (a : X ⟶ W.toScheme)
    (r : Γ(Y, W)) (h : ⊤ ≤ (a ≫ W.ι) ⁻¹ᵁ W) :
    (a ≫ W.ι).appLE W ⊤ h r = a.appTop (W.topIso.inv r) := by
  have w := Scheme.Hom.appLE_comp_appLE a W.ι W ⊤ ⊤ (by simp) (by simp)
  rw [inclusion_appLE_top, appLE_top_top] at w
  exact congrArg (fun m : Γ(Y, W) ⟶ Γ(X, ⊤) => m r) w.symm

private theorem chart_hom_ext (i : Fin (n + 1))
    {a b : X ⟶ (P (S := S) n).left}
    (ha : ⊤ ≤ a ⁻¹ᵁ C.opens i) (hb : ⊤ ≤ b ⁻¹ᵁ C.opens i)
    (hbase : a ≫ (P (S := S) n).hom = b ≫ (P (S := S) n).hom)
    (hcoord : ∀ k, a.appLE (C.opens i) ⊤ ha (C.coord i k) =
      b.appLE (C.opens i) ⊤ hb (C.coord i k)) : a = b := by
  let U := C.opens i
  let a' := a.resLE U ⊤ ha
  let b' := b.resLE U ⊤ hb
  have h : a' = b' := by
    apply (cancel_mono (chartIso C i).hom).mp
    apply AffineSpace.hom_ext
    · dsimp only [a', b']
      rw [Category.assoc, Category.assoc, chartIso_over, Scheme.Hom.resLE_comp_ι_assoc,
        Scheme.Hom.resLE_comp_ι_assoc, hbase]
    · rintro ⟨k⟩
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, chartIso_coord]
      change a'.appTop (U.topIso.inv (C.coord i k)) = b'.appTop (U.topIso.inv (C.coord i k))
      dsimp only [a', b', Scheme.Hom.appTop]
      rw [Scheme.Hom.resLE_app_top, Scheme.Hom.resLE_app_top]
      simp only [CommRingCat.comp_apply, CommRingCat.hom_inv_apply, U, hcoord]
  have c := congrArg (fun t : (⊤ : X.Opens).toScheme ⟶ U.toScheme => t ≫ U.ι) h
  dsimp only [a', b'] at c
  rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι] at c
  let : IsIso (⊤ : X.Opens).ι := inferInstanceAs (IsIso (Scheme.topIso X).hom)
  exact (cancel_epi (⊤ : X.Opens).ι).mp c

private theorem exists_chart_hom (i : Fin (n + 1)) (p : X ⟶ S)
    (r : Fin (n + 1) → Γ(X, ⊤)) (hii : r i = 1) :
    ∃ (a : X ⟶ (P (S := S) n).left)
      (ha : ⊤ ≤ a ⁻¹ᵁ C.opens i),
      a ≫ (P (S := S) n).hom = p ∧
      ∀ k, a.appLE (C.opens i) ⊤ ha (C.coord i k) = r k := by
  let v (k : ULift.{u} (CoordinateIndices i)) := r k.down
  let m := AffineSpace.homOfVector p v
  let U := C.opens i
  let a := m ≫ (chartIso C i).inv
  refine ⟨a ≫ U.ι, fun x _ => (a x).2, ?_, fun k => ?_⟩
  · have h := AffineSpace.homOfVector_over p v
    change m ≫ _ = p at h
    change (a ≫ (C.opens i).ι) ≫ (P (S := S) n).hom = _
    rw [Category.assoc, ← chartIso_over C i]
    simpa [a, Category.assoc] using h
  · by_cases h : k = i
    · subst k
      rw [C.self, map_one, hii]
    · rw [inclusion_pull_coord, ← chartIso_coord C i ⟨k, h⟩]
      have hm : a ≫ (chartIso C i).hom = m := by simp [a]
      rw [← show (a ≫ (chartIso C i).hom).appTop _ =
        a.appTop ((chartIso C i).hom.appTop (AffineSpace.coord S (ULift.up ⟨k, h⟩))) from rfl, hm]
      exact AffineSpace.homOfVector_appTop_coord p v _

private theorem homOfLE_topIso {U V : X.Opens} (h : U ≤ V) (r : Γ(X, V)) :
    (X.homOfLE h).appTop (V.topIso.inv r) = U.topIso.inv (restrictRing h r) := by
  unfold restrictRing
  rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv,
    ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  rfl

private theorem appLE_homOfLE_comp {U V : X.Opens} (h : U ≤ V)
    (a : V.toScheme ⟶ Y) {W : Y.Opens} (ha : ⊤ ≤ a ⁻¹ᵁ W)
    (hb : ⊤ ≤ (X.homOfLE h ≫ a) ⁻¹ᵁ W) (r : Γ(Y, W)) :
    (X.homOfLE h ≫ a).appLE W ⊤ hb r =
      U.topIso.inv (restrictRing h (V.topIso.hom (a.appLE W ⊤ ha r))) := by
  have e := Scheme.Hom.appLE_comp_appLE (X.homOfLE h) a W ⊤ ⊤ ha (by simp)
  rw [appLE_top_top] at e
  rw [← congrArg (fun m : Γ(Y, W) ⟶ Γ(U.toScheme, ⊤) => m r) e, CommRingCat.comp_apply,
    ← homOfLE_topIso, CommRingCat.inv_hom_apply]

private abbrev generatorOpen {T : Over S} (q : Tuple T.left n) (i : Fin (n + 1)) :=
  nonvanishing (q.sectionAt i)

private def generatorCover {T : Over S} (q : Tuple T.left n) : T.left.OpenCover :=
  T.left.openCoverOfIsOpenCover (generatorOpen q) (cover_of_generates q)

private theorem localChart_exists {T : Over S} (q : Tuple T.left n) (i : Fin (n + 1)) :
    ∃ (a : (generatorOpen q i).toScheme ⟶ (P (S := S) n).left)
      (ha : ⊤ ≤ a ⁻¹ᵁ C.opens i),
      a ≫ (P (S := S) n).hom = (generatorOpen q i).ι ≫ T.hom ∧
      ∀ k, a.appLE (C.opens i) ⊤ ha (C.coord i k) =
        (generatorOpen q i).topIso.inv (coefficient q i k) :=
  exists_chart_hom C i ((generatorOpen q i).ι ≫ T.hom)
    (fun k => (generatorOpen q i).topIso.inv (coefficient q i k))
    (by rw [coefficient_self, map_one])

private def localChart {T : Over S} (q : Tuple T.left n) (i : Fin (n + 1)) :
    (generatorOpen q i).toScheme ⟶ (P (S := S) n).left :=
  (localChart_exists C q i).choose

private theorem localChart_into {T : Over S} (q : Tuple T.left n) (i : Fin (n + 1)) :
    ⊤ ≤ localChart C q i ⁻¹ᵁ C.opens i :=
  (localChart_exists C q i).choose_spec.choose

private theorem localChart_base {T : Over S} (q : Tuple T.left n) (i : Fin (n + 1)) :
    localChart C q i ≫ (P (S := S) n).hom = (generatorOpen q i).ι ≫ T.hom :=
  (localChart_exists C q i).choose_spec.choose_spec.1

private theorem localChart_coord {T : Over S} (q : Tuple T.left n) (i k : Fin (n + 1)) :
    (localChart C q i).appLE _ ⊤ (localChart_into C q i) (C.coord i k) =
      (generatorOpen q i).topIso.inv (coefficient q i k) :=
  (localChart_exists C q i).choose_spec.choose_spec.2 k

private theorem localChart_preimage {T : Over S} (q : Tuple T.left n) (i j : Fin (n + 1)) :
    localChart C q i ⁻¹ᵁ C.opens j = (generatorOpen q i).ι ⁻¹ᵁ generatorOpen q j := by
  let U := generatorOpen q i
  let a := localChart C q i
  have hi : a ⁻¹ᵁ C.opens i = ⊤ := top_unique (localChart_into C q i)
  have e := Scheme.basicOpen_appLE a ⊤ (C.opens i) (localChart_into C q i) (C.coord i j)
  have e' := Scheme.basicOpen_appLE U.ι ⊤ U (by simp) (coefficient q i j)
  rw [localChart_coord, SchemeFoundations.RelativeProjectiveSpace.standardCharts_overlapOpen,
    Scheme.Hom.preimage_inf, hi, top_inf_eq, top_inf_eq] at e
  rw [inclusion_appLE_top, coefficient_basicOpen, Scheme.Hom.preimage_inf,
    Scheme.Opens.ι_preimage_self, top_inf_eq, top_inf_eq] at e'
  exact e.symm.trans e'

private theorem localChart_compatible {T : Over S} (q : Tuple T.left n) (i j : Fin (n + 1)) :
    T.left.homOfLE (inf_le_left : generatorOpen q i ⊓ generatorOpen q j ≤ generatorOpen q i) ≫
        localChart C q i =
      T.left.homOfLE (inf_le_right : generatorOpen q i ⊓ generatorOpen q j ≤ generatorOpen q j) ≫
        localChart C q j := by
  let W := generatorOpen q i ⊓ generatorOpen q j
  let a := T.left.homOfLE (inf_le_left : W ≤ generatorOpen q i) ≫ localChart C q i
  let b := T.left.homOfLE (inf_le_right : W ≤ generatorOpen q j) ≫ localChart C q j
  have ha₁ : ⊤ ≤ a ⁻¹ᵁ C.opens i := fun z _ =>
    localChart_into C q i (show T.left.homOfLE inf_le_left z ∈ ⊤ from trivial)
  have hb₂ : ⊤ ≤ b ⁻¹ᵁ C.opens j := fun z _ =>
    localChart_into C q j (show T.left.homOfLE inf_le_right z ∈ ⊤ from trivial)
  have hb₁ : ⊤ ≤ b ⁻¹ᵁ C.opens i := by
    change ⊤ ≤ T.left.homOfLE inf_le_right ⁻¹ᵁ (localChart C q j ⁻¹ᵁ C.opens i)
    rw [localChart_preimage, ← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
    exact fun z _ => z.2.1
  apply chart_hom_ext C i ha₁ hb₁
  · simp [a, b, Category.assoc, localChart_base]
  · intro k
    let O := C.opens j ⊓ C.opens i
    have hb : ⊤ ≤ b ⁻¹ᵁ O := fun z hz => ⟨hb₂ hz, hb₁ hz⟩
    let φ := b.appLE O ⊤ hb
    have e := congrArg (fun r : Γ((P (S := S) n).left, O) => φ r) (C.overlap j i k)
    change φ (restrictRing inf_le_right (C.coord i k) *
        restrictRing inf_le_left (C.coord j i)) = φ (restrictRing inf_le_left (C.coord j k)) at e
    rw [map_mul, appLE_restrict, appLE_restrict, appLE_restrict] at e
    have hu := (C.overlapUnit j i).map φ.hom
    change IsUnit (φ (restrictRing inf_le_left (C.coord j i))) at hu
    rw [appLE_restrict] at hu
    apply hu.mul_left_inj.mp
    refine Eq.trans ?_ e.symm
    have hi (l : Fin (n + 1)) :
        a.appLE (C.opens i) ⊤ ha₁ (C.coord i l) =
          W.topIso.inv (restrictRing inf_le_left (coefficient q i l)) := by
      rw [appLE_homOfLE_comp inf_le_left _ (localChart_into C q i), localChart_coord,
        CommRingCat.hom_inv_apply]
    have hj (l : Fin (n + 1)) :
        b.appLE (C.opens j) ⊤ hb₂ (C.coord j l) =
          W.topIso.inv (restrictRing inf_le_right (coefficient q j l)) := by
      rw [appLE_homOfLE_comp inf_le_right _ (localChart_into C q j), localChart_coord,
        CommRingCat.hom_inv_apply]
    rw [hi, hj, hj, ← map_mul, coefficient_mul q j i k]

private theorem chartMap_exists {T : Over S} (q : Tuple T.left n) :
    ∃ f : T ⟶ P (S := S) n, HasChartCoordinates C q f := by
  let O := generatorOpen q
  let 𝒰 := generatorCover q
  have hcompat (i j : Fin (n + 1)) :
      pullback.fst (O i).ι (O j).ι ≫ localChart C q i =
        pullback.snd (O i).ι (O j).ι ≫ localChart C q j := by
    let h := isPullback_opens_inf (O i) (O j)
    exact (cancel_epi h.isoPullback.hom).mp (by
      rw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
      exact localChart_compatible C q i j)
  let f := 𝒰.glueMorphisms (localChart C q) hcompat
  have hloc (i : Fin (n + 1)) : (O i).ι ≫ f = localChart C q i :=
    𝒰.ι_glueMorphisms _ hcompat i
  have hbase : f ≫ (P (S := S) n).hom = T.hom := by
    refine 𝒰.hom_ext _ _ (fun i => ?_)
    change (O i).ι ≫ _ = (O i).ι ≫ T.hom
    rw [← Category.assoc, hloc, localChart_base]
  refine ⟨Over.homMk f hbase, fun j => ?_⟩
  change ∃ h : O j = f ⁻¹ᵁ C.opens j, _
  have h (i : Fin (n + 1)) : (O i).ι ⁻¹ᵁ (f ⁻¹ᵁ C.opens j) = (O i).ι ⁻¹ᵁ O j := by
    rw [← Scheme.Hom.comp_preimage, hloc, localChart_preimage]
  have he : O j = f ⁻¹ᵁ C.opens j := by
    ext x
    have hx : x ∈ ⨆ i, O i := (cover_of_generates q).symm ▸ (show x ∈ (⊤ : T.left.Opens) from trivial)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact (SetLike.ext_iff.mp (h i) (⟨x, hi⟩ : O i)).symm
  refine ⟨he, fun k => ?_⟩
  change restrictModule le_top (q.sectionAt k) =
    f.appLE (C.opens j) (O j) he.le (C.coord j k) • restrictModule le_top (q.sectionAt j)
  have eq := Scheme.Hom.appLE_comp_appLE (O j).ι f (C.opens j) (O j) ⊤ he.le (by simp)
  rw [inclusion_appLE_top, appLE_of_hom_eq (hloc j) _ (localChart_into C q j)] at eq
  have eq' := congrArg (fun m : Γ((P (S := S) n).left, C.opens j) ⟶ Γ((O j).toScheme, ⊤) =>
    m (C.coord j k)) eq
  rw [CommRingCat.comp_apply, localChart_coord] at eq'
  rw [(ConcreteCategory.bijective_of_isIso (O j).topIso.inv).injective eq']
  exact (coefficient_spec q j k).symm

private theorem chartMap_unique {T : Over S} (q : Tuple T.left n)
    {f g : T ⟶ P (S := S) n} (hf : HasChartCoordinates C q f) (hg : HasChartCoordinates C q g) :
    f = g := by
  apply Over.OverMorphism.ext
  refine (generatorCover q).hom_ext _ _ (fun i => ?_)
  obtain ⟨hf', hfc⟩ := hf i
  obtain ⟨hg', hgc⟩ := hg i
  let O := generatorOpen q i
  have hfi : ⊤ ≤ (O.ι ≫ f.left) ⁻¹ᵁ C.opens i :=
    fun z _ => hf'.le z.2
  have hgi : ⊤ ≤ (O.ι ≫ g.left) ⁻¹ᵁ C.opens i :=
    fun z _ => hg'.le z.2
  change O.ι ≫ f.left = O.ι ≫ g.left
  apply chart_hom_ext C i hfi hgi
  · simp [Category.assoc]
  · intro k
    have e := coefficient_injective q i le_rfl ((hfc k).symm.trans (hgc k))
    have ef := Scheme.Hom.appLE_comp_appLE O.ι f.left (C.opens i) O ⊤ hf'.le (by simp)
    have eg := Scheme.Hom.appLE_comp_appLE O.ι g.left (C.opens i) O ⊤ hg'.le (by simp)
    rw [inclusion_appLE_top] at ef eg
    exact (congrArg (fun m : Γ((P (S := S) n).left, C.opens i) ⟶ Γ(O.toScheme, ⊤) =>
      m (C.coord i k)) ef.symm).trans ((congrArg O.topIso.inv e).trans
      (congrArg (fun m : Γ((P (S := S) n).left, C.opens i) ⟶ Γ(O.toScheme, ⊤) =>
        m (C.coord i k)) eg))

theorem chartMap : ChartMapStatement.{u} := by
  intro S n C T q
  obtain ⟨f, hf⟩ := chartMap_exists C q
  exact ⟨f, hf, fun _ hg => chartMap_unique C q hg hf⟩

end Charts

section PullbackCoordinates

variable {S : Scheme.{u}} {C : StandardCharts S n} {T T' : Over S}

private theorem chartCoordinates_pullback (q : Tuple T.left n) (f : T ⟶ P (S := S) n)
    (hq : HasChartCoordinates C q f) (g : T' ⟶ T) :
    HasChartCoordinates C (pullTuple g.left q) (g ≫ f) := by
  intro i
  obtain ⟨hU, hcoord⟩ := hq i
  let U := nonvanishing (q.sectionAt i)
  let V := nonvanishing ((pullTuple g.left q).sectionAt i)
  have hh : V = g.left ⁻¹ᵁ U := pullSection_nonvanishing g.left q i
  have hv : V = (g ≫ f).left ⁻¹ᵁ C.opens i := hh.trans
    (congrArg (fun W => g.left ⁻¹ᵁ W) hU)
  refine ⟨hv, fun k => ?_⟩
  change restrictModule (V := V) le_top (pullSection g.left (q.sectionAt k)) =
    (g.left ≫ f.left).appLE _ V hv.le (C.coord i k) •
      restrictModule le_top (pullSection g.left (q.sectionAt i))
  have he := congrArg (fun s : Γ(q.line.val, U) =>
    restrictModule hh.le (pullSection g.left s)) (hcoord k)
  rw [pullSection_restrict_smul, pullSection_restrict, restrictModule_comp,
    pullSection_restrict, restrictModule_comp] at he
  rw [← Scheme.Hom.appLE_comp_appLE, CommRingCat.comp_apply]
  exact he

private theorem pullSection_id {M : X.Modules} {U : X.Opens} (s : Γ(M, U)) :
    ((Scheme.Modules.pullbackId X).hom.app M).app U (pullSection (𝟙 X) s) = s := by
  have h := unit_conjugateEquiv (.id : 𝟭 X.Modules ⊣ 𝟭 X.Modules)
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
    (Scheme.Modules.pullbackId X).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  exact (congrArg (fun t => Scheme.Modules.Hom.app t U s) h).symm

private theorem pullSection_cancel {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (M : X.Modules) :
    ∃ a : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅ M,
      ∀ s : Γ(M, ⊤), a.hom.app ⊤ (pullSection f (pullSection g s)) = s := by
  let b : (Scheme.Modules.pullback (f ≫ g)).obj M ≅ M :=
    (Scheme.Modules.pullbackCongr h).app M ≪≫ (Scheme.Modules.pullbackId X).app M
  have hb' (k : X ⟶ X) (hk : k = 𝟙 X) (s : Γ(M, ⊤)) :
      (((Scheme.Modules.pullbackCongr hk).app M) ≪≫ (Scheme.Modules.pullbackId X).app M).hom.app
        ⊤ (pullSection k s) = s := by
    subst k
    exact pullSection_id s
  have hb (s : Γ(M, ⊤)) : b.hom.app ⊤ (pullSection (f ≫ g) s) = s := hb' _ h s
  let a := (Scheme.Modules.pullbackComp f g).app M ≪≫ b
  refine ⟨a, fun s => ?_⟩
  rw [← pullSection_comp f g s]
  have e := (Scheme.Modules.pullbackComp f g).inv_hom_id_app M
  exact (congrArg (fun t => b.hom.app ⊤ (Scheme.Modules.Hom.app t ⊤
    (pullSection (f ≫ g) s))) e).trans (hb s)

end PullbackCoordinates

section Universal

open private chart_affineRatio gluing_chart_range appLE_of_hom_eq from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open private affine_refinement_cover from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

variable {S : Scheme.{u}} (C : StandardCharts S n)

private theorem polynomial_generatedInDegreeOne :
    GeneratedInDegreeOne (polynomialAlgebra C) := by
  intro U
  let B := polynomialAlgebra C
  let A := Algebra.adjoin (B.grading U.1 0)
    (Set.range (fun x : B.grading U.1 1 => (x : B.ring U.1)))
  apply top_unique
  intro p _
  change p ∈ A
  change MvPolynomial (Fin (n + 1)) Γ(S, U.1) at p
  refine MvPolynomial.induction_on (motive := fun p => p ∈ A) p ?_ ?_ ?_
  · intro a
    exact A.algebraMap_mem (⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ _⟩ :
      B.grading U.1 0)
  · intro p q hp hq
    exact A.add_mem hp hq
  · intro p i hp
    exact A.mul_mem hp (Algebra.subset_adjoin ⟨variableOn C U i, rfl⟩)

private theorem restrict_variableOn {U V : S.affineOpens} (h : V ≤ U) (i : Fin (n + 1)) :
    resDegreeOne (polynomialAlgebra C) h (variableOn C U i) = variableOn C V i := by
  apply Subtype.ext
  exact MvPolynomial.map_X _ i

variable {C}
variable {G : Specs.SchemeFoundations.RelativeProj.Gluing (polynomialAlgebra C) (Specs.SchemeFoundations.RelativeProj.relativeProj S (polynomialAlgebra C))}
variable {M : (Specs.SchemeFoundations.ProjTwistingLine.X (polynomialAlgebra C)).Modules} (d : TwistingData G M)

private theorem variable_glues (i : Fin (n + 1)) :
    ∃! s : Γ(M, ⊤), ∀ U : S.affineOpens,
      restrictModule le_top s = d.sections U (variableOn C U i) := by
  let B := polynomialAlgebra C
  let Z := Specs.SchemeFoundations.ProjTwistingLine.X B
  let F : TopCat.Sheaf Ab (Z : TopCat.{u}) := ⟨M.presheaf, M.isSheaf⟩
  let O := pullbackOpen B
  refine F.existsUnique_gluing' O ⊤ (fun _ => homOfLE le_top)
    ((Specs.SchemeFoundations.RelativeProj.relativeProj S B).hom.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)).ge
    _ (fun U V => ?_)
  let W := O U ⊓ O V
  let J := {K : S.affineOpens // K.1 ≤ U.1 ⊓ V.1}
  have hW : W ≤ (Specs.SchemeFoundations.RelativeProj.relativeProj S B).hom ⁻¹ᵁ (U.1 ⊓ V.1) := le_rfl
  apply F.eq_of_locally_eq' (fun K : J => W ⊓ O K.1) W (fun _ => homOfLE inf_le_left)
    (affine_refinement_cover hW)
  intro K
  change restrictModule (V := W ⊓ O K.1) inf_le_left
    (restrictModule (V := W) inf_le_left (d.sections U (variableOn C U i))) =
    restrictModule inf_le_left (restrictModule (V := W) inf_le_right (d.sections V (variableOn C V i)))
  rw [restrictModule_comp, restrictModule_comp]
  let hU : K.1 ≤ U := K.2.trans inf_le_left
  let hV : K.1 ≤ V := K.2.trans inf_le_right
  have eU := congrArg (restrictModule (M := M) (inf_le_right : W ⊓ O K.1 ≤ O K.1))
    (d.restrict_sections hU (variableOn C U i))
  have eV := congrArg (restrictModule (M := M) (inf_le_right : W ⊓ O K.1 ≤ O K.1))
    (d.restrict_sections hV (variableOn C V i))
  rw [restrict_variableOn] at eU eV
  simpa only [restrictModule_comp] using eU.trans eV.symm

private def variableSection (i : Fin (n + 1)) : Γ(M, ⊤) :=
  (variable_glues d i).exists.choose

private theorem variableSection_restrict (U : S.affineOpens) (i : Fin (n + 1)) :
    restrictModule (V := pullbackOpen (polynomialAlgebra C) U) le_top (variableSection d i) =
      d.sections U (variableOn C U i) :=
  (variable_glues d i).exists.choose_spec U

variable (e : Specs.SchemeFoundations.RelativeProj.relativeProj S (polynomialAlgebra C) ≅ P (S := S) n)
variable (he : ∀ U : S.affineOpens, G.ι.app U ≫ e.hom.left = C.gluing.ι.app U)

private abbrev preimageChart (i : Fin (n + 1)) := e.hom.left ⁻¹ᵁ C.opens i

include he in
private theorem local_standardOpen (U : S.affineOpens) (i : Fin (n + 1)) :
    standardOpen G U (variableOn C U i) =
      preimageChart e i ⊓ pullbackOpen (polynomialAlgebra C) U := by
  let := (polynomialAlgebra C).graded U.1
  have hpre : G.ι.app U ⁻¹ᵁ preimageChart e i =
      Proj.basicOpen ((polynomialAlgebra C).grading U.1) (MvPolynomial.X i) := by
    rw [preimageChart, ← Scheme.Hom.comp_preimage, he]
    exact C.localOpen U i
  unfold standardOpen
  change (G.ι.app U) ''ᵁ Proj.basicOpen _ (MvPolynomial.X i) = _
  rw [← hpre, Scheme.Hom.image_preimage_eq_opensRange_inf, inf_comm]
  congr 1
  exact SetLike.coe_injective (gluing_chart_range G U)

include he in
private theorem local_standardRatio (U : S.affineOpens) (i k : Fin (n + 1)) :
    let W := standardOpen G U (variableOn C U i)
    ∀ h : W ≤ preimageChart e i,
      e.hom.left.appLE _ W h (C.coord i k) = chartRatio G U (variableOn C U i) (variableOn C U k) := by
  intro W h
  let B := polynomialAlgebra C
  let := B.graded U.1
  let j := G.ι.app U
  let O := Proj.basicOpen (B.grading U.1) (MvPolynomial.X i)
  change _ = (j.appIso O).inv _
  apply (ConcreteCategory.bijective_of_isIso (j.appIso O).hom).injective
  rw [CommRingCat.hom_inv_apply]
  have hj : O ≤ j ⁻¹ᵁ W := fun x hx => ⟨x, hx, rfl⟩
  have hh : O ≤ C.gluing.ι.app U ⁻¹ᵁ C.opens i := (C.localOpen U i).ge
  have v := Scheme.Hom.appLE_comp_appLE j e.hom.left (C.opens i) W O h hj
  have japp : (j.appIso O).hom = j.appLE W O hj := j.appIso_hom' O
  have v' := v.trans (appLE_of_hom_eq (he U) _ hh)
  rw [japp]
  exact (congrArg (fun m : Γ((P (S := S) n).left, C.opens i) ⟶ Γ(B.chart U, O) =>
    m (C.coord i k)) v').trans (chart_affineRatio C U i k hh)

include he in
private theorem chart_frame_le (i : Fin (n + 1)) :
    preimageChart e i ≤ nonvanishing (variableSection d i) := by
  intro x hx
  let B := polynomialAlgebra C
  have ht := (Specs.SchemeFoundations.RelativeProj.relativeProj S B).hom.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)
  obtain ⟨U, hU⟩ := Opens.mem_iSup.mp (ht.symm ▸
    (show x ∈ (⊤ : (Specs.SchemeFoundations.ProjTwistingLine.X B).Opens) from trivial))
  let W := standardOpen G U (variableOn C U i)
  have hW : x ∈ W := by
    change x ∈ standardOpen G U (variableOn C U i)
    rw [local_standardOpen e he U i]
    exact ⟨hx, hU⟩
  apply frame_le_nonvanishing (V := W) le_top (variableSection d i) _ hW
  rw [← restrictModule_comp (standardOpen_le G U (variableOn C U i)) le_top,
    variableSection_restrict]
  exact d.isFrame U (variableOn C U i)

include he in
private theorem chart_frame (i : Fin (n + 1)) :
    IsIso (sectionMap (restrictModule (V := preimageChart e i) le_top (variableSection d i))) := by
  apply (isIso_sectionMap_iff _).mpr
  intro W hW
  have h := hW.trans (chart_frame_le d e he i)
  have hb := (isIso_sectionMap_iff _).mp (nonvanishing_frame (variableSection d i)) W h
  change Function.Bijective (fun a : Γ(Specs.SchemeFoundations.ProjTwistingLine.X (polynomialAlgebra C), W) =>
    a • restrictModule h (restrictModule le_top (variableSection d i))) at hb
  change Function.Bijective (fun a : Γ(Specs.SchemeFoundations.ProjTwistingLine.X (polynomialAlgebra C), W) =>
    a • restrictModule hW (restrictModule le_top (variableSection d i)))
  simpa only [restrictModule_comp] using hb

include he in
private theorem variable_chart_equation (i k : Fin (n + 1)) :
    restrictModule (V := preimageChart e i) le_top (variableSection d k) =
      e.hom.left.app (C.opens i) (C.coord i k) •
        restrictModule (V := preimageChart e i) le_top (variableSection d i) := by
  let B := polynomialAlgebra C
  let Z := Specs.SchemeFoundations.ProjTwistingLine.X B
  let F : TopCat.Sheaf Ab (Z : TopCat.{u}) := ⟨M.presheaf, M.isSheaf⟩
  let V := preimageChart e i
  let W (U : S.affineOpens) := standardOpen G U (variableOn C U i)
  have hW (U : S.affineOpens) : W U ≤ V := (local_standardOpen e he U i).le.trans inf_le_left
  have hCover : V ≤ ⨆ U, W U := by
    intro x hx
    have ht := (Specs.SchemeFoundations.RelativeProj.relativeProj S B).hom.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)
    obtain ⟨U, hU⟩ := Opens.mem_iSup.mp (ht.symm ▸ (show x ∈ (⊤ : Z.Opens) from trivial))
    refine Opens.mem_iSup.mpr ⟨U, ?_⟩
    change x ∈ standardOpen G U (variableOn C U i)
    rw [local_standardOpen e he U i]
    exact ⟨hx, hU⟩
  apply F.eq_of_locally_eq' W V (fun U => homOfLE (hW U)) hCover
  intro U
  change restrictModule (hW U) (restrictModule le_top (variableSection d k)) =
    restrictModule (hW U) (e.hom.left.app (C.opens i) (C.coord i k) •
      restrictModule le_top (variableSection d i))
  rw [restrictModule_smul, restrictModule_comp, restrictModule_comp]
  have heq : restrictRing (hW U) (e.hom.left.app (C.opens i) (C.coord i k)) =
    chartRatio G U (variableOn C U i) (variableOn C U k) := local_standardRatio e he U i k (hW U)
  rw [heq, ← restrictModule_comp (standardOpen_le G U (variableOn C U i)) le_top,
    variableSection_restrict, d.value, ← variableSection_restrict d U i, restrictModule_comp]

include he in
private theorem nonvanishing_variable (hM : IsLineBundle M) (i : Fin (n + 1)) :
    nonvanishing (variableSection d i) = preimageChart e i := by
  apply le_antisymm _ (chart_frame_le d e he i)
  intro x hx
  have ht := e.hom.left.iSup_preimage_eq_top C.cover
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (ht.symm ▸ (show x ∈ (⊤ : (Specs.SchemeFoundations.ProjTwistingLine.X (polynomialAlgebra C)).Opens) from trivial))
  have hb := basicOpen_eq_inf_nonvanishing hM (variableSection d i) (variableSection d j)
    (chart_frame d e he j) _ (variable_chart_equation d e he j i)
  have hm : x ∈ (Specs.SchemeFoundations.ProjTwistingLine.X (polynomialAlgebra C)).basicOpen (e.hom.left.app (C.opens j) (C.coord j i)) :=
    hb.symm ▸ (show x ∈ preimageChart e j ⊓ nonvanishing (variableSection d i) from ⟨hj, hx⟩)
  rw [← Scheme.preimage_basicOpen, SchemeFoundations.RelativeProjectiveSpace.standardCharts_overlapOpen] at hm
  exact hm.2

theorem universalTuple : UniversalTupleStatement.{u} := by
  intro S n C
  let B := polynomialAlgebra C
  obtain ⟨hM, G, hG, ⟨d⟩⟩ := SchemeFoundations.ProjTwistingLine.construction S B
    (polynomial_generatedInDegreeOne C)
  obtain ⟨e, he, -⟩ := SchemeFoundations.RelativeProj.uniqueGluing_conditional S B
    (P (S := S) n) G C.gluing
  let a : Tuple (Specs.SchemeFoundations.ProjTwistingLine.X B) n :=
    { line := ⟨_, hM⟩
      sectionAt := variableSection d
      generates := by
        apply generates_of_cover
        simpa only [nonvanishing_variable d e he hM] using e.hom.left.iSup_preimage_eq_top C.cover }
  have ha : HasChartCoordinates C a e.hom := by
    intro i
    let h := nonvanishing_variable d e he hM i
    refine ⟨h, ?_⟩
    have hEq (V : (Specs.SchemeFoundations.ProjTwistingLine.X B).Opens) (h' : V = preimageChart e i) (k : Fin (n + 1)) :
        restrictModule (V := V) le_top (variableSection d k) =
          e.hom.left.appLE (C.opens i) V h'.le (C.coord i k) •
          restrictModule le_top (variableSection d i) := by
      subst V
      simpa only [Scheme.Hom.appLE_eq_app] using variable_chart_equation d e he i k
    exact fun k => hEq _ h k
  let q := pullTuple e.inv.left a
  refine ⟨q, ?_, ?_⟩
  · refine ⟨G, hG, d, e, he, ?_⟩
    have hh : e.hom.left ≫ e.inv.left = 𝟙 (Specs.SchemeFoundations.ProjTwistingLine.X B) :=
      congrArg (fun f => Over.Hom.left f) e.hom_inv_id
    obtain ⟨b, hb⟩ := pullSection_cancel hh (twisting S B)
    refine ⟨b, fun U i => ?_⟩
    rw [← moduleHom_naturality]
    exact (congrArg (restrictModule le_top) (hb (a.sectionAt i))).trans
      (variableSection_restrict d U i)
  · simpa only [e.inv_hom_id] using chartCoordinates_pullback a e.hom ha e.inv

end Universal

section FrameComparison

variable (a b : Tuple X n) (U : Fin (n + 1) → X.Opens)
variable (ha : ∀ i, U i ≤ nonvanishing (a.sectionAt i))
variable (hb : ∀ i, U i ≤ nonvanishing (b.sectionAt i))
variable (hcover : (⨆ i, U i) = ⊤)
variable (c : ∀ i, Fin (n + 1) → Γ(X, U i))
variable (hca : ∀ i k, restrictRing (ha i) (coefficient a i k) = c i k)
variable (hcb : ∀ i k, restrictRing (hb i) (coefficient b i k) = c i k)

private def frameEquiv (q : Tuple X n) (i : Fin (n + 1))
    {W : X.Opens} (h : W ≤ nonvanishing (q.sectionAt i)) :
    Γ(X, W) ≃ₗ[Γ(X, W)] Γ(q.line.val, W) := by
  let L : Γ(X, W) →ₗ[Γ(X, W)] Γ(q.line.val, W) :=
    (LinearMap.id : Γ(X, W) →ₗ[Γ(X, W)] Γ(X, W)).smulRight
      (restrictModule le_top (q.sectionAt i))
  refine LinearEquiv.ofBijective L ?_
  exact coefficient_bijective q i h

private theorem frameEquiv_apply (q : Tuple X n) (i : Fin (n + 1))
    {W : X.Opens} (h : W ≤ nonvanishing (q.sectionAt i)) (r : Γ(X, W)) :
    frameEquiv q i h r = r • restrictModule le_top (q.sectionAt i) := rfl

private def frameTransport (i : Fin (n + 1)) {W : X.Opens} (h : W ≤ U i) :
    Γ(a.line.val, W) ≃ₗ[Γ(X, W)] Γ(b.line.val, W) :=
  (frameEquiv a i (h.trans (ha i))).symm.trans (frameEquiv b i (h.trans (hb i)))

private theorem frameTransport_smul (i : Fin (n + 1)) {W : X.Opens} (h : W ≤ U i)
    (r : Γ(X, W)) :
    frameTransport a b U ha hb i h (r • restrictModule le_top (a.sectionAt i)) =
      r • restrictModule le_top (b.sectionAt i) := by
  change frameEquiv b i (h.trans (hb i)) ((frameEquiv a i (h.trans (ha i))).symm _) = _
  rw [← frameEquiv_apply a i (h.trans (ha i)), LinearEquiv.symm_apply_apply, frameEquiv_apply]

private theorem frameTransport_restrict (i : Fin (n + 1)) {W V : X.Opens}
    (h : W ≤ U i) (k : V ≤ W) (s : Γ(a.line.val, W)) :
    restrictModule k (frameTransport a b U ha hb i h s) =
      frameTransport a b U ha hb i (k.trans h) (restrictModule k s) := by
  obtain ⟨r, rfl⟩ := (frameEquiv a i (h.trans (ha i))).surjective s
  rw [frameEquiv_apply, frameTransport_smul, restrictModule_smul, restrictModule_smul,
    restrictModule_comp, restrictModule_comp, frameTransport_smul]

include hca hcb in
private theorem frameTransport_section (i k : Fin (n + 1)) {W : X.Opens} (h : W ≤ U i) :
    frameTransport a b U ha hb i h (restrictModule le_top (a.sectionAt k)) =
      restrictModule le_top (b.sectionAt k) := by
  have ea := coefficient_spec_restrict a i k (h.trans (ha i))
  have eb := coefficient_spec_restrict b i k (h.trans (hb i))
  rw [← restrictRing_comp h (ha i), hca] at ea
  rw [← restrictRing_comp h (hb i), hcb] at eb
  rw [← ea, frameTransport_smul, eb]

include hca hcb in
private theorem frameTransport_agree (i j : Fin (n + 1)) {W : X.Opens}
    (hi : W ≤ U i) (hj : W ≤ U j) (s : Γ(a.line.val, W)) :
    frameTransport a b U ha hb i hi s = frameTransport a b U ha hb j hj s := by
  obtain ⟨r, rfl⟩ := (frameEquiv a i (hi.trans (ha i))).surjective s
  rw [frameEquiv_apply, frameTransport_smul, map_smul, frameTransport_section a b U ha hb c hca hcb]

include hca hcb hcover in
private theorem frameTransport_glues (W : X.Opens) (s : Γ(a.line.val, W)) :
    ∃! t : Γ(b.line.val, W), ∀ i,
      restrictModule (V := W ⊓ U i) inf_le_left t =
        frameTransport a b U ha hb i inf_le_right (restrictModule inf_le_left s) := by
  let F : TopCat.Sheaf Ab (X : TopCat.{u}) := ⟨b.line.val.presheaf, b.line.val.isSheaf⟩
  refine F.existsUnique_gluing' (fun i => W ⊓ U i) W (fun _ => homOfLE inf_le_left)
    ?_ _ (fun i j => ?_)
  · rw [← inf_iSup_eq, hcover, inf_top_eq]
  · change restrictModule (V := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_left
      (frameTransport a b U ha hb i inf_le_right (restrictModule inf_le_left s)) =
      restrictModule inf_le_right
        (frameTransport a b U ha hb j inf_le_right (restrictModule inf_le_left s))
    rw [frameTransport_restrict, frameTransport_restrict, restrictModule_comp, restrictModule_comp]
    exact frameTransport_agree a b U ha hb c hca hcb i j _ _ _

private def transportSections (W : X.Opens) (s : Γ(a.line.val, W)) : Γ(b.line.val, W) :=
  (frameTransport_glues a b U ha hb hcover c hca hcb W s).exists.choose

private theorem transportSections_local (W : X.Opens) (s : Γ(a.line.val, W))
    (i : Fin (n + 1)) :
    restrictModule (V := W ⊓ U i) inf_le_left (transportSections a b U ha hb hcover c hca hcb W s) =
      frameTransport a b U ha hb i inf_le_right (restrictModule inf_le_left s) :=
  (frameTransport_glues a b U ha hb hcover c hca hcb W s).exists.choose_spec i

include hcover in
private theorem transportSections_ext {W : X.Opens} {s t : Γ(b.line.val, W)}
    (h : ∀ i, restrictModule (V := W ⊓ U i) inf_le_left s = restrictModule inf_le_left t) : s = t := by
  let F : TopCat.Sheaf Ab (X : TopCat.{u}) := ⟨b.line.val.presheaf, b.line.val.isSheaf⟩
  apply F.eq_of_locally_eq' (fun i => W ⊓ U i) W (fun _ => homOfLE inf_le_left)
  · rw [← inf_iSup_eq, hcover, inf_top_eq]
  · exact h

private theorem transportSections_on_frame {W : X.Opens} (s : Γ(a.line.val, W))
    (i : Fin (n + 1)) {V : X.Opens} (hW : V ≤ W) (hU : V ≤ U i) :
    restrictModule hW (transportSections a b U ha hb hcover c hca hcb W s) =
      frameTransport a b U ha hb i hU (restrictModule hW s) := by
  rw [← restrictModule_comp (le_inf hW hU) inf_le_left, transportSections_local,
    frameTransport_restrict, restrictModule_comp]

private def transportHom : a.line.val ⟶ b.line.val where
  val := {
    app W := ModuleCat.ofHom {
      toFun := transportSections a b U ha hb hcover c hca hcb W.unop
      map_add' := by
        intro s t
        apply transportSections_ext b U hcover
        intro i
        change restrictModule (V := W.unop ⊓ U i) inf_le_left
            (transportSections a b U ha hb hcover c hca hcb W.unop (s + t)) =
          restrictModule inf_le_left (transportSections a b U ha hb hcover c hca hcb W.unop s +
            transportSections a b U ha hb hcover c hca hcb W.unop t)
        rw [restrictModule_add, transportSections_local, transportSections_local,
          transportSections_local, restrictModule_add, map_add]
      map_smul' := by
        intro r s
        apply transportSections_ext b U hcover
        intro i
        rw [restrictModule_smul, transportSections_local, transportSections_local,
          restrictModule_smul, map_smul]
        rfl }
    naturality := by
      intro W V v
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change transportSections a b U ha hb hcover c hca hcb V.unop (restrictModule v.unop.le s) =
        restrictModule v.unop.le (transportSections a b U ha hb hcover c hca hcb W.unop s)
      apply transportSections_ext b U hcover
      intro i
      rw [transportSections_local, restrictModule_comp, restrictModule_comp, transportSections_on_frame]
  }

private theorem transportHom_isIso : IsIso (transportHom a b U ha hb hcover c hca hcb) := by
  apply isIso_of_locally_app
  intro x
  have hx : x ∈ ⨆ i, U i := hcover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  refine ⟨U i, hi, fun W hW => ?_⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have eq (s : Γ(a.line.val, W)) : transportSections a b U ha hb hcover c hca hcb W s =
      frameTransport a b U ha hb i hW s := by
    simpa only [restrictModule_refl] using
      transportSections_on_frame a b U ha hb hcover c hca hcb s i le_rfl hW
  change Function.Bijective (transportSections a b U ha hb hcover c hca hcb W)
  rw [funext eq]
  exact (frameTransport a b U ha hb i hW).bijective

include hca hcb hcover in
private theorem tuple_iso_of_frames : a.Isomorphic b := by
  let f := transportHom a b U ha hb hcover c hca hcb
  let : IsIso f := transportHom_isIso a b U ha hb hcover c hca hcb
  refine ⟨asIso f, fun k => ?_⟩
  apply transportSections_ext b U hcover
  intro i
  change restrictModule (V := ⊤ ⊓ U i) inf_le_left
    (transportSections a b U ha hb hcover c hca hcb ⊤ (a.sectionAt k)) =
      restrictModule inf_le_left (b.sectionAt k)
  rw [transportSections_local, frameTransport_section a b U ha hb c hca hcb]

end FrameComparison

private theorem restrict_coefficient_eq_coordinate {S : Scheme.{u}} {C : StandardCharts S n}
    {T : Over S} {q : Tuple T.left n} {f : T ⟶ P (S := S) n}
    (hq : HasChartCoordinates C q f) (i k : Fin (n + 1)) :
    restrictRing (hq i).choose.ge (coefficient q i k) = f.left.app (C.opens i) (C.coord i k) := by
  let O := nonvanishing (q.sectionAt i)
  let U := f.left ⁻¹ᵁ C.opens i
  have h : O = U := (hq i).choose
  apply coefficient_injective q i h.ge
  change restrictRing h.ge (coefficient q i k) • restrictModule (V := U) le_top (q.sectionAt i) =
    f.left.app (C.opens i) (C.coord i k) • restrictModule (V := U) le_top (q.sectionAt i)
  rw [coefficient_spec_restrict]
  have e := congrArg (restrictModule (M := q.line.val) h.ge) ((hq i).choose_spec k)
  change restrictModule h.ge (restrictModule (V := O) le_top (q.sectionAt k)) =
    restrictModule h.ge (f.left.appLE (C.opens i) O h.le (C.coord i k) •
      restrictModule (V := O) le_top (q.sectionAt i)) at e
  rw [restrictModule_comp, restrictModule_smul, restrictModule_comp, restrict_appLE,
    Scheme.Hom.appLE_eq_app] at e
  exact e

private theorem tuple_iso_of_chartCoordinates {S : Scheme.{u}} {C : StandardCharts S n}
    {T : Over S} {a b : Tuple T.left n} {f : T ⟶ P (S := S) n}
    (ha : HasChartCoordinates C a f) (hb : HasChartCoordinates C b f) : a.Isomorphic b :=
  tuple_iso_of_frames a b (fun i => f.left ⁻¹ᵁ C.opens i)
    (fun i => (ha i).choose.ge) (fun i => (hb i).choose.ge)
    (f.left.iSup_preimage_eq_top C.cover)
    (fun i k => f.left.app (C.opens i) (C.coord i k))
    (restrict_coefficient_eq_coordinate ha) (restrict_coefficient_eq_coordinate hb)

private theorem moduleIso_nonvanishing {M N : X.Modules} (e : M ≅ N)
    {U : X.Opens} (s : Γ(M, U)) : nonvanishing (e.hom.app U s) = nonvanishing s := by
  unfold nonvanishing
  congr 1
  ext V
  constructor <;> rintro ⟨h, hs⟩ <;> refine ⟨h, (isIso_sectionMap_iff _).mpr fun W hW => ?_⟩
  · have hN := (isIso_sectionMap_iff _).mp hs W hW
    have eq (r : Γ(X, W)) :
        e.hom.app W (r • restrictModule hW (restrictModule h s)) =
          r • restrictModule hW (restrictModule h (e.hom.app U s)) := by
      rw [Scheme.Modules.Hom.app_smul, moduleHom_naturality, moduleHom_naturality]
    apply ((ConcreteCategory.bijective_of_isIso (e.hom.app W)).of_comp_iff' _).mp
    exact (show Function.Bijective (fun r => e.hom.app W
        (r • restrictModule hW (restrictModule h s))) from by
      rw [funext eq]
      exact hN)
  · have hM := (isIso_sectionMap_iff _).mp hs W hW
    have eq (r : Γ(X, W)) :
        e.hom.app W (r • restrictModule hW (restrictModule h s)) =
          r • restrictModule hW (restrictModule h (e.hom.app U s)) := by
      rw [Scheme.Modules.Hom.app_smul, moduleHom_naturality, moduleHom_naturality]
    have hN := (ConcreteCategory.bijective_of_isIso (e.hom.app W)).comp hM
    change Function.Bijective (fun r : Γ(X, W) =>
      e.hom.app W (r • restrictModule hW (restrictModule h s))) at hN
    rw [funext eq] at hN
    exact hN

private theorem chartCoordinates_of_iso {S : Scheme.{u}} {C : StandardCharts S n}
    {T : Over S} {a b : Tuple T.left n} {f : T ⟶ P (S := S) n}
    (e : a.Isomorphic b) (ha : HasChartCoordinates C a f) : HasChartCoordinates C b f := by
  obtain ⟨e, he⟩ := e
  intro i
  obtain ⟨h, hc⟩ := ha i
  have h' : nonvanishing (b.sectionAt i) = nonvanishing (a.sectionAt i) :=
    (congrArg nonvanishing (he i).symm).trans (moduleIso_nonvanishing e _)
  refine ⟨h'.trans h, fun k => ?_⟩
  let V := nonvanishing (a.sectionAt i)
  have eq (W : T.left.Opens) (hW : W = V) :
      restrictModule (V := W) le_top (b.sectionAt k) =
        f.left.appLE (C.opens i) W (hW.trans h).le (C.coord i k) •
          restrictModule le_top (b.sectionAt i) := by
    subst W
    have v := congrArg (e.hom.app V) (hc k)
    rw [Scheme.Modules.Hom.app_smul, ← moduleHom_naturality, ← moduleHom_naturality, he, he] at v
    exact v
  exact eq _ h'

theorem representability : RepresentabilityStatement.{u} := by
  intro S n C
  obtain ⟨q, hq, hcoord⟩ := universalTuple S n C
  let F (T : Over S) (f : T ⟶ P (S := S) n) := (pullTuple f.left q).toClass
  have hF (T : Over S) (f : T ⟶ P (S := S) n) :
      HasChartCoordinates C (pullTuple f.left q) f := by
    simpa only [Category.comp_id] using chartCoordinates_pullback q (𝟙 _) hcoord f
  have hInject (T : Over S) : Function.Injective (F T) := by
    intro f g eq
    apply chartMap_unique C (pullTuple f.left q) (hF T f)
    have e : (pullTuple f.left q).Isomorphic (pullTuple g.left q) := Quotient.exact eq
    exact chartCoordinates_of_iso ((tupleSetoid T.left n).iseqv.symm e) (hF T g)
  have hSurj (T : Over S) : Function.Surjective (F T) := by
    intro p
    refine Quotient.inductionOn p (fun a => ?_)
    obtain ⟨f, hf, -⟩ := chartMap C T a
    exact ⟨f, Quotient.sound (tuple_iso_of_chartCoordinates (hF T f) hf)⟩
  let E (T : Over S) := Equiv.ofBijective (F T) ⟨hInject T, hSurj T⟩
  refine ⟨q, E, hq, fun T f p hp => pulledBack_class hp, ?_, ?_⟩
  · intro T p
    let f := (E T).symm p.toClass
    have e : (pullTuple f.left q).toClass = p.toClass := (E T).apply_symm_apply _
    exact chartCoordinates_of_iso (Quotient.exact e) (hF T f)
  · intro T T' g f p p' eq hp
    have h := isomorphic_pullTuple g.left (Quotient.exact eq)
    exact (Quotient.sound (pullTuple_comp g.left f.left q)).trans
      ((Quotient.sound h).trans (pulledBack_class hp))

end

end SchemeFoundations.RepresentableProjectivePoints
