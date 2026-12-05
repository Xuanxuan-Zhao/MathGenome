import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.CapTransfer
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.CapCochain
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientationSignSystem
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientationSheetExactSequences
import Batteries.Tactic.OpenPrivate

noncomputable section

open Classical CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Convexity
open scoped Simplicial TensorProduct DirectSum

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance 2000] DirectSum.instModule
set_option linter.unusedSimpArgs false

namespace Top03.CapTransfer

universe u

open Top03Specs
open Top03Specs.CapTransfer
open Top03Specs.OrientationSheetExactSequences
open Top03Specs.CapCochain (regraded regrading capComponent capCochainMap)
open P202Specs.LocalOrientation (Manifold IntegralFiber IntegralCover)
open P202Specs.CohomologyPairs (ordinaryCochainsEquiv)
open P202Specs.SingularChains (Simplex ordinaryNonnegativeIso)
open P202.CapProducts (complexCast_d complexCast_map complexCast_ordinary)

open private changeCoordinates extendCap assemble eval_zsmul ordinaryAtSimplex twistedAtSimplex
  from MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.CapTransfer

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}

private theorem i_mono (D : AbsoluteData A) (q : ℤ) : Mono (D.maps.i.f q) :=
  (D.split q).1.some.mono_f

private theorem t_mono (D : AbsoluteData A) (q : ℤ) : Mono (D.maps.t.f q) :=
  (D.split q).2.some.mono_f

private theorem map_d_apply {c : ComplexShape ℤ}
    {K L : HomologicalComplex (ModuleCat.{u} ℤ) c} (f : K ⟶ L) (i j : ℤ) (z : K.X i) :
    L.d i j (f.f i z) = f.f j (K.d i j z) :=
  congrArg (fun g : K.X i ⟶ L.X j => g z) (f.comm i j)

private theorem boundary_of_comparison {C : Cochains.{u}} {D E : Chains.{u}}
    {X : TopCat.{u}} (op : Operation C D E)
    (b : C ⟶ dual (Top03Specs.CapCochain.ChainsOf X))
    (d : D ⟶ Top03Specs.CapCochain.ChainsOf X)
    (e : E ⟶ Top03Specs.CapCochain.ChainsOf X)
    (inj : ∀ q, Mono (e.f q))
    (he : ∀ (p : ℕ) (q : ℤ) (a : C.X (p : ℤ)) (z : D.X q),
      capComponent X q (d.f q z) (p : ℤ) (b.f (p : ℤ) a) = e.f (q-p) (op p q a z)) :
    Boundary op := by
  intro p q a z
  apply (ModuleCat.mono_iff_injective _).mp (inj (q-p-1))
  rw [← map_d_apply e, map_zsmul, map_sub, ← complexCast_map, ← complexCast_map,
    ← he, ← he, ← he, ← map_d_apply d, ← map_d_apply b]
  have hb := P202.CapProducts.ordinaryBoundary ℤ X p q
    (ordinaryCochainsEquiv ℤ ℤ X p (b.f (p : ℤ) a)) (d.f q z)
  rw [← P202.CupProduct.ordinaryCochainsEquiv_d, ← complexCast_ordinary,
    ← complexCast_ordinary] at hb
  exact hb

private theorem boundaries (D : AbsoluteData A) (J : AbsoluteDuality D) (h : Transfer D J) :
    Boundary (ordinaryCap A) ∧ Boundary (twistedCap D) := by
  constructor
  · apply boundary_of_comparison (ordinaryCap A) (pStar D.maps) D.maps.i D.maps.i (i_mono D)
    intro p q a z
    exact congrArg (fun f => f a) (h q z (p : ℤ)).1
  · apply boundary_of_comparison (twistedCap D) (sStar D.maps J.pairingIso) D.maps.i D.maps.t
      (t_mono D)
    intro p q a z
    exact congrArg (fun f => f a) (h q z (p : ℤ)).2.2.1

private theorem boundary_degrees {C : Cochains.{u}} {D E : Chains.{u}}
    (op : Operation C D E) (h : Boundary op) (p : ℕ) (q j k : ℤ)
    (hj : q-(p : ℤ) = j) (hk : j-1=k) (a : C.X (p : ℤ)) (z : D.X q) :
    E.d j k (castDegree E hj (op p q a z)) = (-1 : ℤ)^p •
      (castDegree E (by omega : (q-1)-(p : ℤ)=k)
        (op p (q-1) a (D.d q (q-1) z)) -
       castDegree E (by omega : q-((p+1 : ℕ) : ℤ)=k)
        (op (p+1) q (C.d (p : ℤ) ((p+1 : ℕ) : ℤ) a) z)) := by
  subst j
  subst k
  exact h p q a z

private theorem sign_sq (p : ℕ) : (-1 : ℤ)^p * (-1 : ℤ)^p = 1 := by
  rw [← mul_pow]
  norm_num

private theorem closed_boundary {C : Cochains.{u}} {D E : Chains.{u}}
    (op : Operation C D E) (h : Boundary op) : ClosedCapBoundary op := by
  intro p q a ha z z' w hw
  let j := q-(p : ℤ)+1
  let eqChain : q+1-1 = q := by omega
  refine ⟨(-1 : ℤ)^p • castDegree E (show q+1-(p : ℤ)=j by dsimp [j]; omega)
    (op p (q+1) a w), ?_⟩
  change op p q a z' - op p q a z = E.d j (q-p) _
  rw [map_zsmul, boundary_degrees op h p (q+1) j (q-p) _ (by dsimp [j]; omega),
    ha, map_zero, LinearMap.zero_apply, map_zero, sub_zero, smul_smul, sign_sq, one_smul,
    ← map_sub, hw]
  have aux (k : ℤ) (h : k=q) (v : D.X k) :
      castDegree E (by omega : k-(p : ℤ)=q-p) (op p k a v) =
        op p q a (castDegree D h v) := by
    subst k
    rfl
  rw [aux _ eqChain, complexCast_d ℤ D rfl eqChain]
  rfl

private def linearize (R : Type) [CommRing R] {U V W : Type*}
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : U → V →ₗ[R] W)
    (ha : ∀ a b z, f (a+b) z = f a z + f b z)
    (hs : ∀ (r : R) a z, f (r • a) z = r • f a z) : U →ₗ[R] V →ₗ[R] W where
  toFun := f
  map_add' a b := LinearMap.ext (ha a b)
  map_smul' r a := LinearMap.ext (hs r a)

private def capSystem {C : Cochains.{u}} {D E : Chains.{u}}
    (op : Operation C D E) (h : Boundary op) (hn : IsZero (C.X (-1))) :
    P202.CapProducts.CapSystem C D E where
  op p q j hj := linearize ℤ (fun a => (castDegree E hj).comp (op p q a))
    (by intro a b z; simp)
    (by
      intro r a z
      simp only [LinearMap.comp_apply, LinearMap.map_smul, eval_zsmul, map_zsmul]
      exact (int_smul_eq_zsmul inferInstance r _).symm)
  boundary := boundary_degrees op h
  negative := hn

private theorem descends_of_transfer (D : AbsoluteData A) (J : AbsoluteDuality D) (h : Transfer D J) :
    ClosedCapBoundary (ordinaryCap A) ∧ ClosedCapBoundary (twistedCap D) ∧
    (∃ S, IsCapSystem (ordinaryCap A) S) ∧ (∃ S, IsCapSystem (twistedCap D) S) := by
  obtain ⟨hF, hG⟩ := boundaries D J h
  have hneg : IsZero ((twistedCochains A).X (-1)) :=
    (Top03Specs.LocalSingular.cochainsNat (orientation A)).isZero_extend_X
      Top03Specs.LocalSingular.cochainEmbedding (-1) (by
        intro i hi
        change (i : ℤ) = -1 at hi
        omega)
  exact ⟨closed_boundary _ hF, closed_boundary _ hG,
    ⟨capSystem _ hF (Top03.CapCochain.cochains_negative (TopCat.of M) (-1) (by decide)),
      fun _ _ _ _ _ _ => rfl⟩,
    ⟨capSystem _ hG hneg, fun _ _ _ _ _ _ => rfl⟩⟩

private def cochainOfComparison {C V E W : Cochains.{u}} (b : C ⟶ V) (e : E ⟶ W)
    (H : V ⟶ W) (f : ∀ p, C.X p ⟶ E.X p)
    (h : ∀ p, b.f p ≫ H.f p = f p ≫ e.f p) (inj : ∀ p, Mono (e.f p)) : C ⟶ E where
  f := f
  comm' p q _ := by
    apply (cancel_mono (e.f q)).mp
    calc
      (f p ≫ E.d p q) ≫ e.f q = (b.f p ≫ H.f p) ≫ W.d p q := by
        rw [Category.assoc, ← e.comm, ← Category.assoc, ← h p]
      _ = (C.d p q ≫ b.f q) ≫ H.f q := by
        rw [Category.assoc, H.comm, ← Category.assoc, b.comm]
      _ = (C.d p q ≫ f q) ≫ e.f q := by
        rw [Category.assoc, h q, Category.assoc]

private theorem cycleMaps_of_transfer (D : AbsoluteData A) (J : AbsoluteDuality D)
    (h : Transfer D J) (q : ℤ) (z : (twistedChains A).cycles q) :
    Nonempty (CycleMaps D J q z) := by
  let z0 := (twistedChains A).iCycles q z
  let zhat := cyclesMap D.maps.i q z
  let H := capCochainMap (coverSpace A) q zhat
  have hH (p : ℤ) : H.f p = capComponent (coverSpace A) q (D.maps.i.f q z0) p := by
    rw [show H.f p = _ from Top03.CapCochain.capCochainMap_f (coverSpace A) q zhat p]
    congr 1
    exact congrArg (fun f => f z) (cyclesMap_i D.maps.i q)
  have hs (p : ℤ) :
      let F := ordinaryComponent A q z0 p
      let G := twistedComponent D q z0 p
      (pStar D.maps).f p ≫ H.f p = F ≫ D.maps.i.f (q-p) ∧
      H.f p ≫ D.maps.p.f (q-p) = (iStar D.maps J.pairingIso).f p ≫ G ∧
      (sStar D.maps J.pairingIso).f p ≫ H.f p = G ≫ D.maps.t.f (q-p) ∧
      H.f p ≫ D.maps.s.f (q-p) = (tStar D.maps).f p ≫ F := by
    rw [hH]
    exact h q z0 p
  let F := cochainOfComparison (pStar D.maps) ((regrading q).map D.maps.i) H
    (ordinaryComponent A q z0) (fun p => (hs p).1) (fun p => i_mono D (q-p))
  let G := cochainOfComparison (sStar D.maps J.pairingIso) ((regrading q).map D.maps.t) H
    (twistedComponent D q z0) (fun p => (hs p).2.2.1) (fun p => t_mono D (q-p))
  exact ⟨⟨F, G, H, fun _ => rfl, fun _ => rfl, rfl,
    Hom.ext (funext fun p => (hs p).1),
    Hom.ext (funext fun p => (hs p).2.1),
    Hom.ext (funext fun p => (hs p).2.2.1),
    Hom.ext (funext fun p => (hs p).2.2.2)⟩⟩

open Top03Specs.LocalSingular (vertex)
open P202Specs.AlexanderWhitney (intervalInclusion)

private theorem restrict_signed (D : AbsoluteData A) {q k : ℕ}
    (φ : ⦋k⦌ ⟶ ⦋q⦌) {σ : Simplex (TopCat.of M) q}
    {g : IntegralFiber A (vertex σ 0)} {τ : Simplex (coverSpace A) q}
    (hτ : IsSignedLift A σ g τ) :
    ∃ g' : IntegralFiber A (vertex (SingularSimplexLifts.restrict φ σ) 0),
      IsSignedLift A (SingularSimplexLifts.restrict φ σ) g'
        (SingularSimplexLifts.restrict φ τ) ∧
      OrientationSignSystem.fiberIso A _ (D.fiberId _)
          ((orientation A).map (LocalSingular.simplexArrow φ.op σ)
            ((OrientationSignSystem.fiberIso A _ (D.fiberId _)).symm g.val)) = g'.val :=
  Top03.OrientationSheetExactSequences.signedLift_restrict A
    Top03.OrientationSignSystem.transportUnique Top03.OrientationSignSystem.systemTransport
    hτ φ D.fiberId

private theorem front_vertex {X : TopCat.{u}} {p q : ℕ} (hp : p ≤ q) (σ : Simplex X q) :
    vertex (front hp σ) 0 = vertex σ 0 := by
  exact SingularSimplexLifts.vertex_restrict (intervalInclusion 0 p q (by omega)) σ 0

private theorem front_signed {p q : ℕ} (hp : p ≤ q) {σ : Simplex (TopCat.of M) q}
    {g : IntegralFiber A (vertex σ 0)} {τ : Simplex (coverSpace A) q}
    (hτ : IsSignedLift A σ g τ) :
    IsSignedLift A (front hp σ) ((front_vertex hp σ).symm ▸ g) (front hp τ) := by
  constructor
  · intro x
    exact hτ.1 ((SimplexCategory.toTop₀.map (intervalInclusion 0 p q (by omega))) x)
  · change vertex (front hp τ) 0 = _
    rw [front_vertex hp τ]
    refine hτ.2.trans ?_
    have eqCover {x y : M} (h : y = x) (v : IntegralFiber A x) :
        (⟨x, v⟩ : IntegralCover A) = ⟨y, h.symm ▸ v⟩ := by
      cases h
      rfl
    exact eqCover (front_vertex hp σ) g

private abbrev signedCoeff (D : AbsoluteData A) (x : M) (g : IntegralFiber A x) :
    LocalSystem.fiber (orientation A) x :=
  (OrientationSignSystem.fiberIso A x (D.fiberId x)).symm g.val

private theorem signedCoeff_neg (D : AbsoluteData A) (x : M) (g : IntegralFiber A x) :
    signedCoeff D x (OrientationSignSystem.negGenerator g) = - signedCoeff D x g :=
  map_neg _ _

open private gen_exists from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientationSignSystem
open private twistedTerm_ext_generator from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientationSheetExactSequences

private theorem twistedBasis_ext (D : AbsoluteData A) (q : ℕ)
    {V : ModuleCat.{u} ℤ} {f g : (twistedChains A).X (q : ℤ) →ₗ[ℤ] V}
    (h : ∀ (σ : Simplex (TopCat.of M) q) (v : IntegralFiber A (vertex σ 0)),
      f (twistedBasis (orientation A) σ (signedCoeff D _ v)) =
      g (twistedBasis (orientation A) σ (signedCoeff D _ v))) : f = g :=
  congrArg ModuleCat.Hom.hom <|
    twistedTerm_ext_generator D.fiberId
      (fun σ => (gen_exists (A := A) (vertex σ 0)).some)
      (f₁ := ModuleCat.ofHom f) (f₂ := ModuleCat.ofHom g) (fun σ => h σ _)

private theorem assembled_on_basis {X : TopCat.{u}} (L : LocalSystem.{u,u} X) (q : ℕ)
    {U V : ModuleCat.{u} ℤ}
    (f : ∀ σ : Simplex X q, U →ₗ[ℤ] LocalSingular.Fiber L σ →ₗ[ℤ] V)
    (σ : Simplex X q) (v : LocalSingular.Fiber L σ) (a : U) :
    changeCoordinates (assemble (fun σ : Simplex X q => LocalSingular.Fiber L σ) f)
      (LocalSingular.chainDegree L q).hom.hom LinearMap.id a (twistedBasis L σ v) = f σ a v := by
  change DirectSum.toModule (M := fun s : Simplex X q => LocalSingular.Fiber L s)
    ℤ (Simplex X q) V (fun s => f s a)
    ((LocalSingular.chainDegree L q).hom (twistedBasis L σ v)) = _
  rw [ModuleCat.hom_inv_apply]
  exact DirectSum.toModule_lof (R := ℤ)
    (M := fun s : Simplex X q => LocalSingular.Fiber L s) (φ := fun s => f s a) σ v

private theorem ordinaryAt_basis {p q : ℕ} (h : p ≤ q)
    (a : (dual (baseChains M)).X (p : ℤ)) (σ : Simplex (TopCat.of M) q)
    (v : LocalSingular.Fiber (orientation A) σ) :
    ordinaryAt A p q h a (twistedBasis (orientation A) σ v) =
      ordinaryValue a (front h σ) •
        twistedBasis (orientation A) (back h σ) ((orientation A).map (backArrow h σ) v) := by
  exact (assembled_on_basis (orientation A) q (ordinaryAtSimplex A h) σ v a).trans rfl

private theorem front_pairing (D : AbsoluteData A) {x y : M} (h : x = y)
    (a : LocalSystem.fiber (orientation A) x) (g : IntegralFiber A y) :
    OrientationSignSystem.bilinear n y
      ((eqToIso (congrArg (OrientationSignSystem.fiber n) h)).hom
        (OrientationSignSystem.fiberIso A x (D.fiberId x) a))
      (OrientationSignSystem.fiberIso A y (D.fiberId y) (signedCoeff D y g)) =
      OrientationSignSystem.pairing n x
        (OrientationSignSystem.fiberIso A x (D.fiberId x) a ⊗ₜ[ℤ]
          OrientationSignSystem.fiberIso A x (D.fiberId x) (signedCoeff D x (h.symm ▸ g))) := by
  subst y
  rfl

set_option maxHeartbeats 650000 in
private theorem twistedAt_basis (D : AbsoluteData A) (J : AbsoluteDuality D)
    {p q : ℕ} (h : p ≤ q) (a : (twistedCochains A).X (p : ℤ))
    (σ : Simplex (TopCat.of M) q) (g : IntegralFiber A (vertex σ 0)) :
    twistedAt D p q h a (twistedBasis (orientation A) σ (signedCoeff D _ g)) =
      (show (twistedChains A).X (p : ℤ) →ₗ[ℤ] ℤ from J.pairingIso.hom.f (p : ℤ) a)
        (twistedBasis (orientation A) (front h σ)
          (signedCoeff D (vertex (front h σ) 0) ((front_vertex h σ).symm ▸ g))) • ordinaryBasis (back h σ) := by
  rw [show twistedAt D p q h a (twistedBasis (orientation A) σ (signedCoeff D _ g)) = _ from
    assembled_on_basis (orientation A) q (twistedAtSimplex D h) σ (signedCoeff D _ g) a]
  simp only [twistedAtSimplex, changeCoordinates, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.id_apply, LinearMap.toSpanSingleton_apply, LinearMap.compl₂_apply, LinearMap.proj_apply]
  have hh := J.evaluate p (front h σ) a
    (signedCoeff D (vertex (front h σ) 0) ((front_vertex h σ).symm ▸ g))
  rw [hh]
  have hh' := front_pairing D (front_vertex h σ)
    ((LocalSingular.cochainDegree (orientation A) p).hom a (front h σ)) g
  exact (int_smul_eq_zsmul ((baseChains M).X ((q-p : ℕ) : ℤ)).isModule
    _ (ordinaryBasis (back h σ))).trans (congrArg (fun r : ℤ => r • ordinaryBasis (back h σ)) hh')


private def coverNat {p q : ℕ} (hp : p ≤ q) (X : TopCat.{u})
    (a : (dual (Top03Specs.CapCochain.ChainsOf X)).X (p : ℤ)) :
    (Top03Specs.CapCochain.ChainsOf X).X (q : ℤ) →ₗ[ℤ]
      (Top03Specs.CapCochain.ChainsOf X).X ((q-p : ℕ) : ℤ) :=
  (ordinaryNonnegativeIso ℤ ℤ X (q-p)).inv.hom.comp
    ((P202Specs.CapProducts.capAt ℤ X p q (q-p) (by omega)
      (ordinaryCochainsEquiv ℤ ℤ X p a)).comp (ordinaryNonnegativeIso ℤ ℤ X q).hom.hom)

private theorem coverNat_basis {X : TopCat.{u}} {p q : ℕ} (hp : p ≤ q)
    (a : (dual (Top03Specs.CapCochain.ChainsOf X)).X (p : ℤ)) (τ : Simplex X q) :
    coverNat hp X a (ordinaryBasis τ) = ordinaryValue a (front hp τ) • ordinaryBasis (back hp τ) := by
  have h := ModuleCat.hom_inv_apply (ordinaryNonnegativeIso ℤ ℤ X q) (Finsupp.single τ 1)
  unfold coverNat
  simp only [LinearMap.comp_apply]
  change (ordinaryNonnegativeIso ℤ ℤ X (q-p)).inv
    (P202Specs.CapProducts.capAt ℤ X p q (q-p) (by omega)
      (ordinaryCochainsEquiv ℤ ℤ X p a) ((ordinaryNonnegativeIso ℤ ℤ X q).hom (ordinaryBasis τ))) = _
  rw [h, P202.CapProducts.capAt_single, one_mul, map_zsmul]
  rfl

private theorem back_signed_pair (D : AbsoluteData A) {p q : ℕ} (hp : p ≤ q)
    {σ : Simplex (TopCat.of M) q} {g : IntegralFiber A (vertex σ 0)}
    {τpos τneg : Simplex (coverSpace A) q} (hpos : IsSignedLift A σ g τpos)
    (hneg : IsSignedLift A σ (OrientationSignSystem.negGenerator g) τneg) :
    ∃ v : IntegralFiber A (vertex (back hp σ) 0),
      IsSignedLift A (back hp σ) v (back hp τpos) ∧
      IsSignedLift A (back hp σ) (OrientationSignSystem.negGenerator v) (back hp τneg) ∧
      (orientation A).map (backArrow hp σ) (signedCoeff D _ g) = signedCoeff D _ v := by
  let φ := intervalInclusion p (q-p) q (by omega)
  obtain ⟨v, hv, htv⟩ := restrict_signed D φ hpos
  obtain ⟨w, hw, htw⟩ := restrict_signed D φ hneg
  let he := OrientationSignSystem.fiberIso A (vertex (back hp σ) 0) (D.fiberId _)
  have hv₁ : he ((orientation A).map (backArrow hp σ) (signedCoeff D (vertex σ 0) g)) = v.val := by
    with_unfolding_all exact htv
  have hw₁ : he ((orientation A).map (backArrow hp σ)
      (signedCoeff D (vertex σ 0) (OrientationSignSystem.negGenerator g))) = w.val := by
    with_unfolding_all exact htw
  have ht : (orientation A).map (backArrow hp σ) (signedCoeff D _ g) = signedCoeff D _ v :=
    he.injective (hv₁.trans (he.apply_symm_apply v.val).symm)
  have hwEq : w = OrientationSignSystem.negGenerator v := by
    apply Subtype.ext
    change w.val = -v.val
    rw [← hw₁, signedCoeff_neg, map_neg, map_neg, hv₁]
  exact ⟨v, hv, hwEq ▸ hw, ht⟩

private def liftedCoverNat (D : AbsoluteData A) {p q : ℕ} (hp : p ≤ q)
    (b : (dual (coverChains A)).X (p : ℤ)) :=
  (coverNat hp (coverSpace A) b).comp (D.maps.i.f (q : ℤ)).hom

set_option maxHeartbeats 700000 in
private theorem transfer_nat_basis (D : AbsoluteData A) (J : AbsoluteDuality D)
    (p q : ℕ) (hp : p ≤ q) (σ : Simplex (TopCat.of M) q) (g : IntegralFiber A (vertex σ 0)) :
    let H := liftedCoverNat D hp
    let z := twistedBasis (orientation A) σ (signedCoeff D _ g)
    (∀ a, H ((pStar D.maps).f (p : ℤ) a) z =
      D.maps.i.f ((q-p : ℕ) : ℤ) (ordinaryAt A p q hp a z)) ∧
    (∀ b, D.maps.p.f ((q-p : ℕ) : ℤ) (H b z) =
      twistedAt D p q hp ((iStar D.maps J.pairingIso).f (p : ℤ) b) z) ∧
    (∀ c, H ((sStar D.maps J.pairingIso).f (p : ℤ) c) z =
      D.maps.t.f ((q-p : ℕ) : ℤ) (twistedAt D p q hp c z)) ∧
    (∀ b, D.maps.s.f ((q-p : ℕ) : ℤ) (H b z) =
      ordinaryAt A p q hp ((tStar D.maps).f (p : ℤ) b) z) := by
  let H := liftedCoverNat D hp
  dsimp only
  obtain ⟨τpos, hpos, _⟩ := D.existsSignedLift q σ g
  obtain ⟨τneg, hneg, _⟩ := D.existsSignedLift q σ (OrientationSignSystem.negGenerator g)
  obtain ⟨backG, hbpos, hbneg, hbtr⟩ := back_signed_pair D hp hpos hneg
  let fg := (front_vertex hp σ).symm ▸ g
  have hfneg : (front_vertex hp σ).symm ▸ OrientationSignSystem.negGenerator g =
      OrientationSignSystem.negGenerator fg := by
    have aux {x y : M} (h : x = y) (v : IntegralFiber A y) :
        (h.symm ▸ OrientationSignSystem.negGenerator v : IntegralFiber A x) =
          OrientationSignSystem.negGenerator (h.symm ▸ v) := by cases h; rfl
    exact aux (front_vertex hp σ) g
  have hfneg' := front_signed hp hneg
  rw [hfneg] at hfneg'
  obtain ⟨hi, _, _, _, _, _⟩ := D.simplexFormula q σ g τpos τneg hpos hneg
  obtain ⟨hif, hpfpos, hpfneg, htf, hsfpos, hsfneg⟩ :=
    D.simplexFormula p (front hp σ) fg (front hp τpos) (front hp τneg)
      (front_signed hp hpos) hfneg'
  obtain ⟨hib, hpbpos, hpbneg, htb, hsbpos, hsbneg⟩ :=
    D.simplexFormula (q-p) (back hp σ) backG (back hp τpos) (back hp τneg) hbpos hbneg
  let z := twistedBasis (orientation A) σ (signedCoeff D _ g)
  let zf := twistedBasis (orientation A) (front hp σ) (signedCoeff D _ fg)
  let zb := twistedBasis (orientation A) (back hp σ) (signedCoeff D _ backG)
  have hH (b : (dual (coverChains A)).X (p : ℤ)) :
      H b z = ordinaryValue b (front hp τpos) • ordinaryBasis (back hp τpos) -
        ordinaryValue b (front hp τneg) • ordinaryBasis (back hp τneg) := by
    change coverNat hp (coverSpace A) b (D.maps.i.f (q : ℤ) z) = _
    rw [hi, map_sub, coverNat_basis, coverNat_basis]
  have hF (a : (dual (baseChains M)).X (p : ℤ)) :
      ordinaryAt A p q hp a z = ordinaryValue a (front hp σ) • zb := by
    rw [ordinaryAt_basis, hbtr]
    rfl
  let value (c : (twistedCochains A).X (p : ℤ)) :=
    (show (twistedChains A).X (p : ℤ) →ₗ[ℤ] ℤ from J.pairingIso.hom.f (p : ℤ) c) zf
  have hG (c : (twistedCochains A).X (p : ℤ)) :
      twistedAt D p q hp c z = value c • ordinaryBasis (back hp σ) :=
    twistedAt_basis D J hp c σ g

  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    change H ((pStar D.maps).f (p : ℤ) a) z = D.maps.i.f _ (ordinaryAt A p q hp a z)
    have epos : ordinaryValue ((pStar D.maps).f (p : ℤ) a) (front hp τpos) =
        ordinaryValue a (front hp σ) :=
      congrArg (fun x => (show (baseChains M).X (p : ℤ) →ₗ[ℤ] ℤ from a) x) hpfpos
    have eneg : ordinaryValue ((pStar D.maps).f (p : ℤ) a) (front hp τneg) =
        ordinaryValue a (front hp σ) :=
      congrArg (fun x => (show (baseChains M).X (p : ℤ) →ₗ[ℤ] ℤ from a) x) hpfneg
    rw [hH, hF, epos, eneg, map_zsmul, hib]
    exact (zsmul_sub _ _ _).symm
  · intro b
    change D.maps.p.f _ (H b z) = twistedAt D p q hp ((iStar D.maps J.pairingIso).f (p : ℤ) b) z
    have ei : value ((iStar D.maps J.pairingIso).f (p : ℤ) b) =
        ordinaryValue b (front hp τpos) - ordinaryValue b (front hp τneg) := by
      have hJ := ModuleCat.hom_inv_apply
        ((HomologicalComplex.eval _ _ (p : ℤ)).mapIso J.pairingIso) ((dualMap D.maps.i).f (p : ℤ) b)
      have he : J.pairingIso.hom.f (p : ℤ) ((iStar D.maps J.pairingIso).f (p : ℤ) b) =
          (dualMap D.maps.i).f (p : ℤ) b := hJ
      unfold value
      rw [he]
      change (show (coverChains A).X (p : ℤ) →ₗ[ℤ] ℤ from b) (D.maps.i.f (p : ℤ) zf) = _
      rw [hif, map_sub]
    rw [hH, hG, ei, map_sub, map_zsmul, map_zsmul, hpbpos, hpbneg]
    exact (sub_eq_add_neg _ _).trans (sub_zsmul (ordinaryBasis (back hp σ))
      (ordinaryValue b (front hp τpos)) (ordinaryValue b (front hp τneg))).symm
  · intro c
    change H ((sStar D.maps J.pairingIso).f (p : ℤ) c) z = D.maps.t.f _ (twistedAt D p q hp c z)
    let a := (show (twistedChains A).X (p : ℤ) →ₗ[ℤ] ℤ from J.pairingIso.hom.f (p : ℤ) c)
    have epos : ordinaryValue ((sStar D.maps J.pairingIso).f (p : ℤ) c) (front hp τpos) =
        value c := congrArg (fun x => a x) hsfpos
    have eneg : ordinaryValue ((sStar D.maps J.pairingIso).f (p : ℤ) c) (front hp τneg) =
        -value c := (congrArg (fun x => a x) hsfneg).trans (map_neg a _)
    rw [hH, hG, epos, eneg, map_zsmul, htb]
    rw [zsmul_add, neg_zsmul, sub_neg_eq_add]
  · intro b
    change D.maps.s.f _ (H b z) = ordinaryAt A p q hp ((tStar D.maps).f (p : ℤ) b) z
    let a := (show (coverChains A).X (p : ℤ) →ₗ[ℤ] ℤ from b)
    have et : ordinaryValue ((tStar D.maps).f (p : ℤ) b) (front hp σ) =
        ordinaryValue b (front hp τpos) + ordinaryValue b (front hp τneg) :=
      (congrArg (fun x => a x) htf).trans (map_add a _ _)
    rw [hH, hF, et, map_sub, map_zsmul, map_zsmul, hsbpos, hsbneg]
    change _ = (_ + _) • (twistedBasis (orientation A) (back hp σ) (signedCoeff D _ backG))
    rw [add_zsmul, zsmul_neg, sub_neg_eq_add]

set_option maxHeartbeats 450000 in
private theorem transfer_nat (D : AbsoluteData A) (J : AbsoluteDuality D)
    (p q : ℕ) (hp : p ≤ q) :
    (∀ a z, coverNat hp (coverSpace A) ((pStar D.maps).f (p : ℤ) a) (D.maps.i.f (q : ℤ) z) =
      D.maps.i.f ((q-p : ℕ) : ℤ) (ordinaryAt A p q hp a z)) ∧
    (∀ b z, D.maps.p.f ((q-p : ℕ) : ℤ) (coverNat hp (coverSpace A) b (D.maps.i.f (q : ℤ) z)) =
      twistedAt D p q hp ((iStar D.maps J.pairingIso).f (p : ℤ) b) z) ∧
    (∀ c z, coverNat hp (coverSpace A) ((sStar D.maps J.pairingIso).f (p : ℤ) c)
      (D.maps.i.f (q : ℤ) z) = D.maps.t.f ((q-p : ℕ) : ℤ) (twistedAt D p q hp c z)) ∧
    (∀ b z, D.maps.s.f ((q-p : ℕ) : ℤ) (coverNat hp (coverSpace A) b (D.maps.i.f (q : ℤ) z)) =
      ordinaryAt A p q hp ((tStar D.maps).f (p : ℤ) b) z) := by
  let H := liftedCoverNat D hp
  have formula := transfer_nat_basis D J p q hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a z
    exact DFunLike.congr_fun (twistedBasis_ext D q
      (f := H ((pStar D.maps).f (p : ℤ) a))
      (g := (D.maps.i.f _).hom.comp (ordinaryAt A p q hp a)) (fun σ g => (formula σ g).1 a)) z
  · intro b z
    exact DFunLike.congr_fun (twistedBasis_ext D q
      (f := (D.maps.p.f _).hom.comp (H b))
      (g := twistedAt D p q hp ((iStar D.maps J.pairingIso).f (p : ℤ) b))
      (fun σ g => (formula σ g).2.1 b)) z
  · intro c z
    exact DFunLike.congr_fun (twistedBasis_ext D q
      (f := H ((sStar D.maps J.pairingIso).f (p : ℤ) c))
      (g := (D.maps.t.f _).hom.comp (twistedAt D p q hp c)) (fun σ g => (formula σ g).2.2.1 c)) z
  · intro b z
    exact DFunLike.congr_fun (twistedBasis_ext D q
      (f := (D.maps.s.f _).hom.comp (H b))
      (g := ordinaryAt A p q hp ((tStar D.maps).f (p : ℤ) b))
      (fun σ g => (formula σ g).2.2.2 b)) z


private theorem castDegree_injective (K : Chains.{u}) {i j : ℤ} (h : i=j) :
    Function.Injective (castDegree K h) := by
  subst j
  exact Function.injective_id

private theorem extendCap_nat {C : Cochains.{u}} {D E : Chains.{u}}
    (op : ∀ (p q : ℕ), p ≤ q →
      C.X (p : ℤ) →ₗ[ℤ] D.X (q : ℤ) →ₗ[ℤ] E.X ((q-p : ℕ) : ℤ))
    {p q : ℕ} (hp : p ≤ q) (a : C.X (p : ℤ)) (z : D.X (q : ℤ)) :
    castDegree E (by omega : (q : ℤ)-(p : ℤ)=((q-p : ℕ) : ℤ))
      (extendCap op p (q : ℤ) a z) = op p q hp a z := by
  rw [extendCap, dite_eq_left (show (p : ℤ) ≤ (q : ℤ) by omega)]
  change castDegree E _ (castDegree E _ (op p q hp a z)) = _
  rw [P202.CapProducts.complexCast_comp]
  rfl

private theorem coverCap_nat {X : TopCat.{u}} {p q : ℕ} (hp : p ≤ q)
    (a : (dual (Top03Specs.CapCochain.ChainsOf X)).X (p : ℤ))
    (z : (Top03Specs.CapCochain.ChainsOf X).X (q : ℤ)) :
    castDegree (Top03Specs.CapCochain.ChainsOf X)
      (by omega : (q : ℤ)-(p : ℤ)=((q-p : ℕ) : ℤ))
      (capComponent X (q : ℤ) z (p : ℤ) a) = coverNat hp X a z := by
  rw [complexCast_ordinary]
  exact P202.CapProducts.cap_nonnegative ℤ X p q (q-p) (by omega)
    (ordinaryCochainsEquiv ℤ ℤ X p a) z

set_option maxHeartbeats 450000 in
private theorem transfer_all (D : AbsoluteData A) (J : AbsoluteDuality D) : Transfer D J := by
  intro q z p
  cases p with
  | negSucc r =>
    simp only [capComponent, ordinaryComponent, twistedComponent, comp_zero, zero_comp, and_self]
  | ofNat p =>
    change ((pStar D.maps).f (p : ℤ) ≫ capComponent (coverSpace A) q (D.maps.i.f q z) (p : ℤ) =
      ordinaryComponent A q z (p : ℤ) ≫ D.maps.i.f (q-(p : ℤ))) ∧
      (capComponent (coverSpace A) q (D.maps.i.f q z) (p : ℤ) ≫ D.maps.p.f (q-(p : ℤ)) =
        (iStar D.maps J.pairingIso).f (p : ℤ) ≫ twistedComponent D q z (p : ℤ)) ∧
      ((sStar D.maps J.pairingIso).f (p : ℤ) ≫ capComponent (coverSpace A) q (D.maps.i.f q z) (p : ℤ) =
        twistedComponent D q z (p : ℤ) ≫ D.maps.t.f (q-(p : ℤ))) ∧
      (capComponent (coverSpace A) q (D.maps.i.f q z) (p : ℤ) ≫ D.maps.s.f (q-(p : ℤ)) =
        (tStar D.maps).f (p : ℤ) ≫ ordinaryComponent A q z (p : ℤ))
    by_cases h : (p : ℤ) ≤ q
    · lift q to ℕ using (by omega)
      have hp : p ≤ q := by omega
      have hk : (q : ℤ)-(p : ℤ) = ((q-p : ℕ) : ℤ) := by omega
      have hF (a : (dual (baseChains M)).X (p : ℤ)) :
          castDegree (twistedChains A) hk (ordinaryComponent A (q : ℤ) z (p : ℤ) a) =
            ordinaryAt A p q hp a z :=
        extendCap_nat (ordinaryAt A) hp a z
      have hG (a : (twistedCochains A).X (p : ℤ)) :
          castDegree (baseChains M) hk (twistedComponent D (q : ℤ) z (p : ℤ) a) =
            twistedAt D p q hp a z :=
        extendCap_nat (twistedAt D) hp a z
      let Z := D.maps.i.f (q : ℤ) z
      let H := capComponent (coverSpace A) (q : ℤ) Z (p : ℤ)
      let F := ordinaryComponent A (q : ℤ) z (p : ℤ)
      let G := twistedComponent D (q : ℤ) z (p : ℤ)
      have hH (b : (dual (coverChains A)).X (p : ℤ)) :
          castDegree (coverChains A) hk (H b) = coverNat hp (coverSpace A) b Z :=
        coverCap_nat hp b Z
      have ht := transfer_nat D J p q hp
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply castDegree_injective (coverChains A) hk
        change castDegree (coverChains A) hk (H ((pStar D.maps).f (p : ℤ) a)) =
          castDegree (coverChains A) hk (D.maps.i.f _ (F a))
        calc
          _ = coverNat hp (coverSpace A) ((pStar D.maps).f (p : ℤ) a) Z := hH _
          _ = D.maps.i.f ((q-p : ℕ) : ℤ) (ordinaryAt A p q hp a z) := ht.1 a z
          _ = D.maps.i.f ((q-p : ℕ) : ℤ) (castDegree (twistedChains A) hk (F a)) :=
            congrArg (fun x => D.maps.i.f ((q-p : ℕ) : ℤ) x) (hF a).symm
          _ = _ := (complexCast_map ℤ D.maps.i hk (F a)).symm
      · apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro b
        apply castDegree_injective (baseChains M) hk
        change castDegree (baseChains M) hk (D.maps.p.f _ (H b)) =
          castDegree (baseChains M) hk (G ((iStar D.maps J.pairingIso).f (p : ℤ) b))
        calc
          _ = D.maps.p.f ((q-p : ℕ) : ℤ) (castDegree (coverChains A) hk (H b)) :=
            complexCast_map ℤ D.maps.p hk (H b)
          _ = D.maps.p.f ((q-p : ℕ) : ℤ) (coverNat hp (coverSpace A) b Z) :=
            congrArg (fun x => D.maps.p.f ((q-p : ℕ) : ℤ) x) (hH b)
          _ = twistedAt D p q hp ((iStar D.maps J.pairingIso).f (p : ℤ) b) z := ht.2.1 b z
          _ = _ := (hG _).symm
      · apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        apply castDegree_injective (coverChains A) hk
        change castDegree (coverChains A) hk (H ((sStar D.maps J.pairingIso).f (p : ℤ) c)) =
          castDegree (coverChains A) hk (D.maps.t.f _ (G c))
        calc
          _ = coverNat hp (coverSpace A) ((sStar D.maps J.pairingIso).f (p : ℤ) c) Z := hH _
          _ = D.maps.t.f ((q-p : ℕ) : ℤ) (twistedAt D p q hp c z) := ht.2.2.1 c z
          _ = D.maps.t.f ((q-p : ℕ) : ℤ) (castDegree (baseChains M) hk (G c)) :=
            congrArg (fun x => D.maps.t.f ((q-p : ℕ) : ℤ) x) (hG c).symm
          _ = _ := (complexCast_map ℤ D.maps.t hk (G c)).symm
      · apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro b
        apply castDegree_injective (twistedChains A) hk
        change castDegree (twistedChains A) hk (D.maps.s.f _ (H b)) =
          castDegree (twistedChains A) hk (F ((tStar D.maps).f (p : ℤ) b))
        calc
          _ = D.maps.s.f ((q-p : ℕ) : ℤ) (castDegree (coverChains A) hk (H b)) :=
            complexCast_map ℤ D.maps.s hk (H b)
          _ = D.maps.s.f ((q-p : ℕ) : ℤ) (coverNat hp (coverSpace A) b Z) :=
            congrArg (fun x => D.maps.s.f ((q-p : ℕ) : ℤ) x) (hH b)
          _ = ordinaryAt A p q hp ((tStar D.maps).f (p : ℤ) b) z := ht.2.2.2 b z
          _ = _ := (hF _).symm
    · have hH : capComponent (coverSpace A) q (D.maps.i.f q z) (p : ℤ) = 0 := by
        change ModuleCat.ofHom (LinearMap.applyₗ (R := ℤ) (D.maps.i.f q z) ∘ₗ
          P202Specs.CapProducts.cap ℤ (coverSpace A) p q ∘ₗ
          (ordinaryCochainsEquiv ℤ ℤ (coverSpace A) p).toLinearMap) = 0
        rw [P202.CapProducts.zeroAbove ℤ (coverSpace A) p q (by omega)]
        simp
      have hF : ordinaryComponent A q z (p : ℤ) = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        change ordinaryCap A p q a z = 0
        simp [ordinaryCap, extendCap, h]
      have hG : twistedComponent D q z (p : ℤ) = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        change twistedCap D p q a z = 0
        simp [twistedCap, extendCap, h]
      simp only [hF, hG, hH, comp_zero, zero_comp, and_self]

theorem transfer : Top03Specs.CapTransfer.Expected.transfer.{u} := by
  intro n M _ A D J
  exact transfer_all D J

theorem boundary : Top03Specs.CapTransfer.Expected.boundary.{u} := by
  intro n M _ A D J
  exact boundaries D J (transfer_all D J)

theorem descends : Top03Specs.CapTransfer.Expected.descends.{u} := by
  intro n M _ A D J
  exact descends_of_transfer D J (transfer_all D J)

theorem cycleMaps : Top03Specs.CapTransfer.Expected.cycleMaps.{u} := by
  intro n M _ A D J q z
  exact cycleMaps_of_transfer D J (transfer_all D J) q z

private theorem homology_op_value {C : Cochains.{u}} {D E : Chains.{u}} {op : Operation C D E}
    (S : P202.CapProducts.CapSystem C D E) (hS : IsCapSystem op S)
    (p : ℕ) (q : ℤ) (z : D.cycles q) (f : C ⟶ regraded q E)
    (hf : ∀ a, f.f (p : ℤ) a = op p q a (D.iCycles q z))
    (a : C.homology (p : ℤ)) :
    (Top03Specs.CapCochain.regradedHomologyIso q E (p : ℤ)).hom (homologyMap f (p : ℤ) a) =
      S.homologyOp p q a (D.homologyπ q z) := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ (p : ℤ))).mp inferInstance a
  let v := cyclesMap f (p : ℤ) a
  obtain ⟨b, hb, hπ⟩ := Top03.CapCochain.regradedHomologyIso_represents q E (p : ℤ) v
  have hnat : homologyMap f (p : ℤ) (C.homologyπ (p : ℤ) a) =
      (regraded q E).homologyπ (p : ℤ) v :=
    congrArg (fun m => m a) (homologyπ_naturality f (p : ℤ))
  rw [hnat, hπ, S.homologyOp_rep]
  have hval : (regraded q E).iCycles (p : ℤ) v = f.f (p : ℤ) (C.iCycles (p : ℤ) a) :=
    congrArg (fun m => m a) (cyclesMap_i f (p : ℤ))
  congr 1
  apply P202.CapProducts.cycles_injective E (q-(p : ℤ))
  rw [hb, hval, hf, S.cycleOp_i, hS]
  rfl

private theorem homology_eq_of_component {C E : Cochains.{u}}
    (f g : C ⟶ E) (p : ℤ) (h : f.f p = g.f p) :
    homologyMap f p = homologyMap g p := by
  have hc : cyclesMap f p = cyclesMap g p := by
    apply (cancel_mono (E.iCycles p)).mp
    rw [cyclesMap_i, cyclesMap_i, h]
  apply (cancel_epi (C.homologyπ p)).mp
  rw [homologyπ_naturality, homologyπ_naturality, hc]

theorem homology : Top03Specs.CapTransfer.Expected.homology.{u} := by
  intro n M _ A D J q z K
  obtain ⟨_, _, ⟨S, hS⟩, S', hS'⟩ := descends D J
  have hF {v : (twistedChains A).cycles q} (L : CycleMaps D J q v) (p : ℕ) a :
      L.F.f (p : ℤ) a = ordinaryCap A p q a ((twistedChains A).iCycles q v) := by
    rw [L.F_components]
    rfl
  have hG {v : (twistedChains A).cycles q} (L : CycleMaps D J q v) (p : ℕ) a :
      L.G.f (p : ℤ) a = twistedCap D p q a ((twistedChains A).iCycles q v) := by
    rw [L.G_components]
    rfl
  refine ⟨⟨S, hS, fun p => homology_op_value S hS p q z K.F (hF K p)⟩,
    ⟨S', hS', fun p => homology_op_value S' hS' p q z K.G (hG K p)⟩, ?_⟩
  intro z' K' w hw p
  have hz : (twistedChains A).homologyπ q z = (twistedChains A).homologyπ q z' := by
    have hz0 := (P202.CapProducts.chain_class_zero_iff (twistedChains A) q (z'-z)).mpr
      ⟨w, by rw [map_sub]; exact hw.symm⟩
    rw [map_sub, sub_eq_zero] at hz0
    exact hz0.symm
  cases p with
  | negSucc p =>
    have hF0 : K.F.f (.negSucc p) = K'.F.f (.negSucc p) :=
      (K.F_components _).trans (K'.F_components _).symm
    have hG0 : K.G.f (.negSucc p) = K'.G.f (.negSucc p) :=
      (K.G_components _).trans (K'.G_components _).symm
    exact ⟨homology_eq_of_component _ _ _ hF0, homology_eq_of_component _ _ _ hG0⟩
  | ofNat p =>
    constructor
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply (ModuleCat.mono_iff_injective
        (Top03Specs.CapCochain.regradedHomologyIso q (twistedChains A) (p : ℤ)).hom).mp inferInstance
      exact (homology_op_value S hS p q z K.F (hF K p) a).trans
        ((congrArg (fun b => S.homologyOp p q a b) hz).trans
          (homology_op_value S hS p q z' K'.F (hF K' p) a).symm)
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply (ModuleCat.mono_iff_injective
        (Top03Specs.CapCochain.regradedHomologyIso q (baseChains M) (p : ℤ)).hom).mp inferInstance
      exact (homology_op_value S' hS' p q z K.G (hG K p) a).trans
        ((congrArg (fun b => S'.homologyOp p q a b) hz).trans
          (homology_op_value S' hS' p q z' K'.G (hG K' p) a).symm)

theorem existsCycleMaps : Expected.existsCycleMaps.{u} := by
  intro n M _ _ _ A
  obtain ⟨D⟩ := Top03.OrientationSheetExactSequences.absolute A
  obtain ⟨J⟩ := Top03.OrientationSheetExactSequences.absoluteDuality D
  exact ⟨D, J, fun z => cycleMaps D J (n : ℤ) z⟩

noncomputable def ordinaryCap : Expected.ordinaryCap_type.{u} :=
  Expected.ordinaryCap_value

noncomputable def twistedCap : Expected.twistedCap_type.{u} :=
  Expected.twistedCap_value

end Top03.CapTransfer
