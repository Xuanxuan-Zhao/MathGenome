import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrientationSheetExactSequences
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.CapCochain
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts

/-! Integral cap on the base of the canonical orientation double cover. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

attribute [local instance 2000] DirectSum.instModule

open Classical
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Convexity
open scoped Simplicial TensorProduct DirectSum
open P202Specs.LocalOrientation (Manifold)
open P202Specs.SingularChains (Simplex)
open P202Specs.AlexanderWhitney (interval intervalInclusion)
open Top03Specs.OrientationSheetExactSequences
open Top03Specs.CapCochain (regraded regrading capComponent capCochainMap)

namespace Top03Specs.CapTransfer

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}

abbrev baseChains (M : Type u) [TopologicalSpace M] := CapCochain.ChainsOf (TopCat.of M)
abbrev coverChains (A : Manifold n M) := CapCochain.ChainsOf (coverSpace A)
abbrev twistedChains (A : Manifold n M) := LocalSingular.chains (orientation A)
abbrev twistedCochains (A : Manifold n M) := LocalSingular.cochains (orientation A)

abbrev front {X : TopCat.{u}} {p q : ℕ} (h : p ≤ q) (σ : Simplex X q) : Simplex X p :=
  interval σ 0 p (by omega)

abbrev back {X : TopCat.{u}} {p q : ℕ} (h : p ≤ q) (σ : Simplex X q) : Simplex X (q-p) :=
  interval σ p (q-p) (by omega)

/-- The back inclusion carries the initial vertex to vertex `p`. -/
abbrev backArrow {X : TopCat.{u}} {p q : ℕ} (h : p ≤ q) (σ : Simplex X q) :=
  LocalSingular.simplexArrow (intervalInclusion p (q-p) q (by omega)).op σ

private theorem eval_zsmul {U V : Type*} [AddCommGroup U] [Module ℤ U]
    [AddCommGroup V] [Module ℤ V] (r : ℤ) (f : U →ₗ[ℤ] V) (x : U) :
    (r • f) x = r • f x :=
  (LinearMap.evalAddMonoidHom x).map_zsmul r f

/-- Assemble a bilinear map out of a direct sum in its chain argument. -/
private def assemble {U V : Type*} [AddCommGroup U] [Module ℤ U]
    [AddCommGroup V] [Module ℤ V] {ι : Type*}
    (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module ℤ (W i)]
    (f : ∀ i, U →ₗ[ℤ] W i →ₗ[ℤ] V) : U →ₗ[ℤ] (⨁ i, W i) →ₗ[ℤ] V where
  toFun a := DirectSum.toModule (M := W) ℤ ι V fun i => f i a
  map_add' a b := by
    apply DirectSum.linearMap_ext (R := ℤ) (M := W)
    intro i
    apply LinearMap.ext
    intro x
    simp [DirectSum.toModule_lof]
  map_smul' r a := by
    apply DirectSum.linearMap_ext (R := ℤ) (M := W)
    intro i
    apply LinearMap.ext
    intro x
    simp [DirectSum.toModule_lof, eval_zsmul]

abbrev ordinaryValue {X : TopCat.{u}} {p : ℕ}
    (a : (CapCochain.CochainsOf X).X (p : ℤ)) (σ : Simplex X p) : ℤ :=
  (show (CapCochain.ChainsOf X).X (p : ℤ) →ₗ[ℤ] ℤ from a) (ordinaryBasis σ)

/-- Change the chain and result coordinates of an integral bilinear map. -/
private def changeCoordinates {U V W V' W' : Type*}
    [AddCommGroup U] [Module ℤ U] [AddCommGroup V] [Module ℤ V]
    [AddCommGroup W] [Module ℤ W] [AddCommGroup V'] [Module ℤ V']
    [AddCommGroup W'] [Module ℤ W']
    (a : U →ₗ[ℤ] V →ₗ[ℤ] W) (f : V' →ₗ[ℤ] V) (g : W →ₗ[ℤ] W') :
    U →ₗ[ℤ] V' →ₗ[ℤ] W' where
  toFun x := g.comp ((a x).comp f)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    simp
  map_smul' r x := by
    apply LinearMap.ext
    intro v
    simp [eval_zsmul]

private def capWithValue {U V W : Type*} [AddCommGroup U] [Module ℤ U]
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (a : U →ₗ[ℤ] ℤ) (f : V →ₗ[ℤ] W) : U →ₗ[ℤ] V →ₗ[ℤ] W where
  toFun x := (a x) • f
  map_add' x y := by simp [add_smul]
  map_smul' r x := by
    apply LinearMap.ext
    intro v
    simp [mul_smul, eval_zsmul]

private theorem frontVertex {X : TopCat.{u}} {p q : ℕ} (h : p ≤ q)
    (σ : Simplex X q) : LocalSingular.vertex (front h σ) 0 = LocalSingular.vertex σ 0 := by
  change P202Specs.SingularChains.simplexEquiv X q σ
    ((StdSimplex.single 0).map (intervalInclusion 0 p q (by omega)).toOrderHom) = _
  rw [StdSimplex.map_single]
  rfl

private def ordinaryAtSimplex (A : Manifold n M) {p q : ℕ} (h : p ≤ q)
    (σ : Simplex (TopCat.of M) q) :
    (dual (baseChains M)).X (p : ℤ) →ₗ[ℤ] LocalSingular.Fiber (orientation A) σ →ₗ[ℤ]
      (twistedChains A).X ((q-p : ℕ) : ℤ) :=
  capWithValue (LinearMap.applyₗ (R := ℤ) (ordinaryBasis (front h σ)))
    ((LocalSingular.chainDegree (orientation A) (q-p)).inv.hom.comp
      ((LocalSingular.generator (orientation A) (back h σ)).comp
        ((orientation A).map (backArrow h σ)).hom))

/-- Cap an ordinary cochain against a twisted chain in nonnegative degrees. -/
def ordinaryAt (A : Manifold n M) (p q : ℕ) (h : p ≤ q) :
    (dual (baseChains M)).X (p : ℤ) →ₗ[ℤ] (twistedChains A).X (q : ℤ) →ₗ[ℤ]
      (twistedChains A).X ((q-p : ℕ) : ℤ) :=
  changeCoordinates
    (assemble (fun σ : Simplex (TopCat.of M) q => LocalSingular.Fiber (orientation A) σ)
      (ordinaryAtSimplex A h))
    (LocalSingular.chainDegree (orientation A) q).hom.hom LinearMap.id

private def twistedAtSimplex (D : AbsoluteData A) {p q : ℕ} (h : p ≤ q)
    (σ : Simplex (TopCat.of M) q) :
    (twistedCochains A).X (p : ℤ) →ₗ[ℤ] LocalSingular.Fiber (orientation A) σ →ₗ[ℤ]
      (baseChains M).X ((q-p : ℕ) : ℤ) :=
  let L := orientation A
  let e := OrientationSignSystem.fiberIso A (LocalSingular.vertex σ 0) (D.fiberId _)
  let eval : (twistedCochains A).X (p : ℤ) →ₗ[ℤ] LocalSingular.Fiber L (front h σ) :=
    (LinearMap.proj (front h σ)).comp (LocalSingular.cochainDegree L p).hom.hom
  let ef := OrientationSignSystem.fiberIso A (LocalSingular.vertex (front h σ) 0) (D.fiberId _)
  let pairing := OrientationSignSystem.bilinear n (LocalSingular.vertex σ 0)
  let pair := ((pairing.compl₂ e.toLinearMap).comp
    ((eqToIso (congrArg (OrientationSignSystem.fiber n) (frontVertex h σ))).hom.hom.comp
      (ef.toLinearMap.comp eval)))
  changeCoordinates pair LinearMap.id
    (LinearMap.toSpanSingleton ℤ _ (ordinaryBasis (back h σ)))

/-- Cap a twisted cochain against a twisted chain, using the orientation pairing. -/
def twistedAt (D : AbsoluteData A) (p q : ℕ) (h : p ≤ q) :
    (twistedCochains A).X (p : ℤ) →ₗ[ℤ] (twistedChains A).X (q : ℤ) →ₗ[ℤ]
      (baseChains M).X ((q-p : ℕ) : ℤ) :=
  changeCoordinates
    (assemble (fun σ : Simplex (TopCat.of M) q => LocalSingular.Fiber (orientation A) σ)
      (twistedAtSimplex D h))
    (LocalSingular.chainDegree (orientation A) q).hom.hom LinearMap.id

/-- Linear identification along equality of degrees in a fixed complex. -/
abbrev castDegree (K : Chains.{u}) {i j : ℤ} (h : i = j) : K.X i →ₗ[ℤ] K.X j :=
  P202.CapProducts.complexCast ℤ K h

abbrev Operation (C : Cochains.{u}) (D E : Chains.{u}) :=
  ∀ (p : ℕ) (q : ℤ), C.X (p : ℤ) →ₗ[ℤ] D.X q →ₗ[ℤ] E.X (q-p)

/-- Extend the natural-degree operations by zero in degrees below the cochain. -/
private def extendCap {C : Cochains.{u}} {D E : Chains.{u}}
    (op : ∀ (p q : ℕ), p ≤ q →
      C.X (p : ℤ) →ₗ[ℤ] D.X (q : ℤ) →ₗ[ℤ] E.X ((q-p : ℕ) : ℤ)) :
    Operation C D E :=
  fun p q =>
    if h : (p : ℤ) ≤ q then
      changeCoordinates (op p q.toNat (by omega)) (castDegree D (by omega : q = (q.toNat : ℤ)))
        (castDegree E (by omega : ((q.toNat-p : ℕ) : ℤ) = q-p))
    else 0

def ordinaryCap (A : Manifold n M) : Operation (dual (baseChains M)) (twistedChains A)
    (twistedChains A) :=
  extendCap (ordinaryAt A)

def twistedCap (D : AbsoluteData A) : Operation (twistedCochains A) (twistedChains A)
    (baseChains M) :=
  extendCap (twistedAt D)

private def atChain {U V W : Type*} [AddCommGroup U] [Module ℤ U]
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (op : U →ₗ[ℤ] V →ₗ[ℤ] W) (z : V) : U →ₗ[ℤ] W where
  toFun a := op a z
  map_add' a b := by simp
  map_smul' r a := by
    simp only [RingHom.id_apply, LinearMap.map_smul, eval_zsmul]
    exact (int_smul_eq_zsmul inferInstance r (op a z)).symm

abbrev ordinaryComponent (A : Manifold n M) (q : ℤ) (z : (twistedChains A).X q) (p : ℤ) :
    (dual (baseChains M)).X p ⟶ (regraded q (twistedChains A)).X p :=
  match p with
  | .ofNat k => ModuleCat.ofHom (atChain (ordinaryCap A k q) z)
  | .negSucc _ => 0

abbrev twistedComponent (D : AbsoluteData A) (q : ℤ) (z : (twistedChains A).X q) (p : ℤ) :
    (twistedCochains A).X p ⟶ (regraded q (baseChains M)).X p :=
  match p with
  | .ofNat k => ModuleCat.ofHom (atChain (twistedCap D k q) z)
  | .negSucc _ => 0

/-- The four identities hold on arbitrary chains, including those that are not cycles. -/
def Transfer (D : AbsoluteData A) (J : AbsoluteDuality D) : Prop :=
  ∀ (q : ℤ) (z : (twistedChains A).X q) (p : ℤ),
    let H := capComponent (coverSpace A) q (D.maps.i.f q z) p
    let F := ordinaryComponent A q z p
    let G := twistedComponent D q z p
    (pStar D.maps).f p ≫ H = F ≫ D.maps.i.f (q-p) ∧
      H ≫ D.maps.p.f (q-p) = (iStar D.maps J.pairingIso).f p ≫ G ∧
      (sStar D.maps J.pairingIso).f p ≫ H = G ≫ D.maps.t.f (q-p) ∧
      H ≫ D.maps.s.f (q-p) = (tStar D.maps).f p ≫ F

/-- The same boundary law as for ordinary cap, on the actual chain complexes. -/
def Boundary {C : Cochains.{u}} {D E : Chains.{u}} (op : Operation C D E) : Prop :=
  ∀ (p : ℕ) (q : ℤ) (a : C.X (p : ℤ)) (z : D.X q),
    E.d (q-p) (q-p-1) (op p q a z) = (-1 : ℤ)^p •
      (castDegree E (by omega : (q-1)-(p : ℤ)=q-p-1)
        (op p (q-1) a (D.d q (q-1) z)) -
       castDegree E (by omega : q-((p+1 : ℕ) : ℤ)=q-p-1)
        (op (p+1) q (C.d (p : ℤ) ((p+1 : ℕ) : ℤ) a) z))

/-- Changing a chain by a boundary changes its cap with a closed cochain
by a boundary in the complementary degree. -/
def ClosedCapBoundary {C : Cochains.{u}} {D E : Chains.{u}} (op : Operation C D E) : Prop :=
  ∀ (p : ℕ) (q : ℤ) (a : C.X (p : ℤ))
    (_ : C.d (p : ℤ) ((p+1 : ℕ) : ℤ) a = 0) (z z' : D.X q) (w : D.X (q+1)),
    z' - z = D.d (q+1) q w →
      ∃ v : E.X (q-(p : ℤ)+1), op p q a z' - op p q a z = E.d _ (q-p) v

/-- With the cover cycle induced by `i`, the three caps form two commuting
diagrams of cochain maps. The component clauses fix the literal maps. -/
structure CycleMaps (D : AbsoluteData A) (J : AbsoluteDuality D) (q : ℤ)
    (z : (twistedChains A).cycles q) where
  F : dual (baseChains M) ⟶ regraded q (twistedChains A)
  G : twistedCochains A ⟶ regraded q (baseChains M)
  Fhat : dual (coverChains A) ⟶ regraded q (coverChains A)
  F_components : ∀ p, F.f p = ordinaryComponent A q ((twistedChains A).iCycles q z) p
  G_components : ∀ p, G.f p = twistedComponent D q ((twistedChains A).iCycles q z) p
  Fhat_eq : Fhat = capCochainMap (coverSpace A) q (cyclesMap D.maps.i q z)
  first_left : pStar D.maps ≫ Fhat = F ≫ (regrading q).map D.maps.i
  first_right : Fhat ≫ (regrading q).map D.maps.p = iStar D.maps J.pairingIso ≫ G
  second_left : sStar D.maps J.pairingIso ≫ Fhat = G ≫ (regrading q).map D.maps.t
  second_right : Fhat ≫ (regrading q).map D.maps.s = tStar D.maps ≫ F

/-- The integer-degree cap system uses this cap in every complementary degree. -/
def IsCapSystem {C : Cochains.{u}} {D E : Chains.{u}} (op : Operation C D E)
    (S : P202.CapProducts.CapSystem C D E) : Prop :=
  ∀ (p : ℕ) (q k : ℤ) (h : q-(p : ℤ) = k) a z, S.op p q k h a z = castDegree E h (op p q a z)

namespace Expected

def ordinaryCap_type := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M),
  Operation (dual (baseChains M)) (twistedChains A) (twistedChains A)

def twistedCap_type := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
  (_ : AbsoluteData A), Operation (twistedCochains A) (twistedChains A) (baseChains M)

abbrev ordinaryCap_value : ordinaryCap_type.{u} := @ordinaryCap
abbrev twistedCap_value : twistedCap_type.{u} := @twistedCap

def transfer : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A) (J : AbsoluteDuality D), Transfer D J

def boundary : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A) (_J : AbsoluteDuality D), Boundary (ordinaryCap A) ∧ Boundary (twistedCap D)

def descends : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A) (_J : AbsoluteDuality D),
    ClosedCapBoundary (ordinaryCap A) ∧ ClosedCapBoundary (twistedCap D) ∧
    (∃ S, IsCapSystem (ordinaryCap A) S) ∧ (∃ S, IsCapSystem (twistedCap D) S)

def cycleMaps : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A) (J : AbsoluteDuality D) (q : ℤ) (z : (twistedChains A).cycles q),
    Nonempty (CycleMaps D J q z)

/-- The maps induced by the two base caps are the homology operations with the chain
argument fixed to the given cycle class. They agree for homologous cycles. -/
def homology : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A) (J : AbsoluteDuality D) (q : ℤ)
    (z : (twistedChains A).cycles q) (K : CycleMaps D J q z),
    (∃ S, IsCapSystem (ordinaryCap A) S ∧
      ∀ (p : ℕ) (a : (dual (baseChains M)).homology (p : ℤ)),
        (CapCochain.regradedHomologyIso q (twistedChains A) (p : ℤ)).hom
          (homologyMap K.F (p : ℤ) a) = S.homologyOp p q a ((twistedChains A).homologyπ q z)) ∧
    (∃ S, IsCapSystem (twistedCap D) S ∧
      ∀ (p : ℕ) (a : (twistedCochains A).homology (p : ℤ)),
        (CapCochain.regradedHomologyIso q (baseChains M) (p : ℤ)).hom
          (homologyMap K.G (p : ℤ) a) = S.homologyOp p q a ((twistedChains A).homologyπ q z)) ∧
    ∀ (z' : (twistedChains A).cycles q) (K' : CycleMaps D J q z')
      (w : (twistedChains A).X (q+1)),
      (twistedChains A).iCycles q z' - (twistedChains A).iCycles q z =
        (twistedChains A).d (q+1) q w →
      ∀ p : ℤ, homologyMap K.F p = homologyMap K'.F p ∧
        homologyMap K.G p = homologyMap K'.G p

/-- In particular the construction is available in the manifold dimension
for every cycle, hence for every representative of the fundamental class. -/
def existsCycleMaps : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (A : Manifold n M),
    ∃ (D : AbsoluteData A) (J : AbsoluteDuality D),
      ∀ z : (twistedChains A).cycles (n : ℤ), Nonempty (CycleMaps D J (n : ℤ) z)

end Expected
end Top03Specs.CapTransfer
