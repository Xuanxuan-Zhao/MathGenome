import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFunctor

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointTopology.Bundles.Grass
open Topology JointTopology.Homotopy
open JointGeometry.StableExact.Specs (sphereSpectrum)
open JointGeometry.StableModels.SuspensionGeometry.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomRealizationSpec
open BottSpaceSpec ThomFunctorSpec ThomLevels ThomTowerSpec MonoidalCategory

def viaHomeo {X Y : BasedSpace.{0}} (m : BasedMap X Y) :=
  ∃ e : X ≃ₜ Y, ∀ x, e x = m x

abbrev parameter {B : BU} (P : Base B) (Z : Type) [TopologicalSpace Z] [T2Space Z] :
    Base B := ⟨Z × P.X,P.f.comp .snd⟩

def loopProduct {B : BU} (M : Realization B) (F : BottSystem B)
    (k : ℕ) [IsIso (M.arrow (finish F k))] :=
  M.arrow (start F k) ≫ inv (M.arrow (finish F k)) ≫ M.arrow (multiply F k)

def loopProductType := BundleSpec.signature (@loopProduct)

def rankConstructionCore : Prop := ThomFunctorSpec.rankConstruction
def realizationCore : Prop := ThomFunctorSpec.realization

def transport : Prop :=
  ∀ {B : BU} (M : Realization B) (w : M.Invariance), M.Transport

def compactLift : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {B : BU} (P : Base B) [CompactSpace X] (g : C(X,P.X)),
    ∃ r, ∀ s, r ≤ s → ∃ l : C(X,Plane ℂ s ⊤),
      ∀ x, B.tower.inc s (l x) = P.f (g x)

def unions : Prop :=
  ∀ {B : BU} (M : Realization B), M.Unions

def isoOfLevels : Prop :=
  ∀ {E F : ConvenientSpectrum.{0}} (f : E ⟶ F)
    (h : ∀ n, viaHomeo (f.hom.level n)), IsIso f

def sphere : Prop :=
  ∀ {B : BU} (M : Realization B), ∃ S : ConvenientSpectrum.{0},
    S.obj = sphereSpectrum ∧ Nonempty (M.T (point B) ≅ L.obj S)

def overHomotopy : Prop :=
  ∀ {B : BU} {P Q : Base B} (M : Realization B) {u v : Over P Q}
    (H : u.g.Homotopy v.g) (o : ∀ t x, Q.f (H (t,x)) = P.f x),
    M.arrow u = M.arrow v

def overEquivalence : Prop :=
  ∀ {B : BU} {P Q : Base B} (M : Realization B) (u : Over P Q) (v : Over Q P)
    (h : (u.thenMap v).g.Homotopy (.id _)) (k : (v.thenMap u).g.Homotopy (.id _))
    (hp : ∀ t x, P.f (h (t,x)) = P.f x) (hq : ∀ t y, Q.f (k (t,y)) = Q.f y),
    IsIso (M.arrow u)

def evenStable : Prop :=
  ∀ {E F : ConvenientSpectrum.{0}} (f : E ⟶ F)
    (h : ∀ r n, Function.Bijective (piMap (f.hom.level (2*r)) n)),
    convenientStableEquivalence f

def universalMU : Prop :=
  ∀ {B : BU} (M : Realization B) [T2Space B.Space], M.MU

def finishIso : Prop :=
  ∀ {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance) (k : ℕ), IsIso (M.arrow (finish F k))

def productStable : Prop :=
  ∀ {B : BU} (M : Realization B) (F : BottSystem B) (e : H ≌ SH) [MonoidalCategory SH]
    (unit : 𝟙_ SH ≅ e.functor.obj (M.T (point B)))
    (external : ∀ P Q, e.functor.obj (M.T P) ⊗ e.functor.obj (M.T Q) ≅
      e.functor.obj (M.T (box F P Q)))
    (natural : ∀ {P Q R S} (u : Over P Q) (v : Over R S),
      (e.functor.map (M.arrow u) ⊗ₘ e.functor.map (M.arrow v)) ≫ (external Q S).hom =
      (external P R).hom ≫ e.functor.map (M.arrow (boxMap F u v)))
    (k : ℕ) (u : Over (loops F k) (loops F (k+1)))
    (h : ∀ a, Pad (k := k) a (u.g a))
    [IsIso (M.arrow (finish F k))] [IsIso (M.arrow (finish F (k+1)))],
    let t := e.functor.map (M.arrow u)
    ((external _ _).hom ≫ e.functor.map (loopProduct M F k)) ≫ t =
      (t ⊗ₘ t) ≫ (external _ _).hom ≫ e.functor.map (loopProduct M F (k+1)) ∧
    unit.hom ≫ e.functor.map (M.arrow (origin F k)) ≫ t =
      unit.hom ≫ e.functor.map (M.arrow (origin F (k+1)))

def assembleModel : Prop :=
  ∀ {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance) (x : M.Excision) (d : M.DiskFormula)
    (p : Multiplicative F M), Nonempty (ThomFunctorSpec.ThomModel F)

def relativeSquare : Prop :=
  ∀ {B : BU} {P Q R S : Base B} (M : Realization B) (w : M.Invariance) (u : Over P Q) (v : Over R S)
    (a : Over P R) (b : Over Q S) (ha : HPi.Spec.weakEquivalence a.g)
    (hb : HPi.Spec.weakEquivalence b.g) (h : ∀ x, b.g (u.g x) = v.g (a.g x)),
    Nonempty (M.relative u ≅ M.relative v)

def relativeHomotopy : Prop :=
  ∀ {B : BU} (M : Realization B) (w : M.Invariance)
    {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (i : C(X,Y)) (f g : C(Y,B.Space)) (h : f.Homotopic g),
    let j (l : C(Y,B.Space)) : Over (⟨X,l.comp i⟩ : Base B) (⟨Y,l⟩ : Base B) :=
      ⟨i,fun _ => rfl⟩
    Nonempty (M.relative (j f) ≅ M.relative (j g))

def parameterQuotient : Prop :=
  ∀ {B : BU} (P : Base B) (A : Utower) (r : ℕ) (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] (z₀ : Z),
    ∃ m : C(Z × level P A r,level (parameter P Z) A r),
      IsQuotientMap m ∧ (∀ z, m (z,(level P A r).point) = (level (parameter P Z) A r).point) ∧
      (∀ z x y h, m (z,mk P A r x y h) = mk (parameter P Z) A r (z,x) y h) ∧
      ∀ z w x y, m (z,x) = m (w,y) ↔
        (z = w ∧ x = y) ∨ (x = (level P A r).point ∧ y = (level P A r).point)

def diskOfSuccessor : Prop :=
  ∀ {B : BU} (M : Realization B) (w : M.Invariance)
    (succ : ∀ d (Q : Base B), Nonempty (M.relative (edge (d+1) Q (Q.f.comp .snd)) ≅
      L.obj (suspensionFunctor.obj^[d+1] (M.obj Q).E))), M.DiskFormula

def excisionOfSuccessor : Prop :=
  ∀ {B : BU} (M : Realization B) (succ : ∀ {P R : Base B} (u : Over P R), IsClosedEmbedding u.g →
    ∀ (d : ℕ) (Q : Base B) (a : C(Disk (d+1) × Q.X,R.X)),
    IsQuotientMap a → (∀ z, a z ∈ Set.range u.g ↔ rim z.1) →
    (∀ z w, ¬rim z.1 → a z = a w → z = w) →
    Nonempty (M.relative u ≅ M.relative (edge (d+1) Q (R.f.comp a)))), M.Excision

def recoverParameter : Prop :=
  ∀ {B : BU} {P : Base B} {A : Utower} {r : ℕ} {X : Type} [TopologicalSpace X] (g : C(X,level P A r)) (h : ∀ x, g x ≠ (level P A r).point),
    ∃ f : C(X,P.X), ∀ x, ∃ y k, g x = mk P A r (f x) y k

def compactParameters : Prop :=
  ∀ {B : BU} {P : Base B} {A : Utower} {r : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] (g : C(X,level P A r))
    (s : Set (A.level r)) (hs : IsClosed s) (ho : A.pt r ∉ s),
    ∃ K : Set P.X, IsCompact K ∧
      (∀ x a y h, g x = mk P A r a y h → y ∈ s → a ∈ K) ∧
      ∃ n, ∀ m, n ≤ m → ∃ l : C(K,Plane ℂ m ⊤), ∀ x, B.tower.inc m (l x) = P.f x.val

end IndexGeometry.TOP05.ThomRealizationSpec
