import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Koszul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A1

noncomputable section
namespace IndexGeometry.TOP05.KoszulClassSpec
open KoszulSpec RelativeKSpec Thom
open scoped TensorProduct
universe u

def exactType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (E : PlaneBundle ℂ X) (x : X)
    (v : E.Fiber x), v ≠ 0 → ∀ a : Forms (E.Fiber x),
      contract v a = 0 ↔ ∃ b, contract v b = a

open BottSpec in
def clutchType : Prop :=
  (∃ e : ∀ i (p : disk i), (Fin 1 → ℂ) ≃ₗ[ℂ] H.dual.Fiber p.val,
    (∀ {T : Type} [TopologicalSpace T] (i) (p : T → disk i), Continuous p →
      ∀ v : T → Fin 1 → ℂ, Continuous v ↔
        Continuous (fun t => H.dual.point (p t).val (e i (p t) (v t)))) ∧
    ∀ w : Circle, ∀ a, e false (boundary false w) a =
      e true (boundary true w) (star (z w) • a)) ∧
  beta = BundleKSpec.ofBundle H.dual - Products.line S2

variable {V : Type} [AddCommGroup V] [Module ℂ V]
def grading (a : Forms V) : Forms V := fun n => ((-1 : ℂ)^n) • a n
def lineOp (z : ℂ) (a : ℂ × ℂ) := (z * a.2, star z * a.1)

/-- Iterated external product in graded symbol coordinates. Each splitting
is unitary. The two summands of the operator are D ⊗ 1 and P ⊗ D_line. -/
def Power : ℕ → ∀ (V : Type) [AddCommGroup V] [Module ℂ V],
    (V → Module.Dual ℂ V) → Prop
  | 0, V, _, _, m =>
    (∀ v : V, v = 0) ∧ ∃ e : ℂ ≃ₗ[ℂ] Forms V,
      ∀ a, grading (e a) = e a ∧ symbol 0 (m 0) (e a) = 0
  | n+1, V, _, _, m =>
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (h : W → Module.Dual ℂ W) (s : (W × ℂ) ≃ₗ[ℂ] V)
      (e : (Forms W ⊗[ℂ] (ℂ × ℂ)) ≃ₗ[ℂ] Forms V),
      Power n W h ∧
      (∀ v w, m (s v) (s w) = h v.1 w.1 + star v.2 * w.2) ∧
      ∀ a b, grading (e (a ⊗ₜ[ℂ] b)) = e (grading a ⊗ₜ[ℂ] (b.1,-b.2)) ∧
        ∀ v z, symbol (s (v,z)) (m (s (v,z))) (e (a ⊗ₜ[ℂ] b)) =
          e (symbol v (h v) a ⊗ₜ[ℂ] b) + e (grading a ⊗ₜ[ℂ] lineOp z b)

def fiberType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (E : PlaneBundle ℂ X) (g : E.Metric)
    (x : X), Power (E.rank x) (E.Fiber x) (flat E g x)

variable {X : Type u} [TopologicalSpace X] {E : PlaneBundle ℂ X} {g : E.Metric}
def glued (A : Model E g) (h : IsClosed (Thom.boundary E g))
    (z : BundleKSpec.reduced ℂ (BundleKSpec.pairSpace _ h)) : Prop :=
  ∃ G r, GluingSpec.Descends h A.rep G r ∧ z.val = StableGrass.diff G r

def classType : Prop :=
  bundleType.{u} ∧
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : PlaneBundle ℂ X) (g : E.Metric) (h : IsClosed (Thom.boundary E g)),
    ∃! z, ∀ A : Model E g, glued A h z

open ProductSpec in
def productType : Prop :=
  ∀ m r, Laws.{u} m r →
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E F : PlaneBundle ℂ X) (g : E.Metric) (h : F.Metric)
    (k : (E.sum F).Metric), orthogonal E g F h k →
    ∀ (A : Model E g) (B : Model F h) (C : Model (E.sum F) k),
    ∃ (_ : CompactSpace (Disk E g)) (_ : T2Space (Disk E g))
      (_ : CompactSpace (Disk F h)) (_ : T2Space (Disk F h))
      (_ : CompactSpace (Disk (E.sum F) k)) (_ : T2Space (Disk (E.sum F) k))
      (_ : CompactSpace (ProductDisk E g F h))
      (a : IsClosed (Thom.boundary E g)) (b : IsClosed (Thom.boundary F h))
      (c : IsClosed (Thom.boundary (E.sum F) k)) (d : IsClosed (faces E g F h))
      (e : ProductDisk E g F h ≃ₜ Disk (E.sum F) k),
      (∀ p, (e p).val = scale (E.sum F)
        (Real.sqrt (max (normSq E g p.val.1.val) (normSq F h p.val.2.val) /
          normSq (E.sum F) k (combined E g F h p))) (combined E g F h p)) ∧
      (∀ p, p ∈ faces E g F h ↔ e p ∈ Thom.boundary (E.sum F) k) ∧
      ∃ he : Set.MapsTo e (faces E g F h) (Thom.boundary (E.sum F) k),
        let P : Pair := ⟨_,_,a⟩
        let Q : Pair := ⟨_,_,b⟩
        let R : Pair := ⟨_,_,d⟩
        r R ⟨_,_,c⟩ ⟨e,e.continuous⟩ he (RelativeKSpec.mk C.rep) =
          r R (prod P Q) ⟨Subtype.val,continuous_subtype_val⟩ (fun _ i => i)
            (m P Q (RelativeKSpec.mk A.rep) (RelativeKSpec.mk B.rep))

open CategoryTheory JointGeometry.CWReplacement.Specs JointGeometry.Spectra.Specs CentralSpec.Periodic PeriodicSpec
open TriangleSpec BundleKSpec
set_option maxHeartbeats 1200000

/-- A finite Grassmannian (all ranks through N), with its tautological bundle. -/
structure Stage where
  Y : Type
  [top : TopologicalSpace Y]
  [ch : CompactSpace Y]
  [haus : T2Space Y]
  N : ℕ
  T : PlaneBundle ℂ Y
  j : StableGrass.Emb T N
  planes : Function.Bijective (fun y => LinearMap.range (j.i y))
  metric : T.Metric
  induced : ∀ y v w, T.inner metric y v w = ∑ i, j.i y v i * star (j.i y w i)
  closed : IsClosed (Thom.boundary T metric)
  finite : FiniteBased (pairSpace _ closed)

attribute [instance] Stage.top Stage.ch Stage.haus

variable {K : Connective} {U : Inversion K} (B : Bridge U)
abbrev KU (U : Inversion K) (X : BasedSpace.{0}) (hx : IsCGWH X) :=
  L.obj (Sequential.suspensionSpectrumOf ⟨X,hx⟩) ⟶ L.obj U.Z
abbrev ImageMap (U : Inversion K) :=
  ∀ X : BasedSpace.{0}, CompactSpace X → T2Space X → ∀ hx : IsCGWH X,
    reduced ℂ X → KU U X hx

/-- Compatibility with the actual localization map on finite spaces. -/
def finiteImage (I : ImageMap U) : Prop :=
  ∀ (X : BasedSpace.{0}) (c : CompactSpace X) (t : T2Space X) (hx : IsCGWH X),
    FiniteBased X →
    ∃ e : reduced ℂ X ≃ Spaces.Classes X (target B), Identifies B X e ∧
    ∀ a (f : BasedMap X ((B.Q.obj U.Z).obj.stage 0)),
      e a = ConnectedLiftSpec.post (adjoint ((B.Q.obj U.Z).obj.structureMap 0)) X ⟦f⟧ →
      I X c t hx a ≫ L.map (B.η.app U.Z) =
        L.map ⟨JointGeometry.StableModels.Specs.suspensionSpectrumExtension f⟩

def naturalImage (I : ImageMap U) : Prop :=
  ∀ (X Y : BasedSpace.{0}) c t hx d s hy (f : BasedMap X Y) p,
    RelativeSequence.Induced f p → ∀ a,
      I X c t hx (p a) =
        L.map (freeMap (X := ⟨X,hx⟩) (Y := ⟨Y,hy⟩) f) ≫ I Y d s hy a

variable {Z : Type} [TopologicalSpace Z] (D : PlaneBundle ℂ Z) (k : D.Metric)
  (h : IsClosed (Thom.boundary D k))

/-- An isometric classifying map, including its action on the disk quotient. -/
def Classifying (S : Stage) (q : BasedMap (pairSpace _ h) (pairSpace _ S.closed)) : Prop :=
  ∃ (f : C(Z,S.Y)) (a : D.MapOver S.T f),
    (∀ x, Function.Bijective (a.linear x)) ∧
    (∀ x v w, S.T.inner S.metric (f x) (a.linear x v) (a.linear x w) = D.inner k x v w) ∧
    ∀ p : Disk D k, ∃ b : Disk S.T S.metric,
      b.val = S.T.point (f (base D k p)) (a.linear _ (D.vector p.val)) ∧
      q (GluingSpec.collapse _ h p) = GluingSpec.collapse _ S.closed b

def fromGrass (I : ImageMap U) : Prop :=
  ∃ c t hx, ∃ z, (∀ A : Model D k, glued A h z) ∧
    (∃ S q, Classifying D k h S q) ∧
    ∀ S q, Classifying D k h S q →
      ∃ d s hy w p, (∀ A : Model S.T S.metric, glued A S.closed w) ∧
        RelativeSequence.Induced q p ∧ p w = z ∧
        I (pairSpace _ h) c t hx z =
          L.map (freeMap (X := ⟨pairSpace _ h,hx⟩) (Y := ⟨pairSpace _ S.closed,hy⟩) q) ≫
            I (pairSpace _ S.closed) d s hy w

/-- The same natural map applies to the equality of relative products on
the common disk pair, including pullbacks from finite universal pairs. -/
def representedType : Prop :=
  ∃ (K : Connective) (U : Inversion K) (cl : CentralSpec.Periodic.Classes) (B : Bridge U) (I : ImageMap U),
    Canonical cl ∧ U.f = K.b ∧ Laurent U cl 1 ∧ finiteImage B I ∧ naturalImage I ∧
    ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      (D : PlaneBundle ℂ Z) (k : D.Metric) (h : IsClosed (Thom.boundary D k)),
      fromGrass D k h I


open BottSpec (S2 beta)
def PullImage (I : ImageMap U) {P Q : BasedSpace.{0}} (f : BasedMap P Q)
    (a : reduced ℂ P) (b : reduced ℂ Q) : Prop :=
  (∃ p, RelativeSequence.Induced f p ∧ p b = a) ∧
  ∃ c d x e s y, I P c d x a =
    L.map (freeMap (X := ⟨P,x⟩) (Y := ⟨Q,y⟩) f) ≫ I Q e s y b

/-- The positive loop used in the localization pairing actually realizes
the indicated stable morphism. -/
def realizesDisplay (I : ImageMap U) : Prop :=
  ∀ (P : BasedSpace.{0}) c d x, FiniteBased P → ∀ (a : reduced ℂ P) g, Displays B a g →
    ∃ l : BasedMap P ((B.Q.obj U.Z).obj.stage 0),
      ConnectedLiftSpec.post (adjoint ((B.Q.obj U.Z).obj.structureMap 0)) P ⟦l⟧ =
        ConnectedLiftSpec.post (onZero (B.η.app U.Z)) P ⟦PeriodicSpec.image U g⟧ ∧
      I P c d x a ≫ L.map (B.η.app U.Z) =
        L.map ⟨JointGeometry.StableModels.Specs.suspensionSpectrumExtension l⟩

def finiteTensorType : Prop :=
  ∃ (K : Connective) (U : Inversion K) (cl : CentralSpec.Periodic.Classes) (B : Bridge U)
    (I : ImageMap U) (t : Products.Binary.{0}),
    Canonical cl ∧ U.f = K.b ∧ Laurent U cl 1 ∧ finiteImage B I ∧ naturalImage I ∧
    (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      (D : PlaneBundle ℂ Z) (k : D.Metric) (h : IsClosed (Thom.boundary D k)),
      fromGrass D k h I) ∧ Products.TensorRing t ∧ Tensor B t ∧ realizesDisplay B I


open Products (space)

def desc (P : ProductSpec.Pair.{0}) (a : RelativeKSpec.Classes P.sub)
    (z : reduced ℂ (space P)) : Prop :=
  ∃ (b : Triple P.sub), ∃ G n, RelativeKSpec.mk b = a ∧
    GluingSpec.Descends P.closed b G n ∧ z.val = StableGrass.diff G n

def axesPair (P Q : BasedSpace.{0}) [CompactSpace P] [T2Space P]
    [CompactSpace Q] [T2Space Q] : ProductSpec.Pair.{0} :=
  ProductSpec.prod ⟨P,{P.point},isClosed_singleton⟩ ⟨Q,{Q.point},isClosed_singleton⟩

/-- On finite models the two positive loops multiply by the localized
pairing relative to both axes. Pull this class back to the original pair. -/
def externalImage (I : ImageMap U) : Prop :=
  ∃ m r, ProductSpec.Laws.{0} m r ∧
  ∃ p : PairingOn U.Z, OnCharts U p ∧
  ∀ (P Q : ProductSpec.Pair.{0}) a b x y, desc P a x → desc Q b y →
  ∀ (X Y : BasedSpace.{0}) [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y],
    FiniteBased X → FiniteBased Y →
    ∀ (f : BasedMap (space P) X) (j : BasedMap (space Q) Y) u v,
    PullImage I f x u → PullImage I j y v →
    ∀ g k, Displays B u g → Displays B v k →
    let R := axesPair X Y
    ∃ (z : reduced ℂ (space (ProductSpec.prod P Q))) (w : reduced ℂ (space R))
      (q : BasedMap (space (ProductSpec.prod P Q)) (space R))
      (l : BasedMap (space R) (zeroModel K.Y)),
      FiniteBased (space R) ∧ desc (ProductSpec.prod P Q) (m P Q a b) z ∧
      (∀ s t, q (GluingSpec.collapse _ (ProductSpec.prod P Q).closed (s,t)) =
        GluingSpec.collapse _ R.closed (f (GluingSpec.collapse _ P.closed s),
          j (GluingSpec.collapse _ Q.closed t))) ∧
      PullImage I q z w ∧ Displays B w l ∧
      ∃ H J : C((X × Y) × unitInterval × unitInterval,U.Z.obj.stage 2),
        (∀ s t i o, H ((s,t),i,o) = p 1 1 (asPath (PeriodicSpec.image U g s) i)
          (asPath (PeriodicSpec.image U k t) o)) ∧
        (∀ d i o, J (d,i,o) = U.Z.obj.structureMap 1
          (suspMk _ i (asPath (PeriodicSpec.image U l (GluingSpec.collapse _ R.closed d)) o))) ∧
        H.HomotopicRel J {d | (d.1.1 = X.point ∨ d.1.2 = Y.point) ∨
          d.2.1 = 0 ∨ d.2.1 = 1 ∨ d.2.2 = 0 ∨ d.2.2 = 1}

abbrev ClassesFor (E : PlaneBundle ℂ Unit) (g : E.Metric) := RelativeKSpec.Classes (Thom.boundary E g)

/-- A single factor in the product. The affine coordinate goes to the
open unit disk by positive radial compression, with infinity at the seam. -/
def lineFactor (I : ImageMap U) (E : PlaneBundle ℂ Unit) (g : E.Metric)
    (b : ClassesFor E g) : Prop :=
  E.rank () = 1 ∧
  ∃ (s : ℂ ≃ₗ[ℂ] E.Fiber ()) (_c : CompactSpace (Disk E g)) (_d : T2Space (Disk E g))
    (h : IsClosed (Thom.boundary E g)) (a : reduced ℂ (pairSpace _ h))
    (q : BasedMap (based S2 OnePoint.infty) (pairSpace _ h))
    (u : reduced ℂ (based S2 OnePoint.infty)),
    (∀ v w, E.inner g () (s v) (s w) = v * star w) ∧
    desc ⟨_,_,h⟩ b a ∧ u.val = beta ∧ PullImage I q u a ∧
    ∀ z : ℂ, ∃ p : Disk E g, p.val = E.point () (s (z / (1 + (‖z‖ : ℂ)))) ∧
      q (z : S2) = GluingSpec.collapse _ h p

def unitFactor (E : PlaneBundle ℂ Unit) (g : E.Metric) (b : ClassesFor E g) : Prop :=
  E.rank () = 0 ∧
  ∃ (_c : CompactSpace (Disk E g)) (_d : T2Space (Disk E g))
    (h : IsClosed (Thom.boundary E g)) (a : reduced ℂ (pairSpace _ h))
    (p : Disk E g), p.val = E.point () 0 ∧ desc ⟨_,_,h⟩ b a ∧
    evaluation ℂ (GluingSpec.collapse _ h p) a.val = Products.line Unit

open ProductSpec in
def radialProduct (m : Product.{0}) (r : ProductSpec.Pull.{0})
    (E F : PlaneBundle ℂ Unit) (g : E.Metric) (h : F.Metric) (k : (E.sum F).Metric)
    (x : ClassesFor E g) (y : ClassesFor F h) (z : ClassesFor (E.sum F) k) : Prop :=
    ∃ (_ : CompactSpace (Disk E g)) (_ : T2Space (Disk E g))
      (_ : CompactSpace (Disk F h)) (_ : T2Space (Disk F h))
      (_ : CompactSpace (Disk (E.sum F) k)) (_ : T2Space (Disk (E.sum F) k))
      (_ : CompactSpace (ProductDisk E g F h))
      (a : IsClosed (Thom.boundary E g)) (b : IsClosed (Thom.boundary F h))
      (c : IsClosed (Thom.boundary (E.sum F) k)) (d : IsClosed (faces E g F h))
      (e : ProductDisk E g F h ≃ₜ Disk (E.sum F) k),
      (∀ p, (e p).val = scale (E.sum F)
        (Real.sqrt (max (normSq E g p.val.1.val) (normSq F h p.val.2.val) /
          normSq (E.sum F) k (combined E g F h p))) (combined E g F h p)) ∧
      (∀ p, p ∈ faces E g F h ↔ e p ∈ Thom.boundary (E.sum F) k) ∧
      ∃ he : Set.MapsTo e (faces E g F h) (Thom.boundary (E.sum F) k),
        let P : ProductSpec.Pair := ⟨_,_,a⟩
        let Q : ProductSpec.Pair := ⟨_,_,b⟩
        let R : ProductSpec.Pair := ⟨_,_,d⟩
        r R ⟨_,_,c⟩ ⟨e,e.continuous⟩ he (z) =
          r R (prod P Q) ⟨Subtype.val,continuous_subtype_val⟩ (fun _ i => i)
            (m P Q x y)

/-- Iteration in the relative groups of point bundles. Each step uses
the product of pairs and the max-to-Euclidean radial identification. -/
inductive BetaPower (I : ImageMap U) (m : ProductSpec.Product.{0}) (r : ProductSpec.Pull.{0}) :
    ℕ → ∀ (E : PlaneBundle ℂ Unit) (g : E.Metric), ClassesFor E g → Prop
  | zero {E g a} : unitFactor E g a → BetaPower I m r 0 E g a
  | step {n E F g h k a b c} : BetaPower I m r n E g a → lineFactor I F h b →
      orthogonal E g F h k → radialProduct m r E F g h k a b c →
      BetaPower I m r (n+1) (E.sum F) k c

/-- The inclusion identifies the entire fiber isometrically, including
its boundary, and induces restriction in both models of K theory. -/
def fiberClass (I : ImageMap U) : Prop :=
  ∀ m r, ProductSpec.Laws.{0} m r →
  ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (D : PlaneBundle ℂ Z) (k : D.Metric) (h : IsClosed (Thom.boundary D k))
    (a : reduced ℂ (pairSpace _ h)), (∀ A : Model D k, glued A h a) →
    ∀ x : Z, ∃ (E : PlaneBundle ℂ Unit) (g : E.Metric)
      (s : E.Fiber () ≃ₗ[ℂ] D.Fiber x)
      (_c : CompactSpace (Disk E g)) (_d : T2Space (Disk E g))
      (l : IsClosed (Thom.boundary E g)) (u : ClassesFor E g)
      (b : reduced ℂ (pairSpace _ l)) (q : BasedMap (pairSpace _ l) (pairSpace _ h)),
      (∀ v w, D.inner k x (s v) (s w) = E.inner g () v w) ∧
      (∀ p : Disk E g, ∃ y : Disk D k, y.val = D.point x (s (E.vector p.val)) ∧
        q (GluingSpec.collapse _ l p) = GluingSpec.collapse _ h y) ∧
      BetaPower I m r (D.rank x) E g u ∧ desc ⟨_,_,l⟩ u b ∧ PullImage I q b a

def comparisonType : Prop :=
  ∃ (K : Connective) (U : Inversion K) (cl : CentralSpec.Periodic.Classes) (B : Bridge U)
    (I : ImageMap U) (t : Products.Binary.{0}),
    Canonical cl ∧ U.f = K.b ∧ Laurent U cl 1 ∧ finiteImage B I ∧ naturalImage I ∧
    (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      (D : PlaneBundle ℂ Z) (k : D.Metric) (h : IsClosed (Thom.boundary D k)),
      fromGrass D k h I) ∧ Products.TensorRing t ∧ Tensor B t ∧ realizesDisplay B I ∧
    externalImage B I ∧ fiberClass I
def externalType : Prop :=
  ∃ (K : Connective) (U : Inversion K) (cl : CentralSpec.Periodic.Classes) (B : Bridge U)
    (I : ImageMap U) (t : Products.Binary.{0}),
    Canonical cl ∧ U.f = K.b ∧ Laurent U cl 1 ∧ finiteImage B I ∧ naturalImage I ∧
    (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      (D : PlaneBundle ℂ Z) (k : D.Metric) (h : IsClosed (Thom.boundary D k)),
      fromGrass D k h I) ∧ Products.TensorRing t ∧ Tensor B t ∧ realizesDisplay B I ∧
    externalImage B I
end IndexGeometry.TOP05.KoszulClassSpec
