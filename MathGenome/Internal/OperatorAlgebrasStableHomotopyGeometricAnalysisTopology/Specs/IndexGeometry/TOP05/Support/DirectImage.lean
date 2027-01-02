import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IndexNormal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Support

noncomputable section
open scoped OnePoint unitInterval
open IndexGeometry.GEO12 Topology
namespace IndexGeometry.TOP05.DirectImageSpec
open IndexNormalSpec ProductSpec ThomIsoSpec GluingSpec
open BundleKSpec (compactSupport K0)
set_option maxHeartbeats 1200000
abbrev Ambient (n : ℕ) := V n × V n

abbrev Kc (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] :=
  compactSupport 0 X

/-- A reference metric gives coordinates on the algebraic cotangent bundle. -/
def Cot (M : Manifold) (_ : RiemannianMetric M) := Σ x : M, Cotangent M x
def flat {M : Manifold} (g : RiemannianMetric M) (z : TM M) : Cot M g :=
  ⟨z.1,g.g z.1 z.2⟩
instance {M : Manifold} (g : RiemannianMetric M) : TopologicalSpace (Cot M g) :=
  TopologicalSpace.coinduced (flat g) inferInstance

structure Theory where
  t : Products.Binary.{0}
  e : Products.Compare.{0}
  r : Pull.{0}
  m : Product.{0}
  tensor : Products.TensorRing t
  laws : Laws m r
  graded : Products.Graded e r m t
  iso : Iso e r m
  natural : Natural e r m
  independent : Independence e r m
  iteration : Iteration e r m

abbrev Inside (P : Pair.{0}) := {x : P.space // x ∉ P.sub}

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  [LocallyCompactSpace Y] [T2Space Y] [LocallyCompactSpace Z] [T2Space Z]

def Reads (P : Pair.{0}) (j : Y → P.space) (b : Kc Y ≃+ KU P 0) : Prop :=
  ∃ (d : (Products.space P) ≃ₜ OnePoint Y)
    (p : K0 (OnePoint Y) →+ BundleKSpec.Group ℂ (Products.space P)),
    d (Products.space P).point = ∞ ∧
    (∀ y, d (collapse P.sub P.closed (j y)) = ↑y) ∧
    (∀ E, p (BundleKSpec.ofBundle E) = BundleKSpec.ofBundle (E.pullback ⟨d,d.continuous⟩)) ∧ ∀ x, (b x).val = p x.val

def ExtendsByZero (P : Pair.{0}) (k : Inside P → Z) (a : KU P 0 →+ Kc Z) : Prop :=
  ∃ (c : C(OnePoint Z,Products.space P))
    (p : BundleKSpec.Group ℂ (Products.space P) →+ K0 (OnePoint Z)),
    (∀ u, c ↑(k u) = collapse P.sub P.closed u.val) ∧
    (∀ z, z ∉ Set.range (fun u => (↑(k u) : OnePoint Z)) → c z = (Products.space P).point) ∧
    (∀ E, p (BundleKSpec.ofBundle E) = BundleKSpec.ofBundle (E.pullback c)) ∧ ∀ x, (a x).val = p x.val

variable {M : Manifold} {n r : ℕ} (i : M → V n)

def shear (C : TM M → EndV n) (z : TM M) (w : Ambient n) : DoubleNormal i z :=
  let q := (LinearMap.range (D i z.1)).mkQ
  (q w.1, q (w.2 - C z w.1))

/-- Compact pair for the input and a complex bundle extending the
normal bundle over that pair. The tube is parametrized by the open
disk, with a continuous first-order expansion in the fiber direction. -/
structure Tube (C : TM M → EndV n) where
  P : Pair.{0}
  j : TM M → P.space
  opened : IsOpenEmbedding j
  image : Set.range j = P.subᶜ
  E : PlaneBundle ℂ P.space
  g : E.Metric
  A : Data P E g
  k : Inside (relative A) → Ambient n
  tube : IsOpenEmbedding k
  L : ∀ z, E.Fiber (j z) →ₗ[ℝ] Ambient n
  normal : ∀ z, Function.Bijective (fun v => shear i C z (L z v))
  complex : ∀ z v, shear i C z (L z (Complex.I • v)) = rot (shear i C z (L z v))
  expansion : ∃ H : C(I × Inside (relative A),Ambient n),
    ∀ z (v : E.Fiber (j z)) (u : Inside (relative A)), u.val.val = E.point (j z) v →
      H (0,u) = L z v ∧ ∀ (t : I) (w : Inside (relative A)),
        w.val.val = E.point (j z) ((t.val : ℂ) • v) →
        k w = di i z + t.val • H (t,u)

variable {i} {C : TM M → EndV n}

/-- Arbitrarily thin above a specified compact part of the base. -/
def Thin (T : Tube i C) (K : Set (TM M)) (U : Set (Ambient n)) : Prop :=
  ∀ u, T.E.proj u.val.val ∈ T.j '' K → T.k u ∈ U

def Computes (B : Theory) (g h : RiemannianMetric M)
    [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)]
    (T : Tube i C) (f : Kc (Cot M g) →+ Kc (Ambient n)) : Prop :=
  ∃ (d : TM M ≃ₜ Cot M g) (b : Kc (Cot M g) ≃+ KU T.P 0)
      (a : KU (relative T.A) 0 →+ Kc (Ambient n)),
    (∀ z, d z = (⟨z.1,h.g z.1 z.2⟩ : Cot M g)) ∧
    Reads T.P (T.j ∘ d.symm) b ∧ ExtendsByZero (relative T.A) T.k a ∧
    ∀ x, f x = a (thom T.A B.e B.r B.m 0 (b x))

def append (x : V n) (y : V r) : V (n+r) :=
  WithLp.toLp 2 (Fin.append (fun a => x a) (fun a => y a))
def stabilize (r : ℕ) (i : M → V n) (x : M) := append (i x) (0 : V r)

def blocks (x : Ambient n) (y : Ambient r) : Ambient (n+r) :=
  (append x.1 y.1, append x.2 y.2)

def infinityPair (n : ℕ) : Pair.{0} where
  space := OnePoint (Ambient n)
  sub := {∞}
  closed := isClosed_singleton

abbrev trivial (r : ℕ) := PlaneBundle.trivial ℂ Unit r
abbrev pt := Products.absolute Unit

/-- External product with the rank-r Koszul class at a point. The
real and imaginary blocks use precisely the ambient complex order. -/
def BottProduct (B : Theory) (n r : ℕ) (a : Kc (Ambient n) →+ Kc (Ambient (n+r))) : Prop :=
  ∃ (g : (trivial r).Metric) (A : Data pt (trivial r) g)
    (b : Kc (Ambient n) ≃+ KU (infinityPair n) 0)
    (k : Inside (prod (infinityPair n) (spherePair A)) → Ambient (n+r))
    (c : KU (prod (infinityPair n) (spherePair A)) 0 →+ Kc (Ambient (n+r))),
    Reads (infinityPair n) (fun x : Ambient n => (↑x : OnePoint (Ambient n))) b ∧ IsOpenEmbedding k ∧
    (∀ (x : Ambient n) (y : Ambient r),
      let v : (trivial r).Fiber () := fun l => (y.1 l : ℂ) + Complex.I * (y.2 l : ℂ)
      let w := (trivial r).point () v
      ∃ u, u.val.1 = (↑x : OnePoint (Ambient n)) ∧
        u.val.2.val = KoszulSpec.scale (trivial r)
          (1 + Real.sqrt (Thom.normSq (trivial r) g w))⁻¹ w ∧ k u = blocks x y) ∧
    ExtendsByZero _ k c ∧
    ∀ x, a x = c (act B.e B.r B.m (infinityPair n) (spherePair A)
      (prod (infinityPair n) (spherePair A)) (ContinuousMap.id _) (fun _ h => h)
      (RelativeKSpec.mk A.model.rep) 0 (b x))

def DiskBase (T : Tube i C) : Prop :=
  ∃ d : T.P.space ≃ₜ {z : TM M // ‖(di i z).2‖ ≤ 1},
    (∀ z, (d (T.j z)).val =
      (⟨z.1, (1 + ‖(di i z).2‖)⁻¹ • z.2⟩ : TM M)) ∧
    ∀ x, x ∈ T.P.sub ↔ ‖(di i (d x).val).2‖ = 1

def slice (T : Tube i C) (z : TM M) : Set (Ambient n) :=
  T.k '' {u | T.E.proj u.val.val = T.j z}

def ProductTubes : Prop :=
  ∀ {M : Manifold} {n : ℕ} (i : M → V n), Closed M → Embedded i →
    ∀ (r : ℕ) (K : Set (TM M)), IsCompact K →
    ∀ U : Set (Ambient (n+r)), IsOpen U → di (stabilize r i) '' K ⊆ U →
      ∃ C C', ∃ (T : Tube i C) (T' : Tube (stabilize r i) C') (ε : ℝ),
        Splitting i C ∧ Splitting (stabilize r i) C' ∧ 0 < ε ∧ Thin T' K U ∧
        ∀ z, slice T' z = Set.image2 blocks (slice T z) (Metric.ball (0 : Ambient r) ε)

def Tubes : Prop :=
  ∀ {M : Manifold} {n : ℕ} (i : M → V n), Closed M → Embedded i →
    ∀ C, Splitting i C → ∀ K : Set (TM M), IsCompact K →
      ∀ U : Set (Ambient n), IsOpen U → di i '' K ⊆ U → ∃ T : Tube i C, DiskBase T ∧ Thin T K U

abbrev Family (M : Manifold) (g : RiemannianMetric M)
    [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)] :=
  ∀ {n : ℕ} (i : M → V n), Embedded i → (Kc (Cot M g) →+ Kc (Ambient n))

variable {g : RiemannianMetric M} [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)]

def Formula (F : Family M g) : Prop :=
  ∀ {n : ℕ} (i : M → V n) (hi : Embedded i) C, Splitting i C →
    ∀ (T : Tube i C) (h : RiemannianMetric M) (B : Theory), Computes B g h T (F i hi)

def Isotopy (F : Family M g) : Prop :=
  ∀ {n : ℕ} (f : I → M → V n) (hf : ∀ t, Embedded (f t)),
    Continuous (fun p : I × TM M => di (f p.1) p.2) →
    F (f 0) (hf 0) = F (f 1) (hf 1)

def Stable (F : Family M g) : Prop :=
  ∀ {n : ℕ} (i : M → V n) (hi : Embedded i) (r : ℕ),
    ∃ (hs : Embedded (stabilize r i)) (a : Kc (Ambient n) →+ Kc (Ambient (n+r))),
      (∀ B, BottProduct B n r a) ∧ F (stabilize r i) hs = a.comp (F i hi)

def result : Prop :=
  Nonempty Theory ∧ Tubes ∧ ProductTubes ∧ ∀ (M : Manifold), Closed M →
    Nonempty (RiemannianMetric M) ∧ ∀ g : RiemannianMetric M,
    ∃ (_ : LocallyCompactSpace (Cot M g)) (_ : T2Space (Cot M g)),
      ∃ F : Family M g, Formula F ∧ Isotopy F ∧ Stable F

end IndexGeometry.TOP05.DirectImageSpec
