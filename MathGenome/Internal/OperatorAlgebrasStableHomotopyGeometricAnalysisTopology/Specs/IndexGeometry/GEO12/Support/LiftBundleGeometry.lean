import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftApproximation
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
open scoped Manifold ContDiff Topology
open Set MeasureTheory
namespace IndexGeometry.GEO12.LiftBundleGeometry
open Psi LiftApproximation

structure CompactGroup where
  G : Manifold
  [grp : Group G]
  compact : CompactSpace G
  [topGroup : IsTopologicalGroup G]
  mul : ContMDiff (G.model.prod G.model) G.model ∞ (fun p : G × G => p.1 * p.2)
  inv : Smooth G G Inv.inv
attribute [instance] CompactGroup.grp CompactGroup.compact CompactGroup.topGroup

structure BaseAction (K : CompactGroup) (F : Manifold) where
  act : K.G → F → F
  one : ∀ y, act 1 y = y
  mul : ∀ g h y, act (g*h) y = act g (act h y)
  smooth : ContMDiff (K.G.model.prod F.model) F.model ∞ (Function.uncurry act)

variable {K : CompactGroup} {F X M : Manifold}
structure LinearAction (r : BaseAction K F) (V : SmoothBundle F ℂ) where
  map : ∀ g y, V.fiber y ≃ₗ[ℂ] V.fiber (r.act g y)
  one : ∀ y v, HEq (map 1 y v) v
  mul : ∀ g h y v, HEq (map (g*h) y v) (map g _ (map h y v))
  smooth : ∀ a b u i, ContMDiffOn (K.G.model.prod F.model) 𝓘(ℝ, ℂ) ∞
    (fun p : K.G × F => V.coord b _ (map p.1 p.2 ((V.coord a p.2).symm u)) i)
    {p | p.2 ∈ V.patch a ∧ r.act p.1 p.2 ∈ V.patch b}

def Translates {r : BaseAction K F} {V : SmoothBundle F ℂ} (L : LinearAction r V)
    (g : K.G) (s t : V.sections) := ∀ y, t.val (r.act g y) = L.map g y (s.val y)

def Intertwines {r : BaseAction K F} {V W : SmoothBundle F ℂ} (L : LinearAction r V)
    (R : LinearAction r W) (B : Action V W) :=
  ∀ g s t, Translates L g s t → Translates R g (B s) (B t)

/-- Principal bundle with the given local sections and their right group coordinates. -/
structure Principal (K : CompactGroup) (X : Manifold) where
  Q : Manifold
  π : Q → X
  smooth : Smooth Q X π
  right : Q → K.G → Q
  one : ∀ q, right q 1 = q
  mul : ∀ q g h, right q (g*h) = right (right q g) h
  invariant : ∀ q g, π (right q g) = π q
  regular : ContMDiff (Q.model.prod K.G.model) Q.model ∞ (Function.uncurry right)
  n : ℕ
  U : Fin n → Set X
  opened : ∀ i, IsOpen (U i)
  sec : Fin n → X → Q
  gauge : Fin n → Q → K.G
  secSmooth : ∀ i, ContMDiffOn X.model Q.model ∞ (sec i) (U i)
  gaugeSmooth : ∀ i, ContMDiffOn Q.model K.G.model ∞ (gauge i) (π ⁻¹' U i)
  proj : ∀ i x, x ∈ U i → π (sec i x) = x
  trivial : ∀ i q, π q ∈ U i → right (sec i (π q)) (gauge i q) = q
  unique : ∀ i x, x ∈ U i → ∀ g, gauge i (right (sec i x) g) = g
  φ : Fin n → X → ℝ
  scalar : ∀ i, ScalarOn X univ (φ i)
  supp : ∀ i, tsupport (φ i) ⊆ U i
  squares : ∀ x, ∑ i, (φ i x)^2 = 1

/-- Smooth quotient presentation. The last field is the final smooth structure
tested on maps to F. No local product charts of M are supplied. -/
structure Associated (P : Principal K X) (r : BaseAction K F) (M : Manifold) where
  dim : M.dim = X.dim + F.dim
  pair : P.Q → F → M
  smooth : ContMDiff (P.Q.model.prod F.model) M.model ∞ (Function.uncurry pair)
  orbit : ∀ q g y, pair (P.right q g) y = pair q (r.act g y)
  inj : ∀ q, Function.Injective (pair q)
  base : M → X
  proj : ∀ q y, base (pair q y) = P.π q
  baseSmooth : Smooth M X base
  rep : M → P.Q × F
  onto : ∀ m, pair (rep m).1 (rep m).2 = m
  descend : ∀ (U : Set M), IsOpen U → ∀ f : M → F,
    ContMDiffOn (P.Q.model.prod F.model) F.model ∞ (f ∘ Function.uncurry pair)
      (Function.uncurry pair ⁻¹' U) → ContMDiffOn M.model F.model ∞ f U

variable {P : Principal K X} {r : BaseAction K F} (Z : Associated P r M)
def Associated.enter (i : Fin P.n) (p : X × F) := Z.pair (P.sec i p.1) p.2
def Associated.read (i : Fin P.n) (m : M) :=
  r.act (P.gauge i (Z.rep m).1) (Z.rep m).2
def Associated.leave (i : Fin P.n) (m : M) := (Z.base m, Z.read i m)
def Associated.region (i : Fin P.n) := Z.base ⁻¹' P.U i

def ChartLaw (i : Fin P.n) : Prop :=
  ∃ e : PartialDiffeomorph (X.model.prod F.model) M.model (X × F) M ∞,
    e.source = P.U i ×ˢ univ ∧ e.target = Z.region i ∧
    e.toFun = Z.enter i ∧ e.invFun = Z.leave i

def ChangeLaw (i j : Fin P.n) :=
  ContMDiffOn X.model K.G.model ∞ (P.gauge i ∘ P.sec j) (P.U i ∩ P.U j) ∧
  ∀ x ∈ P.U i ∩ P.U j, ∀ y,
    Z.leave i (Z.enter j (x,y)) = (x, r.act (P.gauge i (P.sec j x)) y)

/-- Tensor product by its two systems of partial contractions. The rectangle
identity is imposed for every pair of bases. The two smoothness conditions
are on the pullback to Q × F, before choosing any local section of Q. -/
structure Coeff (E : SmoothBundle X ℂ) {V : SmoothBundle F ℂ} (L : LinearAction r V) where
  total : SmoothBundle M ℂ
  rows : ∀ (_a : X) q y, total.fiber (Z.pair q y) ≃ₗ[ℂ] (Fin E.rank → V.fiber y)
  cols : ∀ (_b : F) q y, total.fiber (Z.pair q y) ≃ₗ[ℂ] (Fin V.rank → E.fiber (P.π q))
  rectangle : ∀ a b q y u k l,
    V.coord b y (rows a q y u k) l = E.coord a _ (cols b q y u l) k
  covariance : ∀ a q g y (s : ∀ m, total.fiber m) k,
    rows a q (r.act g y) (s _) k = L.map g y (rows a (P.right q g) y (s _) k)
  forward : ∀ a b c u k l, ContMDiffOn (P.Q.model.prod F.model) 𝓘(ℝ, ℂ) ∞
    (fun p : P.Q × F => V.coord b p.2
      (rows a p.1 p.2 ((total.coord c _).symm u) k) l)
    {p | P.π p.1 ∈ E.patch a ∧ p.2 ∈ V.patch b ∧ Z.pair p.1 p.2 ∈ total.patch c}
  backward : ∀ a b c (v : Fin E.rank → Fin V.rank → ℂ) j,
    ContMDiffOn (P.Q.model.prod F.model) 𝓘(ℝ, ℂ) ∞
      (fun p : P.Q × F => total.coord c _ ((rows a p.1 p.2).symm
        (fun k => (V.coord b p.2).symm (v k))) j)
      {p | P.π p.1 ∈ E.patch a ∧ p.2 ∈ V.patch b ∧ Z.pair p.1 p.2 ∈ total.patch c}

structure BundleData where
  K : CompactGroup
  X : Manifold
  F : Manifold
  M : Manifold
  hX : Closed X
  hF : Closed F
  P : Principal K X
  r : BaseAction K F
  Z : Associated P r M
  E : SmoothBundle X ℂ
  E' : SmoothBundle X ℂ
  V : SmoothBundle F ℂ
  V' : SmoothBundle F ℂ
  L : LinearAction r V
  R : LinearAction r V'
  D : Coeff Z E L
  H : Coeff Z E' L
  W : Coeff Z E R
  A : Action E E'
  B : Action V V'
  α : Symbol E E'
  β : Symbol V V'
  pa : PrincipalSymbol 1 A α
  pb : PrincipalSymbol 1 B β
  ea : ∀ x ξ, ξ ≠ 0 → Function.Bijective (α x ξ)
  eb : ∀ y η, η ≠ 0 → Function.Bijective (β y η)
  equiv : Intertwines L R B

variable {E : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V}
variable {Z} (C : Coeff Z E L)

def Coeff.frame (a : X) (b : F) (q : P.Q) (y : F) :
    C.total.fiber (Z.pair q y) ≃ₗ[ℂ] (Fin E.rank → Fin V.rank → ℂ) :=
  (C.rows a q y).trans (LinearEquiv.piCongrRight fun _ => V.coord b y)

def Coeff.col (i : Fin P.n) (x : X) (hx : x ∈ P.U i) (y b : F)
    (u : C.total.fiber (Z.enter i (x,y))) (l : Fin V.rank) : E.fiber x :=
  (P.proj i x hx) ▸ C.cols b (P.sec i x) y u l

def Coeff.Compatible := ∀ i a b c,
  let U := {p : X × F | p.1 ∈ P.U i ∧ p.1 ∈ E.patch a ∧ p.2 ∈ V.patch b ∧
    Z.enter i p ∈ C.total.patch c}
  (∀ u k l, ContMDiffOn (X.model.prod F.model) 𝓘(ℝ, ℂ) ∞
    (fun p => C.frame a b (P.sec i p.1) p.2 ((C.total.coord c _).symm u) k l) U) ∧
  ∀ v j, ContMDiffOn (X.model.prod F.model) 𝓘(ℝ, ℂ) ∞
    (fun p => C.total.coord c _ ((C.frame a b (P.sec i p.1) p.2).symm v) j) U

variable (Z)
def HorizontalCov (i : Fin P.n) (x : X) (y : F)
    (ξ : Cotangent M (Z.enter i (x,y))) : Cotangent X x :=
  ξ.comp (mfderiv X.model M.model (fun t => Z.enter i (t,y)) x).toLinearMap

def VerticalCov (q : P.Q) (y : F) (ξ : Cotangent M (Z.pair q y)) : Cotangent F y :=
  ξ.comp (mfderiv F.model M.model (Z.pair q) y).toLinearMap

variable (d : BundleData)
def VerticalFormula (B : Action d.V d.V') (s : d.D.total.sections)
    (t : d.W.total.sections) (q : d.P.Q) : Prop :=
  ∀ a k, ∃ v : d.V.sections, (∀ y, v.val y = d.D.rows a q y (s.val _) k) ∧
    ∀ y, (B v).val y = d.W.rows a q y (t.val _) k

/-- Each localized horizontal output is a separate smooth section.
The inner cutoff extends the input by zero before applying A. -/
def HorizontalFormula (A : Action d.E d.E') (s : d.D.total.sections)
    (t : d.H.total.sections) (i : Fin d.P.n) : Prop :=
  (∀ m ∉ d.Z.region i, t.val m = 0) ∧
  ∀ y b l, ∃ v : d.E.sections,
    (∀ x ∉ d.P.U i, v.val x = 0) ∧
    ∀ x (hx : x ∈ d.P.U i),
      v.val x = (d.P.φ i x : ℂ) • d.D.col i x hx y b (s.val _) l ∧
      d.H.col i x hx y b (t.val _) l = (d.P.φ i x : ℂ) • (A v).val x

def SliceLift (H : Action d.D.total d.H.total) (W : Action d.D.total d.W.total) :=
  (∀ s, ∃ u : Fin d.P.n → d.H.total.sections,
    H s = ∑ i, u i ∧ ∀ i, HorizontalFormula d d.A s (u i) i) ∧
  ∀ s q, VerticalFormula d d.B s (W s) q

open Classical in
def zeroAxis {N : Manifold} {D T : SmoothBundle N ℂ} (a : Symbol D T) : Symbol D T :=
  fun x ξ => if ξ = 0 then 0 else a x ξ

def LiftedSymbol (h : Symbol d.D.total d.H.total) (w : Symbol d.D.total d.W.total) :=
  (∃ u : Fin d.P.n → Symbol d.D.total d.H.total, h = ∑ i, u i ∧
    ∀ i, (∀ m ∉ d.Z.region i, ∀ ξ, u i m ξ = 0) ∧
      ∀ x (hx : x ∈ d.P.U i) y b l ξ v,
        d.H.col i x hx y b (u i _ ξ v) l =
          ((d.P.φ i x : ℂ)^2) • zeroAxis d.α x (HorizontalCov d.Z i x y ξ)
            (d.D.col i x hx y b v l)) ∧
  ∀ q y a k ξ v, d.W.rows a q y (w _ ξ v) k =
    zeroAxis d.β y (VerticalCov d.Z q y ξ) (d.D.rows a q y v k)

variable {D T : SmoothBundle M ℂ}
def dualCoord (a x : M) (z : Fin M.dim → ℝ) : Cotangent M x :=
  (chartBasis a x).constr ℝ z

structure CotNorm (M : Manifold) where
  size : ∀ x, Cotangent M x → ℝ
  zero : ∀ x, size x 0 = 0
  pos : ∀ x v, v ≠ 0 → 0 < size x v
  scale : ∀ x (t : ℝ) v, size x (t • v) = |t| * size x v
  triangle : ∀ x v w, size x (v + w) ≤ size x v + size x w
  cont : ∀ a, ContinuousOn (fun p : M × (Fin M.dim → ℝ) => size p.1 (dualCoord a p.1 p.2))
    (chartDomain a ×ˢ univ)

structure BundleNorm (D : SmoothBundle M ℂ) where
  size : ∀ x, D.fiber x → ℝ
  zero : ∀ x, size x 0 = 0
  pos : ∀ x v, v ≠ 0 → 0 < size x v
  scale : ∀ x (t : ℂ) v, size x (t • v) = ‖t‖ * size x v
  triangle : ∀ x v w, size x (v + w) ≤ size x v + size x w
  cont : ∀ a, ContinuousOn (fun p : M × (Fin D.rank → ℂ) => size p.1 ((D.coord a p.1).symm p.2))
    (D.patch a ×ˢ univ)

def ContinuousSymbol (σ : Symbol D T) :=
  ∀ a j, ContinuousOn (fun p : M × (Fin M.dim → ℝ) × (Fin D.rank → ℂ) =>
    T.coord a p.1 (σ p.1 (dualCoord a p.1 p.2.1) ((D.coord a p.1).symm p.2.2)) j)
    (operatorPatch D T a ×ˢ univ)

def CosphereBound (g : CotNorm M) (u : BundleNorm D) (v : BundleNorm T)
    (σ : Symbol D T) (B : ℝ) :=
  ∀ x ξ, g.size x ξ = 1 → ∀ w, v.size x (σ x ξ w) ≤ B * u.size x w

structure Refinement (M : Manifold) {ι : Type} (U : ι → Set M) where
  n : ℕ
  idx : Fin n → ι
  cut : Fin n → M → ℝ
  aux : Fin n → M → ℝ
  smooth : ∀ j, ScalarOn M univ (cut j)
  outer : ∀ j, ScalarOn M univ (aux j)
  nonneg : ∀ j x, 0 ≤ cut j x
  unity : ∀ x, ∑ j, cut j x = 1
  sub : ∀ j, tsupport (cut j) ⊆ U (idx j)
  larger : ∀ j, tsupport (aux j) ⊆ U (idx j)
  near : ∀ j, ∀ᶠ x in 𝓝ˢ (tsupport (cut j)), aux j x = 1

def FrameBound (J : Refinement M (operatorPatch D T)) (g : CotNorm M)
    (σ : Symbol D T) (B : ℝ) :=
  ∀ j x, x ∈ tsupport (J.cut j) → ∀ ξ, g.size x ξ = 1 → ∀ w,
    ‖T.coord (J.idx j) x (σ x ξ w)‖ ≤ B * ‖D.coord (J.idx j) x w‖

def Approximation (P : Action D T) (σ : Symbol D T) (Q : ℝ → Action D T)
    (a : ℝ → Symbol D T) : Prop :=
  ContinuousSymbol σ ∧
  (∀ ε ∈ Ioo (0:ℝ) 1, PrincipalSymbol 1 (Q ε) (a ε)) ∧
  (∀ (g : CotNorm M) (u : BundleNorm D) (v : BundleNorm T), ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε ∈ Ioo (0:ℝ) 1, CosphereBound g u v (a ε - σ) (C * ε)) ∧
  ∀ {δ : PositiveDensity M} (ν : Sobolev.DensityMeasure δ)
    {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s : ℝ}
    (X : Sobolev.Scale.Model δ I s) (Y : Sobolev.Scale.Model δ O (s-1)),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Ioo (0:ℝ) 1,
      ∃ L, ExtendsAction ν X Y (P - Q ε) L ∧ ‖L‖ ≤ B * ε


variable {Z}
def Pure (i : Fin P.n) (x : X) (hx : x ∈ P.U i) (y : F)
    (w : C.total.fiber (Z.enter i (x,y))) (u : E.fiber x) (v : V.fiber y) :=
  ∀ b l, C.col i x hx y b w l = V.coord b y v l • u

def TensorAction {J : CompactGroup} {a : BaseAction J X} {b : BaseAction J F}
    {c : BaseAction J M} (i : Fin P.n) (hi : P.U i = univ)
    (e : LinearAction a E) (f : LinearAction b V) (t : LinearAction c C.total)
    (hp : ∀ g x y, c.act g (Z.enter i (x,y)) = Z.enter i (a.act g x,b.act g y)) :=
  ∀ g x y w u v, Pure C i x (by rw [hi]; trivial) y w u v →
    Pure C i (a.act g x) (by rw [hi]; trivial) (b.act g y)
      ((hp g x y) ▸ t.map g _ w) (e.map g x u) (f.map g y v)

/-- The external group can itself be a product acting via its projections.
The unpatched product is encoded by a global section with unit cutoff. -/
structure ProductAction where
  group : CompactGroup
  i : Fin d.P.n
  globalChart : d.P.U i = univ
  unit : ∀ x, d.P.φ i x = 1
  x : BaseAction group d.X
  y : BaseAction group d.F
  z : BaseAction group d.M
  product : ∀ g a b, z.act g (d.Z.enter i (a,b)) =
    d.Z.enter i (x.act g a,y.act g b)
  e : LinearAction x d.E
  e' : LinearAction x d.E'
  f : LinearAction y d.V
  f' : LinearAction y d.V'
  eqA : Intertwines e e' d.A
  eqB : Intertwines f f' d.B
  src : LinearAction z d.D.total
  hor : LinearAction z d.H.total
  ver : LinearAction z d.W.total
  srcLaw : TensorAction d.D i globalChart e f src product
  horLaw : TensorAction d.H i globalChart e' f hor product
  verLaw : TensorAction d.W i globalChart e f' ver product

variable {z : BaseAction K M} (U : LinearAction z D) (Vt : LinearAction z T)
def pushCov (g : K.G) (x : M) (ξ : Cotangent M x) : Cotangent M (z.act g x) :=
  ξ.comp (mfderiv M.model M.model (z.act g) x).inverse.toLinearMap

def Average (P : Action D T) (σ : Symbol D T) (Q : ℝ → Action D T)
    (a : ℝ → Symbol D T) :=
  Intertwines U Vt P ∧
  ∃ (R : ℝ → Action D T) (b : ℝ → Symbol D T)
    (S : K.G → D.sections ≃ₗ[ℂ] D.sections),
    Approximation P σ R b ∧ (∀ g s, Translates U g s (S g s)) ∧
    (∀ ε ∈ Ioo (0:ℝ) 1, Intertwines U Vt (R ε)) ∧
    (letI := borel K.G
     ∀ (μ : Measure K.G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ],
       ∀ ε ∈ Ioo (0:ℝ) 1, ∀ x,
       (∀ s, T.coord x x ((R ε s).val x) =
         ∫ g, T.coord x x ((Vt.map g⁻¹ x).symm ((Q ε (S g⁻¹ s)).val _)) ∂μ) ∧
       ∀ ξ : Cotangent M x, ξ ≠ 0 → ∀ w, T.coord x x (b ε x ξ w) =
         ∫ g, T.coord x x ((Vt.map g⁻¹ x).symm
           (a ε _ (pushCov (z := z) g⁻¹ x ξ) (U.map g⁻¹ x w))) ∂μ) ∧
    ∀ {δ : PositiveDensity M} (ν : Sobolev.DensityMeasure δ)
      {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s : ℝ}
      (A : Sobolev.Scale.Model δ I s) (B : Sobolev.Scale.Model δ O (s-1)),
      ∃ (l : A.V ≃L[ℂ] A.V) (m : B.V ≃L[ℂ] B.V)
        (Y : K.G → T.sections ≃ₗ[ℂ] T.sections)
        (u : K.G → A.V ≃ₗᵢ[ℂ] A.V) (v : K.G → B.V ≃ₗᵢ[ℂ] B.V),
        (∀ g t, Translates Vt g t (Y g t)) ∧
        (∀ g, ExtendsAction ν A A (S g).toLinearMap
          (l.symm.toContinuousLinearMap.comp ((u g).toContinuousLinearEquiv.toContinuousLinearMap.comp
            l.toContinuousLinearMap))) ∧
        (∀ g, ExtendsAction ν B B (Y g).toLinearMap
          (m.symm.toContinuousLinearMap.comp ((v g).toContinuousLinearEquiv.toContinuousLinearMap.comp
            m.toContinuousLinearMap))) ∧
        Continuous (fun p : K.G × A.V => u p.1 p.2) ∧
        Continuous (fun p : K.G × B.V => v p.1 p.2) ∧
        ∀ ε ∈ Ioo (0:ℝ) 1, ∃ L N, ExtendsAction ν A B (P - Q ε) L ∧
          ExtendsAction ν A B (P - R ε) N ∧
          (letI := borel K.G
           ∀ (μ : Measure K.G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ],
            ∀ x, m (N (l.symm x)) = ∫ g, v g (m (L (l.symm (u g⁻¹ x)))) ∂μ) ∧
          ‖m.toContinuousLinearMap.comp (N.comp l.symm.toContinuousLinearMap)‖ ≤
          ‖m.toContinuousLinearMap.comp (L.comp l.symm.toContinuousLinearMap)‖

def CompactLoss (P : Action D T) :=
  ∀ {δ : PositiveDensity M} (ν : Sobolev.DensityMeasure δ)
    {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s : ℝ}
    (X : Sobolev.Scale.Model δ I s) (Y : Sobolev.Scale.Model δ O (s-1)),
    ∃ L, ExtendsAction ν X Y P L ∧ IsCompactOperator L

def GlobalLiftApproximation : Prop :=
  LiftApproximation.Spec.partialCompact ∧
  ∀ d : BundleData, ∃ H W h w Q R a b,
    SliceLift d H W ∧ LiftedSymbol d h w ∧
    Approximation H h Q a ∧ Approximation W w R b ∧
    (∀ G : ProductAction d, Average G.src G.hor H h Q a ∧ Average G.src G.ver W w R b) ∧
    (∀ A : Action d.E d.E', Smoothing A →
      ∃ T : Action d.D.total d.H.total, CompactLoss T ∧
        ∀ s, ∃ u : Fin d.P.n → d.H.total.sections,
          T s = ∑ i, u i ∧ ∀ i, HorizontalFormula d A s (u i) i) ∧
    (∀ B : Action d.V d.V', Smoothing B → Intertwines d.L d.R B →
      ∃ T : Action d.D.total d.W.total, CompactLoss T ∧ ∀ s q, VerticalFormula d B s (T s) q)

/-- Changes to and from the preferred total space chart, before flattening
the two factor charts by the linear ProductChart. -/
def Preferred (Z : Associated P r M) (i : Fin P.n) (c : M) :=
  ContMDiffOn (X.model.prod F.model) 𝓘(ℝ, Model M) ∞
    (extChartAt M.model c ∘ Z.enter i)
    ((P.U i ×ˢ univ) ∩ Z.enter i ⁻¹' chartDomain c) ∧
  ContMDiffOn 𝓘(ℝ, Model M) (X.model.prod F.model) ∞
    (Z.leave i ∘ (extChartAt M.model c).symm)
    ((extChartAt M.model c).target ∩ (extChartAt M.model c).symm ⁻¹' Z.region i)

structure ProductFrames where
  closed : Closed d.M
  chart : ∀ i, ChartLaw d.Z i
  change : ∀ i j, ChangeLaw d.Z i j
  preferred : ∀ i c, Preferred d.Z i c
  differential : ∀ i p, p ∈ d.P.U i ×ˢ (univ : Set d.F) →
    Function.Bijective (mfderiv (d.X.model.prod d.F.model) d.M.model (d.Z.enter i) p)
  src : d.D.Compatible
  hor : d.H.Compatible
  ver : d.W.Compatible
  horizontal : ProductChart d.M.dim d.X.dim d.F.dim
  vertical : ProductChart d.M.dim d.F.dim d.X.dim
  localize : Refinement d.M d.Z.region

namespace Spec
def geometry : Prop := LiftApproximation.Spec.productCharts →
  ∀ d : BundleData, Nonempty (ProductFrames d)
def independence : Prop := ∀ (d : BundleData) s t q g,
  VerticalFormula d d.B s t q ↔ VerticalFormula d d.B s t (d.P.right q g)
def refinement : Prop := ∀ {M : Manifold}, Closed M → ∀ {ι : Type} (U : ι → Set M),
  (∀ i, IsOpen (U i)) → univ ⊆ ⋃ i, U i → Nonempty (Refinement M U)
def comparison : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    (J : Refinement M (operatorPatch D T)) (g : CotNorm M) (u : BundleNorm D) (v : BundleNorm T),
    ∃ C : ℝ, 0 < C ∧ ∀ σ : Symbol D T, ∀ B : ℝ, 0 ≤ B →
      (FrameBound J g σ B → CosphereBound g u v σ (C * B)) ∧
      (CosphereBound g u v σ B → FrameBound J g σ (C * B))
end Spec
end IndexGeometry.GEO12.LiftBundleGeometry

namespace IndexGeometry.GEO12.LiftBundleGeometry.Spec
open Psi
def BundleDataType := Type 1
def ProductFramesType := BundleData → Type
def ProductActionType := BundleData → Type 1
def SliceLiftType := (d : BundleData) → Action d.D.total d.H.total → Action d.D.total d.W.total → Prop
def LiftedSymbolType := (d : BundleData) → Symbol d.D.total d.H.total → Symbol d.D.total d.W.total → Prop
def CosphereBoundType := {M : Manifold} → {D T : SmoothBundle M ℂ} → CotNorm M →
  BundleNorm D → BundleNorm T → Symbol D T → ℝ → Prop
def ApproximationType := {M : Manifold} → {D T : SmoothBundle M ℂ} → Action D T →
  Symbol D T → (ℝ → Action D T) → (ℝ → Symbol D T) → Prop
def GlobalLiftApproximationType := Prop
def BundleDataValue : BundleDataType := @BundleData
def ProductFramesValue : ProductFramesType := @ProductFrames
def ProductActionValue : ProductActionType := @ProductAction
def SliceLiftValue : SliceLiftType := @SliceLift
def LiftedSymbolValue : LiftedSymbolType := @LiftedSymbol
def CosphereBoundValue : CosphereBoundType := @CosphereBound
def ApproximationValue : ApproximationType := @Approximation
def GlobalLiftApproximationValue : GlobalLiftApproximationType := @GlobalLiftApproximation
end IndexGeometry.GEO12.LiftBundleGeometry.Spec
