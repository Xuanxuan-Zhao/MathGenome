import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Quantize
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open scoped ContDiff
open JointExpansions.AN19 MeasureTheory TopologicalSpace Set
namespace IndexGeometry.GEO12.LiftApproximation
open Psi

/-- The active variable can be the base or the fiber. -/
structure Axes (n p q : ℕ) where
  active : E n →L[ℝ] E p
  passive : E n →L[ℝ] E q
  split : ∀ z, ‖z‖ ^ 2 = ‖active z‖ ^ 2 + ‖passive z‖ ^ 2

variable {n p q : ℕ} (A : Axes n p q) (ε : ℝ)

def cone (z : E n) : ℝ :=
  let a := ‖A.active z‖ ^ 2
  let b := (ε * ‖A.passive z‖) ^ 2
  Real.smoothTransition ((4*b-a)/(a+2*b))

def radial (z : E n) : ℝ :=
  Real.smoothTransition (((ε * ‖z‖)^2 - 1)/3)

def removed (z : E n) := radial ε z * cone A ε z

def errorSymbol (a : Sym n) : Sym n := fun z => a z * (removed A ε z.2 : ℂ)

def PartialBound (K : Set (E n)) (N : ℕ) (B : ℝ) (a : Sym n) :=
  ∀ x ∈ K, ∀ z, ∀ α : MI n, Bookkeeping.degree α ≤ N →
    ‖partials (coords α) (fun y => a (y,z)) x‖ ≤ B * rho (A.active z)

namespace Spec

def cutoffs : Prop := ∀ {n p q} (A : Axes n p q) (ε : ℝ), 0 < ε →
  ContDiffOn ℝ ∞ (cone A ε) {z | z ≠ 0} ∧ ContDiff ℝ ∞ (radial (n := n) ε) ∧
  ContDiff ℝ ∞ (removed A ε) ∧
  ∀ z, cone A ε z ∈ Icc (0:ℝ) 1 ∧ radial ε z ∈ Icc (0:ℝ) 1 ∧
    (∀ t : ℝ, 0 < t → cone A ε (t • z) = cone A ε z) ∧
    (z ≠ 0 → ‖A.active z‖ ≤ ε * ‖A.passive z‖ → cone A ε z = 1) ∧
    (2 * ε * ‖A.passive z‖ ≤ ‖A.active z‖ → cone A ε z = 0) ∧
    (ε * ‖z‖ ≤ 1 → radial ε z = 0) ∧ (2 ≤ ε * ‖z‖ → radial ε z = 1) ∧
    (removed A ε z ≠ 0 → rho (A.active z) ≤ 3 * ε * rho z)

def uniform : Prop := ∀ {n p q} (A : Axes n p q) (ε C : ℝ), 0 < ε → 0 ≤ C →
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E p → V),
    (∀ x, ‖f x‖ ≤ C * ‖x‖) → ∀ z, ‖z‖ = 1 →
      ‖(1 - cone A ε z) • f (A.active z) - f (A.active z)‖ ≤ 2 * C * ε

def localError : Prop := ∀ {n p q} (A : Axes n p q) (s : ℝ) (K : Set (E n)), IsCompact K →
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : Sym n, ContDiff ℝ ∞ a →
    (∀ x z, x ∉ K → a (x,z) = 0) → ∀ B : ℝ, 0 ≤ B → PartialBound A K N B a →
    ∀ ε : ℝ, 0 < ε →
    ∃ L : SobolevSpace n s → SobolevSpace n (s-1),
      (∀ u v w : SobolevSpace n s, ∀ c : ℂ, w.val = u.val + c • v.val →
        (L w).val = (L u).val + c • (L v).val) ∧
      (∀ u, sobolevNorm (L u) ≤ C * B * ε * sobolevNorm u) ∧
      ∀ (φ : TestSpace (⊤ : Opens (E n))) (u : SobolevSpace n s),
        (∀ ψ, u.val ψ = testPairing φ ψ) →
        ∀ ψ : SchwartzTests n, Integrable (fun x => Op (errorSymbol A ε a) φ x * ψ x) (euclideanVolume n) ∧
          (L u).val ψ = testPairing (Op (errorSymbol A ε a) φ) ψ

end Spec
end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation.Spec

/-- Average using the strong topology, allowing translations that are not norm continuous. -/
def averaging : Prop := ∀ {G X Y : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (U : G → X ≃ₗᵢ[ℂ] X) (V : G → Y ≃ₗᵢ[ℂ] Y),
    Continuous (fun p : G × X => U p.1 p.2) → Continuous (fun p : G × Y => V p.1 p.2) →
    (∀ g h x, U (g*h) x = U g (U h x)) → (∀ g h y, V (g*h) y = V g (V h y)) →
    ∀ T : X →L[ℂ] Y, ∃ R : X →L[ℂ] Y,
      (∀ x, R x = ∫ g, V g (T (U g⁻¹ x)) ∂μ) ∧
      (∀ g x, R (U g x) = V g (R x)) ∧
      ∀ S : X →L[ℂ] Y, (∀ g x, S (U g x) = V g (S x)) → ‖R - S‖ ≤ ‖T - S‖

end IndexGeometry.GEO12.LiftApproximation.Spec

namespace IndexGeometry.GEO12.LiftApproximation
open Psi

def retained {n p q} (A : Axes n p q) (ε : ℝ) (a : Sym n) : Sym n :=
  fun z => a z * ((1 - removed A ε z.2 : ℝ) : ℂ)

/-- Decay after cutting a kernel smoothing in the active variables alone. -/
def Spec.rapid : Prop := ∀ {n p q} (A : Axes n p q) (ε : ℝ), 0 < ε →
    ∀ (a : Sym n), ContDiff ℝ ∞ a → ∀ (K : Set (E n)),
    (∀ (N : ℕ) (m : ℝ), m ≤ 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ K, ∀ z, ∀ α : MI n, Bookkeeping.degree α ≤ N →
        ‖partials (coords α) (fun y => a (y,z)) x‖ ≤ B * rho (A.active z) ^ m) →
    ContDiff ℝ ∞ (retained A ε a) ∧
    ∀ (N : ℕ) (m : ℝ), m ≤ 0 → ∃ B : ℝ, 0 ≤ B ∧ BaseBound K N B m (retained A ε a)

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

/-- Leading term in a compact part of a product chart, with value zero on the
passive axis. No differentiability there is required of the original term. -/
def Spec.leading : Prop := ∀ {n p q} (A : Axes n p q)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U K : Set (E n)), IsOpen U → IsCompact K → K ⊆ U →
    ∀ f : E n × E p → V, ContDiffOn ℝ ∞ f (U ×ˢ {w | w ≠ 0}) →
    (∀ x ∈ U, f (x,0) = 0) →
    (∀ x ∈ U, ∀ w : E p, ∀ t : ℝ, 0 < t → f (x,t • w) = t • f (x,w)) →
    ContinuousOn (fun z : E n × E n => f (z.1,A.active z.2)) (K ×ˢ univ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      let b := fun z : E n × E n => (1 - cone A ε z.2) • f (z.1,A.active z.2)
      ContDiffOn ℝ ∞ b (U ×ˢ {z | z ≠ 0}) ∧
      (∀ x ∈ U, ∀ z : E n, ∀ t : ℝ, 0 < t → b (x,t • z) = t • b (x,z)) ∧
      ∀ x ∈ K, ∀ z : E n, ‖z‖ = 1 → ‖b (x,z) - f (x,A.active z)‖ ≤ C * ε

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

def Spec.gain : Prop := ∀ {n p q} (A : Axes n p q) (ε : ℝ), 0 < ε →
    ∀ (a : Sym n), ContDiff ℝ ∞ a → ∀ (K : Set (E n)), IsCompact K →
    (∀ x z, x ∉ K → a (x,z) = 0) →
    (∀ (N : ℕ) (m : ℝ), m ≤ 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ K, ∀ z, ∀ α : MI n, Bookkeeping.degree α ≤ N →
        ‖partials (coords α) (fun y => a (y,z)) x‖ ≤ B * rho (A.active z) ^ m) →
    ∀ s m : ℝ, m ≤ 0 →
    ∃ (C : ℝ) (L : SobolevSpace n s → SobolevSpace n (s-m)), 0 ≤ C ∧
      (∀ u v w : SobolevSpace n s, ∀ c : ℂ, w.val = u.val + c • v.val →
        (L w).val = (L u).val + c • (L v).val) ∧
      (∀ u, sobolevNorm (L u) ≤ C * sobolevNorm u) ∧
      ∀ (φ : TestSpace (⊤ : Opens (E n))) (u : SobolevSpace n s),
        (∀ ψ, u.val ψ = testPairing φ ψ) →
        ∀ ψ : SchwartzTests n, Integrable (fun x => Op (retained A ε a) φ x * ψ x) (euclideanVolume n) ∧
          (L u).val ψ = testPairing (Op (retained A ε a) φ) ψ

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

variable {n p q : ℕ} (A : Axes n p q)

/-- Pullback in the two variables of a scalar symbol in product coordinates. -/
def liftSymbol (a : Sym p) : Sym n := fun z => a (A.active z.1, A.active z.2)

/-- The leading coefficient uses the conic factor only. -/
def liftTerm (ε : ℝ) (a : Sym p) : Sym n :=
  fun z => liftSymbol A a z * ((1 - cone A ε z.2 : ℝ) : ℂ)

def Spec.liftBounds : Prop := ∀ {n p q} (A : Axes n p q) {m : ℝ} {a : Sym p},
  IsSymbol univ m a → ∀ K : Set (E n), IsCompact K → ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ x ∈ K, ∀ z, ∀ α β : MI n, Bookkeeping.degree α + Bookkeeping.degree β ≤ N →
      ‖mixed α β (liftSymbol A a) (x,z)‖ ≤ B * rho (A.active z) ^ (m - Bookkeeping.degree β)

def Spec.liftOrder : Prop := ∀ {n p q} (A : Axes n p q) {m : ℝ} {a : Sym p},
  IsSymbol univ m a → ∀ ε : ℝ, 0 < ε → IsSymbol univ m (retained A ε (liftSymbol A a))

def Spec.liftClassical : Prop := ∀ {n p q} (A : Axes n p q) {m : ℝ} {a : Sym p}
    {χ : E p → ℂ} {b : ℕ → Sym p}, ClassicalExpansion univ m a χ b →
    ∀ ε : ℝ, 0 < ε → ∀ ψ : E n → ℂ, SymbolCutoff ψ →
    ClassicalExpansion univ m (retained A ε (liftSymbol A a)) ψ (fun j => liftTerm A ε (b j))

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

abbrev Tests (n : ℕ) := TestSpace (⊤ : Opens (E n))
abbrev FullKernel (n : ℕ) := Kernel (⊤ : Opens (E n))

def Spec.quantized : Prop := ∀ {n p q} (A : Axes n p q) {m : ℝ} {a b : Sym p},
    PrincipalHomogeneous univ m a b → ∀ ε : ℝ, 0 < ε →
    ∃ K : FullKernel n, IsClassicalPsi m K ∧ HasLeftSymbol m K (retained A ε (liftSymbol A a)) ∧
      PrincipalHomogeneous univ m (retained A ε (liftSymbol A a)) (liftTerm A ε b) ∧
      ∀ u v, kernelAction K u v = testPairing (Op (retained A ε (liftSymbol A a)) u) v

def Spec.smoothLift : Prop := ∀ {n p q} (A : Axes n p q) {a : Sym p},
    JointExpansions.AN19.Smoothing univ a → ∀ ε : ℝ, 0 < ε →
    ∃ K : FullKernel n, IsSmoothingKernel K ∧
      ∀ u v, kernelAction K u v = testPairing (Op (retained A ε (liftSymbol A a)) u) v

/-- Input and output cutoffs may belong to independent patches. -/
def Spec.smoothRectangle : Prop := ∀ {p} {U : Opens (E p)} {K : Kernel U},
    IsSmoothingKernel K → ∀ χ ψ : TestSpace U,
    ∃ a : Sym p, JointExpansions.AN19.Smoothing univ a ∧
      (∀ x ∉ tsupport χ, ∀ ξ, a (x,ξ) = 0) ∧
      ∀ u v : Tests p,
        kernelAction K (P102.U4.coefficientTestProduct ⟨u,u.contDiff.contDiffOn⟩ ψ)
          (P102.U4.coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ χ) =
          testPairing (Op a u) v

/-- The Schur estimate with an arbitrary smooth compactly supported left cutoff. -/
def Spec.localizedError : Prop := ∀ {n p q} (A : Axes n p q) {a : Sym p},
    IsSymbol univ 1 a → ∀ (f : Tests n) (s : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
    ∃ L : SobolevSpace n s → SobolevSpace n (s-1),
      (∀ u v w : SobolevSpace n s, ∀ c : ℂ, w.val = u.val + c • v.val →
        (L w).val = (L u).val + c • (L v).val) ∧
      (∀ u, sobolevNorm (L u) ≤ C * ε * sobolevNorm u) ∧
      ∀ (φ : Tests n) (u : SobolevSpace n s), (∀ ψ, u.val ψ = testPairing φ ψ) →
        let diff := fun x => f x * (Op (liftSymbol A a) φ x - Op (retained A ε (liftSymbol A a)) φ x)
        ∀ ψ : SchwartzTests n, Integrable (fun x => diff x * ψ x) (euclideanVolume n) ∧
          (L u).val ψ = testPairing diff ψ

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

/-- A full orthogonal splitting of the local Euclidean chart. -/
structure ProductChart (n p q : ℕ) extends Axes n p q where
  dim : n = p + q
  coord : E n ≃L[ℝ] E p × E q
  components : ∀ x, coord x = (active x, passive x)
  volume : MeasurePreserving coord
  inner : ∀ x y, dot x y = dot (active x) (active y) + dot (passive x) (passive y)

def Spec.productCharts : Prop := ∀ p q, Nonempty (ProductChart (p+q) p q)

def Spec.slices : Prop := ∀ {n p q} (A : ProductChart n p q) {a : Sym p},
    IsSymbol univ 1 a → ∀ φ : Tests n, ∀ y : E q,
    ∃ u : Tests p, (∀ x, u x = φ (A.coord.symm (x,y))) ∧
      ∀ x, Op (liftSymbol A.toAxes a) φ (A.coord.symm (x,y)) = Op a u x

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

def localTest {n} {U : Opens (E n)} (χ : TestSpace U) (v : Tests n) : TestSpace U :=
  P102.U4.coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ χ

def whole {n} {U : Opens (E n)} (u : TestSpace U) : Tests n :=
  ⟨u,u.contDiff,u.hasCompactSupport,subset_univ _⟩

def Spec.separateEntries : Prop := ∀ {n p q} {A : SmoothAtlas n} {D : FrameBundle A q}
    {T : FrameBundle A p} {K : BundleKernel D T}, BundleSmoothOffDiagonal K →
    ∀ {i j : A.Index} (a : Fin p) (b : Fin q) (χ : TestSpace (patch A i))
    (ψ : TestSpace (patch A j)),
    (∀ x ∈ tsupport χ, ∀ y ∈ tsupport ψ, (A.chart i).symm x ≠ (A.chart j).symm y) →
    ∃ d : Sym n, JointExpansions.AN19.Smoothing univ d ∧
      ∀ u v : Tests n,
        K.val i j a b (productTest (localTest χ v) (localTest ψ u)) = testPairing (Op d u) v

def Spec.diagonalEntry : Prop := ∀ {n} {U : Opens (E n)} {m : ℝ} {K : Kernel U}
    {a b : Sym n}, HasLeftSymbol m K a → PrincipalHomogeneous U m a b →
    ∀ χ ψ : TestSpace U, ∃ d : Sym n, JointExpansions.AN19.Smoothing univ d ∧
      PrincipalHomogeneous univ m (fun z => χ z.1 * a z) (fun z => χ z.1 * b z) ∧
      ∀ u v : Tests n,
        kernelAction K (localTest ψ u) (localTest χ v) =
          testPairing (Op (fun z => χ z.1 * a z) (whole (localTest ψ u))) v + testPairing (Op d u) v

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Psi Sobolev.Scale
variable {M : Manifold} {D T : SmoothBundle M ℂ}

/-- Component of a smooth section in a presentation, evaluated on the chart. -/
def chartComponent (C : Presentation D T) (B : SmoothBundle M ℂ) (i : C.atlas.Index)
    (f : B.sections) (b : Fin B.rank) (t : E M.dim) :=
  let x := C.base.symm ((C.atlas.chart i).symm t)
  B.coord (C.center i) x (f.val x) b

/-- One matrix entry of a localized difference. Source and target patches may
be distinct. The input test is the cut component of the given section. -/
def EntryDifference {p q} (A : Axes M.dim p q) (a : Sym p)
    (C : Presentation D T) (W : BundleCalculus.Cutoffs C.atlas) (k : W.I)
    (j : C.atlas.Index) (η : TestSpace (patch C.atlas j))
    (b : Fin D.rank) (r : Fin T.rank) (ε : ℝ) (P : Action D T) :=
  ∀ f : D.sections,
    (∀ x, C.base x ∉ tsupport (BundleCalculus.liftCut C.atlas (W.idx k) (W.inCut k)) →
      (P f).val x = 0) ∧
    ∃ u : TestSpace (patch C.atlas j),
      (∀ t, u t = η t * chartComponent C D j f b t) ∧
      ∀ l : Fin T.rank, ∀ z ∈ patch C.atlas (W.idx k),
        chartComponent C T (W.idx k) (P f) l z =
          if l = r then W.outCut k z *
            (Op (liftSymbol A a) u z - Op (retained A ε (liftSymbol A a)) u z) else 0

def Spec.entryEstimate : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {p q} (A : Axes M.dim p q) {a : Sym p}, IsSymbol univ 1 a →
    ∀ (C : Presentation D T) (W : BundleCalculus.Cutoffs C.atlas) (k : W.I)
    (j : C.atlas.Index) (η : TestSpace (patch C.atlas j)) (b : Fin D.rank) (r : Fin T.rank)
    {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    {I : Sobolev.Partition D univ} {J : Sobolev.Partition T univ} {s : ℝ}
    (X : Sobolev.Scale.Model d I s) (Y : Sobolev.Scale.Model d J (s-1)),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ P : Action D T,
      EntryDifference A a C W k j η b r ε P →
      ∃ L, ExtendsAction ν X Y P L ∧ ‖L‖ ≤ B * ε

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Psi Sobolev.Scale

/-- A fixed finite list of chart formulas for a family of differences. -/
def FiniteEntries {M : Manifold} {D T : SmoothBundle M ℂ} (P : ℝ → Action D T) :=
  ∃ (n : ℕ) (E' : Fin n → ℝ → Action D T),
    (∀ ε ∈ Ioo (0:ℝ) 1, P ε = ∑ i, E' i ε) ∧
    ∀ i, ∃ (p q : ℕ) (A : Axes M.dim p q) (a : Sym p) (C : Presentation D T)
      (W : BundleCalculus.Cutoffs C.atlas) (k : W.I) (j : C.atlas.Index)
      (η : TestSpace (patch C.atlas j)) (b : Fin D.rank) (r : Fin T.rank),
      IsSymbol univ 1 a ∧ ∀ ε ∈ Ioo (0:ℝ) 1, EntryDifference A a C W k j η b r ε (E' i ε)

def Spec.finiteEstimate : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {P : ℝ → Action D T}, FiniteEntries P →
    ∀ {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s : ℝ}
    (X : Sobolev.Scale.Model d I s) (Y : Sobolev.Scale.Model d O (s-1)),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Ioo (0:ℝ) 1, ∃ L, ExtendsAction ν X Y (P ε) L ∧ ‖L‖ ≤ B * ε

def Spec.compactLimit : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {P : Action D T} {Q : ℝ → Action D T}, FiniteEntries (fun ε => P - Q ε) →
    (∀ ε ∈ Ioo (0:ℝ) 1, Psi.Smoothing (Q ε)) →
    ∀ {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s : ℝ}
    (X : Sobolev.Scale.Model d I s) (Y : Sobolev.Scale.Model d O (s-1)),
    ∃ L, ExtendsAction ν X Y P L ∧ IsCompactOperator L

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Psi

/-- A single localized quantization, with independent input and output frames. -/
def EntryAction {M : Manifold} {D T : SmoothBundle M ℂ} (d : Sym M.dim)
    (C : Presentation D T) (W : BundleCalculus.Cutoffs C.atlas) (k : W.I)
    (j : C.atlas.Index) (η : TestSpace (patch C.atlas j))
    (b : Fin D.rank) (r : Fin T.rank) (P : Action D T) :=
  ∀ f : D.sections,
    (∀ x, C.base x ∉ tsupport (BundleCalculus.liftCut C.atlas (W.idx k) (W.inCut k)) → (P f).val x = 0) ∧
    ∃ u : TestSpace (patch C.atlas j),
      (∀ t, u t = η t * chartComponent C D j f b t) ∧
      ∀ l : Fin T.rank, ∀ z ∈ patch C.atlas (W.idx k),
        chartComponent C T (W.idx k) (P f) l z =
          if l = r then W.outCut k z * Op d u z else 0

def Spec.realizeEntry : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {d : Sym M.dim}, IsSymbol univ 1 d →
    ∀ (C : Presentation D T) (W : BundleCalculus.Cutoffs C.atlas) (k : W.I)
    (j : C.atlas.Index) (η : TestSpace (patch C.atlas j)) (b : Fin D.rank) (r : Fin T.rank),
    ∃ P, EntryAction d C W k j η b r P

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Psi

/-- Data for one localized matrix coefficient of a partial operator. -/
structure Piece {M : Manifold} (D T : SmoothBundle M ℂ) where
  p : ℕ
  q : ℕ
  axes : ProductChart M.dim p q
  a : Sym p
  order : IsSymbol univ 1 a
  C : Presentation D T
  W : BundleCalculus.Cutoffs C.atlas
  k : W.I
  j : C.atlas.Index
  η : TestSpace (patch C.atlas j)
  b : Fin D.rank
  r : Fin T.rank

variable {M : Manifold} {D T : SmoothBundle M ℂ}

def Piece.Realizes (R : Piece D T) (d : Sym M.dim) (P : Action D T) :=
  EntryAction d R.C R.W R.k R.j R.η R.b R.r P

def Piece.uncut (R : Piece D T) := liftSymbol R.axes.toAxes R.a

def Piece.cut (R : Piece D T) (ε : ℝ) := retained R.axes.toAxes ε R.uncut

def Spec.partialActions : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {n : ℕ} (R : Fin n → Piece D T),
    ∃ (P : Fin n → Action D T) (Q : Fin n → ℝ → Action D T),
      (∀ i, (R i).Realizes (R i).uncut (P i)) ∧
      (∀ i, ∀ ε ∈ Ioo (0:ℝ) 1, (R i).Realizes ((R i).cut ε) (Q i ε)) ∧
      FiniteEntries (fun ε => (∑ i, P i) - ∑ i, Q i ε) ∧
      ∀ {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
        {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s : ℝ}
        (X : Sobolev.Scale.Model d I s) (Y : Sobolev.Scale.Model d O (s-1)),
        ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Ioo (0:ℝ) 1,
          ∃ L, ExtendsAction ν X Y ((∑ i, P i) - ∑ i, Q i ε) L ∧ ‖L‖ ≤ B * ε

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Psi
/-- Compactness for an entry smoothing only in the active variable.
This also allows a different input chart. -/
def Spec.partialCompact : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    (R : Piece D T), IsSymbol univ 0 R.a → ∀ {P : Action D T}, R.Realizes R.uncut P →
    ∀ {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
      {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s t : ℝ},
      t < s → ∀ (X : Sobolev.Scale.Model d I s) (Y : Sobolev.Scale.Model d O t),
      ∃ L, ExtendsAction ν X Y P L ∧ IsCompactOperator L
end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation
open Psi
def Spec.retainedRegularizing : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    (R : Piece D T), JointExpansions.AN19.Smoothing univ R.a →
    ∀ ε : ℝ, 0 < ε → ∀ {P : Action D T}, R.Realizes (R.cut ε) P →
    ∀ {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
      {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s t : ℝ}
      (X : Sobolev.Scale.Model d I s) (Y : Sobolev.Scale.Model d O t),
      ∃ L, ExtendsAction ν X Y P L
end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

/-- Values at zero of a representative of a principal homogeneous term are arbitrary. -/
def normalized {p} (b : Sym p) : Sym p := fun z => if z.2 = 0 then 0 else b z

def Spec.principalLimit : Prop := ∀ {n p q} (A : Axes n p q) {a b : Sym p},
    PrincipalHomogeneous univ 1 a b → ∀ K : Set (E n), IsCompact K →
      ContinuousOn (liftSymbol A (normalized b)) (K ×ˢ univ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
        PrincipalHomogeneous univ 1 (retained A ε (liftSymbol A a)) (liftTerm A ε (normalized b)) ∧
        ∀ x ∈ K, ∀ z, ‖liftTerm A ε (normalized b) (x,z) - liftSymbol A (normalized b) (x,z)‖ ≤
          C * ε * ‖z‖

end IndexGeometry.GEO12.LiftApproximation

namespace IndexGeometry.GEO12.LiftApproximation

/-- Sample local principal terms in a common target frame. The evaluation
maps need only be defined on the compact set where the term contributes. -/
structure Evaluation (X V : Type) [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℂ V] where
  n : ℕ
  p : ℕ
  q : ℕ
  A : Axes n p q
  a : Sym p
  b : Sym p
  principal : PrincipalHomogeneous univ 1 a b
  support : Set X
  compact : IsCompact support
  base : X → E n
  freq : X → E n
  frame : X → ℂ →L[ℂ] V
  base_cont : ContinuousOn base support
  freq_cont : ContinuousOn freq support
  frame_cont : ContinuousOn frame support
  vanishes : ∀ x ∈ support, x ∉ interior support → frame x = 0

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]

def Evaluation.read (R : Evaluation X V) (d : Sym R.n) :=
  R.support.indicator (fun x => R.frame x (d (R.base x,R.freq x)))

def Evaluation.limit (R : Evaluation X V) := R.read (liftSymbol R.A (normalized R.b))

def Evaluation.approx (R : Evaluation X V) (ε : ℝ) := R.read (liftTerm R.A ε (normalized R.b))

def Spec.frameLimit : Prop := ∀ {X V : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type} [Fintype ι] (R : ι → Evaluation X V),
    Continuous (fun x => ∑ i, (R i).limit x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ x,
      ‖(∑ i, (R i).approx ε x) - ∑ i, (R i).limit x‖ ≤ C * ε

end IndexGeometry.GEO12.LiftApproximation
