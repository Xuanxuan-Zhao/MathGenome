import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandArcs

noncomputable section
open scoped Manifold ContDiff Topology
open Set JointTopology.HandleData
namespace IndexGeometry.TOP08.BandTubeSpec
open Geometry Surgery BandArcSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {M : Space} {q r n : ℕ} {I J K : Type}
abbrev Coord (q r : ℕ) := ℝ × V q × V r

def box (q r : ℕ) (δ : ℝ) : Set (Coord q r) :=
  Ioo (-δ) (1+δ) ×ˢ Metric.ball 0 δ ×ˢ Metric.ball 0 δ

/-- Centered sphere parametrization. -/
structure DiskChart (p : ℕ) (u : S p) where
  e : OpenPartialHomeomorph (V p) (S p)
  zero : 0 ∈ e.source
  base : e 0 = u
  smooth : ContMDiffOn 𝓘(ℝ,V p) 𝓘(ℝ,V p) ∞ e e.source
  inverse : ContMDiffOn 𝓘(ℝ,V p) 𝓘(ℝ,V p) ∞ e.symm e.target

variable {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  (H : BandArcSpec.System c T A F i j x y γ)

/-- Product germs use the actual radial coordinates on both sides of each end.
The boundary gluing reverses orientation for a positive summand. -/
structure Ends (k : Fin n) (ε : ℤˣ) where
  left : DiskChart q (H.u k)
  right : DiskChart q (H.v k)
  src : DiskChart r (H.w k)
  dst : DiskChart r (H.z k)
  change : V (q+1) ≃ₗᵢ[ℝ] V (q+1)
  sign : LinearMap.det change.toLinearEquiv.toLinearMap = -(ε.val : ℝ)
  matchDisk : ∀ᶠ p in 𝓝 (0 : V q), (right.e p).val = change (left.e p).val
  a : ℝ
  b : ℝ
  apos : 0 < a
  bpos : 0 < b

def Matches (k : Fin n) (ε : ℤˣ) (E : Ends H k ε) (f : Coord q r → M) (δ : ℝ) : Prop :=
  (∀ p ∈ Metric.ball (0 : V q) δ, p ∈ E.left.e.source ∧ p ∈ E.right.e.source ∧
    E.left.e p ∈ H.U k ∧ E.right.e p ≠ y (i k) ∧
    (E.right.e p).val = E.change (E.left.e p).val) ∧
  (∀ w ∈ Metric.ball (0 : V r) δ, w ∈ E.src.e.source ∧ w ∈ E.dst.e.source ∧
    ∀ l, E.dst.e w = H.z l → k = l) ∧
  ∀ z ∈ box q r δ,
    (z.1 < δ → Radial (H.L (.inr (.inl (j k)))) (E.left.e z.2.1) (E.src.e z.2.2)
      (E.a*z.1) (f z)) ∧
    (1-δ < z.1 → Radial (H.L (.inl (i k))) (E.right.e z.2.1) (E.dst.e z.2.2)
      ((H.d k).val + E.b*(1-z.1)) (f z))

/-- The only permitted contacts are in the two indicated product collars. -/
def Clear (k : Fin n) (f : Coord q r → M) (δ : ℝ) : Prop :=
  ∀ z ∈ box q r δ,
    (∀ h, f z ∈ range (Sum.elim T (Sum.elim A F) h).a →
      h = .inr (.inl (j k)) ∧ z.1 ≤ 0) ∧
    (∀ l, f z ∈ annulus (H.L (.inl (i l))) (H.z l) (H.d l).val →
      k = l ∧ 1 ≤ z.1 ∧ z.2.2 = 0)

/-- The derivative on the q-block supplies the transverse frame. The r-block
leaves space for a thickened sweep. The open box extends past both rims. -/
structure System (ε : Fin n → ℤˣ) where
  δ : ℝ
  small : δ ∈ Ioo (0 : ℝ) (1/3)
  ends : ∀ k, Ends H k (ε k)
  tube : Fin n → Coord q r → M
  axis : ∀ k (t : unitInterval), tube k (t.val,0,0) = H.arc k t
  smooth : ∀ k, ContMDiffOn 𝓘(ℝ,Coord q r) M.model ∞ (tube k) (box q r δ)
  rank : ∀ k z, z ∈ box q r δ →
    Function.Bijective (mfderiv 𝓘(ℝ,Coord q r) M.model (tube k) z)
  inj : ∀ k, InjOn (tube k) (box q r δ)
  separate : Pairwise fun k l => Disjoint (tube k '' box q r δ) (tube l '' box q r δ)
  matching : ∀ k, Matches H k (ε k) (ends k) (tube k) δ
  clear : ∀ k, Clear H k (tube k) δ

def result : Prop :=
  ∀ (c : BandArcSpec.Interval) {M : Space} {q r : ℕ}, ClosedSpace M →
    Nonempty (GEO12.Orientation M) → 5 ≤ M.dim → 1 ≤ q → 1 ≤ r →
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      (T : I → Datum M q r) (A : J → Datum M q r) (F : K → Datum M q r),
    let family := Sum.elim T (Sum.elim A F)
    Pairwise (fun i j => Disjoint (range (family i).a) (range (family j).a)) →
    ∀ (n : ℕ) (i : Fin n → I) (j : Fin n → J) (x : J → S q) (y : I → S q)
      (γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k))))
      (ε : Fin n → ℤˣ) (H : BandArcSpec.System c T A F i j x y γ),
    Nonempty (System H ε)
end IndexGeometry.TOP08.BandTubeSpec
