import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCore

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.OpenCoreArcSpec
open CoreSpec NormalSpec NormalMapSpec OpenCoreSpec
set_option maxHeartbeats 1200000
variable {k n m : ℕ} {X : TopCat.{0}} {A : Oriented X}
variable {R : Representative n A} {O : Set R.M}

def motion (u : Request R O k) {a : Tube R.M (k+1) (k+1)}
    {j : ℕ} {D : Triv (target R) u.c.g j} (e : Extension u.c D a) :
    Path (u.c.e u.pole) (attach a (u.pole,center _)) where
  toFun t := e.H (t,u.pole,center _)
  continuous_toFun := e.H.continuous.comp (continuous_id.prodMk continuous_const)
  source' := e.start _
  target' := e.finish _

/-- The preferred extended chart uses the nonnegative last coordinate.
The neighborhood can be smaller than the patch used to move the destination. -/
def Terminal {O : Set R.M} (z : R.M) (U : Set R.M) (arc : ℝ → R.M) : Prop :=
  let c := extChartAt R.M.model z
  IsOpen U ∧ z ∈ U ∧ U ⊆ c.source ∧ U ∩ bd R.M ⊆ O ∧
  ∃ (l : Fin R.M.dim) (v ε : ℝ), l.val + 1 = R.M.dim ∧ c z l = 0 ∧
    0 < v ∧ 0 < ε ∧ ∀ t ∈ Set.Icc (1-ε) 1, arc t ∈ U ∧
      c (arc t) = c z + Pi.single l (v * (1-t))

structure ArcData (u : Fin m → Request R O k) {j : Fin m → ℕ}
    {D : ∀ i, Triv (target R) (u i).c.g (j i)}
    (a : Fin m → Tube R.M (k+1) (k+1))
    (e : ∀ i, Extension (u i).c (D i) (a i)) where
  z : Fin m → R.M
  outgoing : ∀ i, z i ∈ O
  patch : Fin m → Set R.M
  small : ∀ i, patch i ⊆ O
  localPath : ∀ i, SimplyConnectedSpace (patch i)
  δ : ∀ i, Path (u i).dest (z i)
  localδ : ∀ i t, δ i t ∈ patch i
  arc : Fin m → ℝ → R.M
  smooth : ∀ i, regular R (arc i) (Set.Icc 0 1)
  intrinsic : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ) R.M.model ∞ (arc i) (Set.Icc 0 1)
  interior : ∀ i t, t ∈ Set.Ioo (0:ℝ) 1 → arc i t ∉ bd R.M
  joint : Function.Injective (fun p : Fin m × Time => arc p.1 p.2.val)
  avoid : ∀ i l t x, t ∈ Set.Ioc (0:ℝ) 1 → arc i t ≠ attach (a l) (x,center _)
  path : ∀ i, Path (attach (a i) ((u i).pole,center _)) (z i)
  track : ∀ i (t : Time), path i t = arc i t.val
  prescribed : ∀ i, (path i).Homotopic
    ((motion (u i) (e i)).symm.trans ((u i).route.trans (δ i)))
  initial : ∀ i, ∃ (w : E (k+1)) (v ε : ℝ), ‖w‖ = 1 ∧ 0 < v ∧ 0 < ε ∧
    ∀ t ∈ Set.Icc 0 ε, arc i t = (a i).ext ((u i).pole.val,(v*t) • w)
  U : Fin m → Set R.M
  terminal : ∀ i, Terminal (R := R) (O := O) (z i) (U i) (arc i)
  separate : Pairwise (fun i l => Disjoint (U i) (U l))

def realization : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} (k : ℕ), 3 ≤ k →
    ∀ (R : Representative (2*k+1) A) (O : Set R.M) (Z : Set X),
    O ⊆ bd R.M → IsClosed (bd R.M \ O) → Set.MapsTo R.f O Z →
    ∀ m (u : Fin m → Request R O k) (j : Fin m → ℕ)
      (D : ∀ i, Triv (target R) (u i).c.g (j i))
      (a : Fin m → Tube R.M (k+1) (k+1))
      (e : ∀ i, Extension (u i).c (D i) (a i)),
      Function.Injective (fun p : Fin m × Face (k+1) (k+1) => attach (a p.1) p.2) →
      Nonempty (ArcData u a e)
end IndexGeometry.TOP08.OpenCoreArcSpec
