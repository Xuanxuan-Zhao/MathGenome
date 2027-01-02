import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreArcs

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.OpenCore
open CoreSpec NormalSpec NormalMapSpec OpenCoreSpec
set_option maxHeartbeats 1200000
variable {k n m : ℕ} {X : TopCat.{0}} {A : Oriented X}
variable {R : Representative n A} {O : Set R.M}

open OpenCoreArcSpec
def blockMap (h : Handle R O k) : C(Block k,R.M) :=
  ⟨fun p => h.disk (pos p), h.smooth.2.1.continuous.comp
    ((continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).subtype_mk
      (fun p : Block k => (show pos p ∈ region k from ⟨p.1.property,p.2.property⟩)))⟩

abbrev Wall (k : ℕ) := Disk k × Sphere (k+1)

def wall (k : ℕ) : C(Wall k,Block k) :=
  ⟨fun x => (x.1,rim x.2),continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk _)⟩

structure Outside (h : Handle R O k) (U V : Set R.M) where
  r : ℝ
  s : ℝ
  small : 0 < r ∧ r < s ∧ s < 1
  a : C(Time × Wall k,R.M)
  start : ∀ x, a (0,x) = blockMap h (wall k x)
  inj : Function.Injective a
  only : ∀ u x y, a (u,x) = blockMap h y → u = 0
  openedSet : IsOpen U
  cover : U ⊆ Set.range (blockMap h) ∪ Set.range a
  inner : ∀ p : Block k, ‖p.1.val‖ < s → blockMap h p ∈ U
  band : ∀ u : Time, u ≠ 1 → ∀ x : Wall k, ‖x.1.val‖ < s → a (u,x) ∈ U
  annulus : ∀ p : Block k, r ≤ ‖p.1.val‖ → blockMap h p ∈ V
  outer : ∀ u : Time, ∀ x : Wall k, s ≤ ‖x.1.val‖ → a (u,x) ∈ V
  caps : ∀ x : Disk k, cap h x.val ∈ V
  protect : ∀ x : Disk k, cap h x.val ∉ U

structure EndChart (R : Representative n A) (O V U : Set R.M) (k : ℕ) where
  S : Set (Box k)
  compact : IsCompact S
  zero : (0 : Box k) ∈ S
  radial : ∀ p ∈ S, ∀ t : Time, t.val • p ∈ S
  q : C(↥S,R.M)
  injective : Function.Injective q
  face : ∀ x, q x ∈ O ↔ x.val.1 = 0
  inside : V ⊆ U
  cover : U ⊆ Set.range q
  closed : IsClosed V
  opened : IsOpen U

structure Neighborhood (h : Handle R O k) where
  support : Set R.M
  closed : IsClosed support
  safe : Disjoint (bd R.M \ O) support
  block : Set.range (blockMap h) ⊆ support
  innerBox : Set R.M
  outerBox : Set R.M
  chart : EndChart R O innerBox outerBox k
  boxSub : outerBox ⊆ support
  round : ∀ p ∈ box k, h.chart p ∈ innerBox
  active : Set R.M
  outside : Outside h active innerBox
  actSub : active ⊆ support
  off : Disjoint (bd R.M) active
  avoid : ∀ p ∈ box k, h.chart p ∉ active

structure Geometry (u : Fin m → Request R O k) {j : Fin m → ℕ}
    {D : ∀ i, Triv (target R) (u i).c.g (j i)}
    (a : Fin m → Tube R.M (k+1) (k+1))
    (e : ∀ i, Extension (u i).c (D i) (a i)) where
  arcs : ArcData u a e
  h : Fin m → Handle R O k
  tube : Fin m → C(Time × Sphere (k+1),R.M)
  start : ∀ i x, tube i (0,x) = attach (a i) (x,center _)
  finish : ∀ i x, tube i (1,x) = opened (h i) x
  track : ∀ i (t : Time), tube i (t,(u i).pole) = arcs.arc i t.val
  endpoint : ∀ i, arcs.arc i 1 = cap (h i) 0
  retained : ∀ i (x : Sphere (k+1)), 0 ≤ x.val 0 → ∀ v : Disk (k+1),
    (h i).disk (((2 * (1+x.val 0))⁻¹ : ℝ) • polar x,v.val) = attach (a i) (x,v)
  diskSmooth : ∀ i, ContMDiffOn 𝓘(ℝ,Coord k) R.M.model ∞ (h i).disk (region k)
  chartSmooth : ∀ i, ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ (h i).chart (box k)
  N : ∀ i, Neighborhood (h i)
  separate : Pairwise (fun i l => Disjoint (N i).support (N l).support)

def tubesStatement : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} (k : ℕ), 3 ≤ k →
    ∀ (R : Representative (2*k+1) A) (O : Set R.M) (Z : Set X),
    O ⊆ bd R.M → IsClosed (bd R.M \ O) → Set.MapsTo R.f O Z →
    ∀ m (u : Fin m → Request R O k) (j : Fin m → ℕ)
      (D : ∀ i, Triv (target R) (u i).c.g (j i))
      (a : Fin m → Tube R.M (k+1) (k+1))
      (e : ∀ i, Extension (u i).c (D i) (a i)),
      Function.Injective (fun p : Fin m × Face (k+1) (k+1) => attach (a p.1) p.2) →
      ∃ (b : Fin m → Tube R.M (k+1) (k+1))
        (f : ∀ i, Extension (u i).c (D i) (b i)),
        Function.Injective (fun p : Fin m × Face (k+1) (k+1) => attach (b p.1) p.2) ∧
        Nonempty (Geometry u b f)
end IndexGeometry.TOP08.OpenCore
