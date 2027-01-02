import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Rounding

noncomputable section
open scoped Manifold ContDiff Topology
open Set SmoothManifolds.TransverseHomotopyData SmoothManifolds.TransverseHomotopy
namespace IndexGeometry.TOP08.BandArcSpec
open Geometry Surgery
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev Half := SmoothManifolds.ModelData.ModelSpace 1 .halfSpace
abbrev chartsI : ChartedSpace Half unitInterval where
  atlas := intervalAtlas
  chartAt x := (intervalAtlas_isContDiffAtlas.1 x).choose
  mem_chart_source x := (intervalAtlas_isContDiffAtlas.1 x).choose_spec.2
  chart_mem_atlas x := (intervalAtlas_isContDiffAtlas.1 x).choose_spec.1

local instance : ChartedSpace Half unitInterval := chartsI

/-- Allow the private interval model of Result2_1, fixing its actual atlas and inclusion. -/
structure Interval where
  model : ModelWithCorners ℝ (Fin 1 → ℝ) Half
  inclusion : ∀ x, model x = x.val
  regular : IsManifold model ∞ unitInterval

abbrev segment (c : Interval) : Space where
  dim := 1
  kind := .halfSpace
  carrier := unitInterval
  presentation := intervalManifold
  model := c.model
  inclusion := c.inclusion
  charts := chartsI
  compatible := intervalAtlas_subset _ rfl
  regular := c.regular

def Exterior (c : Interval) : Prop :=
  let P := segment c
  ∀ {M : Space} {q r n : ℕ} {a b : Fin n → M}, ClosedSpace M →
    5 ≤ M.dim → ∀ {I : Type} [Finite I] (T : I → Datum M q r), 1 ≤ r →
    Pairwise (fun i j => Disjoint (range (T i).a) (range (T j).a)) →
    ∀ (γ : ∀ i, Path (a i) (b i)) (C : Fin n → Set unitInterval),
    (∀ i, IsClosed (C i)) → (∀ i, ({0,1} : Set unitInterval) ⊆ C i) →
    (∀ i x, x ∈ C i → ∀ j, γ i x ∉ range (T j).a) →
    (∀ i, ∃ U, IsOpen U ∧ C i ⊆ U ∧ ContMDiffOn P.model M.model ∞ (γ i : P → M) U) →
    (∀ i x, x ∈ C i → Function.Injective (mfderiv P.model M.model (γ i : P → M) x)) →
    InjOn (fun z : Σ _ : Fin n, P => γ z.1 z.2) {z | z.2 ∈ C z.1} →
    ∃ δ : ∀ i, Path (a i) (b i),
      (∀ i, (δ i).Homotopic (γ i) ∧ EqOn (δ i) (γ i) (C i) ∧
        (∀ x j, δ i x ∉ range (T j).a) ∧ GEO12.Embedding P M (δ i)) ∧
      Function.Injective (fun z : Σ _ : Fin n, P => δ z.1 z.2)

variable {M : Space} {q r n : ℕ} {I J K : Type} {D₀ : Datum M q r}

structure Collar (A : Datum M q r) where
  germ : Germs A
  region : Set M
  op : IsOpen region
  inside : range A.a ⊆ region
  depth : ℝ
  pos : 0 < depth
  small : depth < germ.width
  strip : ∀ (u : RingFace q r) (s : Ioo (-germ.width) germ.width),
    0 < s.val → s.val ≤ depth → germ.radial (u,s) ∈ region \ range A.a

def slice (L : Collar D₀) (z : S r) (t : Ioo (-L.germ.width) L.germ.width)
    (v : S q) : M := L.germ.radial ((v,z),t)

def annulus (L : Collar D₀) (z : S r) (d : ℝ) : Set M :=
  {p | ∃ (v : S q) (s : Ioo (-L.germ.width) L.germ.width),
    s.val ∈ Icc 0 d ∧ p = slice L z s v}

def Radial (L : Collar D₀) (u : S q) (z : S r) (d : ℝ) (p : M) : Prop :=
  ∃ s : Ioo (-L.germ.width) L.germ.width, s.val = d ∧ p = slice L z s u

/-- The exterior arc includes both radial extensions. The entire annulus
at a target is protected except for the one attachment point. -/
structure System (c : Interval) (T : I → Datum M q r) (A : J → Datum M q r)
    (F : K → Datum M q r) (i : Fin n → I) (j : Fin n → J) (x : J → S q) (y : I → S q)
    (γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))) where
  L : ∀ a, Collar (Sum.elim T (Sum.elim A F) a)
  separated : Pairwise fun a b => Disjoint (closure (L a).region) (closure (L b).region)
  u : Fin n → S q
  U : Fin n → Set (S q)
  patches : ∀ k, IsOpen (U k) ∧ u k ∈ U k ∧ x (j k) ∉ closure (U k)
  disjoint : Pairwise fun k l => Disjoint (closure (U k)) (closure (U l))
  v : Fin n → S q
  away : ∀ k, v k ≠ y (i k)
  z : Fin n → S r
  distinct : Function.Injective z
  w : Fin n → S r
  d : ∀ k, Ioo (-(L (.inl (i k))).germ.width) (L (.inl (i k))).germ.width
  small : ∀ k, (d k).val ∈ Ioo 0 (L (.inl (i k))).depth
  arc : ∀ k, Path ((A (j k)).a (u k,edge (w k))) (slice (L (.inl (i k))) (z k) (d k) (v k))
  smooth : ∀ k, GEO12.Embedding (segment c) M (arc k)
  joint : Function.Injective (fun p : Σ _ : Fin n, unitInterval => arc p.1 p.2)
  clear : ∀ k t, t ≠ 0 → ∀ a, arc k t ∉ range (Sum.elim T (Sum.elim A F) a).a
  caps : ∀ k t l, arc k t ∈ annulus (L (.inl (i l))) (z l) (d l).val → k = l ∧ t = 1
  start : ∀ k, ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in 𝓝 (0 : unitInterval),
    Radial (L (.inr (.inl (j k)))) (u k) (w k) (a*t.val) (arc k t)
  finish : ∀ k, ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in 𝓝 (1 : unitInterval),
    Radial (L (.inl (i k))) (v k) (z k) ((d k).val + b*(1-t.val)) (arc k t)
  marked : ∀ k, ∃ (α : Path (x (j k)) (u k)) (β : Path (v k) (y (i k)))
      (p : Path (core (A (j k)) (u k)) ((A (j k)).a (u k,edge (w k))))
      (h : Path (slice (L (.inl (i k))) (z k) (d k) (y (i k))) (core (T (i k)) (y (i k)))),
    (∀ t, p t = (A (j k)).a (u k,⟨t.val • (w k).val,by
      rw [norm_smul,Real.norm_of_nonneg t.property.1,mem_sphere_zero_iff_norm.mp (w k).property,mul_one]
      exact t.property.2⟩)) ∧
    (∀ t, (∃ s ∈ Icc (0 : ℝ) (d k).val, Radial (L (.inl (i k))) (y (i k)) (z k) s (h t)) ∨
       ∃ a : unitInterval, ∃ b : D r, b.val = a.val • (z k).val ∧ h t = (T (i k)).a (y (i k),b)) ∧
    (((α.map (show Continuous (core (A (j k))) from
      (A (j k)).embedding.continuous.comp (continuous_id.prodMk continuous_const))).trans p).trans
      (arc k) |>.trans ((β.map (show Continuous (slice (L (.inl (i k))) (z k) (d k)) from
        (L (.inl (i k))).germ.patch.1.continuous.comp
          ((continuous_id.prodMk continuous_const).prodMk continuous_const))).trans h)).Homotopic (γ k)

def result : Prop :=
  ∀ c : Interval, Exterior c →
  ∀ {M : Space} {q r : ℕ}, ClosedSpace M → Nonempty (GEO12.Orientation M) →
    5 ≤ M.dim → 1 ≤ q → 1 ≤ r →
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      (T : I → Datum M q r) (A : J → Datum M q r) (F : K → Datum M q r),
    let family := Sum.elim T (Sum.elim A F)
    Pairwise (fun i j => Disjoint (range (family i).a) (range (family j).a)) →
    ∀ (n : ℕ) (i : Fin n → I) (j : Fin n → J) (x : J → S q) (y : I → S q)
      (γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))),
    Nonempty (System c T A F i j x y γ)
end IndexGeometry.TOP08.BandArcSpec
