import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Tangent
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_1

noncomputable section
namespace JointTopology.HandleBlock
open SmoothManifolds ModelData MorseData HandleData Filter Topology Set
open scoped ContDiff
universe u
variable {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M}

abbrev Space (k q : ℕ) := V k × V q

structure LocalModel (S : Manifold n a M) (f : M → ℝ) (p : M) (k q : ℕ) where
  e : OpenPartialHomeomorph M (Space k q)
  center : p ∈ e.source
  zero : e p = 0
  form : ∀ z ∈ e.source, f z = f p - ‖(e z).1‖^2 + ‖(e z).2‖^2
  smooth : ∃ c ∈ S.smoothStructure.val, e.source ⊆ c.source ∧
    ∃ (U : Set (Euclidean n)) (g : Euclidean n → Space k q) (h : Space k q → Euclidean n),
      IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧ ContDiffOn ℝ ∞ h e.target ∧
      (∀ z ∈ e.source, (c z).val ∈ U ∧ g (c z).val = e z) ∧
      ∀ w ∈ e.target, h w = (c (e.symm w)).val

def region (k q : ℕ) (ε : ℝ) : Set (Space k q) :=
  {z | ‖z.2‖^2 ≤ ε/4 ∧ ‖z.1‖^2 ≤ ε + ‖z.2‖^2}

def scale (ε : ℝ) (z : Space k q) : Space k q :=
  let y := Real.sqrt (ε/4) • z.2
  (Real.sqrt (ε + ‖y‖^2) • z.1, y)

def incl (z : Handle k q) : Space k q := (z.1.val,z.2.val)

def polar (ε : ℝ) (z : Space k q × Plane) : Space k q :=
  (Real.sqrt (ε + ε/4 + z.2.2 - z.2.1) • z.1.1, Real.sqrt (ε/4 + z.2.2) • z.1.2)

def normals (ε : ℝ) (w : Space k q) : Plane :=
  (ε - ‖w.1‖^2 + ‖w.2‖^2, ‖w.2‖^2 - ε/4)

def directions (w : Space k q) : Space k q :=
  (‖w.1‖⁻¹ • w.1, ‖w.2‖⁻¹ • w.2)

variable (L : LocalModel S f p k q) (ε : ℝ)
def attach (z : Handle k q) := L.e.symm (scale ε (incl z))
def unionSet := sublevel f (f p - ε) ∪ range (attach L ε)
def shell := closure (sublevel f (f p + ε) \ unionSet L ε)
def free := attach L ε '' freeFace k q

/-- Closed cover formulation of the final topology on the pushout. -/
structure Block : Prop where
  fits : region k q ε ⊆ L.e.target
  compact : IsCompact (range (attach L ε))
  image : range (attach L ε) = L.e.symm '' region k q ε
  embedding : IsEmbedding (attach L ε)
  product : ContDiff ℝ ∞ (scale (k := k) (q := q) ε) ∧
    ∃ h : Space k q → Space k q, ContDiff ℝ ∞ h ∧ Function.LeftInverse h (scale ε) ∧
      Function.RightInverse h (scale ε)
  bounds : ∀ z, f p - ε ≤ f (attach L ε z) ∧ f (attach L ε z) ≤ f p + ε/4
  wallEq : ∀ z, f (attach L ε z) = f p - ε ↔ z ∈ range wall
  closedCover : ∀ A ⊆ unionSet L ε, IsClosed A ↔
    IsClosed (A ∩ sublevel f (f p - ε)) ∧ IsClosed (attach L ε ⁻¹' A)
  beltEq : ∀ z, z ∈ belt k q ↔ (L.e (attach L ε z)).1 = 0 ∧
    ‖(L.e (attach L ε z)).2‖^2 = ε/4
  minCase : k = 0 → Disjoint (range (attach L ε)) (sublevel f (f p - ε)) ∧ IsEmpty (Rim k q)
  maxCase : q = 0 → free L ε = ∅ ∧ IsEmpty (Rim k q) ∧
    IsClopen {z : level f (f p - ε) | z.val ∈ range (attach L ε)}

structure ShellData : Prop where
  compact : IsCompact (shell L ε)
  regular : ∀ z ∈ shell L ε, z ∈ slab f (f p - ε) (f p + ε) ∧
    z ∉ boundary S ∧ ¬ IsCritical S f z
  lower : shell L ε ∩ unionSet L ε ⊆ level f (f p - ε) ∪ free L ε
  outgoing : free L ε ⊆ shell L ε
  localShape : ∀ z ∈ L.e.source, f z < f p + ε →
    let st := normals ε (L.e z)
    st.1 = f z - (f p - ε) ∧
    (z ∈ shell L ε ↔ 0 ≤ st.1 ∧ 0 ≤ st.2) ∧
    (z ∈ unionSet L ε ↔ st.1 ≤ 0 ∨ st.2 ≤ 0)

/-- Ambient smooth forward and inverse formulas for the full product
of the two unit spheres and an open square. -/
def seam : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < ε ∧
    (∀ (d : Rim k q) t, t ∈ square r →
      let z : Space k q × Plane := ((d.1.val,d.2.val),t)
      let w := polar ε z
      w ∈ L.e.target ∧ directions w = z.1 ∧ normals ε w = t ∧
        ContDiffAt ℝ ∞ (polar ε) z) ∧
    ∀ w : Space k q, normals ε w ∈ square r →
      ‖(directions w).1‖ = 1 ∧ ‖(directions w).2‖ = 1 ∧
      polar ε (directions w, normals ε w) = w ∧
      ContDiffAt ℝ ∞ (fun x => (directions x, normals ε x)) w

/-- A smooth field represented as a subordinate sum of chart fields.
Each ordinary summand is the constant chart vector v divided by Dg(v),
where g represents f. The distinguished summand is (0,y)/(2|y|²)
in the Morse chart. Only this summand acts near the free face. -/
structure Patch (S : Manifold n a M) (f : M → ℝ) where
  c : ModelChart n a M
  g : Euclidean n → ℝ
  v : Euclidean n
  weight : M → ℝ
  smooth : IsSmoothReal S weight
  unit : ∀ x ∈ tsupport weight, let D := fderiv ℝ g (c x).val; D ((D v)⁻¹ • v) = 1
  valid : ∀ x ∈ tsupport weight, IsChartExtension S f x c g ∧
    fderiv ℝ g (c x).val v ≠ 0

def radial (w : Space k q) : Space k q := (0, (2 * ‖w.2‖^2)⁻¹ • w.2)

def field : Prop :=
  ∃ (U : Set M) (b : M → ℝ) (I : Type u) (P : I → Patch S f),
    IsOpen U ∧ shell L ε ⊆ U ∧ Disjoint U (boundary S) ∧
    IsSmoothReal S b ∧ tsupport b ⊆ {z | z ∈ L.e.source ∧ (L.e z).2 ≠ 0} ∧
    LocallyFinite (fun i : I => tsupport (P i).weight) ∧
    (∀ x ∈ U, b x + ∑ᶠ i : I, (P i).weight x = 1) ∧
    (∀ x ∈ free L ε, ∀ᶠ z in 𝓝 x, b z = 1 ∧ ∀ i : I, z ∉ tsupport (P i).weight) ∧
    ∀ w : Space k q, w.2 ≠ 0 →
      fderiv ℝ (fun z : Space k q => f p - ‖z.1‖^2 + ‖z.2‖^2) w (radial w) = 1 ∧
      0 < fderiv ℝ (fun z : Space k q => ‖z.2‖^2 - ε/4) w (radial w)

open TangentData TangentBundleData

/-- A single section of the intrinsic derivation bundle, with unit height
speed on an open shell neighborhood and positive second normal speed
on a neighborhood of each point of the free face. -/
def normalizedSection : Prop :=
  ∃ (U : Set M) (B : TangentBundleStructure S) (X : ∀ x, TangentSpace S x),
    IsOpen U ∧ shell L ε ⊆ U ∧ Disjoint U (boundary S) ∧
    (letI := B.topology
     IsSmooth S B.manifold (fun x => ⟨x, X x⟩)) ∧
    (∀ x ∈ U, ∃ g : SmoothGerm S x, g.val = Germ.ofFun f ∧ (X x).val g = 1) ∧
    ∀ x ∈ free L ε, ∀ᶠ z in 𝓝 x, z ∈ U ∧ z ∈ L.e.source ∧
      ∃ g : SmoothGerm S z, g.val = Germ.ofFun (fun y => ‖(L.e y).2‖^2 - ε/4) ∧
        0 < (X z).val g

def result : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M) (d : ℝ),
    IsSmoothReal S f → IsNondegenerateCritical S f p → HasIndex S f p k → 0 < d →
    IsCompact (slab f (f p - d) (f p + d)) →
    (∀ z ∈ slab f (f p - d) (f p + d), z ∉ boundary S ∧ (IsCritical S f z → z = p)) →
    ∃ q, k + q = n ∧ ∃ L : LocalModel S f p k q,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < d ∧ Block L ε ∧ ShellData L ε ∧ seam L ε ∧ field L ε ∧ normalizedSection L ε ∧
        (n = 0 → slab f (f p - d) (f p + d) = {p} ∧ range (attach L ε) = {p})
end JointTopology.HandleBlock
