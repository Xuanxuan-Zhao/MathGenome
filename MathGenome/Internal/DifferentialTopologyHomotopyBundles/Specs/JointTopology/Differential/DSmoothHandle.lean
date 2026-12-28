import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHandleBlock
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAbsorb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSlabFlow

noncomputable section
namespace JointTopology.SmoothHandle
open SmoothManifolds ModelData MorseData HandleData HandleBlock Set Topology Filter
open scoped ContDiff
universe u
variable {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M}

structure Input (L : LocalModel S f p k q) (ε d : ℝ) : Prop where
  dim : k + q = n
  smooth : IsSmoothReal S f
  pos : 0 < ε
  small : ε < d
  compact : IsCompact (slab f (f p - d) (f p + d))
  regular : ∀ z ∈ slab f (f p - d) (f p + d),
    z ∉ boundary S ∧ (IsCritical S f z → z = p)
  block : Block L ε
  sharp : ShellData L ε
  product : seam L ε
  vector : field L ε

/-- The two sides of the same graph in opposite normal coordinates. -/
structure Profile (r s : ℝ) where
  φ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ φ
  bounds : ∀ w, |w| ≤ φ w ∧ φ w ≤ |w| + (s/2)/4 ∧ |deriv φ w| ≤ 1 ∧
    ((s/2)/4 ≤ |w| → φ w = |w|)
  change : angle r ≃ₜ Corners.rounded (fun w => -φ (-w)) r
  fixed : ∀ z, z.val ∉ square (s/2) → (change z).val = z.val
  inward : ∀ u v du dv : ℝ, 0 < du → 0 < dv →
    ∃ D : ℝ, 0 < D ∧ HasDerivAt
      (fun t : ℝ => u + t*du + (v + t*dv) - φ ((u + t*du) - (v + t*dv))) D 0

structure Domain (S : Manifold n a M) (A : Set M) where
  body : Body.{u} n
  i : body.X → M
  emb : IsEmbedding i
  image : range i = A
  induced : ∀ x, matchesAt (charts body.smooth) (charts S) i x
  face : i '' boundary body.smooth = (A ∩ boundary S) ∪ frontier A

variable (L : LocalModel S f p k q) (ε d : ℝ)
def zone (r : ℝ) : Set M := {x | x ∈ L.e.source ∧ normals ε (L.e x) ∈ square r}
def psi (φ : ℝ → ℝ) (x : M) :=
  let w := normals ε (L.e x)
  w.1 + w.2 - φ (w.1 - w.2)

structure Cut where
  r : ℝ
  s : ℝ
  pos : 0 < s
  small : s < r
  below : r < ε
  thin : r < ε/4
  fits : ∀ w : Space k q, normals ε w ∈ square r → w ∈ L.e.target
  graph : Profile r s
  Y : Set M
  K : Set M
  inside : ∀ x ∈ zone L ε r, (x ∈ Y ↔ psi L ε graph.φ x ≤ 0) ∧
    (x ∈ K ↔ 0 ≤ psi L ε graph.φ x)
  outside : ∀ x ∉ zone L ε s, (x ∈ Y ↔ x ∈ unionSet L ε) ∧ (x ∈ K ↔ x ∈ shell L ε)
  larger : unionSet L ε ⊆ Y
  smaller : K ⊆ shell L ε
  cover : Y ∪ K = sublevel f (f p + ε)
  top : level f (f p + ε) ⊆ K
  compact : IsCompact K
  lower : frontier Y = Y ∩ K
  strict : ∀ x ∈ Y, f x < f p + ε

structure Stages (C : Cut L ε) where
  A : Domain S (sublevel f (f p - ε))
  W : Domain S C.Y
  T : Domain S (sublevel f (f p + ε))

structure Attached {C : Cut L ε} (D : Stages L ε C) where
  foot : Wall k q → D.A.body.X
  wallMap : ∀ z, D.A.i (foot z) = attach L ε (wall z)
  step : Attachment D.A.body D.W.body foot
  original : ∀ x, D.A.i x ∉ zone L ε C.s →
    D.W.i (step.old x) = D.A.i x ∧ step.old x ∉ step.rounding.zone
  added : ∀ z, attach L ε z ∉ zone L ε C.s → D.W.i (step.block z) = attach L ε z

structure CollarData {C : Cut L ε} (D : Stages L ε C) where
  B : Closed.{u} (n-1)
  E : Absorption.Extension B D.W.body D.T.body
  incl : ∀ x, D.T.i (E.old x) = D.W.i x
  base : range (fun z => D.T.i (E.full.j z 0)) = frontier C.Y
  length : ∀ z, E.len z = f p + ε - f (D.T.i (E.full.j z 0))
  speed : ∀ z t, t ∈ Ioc (-E.d) (E.len z) →
    f (D.T.i (E.full.j z t)) = f (D.T.i (E.full.j z 0)) + t
  shellEq : C.K = {x | ∃ z t, t ∈ Icc 0 (E.len z) ∧ x = D.T.i (E.full.j z t)}
  narrow : E.d < d - ε
  supported : C.s < d - ε

def result : Prop :=
  ∀ {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {f : M → ℝ} {p : M}
    (L : LocalModel S f p k q) (ε d : ℝ), Input L ε d →
    ∃ (C : Cut L ε) (D : Stages L ε C) (H : Attached L ε D)
      (J : CollarData L ε d D) (F : D.W.body.X → D.T.body.X),
      IsDiffeomorphism D.W.body.smooth D.T.body.smooth F ∧ EqOn F J.E.old J.E.U ∧
      (∀ z, F (J.E.inner.j z 0) = J.E.full.j z (J.E.len z)) ∧
      ∀ x, f (D.A.i x) ≤ f p - d →
        D.T.i (F (H.step.old x)) = D.A.i x ∧ H.step.old x ∉ H.step.rounding.zone
end JointTopology.SmoothHandle
