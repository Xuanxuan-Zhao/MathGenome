import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixDualIncidence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.PairedSignSpec
open Geometry JointTopology CategoryTheory Set
open JointTopology.HandleData JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.LocalDegree JointTopology.ChartSignSpec
open scoped Manifold ContDiff Topology

variable {k l d n : ℕ} {M : Space}
abbrev round (k : ℕ) : Surface k ≃ₜ Surgery.S k :=
  P202.SpheresDisks.diskBoundaryHomeomorph (k+1)
abbrev deriv (a : Surface k → M) (x : Surface k) :=
  mfderiv 𝓘(ℝ, E k) M.model (a ∘ (round k).symm) (round k x)

/-- Only the germ of the normal coordinate along the zero section is needed. -/
structure Normal (a : Surface k → M) (l : ℕ) where
  emb : Topology.IsEmbedding a
  smooth : ContMDiff 𝓘(ℝ, E k) M.model ∞ (a ∘ (round k).symm)
  inj : ∀ x, Function.Injective (deriv a x)
  proj : M → E l
  zero : ∀ x, proj (a x) = 0
  regular : ∀ x, ContMDiffAt M.model 𝓘(ℝ, E l) ∞ proj (a x)
  onto : ∀ x, Function.Surjective (mfderiv M.model 𝓘(ℝ, E l) proj (a x))
  ker : ∀ x, LinearMap.ker (mfderiv M.model 𝓘(ℝ, E l) proj (a x)).toLinearMap =
    LinearMap.range (deriv a x).toLinearMap

/-- The caller supplies total readouts f,g satisfying Cross.normal on the
whole cut block. Only their restrictions near common points enter here. -/
structure TransversePair (A : Fin n → Surface 2 → M) (B : Fin n → Surface (d-2) → M)
    (f : Fin n → Fin n → Surface 2 → E 2)
    (g : Fin n → Fin n → Surface (d-2) → E (d-2)) where
  left : ∀ i, Normal (A i) (d-2)
  right : ∀ j, Normal (B j) 2
  span : ∀ i j x y, A i x = B j y →
    LinearMap.range (deriv (A i) x).toLinearMap ⊔
      LinearMap.range (deriv (B j) y).toLinearMap = ⊤
  front : ∀ i j x y, A i x = B j y → f i j =ᶠ[𝓝 x] (right j).proj ∘ A i
  back : ∀ j i y x, B j y = A i x → g j i =ᶠ[𝓝 y] (left i).proj ∘ B j

abbrev DiskGen (k : ℕ) := H (diskPair (k+1)) (↑(k+1 : ℕ))
abbrev LocalGen (k : ℕ) := H (punctured k) k

structure OrientedCharts (a : Surface k → M) (b : Surface l → M)
    (f : Surface k → E k) (w : DiskGen k) (o : LocalGen k) where
  α : ∀ x, a x ∈ range b → Chart k x
  trans : ∀ x h, BeltCount.transverse (α x h) f
  ε : ∀ x, a x ∈ range b → ℤˣ
  oriented : ∀ (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (x : Surface k) (h : a x ∈ range b) (s t : ℤˣ) (R : E k ≃L[ℝ] E k),
    let v := absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) w)
    Signed ℤ (BeltCount.standard k) t o →
    Signed ℤ (α x h) s (restrictPoint ℤ (mem_univ x) k v) →
    Germ (f ∘ (α x h).e) R →
    s = 1 ∧ t.val * LinearSignSpec.sign R = (ε x h).val

def statement : Prop :=
  ∀ {d n : ℕ} {M : Space}, 5 ≤ d → M.dim = d → ClosedSpace M →
  ∀ (O : GEO12.Orientation M) (A : Fin n → Surface 2 → M) (B : Fin n → Surface (d-2) → M)
    (f : Fin n → Fin n → Surface 2 → E 2)
    (g : Fin n → Fin n → Surface (d-2) → E (d-2)),
    TransversePair (d := d) A B f g →
    ∀ (slots : Fin 2 ⊕ Fin (d-2) ≃ Fin M.dim) (perm : Equiv.Perm (Fin M.dim)),
    (∀ a, (slots (.inl a)).val = a.val ∧ (perm (slots (.inl a))).val = d-2+a.val) →
    (∀ b, (slots (.inr b)).val = 2+b.val ∧ (perm (slots (.inr b))).val = b.val) →
    ∀ (w : Fin n → DiskGen 2) (o : Fin n → LocalGen 2),
    (∀ i, IsGenerator ℤ (w i)) → (∀ j, IsGenerator ℤ (o j)) →
    ∃ (v : Fin n → DiskGen (d-2)) (p : Fin n → LocalGen (d-2)),
    (∀ j, IsGenerator ℤ (v j)) ∧ (∀ i, IsGenerator ℤ (p i)) ∧
    ∃ (F : ∀ i j, OrientedCharts (A i) (B j) (f i j) (w i) (o j))
      (G : ∀ j i, OrientedCharts (B j) (A i) (g j i) (v j) (p i))
      (coreSign : ℤˣ), ∀ i j x y (h : A i x = B j y),
      let hx : A i x ∈ range (B j) := ⟨y,h.symm⟩
      let hy : B j y ∈ range (A i) := ⟨x,h⟩
      ∃ r : GEO12.Frame M (A i x),
        (∀ a, r (slots (.inl a)) = mfderiv 𝓘(ℝ, E 2) M.model
          (A i ∘ ((F i j).α x hx).e) 0 (EuclideanSpace.single a 1)) ∧
        (∀ b, r (slots (.inr b)) = mfderiv 𝓘(ℝ, E (d-2)) M.model
          (B j ∘ ((G j i).α y hy).e) 0 (EuclideanSpace.single b 1)) ∧
        (((F i j).ε x hx).val : ℝ) = O.sign _ r ∧
        (((G j i).ε y hy).val : ℝ) = (coreSign.val : ℝ) * -O.sign _ (r.reindex perm)
end IndexGeometry.TOP08.PairedSignSpec
