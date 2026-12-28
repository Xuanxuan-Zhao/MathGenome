import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_20

noncomputable section
universe u
namespace JointTopology.Homotopy.Equivariant.Spec
open P202.Cellular HCG

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

abbrev FixedLabels [CWStructure X] (O : CellOrbits G X) (L : Subgroup G) (n : ℕ) :=
  {p : Σ i, Coset (O.stabilizer n i) // ∀ g : G, g ∈ L → g • p.2 = p.2}

def fixedCellsType : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (X : Type u) [TopologicalSpace X]
    [CompactlyGeneratedSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [CWStructure X] (O : CellOrbits G X) (L : Subgroup G),
    ∃ (_ : CWStructure (fixed X L)) (e : ∀ n, FixedLabels O L n ≃ Cell (fixed X L) n),
      ∀ n p z, (forgetK (characteristic (fixed X L) n (e n p) z)).val =
        characteristic X n (O.label n p.val) z

abbrev OrbitBoundary (X : Type u) [TopologicalSpace X] [MulAction G X]
    (H : Subgroup G) (n : ℕ) :=
  {b : C(Coset H × Sphere n, X) // ∀ (g : G) q z, b (g • q, z) = g • b (q, z)}

variable {H : Subgroup G} {n : ℕ}

abbrev OrbitExtension (b : OrbitBoundary X H n) :=
  {f : C(Coset H × Disk n, X) //
    (∀ (g : G) q z, f (g • q, z) = g • f (q, z)) ∧
    ∀ q z, f (q, boundaryInclusion n z) = b.val (q, z)}

abbrev FixedExtension (b : OrbitBoundary X H n) :=
  {f : C(Disk n, fixed X H) //
    ∀ z, (forgetK (f (boundaryInclusion n z))).val = b.val (base H, z)}

def orbitExtensionType : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (X : Type u) [TopologicalSpace X]
    [CompactlyGeneratedSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (H : Subgroup G) (n : ℕ) (b : OrbitBoundary X H n),
    ∃ e : OrbitExtension b ≃ FixedExtension b,
      ∀ f z, (forgetK ((e f).val z)).val = f.val (base H, z)

end JointTopology.Homotopy.Equivariant.Spec
