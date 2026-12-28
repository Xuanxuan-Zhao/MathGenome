import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLoopCochain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_8

noncomputable section
namespace JointTopology.Bundles.Loop
open P202.Cellular P202Specs.Topology unitInterval Incidence
universe u
variable {X : Type u} [TopologicalSpace X] [CWStructure X]

/-- An extension of a normalized attaching sphere. The boundary homotopy
stays in the two-skeleton. Signs use the source orientation in relative homology. -/
structure Presentation (d : Cell X 3) where
  F : C(Disk 3,X)
  G : C(Sphere 3 × I, skeletonLT X 3)
  start : ∀ z, G (z,0) = attachingMap 3 d z
  finish : ∀ z, (G (z,1)).val = F (boundaryInclusion 3 z)
  n : ℕ
  disks : Family (spherePair 2) 2 n
  cell : Fin n → Cell X 2
  sign : Fin n → ℤ
  unit : ∀ i, sign i = 1 ∨ sign i = -1
  oriented : ∃ o, Oriented.{0} disks sign o
  rest : ∀ z ∈ disks.rest, F (boundaryInclusion 3 z) ∈ skeletonLT X 2
  onDisk : ∀ i z, F (boundaryInclusion 3 (disks.param i z)) = characteristic X 2 (cell i) z

def Presentation.route {d : Cell X 3} (P : Presentation d) (i : Fin P.n) :
    Path (P.F (center 3)) (characteristic X 2 (P.cell i) (center 2)) where
  toFun t := P.F ⟨t.val • (P.disks.param i (center 2) : Sphere 3).val, by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,
      mem_sphere_zero_iff_norm.mp (P.disks.param i (center 2) : Sphere 3).property,mul_one]
    exact t.property.2⟩
  continuous_toFun := by fun_prop
  source' := by simp [center]
  target' := by
    rw [← P.onDisk]
    simp [boundaryInclusion]

def presentationsType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (d : Cell X 3), Nonempty (Presentation d)

def cocycleType : Prop :=
  ∀ {X E : Type u} [TopologicalSpace X] [TopologicalSpace E] [CWStructure X]
    {D : X → Type} [∀ x, TopologicalSpace (D x)] {inc : ∀ x, D x → E},
    Simple D → (∀ n (f : C(Disk n,X)), Nonempty (Chart inc f)) →
    ∀ (M : Coefficients inc) (s : Section inc 1)
      (w : ∀ c : Cell X 2, Coeff M.L (characteristic X 2 c (center 2))),
      (∀ c T, w c = value M s c T) →
      ∀ (d : Cell X 3) (P : Presentation d) (b : X)
        (p : Path.Homotopic.Quotient b (P.F (center 3))),
        ∑ i, P.sign i • lifted M.L (p.trans ⟦P.route i⟧) (w (P.cell i)) = 0

end JointTopology.Bundles.Loop
