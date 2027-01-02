import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgeryProductModel

noncomputable section
open Set JointTopology.HandleData
namespace IndexGeometry.TOP08.SurgeryTopCollar
open Surgery NormalMapSpec PDSpec

variable {M : Geometry.Space} {p r : ℕ} {A : Datum M p r}
  (G : Germs A) (P : Presentation A G)

structure Collar (H : Rounding.Ends G P) where
  a : ℝ
  small : 0 < a ∧ a < 1/2
  c : P.N × Ico (0 : ℝ) a → Surgery.Trace A
  embedding : Topology.IsOpenEmbedding c
  start : ∀ y, c (y,⟨0,le_rfl,small.1⟩) = outgoingMap A (P.level.symm y)
  separate : Disjoint (range c) (range (incoming A))
  smooth : ∀ z, z.1 ∉ bd P.N →
    matchesAt (pair (charts P.N.presentation) (ambient Subtype.val))
      (charts P.W.presentation) (P.body ∘ c) z
  U : Set M
  isOpen : IsOpen U
  contains : bd M ⊆ U
  avoids : Disjoint U (range A.a)
  i : U → P.N
  incl : Topology.IsOpenEmbedding i
  full : bd P.N ⊆ range i
  boundary : ∀ x, i x ∈ bd P.N ↔ x.val ∈ bd M
  product : ∀ x s, c (i x,s) = cylinder A (x.val,
    ⟨1-s.val,by constructor <;> linarith [s.property.1,s.property.2,small.2]⟩)
  side : c ⁻¹' (cylinder A '' {u | u.1 ∈ bd M}) =
    {z | z.1 ∈ bd P.N}

abbrev CollarType := type_of% @Collar
def CollarValue : CollarType := @Collar

def existence : Prop :=
  ∀ {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
    (R : PairMap Y n z) (A : Datum R.rep.M p r), p+1 ≤ n-1 →
    ∃ (G : Germs A) (P : Presentation A G) (H : Rounding.Ends G P),
      Nonempty (Collar G P H)

end IndexGeometry.TOP08.SurgeryTopCollar
