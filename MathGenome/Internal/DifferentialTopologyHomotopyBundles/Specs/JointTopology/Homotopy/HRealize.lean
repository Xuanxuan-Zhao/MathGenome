import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

noncomputable section
open CategoryTheory P202.Cellular Set Topology Convexity
open scoped Simplicial
universe u
namespace JointTopology.Realization

variable (X : SSet.{u})

def chart (n : ℕ) (x : X _⦋n⦌) : C(StandardSimplex n, |X|) :=
  TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app X).app _ x)

abbrev Pieces := Σ n : ℕ, Σ _ : X _⦋n⦌, StandardSimplex n

def project (a : Pieces X) : |X| := chart X a.1 a.2.1 a.2.2

inductive Glue : Pieces X → Pieces X → Prop where
  | map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : StandardSimplex m) :
    Glue ⟨m, X.map f.op x, t⟩ ⟨n, x, t.map f⟩

def quotientSpec : Prop := ∀ Y : SSet.{u}, IsQuotientMap (project Y) ∧
  ∀ a b, project Y a = project Y b ↔ Relation.EqvGen (Glue Y) a b

abbrev Interiors := Σ n : ℕ, X.nonDegenerate n × standardSimplexInterior n

def evaluate (a : Interiors X) : |X| := chart X a.1 a.2.1.val a.2.2.val

def interiorSpec : Prop := ∀ Y : SSet.{u}, Function.Bijective (evaluate Y)

def naturalSpec : Prop := ∀ (Y : SSet.{u}) (g : Y ≅ Y) (n : ℕ),
  ∃ e : Equiv.Perm (Y.nonDegenerate n), ∀ x,
    (e x).val = g.hom.app _ x.val ∧ ∀ t,
      SSet.toTop.map g.hom (chart Y n x.val t) = chart Y n (e x).val t

def cwSpec : Prop :=
  ∃ e : ∀ n, Disk n ≃ₜ StandardSimplex n,
    (∀ n (t : Disk n), e n t ∈ standardSimplexInterior n ↔ ‖t.val‖ < 1) ∧
    ∀ Y : SSet.{u}, ∃ C : CWStructure |Y|,
      letI := C
      ∃ idx : ∀ n, Cell |Y| n ≃ Y.nonDegenerate n,
        (∀ n c t, characteristic |Y| n c t = chart Y n (idx n c).val (e n t)) ∧
        ∀ A : Y.Subcomplex, IsClosedEmbedding (SSet.toTop.map A.ι) ∧
          ∃ B : Subcomplex |Y|, B.carrier = range (SSet.toTop.map A.ι) ∧
            ∀ n c, c ∈ B.cells n ↔ (idx n c).val ∈ A.obj _

end JointTopology.Realization
