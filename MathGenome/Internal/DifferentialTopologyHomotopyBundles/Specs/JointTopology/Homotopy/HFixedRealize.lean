import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRealize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_23

noncomputable section
open CategoryTheory P202.Cellular Convexity Opposite JointTopology.Realization
open scoped Simplicial
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial
open HCG
variable {G : Type u} [Group G] (X : GSSet G)

def atBase (A : Orbit G) : Spec.fixedSet X A ⟶ X.V where
  app _ := ↾fun f => f.val (base A.subgroup)
  naturality _ _ _ := by rfl

def realizationSpec : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (X : GSSet G),
  ∃ _a : MulAction G |X.V|,
    (∀ (g : G) (z : |X.V|), g • z = SSet.toTop.map (X.ρ g).asHom z) ∧
    ContinuousConstSMul G |X.V| ∧ CompactlyGeneratedSpace |X.V| ∧
    (∃ (_c : CWStructure |X.V|) (O : CellOrbits G |X.V|)
        (idx : ∀ n, Cell |X.V| n ≃ X.V.nonDegenerate n)
        (d : ∀ n, Disk n ≃ₜ StandardSimplex n),
      (∀ n t, d n t ∈ standardSimplexInterior n ↔ ‖t.val‖ < 1) ∧
      (∀ n c t, characteristic |X.V| n c t = chart X.V n (idx n c).val (d n t)) ∧
      (∀ n i q (g : G), (idx n (O.label n ⟨i,g • q⟩)).val =
        (X.ρ g).asHom.app _ (idx n (O.label n ⟨i,q⟩)).val) ∧
      ∀ n i (g : G), g ∈ O.stabilizer n i ↔
        let x := (idx n (O.label n ⟨i,base (O.stabilizer n i)⟩)).val
        (X.ρ g).asHom.app _ x = x) ∧
    ∃ e : ∀ A : Orbit G, |Spec.fixedSet X A| ≃ₜ Equivariant.Spec.fixed |X.V| A.subgroup,
      (∀ A z, (forgetK (e A z)).val = SSet.toTop.map (atBase X A) z) ∧
      ∀ (A B : Orbit G) (a : A ⟶ B) (g : G), g • base B.subgroup = a.val (base A.subgroup) →
        ∀ z, (forgetK (e A (SSet.toTop.map ((Spec.fixedDiagram X).map a.op) z))).val =
          g • (forgetK (e B z)).val

end JointTopology.Homotopy.Equivariant.Simplicial
