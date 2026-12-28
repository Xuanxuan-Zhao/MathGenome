import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BJoin
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BWeight

noncomputable section
namespace JointTopology.Bundles
open Specs.Geo0702.Core.Principal
universe u

def BG.weight {G : Type u} [Group G] (i : ℕ+) : BG G → ℝ :=
  Quotient.lift (fun x : EG G => x.weight i) (by
    rintro x _ ⟨g, rfl⟩
    rfl)

def Expected.joinChart : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    Continuous (fun z : EG G × G => (EG.action G).act z.1 z.2) ∧
    (∀ x : EG G, Function.Injective ((EG.action G).act x)) ∧
    T2Space (EG G) ∧ T2Space (BG G) ∧
    (∀ i : ℕ+, Continuous (BG.weight (G := G) i)) ∧
    NumerableCover (fun i : ℕ+ => {b : BG G | 0 < BG.weight i b}) ∧
    (∀ i : ℕ+, ∃ c : PrincipalChart (EG.proj (G := G)) (EG.action G),
      c.baseSet = {b | 0 < BG.weight i b} ∧
      ∀ x : (EG.proj ⁻¹' c.baseSet), ∃ h : 0 < x.val.weight i,
        (c.trivialization x).2 = x.val.label i h) ∧
    ∃ B : PrincipalBundle G (BG G) (EG G),
      B.proj = EG.proj ∧ B.action = EG.action G ∧ NumerablePrincipal B

end JointTopology.Bundles
