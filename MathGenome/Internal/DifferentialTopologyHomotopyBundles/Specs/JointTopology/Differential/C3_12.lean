import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMorseFilter
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTorus

noncomputable section
namespace JointTopology.PerfectTorus
open SmoothManifolds MorseData HandleData MorseInequalities FiltrationRanks MorseFilter Set
universe u
abbrev T := Circle × Circle
abbrev E := ModelData.Euclidean 2
abbrev Srf := Manifold 2 .euclidean T
def angle (v : E) : T := (Circle.exp (v 0), Circle.exp (v 1))
def height (η : ℝ) (p : T) := p.1.val.re + η * p.2.val.re
def Angular (S : Srf) : Prop :=
  ∀ p, ∃ c ∈ S.smoothStructure.val, p ∈ c.source ∧
    ∀ q ∈ c.source, angle (c q).val = q

def closedT (S : Srf) (hb : boundary S = ∅) : Closed 2 :=
  { X := T, kind := .euclidean, smooth := S, closed := ⟨inferInstance,hb⟩ }

/-- The angle atlas and a handle for each indexed critical point in the
sublevel filtration. All degrees use ordinary singular homology. -/
def result : Prop :=
  ∃ (S : Srf) (hb : boundary S = ∅), Angular S ∧
  ∀ η : ℝ, 0 < η → η < 1 →
    let f := height η
    let m := criticalCount S f
    (∀ z : E, f (angle z) = Real.cos (z 0) + η * Real.cos (z 1)) ∧
    IsMorse S f ∧ Separated S f ∧
    {p | IsCritical S f p} = {(1,1),(1,-1),(-1,1),(-1,-1)} ∧
    m 0 = 1 ∧ m 1 = 2 ∧ m 2 = 1 ∧
    (∀ (K : Type u) [Field K] (j : ℕ), m j = b K (TopCat.of T) j) ∧
    ∃ (l r : ℝ) (L : List (T × ℕ)),
      sublevel f l = ∅ ∧ sublevel f r = univ ∧
      Steps S f (fun _ => 1) r l L ∧
      (L.map Prod.fst).Nodup ∧ (∀ p, p ∈ L.map Prod.fst ↔ IsCritical S f p) ∧
      closedPresentation (closedT S hb) (L.map Prod.snd) ∧
      (∀ j, (L.map Prod.snd).count j = m j) ∧
      eulerSum (fun j => (L.map Prod.snd).count j) 2 = 0

end JointTopology.PerfectTorus
