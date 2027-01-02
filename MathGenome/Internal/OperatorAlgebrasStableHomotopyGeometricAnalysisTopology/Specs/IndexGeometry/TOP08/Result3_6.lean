import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Subdivision

noncomputable section
namespace IndexGeometry.TOP08.GluingSpec
open Geometry MarkedSpec
open scoped unitInterval Manifold ContDiff

def wellDefined : Prop :=
  ∀ {B : IncomingManifold} (W : HCobordism B) (b : B.M), ∃! t, torsion W b t

def invariance : Prop :=
  ∀ {B : IncomingManifold} (W V : HCobordism B) (f : Diffeo W.val.W V.val.W),
    (∀ x, f (W.val.incoming.incl x) = V.val.incoming.incl x) →
    ∀ b t, torsion W b t ↔ torsion V b t

/-- Product coordinates smooth up to both ends, with the bottom marked. -/
def product : Prop :=
  ∀ {B : IncomingManifold} (W : HCobordism B) (e : W.val.W ≃ₜ B.M × I),
    (∀ x, e (W.val.incoming.incl x) = (x,0)) →
    ContMDiff W.val.W.model (B.M.model.prod 𝓘(ℝ)) ∞ (fun x => ((e x).1,(e x).2.val)) →
    (∃ g : B.M × ℝ → W.val.W,
      ContMDiffOn (B.M.model.prod 𝓘(ℝ)) W.val.W.model ∞ g (Set.univ ×ˢ Set.Icc 0 1) ∧
      ∀ x : B.M × I, g (x.1,x.2.val) = e.symm x) →
    ∀ b t, torsion W b t ↔ t = 0

variable {B D : IncomingManifold}

/-- A smooth union, allowing a change of presentation of the seam. -/
structure UnionData (W : HCobordism B) (V : HCobordism D)
    (s : Diffeo D.M W.val.M₁) (U : MarkedCobordism B) where
  left : W.val.W → U.W
  right : V.val.W → U.W
  embL : GEO12.Embedding W.val.W U.W left
  embR : GEO12.Embedding V.val.W U.W right
  cover : Set.range left ∪ Set.range right = Set.univ
  seam : ∀ x y, left x = right y ↔
    ∃ z, x = W.val.outgoing.incl (s z) ∧ y = V.val.incoming.incl z
  bottom : ∀ x, left (W.val.incoming.incl x) = U.incoming.incl x
  top : Set.range (right ∘ V.val.outgoing.incl) = Set.range U.outgoing.incl

/-- Inverse of the equivalence across W, with basepoint chosen by its image. -/
def back (W : HCobordism B) (s : Diffeo D.M W.val.M₁)
    (e : ContinuousMap.HomotopyEquiv B.M W.val.W) : C(D.M,B.M) :=
  ⟨fun x => e.invFun (W.val.outgoing.incl (s x)),
    e.invFun.continuous.comp (W.val.outgoing.embedding.2.continuous.comp s.continuous)⟩

def gluing : Prop :=
  ∀ {B D : IncomingManifold} (W : HCobordism B) (V : HCobordism D)
    (s : Diffeo D.M W.val.M₁) (U : MarkedCobordism B), UnionData W V s U →
    ∃ h : IsHCobordism U, ∀ e : ContinuousMap.HomotopyEquiv B.M W.val.W,
      (∀ x, e.toFun x = W.val.incoming.incl x) →
      ∀ (b : D.M) t u, torsion W (back W s e b) t → torsion V b u →
        torsion ⟨U,h⟩ (back W s e b) (t + Wh.map (DeckSpec.inducedAt (back W s e) b) u)

end IndexGeometry.TOP08.GluingSpec
