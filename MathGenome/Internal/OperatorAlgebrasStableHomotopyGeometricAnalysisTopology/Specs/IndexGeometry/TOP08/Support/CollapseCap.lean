import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreCellularPages

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open TOP05.Couples P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CollapseDualitySpec CollapseOrientationSpec CollapseComparison
open CategoryTheory CellPages.SectionIncidence
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
section
open PDSpec LocalSpec
variable {X : TopCat.{u}} {C T : Couple.{u}} (M : Comparison C T)
  {n : ℕ} (z : cycles (X := X) ∅ n)

/-- Coordinates on E₂ expressed as relations so that any singular
representative of a class can be used in the cap formula. The Thom
couple has already been shifted by the collapse dimension. -/
structure Coordinates (p i : ℤ) where
  L : System.{u,u} X
  co : C.E p i → Co L p.toNat → Prop
  ch : T.E p i → Cn L (n-p).toNat → Prop
  coNeg : p < 0 → ∀ x, Z C 1 p i x → B C 1 p i x
  chNeg : (n : ℤ) < p → ∀ y, Z T 1 p i y → B T 1 p i y
  coRep : 0 ≤ p → ∀ x, Z C 1 p i x → ∃ a, cocycle L ∅ a ∧ co x a
  chRep : p ≤ n → ∀ y, Z T 1 p i y → ∃ c, cycle L ∅ _ c ∧ ch y c
  realize : 0 ≤ p → ∀ a, cocycle L ∅ a → ∃ x, Z C 1 p i x ∧ co x a
  coZero : ∀ x a, co x a → cobounds L ∅ _ a → B C 1 p i x
  chZero : ∀ y c, ch y c → (bounds L ∅ c ↔ B T 1 p i y)
  chEq : ∀ y w c b, ch y c → ch w b → bounds L ∅ (c-b) → B T 1 p i (y-w)
  formula : ∀ (e : p.toNat + ((n : ℤ)-p).toNat = n) x a,
    Z C 1 p i x → cocycle L ∅ a → co x a → ch (M.g p i x) (cap L e a z.val)
end

variable {X U V : TopCat.{u}} (p : C(U,X)) (q : C(V,X)) (k l : ℕ)

/-- Use a fixed oriented fibre as the sphere of rank k. Evaluation
precomposes with the suspended positive identification into each fibre. -/
structure Coefficients (O : Operations.{u}) (P : Precomposition O)
    (o : Orientation p k) (b : ℤ) (L : LocalSpec.System.{u,u} X) where
  base : X
  generator : ∀ x, Square (atPoint p base) (atPoint p x)
  positive : ∀ x, push (generator x).map k ≫ (o.localIso x).hom = (o.localIso base).hom
  co : ∀ x, CellPages.mapsAt O p q k l b x ≃+ L.F x
  ch : ∀ x, SectionDegree.ab O (stage (CellPages.F p base) (l+b.toNat))
    (stage (CellPages.F q x) (k+(-b).toNat)) ≃+ L.F x
  eval : ∀ x z, co x z = ch x
    (P.pre _ (O.liftMap (ptMap (generator x).map) (l+b.toNat)) z)
  parallel : ∀ {x y : X} (γ : Path x y) (v : Square (atPoint p y) (atPoint p x))
      (w : Square (atPoint q x) (atPoint q y)), CellPages.Along p γ.symm v →
      CellPages.Along q γ w → ∀ z,
    L.transport (Path.Homotopic.Quotient.mk γ) (co x z) =
      co y (FibreStableCone.post O _ (O.liftMap (ptMap w.map) (k+(-b).toNat))
        (P.pre _ (O.liftMap (ptMap v.map) (l+b.toNat)) z))
  output : ∀ {x y : X} (γ : Path x y) (w : Square (atPoint q x) (atPoint q y)),
      CellPages.Along q γ w → ∀ z,
    L.transport (Path.Homotopic.Quotient.mk γ) (ch x z) =
      ch y (FibreStableCone.post O _ (O.liftMap (ptMap w.map) (k+(-b).toNat)) z)

def identification : Prop :=
  ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
    (n : ℕ) (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (hp : Spherical p k) (_ : Spherical q l)
    (op : Orientation p k) (_ : Orientation q l),
    let D := bundle n z h p k hp op
    ∀ (C : Data D n), compatible C →
    ∀ (a : Collapse D n l) (w : PDSpec.cycles (X := X) ∅ n),
    (PDSpec.cls w = z ∨ PDSpec.cls w = -z) →
    PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w) → Normalized C l a (PDSpec.cls w) →
    ∀ G : Geometric p q k l n a,
    (∀ m v, G.model.lift.b = cls (D := sphere (n+k+l))
      (E := FilteredPairing.R (rebase (CollapseComparison.inclusion X n)
        (source p l CellPages.unitParam))) m v →
      ∃ g : Maps (reducedStage (rebase (CollapseComparison.inclusion X n)
        (source p l CellPages.unitParam)) m) (reducedStage (bare p l) m),
        (∀ y, g.map (G.model.lift.reduction.e m
          ((stage (rebase (CollapseComparison.inclusion X n)
            (source p l CellPages.unitParam)) m).collapse y)) =
          G.model.lift.plain.e m ((stage (bare p l) m).collapse
            ((G.O.liftMap (G.O.liftMap G.model.lift.removeUnit l) m).map
              (((rebaseChange (CollapseComparison.inclusion X n)
                (source p l CellPages.unitParam)).forget.iterate m).val y)))) ∧
        a = repClass (P := D) (n := n) l m (FibreStableCone.comp g v) ∧
        image C l m (FibreStableCone.comp g v) = PDSpec.cls w) ∧
    ∀ r i, ∃ c : Coordinates G.M w r i,
      Nonempty (Coefficients p q k l G.O G.P op (r-i) c.L)

end IndexGeometry.TOP08.CollapseCap
