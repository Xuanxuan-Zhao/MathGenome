import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothCapTorsion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FlagComparison

noncomputable section
namespace IndexGeometry.TOP08.CapFlagFactorSpec
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells Structures JointTopology.Homotopy P202Specs.AlexanderWhitney
open scoped Classical MonoidAlgebra

variable {X : Type} [TopologicalSpace X] {b : X} {p q n : ℕ}
  {V : Type} {K : Structures.Complex V} {h : Triangulation K X}
abbrev down (b : X) : C(IdSpace b,X) :=
  ⟨projection (ContinuousMap.id X) b, continuous_fst.comp continuous_subtype_val⟩

abbrev post {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (a : C(Y,Z)) (s : S Y n) := postSimplex (TopCat.ofHom a) n s
def FlagsAt (h : Triangulation K X) (b : X) (q : ℕ) :=
  {s : S X q // FlagComparison.simplex h s ∧ ∃ t : S (IdSpace b) q, post (down b) t = s}

def translate (deck : Pi1 X b → C(IdSpace b,IdSpace b))
    (s : S (IdSpace b) q) : RingOf (Pi1 X b) →ₗ[ℤ] ZChain (IdSpace b) q :=
  (Finsupp.llift _ ℤ ℤ _ (fun g : Pi1 X b =>
    Finsupp.single (post (deck g) s) (1 : ℤ))).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

def realize (Y : Chains (Pi1 X b)) (deck : Pi1 X b → C(IdSpace b,IdSpace b))
    (lift : ∀ q : ℕ, Fin (Y.r q) → S (IdSpace b) q) (q : ℕ) :
    Y.V q →ₗ[ℤ] ZChain (IdSpace b) q :=
  ∑ i, (translate deck (lift q i)).comp (LinearMap.proj i)

structure Presentation (h : Triangulation K X) (b : X) where
  Y : Chains (Pi1 X b)
  neg : ∀ i, i < 0 → Y.r i = 0
  enum : ∀ q : ℕ, Fin (Y.r q) ≃ FlagsAt h b q
  lift : ∀ q : ℕ, Fin (Y.r q) → S (IdSpace b) q
  projects : ∀ q i, post (down b) (lift q i) = (enum q i).val
  deck : Pi1 X b → C(IdSpace b,IdSpace b)
  acts : ∀ g x, deck g x = DeckSpec.move g x
  comm : ∀ (q : ℕ) (x : Y.V (q+1)),
    realize Y deck lift q (Y.d q x) =
      P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of (IdSpace b)) q
        (realize Y deck lift (q+1) x)

namespace Presentation
variable (J : Presentation h b) [CWStructure X] {A B : Subcomplex X}
  {C D U : Chains (Pi1 X b)}

abbrev rho := realize J.Y J.deck J.lift

def Reads (Q : Model B b D) (r : SimpleMaps.Map J.Y D) : Prop :=
  ∀ (q : ℕ) x, r.app q x = Q.read q (J.rho q x)

def Blocks (P : Model A b C)
    (l : ∀ s : S X n, ¬inside A.carrier s → S (IdSpace b) n)
    (y : ZChain X n) (E : Dual n C U) (a : SimpleMaps.Map U J.Y) : Prop :=
  ∀ (p q : ℕ) (e : p+q=n) j,
    J.rho q (a.app q (Pi.single (E.index p q (by omega) j) 1)) =
      ∑ s ∈ y.support, if u : ¬inside A.carrier s then
        y s • translate J.deck (back e (l s u))
          (bar (P.read p (Finsupp.single (front e (l s u)) 1) j))
      else 0
end Presentation

def statement : Prop :=
  ∀ (M : Geometry.Space) [CompactSpace M] (P : SimpleSpec.SmoothPair M (M.model.boundary M)),
    letI := P.cw
    ∀ z : PDSpec.cycles (X := TopCat.of M) P.sub.carrier M.dim,
    fundamental (M.model.boundary M) z.val →
    ∀ (b : M) (R T : Subcomplex M),
    R.carrier = P.sub.carrier ∪ (connectedComponent b)ᶜ →
    T.carrier = (connectedComponent b)ᶜ →
    ∀ (C D U : Chains (Pi1 M b)) (P₁ : Model R b C) (P₂ : Model T b D)
      (E : Dual M.dim C U) (f : SimpleMaps.Map U D) (w : ZChain (IdSpace b) M.dim),
    supported (connectedComponent b)ᶜ
      (z.val - (show ZChain M M.dim from push (⟨projection (ContinuousMap.id M) b,
        continuous_fst.comp continuous_subtype_val⟩ : C(IdSpace b,M)) M.dim w)) →
    capMatrix false P₁ P₂ w E f → 
    ∃ (J : Presentation P.h b) (y : ZChain M M.dim)
      (l : ∀ s : S M M.dim, ¬inside R.carrier s → S (IdSpace b) M.dim)
      (a : SimpleMaps.Map U J.Y) (r : SimpleMaps.Map J.Y D),
      (∀ s ∈ y.support, flag P.h s) ∧
      relCycle (M.model.boundary M) y ∧ relZero (M.model.boundary M) (y-z.val) ∧
      (∀ s : S M M.dim, flag P.h s → ¬inside R.carrier s → y s = 1 ∨ y s = -1) ∧
      (∀ s u, post (down b) (l s u) = s) ∧
      J.Blocks P₁ l y E a ∧ J.Reads P₂ r ∧ Homotopic (SimpleMaps.comp r a) f

end IndexGeometry.TOP08.CapFlagFactorSpec
