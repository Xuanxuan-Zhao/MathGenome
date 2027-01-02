import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamMiddle

noncomputable section
namespace IndexGeometry.TOP08.SeamSphereCupSpec
open DualCells DeckSpec P202Specs.SingularChains
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
abbrev diff (X : Type) [TopologicalSpace X] (n : ℕ) :
    ZChain X (n+1) →ₗ[ℤ] ZChain X n := boundary ℤ ℤ (TopCat.of X) n

def Generator (g : ZChain X (k+1)) : Prop :=
  diff X k g = 0 ∧ ∀ x : ZChain X (k+1), diff X k x = 0 →
    ∃! j : ℤ, ∃ w : ZChain X (k+2), x - j • g = diff X (k+1) w

def Spans (z : ZChain X (k+1)) : Prop :=
  ∀ x : ZChain X (k+1), diff X k x = 0 →
    ∃ (j : ℤ) (w : ZChain X (k+2)), x - j • z = diff X (k+1) w

variable {G : Type} [Group G]
def Closed (a : S X k → RingOf G) : Prop :=
  ∀ s : S X (k+1), (∑ i : Fin (k+2), (-1 : ℤ)^i.val • a (face i s)) = 0

def value (f : C(X,Y)) (g : ZChain X k) (a : S Y k → RingOf G) :=
  (SmoothPDSpec.push f k g).sum fun s j => j • a s

abbrev mer (u : X) : C(X,X × X) := ⟨fun x => (u,x),continuous_const.prodMk continuous_id⟩
abbrev lon (u : X) : C(X,X × X) := ⟨fun x => (x,u),continuous_id.prodMk continuous_const⟩

def statement : Prop :=
  ∀ {r n : ℕ} (_ : 2 ≤ r+1) (h : r+1+(r+1)=n+1) (G : Type) [Group G],
  let X := CoreSpec.Sphere (r+1+1)
  ∀ (u : X) (gm gl : ZChain X (r+1)), Generator gm → Generator gl →
  ∀ z : ZChain (X × X) (n+1), diff (X × X) n z = 0 → Spans z →
  ∃ d : ℤ, ∀ a b : S (X × X) (r+1) → RingOf G, Closed a → Closed b →
    (z.sum fun s j => j • (bar (a (front h s)) * b (back h s))) =
      (-1 : ℤ)^((d%2).toNat) •
        (bar (value (mer u) gm a) * value (lon u) gl b +
        (-1 : ℤ)^(r+1) • (bar (value (lon u) gl a) * value (mer u) gm b))

end IndexGeometry.TOP08.SeamSphereCupSpec
