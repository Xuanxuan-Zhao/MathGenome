import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomCobarChange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomStableCoaction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomIntegralTarget

noncomputable section
namespace IndexGeometry.TOP05.ThomEdgeComparisonSpec
open MilnorGradedModelSpec MilnorCoextensionSpec ThomCobarChangeSpec
open ThomStableCoactionSpec (includeP variableExp mono)
open ThomComoduleSpec (Poly special augmentation)
open scoped Classical
variable {p : ℕ} (M : Model p)
abbrev C (p : ℕ) := {m : Exp // ∀ i, special p i → m i = 0}
def emptyC (p : ℕ) : C p := ⟨0,by simp⟩
def complement {i : ℕ} (hi : ¬ special p i) : C p :=
  ⟨variableExp i,fun j hj => Finsupp.single_eq_of_ne (by rintro rfl; contradiction)⟩
def wt (m : Exp) := 2 * ThomHomologySpec.weight m
def cd (m : C p) := wt m.val
def merge (z : B p × C p) := includeP p z.1 + z.2.val
def full (z : B p × C p) := b p (merge z)
def source (M : Model p) := complex M (allBars p) (ThomCobarChangeSpec.plus deg cd)
  (induced M E (trivial p)) (regular M (I := C p))
def toExterior (M : Model p) := compareBars E (proj M (I := C p))
def toFirst (p : ℕ) := compareBars E0 (full (p := p))
def readCoeff (p : ℕ) := Finsupp.linearCombination (ZMod p) (mono p)
def sgn (p j : ℕ) : ZMod p := if j = 0 then 1 else -1

/-- In the induced presentations the coefficient map is the shear of the unit.
Projection on the target thus leaves the full Thom coefficient. -/
def models (L : Comodule M.toCoalgebra Exp) : Prop :=
  (∀ x : Tensor p (B p) (C p), x ∈ induced M E (trivial p) ↔
    x.filter (fun z => P z.1) = x) ∧
  Function.Bijective (fun z : {a : B p // P a} × C p => merge (z.1.val,z.2)) ∧
  (∀ z : B p × C p, P z.1 →
    L.deg (merge z) = ThomCobarChangeSpec.plus deg cd z ∧
    L.coact (merge z) = ext (fun w => ten (b p w.1) (full w.2)) (regular M z) ∧
    L.coact (merge z) ∈ induced M E0 (trivial p)) ∧
  Result M E (ThomCobarChangeSpec.plus deg cd) (regular M) (induced M E (trivial p)) cd
    (trivial p (I := C p)) (proj M) ∧
  Result M E0 (ThomCobarChangeSpec.plus deg L.deg) (regular M) (induced M E0 (trivial p)) L.deg
    (trivial p) (proj M) ∧
  (∀ z : B p × C p, ThomIntegralTargetSpec.shear M L (ten (full z) (b p (one p))) =
    L.coact (merge z)) ∧
  (compareBars E0 (proj M)).comp (compareBars (allBars p)
    (fun z : B p × C p => L.coact (merge z))) = toFirst p

def generators (e : Poly p ≃ₐ[ZMod p] Poly p) : Prop :=
  (∀ i (h : ¬ special p i),
    let x := b p (([] : List (B p)),one p,complement h)
    x ∈ cycles (source M) 0 (2*(i+1)) ∧
    toExterior M x = b p ([],complement h) ∧
    toFirst p x = b p ([],variableExp i) ∧
    e.symm (MvPolynomial.X i) - MvPolynomial.X i ∈ augmentation p ^ 2) ∧
  ∀ j, deg (t p j) = 2*(p^j-1)+1 ∧
    ∃ (x : Vec p (Word p (B p × C p))) (v : Vec p Exp),
      x ∈ cycles (source M) 1 (deg (t p j)) ∧
      toExterior M x = sgn p j • b p ([t p j],emptyC p) ∧
      toFirst p x = ten (b p [t p 0]) v ∧
      (j = 0 → v = b p 0) ∧
      (j ≠ 0 → e.symm (readCoeff p v) - MvPolynomial.X (p^j-2) ∈ augmentation p ^ 2 ∧
        ∀ (G : Type) [AddCommGroup G] (a₀ : G →+ G), (∀ y, a₀ y = p • y) →
          ∀ (lift : Poly p → G), (∀ f g, f-g ∈ augmentation p ^ 2 → lift f = lift g) →
          a₀ (lift (e.symm (readCoeff p v))) = p • lift (MvPolynomial.X (p^j-2)))

/-- The map induced by smashing with the integral unit, in the two
cotensor presentations, is a map of bigraded cobar complexes. -/
def unitChain (L : Comodule M.toCoalgebra Exp) : Prop :=
  let f := compareBars (allBars p) (fun z : B p × C p => L.coact (merge z))
  let Y := complex M (allBars p) (ThomCobarChangeSpec.plus deg L.deg)
    (induced M E0 (trivial p)) (regular M)
  ∀ n k x, x ∈ (source M).C n k →
    f x ∈ Y.C n k ∧ f ((source M).D x) = Y.D (f x)

def calculation : Prop :=
  ∀ p : ℕ, p.Prime → ∀ M : Model p, GeneratorLaws M →
    ∀ L : Comodule M.toCoalgebra Exp, ThomStableCoactionSpec.regular M L →
    models M L ∧ unitChain M L ∧ ∀ e : Poly p ≃ₐ[ZMod p] Poly p, e.toAlgHom = ThomComoduleSpec.splitHom p →
      generators M e

def edge : Prop :=
  ThomStableCoactionSpec.decomposition ∧ ThomIntegralTargetSpec.target ∧
  (ThomComoduleSpec.comparison → ThomComoduleSpec.residues → calculation)
end IndexGeometry.TOP05.ThomEdgeComparisonSpec
