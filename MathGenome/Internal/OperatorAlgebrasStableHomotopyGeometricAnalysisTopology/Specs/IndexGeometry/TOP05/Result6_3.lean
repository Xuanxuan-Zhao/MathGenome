import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexProjective

noncomputable section
namespace IndexGeometry.TOP05.ProjectiveK
open JointTopology JointTopology.Bundles Projective LineSpaces
open BundleKSpec Products ComplexProjectiveSpec P202Specs.ComplexProjectiveRing

abbrev CPn (n : ℕ) := Lines ℂ n
abbrev UniversalLine := VBundle ℂ (Infinite ℂ)

def plane (V : UniversalLine) (h : V.rank = 1) : PlaneBundle ℂ (Infinite ℂ) where
  rank := ContinuousMap.const _ 1
  part i := if i = 1 then V.pullback ⟨Subtype.val,continuous_subtype_val⟩
    else VBundle.trivial ℂ _ i
  dimension i := by
    split
    · subst i
      exact h
    · change Module.finrank ℂ (Fin i → ℂ) = i
      simp

def u (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ) : Group ℂ (CPn n) :=
  ofBundle ((plane T.dual d).pullback (stage n)) - line (CPn n)

def Presentation (t : Binary.{0}) (T : UniversalLine) (d : T.dual.rank = 1)
    (n : ℕ) [CompactSpace (CPn n)] [T2Space (CPn n)] : Prop :=
  ∃ e : truncatedPolynomial n ≃+ K0 (CPn n),
    e 1 = line (CPn n) ∧ (∀ x y, e (x*y) = t _ (e x) (e y)) ∧
    e (polynomialClass n Polynomial.X) = u T d n

def Restrictions (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ)
    [CompactSpace (CPn n)] [T2Space (CPn n)]
    [CompactSpace (CPn (n+1))] [T2Space (CPn (n+1))] : Prop :=
  ∃ f : C(CPn n, CPn (n+1)), (∀ x, f x = inclusion (Nat.le_succ n) x) ∧
    ∃! p, BundleGroup.Pulls f p ∧ p (u T d (n+1)) = u T d n

def result : Prop :=
  (∃ T : UniversalLine, LineClass.Taut T ∧ T.rank = 1) ∧
  ∃ hc : ∀ n, CompactSpace (CPn n), ∃ hs : ∀ n, T2Space (CPn n),
    letI := hc
    letI := hs
    (∀ n, Subsingleton (reducedKU 1 (RelativeSequence.pointed (CPn n)))) ∧
    ∃ t : Binary.{0}, TensorRing t ∧
      ∀ T : UniversalLine, LineClass.Taut T → T.rank = 1 →
        ∃ d : T.dual.rank = 1, (∀ n, Presentation t T d n) ∧ ∀ n, Restrictions T d n

end IndexGeometry.TOP05.ProjectiveK
