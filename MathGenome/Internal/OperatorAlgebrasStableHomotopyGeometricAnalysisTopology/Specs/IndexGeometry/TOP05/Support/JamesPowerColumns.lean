import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Milnor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesPowerOperations
noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations
namespace Bar
variable {p : ℕ} [hp : Fact p.Prime]
def coef (p a b : ℕ) : ZMod p := (a+b).choose a
abbrev Word := List ℕ
def Positive (w : Word) := ∀ a ∈ w, 0 < a
def δ (f : Word → ZMod p) : Word → ZMod p
  | [] | [_] => 0
  | a::b::t => coef p a b * f ((a+b)::t) - δ (fun w => f (a::w)) (b::t)

lemma face (f : Word → ZMod p) (a b : ℕ) (t : Word) :
    δ f (a::b::t) = coef p a b * f ((a+b)::t) - δ (fun w => f (a::w)) (b::t) := rfl

lemma linear (c : ZMod p) (f g : Word → ZMod p) (w : Word) :
    δ (fun l => c * f l - g l) w = c * δ f w - δ g w := by
  induction w generalizing f g with
  | nil => simp [δ]
  | cons a l ih =>
    cases l with
    | nil => simp [δ]
    | cons b t =>
      rw [face,face f a b t,face g a b t,ih (fun z => f (a::z)) (fun z => g (a::z))]
      ring

lemma zero_faces (f : Word → ZMod p) (l : Word)
    (h : ∀ t : Word, t.length+1 = l.length → f t = 0) : δ f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t =>
      rw [face,h _ (by simp),ih _ (by intro v e; apply h; simp only [List.length_cons] at *; omega)]
      simp

lemma sub_face (f g : Word → ZMod p) (u : Word) : δ (f-g) u = δ f u - δ g u := by
  simpa only [one_mul] using! linear 1 f g u

def Pure (N d : ℕ) (w : Word) := Positive w ∧ w.sum = N ∧ w.length = d
def Closed (p N d : ℕ) [Fact p.Prime] (f : Word → ZMod p) := ∀ u, Pure N (d+1) u → δ f u = 0
lemma zero_δ (u : Word) : δ (0 : Word → ZMod p) u = 0 := by
  exact zero_faces _ _ (by simp)

def cycles (p : ℕ) [Fact p.Prime] (N d : ℕ) : AddSubgroup (Word → ZMod p) :=
  AddSubgroup.ofSub
    {f | Closed p N d f} ⟨0,fun u _ => zero_δ u⟩
    (by
      intro a ha b hb u hu
      change δ (a + -b) u = 0
      rw [← sub_eq_add_neg,sub_face,ha u hu,hb u hu,sub_self])

/-- A comparison to column cohomology only needs to be onto and kill
coboundaries. The functions outside the given bidegree are ignored. -/
def Comparison (p : ℕ) [Fact p.Prime] (N d : ℕ) (G : Type*) [AddCommGroup G] :=
  ∃ q : cycles p N d →+ G, Function.Surjective q ∧
    ∀ f : cycles p N d, ∀ g : Word → ZMod p, (∀ w, Pure N d w → f.val w = δ g w) → q f = 0

end Bar
namespace JamesPowerColumnsSpec
open TriangleSpec JamesPowerOperationsSpec ModOperationsSpec TheoriesSpec MonoidalCategory MilnorSpec
set_option maxHeartbeats 900000
def result : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
  ∀ (P : Presentation.{0}) [Preadditive Ho.{0}],
    letI := P.derived
    letI := P.braiding
    ∀ hF : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p)),
    let E := underlying P (OrthogonalSpec.restrict (EMSpec.HSp hF))
    ∀ [M : MonObj E] [IsCommMonObj E] (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (a : Words E S p),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) →
      derivedProduct P p hF M →
      Duality E S (field.{0} p) → presentation E S u m p a →
      ∀ i : ℕ, 0 < i →
        ∀ h : IsCGWH (JamesSplittingSpec.power (p*i) 1),
        let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
        let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
        ∀ k : ℕ, k ≤ i → Bar.Comparison p (p*i) (2*i-k) (S k ⟶ E ⊗ X)

end JamesPowerColumnsSpec
end IndexGeometry.TOP05.JamesPowerOperations
