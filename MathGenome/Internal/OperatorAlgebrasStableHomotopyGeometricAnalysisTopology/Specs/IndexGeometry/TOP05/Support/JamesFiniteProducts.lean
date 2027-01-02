import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesFilteredPowers

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProductsSpec
open TriangleSpec JamesPowerOperationsSpec ModOperationsSpec TheoriesSpec MonoidalCategory MilnorSpec Lowering
set_option maxHeartbeats 1500000
open JamesFilteredPowersSpec JamesSplittingSpec OrthogonalComparison OrthogonalSpec
open ConvolutionSpec HomotopicalAlgebra
set_option backward.isDefEq.respectTransparency false

abbrev K (h : ∀ n, IsCGWH (power n 1)) (n : ℕ) : Spaces.Objects.{0} :=
  ⟨power n 1,h n⟩

structure Powers where
  cg : ∀ n, IsCGWH (power n 1)
  valid : ∀ n, IsSpectrum (free 0 (K cg n))

abbrev Powers.F (D : Powers) (n : ℕ) : Sp.{0} := ⟨free 0 (K D.cg n),D.valid n⟩
abbrev Powers.Y (D : Powers) (n : ℕ) := orthQ.obj (D.F n)

abbrev Input (n : ℕ) := {z : Fin n → ℝ × ℝ // Function.Injective z} × (Fin n → Spaces.sphere 1)
def pt {n : ℕ} (x : Input n) : power n 1 := Quot.mk _ (.inl x)

def Horizontal {n t : ℕ} (b : power n 1 → power t 1 → power (n+t) 1) : Prop :=
  (∀ x, b x (power t 1).point = (power (n+t) 1).point) ∧
  (∀ y, b (power n 1).point y = (power (n+t) 1).point) ∧
  ∀ (x : Input n) (y : Input t), ∃ z : Input (n+t),
    z.1.val = Fin.append (fun j => (-Real.exp (-(x.1.val j).1),(x.1.val j).2))
      (fun j => (Real.exp (y.1.val j).1,(y.1.val j).2)) ∧
    z.2 = Fin.append x.2 y.2 ∧ b (pt x) (pt y) = pt z

def Induced (P : Presentation.{0}) (D : Powers) (n t : ℕ) :
    letI := P.derived
    (D.Y n ⊗ D.Y t ⟶ D.Y (n+t)) → Prop :=
  letI := P.model
  letI := P.strict
  letI := P.closedCof
  letI := P.derived
  letI := P.braiding
  letI := P.descent
  fun μ =>
  ∃ (b : power n 1 → power t 1 → power (n+t) 1) (f : D.F n ⊗ D.F t ⟶ D.F (n+t)),
    Horizontal b ∧
    (∀ x y, (show Map _ _ from f).level 0 ((P.d (D.F n) (D.F t)).p 0 0
      (EnrichedSpec.gen 0 (K D.cg n) x) (EnrichedSpec.gen 0 (K D.cg t) y)) =
      EnrichedSpec.gen 0 (K D.cg (n+t)) (b x y)) ∧
    ∃ (Q R : CofibrantObject Sp.{0}) (q : Q.obj ⟶ D.F n) (r : R.obj ⟶ D.F t),
      orthWeak q ∧ orthWeak r ∧
      (orthQ.map q ⊗ₘ orthQ.map r) ≫ μ =
        Functor.LaxMonoidal.μ (CofibrantObject.ι ⋙ orthQ) Q R ≫ orthQ.map ((q ⊗ₘ r) ≫ f)

inductive Letter
  | pad
  | poly (a : ℕ)
  | ext (a : ℕ)

def wt (p : ℕ) : Letter → ℕ
  | .pad => p
  | .poly a => if p = 2 then p^a else p^(a+1)
  | .ext a => p^(a+1)

def deg (p : ℕ) (l : Letter) :=
  2 * wt p l - match l with
    | .pad => 2
    | .poly _ => if p = 2 then 1 else 2
    | .ext _ => 1

def letters (p i : ℕ) {k : ℕ} (j : Index p k) :=
  let l := j.val.1.map Letter.poly ++ j.val.2.map Letter.ext
  List.replicate (i - (l.map (wt p)).sum / p) Letter.pad ++ l

section
variable [MonoidalCategory Ho.{0}] [SymmetricCategory Ho.{0}]
inductive Ordered (p : ℕ) (D : Powers) (E : Ho.{0}) [MonObj E] (S : ℤ → Ho.{0})
    (m : Join S) (μ : ∀ n t, D.Y n ⊗ D.Y t ⟶ D.Y (n+t))
    (g : ∀ l, S (deg p l) ⟶ E ⊗ D.Y (wt p l)) :
    List Letter → ∀ n q : ℕ, (S q ⟶ E ⊗ D.Y n) → Prop
  | single (l) : Ordered p D E S m μ g [l] _ _ (g l)
  | cons (l ls n q y) (h : Ordered p D E S m μ g ls n q y) :
      Ordered p D E S m μ g (l::ls) (wt p l+n) (deg p l+q)
        ((m (deg p l) q).hom ≫ (g l ⊗ₘ y) ≫ homCross E _ _ ≫ E ◁ μ (wt p l) n)
end

def Geometric (p i : ℕ) (P : Presentation.{0}) [Preadditive Ho.{0}]
    (E X : Ho.{0}) (S : ℤ → Ho.{0}) :
    letI := P.derived
    ∀ [MonObj E], Join S → (∀ k, Index p k → (S (k : ℕ) ⟶ E ⊗ X)) → Prop :=
  letI := P.derived
  letI := P.braiding
  fun m v =>
  let s := i*(p*2-2)
  ∃ (D : Powers) (μ : ∀ n t, D.Y n ⊗ D.Y t ⟶ D.Y (n+t))
    (e : X ⊗ S s ≅ D.Y (p*i)) (g : ∀ l, S (deg p l) ⟶ E ⊗ D.Y (wt p l)),
    (∀ n t, Induced P D n t (μ n t)) ∧
    ∀ k ≤ i, ∀ j : Index p k,
      (∀ l ∈ letters p i j, g l ≠ 0) ∧
      ∃ (c : ZMod p) (z : S ↑(k+s : ℕ) ⟶ E ⊗ D.Y (p*i)), c ≠ 0 ∧
        Ordered p D E S m μ g (letters p i j) (p*i) (k+s) z ∧
        (m k s).hom ≫ (v k j ▷ S s) ≫ (α_ E X (S s)).hom ≫ E ◁ e.hom = c.val • z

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
        ∃ v : ∀ k, Index p k → (S (k : ℕ) ⟶ E ⊗ X),
          (∀ l z, ∃ n : ℕ, z = n • v 0 l) ∧
          Geometric p i P E X S m v ∧
          ∀ k, 0 < k → k ≤ i → ∀ l : Index p k,
          let r := l.val.1.length
          ¬(0 < r ∧ ¬(p = 2 ∧ r = 1)) →
            ∃ w : Index p k → Vec p (k-1),
              (∀ j : Index p k, j.val.1.length ≤ r → Pattern r j (w j)) ∧
              Adjacent p i k P E X S (J := {j : Index p k // j.val.1.length ≤ r})
                (fun j => v k j.val)
                (fun j => ∑ z ∈ (w j.val).support, (w j.val z).val • v (k-1) z)

end IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProductsSpec
