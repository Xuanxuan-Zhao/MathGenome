import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomComodule
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorProduct

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.MilnorGradedModelSpec
open UniversalHomologySpec EMRepresentSpec ModOperationsSpec TheoriesSpec MilnorSpec
open OrdinarySpectrumSpec ExactSpec IndexGeometry.TOP05.Sequential OddPowerSpec
open Cohomology ProductSpec SmashSpec MilnorDetectionSpec MilnorExpansionSpec MilnorProductSpec
open ThomComoduleSpec (SplitIndex degreeSum encodePowers powersOf)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Vec (p : ℕ) (I : Type) := I →₀ ZMod p
abbrev Tensor (p : ℕ) (I J : Type) := Vec p (I × J)
abbrev Component (p : ℕ) {I : Type} (d : I → ℕ) (n : ℕ) := Vec p {i // d i = n}
abbrev TensorAt (p : ℕ) {I J : Type} (d : I → ℕ) (e : J → ℕ) :=
  Component p (fun z : I × J => d z.1 + e z.2)

variable {p : ℕ} {I J K : Type}
def b (p : ℕ) (i : I) : Vec p I := Finsupp.single i 1
def ext (f : I → Vec p J) (x : Vec p I) : Vec p J := Finsupp.linearCombination (ZMod p) f x
def ten (x : Vec p I) (y : Vec p J) : Tensor p I J :=
  ext (fun i => ext (fun j => b p (i,j)) y) x
def sign (p i j : ℕ) : ZMod p := (-1)^(i*j)
def homogeneous (d : I → ℕ) (n : ℕ) (x : Vec p I) := ∀ i ∈ x.support, d i = n

structure Coalgebra (p : ℕ) (I : Type) where
  deg : I → ℕ
  eps : I → ZMod p
  comul : I → Tensor p I I
  graded : ∀ i, homogeneous (fun z => deg z.1 + deg z.2) (deg i) (comul i)
  eps_deg : ∀ i, deg i ≠ 0 → eps i = 0
  left : ∀ i, ext (fun z => eps z.1 • b p z.2) (comul i) = b p i
  right : ∀ i, ext (fun z => eps z.2 • b p z.1) (comul i) = b p i
  assoc : ∀ i, ext (fun z => ext (fun w => b p (w.1,w.2,z.2)) (comul z.1)) (comul i) =
    ext (fun z => ten (b p z.1) (comul z.2)) (comul i)

structure Comodule (C : Coalgebra p I) (J : Type) where
  deg : J → ℕ
  coact : J → Tensor p I J
  graded : ∀ j, homogeneous (fun z => C.deg z.1 + deg z.2) (deg j) (coact j)
  counit : ∀ j, ext (fun z => C.eps z.1 • b p z.2) (coact j) = b p j
  assoc : ∀ j, ext (fun z => ext (fun w => b p (w.1,w.2,z.2)) (C.comul z.1)) (coact j) =
    ext (fun z => ten (b p z.1) (coact z.2)) (coact j)

structure Morphism {C : Coalgebra p I} (M : Comodule C J) (N : Comodule C K) where
  map : J → Vec p K
  graded : ∀ j, homogeneous N.deg (M.deg j) (map j)
  natural : ∀ j, ext N.coact (map j) = ext (fun z => ten (b p z.1) (map z.2)) (M.coact j)

structure RightComodule (C : Coalgebra p I) (J : Type) where
  deg : J → ℕ
  coact : J → Tensor p J I
  graded : ∀ j, homogeneous (fun z => deg z.1 + C.deg z.2) (deg j) (coact j)
  counit : ∀ j, ext (fun z => C.eps z.2 • b p z.1) (coact j) = b p j
  assoc : ∀ j, ext (fun z => ext (fun w => b p (w.1,w.2,z.2)) (coact z.1)) (coact j) =
    ext (fun z => ten (b p z.1) (C.comul z.2)) (coact j)

structure RightMorphism {C : Coalgebra p I} (M : RightComodule C J) (N : RightComodule C K) where
  map : J → Vec p K
  graded : ∀ j, homogeneous N.deg (M.deg j) (map j)
  natural : ∀ j, ext N.coact (map j) = ext (fun z => ten (map z.1) (b p z.2)) (M.coact j)

abbrev Exp := ℕ →₀ ℕ
abbrev B (p : ℕ) := {a : Exp × Exp // a.1 0 = 0 ∧ (∀ i, a.2 i ≤ 1) ∧ (p = 2 → a.2 0 = 0)}
def deg (x : B p) := degreeSum (fun i => 2*(p^i-1)) x.val.1 +
    degreeSum (if p = 2 then xiDeg 2 else tauDeg p) x.val.2
def idx (x : B p) : SplitIndex p (deg x) :=
  ⟨x.val,x.property.1,x.property.2.1,x.property.2.2,rfl⟩
def P (x : B p) := x.val.2 = 0
def E (x : B p) := x.val.1 = 0
def slot (p j : ℕ) := if p = 2 then j+1 else j
def E0 (x : B p) := E x ∧ ∀ i, i ≠ slot p 0 → x.val.2 i = 0
def one (p : ℕ) : B p := ⟨(0,0),by simp⟩
def t (p j : ℕ) : B p :=
  ⟨(0,Finsupp.single (slot p j) 1),by
    refine ⟨rfl,fun i => ?_,?_⟩
    · simp [Finsupp.single_apply]; split <;> simp
    · intro h; simp [slot,h]⟩
def xi (p k : ℕ) : B p :=
  if h : k = 0 then one p else if p = 2 then t p (k-1) else
  ⟨(Finsupp.single k 1,0),by simp [h]⟩

open scoped Classical in
def project (q : B p → Prop) (x : Vec p (B p)) := x.filter q
open scoped Classical in
def project₂ (q : B p → Prop) (x : Tensor p (B p) (B p)) :=
  x.filter (fun z => q z.1 ∧ q z.2)
def times (m : B p → B p → Vec p (B p)) (x y : Vec p (B p)) :=
  ext (fun i => ext (m i) y) x
def ttimes (m : B p → B p → Vec p (B p)) (x y : Tensor p (B p) (B p)) :=
  ext (fun i => ext (fun j => sign p (deg i.2) (deg j.1) •
    ten (m i.1 j.1) (m i.2 j.2)) y) x
def quotientLaw (m : B p → B p → Vec p (B p)) (D : B p → Tensor p (B p) (B p))
    (q : B p → Prop) : Prop :=
  (∀ i j, project q (m i j) = project q (times m (project q (b p i)) (project q (b p j)))) ∧
  (∀ i, project₂ q (D i) = project₂ q (ext D (project q (b p i))))

def inversions (x y : Exp) := ∑ i ∈ x.support, (y.support.filter (· < i)).card
open scoped Classical in
def exteriorMul (p : ℕ) (x y : B p) : Vec p (B p) :=
  if h : ∀ i, (x.val.2 + y.val.2) i ≤ 1 then
    ((-1 : ZMod p)^inversions x.val.2 y.val.2) •
      b p (⟨(0,x.val.2+y.val.2),rfl,h,fun e => by simp [x.property.2.2 e,y.property.2.2 e]⟩ : B p)
  else 0

/-- Quotients use the indicated coordinate subspaces as representatives.
Their structural maps are the ambient maps followed by projection. -/
structure Model (p : ℕ) extends Coalgebra p (B p) where
  degree : ∀ i, toCoalgebra.deg i = MilnorGradedModelSpec.deg i
  aug : ∀ i, eps i = if i = one p then 1 else 0
  mul : B p → B p → Vec p (B p)
  mul_deg : ∀ i j, homogeneous toCoalgebra.deg (toCoalgebra.deg i + toCoalgebra.deg j) (mul i j)
  unit : ∀ i, mul (one p) i = b p i
  comm : ∀ i j, mul i j = sign p (toCoalgebra.deg i) (toCoalgebra.deg j) • mul j i
  mul_assoc : ∀ i j k, ext (fun z => mul z k) (mul i j) = ext (mul i) (mul j k)
  unital : comul (one p) = b p (one p,one p)
  compat : ∀ i j, ext comul (mul i j) = ttimes mul (comul i) (comul j)
  aug_mul : ∀ i j, (mul i j) (one p) = eps i * eps j
  polynomial : ∀ i j, P i → P j → ∀ k, k.val = (i.val.1+j.val.1,j.val.2) → mul i j = b p k
  poly_sub : ∀ i, P i → project₂ P (comul i) = comul i
  factor : ∀ i j k, P i → E j → k.val = (i.val.1,j.val.2) → mul i j = b p k
  ideal : ∀ k, ¬ E k ↔ ∃ i j, P i ∧ i ≠ one p ∧ mul i j = b p k
  quotient : quotientLaw mul comul E
  further : quotientLaw mul comul E0
  restrict : ∀ x : Vec p (B p), project E0 (project E x) = project E0 x
  exterior : ∀ i j, E i → E j → project E (mul i j) = exteriorMul p i j
  primitive : ∀ j, project₂ E (comul (t p j)) = b p (t p j,one p) + b p (one p,t p j)
  dual : ∀ j i k, (mul i k) (t p j) =
    eps i * (b p k) (t p j) + (b p i) (t p j) * eps k

def pow (m : B p → B p → Vec p (B p)) (x : B p) : ℕ → Vec p (B p)
  | 0 => b p (one p)
  | n+1 => times m (pow m x n) (b p x)

def polyGen (p k : ℕ) : B p :=
  if h : k = 0 then one p else ⟨(Finsupp.single k 1,0),by simp [h]⟩

def GeneratorLaws (M : Model p) : Prop :=
  (∀ k, pow M.mul (xi p k) (if p = 2 then 2 else 1) = b p (polyGen p k)) ∧
  (∀ k, M.comul (xi p k) = ∑ i : Fin (k+1),
    ten (pow M.mul (xi p (k-i.val)) (p^i.val)) (b p (xi p i.val))) ∧
  (∀ k, M.comul (polyGen p k) = ∑ i : Fin (k+1),
    ten (pow M.mul (polyGen p (k-i.val)) (p^i.val)) (b p (polyGen p i.val))) ∧
  (∀ k, M.comul (t p k) = b p (t p k,one p) + ∑ i : Fin (k+1),
    ten (pow M.mul (polyGen p (k-i.val)) (p^i.val)) (b p (t p i.val)))

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H₀ : C} [MonObj H₀] {S : ℤ → C}
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words H₀ S p}
  (u : S 0 ≅ 𝟙_ C) (m : Join S)
  (ξ : ∀ k, HH H₀ S (xiDeg p k)) (τ : ∀ k, HH H₀ S (tauDeg p k))

def mon (d : ℕ) (l : Index p d) : HH H₀ S d :=
  castGrade S l.property.2.2.2.2
    (mul H₀ S m (prod H₀ S u m ξ l.val.1) (prod H₀ S u m τ l.val.2))

def Normal (ex : Expansion ι A) (c : CoordinatesOnWords a) : Prop :=
  wordPair ex c (unit H₀ S u) = MilnorConvolutionSpec.delta p [] ∧
  (∀ k, wordPair ex c (ξ k) = MilnorConvolutionSpec.delta p (tower p k)) ∧
  (p ≠ 2 → ∀ k, wordPair ex c (τ k) = MilnorConvolutionSpec.delta p (tower p k ++ [0])) ∧
  (∀ i j (x : HH H₀ S i) (y : HH H₀ S j), (p = 2 ∨ (Even i ∧ Even j)) →
    wordPair ex c (mul H₀ S m x y) =
      MilnorConvolutionSpec.convolution p (wordPair ex c x) (wordPair ex c y)) ∧
  (∀ k i : ℕ, wordPair ex c (power H₀ S u m (ξ k) (p^i)) =
    MilnorConvolutionSpec.delta p ((tower p k).map (p^i * ·))) ∧
  (∀ n (x : HH H₀ S n) i j (_ : i+j = n) (v : StableWord p i) (w : StableWord p j),
    (x ≫ coact H₀ H₀) ≫ contract H₀ (a i v) (a j w) =
      (wordPair ex c x (v.val ++ w.val)).val •
        ((eqToIso (congrArg (fun k : ℕ => S k) (show n = j+i by omega)) ≪≫ m j i).hom ≫
          (ρ_ (S j ⊗ S i)).inv ≫ (S j ⊗ S i) ◁ MonObj.one))

def Transport (M : Model p) : Prop :=
  ∃ e : ∀ d, SplitIndex p d ≃ Index p d,
  (∀ d x, (powersOf (e d x).val.1, powersOf (e d x).val.2) = encodePowers p x.val) ∧
  let r := fun x : B p => mon u m ξ τ (deg x) (e _ (idx x))
  (∀ d, Function.Bijective (fun c : Index p d →₀ ZMod p =>
    c.sum fun l s => s.val • mon u m ξ τ d l)) ∧
  (∀ i j, mul H₀ S m (r i) (r j) =
    (M.mul i j).sum fun k s => if h : deg k = deg i + deg j then
      s.val • castGrade S h (r k) else 0) ∧
  (∀ i, r i ≫ coact H₀ H₀ =
    (M.comul i).sum fun z s => if h : deg z.1 + deg z.2 = deg i then
      s.val • pureTensor H₀ S m (r z.1) (r z.2) h else 0)
end

def realized (ι : Family.{0}) (p : ℕ) (A : ∀ n, Action p n) : Prop :=
  ∃ (P : Presentation.{0}) (_ : Preadditive Ho.{0})
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p))),
    letI := P.derived
    letI := P.braiding
    let R := OrthogonalSpec.restrict (EMSpec.HSp h)
    let E := underlying P R
    let D := fun X : CW.{0} => underlying P (suspensionSpectrumOf (ExactSpec.space X))
    ∃ (M : MonObj E) (_ : IsCommMonObj E) (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (a : Words E S p)
      (s : ∀ n : ℕ, underlying P (levelShift n R) ≅ S n ⊗ E)
      (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))
      (t : Join S),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) ∧
      derivedProduct P p h M ∧ Duality E S (field.{0} p) ∧
      (∀ n (X : CW.{0}) (f : BasedMap X.val (EMRepresentSpec.K (field.{0} p) n)),
        e n X (ev ι f) = P.comparison.functor.map (extend X n R f) ≫ (s n).hom) ∧
      (∀ n, ∃ hx : IsObject (EMRepresentSpec.K (ZMod p) n),
        let X : CW.{0} := ⟨EMRepresentSpec.K (ZMod p) n,hx⟩
        ∃ x : H X.val (field.{0} p) n, liftClass (ι (ZMod p) n) x ∧
          ∀ j (v : StableWord p j), ∃ y : H X.val (field.{0} p) (n+j),
            liftClass (stableValue (A n) (ι (ZMod p) n) v) y ∧
            e (n+j) X y = composeOp E (a j v) (e n X x) ≫ (t n j).inv ▷ E) ∧
      presentation E S u m p a ∧
      ∃ (ex : Expansion ι A) (c : CoordinatesOnWords a)
        (ξ : ∀ k, HH E S (xiDeg p k)) (τ : ∀ k, HH E S (tauDeg p k)),
        Normal u m ξ τ ex c ∧ ∃ N : Model p, GeneratorLaws N ∧ Transport u m ξ τ N

def realization : Prop :=
  ThomComoduleSpec.milnorIndices → ThomComoduleSpec.atTwo →
  ∃ ι : Family.{0}, Normalized ι ∧ Represents ι ∧ SuspensionLaw ι ∧ Products ι ∧
    (∀ S : SteenrodSpec.Squares, realized ι 2 (squares S)) ∧
    ∀ p : ℕ, Nat.Prime p → Odd p → ∀ (hp : p ≠ 2)
      (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
        realized ι p (fun n => powers P B n hp)

end IndexGeometry.TOP05.MilnorGradedModelSpec
