import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Linearize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Products

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open P202Specs.ChainLES P202Specs.SingularChains
namespace IndexGeometry.TOP05.EMRepresentSpec
open OrthogonalSpec ProductSpec SmashSpec
universe u
set_option backward.isDefEq.respectTransparency false

abbrev K (A : Type u) [AddCommGroup A] (n : ℕ) := (LinearizeSpec.HB A).level n
abbrev H (X : BasedSpace.{u}) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  Chains.relativeCohomology (pt X) A (n : ℤ)
abbrev Family := ∀ (A : Type u) [AddCommGroup A] (n : ℕ), H (K A n) A n

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {X Y : BasedSpace.{u}} {n : ℕ}

abbrev pullH (f : BasedMap X Y) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  hPull (pointed f) A n

abbrev ev (ι : Family.{u}) (f : BasedMap X (K A n)) := pullH f A n (ι A n)

def Represents (ι : Family.{u}) : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (n : ℕ) (X : BasedSpace.{u}),
    Nonempty (Spaces.basedCells X) →
    ∃ e : Spaces.Classes X (K A n) ≃ H X A n,
      (∀ f, e (CofiberSpec.cls f) = ev ι f) ∧
      (∀ (f g j : BasedMap X (K A n)),
        (∀ x, j x = (show LinearizeSpec.SumAt A (LinearizeSpec.S n).point from f x) + (show LinearizeSpec.SumAt A (LinearizeSpec.S n).point from g x)) →
        ev ι j = ev ι f + ev ι g) ∧
      ∀ (Y : BasedSpace.{u}) (a : BasedMap Y X) (f : BasedMap X (K A n)),
        ev ι (f.comp a) = pullH a A n (e (CofiberSpec.cls f))

abbrev symb (A : Type u) [AddCommGroup A] (n : ℕ) (x : LinearizeSpec.S.{u} n) :=
  LinearizeSpec.symbol A (LinearizeSpec.S n).point x

def Normalized (ι : Family.{u}) : Prop :=
  ∀ (A : Type u) [AddCommGroup A],
    ∃ c : (RC (pt (K A 0)) A).cycles ((0 : ℕ) : ℤ),
      rClass _ A 0 c = ι A 0 ∧ ∀ a : A,
        rVal _ A 0 c (Finsupp.single ((simplexEquiv (K A 0).space 0).symm
          (ContinuousMap.const _ (symb A 0 (ULift.up (unit 0)) a))) 1) = a

def Coefficients (ι : Family.{u}) : Prop :=
  ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] (m : A →ₗ[ℤ] B) (n : ℕ),
    ∃ f : BasedMap (K A n) (K B n),
      (∀ x, f x = Finsupp.mapRange m (map_zero m)
        (show LinearizeSpec.SumAt A (LinearizeSpec.S n).point from x)) ∧
      ∀ (X : BasedSpace.{u}) (g : BasedMap X (K A n))
        (a : (RC (pt X) A).cycles (n : ℤ)), rClass _ A n a = ev ι g →
        ∃ b : (RC (pt X) B).cycles (n : ℤ),
          rVal _ B n b = m.comp (rVal _ A n a) ∧ rClass _ B n b = ev ι (f.comp g)

open OrdinarySpec in
def Suspended (x : H X A n) (y : H (suspension X) A (n+1)) : Prop :=
  let f := BasedMap.id X
  let D := coneSeq f
  ∃ (p : BasedMap (mappingCone f) (suspension X)) (q : D.X₃ ⟶ red (suspension X))
    (k : DegreewiseShortExact (D.op.map (contra A))),
    CofiberSpec.Boundary f p ∧ D.g ≫ q = push p ∧
    IsIso (connecting k (n : ℤ) (n.succ : ℤ) (by simp)) ∧
    IsIso (homologyMap ((contra A).map q.op) (n.succ : ℤ)) ∧
    connecting k (n : ℤ) (n.succ : ℤ) (by simp) x =
      homologyMap ((contra A).map q.op) (n.succ : ℤ) y

abbrev sigma (A : Type u) [AddCommGroup A] (h : IsSpectrum (LinearizeSpec.HB A)) (n : ℕ) :=
  (restrict ⟨LinearizeSpec.HB A,h⟩).obj.structureMap n

def SuspensionLaw (ι : Family.{u}) : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (h : IsSpectrum (LinearizeSpec.HB A)) (n : ℕ),
    Suspended (ι A n) (ev ι (sigma A h n)) ∧
    ∀ (X : BasedSpace.{u}), Nonempty (Spaces.basedCells X) →
      ∀ g : BasedMap X (K A n), Suspended (ev ι g) (ev ι ((sigma A h n).comp (suspMap g)))

def BoundaryLaw (ι : Family.{u}) : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (h : IsSpectrum (LinearizeSpec.HB A)) (n : ℕ)
    (X Y : BasedSpace.{u}), Nonempty (Spaces.basedCells X) → Nonempty (Spaces.basedCells Y) →
    ∀ (f : BasedMap X Y) (p : BasedMap (mappingCone f) (suspension X)),
    CofiberSpec.Boundary f p → ∀ (g : BasedMap X (K A n)) (y : H (suspension X) A (n+1)),
      Suspended (ev ι g) y →
      ev ι (((sigma A h n).comp (suspMap g)).comp p) = pullH p A (n+1) y

open SpaceBridge (smashPoint)
def Products (ι : Family.{u}) : Prop :=
  ∀ (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ),
    ∃ F : BasedMap (smash (K A p) (K B q)) (K C (p+q)),
      (∀ (x : LinearizeSpec.SumAt A (LinearizeSpec.S p).point)
         (y : LinearizeSpec.SumAt B (LinearizeSpec.S q).point),
        F (smashPoint _ _ x y) = x.sum fun i a => y.sum fun j b =>
          symb C (p+q) (ULift.up (directSum i.val.down j.val.down)) (m a b)) ∧
      ∀ (X Y : BasedSpace.{u}), Nonempty (Spaces.basedCells X) → Nonempty (Spaces.basedCells Y) →
      ∀ (f : BasedMap X (K A p)) (g : BasedMap Y (K B q)),
      ∃ (j : BasedMap (smash X Y) (K C (p+q))) (z : Chains.relativeCohomology (fat X Y) C (p+q : ℕ))
        (μ : CrossOp (thick X) (thick Y) A B C p q),
        (∀ x y, j (smashPoint _ _ x y) = F (smashPoint _ _ (f x) (g y))) ∧
        RepresentsCross _ _ m p q μ ∧
        hPull (downProd X Y) C (p+q) z =
          μ (hPull (down X) A p (ev ι f)) (hPull (down Y) B q (ev ι g)) ∧
        hPull (forgetK X Y) C (p+q) z = hPull (collapse X Y) C (p+q) (ev ι j)

def classification : Prop :=
  ∃ ι : Family.{u}, Normalized ι ∧ Represents ι ∧ Coefficients ι ∧
    SuspensionLaw ι ∧ BoundaryLaw ι ∧ Products ι
end IndexGeometry.TOP05.EMRepresentSpec
