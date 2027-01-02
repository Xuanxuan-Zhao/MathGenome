import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Ordinary

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap.Double
open CategoryTheory HomologicalComplex P202Specs.CellularChains
open TOP05.OrdinarySpec (sing)
universe u
open P202Specs.RelativeSingularChains Topology Set
variable (A : Pair.{u})

def seam : Setoid (Bool × A.space) where
  r x y := x.2 = y.2 ∧ (x.1 = y.1 ∨ x.2 ∈ A.subspace)
  iseqv := by
    refine ⟨fun _ => ⟨rfl,.inl rfl⟩,?_,?_⟩
    · rintro x y ⟨e,h⟩
      exact ⟨e.symm,h.imp Eq.symm (fun h => e ▸ h)⟩
    · rintro x y z ⟨e,h⟩ ⟨f,k⟩
      exact ⟨e.trans f,by rcases h with h|h; exact k.imp (h.trans ·) (fun v => e.symm ▸ v); exact .inr h⟩

abbrev base := TopCat.of (Quotient (seam A))

def side (i : Bool) : C(A.space,base A) :=
  ⟨fun x => Quotient.mk (seam A) (i,x), continuous_quotient_mk'.comp
    (continuous_const.prodMk continuous_id)⟩

def fold : C(base A,A.space) :=
  ⟨Quotient.lift Prod.snd (fun _ _ h => h.1),continuous_quot_lift _ continuous_snd⟩

def backPair (P : Pair.{u}) : Pair.{u} := ⟨base P, Set.range (side P false)⟩

def upper (P : Pair.{u}) : P ⟶ backPair P :=
  ⟨TopCat.ofHom (side P true), fun x hx =>
    ⟨x, Quotient.sound (s := seam P) (a := (false,x)) (b := (true,x)) ⟨rfl,.inr hx⟩⟩⟩

def upperSurjectiveSpec : Prop :=
  ∀ n : ℕ, Function.Surjective
    (homologyMap (relativeMap sing (upper (referenceDiskPair.{u} n))) (n : ℤ)).hom

end IndexGeometry.TOP08.CollapseCap.Double
