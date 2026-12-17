import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueHaar
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ZMod

open MeasureTheory Set
open scoped ENNReal ComplexInnerProductSpace

namespace ComplexShiftLimits.ResidueFourierSpec

open ResidueSpec

noncomputable section

/-- No cap retains the entire local ring. A cap of zero omits the prime. -/
abbrev Depth := Nat.Primes → Option ℕ

def Modulus (d : Depth) :=
  {q : ℕ // q ≠ 0 ∧ ∀ p : Nat.Primes, ∀ e ∈ d p, q.factorization p.val ≤ e}

instance (d : Depth) (q : Modulus d) : NeZero q.val := ⟨q.property.1⟩

instance (q : ℕ) : IsTopologicalAddGroup (ZMod q) := by infer_instance

/-- The simultaneous map to all the permitted cyclic quotients. -/
def residueSystem (d : Depth) : ProfiniteInt →+ (∀ q : Modulus d, ZMod q.val) where
  toFun z q := residue q.val z
  map_zero' := funext fun _ => map_zero _
  map_add' x y := funext fun _ => map_add _ x y

abbrev Residues (d : Depth) := (residueSystem d).range

def project (d : Depth) : ProfiniteInt →+ Residues d := (residueSystem d).rangeRestrict

def finiteResidue {d : Depth} (q : Modulus d) : Residues d →+ ZMod q.val where
  toFun z := z.val q
  map_zero' := rfl
  map_add' _ _ := rfl

instance (d : Depth) : MeasurableSpace (Residues d) := borel _
instance (d : Depth) : BorelSpace (Residues d) := ⟨rfl⟩

def haar (d : Depth) : Measure (Residues d) := residueHaar.map (project d)
def allOnes (d : Depth) : Residues d := project d (diagonal 1)

abbrev LocalFactor (p : Nat.Primes) (e : Option ℕ) : Type :=
  match e with
  | none => OrdinaryV89.PrimeIntegers p
  | some k => ZMod (p.val ^ k)

instance (p : Nat.Primes) (e : Option ℕ) : TopologicalSpace (LocalFactor p e) := by
  cases e <;> unfold LocalFactor <;> infer_instance

instance (p : Nat.Primes) (e : Option ℕ) : AddCommGroup (LocalFactor p e) := by
  cases e <;> unfold LocalFactor <;> infer_instance

def localProject (p : Nat.Primes) (e : Option ℕ) :
    OrdinaryV89.PrimeIntegers p → LocalFactor p e :=
  match e with
  | none => id
  | some k => LocalUniformity.Compatible.residue p.val k

def productModelStatement : Prop :=
  ∀ d : Depth, ∃ e : Residues d ≃+ (∀ p, LocalFactor p (d p)),
    Continuous e ∧ Continuous e.symm ∧
    ∀ z : ProfiniteInt, e (project d z) = fun p => localProject p (d p) (z p)

/-- Retain one prime to all depths and omit all the others. -/
def singleDepth (p : Nat.Primes) : Depth := fun q => if q = p then none else some 0

def profiniteModelStatement : Prop :=
  ∃ e : Residues (fun _ => none) ≃+ ProfiniteInt,
    Continuous e ∧ Continuous e.symm ∧ MeasurePreserving e (haar (fun _ => none)) residueHaar ∧
    ∀ z : ProfiniteInt, e (project (fun _ => none) z) = z

def primeModelStatement : Prop :=
  ∀ p : Nat.Primes, ∃ e : Residues (singleDepth p) ≃+ OrdinaryV89.PrimeIntegers p,
    Continuous e ∧ Continuous e.symm ∧
    MeasurePreserving e (haar (singleDepth p)) (LocalUniformity.Compatible.haar p.val) ∧
    ∀ z : ProfiniteInt, e (project (singleDepth p) z) = z p

/-- Continuous homomorphisms from the additive residue group to the multiplicative circle. -/
abbrev Character (d : Depth) := {χ : AddChar (Residues d) Circle // Continuous χ}

def characterFactorStatement : Prop :=
  ∀ (d : Depth) (χ : Character d), ∃ (q : Modulus d) (ψ : AddChar (ZMod q.val) Circle),
    χ.val = ψ.compAddMonoidHom (finiteResidue q)

def characterOrderStatement : Prop :=
  ∀ (d : Depth) (χ : Character d), ∃ n : ℕ, 0 < n ∧
    ∀ x : Residues d, χ.val x ^ n = 1

def finiteResidueLawsStatement : Prop :=
  ∀ (d : Depth) (q : Modulus d), Function.Surjective (finiteResidue q) ∧
    ∀ a : ZMod q.val, (haar d).map (finiteResidue q) {a} = (q.val : ℝ≥0∞)⁻¹

open Classical in
def finiteOrthogonalityStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (ψ χ : AddChar (ZMod q) Circle),
    (∑ a : ZMod q, (star (ψ a : ℂ)) * (χ a : ℂ)) =
      (if ψ = χ then (q : ℂ) else 0)

def multiplierStatement : Prop :=
  ∀ d : Depth,
    DenseRange (fun n : ℤ => n • allOnes d) ∧
    (∀ (χ : Character d) (x : Residues d),
      χ.val (x + allOnes d) = χ.val (allOnes d) * χ.val x) ∧
    Function.Injective (fun χ : Character d => χ.val (allOnes d))

def fourierBasisStatement : Prop :=
  ∀ d : Depth, Countable (Character d) ∧
    ∃ b : HilbertBasis (Character d) ℂ (Lp ℂ 2 (haar d)),
      (∀ χ : Character d, (b χ : Residues d → ℂ) =ᵐ[haar d]
        fun x => (χ.val x : ℂ)) ∧
      ∀ f : Lp ℂ 2 (haar d), (∑' χ : Character d, ‖⟪b χ, f⟫‖ ^ 2) = ‖f‖ ^ 2

/-- The mean of a function on each finite residue cylinder. -/
def fiberMean {d : Depth} (q : Modulus d) (f : Residues d → ℂ) (a : ZMod q.val) : ℂ :=
  ((haar d).real (finiteResidue q ⁻¹' {a}))⁻¹ •
    ∫ x in finiteResidue q ⁻¹' {a}, f x ∂haar d

def l1ApproximationStatement : Prop :=
  ∀ (d : Depth) (f : Residues d → ℂ), Integrable f (haar d) →
    ∀ ε : ℝ, 0 < ε → ∃ q : Modulus d,
      (∫ x, ‖f x - fiberMean q f (finiteResidue q x)‖ ∂haar d) < ε ∧
      ∀ C : ℝ, (∀ᵐ x ∂haar d, ‖f x‖ ≤ C) →
        ∀ a : ZMod q.val, ‖fiberMean q f a‖ ≤ C

end
end ComplexShiftLimits.ResidueFourierSpec
