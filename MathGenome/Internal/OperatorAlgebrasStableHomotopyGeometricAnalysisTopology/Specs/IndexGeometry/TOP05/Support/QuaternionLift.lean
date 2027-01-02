import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealSymbol
import Mathlib.Topology.Covering.Basic

noncomputable section
namespace IndexGeometry.TOP05.QuaternionLiftSpec
open RealSymbolSpec RealSpec RealGluingSpec
open scoped Quaternion ComplexConjugate

def vol (v : Spinor) := bOp 1 (bOp ⟨0,1,0,0⟩ (bOp ⟨0,0,1,0⟩ (bOp ⟨0,0,0,1⟩ v)))

/-- Even words, including the empty word. -/
inductive EvenWord {X : Type} (g : A → X → X) : (X → X) → Prop
| nil : EvenWord g id
| pair (u v : A) {f} : EvenWord g f → EvenWord g (g u ∘ g v ∘ f)

/-- Line reflections are negatives of hyperplane reflections in four
dimensions. Even products thus give the same rotation group. -/
def refl (x : A) (y : ℍ) := x.val * star y * x.val
abbrev Rot := {f // EvenWord refl f}
abbrev Spin := {f // EvenWord (fun x => bOp x.val) f}

def Cover (π : Spin → Rot) : Prop :=
  IsCoveringMap π ∧ Function.Surjective π ∧
  (∀ u v, π u = π v ↔ v.val = u.val ∨ v.val = -u.val) ∧
  (∀ u : Spin, ∃ v : Spin, v.val = -u.val ∧ v ≠ u) ∧
  ∀ u y v, u.val (bOp y v) = bOp ((π u).val y) (u.val v)

def Lift (π : Spin → Rot) (U : A → Spin) (δ : ℂ) : Prop :=
  Continuous U ∧ (δ = 1 ∨ δ = -1) ∧
  (∀ s y, (π (U s)).val y = s.val * y) ∧
  ∀ s v, (U (antipodal.act s)).val v = δ • vol ((U s).val v)

def τ (δ : ℂ) (v : Spinor) := δ • vol (κ v)
def Laws (U : A → Spin) (δ : ℂ) : Prop :=
  (∀ v, vol (vol v) = v ∧ κ (vol v) = vol (κ v) ∧ parity (vol v) = vol (parity v) ∧
    τ δ (τ δ v) = v ∧ parity (τ δ v) = τ δ (parity v)) ∧
  (∀ c v w, τ δ (c • v + w) = (conj (c : ℂ)) • τ δ v + τ δ w) ∧
  (∀ x y v, vol (a x v) = a x (vol v) ∧ vol (bOp y v) = -bOp y (vol v) ∧
    τ δ (D x y v) = D x y (τ δ v)) ∧
  ∀ s x y v, (U s).val (D x y v) = D x (s.val * y) ((U s).val v) ∧
    (U (antipodal.act s)).val (τ δ v) = κ ((U s).val v)

abbrev Ball := {p : ℍ × ℍ // ‖p.1‖^2 + ‖p.2‖^2 ≤ 1}
def rim : Locus (fixed Ball) where
  set := {p | ‖p.val.1‖^2 + ‖p.val.2‖^2 = 1}
  closed := isClosed_eq (by fun_prop) continuous_const
  inv _ h := h

def rimA : Locus (times antipodal (fixed Ball)) where
  set := Prod.snd ⁻¹' rim.set
  closed := rim.closed.preimage continuous_snd
  inv _ h := h

def proj : Map (times antipodal (fixed Ball)) (fixed Ball) :=
  ⟨⟨Prod.snd,continuous_snd⟩,fun _ => rfl⟩

/-- Constant parity bundles in the given global frames. -/
structure Frame {X : Type} [TopologicalSpace X] {t : Action X}
    (E : RealBundle t) (odd : Bool) (r : Spinor → Spinor) where
  read : ∀ x, E.F x →ₗ[ℂ] Spinor
  inj : ∀ x, Function.Injective (read x)
  image : ∀ x v, v ∈ Set.range (read x) ↔ parity v = RealSymbolSpec.sign odd • v
  real : ∀ x v, read _ (E.lift x v) = r (read x v)
  global : ∀ i, E.U i = Set.univ
  const : ∀ i x v, read x (E.put i x v) = read i v

/-- S⁸ is D⁸/∂D⁸. The Real action on the base is trivial.
Both maps of triples are specified in global parity frames. -/
def Clutch (U : A → Spin) (δ : ℂ) (d : K rim) : Prop :=
  ∃ (C : Classification rim) (T : Triple rim) (B : Triple rimA)
    (e : Frame T.E false (τ δ)) (f : Frame T.F true (τ δ))
    (g : Frame B.E false κ) (h : Frame B.F true κ)
    (l : Iso (pull T.E proj) B.E) (r : Iso (pull T.F proj) B.F),
    C.cl T = d ∧
    (∀ p v, f.read p.val (T.a.e p v) = D p.val.val.1 p.val.val.2 (e.read p.val v)) ∧
    (∀ p v, h.read p.val (B.a.e p v) =
      D p.val.2.val.1 (p.val.1.val * p.val.2.val.2) (g.read p.val v)) ∧
    (∀ p v, g.read p (l.e p v) = (U p.1).val (e.read p.2 v)) ∧
    (∀ p v, h.read p (r.e p v) = (U p.1).val (f.read p.2 v)) ∧
    ∀ (p : rimA.set) v, r.e p.val (T.a.e ⟨p.val.2,p.property⟩ v) = B.a.e p (l.e p.val v)

def result : Prop :=
  ∃ π U δ d, Cover π ∧ Lift π U δ ∧ Laws U δ ∧ Clutch U δ d

end IndexGeometry.TOP05.QuaternionLiftSpec
