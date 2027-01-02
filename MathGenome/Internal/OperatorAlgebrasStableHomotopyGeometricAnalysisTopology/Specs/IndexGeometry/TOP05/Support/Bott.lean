import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleK
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.Complex.Circle

noncomputable section
open OnePoint JointTopology Bundle
open scoped Bundle
namespace IndexGeometry.TOP05.BottSpec

abbrev CP1 := OnePoint ℂ
abbrev S2 := CP1
def projective := OnePoint.equivProjectivization ℂ
def z : C(Circle, ℂ) := ⟨fun w => w.val, continuous_subtype_val⟩

def affine (p : CP1) : ℂ := p.elim 0 id

/-- false is the chart at zero, true the chart at infinity. -/
def domain (i : Bool) : Set CP1 :=
  if i then {((0 : ℂ) : CP1)}ᶜ else {∞}ᶜ

def multiplier (i j : Bool) (p : CP1) : ℂ :=
  if i = j then 1 else if i then (affine p)⁻¹ else affine p

theorem overlap {p : CP1} (h : p ∈ domain false) (k : p ∈ domain true) :
    ContinuousAt affine p ∧ affine p ≠ 0 := by
  cases p using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe x =>
    exact ⟨OnePoint.continuousAt_coe.mpr continuousAt_id,
      fun e => k (congrArg (fun a : ℂ => (a : CP1)) e)⟩

def lineCore : VectorBundleCore ℂ CP1 ℂ Bool where
  baseSet := domain
  isOpen_baseSet i := by cases i <;> exact isOpen_compl_singleton
  indexAt p := p.elim true (fun _ => false)
  mem_baseSet_at p := by
    cases p using OnePoint.rec with
    | infty => exact infty_ne_coe _
    | coe x => exact coe_ne_infty x
  coordChange i j p := multiplier i j p • ContinuousLinearMap.id ℂ ℂ
  continuousOn_coordChange i j := by
    intro p hp
    refine ContinuousWithinAt.smul (f := multiplier i j) ?_ continuousWithinAt_const
    cases i <;> cases j
    · exact continuousWithinAt_const
    · exact (overlap hp.1 hp.2).1.continuousWithinAt
    · exact ((overlap hp.2 hp.1).1.inv₀ (overlap hp.2 hp.1).2).continuousWithinAt
    · exact continuousWithinAt_const
  coordChange_self i p _ v := by simp [multiplier]
  coordChange_comp i j k p h v := by
    cases i <;> cases j <;> cases k <;> simp [multiplier, ← mul_assoc]
    · rw [inv_mul_cancel₀ (overlap h.1.1 h.1.2).2, one_mul]
    · rw [mul_inv_cancel₀ (overlap h.1.2 h.1.1).2, one_mul]

def line : VBundle ℂ CP1 where
  F := ℂ
  E := lineCore.Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℂ ℂ)

def H : PlaneBundle ℂ CP1 where
  rank := ContinuousMap.const CP1 1
  part n := if n = 1 then line.pullback ⟨Subtype.val, continuous_subtype_val⟩
    else VBundle.trivial ℂ _ n
  dimension n := by
    split
    · subst n
      exact Module.finrank_self ℂ
    · change Module.finrank ℂ (Fin n → ℂ) = n
      simp

def beta : BundleKSpec.K0 S2 :=
  BundleKSpec.ofBundle H.dual - BundleKSpec.ofBundle (.trivial ℂ S2 1)

def disk (i : Bool) : Set CP1 :=
  if i then {p | p = ∞ ∨ 1 ≤ ‖affine p‖} else {p | p ≠ ∞ ∧ ‖affine p‖ ≤ 1}

def boundary (i : Bool) (w : Circle) : disk i :=
  ⟨↑(z w), by
    cases i
    · exact ⟨coe_ne_infty _, w.norm_coe.le⟩
    · exact Or.inr w.norm_coe.ge⟩

variable {X : Type*} [TopologicalSpace X] (E : PlaneBundle ℂ X)

abbrev LoopIso := (E.pullback (ContinuousMap.fst : C(X × Circle, X))).Iso
  (E.pullback (ContinuousMap.fst : C(X × Circle, X)))

def normalized (f : LoopIso E) : Prop :=
  ∀ x (v : E.Fiber x), f.hom.linear (x,1) v = v

abbrev DiskIso (D : PlaneBundle ℂ (X × S2)) (i : Bool) :=
  (E.pullback (ContinuousMap.fst : C(X × disk i, X))).Iso
    (D.pullback ⟨fun p : X × disk i => (p.1,p.2.val),
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩)

/-- Bundle described up to isomorphism by its two closed disk charts.
An infinity coordinate v becomes f(v) in the zero chart. -/
def clutched (f : LoopIso E) (D : PlaneBundle ℂ (X × S2)) : Prop :=
  ∃ e₀ : DiskIso E D false, ∃ eInf : DiskIso E D true,
    ∀ x w (v : E.Fiber x),
      eInf.hom.linear (x,boundary true w) v =
        e₀.hom.linear (x,boundary false w) (f.hom.linear (x,w) v)

abbrev Coefficients (n : ℕ) := Fin (n+1) → E.Hom E

variable {E} {n : ℕ}

def polynomial (a : Coefficients E n) (x : X) (w : Circle) : Module.End ℂ (E.Fiber x) :=
  ∑ i, (z w)^i.val • ((a i).linear x : Module.End ℂ (E.Fiber x))

def pencil (a : Coefficients E n) (x : X) (w : Circle) :
    Module.End ℂ (Fin (n+1) → E.Fiber x) :=
  LinearMap.pi fun j => Fin.lastCases
    (∑ i : Fin (n+1), ((a i.rev).linear x).comp (LinearMap.proj i))
    (fun i => LinearMap.proj i.castSucc - z w • LinearMap.proj i.succ) j

end IndexGeometry.TOP05.BottSpec

namespace IndexGeometry.TOP05.BottSpec
universe u
def CP1Type := BundleSpec.signature (@CP1)
def S2Type := BundleSpec.signature (@S2)
def projectiveType := BundleSpec.signature (@projective)
def zType := BundleSpec.signature (@z)
def affineType := BundleSpec.signature (@affine)
def domainType := BundleSpec.signature (@domain)
def multiplierType := BundleSpec.signature (@multiplier)
def lineCoreType := BundleSpec.signature (@lineCore)
def lineType := BundleSpec.signature (@line)
def HType := BundleSpec.signature (@H)
def betaType := BundleSpec.signature (@beta)
def diskType := BundleSpec.signature (@disk)
def boundaryType := BundleSpec.signature (@boundary)
def LoopIsoType := BundleSpec.signature (@LoopIso.{u})
def normalizedType := BundleSpec.signature (@normalized.{u})
def DiskIsoType := BundleSpec.signature (@DiskIso.{u})
def clutchedType := BundleSpec.signature (@clutched.{u})
def CoefficientsType := BundleSpec.signature (@Coefficients.{u})
def polynomialType := BundleSpec.signature (@polynomial.{u})
def pencilType := BundleSpec.signature (@pencil.{u})
end IndexGeometry.TOP05.BottSpec
