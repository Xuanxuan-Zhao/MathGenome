import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationSphere

noncomputable section
namespace IndexGeometry.GEO12.RotationDolbeault
open RotationSphere Equivariant Complex
open scoped ComplexConjugate
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

def radius (z : ℂ) : ℂ := (Real.sqrt (1 + ‖z‖ ^ 2) : ℂ)
def barD (f : ℂ → ℂ) (z : ℂ) := fderiv ℝ f z 1 + I * fderiv ℝ f z I
def holD (f : ℂ → ℂ) (z : ℂ) := fderiv ℝ f z 1 - I * fderiv ℝ f z I

variable (S : RotationSphere.Model)
def src (i : Bool) (s : S.D.sections) (z : ℂ) : Pair :=
  let x := (S.c i).invFun z
  (S.E i).e x (S.D.project x (s.val.val x))
def dst (i : Bool) (s : S.T.sections) (z : ℂ) : Pair :=
  let x := (S.c i).invFun z
  (S.F i).e x (S.T.project x (s.val.val x))

/-- In unit coordinates the holomorphic tautological frame has norm radius.
The volume factor is scale squared. The derivatives include the factor two. -/
def Formula (P : S.D.Op S.T) : Prop :=
  ∀ i s z, dst S i (P s) z =
    (barD (fun w => (src S i s w).1) z / scale z,
     holD (fun w => scale w * radius w * (src S i s w).2) z /
       ((scale z : ℂ)^2 * radius z))

def leading : S.D.Symb S.T := fun x ξ =>
  (Real.sqrt (ξ (Geometry.sharp S.metric x ξ)) : ℂ) • S.symbol x ξ

structure Realizes (P : S.D.Op S.T) : Prop where
  formula : Formula S P
  principal : Psi.Summand.Principal 1 P (leading S)
  elliptic : ∀ x ξ, ξ ≠ 0 → Function.Bijective (leading S x ξ)
  intertwines : ∀ (A : Representation ℂ Circle S.D.sections)
    (B : Representation ℂ Circle S.T.sections), Translates S.a A → Translates S.b B →
    ∀ g s, P (A g s) = B g (P s)
  kernel : ∃ u : S.D.sections, u ≠ 0 ∧ LinearMap.ker P = ℂ ∙ u ∧
    ∀ (A : Representation ℂ Circle S.D.sections), Translates S.a A → ∀ g, A g u = u
  surjective : Function.Surjective P

def Spec.result : Prop := ∀ S : RotationSphere.Model, ∃ P, Realizes S P
end IndexGeometry.GEO12.RotationDolbeault
