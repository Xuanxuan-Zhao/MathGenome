import Mathlib.Analysis.SpecialFunctions.Exponential
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhMonodromy
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

noncomputable section
open CategoryTheory
namespace GeoVolumeTwo.RhOpen
open RH Rh AnalyticD
set_option backward.isDefEq.respectTransparency false

structure Conn extends TorusConnection where
  regular : RegularSingular toGenericConnection

@[ext] structure Arrow (C D : Conn) where
  lin : C.V →ₗ[K] D.V
  integral : ∀ v ∈ C.sections, lin v ∈ D.sections
  horizontal : ∀ v, lin (C.nabla v) = D.nabla (lin v)

instance : Category Conn where
  Hom := Arrow
  id C := ⟨LinearMap.id, fun _ h => h, fun _ => rfl⟩
  comp f g := ⟨g.lin.comp f.lin, fun v h => g.integral _ (f.integral v h),
    fun v => by simp only [LinearMap.comp_apply, f.horizontal, g.horizontal]⟩

/-- In this algebraic frame the connection is d + A dz/z. -/
structure Frame (C : Conn) where
  n : ℕ
  b : Module.Basis (Fin n) K C.V
  lattice : ∀ v, v ∈ C.sections ↔ ∀ i, b.repr v i ∈ LaurentRing
  A : Matrix (Fin n) (Fin n) ℂ
  residue : ∀ j, Z • C.nabla (b j) = ∑ i, algebraMap ℂ K (A i j) • b i

variable {C D : Conn}
abbrev Space (P : Frame C) := ModuleCat.of ℂ (Fin P.n → ℂ)

/-- The fundamental solution at log-coordinate w with initial value I. -/
def flow (P : Frame C) (w : ℂ) := NormedSpace.exp ((-w) • P.A)

def turn (P : Frame C) : Space P ⟶ Space P :=
  ModuleCat.ofHom (flow P (2 * Real.pi * Complex.I)).mulVecLin

def atOne (P : Frame C) (Q : Frame D) (f : C ⟶ D) : Space P ⟶ Space Q :=
  ModuleCat.ofHom (Matrix.mulVecLin (Matrix.of fun i j =>
    RatFunc.eval (RingHom.id ℂ) 1 (Q.b.repr ((Arrow.lin f) (P.b j)) i)))

abbrev ls (L : LocalSystems) : LS := ⟨L.obj,L.property⟩

/-- Horizontal sections in the monodromy description of local systems.
In the log coordinate the initial value v extends as exp(-wA)v.
The stalk identification is natural for evaluation of algebraic maps at 1. -/
structure Horizontal (F : Conn ⥤ LocalSystems) where
  frame : ∀ C, Frame C
  value : ∀ C, Rh.fiber (ls (F.obj C)) ≅ Space (frame C)
  initial : ∀ C, flow (frame C) 0 = 1
  ode : ∀ C w, HasDerivAt (flow (frame C)) (-(frame C).A * flow (frame C) w) w
  transport : ∀ C, ∃ T, Positive (ls (F.obj C)) T ∧
    T.hom ≫ (value C).hom = (value C).hom ≫ turn (frame C)
  natural : ∀ {C D} (f : C ⟶ D),
    (stalk Rh.base).map (F.map f).hom ≫ (value D).hom =
      (value C).hom ≫ atOne (frame C) (frame D) f

end GeoVolumeTwo.RhOpen

namespace Specs.GeoVolumeTwo.RhOpen
open _root_.GeoVolumeTwo.RhOpen GeoVolumeTwo.RH GeoVolumeTwo.AnalyticD

def realization : Prop :=
  ∀ (V : Vec) [FiniteDimensional ℂ V] (T : V ≅ V),
    ∃ (C : Conn) (P : Frame C) (e : Space P ≅ V),
      turn P ≫ e.hom = e.hom ≫ T.hom

def equivalence : Prop :=
  ∃ F : Conn ⥤ LocalSystems, Nonempty (Horizontal F) ∧ F.IsEquivalence

end Specs.GeoVolumeTwo.RhOpen
