import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AnalyticData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OPERATIONS

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 FourVolumes.AN05.Operations
universe u
namespace JointExpansions.AN19.KernelSpec
variable {Y : TopCat.{u}} {R : Rings Y} {U V : Opens Y} {r s m : ℕ}

/-- The kernel sheaf in coordinates, on any subopen. -/
def solutions (a : Fin r → Vec R U s) (h : V ≤ U) :=
  LinearMap.ker (mix a h)

/-- Germwise generation expressed by shrinking representatives. -/
def spansAt (a : Fin r → Vec R U s) (h : V ≤ U)
    (b : Fin m → Vec R V r) (x : Y) : Prop :=
  ∀ (W : Opens Y) (k : W ≤ V) (t : Vec R W r), t ∈ solutions a (k.trans h) →
    x ∈ W → ∃ (T : Opens Y) (l : T ≤ W), x ∈ T ∧
      ∃ c, mix b (l.trans k) c = restrictTuple R l t

def finiteKernel (a : Fin r → Vec R U s) : Prop :=
  ∀ x ∈ U, ∃ (V : Opens Y) (h : V ≤ U), x ∈ V ∧ ∃ p, ∃ b : Fin p → Vec R V r,
    (∀ j, b j ∈ solutions a h) ∧ ∀ y ∈ V, spansAt a h b y

/-- AN05 coherence in submodule coordinates. Relations in the kernel
are precisely relations in the ambient tuple module. -/
def coherentKernel (a : Fin r → Vec R U s) : Prop :=
  finiteKernel a ∧ ∀ (V : Opens Y) (h : V ≤ U) (p : ℕ) (b : Fin p → Vec R V r),
    (∀ j, b j ∈ solutions a h) → finiteKernel b

def persists (a : Fin r → Vec R U s) : Prop :=
  ∀ (V : Opens Y) (h : V ≤ U) (p : ℕ) (b : Fin p → Vec R V r),
    (∀ j, b j ∈ solutions a h) → ∀ x ∈ V, spansAt a h b x →
      ∃ W : Opens Y, W ≤ V ∧ x ∈ W ∧ ∀ y ∈ W, spansAt a h b y

open AnalyticSpec
variable {X : TopCat.{u}} {A : ComplexAtlas X} {d n : ℕ}
abbrev ambient (k : ℕ) := TopCat.of (Cn k)
def base (z : Cn (d+n)) : Cn d := fun i => z (Fin.castAdd n i)
def fiber (z : Cn (d+n)) : Cn n := fun i => z (Fin.natAdd d i)

def cylinder (e : coordinateChart A d) (n : ℕ) : Opens (ambient (d+n)) :=
  ⟨(@base d n) ⁻¹' e.val.target, e.val.open_target.preimage
    (show Continuous (@base d n) by unfold base; fun_prop)⟩

def point (e : coordinateChart A d) (z : cylinder e n) : chartDomain e :=
  ⟨e.val.symm (base z.val), e.val.map_target z.property⟩

def analyticKernelType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {d n r s : ℕ} (e : coordinateChart A d)
    (src : Fin r → ℤ) (tgt : Fin s → ℤ)
    (a : Matrix (Fin s) (Fin r) ↥(symbolRing O n (chartDomain e))),
    degreePreservingMatrix O src tgt a →
    ∃ B : ComplexAtlas (ambient (d+n)),
      OpenPartialHomeomorph.refl (Cn (d+n)) ∈ B.charts (d+n) ∧
      ∀ H : HolomorphicRingSheaf B,
      ∃ b : Fin r → Vec H.ring (cylinder e n) s,
        (∀ j i z, H.eval _ (b j i) z =
          evaluateSymbol ((a i j).val (point e z)) (fiber z.val)) ∧
        coherentKernel b ∧ persists b

end JointExpansions.AN19.KernelSpec
