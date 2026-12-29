import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DivisorResolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SolutionComplex
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.Sheaves.Functors

noncomputable section
universe u
namespace JointExpansions.AN19.DivisorSol
open CategoryTheory CategoryTheory.Limits TopologicalSpace FourVolumes.AN05
open AnalyticSpec OperatorSpec JetSpec SheafSpec SolutionSpec
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Exact normal column in coordinates centered at a point of Y. -/
def normalColumn : Prop :=
  ∀ n : ℕ, Function.Injective (fun a : Rn (n+1) => a * coordinateGerm (0 : Fin (n+1))) ∧
    ∃ r : Rn (n+1) →+* Rn n, Function.Surjective r ∧
      (∀ (a : Rn (n+1)) (f : Cn (n+1) → ℂ),
        (f : Filter.Germ (nhds (0 : Cn (n+1))) ℂ) = a.val →
        (r a).val = (fun w : Cn n => f (Fin.cons 0 w) : Filter.Germ (nhds (0 : Cn n)) ℂ)) ∧
      ∀ a, r a = 0 ↔ ∃ b, a = b * coordinateGerm (0 : Fin (n+1))

variable {X : TopCat.{u}} {R : Rings X} {U : Opens X}

abbrev subspace (U : Opens X) := (Opens.toTopCat X).obj U

def right (R : Rings X) (U : Opens X) (p : Scalars R U) :
    SheafOfModules.unit (ringOn R U) ⟶ SheafOfModules.unit (ringOn R U) :=
  let j (V : Opens (subspace U)) : U.isOpenEmbedding.functor.obj V ⟶ U :=
    homOfLE (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  (SheafOfModules.unitHomEquiv _).symm (PresheafOfModules.sectionsMk
    (fun V => R.obj.map (j V.unop).op p) (by
      intro V W i
      change R.obj.map (U.isOpenEmbedding.functor.map i.unop).op
        (R.obj.map (j V.unop).op p) = R.obj.map (j W.unop).op p
      rw [← ConcreteCategory.comp_apply, ← R.obj.map_comp]
      congr 2))

variable {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {n : ℕ} (e : coordinateChart A (n+1))

def quotient (U : Opens X) (Z : filtration O U 0) (P : Fin n → filtration O U 1) :
    Modules (ringOn (operatorSheaf O) U) :=
  cokernel (Sigma.desc (fun i : ULift.{u} (Fin (n+1)) =>
    right (operatorSheaf O) U (Fin.cases Z.val (fun j => (P j).val) i.down)))

abbrev locus (U : Opens X) := {x : U // e.val x.val 0 = 0}

attribute [local instance] SolutionSpec.vecFiltered
set_option synthInstance.maxHeartbeats 50000
def supported (U : Opens X) : VectorSheaf (subspace U) :=
  let Y := TopCat.of (locus e U)
  let i : Y ⟶ subspace U := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  (TopCat.Sheaf.pushforward (ModuleCat.{u} ℂ) i).obj
    ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} ℂ)).obj
      (ModuleCat.of ℂ (ULift.{u} ℂ)))

def expected : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : coordinateChart A (n+1)) (U : Opens X), U ≤ chartDomain e →
    ∀ (z : Scalars O.ring U) (Z : filtration O U 0) (P : Fin n → filtration O U 1),
      (∀ x : U, O.eval U z x = e.val x.val 0) →
      (∀ x : U, Z.val.val x = AddMonoid.End.mulLeft
        (TopCat.Presheaf.germ O.ring.obj U x.val x.property z)) →
      (∀ j, ∃ a : Coefficients O (n+1) 1 U, Normal O e (P j).val.val a ∧
        ∀ α, a α = if α.val = Pi.single j.succ 1 then 1 else 0) →
      ∀ (T : Target O) (I : InjectiveResolution ((restrictModules (operatorSheaf O) U).obj T.obj)),
        ∃ (K : CochainComplex (VectorSheaf (subspace U)) ℕ)
          (a : derived (scalarsOn T.scalars U) (quotient O U Z P) I ⟶ K)
          (b : (HomologicalComplex.single _ up 1).obj (supported e U) ⟶ K),
          QuasiIso a ∧ QuasiIso b

end JointExpansions.AN19.DivisorSol
