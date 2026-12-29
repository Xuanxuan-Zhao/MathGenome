import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.StrictGenerators
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.UniformColumns
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MinorSupport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TaylorRelations

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filter Topology
open scoped TensorProduct
universe u
namespace JointExpansions.AN19.GoodSpec
open AnalyticSpec OperatorSpec FiltrationSpec StrictSpec Columns MinorSpec
attribute [local instance] holomorphicCommRing
set_option maxHeartbeats 1000000
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {n r m : ℕ} (e : coordinateChart A n) {U : Opens X}

/-- Representatives of homogeneous classes in a shifted free module. -/
def represents (d : Fin r → ℤ) (k : ℤ) (P : Vec O U r)
    (b : Fin r → polynomialOn O n U) : Prop :=
  ∀ i, P i ∈ filtration O U (k-d i) ∧
    (∀ α ∈ (b i).support, (∑ j, (α j : ℤ)) = k-d i) ∧
    ∀ p : ℕ, k-d i = p → ∀ (y : U) ζ,
      MvPolynomial.eval ζ (specializePolynomial O y (b i)) = SymbolSpec.symbol O e p (P i) y ζ

def centerAt (x : X) (E : holomorphicGerms O x ≃+* Rn n) : Prop :=
  ∀ (V : Opens X) (hx : x ∈ V) (s : Scalars O.ring V) (g : Cn n → ℂ),
    (∀ᶠ y in 𝓝 x, ∀ hy : y ∈ V, O.eval V s ⟨y,hy⟩ = g (e.val y)) →
    (E (TopCat.Presheaf.germ O.ring.obj V x hx s)).val =
      (fun z => g (z + e.val x) : Germ (𝓝 (0 : Cn n)) ℂ)

def atBase {x : X} (E : holomorphicGerms O x ≃+* Rn n) (h : x ∈ U) :
    polynomialOn O n U →+* Symbols n :=
  MvPolynomial.map (E.toRingHom.comp (TopCat.Presheaf.germ O.ring.obj U x h).hom)

def supportTest (D : Matrix (Fin r) (Fin m) (Symbols n)) : Prop :=
  ∀ z : Cn n, letI := (extend z).toAlgebra
              (Subsingleton (Coker (D.map (extend z))) ↔ fullMinor (D.map (atCovector z))) ∧
              (Subsingleton (Rn (n+n) ⊗[Symbols n] Coker D) ↔ fullMinor (D.map (atCovector z))) ∧
              (Nontrivial (Rn (n+n) ⊗[Symbols n] Coker D) ↔
                ∀ a ∈ Module.annihilator (Symbols n) (Coker D), atCovector z a = 0)

/-- The free generators live on U. A single matrix of relations on V presents
the graded stalks. Every homogeneous input has a lift and its class in the
cokernel is zero exactly when its image in M drops a degree. -/
def goodSupportType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    (M : Modules (operatorSheaf O)), coherent M →
    ∀ (F : Pieces O M) (B : Opens X), goodOn O F B →
    ∀ {n : ℕ} (e : coordinateChart A n) (x : X), x ∈ B → x ∈ chartDomain e →
    ∃ (U : Opens X), x ∈ U ∧ U ≤ B ∧
    ∃ (r : ℕ) (d : Fin r → ℤ) (s : Fin r → Sections M U),
      generatesGraded O F d s ∧ strict O M F d s ∧ gradedKernel O M F d s ∧
    ∃ (V : Opens X) (l : V ≤ U), x ∈ V ∧ V ≤ chartDomain e ∧
    ∃ (m : ℕ) (q : Fin m → ℤ) (c : Fin m → Vec O V r)
      (a : Fin m → Fin r → polynomialOn O n V),
      (∀ j, c j ∈ FourVolumes.AN05.relations M s l ∧ represents O e d (q j) (c j) (a j)) ∧
      ∀ (y : X) (hy : y ∈ V), ∃ E : holomorphicGerms O y ≃+* Rn n, centerAt O e y E ∧
      let D := Matrix.of fun i j => atBase O E hy (a j i)
      supportTest D ∧
      (∀ (k : ℤ) (v : Fin r → Symbols n), (∀ i, TaylorSpec.Hom (k-d i) (v i)) →
        ∃ (W : Opens X), W ≤ V ∧ ∃ (hw : y ∈ W) (P : Vec O W r) (b : Fin r → polynomialOn O n W),
          represents O e d k P b ∧ ∀ i, atBase O E hw (b i) = v i) ∧
      ∀ (W : Opens X) (w : W ≤ V) (hw : y ∈ W) (k : ℤ)
        (P : Vec O W r) (b : Fin r → polynomialOn O n W), represents O e d k P b →
        (inPieceAt O F ⟨y,hw⟩ (k-1) (familyMap M s (w.trans l) P) ↔
          (fun i => atBase O E hw (b i)) ∈ LinearMap.range D.mulVecLin)

end JointExpansions.AN19.GoodSpec
