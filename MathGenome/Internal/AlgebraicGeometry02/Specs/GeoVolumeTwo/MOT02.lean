import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOT01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiAction

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.MOT02
open MotCorr MOT01 Betti.Action Betti.Comparison
variable (P : Products ℂ) (D : ∀ X, Data X) (F : Maps) (R : RingData)
variable {C : Operations ℂ}

abbrev proj (A : Motive C) (j : ℤ) :=
  act P D F R A.variety A.variety j A.twist A.twist A.p

abbrev image (A : Motive C) (j : ℤ) := LinearMap.range (proj P D F R A j)

def ExtensionToMotives (C : Operations ℂ) : Prop :=
  (∀ (A : Motive C) j u, proj P D F R A j (proj P D F R A j u) = proj P D F R A j u) ∧
  (∀ (A : Motive C) j, A.p = C.trans (ident A.variety) A.twist →
    ∃ e : image P D F R A j ≃ₗ[ℚ] grade A.variety j A.twist, ∀ u, e u = u.val) ∧
  ∃ map : ∀ (A B : Motive C) (j : ℤ), Hom A B →
      (image P D F R A j →ₗ[ℚ] image P D F R B j),
    (∀ A B j f u, (map A B j f u).val =
      act P D F R A.variety B.variety j A.twist B.twist f.val u.val) ∧
    (∀ A j, map A A j ⟨A.p,A.idem,A.idem⟩ = LinearMap.id) ∧
    ∀ A B E j (f : Hom A B) (g : Hom B E) (h : Hom A E),
      h.val = C.comp f.val g.val → map A E j h = (map B E j g).comp (map A B j f)

def PointGrades : Prop :=
  ∀ h d (m j : ℤ), let S := pt ℂ h d
    (j = -2*m → Nonempty (grade S j m ≃ₗ[ℚ] ℚ)) ∧
    (j ≠ -2*m → Subsingleton (grade S j m))

/-- The three projectors split the full cohomology grade by grade.
The first and last factors use the actual Chow retractions and sections. -/
def CurveGrades (C : Operations ℂ) : Prop :=
  ∀ h d, let S := pt ℂ h d
    ∀ (X : Obj), X.dim = 1 → GeometricallyConnected X.p → ∀ (c : Mor S X),
    let p : Mor X S := ⟨X.p, Category.comp_id _⟩
    ∀ (s : Arrow X S 0 (-1)) (t : Arrow S X (-1) 0),
    Decomposition C (C.trans c 0) (C.trans p 0) s t →
    let e := C.trans (ident X) 0 - C.comp (C.trans c 0) (C.trans p 0) - C.comp s t
    ∀ j : ℤ, let E := act P D F R X X j 0 0 e
      (∃ L : grade X j 0 ≃ₗ[ℚ] grade S j 0 × LinearMap.range E × grade S j (-1),
        (∀ u, (L u).1 = act P D F R X S j 0 0 (C.trans c 0) u ∧
          (L u).2.1.val = E u ∧ (L u).2.2 = act P D F R X S j 0 (-1) s u) ∧
        ∀ a b z, L.symm (a,b,z) =
          act P D F R S X j 0 0 (C.trans p 0) a + b.val + act P D F R S X j (-1) 0 t z) ∧
      (j = 1 → E = LinearMap.id) ∧ (j ≠ 1 → E = 0)

def statement : Prop :=
  ∃ (M : MotProduct.Family.{0}) (P : Products ℂ) (C : Operations ℂ)
    (D : ∀ X, Data X) (F : Maps) (R : RingData),
    Good M ∧ Formula C P M ∧ GraphFormula C ∧ MotCorr.Laws C ∧ Completion C ∧ Curves C ∧
    Betti.Action.Laws P C D F R ∧ ExtensionToMotives P D F R C ∧ PointGrades ∧
    CurveGrades P D F R C
end GeoVolumeTwo.MOT02
