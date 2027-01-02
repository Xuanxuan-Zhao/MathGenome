import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Univalence
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.IdToEquiv

namespace PC2D1.FND04.TheoryT.Univalence
open Expr Syntax Judgment LiftT C04_01 C04_02 PathOps D03_01 D03_02 IdToEquiv
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

variable {Γ : Ctx} {a b u : Expr}

theorem substCodes (σ : Nat → Expr) (a b : Expr) :
    subst σ (atCodes a b) = atCodes (subst σ a) (subst σ b) := by
  simp only [atCodes, s_isEquiv, codePath, subId, sU, sCodes, idtoeqv,
    s_lam, sBy, comm01, subVar, liftZero]

theorem firstInst (a : Expr) : inst (atFirst (var 0)) [a] = atFirst a := by
  simp only [inst, atFirst, spi, sU, substCodes, comm01, subVar, liftZero, env0]

theorem secondInst (a b : Expr) :
    inst (atCodes (up 1 a) (var 0)) [b] = atCodes a b := by
  simp only [inst, substCodes, dropOne, subVar, env0]

theorem familyTy (i : M Γ a univ) : Y (univ :: Γ) (atCodes (up 1 a) (var 0)) := by
  have d := univY i
  have x : M (univ :: Γ) (up 1 a) univ := wkM d.1 i
  have y : M (univ :: Γ) (var 0) univ := vz d.1
  exact equivT (idT (univY x) x y) (codesY x y) (same (codes x.1 y.1).1)

theorem specialized (h : M Γ u univalence) (i : M Γ a univ) (j : M Γ b univ) :
    M Γ (specialize u a b) (atCodes a b) := by
  have d := univY i
  have x : M (univ :: Γ) (var 0) univ := vz d.1
  have F : Y (univ :: Γ) (atFirst (var 0)) :=
    relpi (contextOf x) (univY x) (familyTy x)
  have H := ret (relapp (ok d) d F h i) (firstInst a)
  exact ret (relapp (ok d) d (familyTy i) H j) (secondInst a b)

theorem construction : Expected.construction := by
  intro Γ u a b h i j
  have H := specialized (same h) (same i) (same j)
  refine ⟨H.1, ?_⟩
  intro e he
  have P : Y Γ (codePath a b) := idT (univY (same i)) (same i) (same j)
  have E := codesY (same i) (same j)
  have f := same (codes i j).1
  have c := D03_02.center (fibT P E f (same he)) (evalOver P E f H (same he))
  have path := relsnd (ok P) P (famT P E f (same he)) c
  rw [famEval] at path
  exact ⟨(pickT P E f H (same he)).1, path.1⟩

end PC2D1.FND04.TheoryT.Univalence
