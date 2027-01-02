import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MUAdams

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.MUStableBlocksSpec
open MUAdamsSpec TheoriesSpec AdamsSpec TowerSpec TowerSpec.Multiplication
open ThomLevels Sequential
set_option backward.isDefEq.respectTransparency false

variable {P : Presentation.{0}}
def degrees (S : SphereSystem P) : Multiplication.Degrees P :=
  ⟨S.S,S.a,S.universal,S.zero,S.split,S.leftUnit,S.rightUnit,S.assoc⟩

def ringMap (P : TheoriesSpec.Presentation.{0}) (X : Ho.{0}) (B : StableRing P X) :
    AdamsSpec.smash P X X ⟶ X :=
  letI := P.derived
  letI : MonObj X := B
  MonObj.mul

def Realizes {T : Utower} (B : ThomRingSpec.Ring T) (Y : SequentialSpectrum.{0})
    (J : Degrees P) (C : StableRing P ((seq P).obj Y))
    (ι : ∀ j, (seq P ⋙ homotopy j) ≅ stableGroupFunctor j) : Prop :=
  letI := P.derived
  ∀ (n k : ℤ) (r s i j : ℕ)
    (_hr : tailStart (-n)+i = 2*r) (_hs : tailStart (-k)+j = 2*s)
    (h : Y.obj.stage (tailStart (-n)+i) = T.level r)
    (g : Y.obj.stage (tailStart (-k)+j) = T.level s)
    (a : Cube Y (-n) i) (b' : Cube Y (-k) j),
    ∃ (l : ℕ) (_ : tailStart (-(n+k))+l = 2*(r+s))
      (u : Y.obj.stage (tailStart (-(n+k))+l) = T.level (r+s))
      (v : excessDegree (-n)+i+2 + (excessDegree (-k)+j+2) = excessDegree (-(n+k))+l+2)
      (c : Cube Y (-(n+k)) l),
      (∀ x y, levelPoint u c (Fin.append x y ∘ (finCongr v).symm) =
        B.mul r s (levelPoint h a x) (levelPoint g b' y)) ∧
      ∀ (f : J.S (-n) ⟶ (seq P).obj Y) (g' : J.S (-k) ⟶ (seq P).obj Y),
        (homotopy (-n)).map f (J.a _) = (ι _).inv.app Y (value a) →
        (homotopy (-k)).map g' (J.a _) = (ι _).inv.app Y (value b') →
        (homotopy (-(n+k))).map
          ((J.split (-n) (-k) (-(n+k)) (by omega)).hom ≫ (f ⊗ₘ g') ≫ ringMap P _ C)
          (J.a _) = (ι _).inv.app Y (value c)

def realization : Prop :=
  ∀ (T : Utower) (B : ThomRingSpec.Ring T), T.finiteReduction → T.blocks →
    ThomRingSpec.comparison B → ThomRingSpec.swapHomotopy B →
    ∀ d, RankOneSpec.Stage T B d → ∀ Y, interleaves T.level d Y →
    ∀ (P : Presentation.{0}) (S : SphereSystem P),
      ∃ (C : StableRing P ((seq P).obj Y)),
        StableComm P _ C ∧ ∃ ι, Realizes B Y (degrees S) C ι

end IndexGeometry.TOP05.MUStableBlocksSpec
