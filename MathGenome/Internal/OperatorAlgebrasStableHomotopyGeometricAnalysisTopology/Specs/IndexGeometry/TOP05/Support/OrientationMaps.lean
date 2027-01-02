import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomWords
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RightBasis

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.OrientationMapsSpec
open ThomSpectra OrientedBasisSpec ThomHomologySpec OrientedThomWordsSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  (T : Charts B G W) {E : H} (r : MonObj E)

def functional {Y : H} (f : Y ⟶ E) := E ◁ f ≫ r.mul

def RingMap (W : MU B) (f : W.M ⟶ E) : Prop :=
  W.m.one ≫ f = r.one ∧ W.m.mul ≫ f = (f ⊗ₘ f) ≫ r.mul

abbrev Rank (W : MU B) := Q.obj (W.g 1).F.obj
abbrev WordsAt (G : Grading) (E Y : H) := ∀ a : Exp, G.S (degree a) ⟶ E ⊗ Y

def pair {Y U V : H} (u : U ⟶ E ⊗ Y) (v : V ⟶ E ⊗ Y) :=
  (u ⊗ₘ v) ≫ tensorμ E Y E Y ≫ r.mul ▷ (Y ⊗ Y)

def Tests (G : Grading) (W : MU B) (z : WordsAt G E W.M) : Prop :=
  Nonempty (IsColimit (Cofan.mk (E ⊗ W.M)
    (fun a => E ◁ z a ≫ (α_ _ _ _).inv ≫ r.mul ▷ W.M))) ∧
  Function.Bijective (fun f : W.M ⟶ E => fun a => z a ≫ functional r f) ∧
  Function.Injective (fun f : W.M ⊗ W.M ⟶ E =>
    fun a c => pair r (z a) (z c) ≫ functional r f) ∧
  ∀ f : W.M ⟶ E,
    (W.m.one ≫ f = r.one ↔ z 0 ≫ functional r f =
      eqToHom (congrArg G.S (show degree 0 = 0 by simp [degree,d,weight])) ≫ G.zero.hom ≫ r.one) ∧
    (W.m.mul ≫ f = (f ⊗ₘ f) ≫ r.mul ↔
      ∀ a c, pair r (z a) (z c) ≫ functional r (W.m.mul ≫ f) =
        ((z a ≫ functional r f) ⊗ₘ (z c ≫ functional r f)) ≫ r.mul)

/-- Reduced series in the coordinate x, read on the desuspended duals of
x^(i+1). Coefficients are in the indicated homotopy degrees. -/
def coeff (b : ∀ i, pi G (E ⊗ X T) (d i)) {Y : H} (f : E ⊗ Rank W ⟶ Y)
    (i : ℕ) : G.S (d i) ⟶ Y :=
  G.rep _ _ (lower T (reduce T) i (b (i+1))) ≫ f

/-- The two orientations induced by adjoining the opposite unit.
Read both in the x-coordinate by extending along the left E-action. -/
def TwoOrientations (x : Rank W ⟶ E) (b : ∀ i, pi G (E ⊗ X T) (d i))
    (z : WordsAt G E W.M) : Prop :=
  letI := r
  letI := W.m
  let l := x ≫ (ρ_ E).inv ≫ E ◁ W.m.one
  let u := W.a 1 ≫ (λ_ W.M).inv ≫ r.one ▷ W.M
  let series := fun y : Rank W ⟶ E ⊗ W.M =>
    coeff T b (E ◁ y ≫ (α_ E E W.M).inv ≫ r.mul ▷ W.M)
  Normalized T (inferInstance : MonObj (E ⊗ W.M)) l ∧
  Normalized T (inferInstance : MonObj (E ⊗ W.M)) u ∧
  Function.Injective series ∧
  series l 0 = z 0 ∧ (∀ j, series l (j+1) = G.rep _ _ 0) ∧
  series u 0 = z 0 ∧ (∀ j, HEq (series u (j+1)) (z (Finsupp.single j 1)))

def Classification (W : MU B) (T : Charts B G W) : Prop :=
  Normalized T W.m (W.a 1) ∧
  ∀ (E : H) (r : MonObj E), (β_ E E).hom ≫ r.mul = r.mul →
  (∀ f, RingMap r W f → Normalized T r (W.a 1 ≫ f)) ∧
  ∀ x, Normalized T r x →
    (∃! f : W.M ⟶ E, RingMap r W f ∧ W.a 1 ≫ f = x) ∧
    ∃ b : ∀ i, pi G (E ⊗ X T) (d i), DualPowers T r x b ∧
      (∀ n, BasisAt (G := G) r d (X T) b n) ∧
      Function.Injective (fun y : Rank W ⟶ E => coeff T b (functional r y)) ∧
      coeff T b (functional r x) 0 = G.zero.hom ≫ r.one ∧
      (∀ j, coeff T b (functional r x) (j+1) = G.rep _ E 0) ∧
      ∃ z : ∀ a, pi G (E ⊗ W.M) (degree a),
        Words (G := G) r W (fun j => lower T (reduce T ≫ W.a 1) (j+1) (b (j+2))) z ∧
        (∀ n, BasisAt (G := G) r degree W.M z n) ∧
        Tests r G W (fun a => G.rep _ _ (z a)) ∧
        TwoOrientations T r x b (fun a => G.rep _ _ (z a)) ∧
        coeff T b (E ◁ W.a 1) 0 = G.rep _ _ (z 0) ∧
        (∀ j, HEq (coeff T b (E ◁ W.a 1) (j+1)) (G.rep _ _ (z (Finsupp.single j 1)))) ∧
        ∀ f, RingMap r W f → (W.a 1 ≫ f = x ↔
          ∀ j, coeff T b (E ◁ W.a 1) (j+1) ≫ functional r f = G.rep _ E 0)

def result : Prop :=
  ∀ [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
    [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
    [D.Braided] (B : Presentation) (G : Grading) (W : MU B) (T : Charts B G W),
    B.coherent → Classification W T
end IndexGeometry.TOP05.OrientationMapsSpec
