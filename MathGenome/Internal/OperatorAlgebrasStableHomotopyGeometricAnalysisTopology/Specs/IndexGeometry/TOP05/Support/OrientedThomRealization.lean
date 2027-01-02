import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomContinuity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Telescope
noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open scoped DirectSum Classical
namespace IndexGeometry.TOP05.OrientedThomRealizationSpec
open ThomSpectra OrientedBasisSpec ThomHomologySpec OrientedCapLayersSpec OrientedThomContinuitySpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open Cohomology OrthogonalSpec
open JointTopology.Bundles.Projective (Lines)
abbrev Cells := ∀ j, IsObject (OrientedCapLayersSpec.finite j)
abbrev Cont := ∀ j, Continuous (JointTopology.Bundles.Projective.inclusion (K := ℂ) (Nat.le_succ j))
def cw (h : Cells) (j : ℕ) : CW.{0} := ⟨_,h j⟩
def inc (b : Cont) (j : ℕ) : BasedMap (OrientedCapLayersSpec.finite j)
    (OrientedCapLayersSpec.finite (j+1)) :=
  TheoriesSpec.plusMap (A := TopCat.of (Lines ℂ j)) (X := TopCat.of (Lines ℂ (j+1)))
    ⟨_,b j⟩

section
variable [MonoidalCategory H] [SymmetricCategory H] {E U V Y Z : H} (r : MonObj E)

def act (f : U ⟶ E ⊗ Y) : E ⊗ U ⟶ E ⊗ Y :=
  E ◁ f ≫ (α_ E E Y).inv ≫ r.mul ▷ Y
end
section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} (S : StageSystem T) {E : H} (r : MonObj E)
abbrev level (W : MU B) (k : ℕ) := Q.obj (W.g k).F.obj
def block (W : MU B) (k l : ℕ) : level W k ⊗ level W l ⟶ level W (k+l) :=
  Functor.LaxMonoidal.μ D (W.g k).F (W.g l).F ≫ Q.map (W.mult k l).choose
inductive Source : Exp → (k : ℕ) → (A P : H) → (A ⟶ level W k) → (A ⟶ P) → Prop
  | unit (v : 𝟙_ H ⟶ level W 0) (hv : v = Functor.LaxMonoidal.ε D ≫ Q.map W.unital.choose) :
      Source 0 0 (𝟙_ H) (𝟙_ H) v (𝟙 _)
  | gen (j : ℕ) (K : CW.{0}) (h : Cells) (b : Cont)
      (D : ConeModel (A := cw h (j+1)) (X := cw h (j+2)) (inc b (j+1)) K)
      (R : Free 0 K.val) (q : (S.U (j+2)).F.obj ⟶ R.F.obj)
      (hq : ∀ z, (show Map _ _ from q).level 0 ((S.U (j+2)).gen z) =
        R.gen (D.fromCone (coneInclusion (inc b (j+1)) z))) :
      Source (Finsupp.single j 1) 1 (Q.obj (S.U (j+2)).F.obj ⊗ G.S (-2)) (Q.obj R.F.obj ⊗ G.S (-2))
        (Q.map (S.u (j+2)) ▷ G.S (-2) ≫ reduce T) (Q.map q ▷ G.S (-2))
  | mul {a c : Exp} {k l : ℕ} {A P A' P' : H}
      {f : A ⟶ level W k} {g : A' ⟶ level W l} {p : A ⟶ P} {q : A' ⟶ P'}
      (hf : Source a k A P f p) (hg : Source c l A' P' g q) :
      Source (a+c) (k+l) (A ⊗ A') (P ⊗ P') ((f ⊗ₘ g) ≫ block W k l) (p ⊗ₘ q)

end
open JointGeometry.Telescope.Specs hiding Presentation
open CategoryTheory.Functor

abbrev J := TelescopeSpec.J.{0}
abbrev K := TelescopeSpec.H.{0}

def evens : J ⥤ ℕ :=
  (show Monotone (fun i : J => 2*i.down) from
    fun _ _ h => Nat.mul_le_mul_left 2 h).functor
def stages (Y : U) (h : Expected.tailStable.{0}) : J ⥤ K :=
  evens ⋙ Functor.ofSequence (fun n => step Y n (h Y))
section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} (W : MU B)

def stageComparison (i : ℕ) :
    L.obj (approximation W.Y (2*i)) ⟶ B.res.functor.obj (level W i) :=
  L.map (freeExtension (2*i) (W.g i).P (W.Y.property _) (W.g i).gen) ≫
    L.map (W.g i).compare ≫ (B.iso.app (W.g i).F.obj).inv

def Canonical {i j : ℕ} (h : i ≤ j) (push : level W i ⟶ level W j) : Prop :=
  ∃ t : Expected.tailStable.{0},
    stageComparison W i ≫ B.res.functor.map push =
      (stages W.Y t).map (homOfLE (show (⟨i⟩ : J) ≤ ⟨j⟩ from h)) ≫ stageComparison W j
end

def calculation : Prop :=
  ∀ [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
    [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
    [D.Braided] (B : Presentation) (G : Grading) (W : MU B) (T : Charts B G W),
    B.coherent → ∀ (E : H) (r : MonObj E), (β_ E E).hom ≫ r.mul = r.mul →
    ∀ (S : StageSystem T) (t : Tables W.A) c, Positive c →
    generators W.A W.R W.coord c t → blocks W.A W.R t →
    (∃ e g, fiberClass W.A W.R W.coord t e g ∧ presentation W.A W.R t W.maps e g) →
    ∀ U, Represented B G E U → ∀ i (hi : 0 < i),
    let V := fun n => pi G (E ⊗ level W i) n
    ∃ (b : Plus (ThomHomologySpec.T W.A i)) (l : ∀ n, U.H (shift i n) (obj b) →+ V n),
      ReducedComparison W.A i U V l ∧
      ∀ k (a : ThomHomologySpec.Mono i k) n (A P : H)
        (f : A ⟶ level W (length a.val)) (p : A ⟶ P),
        Source S a.val (length a.val) A P f p →
        ∀ y : G.S (degree a.val) ⟶ E ⊗ A, IsIso (act r y ≫ E ◁ p) →
        ∀ push, Canonical W a.property.2 push →
        ∀ e : pi G E (n - d k) ≃+ pi G (E ⊗ G.S (degree a.val)) n,
        GeometricColumn W.A i k U V l n (pi G E (n - d k))
          (((G.pi n).map (act r y ≫ E ◁ f ≫ E ◁ push)).hom.comp e.toAddMonoidHom)
          (t i k hi a)

end IndexGeometry.TOP05.OrientedThomRealizationSpec
