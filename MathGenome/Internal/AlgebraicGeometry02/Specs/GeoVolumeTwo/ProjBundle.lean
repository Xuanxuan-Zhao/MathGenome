import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps

open AlgebraicGeometry CategoryTheory Opposite
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open SchemeFoundations.LineBundleSpecs (HomOn homToSheaf unit AdditiveHomOn)
open GeoVolumeTwo

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.ProjBundle

set_option backward.isDefEq.respectTransparency false
variable {S T X Y : Scheme.{u}}

structure QuotLine (M : X.Modules) where
  L : LineBundle X
  q : M ⟶ L.val
  epi : Epi q

structure SubLine (M : X.Modules) where
  L : LineBundle X
  i : L.val ⟶ M
  split : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    IsSplitMono ((Scheme.Modules.restrictFunctor U.ι).map i)

variable {E : S.Modules} {P R : Over S}

/-- Transport from the structure map to the composite along a triangle. -/
def triangle (E : S.Modules) (g : R ⟶ P) :
    (modulePullback R.hom).obj E ≅
      (modulePullback g.left).obj ((modulePullback P.hom).obj E) :=
  (Scheme.Modules.pullbackCongr (Over.w g).symm).app E ≪≫
    (Scheme.Modules.pullbackComp g.left P.hom).symm.app E

def Classifies (Q : QuotLine ((modulePullback P.hom).obj E)) : Prop :=
  ∀ (R : Over S) (A : QuotLine ((modulePullback R.hom).obj E)),
    ∃! g : R ⟶ P, ∃ e : (modulePullback g.left).obj Q.L.val ≅ A.L.val,
      (triangle E g).hom ≫ (modulePullback g.left).map Q.q ≫ e.hom = A.q

def ClassifiesSub (A : SubLine ((modulePullback P.hom).obj E)) : Prop :=
  ∀ (R : Over S) (B : SubLine ((modulePullback R.hom).obj E)),
    ∃! g : R ⟶ P, ∃ e : (modulePullback g.left).obj A.L.val ≅ B.L.val,
      (modulePullback g.left).map A.i = e.hom ≫ B.i ≫ (triangle E g).hom

def adjoint (Q : QuotLine ((modulePullback P.hom).obj E)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction P.hom).homEquiv _ _ Q.q

abbrev Free (S : Scheme.{u}) (r : ℕ) : S.Modules :=
  SheafOfModules.free (R := S.ringCatSheaf) (ULift.{u} (Fin r))

def basis {r : ℕ} (b : Free S r ≅ E) (i : Fin r) : Γ(E, ⊤) :=
  (E.freeHomEquiv b.hom (ULift.up i)).val (op ⊤)

/-- Local Proj of Sym E. In each frame the symmetric algebra is the polynomial
algebra on that frame. Requiring the same linear map for *every* frame
specifies the transition on overlaps by substitution on degree-one variables. -/
def Charts (Q : QuotLine ((modulePullback P.hom).obj E)) : Prop :=
  (Nonempty (Free S 0 ≅ E) → IsEmpty P.left) ∧
  ∀ (n : ℕ) (b : Free S (n+1) ≅ E) (C : StandardCharts S n),
    ∃ (e : P ≅ projectiveSpace S n) (t : Tuple P.left n)
      (v : Tuple (projectiveSpace S n).left n) (a : t.line.val ≅ Q.L.val),
      IsUniversal C v ∧ IsPulledBack e.hom.left v t ∧
      HasChartCoordinates C t e.hom ∧
      ∀ i, a.hom.app ⊤ (t.sectionAt i) = (adjoint Q).app ⊤ (basis b i)

structure Model (E : S.Modules) where
  space : Over S
  quotient : QuotLine ((modulePullback space.hom).obj E)
  universal : Classifies quotient

def Compatible (M : Model E) (f : T ⟶ S)
    (N : Model ((modulePullback f).obj E)) : Prop :=
  ∃ (g : N.space.left ⟶ M.space.left)
    (h : IsPullback g N.space.hom M.space.hom f)
    (a : (modulePullback g).obj M.quotient.L.val ≅ N.quotient.L.val),
    (Scheme.Modules.pullbackComp N.space.hom f).hom.app E ≫
      (Scheme.Modules.pullbackCongr h.w.symm).hom.app E ≫
      (Scheme.Modules.pullbackComp g M.space.hom).inv.app E ≫
      (modulePullback g).map M.quotient.q ≫ a.hom = N.quotient.q

/-- The universal inclusion for E is the transpose of the universal
quotient for Eᵛ. Test the pairing on local sections of Eᵛ and of E. -/
def Transpose (Q : QuotLine ((modulePullback P.hom).obj (dual E)))
    (A : SubLine ((modulePullback P.hom).obj E)) : Prop :=
  ∃ d : Q.L.val ≅ dual A.L.val,
    ∀ (U : S.Opens) (φ : HomOn E (unit S) U),
      ∃ ψ : HomOn ((modulePullback P.hom).obj E) (unit P.left) (P.hom ⁻¹ᵁ U),
        (∀ (V : S.Opens) (h : V ≤ U) (s : Γ(E, V)),
          AdditiveHomOn.apply ψ.val (Over.mk (homOfLE (P.hom.preimage_mono h))) (pullSection P.hom s) =
            P.hom.app V (AdditiveHomOn.apply φ.val (Over.mk (homOfLE h)) s)) ∧
        ∃ χ : HomOn A.L.val (unit P.left) (P.hom ⁻¹ᵁ U),
          (∀ (W : Over (P.hom ⁻¹ᵁ U)) (s : Γ(A.L.val, W.left)),
            AdditiveHomOn.apply χ.val W s = AdditiveHomOn.apply ψ.val W (A.i.app W.left s)) ∧
          (adjoint Q ≫ (Scheme.Modules.pushforward P.hom).map d.hom).app U
            ((homToSheaf E (unit S)).app (op U) φ) =
              (homToSheaf A.L.val (unit P.left)).app (op _) χ

def existence : Prop :=
  ∀ {S : Scheme.{u}} (E : S.Modules), IsFiniteLocallyFree E → Nonempty (Model E)

def localComparison : Prop :=
  ∀ {S : Scheme.{u}} (E : S.Modules), IsFiniteLocallyFree E →
    ∀ M : Model E, Charts M.quotient

def pushforward : Prop :=
  ∀ {S : Scheme.{u}} (E : S.Modules), IsFiniteLocallyFree E →
    ∀ M : Model E, IsIso (adjoint M.quotient)

def changeBase : Prop :=
  ∀ {S T : Scheme.{u}} (E : S.Modules), IsFiniteLocallyFree E →
    ∀ (M : Model E) (f : T ⟶ S), IsFiniteLocallyFree ((modulePullback f).obj E) ∧
      ∀ N : Model ((modulePullback f).obj E), Compatible M f N

def sublines : Prop :=
  ∀ {S : Scheme.{u}} (E : S.Modules), IsFiniteLocallyFree E →
    IsFiniteLocallyFree (dual E) ∧ ∀ M : Model (dual E),
      ∃ A : SubLine ((modulePullback M.space.hom).obj E),
        Transpose M.quotient A ∧ ClassifiesSub A

end Specs.GeoVolumeTwo.ProjBundle
