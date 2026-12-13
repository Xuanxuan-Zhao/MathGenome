import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps

open AlgebraicGeometry CategoryTheory Opposite GeoVolumeTwo
open Specs.SchemeFoundations.RepresentableProjectivePoints
open SchemeFoundations.LineBundleSpecs (HomOn homToSheaf unit AdditiveHomOn)

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.BundleTranspose
set_option backward.isDefEq.respectTransparency false

variable {S X Y : Scheme.{u}}

def LocalSplit {M N : X.Modules} (i : M ⟶ N) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    IsSplitMono ((Scheme.Modules.restrictFunctor U.ι).map i)

def triangle (E : S.Modules) {f : X ⟶ S} {g : Y ⟶ X} {h : Y ⟶ S} (w : g ≫ f = h) :
    (modulePullback h).obj E ≅ (modulePullback g).obj ((modulePullback f).obj E) :=
  (Scheme.Modules.pullbackCongr w.symm).app E ≪≫ (Scheme.Modules.pullbackComp g f).symm.app E

variable (E : S.Modules) (f : X ⟶ S)
  {L K : X.Modules} (q : (modulePullback f).obj (dual E) ⟶ L)
  (i : K ⟶ (modulePullback f).obj E)

def Transpose : Prop :=
  ∃ d : L ≅ dual K,
    ∀ (U : S.Opens) (φ : HomOn E (unit S) U),
      ∃ ψ : HomOn ((modulePullback f).obj E) (unit X) (f ⁻¹ᵁ U),
        (∀ (V : S.Opens) (h : V ≤ U) (s : Γ(E, V)),
          AdditiveHomOn.apply ψ.val (Over.mk (homOfLE (f.preimage_mono h))) (pullSection f s) =
            f.app V (AdditiveHomOn.apply φ.val (Over.mk (homOfLE h)) s)) ∧
        ∃ χ : HomOn K (unit X) (f ⁻¹ᵁ U),
          (∀ (W : Over (f ⁻¹ᵁ U)) (s : Γ(K, W.left)),
            AdditiveHomOn.apply χ.val W s = AdditiveHomOn.apply ψ.val W (i.app W.left s)) ∧
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ q ≫
            (Scheme.Modules.pushforward f).map d.hom).app U
            ((homToSheaf E (unit S)).app (op U) φ) =
              (homToSheaf K (unit X)).app (op _) χ

def finiteDual : Prop :=
  ∀ {S : Scheme.{u}} (E : S.Modules), IsFiniteLocallyFree E → IsFiniteLocallyFree (dual E)

def correspondence : Prop :=
  ∀ {S X : Scheme.{u}} (E : S.Modules), IsFiniteLocallyFree E → ∀ (f : X ⟶ S),
    (∀ (L : LineBundle X) (q : (modulePullback f).obj (dual E) ⟶ L.val), Epi q →
      ∃ (K : LineBundle X) (i : K.val ⟶ (modulePullback f).obj E),
        LocalSplit i ∧ Transpose E f q i) ∧
    (∀ (K : LineBundle X) (i : K.val ⟶ (modulePullback f).obj E), LocalSplit i →
      ∃ (L : LineBundle X) (q : (modulePullback f).obj (dual E) ⟶ L.val),
        Epi q ∧ Transpose E f q i) ∧
    ∀ (L K : LineBundle X) (q : (modulePullback f).obj (dual E) ⟶ L.val)
      (i : K.val ⟶ (modulePullback f).obj E), Epi q → LocalSplit i → Transpose E f q i →
      (∀ (K' : LineBundle X) (j : K'.val ⟶ (modulePullback f).obj E), LocalSplit j →
        (Transpose E f q j ↔ ∃ a : K.val ≅ K'.val, a.hom ≫ j = i)) ∧
      (∀ (L' : LineBundle X) (r : (modulePullback f).obj (dual E) ⟶ L'.val), Epi r →
        (Transpose E f r i ↔ ∃ a : L.val ≅ L'.val, q ≫ a.hom = r)) ∧
      ∀ {Y : Scheme.{u}} (g : Y ⟶ X) (h : Y ⟶ S) (w : g ≫ f = h),
        Epi ((triangle (dual E) w).hom ≫ (modulePullback g).map q) ∧
        LocalSplit ((modulePullback g).map i ≫ (triangle E w).inv) ∧
        Transpose E h ((triangle (dual E) w).hom ≫ (modulePullback g).map q)
          ((modulePullback g).map i ≫ (triangle E w).inv)

end Specs.GeoVolumeTwo.BundleTranspose
