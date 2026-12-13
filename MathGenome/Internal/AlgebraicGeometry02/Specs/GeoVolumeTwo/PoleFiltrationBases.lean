import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.PoleFiltrationBases
variable {B X : Scheme.{u}}

abbrev res {M : X.Modules} (V : X.Opens) (s : Γ(M,⊤)) : Γ(M,V) :=
  restrictSection (homOfLE le_top) s

def basisOver (p : X ⟶ B) {M : X.Modules} {n : ℕ} (v : Fin n → Γ(M,⊤)) :=
  Function.Bijective (fun c : Fin n → Γ(B,⊤) => ∑ i, p.appTop (c i) • v i)

abbrev Powers (L : X.Modules) :=
  (V : X.Opens) → Γ(L,V) → (n : ℕ) → Γ(tensorPower L n,V)

abbrev Products (L : X.Modules) :=
  (i j : ℕ) → Γ(tensorPower L i,⊤) → Γ(tensorPower L j,⊤) → Γ(tensorPower L (i+j),⊤)

abbrev step {L : X.Modules} (z : Γ(L,⊤)) (n : ℕ)
    (s : Γ(tensorPower L n,⊤)) : Γ(tensorPower L (n+1),⊤) :=
  tensorSection _ L ⊤ s z

def orderedBases : Prop :=
  ∀ {X B : Scheme.{u}} (p : X ⟶ B) (o : B ⟶ X), o ≫ p = 𝟙 B →
  ∀ (L : X.Modules), IsLineBundle L →
  ∀ (z : Γ(L,⊤)) (P : Powers L) (mul : Products L),
  (∀ V e, P V e 0 = (1 : Γ(X,V))) →
  (∀ V e n, P V e (n+1) = tensorSection _ L V (P V e n) e) →
  (∀ V e n, res V (P ⊤ e n) = P V (res V e) n) →
  (∀ i j s t (V : X.Opens) (e : Γ(L,V)), IsIso (sectionMap e) →
    ∀ c d : Γ(X,V), res V s = c • P V e i → res V t = d • P V e j →
      res V (mul i j s t) = (c*d) • P V e (i+j)) →
  Function.Bijective (fun a : Γ(B,⊤) => p.appTop a • P ⊤ z 1) →
  (∀ n : ℕ, 1 ≤ n → n ≤ 5 → Function.Injective (step z n) ∧
    ∀ t, (∃ s, step z n s = t) ↔ pullSection o t = 0) →
  ∀ (x : Γ(tensorPower L 2,⊤)) (y : Γ(tensorPower L 3,⊤))
    (V : X.Opens) (e : Γ(L,V)), IsIso (sectionMap e) →
  ∀ a b : Γ(X,V), res V x = a • P V e 2 → res V y = b • P V e 3 →
  ∀ h : ⊤ ≤ o ⁻¹ᵁ V, o.appLE V ⊤ h a = 1 → o.appLE V ⊤ h b = 1 →
  ∃ (v : Fin 3 → Γ(tensorPower L 3,⊤)) (w : Fin 6 → Γ(tensorPower L 6,⊤)),
    v 0 = P ⊤ z 3 ∧ v 2 = y ∧ basisOver p v ∧ basisOver p w ∧
    ∀ W : X.Opens, IsIso (sectionMap (res W z)) →
    ∃ r t : Γ(X,W), res W x = r • P W (res W z) 2 ∧ res W y = t • P W (res W z) 3 ∧
      (∀ i, res W (v i) = ![1,r,t] i • P W (res W z) 3) ∧
      (∀ i, res W (w i) = ![1,r,t,r^2,r*t,r^3] i • P W (res W z) 6)

end Specs.GeoVolumeTwo.PoleFiltrationBases
