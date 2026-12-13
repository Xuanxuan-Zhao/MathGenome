import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MonomialBlowup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricCharts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Ample
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Blowup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Normalization

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundleSpecs (sectionMap restrictSection)
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
open Specs.SchemeFoundations.IntegralSchemeNormalization
namespace GeoVolumeTwo.SupportSpec
open Toric MonomialSpec
universe u
variable {N : Type u} [AddCommGroup N] {k : Type u} [Field k]
  {Δ Θ : Set (Set (RealSpace N))} {σ : Set (RealSpace N)}

/-- On each old cone the lower envelope realizes precisely the new maximal cells
(and possibly some of their faces). -/
def Presents (Δ : Set (Set (RealSpace N))) (σ : Set (RealSpace N))
    (h : RealSpace N → ℝ) {r : ℕ} (a : Fin r → Character N) : Prop :=
  (∀ x ∈ σ, (∀ i, h x ≤ extendCharacter N (a i) x) ∧
    ∃ i, h x = extendCharacter N (a i) x) ∧
  (∀ i, {x ∈ σ | h x = extendCharacter N (a i) x} ∈ Δ) ∧
  ∀ τ ∈ Δ, τ ⊆ σ → ∃ i, ∀ x ∈ τ, h x = extendCharacter N (a i) x

def Support (Δ Θ : Set (Set (RealSpace N))) (h : RealSpace N → ℝ) : Prop :=
  ∀ σ ∈ Θ, ∃ r : ℕ, ∃ a : Fin r → Character N, Presents Δ σ h a

def Frames (A : Model k Δ) (h : RealSpace N → ℝ) (L : LineBundle A.X.left) : Prop :=
  letI : ∀ σ h, IsOpenImmersion (A.j σ h) := A.immersion
  ∃ (a : Δ → Character N) (s : ∀ i : Δ, Γ(L.val, (A.j i.val i.property).opensRange)),
    (∀ i, (∀ x ∈ i.val, h x = extendCharacter N (a i) x) ∧ IsIso (sectionMap (s i))) ∧
    ∀ i j : Δ,
      let U := (A.j i.val i.property).opensRange
      let V := (A.j j.val j.property).opensRange
      let W := i.val ∩ j.val
      let hw := A.fan.2.1.2.2.1 _ i.property W (A.fan.2.1.2.2.2 _ i.property _ j.property).1
      ∃ (b : chartMonoid W) (t : Γ(A.X.left, U ⊓ V)),
        b.val = a j - a i ∧ IsUnit t ∧
        (∃ e : ⊤ ≤ (A.j W hw) ⁻¹ᵁ (U ⊓ V),
          (Scheme.ΓSpecIso (.of (chartRing k W))).hom ((A.j W hw).appLE _ _ e t) =
            AddMonoidAlgebra.single b (1:k)) ∧
        restrictSection (homOfLE (inf_le_right : U ⊓ V ≤ V)) (s j) =
          t • restrictSection (homOfLE (inf_le_left : U ⊓ V ≤ U)) (s i)

/-- The image ideal is the positive tautological twist by Blowup.exceptional. -/
def Comparison (A : Model k Δ) (B : Model k Θ) (p : A.X.left ⟶ B.X.left)
    (L : LineBundle A.X.left) (σ : Set (RealSpace N)) (hs : σ ∈ Θ)
    {r : ℕ} (m : Fin r → chartMonoid σ) : Prop :=
  let Y := pullback p (B.j σ hs)
  let q := pullback.snd p (B.j σ hs)
  let R := CommRingCat.of (chartRing k σ)
  ∃ I : (chartSpec k σ).IdealSheafData,
    I.ideal ⟨⊤, isAffineOpen_top _⟩ = (center m k).map (Scheme.ΓSpecIso R).inv.hom ∧
    let Z := blowup _ I
    ∃ _ : AlgebraicGeometry.IsIntegral Z.left,
    ∃ e : Y ≅ normalization Z.left,
      let f := e.hom ≫ fromNormalization Z.left
      IsFinite f ∧ f ≫ Z.hom = q ∧
      Nonempty ((Scheme.Modules.pullback (pullback.fst p (B.j σ hs))).obj L.val ≅
        (Scheme.Modules.pullback f).obj (idealModule (imageIdeal I Z.hom))) ∧
      ClassicallyProjective q

def bundle : Prop :=
  ∀ {k N : Type u} [Field k] [AddCommGroup N] {Δ Θ : Set (Set (RealSpace N))}
    (A : Model k Δ) (B : Model k Θ) (p : A.X.left ⟶ B.X.left),
    Subdivides Δ Θ → Induced A B (RingHom.id k) LinearMap.id p →
    ∀ h, Support Δ Θ h →
    ∃ L : LineBundle A.X.left, Frames A h L ∧ IsRelativelyAmple p L ∧
      ∀ σ (hs : σ ∈ Θ), ∃ (r : ℕ) (a : Fin r → Character N) (c : Character N)
        (m : Fin r → chartMonoid σ), Presents Δ σ h a ∧
        (∀ i, (m i).val = a i + c) ∧ Comparison A B p L σ hs m

end GeoVolumeTwo.SupportSpec
