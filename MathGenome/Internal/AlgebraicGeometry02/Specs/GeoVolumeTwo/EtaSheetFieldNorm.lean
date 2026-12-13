import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGm
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves
import Mathlib.RingTheory.Norm.Basic

open AlgebraicGeometry CategoryTheory Limits Opposite
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace GeoVolumeTwo.Etale
variable {X Y : Scheme.{u}}

def openUnitRoot (g : Y ⟶ X) (O : X.Opens) (h : ⊤ ≤ g ⁻¹ᵁ O)
    (s : Γ(X,O)ˣ) : Roots 0 Y :=
  Additive.ofMul ⟨Units.map (g.appLE O ⊤ h).hom.toMonoidHom s, by simp⟩

lemma sndOpenLE (f : Y ⟶ X) (O : X.Opens) :
    ⊤ ≤ pullback.snd O.ι f ⁻¹ᵁ (f ⁻¹ᵁ O) := by
  intro z _
  change f (pullback.snd O.ι f z) ∈ O
  rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
  exact (pullback.fst O.ι f z).property

def RespectsFieldNorm (d : rootsDescent.{u}) (c : continuousChange.{u})
    [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    (a : (direct AddCommGrpCat.{u} c f).obj (Gm d Y) ⟶ Gm d X) : Prop :=
  letI := (genericStalkMap f).hom.toAlgebra
  ∀ (O : X.Opens) [Nonempty O] [Nonempty (f ⁻¹ᵁ O)]
    (r : Γ(Y,f ⁻¹ᵁ O)ˣ) (s : Γ(X,O)ˣ),
    X.germToFunctionField O s.val = Algebra.norm X.functionField
      (Y.germToFunctionField (f ⁻¹ᵁ O) r.val) →
    (show Roots 0 O.toScheme from a.hom.app (op (Scheme.Etale.mk O.ι))
      (openUnitRoot (pullback.snd O.ι f) _ (sndOpenLE f O) r)) =
      openUnitRoot O.ι O O.ι_preimage_self.ge s
end GeoVolumeTwo.Etale

namespace Specs.GeoVolumeTwo.EtaSheetFieldNorm
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Etale

def comparison : Prop :=
  ∀ (d : rootsDescent.{u}) (c : continuousChange.{u})
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p], IsIntegralCurve p →
    ∀ (f : Y ⟶ X) [IsFinite f] [AlgebraicGeometry.Etale f] [IsDominant f],
    IsIntegralCurve (f ≫ p) →
    ∀ a : (direct AddCommGrpCat.{u} c f).obj (Gm d Y) ⟶ Gm d X,
    (∀ (U : X.Etale) (I : Type u) [Fintype I] (i : I → (U.left ⟶ pullback U.hom f)),
      (∀ j, i j ≫ pullback.fst U.hom f = 𝟙 _) →
      (∀ x : U.left, Function.Injective (fun j => i j x)) →
      (∀ z : (pullback U.hom f : Scheme.{u}), ∃ j, i j (pullback.fst U.hom f z) = z) →
      ∀ x : Roots 0 (pullback U.hom f),
        (show Roots 0 U.left from a.hom.app (op U) x) = ∑ j, resRoot 0 (i j) x) →
    RespectsFieldNorm d c f a
end Specs.GeoVolumeTwo.EtaSheetFieldNorm
