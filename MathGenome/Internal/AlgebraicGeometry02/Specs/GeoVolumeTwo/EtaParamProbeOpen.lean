import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBundleMatrix

open AlgebraicGeometry CategoryTheory GeoVolumeTwo.EtaBundleMatrix
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
universe u

namespace Specs.GeoVolumeTwo.EtaParamProbeOpen

def probeOpen : Prop :=
  ∀ (R : CommRingCat.{u}) [IsNoetherianRing R] [IsLocalRing R]
    (C : StandardCharts (Spec R) 1) (Y : Over (Spec R))
    (F : ∀ (V : Scheme.{u}), IsAffine V →
      ∀ (p : V ⟶ (line R).left) (t : V ⟶ Y.left),
      p ≫ (line R).hom = t ≫ Y.hom → ∀ i : Fin 2, ⊤ ≤ p ⁻¹ᵁ C.opens i → Prop),
    (∀ (V : Scheme.{u}) (_hV : IsAffine V) (p : V ⟶ (line R).left) (t : V ⟶ Y.left)
      (_e : p ≫ (line R).hom = t ≫ Y.hom) (i : Fin 2) (_hi : ⊤ ≤ p ⁻¹ᵁ C.opens i),
      ∃ O : TopologicalSpace.Opens (PrimeSpectrum Γ(V, ⊤)),
        ∀ W hW q v d j hj (f : W ⟶ V), f ≫ p = q → f ≫ t = v →
          (F W hW q v d j hj ↔ ∀ a : PrimeSpectrum Γ(W, ⊤),
            PrimeSpectrum.comap f.appTop.hom a ∈ O)) →
    ∃ (U : Over (Spec R)) (k : U ⟶ Y), IsOpenImmersion k.left ∧
      ∀ (T : Over (Spec R)) (g : T ⟶ Y),
        (∃ l : T ⟶ U, l ≫ k = g) ↔
        ∀ (V : Scheme.{u}) (hV : IsAffine V) (p : V ⟶ (line R).left) (b : V ⟶ T.left)
          (e : p ≫ (line R).hom = b ≫ T.hom) (i : Fin 2) (hi : ⊤ ≤ p ⁻¹ᵁ C.opens i),
          F V hV p (b ≫ g.left) (by rw [Category.assoc, Over.w, e]) i hi

end Specs.GeoVolumeTwo.EtaParamProbeOpen
