import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ComplexPoints

open AlgebraicGeometry CategoryTheory GeoVolumeTwo.Analytification
namespace Specs.GeoVolumeTwo.Betti.RegularOpen

def smoothOpen : Prop :=
  ∀ (X : Variety) (d : ℕ), good X → IsIntegral X.left → topologicalKrullDim X.left = d →
    ∃ (U : Variety) (j : U ⟶ X), good U ∧ IsOpenImmersion j.left ∧ Nonempty U.left ∧
      SmoothOfRelativeDimension d U.hom ∧
      ∀ (V : Variety) (i : V ⟶ X) (f : V ⟶ A d), IsOpenImmersion i.left → Etale f.left →
        ∃ k : V ⟶ U, IsOpenImmersion k.left ∧ k ≫ j = i

def productIntegral : Prop :=
  ∀ {X Y Z : Variety} (p : Z ⟶ X) (q : Z ⟶ Y) (d e : ℕ),
    good X → IsIntegral X.left → topologicalKrullDim X.left = d →
    good Y → IsIntegral Y.left → topologicalKrullDim Y.left = e →
    IsPullback p.left q.left X.hom Y.hom →
    good Z ∧ IsIntegral Z.left ∧ topologicalKrullDim Z.left = ↑(d+e : ℕ)

def productOpen : Prop :=
  ∀ {X Y Z U V : Variety} (p : Z ⟶ X) (q : Z ⟶ Y) (i : U ⟶ X) (j : V ⟶ Y) (d e : ℕ),
    IsPullback p.left q.left X.hom Y.hom →
    good U → IsOpenImmersion i.left → Nonempty U.left → SmoothOfRelativeDimension d U.hom →
    good V → IsOpenImmersion j.left → Nonempty V.left → SmoothOfRelativeDimension e V.hom →
    ∃ (W : Variety) (k : W ⟶ Z) (r : W ⟶ U) (s : W ⟶ V),
      IsPullback r.left s.left U.hom V.hom ∧ k ≫ p = r ≫ i ∧ k ≫ q = s ≫ j ∧
      good W ∧ IsOpenImmersion k.left ∧ Nonempty W.left ∧ SmoothOfRelativeDimension (d+e) W.hom ∧
      ∀ w : Points W,
        ∃ (L R T : Variety) (a : L ⟶ U) (b : R ⟶ V) (c : T ⟶ W)
          (u : T ⟶ L) (v : T ⟶ R) (f : L ⟶ A d) (g : R ⟶ A e) (h : T ⟶ A (d+e)),
          good L ∧ good R ∧ good T ∧
          IsOpenImmersion a.left ∧ IsOpenImmersion b.left ∧ IsOpenImmersion c.left ∧
          IsPullback u.left v.left L.hom R.hom ∧ c ≫ r = u ≫ a ∧ c ≫ s = v ≫ b ∧
          w ∈ Set.range (push c) ∧ Etale f.left ∧ Etale g.left ∧ Etale h.left ∧
          ∀ t : Points T, coords (d+e) (push h t) =
            Fin.append (coords d (push f (push u t))) (coords e (push g (push v t)))

end Specs.GeoVolumeTwo.Betti.RegularOpen
