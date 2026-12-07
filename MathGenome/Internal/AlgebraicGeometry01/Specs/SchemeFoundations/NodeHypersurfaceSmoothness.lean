import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.NodeHypersurfaceSmoothness

noncomputable section

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]

/-- The coordinate algebra of the hypersurface defined by `g`. -/
abbrev Hypersurface (g : B) := B ⧸ Ideal.span ({g} : Set B)

/-- The hypersurface cut out by the image of `g` after inverting `d g` in the ambient ring. -/
abbrev LocalizedHypersurface (d : Derivation k B B) (g : B) :=
  Hypersurface (algebraMap B (Localization.Away (d g)) g)

/-- The canonical map from the hypersurface algebra to the quotient of the ambient localization. -/
def localizedHypersurfaceMap (d : Derivation k B B) (g : B) :
    Hypersurface g →ₐ[k] LocalizedHypersurface d g :=
  Ideal.quotientMapₐ _ (IsScalarTower.toAlgHom k B (Localization.Away (d g))) <| by
    refine Ideal.span_le.mpr ?_
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact Ideal.mem_span_singleton_self _

/-- The principal open of the hypersurface where the directional derivative is invertible. -/
abbrev directionOpen (d : Derivation k B B) (g : B) :
    (Spec (.of (Hypersurface g))).Opens :=
  PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Ideal.span ({g} : Set B)) (d g))

end

/-- The directional open is smooth over the ground field. The localized hypersurface
presentation uses the canonical maps both to the hypersurface and to the ground field. -/
def smoothDirectionOpenType : Prop :=
  ∀ {k B : Type u} [Field k] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
    (d : Derivation k B B) (g : B),
    let H := Hypersurface g
    let Q := LocalizedHypersurface d g
    let U := directionOpen d g
    let structureH := Spec.map (CommRingCat.ofHom (algebraMap k H))
    Smooth (U.ι ≫ structureH) ∧
      ∃ e : U.toScheme ≅ Spec (.of Q),
        e.hom ≫ Spec.map (CommRingCat.ofHom (localizedHypersurfaceMap d g).toRingHom) = U.ι ∧
        e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k Q)) = U.ι ≫ structureH

/-- If the equation reduces to the direction coordinate modulo the exceptional
coordinate, its directional derivative reduces to one. Every hypersurface
point on the exceptional locus belongs to the directional open. -/
def directionalReductionType : Prop :=
  ∀ {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    (d : Derivation k B B) (a t g : B),
    d a = 0 → d t = 1 →
    Ideal.Quotient.mk (Ideal.span ({a} : Set B)) g =
      Ideal.Quotient.mk (Ideal.span ({a} : Set B)) t →
    Ideal.Quotient.mk (Ideal.span ({a} : Set B)) (d g) = 1 ∧
      ∀ p : Spec (.of (Hypersurface g)),
        Ideal.Quotient.mk (Ideal.span ({g} : Set B)) a ∈ p.asIdeal →
          p ∈ directionOpen d g

end Specs.SchemeFoundations.NodeHypersurfaceSmoothness
