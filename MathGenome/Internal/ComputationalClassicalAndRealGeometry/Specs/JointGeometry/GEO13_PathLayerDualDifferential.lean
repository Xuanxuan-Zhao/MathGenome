import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathLayers

noncomputable section

open CategoryTheory
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open P202Specs.ChainLES

universe u

namespace JointGeometry.PathLayers
open JointGeometry.PathLayers.Specs

namespace Expected

def tripleChains_shortExact : Prop :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (p : ℕ),
    DegreewiseShortExact (tripleChains f p)

def tripleCochains_shortExact : Prop :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (p : ℕ),
    DegreewiseShortExact (tripleCochains f p)

def pathLayerBoundaryType :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (p q : ℕ),
    DegreewiseShortExact (tripleChains f p) →
    (HR F₂ (layer f (p + 1)) (((p + 1) + q : ℕ) : ℤ) ⟶
      HR F₂ (layer f p) ((p + q : ℕ) : ℤ))

/-- The positive connecting morphism of the nested triple, followed by
reassociation of the lower pair. -/
def pathLayerBoundary : pathLayerBoundaryType.{u} :=
  fun f p q h =>
    connecting h (((p + 1) + q : ℕ) : ℤ) ((p + q : ℕ) : ℤ)
      (by simp [Nat.cast_add]; omega) ≫
      (relativeHomologyFunctor F₂ ((p + q : ℕ) : ℤ)).map (tripleLowerMap f p)

def layerCoboundary_evaluation : Prop :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (p q : ℕ)
    (hb : DegreewiseShortExact (tripleChains f p))
    (he : DegreewiseShortExact (tripleCochains f p))
    (x : HCR F₂ (layer f p) ((p + q : ℕ) : ℤ))
    (y : HR F₂ (layer f (p + 1)) (((p + 1) + q : ℕ) : ℤ)),
    layerEval (layer f (p + 1)) (((p + 1) + q : ℕ) : ℤ)
        (layerCoboundary f p q he x) y =
      layerEval (layer f p) ((p + q : ℕ) : ℤ) x (pathLayerBoundary f p q hb y)

/-- Transfer an incidence identity on homological probes to the
cohomological row coordinates fixed by those probes. -/
def cellularCoboundary_of_probeBoundary : Prop :=
  ∀ (B : BasedCW.{u}) (p q : ℕ)
    (hb : DegreewiseShortExact (tripleChains (endpoint B) p))
    (he : DegreewiseShortExact (tripleCochains (endpoint B) p))
    (g : ∀ r : ℕ, HR F₂ (disk r) r)
    (l : ∀ (r : ℕ) (j : Cell B r), diskProduct B r ⟶ layer (endpoint B) r)
    (e : ∀ r s : ℕ, HCR F₂ (layer (endpoint B) r) ((r + s : ℕ) : ℤ) ≃ₗ[F₂]
      (Cell B r → HC F₂ (fiber B) s)),
    (∀ r s x _j z, fiberEval B s (e r s x _j) z =
      layerEval (layer (endpoint B) r) ((r + s : ℕ) : ℤ) x
        (cellProbe B r s (g r) (l r _j) z)) →
    ∀ (i : Cell B (p + 1)) (a : Cell B p →₀ F₂),
      (∀ z : H F₂ (fiber B) q,
        pathLayerBoundary (endpoint B) p q hb (cellProbe B (p + 1) q (g (p + 1)) (l (p + 1) i) z) =
          a.sum (fun j c => c • cellProbe B p q (g p) (l p j) z)) →
      ∀ x : HCR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ),
        e (p + 1) q (layerCoboundary (endpoint B) p q he x) i =
          a.sum (fun j c => c • e p q x j)

end Expected
end JointGeometry.PathLayers
