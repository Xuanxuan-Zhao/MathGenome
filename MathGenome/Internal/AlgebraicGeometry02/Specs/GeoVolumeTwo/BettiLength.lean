import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Diagonal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open AdvCommAlg.Koszul (homology listIdeal)

universe u
namespace GeoVolumeTwo.BettiLength
noncomputable section
variable {R : Type u} [CommRing R]

def genericLength (q : PrimeSpectrum R) (J : Ideal R) : ℕ∞ :=
  Module.length (Localization.AtPrime q.asIdeal)
    (LocalizedModule q.asIdeal.primeCompl (R ⧸ J))

/-- Each branch tracks a reduced integral support in the ambient local ring.
The dimension remaining drops by one at every step. The leaf is the reduced
closed point, which has coefficient one. -/
def CartierCuts : List R → Ideal R → ℤ → Prop
  | [], I, m => I.IsMaximal ∧ m = 1
  | t :: z, I, m =>
    I.IsPrime ∧ ringKrullDim (R ⧸ I) = ((z.length + 1 : ℕ) : WithBot ℕ∞) ∧ t ∉ I ∧
    let J := I ⊔ Ideal.span {t}
    ∃ (s : Finset (PrimeSpectrum R)) (c : PrimeSpectrum R → ℤ),
      (∀ q, q ∈ s ↔ q.asIdeal ∈ J.minimalPrimes) ∧
      (∀ q ∈ s, genericLength q J ≠ ⊤ ∧ CartierCuts z q.asIdeal (c q)) ∧
      m = ∑ q ∈ s, ((genericLength q J).toNat : ℤ) * c q

def euler (R : Type u) [CommRing R] (E : Type u) [AddCommGroup E] [Module R E]
    (z : List R) : ℤ :=
  ∑ q ∈ Finset.range (z.length + 1), (-1 : ℤ)^q * (Module.length R (homology E z q)).toNat

end
end GeoVolumeTwo.BettiLength

namespace Specs.GeoVolumeTwo.BettiLength
open _root_.GeoVolumeTwo.BettiLength

def comparison : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P U V : Scheme.{u}}
    [IsIntegral P] [IsIntegral U] [IsIntegral V] [IsNoetherian P]
    (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (i : U ⟶ P) [IsClosedImmersion i] (j : V ⟶ P) [IsClosedImmersion j]
    (n a b : ℕ), topologicalKrullDim P = (n : WithBot ℕ∞) →
    topologicalKrullDim U = (a : WithBot ℕ∞) → topologicalKrullDim V = (b : WithBot ℕ∞) →
    let d : ℤ := (a : ℤ) + b - n
    ProperIn (IntersectionSupport i j) d →
    ∀ x ∈ genericPointsIn (IntersectionSupport i j),
      let y := pullback.diagonal p x
      let A := (pullback p p).presheaf.stalk y
      let E := ModuleStalk (externalProduct p (closedModule i) (closedModule j)) y
      ∃ (W : P.Opens) (hx : x ∈ W) (e : W.toScheme ⟶ affineSpace k n)
        (_ : Etale e) (he : e ≫ affineSpaceToField k n = W.ι ≫ p),
        let f := e ≫ affineSpaceToField k n
        let g := pullback.map f f p p W.ι W.ι (𝟙 _) (by simp [f, he]) (by simp [f, he])
        let w : W.toScheme := ⟨x, hx⟩
        let v := pullback.diagonal f w
        ∃ (h : y = g v) (z : List A),
          z.map (((pullback p p).presheaf.stalkCongr (Inseparable.of_eq h)).hom ≫
            g.stalkMap v).hom = coordinateDifferences e w ∧
          z.length = n ∧ RingTheory.Sequence.IsRegular A z ∧
          listIdeal z = RingHom.ker ((pullback.diagonal p).stalkMap x).hom ∧
          (∀ q, IsFiniteLength A (homology E z q)) ∧
          CartierCuts z (Module.annihilator A E) (euler A E z) ∧
          toCycle (intersectionCycle d i j) x = euler A E z

end Specs.GeoVolumeTwo.BettiLength
