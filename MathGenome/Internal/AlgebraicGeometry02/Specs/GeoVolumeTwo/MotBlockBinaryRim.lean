import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockBinaryProduct

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Binary
open SSet.HomotopyCategory GeoVolumeTwo.MotYonedaFree
namespace Pointed

def rimVertex (i : Fin 2) : Vertex (rim.{u} : SSet) :=
  (includeSide i).app _ (tag (m := op ⦋0⦌)
    ⟨nerveEquiv.symm (atom (n := two.{u+1}) i), fun _ => Or.inr (Or.inl ⟨i,rfl⟩)⟩
    (𝟙 (atom i)))

abbrev rimDiagram {D : SSet.{u+1}} (q : domain ⟶ D) :=
  rim.ι ≫ forgetB prod ≫ basicIn ≫ q

def RimColimit {D : SSet.{u+1}} (q : domain ⟶ D) : Prop :=
  let d := rimDiagram q
  ∃ c : Vertex (cocones d), IsColimit d c ∧
    ∃ j : ∀ i : Fin 2, SSet.Edge (inputValue q i) (apex d c),
      (∀ i, SSet.yonedaEquiv (Transport.unname ((legs d c).app _ (rimVertex i))) = (j i).edge) ∧
      ∀ (z : Vertex D) (a : mk (inputValue q 0) ⟶ mk z) (b : mk (inputValue q 1) ⟶ mk z),
        ∃! f : mk (apex d c) ⟶ mk z, homMk (j 0) ≫ f = a ∧ homMk (j 1) ≫ f = b

end Pointed
open AlgebraicGeometry Motivic Relations MotSite
def Expected.rimColimit : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (t : Vertex (Motivic.P k)), Terminal t →
    (∃ z : Vertex (H M), (inclusion M).app _ z = t) →
    let y := (localization M).app _ t
    Terminal y →
    ∀ (L : Under t ⟶ Under y) (R : Under y ⟶ Under t),
      L ≫ sectionMap y = sectionMap t ≫ (ihom Δ[1]).map (localization M) →
      L ≫ forget y = forget t ≫ localization M →
      Adj L R → Yoneda.fullyFaithful R →
      ∀ F : H M ⟶ Under y, Adj F (forget y) →
        ∀ sm : Under y ⊗ Under y ⟶ Under y, Smash sm → Separate sm →
          ∀ (b : Under y ⊗ Under y ⟶ Mapping (K 2) (H M)),
            ∀ h : b ≫ MappingCore.evaluate (H M) (root 2) = SSet.const y,
            (∀ x : Vertex (Under y ⊗ Under y), Calculated 2 (GeoVolumeTwo.MotYonedaFree.Transport.unname (b.app _ x))) →
            Pointed.RimColimit (Pointed.pointedFamily b h)
end GeoVolumeTwo.Mot.Based.Blocks.Binary
