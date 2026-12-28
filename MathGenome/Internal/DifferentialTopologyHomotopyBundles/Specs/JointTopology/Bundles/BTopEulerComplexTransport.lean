import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopEuler

noncomputable section
open CategoryTheory P202Specs.CupProduct
namespace JointTopology.Characteristic.ComplexTransport
open BOrientationSpec LocalSystems LinearSignSpec
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
universe w

def transportType : Prop :=
  ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (V : VBundle ℂ X) (W : VBundle ℂ Y)
    (h : V.underlyingReal.rank = 2 * V.rank) (k : W.underlyingReal.rank = 2 * W.rank)
    (O : Orientation V.underlyingReal) (D : Orientation W.underlyingReal)
    (φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ ℤ))
    (ψ : D.system ⟶ constant (TopCat.of Y) (ModuleCat.of ℤ ℤ)),
    (∀ x b, ComplexFrame V h x b → ∀ z, Oriented ℤ b 1 z →
      φ.app ⟨x⟩ (O.fiber x z) = (1 : ℤ)) →
    (∀ y b, ComplexFrame W k y b → ∀ z, Oriented ℤ b 1 z →
      ψ.app ⟨y⟩ (D.fiber y z) = (1 : ℤ)) →
    ∀ (f : C(X,Y)) (a : ∀ x, V.E x ≃ₗ[ℂ] W.E (f x)),
    Continuous (fun p : V.Total => (⟨f p.1,a p.1 p.2⟩ : W.Total)) →
    ∀ (hv : 0 < V.underlyingReal.rank) (hw : 0 < W.underlyingReal.rank)
      {n : ℕ} (r : V.underlyingReal.rank = n) (s : W.underlyingReal.rank = n)
      (v : P202Specs.CupProduct.H ℤ (TopCat.of Y) n),
    ReadsTop W.underlyingReal s hw D ψ v →
    ReadsTop V.underlyingReal r hv O φ (hPullback ℤ (TopCat.ofHom f) n v)

def uniqueType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℂ X)
    (h : V.underlyingReal.rank = 2 * V.rank) (O : Orientation V.underlyingReal)
    (φ ψ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ ℤ)),
    (∀ x b, ComplexFrame V h x b → ∀ z, Oriented ℤ b 1 z →
      φ.app ⟨x⟩ (O.fiber x z) = (1 : ℤ)) →
    (∀ x b, ComplexFrame V h x b → ∀ z, Oriented ℤ b 1 z →
      ψ.app ⟨x⟩ (O.fiber x z) = (1 : ℤ)) →
    ∀ (x : X) (z : O.system.obj ⟨x⟩), φ.app ⟨x⟩ z = ψ.app ⟨x⟩ z

end JointTopology.Characteristic.ComplexTransport
