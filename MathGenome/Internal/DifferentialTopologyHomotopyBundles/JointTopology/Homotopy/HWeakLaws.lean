import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HWeakLaws
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_3
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead

universe u v w
namespace JointTopology.Homotopy.HWeakLaws
open P202Specs.Topology P202.Topology Function HPi

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private noncomputable abbrev atPoint (f : C(X,Y)) (n : ℕ) (x : X) :=
  higherInduced n (⟨f,rfl⟩ : PointedMap X Y x (f x))

private theorem compBij (f : C(X,Y)) (g : C(Y,Z))
    (h : weakEquivalence (g.comp f)) (n : ℕ) (x : X) :
    Bijective (atPoint g n (f x) ∘ atPoint f n x) := by
  have hb := h.2 n x
  change Bijective (higherInduced n
    ((⟨g,rfl⟩ : PointedMap Y Z (f x) (g (f x))).comp
      (⟨f,rfl⟩ : PointedMap X Y x (f x)))) at hb
  rw [higherInduced_comp, MonoidHom.coe_comp] at hb
  exact hb

private theorem moveBij (g : C(Y,Z)) (n : ℕ) {a b : Y} (d : Path a b)
    (ha : Bijective (atPoint g n a)) : Bijective (atPoint g n b) := by
  obtain ⟨E,hE,_⟩ := (C1_3.existence.1 Y a b d n).1
  obtain ⟨F,hF,_⟩ := (C1_3.existence.1 Z _ _ (d.map g.continuous) n).1
  have square : atPoint g n b ∘ E = F ∘ atPoint g n a :=
    funext ((C1_3.naturality Y Z g n).1 a b d E F hE hF)
  apply (E.bijective.of_comp_iff _).mp
  rw [square]
  exact F.bijective.comp ha

theorem cancelRight (f : C(X,Y)) (g : C(Y,Z))
    (hf : weakEquivalence f) (h : weakEquivalence (g.comp f)) :
    weakEquivalence g := by
  constructor
  · apply (hf.1.of_comp_iff _).mp
    rw [← componentMap_comp]
    exact h.1
  · intro n y
    obtain ⟨q,hq⟩ := hf.1.surjective (ZerothHomotopy.mk y)
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective q
    obtain ⟨d⟩ := (higherComponents.{v,v}.1 Y (f x) y).mp hq
    exact moveBij g n d ((Bijective.of_comp_iff (atPoint g n (f x)) (hf.2 n x)).mp
      (compBij f g h n x))

theorem twoOfThree : Spec.twoOfThree.{u,v,w} := by
  intro X Y Z _ _ _ f g
  exact ⟨weakHomotopyEquivalence_comp f g, weakHomotopyEquivalence_of_comp f g,
    cancelRight f g⟩

theorem homotopyInvariant : Spec.homotopyInvariant.{u,v} := by
  intro X Y _ _ f g h
  exact weakHomotopyEquivalence_homotopic_iff h

private theorem weakId (X : Type u) [TopologicalSpace X] :
    weakEquivalence (ContinuousMap.id X) :=
  homeomorph_weakHomotopyEquivalence (Homeomorph.refl X)

theorem ofHomotopyInverse : Spec.ofHomotopyInverse.{u,v} := by
  intro X Y _ _ f h
  obtain ⟨g,hl,hr⟩ := h
  have left := (homotopyInvariant hl).mpr (weakId X)
  have right := (homotopyInvariant hr).mpr (weakId Y)
  constructor
  · have l := left.1
    have r := right.1
    rw [componentMap_comp] at l r
    exact l.of_comp_left r.injective.of_comp
  · intro n x
    exact (compBij f g left n x).of_comp_left
      (compBij g f right n (f x)).injective.of_comp

end JointTopology.Homotopy.HWeakLaws
