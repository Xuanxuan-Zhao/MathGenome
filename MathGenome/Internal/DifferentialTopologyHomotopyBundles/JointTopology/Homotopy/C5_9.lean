import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Module.TransferInstance
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HChangeStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLocalData
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift

noncomputable section
open P202.Cellular P202Specs.Topology Function
universe u
namespace JointTopology.Homotopy.C5_9
open HPi.Spec HCG.Spec HLocalData.Spec C5_1.Spec
set_option backward.isDefEq.respectTransparency false

private abbrev R := localRing Set.univ

private def coeff : R ≃ₐ[ℤ] ℚ := by
  letI : IsLocalization (denominators Set.univ) ℚ := HLocalData.rational
  exact IsLocalization.algEquiv (denominators Set.univ) R ℚ

private def changeCoeff (A : Type u) [AddCommGroup A] :
    scalarExtension R A ≃+ scalarExtension ℚ A :=
  (TensorProduct.congr (LinearEquiv.refl ℤ A) (coeff.toRingEquiv.toAddEquiv.toIntLinearEquiv)).toAddEquiv

private lemma changeUnit (A : Type u) [AddCommGroup A] (a : A) :
    changeCoeff A (tensorMap R A a) = tensorMap ℚ A a := by
  change TensorProduct.tmul ℤ a (coeff 1) = TensorProduct.tmul ℤ a (1 : ℚ)
  rw [map_one]

/-- Postcomposition by a based weak equivalence gives a commutative square
of class sets with bijective vertical arrows. -/
private lemma descend {X Y W Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace Z] [CWStructure X] [CWStructure Y]
    {x : X} {y : Y} {w : W} {z : Z} (hx : x ∈ skeleton X 0) (hy : y ∈ skeleton Y 0)
    (f : PointedMap X Y x y) (p : PointedMap W Z w z) (hp : weakEquivalence p.map)
    (h : Bijective (precompose f w)) : Bijective (precompose f z) := by
  have post := HWeakLift.pointed (x := w) (y := z) ⟨p.map,p.point⟩ hp
  obtain ⟨F,hF,eF⟩ := post X x (C2_3.vertexPair x hx)
  obtain ⟨G,hG,eG⟩ := post Y y (C2_3.vertexPair y hy)
  apply (Bijective.of_comp_iff _ hG).mp
  have sq : precompose f z ∘ G = F ∘ precompose f w := by
    funext a
    refine Quotient.inductionOn a ?_
    intro g
    simp only [Function.comp_apply,eG]
    exact (eF ⟨g.val.comp f.map,(congrArg g.val f.point).trans g.property⟩).symm
  rw [sq]
  exact hF.comp h

theorem rationalization : Spec.rationalization.{u} := by
  intro X t c sc x
  obtain ⟨Y,tY,cY,y,f,hy,_,lab,univ⟩ := C5_6.localization Set.univ x
  refine ⟨Y,tY,cY,y,f,⟨hy.1,?_⟩,?_,?_⟩
  · intro r
    obtain ⟨m⟩ := hy.2 r
    exact ⟨Module.compHom _ coeff.symm.toRingEquiv.toRingHom⟩
  · intro r
    obtain ⟨e,he⟩ := lab r
    refine ⟨e.trans (changeCoeff _),fun a => ?_⟩
    rw [AddEquiv.trans_apply,he]
    exact changeUnit _ _
  · intro Z tZ kZ z hz
    have := hz.1
    obtain ⟨W,tW,cW,w,p,hw,pc,hp⟩ := HChangeStep.approximation z
    apply descend x.property y.property f p hp
    apply univ ⟨w,hw⟩
    refine ⟨HChangeStep.simpleOfPi w ?_,?_⟩
    · have := HChangeStep.simplePi z
      exact (HChangeStep.weakBij p hp 0).injective.subsingleton
    · intro r
      obtain ⟨m⟩ := hz.2 r
      let : Module R (additivePi (r+1) Z z) :=
        Module.compHom _ coeff.toRingEquiv.toRingHom
      let e := MulEquiv.ofBijective (induced (r+1) p) (HChangeStep.weakBij p hp _)
      exact ⟨(MulEquiv.toAdditive e).module R⟩

end JointTopology.Homotopy.C5_9
