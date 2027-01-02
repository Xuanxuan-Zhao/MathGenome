import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Hurewicz
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open P202Specs.RelativeFundamentalClass P202Specs.SingularChains
open JointTopology.Homotopy HDiskClass.Spec HRel.Spec C1_2.Spec
open scoped TensorProduct
universe u
namespace IndexGeometry.TOP05
open Chains Spaces OrdinarySpec HurewiczSpec

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private def moduleIso (M N : ModuleCat.{u} ℤ) (a : M ≃+ N) : M ≅ N :=
  LinearEquiv.toModuleIso (R := ℤ) (X₁ := M) (X₂ := N)
    { __ := a
      map_smul' := by
        intro r x
        exact (congrArg a (int_smul_eq_zsmul (inferInstanceAs (Module ℤ M)) r x)).trans
          ((map_zsmul a r x).trans
            (int_smul_eq_zsmul (inferInstanceAs (Module ℤ N)) r (a x)).symm) }

private def tensorAdd {R : Type} [CommRing R] (M : ModuleCat.{u} R)
    (A : Type) [AddCommGroup A] [Module R A] (l : R ≃ₗ[R] A) :
    M ≃+ (M ⊗[R] A) :=
  ((TensorProduct.rid R M).symm.trans
    (TensorProduct.congr (LinearEquiv.refl R M) l)).toAddEquiv

private def coeff : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ ℤ ℤ _ _
    (Semiring.toModule) (AddCommGroup.toIntModule ℤ) :=
  { __ := AddEquiv.refl ℤ
    map_smul' := fun r x => int_smul_eq_zsmul Semiring.toModule r x }

def integralTensorIso : Comparison.{u} := fun C =>
  HomologicalComplex.Hom.isoOfComponents
    (fun i => moduleIso (C.X i) ((tensorChains C ℤ).X i)
      (@tensorAdd ℤ _ (C.X i) ℤ _ (AddCommGroup.toIntModule ℤ) coeff)) (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)

private theorem compareBij (e : Comparison.{u}) (C : Ch.{u}) (i : ℤ) :
    Function.Bijective (homologyMap (e C).hom i) := by
  exact ConcreteCategory.bijective_of_isIso
    (((HomologicalComplex.homologyFunctor _ _ i).mapIso (e C)).hom)

private theorem smallPi (X : TopCat.{u}) (n : ℕ) (hc : connected (↑(n+1 : ℕ)) X)
    (r : ℕ) (hr : r+1 ≤ n+1) (x : X) : Subsingleton (HPi.Spec.positivePi r X x) := by
  let : Subsingleton (HomotopyGroup.Pi (r+1) X x) :=
    hc.2.2 (r+1) (by omega) (by omega) x
  exact MulOpposite.unop_injective.subsingleton

private theorem relativeTransport (e : Comparison.{u}) (h : Family.{u})
    (ha : additive h) (hr : C2_8.Spec.relative h) : relativeIso e h := by
  intro n X _ _ A x hs hc
  obtain ⟨hb,hv⟩ := hr n X A x (hs.2.1 (by decide)).joined
    (smallPi (TopCat.of A) 0 hs 0 le_rfl) hc
  let C := integralChains (boundaryPair X A)
  refine ⟨(compareBij e C ↑(n+2 : ℕ)).comp hb, ?_, fun i hi => ?_⟩
  · obtain ⟨G,hl,_⟩ := C1_2.groups X A x n
    let := G
    refine ⟨G,hl,fun a b => ?_⟩
    dsimp only
    rw [ha n X A x G hl a b]
    exact map_add _ _ _
  · let : Subsingleton (C.homology (i : ℤ)) := hv i hi
    exact (compareBij e C i).2.subsingleton

private theorem absoluteTransport (e : Comparison.{u}) (h : Family.{u}) (f : Absolute.{u})
    (hs : specializes h f) (hf : C2_8.Spec.absolute f) : absoluteIso e f := by
  intro n X _ hc
  obtain ⟨hb,hv⟩ := hf n X X.point (fun y => (hc.2.1 (by omega)).joined y X.point)
    (smallPi X.space n hc)
  let C := ordinaryComplex ℤ ℤ X.space
  refine ⟨(compareBij e C ↑(n+2 : ℕ)).comp (hb.comp MulOpposite.op_bijective),
    fun a b => ?_, fun i hi => ?_⟩
  · dsimp only
    rw [MulOpposite.op_mul, (hs n X X.point).2.1, add_comm (f n X X.point (MulOpposite.op b))]
    exact map_add _ _ _
  · let D := integralChains (boundaryPair X {X.point})
    let : Subsingleton (D.homology (i : ℤ)) := hv i hi
    exact (compareBij e D i).2.subsingleton

theorem integralHurewicz : HurewiczSpec.integral.{u} := by
  obtain ⟨z,h,f,hz,hform,hn,ha,hc,hs,hsp,hr,hf,hb⟩ := C2_8.hurewicz.{u}
  exact ⟨integralTensorIso,z,h,f,fun _ _ _ => rfl,hz,hform,hn,ha,hc,hs,hsp,hb,hr,hf,
    relativeTransport _ h ha hr, absoluteTransport _ h f hs hf⟩

end IndexGeometry.TOP05
