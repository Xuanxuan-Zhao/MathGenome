import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BBockstein
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Bockstein
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.BBockstein

open CategoryTheory HomologicalComplex Geo0702 Geo0702.Bockstein.Spec
open Geo0702.Cohomology.Spec (homologyAbIso simplexValue)
open private absolute_ext from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology
open private coefficientMap sequenceShortExact negativeAb AbCochains
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Bockstein

universe w
set_option backward.isDefEq.respectTransparency false

theorem coefficients : coefficients_type.{w} :=
  ⟨Bockstein.coefficientExactness, Bockstein.reductionMatching,
    Bockstein.formula, Bockstein.additivity⟩

private lemma double_cochains (X : TopCat.{w}) :
    coefficientMap doubling X = 𝟙 _ + 𝟙 _ := by
  ext i : 1
  cases i with
  | negSucc n => exact (negativeAb ℤ X n).eq_of_src _ _
  | ofNat n =>
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    change (coefficientMap doubling X).f (n : ℤ) a = a + a
    apply absolute_ext (R := ℤ) (n := n)
    intro s
    rw [(Cohomology.coefficientMaps doubling).absolute_value]
    change 2 * simplexValue X n a s = _
    rw [two_mul]
    unfold simplexValue
    rw [map_add]
    rfl

theorem exactness : exactness_type.{w} := by
  intro X
  refine ⟨?_, Bockstein.exactness X⟩
  intro a
  let e := homologyAbIso ℤ (Cochains ℤ X) 2
  let m := homologyAbIso (ZMod 2) (Cochains (ZMod 2) X) 2
  let g := homologyMap (coefficientMap moduloTwo X) 2
  have h := (ShortComplex.ab_exact_iff_function_exact _).mp
    ((sequenceShortExact X).homology_exact₂ 2)
  change Function.Exact (homologyMap (coefficientMap doubling X) 2) g at h
  rw [double_cochains, homologyMap_add, homologyMap_id] at h
  have rho : rho₂ X a = m.hom (g (e.inv a)) :=
    Bockstein.reductionMatching (Cohomology.coefficientMaps moduloTwo) X a
  rw [rho]
  constructor
  · intro ha
    have hg : g (e.inv a) = 0 := by
      apply (AddCommGrpCat.mono_iff_injective m.hom).mp inferInstance
      rw [map_zero, ha]
    obtain ⟨x, hx⟩ := (h _).mp hg
    change x + x = e.inv a at hx
    refine ⟨e.hom x, ?_⟩
    rw [two_zsmul]
    change e.hom x + e.hom x = a
    rw [← map_add, hx, Iso.inv_hom_id_apply]
  · rintro ⟨b, hb⟩
    suffices hg : g (e.inv a) = 0 by rw [hg, map_zero]
    apply (h _).mpr
    refine ⟨e.inv b, ?_⟩
    change e.inv b + e.inv b = e.inv a
    rw [two_zsmul] at hb
    rw [← map_add, ← hb]

end JointTopology.BBockstein
