import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSphereOne
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCircle
import Mathlib.Topology.TietzeExtension

noncomputable section
namespace JointTopology.Differential.DSphereOne
open JointTopology.Bundles.BCircle JointTopology.Bundles.BCircle.Spec
open P202Specs.Topology.BasicFundamentalGroups
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false

private def q : C(I, Circle) := ⟨turn, turn.continuous⟩

private theorem onto : Function.Surjective q := by
  intro z
  obtain ⟨r, rfl⟩ := winding.1.1.1 z
  refine ⟨⟨Int.fract r, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  change Circle.exp (2 * Real.pi * Int.fract r) = Circle.exp (2 * Real.pi * r)
  apply Circle.exp_eq_exp.mpr
  refine ⟨-⌊r⌋, ?_⟩
  rw [Int.fract, Int.cast_neg]
  ring

private theorem descends (L : C(I, ℝ)) (h : L 1 = L 0) : Function.FactorsThrough L q := by
  intro s t he
  change Circle.exp (2 * Real.pi * (s : ℝ)) = Circle.exp (2 * Real.pi * (t : ℝ)) at he
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp he
  have eq : (s : ℝ) = t + (k : ℝ) := by
    apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    rw [hk, mul_add, mul_comm (2 * Real.pi) (k : ℝ)]
  have hs := s.property
  have ht := t.property
  have lo : (-1 : ℝ) ≤ k := by linarith [hs.1, ht.2]
  have hi : (k : ℝ) ≤ 1 := by linarith [hs.2, ht.1]
  have kl : -1 ≤ k := by exact_mod_cast lo
  have kh : k ≤ 1 := by exact_mod_cast hi
  interval_cases k
  · norm_num at eq
    rw [show s = 0 from Subtype.ext (show (s : ℝ) = 0 by linarith [hs.1, ht.2]),
        show t = 1 from Subtype.ext (show (t : ℝ) = 1 by linarith [hs.1, ht.2])]
    exact h.symm
  · exact congrArg L (Subtype.ext (by simpa using eq))
  · norm_num at eq
    rw [show s = 1 from Subtype.ext (show (s : ℝ) = 1 by linarith [hs.2, ht.1]),
        show t = 0 from Subtype.ext (show (t : ℝ) = 0 by linarith [hs.2, ht.1])]
    exact h

private theorem vanishes (d : H.obj X ≃+ ℤ) (f : C(Circle, Circle))
    (c : H.obj X) (hc : c ≠ 0) (hf : H.map (TopCat.ofHom f) c = 0) :
    d (H.map (TopCat.ofHom f) (d.symm 1)) = 0 := by
  have e : d c • d.symm 1 = c := by
    apply d.injective
    rw [map_zsmul, d.apply_symm_apply, zsmul_eq_mul, mul_one, Int.cast_id]
  have m := congrArg (fun x => d ((H.map (TopCat.ofHom f)).hom x)) e
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, hf, map_zero] at m
  exact (mul_eq_zero.mp m).resolve_left (by simpa using hc)

open Spec

theorem extension : extensionType := by
  intro f c hc hf
  obtain ⟨w, hw⟩ := winding.2
  obtain ⟨d, _, _, hd⟩ := degree w hw
  let a := JointTopology.Bundles.BCircle.Spec.normalize (turn.map f.continuous)
  have hz : (w (P202Specs.Topology.loopClass a)).toAdd = 0 :=
    (hd f).symm.trans (vanishes d f c hc hf)
  obtain ⟨L, ⟨hL, h0⟩, _⟩ := P202.Topology.pathLifting ℝ Circle circleCover
    winding.1.1 a.toContinuousMap 0 (by change circleCover 0 = a 0; rw [a.source]; simp [circleCover])
  have h1 : L 1 = L 0 := by rw [← hw a L hL h0, hz, h0, Int.cast_zero]
  have hq := Topology.IsQuotientMap.of_surjective_continuous onto q.continuous
  let u := hq.lift L (descends L h1)
  obtain ⟨r, hr⟩ := winding.1.1.1 (f 1)
  let A : C(Circle, ℝ) := ⟨fun z => u z + r, by fun_prop⟩
  have hA (z : Circle) : circleCover (A z) = f z := by
    obtain ⟨t, rfl⟩ := onto z
    have hu : u (q t) = L t := DFunLike.congr_fun (hq.lift_comp L (descends L h1)) t
    change Circle.exp (2 * Real.pi * (u (q t) + r)) = _
    rw [hu, mul_add, Circle.exp_add]
    change circleCover (L t) * circleCover r = _
    rw [hL, hr]
    exact div_mul_cancel (f (q t)) (f 1)
  refine ⟨⟨A, hA⟩, ?_, ?_⟩
  · intro b
    refine ⟨{ toFun := fun p => circleCover (A p.2 + (p.1 : ℝ) * (A b - A p.2))
              continuous_toFun := by fun_prop
              map_zero_left := by intro x; simp [hA]
              map_one_left := by intro x; simp [hA] }, ?_⟩
    intro t
    change circleCover (A b + (t : ℝ) * (A b - A b)) = _
    simp [hA]
  · have he : Topology.IsClosedEmbedding boundaryPoint := by
      apply Continuous.isClosedEmbedding
      · exact continuous_subtype_val.subtype_mk _
      · intro x y h
        exact Subtype.ext (congrArg (fun p : Disk => (p : ℂ)) h)
    obtain ⟨G, hG⟩ := A.exists_extension' he
    exact ⟨circleCover.comp G, fun z => (congrArg circleCover (congrFun hG z)).trans (hA z)⟩

end JointTopology.Differential.DSphereOne
