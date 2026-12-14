import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MaximalRoundSpaceForm
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0303
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelRadius
import MathGenome.Internal.RiemannianGeometry01.Geo0701.SphereUniqueness

set_option autoImplicit false

namespace Geo0701.MaximalRoundSpaceForm

open P202.CompleteExponentialData P202.KillingHopfData P202.Geometry.KillingHopf

universe u

/-- All lifts of the second pole are the antipode of a fixed lift of the
first. The deck action is therefore trivial, so the covering is an isometry. -/
theorem maximal_round_space_form :
    Geo0701.Specs.MaximalRoundSpaceForm.maximalRoundSpaceFormType.{u} := by
  intro n hn M _ _ T h D hD R hR k hk hK hcomplete p q hpq
  let a := 1 / Real.sqrt k
  have ha : 0 < a := one_div_pos.mpr (Real.sqrt_pos.mpr hk)
  have hrad : Real.pi * a = Real.pi / Real.sqrt k := by
    simp only [a, div_eq_mul_inv, one_mul]
  obtain ⟨X, tX, S, g, hsimply, hmodel, f, hf⟩ :=
    C0303.killingHopf n hn M T h D hD R hR k hK hcomplete
  let : TopologicalSpace X := tX
  let : SimplyConnectedSpace X := hsimply
  rcases hmodel with ⟨hzero, _⟩ | ⟨_, A, B, ⟨e⟩⟩ | ⟨hneg, _⟩
  · exact (hk.ne' hzero).elim
  · have hrealized :
        ∃ (A' : P202.SpaceFormData.EuclideanModel (n + 1))
          (B' : P202.SpaceFormData.SphericalModel n a A'),
          B'.Conclusion ∧ Specs.Geo0701.ModelRadius.SphericalDistances B' := by
      have ha_eq : a = (Real.sqrt k)⁻¹ := one_div _
      rw [ha_eq]
      obtain ⟨_, A', B', hB', _, hround, _⟩ := (ModelRadius.models n hn).2.1 k hk
      exact ⟨A', B', hB', hround⟩
    obtain ⟨A', B', hB', hround⟩ := hrealized
    obtain ⟨i, _⟩ := SphereUniqueness.sphere_identity n hn a ha B B'
    let E := crossIsometry_trans e i
    obtain ⟨x, hx⟩ := hf.covering.1 p
    obtain ⟨y, hy⟩ := hf.covering.1 q
    have antipodal (z : X) (hz : f z = q) :
        (E.homeomorph z).val = -(E.homeomorph x).val := by
      have hlo := localIsometry_distance_le g h hf.localIsometry x z
      rw [hx, hz, hpq, ← hrad, ← E.distance x z] at hlo
      obtain ⟨_, hub, heq⟩ := (hround.2 (E.homeomorph x)).1 (E.homeomorph z)
      exact heq.mp (le_antisymm hub hlo)
    have fiber_unique (z : X) (hz : f z = q) : z = y :=
      E.homeomorph.injective (Subtype.ext ((antipodal z hz).trans (antipodal y hy).symm))
    have hinj : Function.Injective f := by
      intro z w hzw
      obtain ⟨F, hF⟩ := (hf.fibers z w).mp hzw
      have hFyq : f (F.val y) = q := ((hf.fibers y (F.val y)).2 ⟨F, rfl⟩).symm.trans hy
      have hFy : F.val y = y := fiber_unique _ hFyq
      have he := hf.free F y hFy
      subst F
      exact hF
    have hcover := P202.Topology.covering_to_library hf.covering
    let j : X ≃ₜ M :=
      (Equiv.ofBijective f ⟨hinj, hf.covering.1⟩).toHomeomorphOfContinuousOpen
        hcover.continuous hcover.isOpenMap
    have hj : ∀ z, f (j.symm z) = z := j.apply_symm_apply
    obtain ⟨hi, hs, hd⟩ :=
      riemannianIsometry_of_homeomorph_over h g h (localIsometry_id h) hf.localIsometry j.symm hj
    obtain ⟨L, hL, hmetric⟩ := hi.2
    let inv : CrossIsometry T S h g :=
      ⟨j.symm, hi.1.1, hs, L, hL, hmetric, hd⟩
    exact ⟨A', B', hB', ⟨crossIsometry_trans inv E⟩⟩
  · exact (not_lt_of_ge hk.le hneg).elim

end Geo0701.MaximalRoundSpaceForm
