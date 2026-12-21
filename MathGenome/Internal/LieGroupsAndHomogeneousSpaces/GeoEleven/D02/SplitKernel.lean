import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SplitKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.InjectiveDifferential

open scoped ContDiff Manifold

namespace GeoEleven.SplitKernel

open _root_.Specs.GeoEleven.SplitKernel

theorem submersion : submersionType := by
  intro E G _ _ _ _ _ _ _ _ _ _ F A _ _ _ _ _ _ _ _ _ _ q t hq ht hsection _
  refine ⟨hq, ?_⟩
  intro x v
  let s : A → G := fun a => (x * (t (q x))⁻¹) * t a
  have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ s := contMDiff_const.mul ht
  have hx : s (q x) = x := by simp [s, mul_assoc]
  have hqs : (q : G → A) ∘ s = id := by
    funext a
    simp [s, hsection (q x), hsection a]
  refine ⟨mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) s (q x) v, ?_⟩
  have hchain := mfderiv_comp_apply (q x)
    (hq.mdifferentiable (by simp) (s (q x))) (hs.mdifferentiable (by simp) (q x)) v
  rw [hqs, mfderiv_id, hx] at hchain
  exact hchain.symm

private theorem simplyConnected_of_leftInverse {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (i : C(X, Y)) (r : C(Y, X)) (h : Function.LeftInverse r i) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_paths_homotopic'.mpr
    ⟨h.surjective.pathConnectedSpace r.continuous, ?_⟩
  intro x y p q
  have homotopy := (SimplyConnectedSpace.paths_homotopic
    (p.map i.continuous) (q.map i.continuous)).map r
  have recover (a : Path x y) :
      ((a.map i.continuous).map r.continuous).cast (h x).symm (h y).symm = a := by
    ext u
    exact h (a u)
  simpa only [recover] using homotopy.pathCast (h x).symm (h y).symm

theorem decomposition : decompositionType := by
  intro E G _ _ _ _ _ _ _ _ _ _ F A _ _ _ _ _ _ _ _ _ _ q t hq ht hsection hone
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  have hclosed : IsClosed (q.ker : Set G) :=
    isClosed_singleton.preimage hq.continuous
  obtain ⟨L, hL, c, m, g, hemb, htangent, hfactor, _⟩ :=
    GeoEleven.closedSubgroup.{_, _, _, _, 0} (E := E) q.ker hclosed
  have hker : L.toSubmodule =
      (Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := E) (F := F) q).ker := by
    ext v
    change v ∈ (L : Set (GroupLieAlgebra I G)) ↔ _
    rw [hL]
    exact (InjectiveDifferential.differential_eq_zero_iff_exp_mem_ker
      (E := E) (F := F) q hq v).symm
  let K : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace K q.ker := c
  let : IsManifold 𝓘(ℝ, K) ∞ q.ker := m
  let : LieGroup 𝓘(ℝ, K) ∞ q.ker := g
  let B := 𝓘(ℝ, K)
  let r : G → q.ker := fun x => ⟨x * (t (q x))⁻¹, by
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv, hsection (q x), mul_inv_cancel]⟩
  have hr : ContMDiff I B ∞ r :=
    hfactor (fun x => x * (t (q x))⁻¹) (fun x => (r x).property)
      (contMDiff_id.mul (ht.comp hq).inv)
  have hincl : ContMDiff B I ∞ (Subtype.val : q.ker → G) := hemb.1.1
  have hleft : Function.LeftInverse r (Subtype.val : q.ker → G) := by
    intro n
    apply Subtype.ext
    change (n : G) * (t (q n))⁻¹ = n
    rw [MonoidHom.mem_ker.mp n.property, hone, inv_one, mul_one]
  let d : Diffeomorph (B.prod J) I (q.ker × A) G ∞ :=
    { toFun := fun p => (p.1 : G) * t p.2
      invFun := fun x => (r x, q x)
      left_inv := by
        rintro ⟨n, a⟩
        have ha : q ((n : G) * t a) = a := by
          rw [map_mul, MonoidHom.mem_ker.mp n.property, hsection a, one_mul]
        apply Prod.ext
        · apply Subtype.ext
          change (n : G) * t a * (t (q ((n : G) * t a)))⁻¹ = n
          rw [ha, mul_inv_cancel_right]
        · exact ha
      right_inv := by
        intro x
        change x * (t (q x))⁻¹ * t (q x) = x
        exact inv_mul_cancel_right _ _
      contMDiff_toFun := (hincl.comp contMDiff_fst).mul (ht.comp contMDiff_snd)
      contMDiff_invFun := hr.prodMk hq }
  refine ⟨hclosed, L, hker, c, m, g, hemb, htangent, ⟨d, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    rfl
  · intro x
    exact ⟨rfl, rfl⟩
  · intro h
    exact hleft.surjective.connectedSpace hr.continuous
  · intro h
    exact simplyConnected_of_leftInverse ⟨Subtype.val, continuous_subtype_val⟩
      ⟨r, hr.continuous⟩ hleft

end GeoEleven.SplitKernel
