import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCubeSphere
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
import Mathlib.Analysis.Convex.GaugeRescale
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
namespace JointTopology.Homotopy.HCubeSphere
open P202Specs.Topology Topology Set
open scoped unitInterval OnePoint
open private interiorIso inside collapse collapse_inside collapse_boundary collapse_surj
  collapse_continuous collapse_fiber pullCube pull_surjective pull_homotopy from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1

theorem oriented : Spec.oriented := by
  intro r
  let e : OnePoint (Fin (r+1) → ℝ) ≃ₜ C1_1.Spec.Sphere (r+1) :=
    onePointEquivSphereOfFinrankEq (by simp)
  let q : C(UnitCube (r+1), C1_1.Spec.Sphere (r+1)) :=
    ⟨e ∘ collapse _, e.continuous.comp (collapse_continuous _)⟩
  have hs : Function.Surjective q := e.surjective.comp (collapse_surj r)
  refine ⟨e, interiorIso, q, .of_surjective_continuous hs q.continuous,
    fun t => e.injective.eq_iff.trans (collapse_boundary t),
    fun s t h => (collapse_fiber s t (e.injective h)).imp_right (congrArg e),
    fun a => congrArg e (collapse_inside a), ?_⟩
  refine .of_surjective_continuous ?_ (continuous_fst.prodMk (q.continuous.comp continuous_snd))
  rintro ⟨u,y⟩
  obtain ⟨t,rfl⟩ := hs y
  exact ⟨(u,t), rfl⟩

theorem descent : Spec.descent.{u} := by
  intro r p q hq hb hf X _ x
  have h : Function.Surjective (pullCube hb : PointedMap _ X p x → CubeMap (r+1) x) :=
    pull_surjective hq hb hf
  refine ⟨pullCube hb, fun _ => rfl, h, (C1_1.representatives.1 r X x).comp h, ?_⟩
  intro f g
  have H := pull_homotopy hq hb hf f g
  exact ⟨(C1_1.representatives.2 _ X x _ _).trans H, H⟩

private def box (n : ℕ) : Set (Fin n → ℝ) :=
  univ.pi fun _ => Icc 0 1

private def coordinates (n : ℕ) : UnitCube n ≃ₜ box n where
  toFun t := ⟨fun i => (t i).val, fun i _ => (t i).property⟩
  invFun z i := ⟨z.val i, z.property i (mem_univ i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)) _
  continuous_invFun := continuous_pi fun i =>
    Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _

private theorem boxInterior (n : ℕ) :
    interior (box n) = univ.pi (fun _ => Ioo 0 1) := by
  rw [box, interior_pi_set finite_univ]
  simp only [interior_Icc]

private theorem faces {n : ℕ} (t : UnitCube n) :
    (coordinates n t).val ∈ frontier (box n) ↔ t ∈ CubeBoundary n := by
  rw [← closure_sdiff_interior, mem_sdiff, and_iff_right
    (subset_closure (coordinates n t).property), boxInterior]
  constructor
  · intro h
    by_contra hn
    apply h
    intro i _
    change (0 : ℝ) < (t i).val ∧ (t i).val < 1
    exact ⟨lt_of_le_of_ne (t i).property.1 (fun e => hn ⟨i, .inl (Subtype.ext e.symm)⟩),
      lt_of_le_of_ne (t i).property.2 (fun e => hn ⟨i, .inr (Subtype.ext e)⟩)⟩
  · rintro ⟨i,hi⟩ h
    have k : (0 : I) < t i ∧ t i < 1 := h i (mem_univ i)
    exact hi.elim k.1.ne' k.2.ne

theorem disk : Spec.disk := by
  intro n
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let e := L.toHomeomorph
  have hc : Convex ℝ (box n) := convex_pi fun _ _ => convex_Icc _ _
  have hk : IsCompact (box n) := isCompact_univ_pi fun _ => isCompact_Icc
  have H : IsCompact (e '' box n) := hk.image e.continuous
  have hv : Convex ℝ (e '' box n) := hc.linear_image L.toLinearMap
  have hi : (interior (e '' box n)).Nonempty := by
    rw [← e.image_interior, boxInterior]
    exact Nonempty.image _ ⟨fun _ => 1/2, fun _ _ => by constructor <;> norm_num⟩
  obtain ⟨g, _, hg, hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hv hi H.isBounded
  rw [H.isClosed.closure_eq] at hg
  let d := e.trans g
  have hd : d '' box n = P202.Cellular.Disk n := by
    rw [image_image] at hg
    exact hg
  have hF : d '' frontier (box n) = P202.Cellular.Sphere n := by
    rw [← e.image_frontier, image_image] at hf
    exact hf
  let D : box n ≃ₜ P202.Cellular.Disk n := d.subtype fun x => by
    change x ∈ box n ↔ d x ∈ P202.Cellular.Disk n
    rw [← hd, d.injective.mem_set_image]
  refine ⟨(coordinates n).trans D, fun t => ?_⟩
  change d (coordinates n t).val ∈ P202.Cellular.Sphere n ↔ _
  rw [← hF, d.injective.mem_set_image, faces]

end JointTopology.Homotopy.HCubeSphere
