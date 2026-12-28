import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeCapEnd
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section
namespace JointTopology.BallTube
open HandleData SurgeryData Set Topology
open scoped ContDiff
universe u
variable {d : ℕ}

private lemma mapInterior {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X ≃ₜ V (d+1)) (b : Y ≃ₜ V (d+1)) {s : Set X} {t : Set Y}
    (e : s ≃ₜ t) (x : s) (hx : x.val ∈ interior s) :
    (e x).val ∈ interior t := by
  let U := a.symm ⁻¹' interior s
  let i : U → s := fun u => ⟨a.symm u.val, interior_subset u.property⟩
  have ci : Continuous i :=
    (a.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have ii : Function.Injective i := fun _ _ h =>
    Subtype.ext (a.symm.injective (congrArg Subtype.val h))
  let g : U → V (d+1) := fun u => b (e (i u)).val
  have cg : Continuous g :=
    b.continuous.comp (continuous_subtype_val.comp (e.continuous.comp ci))
  have ig : Function.Injective g := fun _ _ h =>
    ii (e.injective (Subtype.ext (b.injective h)))
  have ho := (P202.InvarianceDomain.isOpenMap_injection d U
    (isOpen_interior.preimage a.symm.continuous) g cg ig).isOpen_range
  apply interior_maximal (t := b ⁻¹' range g) _ (ho.preimage b.continuous)
  · let u : U := ⟨a x.val, by change a.symm (a x.val) ∈ interior s; simpa⟩
    have hu : i u = x := Subtype.ext (a.symm_apply_apply _)
    exact ⟨u, by change b (e (i u)).val = _; rw [hu]⟩
  · rintro y ⟨u, hu⟩
    exact b.injective hu ▸ (e (i u)).property

private lemma sliceInterior (hd : 0 < d) {φ : ℝ → ℝ} (hc : Continuous φ)
    (p : V d × ℝ) :
    p ∈ interior {z : V d × ℝ | ‖z.1‖^2 ≤ 1/4 - φ (z.2-1/4)} ↔
      ‖p.1‖^2 < 1/4 - φ (p.2-1/4) := by
  let : NeZero d := ⟨hd.ne'⟩
  let s := {z : V d × ℝ | ‖z.1‖^2 ≤ 1/4 - φ (z.2-1/4)}
  constructor
  · intro hp
    refine lt_of_le_of_ne (show p ∈ s from interior_subset hp) ?_
    intro he
    let f : V d → V d × ℝ := fun x => (x,p.2)
    have sub : f ⁻¹' interior s ⊆ Metric.closedBall 0 ‖p.1‖ := by
      intro x hx
      have hx' : ‖x‖^2 ≤ 1/4 - φ (p.2-1/4) := by
        exact (show f x ∈ s from interior_subset hx)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hx'.trans he.ge)
    have h := interior_maximal sub (isOpen_interior.preimage
      (show Continuous f from continuous_id.prodMk continuous_const)) (show p.1 ∈ f ⁻¹' interior s from hp)
    rw [interior_closedBall', Metric.mem_ball, dist_zero_right] at h
    exact lt_irrefl _ h
  · exact fun hp => interior_maximal (s := s)
      (t := {z : V d × ℝ | ‖z.1‖^2 < 1/4 - φ (z.2-1/4)})
      (fun z h => (show ‖z.1‖^2 < 1/4 - φ (z.2-1/4) from h).le)
      (isOpen_lt (by fun_prop) (by fun_prop)) hp

private lemma compareBoundary (hd : 0 < d) {φ : ℝ → ℝ} (hc : Continuous φ)
    {Y : Type u} [TopologicalSpace Y]
    {j : {p : V d × ℝ // ‖p.1‖^2 ≤ 1/4 - φ (p.2-1/4)} → Y}
    {b : Disk (d+1) → Y} (hj : IsEmbedding j) (hb : IsEmbedding b)
    (hr : range j = range b) (T : Set Y)
    (ht : ∀ x, b x ∈ T ↔ ‖x.val‖ = 1) :
    ∀ p, j p ∈ T ↔ ‖p.val.1‖^2 = 1/4 - φ (p.val.2-1/4) := by
  let s := {p : V d × ℝ | ‖p.1‖^2 ≤ 1/4 - φ (p.2-1/4)}
  let t := {x : V (d+1) | ‖x‖ ≤ 1}
  let e : s ≃ₜ t := (hj.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hb.toHomeomorph.symm
  let a : (V d × ℝ) ≃ₜ V (d+1) :=
    (LinearEquiv.ofFinrankEq (R := ℝ) _ _ (by
      simp [V, Module.finrank_prod])).toContinuousLinearEquiv.toHomeomorph
  let c := Homeomorph.refl (V (d+1))
  intro p
  have he : b (e p) = j p := congrArg Subtype.val
    (hb.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr hr) (hj.toHomeomorph p)))
  have hi : (e p).val ∈ interior t ↔ p.val ∈ interior s := by
    refine ⟨fun h => ?_, mapInterior a c e p⟩
    simpa using mapInterior c a e.symm (e p) h
  have ht' : t = Metric.closedBall 0 1 := by
    ext x
    simp [t, Metric.mem_closedBall]
  have hi' : ‖(e p).val‖ < 1 ↔ ‖p.val.1‖^2 < 1/4 - φ (p.val.2-1/4) := by
    rw [← sliceInterior hd hc]
    refine Iff.trans ?_ hi
    rw [show interior t = Metric.ball 0 1 by rw [ht', interior_closedBall']]
    simp [Metric.mem_ball]
  rw [← he, ht]
  exact ⟨fun h => le_antisymm p.property (le_of_not_gt fun l =>
    (hi'.mpr l).ne h), fun h => le_antisymm (e p).property (le_of_not_gt fun l =>
    (hi'.mp l).ne h)⟩

theorem capEnd : capEndType.{u} := by
  intro d hd A L N C D z Z _ φ hφ Q j hj hr
  have empty (v : Wall 0 (d+1)) : False := by
    have h := v.1.property
    rw [Subsingleton.elim v.1.val 0, norm_zero] at h
    exact zero_ne_one h
  have apart (x : C.W.X) (v : Handle 0 (d+1)) :
      Z.glue.old x ≠ Z.glue.block v := by
    intro h
    obtain ⟨w, _⟩ := (Z.glue.meet x v).mp h
    exact empty w
  have split (y : N.X) :
      (∃ x, Z.glue.old (C.outgoing.map x) = D.outgoing.map y) ∨
      (∃ p, Z.glue.block (free p) = D.outgoing.map y) := by
    obtain ⟨w, rfl⟩ := Z.endMap.quotientMap.surjective y
    cases w with
    | inl x => exact Or.inl ⟨x.val, (Z.oldEnd x).symm⟩
    | inr p => exact Or.inr ⟨p, (Z.newEnd p).symm⟩
  constructor
  · intro x
    constructor
    · rintro ⟨y, hy⟩
      rcases split y with ⟨v, hv⟩ | ⟨p, hp⟩
      · exact ⟨v, Z.glue.oldEmb.injective (hv.trans hy)⟩
      · exact (apart x _ (hp.trans hy).symm).elim
    · rintro ⟨v, rfl⟩
      have hv : v ∈ complement z := by
        rintro ⟨w, _, _⟩
        exact empty w
      exact ⟨_, Z.oldEnd ⟨v, hv⟩⟩
  · let o : Disk 0 := ⟨0, by simp⟩
    let b : Disk (d+1) → D.W.X := fun x => Z.glue.block (o,x)
    have hb : IsEmbedding b := Z.glue.blockEmb.comp (isEmbedding_prodMkRight o)
    have he : range j = range b := by
      rw [hr]
      ext y
      constructor
      · rintro ⟨⟨w,x⟩,rfl⟩
        exact ⟨x, congrArg (fun t => Z.glue.block (t,x)) (Subsingleton.elim o w)⟩
      · rintro ⟨x,rfl⟩
        exact ⟨(o,x),rfl⟩
    apply compareBoundary hd hφ.continuous hj hb he
    intro x
    constructor
    · rintro ⟨y, hy⟩
      rcases split y with ⟨v,hv⟩ | ⟨p,hp⟩
      · exact (apart _ _ (hv.trans hy)).elim
      · have h : free p = (o,x) := Z.glue.blockEmb.injective (hp.trans hy)
        have hx : p.1.val = x.val := congrArg (fun w => w.2.val) h
        exact hx ▸ p.1.property
    · intro hx
      exact ⟨_, Z.newEnd (⟨x.val,hx⟩,o)⟩

end JointTopology.BallTube
