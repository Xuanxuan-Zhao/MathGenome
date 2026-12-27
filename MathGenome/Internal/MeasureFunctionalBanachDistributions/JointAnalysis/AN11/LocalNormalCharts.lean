import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LocalNormalCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open Set TopologicalSpace P102.U4 Filter Metric P102.Sobolev.Geometry
open P102.U4.GraphPieces (Ambient graph)
open P102.Fractional (geometryCoordinates)
open scoped ContDiff Topology RealInnerProductSpace
namespace JointAnalysis.AN11.Collar
variable {n : ℕ}

/- A local defining function and graph in the original Euclidean coordinates.
The smooth projection q recovers the horizontal parameter on the graph. -/
private structure Patch (Ω : Opens (Space (n+1))) where
  U : Set (Space (n+1))
  B : Set (Space n)
  b : Space n → (Space (n+1))
  q : (Space (n+1)) → Space n
  ρ : (Space (n+1)) → ℝ
  ou : IsOpen U
  ob : IsOpen B
  db : ContDiffOn ℝ ∞ b B
  dq : ContDiff ℝ ∞ q
  dr : ContDiffOn ℝ ∞ ρ U
  reg : ∀ y ∈ U, gradient ρ y ≠ 0
  left : Function.LeftInverse q b
  face : b '' B = U ∩ frontier (Ω : Set (Space (n+1)))
  zero : ∀ x, ρ (b x) = 0
  side : ∀ y ∈ U, y ∈ Ω ↔ 0 < ρ y

variable {Ω : Opens (Space (n+1))}
namespace Patch
variable (C : Patch Ω)

def unit (y : (Space (n+1))) := ‖gradient C.ρ y‖⁻¹ • gradient C.ρ y

theorem length {y : (Space (n+1))} (h : y ∈ C.U) : ‖C.unit y‖ = 1 := by
  rw [unit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (C.reg y h))]

theorem smooth {y : (Space (n+1))} (h : y ∈ C.U) : ContDiffAt ℝ ∞ C.unit y := by
  have d : ContDiffAt ℝ ∞ (gradient C.ρ) y :=
    (InnerProductSpace.toDual ℝ (Space (n+1))).symm.contDiff.contDiffAt.comp y
      ((C.dr.contDiffAt (C.ou.mem_nhds h)).fderiv_right (m := ∞) (by simp))
  exact ((d.norm ℝ (C.reg y h)).inv (norm_ne_zero_iff.mpr (C.reg y h))).smul d

theorem pos {y v : (Space (n+1))} (_h : y ∈ C.U) (hp : 0 < ⟪C.unit y, v⟫) :
    0 < fderiv ℝ C.ρ y v := by
  rw [unit, real_inner_smul_left, inner_gradient_left] at hp
  exact pos_of_mul_pos_right hp (by positivity)

theorem face_zero {y : (Space (n+1))} (h : y ∈ C.U) (hy : y ∈ frontier (Ω : Set (Space (n+1)))) :
    C.ρ y = 0 := by
  have hm : y ∈ C.b '' C.B := by rw [C.face]; exact ⟨h,hy⟩
  obtain ⟨x,_,rfl⟩ := hm
  exact C.zero x

theorem outside {y : (Space (n+1))} (h : y ∈ C.U) (hn : C.ρ y < 0) : y ∉ closure (Ω : Set (Space (n+1))) := by
  intro hc
  have hf : y ∈ frontier (Ω : Set (Space (n+1))) :=
    ⟨hc,fun hi => hn.not_gt ((C.side y h).mp (interior_subset hi))⟩
  exact hn.ne (C.face_zero h hf)

theorem lines {y v : (Space (n+1))} (h : y ∈ C.U) (hp : 0 < ⟪C.unit y, v⟫) :
    ∀ᶠ z : ((Space (n+1)) × (Space (n+1))) × ℝ in 𝓝 ((y,v),0),
      z.1.1 + z.2 • z.1.2 ∈ C.U ∧
      0 < fderiv ℝ C.ρ (z.1.1 + z.2 • z.1.2) z.1.2 := by
  let F := fun z : ((Space (n+1)) × (Space (n+1))) × ℝ => z.1.1 + z.2 • z.1.2
  have hc : ContinuousAt F ((y,v),0) := by unfold F; fun_prop
  have he : F ((y,v),0) = y := by simp [F]
  have hd := C.dr.contDiffAt (C.ou.mem_nhds h)
  rw [← he] at hd
  exact (hc.eventually (C.ou.eventually_mem (he.symm ▸ h : F ((y,v),0) ∈ C.U))).and
    ((((hd.continuousAt_fderiv (by simp)).comp hc).clm_apply
      (continuousAt_fst.snd)).eventually (lt_mem_nhds (by
        change 0 < fderiv ℝ C.ρ (F ((y,v),0)) v
        rw [he]; exact C.pos h hp)))

theorem signs {y v : (Space (n+1))} {a : ℝ} (ha : 0 < a) (hy : y ∈ frontier (Ω : Set (Space (n+1))))
    (H : ∀ t ∈ Ioo (-a) a, y + t • v ∈ C.U ∧ 0 < fderiv ℝ C.ρ (y + t • v) v)
    (t : ℝ) (ht : t ∈ Ioo (-a) a) :
    (y + t • v ∈ Ω ↔ 0 < t) ∧ (y + t • v ∉ closure (Ω : Set (Space (n+1))) ↔ t < 0) := by
  have hz : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha,ha⟩
  let f := fun t : ℝ => C.ρ (y + t • v)
  have D (s : ℝ) (hs : s ∈ Ioo (-a) a) : HasDerivAt f (fderiv ℝ C.ρ (y + s • v) v) s := by
    have dh : HasDerivAt (fun t : ℝ => y + t • v) v s := by
      simpa using ((hasDerivAt_id' s).smul_const v).const_add y
    exact ((C.dr.contDiffAt (C.ou.mem_nhds (H s hs).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s dh
  have m : StrictMonoOn f (Ioo (-a) a) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun s hs => (D s hs).continuousAt.continuousWithinAt)
      fun s hs => (D s (interior_subset hs)).deriv.symm ▸ (H s (interior_subset hs)).2
  have h0 : f 0 = 0 := by
    simpa [f] using C.face_zero (y := y) (by simpa using (H 0 hz).1) hy
  have p := m.lt_iff_lt hz ht
  have q := m.lt_iff_lt ht hz
  rw [h0] at p q
  refine ⟨(C.side _ (H t ht).1).trans p, ?_, fun hn => C.outside (H t ht).1 (q.mpr hn)⟩
  intro hn
  rcases lt_trichotomy t 0 with hn' | rfl | hn'
  · exact hn'
  · exact False.elim (hn (by simpa using frontier_subset_closure hy))
  · exact False.elim (hn (subset_closure ((C.side _ (H t ht).1).mpr (p.mpr hn'))))

private theorem interval {S : Set ℝ} (h : S ∈ 𝓝 0) :
    ∃ a > 0, Ioo (-a) a ⊆ S := by
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨a,ha,fun t ht => hs (by simpa [mem_ball, Real.dist_eq, abs_lt] using ht)⟩

/- Distinct unit normals would place a short step along their difference
inside Ω in one chart and outside its closure in the other. -/
theorem agree (D : Patch Ω) {y : Space (n+1)} (hy : y ∈ frontier (Ω : Set (Space (n+1))))
    (hc : y ∈ C.U) (hd : y ∈ D.U) : C.unit y = D.unit y := by
  by_contra h
  let v := C.unit y - D.unit y
  have p : 0 < ‖C.unit y - D.unit y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  rw [norm_sub_sq_real, C.length hc,D.length hd] at p
  have pc : 0 < ⟪C.unit y,v⟫ := by
    unfold v; rw [inner_sub_right,real_inner_self_eq_norm_sq,C.length hc]
    linarith
  have pd : 0 < ⟪D.unit y,-v⟫ := by
    unfold v
    rw [neg_sub,inner_sub_right,real_inner_self_eq_norm_sq,D.length hd,real_inner_comm]
    linarith
  obtain ⟨S,hS,T,hT,H⟩ := mem_nhds_prod_iff.mp (C.lines hc pc)
  obtain ⟨S',hS',T',hT',H'⟩ := mem_nhds_prod_iff.mp (D.lines hd pd)
  obtain ⟨a,ha,hs⟩ := interval (inter_mem hT hT')
  have ht : a/2 ∈ Ioo (-a) a := ⟨by linarith,by linarith⟩
  have ht' : -(a/2) ∈ Ioo (-a) a := ⟨by linarith,by linarith⟩
  have i := (C.signs ha hy (v := v) (fun t ht => H (a := ((y,v),t))
    ⟨mem_of_mem_nhds hS,(hs ht).1⟩) _ ht).1.mpr (half_pos ha)
  have o := (D.signs ha hy (v := -v) (fun t ht => H' (a := ((y,-v),t))
    ⟨mem_of_mem_nhds hS',(hs ht).2⟩) _ ht').2.mpr (neg_lt_zero.mpr (half_pos ha))
  rw [neg_smul,smul_neg,neg_neg] at o
  exact o (subset_closure i)

theorem onFace {x : Space n} (hx : x ∈ C.B) :
    C.b x ∈ C.U ∩ frontier (Ω : Set (Space (n+1))) := by
  rw [← C.face]
  exact mem_image_of_mem _ hx

theorem orthogonal {x : Space n} (hx : x ∈ C.B) (v : Space n) :
    ⟪C.unit (C.b x), fderiv ℝ C.b x v⟫ = 0 := by
  have h := ((C.dr.contDiffAt (C.ou.mem_nhds (C.onFace hx).1)).differentiableAt
    (by simp)).hasFDerivAt.comp x
    ((C.db.contDiffAt (C.ob.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  rw [show C.ρ ∘ C.b = fun _ => (0 : ℝ) from funext C.zero] at h
  have e := h.unique (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x)
  rw [unit,real_inner_smul_left,inner_gradient_left,← ContinuousLinearMap.comp_apply,e]
  simp

end Patch

private theorem frameSmooth (e : Ambient n ≃ᵃⁱ[ℝ] Ambient n) : ContDiff ℝ ∞ e := by
  have h : ⇑e = fun z => e.linearIsometryEquiv z + e 0 := by
    funext z
    simpa using e.map_vadd (0 : Ambient n) z
  rw [h]
  exact e.linearIsometryEquiv.contDiff.add contDiff_const

/- Along the chart vertical, the defining function has derivative one. -/
private theorem regular {T : (Space n × ℝ) ≃ₜ Space (n+1)}
    (dT : ContDiff ℝ ∞ T) (g : Space n → ℝ) (y : Space (n+1))
    (d : DifferentiableAt ℝ (fun z => (T.symm z).2 - g (T.symm z).1) y) :
    gradient (fun z => (T.symm z).2 - g (T.symm z).1) y ≠ 0 := by
  let f := fun z => (T.symm z).2 - g (T.symm z).1
  let l := fun t : ℝ => T ((T.symm y).1,(T.symm y).2 + t)
  have dl : DifferentiableAt ℝ l 0 := by
    unfold l
    exact (dT.differentiable (by simp) _).comp 0
      (differentiableAt_const _ |>.prodMk ((differentiableAt_const _).add differentiableAt_id))
  have e : l 0 = y := by simp [l]
  intro h
  have hz : fderiv ℝ f y = 0 := by
    rw [← toDual_gradient,show gradient f y = 0 from h,map_zero]
  have hf : HasFDerivAt (𝕜 := ℝ) f 0 (l 0) := by rw [e,← hz]; exact d.hasFDerivAt
  have H := hf.comp_hasDerivAt 0 dl.hasDerivAt
  have eq : f ∘ l = fun t => (T.symm y).2 + t - g (T.symm y).1 := by
    ext t
    simp [f,l]
  rw [eq] at H
  exact zero_ne_one (H.unique (((hasDerivAt_id' (0 : ℝ)).const_add _).sub_const _))

set_option maxHeartbeats 800000 in
private theorem patchExists (hs : IsBoundedSmoothOpen (n := n) Ω)
    (p : Space (n+1)) (hp : p ∈ frontier (Ω : Set (Space (n+1)))) :
    ∃ C : Patch Ω, p ∈ C.U := by
  let G := geometryCoordinates n
  let A := G ⁻¹' (Ω : Set (Space (n+1)))
  have fr (w : Ambient n) : w ∈ frontier A ↔ G w ∈ frontier (Ω : Set (Space (n+1))) := by
    change w ∈ frontier (G.toHomeomorph ⁻¹' _) ↔ _
    rw [← G.toHomeomorph.preimage_frontier]
    rfl
  obtain ⟨D,hp',dg⟩ := hs.2.2 (G.symm p) ((fr _).mpr (by simpa using hp))
  let L := (WithLp.linearEquiv 2 ℝ (Space n × ℝ)).symm.toContinuousLinearEquiv
  let T : (Space n × ℝ) ≃ₜ Space (n+1) :=
    L.toHomeomorph.trans (D.frame.toHomeomorph.trans G.toHomeomorph)
  have dt : ContDiff ℝ ∞ T := G.contDiff.comp ((frameSmooth D.frame).comp L.contDiff)
  have ds : ContDiff ℝ ∞ T.symm :=
    L.symm.contDiff.comp ((frameSmooth D.frame.symm).comp G.symm.contDiff)
  let g := D.graphFunction
  let B := ball D.center D.radius
  let b := fun x => T (x,g x)
  let q := fun y => (T.symm y).1
  let r := fun y => (T.symm y).2 - g (q y)
  let U := (q ⁻¹' B) ∩ (r ⁻¹' Ioo (-D.height) D.height)
  have dq : ContDiff ℝ ∞ q := ds.fst
  have dr : ContDiffOn ℝ ∞ r (q ⁻¹' B) :=
    ds.snd.contDiffOn.sub (dg.comp dq.contDiffOn (fun _ h => h))
  have ou : IsOpen U :=
    dr.continuousOn.isOpen_inter_preimage (isOpen_ball.preimage dq.continuous) isOpen_Ioo
  have bu (x : Space n) (hx : x ∈ B) : b x ∈ U := by
    simp only [U,mem_inter_iff,mem_preimage,b,q,r,T.symm_apply_apply,sub_self]
    exact ⟨hx,neg_lt_zero.mpr D.height_pos,D.height_pos⟩
  let w := fun y => WithLp.toLp 2 (q y,r y)
  have ew (y) : D.frame (shear g (w y)) = G.symm y := by
    apply G.injective
    rw [G.apply_symm_apply]
    change T (q y, g (q y) + r y) = y
    simp [r,q,add_sub_cancel]
  have im (y) (hy : y ∈ U) :
      G.symm y ∈ chartImage D.frame g D.center D.radius D.height :=
    ⟨_,⟨w y,hy,rfl⟩,ew y⟩
  have face : b '' B = U ∩ frontier (Ω : Set (Space (n+1))) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨bu x hx,(fr (D.frame (graph g x))).mp ?_⟩
      apply (show frontier A ∩ chartImage D.frame g D.center D.radius D.height ⊆ frontier A
        from inter_subset_left)
      rw [D.boundary]
      exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
    · rintro ⟨hy,hf⟩
      have hh : G.symm y ∈ frontier A ∩ chartImage D.frame g D.center D.radius D.height :=
        ⟨(fr _).mpr (by simpa using hf),im y hy⟩
      rw [D.boundary] at hh
      obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hh
      exact ⟨x,hx,(congrArg G he).trans (G.apply_symm_apply _)⟩
  have side (y) (hy : y ∈ U) : y ∈ Ω ↔ 0 < r y := by
    constructor
    · intro ho
      have hh : G.symm y ∈ A ∩ chartImage D.frame g D.center D.radius D.height :=
        ⟨show G (G.symm y) ∈ Ω by simpa using ho,im y hy⟩
      rw [D.side] at hh
      obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hh
      have eq : T (z.ofLp.1,g z.ofLp.1 + z.ofLp.2) = y :=
        (congrArg G he).trans (G.apply_symm_apply _)
      rw [← eq]
      simpa [r,q] using hz.2.1
    · intro h
      have hh : G.symm y ∈ A ∩ chartImage D.frame g D.center D.radius D.height := by
        rw [D.side]
        exact ⟨_,⟨w y,⟨hy.1,h,hy.2.2⟩,rfl⟩,ew y⟩
      simpa using (show G (G.symm y) ∈ Ω from hh.1)
  have db : ContDiffOn ℝ ∞ b B := dt.comp_contDiffOn (contDiffOn_id.prodMk dg)
  have dr' : ContDiffOn ℝ ∞ r U := dr.mono inter_subset_left
  refine ⟨⟨U,B,b,q,r,ou,isOpen_ball,db,dq,dr',fun y hy =>
    regular dt g y ((dr'.contDiffAt (ou.mem_nhds hy)).differentiableAt (by simp)),
    fun x => by simp [q,b],face,fun x => by simp [r,q,b],side⟩,?_⟩
  have ep : b D.center = p := (congrArg G hp').trans (G.apply_symm_apply _)
  rw [← ep]
  exact bu _ (mem_ball_self D.radius_pos)

private theorem inverseChart {F : Space (n+1) → Space (n+1)} {z : Space (n+1)}
    (hF : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ F w)
    (hin : Function.Injective (fderiv ℝ F z)) :
    ∃ e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1)),
      z ∈ e.source ∧ ⇑e = F ∧ ContDiffOn ℝ ∞ e e.source ∧
        ContDiffOn ℝ ∞ e.symm e.target := by
  have h := hF.self_of_nhds
  have hu : IsUnit (fderiv ℝ F z) := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hin, LinearMap.injective_iff_surjective (f := (fderiv ℝ F z).toLinearMap) |>.mp hin⟩
  have aux (w) (hw : ContDiffAt ℝ ∞ F w) (u : IsUnit (fderiv ℝ F w)) :
      ∃ L : Space (n+1) ≃L[ℝ] Space (n+1), HasFDerivAt F L.toContinuousLinearMap w := by
    have b := ContinuousLinearMap.isUnit_iff_bijective.mp u
    exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ F w)
      (LinearMap.ker_eq_bot.mpr b.1) (LinearMap.range_eq_top.mpr b.2),
      (hw.differentiableAt (by simp)).hasFDerivAt⟩
  obtain ⟨L,d⟩ := aux z h hu
  let e := h.toOpenPartialHomeomorph F d (by simp)
  have he : z ∈ e.source := h.mem_toOpenPartialHomeomorph_source d (by simp)
  have ev : ∀ᶠ w in 𝓝 z, IsUnit (fderiv ℝ F w) :=
    (h.continuousAt_fderiv (by simp)).eventually (Units.isOpen.eventually_mem hu)
  obtain ⟨W,hW,oW,hz⟩ := _root_.mem_nhds_iff.mp (hF.and ev)
  let g := e.restrOpen W oW
  refine ⟨g,⟨he,hz⟩,rfl,fun w hw => (hW hw.2).1.contDiffWithinAt,?_⟩
  intro y hy
  have a := hW (g.map_target hy).2
  obtain ⟨M,dm⟩ := aux _ a.1 a.2
  exact (g.contDiffAt_symm hy dm a.1).contDiffWithinAt

private def flat (n : ℕ) : Space (n+1) ≃L[ℝ] Space n × ℝ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (horizontal z,z (Fin.last n))
    invFun := fun p => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => p.1 i) p.2)
    left_inv := by
      intro z
      ext i
      cases i using Fin.lastCases with
      | last => exact Fin.snoc_last (α := fun _ => ℝ) _ _
      | cast i => exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
    right_inv := by
      intro p
      apply Prod.ext
      · ext i
        exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
      · exact Fin.snoc_last (α := fun _ => ℝ) _ _
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

namespace Patch
variable (C : Patch Ω)

def flow (z : Space (n+1)) :=
  C.b ((flat n z).1) + (flat n z).2 • C.unit (C.b ((flat n z).1))

theorem flowSmooth {z : Space (n+1)} (h : (flat n z).1 ∈ C.B) :
    ContDiffAt ℝ ∞ C.flow z := by
  have d := (C.db.contDiffAt (C.ob.mem_nhds h)).comp z (flat n).contDiff.fst.contDiffAt
  have du := (C.smooth (C.onFace h).1).comp z d
  exact d.add ((flat n).contDiff.snd.contDiffAt.smul du)

/- Pair with the unit normal to recover the time component. Then Dq recovers
the horizontal component because q ∘ b is the identity. -/
theorem flowInjective {z : Space (n+1)} (h : (flat n z).1 ∈ C.B)
    (ht : (flat n z).2 = 0) : Function.Injective (fderiv ℝ C.flow z) := by
  let H := (ContinuousLinearMap.fst ℝ (Space n) ℝ).comp (flat n).toContinuousLinearMap
  let T := (ContinuousLinearMap.snd ℝ (Space n) ℝ).comp (flat n).toContinuousLinearMap
  have db := ((C.db.contDiffAt (C.ob.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
  have d := db.comp z H.hasFDerivAt
  have du := ((C.smooth (C.onFace h).1).differentiableAt (by simp)).hasFDerivAt
  have de := d.add (T.hasFDerivAt.smul (du.comp z d))
  have eq (v : Space (n+1)) : fderiv ℝ C.flow z v =
      fderiv ℝ C.b (H z) (H v) + T v • C.unit (C.b (H z)) := by
    have hh : T z = 0 := ht
    unfold flow
    rw [show fderiv ℝ (fun w => C.b (flat n w).1 + (flat n w).2 •
      C.unit (C.b (flat n w).1)) z = _ from de.fderiv,hh,zero_smul,zero_add]
    rfl
  have idd := ((C.dq.differentiable (by simp) _).hasFDerivAt.comp _ db)
  rw [show C.q ∘ C.b = id from funext C.left] at idd
  have il := idd.unique (hasFDerivAt_id _)
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ C.flow z).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change fderiv ℝ C.flow z v = 0 at hv
  rw [eq] at hv
  have temp := congrArg (fun u => ⟪C.unit (C.b (H z)),u⟫) hv
  have h' : H z ∈ C.B := h
  rw [inner_add_right,C.orthogonal h',real_inner_smul_right,real_inner_self_eq_norm_sq,
    C.length (C.onFace h').1,inner_zero_right] at temp
  have tv : T v = 0 := by simpa using temp
  rw [tv,zero_smul,add_zero] at hv
  have hv' : H v = 0 := by
    have l := DFunLike.congr_fun il (H v)
    change fderiv ℝ C.q (C.b (H z)) (fderiv ℝ C.b (H z) (H v)) = H v at l
    rw [hv,map_zero] at l
    exact l.symm
  apply (flat n).injective
  rw [map_zero]
  exact Prod.ext hv' tv

theorem smallerFace {W : Set (Space n)} (hw : W ⊆ C.B) :
    C.b '' W = (C.U ∩ C.q ⁻¹' W) ∩ frontier (Ω : Set (Space (n+1))) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have a := C.onFace (hw hx)
    exact ⟨⟨a.1,show C.q (C.b x) ∈ W by rw [C.left x]; exact hx⟩,a.2⟩
  · rintro ⟨⟨hu,hq⟩,hf⟩
    have h : y ∈ C.b '' C.B := by rw [C.face]; exact ⟨hu,hf⟩
    obtain ⟨x,_,rfl⟩ := h
    change C.q (C.b x) ∈ W at hq
    rw [C.left x] at hq
    exact ⟨_,hq,rfl⟩

/- Shrink once for both the inverse map and strict increase along each line. -/
private theorem cylinderData {x : Space n} (hx : x ∈ C.B)
    (e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1)))
    (he : (flat n).symm (x,0) ∈ e.source) :
    ∃ W : Set (Space n), IsOpen W ∧ x ∈ W ∧ W ⊆ C.B ∧
      ∃ a > 0, ∀ u ∈ W, ∀ t ∈ Ioo (-a) a,
        (flat n).symm (u,t) ∈ e.source ∧
        C.b u + t • C.unit (C.b u) ∈ C.U ∧
        0 < fderiv ℝ C.ρ (C.b u + t • C.unit (C.b u)) (C.unit (C.b u)) := by
  have hc := C.db.continuousOn.continuousAt (C.ob.mem_nhds hx)
  have hu := (C.onFace hx).1
  have hp : 0 < ⟪C.unit (C.b x),C.unit (C.b x)⟫ := by
    rw [real_inner_self_eq_norm_sq,C.length hu]; norm_num
  let J := fun z : Space n × ℝ => ((C.b z.1,C.unit (C.b z.1)),z.2)
  have hc1 := hc.comp (continuousAt_fst (p := (x,(0 : ℝ))))
  have hc2 := ((C.smooth hu).continuousAt.comp hc).comp (continuousAt_fst (p := (x,(0 : ℝ))))
  have hj : ContinuousAt J (x,0) := (hc1.prodMk hc2).prodMk continuousAt_snd
  have ev := ((flat n).symm.continuous.continuousAt.eventually
    (e.open_source.eventually_mem he)).and (hj.eventually (C.lines hu hp))
  obtain ⟨S,hS,T,hT,H⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨W,hW,oW,hxW⟩ := _root_.mem_nhds_iff.mp (inter_mem hS (C.ob.mem_nhds hx))
  obtain ⟨a,ha,hs⟩ := interval hT
  exact ⟨W,oW,hxW,hW.trans inter_subset_right,a,ha,fun u h t ht =>
    H (a := (u,t)) ⟨(hW h).1,hs ht⟩⟩

private theorem localPatch (ν : Space (n+1) → Space (n+1))
    (hν : ∀ x ∈ C.B, ν (C.b x) = C.unit (C.b x))
    (p : ↥(frontier (Ω : Set (Space (n+1))))) (hp : p.val ∈ C.U) :
    ∃ V : Set (↥(frontier (Ω : Set (Space (n+1))))), IsOpen V ∧ p ∈ V ∧
      ∃ a > 0, ∀ y ∈ V, HasChart Ω ν a y.val ∧
        ∀ t ∈ Ioo (-a) a, (segment ν (y.val,t) ∈ Ω ↔ 0 < t) ∧
          (segment ν (y.val,t) ∉ closure (Ω : Set (Space (n+1))) ↔ t < 0) := by
  have h : p.val ∈ C.b '' C.B := by rw [C.face]; exact ⟨hp,p.property⟩
  obtain ⟨x,hx,ex⟩ := h
  let z := (flat n).symm (x,0)
  have hz : flat n z = (x,0) := (flat n).apply_symm_apply _
  have hx' : (flat n z).1 ∈ C.B := by rw [hz]; exact hx
  have sm : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ C.flow w :=
    (((flat n).continuous.fst.continuousAt).eventually (C.ob.eventually_mem hx')).mono
      fun _ hw => C.flowSmooth hw
  obtain ⟨e,he,ef,de,di⟩ := inverseChart sm (C.flowInjective hx' (by rw [hz]))
  obtain ⟨W,ow,xw,sub,a,ha,H⟩ := C.cylinderData hx e he
  let V := C.U ∩ C.q ⁻¹' W
  have ov : IsOpen V := C.ou.inter (ow.preimage C.dq.continuous)
  have face : C.b '' W = V ∩ frontier (Ω : Set (Space (n+1))) := C.smallerFace sub
  refine ⟨Subtype.val ⁻¹' V,ov.preimage continuous_subtype_val,?_,a,ha,?_⟩
  · exact (face ▸ (show p.val ∈ C.b '' W from ⟨x,xw,ex⟩) :
      p.val ∈ V ∩ frontier (Ω : Set (Space (n+1)))).1
  intro y hy
  have my : y.val ∈ C.b '' W := by rw [face]; exact ⟨hy,y.property⟩
  constructor
  · let R := (flat n) ⁻¹' (W ×ˢ Ioo (-a) a)
    have oR : IsOpen R := (ow.prod isOpen_Ioo).preimage (flat n).continuous
    have sr : R ⊆ e.source := by
      intro w hw
      have h := (H (flat n w).1 hw.1 (flat n w).2 hw.2).1
      simpa using h
    refine ⟨W,C.b,e.restrOpen R oR,ow,C.db.mono sub,my,?_,⟨V,ov,face⟩,?_,?_,?_,
      de.mono inter_subset_left,di.mono inter_subset_left⟩
    · rw [face]; exact inter_subset_right
    · intro u hu v
      rw [hν u (sub hu)]
      exact C.orthogonal (sub hu) v
    · rw [e.restrOpen_source,inter_eq_self_of_subset_right sr]
      rfl
    · intro w hw
      rw [OpenPartialHomeomorph.coe_restrOpen,ef]
      unfold segment
      dsimp only
      rw [hν (horizontal w) (sub hw.2.1)]
      rfl
  · obtain ⟨u,hu,eu⟩ := my
    rw [← eu]
    intro t ht
    simp only [segment,hν u (sub hu)]
    exact C.signs ha (C.onFace (sub hu)).2 (fun s hs => (H u hu s hs).2) t ht

end Patch

theorem localNormalCharts : Expected.localNormalCharts := by
  classical
  intro n _ Ω hs
  let S := frontier (Ω : Set (Space (n+1)))
  choose C hc using fun p : S => patchExists hs p.val p.property
  let ν := fun y => if h : y ∈ S then (C ⟨y,h⟩).unit y else 0
  have eq (D : Patch Ω) (y : Space (n+1)) (hy : y ∈ S) (hd : y ∈ D.U) :
      ν y = D.unit y := by
    dsimp only [ν]
    rw [dite_eq_left hy]
    exact (C ⟨y,hy⟩).agree D hy (hc _) hd
  refine ⟨ν,continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro p
    have hh : ContinuousAt (fun y : S => (C p).unit y.val) p :=
      ((C p).smooth (hc p)).continuousAt.comp continuousAt_subtype_val
    apply hh.congr
    filter_upwards [((C p).ou.preimage (continuous_subtype_val (p := fun y => y ∈ S))).eventually_mem
      (show p ∈ Subtype.val ⁻¹' (C p).U from hc p)] with y hy
    exact (eq _ _ y.property hy).symm
  · intro p
    rw [eq (C p) _ p.property (hc p)]
    exact (C p).length (hc p)
  · intro p
    exact (C p).localPatch ν (fun x hx =>
      eq _ _ ((C p).onFace hx).2 ((C p).onFace hx).1) p (hc p)

end JointAnalysis.AN11.Collar
